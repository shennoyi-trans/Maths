"""Rebuild the physical-moment modules and replay their joint dependency closure."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

FORMAL = Path(__file__).resolve().parent
RESULTS = FORMAL.parent / 'results'
MODULES = {
    'SignWick': ['moment_pair_recursion'],
    'BinaryGaussian': ['first_pair_det', 'moment_eq_det', 'moment_schur'],
    'SignAverage': ['raw_sum', 'reduction', 'reduction_in_extension'],
    'CubicGadget': ['paired_product'],
    'NewtonGram': ['choose_half_shift', 'full_tile_bias', 'full_tile_gram', 'odd_window_entry'],
    'PhysicalMoment': ['raw_coefficient_and_effective_det', 'cubic_raw_and_residue'],
    'TorusAdjacency': ['dyadic_torus_det', 'dyadic_incidence_det'],
    'PrecisionMinor': ['quotient_factor_lower'],
    'MinimumWidth': ['weighted_minor_le_innerDimension'],
    'TruncatedWidth': ['original_width'],
    'PhysicalRun': [],
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    receipt = RESULTS / 'physical_kernel_receipt.json'
    receipt.write_text('{"complete": false}', encoding='utf8')
    bindir = FORMAL / 'toolchains/lean-4.35.0-windows/bin'
    env = {**os.environ, 'PATH': str(bindir) + os.pathsep + os.environ['PATH']}
    paths = ['lean-toolchain', 'lake-manifest.json', 'replay_physical.py']
    paths += [f'certificates/{name}.lean' for name in MODULES]
    sources = {p: digest(FORMAL / p) for p in paths}
    commands = []
    axioms = {}
    outdir = FORMAL / '.lake/build/lib/lean/certificates'
    outdir.mkdir(exist_ok=True, parents=True)

    def run(args):
        print(' '.join(args), flush=True)
        run = subprocess.run([str(bindir / 'lake.exe'), 'env', *args], cwd=FORMAL,
                             env=env, capture_output=True, encoding='utf8')
        output = run.stdout + run.stderr
        if run.returncode or re.search(r'warning:|error:|uncaught exception|sorryAx', output):
            raise RuntimeError(output[-3000:])
        commands.append({'args': args, 'exit_code': run.returncode, 'output': output})
        return output

    for name, expected in MODULES.items():
        output = run(['lean', '-j1', '-o', f'.lake/build/lib/lean/certificates/{name}.olean',
                      f'certificates/{name}.lean'])
        audited = re.findall(r"'(.*?)' depends on axioms: \[([^\]]*)\]", output)
        names = {f'ElevenTwenty.{name}.{n}' for n in expected}
        if {n for n, _ in audited} != names:
            raise RuntimeError(f'Incomplete declaration audit for {name}')
        for n, ax in audited:
            values = sorted(a.strip() for a in ax.split(',') if a.strip())
            if set(values) - {'propext', 'Classical.choice', 'Quot.sound'}:
                raise RuntimeError(f'{n}: {values}')
            axioms[n] = values
    run(['leanchecker', '--fresh', '--verbose', 'certificates.PhysicalRun'])
    if any(digest(FORMAL/p) != h for p,h in sources.items()):
        raise RuntimeError('Inputs changed during replay')
    receipt.write_text(json.dumps({'complete': True, 'sources': sources, 'commands': commands,
                                   'audited': axioms, 'sat_width_main_verified': False}, indent=2),
                       encoding='utf8')
    print('Fresh replay passed:', len(axioms), 'audited declarations.', flush=True)


if __name__ == '__main__':
    main()
