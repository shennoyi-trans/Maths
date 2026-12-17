# Source comparison for the Newton-width theorem

The fixed-density reduction, Boolean tensor contraction and circuit corollary are from OpenAI's preprint *The Exponential Time Hypothesis is False*, dated 25 October 2026. On 11 November 2026 all three source blobs were checked at commit `4eaee87548250b2682affda7d05d947c05554bae`. Each local copy has one additional newline at end of file. Removing that byte gives the stated Git blob ID. [Preprint at the checked revision](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026)

| Local source | Git blob | Role |
|---|---|---|
| openai_quantitative_reduction.tex | 80389ac39d987133b71b2ddc2593e6fcdd99871a | Subdivided CNF, Eq2 columns, size parameter, original counting precision |
| openai_quantitative_contraction.tex | 51ba54efc29f51bbc0426f848003030da484f354 | Full labels, slot packing, root schedule, Cauchy deformation, precision, per-packet coefficient extraction |
| openai_quantitative_circuits.tex | e25def5eb03ee53feefd3fe480dd5a1293761fae | Context for the original paper's circuit consequence |

The source uses geometric monomials on a crossing tile. The representation studied here takes the finite Newton basis on the same tile, with source forms given by binomial coefficients. The linear-width bound concerns the entire distinguished child as a function of its admitted Newton exponents for an existentially chosen legal packing. The theorem concerns this representation even when the original CNF has an easy component decomposition.
