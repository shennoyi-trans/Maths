import Mathlib.Tactic.NormNum

namespace ElevenTwenty.ScalarVertexBoxes

abbrev Segment := ℕ × ℕ
abbrev Box := Segment × Segment × Segment
abbrev Weights := ℕ × ℕ × ℕ × ℕ

def rootBox : Box := ((28,36),(0,8),(28,36))

def part (s : Segment) (upper : Bool) : Segment :=
  let mid := (s.1+s.2)/2
  if upper then (mid,s.2) else (s.1,mid)

def child (b : Box) (axis : ℕ) (upper : Bool) : Box :=
  let (x,y,z) := b
  match axis%3 with
  | 0 => (part x upper,y,z)
  | 1 => (x,part y upper,z)
  | _ => (x,y,part z upper)

set_option exponentiation.threshold 4096 in
def corner (w : Weights) (x y z : ℕ) : Bool :=
  let (a,b,c,d) := w
  let o := 256-(x+y+z)
  let mass := a^3+3*a*(b^2+c^2+d^2)+6*b*c*d
  decide (x+y+z≤256 ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
    11^1920*mass^1280*o^(10*o)*x^(10*x)*y^(10*y)*z^(10*z) ≤
    10^1920*2^32*256^2560*a^(15*o)*b^(15*x)*c^(15*y)*d^(15*z))

def checkBox (b : Box) (w : Weights) : Bool :=
  let (x,y,z) := b
  [x.1,x.2].all fun i => [y.1,y.2].all fun j => [z.1,z.2].all (corner w i j)

inductive Tree where
  | leaf (weights : Weights)
  | split (left right : Tree)

def check : Tree → Box → ℕ → Bool
  | .leaf w, b, _ => checkBox b w
  | .split l r, b, axis =>
      check l (child b axis false) (axis+1) && check r (child b axis true) (axis+1)

def follow : List Bool → Box → ℕ → Box
  | [], b, _ => b
  | s::ss, b, axis => follow ss (child b axis s) (axis+1)

def certificate : Tree := (Tree.split (Tree.split (Tree.split (Tree.split (Tree.split (Tree.split (Tree.split (Tree.split (Tree.leaf (4096, 1178, 61, 1189)) (Tree.leaf (4096, 1168, 152, 1178))) (Tree.split (Tree.leaf (4096, 1204, 61, 1194)) (Tree.leaf (4096, 1194, 151, 1183)))) (Tree.split (Tree.split (Tree.leaf (4096, 1189, 60, 1241)) (Tree.leaf (4096, 1177, 150, 1230))) (Tree.split (Tree.leaf (4096, 1215, 59, 1246)) (Tree.leaf (4096, 1204, 149, 1235))))) (Tree.leaf (4096, 1176, 254, 1197))) (Tree.split (Tree.split (Tree.split (Tree.split (Tree.leaf (4096, 1230, 60, 1199)) (Tree.leaf (4096, 1220, 150, 1188))) (Tree.split (Tree.leaf (4096, 1256, 59, 1205)) (Tree.leaf (4096, 1245, 149, 1193)))) (Tree.split (Tree.split (Tree.leaf (4096, 1241, 59, 1252)) (Tree.leaf (4096, 1230, 148, 1241))) (Tree.split (Tree.leaf (4096, 1268, 58, 1257)) (Tree.leaf (4096, 1256, 147, 1246))))) (Tree.leaf (4096, 1228, 252, 1207)))) (Tree.split (Tree.split (Tree.split (Tree.split (Tree.split (Tree.leaf (4096, 1199, 59, 1292)) (Tree.leaf (4096, 1188, 148, 1281))) (Tree.split (Tree.leaf (4096, 1226, 58, 1298)) (Tree.leaf (4096, 1214, 147, 1287)))) (Tree.split (Tree.split (Tree.leaf (4096, 1211, 57, 1343)) (Tree.leaf (4096, 1198, 146, 1333))) (Tree.leaf (4096, 1231, 104, 1344)))) (Tree.leaf (4096, 1195, 250, 1300))) (Tree.split (Tree.leaf (4096, 1265, 103, 1327)) (Tree.leaf (4096, 1249, 248, 1312))))) (Tree.split (Tree.leaf (4096, 1191, 412, 1191)) (Tree.split (Tree.leaf (4096, 1183, 410, 1291)) (Tree.split (Tree.leaf (4096, 1240, 359, 1304)) (Tree.leaf (4096, 1234, 454, 1299)))))) (Tree.split (Tree.split (Tree.split (Tree.split (Tree.split (Tree.split (Tree.split (Tree.leaf (4096, 1282, 59, 1210)) (Tree.leaf (4096, 1271, 148, 1198))) (Tree.split (Tree.leaf (4096, 1308, 58, 1216)) (Tree.leaf (4096, 1297, 147, 1204)))) (Tree.leaf (4096, 1301, 104, 1260))) (Tree.leaf (4096, 1280, 250, 1217))) (Tree.split (Tree.split (Tree.split (Tree.split (Tree.leaf (4096, 1334, 57, 1221)) (Tree.leaf (4096, 1323, 146, 1209))) (Tree.leaf (4096, 1353, 104, 1220))) (Tree.leaf (4096, 1353, 102, 1271))) (Tree.leaf (4096, 1332, 248, 1227)))) (Tree.split (Tree.split (Tree.leaf (4096, 1319, 101, 1339)) (Tree.leaf (4096, 1302, 246, 1323))) (Tree.split (Tree.leaf (4096, 1372, 100, 1352)) (Tree.leaf (4096, 1356, 243, 1335))))) (Tree.split (Tree.split (Tree.leaf (4096, 1270, 410, 1205)) (Tree.split (Tree.leaf (4096, 1324, 359, 1218)) (Tree.leaf (4096, 1320, 455, 1212)))) (Tree.split (Tree.split (Tree.leaf (4096, 1293, 357, 1314)) (Tree.leaf (4096, 1288, 453, 1310))) (Tree.split (Tree.leaf (4096, 1347, 355, 1326)) (Tree.leaf (4096, 1342, 451, 1320)))))))

set_option maxHeartbeats 2000000 in
theorem leaf00000000 : checkBox (follow [false, false, false, false, false, false, false, false] rootBox 0) (4096, 1178, 61, 1189) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00000001 : checkBox (follow [false, false, false, false, false, false, false, true] rootBox 0) (4096, 1168, 152, 1178) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00000010 : checkBox (follow [false, false, false, false, false, false, true, false] rootBox 0) (4096, 1204, 61, 1194) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00000011 : checkBox (follow [false, false, false, false, false, false, true, true] rootBox 0) (4096, 1194, 151, 1183) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00000100 : checkBox (follow [false, false, false, false, false, true, false, false] rootBox 0) (4096, 1189, 60, 1241) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00000101 : checkBox (follow [false, false, false, false, false, true, false, true] rootBox 0) (4096, 1177, 150, 1230) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00000110 : checkBox (follow [false, false, false, false, false, true, true, false] rootBox 0) (4096, 1215, 59, 1246) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00000111 : checkBox (follow [false, false, false, false, false, true, true, true] rootBox 0) (4096, 1204, 149, 1235) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00001 : checkBox (follow [false, false, false, false, true] rootBox 0) (4096, 1176, 254, 1197) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00010000 : checkBox (follow [false, false, false, true, false, false, false, false] rootBox 0) (4096, 1230, 60, 1199) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00010001 : checkBox (follow [false, false, false, true, false, false, false, true] rootBox 0) (4096, 1220, 150, 1188) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00010010 : checkBox (follow [false, false, false, true, false, false, true, false] rootBox 0) (4096, 1256, 59, 1205) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00010011 : checkBox (follow [false, false, false, true, false, false, true, true] rootBox 0) (4096, 1245, 149, 1193) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00010100 : checkBox (follow [false, false, false, true, false, true, false, false] rootBox 0) (4096, 1241, 59, 1252) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00010101 : checkBox (follow [false, false, false, true, false, true, false, true] rootBox 0) (4096, 1230, 148, 1241) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00010110 : checkBox (follow [false, false, false, true, false, true, true, false] rootBox 0) (4096, 1268, 58, 1257) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00010111 : checkBox (follow [false, false, false, true, false, true, true, true] rootBox 0) (4096, 1256, 147, 1246) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00011 : checkBox (follow [false, false, false, true, true] rootBox 0) (4096, 1228, 252, 1207) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00100000 : checkBox (follow [false, false, true, false, false, false, false, false] rootBox 0) (4096, 1199, 59, 1292) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00100001 : checkBox (follow [false, false, true, false, false, false, false, true] rootBox 0) (4096, 1188, 148, 1281) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00100010 : checkBox (follow [false, false, true, false, false, false, true, false] rootBox 0) (4096, 1226, 58, 1298) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00100011 : checkBox (follow [false, false, true, false, false, false, true, true] rootBox 0) (4096, 1214, 147, 1287) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00100100 : checkBox (follow [false, false, true, false, false, true, false, false] rootBox 0) (4096, 1211, 57, 1343) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00100101 : checkBox (follow [false, false, true, false, false, true, false, true] rootBox 0) (4096, 1198, 146, 1333) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf0010011 : checkBox (follow [false, false, true, false, false, true, true] rootBox 0) (4096, 1231, 104, 1344) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00101 : checkBox (follow [false, false, true, false, true] rootBox 0) (4096, 1195, 250, 1300) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00110 : checkBox (follow [false, false, true, true, false] rootBox 0) (4096, 1265, 103, 1327) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf00111 : checkBox (follow [false, false, true, true, true] rootBox 0) (4096, 1249, 248, 1312) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf010 : checkBox (follow [false, true, false] rootBox 0) (4096, 1191, 412, 1191) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf0110 : checkBox (follow [false, true, true, false] rootBox 0) (4096, 1183, 410, 1291) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf01110 : checkBox (follow [false, true, true, true, false] rootBox 0) (4096, 1240, 359, 1304) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf01111 : checkBox (follow [false, true, true, true, true] rootBox 0) (4096, 1234, 454, 1299) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10000000 : checkBox (follow [true, false, false, false, false, false, false, false] rootBox 0) (4096, 1282, 59, 1210) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10000001 : checkBox (follow [true, false, false, false, false, false, false, true] rootBox 0) (4096, 1271, 148, 1198) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10000010 : checkBox (follow [true, false, false, false, false, false, true, false] rootBox 0) (4096, 1308, 58, 1216) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10000011 : checkBox (follow [true, false, false, false, false, false, true, true] rootBox 0) (4096, 1297, 147, 1204) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf100001 : checkBox (follow [true, false, false, false, false, true] rootBox 0) (4096, 1301, 104, 1260) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10001 : checkBox (follow [true, false, false, false, true] rootBox 0) (4096, 1280, 250, 1217) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10010000 : checkBox (follow [true, false, false, true, false, false, false, false] rootBox 0) (4096, 1334, 57, 1221) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10010001 : checkBox (follow [true, false, false, true, false, false, false, true] rootBox 0) (4096, 1323, 146, 1209) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf1001001 : checkBox (follow [true, false, false, true, false, false, true] rootBox 0) (4096, 1353, 104, 1220) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf100101 : checkBox (follow [true, false, false, true, false, true] rootBox 0) (4096, 1353, 102, 1271) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10011 : checkBox (follow [true, false, false, true, true] rootBox 0) (4096, 1332, 248, 1227) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10100 : checkBox (follow [true, false, true, false, false] rootBox 0) (4096, 1319, 101, 1339) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10101 : checkBox (follow [true, false, true, false, true] rootBox 0) (4096, 1302, 246, 1323) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10110 : checkBox (follow [true, false, true, true, false] rootBox 0) (4096, 1372, 100, 1352) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf10111 : checkBox (follow [true, false, true, true, true] rootBox 0) (4096, 1356, 243, 1335) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf1100 : checkBox (follow [true, true, false, false] rootBox 0) (4096, 1270, 410, 1205) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf11010 : checkBox (follow [true, true, false, true, false] rootBox 0) (4096, 1324, 359, 1218) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf11011 : checkBox (follow [true, true, false, true, true] rootBox 0) (4096, 1320, 455, 1212) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf11100 : checkBox (follow [true, true, true, false, false] rootBox 0) (4096, 1293, 357, 1314) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf11101 : checkBox (follow [true, true, true, false, true] rootBox 0) (4096, 1288, 453, 1310) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf11110 : checkBox (follow [true, true, true, true, false] rootBox 0) (4096, 1347, 355, 1326) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem leaf11111 : checkBox (follow [true, true, true, true, true] rootBox 0) (4096, 1342, 451, 1320) = true := by decide +kernel

theorem checked : check certificate rootBox 0 = true := by
  simp only [certificate, check, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf00000000, leaf00000001⟩, ⟨leaf00000010, leaf00000011⟩⟩, ⟨⟨leaf00000100, leaf00000101⟩, ⟨leaf00000110, leaf00000111⟩⟩⟩, leaf00001⟩, ⟨⟨⟨⟨leaf00010000, leaf00010001⟩, ⟨leaf00010010, leaf00010011⟩⟩, ⟨⟨leaf00010100, leaf00010101⟩, ⟨leaf00010110, leaf00010111⟩⟩⟩, leaf00011⟩⟩, ⟨⟨⟨⟨⟨leaf00100000, leaf00100001⟩, ⟨leaf00100010, leaf00100011⟩⟩, ⟨⟨leaf00100100, leaf00100101⟩, leaf0010011⟩⟩, leaf00101⟩, ⟨leaf00110, leaf00111⟩⟩⟩, ⟨leaf010, ⟨leaf0110, ⟨leaf01110, leaf01111⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨leaf10000000, leaf10000001⟩, ⟨leaf10000010, leaf10000011⟩⟩, leaf100001⟩, leaf10001⟩, ⟨⟨⟨⟨leaf10010000, leaf10010001⟩, leaf1001001⟩, leaf100101⟩, leaf10011⟩⟩, ⟨⟨leaf10100, leaf10101⟩, ⟨leaf10110, leaf10111⟩⟩⟩, ⟨⟨leaf1100, ⟨leaf11010, leaf11011⟩⟩, ⟨⟨leaf11100, leaf11101⟩, ⟨leaf11110, leaf11111⟩⟩⟩⟩⟩

end ElevenTwenty.ScalarVertexBoxes

#print axioms ElevenTwenty.ScalarVertexBoxes.checked
