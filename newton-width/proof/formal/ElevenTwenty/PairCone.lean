module
public import ElevenTwenty.PacketBudget
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ElevenTwenty

/-- Reparametrize the two simplicial cones on opposite sides of a midpoint. -/
theorem packetConeSplit (P : ℝ → ℝ → Prop) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (left : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → P (u+v/2) (v/2))
    (right : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → P (u/2) (v+u/2)) : P a b := by
  rcases le_total b a with h | h
  · have hh := left (a-b) (2*b) (by linarith) (by linarith)
    rw [show a-b+2*b/2=a by ring, show 2*b/2=b by ring] at hh
    exact hh
  · have hh := right (2*a) (b-a) (by linarith) (by linarith)
    rw [show 2*a/2=a by ring, show b-a+a=b by ring] at hh
    exact hh

/-- Difference of the cubed two-slot norm inequality after clearing 4^3. -/
def pairPacketDifference (a b c d : ℝ) : ℝ :=
  64*1331*(a^3+b^3+c^3+d^3)^2 - 1000*((4*a^2+2*b^2+2*d^2)^3 +
    (a^2+2*b^2+c^2)^3 + (a^2+c^2+2*d^2)^3)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- Exact unrestricted polynomial certificate for the two-slot matrix. -/
theorem pairPacketDifference_nonneg (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ pairPacketDifference a b c d := by
  apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference xx yy c d) a b ha hb
  · intro u1 v1 hu1 hv1
    apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (xx+v1/2) (v1/2) yy d) u1 c hu1 hc
    · intro u2 v2 hu2 hv2
      apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((xx+v2/2)+v1/2) (v1/2) (v2/2) yy) u2 d hu2 hd
      · intro u3 v3 hu3 hv3
        apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((xx+v3/2)+v2/2)+yy/2) (yy/2) (v2/2) (v3/2)) u3 v1 hu3 hv1
        · intro u4 v4 hu4 hv4
          unfold pairPacketDifference
          ring_nf
          positivity
        · intro u4 v4 hu4 hv4
          apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((((u4/2)+v3/2)+yy/2)+(xx+u4/2)/2) ((xx+u4/2)/2) (yy/2) (v3/2)) v4 v2 hv4 hv2
          · intro u5 v5 hu5 hv5
            apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((((u4/2)+yy/2)+(v5/2)/2)+((xx+v5/2)+u4/2)/2) (((xx+v5/2)+u4/2)/2) ((v5/2)/2) (yy/2)) u5 v3 hu5 hv3
            · intro u6 v6 hu6 hv6
              unfold pairPacketDifference
              ring_nf
              positivity
            · intro u6 v6 hu6 hv6
              apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((((xx/2)+(yy+u6/2)/2)+(v5/2)/2)+(((u6/2)+v5/2)+xx/2)/2) ((((u6/2)+v5/2)+xx/2)/2) ((v5/2)/2) ((yy+u6/2)/2)) u4 v6 hu4 hv6
              · intro u7 v7 hu7 hv7
                unfold pairPacketDifference
                ring_nf
                positivity
              · intro u7 v7 hu7 hv7
                apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((((u7/2)/2)+((yy+u7/2)+u6/2)/2)+(xx/2)/2)+(((u6/2)+xx/2)+(u7/2)/2)/2) ((((u6/2)+xx/2)+(u7/2)/2)/2) ((xx/2)/2) (((yy+u7/2)+u6/2)/2)) v5 v7 hv5 hv7
                · intro u8 v8 hu8 hv8
                  unfold pairPacketDifference
                  ring_nf
                  positivity
                · intro u8 v8 hu8 hv8
                  unfold pairPacketDifference
                  ring_nf
                  positivity
          · intro u5 v5 hu5 hv5
            unfold pairPacketDifference
            ring_nf
            positivity
      · intro u3 v3 hu3 hv3
        apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((u3/2)+v2/2)+xx/2) (xx/2) (v2/2) (yy+u3/2)) v1 v3 hv1 hv3
        · intro u9 v9 hu9 hv9
          apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((u3/2)+xx/2)+(u9+yy/2)/2) ((u9+yy/2)/2) (xx/2) ((yy/2)+u3/2)) v2 v9 hv2 hv9
          · intro u10 v10 hu10 hv10
            apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((xx/2)+(u10+v10/2)/2)+(yy+(v10/2)/2)/2) ((yy+(v10/2)/2)/2) ((u10+v10/2)/2) (((v10/2)/2)+xx/2)) u3 u9 hu3 hu9
            · intro u11 v11 hu11 hv11
              unfold pairPacketDifference
              ring_nf
              positivity
            · intro u11 v11 hu11 hv11
              apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((((u11/2)/2)+(yy+v10/2)/2)+((xx+u11/2)+(v10/2)/2)/2) (((xx+u11/2)+(v10/2)/2)/2) ((yy+v10/2)/2) (((v10/2)/2)+(u11/2)/2)) v11 u10 hv11 hu10
              · intro u12 v12 hu12 hv12
                apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((((u11/2)/2)+((v12/2)+yy/2)/2)+(((xx+v12/2)+u11/2)+(yy/2)/2)/2) ((((xx+v12/2)+u11/2)+(yy/2)/2)/2) (((v12/2)+yy/2)/2) (((yy/2)/2)+(u11/2)/2)) u12 v10 hu12 hv10
                · intro u13 v13 hu13 hv13
                  unfold pairPacketDifference
                  ring_nf
                  positivity
                · intro u13 v13 hu13 hv13
                  unfold pairPacketDifference
                  ring_nf
                  positivity
              · intro u12 v12 hu12 hv12
                unfold pairPacketDifference
                ring_nf
                positivity
          · intro u10 v10 hu10 hv10
            apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((xx/2)+(u10/2)/2)+(yy+(v10+u10/2)/2)/2) ((yy+(v10+u10/2)/2)/2) ((u10/2)/2) (((v10+u10/2)/2)+xx/2)) u3 u9 hu3 hu9
            · intro u14 v14 hu14 hv14
              unfold pairPacketDifference
              ring_nf
              positivity
            · intro u14 v14 hu14 hv14
              apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((((u14/2)/2)+(u10/2)/2)+((xx+u14/2)+(yy+u10/2)/2)/2) (((xx+u14/2)+(yy+u10/2)/2)/2) ((u10/2)/2) (((yy+u10/2)/2)+(u14/2)/2)) v14 v10 hv14 hv10
              · intro u15 v15 hu15 hv15
                apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((((u14/2)/2)+(yy/2)/2)+(((xx+v15/2)+u14/2)+((v15/2)+yy/2)/2)/2) ((((xx+v15/2)+u14/2)+((v15/2)+yy/2)/2)/2) ((yy/2)/2) ((((v15/2)+yy/2)/2)+(u14/2)/2)) u15 u10 hu15 hu10
                · intro u16 v16 hu16 hv16
                  unfold pairPacketDifference
                  ring_nf
                  positivity
                · intro u16 v16 hu16 hv16
                  apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((((u14/2)/2)+((xx+u16/2)/2)/2)+((((u16/2)+yy/2)+u14/2)+((yy/2)+(xx+u16/2)/2)/2)/2) (((((u16/2)+yy/2)+u14/2)+((yy/2)+(xx+u16/2)/2)/2)/2) (((xx+u16/2)/2)/2) ((((yy/2)+(xx+u16/2)/2)/2)+(u14/2)/2)) v16 v15 hv16 hv15
                  · intro u17 v17 hu17 hv17
                    unfold pairPacketDifference
                    ring_nf
                    positivity
                  · intro u17 v17 hu17 hv17
                    unfold pairPacketDifference
                    ring_nf
                    positivity
              · intro u15 v15 hu15 hv15
                unfold pairPacketDifference
                ring_nf
                positivity
        · intro u9 v9 hu9 hv9
          apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((u3/2)+xx/2)+(u9/2)/2) ((u9/2)/2) (xx/2) ((yy+u9/2)+u3/2)) v2 v9 hv2 hv9
          · intro u18 v18 hu18 hv18
            apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((u3/2)+(yy+v18/2)/2)+(xx/2)/2) ((xx/2)/2) ((yy+v18/2)/2) (((v18/2)+xx/2)+u3/2)) u9 u18 hu9 hu18
            · intro u19 v19 hu19 hv19
              unfold pairPacketDifference
              ring_nf
              positivity
            · intro u19 v19 hu19 hv19
              unfold pairPacketDifference
              ring_nf
              positivity
          · intro u18 v18 hu18 hv18
            unfold pairPacketDifference
            ring_nf
            positivity
    · intro u2 v2 hu2 hv2
      apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((u2/2)+v1/2) (v1/2) (xx+u2/2) yy) v2 d hv2 hd
      · intro u20 v20 hu20 hv20
        apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((u2/2)+xx/2) (xx/2) ((yy+v20/2)+u2/2) (v20/2)) v1 u20 hv1 hu20
        · intro u21 v21 hu21 hv21
          apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((u2/2)+(xx+v21/2)/2) ((xx+v21/2)/2) (((v21/2)+yy/2)+u2/2) (yy/2)) u21 v20 hu21 hv20
          · intro u22 v22 hu22 hv22
            unfold pairPacketDifference
            ring_nf
            positivity
          · intro u22 v22 hu22 hv22
            unfold pairPacketDifference
            ring_nf
            positivity
        · intro u21 v21 hu21 hv21
          unfold pairPacketDifference
          ring_nf
          positivity
      · intro u20 v20 hu20 hv20
        apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((xx/2)+v1/2) (v1/2) ((u20/2)+xx/2) (yy+u20/2)) u2 v20 hu2 hv20
        · intro u23 v23 hu23 hv23
          apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((u23+v23/2)/2)+xx/2) (xx/2) ((yy/2)+(u23+v23/2)/2) ((v23/2)+yy/2)) v1 u20 hv1 hu20
          · intro u24 v24 hu24 hv24
            apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((u23+yy/2)/2)+(xx+v24/2)/2) ((xx+v24/2)/2) (((v24/2)/2)+(u23+yy/2)/2) ((yy/2)+(v24/2)/2)) u24 v23 hu24 hv23
            · intro u25 v25 hu25 hv25
              unfold pairPacketDifference
              ring_nf
              positivity
            · intro u25 v25 hu25 hv25
              unfold pairPacketDifference
              ring_nf
              positivity
          · intro u24 v24 hu24 hv24
            unfold pairPacketDifference
            ring_nf
            positivity
        · intro u23 v23 hu23 hv23
          apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((u23/2)/2)+xx/2) (xx/2) ((u20/2)+(u23/2)/2) ((yy+u23/2)+u20/2)) v1 v23 hv1 hv23
          · intro u26 v26 hu26 hv26
            apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((u23/2)/2)+(xx+v26/2)/2) ((xx+v26/2)/2) ((yy/2)+(u23/2)/2) (((v26/2)+u23/2)+yy/2)) u26 u20 hu26 hu20
            · intro u27 v27 hu27 hv27
              apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (((xx/2)/2)+((yy+v27/2)+v26/2)/2) (((yy+v27/2)+v26/2)/2) (((v27/2)/2)+(xx/2)/2) (((v26/2)+xx/2)+(v27/2)/2)) u23 u27 hu23 hu27
              · intro u28 v28 hu28 hv28
                unfold pairPacketDifference
                ring_nf
                positivity
              · intro u28 v28 hu28 hv28
                unfold pairPacketDifference
                ring_nf
                positivity
            · intro u27 v27 hu27 hv27
              unfold pairPacketDifference
              ring_nf
              positivity
          · intro u26 v26 hu26 hv26
            unfold pairPacketDifference
            ring_nf
            positivity
  · intro u1 v1 hu1 hv1
    apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (u1/2) (xx+u1/2) yy d) v1 c hv1 hc
    · intro u29 v29 hu29 hv29
      apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (u1/2) ((xx+v29/2)+u1/2) (v29/2) yy) u29 d hu29 hd
      · intro u30 v30 hu30 hv30
        unfold pairPacketDifference
        ring_nf
        positivity
      · intro u30 v30 hu30 hv30
        apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (xx/2) (((u30/2)+v29/2)+xx/2) (v29/2) (yy+u30/2)) u1 v30 hu1 hv30
        · intro u31 v31 hu31 hv31
          unfold pairPacketDifference
          ring_nf
          positivity
        · intro u31 v31 hu31 hv31
          apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((u31/2)/2) (((u30/2)+xx/2)+(u31/2)/2) (xx/2) ((yy+u31/2)+u30/2)) v29 v31 hv29 hv31
          · intro u32 v32 hu32 hv32
            unfold pairPacketDifference
            ring_nf
            positivity
          · intro u32 v32 hu32 hv32
            unfold pairPacketDifference
            ring_nf
            positivity
    · intro u29 v29 hu29 hv29
      apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (u1/2) ((u29/2)+u1/2) (xx+u29/2) yy) v29 d hv29 hd
      · intro u33 v33 hu33 hv33
        apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (xx/2) ((u29/2)+xx/2) ((yy+v33/2)+u29/2) (v33/2)) u1 u33 hu1 hu33
        · intro u34 v34 hu34 hv34
          apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((xx+v34/2)/2) ((u29/2)+(xx+v34/2)/2) (((v34/2)+yy/2)+u29/2) (yy/2)) u34 v33 hu34 hv33
          · intro u35 v35 hu35 hv35
            unfold pairPacketDifference
            ring_nf
            positivity
          · intro u35 v35 hu35 hv35
            unfold pairPacketDifference
            ring_nf
            positivity
        · intro u34 v34 hu34 hv34
          unfold pairPacketDifference
          ring_nf
          positivity
      · intro u33 v33 hu33 hv33
        apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference (xx/2) ((u29/2)+xx/2) ((u33/2)+u29/2) (yy+u33/2)) u1 v33 hu1 hv33
        · intro u36 v36 hu36 hv36
          apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((xx+v36/2)/2) ((u29/2)+(xx+v36/2)/2) ((yy/2)+u29/2) ((v36/2)+yy/2)) u36 u33 hu36 hu33
          · intro u37 v37 hu37 hv37
            unfold pairPacketDifference
            ring_nf
            positivity
          · intro u37 v37 hu37 hv37
            unfold pairPacketDifference
            ring_nf
            positivity
        · intro u36 v36 hu36 hv36
          apply packetConeSplit (fun xx yy => 0 ≤ pairPacketDifference ((u36/2)/2) ((xx/2)+(u36/2)/2) ((u33/2)+xx/2) ((yy+u36/2)+u33/2)) u29 v36 hu29 hv36
          · intro u38 v38 hu38 hv38
            unfold pairPacketDifference
            ring_nf
            positivity
          · intro u38 v38 hu38 hv38
            unfold pairPacketDifference
            ring_nf
            positivity

end ElevenTwenty
