import certificates.MatchingLog
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace ElevenTwenty.MatchingCorners
open ConditionalMatching MatchingLog

def anchor (i : Fin 16) (err : Bool) : ℕ :=
  if err then ![408,444,644,915,1242,1618,2037,2491,2973,3477,3994,4519,5045,5567,6080,6582] i
  else ![609,765,1094,1498,1952,2452,2992,3568,4177,4819,5488,6186,6908,7654,8423,10000] i

theorem endpoints (i : Fin 16) (right err : Bool) :
    ((terms (i.val+1) (anchor i err) (if right then 1/48 else 0) err).map score).sum<0 := by
  cases err <;> cases right <;> fin_cases i
  · exact from_check corner_0
  · exact from_check corner_2
  · exact from_check corner_4
  · exact from_check corner_6
  · exact from_check corner_8
  · exact from_check corner_10
  · exact from_check corner_12
  · exact from_check corner_14
  · exact from_check corner_16
  · exact from_check corner_18
  · exact from_check corner_20
  · exact from_check corner_22
  · exact from_check corner_24
  · exact from_check corner_26
  · exact from_check corner_28
  · exact from_check corner_30
  · exact from_check corner_1
  · exact from_check corner_3
  · exact from_check corner_5
  · exact from_check corner_7
  · exact from_check corner_9
  · exact from_check corner_11
  · exact from_check corner_13
  · exact from_check corner_15
  · exact from_check corner_17
  · exact from_check corner_19
  · exact from_check corner_21
  · exact from_check corner_23
  · exact from_check corner_25
  · exact from_check corner_27
  · exact from_check corner_29
  · exact from_check corner_31
  · exact from_check corner_32
  · exact from_check corner_34
  · exact from_check corner_36
  · exact from_check corner_38
  · exact from_check corner_40
  · exact from_check corner_42
  · exact from_check corner_44
  · exact from_check corner_46
  · exact from_check corner_48
  · exact from_check corner_50
  · exact from_check corner_52
  · exact from_check corner_54
  · exact from_check corner_56
  · exact from_check corner_58
  · exact from_check corner_60
  · exact from_check corner_62
  · exact from_check corner_33
  · exact from_check corner_35
  · exact from_check corner_37
  · exact from_check corner_39
  · exact from_check corner_41
  · exact from_check corner_43
  · exact from_check corner_45
  · exact from_check corner_47
  · exact from_check corner_49
  · exact from_check corner_51
  · exact from_check corner_53
  · exact from_check corner_55
  · exact from_check corner_57
  · exact from_check corner_59
  · exact from_check corner_61
  · exact from_check corner_63

end ElevenTwenty.MatchingCorners
#print axioms ElevenTwenty.MatchingCorners.endpoints
