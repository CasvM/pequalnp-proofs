import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_lib_25394

namespace PEqualNP.Outside.L_lib_25457

def tbl25457 (v i : ℕ) : ℕ := (([[0,1,2,3],[0,4,5,6],[1,4,7,8],[2,5,7,9],[3,6,8,9]] : List (List ℕ)).getD v []).getD i 0

end PEqualNP.Outside.L_lib_25457

theorem PEqualNP.Outside.L_lib_25457 : (∀ N : ℕ, 60 ≤ N → ¬ ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 4 false rules = true ∧ PEqualNP.UniformTemplate.rightTo N 4 rules = true) := by
  intro N hN
  refine PEqualNP.Outside.L_lib_25394 4 5 10 N PEqualNP.Outside.L_lib_25457.tbl25457 (by norm_num) (by norm_num) ?_ ?_ ?_ (by omega)
  · intro v i hv hi
    interval_cases v <;> interval_cases i <;> decide
  · intro j hj
    interval_cases j <;> decide
  · intro v hv
    interval_cases v <;> decide
