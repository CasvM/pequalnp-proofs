import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144867_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩], 9⟩

lemma key : ∀ a b c d e f : Bool, C0.eval [a, b, c, d, e, f] =
    (18446744073620073130 : ℕ).testBit
      ((if a = true then 1 else 0) + (if b = true then 2 else 0) + (if c = true then 4 else 0) +
       (if d = true then 8 else 0) + (if e = true then 16 else 0) +
       (if f = true then 32 else 0)) := by
  decide

end PEqualNP.Outside.L_meta_144867_aux

theorem PEqualNP.Outside.L_meta_144867 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073620073130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_144867_aux.C0, ?_, by decide, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_144867_aux.C0] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · intro x
    have h := PEqualNP.Outside.L_meta_144867_aux.key (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    have hl : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := rfl
    rw [hl, h]
    congr 1
    simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_succ]
    ring_nf
