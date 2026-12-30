module

public import Simon.FiniteTypes
public import Simon.Language
public import Simon.Single
public import Mathlib.ModelTheory.Types

@[expose] public section

/-!
# Countable categoricity

Smallness of the finite diagrams gives finitely many formula tests
in each arity. This yields the extension property in both directions
between any two countable models of the complete theory.
-/
open FirstOrder FirstOrder.Language
namespace Simon

variable {X Y : Type}

theorem obj_infinite : Infinite (Obj X Y) := by
  apply Infinite.of_injective (fun n : ℕ => Obj.t (X := X) (Y := Y) ((n : ℚ) : G))
  intro a b h
  exact Nat.cast_injective (R := ℚ) (WithTop.coe_injective (Obj.t.inj h))

private theorem empty_match (L : Language.{0,0}) (U M N : Type)
    [L.Structure U] [L.Structure M] [L.Structure N]
    [M ⊨ L.completeTheory U] [N ⊨ L.completeTheory U] :
    Matches L (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  intro φ
  let σ : L.Sentence := φ.relabel (Fin.elim0 : Fin 0 → Empty)
  have h := (realize_iff_of_model_completeTheory U M σ).trans
    (realize_iff_of_model_completeTheory U N σ).symm
  simp only [σ, Sentence.Realize, Formula.realize_relabel] at h
  exact h

namespace Context

theorem categorical (D : Context X Y) :
    letI := D.interpretation
    Cardinal.Categorical.{0,0,0} Cardinal.aleph0 (L.completeTheory (Obj X Y)) := by
  let _ := D.interpretation
  let _ : Nonempty (Obj X Y) := ⟨.t ⊤⟩
  intro M N hM hN
  let _ : Countable M := Cardinal.mk_le_aleph0_iff.mp hM.le
  let _ : Countable N := Cardinal.mk_le_aleph0_iff.mp hN.le
  exact back_forth L M N (empty_match L (Obj X Y) M N)
    (finite_forth L D.diagram D.small (D.formula_iff D.lift) M N)
    (finite_forth L D.diagram D.small (D.formula_iff D.lift) N M)

end Context
end Simon
