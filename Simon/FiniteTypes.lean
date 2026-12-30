module

public import Simon.BackForth
public import Simon.ReductionDefs
public import Mathlib.ModelTheory.ElementaryMaps

@[expose] public section

/-!
# Finitely many diagrams give the extension property

For a fixed finite tuple of variables, each formula determines a subset of
the finite set of diagram colors. Choose one representative for each subset
that occurs. Equivalence to the representative is a sentence of the complete
theory. Thus the truth values of these finitely many representatives isolate
a tuple's type even in a different model.
-/

open FirstOrder FirstOrder.Language

namespace Simon

namespace FiniteTypes

variable {L : Language.{0,0}} {I U M N : Type} [L.Structure U] [L.Structure M] [L.Structure N]

/-- Choose finitely many representatives for equivalence of formulas in U. -/
private theorem representatives (L : Language.{0,0}) {U : Type} [L.Structure U]
    (D : Diagram U) (h : D.Small) (I : Type) [Finite I]
    (pres : ∀ (φ : L.Formula I) {a b : I → U},
      D.rel a b → (φ.Realize a ↔ φ.Realize b)) :
    ∃ (R : Type) (_ : Finite R) (rep : R → L.Formula I),
      ∀ φ : L.Formula I, ∃ r, ∀ a : I → U, φ.Realize a ↔ (rep r).Realize a := by
  obtain ⟨C, hc, color, hcolor⟩ := h I
  let truth := fun (φ : L.Formula I) (t : C) => ∃ a, color a = t ∧ φ.Realize a
  have exact_truth (φ : L.Formula I) (a : I → U) : truth φ (color a) ↔ φ.Realize a := by
    constructor
    · rintro ⟨b, hb, hp⟩
      exact (pres φ (hcolor b a hb)).mp hp
    · exact fun hp => ⟨a, rfl, hp⟩
  let R := {c : C → Prop // ∃ φ, truth φ = c}
  let rep : R → L.Formula I := fun r => r.2.choose
  refine ⟨R, inferInstance, rep, ?_⟩
  intro φ
  let r : R := ⟨truth φ, φ, rfl⟩
  have he : truth (rep r) = truth φ := r.2.choose_spec
  refine ⟨r, fun a => ?_⟩
  rw [← exact_truth, ← exact_truth (rep r), he]

/-- Equivalence for every assignment transfers by universal closure. -/
private theorem transfer [Finite I] [M ⊨ L.completeTheory U] {φ ψ : L.Formula I}
    (h : ∀ a : I → U, φ.Realize a ↔ ψ.Realize a) (b : I → M) :
    φ.Realize b ↔ ψ.Realize b := by
  let σ : L.Sentence := Formula.iAlls I ((φ.iff ψ).relabel Sum.inr)
  have hσ (V : Type) [L.Structure V] :
      V ⊨ σ ↔ ∀ a : I → V, φ.Realize a ↔ ψ.Realize a := by
    simp only [σ, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
      Formula.realize_iff, Sum.elim_comp_inr]
  exact (hσ M).mp ((realize_iff_of_model_completeTheory U M σ).mpr ((hσ U).mpr h)) b

open scoped Classical in
private noncomputable def signs {R : Type} [Finite R] (rep : R → L.Formula I) (a : I → M) :
    L.Formula I :=
  Formula.iInf fun r => if (rep r).Realize a then rep r else (rep r).not

private theorem realize_signs {R : Type} [Finite R] (rep : R → L.Formula I)
    (a : I → M) (b : I → N) :
    (signs rep a).Realize b ↔ ∀ r, (rep r).Realize a ↔ (rep r).Realize b := by
  classical
  rw [signs, Formula.realize_iInf]
  refine forall_congr' fun r => ?_
  by_cases hr : (rep r).Realize a <;> simp [hr]

/-- Quantify the new coordinate and use the type of the old tuple. -/
private theorem extend_one {a : I → M} {b : I → N} (h : Matches L a b) (x : M)
    (φ : L.Formula (Unit ⊕ I)) (hx : φ.Realize (Sum.elim (fun _ : Unit => x) a)) :
    ∃ y : N, φ.Realize (Sum.elim (fun _ : Unit => y) b) := by
  let θ : L.Formula I := Formula.iExs Unit (φ.relabel Sum.swap)
  have hθ (V : Type) [L.Structure V] (c : I → V) :
      θ.Realize c ↔ ∃ y : V, φ.Realize (Sum.elim (fun _ : Unit => y) c) := by
    simp only [θ, Formula.realize_iExs, Formula.realize_relabel]
    have he (d : Unit → V) : Sum.elim c d ∘ Sum.swap = Sum.elim (fun _ : Unit => d ()) c := by
      funext i
      cases i <;> rfl
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨d (), by rwa [he d] at hd⟩
    · rintro ⟨y, hy⟩
      exact ⟨fun _ => y, by rw [he]; exact hy⟩
  exact (hθ N b).mp ((h θ).mp ((hθ M a).mpr ⟨x, hx⟩))

end FiniteTypes

open FiniteTypes

/-- Any matching finite tuples in two models of the complete theory can be
extended by a prescribed element from the first model. -/
theorem finite_forth (L : Language.{0,0}) {U : Type} [L.Structure U] [Nonempty U]
    (D : Diagram U) (h : D.Small)
    (pres : ∀ {I : Type} [Finite I] (φ : L.Formula I) {a b : I → U},
      D.rel a b → (φ.Realize a ↔ φ.Realize b))
    (M N : Type) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ L.completeTheory U] [N ⊨ L.completeTheory U] : Forth L M N := by
  intro I _ a b hab x
  obtain ⟨R, hR, rep, hrep⟩ := representatives L D h (Unit ⊕ I) pres
  let ax := Sum.elim (fun _ : Unit => x) a
  obtain ⟨y, hy⟩ := extend_one hab x (signs rep ax)
    ((realize_signs rep ax ax).mpr fun _ => Iff.rfl)
  let by' := Sum.elim (fun _ : Unit => y) b
  have he := (realize_signs rep ax by').mp hy
  refine ⟨y, fun φ => ?_⟩
  obtain ⟨r, hr⟩ := hrep φ
  exact (transfer hr ax).trans ((he r).trans (transfer hr by').symm)

end Simon
