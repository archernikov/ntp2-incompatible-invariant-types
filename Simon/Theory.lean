module

public import Simon.Statement

@[expose] public section

/-!
# The finite obstruction rules out TP₂ throughout the complete theory

The finite test for a rectangle is expressed by a sentence. The variables
for its entries are universally quantified, and each path or row test
quantifies a separate witness. Transfer this sentence to any model of the
complete theory and apply it to an initial rectangle of an infinite array.
-/

open FirstOrder FirstOrder.Language

namespace Simon

namespace ArraySentence

variable {L : Language.{0,0}} {n m r w : ℕ} {I : Type} [Finite I]

/-- One variable for each coordinate of each parameter tuple. -/
abbrev Cells (r w m : ℕ) := Fin r × Fin w × Fin m

/-- The instances on a finite list of positions have a common witness. -/
noncomputable def joint (φ : L.Formula (Fin n ⊕ Fin m))
    (row : I → Fin r) (column : I → Fin w) : L.Formula (Cells r w m) :=
  Formula.iExs (Fin n) (Formula.iInf fun i =>
    φ.relabel (Sum.elim Sum.inr (fun l => Sum.inl (row i, column i, l))))

theorem realize_joint {M : Type*} [L.Structure M] (φ : L.Formula (Fin n ⊕ Fin m))
    (row : I → Fin r) (column : I → Fin w) (d : Cells r w m → M) :
    (joint φ row column).Realize d ↔
      ∃ z, ∀ i, φ.Realize (Sum.elim z (fun l => d (row i, column i, l))) := by
  simp only [joint, Formula.realize_iExs, Formula.realize_iInf, Formula.realize_relabel]
  refine exists_congr fun z => forall_congr' fun i => ?_
  have he : (Sum.elim d z) ∘ (Sum.elim Sum.inr (fun l => Sum.inl (row i, column i, l))) =
      Sum.elim z (fun l => d (row i, column i, l)) := by
    funext j
    cases j <;> rfl
  rw [he]

/-- For these dimensions, consistency on every transversal implies joint
realizability at some k distinct positions of one row. -/
noncomputable def test (φ : L.Formula (Fin n ⊕ Fin m)) (k r w : ℕ) : L.Sentence :=
  let paths : L.Formula (Cells r w m) :=
    Formula.iInf fun f : Fin r → Fin w => joint φ id f
  let row : L.Formula (Cells r w m) :=
    Formula.iSup fun i : Fin r =>
      Formula.iSup fun g : Fin k ↪ Fin w => joint φ (fun _ => i) g
  Formula.iAlls (Cells r w m) ((paths.imp row).relabel Sum.inr)

theorem realize_test (M : Type*) [L.Structure M] (φ : L.Formula (Fin n ⊕ Fin m))
    (k r w : ℕ) : M ⊨ test φ k r w ↔
    ∀ d : Fin r → Fin w → Fin m → M,
      (∀ f : Fin r → Fin w, ∃ z, ∀ i, φ.Realize (Sum.elim z (d i (f i)))) →
        ∃ i, ∃ g : Fin k → Fin w, Function.Injective g ∧
          ∃ z, ∀ j, φ.Realize (Sum.elim z (d i (g j))) := by
  simp only [test, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel,
    Formula.realize_imp, Formula.realize_iInf, Formula.realize_iSup, realize_joint,
    Function.comp_apply, Sum.elim_inr, id_eq]
  constructor
  · intro h d paths
    obtain ⟨i, g, hg⟩ := h (fun p => d p.1 p.2.1 p.2.2) paths
    exact ⟨i, g, g.injective, hg⟩
  · intro h d paths
    obtain ⟨i, g, hg, hz⟩ := h (fun i j l => d (i, j, l)) paths
    exact ⟨i, ⟨g, hg⟩, hz⟩

end ArraySentence

open ArraySentence

/-- The same finite dimensions work simultaneously in all models of the theory. -/
theorem theory_noTP2_bound (L : Language.{0,0}) {M : Type} [L.Structure M]
    (h : NoTP2 L M) (n m k : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) :
    ∃ r w : ℕ, ∀ (N : Type*) [L.Structure N] [N ⊨ L.completeTheory M],
      N ⊨ test φ k r w := by
  obtain ⟨r, w, hw⟩ := h n m k φ
  refine ⟨r, w, fun N _ _ => ?_⟩
  exact (realize_iff_of_model_completeTheory M N _).mpr ((realize_test M φ k r w).mpr hw)

/-- No infinite array can have both consistency along paths and k-inconsistent rows
in any model of the complete theory. It suffices to assume finite consistency
along paths. -/
theorem theory_noTP2 (L : Language.{0,0}) {M : Type} [L.Structure M] [Nonempty M]
    (h : NoTP2 L M) (N : Type*) [L.Structure N] [Nonempty N] [N ⊨ L.completeTheory M]
    (n m k : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (d : ℕ → ℕ → Fin m → N)
    (paths : ∀ f : ℕ → ℕ, ∀ r : ℕ, ∃ z, ∀ i < r, φ.Realize (Sum.elim z (d i (f i)))) :
    ∃ i, ∃ g : Fin k → ℕ, Function.Injective g ∧
      ∃ z, ∀ j, φ.Realize (Sum.elim z (d i (g j))) := by
  obtain ⟨r, w, hw⟩ := theory_noTP2_bound L h n m k φ
  have finitePaths : ∀ f : Fin r → Fin w, ∃ z, ∀ i : Fin r,
      φ.Realize (Sum.elim z (d i.val (f i).val)) := by
    intro f
    let F := fun i : ℕ => if hi : i < r then (f ⟨i, hi⟩).val else 0
    obtain ⟨z, hz⟩ := paths F r
    refine ⟨z, fun i => ?_⟩
    simpa only [F, dite_eq_left i.isLt] using hz i.val i.isLt
  obtain ⟨i, g, hg, hz⟩ := (realize_test N φ k r w).mp (hw N)
    (fun i j => d i.val j.val) finitePaths
  exact ⟨i.val, Fin.val ∘ g, Fin.val_injective.comp hg, hz⟩

end Simon
