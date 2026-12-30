module

public import Simon.ReductionPair

@[expose] public section

/-!
# Finite reduction of TP₂ to single elements

For tuples of length n we use a row index with 2^n elements. At a successor
step, split it into two copies of the previous index. Apply induction first
with the entire second group of rows as parameters and then with the retained
entries of the selected first row as parameters. This gives two rows to which
the hypothesis on singletons applies.
-/

namespace Simon.Diagram

variable {U T R : Type} {D : Diagram U} {n : ℕ}

/-- The assertion before thinning. Only arrays already homogeneous under
replacement of a single entry in any row are tested. -/
def Step (D : Diagram U) (R : Type) (n : ℕ) : Prop :=
  ∀ {T : Type} (B : Bundle U T) (k : ℕ), ∃ w : ℕ,
    ∀ (d : R → Fin (w+1) → T), D.Uniform B d → ∀ z : Fin n → U,
      ∃ i, D.Retain B z (d i 0) (d i) k

private theorem step_zero (D : Diagram U) : D.Step Unit 0 := by
  intro T B k
  refine ⟨k, ?_⟩
  intro d hd z
  refine ⟨(), Fin.castSucc, Fin.castSucc_injective k, z, fun i => ?_⟩
  apply hd () i.castSucc 0
  rintro (⟨u, _⟩ | b)
  · exact Fin.elim0 u
  · exact Or.inl ⟨b, rfl, rfl⟩

theorem Step.succ [Finite R] (ih : D.Step R n) (hl : D.Lift) (hs : D.Single) :
    D.Step (R ⊕ R) (n+1) := by
  intro T B k
  obtain ⟨m,hm⟩ := twin hl hs B n k
  let C := B.power (Fin (m+1))
  obtain ⟨v, hv⟩ := ih (B.prod C) (m+1)
  let E := B.power (R × Fin (v+1))
  obtain ⟨w, hw⟩ := ih (B.prod E) (m+1)
  refine ⟨max w v, ?_⟩
  intro d hd z
  let l := Fin.castLE (Nat.succ_le_succ (le_max_left w v))
  let r := Fin.castLE (Nat.succ_le_succ (le_max_right w v))
  have hl' : Function.Injective l :=
    Fin.castLE_injective (Nat.succ_le_succ (le_max_left w v))
  have hr' : Function.Injective r :=
    Fin.castLE_injective (Nat.succ_le_succ (le_max_right w v))
  let right := fun p : R × Fin (v+1) => d (.inr p.1) (r p.2)
  -- Retain m+1 entries of a row in the first group, with the whole second group fixed.
  have H₁ := hd.decorate Sum.inl Sum.inl_injective (fun _ => l) E right
    (fun p => ⟨.inr p.1.1, (fun _ h => by cases h), r p.1.2, p.2, rfl⟩)
  obtain ⟨i, f, hf, a', h₁⟩ := hw _ H₁ (Fin.tail z)
  let left := fun j => d (.inl i) (l (f j))
  -- Now use the retained entries as the fixed parameters for the other group.
  have H₂ := hd.decorate Sum.inr Sum.inr_injective (fun _ => r) C left
    (fun p => ⟨.inl i, (fun _ h => by cases h), l (f p.1), p.2, rfl⟩)
  obtain ⟨j, g, hg, a'', h₂⟩ := hv _ H₂ a'
  let last := fun s => d (.inr j) (r (g s))
  -- Each pair of retained positions has the original joint diagram over the new tail.
  let P := (vec U n).prod (B.prod B)
  have hpair : ∀ s t, D.rel (P.get (a'', left s, last t))
      (P.get (Fin.tail z, d (.inl i) 0, d (.inr j) 0)) := by
    intro s t
    apply D.trans (y := P.get (a', left s, d (.inr j) 0))
    · apply select (h₂ t)
      rintro (u | (u | u))
      · exact ⟨Sum.inl u, rfl, rfl⟩
      · exact ⟨Sum.inr (Sum.inr (s, u)), rfl, rfl⟩
      · exact ⟨Sum.inr (Sum.inl u), rfl, rfl⟩
    · apply select (h₁ s)
      rintro (u | (u | u))
      · exact ⟨Sum.inl u, rfl, rfl⟩
      · exact ⟨Sum.inr (Sum.inl u), rfl, rfl⟩
      · exact ⟨Sum.inr (Sum.inr ((j, 0), u)), rfl, rfl⟩
  rcases hm left last z a'' _ _ hpair with ⟨u, hu, hz⟩ | ⟨u, hu, hz⟩
  · exact ⟨.inl i, l ∘ f ∘ u, hl'.comp (hf.comp hu), hz⟩
  · exact ⟨.inr j, r ∘ g ∘ u, hr'.comp (hg.comp hu), hz⟩

private theorem steps (hl : D.Lift) (hs : D.Small) (ha : D.Single) (n : ℕ) :
    ∃ R : Type, Finite R ∧ D.Thin R ∧ D.Step R n := by
  induction n with
  | zero => exact ⟨Unit, inferInstance, hs.thin_unit, step_zero D⟩
  | succ n ih =>
    obtain ⟨R, hR, ht, hi⟩ := ih
    exact ⟨R ⊕ R, inferInstance, ht.sum ht, hi.succ hl ha⟩

/-- For each finite arity and each k, some finite size is impossible for a TP₂
array. This applies to every predicate preserved by equality of diagrams. -/
theorem ntp2 (hl : D.Lift) (hs : D.Small) (ha : D.Single) (B : Bundle U T) (n : ℕ)
    (P : (Fin n → U) → T → Prop)
    (hP : ∀ z d z' d',
      D.rel ((((Bundle.one U).power (Fin n)).prod B).get (z, d))
        ((((Bundle.one U).power (Fin n)).prod B).get (z', d')) → P z d → P z' d')
    (k : ℕ) :
    ∃ r w : ℕ, ∀ d : Fin r → Fin w → T,
      (∀ f : Fin r → Fin w, ∃ z, ∀ i, P z (d i (f i))) →
      ∃ i, ∃ g : Fin k → Fin w, Function.Injective g ∧ ∃ z, ∀ j, P z (d i (g j)) := by
  obtain ⟨R, hR, ht, hi⟩ := steps hl hs ha n
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin R
  obtain ⟨m, hm⟩ := hi B k
  obtain ⟨w, hw⟩ := ht B m
  refine ⟨r, w+1, ?_⟩
  intro d paths
  obtain ⟨f,hf,hu⟩ := hw (fun i => d (e i))
  obtain ⟨z, hz⟩ := paths (fun i => f (e.symm i) 0)
  obtain ⟨i,g,hg,z',hz'⟩ := hm _ hu z
  refine ⟨e i, f i ∘ g, (hf i).comp hg, z', fun j => ?_⟩
  apply hP _ _ _ _ (D.symm (hz' j))
  simpa only [e.symm_apply_apply] using hz (e i)

end Simon.Diagram
