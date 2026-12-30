module

public import Simon.ReductionGrid

@[expose] public section

/-!
# The two selected rows

The induction on tuple length first fixes all but the head of the tuple.
Both rows then have a constant joint diagram over this new tail. Extending the
finite partial isomorphism transfers the old head to the new first pair.
-/

namespace Simon.Diagram

variable {U T W : Type} {D : Diagram U} {n k : ℕ}

abbrev vec (U : Type) (n : ℕ) := (Bundle.one U).power (Fin n)

/-- Realize the diagram over the target entry simultaneously at k positions. -/
def Retain (D : Diagram U) (B : Bundle U T) (z : Fin n → U) (p : T) (d : W → T)
    (k : ℕ) : Prop :=
  ∃ f : Fin k → W, Function.Injective f ∧ ∃ z' : Fin n → U, ∀ i,
    D.rel (((vec U n).prod B).get (z', d (f i))) (((vec U n).prod B).get (z, p))

private theorem combine (B : Bundle U T) (z : Fin (n+1) → U) (a : Fin n → U)
    (b : U) (p : T) (d : W → T) (w : W)
    (h₀ : D.rel (((Bundle.one U).prod ((vec U n).prod B)).get (b, a, d w))
      (((Bundle.one U).prod ((vec U n).prod B)).get (z 0, Fin.tail z, p)))
    (h : ∃ f : Fin k → W, Function.Injective f ∧ ∃ b' : U, ∀ i,
      D.rel (((Bundle.one U).prod ((vec U n).prod B)).get (b', a, d (f i)))
        (((Bundle.one U).prod ((vec U n).prod B)).get (b, a, d w))) :
    D.Retain B z p d k := by
  obtain ⟨f,hf,b',hb'⟩ := h
  refine ⟨f, hf, Fin.cons b' a, fun i => ?_⟩
  apply select (D.trans (hb' i) h₀)
  rintro (⟨j, u⟩ | t)
  · cases j using Fin.cases with
    | zero => exact ⟨Sum.inl (), rfl, rfl⟩
    | succ j => exact ⟨Sum.inr (Sum.inl (j, ())), rfl, rfl⟩
  · exact ⟨Sum.inr (Sum.inr t), rfl, rfl⟩

theorem twin (hl : D.Lift) (hs : D.Single) (B : Bundle U T) (n k : ℕ) :
    ∃ w : ℕ, ∀ (d e : Fin (w+1) → T) (z : Fin (n+1) → U) (a : Fin n → U) (p q : T),
      (∀ i j, D.rel (((vec U n).prod (B.prod B)).get (a, d i, e j))
        (((vec U n).prod (B.prod B)).get (Fin.tail z, p, q))) →
      D.Retain B z p d k ∨ D.Retain B z q e k := by
  let A := vec U n
  let C := A.prod B
  obtain ⟨w, hw⟩ := hs C k
  refine ⟨w, ?_⟩
  intro d e z a p q h
  obtain ⟨b,hb⟩ := hl (D.symm (h 0 0)) (z 0)
  have hu : ∀ i j, D.rel ((C.prod C).get ((a, d i), (a, e j)))
      ((C.prod C).get ((a, d 0), (a, e 0))) := by
    intro i j
    apply select (D.trans (h i j) (D.symm (h 0 0)))
    rintro ((u | u) | (u | u))
    · exact ⟨Sum.inl u, rfl, rfl⟩
    · exact ⟨Sum.inr (Sum.inl u), rfl, rfl⟩
    · exact ⟨Sum.inl u, rfl, rfl⟩
    · exact ⟨Sum.inr (Sum.inr u), rfl, rfl⟩
  rcases hw (fun i => (a, d i)) (fun j => (a, e j)) b hu with hd | he
  · left
    refine combine B z a b p d 0 ?_ hd
    apply select hb
    rintro (u | (u | u))
    · exact ⟨Sum.inl u, rfl, rfl⟩
    · exact ⟨Sum.inr (Sum.inl u), rfl, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl u)), rfl, rfl⟩
  · right
    refine combine B z a b q e 0 ?_ he
    apply select hb
    rintro (u | (u | u))
    · exact ⟨Sum.inl u, rfl, rfl⟩
    · exact ⟨Sum.inr (Sum.inl u), rfl, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr u)), rfl, rfl⟩

end Simon.Diagram
