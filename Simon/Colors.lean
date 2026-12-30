module

public import Simon.ColorsRealize

@[expose] public section

/-!
# Two finite rows for the coloring sort

When the coloring is named in one row, use the other row with that same
coloring. Otherwise choose a common level in one row, thin its partial
colorings on the classes at that level, and apply the extension property.
-/

namespace Simon
open Points
namespace Colors
variable {X Y A B C : Type} {D : Space X Y} {w k : ℕ} {a : X}
  {u v : Frame X Y A B C}

theorem namedRow (hw : rowBound B k ≤ w) (hv : Frame.Full D v)
    (d : Fin (w+1) → Frame X Y A B C)
    (hd : ∀ i, CrossEq D v u (d i)) (j : A)
    (heq : ∀ i l, v.x j = u.x l ↔ v.x j = (d i).x l)
    (hcol : ∀ i l, D.R (v.x j) (u.y l) ↔ D.R (v.x j) ((d i).y l)) :
    ∃ f : Fin k → Fin (w+1), Function.Injective f ∧
      ∃ b, ∀ i, MatchX D (v.x j) u b (d (f i)) := by
  let f := Fin.castLE (large_enough hw)
  refine ⟨f, Fin.castLE_injective _, v.x j,
    fun i => ⟨?_,hcol (f i),heq (f i)⟩⟩
  obtain ⟨l,hl⟩ := hv.lev j
  intro m
  rw [← hl]
  exact (hd (f i)).cmp l m

theorem newRow [Finite A] [Finite B] (hw : rowBound B k ≤ w)
    (hu : Frame.Full D u) (d : Fin (w+1) → Frame X Y A B C)
    (hd : ∀ i, FrameEq D u (d i)) (ha : ∀ j, a ≠ u.x j)
    (ht : ∃ r, ∀ i j, Cmp (D.level a : Level) (u.t j) r ((d i).t j)) :
    ∃ f : Fin k → Fin (w+1), Function.Injective f ∧
      ∃ b, ∀ i, MatchX D a u b (d (f i)) := by
  obtain ⟨r,hr⟩ := ht
  obtain ⟨t,rfl⟩ := rationalLevel D hu (hd 0) (hr 0)
  obtain ⟨f,hf,p,hp⟩ := thinSigns hw (fun i j => label D t ((d i).y j))
    (fun j => D.R a (u.y j)) (fun i => label_consistent D hu (hd i) (hr i))
  exact ⟨f,hf,Colors.realize D (fun i => d (f i)) ha (fun i => hr (f i)) p hp⟩

end Colors
open Colors

variable {X Y A B C : Type} [Finite A] [Finite B] [Finite C] (D : Space X Y)

theorem rowsX {w k : ℕ} (hw : rowBound B k ≤ w) (a : X)
    (d e : Fin (w+1) → Frame X Y A B C)
    (hu : Frame.Full D (d 0)) (hv : Frame.Full D (e 0))
    (hd : ∀ i, CrossEq D (e 0) (d 0) (d i)) (he : ∀ i, CrossEq D (d 0) (e 0) (e i))
    (hcross : ∀ i j k l, (d i).x k = (e j).x l ↔ (d 0).x k = (e 0).x l)
    (hde : ∀ i k l, D.R ((d 0).x k) ((e 0).y l) ↔ D.R ((d 0).x k) ((e i).y l))
    (hed : ∀ i k l, D.R ((e 0).x k) ((d 0).y l) ↔ D.R ((e 0).x k) ((d i).y l)) :
    (∃ f : Fin k → Fin (w+1), Function.Injective f ∧
      ∃ b, ∀ i, MatchX D a (d 0) b (d (f i))) ∨
    (∃ f : Fin k → Fin (w+1), Function.Injective f ∧
      ∃ b, ∀ i, MatchX D a (e 0) b (e (f i))) := by
  by_cases h₁ : ∃ j, a = (d 0).x j
  · obtain ⟨j,rfl⟩ := h₁
    exact Or.inr (namedRow hw hu e he j (fun i l => (hcross 0 i j l).symm)
      (fun i => hde i j))
  by_cases h₂ : ∃ j, a = (e 0).x j
  · obtain ⟨j,rfl⟩ := h₂
    refine Or.inl (namedRow hw hv d hd j ?_ (fun i => hed i j))
    intro i l
    exact ⟨fun h => ((hcross i 0 l j).mpr h.symm).symm,
      fun h => ((hcross i 0 l j).mp h.symm).symm⟩
  rcases rowsT D (D.level a) (d 0) (e 0) d e hd he with ht|ht
  · exact Or.inl (newRow hw hu d (fun i => (hd i).same) (fun j hj => h₁ ⟨j,hj⟩) ht)
  · exact Or.inr (newRow hw hv e (fun i => (he i).same) (fun j hj => h₂ ⟨j,hj⟩) ht)

end Simon
