module

public import Simon.ColorsAPI
public import Simon.ColorsLevel
public import Simon.ColorsThin

@[expose] public section

/-!
# Matching a new coloring on a family of frames

At a fixed level, the relevant labels are classes of points. Represent
each class by its membership predicate. A common assignment on these
labels determines all the desired signs. The extension property also
lets us avoid every named coloring in the family.
-/

noncomputable section
namespace Simon
open Points
namespace Colors

variable {X Y A B C I : Type} (D : Space X Y) {a : X}
  {u v : Frame X Y A B C} {t : ℚ}

def label (t : ℚ) (y z : Y) : Prop := (t : Level) ≤ D.v y z

theorem label_eq (t : ℚ) (y z : Y) :
    label D t y = label D t z ↔ (t : Level) ≤ D.v y z := by
  constructor
  · intro h
    change label D t y z
    rw [h]
    simp only [label, (D.top z z).mpr rfl, le_top]
  · intro h
    funext b
    apply propext
    exact ⟨fun hy => (le_min (by rwa [D.symm z y]) hy).trans (D.ultra z y b),
      fun hz => (le_min h hz).trans (D.ultra y z b)⟩

theorem rationalLevel {r : Level} (hu : Frame.Full D u) (_he : FrameEq D u v)
    (hc : ∀ j, Cmp (D.level a : Level) (u.t j) r (v.t j)) :
    ∃ t : ℚ, r = ↑t := by
  cases r using WithTop.recTopCoe with
  | coe t => exact ⟨t,rfl⟩
  | top =>
    obtain ⟨i,hi⟩ := hu.top
    have hle := (hc i).2.mpr le_top
    rw [hi] at hle
    exact ((WithTop.coe_lt_top _).not_ge hle).elim

theorem label_consistent (hu : Frame.Full D u) (he : FrameEq D u v)
    (hc : ∀ j, Cmp (D.level a : Level) (u.t j) (t : Level) (v.t j))
    (i j : B) (h : label D t (v.y i) = label D t (v.y j)) :
    D.R a (u.y i) ↔ D.R a (u.y j) := by
  obtain ⟨l,hl⟩ := hu.val i j
  apply D.color
  rw [← hl, (hc l).1, (he.val _ _ _).mp hl]
  exact (label_eq D _ _ _).mp h

theorem realize [Finite A] [Finite B] [Finite I] (d : I → Frame X Y A B C)
    (ha : ∀ j, a ≠ u.x j)
    (hc : ∀ i j, Cmp (D.level a : Level) (u.t j) (t : Level) ((d i).t j))
    (p : (Y → Prop) → Prop)
    (hp : ∀ i j, p (label D t ((d i).y j)) ↔ D.R a (u.y j)) :
    ∃ b, ∀ i, MatchX D a u b (d i) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite I
  let U := Finset.univ.image (fun z : I × A => (d z.1).x z.2)
  let V := Finset.univ.image (fun z : I × B => (d z.1).y z.2)
  have hU : ∀ i j, (d i).x j ∈ U :=
    fun i j => Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  have hV : ∀ i j, (d i).y j ∈ V :=
    fun i j => Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  obtain ⟨b,hb,ht,hr⟩ := D.freshX t U V (fun y => p (label D t y))
    (fun y _ z _ h => by rw [(label_eq D _ _ _).mpr h])
  refine ⟨b,fun i => ⟨?_,?_,?_⟩⟩
  · rw [ht]
    exact hc i
  · exact fun j => (hp i j).symm.trans (hr _ (hV i j)).symm
  · exact fun j => iff_of_false (ha j) (fun hj => hb (hj.symm ▸ hU i j))

end Colors
open Colors

variable {X Y A B C : Type} [Finite A] [Finite B] [Finite C] (D : Space X Y)

theorem liftX (a : X) (u v : Frame X Y A B C) (hu : Frame.Full D u)
    (hv : Frame.Full D v) (he : FrameEq D u v) : ∃ b, MatchX D a u b v := by
  by_cases h : ∃ j, a = u.x j
  · obtain ⟨j,rfl⟩ := h
    refine ⟨v.x j, ?_, he.col j, he.eq j⟩
    obtain ⟨l,hl⟩ := hu.lev j
    intro i
    rw [← hl, ← (he.lev l j).mp hl]
    exact ⟨he.le l i,he.le i l⟩
  obtain ⟨r,hr⟩ := liftT D (D.level a) u v hu hv he
  obtain ⟨t,rfl⟩ := rationalLevel D hu he hr
  let p := fun z => ∃ i, label D t (v.y i) = z ∧ D.R a (u.y i)
  have hp : ∀ j, p (label D t (v.y j)) ↔ D.R a (u.y j) := by
    intro j
    refine ⟨?_, fun hj => ⟨j,rfl,hj⟩⟩
    rintro ⟨i,hij,hi⟩
    exact (label_consistent D hu he hr i j hij).mp hi
  obtain ⟨b,hb⟩ := Colors.realize D (u := u) (a := a) (fun _ : Unit => v)
    (fun j hj => h ⟨j,hj⟩) (fun _ => hr) p (fun _ => hp)
  exact ⟨b,hb ()⟩

end Simon
