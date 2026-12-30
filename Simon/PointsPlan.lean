module

public import Simon.PointAPI
public import Simon.PointsCut
public import Mathlib.Data.Fintype.Lattice

@[expose] public section

/-!
# Realizing finitely many prescriptions by one point

An anchor is the smallest positive ball around a point named by a
parameter list. A prescription records the result of cutting distances
to the center at its radius. This describes both the comparisons and
the colors forced by the ball. All other colors can be specified freely.
-/

noncomputable section
namespace Simon.Points

variable {X Y A B C I : Type} (D : Space X Y)

structure Anchor (a : Y) (u : Frame X Y A B C) (c : Y) (q : Cut) : Prop where
  holds : q ≤ closed (D.v a c)
  maximal : ∀ i j w, test (u.t j) w ≤ closed (D.v a (u.y i)) → test (u.t j) w ≤ q
  named : q = ⊥ ∨ ∃ i j w, c = u.y i ∧ q = test (u.t j) w

theorem anchor [Finite B] [Finite C] (a : Y) (u : Frame X Y A B C) :
    ∃ c q, Anchor D a u c q := by
  classical
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  let P := {z : B × C × Bool // test (u.t z.2.1) z.2.2 ≤ closed (D.v a (u.y z.1))}
  by_cases h : Nonempty P
  · obtain ⟨⟨⟨i, j, w⟩, hpos⟩, hmax⟩ := Finite.exists_max
      (fun z : P => test (u.t z.val.2.1) z.val.2.2)
    exact ⟨u.y i, test (u.t j) w, hpos, fun b t s hs => hmax ⟨(b, t, s), hs⟩,
      Or.inr ⟨i, j, w, rfl, rfl⟩⟩
  · exact ⟨a, ⊥, bot_le, fun i j w hpos => (h ⟨⟨(i, j, w), hpos⟩⟩).elim, Or.inl rfl⟩

structure Plan (a : Y) (u v : Frame X Y A B C) (c : Y) (q : Cut) : Prop where
  cmp : ∀ i j w, test (u.t j) w ≤ closed (D.v a (u.y i)) ↔
    test (v.t j) w ≤ q ∧ test (v.t j) w ≤ closed (D.v c (v.y i))
  col : ∀ i, closed ↑(D.level (v.x i)) ≤ q → (D.R (u.x i) a ↔ D.R (v.x i) c)

/-- The only geometric step in choosing a row. A stronger positive
bound at c already determines all the comparisons on the weaker row. -/
theorem initial {a c d : Y} {u : Frame X Y A B C} {r q : Cut}
    (h : Anchor D a u d r) (hr : r ≤ q) (hc : q ≤ closed (D.v a c)) :
    Plan D a u u c q := by
  constructor
  · intro i j w
    constructor
    · intro ht
      have htq := (h.maximal i j w ht).trans hr
      refine ⟨htq, ?_⟩
      have htri := (closed_le _ _).mpr (D.ultra c a (u.y i))
      rw [closed_min, D.symm c a] at htri
      exact (le_min (htq.trans hc) ht).trans htri
    · rintro ⟨hq, ht⟩
      have htri := (closed_le _ _).mpr (D.ultra a c (u.y i))
      rw [closed_min] at htri
      exact (le_min (hq.trans hc) ht).trans htri
  · exact fun i hi => D.color _ a c ((closed_le _ _).mp (hi.trans hc))

theorem cmp_tests {r s r' s' : Level} (h : Cmp r s r' s') (w z : Bool) :
    test s w ≤ test r z ↔ test s' w ≤ test r' z := by
  rw [test_le, test_le, lt_iff_not_ge, lt_iff_not_ge, le_antisymm_iff,
    le_antisymm_iff, h.1, h.2]

theorem from_tests {r s r' s' : Level}
    (h : ∀ w, test s w ≤ closed r ↔ test s' w ≤ closed r') : Cmp r s r' s' := by
  have ho := h true
  rw [open_le, open_le, lt_iff_not_ge, lt_iff_not_ge, not_iff_not] at ho
  exact ⟨ho, (closed_le _ _).symm.trans ((h false).trans (closed_le _ _))⟩

/-- Simultaneously realize all plans with a common center and cut. -/
theorem realize [Finite A] [Finite B] [Finite C] [Finite I] (a : Y)
    (u : Frame X Y A B C) (v : I → Frame X Y A B C) (c : Y) (q : Cut)
    (hq : q ≤ closed ⊤) (h : ∀ i, Plan D a u (v i) c q)
    (p : X → Prop) (hp : ∀ i j, p ((v i).x j) ↔ D.R (u.x j) a) :
    ∃ b, ∀ i, MatchY D a u b (v i) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  let := Fintype.ofFinite I
  let U := Finset.univ.image (fun z : I × A => (v z.1).x z.2)
  let V := insert c (Finset.univ.image (fun z : I × B => (v z.1).y z.2))
  let F := Finset.univ.image (fun z : I × C => (v z.1).t z.2) ∪
    U.image (fun x => (D.level x : Level))
  have hU : ∀ i j, (v i).x j ∈ U :=
    fun i j => Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hV : ∀ i j, (v i).y j ∈ V :=
    fun i j => Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  obtain ⟨s, hs⟩ := approximate q hq F
  obtain ⟨b, hb, hbcol⟩ := addPoint D c s U V p
  refine ⟨b, fun i => ⟨?_, ?_⟩⟩
  · intro j k
    apply from_tests
    intro w
    have ht : (v i).t k ∈ F := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩)
    rw [(h i).cmp, hb _ (hV i j), closed_min, le_min_iff, hs _ ht w]
  · intro j
    rcases lt_or_ge s (D.level ((v i).x j) : Level) with hl|hl
    · exact (hp i j).symm.trans (hbcol _ (hU i j) hl).symm
    · have ht : (D.level ((v i).x j) : Level) ∈ F := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hU i j, rfl⟩)
      have he : D.v b c = s := by
        rw [hb _ (Finset.mem_insert_self _ _), (D.top c c).mpr rfl, min_eq_left le_top]
      exact ((h i).col j ((hs _ ht false).mp ((closed_le _ _).mpr hl))).trans
        (D.color _ b c (he.symm ▸ hl)).symm

end Simon.Points
