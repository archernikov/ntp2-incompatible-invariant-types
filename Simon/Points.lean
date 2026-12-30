module

public import Simon.PointsPlan

@[expose] public section

/-!
# The two point-extension lemmas

For back-and-forth the center of a positive ball moves with the frame.
For a row of parameters it stays fixed, supplied by the other row.
In both settings we transfer the same plan of comparisons and colors.
-/

noncomputable section
namespace Simon
namespace Points

variable {X Y A B C I : Type} {D : Space X Y}
  {u v : Frame X Y A B C} {a c d : Y} {q r : Cut}

/-- With no positive bound, no comparison or color is forced. -/
theorem unbounded (p : Plan D a u u c ⊥) : Plan D a u v c ⊥ := by
  constructor
  · intro i j w
    rw [p.cmp]
    simp only [not_test_le_bot, false_and]
  · exact fun _ hl => (not_test_le_bot _ _ hl).elim

theorem transport (hu : Frame.Full D u) (he : FrameEq D u v)
    (p : Plan D a u u c q)
    (cut : ∀ j w, test (u.t j) w ≤ q ↔ test (v.t j) w ≤ r)
    (cmp : ∀ i j, Cmp (D.v c (u.y i)) (u.t j) (D.v d (v.y i)) (v.t j))
    (col : ∀ i, D.R (u.x i) c ↔ D.R (v.x i) d) :
    Plan D a u v d r := by
  constructor
  · intro i j w
    rw [p.cmp]
    exact and_congr (cut j w) (cmp_tests (cmp i j) w false)
  · intro i hi
    obtain ⟨j, hj⟩ := hu.lev i
    rw [← (he.lev j i).mp hj] at hi
    apply Iff.trans _ (col i)
    apply p.col
    rw [← hj]
    exact (cut j false).mpr hi

/-- Transfer a plan to a single new frame by moving its center. -/
theorem moveCenter (hu : Frame.Full D u) (hv : Frame.Full D v)
    (he : FrameEq D u v) (h : Anchor D a u c q) :
    ∃ d r, r ≤ closed ⊤ ∧ Plan D a u v d r := by
  have p := initial D h le_rfl h.holds
  have hq := h.holds.trans ((closed_le _ _).mpr le_top)
  rcases h.named with hbot|⟨i, j, w, rfl, rfl⟩
  · subst q
    exact ⟨c, ⊥, bot_le, unbounded p⟩
  · refine ⟨v.y i, test (v.t j) w, ?_, transport hu he p ?_ ?_ (fun k => he.col k i)⟩
    · have ht : Cmp (⊤ : Level) (u.t j) ⊤ (v.t j) :=
        ⟨by simpa only [top_le_iff] using he.top j, iff_of_true le_top le_top⟩
      exact (cmp_tests ht w false).mp hq
    · exact fun k z => cmp_tests ⟨he.le j k, he.le k j⟩ z w
    · intro b k
      obtain ⟨l, hl⟩ := hv.val i b
      rw [← (he.val l i b).mpr hl, ← hl]
      exact ⟨he.le l k, he.le k l⟩

/-- Keep the center fixed in the first frame. Cross comparisons suffice
to copy a plan throughout the other row. -/
theorem copyRow [Finite A] [Finite B] [Finite C] [Finite I]
    (hu : Frame.Full D u) (h : Anchor D a u d r) (g : Anchor D a v c q)
    (hr : r ≤ q) (f : I → Frame X Y A B C)
    (hf : ∀ i, CrossEq D v u (f i)) (p : X → Prop)
    (hp : ∀ i j, p ((f i).x j) ↔ D.R (u.x j) a) :
    ∃ b, ∀ i, MatchY D a u b (f i) := by
  have hq := g.holds.trans ((closed_le _ _).mpr le_top)
  have init := initial D h hr g.holds
  refine realize D a u f c q hq ?_ p hp
  intro k
  rcases g.named with hbot|⟨i, j, w, rfl, rfl⟩
  · subst q
    exact unbounded init
  · exact transport hu (hf k).same init (fun l z => cmp_tests ((hf k).cmp j l) z w)
      ((hf k).right i) (fun l => (hf k).col l i)

end Points

open Points

variable {X Y A B C : Type} [Finite A] [Finite B] [Finite C] (D : Space X Y)

/-- The back-and-forth step for a new point. -/
theorem liftY (a : Y) (u v : Frame X Y A B C) (hu : Frame.Full D u)
    (hv : Frame.Full D v) (he : FrameEq D u v) : ∃ b, MatchY D a u b v := by
  obtain ⟨c, q, h⟩ := anchor D a u
  obtain ⟨d, r, hr, plan⟩ := moveCenter hu hv he h
  let p := fun x => ∃ i, v.x i = x ∧ D.R (u.x i) a
  have hp : ∀ i, p (v.x i) ↔ D.R (u.x i) a := by
    intro i
    refine ⟨?_, fun hi => ⟨i, rfl, hi⟩⟩
    rintro ⟨j, hji, hj⟩
    rwa [← (he.eq j i).mpr hji]
  obtain ⟨b, hb⟩ := realize D a u (fun _ : Unit => v) d r hr
    (fun _ => plan) p (fun _ => hp)
  exact ⟨b, hb ()⟩

/-- A single point realizes the prescribed diagram on one of two finite
rows whose cross diagrams are constant and whose signs are coherent. -/
theorem rowsY {I : Type} [Finite I] [Nonempty I]
    (a : Y) (u v : Frame X Y A B C) (hu : Frame.Full D u) (hv : Frame.Full D v)
    (d e : I → Frame X Y A B C)
    (hd : ∀ i, CrossEq D v u (d i)) (he : ∀ i, CrossEq D u v (e i))
    (pd : X → Prop) (pe : X → Prop)
    (hpd : ∀ i j, pd ((d i).x j) ↔ D.R (u.x j) a)
    (hpe : ∀ i j, pe ((e i).x j) ↔ D.R (v.x j) a) :
    (∃ b, ∀ i, MatchY D a u b (d i)) ∨ ∃ b, ∀ i, MatchY D a v b (e i) := by
  obtain ⟨c, q, h⟩ := anchor D a u
  obtain ⟨c', q', h'⟩ := anchor D a v
  rcases le_total q q' with hq|hq
  · exact Or.inl (copyRow hu h h' hq d hd pd hpd)
  · exact Or.inr (copyRow hv h' h hq e he pe hpe)

end Simon
