module

public import Simon.PointsPlan

@[expose] public section

/-!
# Moving a level, or fitting it to a whole row

Use the same ordered cuts as for points. The largest lower constraint on
the original level is either absent or named by the frame. A stronger
constraint coming from the other frame still gives exactly the same
comparisons on the first frame. Its name stays fixed throughout that row.
-/

noncomputable section
namespace Simon
open Points
namespace Colors

variable {X Y A B C I : Type} {D : Space X Y} {a : Level}
  {u v : Frame X Y A B C} {q r : Cut}

structure Lower (a : Level) (u : Frame X Y A B C) (q : Cut) : Prop where
  holds : q ≤ closed a
  maximal : ∀ j w, test (u.t j) w ≤ closed a → test (u.t j) w ≤ q
  named : q = ⊥ ∨ ∃ j w, q = test (u.t j) w

theorem lower [Finite C] (a : Level) (u : Frame X Y A B C) :
    ∃ q, Lower a u q := by
  classical
  let P := {z : C × Bool // test (u.t z.1) z.2 ≤ closed a}
  by_cases h : Nonempty P
  · obtain ⟨⟨⟨j,w⟩,hpos⟩,hmax⟩ := Finite.exists_max
      (fun z : P => test (u.t z.val.1) z.val.2)
    exact ⟨test (u.t j) w,hpos,fun i s hs => hmax ⟨(i,s),hs⟩, Or.inr ⟨j,w,rfl⟩⟩
  · exact ⟨⊥,bot_le,fun i s hs => (h ⟨⟨(i,s),hs⟩⟩).elim,Or.inl rfl⟩

theorem readCut [Finite I] [Finite C] (f : I → Frame X Y A B C)
    (hr : r ≤ closed ⊤)
    (ht : ∀ i j w, test (u.t j) w ≤ closed a ↔ test ((f i).t j) w ≤ r) :
    ∃ b, ∀ i j, Cmp a (u.t j) b ((f i).t j) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite C
  let F := Finset.univ.image (fun z : I × C => (f z.1).t z.2)
  obtain ⟨b,hb⟩ := approximate r hr F
  refine ⟨b, fun i j => from_tests fun w => ?_⟩
  have hj : (f i).t j ∈ F := Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  exact (ht i j w).trans (hb _ hj w).symm

theorem copyLevel [Finite I] [Finite C] (h : Lower a u q) (g : Lower a v r)
    (hle : q ≤ r) (d : I → Frame X Y A B C)
    (hd : ∀ i, CrossEq D v u (d i)) :
    ∃ b, ∀ i j, Cmp a (u.t j) b ((d i).t j) := by
  apply readCut d (g.holds.trans ((closed_le _ _).mpr le_top))
  intro i j w
  have he : test (u.t j) w ≤ closed a ↔ test (u.t j) w ≤ r :=
    ⟨fun hj => (h.maximal j w hj).trans hle, fun hj => hj.trans g.holds⟩
  rw [he]
  rcases g.named with hbot|⟨l,z,rfl⟩
  · rw [hbot]
    exact iff_of_false (not_test_le_bot _ _) (not_test_le_bot _ _)
  · exact cmp_tests ((hd i).cmp l j) w z

theorem moveLevel (h : Lower a u q) (he : FrameEq D u v) :
    ∃ r, r ≤ closed ⊤ ∧
      ∀ j w, test (u.t j) w ≤ closed a ↔ test (v.t j) w ≤ r := by
  have hq := h.holds.trans ((closed_le _ _).mpr le_top)
  have ha : ∀ j w, test (u.t j) w ≤ closed a ↔ test (u.t j) w ≤ q :=
    fun j w => ⟨h.maximal j w, fun hl => hl.trans h.holds⟩
  rcases h.named with hbot|⟨i,z,rfl⟩
  · refine ⟨⊥,bot_le,fun j w => ?_⟩
    rw [ha, hbot]
    exact iff_of_false (not_test_le_bot _ _) (not_test_le_bot _ _)
  · refine ⟨test (v.t i) z, ?_, fun j w => ?_⟩
    · have ht : Cmp (⊤ : Level) (u.t i) ⊤ (v.t i) :=
        ⟨by simpa only [top_le_iff] using he.top i, iff_of_true le_top le_top⟩
      exact (cmp_tests ht z false).mp hq
    · exact (ha j w).trans (cmp_tests ⟨he.le i j, he.le j i⟩ w z)

end Colors
open Colors
variable {X Y A B C : Type} [Finite C] (D : Space X Y)

theorem liftT (a : Level) (u v : Frame X Y A B C) (_hu : Frame.Full D u)
    (_hv : Frame.Full D v) (he : FrameEq D u v) :
    ∃ b, ∀ i, Cmp a (u.t i) b (v.t i) := by
  obtain ⟨q,hq⟩ := lower a u
  obtain ⟨r,hr,ht⟩ := moveLevel hq he
  obtain ⟨b,hb⟩ := readCut (u := u) (a := a) (fun _ : Unit => v) hr (fun _ => ht)
  exact ⟨b,hb ()⟩

theorem rowsT {I : Type} [Finite I] (a : Level) (u v : Frame X Y A B C)
    (d e : I → Frame X Y A B C) (hd : ∀ i, CrossEq D v u (d i))
    (he : ∀ i, CrossEq D u v (e i)) :
    (∃ b, ∀ i j, Cmp a (u.t j) b ((d i).t j)) ∨
    (∃ b, ∀ i j, Cmp a (v.t j) b ((e i).t j)) := by
  obtain ⟨q,hq⟩ := lower a u
  obtain ⟨r,hr⟩ := lower a v
  rcases le_total q r with h|h
  · exact Or.inl (copyLevel hq hr h d hd)
  · exact Or.inr (copyLevel hr hq h e he)

end Simon
