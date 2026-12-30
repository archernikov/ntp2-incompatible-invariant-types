module

public import Simon.Base
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Finite cuts for the point sort

A lower bound on a proximity has the form ≥ r or > r.  Order the two
possibilities lexicographically, with the open bound above the closed
bound at the same level.  The extra bottom represents the whole space.
-/

noncomputable section
namespace Simon.Points

abbrev Level := WithTop ℚ
abbrev Cut := WithBot (Level ×ₗ Bool)

def test (r : Level) (strict : Bool) : Cut := ↑(toLex (r, strict))
abbrev closed (r : Level) := test r false

theorem test_le (r s : Level) (w z : Bool) :
    test r w ≤ test s z ↔ r < s ∨ r = s ∧ w ≤ z := by
  rw [test, test, WithBot.coe_le_coe, Prod.Lex.toLex_le_toLex]

theorem closed_le (r s : Level) : closed r ≤ closed s ↔ r ≤ s := by
  rw [closed, closed, test_le, and_iff_left le_rfl, le_iff_lt_or_eq]

theorem open_le (r s : Level) : test r true ≤ closed s ↔ r < s := by
  rw [closed, test_le]
  simp

theorem not_test_le_bot (r : Level) (w : Bool) : ¬test r w ≤ ⊥ :=
  WithBot.not_coe_le_bot _

theorem closed_min (r s : Level) : closed (min r s) = min (closed r) (closed s) := by
  rcases le_total r s with h|h
  · rw [min_eq_left h, min_eq_left ((closed_le _ _).mpr h)]
  · rw [min_eq_right h, min_eq_right ((closed_le _ _).mpr h)]

/-- On a finite list of levels, a cut can be replaced by a single level.
The cut 'above infinity' is excluded. -/
theorem approximate (q : Cut) (hq : q ≤ closed ⊤) (F : Finset Level) :
    ∃ s : Level, ∀ t ∈ F, ∀ w : Bool, test t w ≤ closed s ↔ test t w ≤ q := by
  classical
  cases q using WithBot.recBotCoe with
  | bot =>
    let G := insert (⊤ : Level) F
    obtain ⟨r, _, hr⟩ := G.exists_min_image id ⟨⊤, Finset.mem_insert_self _ _⟩
    obtain ⟨s, hs⟩ := exists_lt r
    refine ⟨s, fun t ht w => ?_⟩
    have hst : s < t := lt_of_lt_of_le hs (hr t (Finset.mem_insert_of_mem ht))
    rw [iff_false_intro (not_test_le_bot _ _), iff_false, closed, test_le]
    exact fun h => h.elim hst.not_gt (fun e => hst.ne' e.1)
  | coe p =>
    obtain ⟨⟨r, w⟩, rfl⟩ := toLex.surjective p
    cases w with
    | false => exact ⟨r, fun _ _ _ => Iff.rfl⟩
    | true =>
      have hr := (open_le r ⊤).mp hq
      let G := (insert (⊤ : Level) F).filter (r < ·)
      have hG : G.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hr⟩⟩
      obtain ⟨m, hm, hmin⟩ := G.exists_min_image id hG
      obtain ⟨s, hrs, hsm⟩ := exists_between (Finset.mem_filter.mp hm).2
      refine ⟨s, fun t ht z => ?_⟩
      change test t z ≤ test s false ↔ test t z ≤ test r true
      rw [test_le, test_le]
      rcases le_or_gt t r with h|h
      · exact iff_of_true (Or.inl (lt_of_le_of_lt h hrs))
          (h.lt_or_eq.imp_right fun e => ⟨e, Bool.le_true z⟩)
      · have hst : s < t := lt_of_lt_of_le hsm (hmin t
          (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ht, h⟩))
        exact iff_of_false (fun e => e.elim hst.not_gt (fun e' => hst.ne' e'.1))
          (fun e => e.elim h.not_gt (fun e' => h.ne' e'.1))

/-- One uniform version of the extension property, including radius ∞. -/
theorem addPoint {X Y : Type} (D : Space X Y) (c : Y) (s : Level)
    (U : Finset X) (V : Finset Y) (p : X → Prop) :
    ∃ y, (∀ b ∈ V, D.v y b = min s (D.v c b)) ∧
      ∀ x ∈ U, s < ↑(D.level x) → (D.R x y ↔ p x) := by
  cases s using WithTop.recTopCoe with
  | top => exact ⟨c, fun b _ => (min_eq_right le_top).symm,
      fun _ _ h => (not_lt_of_ge le_top h).elim⟩
  | coe r =>
    obtain ⟨y, hy, hc⟩ := D.freshY c r U V p
    exact ⟨y, hy, fun x hx h => hc x hx (WithTop.coe_lt_coe.mp h)⟩

end Simon.Points
