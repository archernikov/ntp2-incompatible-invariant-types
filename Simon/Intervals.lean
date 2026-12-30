module

public import Simon.Language
public import Simon.Levels
public import Simon.Statement
public import Mathlib.Order.Filter.Finite

@[expose] public section

/-!
# Dividing in the upper cut

For each representative of two levels r < s, continue r,s to a strictly
increasing sequence. Its successive pairs are indiscernible in the
ultrapower as soon as r lies above every rational of the base.
-/
open Filter FirstOrder
namespace Simon.Context
variable {X Y Ω : Type} (D : Context X Y)

private def edge (r s : ℚ) : ℕ → ℚ
  | 0 => r
  | n+1 => s + n

private theorem edge_mono {r s : ℚ} (h : r < s) : StrictMono (edge r s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => simpa [edge] using h
  | succ n => exact add_lt_add_right (Nat.cast_lt.mpr (Nat.lt_succ_self n)) s

private def slot {n : ℕ} (f : Fin n → ℕ) (j : Fin n × Fin 2) : ℕ :=
  2 * f j.1 + j.2.val

private theorem slot_order {n : ℕ} {f g : Fin n → ℕ} (hf : StrictMono f) (hg : StrictMono g)
    (i j : Fin n × Fin 2) : slot f i ≤ slot f j ↔ slot g i ≤ slot g j := by
  unfold slot
  rcases lt_trichotomy i.1 j.1 with h|h|h
  · have := hf h
    have := hg h
    omega
  · rw [h]
    omega
  · have := hf h
    have := hg h
    omega

private theorem above_frame {U : Ultrafilter Ω} {r : Ω → ℚ}
    (hr : ∀ t : ℚ, ∀ᶠ i in U.toFilter, t < r i)
    {J : Type} [Finite J] (c : J → Obj X Y) :
    ∀ᶠ i in U.toFilter, ∀ j t, (D.frame c).t j = ↑(t : ℚ) → t < r i := by
  apply eventually_all.mpr
  intro j
  by_cases h : (D.frame c).t j = ⊤
  · exact Eventually.of_forall fun _ t e =>
      ((WithTop.coe_lt_top t).ne (e.symm.trans h)).elim
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
  exact (hr t).mono fun i hi u e => (WithTop.coe_injective (ht.trans e)) ▸ hi

theorem dividing_interval (hl : D.diagram.Lift)
    (U : Ultrafilter Ω) (P : Ω → Obj X Y → Prop) (r s : Ω → ℚ)
    (hrs : ∀ᶠ i in U.toFilter, r i < s i)
    (hr : ∀ t : ℚ, ∀ᶠ i in U.toFilter, t < r i)
    (hp : ∀ᶠ i in U.toFilter, ∀ x, P i x → D.interval x (.t (r i)) (.t (s i))) :
    letI := D.interpretation
    DividingBound L U P (atom .interval) := by
  let _ := D.interpretation
  let seq (k : ℕ) (i : Ω) (b : Fin 2) : Obj X Y := .t (edge (r i) (s i) (2*k+b.val))
  refine ⟨seq, ?_, ?_, ?_⟩
  · apply hp.mono
    intro i h x hx
    change D.interval x (.t (edge (r i) (s i) 0)) (.t (edge (r i) (s i) 1))
    simpa [edge] using h x hx
  · intro j k hjk
    apply hrs.mono
    intro i h x h₁ h₂
    change D.interval x (seq j i 0) (seq j i 1) at h₁
    change D.interval x (seq k i 0) (seq k i 1) at h₂
    have lt : edge (r i) (s i) (2*k+0) < edge (r i) (s i) (2*j+1) :=
      WithTop.coe_lt_coe.mp (lt_trans h₂.2.2.2.1 h₁.2.2.2.2)
    have := (edge_mono h).lt_iff_lt.mp lt
    omega
  · intro n f g hf hg J _ c φ
    have hh : ∀ᶠ i in U.toFilter,
        φ.Realize (Sum.elim (fun j : Fin n × Fin 2 => seq (f j.1) i j.2) c) ↔
        φ.Realize (Sum.elim (fun j : Fin n × Fin 2 => seq (g j.1) i j.2) c) := by
      apply (hrs.and (D.above_frame hr c)).mono
      rintro i ⟨hi,hc⟩
      have mono := edge_mono hi
      let u := fun (p : Fin n → ℕ) j => edge (r i) (s i) (slot p j)
      have hu (p : Fin n → ℕ) j k t (ht : (D.frame c).t k = ↑(t : ℚ)) :
          t < u p j :=
        (hc k t ht).trans_le (mono.monotone (Nat.zero_le _))
      apply D.formula_iff hl
      apply D.levels_rel c (u f) (u g) (hu f) (hu g)
      intro a b
      exact mono.le_iff_le.trans ((slot_order hf hg a b).trans mono.le_iff_le.symm)
    exact ⟨fun h => h.congr hh, fun h => h.congr (hh.mono fun _ he => he.symm)⟩

end Simon.Context
