module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.WithBot
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

/-! The three sorts of the countable structure. Proper levels are rational.
The two extension clauses add a coloring and a point, respectively. -/
namespace Simon

structure Space (X Y : Type) where
  v : Y → Y → WithTop ℚ
  level : X → ℚ
  R : X → Y → Prop
  symm : ∀ a b, v a b = v b a
  top : ∀ a b, v a b = ⊤ ↔ a = b
  ultra : ∀ a b c, min (v a b) (v b c) ≤ v a c
  color : ∀ x a b, (level x : WithTop ℚ) ≤ v a b → (R x a ↔ R x b)
  freshX : ∀ (t : ℚ) (A : Finset X) (B : Finset Y) (p : Y → Prop),
    (∀ a ∈ B, ∀ b ∈ B, (t : WithTop ℚ) ≤ v a b → (p a ↔ p b)) →
    ∃ x ∉ A, level x = t ∧ ∀ b ∈ B, R x b ↔ p b
  freshY : ∀ (c : Y) (s : ℚ) (A : Finset X) (B : Finset Y) (p : X → Prop),
    ∃ y, (∀ b ∈ B, v y b = min (s : WithTop ℚ) (v c b)) ∧
      ∀ x ∈ A, s < level x → (R x y ↔ p x)

end Simon
