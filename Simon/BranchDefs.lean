module

public import Simon.Base
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! Approximations to branches and ultrafilters on the coloring sort. -/
open Filter
namespace Simon

structure Branches {X Y : Type} (D : Space X Y) where
  b : (ℕ → Bool) → ℕ → Y
  F : Set (ℕ → Bool) → Ultrafilter X
  cauchy : ∀ η (t : ℚ), ∃ c, ∀ᶠ n in atTop, ↑t ≤ D.v (b η n) c
  high : ∀ S t, ∀ᶠ x in (F S).toFilter, t < D.level x
  zero : ∀ S y, ∀ᶠ x in (F S).toFilter, ¬ D.R x y
  code : ∀ S η, η ∈ S ↔ ∀ᶠ x in (F S).toFilter, ∀ᶠ n in atTop, D.R x (b η n)

end Simon
