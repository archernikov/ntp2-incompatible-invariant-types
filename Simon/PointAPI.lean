module

public import Simon.Base

@[expose] public section

/-! Finite parameter lists for the ball argument. -/
namespace Simon

structure Frame (X Y A B C : Type) where
  x : A → X
  y : B → Y
  t : C → WithTop ℚ

def Cmp {T : Type} [LinearOrder T] (a b c d : T) : Prop :=
  (a ≤ b ↔ c ≤ d) ∧ (b ≤ a ↔ d ≤ c)

variable {X Y A B C : Type}

structure Frame.Full (D : Space X Y) (u : Frame X Y A B C) : Prop where
  top : ∃ i, u.t i = ⊤
  lev : ∀ i, ∃ j, u.t j = ↑(D.level (u.x i))
  val : ∀ i j, ∃ k, u.t k = D.v (u.y i) (u.y j)

structure MatchY (D : Space X Y) (a : Y) (u : Frame X Y A B C)
    (b : Y) (v : Frame X Y A B C) : Prop where
  cmp : ∀ i j, Cmp (D.v a (u.y i)) (u.t j) (D.v b (v.y i)) (v.t j)
  col : ∀ i, D.R (u.x i) a ↔ D.R (v.x i) b

structure FrameEq (D : Space X Y) (u v : Frame X Y A B C) : Prop where
  le : ∀ i j, u.t i ≤ u.t j ↔ v.t i ≤ v.t j
  top : ∀ i, u.t i = ⊤ ↔ v.t i = ⊤
  lev : ∀ i j, u.t i = ↑(D.level (u.x j)) ↔ v.t i = ↑(D.level (v.x j))
  val : ∀ i j k, u.t i = D.v (u.y j) (u.y k) ↔ v.t i = D.v (v.y j) (v.y k)
  col : ∀ i j, D.R (u.x i) (u.y j) ↔ D.R (v.x i) (v.y j)
  eq : ∀ i j, u.x i = u.x j ↔ v.x i = v.x j

/-- Change the second list while fixing the first. -/
structure CrossEq (D : Space X Y) (w u v : Frame X Y A B C) : Prop where
  same : FrameEq D u v
  cmp : ∀ i j, Cmp (w.t i) (u.t j) (w.t i) (v.t j)
  left : ∀ i j k, Cmp (D.v (w.y i) (u.y j)) (w.t k) (D.v (w.y i) (v.y j)) (w.t k)
  right : ∀ i j k, Cmp (D.v (w.y i) (u.y j)) (u.t k) (D.v (w.y i) (v.y j)) (v.t k)
  col : ∀ i j, D.R (u.x i) (w.y j) ↔ D.R (v.x i) (w.y j)

end Simon
