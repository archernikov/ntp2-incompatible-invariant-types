module

public import Simon.PointAPI

@[expose] public section

namespace Simon

structure MatchX {X Y A B C : Type} (D : Space X Y) (a : X) (u : Frame X Y A B C)
    (b : X) (v : Frame X Y A B C) : Prop where
  cmp : ∀ i, Cmp (D.level a : WithTop ℚ) (u.t i) (D.level b : WithTop ℚ) (v.t i)
  col : ∀ i, D.R a (u.y i) ↔ D.R b (v.y i)
  eq : ∀ i, a = u.x i ↔ b = v.x i

end Simon
