module

public import Simon.Diagram

@[expose] public section

/-! Simultaneous extension by an ordered family of levels above the
proper levels of a parameter frame. The index family can be infinite. -/
namespace Simon
variable {X Y I J : Type}

def Link.withLevels {D : Context X Y} (p : Link D) (u v : I → ℚ)
    (ht : ∀ i, ∀ {a b}, p.t a b → Cmp (u i : G) a (v i : G) b)
    (he : ∀ i j, u i ≤ u j ↔ v i ≤ v j) : Link D where
  x := p.x
  y := p.y
  t a b := p.t a b ∨ ∃ i, a = ↑(u i) ∧ b = ↑(v i)
  x₀ := p.x₀
  y₀ := p.y₀
  top := Or.inl p.top
  lev := fun h => Or.inl (p.lev h)
  val := fun h g => Or.inl (p.val h g)
  col := fun h g => p.col h g
  eq := fun h g => p.eq h g
  le := by
    rintro _ _ _ _ (h|⟨i,rfl,rfl⟩) (g|⟨j,rfl,rfl⟩)
    · exact p.le h g
    · exact (ht j h).2
    · exact (ht i g).1
    · exact WithTop.coe_le_coe.trans ((he i j).trans WithTop.coe_le_coe.symm)

theorem Context.levels_rel [Finite J] (D : Context X Y) (c : J → Obj X Y) (u v : I → ℚ)
    (hu : ∀ i j (r : ℚ), (D.frame c).t j = ↑r → r < u i)
    (hv : ∀ i j (r : ℚ), (D.frame c).t j = ↑r → r < v i)
    (he : ∀ i j, u i ≤ u j ↔ v i ≤ v j) :
    D.diagram.rel (Sum.elim (fun i => Obj.t (u i)) c) (Sum.elim (fun i => Obj.t (v i)) c) := by
  have h : FrameEq D.toSpace (D.frame c) (D.frame c) :=
    ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  let p := D.span c c h
  have hits : ∀ j, p.At (c j) (c j) := (Context.span_covers h (fun _ => rfl)).hits
  have ht : ∀ i, ∀ {a b}, p.t a b → Cmp (u i : G) a (v i : G) b := by
    rintro i a b ⟨j,rfl,rfl⟩
    generalize hh : (D.frame c).t j = s
    cases s using WithTop.recTopCoe with
    | top =>
      exact ⟨iff_of_true le_top le_top,
        iff_of_false (WithTop.coe_lt_top _).not_ge (WithTop.coe_lt_top _).not_ge⟩
    | coe r =>
      have h₁ : (r : G) < ↑(u i) := WithTop.coe_lt_coe.mpr (hu i j r hh)
      have h₂ : (r : G) < ↑(v i) := WithTop.coe_lt_coe.mpr (hv i j r hh)
      exact ⟨iff_of_false h₁.not_ge h₂.not_ge, iff_of_true h₁.le h₂.le⟩
  let q := p.withLevels u v ht he
  refine ⟨q, ?_⟩
  rintro (i|j)
  · exact q.atT (a := ↑(u i)) (b := ↑(v i)) (Or.inr ⟨i,rfl,rfl⟩)
  · exact ⟨(hits j).tag, (hits j).x, (hits j).y, Or.inl (hits j).t⟩

end Simon
