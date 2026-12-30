module

public import Simon.Diagram

@[expose] public section

/-!
# Extending a partial isomorphism by one new point

The new level terms have the form v(a,c) with c old. Comparisons
between two such terms reduce to comparisons with the old level v(c,d).
-/

namespace Simon

variable {X Y I : Type} {D : Context X Y}

theorem Space.dist_compare (S : Space X Y) (a c d : Y) :
    S.v a c ≤ S.v a d ↔ S.v a c ≤ S.v c d := by
  constructor
  · intro h
    have g := S.ultra c a d
    rwa [S.symm c a, min_eq_left h] at g
  · intro h
    have g := S.ultra a c d
    rwa [min_eq_left h] at g

namespace Link

/-- Add a point and all its new values, retaining the original colors. -/
def withPoint (p : Link D) (a b : Y)
    (hc : ∀ {x y}, p.x x y → (D.R x a ↔ D.R y b))
    (ht : ∀ {c d r s}, p.y c d → p.t r s → Cmp (D.v a c) r (D.v b d) s) : Link D where
  x := p.x
  y c d := p.y c d ∨ c = a ∧ d = b
  t r s := p.t r s ∨ ∃ c d, p.y c d ∧ r = D.v a c ∧ s = D.v b d
  x₀ := p.x₀
  y₀ := Or.inl p.y₀
  top := Or.inl p.top
  lev := fun h => Or.inl (p.lev h)
  val := by
    rintro c d e f (h|⟨rfl, rfl⟩) (g|⟨rfl, rfl⟩)
    · exact Or.inl (p.val h g)
    · exact Or.inr ⟨c, d, h, D.symm _ _, D.symm _ _⟩
    · exact Or.inr ⟨e, f, g, rfl, rfl⟩
    · rw [(D.top _ _).mpr rfl, (D.top _ _).mpr rfl]
      exact Or.inl p.top
  col := by
    rintro _ _ _ _ h (g|⟨rfl, rfl⟩)
    · exact p.col h g
    · exact hc h
  eq := fun h g => p.eq h g
  le := by
    rintro _ _ _ _ (h|⟨c, d, h, rfl, rfl⟩) (g|⟨e, f, g, rfl, rfl⟩)
    · exact p.le h g
    · exact (ht g h).2
    · exact (ht h g).1
    · rw [D.dist_compare _ _ _, D.dist_compare _ _ _]
      exact (ht h (p.val h g)).1

end Link

namespace Context

/-- A match of comparisons and signs is a match of the full diagram. -/
theorem addY {u v : I → Obj X Y} {a b : Y} (h : D.diagram.rel u v)
    (m : MatchY D.toSpace a (D.frame u) b (D.frame v)) :
    D.diagram.rel (Sum.elim (fun _ : Unit => Obj.y a) u)
      (Sum.elim (fun _ : Unit => Obj.y b) v) := by
  obtain ⟨p₀, h₀⟩ := h
  have g := covers h₀
  let p := D.span u v g.same
  have hits : ∀ i, p.At (u i) (v i) := (span_covers g.same g.tag).hits
  have hc : ∀ {x y}, p.x x y → (D.R x a ↔ D.R y b) := by
    rintro x y ⟨i, rfl, rfl⟩
    exact m.col i
  have ht : ∀ {c d r s}, p.y c d → p.t r s → Cmp (D.v a c) r (D.v b d) s := by
    rintro c d r s ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
    exact m.cmp i j
  let q := p.withPoint a b hc ht
  refine ⟨q, ?_⟩
  rintro (_|i)
  · exact q.atY (a := a) (b := b) (Or.inr ⟨rfl, rfl⟩)
  · exact ⟨(hits i).tag, (hits i).x, Or.inl (hits i).y, Or.inl (hits i).t⟩

end Context
end Simon
