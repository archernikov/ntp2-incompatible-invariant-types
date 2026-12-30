module

public import Simon.Diagram
public import Simon.ColorsAPI

@[expose] public section

/-! Extending partial isomorphisms by a level or a coloring. -/
namespace Simon
variable {X Y I : Type} {D : Context X Y}

def Link.withLevel (p : Link D) (a b : G)
    (ht : ∀ {c d}, p.t c d → Cmp a c b d) : Link D where
  x := p.x
  y := p.y
  t c d := p.t c d ∨ (c = a ∧ d = b)
  x₀ := p.x₀
  y₀ := p.y₀
  top := Or.inl p.top
  lev := fun h => Or.inl (p.lev h)
  val := fun h g => Or.inl (p.val h g)
  col := fun h g => p.col h g
  eq := fun h g => p.eq h g
  le := by
    rintro _ _ _ _ (h|⟨rfl,rfl⟩) (g|⟨rfl,rfl⟩)
    · exact p.le h g
    · exact (ht h).2
    · exact (ht g).1
    · exact iff_of_true le_rfl le_rfl

def Link.withColor (p : Link D) (a b : X)
    (hl : p.t (D.level a) (D.level b))
    (hx : ∀ {c d}, p.x c d → (a = c ↔ b = d))
    (hc : ∀ {c d}, p.y c d → (D.R a c ↔ D.R b d)) : Link D where
  x c d := p.x c d ∨ (c = a ∧ d = b)
  y := p.y
  t := p.t
  x₀ := Or.inl p.x₀
  y₀ := p.y₀
  top := p.top
  lev := by
    rintro _ _ (h|⟨rfl,rfl⟩)
    · exact p.lev h
    · exact hl
  val := fun h g => p.val h g
  col := by
    rintro _ _ _ _ (h|⟨rfl,rfl⟩) g
    · exact p.col h g
    · exact hc g
  eq := by
    rintro _ _ _ _ (h|⟨rfl,rfl⟩) (g|⟨rfl,rfl⟩)
    · exact p.eq h g
    · exact eq_comm.trans ((hx h).trans eq_comm)
    · exact hx g
    · exact iff_of_true rfl rfl
  le := fun h g => p.le h g

namespace Context
variable {u v : I → Obj X Y}

theorem addT {a b : G} (h : D.diagram.rel u v)
    (m : ∀ i, Cmp a ((D.frame u).t i) b ((D.frame v).t i)) :
    D.diagram.rel (Sum.elim (fun _ : Unit => Obj.t a) u)
      (Sum.elim (fun _ : Unit => Obj.t b) v) := by
  obtain ⟨_,h₀⟩ := h
  have g := covers h₀
  let p := D.span u v g.same
  have hits : ∀ i, p.At (u i) (v i) := (span_covers g.same g.tag).hits
  have ht : ∀ {c d}, p.t c d → Cmp a c b d := by
    rintro c d ⟨i,rfl,rfl⟩; exact m i
  let q := p.withLevel a b ht
  refine ⟨q, ?_⟩
  rintro (_|i)
  · exact q.atT (a := a) (b := b) (Or.inr ⟨rfl,rfl⟩)
  · exact ⟨(hits i).tag, (hits i).x, (hits i).y, Or.inl (hits i).t⟩

theorem addX {a b : X} (h : D.diagram.rel u v)
    (m : MatchX D.toSpace a (D.frame u) b (D.frame v)) :
    D.diagram.rel (Sum.elim (fun _ : Unit => Obj.x a) u)
      (Sum.elim (fun _ : Unit => Obj.x b) v) := by
  obtain ⟨_,h₀⟩ := h
  have g := covers h₀
  let p := D.span u v g.same
  have hits : ∀ i, p.At (u i) (v i) := (span_covers g.same g.tag).hits
  have ht : ∀ {c d}, p.t c d → Cmp (D.level a : G) c (D.level b : G) d := by
    rintro c d ⟨i,rfl,rfl⟩; exact m.cmp i
  let q := p.withLevel (D.level a) (D.level b) ht
  have hx : ∀ {c d}, q.x c d → (a = c ↔ b = d) := by
    rintro c d ⟨i,rfl,rfl⟩; exact m.eq i
  have hc : ∀ {c d}, q.y c d → (D.R a c ↔ D.R b d) := by
    rintro c d ⟨i,rfl,rfl⟩; exact m.col i
  let r := q.withColor a b (Or.inr ⟨rfl,rfl⟩) hx hc
  refine ⟨r, ?_⟩
  rintro (_|i)
  · exact r.atX (a := a) (b := b) (Or.inr ⟨rfl,rfl⟩)
  · exact ⟨(hits i).tag, Or.inl (hits i).x, (hits i).y, Or.inl (hits i).t⟩

end Context
end Simon
