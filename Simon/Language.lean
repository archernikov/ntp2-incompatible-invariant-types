module

public import Simon.LanguageDefs
public import Simon.Reduction

@[expose] public section

/-!
# Truth of first-order formulas and the finite TP₂ obstruction

The language has no function symbols, so a term is a variable. A link
preserves every basic relation and equality. The two directions of a
universal quantifier use the two directions of the one-point extension
property. In particular the finite-array obstruction applies to formulas
with arbitrary quantifier nesting.
-/
namespace Simon.Context

open FirstOrder FirstOrder.Language

variable {X Y I : Type} (D : Context X Y)

private theorem equal_iff (a b : Obj X Y) :
    a = b ↔ tag a = tag b ∧ D.px a = D.px b ∧ D.py a = D.py b ∧ pt a = pt b := by
  cases a <;> cases b <;> simp [tag, px, py, pt]

private theorem preserve_eq {p : Link D} {a b c d : Obj X Y}
    (h : p.At a b) (g : p.At c d) : a = c ↔ b = d := by
  rw [D.equal_iff a c, D.equal_iff b d, h.tag, g.tag, p.eq h.x g.x,
    p.yeq h.y g.y, p.teq h.t g.t]

private theorem preserve_lt {p : Link D} {a b c d : G}
    (h : p.t a b) (g : p.t c d) : a < c ↔ b < d := by
  rw [← not_le, ← not_le, p.le g h]

private theorem preserve_symbol {p : Link D} {n : ℕ} (r : Symbol n)
    {u v : Fin n → Obj X Y} (h : ∀ i, p.At (u i) (v i)) :
    D.relation r u ↔ D.relation r v := by
  cases r with
  | sort i => exact iff_of_eq (congrArg (· = i) (h 0).tag)
  | col =>
    simp only [relation, col, (h 0).tag, (h 1).tag, p.col (h 0).x (h 1).y]
  | below =>
    simp only [relation, below, (h 0).tag, (h 1).tag,
      D.preserve_lt (p.lev (h 0).x) (h 1).t]
  | less =>
    simp only [relation, less, (h 0).tag, (h 1).tag, D.preserve_lt (h 0).t (h 1).t]
  | ball =>
    simp only [relation, ball, (h 0).tag, (h 1).tag, (h 2).tag,
      p.le (h 2).t (p.val (h 0).y (h 1).y)]
  | interval =>
    simp only [relation, interval, (h 0).tag, (h 1).tag, (h 2).tag,
      D.preserve_lt (h 1).t (p.lev (h 0).x), D.preserve_lt (p.lev (h 0).x) (h 2).t]

private theorem term_at {p : Link D} {x y : I → Obj X Y}
    (h : ∀ i, p.At (x i) (y i)) (t : L.Term I) :
    letI := D.interpretation
    p.At (t.realize x) (t.realize y) := by
  cases t with
  | var i => exact h i
  | func f _ => exact isEmptyElim f

private theorem extend_snoc [Finite I] (hl : D.diagram.Lift) {n : ℕ}
    {x y : I → Obj X Y} {s t : Fin n → Obj X Y}
    (h : D.diagram.rel (Sum.elim x s) (Sum.elim y t)) (a : Obj X Y) :
    ∃ b, D.diagram.rel (Sum.elim x (Fin.snoc s a)) (Sum.elim y (Fin.snoc t b)) := by
  obtain ⟨b, hb⟩ := hl h a
  refine ⟨b, ?_⟩
  apply Diagram.select (D.diagram.symm hb)
  rintro (i | i)
  · exact ⟨Sum.inr (Sum.inl i), rfl, rfl⟩
  · cases i using Fin.lastCases with
    | last => exact ⟨Sum.inl (), by simp⟩
    | cast i => exact ⟨Sum.inr (Sum.inr i), by simp⟩

private theorem transfer [Finite I] (hl : D.diagram.Lift) {n : ℕ} (φ : L.BoundedFormula I n)
    {x y : I → Obj X Y} {s t : Fin n → Obj X Y}
    (h : D.diagram.rel (Sum.elim x s) (Sum.elim y t)) :
    letI := D.interpretation
    φ.Realize x s ↔ φ.Realize y t := by
  let _ := D.interpretation
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    obtain ⟨p,hp⟩ := h
    exact D.preserve_eq (D.term_at hp t₁) (D.term_at hp t₂)
  | rel r ts =>
    obtain ⟨p,hp⟩ := h
    exact D.preserve_symbol r (fun i => D.term_at hp (ts i))
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ h) (ih₂ h)
  | all _ ih =>
    rw [BoundedFormula.Realize, BoundedFormula.Realize]
    constructor
    · intro f b
      obtain ⟨a, ha⟩ := D.extend_snoc hl (D.diagram.symm h) b
      exact (ih (D.diagram.symm ha)).mp (f a)
    · intro f a
      obtain ⟨b, hb⟩ := D.extend_snoc hl h a
      exact (ih hb).mpr (f b)

/-- Equal diagrams imply agreement on all first-order formulas. -/
theorem formula_iff (hl : D.diagram.Lift) {I : Type} [Finite I] (φ : L.Formula I)
    {x y : I → Obj X Y} (h : D.diagram.rel x y) :
    letI := D.interpretation
    φ.Realize x ↔ φ.Realize y := by
  refine D.transfer hl φ (x := x) (y := y) (s := default) (t := default) ?_
  apply Diagram.select h
  rintro (i | i)
  · exact ⟨i, rfl, rfl⟩
  · exact Fin.elim0 i

/-- For each formula and k some finite rectangular size rules out a TP₂ array. -/
theorem ntp2 (hl : D.diagram.Lift) (hs : D.diagram.Single)
    (n m k : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) :
    letI := D.interpretation
    ∃ r w : ℕ, ∀ d : Fin r → Fin w → Fin m → Obj X Y,
      (∀ f : Fin r → Fin w, ∃ z, ∀ i, φ.Realize (Sum.elim z (d i (f i)))) →
      ∃ i, ∃ g : Fin k → Fin w, Function.Injective g ∧
        ∃ z, ∀ j, φ.Realize (Sum.elim z (d i (g j))) := by
  let _ := D.interpretation
  refine Diagram.ntp2 hl D.small hs (Diagram.vec (Obj X Y) m) n
    (fun z u => φ.Realize (Sum.elim z u)) ?_ k
  intro z u z' u' h
  apply (D.formula_iff hl φ ?_).mp
  apply Diagram.select h
  rintro (i | i)
  · exact ⟨Sum.inl (i, ()), rfl, rfl⟩
  · exact ⟨Sum.inr (i, ()), rfl, rfl⟩

end Simon.Context
