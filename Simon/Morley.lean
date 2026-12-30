module

public import Simon.Language
public import Simon.BranchDefs
public import Simon.Statement
public import Simon.ColorLink

@[expose] public section

/-!
# The common Morley sequence type

Read the finite product starting with its outermost quantifier. After each
choice put the new coloring into the finite parameter list. The next choice
has higher level than every proper level in that list, and is zero at each
point in it. These conditions allow the two parameter diagrams to be
extended together. In forward sequence order the levels therefore decrease.
-/

open Filter

namespace Simon.Context

variable {X Y J : Type} (D : Context X Y)

/-- Conditions imposed by a finite parameter list on the next choice. -/
private structure Above (c : J → Obj X Y) (x : X) : Prop where
  high : ∀ i, (D.frame c).t i ≠ ⊤ → (D.frame c).t i < (D.level x : G)
  zero : ∀ i, ¬ D.R x ((D.frame c).y i)
  fresh : ∀ i, x ≠ (D.frame c).x i

private theorem above_eventually [Finite J] (B : Branches D.toSpace) (S : Index)
    (c : J → Obj X Y) : ∀ᶠ x in (B.F S).toFilter, D.Above c x := by
  have hh : ∀ᶠ x in (B.F S).toFilter, ∀ i, (D.frame c).t i ≠ ⊤ →
      (D.frame c).t i < (D.level x : G) := by
    apply eventually_all.mpr
    intro i
    cases (D.frame c).t i using WithTop.recTopCoe with
    | top => exact Eventually.of_forall fun _ h => (h rfl).elim
    | coe t => exact (B.high S t).mono fun _ h _ => WithTop.coe_lt_coe.mpr h
  have hz : ∀ᶠ x in (B.F S).toFilter, ∀ i, ¬ D.R x ((D.frame c).y i) :=
    eventually_all.mpr fun i => B.zero S _
  have hf : ∀ᶠ x in (B.F S).toFilter, ∀ i, x ≠ (D.frame c).x i := by
    apply eventually_all.mpr
    intro i
    exact (B.high S (D.level ((D.frame c).x i))).mono fun x h eq =>
      h.ne (congrArg D.level eq.symm)
  exact (hh.and (hz.and hf)).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩

private theorem above_extend {c d : J → Obj X Y} {x y : X}
    (h : D.diagram.rel c d) (hx : D.Above c x) (hy : D.Above d y) :
    D.diagram.rel (Sum.elim (fun _ : Unit => Obj.x x) c)
      (Sum.elim (fun _ : Unit => Obj.x y) d) := by
  refine addX h ⟨?_, fun i => iff_of_false (hx.zero i) (hy.zero i),
    fun i => iff_of_false (hx.fresh i) (hy.fresh i)⟩
  obtain ⟨_, hp⟩ := h
  intro i
  have ht := (covers hp).same.top i
  by_cases he : (D.frame c).t i = ⊤
  · rw [he, ht.mp he]
    exact ⟨iff_of_true le_top le_top,
      iff_of_false (WithTop.coe_lt_top _).not_ge (WithTop.coe_lt_top _).not_ge⟩
  · have h₁ := hx.high i he
    have h₂ := hy.high i (mt ht.mpr he)
    exact ⟨iff_of_false h₁.not_ge h₂.not_ge, iff_of_true h₁.le h₂.le⟩

/-- Move the new parameter back into the last position of the variable list. -/
private theorem restore {n : ℕ} {a b : Fin n → Obj X Y} {x y : Obj X Y}
    {c d : J → Obj X Y}
    (h : D.diagram.rel (Sum.elim a (Sum.elim (fun _ : Unit => x) c))
      (Sum.elim b (Sum.elim (fun _ : Unit => y) d))) :
    D.diagram.rel (Sum.elim (Fin.snoc a x) c) (Sum.elim (Fin.snoc b y) d) := by
  apply Diagram.select h
  rintro (i | i)
  · cases i using Fin.lastCases with
    | last => exact ⟨Sum.inr (Sum.inl ()), by simp⟩
    | cast i => exact ⟨Sum.inl i, by simp⟩
  · exact ⟨Sum.inr (Sum.inr i), rfl, rfl⟩

private theorem morley_forward (B : Branches D.toSpace) (S T : Index) (n : ℕ)
    {J : Type} [Finite J] {c d : J → Obj X Y} (h : D.diagram.rel c d)
    {P Q : (Fin n → Obj X Y) → Prop}
    (hp : ∀ a b, D.diagram.rel (Sum.elim a c) (Sum.elim b d) → P a → Q b) :
    morley ((B.F S).map (Obj.x (Y := Y))) n P →
      morley ((B.F T).map (Obj.x (Y := Y))) n Q := by
  induction n generalizing J with
  | zero =>
    refine hp Fin.elim0 Fin.elim0 ?_
    apply Diagram.select h
    rintro (i | i)
    · exact Fin.elim0 i
    · exact ⟨i, rfl, rfl⟩
  | succ n ih =>
    rw [morley, morley, Ultrafilter.coe_map, Ultrafilter.coe_map,
      eventually_map, eventually_map]
    intro hP
    obtain ⟨x,hx,hPx⟩ := ((D.above_eventually B S c).and hP).exists
    refine (D.above_eventually B T d).mono fun y hy => ?_
    refine ih (D.above_extend h hx hy) ?_ hPx
    intro a b hab
    exact hp _ _ (D.restore hab)

/-- All finite products of the constructed coheirs agree over the model. -/
theorem sameMorley (hl : D.diagram.Lift) (B : Branches D.toSpace) (S T : Index) :
    letI := D.interpretation
    SameMorley L ((B.F S).map (Obj.x (Y := Y))) ((B.F T).map (Obj.x (Y := Y))) := by
  intro n J _ c φ
  constructor
  · exact D.morley_forward B S T n (D.diagram.refl c)
      (fun _ _ h => (D.formula_iff hl φ h).mp)
  · exact D.morley_forward B T S n (D.diagram.refl c)
      (fun _ _ h => (D.formula_iff hl φ h).mp)

end Simon.Context
