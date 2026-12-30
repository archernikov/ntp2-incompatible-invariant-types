module

public import Simon.Statement
public import Simon.LanguageDefs
public import Simon.BranchDefs
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-!
# Bounds from the two marginal types

The two point coordinates belong to the same ball at each base level,
as witnessed by a center in the base model. These assertions are copied
separately from the two marginal types. Nothing is assumed about the joint
type of the moved tuples.
-/

open Filter FirstOrder
namespace Simon.Context

variable {X Y I J Ω : Type} (D : Context X Y)

def pair (B : Branches D.toSpace) (η : ℕ → Bool) (n : ℕ) : Fin 2 → Obj X Y :=
  ![Obj.y (B.b η n), Obj.t (↑(n : ℚ))]

def onePoint (B : Branches D.toSpace) (η : ℕ → Bool) (n : ℕ) : Fin 1 → Obj X Y :=
  ![Obj.y (B.b η n)]

/-- Transfer an atomic test with a specified list of coordinates and
parameters. -/
private theorem transferAtom [Finite J] {n : ℕ} {U : Ultrafilter Ω}
    {a : ℕ → I → Obj X Y} {d : Ω → I → Obj X Y} (c : J → Obj X Y)
    (s : Symbol n) (σ : Fin n → I ⊕ J) :
    letI := D.interpretation
    SameOver L (hyperfilter ℕ) a U d →
    (∀ᶠ m in (hyperfilter ℕ).toFilter, D.relation s (Sum.elim (a m) c ∘ σ)) →
    ∀ᶠ i in U.toFilter, D.relation s (Sum.elim (d i) c ∘ σ) := by
  let := D.interpretation
  intro h ht
  have hr := (h J c ((atom s).relabel σ)).mp
    (ht.mono fun _ hm => Language.Formula.realize_relabel.mpr hm)
  exact hr.mono fun _ hi => Language.Formula.realize_relabel.mp hi

private theorem transferBall {U : Ultrafilter Ω} {a : ℕ → I → Obj X Y}
    {d : Ω → I → Obj X Y} (j : I) (c : Y) (s : ℚ) :
    letI := D.interpretation
    SameOver L (hyperfilter ℕ) a U d →
    (∀ᶠ m in atTop, D.ball (a m j) (.y c) (.t s)) →
    ∀ᶠ i in U.toFilter, (s : G) ≤ D.v (D.py (d i j)) c := by
  let := D.interpretation
  intro h ht
  have hr := D.transferAtom (I := I) ![Obj.y c, Obj.t s] .ball
    ![Sum.inl j, Sum.inr 0, Sum.inr 1] h (ht.filter_mono Nat.hyperfilter_le_atTop)
  exact hr.mono fun _ hi => hi.2.2.2

theorem margins (B : Branches D.toSpace) (η : ℕ → Bool)
    (U : Ultrafilter Ω) (d : Ω → Fin 2 → Obj X Y) (e : Ω → Fin 1 → Obj X Y) :
    letI := D.interpretation
    SameOver L (hyperfilter ℕ) (D.pair B η) U d →
    SameOver L (hyperfilter ℕ) (D.onePoint B η) U e →
    (∀ᶠ i in U.toFilter, pt (d i 1) ≠ ⊤) ∧
      ∀ r : ℚ, ∀ᶠ i in U.toFilter, (r : G) < pt (d i 1) ∧
        (r : G) < D.v (D.py (d i 0)) (D.py (e i 0)) := by
  let := D.interpretation
  intro hd he
  constructor
  · have ht : ∀ᶠ m in (hyperfilter ℕ).toFilter, D.less (D.pair B η m 1) (.t ⊤) :=
      Eventually.of_forall fun m => ⟨rfl,rfl,WithTop.coe_lt_top (m : ℚ)⟩
    have hr := D.transferAtom ![Obj.t ⊤] .less ![Sum.inl 1, Sum.inr 0] hd ht
    exact hr.mono fun _ hi => hi.2.2.ne
  intro r
  obtain ⟨k,hk⟩ := exists_nat_gt r
  have hl : ∀ᶠ m in (hyperfilter ℕ).toFilter, D.less (.t r) (D.pair B η m 1) :=
    ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop).mono fun _ hm =>
      ⟨rfl,rfl,WithTop.coe_lt_coe.mpr (hk.trans_le (Nat.cast_le.mpr hm))⟩
  have hu := D.transferAtom ![Obj.t r] .less ![Sum.inr 0, Sum.inl 1] hd hl
  obtain ⟨c,hc⟩ := B.cauchy η (r+1)
  have h₁ := D.transferBall 0 c (r+1) hd (hc.mono fun _ hm => ⟨rfl,rfl,rfl,hm⟩)
  have h₂ := D.transferBall 0 c (r+1) he (hc.mono fun _ hm => ⟨rfl,rfl,rfl,hm⟩)
  refine (hu.and (h₁.and h₂)).mono ?_
  rintro i ⟨hi,hb,he'⟩
  refine ⟨hi.2.2, ?_⟩
  rw [D.symm _ c] at he'
  have hlt : (r : G) < ↑(r+1) := WithTop.coe_lt_coe.mpr (lt_add_one r)
  exact hlt.trans_le ((le_min hb he').trans (D.ultra _ c _))

end Simon.Context
