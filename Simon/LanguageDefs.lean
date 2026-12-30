module

public import Simon.Diagram
public import Mathlib.ModelTheory.Semantics

@[expose] public section

/-!
# A finite relational presentation

Three unary predicates distinguish the sorts of the disjoint union. The
binary and ternary symbols include the instances used for incompatibility,
as well as the ball relation used to describe a branch over the model.
-/
namespace Simon.Context

open FirstOrder

inductive Symbol : ℕ → Type where
  | sort (i : Fin 3) : Symbol 1
  | col : Symbol 2
  | below : Symbol 2
  | less : Symbol 2
  | ball : Symbol 3
  | interval : Symbol 3

def L : Language.{0,0} := ⟨fun _ => Empty, Symbol⟩

instance noFunctions (n : ℕ) : IsEmpty (L.Functions n) := inferInstanceAs (IsEmpty Empty)

instance finiteRelations : Finite (Σ n, L.Relations n) := by
  let list : Fin 3 ⊕ Fin 5 → (Σ n, L.Relations n) :=
    Sum.elim (fun i => ⟨1, Symbol.sort i⟩)
      ![⟨2, Symbol.col⟩, ⟨2, Symbol.below⟩, ⟨2, Symbol.less⟩, ⟨3, Symbol.ball⟩,
        ⟨3, Symbol.interval⟩]
  apply Finite.of_surjective list
  rintro ⟨n, r⟩
  cases r with
  | sort i => exact ⟨.inl i, rfl⟩
  | col => exact ⟨.inr 0, rfl⟩
  | below => exact ⟨.inr 1, rfl⟩
  | less => exact ⟨.inr 2, rfl⟩
  | ball => exact ⟨.inr 3, rfl⟩
  | interval => exact ⟨.inr 4, rfl⟩

variable {X Y : Type} (D : Context X Y)

def col (x y : Obj X Y) : Prop :=
  tag x = 0 ∧ tag y = 1 ∧ D.R (D.px x) (D.py y)

def below (x u : Obj X Y) : Prop :=
  tag x = 0 ∧ tag u = 2 ∧ (D.level (D.px x) : G) < pt u

def less (_D : Context X Y) (t s : Obj X Y) : Prop :=
  tag t = 2 ∧ tag s = 2 ∧ pt t < pt s

def ball (y c t : Obj X Y) : Prop :=
  tag y = 1 ∧ tag c = 1 ∧ tag t = 2 ∧ pt t ≤ D.v (D.py y) (D.py c)

def interval (x r s : Obj X Y) : Prop :=
  tag x = 0 ∧ tag r = 2 ∧ tag s = 2 ∧
    pt r < (D.level (D.px x) : G) ∧ (D.level (D.px x) : G) < pt s

def relation : ∀ {n}, Symbol n → (Fin n → Obj X Y) → Prop
  | _, .sort i, u => tag (u 0) = i
  | _, .col, u => D.col (u 0) (u 1)
  | _, .below, u => D.below (u 0) (u 1)
  | _, .less, u => D.less (u 0) (u 1)
  | _, .ball, u => D.ball (u 0) (u 1) (u 2)
  | _, .interval, u => D.interval (u 0) (u 1) (u 2)

@[instance_reducible] def interpretation : L.Structure (Obj X Y) where
  funMap := fun f => isEmptyElim f
  RelMap := D.relation

def atom {n : ℕ} (r : Symbol n) : L.Formula (Fin n) :=
  FirstOrder.Language.Relations.formula (L := L) r FirstOrder.Language.Term.var

theorem col_definable :
    letI := D.interpretation
    ∃ φ : L.Formula (Fin 2), ∀ x y : Obj X Y, φ.Realize ![x,y] ↔ D.col x y :=
  ⟨atom .col, fun _ _ => Iff.rfl⟩

theorem below_definable :
    letI := D.interpretation
    ∃ φ : L.Formula (Fin 2), ∀ x u : Obj X Y, φ.Realize ![x,u] ↔ D.below x u :=
  ⟨atom .below, fun _ _ => Iff.rfl⟩

theorem less_definable :
    letI := D.interpretation
    ∃ φ : L.Formula (Fin 2), ∀ t s : Obj X Y, φ.Realize ![t,s] ↔ D.less t s :=
  ⟨atom .less, fun _ _ => Iff.rfl⟩

theorem ball_definable :
    letI := D.interpretation
    ∃ φ : L.Formula (Fin 3), ∀ y c t : Obj X Y, φ.Realize ![y,c,t] ↔ D.ball y c t :=
  ⟨atom .ball, fun _ _ _ => Iff.rfl⟩

theorem interval_definable :
    letI := D.interpretation
    ∃ φ : L.Formula (Fin 3), ∀ x r s : Obj X Y, φ.Realize ![x,r,s] ↔ D.interval x r s :=
  ⟨atom .interval, fun _ _ _ => Iff.rfl⟩

end Simon.Context
