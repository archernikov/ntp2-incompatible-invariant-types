module

public import Simon.Base
public import Mathlib.Basic.Finite.Sum

@[expose] public section

/-!
# Finite diagrams and the hypothesis on single elements

A bundle records the underlying finite tuple of elements for a value of a
possibly structured type. Coordinates are indexed by an arbitrary finite type,
so adjoining a block of parameters only requires a disjoint sum of indices.
-/
namespace Simon

structure Bundle (U T : Type) where
  idx : Type
  fin : Finite idx
  get : T → idx → U

attribute [instance] Bundle.fin

namespace Bundle

variable {U A B : Type}

def one (U : Type) : Bundle U U := ⟨Unit, inferInstance, fun a _ => a⟩

def prod (F : Bundle U A) (G : Bundle U B) : Bundle U (A × B) :=
  ⟨F.idx ⊕ G.idx, inferInstance, fun t => Sum.elim (F.get t.1) (G.get t.2)⟩

def power (F : Bundle U A) (I : Type) [Finite I] : Bundle U (I → A) :=
  ⟨I × F.idx, inferInstance, fun t i => F.get (t i.1) i.2⟩

end Bundle

structure Diagram (U : Type) where
  rel {I : Type} : (I → U) → (I → U) → Prop
  refl {I : Type} (x : I → U) : rel x x
  symm {I : Type} {x y : I → U} : rel x y → rel y x
  trans {I : Type} {x y z : I → U} : rel x y → rel y z → rel x z
  restrict {I J : Type} {x y : I → U} (f : J → I) :
    rel x y → rel (x ∘ f) (y ∘ f)

namespace Diagram

variable {U : Type} (D : Diagram U)

/-- A finite partial isomorphism extends over one more element. -/
def Lift : Prop :=
  ∀ {I : Type} [Finite I] {x y : I → U}, D.rel x y → ∀ a : U,
    ∃ b : U, D.rel (Sum.elim (fun _ : Unit => b) y) (Sum.elim (fun _ : Unit => a) x)

/-- There are only finitely many diagram classes in each finite arity. -/
def Small : Prop :=
  ∀ (I : Type) [Finite I], ∃ (C : Type) (_ : Finite C) (color : (I → U) → C),
    ∀ x y, color x = color y → D.rel x y

/-- The two-row hypothesis, with any requested number of retained entries. -/
def Single : Prop :=
  ∀ {T : Type} (B : Bundle U T) (k : ℕ), ∃ w : ℕ,
    ∀ (d e : Fin (w+1) → T) (a : U),
    (∀ i j, D.rel ((B.prod B).get (d i, e j)) ((B.prod B).get (d 0, e 0))) →
    (∃ f : Fin k → Fin (w+1), Function.Injective f ∧ ∃ a' : U, ∀ i,
      D.rel (((Bundle.one U).prod B).get (a', d (f i)))
        (((Bundle.one U).prod B).get (a, d 0))) ∨
    (∃ f : Fin k → Fin (w+1), Function.Injective f ∧ ∃ a' : U, ∀ i,
      D.rel (((Bundle.one U).prod B).get (a', e (f i)))
        (((Bundle.one U).prod B).get (a, e 0)))

end Diagram
end Simon
