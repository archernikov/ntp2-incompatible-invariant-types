module

public import Simon.Statement
public import Mathlib.ModelTheory.Types

@[expose] public section

/-! A common elementary extension on which the types are already distinct. -/
open Filter FirstOrder FirstOrder.Language
namespace Simon

/-- A countable model in a finite relational language, and coheirs
indexed by all subsets of Cantor space. They are already distinct on
one common elementary extension. -/
def Counterexample : Prop :=
  ∃ (K : Language.{0,0}) (_ : ∀ n, IsEmpty (K.Functions n))
    (_ : Finite (Σ n, K.Relations n)) (N : Type) (_ : Countable N)
    (_ : Nonempty N) (_ : K.Structure N) (F : Index → Ultrafilter N),
    Infinite N ∧ Cardinal.Categorical.{0,0,0} Cardinal.aleph0 (K.completeTheory N) ∧
    NoTP2 K N ∧
    (∃ (P : Type) (_ : Nonempty P) (_ : K.Structure P) (e : N → P),
      (∀ (I : Type) (d : I → N) (φ : K.Formula I), φ.Realize (e ∘ d) ↔ φ.Realize d) ∧
      Represented K F P e) ∧
    (∀ S T, SameMorley K (F S) (F T)) ∧
    ∀ S T, S ≠ T → (Obstructs K (F S) (F T) ∨ Obstructs K (F T) (F S))

end Simon
