module

public import Mathlib.ModelTheory.Types
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

/-!
# Incompatible invariant types with the same Morley sequence type

The theory is ℵ₀-categorical and the language is finite and relational.
A global coheir is specified by an ultrafilter on the base model.
The same trace rule gives its complete restriction to each elementary
extension. The obstruction below quantifies over both parameter tuples
independently of their joint type.

All definitions in this file use only Mathlib. The comparison target is
the last theorem. The solution proves it independently.
-/
open Filter FirstOrder FirstOrder.Language
noncomputable section

namespace Simon

/-- Subsets of Cantor space index the family. -/
abbrev Index := Set (ℕ → Bool)

/-- Complete types over N. The displayed trace rule fixes their values
on every formula with parameters in N. In particular every finite
conjunction in the type has a realization in the image of M. -/
def Represented (K : Language.{0,0}) {M : Type} (F : Index → Ultrafilter M)
    (N : Type) [K.Structure N] (e : M → N) : Prop :=
  letI := constantsOn.structure (id : N → N)
  ∃ p : Index → (K[[N]].completeTheory N).CompleteType Unit,
    Function.Injective p ∧
    ∀ S (φ : K[[N]].Formula Unit),
      Formula.equivSentence φ ∈ p S ↔ ∀ᶠ x in (F S).toFilter, φ.Realize (fun _ => e x)

variable (L : Language.{0,0}) {M N N' I Ω Ψ : Type}

/-- Two tuples have the same type over a common base, as tested by all
formulas and all finite lists of elements from the base. -/
def EqualTypeOver [L.Structure N] [L.Structure N'] (e : M → N) (e' : M → N')
    (a : I → N) (a' : I → N') : Prop :=
  ∀ (J : Type) [Finite J] (c : J → M) (φ : L.Formula (I ⊕ J)),
    φ.Realize (Sum.elim a (e ∘ c)) ↔ φ.Realize (Sum.elim a' (e' ∘ c))

def IndiscerniblePairs [L.Structure N] (e : M → N) (s : ℕ → Fin 2 → N) : Prop :=
  ∀ (n : ℕ) (f g : Fin n → ℕ), StrictMono f → StrictMono g →
    EqualTypeOver L e e (fun j : Fin n × Fin 2 => s (f j.1) j.2)
      (fun j : Fin n × Fin 2 => s (g j.1) j.2)

/-- P implies the first instance of a formula with pairwise inconsistent
instances along a sequence indiscernible over the base. -/
def DividingWitness [L.Structure N] (e : M → N) (P : N → Prop)
    (θ : L.Formula (Fin 3)) : Prop :=
  ∃ s : ℕ → Fin 2 → N, IndiscerniblePairs L e s ∧
    (∀ x : N, P x → θ.Realize ![x, s 0 0, s 0 1]) ∧
    ∀ j k : ℕ, j ≠ k → ∀ x : N,
      θ.Realize ![x, s j 0, s j 1] → ¬θ.Realize ![x, s k 0, s k 1]

end Simon

namespace Simon.Coheir

variable (L : Language.{0,0}) {M N P : Type}
  [L.Structure M] [L.Structure N] [L.Structure P] {n : ℕ}

/-- All formulas in the new variable, with the previous tuple and any
finite parameter list from the base. -/
def Step (F : Ultrafilter M) (e : M ↪ₑ[L] N) (a : Fin n → N) (z : N) : Prop :=
  ∀ (J : Type) [Finite J] (c : J → M) (φ : L.Formula (Unit ⊕ (Fin n ⊕ J))),
    φ.Realize (Sum.elim (fun _ => z) (Sum.elim a (e ∘ c))) ↔
      ∀ᶠ x in F.toFilter, φ.Realize (Sum.elim (fun _ => e x) (Sum.elim a (e ∘ c)))

/-- Each last entry is a coheir realization over the preceding tuple. -/
def IsMorley (F : Ultrafilter M) (e : M ↪ₑ[L] N) :
    (n : ℕ) → (Fin n → N) → Prop
  | 0, _ => True
  | n+1, a => IsMorley F e n (Fin.init a) ∧ Step L F e (Fin.init a) (a (Fin.last n))

end Simon.Coheir

namespace Simon
variable (L : Language.{0,0}) {M : Type} [L.Structure M]

/-- Absence of TP₂ in every model of the complete theory.
On each path we ask only for finite consistency. -/
def NTP₂ (M : Type) [L.Structure M] : Prop :=
  ∀ (N : Type*) [L.Structure N] [Nonempty N] [N ⊨ L.completeTheory M]
    (n m k : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (d : ℕ → ℕ → Fin m → N),
    (∀ f : ℕ → ℕ, ∀ r : ℕ, ∃ z, ∀ i < r, φ.Realize (Sum.elim z (d i (f i)))) →
      ∃ i, ∃ g : Fin k → ℕ, Function.Injective g ∧
        ∃ z, ∀ j, φ.Realize (Sum.elim z (d i (g j)))

/-- Morley sequences of each finite length exist. Any two of the same
length have the same type over the base, even for different coheirs. -/
def CommonMorley (F : Index → Ultrafilter M) : Prop :=
  (∀ S n, ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N) (a : Fin n → N),
    Coheir.IsMorley L (F S) e n a) ∧
  ∀ S T n (N P : Type) [L.Structure N] [L.Structure P]
    (e : M ↪ₑ[L] N) (f : M ↪ₑ[L] P) (a : Fin n → N) (b : Fin n → P),
    Coheir.IsMorley L (F S) e n a → Coheir.IsMorley L (F T) f n b →
    EqualTypeOver L e f a b

/-- The two formulas belong to the specified coheirs. For every joint
placement with the given marginal types, their conjunction implies a
dividing formula in a further elementary extension. -/
def Incompatible (F G : Ultrafilter M) : Prop :=
  ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N)
    (a : Fin 2 → N) (b : Fin 1 → N)
    (φ : L.Formula (Fin 3)) (ψ : L.Formula (Fin 2)) (θ : L.Formula (Fin 3)),
    (∀ᶠ x in F.toFilter, φ.Realize ![e x, a 0, a 1]) ∧
    (∀ᶠ x in G.toFilter, ψ.Realize ![e x, b 0]) ∧
    ∀ (P : Type) [L.Structure P] (f : M ↪ₑ[L] P) (d : Fin 2 → P) (c : Fin 1 → P),
      EqualTypeOver L e f a d → EqualTypeOver L e f b c →
      ∃ (Q : Type) (_ : L.Structure Q) (g : P ↪ₑ[L] Q),
        DividingWitness L (g ∘ f) (fun x =>
          φ.Realize ![x, g (d 0), g (d 1)] ∧ ψ.Realize ![x, g (c 0)]) θ

/-- An ultrafilter F on M specifies the global coheir by its trace rule
in every elementary extension. These restrictions are complete one-types. -/
def Coheirs (F : Index → Ultrafilter M) : Prop :=
  ∀ (N : Type) [L.Structure N] (e : M ↪ₑ[L] N),
    letI := constantsOn.structure (id : N → N)
    ∀ S, ∃ p : (L[[N]].completeTheory N).CompleteType Unit,
      (∀ φ : L[[N]].Formula Unit,
        Formula.equivSentence φ ∈ p ↔ ∀ᶠ x in (F S).toFilter, φ.Realize (fun _ => e x)) ∧
      ∀ (J : Type) [Finite J] (φ : J → L[[N]].Formula Unit),
        (∀ j, Formula.equivSentence (φ j) ∈ p) →
        ∃ x : M, ∀ j, (φ j).Realize (fun _ => e x)

/-- Coheir membership is invariant under equality of parameter types over M,
even when the parameters lie in different elementary extensions. -/
def Invariant (F : Ultrafilter M) : Prop :=
  ∀ (N P I : Type) [L.Structure N] [L.Structure P]
    (e : M ↪ₑ[L] N) (f : M ↪ₑ[L] P) (a : I → N) (b : I → P),
    EqualTypeOver L e f a b → ∀ φ : L.Formula (Unit ⊕ I),
      (∀ᶠ x in F.toFilter, φ.Realize (Sum.elim (fun _ => e x) a)) ↔
      ∀ᶠ x in F.toFilter, φ.Realize (Sum.elim (fun _ => f x) b)

/-- Theorem 1.1. The coheirs are already distinct on a common extension. -/
def MainResult : Prop :=
  ∃ (K : Language.{0,0}) (_ : ∀ n, IsEmpty (K.Functions n))
    (_ : Finite (Σ n, K.Relations n)) (N : Type) (_ : Countable N)
    (_ : Nonempty N) (_ : K.Structure N) (F : Index → Ultrafilter N),
    Infinite N ∧ Cardinal.Categorical.{0,0,0} Cardinal.aleph0 (K.completeTheory N) ∧
    NTP₂.{0} K N ∧ Coheirs K F ∧ (∀ S, Invariant K (F S)) ∧
    (∃ (P : Type) (_ : K.Structure P) (e : N ↪ₑ[K] P), Represented K F P e) ∧
    CommonMorley K F ∧
    ∀ S T, S ≠ T → Incompatible K (F S) (F T) ∨ Incompatible K (F T) (F S)

end Simon

namespace Simon

/-- Theorem 1.1. The same Morley sequence type over a countable model
occurs for a family of pairwise incompatible coheirs indexed by all
subsets of Cantor space. -/
theorem incompatible_invariant_types : MainResult := by sorry

end Simon
