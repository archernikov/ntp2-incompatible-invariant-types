module

public import Simon.MainStatement

@[expose] public section

/-!
# Incompatible coheirs

We use the complete theory of a countable structure M and its type spaces.
An ultrafilter on M represents a global coheir: for an external parameter
tuple with type represented by V, first evaluate each section at a fixed
point of M using V, then apply the ultrafilter on M. An ultrafilter on
a tuple space represents only its restriction to the definable subsets
over M unless a different use is specified.
-/
open Filter FirstOrder
namespace Simon

variable (L : Language.{0,0}) {M : Type} [L.Structure M]

/-- Equality of complete types over M. The two tuples can live in
different ultrapowers. All finite lists of named parameters are allowed. -/
def SameOver {I Ω Ψ : Type} (U : Ultrafilter Ω) (a : Ω → I → M)
    (V : Ultrafilter Ψ) (b : Ψ → I → M) : Prop :=
  ∀ (J : Type) [Finite J] (c : J → M) (φ : L.Formula (I ⊕ J)),
    (∀ᶠ i in U.toFilter, φ.Realize (Sum.elim (a i) c)) ↔
    ∀ᶠ j in V.toFilter, φ.Realize (Sum.elim (b j) c)

/-- The finite-array formulation of NTP₂ for Th(M). Excluding a single
finite rectangle for each formula and k is equivalent by compactness. -/
def NoTP2 (M : Type) [L.Structure M] : Prop :=
  ∀ (n m k : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)),
    ∃ r w : ℕ, ∀ d : Fin r → Fin w → Fin m → M,
      (∀ f : Fin r → Fin w, ∃ z, ∀ i, φ.Realize (Sum.elim z (d i (f i)))) →
        ∃ i, ∃ g : Fin k → Fin w, Function.Injective g ∧
          ∃ z, ∀ j, φ.Realize (Sum.elim z (d i (g j)))

/-- Finite Morley products. The most recently added (last) element
is the outermost ultrafilter quantifier. -/
def morley (F : Ultrafilter M) : (n : ℕ) → ((Fin n → M) → Prop) → Prop
  | 0, P => P Fin.elim0
  | n+1, P => ∀ᶠ x in F.toFilter, morley F n fun a => P (Fin.snoc a x)

/-- All finite restrictions of the Morley sequence types over M agree. -/
def SameMorley (F G : Ultrafilter M) : Prop :=
  ∀ (n : ℕ) (J : Type) [Finite J] (c : J → M) (φ : L.Formula (Fin n ⊕ J)),
    morley F n (fun a => φ.Realize (Sum.elim a c)) ↔
    morley G n (fun a => φ.Realize (Sum.elim a c))

/-- The conjunction implies an instance of θ which divides over M,
witnessed by an indiscernible sequence of pairs with disjoint instances.
The implication and the disjointness are first-order universal tests. -/
def DividingBound {Ω : Type} (U : Ultrafilter Ω) (P : Ω → M → Prop)
    (θ : L.Formula (Fin 3)) : Prop :=
  ∃ s : ℕ → Ω → Fin 2 → M,
    (∀ᶠ i in U.toFilter, ∀ x, P i x → θ.Realize ![x, s 0 i 0, s 0 i 1]) ∧
    (∀ j k : ℕ, j < k → ∀ᶠ i in U.toFilter, ∀ x : M,
      θ.Realize ![x, s j i 0, s j i 1] → ¬ θ.Realize ![x, s k i 0, s k i 1]) ∧
    ∀ (n : ℕ) (f g : Fin n → ℕ), StrictMono f → StrictMono g →
      SameOver L U (fun i (j : Fin n × Fin 2) => s (f j.1) i j.2)
                 U (fun i (j : Fin n × Fin 2) => s (g j.1) i j.2)

/-- Two finite restrictions witness incompatibility. The first formula
has two parameters and the second has one. The coheirs also disagree on
the first formula at the same external parameters. Quantification over both margins
of every joint type allows arbitrary moves over M, including dependent ones. -/
def Obstructs (F G : Ultrafilter M) : Prop :=
  ∃ (φ : L.Formula (Fin 3)) (ψ : L.Formula (Fin 2)) (θ : L.Formula (Fin 3))
    (V : Ultrafilter ℕ) (a : ℕ → Fin 2 → M) (b : ℕ → Fin 1 → M),
    (∀ᶠ x in F.toFilter, ∀ᶠ i in V.toFilter, φ.Realize ![x, a i 0, a i 1]) ∧
    (∀ᶠ x in G.toFilter, ∀ᶠ i in V.toFilter, ψ.Realize ![x, b i 0]) ∧
    (∀ᶠ x in G.toFilter, ∀ᶠ i in V.toFilter, ¬φ.Realize ![x, a i 0, a i 1]) ∧
    ∀ (Ω : Type) (U : Ultrafilter Ω) (d : Ω → Fin 2 → M) (e : Ω → Fin 1 → M),
      SameOver L V a U d → SameOver L V b U e →
      DividingBound L U (fun i x =>
        φ.Realize ![x, d i 0, d i 1] ∧ ψ.Realize ![x, e i 0]) θ

end Simon
