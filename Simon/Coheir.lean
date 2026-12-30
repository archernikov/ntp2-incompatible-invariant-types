module

public import Simon.Statement
public import Mathlib.ModelTheory.Types
public import Mathlib.ModelTheory.Ultraproducts

@[expose] public section

/-!
# Coheirs and their interpretation as complete types

At a fixed point of the small model, evaluate a formula with external
parameters by the inner ultrafilter. The outer ultrafilter selects a
complete type finitely satisfiable in the small model. The membership theorem
identifies this rule with membership in a mathlib complete type over the
ultrapower, in the language naming every element of that ultrapower.
-/

open Filter FirstOrder FirstOrder.Language

noncomputable section
namespace Simon

variable (L : Language.{0,0}) {M Ω Ψ I : Type} [L.Structure M]

/-- Evaluation at an external tuple given by representatives in an ultrapower. -/
def coheir (F : Ultrafilter M) (U : Ultrafilter Ω) (d : Ω → I → M)
    (φ : L.Formula (Unit ⊕ I)) : Prop :=
  ∀ᶠ x in F.toFilter, ∀ᶠ i in U.toFilter, φ.Realize (Sum.elim (fun _ => x) (d i))

theorem coheir_sameOver (F : Ultrafilter M) {U : Ultrafilter Ω} {V : Ultrafilter Ψ}
    {d : Ω → I → M} {e : Ψ → I → M} (h : SameOver L U d V e)
    (φ : L.Formula (Unit ⊕ I)) : coheir L F U d φ ↔ coheir L F V e φ := by
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  have hh := h Unit (fun _ => x) (φ.relabel Sum.swap)
  have sw (y : I → M) : Sum.elim y (fun _ : Unit => x) ∘ Sum.swap =
      Sum.elim (fun _ => x) y := by
    funext z
    cases z <;> rfl
  simpa only [Formula.realize_relabel, sw] using hh

theorem coheir_not (F : Ultrafilter M) (U : Ultrafilter Ω) (d : Ω → I → M)
    (φ : L.Formula (Unit ⊕ I)) :
    coheir L F U d φ.not ↔ ¬coheir L F U d φ := by
  simp only [coheir, Formula.realize_not, Ultrafilter.eventually_not]

theorem coheir_inf (F : Ultrafilter M) (U : Ultrafilter Ω) (d : Ω → I → M)
    (φ ψ : L.Formula (Unit ⊕ I)) :
    coheir L F U d (φ ⊓ ψ) ↔ coheir L F U d φ ∧ coheir L F U d ψ := by
  simp only [coheir, Formula.realize_inf, eventually_and]

/-- A single element of M realizes every member of any finite family.
Both the formula and the index type for its parameter tuple may vary. -/
theorem coheir_finitelySatisfiable (F : Ultrafilter M) (U : Ultrafilter Ω)
    {J : Type} [Finite J] (A : J → Type) (d : ∀ j, Ω → A j → M)
    (φ : ∀ j, L.Formula (Unit ⊕ A j))
    (h : ∀ j, coheir L F U (d j) (φ j)) :
    ∃ x : M, ∀ᶠ i in U.toFilter, ∀ j, (φ j).Realize (Sum.elim (fun _ => x) (d j i)) := by
  obtain ⟨x, hx⟩ := (eventually_all.mpr h).exists
  exact ⟨x, eventually_all.mpr hx⟩

namespace Coheir

/-- The underlying set of an ultrapower, with mathlib's induced structure. -/
abbrev Power (N : Type) (U : Ultrafilter Ω) := U.toFilter.Product (fun _ => N)

def classes (U : Ultrafilter Ω) (d : Ω → I → M) : I → Power M U :=
  fun j => (fun i => d i j)

def diagonal (U : Ultrafilter Ω) (x : M) : Power M U :=
  (fun _ : Ω => x)

theorem los [Nonempty M] (U : Ultrafilter Ω) (d : Ω → I → M) (φ : L.Formula I) :
    φ.Realize (classes U d) ↔ ∀ᶠ i in U.toFilter, φ.Realize (d i) :=
  Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M) φ (fun j i => d i j)

theorem diagonal_elementary [Nonempty M] (U : Ultrafilter Ω) (d : I → M)
    (φ : L.Formula I) : φ.Realize (diagonal U ∘ d) ↔ φ.Realize d :=
  (los L U (fun _ => d) φ).trans eventually_const

theorem model [Nonempty M] (U : Ultrafilter Ω) : Power M U ⊨ L.completeTheory M := by
  apply (Theory.model_iff _).mpr
  intro σ hσ
  exact (Ultraproduct.sentence_realize (u := U) (M := fun _ => M) σ).mpr
    (Eventually.of_forall fun _ => mem_completeTheory.mp hσ)

/-- The complete type given by an ultrafilter on a structure. In its own
ultrapower the class of the identity function realizes this type. -/
def limitType [Nonempty M] (F : Ultrafilter M) :
    (L.completeTheory M).CompleteType Unit :=
  letI := model L (M := M) F
  (L.completeTheory M).typeOf (M := Power M F) (classes F (fun x (_ : Unit) => x))

theorem mem_limitType [Nonempty M] (F : Ultrafilter M) (φ : L.Formula Unit) :
    Formula.equivSentence φ ∈ limitType L F ↔
      ∀ᶠ x in F.toFilter, φ.Realize (fun _ => x) := by
  let := model L (M := M) F
  unfold limitType
  exact (Theory.CompleteType.formula_mem_typeOf (M := Power M F)
    (T := L.completeTheory M) (φ := φ) (v := classes F (fun x _ => x))).trans
    (los L F (fun x _ => x) φ)

variable {N : Type} [L.Structure N]

/-- The complete elementary diagram of N. -/
def theoryOver (N : Type) [L.Structure N] : L[[N]].Theory :=
  letI := constantsOn.structure (id : N → N)
  L[[N]].completeTheory N

/-- A formula with parameters named by constants of the expanded language. -/
def nameParameters (d : I → N) (φ : L.Formula (Unit ⊕ I)) : L[[N]].Formula Unit :=
  BoundedFormula.constantsVarsEquiv.symm (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ d)))

theorem realize_nameParameters (d : I → N) (φ : L.Formula (Unit ⊕ I)) (x : N) :
    letI := constantsOn.structure (id : N → N)
    (nameParameters L d φ).Realize (fun _ => x) ↔ φ.Realize (Sum.elim (fun _ => x) d) := by
  let := constantsOn.structure (id : N → N)
  change (nameParameters L d φ).Realize (fun _ => x) ↔ _
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, nameParameters,
    Equiv.apply_symm_apply]
  apply Iff.trans Formula.realize_relabel
  have he : (Sum.elim (fun a => (L.con a : N)) (fun _ : Unit => x)) ∘
      (Sum.elim Sum.inr (Sum.inl ∘ d)) = Sum.elim (fun _ => x) d := by
    funext z
    cases z <;> rfl
  rw [he]

/-- The complete one-type over N induced by the image of F under e.
For an elementary embedding e this is the coheir over N. -/
def over [Nonempty N] (F : Ultrafilter M) (e : M → N) :
    (theoryOver L N).CompleteType Unit :=
  letI := constantsOn.structure (id : N → N)
  limitType L[[N]] (F.map e)

omit [L.Structure M] in
theorem mem_over [Nonempty N] (F : Ultrafilter M) (e : M → N)
    (d : I → N) (φ : L.Formula (Unit ⊕ I)) :
    Formula.equivSentence (nameParameters L d φ) ∈ over L F e ↔
      ∀ᶠ x in F.toFilter, φ.Realize (Sum.elim (fun _ => e x) d) := by
  let := constantsOn.structure (id : N → N)
  refine (mem_limitType L[[N]] (F.map e) (nameParameters L d φ)).trans ?_
  rw [Ultrafilter.coe_map, eventually_map]
  exact eventually_congr (Eventually.of_forall fun x => realize_nameParameters L d φ (e x))

omit [L.Structure M] in
/-- Every finite collection of sentences belonging to the complete type
has a simultaneous realization in the image of the original model. -/
theorem over_finitelySatisfiable [Nonempty N] (F : Ultrafilter M) (e : M → N)
    {J : Type} [Finite J] (σ : J → L[[N]][[Unit]].Sentence)
    (h : ∀ j, σ j ∈ over L F e) :
    letI := constantsOn.structure (id : N → N)
    ∃ x : M, ∀ j, (Formula.equivSentence.symm (σ j)).Realize (fun _ => e x) := by
  let := constantsOn.structure (id : N → N)
  apply Eventually.exists (f := F.toFilter)
  apply eventually_all.mpr
  intro j
  have hm := (mem_limitType L[[N]] (F.map e) (Formula.equivSentence.symm (σ j))).mp
    (by rw [Equiv.apply_symm_apply]; exact h j)
  exact hm

/-- The actual one-type over the ultrapower associated to the external
evaluation rule. All constants in the ultrapower are named. -/
def ultraType [Nonempty M] (F : Ultrafilter M) (U : Ultrafilter Ω) :
    (theoryOver L (Power M U)).CompleteType Unit :=
  over L F (diagonal U)

/-- Membership in the complete type is exactly the nested ultrafilter
test, independent of the choice of representatives of the parameters. -/
theorem mem_ultraType [Nonempty M] (F : Ultrafilter M) (U : Ultrafilter Ω)
    (d : Ω → I → M) (φ : L.Formula (Unit ⊕ I)) :
    Formula.equivSentence (nameParameters L (classes U d) φ) ∈ ultraType L F U ↔
      coheir L F U d φ := by
  refine (mem_over L F (diagonal U) (classes U d) φ).trans ?_
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  have he : Sum.elim (fun _ : Unit => diagonal U x) (classes U d) =
      classes U (fun i => Sum.elim (fun _ : Unit => x) (d i)) := by
    funext z
    cases z <;> rfl
  rw [he]
  exact los L U _ φ

/-- The formula-by-formula interpretation of equality of types over M
for two tuples in possibly different ultrapowers. -/
theorem sameOver_iff [Nonempty M] (U : Ultrafilter Ω) (d : Ω → I → M)
    (V : Ultrafilter Ψ) (e : Ψ → I → M) :
    SameOver L U d V e ↔
      ∀ (J : Type) [Finite J] (c : J → M) (φ : L.Formula (I ⊕ J)),
        φ.Realize (Sum.elim (classes U d) (diagonal U ∘ c)) ↔
        φ.Realize (Sum.elim (classes V e) (diagonal V ∘ c)) := by
  have aux {W : Type} (T : Ultrafilter W) (f : W → I → M)
      (J : Type) (c : J → M) (φ : L.Formula (I ⊕ J)) :
      φ.Realize (Sum.elim (classes T f) (diagonal T ∘ c)) ↔
        ∀ᶠ i in T.toFilter, φ.Realize (Sum.elim (f i) c) := by
    have he : Sum.elim (classes T f) (diagonal T ∘ c) =
        classes T (fun i => Sum.elim (f i) c) := by
      funext z
      cases z <;> rfl
    rw [he]
    exact los L T _ φ
  simp only [SameOver, aux]

/-- Specialization to the two-parameter formula in the obstruction. -/
theorem mem_pair [Nonempty M] (F : Ultrafilter M) (U : Ultrafilter Ω)
    (d : Ω → Fin 2 → M) (φ : L.Formula (Fin 3)) :
    Formula.equivSentence (nameParameters L (classes U d)
        (φ.relabel ![Sum.inl (), Sum.inr 0, Sum.inr 1])) ∈ ultraType L F U ↔
      ∀ᶠ x in F.toFilter, ∀ᶠ i in U.toFilter, φ.Realize ![x, d i 0, d i 1] := by
  rw [mem_ultraType]
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  apply eventually_congr
  apply Eventually.of_forall
  intro i
  rw [Formula.realize_relabel]
  have hf : Sum.elim (fun _ : Unit => x) (d i) ∘ ![Sum.inl (), Sum.inr 0, Sum.inr 1] =
      ![x, d i 0, d i 1] := by
    funext j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.elim0 m) l) j) j
    all_goals rfl
  rw [hf]

/-- An obstruction distinguishes actual complete types over one common
ultrapower. This also distinguishes the original ultrafilters. -/
theorem obstructs_separates [Nonempty M] {F G : Ultrafilter M}
    (h : Obstructs L F G) : ∃ V : Ultrafilter ℕ, ultraType L F V ≠ ultraType L G V := by
  obtain ⟨φ, _, _, V, d, _, hf, _, hg, _⟩ := h
  refine ⟨V, fun he => ?_⟩
  have hm := (mem_pair L F V d φ).mpr hf
  rw [he] at hm
  have hn : ¬∀ᶠ x in G.toFilter, ∀ᶠ i in V.toFilter, φ.Realize ![x, d i 0, d i 1] := by
    simpa only [Ultrafilter.eventually_not] using hg
  exact hn ((mem_pair L G V d φ).mp hm)

theorem obstructs_ne {F G : Ultrafilter M} (h : Obstructs L F G) : F ≠ G := by
  let : Nonempty M := nonempty_of_neBot F.toFilter
  obtain ⟨V, hv⟩ := obstructs_separates L h
  exact fun e => hv (congrArg (fun p => ultraType L p V) e)

end Coheir
end Simon
