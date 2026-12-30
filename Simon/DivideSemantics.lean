module

public import Simon.Statement
public import Simon.Coheir

@[expose] public section

/-!
# Dividing witnesses inside ultrapowers

The tests in DividingBound take place on representatives. Here we transfer
them to a sequence of pairs of actual elements of the ultrapower. Every
formula with finitely many parameters from the diagonal copy of M has the
same truth value on increasing subsequences of equal length. Both the
implication and pairwise disjointness hold at every point of the ultrapower.
-/

open Filter FirstOrder FirstOrder.Language

noncomputable section
namespace Simon

variable (L : Language.{0,0}) {M N N' I Ω Ψ : Type}

namespace Coheir

def element (U : Ultrafilter Ω) (f : Ω → M) : Power M U := f

theorem representatives (U : Ultrafilter Ω) (d : I → Power M U) :
    ∃ f : Ω → I → M, classes U f = d := by
  have h : ∀ j, ∃ p : Ω → M, element U p = d j := fun j => Quotient.exists_rep (d j)
  choose p hp using h
  exact ⟨fun i j => p j i, funext hp⟩

variable [L.Structure M] [Nonempty M]

theorem los_pair (U : Ultrafilter Ω) (f : Ω → M) (d : Ω → Fin 2 → M)
    (φ : L.Formula (Fin 3)) :
    φ.Realize ![element U f, classes U d 0, classes U d 1] ↔
      ∀ᶠ i in U.toFilter, φ.Realize ![f i, d i 0, d i 1] := by
  have he : ![element U f, classes U d 0, classes U d 1] =
      classes U (fun i => ![f i, d i 0, d i 1]) := by
    funext j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.elim0 m) l) j) j
    all_goals rfl
  rw [he]
  exact los L U _ φ

theorem los_single (U : Ultrafilter Ω) (f : Ω → M) (d : Ω → Fin 1 → M)
    (ψ : L.Formula (Fin 2)) :
    ψ.Realize ![element U f, classes U d 0] ↔
      ∀ᶠ i in U.toFilter, ψ.Realize ![f i, d i 0] := by
  have he : ![element U f, classes U d 0] = classes U (fun i => ![f i, d i 0]) := by
    funext j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => Fin.elim0 m) j) j
    all_goals rfl
  rw [he]
  exact los L U _ ψ

end Coheir
open Coheir

variable [L.Structure M] [Nonempty M]

/-- Transfer a general dividing bound to the ultrapower. It suffices
that every representative satisfying Q satisfies the premise on a large set. -/
theorem DividingBound.inPower {U : Ultrafilter Ω} {P : Ω → M → Prop}
    {θ : L.Formula (Fin 3)} (h : DividingBound L U P θ)
    (Q : Power M U → Prop) (hQ : ∀ f : Ω → M, Q (element U f) → ∀ᶠ i in U.toFilter, P i (f i)) :
    DividingWitness L (diagonal U) Q θ := by
  obtain ⟨s, hfirst, hdisj, hind⟩ := h
  refine ⟨fun j => classes U (s j), ?_, ?_, ?_⟩
  · intro n f g hf hg
    exact (sameOver_iff L U _ U _).mp (hind n f g hf hg)
  · intro x
    obtain ⟨f, rfl⟩ : ∃ f : Ω → M, element U f = x := Quotient.exists_rep x
    intro hx
    apply (los_pair L U f (s 0) θ).mpr
    exact (hfirst.and (hQ f hx)).mono (fun i hi => hi.1 (f i) hi.2)
  · intro j k hjk x
    obtain ⟨f, rfl⟩ : ∃ f : Ω → M, element U f = x := Quotient.exists_rep x
    intro hx hy
    have h₁ := (los_pair L U f (s j) θ).mp hx
    have h₂ := (los_pair L U f (s k) θ).mp hy
    rcases lt_or_gt_of_ne hjk with hlt|hlt
    · obtain ⟨i, hi, h₃, h₄⟩ := ((hdisj j k hlt).and (h₁.and h₂)).exists
      exact hi (f i) h₃ h₄
    · obtain ⟨i, hi, h₃, h₄⟩ := ((hdisj k j hlt).and (h₂.and h₁)).exists
      exact hi (f i) h₃ h₄

theorem DividingBound.conjunction {U : Ultrafilter Ω}
    {d : Ω → Fin 2 → M} {e : Ω → Fin 1 → M}
    {φ θ : L.Formula (Fin 3)} {ψ : L.Formula (Fin 2)}
    (h : DividingBound L U (fun i x =>
      φ.Realize ![x, d i 0, d i 1] ∧ ψ.Realize ![x, e i 0]) θ) :
    DividingWitness L (diagonal U) (fun x : Power M U =>
      φ.Realize ![x, classes U d 0, classes U d 1] ∧ ψ.Realize ![x, classes U e 0]) θ := by
  apply DividingBound.inPower L h
  intro f hf
  exact ((los_pair L U f d φ).mp hf.1).and ((los_single L U f e ψ).mp hf.2)

namespace Coheir

/-- Formula membership with parameters in the actual ultrapower. -/
def accepting (F : Ultrafilter M) (U : Ultrafilter Ω) (d : I → Power M U)
    (φ : L.Formula (Unit ⊕ I)) : Prop :=
  Formula.equivSentence (nameParameters L d φ) ∈ ultraType L F U

/-- Invariance of these complete types, even across different ultrapowers. -/
theorem accepting_iff (F : Ultrafilter M) {U : Ultrafilter Ω} {V : Ultrafilter Ψ}
    {d : I → Power M U} {e : I → Power M V}
    (h : EqualTypeOver L (diagonal U) (diagonal V) d e) (φ : L.Formula (Unit ⊕ I)) :
    accepting L F U d φ ↔ accepting L F V e φ := by
  obtain ⟨f, rfl⟩ := representatives U d
  obtain ⟨g, rfl⟩ := representatives V e
  have hfg := (sameOver_iff L U f V g).mpr h
  exact (mem_ultraType L F U f φ).trans
    ((coheir_sameOver L F hfg φ).trans (mem_ultraType L F V g φ).symm)

theorem mem_single (F : Ultrafilter M) (U : Ultrafilter Ω)
    (e : Ω → Fin 1 → M) (ψ : L.Formula (Fin 2)) :
    accepting L F U (classes U e) (ψ.relabel ![Sum.inl (), Sum.inr 0]) ↔
      ∀ᶠ x in F.toFilter, ∀ᶠ i in U.toFilter, ψ.Realize ![x, e i 0] := by
  rw [accepting, mem_ultraType]
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  apply eventually_congr
  apply Eventually.of_forall
  intro i
  rw [Formula.realize_relabel]
  have he : Sum.elim (fun _ : Unit => x) (e i) ∘ ![Sum.inl (), Sum.inr 0] = ![x, e i 0] := by
    funext j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => Fin.elim0 m) j) j
    all_goals rfl
  rw [he]

/-- The two formulas belong to the designated types, which disagree on
the first formula at the same parameters. -/
def Restrictions (F G : Ultrafilter M) (U : Ultrafilter Ω)
    (d : Fin 2 → Power M U) (e : Fin 1 → Power M U)
    (φ : L.Formula (Fin 3)) (ψ : L.Formula (Fin 2)) : Prop :=
  accepting L F U d (φ.relabel ![Sum.inl (), Sum.inr 0, Sum.inr 1]) ∧
  accepting L G U e (ψ.relabel ![Sum.inl (), Sum.inr 0]) ∧
  ¬accepting L G U d (φ.relabel ![Sum.inl (), Sum.inr 0, Sum.inr 1])

theorem Restrictions.move {F G : Ultrafilter M} {U : Ultrafilter Ω} {V : Ultrafilter Ψ}
    {a : Fin 2 → Power M V} {b : Fin 1 → Power M V}
    {d : Fin 2 → Power M U} {e : Fin 1 → Power M U}
    {φ : L.Formula (Fin 3)} {ψ : L.Formula (Fin 2)}
    (h : Restrictions L F G V a b φ ψ)
    (hd : EqualTypeOver L (diagonal V) (diagonal U) a d)
    (he : EqualTypeOver L (diagonal V) (diagonal U) b e) :
    Restrictions L F G U d e φ ψ :=
  ⟨(accepting_iff L F hd _).mp h.1, (accepting_iff L G he _).mp h.2.1,
    fun hg => h.2.2 ((accepting_iff L G hd _).mpr hg)⟩

end Coheir

/-- A semantic obstruction. Each joint choice of the parameter tuples in
any ultrapower with the prescribed marginal types gives a conjunction
implying a dividing formula. No independence of the two tuples is used. -/
def SemanticObstruction (F G : Ultrafilter M) : Prop :=
  ∃ (φ : L.Formula (Fin 3)) (ψ : L.Formula (Fin 2)) (θ : L.Formula (Fin 3))
    (V : Ultrafilter ℕ) (a : Fin 2 → Power M V) (b : Fin 1 → Power M V),
    Restrictions L F G V a b φ ψ ∧
    ∀ (W : Type) (U : Ultrafilter W) (d : Fin 2 → Power M U) (e : Fin 1 → Power M U),
      EqualTypeOver L (diagonal V) (diagonal U) a d →
      EqualTypeOver L (diagonal V) (diagonal U) b e →
      Restrictions L F G U d e φ ψ ∧
      DividingWitness L (diagonal U) (fun x : Power M U =>
        φ.Realize ![x, d 0, d 1] ∧ ψ.Realize ![x, e 0]) θ

theorem Obstructs.semantic {F G : Ultrafilter M} (h : Obstructs L F G) :
    SemanticObstruction L F G := by
  obtain ⟨φ, ψ, θ, V, a, b, hf, hg, hn, hd⟩ := h
  have hneg : ¬∀ᶠ x in G.toFilter, ∀ᶠ i in V.toFilter, φ.Realize ![x, a i 0, a i 1] := by
    simpa only [Ultrafilter.eventually_not] using hn
  have r : Restrictions L F G V (classes V a) (classes V b) φ ψ :=
    ⟨(mem_pair L F V a φ).mpr hf, (mem_single L G V b ψ).mpr hg,
      fun he => hneg ((mem_pair L G V a φ).mp he)⟩
  refine ⟨φ, ψ, θ, V, classes V a, classes V b, r, ?_⟩
  intro W U d e h₁ h₂
  refine ⟨Restrictions.move L r h₁ h₂, ?_⟩
  obtain ⟨f, rfl⟩ := representatives U d
  obtain ⟨g, rfl⟩ := representatives U e
  have hf' := (sameOver_iff L V a U f).mpr h₁
  have hg' := (sameOver_iff L V b U g).mpr h₂
  exact DividingBound.conjunction L (d := f) (e := g) (hd W U f g hf' hg')

end Simon
