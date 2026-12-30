module

public import Simon.MorleySemantics
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Placing an elementary extension in an ultrapower over its base

Use one variable for each element of the extension and one parameter for
each element of the base. Every finite part of this diagram is realized
in the base, by elementarity. An ultrafilter on the assignments that
contains all these requirements gives the desired embedding by Łoś.
-/

open Filter FirstOrder FirstOrder.Language

noncomputable section
namespace Simon.Coheir

variable (L : Language.{0,0}) {M N : Type} [L.Structure M] [L.Structure N] [Nonempty M]

/-- Keep the M-variables as parameters. Only the finitely many N-variables
that actually occur in the formula need to be quantified. -/
private theorem trace_exists (e : M ↪ₑ[L] N) (φ : L.Formula (M ⊕ N))
    (h : φ.Realize (Sum.elim e id)) : ∃ f : N → M, φ.Realize (Sum.elim id f) := by
  classical
  let S := φ.freeVarFinset
  let r : S → M ⊕ S := fun i => Sum.elim Sum.inl (fun _ => Sum.inr i) i.val
  let ψ : L.Formula (M ⊕ S) := φ.restrictFreeVar r
  let z : S → N := fun i => Sum.elim e id i.val
  have hz : ψ.Realize (Sum.elim e z) := by
    exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := r) (v := Sum.elim e z)
      (xs := default) (Sum.elim e id) (by rintro ⟨m|n, _⟩ <;> rfl)).mpr h
  have hm : (ψ.iExs S).Realize (id : M → M) :=
    (e.map_formula _ id).mp (Formula.realize_iExs.mpr ⟨z, hz⟩)
  obtain ⟨w, hw⟩ := Formula.realize_iExs.mp hm
  let f : N → M := fun n => if hn : Sum.inr n ∈ S then w ⟨_, hn⟩ else Classical.choice inferInstance
  refine ⟨f, (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := r)
    (v := Sum.elim id w) (xs := default) (Sum.elim id f) ?_).mp hw⟩
  rintro ⟨m|n, hn⟩
  · rfl
  · change Sum.inr n ∈ S at hn
    change w ⟨_, hn⟩ = f n
    unfold f
    rw [dite_eq_left hn]

/-- The induced ultrafilter on assignments contains the full diagram. -/
private theorem diagram_filter (e : M ↪ₑ[L] N) :
    ∃ U : Ultrafilter (N → M), ∀ φ : L.Formula (M ⊕ N),
      (∀ᶠ f in U.toFilter, φ.Realize (Sum.elim id f)) ↔ φ.Realize (Sum.elim e id) := by
  classical
  let S := {φ : L.Formula (M ⊕ N) // φ.Realize (Sum.elim e id)}
  have finite (A : Finset S) : ∃ f : N → M, ∀ φ ∈ A, φ.val.Realize (Sum.elim id f) := by
    let ψ := Formula.iInf (fun p : A => p.val.val)
    have hψ : ψ.Realize (Sum.elim e id) := Formula.realize_iInf.mpr (fun p => p.val.property)
    obtain ⟨f, hf⟩ := trace_exists L e ψ hψ
    exact ⟨f, fun φ hφ => Formula.realize_iInf.mp hf ⟨φ, hφ⟩⟩
  choose f hf using finite
  let U := (Ultrafilter.of (atTop : Filter (Finset S))).map f
  have holds (φ : L.Formula (M ⊕ N)) (hφ : φ.Realize (Sum.elim e id)) :
      ∀ᶠ g in U.toFilter, φ.Realize (Sum.elim id g) := by
    let p : S := ⟨φ, hφ⟩
    unfold U
    rw [Ultrafilter.coe_map, eventually_map]
    apply Eventually.filter_mono (Ultrafilter.of_le atTop)
    exact (eventually_ge_atTop ({p} : Finset S)).mono fun A hA =>
      hf A p (hA (Finset.mem_singleton_self _))
  refine ⟨U, fun φ => ⟨?_, holds φ⟩⟩
  intro h
  by_contra hn
  obtain ⟨g, hg, hng⟩ := (h.and (holds φ.not hn)).exists
  exact hng hg

/-- Every elementary extension embeds elementarily into an ultrapower
of its base, and the embedding agrees with the diagonal on the base. -/
theorem intoPower (e : M ↪ₑ[L] N) :
    ∃ (Ω : Type) (U : Ultrafilter Ω) (g : N ↪ₑ[L] Power M U),
      ∀ x, g (e x) = diagonal U x := by
  obtain ⟨U, hU⟩ := diagram_filter L e
  let g := classes U (id : (N → M) → N → M)
  have diagram (φ : L.Formula (M ⊕ N)) :
      φ.Realize (Sum.elim (diagonal U) g) ↔ φ.Realize (Sum.elim e id) := by
    have h : Sum.elim (diagonal U) g = classes U (fun f : N → M => Sum.elim id f) := by
      funext i
      rcases i with m|n <;> rfl
    rw [h]
    exact (los L U _ φ).trans (hU φ)
  have hel {n : ℕ} (φ : L.Formula (Fin n)) (d : Fin n → N) :
      φ.Realize (g ∘ d) ↔ φ.Realize d := by
    have h := diagram (φ.relabel (Sum.inr ∘ d))
    rw [Formula.realize_relabel, Formula.realize_relabel] at h
    exact h
  refine ⟨N → M, U, ⟨g, @hel⟩, fun x => ?_⟩
  let y : L.Term (M ⊕ N) := Term.var (Sum.inr (e x))
  let t : L.Term (M ⊕ N) := Term.var (Sum.inl x)
  have h := diagram (y.equal t)
  simp only [y, t, Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq] at h
  exact h.mpr trivial

end Simon.Coheir
