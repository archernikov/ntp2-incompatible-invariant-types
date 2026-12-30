module

public import Simon.Model
public import Simon.BranchDefs
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Order.Filter.AtTopBot.Prod
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Omitted branches and independent color assignments

Use the coordinates 0, 1, ... of a point to approximate a binary sequence with
nonzero digits. No finitely supported point follows a branch indefinitely.
Every finite prescription can thus be met by one coloring at a sufficiently
high level. An ultrafilter containing all the tails of the finite prescriptions
yields the required ultrafilter on colorings.
-/
noncomputable section
open Filter
open scoped Classical
namespace Simon
namespace Concrete

abbrev Path := ℕ → Bool

/-- The infinite branch has digit 1 or 2 at natural indices, zero elsewhere. -/
def digit (η : Path) (i : ℚ) : ℕ :=
  if h : ∃ k : ℕ, (k : ℚ) = i then (if η h.choose then 2 else 1) else 0

theorem digit_nat (η : Path) (k : ℕ) :
    digit η k = if η k then 2 else 1 := by
  have h : ∃ j : ℕ, (j : ℚ) = k := ⟨k, rfl⟩
  have he : h.choose = k := Nat.cast_injective (R := ℚ) h.choose_spec
  rw [digit, dite_eq_left h, he]

/-- The approximation of length n retains the coordinates strictly below n. -/
def approx (η : Path) (n : ℕ) : Point :=
  Finsupp.onFinset ((Finset.range n).image fun k : ℕ => (k : ℚ))
    (fun i : ℚ => if i < (n : ℚ) then digit η i else 0) (by
      intro i h
      by_cases hi : i < (n : ℚ)
      · rw [ite_eq_left hi] at h
        by_cases he : ∃ k : ℕ, (k : ℚ) = i
        · obtain ⟨k, rfl⟩ := he
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.cast_lt.mp hi), rfl⟩
        · exact (h (by rw [digit, dite_eq_right he])).elim
      · exact (h (ite_eq_right hi)).elim)

theorem approx_apply (η : Path) (n : ℕ) (i : ℚ) :
    approx η n i = if i < (n : ℚ) then digit η i else 0 :=
  Finsupp.onFinset_apply

theorem approx_nat (η : Path) {n k : ℕ} (hk : k < n) :
    approx η n (k : ℚ) = if η k then 2 else 1 := by
  rw [approx_apply, ite_eq_left (Nat.cast_lt.mpr hk), digit_nat]

theorem trunc_approx (η : Path) {n m : ℕ} (hn : n ≤ m) :
    trunc (n : ℚ) (approx η m) = approx η n := by
  apply Finsupp.ext
  intro i
  rw [trunc, Finsupp.filter_apply, approx_apply, approx_apply]
  by_cases hi : i < (n : ℚ)
  · rw [ite_eq_left hi, ite_eq_left (hi.trans_le (Nat.cast_le.mpr hn)), ite_eq_left hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem cauchy_approx (η : Path) (t : ℚ) :
    ∃ c, ∀ᶠ n : ℕ in atTop, (t : WithTop ℚ) ≤ value (approx η n) c := by
  obtain ⟨k, hk⟩ := exists_nat_gt t
  refine ⟨approx η k, (eventually_ge_atTop k).mono ?_⟩
  intro n hn
  apply le_trans (WithTop.coe_le_coe.mpr hk.le)
  exact (trunc_eq _ _ _).mp ((trunc_approx η hn).trans (trunc_approx η le_rfl).symm)

theorem different_paths (η θ : Path) (hne : η ≠ θ) :
    ∀ᶠ n : ℕ in atTop, approx η n ≠ approx θ n := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine (eventually_gt_atTop k).mono ?_
  intro n hn h
  have he := DFunLike.congr_fun h (k : ℚ)
  rw [approx_nat η hn, approx_nat θ hn] at he
  cases h₁ : η k <;> cases h₂ : θ k <;> simp [h₁, h₂] at he hk

theorem omitted (η : Path) (a : Point) :
    ∀ᶠ n : ℕ in atTop, trunc (n : ℚ) a ≠ approx η n := by
  have h : ∃ k : ℕ, (k : ℚ) ∉ a.support := by
    by_cases hs : a.support.Nonempty
    · obtain ⟨k, hk⟩ := exists_nat_gt (a.support.max' hs)
      exact ⟨k, fun hm => hk.not_ge (Finset.le_max' _ _ hm)⟩
    · exact ⟨0, fun hm => hs ⟨_,hm⟩⟩
  obtain ⟨k, hk⟩ := h
  refine (eventually_gt_atTop k).mono ?_
  intro n hn he
  have hh := DFunLike.congr_fun he (k : ℚ)
  rw [trunc, Finsupp.filter_apply, ite_eq_left (Nat.cast_lt.mpr hn),
    Finsupp.notMem_support_iff.mp hk, approx_nat η hn] at hh
  split at hh <;> contradiction

/-- A bound, finitely many points to be colored zero and finitely many paths
whose eventual colors are prescribed. -/
abbrev Request := ℚ × Finset Point × Finset Path

def satisfies (S : Set Path) (d : Request) (x : Coloring) : Prop :=
  d.1 < x.1 ∧ (∀ y ∈ d.2.1, ¬ incidence x y) ∧
    ∀ η ∈ d.2.2, ∀ᶠ m : ℕ in atTop, incidence x (approx η m) ↔ η ∈ S

/-- At a sufficiently high natural level the requested branches have distinct
prefixes and no point in the finite list has one of these prefixes. -/
theorem can_satisfy (S : Set Path) (d : Request) : ∃ x, satisfies S d x := by
  obtain ⟨t, B, E⟩ := d
  obtain ⟨k, hk⟩ := exists_nat_gt t
  have h₁ : ∀ᶠ n : ℕ in atTop, ∀ η ∈ E, ∀ a ∈ B, trunc (n : ℚ) a ≠ approx η n := by
    apply (eventually_all_finset E).mpr
    intro η _
    exact (eventually_all_finset B).mpr fun a _ => omitted η a
  have h₂ : ∀ᶠ n : ℕ in atTop, ∀ η ∈ E, ∀ θ ∈ E, approx η n = approx θ n → η = θ := by
    apply (eventually_all_finset E).mpr
    intro η _
    apply (eventually_all_finset E).mpr
    intro θ _
    by_cases h : η = θ
    · exact Eventually.of_forall fun _ _ => h
    · exact (different_paths η θ h).mono fun _ hn he => (hn he).elim
  obtain ⟨n, hn, hsep, hinj⟩ := ((eventually_ge_atTop k).and (h₁.and h₂)).exists
  let p := fun a : Point => ∃ η ∈ E, η ∈ S ∧ trunc (n : ℚ) a = approx η n
  let C := B ∪ E.image (fun η => approx η n)
  have hp : ∀ a ∈ C, ∀ b ∈ C, ((n : ℚ) : WithTop ℚ) ≤ value a b → (p a ↔ p b) := by
    intro a _ b _ hab
    unfold p
    rw [(trunc_eq _ _ _).mpr hab]
  obtain ⟨x, _, hx, hxC⟩ := freshColoring (n : ℚ) ∅ C p hp
  refine ⟨x, ?_, ?_, ?_⟩
  · change t < x.1
    rw [hx]
    exact hk.trans_le (Nat.cast_le.mpr hn)
  · intro a ha h
    obtain ⟨η, hη, _, he⟩ := (hxC a (Finset.mem_union_left _ ha)).mp h
    exact hsep η hη a ha he
  · intro η hη
    have ha : approx η n ∈ C :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun θ => approx θ n) hη)
    refine (eventually_ge_atTop n).mono ?_
    intro m hm
    have hval : (x.1 : WithTop ℚ) ≤ value (approx η m) (approx η n) := by
      rw [hx, ← trunc_eq, trunc_approx η hm, trunc_approx η (le_refl n)]
    rw [color _ _ _ hval, hxC _ ha]
    unfold p
    rw [trunc_approx η (le_refl n)]
    constructor
    · rintro ⟨θ, hθ, hS, he⟩
      rw [hinj η hη θ hθ he]
      exact hS
    · exact fun h => ⟨η, hη, h, rfl⟩

/-- Take an ultrafilter extending the upper tails of the directed set of
finite requests. Push it forward by a choice of one witness per request. -/
def family (S : Set Path) : Ultrafilter Coloring :=
  (Ultrafilter.of (atTop : Filter Request)).map fun d => (can_satisfy S d).choose

theorem family_eventually (S : Set Path) (d : Request) (P : Coloring → Prop)
    (h : ∀ e ≥ d, ∀ x, satisfies S e x → P x) :
    ∀ᶠ x in (family S).toFilter, P x := by
  rw [family, Ultrafilter.coe_map, eventually_map]
  apply Eventually.filter_mono (Ultrafilter.of_le atTop)
  exact (eventually_ge_atTop d).mono fun e he => h e he _ (can_satisfy S e).choose_spec

theorem family_high (S : Set Path) (t : ℚ) :
    ∀ᶠ x in (family S).toFilter, t < x.1 := by
  apply family_eventually S (t, ∅, ∅)
  intro e he x hx
  exact lt_of_le_of_lt he.1 hx.1

theorem family_zero (S : Set Path) (y : Point) :
    ∀ᶠ x in (family S).toFilter, ¬ incidence x y := by
  apply family_eventually S (0, {y}, ∅)
  intro e he x hx
  exact hx.2.1 y (Finset.singleton_subset_iff.mp he.2.1)

theorem family_code (S : Set Path) (η : Path) :
    η ∈ S ↔ ∀ᶠ x in (family S).toFilter, ∀ᶠ n : ℕ in atTop, incidence x (approx η n) := by
  have h : ∀ᶠ x in (family S).toFilter, ∀ᶠ n : ℕ in atTop,
      incidence x (approx η n) ↔ η ∈ S := by
    apply family_eventually S (0, ∅, {η})
    intro e he x hx
    exact hx.2.2 η (Finset.singleton_subset_iff.mp he.2.2)
  constructor
  · intro hS
    exact h.mono fun _ hx => hx.mono fun _ hn => hn.mpr hS
  · intro hR
    obtain ⟨x, hx, hxR⟩ := (h.and hR).exists
    obtain ⟨n, hn, hnR⟩ := (hx.and hxR).exists
    exact hn.mp hnR

def branches : Branches model where
  b := approx
  F := family
  cauchy := cauchy_approx
  high := family_high
  zero := family_zero
  code := family_code

end Concrete

theorem branches_exist :
    ∃ (X Y : Type) (_ : Countable X) (_ : Countable Y) (_ : Nonempty Y)
      (D : Space X Y), Nonempty (Branches D) :=
  ⟨Concrete.Coloring, Concrete.Point, inferInstance,
    (Finsupp.graph_injective ℚ ℕ).countable, ⟨0⟩, Concrete.model, ⟨Concrete.branches⟩⟩

end Simon
