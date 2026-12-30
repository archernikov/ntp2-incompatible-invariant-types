module

public import Simon.Base
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# A countable realization of the extension properties

A point is a finitely supported sequence of natural numbers indexed by rational
levels. Its class at level t is specified by its restriction to indices below t.
A coloring at t and a point each supply a number coding a finite table. The
larger number decides their incidence. We can assign an arbitrarily large code
to a new coloring or to a new coordinate of a point, letting the new element
control all the incidences which the extension axioms leave free.
-/

noncomputable section
namespace Simon
namespace Concrete

abbrev Point := ℚ →₀ ℕ
abbrev Coloring := ℚ × ℕ

local instance : Countable Point := (Finsupp.graph_injective ℚ ℕ).countable

/-- The finite set of indices at which two points differ. -/
def differences (a b : Point) : Finset ℚ :=
  (a.support ∪ b.support).filter (fun i => a i ≠ b i)

theorem mem_differences (a b : Point) (i : ℚ) :
    i ∈ differences a b ↔ a i ≠ b i := by
  simp only [differences, Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_cases ha : a i = 0
  · exact Or.inr (fun hb => h (ha.trans hb.symm))
  · exact Or.inl ha

/-- Agreement ends at the first difference, or never ends for equal points. -/
def value (a b : Point) : WithTop ℚ :=
  if h : (differences a b).Nonempty then ↑((differences a b).min' h) else ⊤

theorem le_value (r : WithTop ℚ) (a b : Point) :
    r ≤ value a b ↔ ∀ i : ℚ, ↑i < r → a i = b i := by
  constructor
  · intro h i hi
    by_contra hne
    have hm := (mem_differences a b i).mpr hne
    rw [value, dite_eq_left (show (differences a b).Nonempty from ⟨i, hm⟩)] at h
    exact (not_lt_of_ge (h.trans (WithTop.coe_le_coe.mpr
      (Finset.min'_le _ i hm)))) hi
  · intro h
    rw [value]
    split
    · rename_i hs
      exact le_of_not_gt fun hlt =>
        (mem_differences a b _).mp ((differences a b).min'_mem hs) (h _ hlt)
    · exact le_top

theorem value_symm (a b : Point) : value a b = value b a := by
  apply eq_of_forall_le_iff
  intro r
  simp only [le_value, eq_comm]

theorem value_top (a b : Point) : value a b = ⊤ ↔ a = b := by
  rw [← top_le_iff, le_value]
  exact ⟨fun h => Finsupp.ext fun i => h i (WithTop.coe_lt_top i),
    fun h _ _ => by rw [h]⟩

theorem value_ultra (a b c : Point) :
    min (value a b) (value b c) ≤ value a c := by
  rw [le_value]
  intro i hi
  exact ((le_value _ a b).mp (min_le_left _ (value b c)) i hi).trans
    ((le_value _ b c).mp (min_le_right (value a b) _) i hi)

/-- Coordinates strictly below t. -/
def trunc (t : ℚ) (a : Point) : Point := a.filter (· < t)

theorem trunc_eq (t : ℚ) (a b : Point) :
    trunc t a = trunc t b ↔ (t : WithTop ℚ) ≤ value a b := by
  rw [le_value]
  simp only [WithTop.coe_lt_coe]
  constructor
  · intro h i hi
    simpa [trunc, Finsupp.filter_apply, hi] using DFunLike.congr_fun h i
  · intro h
    apply Finsupp.ext
    intro i
    by_cases hi : i < t
    · simp [trunc, hi, h i hi]
    · simp [trunc, hi]

/-- A finite table may be encoded with an arbitrarily large number, by
padding its code with the second coordinate of a pairing function. -/
def tableId {α : Type} [Countable α] : Finset α → ℕ :=
  (exists_injective_nat (Finset α)).choose

def lookup {α : Type} [Countable α] (n : ℕ) (a : α) : Prop :=
  ∃ S : Finset α, tableId S = (Nat.unpair n).1 ∧ a ∈ S

theorem large_code {α : Type} [Countable α] (S : Finset α) (k : ℕ) :
    ∃ n > k, ∀ a, lookup n a ↔ a ∈ S := by
  refine ⟨Nat.pair (tableId S) (k+1),
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.right_le_pair _ _), ?_⟩
  intro a
  simp only [lookup, Nat.unpair_pair]
  constructor
  · rintro ⟨T, hT, ha⟩
    have hinj : Function.Injective (@tableId α _) :=
      (exists_injective_nat (Finset α)).choose_spec
    exact hinj hT ▸ ha
  · exact fun ha => ⟨S, rfl, ha⟩

def weight (a : Point) : ℕ := a.support.sup (fun i => a i)

theorem le_weight (a : Point) (i : ℚ) : a i ≤ weight a := by
  by_cases h : a i = 0
  · rw [h]
    exact Nat.zero_le _
  · exact Finset.le_sup (f := fun j => a j) (Finsupp.mem_support_iff.mpr h)

def incidence (x : Coloring) (a : Point) : Prop :=
  if x.2 < weight (trunc x.1 a) then lookup (weight (trunc x.1 a)) x
  else lookup x.2 (trunc x.1 a)

theorem color (x : Coloring) (a b : Point) (h : (x.1 : WithTop ℚ) ≤ value a b) :
    incidence x a ↔ incidence x b := by
  unfold incidence
  rw [(trunc_eq _ _ _).mpr h]

/-- Use a code larger than every relevant prefix weight and old color index.
A prefix enters the table exactly when its prescribed class has color one. -/
theorem freshColoring (t : ℚ) (A : Finset Coloring) (B : Finset Point)
    (p : Point → Prop)
    (hp : ∀ a ∈ B, ∀ b ∈ B, (t : WithTop ℚ) ≤ value a b → (p a ↔ p b)) :
    ∃ x ∉ A, x.1 = t ∧ ∀ b ∈ B, incidence x b ↔ p b := by
  classical
  let S := (B.filter p).image (trunc t)
  let w := fun b => weight (trunc t b)
  obtain ⟨n, hn, ht⟩ := large_code S (max (A.sup Prod.snd) (B.sup w))
  refine ⟨(t,n), ?_, rfl, ?_⟩
  · intro h
    have hle : n ≤ A.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    exact (not_le_of_gt hn) (hle.trans (le_max_left _ _))
  · intro b hb
    have hlt : weight (trunc t b) < n :=
      lt_of_le_of_lt ((Finset.le_sup (f := w) hb).trans (le_max_right _ _)) hn
    change (if n < weight (trunc t b) then lookup (weight (trunc t b)) (t,n)
      else lookup n (trunc t b)) ↔ p b
    rw [ite_eq_right (not_lt_of_ge hlt.le), ht]
    constructor
    · intro h
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
      obtain ⟨haB, hpa⟩ := Finset.mem_filter.mp ha
      exact (hp a haB b hb ((trunc_eq _ _ _).mp he)).mp hpa
    · intro h
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb,h⟩, rfl⟩

/-- Preserve all entries below s and insert the new code at s. -/
def extend (c : Point) (s : ℚ) (n : ℕ) : Point := (trunc s c).update s n

theorem extend_below (c : Point) (s : ℚ) (n : ℕ) (i : ℚ) (hi : i < s) :
    extend c s n i = c i := by
  simp [extend, Finsupp.update_apply, hi.ne, trunc, hi]

theorem extend_at (c : Point) (s : ℚ) (n : ℕ) : extend c s n s = n := by
  simp [extend, Finsupp.update_apply]

theorem value_extend (c b : Point) (s : ℚ) (n : ℕ) (hb : b s < n) :
    value (extend c s n) b = min (s : WithTop ℚ) (value c b) := by
  apply eq_of_forall_le_iff
  intro r
  rw [le_min_iff, le_value, le_value]
  constructor
  · intro h
    have hs : r ≤ ↑s := by
      apply le_of_not_gt
      intro hs
      exact hb.ne' ((extend_at c s n).symm.trans (h s hs))
    refine ⟨hs, ?_⟩
    intro i hi
    exact (extend_below c s n i (WithTop.coe_lt_coe.mp (hi.trans_le hs))).symm.trans
      (h i hi)
  · rintro ⟨hs, h⟩ i hi
    exact (extend_below c s n i (WithTop.coe_lt_coe.mp (hi.trans_le hs))).trans (h i hi)

theorem weight_extend (c : Point) (s t : ℚ) (n : ℕ) (hn : weight c ≤ n) (h : s < t) :
    weight (trunc t (extend c s n)) = n := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    simp only [trunc, Finsupp.filter_apply, extend, Finsupp.update_apply]
    split
    · split
      · exact le_rfl
      · split
        · exact (le_weight c i).trans hn
        · exact Nat.zero_le _
    · exact Nat.zero_le _
  · have he : trunc t (extend c s n) s = n := by
      rw [trunc, Finsupp.filter_apply, ite_eq_left h, extend_at]
    exact he.symm.le.trans (le_weight (trunc t (extend c s n)) s)

/-- The code at s dominates all coordinates of c, the s-coordinates of B
and the indices in A. Thus the new point has the exact desired distances
and controls the color at every prescribed level above s. -/
theorem freshPoint (c : Point) (s : ℚ) (A : Finset Coloring) (B : Finset Point)
    (p : Coloring → Prop) :
    ∃ y, (∀ b ∈ B, value y b = min (s : WithTop ℚ) (value c b)) ∧
      ∀ x ∈ A, s < x.1 → (incidence x y ↔ p x) := by
  classical
  let w := fun b : Point => b s
  obtain ⟨n, hn, ht⟩ := large_code (A.filter p)
    (max (weight c) (max (A.sup Prod.snd) (B.sup w)))
  have hc := lt_of_le_of_lt (le_max_left _ _) hn
  have hAB := lt_of_le_of_lt (le_max_right _ _) hn
  refine ⟨extend c s n, ?_, ?_⟩
  · intro b hb
    exact value_extend c b s n
      (lt_of_le_of_lt ((Finset.le_sup (f := w) hb).trans (le_max_right _ _)) hAB)
  · intro x hx hs
    have hlt : x.2 < n :=
      lt_of_le_of_lt ((Finset.le_sup (f := Prod.snd) hx).trans (le_max_left _ _)) hAB
    rw [incidence, weight_extend c s x.1 n hc.le hs, ite_eq_left hlt, ht]
    simp [hx]

def model : Space Coloring Point where
  v := value
  level := Prod.fst
  R := incidence
  symm := value_symm
  top := value_top
  ultra := value_ultra
  color := color
  freshX := freshColoring
  freshY := freshPoint

end Concrete

theorem model_exists :
    ∃ (X Y : Type), Countable X ∧ Countable Y ∧ Nonempty Y ∧ Nonempty (Space X Y) :=
  ⟨Concrete.Coloring, Concrete.Point, inferInstance,
    (Finsupp.graph_injective ℚ ℕ).countable, ⟨0⟩, ⟨Concrete.model⟩⟩

end Simon
