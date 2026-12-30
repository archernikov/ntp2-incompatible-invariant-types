module

public import Simon.PointAPI
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# A finite bound for thinning a row of partial colorings

There are at most m prescribed signs in one entry. A fraction at least
1 / 2^m of all assignments on the union of the supports work for that entry.
We prove the resulting counting bound by an injection. Given an entry and
an assignment, overwrite the assignment on the entry's support. To recover
the input it suffices to record the entry among those now satisfied and
the m old signs.
-/
noncomputable section
namespace Simon

def rowBound (A : Type) (k : ℕ) : ℕ := k * 2 ^ Nat.card A

namespace Colors

theorem large_enough {A : Type} {k w : ℕ} (h : rowBound A k ≤ w) : k ≤ w+1 := by
  have hp : 0 < 2 ^ Nat.card A := Nat.pow_pos (by decide)
  exact (Nat.le_mul_of_pos_right k hp).trans (h.trans (Nat.le_succ _))

theorem finiteSigns {X A : Type} [Fintype X] [Fintype A] {w k : ℕ}
    (hw : rowBound A k ≤ w) (g : Fin (w+1) → A → X) (p : A → Prop)
    (hp : ∀ i j l, g i j = g i l → (p j ↔ p l)) :
    ∃ f : Fin k → Fin (w+1), Function.Injective f ∧
      ∃ pd : X → Prop, ∀ i j, pd (g (f i) j) ↔ p j := by
  classical
  let Good := fun c : X → Prop => {i : Fin (w+1) // ∀ j, c (g i j) ↔ p j}
  by_cases h : ∃ c, k ≤ Fintype.card (Good c)
  · obtain ⟨c, hc⟩ := h
    obtain ⟨f⟩ : Nonempty (Fin k ↪ Good c) :=
      Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
    exact ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective, c,
      fun i => (f i).property⟩
  have hsmall : ∀ c, Nonempty (Good c ↪ Fin k) := by
    intro c
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact (lt_of_not_ge fun hc => h ⟨c,hc⟩).le
  let idx := fun c => (hsmall c).some
  let patch := fun i (c : X → Prop) x =>
    if ∃ j, g i j = x then ∃ j, g i j = x ∧ p j else c x
  have hgood : ∀ i c j, patch i c (g i j) ↔ p j := by
    intro i c j
    unfold patch
    rw [ite_eq_left (show ∃ l, g i l = g i j from ⟨j,rfl⟩)]
    exact ⟨fun ⟨l,hl,pl⟩ => (hp i l j hl).mp pl, fun pj => ⟨j,rfl,pj⟩⟩
  let enc : Fin (w+1) × (X → Prop) → (Fin k × (A → Prop)) × (X → Prop) :=
    fun z => ((idx (patch z.1 z.2) ⟨z.1,hgood z.1 z.2⟩, z.2 ∘ g z.1), patch z.1 z.2)
  have recover : ∀ {c d} (i : Good c) (j : Good d),
      c = d → idx c i = idx d j → i.val = j.val := by
    rintro c _ i j rfl hij
    exact congrArg Subtype.val ((idx c).injective hij)
  have hinj : Function.Injective enc := by
    rintro ⟨i,c⟩ ⟨j,d⟩ he
    simp only [enc, Prod.mk.injEq] at he
    have hij : i = j := recover _ _ he.2 he.1.1
    subst j
    have hcd : c = d := by
      funext x
      by_cases hx : ∃ l, g i l = x
      · obtain ⟨l,rfl⟩ := hx
        exact congrFun he.1.2 l
      · simpa only [patch, ite_eq_right hx] using congrFun he.2 x
    rw [hcd]
  have hc := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hc
  have hu := Nat.le_of_mul_le_mul_right hc Fintype.card_pos
  rw [Fintype.card_fun, Fintype.card_prop, ← Nat.card_eq_fintype_card] at hu
  exact (Nat.not_succ_le_self _ (hu.trans hw)).elim

end Colors

/-- The labels can live in an infinite set. Only their finite union matters. -/
theorem thinSigns {X A : Type} [Finite A] {w k : ℕ} (hw : rowBound A k ≤ w)
    (g : Fin (w+1) → A → X) (p : A → Prop)
    (hp : ∀ i j l, g i j = g i l → (p j ↔ p l)) :
    ∃ f : Fin k → Fin (w+1), Function.Injective f ∧
      ∃ pd : X → Prop, ∀ i j, pd (g (f i) j) ↔ p j := by
  classical
  let := Fintype.ofFinite A
  let z := fun i : Fin (w+1) × A => g i.1 i.2
  let Z := Set.range z
  let : Fintype Z := (Set.finite_range z).fintype
  let gd := fun i j => (⟨g i j, (show g i j ∈ Z from ⟨(i,j),rfl⟩)⟩ : Z)
  obtain ⟨f,hf,d,hd⟩ := Colors.finiteSigns hw gd p
    (fun i j l h => hp i j l (congrArg Subtype.val h))
  refine ⟨f,hf,fun x => ∃ h : x ∈ Z, d ⟨x,h⟩, fun i j => ?_⟩
  exact ⟨fun ⟨_,h⟩ => (hd i j).mp h, fun h => ⟨(gd (f i) j).property, (hd i j).mpr h⟩⟩

end Simon
