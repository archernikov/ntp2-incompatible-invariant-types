module

public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Sum

@[expose] public section

/-!
# Countable back-and-forth

Extend matching finite tuples alternately in the two directions. Matching
formulas ensure consistency on repeated coordinates, so the countable
union of these finite correspondences is a well-defined isomorphism.
-/
open FirstOrder FirstOrder.Language
namespace Simon

def Matches (L : Language.{0,0}) {M N I : Type} [L.Structure M] [L.Structure N]
    (a : I → M) (b : I → N) : Prop :=
  ∀ φ : L.Formula I, φ.Realize a ↔ φ.Realize b

def Forth (L : Language.{0,0}) (M N : Type) [L.Structure M] [L.Structure N] : Prop :=
  ∀ {I : Type} [Finite I] (a : I → M) (b : I → N), Matches L a b →
    ∀ x : M, ∃ y : N, Matches L (Sum.elim (fun _ : Unit => x) a)
      (Sum.elim (fun _ : Unit => y) b)

namespace BackForth

variable {L : Language.{0,0}} {M N : Type} [L.Structure M] [L.Structure N]

/-- A partial correspondence presented by finite tuples.
The model may be finite, so coordinates may repeat. -/
private structure Stage (L : Language.{0,0}) (M N : Type) [L.Structure M] [L.Structure N] where
  I : Type
  finite : Finite I
  a : I → M
  b : I → N
  agree : Matches L a b

attribute [local instance] Stage.finite

private def Stage.pairs (p : Stage L M N) (x : M) (y : N) :=
  ∃ i, p.a i = x ∧ p.b i = y

private theorem Stage.unique (p : Stage L M N) {x : M} {y z : N}
    (h : p.pairs x y) (h' : p.pairs x z) : y = z := by
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨j, hj, rfl⟩ := h'
  have he := p.agree ((Term.var i).equal (Term.var j))
  rw [Formula.realize_equal, Formula.realize_equal] at he
  exact he.mp (hi.trans hj.symm)

/-- First include x in the domain, then y in the range. -/
private theorem advance (f : Forth L M N) (g : Forth L N M)
    (p : Stage L M N) (x : M) (y : N) :
    ∃ q : Stage L M N, (∀ a b, p.pairs a b → q.pairs a b) ∧
      (∃ b, q.pairs x b) ∧ ∃ a, q.pairs a y := by
  obtain ⟨y', h⟩ := f p.a p.b p.agree x
  obtain ⟨x', h'⟩ := g (Sum.elim (fun _ : Unit => y') p.b)
    (Sum.elim (fun _ : Unit => x) p.a) (fun φ => (h φ).symm) y
  let q : Stage L M N :=
    ⟨Unit ⊕ Unit ⊕ p.I, inferInstance,
      Sum.elim (fun _ => x') (Sum.elim (fun _ => x) p.a),
      Sum.elim (fun _ => y) (Sum.elim (fun _ => y') p.b), fun φ => (h' φ).symm⟩
  exact ⟨q, fun _ _ ⟨i, ha, hb⟩ => ⟨.inr (.inr i), ha, hb⟩,
    ⟨y', .inr (.inl ()), rfl, rfl⟩, ⟨x', .inl (), rfl, rfl⟩⟩

/-- The union is functional by agreement on equality, and elementary
because every finite list of coordinate pairs occurs at one stage. -/
private theorem union_iso (P : ℕ → Stage L M N)
    (inc : ∀ i x y, (P i).pairs x y → (P (i+1)).pairs x y)
    (dom : ∀ x, ∃ y n, (P n).pairs x y) (ran : ∀ y, ∃ x n, (P n).pairs x y) :
    Nonempty (M ≃[L] N) := by
  have extend {i j : ℕ} (h : i ≤ j) {x y} (p : (P i).pairs x y) : (P j).pairs x y := by
    induction j, h using Nat.le_induction with
    | base => exact p
    | succ n _ ih => exact inc n x y ih
  choose u k hk using dom
  have hsur : Function.Surjective u := by
    intro y
    obtain ⟨x, n, h⟩ := ran y
    exact ⟨x, (P (max (k x) n)).unique (extend (le_max_left _ _) (hk x))
      (extend (le_max_right _ _) h)⟩
  have hel {n : ℕ} (φ : L.Formula (Fin n)) (a : Fin n → M) :
      φ.Realize (u ∘ a) ↔ φ.Realize a := by
    let t := Finset.univ.sup (k ∘ a)
    have hit (i : Fin n) : (P t).pairs (a i) (u (a i)) :=
      extend (Finset.le_sup (f := k ∘ a) (Finset.mem_univ i)) (hk (a i))
    unfold Stage.pairs at hit
    choose d ha hb using hit
    have he := (P t).agree (φ.relabel d)
    rw [Formula.realize_relabel, Formula.realize_relabel,
      show (P t).a ∘ d = a from funext ha,
      show (P t).b ∘ d = u ∘ a from funext hb] at he
    exact he.symm
  let E : M ↪ₑ[L] N := ⟨u, @hel⟩
  exact ⟨⟨_root_.Equiv.ofBijective E ⟨E.injective, hsur⟩,
    fun f x => E.map_fun f x, fun r x => E.map_rel r x⟩⟩

end BackForth
open BackForth

/-- Matching tuples with the one-element extension property both ways
give an isomorphism of countable structures. -/
theorem back_forth (L : Language.{0,0}) (M N : Type) [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] [Countable M] [Countable N]
    (empty : Matches L (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N))
    (f : Forth L M N) (g : Forth L N M) : Nonempty (M ≃[L] N) := by
  obtain ⟨a, ha⟩ := exists_surjective_nat M
  obtain ⟨b, hb⟩ := exists_surjective_nat N
  let start : Stage L M N := ⟨Fin 0, inferInstance, Fin.elim0, Fin.elim0, empty⟩
  choose step hs using fun (n : ℕ) (p : Stage L M N) => advance f g p (a n) (b n)
  let P : ℕ → Stage L M N := Nat.rec (motive := fun _ => Stage L M N) start step
  refine union_iso P (fun i => (hs i (P i)).1) ?_ ?_
  · intro x
    obtain ⟨n, rfl⟩ := ha x
    obtain ⟨y, h⟩ := (hs n (P n)).2.1
    exact ⟨y, n+1, h⟩
  · intro y
    obtain ⟨n, rfl⟩ := hb y
    obtain ⟨x, h⟩ := (hs n (P n)).2.2
    exact ⟨x, n+1, h⟩

end Simon
