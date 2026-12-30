module

public import Simon.ReductionDefs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Homogeneous finite arrays

Only one entry in a given row is ever varied. One can keep the *entire*
other rows fixed. This version of rectangular Ramsey therefore follows by
repeated finite pigeonholing, with asymmetric intermediate widths.
-/

namespace Simon.Diagram

variable {U T R S W V : Type} {D : Diagram U}

private theorem pigeon (C : Type) [Finite C] (k : ℕ) :
    ∃ w : ℕ, ∀ c : Fin (w+1) → C,
      ∃ f : Fin k → Fin (w+1), Function.Injective f ∧ ∀ i j, c (f i) = c (f j) := by
  classical
  let _ := Fintype.ofFinite C
  let w := Fintype.card C * k
  refine ⟨w, fun c => ?_⟩
  by_cases h : ∃ b, k ≤ Fintype.card {i // c i = b}
  · obtain ⟨b, hb⟩ := h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card {i // c i = b} by simpa)
    exact ⟨fun i => (f i).1, Subtype.val_injective.comp f.injective,
      fun i j => (f i).2.trans (f j).2.symm⟩
  have he : ∀ b, Nonempty ({i // c i = b} ↪ Fin k) := by
    intro b
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact le_of_lt (lt_of_not_ge (fun h' => h ⟨b, h'⟩))
  let e := fun b => Classical.choice (he b)
  let g := fun i => (c i, e (c i) ⟨i, rfl⟩)
  have hg : Function.Injective g := by
    intro i j hij
    have h₁ : c i = c j := congrArg Prod.fst hij
    have h₂ : e (c i) ⟨i, rfl⟩ = e (c j) ⟨j, rfl⟩ := congrArg Prod.snd hij
    have h₃ : e (c i) ⟨i, rfl⟩ = e (c i) ⟨j, h₁.symm⟩ := by
      have heq : ∀ b (hh : c j = b), e (c j) ⟨j, rfl⟩ = e b ⟨j, hh⟩ := by
        intro b hh
        cases hh
        rfl
      exact h₂.trans (heq _ h₁.symm)
    exact congrArg Subtype.val ((e _).injective h₃)
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_prod, Fintype.card_fin, w] at hc
  exact (Nat.not_succ_le_self _ hc).elim

/-- Repeating, dropping and reordering coordinates preserves diagram equality. -/
theorem select {I J : Type} {x y : I → U} (h : D.rel x y) {u v : J → U}
    (hs : ∀ j, ∃ i, x i = u j ∧ y i = v j) : D.rel u v := by
  choose f hf using hs
  have hu : x ∘ f = u := funext fun j => (hf j).1
  have hv : y ∘ f = v := funext fun j => (hf j).2
  rw [← hu, ← hv]
  exact D.restrict f h

/-- The allowed coordinate pairs when changing one entry of row i. -/
def Match (B : Bundle U T) (d : R → W → T) (i : R) (j j' : W) (u v : U) : Prop :=
  (∃ b, B.get (d i j) b = u ∧ B.get (d i j') b = v) ∨
    ∃ r, r ≠ i ∧ ∃ s b, B.get (d r s) b = u ∧ B.get (d r s) b = v

/-- Each entry has the same diagram over the union of the other rows. -/
def Uniform (D : Diagram U) (B : Bundle U T) (d : R → W → T) : Prop :=
  ∀ i j j', ∀ {I : Type} {x y : I → U},
    (∀ l, Match B d i j j' (x l) (y l)) → D.rel x y

/-- Restrict to a few rows and decorate each remaining entry by a fixed tuple
of coordinates from rows outside the restriction. -/
theorem Uniform.decorate {A R' W' : Type} {B : Bundle U T} {d : R → W → T}
    (h : D.Uniform B d) (r : R' → R) (hr : Function.Injective r)
    (f : R' → W' → W) (C : Bundle U A) (c : A)
    (hc : ∀ l, ∃ t, (∀ i, t ≠ r i) ∧ ∃ s b, B.get (d t s) b = C.get c l) :
    D.Uniform (B.prod C) (fun i j => (d (r i) (f i j), c)) := by
  intro i j j' I x y hxy
  apply h (r i) (f i j) (f i j')
  intro l
  rcases hxy l with ⟨b, hu, hv⟩ | ⟨t, ht, s, b, hu, hv⟩
  · rcases b with b | b
    · exact Or.inl ⟨b, hu, hv⟩
    · obtain ⟨q, hq, p, a, ha⟩ := hc b
      exact Or.inr ⟨q, hq i, p, a, ha.trans hu, ha.trans hv⟩
  · rcases b with b | b
    · exact Or.inr ⟨r t, hr.ne ht, f t s, b, hu, hv⟩
    · obtain ⟨q, hq, p, a, ha⟩ := hc b
      exact Or.inr ⟨q, hq i, p, a, ha.trans hu, ha.trans hv⟩

/-- The ability to thin each row to any prescribed positive finite width. -/
def Thin (D : Diagram U) (R : Type) : Prop :=
  ∀ {T : Type} (B : Bundle U T) (k : ℕ), ∃ w : ℕ, ∀ d : R → Fin (w+1) → T,
    ∃ f : R → Fin (k+1) → Fin (w+1), (∀ i, Function.Injective (f i)) ∧
      D.Uniform B (fun i j => d i (f i j))

theorem Small.thin_unit (h : D.Small) : D.Thin Unit := by
  intro T B k
  obtain ⟨C,hC,c,hc⟩ := h B.idx
  obtain ⟨w, hw⟩ := pigeon C (k+1)
  refine ⟨w, fun d => ?_⟩
  obtain ⟨f,hf,hg⟩ := hw (fun j => c (B.get (d () j)))
  refine ⟨fun _ => f, fun _ => hf, ?_⟩
  intro i j j' I x y hxy
  apply select (hc _ _ (hg j j'))
  intro l
  rcases hxy l with h₁ | ⟨r,hr,_⟩
  · exact h₁
  · exact (hr (Subsingleton.elim _ _)).elim

/-- When a block is unpacked, its coordinates can still serve as constants
from the other rows. -/
private theorem unpack {Q : Type} [Finite Q] {B : Bundle U T} {d : S → W → T}
    (r : R → S) (a : Q → T)
    (ha : ∀ t s, (∃ i, t = r i) ∨ (∃ q, d t s = a q))
    (h : D.Uniform (B.prod (B.power Q)) (fun i j => (d (r i) j, a)))
    (i : R) (j j' : W) {I : Type} {x y : I → U}
    (hxy : ∀ l, Match B d (r i) j j' (x l) (y l)) : D.rel x y := by
  apply h i j j'
  intro l
  rcases hxy l with ⟨b, hu, hv⟩ | ⟨t, ht, s, b, hu, hv⟩
  · exact Or.inl ⟨Sum.inl b, hu, hv⟩
  rcases ha t s with ⟨k, rfl⟩ | ⟨q, hq⟩
  · exact Or.inr ⟨k, fun hk => ht (congrArg r hk), s, Sum.inl b, hu, hv⟩
  · rw [hq] at hu hv
    exact Or.inl ⟨Sum.inr (q, b), hu, hv⟩

theorem Thin.sum [Finite R] [Finite S] (hR : D.Thin R) (hS : D.Thin S) :
    D.Thin (R ⊕ S) := by
  intro T B k
  obtain ⟨v, hv⟩ := hS (B.prod (B.power (R × Fin (k+1)))) k
  obtain ⟨w, hw⟩ := hR (B.prod (B.power (S × Fin (v+1)))) k
  refine ⟨max w v, fun d => ?_⟩
  let l := Fin.castLE (Nat.succ_le_succ (le_max_left w v))
  let r := Fin.castLE (Nat.succ_le_succ (le_max_right w v))
  let right := fun p : S × Fin (v+1) => d (.inr p.1) (r p.2)
  obtain ⟨f, hf, h₁⟩ := hw (fun i j => (d (.inl i) (l j), right))
  let left := fun p : R × Fin (k+1) => d (.inl p.1) (l (f p.1 p.2))
  obtain ⟨g, hg, h₂⟩ := hv (fun i j => (d (.inr i) (r j), left))
  let z : R ⊕ S → Fin (k+1) → Fin (max w v + 1) :=
    Sum.elim (fun i => l ∘ f i) (fun i => r ∘ g i)
  refine ⟨z, ?_, ?_⟩
  · rintro (i | i)
    · exact (Fin.castLE_injective (Nat.succ_le_succ (le_max_left w v))).comp (hf i)
    · exact (Fin.castLE_injective (Nat.succ_le_succ (le_max_right w v))).comp (hg i)
  · rintro (i | i) j j' I x y hxy
    · refine unpack (d := fun i j => d i (z i j)) Sum.inl right ?_ h₁ i j j' hxy
      rintro (s | s) p
      · exact Or.inl ⟨s, rfl⟩
      · exact Or.inr ⟨(s, g s p), rfl⟩
    · refine unpack (d := fun i j => d i (z i j)) Sum.inr left ?_ h₂ i j j' hxy
      rintro (s | s) p
      · exact Or.inr ⟨(s, p), rfl⟩
      · exact Or.inl ⟨s, rfl⟩

end Simon.Diagram
