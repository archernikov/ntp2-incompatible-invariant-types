module

public import Simon.Coheir
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.Basic.Finite.Sum

@[expose] public section

/-!
# Finite Morley sequences of a coheir

A finite tuple in an elementary extension is a Morley sequence when each
entry realizes the restriction of the coheir to the base and all earlier
entries. We prove that such tuples exist by iterated ultrapowers and that
their complete types over the base are exactly the nested ultrafilter
tests in `Simon.morley`.
-/

open Filter FirstOrder FirstOrder.Language
noncomputable section
namespace Simon.Coheir

variable (L : Language.{0,0}) {M N P : Type}
  [L.Structure M] [L.Structure N] [L.Structure P] {n : ℕ}

/-- A step realizes precisely the restriction of the actual one-type over N. -/
theorem step_iff_mem_over [Nonempty N] (F : Ultrafilter M) (e : M ↪ₑ[L] N)
    (a : Fin n → N) (z : N) :
    Step L F e a z ↔
      ∀ (J : Type) [Finite J] (c : J → M) (φ : L.Formula (Unit ⊕ (Fin n ⊕ J))),
        φ.Realize (Sum.elim (fun _ => z) (Sum.elim a (e ∘ c))) ↔
        Formula.equivSentence (nameParameters L (Sum.elim a (e ∘ c)) φ) ∈ over L F e := by
  simp only [Step, mem_over]

/- The two permutations used in the recursion. First treat the last entry
as the distinguished variable. After taking its trace, move it into the
parameter block, leaving the preceding tuple as variables. -/
private def lastVariable (n : ℕ) (J : Type) :
    Fin (n+1) ⊕ J → Unit ⊕ (Fin n ⊕ J) :=
  Sum.elim (Fin.lastCases (Sum.inl ()) (fun i => Sum.inr (Sum.inl i)))
    (fun j => Sum.inr (Sum.inr j))

private def lastParameter (n : ℕ) (J : Type) :
    Fin (n+1) ⊕ J → Fin n ⊕ (Unit ⊕ J) :=
  Sum.elim (Fin.lastCases (Sum.inr (Sum.inl ())) Sum.inl)
    (fun j => Sum.inr (Sum.inr j))

private theorem lastVariable_apply {A J : Type} (a : Fin n → A) (z : A) (c : J → A) :
    Sum.elim (fun _ => z) (Sum.elim a c) ∘ lastVariable n J =
      Sum.elim (Fin.snoc a z) c := by
  funext i
  rcases i with i|j
  · refine Fin.lastCases ?_ (fun l => ?_) i <;> simp [lastVariable]
  · rfl

private theorem lastParameter_apply {A J : Type} (a : Fin n → A) (z : A) (c : J → A) :
    Sum.elim a (Sum.elim (fun _ => z) c) ∘ lastParameter n J =
      Sum.elim (Fin.snoc a z) c := by
  funext i
  rcases i with i|j
  · refine Fin.lastCases ?_ (fun l => ?_) i <;> simp [lastParameter]
  · rfl

/-- The newest entry is the outermost ultrafilter quantifier. After
choosing its trace x the induction hypothesis uses x as an extra parameter. -/
theorem realize_morley (F : Ultrafilter M) (e : M ↪ₑ[L] N)
    (a : Fin n → N) (h : IsMorley L F e n a)
    {J : Type} [Finite J] (c : J → M) (φ : L.Formula (Fin n ⊕ J)) :
    φ.Realize (Sum.elim a (e ∘ c)) ↔ morley F n (fun b => φ.Realize (Sum.elim b c)) := by
  induction n generalizing J with
  | zero =>
    have hs : Sum.elim a (e ∘ c) = e ∘ Sum.elim Fin.elim0 c := by
      funext i
      rcases i with i|j
      · exact Fin.elim0 i
      · rfl
    rw [hs, e.map_formula, morley]
  | succ n ih =>
    rw [IsMorley] at h
    have hs := h.2 J c (φ.relabel (lastVariable n J))
    simp only [Formula.realize_relabel, lastVariable_apply, Fin.snoc_init_self] at hs
    rw [morley]
    refine hs.trans (eventually_congr (Eventually.of_forall ?_))
    intro x
    have h' := ih (Fin.init a) h.1 (Sum.elim (fun _ : Unit => x) c)
      (φ.relabel (lastParameter n J))
    have hcomp : e ∘ Sum.elim (fun _ : Unit => x) c =
        Sum.elim (fun _ => e x) (e ∘ c) := Sum.comp_elim _ _ _
    simpa only [hcomp, Formula.realize_relabel, lastParameter_apply] using h'


/-- Elementary maps preserve all previous coheir steps. -/
theorem step_map {F : Ultrafilter M} {e : M ↪ₑ[L] N} {a : Fin n → N} {z : N}
    (g : N ↪ₑ[L] P) (h : Step L F e a z) : Step L F (g.comp e) (g ∘ a) (g z) := by
  intro J _ c φ
  have move (b : N) :
      φ.Realize (Sum.elim (fun _ => g b) (Sum.elim (g ∘ a) (g.comp e ∘ c))) ↔
      φ.Realize (Sum.elim (fun _ => b) (Sum.elim a (e ∘ c))) := by
    have he : Sum.elim (fun _ => g b) (Sum.elim (g ∘ a) (g.comp e ∘ c)) =
        g ∘ Sum.elim (fun _ : Unit => b) (Sum.elim a (e ∘ c)) := by
      funext i
      rcases i with i|i|j <;> rfl
    rw [he, g.map_formula]
  exact (move z).trans ((h J c φ).trans
    (eventually_congr (Eventually.of_forall fun x => (move (e x)).symm)))

theorem isMorley_map {F : Ultrafilter M} {e : M ↪ₑ[L] N} {a : Fin n → N}
    (g : N ↪ₑ[L] P) (h : IsMorley L F e n a) :
    IsMorley L F (g.comp e) n (g ∘ a) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [IsMorley] at h ⊢
    exact ⟨ih h.1, step_map L g h.2⟩

/-- The canonical elementary embedding of a model into an ultrapower. -/
def diag {Ω : Type} [Nonempty N] (U : Ultrafilter Ω) : N ↪ₑ[L] Power N U where
  toFun := diagonal U
  map_formula' _ φ d := diagonal_elementary L U d φ

/-- In the ultrapower indexed by the small model, the class of the map
x ↦ e x realizes the next coheir step over the diagonal copy of N. -/
theorem step_ultrapower [Nonempty N] (F : Ultrafilter M) (e : M ↪ₑ[L] N)
    (a : Fin n → N) :
    Step L F ((diag L F).comp e) (diag L F ∘ a)
      (classes F (fun x (_ : Unit) => e x) ()) := by
  intro J _ c φ
  let d := fun x => Sum.elim (fun _ : Unit => e x) (Sum.elim a (e ∘ c))
  have hd : Sum.elim (fun _ : Unit => classes F (fun x (_ : Unit) => e x) ())
      (Sum.elim (diag L F ∘ a) ((diag L F).comp e ∘ c)) = classes F d := by
    funext i
    rcases i with i|i|j <;> rfl
  rw [hd]
  refine (los L F d φ).trans (eventually_congr (Eventually.of_forall ?_))
  intro x
  have hx : Sum.elim (fun _ : Unit => ((diag L F).comp e) x)
      (Sum.elim (diag L F ∘ a) ((diag L F).comp e ∘ c)) = diag L F ∘ d x := by
    funext i
    rcases i with i|i|j <;> rfl
  rw [hx, ElementaryEmbedding.map_formula]

/-- Every finite length is realized in some elementary extension of M. -/
theorem exists_morley (F : Ultrafilter M) (n : ℕ) :
    ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N) (a : Fin n → N),
      IsMorley L F e n a := by
  induction n with
  | zero => exact ⟨M, inferInstance, ElementaryEmbedding.refl L M, Fin.elim0, True.intro⟩
  | succ n ih =>
    obtain ⟨N, instN, e, a, ha⟩ := ih
    let : Nonempty M := nonempty_of_neBot F.toFilter
    let : Nonempty N := Nonempty.map e inferInstance
    let g : N ↪ₑ[L] Power N F := diag L F
    let z := classes F (fun x (_ : Unit) => e x) ()
    refine ⟨Power N F, inferInstance, g.comp e, Fin.snoc (g ∘ a) z, ?_⟩
    rw [IsMorley, Fin.init_snoc, Fin.snoc_last]
    exact ⟨isMorley_map L g ha, step_ultrapower L F e a⟩


/-- The nested tests agree exactly when all finite Morley sequences of
equal length, in any two elementary extensions, have the same type over M.
The reverse implication uses existence, so this is a nonvacuous test. -/
theorem sameMorley_iff (F G : Ultrafilter M) :
    SameMorley L F G ↔
    ∀ (n : ℕ) (N P : Type) [L.Structure N] [L.Structure P]
      (e : M ↪ₑ[L] N) (f : M ↪ₑ[L] P) (a : Fin n → N) (b : Fin n → P),
      IsMorley L F e n a → IsMorley L G f n b →
      ∀ (J : Type) [Finite J] (c : J → M) (φ : L.Formula (Fin n ⊕ J)),
        φ.Realize (Sum.elim a (e ∘ c)) ↔ φ.Realize (Sum.elim b (f ∘ c)) := by
  constructor
  · intro h n N P _ _ e f a b ha hb J _ c φ
    rw [realize_morley L F e a ha, realize_morley L G f b hb]
    exact h n J c φ
  · intro h n J _ c φ
    obtain ⟨N, instN, e, a, ha⟩ := exists_morley L F n
    obtain ⟨P, instP, f, b, hb⟩ := exists_morley L G n
    rw [← realize_morley L F e a ha, ← realize_morley L G f b hb]
    exact h n N P e f a b ha hb J c φ

end Simon.Coheir
