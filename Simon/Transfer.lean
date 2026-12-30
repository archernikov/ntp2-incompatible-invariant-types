module

public import Simon.IntoPower
public import Simon.DivideSemantics
public import Simon.Family
public import Simon.Theory

@[expose] public section

/-! From the trace computations to the statement in arbitrary models. -/
open Filter FirstOrder FirstOrder.Language
namespace Simon
open Coheir
variable (L : Language.{0,0}) {M : Type} [L.Structure M] [Nonempty M]

theorem complete_coheirs (F : Index → Ultrafilter M) : Coheirs L F := by
  intro N _ e
  let : Nonempty N := Nonempty.map e inferInstance
  let _ := constantsOn.structure (id : N → N)
  intro S
  have h (φ : L[[N]].Formula Unit) : Formula.equivSentence φ ∈ over L (F S) e ↔
      ∀ᶠ x in (F S).toFilter, φ.Realize (fun _ => e x) :=
    mem_limitType L[[N]] ((F S).map e) φ
  refine ⟨over L (F S) e,h,?_⟩
  intro J _ φ hm
  exact (eventually_all.mpr fun j => (h (φ j)).mp (hm j)).exists

omit [Nonempty M] in
theorem invariant_trace (F : Ultrafilter M) : Invariant L F := by
  intro N P I _ _ e f a b h φ
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  have hh := h Unit (fun _ => x) (φ.relabel Sum.swap)
  have sw {Q : Type} (d : I → Q) (g : M → Q) :
      Sum.elim d (g ∘ (fun _ : Unit => x)) ∘ Sum.swap =
      Sum.elim (fun _ : Unit => g x) d := by
    funext i
    cases i <;> rfl
  simpa only [Formula.realize_relabel, sw] using hh

omit [L.Structure M] [Nonempty M] in
private theorem place {N P Q I : Type} [L.Structure N] [L.Structure P] [L.Structure Q]
    (e : M → N) (f : M → P) (g : P ↪ₑ[L] Q) (t : M → Q)
    (hg : ∀ x, g (f x) = t x) (a : I → N) (b : I → P)
    (h : EqualTypeOver L e f a b) : EqualTypeOver L e t a (g ∘ b) := by
  intro J _ c φ
  have he : Sum.elim (g ∘ b) (t ∘ c) = g ∘ Sum.elim b (f ∘ c) := by
    funext i
    cases i with
    | inl => rfl
    | inr j => exact (hg (c j)).symm
  rw [he, ElementaryEmbedding.map_formula]
  exact h J c φ

private theorem restrictions_trace {Ω : Type} {F G : Ultrafilter M} {U : Ultrafilter Ω}
    {a : Fin 2 → Power M U} {b : Fin 1 → Power M U}
    {φ : L.Formula (Fin 3)} {ψ : L.Formula (Fin 2)}
    (h : Restrictions L F G U a b φ ψ) :
    (∀ᶠ x in F.toFilter, φ.Realize ![diagonal U x,a 0,a 1]) ∧
    (∀ᶠ x in G.toFilter, ψ.Realize ![diagonal U x,b 0]) := by
  constructor
  · have hh := (mem_over L F (diagonal U) a
      (φ.relabel ![Sum.inl (), Sum.inr 0, Sum.inr 1])).mp h.1
    refine hh.mono fun x hx => ?_
    rw [Formula.realize_relabel] at hx
    have he : Sum.elim (fun _ : Unit => diagonal U x) a ∘
        ![Sum.inl (), Sum.inr 0, Sum.inr 1] = ![diagonal U x,a 0,a 1] := by
      funext j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.elim0 m) l) j) j
      all_goals rfl
    rwa [he] at hx
  · have hh := (mem_over L G (diagonal U) b
      (ψ.relabel ![Sum.inl (), Sum.inr 0])).mp h.2.1
    refine hh.mono fun x hx => ?_
    rw [Formula.realize_relabel] at hx
    have he : Sum.elim (fun _ : Unit => diagonal U x) b ∘
        ![Sum.inl (), Sum.inr 0] = ![diagonal U x,b 0] := by
      funext j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => Fin.elim0 m) j) j
      all_goals rfl
    rwa [he] at hx


theorem incompatible_of_obstructs {F G : Ultrafilter M} (h : Obstructs L F G) :
    Incompatible L F G := by
  obtain ⟨φ, ψ, θ, V, a, b, hr, hd⟩ := Obstructs.semantic L h
  obtain ⟨hp,hq⟩ := restrictions_trace L hr
  refine ⟨Power M V,inferInstance,diag L V,a,b,φ,ψ,θ,hp,hq,?_⟩
  intro P _ f d c ha hb
  obtain ⟨Ω,U,g,hg⟩ := intoPower L f
  have ha' := place L (diagonal V) f g (diagonal U) hg a d ha
  have hb' := place L (diagonal V) f g (diagonal U) hg b c hb
  refine ⟨Power M U,inferInstance,g,?_⟩
  have he : g ∘ f = diagonal U := funext hg
  rw [he]
  exact (hd Ω U (g ∘ d) (g ∘ c) ha' hb').2

/-- All witnesses in the semantic statement refer to the same family. -/
theorem main_of_trace (h : Counterexample) : MainResult := by
  obtain ⟨K,hK,hf,N,hn,hne,inst,F,hiN,hcat,ht,⟨P,_,_,e,he,hp⟩,hm,hi⟩ := h
  let emb : N ↪ₑ[K] P := ⟨e,fun _ φ d => he _ d φ⟩
  refine ⟨K,hK,hf,N,hn,hne,inst,F,hiN,hcat,theory_noTP2 K ht,complete_coheirs K F,
    fun S => invariant_trace K (F S),⟨P,inferInstance,emb,hp⟩,?_,?_⟩
  · refine ⟨fun S => exists_morley K (F S),?_⟩
    intro S T n Q R _ _ g f a b
    exact (sameMorley_iff K (F S) (F T)).mp (hm S T) n Q R g f a b
  · intro S T hst
    exact (hi S T hst).imp (incompatible_of_obstructs K) (incompatible_of_obstructs K)

end Simon
