module

public import Simon.Opposite
public import Simon.Morley
public import Simon.Branches
public import Simon.Single
public import Simon.Coheir
public import Simon.Result
public import Simon.Categoricity

@[expose] public section

/-! Assembly of the countable example, with distinct complete types over
the same nonprincipal ultrapower. -/
open Filter FirstOrder FirstOrder.Language

namespace Simon
variable {X Y : Type}

instance [Countable X] [Countable Y] : Countable (Obj X Y) := by
  let f : X ⊕ Y ⊕ G → Obj X Y := Sum.elim Obj.x (Sum.elim Obj.y Obj.t)
  apply Function.Surjective.countable (f := f)
  rintro (a|a|a)
  · exact ⟨.inl a,rfl⟩
  · exact ⟨.inr (.inl a),rfl⟩
  · exact ⟨.inr (.inr a),rfl⟩

instance : Nonempty (Obj X Y) := ⟨.t ⊤⟩

namespace Context
open Coheir

variable (D : Context X Y) (B : Branches D.toSpace)

def family (S : Index) : Ultrafilter (Obj X Y) := (B.F S).map Obj.x

theorem represents :
    letI := D.interpretation
    Represented L (D.family B) (Power (Obj X Y) (hyperfilter ℕ)) (diagonal (hyperfilter ℕ)) := by
  let _ := D.interpretation
  let V := hyperfilter ℕ
  let N := Power (Obj X Y) V
  let _ := constantsOn.structure (id : N → N)
  let p := fun S => ultraType L (D.family B S) V
  refine ⟨p, ?_, ?_⟩
  · intro S T h
    ext η
    let d := D.pair B η
    have test (A : Index) : η ∈ A ↔
        Formula.equivSentence (nameParameters L (classes V d)
          ((atom .col).relabel ![Sum.inl (), Sum.inr 0])) ∈ p A := by
      rw [D.code_iff B]
      change _ ↔ _ ∈ ultraType L (D.family B A) V
      rw [mem_ultraType, coheir, family, Ultrafilter.coe_map, eventually_map]
      apply eventually_congr
      apply Eventually.of_forall
      intro x
      apply eventually_congr
      apply Eventually.of_forall
      intro n
      rw [Formula.realize_relabel]
      change D.R x (B.b η n) ↔ D.col (.x x) (.y (B.b η n))
      exact ⟨fun h => ⟨rfl,rfl,h⟩,fun h => h.2.2⟩
    rw [test S, test T,h]
  · intro S φ
    exact mem_limitType L[[N]] ((D.family B S).map (diagonal V)) φ

theorem result [Countable X] [Countable Y] (D : Context X Y) (B : Branches D.toSpace) :
    Counterexample := by
  let _ := D.interpretation
  refine ⟨L,noFunctions,finiteRelations,Obj X Y,inferInstance,inferInstance,
    D.interpretation,D.family B,obj_infinite,D.categorical,D.ntp2 D.lift D.single,?_,D.sameMorley D.lift B,?_⟩
  · exact ⟨Power (Obj X Y) (hyperfilter ℕ),inferInstance,inferInstance,
      diagonal (hyperfilter ℕ),fun _ d φ => diagonal_elementary L _ d φ,D.represents B⟩
  · intro S T h
    by_cases g : S ⊆ T
    · obtain ⟨η,ht,hs⟩ := Set.not_subset.mp (fun e => h (Set.Subset.antisymm g e))
      exact .inr (D.obstructs D.lift B η ht hs)
    · obtain ⟨η,hs,ht⟩ := Set.not_subset.mp g
      exact .inl (D.obstructs D.lift B η hs ht)
end Context

theorem construction : Counterexample := by
  obtain ⟨X,Y,_,_,⟨y⟩,D,⟨B⟩⟩ := branches_exist
  obtain ⟨x,_⟩ := D.freshX 0 ∅ ∅ (fun _ => False) (by simp)
  exact Context.result ⟨D,x,y⟩ B

end Simon
