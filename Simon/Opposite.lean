module

public import Simon.Intervals
public import Simon.Margins

@[expose] public section

/-! The two coheirs assign opposite colors on a single omitted branch.
A conjunction at any two representatives therefore confines the level
to an interval in the upper cut. -/
open Filter FirstOrder FirstOrder.Language
namespace Simon.Context
variable {X Y Ω : Type} (D : Context X Y)

private def positive : L.Formula (Fin 3) :=
  Formula.relabel ![0,1] (atom .col) ⊓ Formula.relabel ![0,2] (atom .below)

private theorem positive_iff (x y u : Obj X Y) :
    letI := D.interpretation
    positive.Realize ![x,y,u] ↔ D.col x y ∧ D.below x u := by
  let _ := D.interpretation
  rw [positive, Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
  exact Iff.rfl

private theorem negative_iff (x y : Obj X Y) :
    letI := D.interpretation
    (atom .col).not.Realize ![x,y] ↔ ¬D.col x y := by
  let _ := D.interpretation
  exact Formula.realize_not

theorem code_iff (B : Branches D.toSpace) (S : Index) (η : ℕ → Bool) :
    η ∈ S ↔ ∀ᶠ x in (B.F S).toFilter, ∀ᶠ n in (hyperfilter ℕ).toFilter,
      D.R x (B.b η n) := by
  rw [B.code]
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  obtain ⟨c,hc⟩ := B.cauchy η (D.level x)
  constructor
  · exact fun h => h.filter_mono Nat.hyperfilter_le_atTop
  · intro h
    obtain ⟨n,hn,hn'⟩ := (h.and (hc.filter_mono Nat.hyperfilter_le_atTop)).exists
    have hcol := (D.color x _ c hn').mp hn
    exact hc.mono fun _ hj => (D.color x _ c hj).mpr hcol

/-- The weaker lower bound min(v(b,c),s-1) stays above all model levels.
It is proper even if b=c or v(b,c)≥s. -/
private def lower (v : G) (s : ℚ) : ℚ := min (v.untopD (s-1)) (s-1)

private theorem lower_gt {v : G} {s t : ℚ} (h : (t : G) < v) (g : t+1 < s) :
    t < lower v s := by
  have hs := lt_sub_iff_add_lt.mpr g
  exact lt_min ((WithTop.lt_untopD_iff (fun _ => hs)).mpr h) hs

private theorem lower_le (v : G) (s : ℚ) : (lower v s : G) ≤ v :=
  (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans (WithTop.coe_untopD_le _ _)

private theorem moved (hl : D.diagram.Lift) (B : Branches D.toSpace) (η : ℕ → Bool)
    (U : Ultrafilter Ω) (d : Ω → Fin 2 → Obj X Y) (e : Ω → Fin 1 → Obj X Y) :
    letI := D.interpretation
    SameOver L (hyperfilter ℕ) (D.pair B η) U d →
    SameOver L (hyperfilter ℕ) (D.onePoint B η) U e →
    DividingBound L U (fun i x =>
      positive.Realize ![x, d i 0, d i 1] ∧ (atom .col).not.Realize ![x, e i 0])
        (atom .interval) := by
  let _ := D.interpretation
  intro hd he
  obtain ⟨ht,hh⟩ := D.margins B η U d e hd he
  let s (i : Ω) : ℚ := (pt (d i 1)).untopD 0
  let v (i : Ω) := D.v (D.py (d i 0)) (D.py (e i 0))
  have hs : ∀ᶠ i in U.toFilter, (s i : G) = pt (d i 1) := by
    refine ht.mono fun i hi => ?_
    obtain ⟨t,heq⟩ := WithTop.ne_top_iff_exists.mp hi
    simp only [s, ← heq, WithTop.untopD_coe]
  have hy : ∀ᶠ i in U.toFilter, tag (e i 0) = 1 := by
    let σ : Fin 1 → Fin 1 ⊕ Unit := fun _ => .inl 0
    have h := he Unit (fun _ => .t ⊤) (Formula.relabel σ (atom (.sort 1)))
    simp only [Formula.realize_relabel] at h
    exact h.mp (Eventually.of_forall fun _ => rfl)
  apply D.dividing_interval hl U _ (fun i => lower (v i) (s i)) s
  · exact Eventually.of_forall fun i => lt_of_le_of_lt (min_le_right _ _)
      (sub_lt_self _ zero_lt_one)
  · intro t
    refine (hs.and ((hh t).and (hh (t+1)))).mono ?_
    rintro i ⟨hi,h,g⟩
    apply lower_gt h.2
    apply WithTop.coe_lt_coe.mp
    rw [hi]
    exact g.1
  · refine (hs.and hy).mono ?_
    rintro i ⟨hi,hyi⟩ x ⟨hp,hn⟩
    obtain ⟨hc,hb⟩ := (D.positive_iff x _ _).mp hp
    have neg := (D.negative_iff _ _).mp hn
    have hval : v i < ↑(D.level (D.px x)) := by
      apply lt_of_not_ge
      intro h
      exact neg ⟨hc.1,hyi,(D.color _ _ _ h).mp hc.2.2⟩
    refine ⟨hc.1,rfl,rfl,lt_of_le_of_lt (lower_le _ _) hval,?_⟩
    change (D.level (D.px x) : G) < ↑(s i)
    rw [hi]
    exact hb.2.2

theorem obstructs (hl : D.diagram.Lift) (B : Branches D.toSpace)
    {S T : Index} (η : ℕ → Bool) (hS : η ∈ S) (hT : η ∉ T) :
    letI := D.interpretation
    Obstructs L ((B.F S).map (Obj.x (Y := Y))) ((B.F T).map (Obj.x (Y := Y))) := by
  let _ := D.interpretation
  have hneg : ∀ᶠ x in (B.F T).toFilter, ∀ᶠ n in (hyperfilter ℕ).toFilter,
      ¬D.R x (B.b η n) := by
    simp only [Ultrafilter.eventually_not]
    exact mt (D.code_iff B T η).mpr hT
  refine ⟨positive,(atom .col).not,atom .interval,hyperfilter ℕ,D.pair B η,D.onePoint B η,
    ?_,?_,?_,fun _ => D.moved hl B η⟩
  · rw [Ultrafilter.coe_map, eventually_map]
    apply ((D.code_iff B S η).mp hS).mono
    intro x hx
    obtain ⟨k,hk⟩ := exists_nat_gt (D.level x)
    apply (hx.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).mono
    rintro n ⟨hn,hnk⟩
    exact (D.positive_iff _ _ _).mpr
      ⟨⟨rfl,rfl,hn⟩,rfl,rfl,WithTop.coe_lt_coe.mpr (hk.trans_le (Nat.cast_le.mpr hnk))⟩
  · rw [Ultrafilter.coe_map, eventually_map]
    apply hneg.mono
    intro x hx
    exact hx.mono fun _ hn => (D.negative_iff _ _).mpr fun h => hn h.2.2
  · rw [Ultrafilter.coe_map, eventually_map]
    apply hneg.mono
    intro x hx
    exact hx.mono fun _ hn h => hn ((D.positive_iff _ _ _).mp h).1.2.2

end Simon.Context
