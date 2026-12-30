module

public import Simon.PointLink
public import Simon.Points
public import Simon.Colors
public import Simon.ColorLink

@[expose] public section

/-!
# Extension and two-row consistency for the three sorts

The projection to frames remembers the two named elements. A link on a
pair of entries controls all comparisons between their frames, including
the incidences where the coloring and the point belong to different rows.
-/

namespace Simon.Context

variable {X Y I : Type} {D : Context X Y} {w k : ℕ}

private theorem joint {u v d e : I → Obj X Y}
    (h : D.diagram.rel (Sum.elim u v) (Sum.elim d e)) :
    ∃ p : Link D, D.Covers p u d ∧ D.Covers p v e := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, covers (fun i => hp (.inl i)), covers (fun i => hp (.inr i))⟩

/-- The same expanded diagram is realized at k different row positions. -/
private def Good (D : Context X Y) (k : ℕ) (d : Fin (w+1) → I → Obj X Y)
    (a : Obj X Y) : Prop :=
  ∃ f : Fin k → Fin (w+1), Function.Injective f ∧ ∃ b : Obj X Y, ∀ i,
    D.diagram.rel (Sum.elim (fun _ : Unit => b) (d (f i)))
      (Sum.elim (fun _ : Unit => a) (d 0))

/-- Working with k+1 entries guarantees a nonempty family even for k=0. -/
private theorem good_of_more {d : Fin (w+1) → I → Obj X Y} {a : Obj X Y}
    (f : Fin (k+1) → Fin (w+1)) (hf : Function.Injective f) (b : Obj X Y)
    (h : ∀ i, D.diagram.rel (Sum.elim (fun _ : Unit => a) (d 0))
      (Sum.elim (fun _ : Unit => b) (d (f i)))) : Good D k d a :=
  ⟨f ∘ Fin.castSucc, hf.comp (Fin.castSucc_injective k), b,
    fun i => D.diagram.symm (h i.castSucc)⟩

/-- Each entry separately assigns consistent signs to its colorings.
Thin the row so that one assignment works at all retained positions. -/
private theorem signs [Finite I] (hw : rowBound (Option I) k ≤ w) (a : Y)
    (d : Fin (w+1) → I → Obj X Y)
    (hd : ∀ i, FrameEq D.toSpace (D.frame (d 0)) (D.frame (d i))) :
    ∃ f : Fin k → Fin (w+1), Function.Injective f ∧ ∃ p : X → Prop, ∀ i j,
      p ((D.frame (d (f i))).x j) ↔ D.R ((D.frame (d 0)).x j) a := by
  apply thinSigns hw (fun i => (D.frame (d i)).x)
    (fun j => D.R ((D.frame (d 0)).x j) a)
  intro i j l he
  rw [(hd i).eq j l |>.mpr he]

private theorem singleY [Finite I] (hw : rowBound (Option I) (k+1) ≤ w) (a : Y)
    (d e : Fin (w+1) → I → Obj X Y)
    (hd : ∀ i, CrossEq D.toSpace (D.frame (e 0)) (D.frame (d 0)) (D.frame (d i)))
    (he : ∀ i, CrossEq D.toSpace (D.frame (d 0)) (D.frame (e 0)) (D.frame (e i)))
    (ld : ∀ i, D.diagram.rel (d 0) (d i)) (le : ∀ i, D.diagram.rel (e 0) (e i)) :
    Good D k d (.y a) ∨ Good D k e (.y a) := by
  obtain ⟨f, hf, p, hp⟩ := signs hw a d (fun i => (hd i).same)
  obtain ⟨g, hg, q, hq⟩ := signs hw a e (fun i => (he i).same)
  rcases rowsY D.toSpace a _ _ (D.full (d 0)) (D.full (e 0))
      (fun i => D.frame (d (f i))) (fun i => D.frame (e (g i)))
      (fun i => hd (f i)) (fun i => he (g i)) p q hp hq with ⟨b, hb⟩|⟨b, hb⟩
  · exact Or.inl (good_of_more f hf (.y b) (fun i => addY (ld (f i)) (hb i)))
  · exact Or.inr (good_of_more g hg (.y b) (fun i => addY (le (g i)) (hb i)))

private theorem singleRows [Finite I] (D : Context X Y)
    (hw : rowBound (Option I) (k+1) ≤ w) (d e : Fin (w+1) → I → Obj X Y)
    (h : ∀ i j, D.diagram.rel (Sum.elim (d i) (e j)) (Sum.elim (d 0) (e 0)))
    (a : Obj X Y) : Good D k d a ∨ Good D k e a := by
  classical
  choose p u v using fun i j => joint (D.diagram.symm (h i j))
  have hd (i) := (u i 0).cross (v i 0)
  have he (i) := (v 0 i).cross (u 0 i)
  have ld (i) : D.diagram.rel (d 0) (d i) := ⟨_, (u i 0).hits⟩
  have le (i) : D.diagram.rel (e 0) (e i) := ⟨_, (v 0 i).hits⟩
  cases a with
  | x a =>
    rcases rowsX D.toSpace hw a (D.frame ∘ d) (D.frame ∘ e)
        (D.full (d 0)) (D.full (e 0)) hd he
        (fun i j k l => ((p i j).eq ((u i j).x k) ((v i j).x l)).symm)
        (fun i k l => (p 0 i).col ((u 0 i).x k) ((v 0 i).y l))
        (fun i k l => (p i 0).col ((v i 0).x k) ((u i 0).y l)) with
        ⟨f, hf, b, hb⟩|⟨f, hf, b, hb⟩
    · exact Or.inl (good_of_more f hf (.x b) (fun i => addX (ld (f i)) (hb i)))
    · exact Or.inr (good_of_more f hf (.x b) (fun i => addX (le (f i)) (hb i)))
  | y a => exact singleY hw a d e hd he ld le
  | t a =>
    let f := Fin.castLE (Colors.large_enough hw)
    have hf : Function.Injective f := Fin.castLE_injective _
    rcases rowsT D.toSpace a _ _ (D.frame ∘ d) (D.frame ∘ e) hd he with
        ⟨b, hb⟩|⟨b, hb⟩
    · exact Or.inl (good_of_more f hf (.t b) (fun i => addT (ld (f i)) (hb (f i))))
    · exact Or.inr (good_of_more f hf (.t b) (fun i => addT (le (f i)) (hb (f i))))

/-- For each sort, the one-element matching lemma gives an extended link. -/
theorem lift (D : Context X Y) : D.diagram.Lift := by
  intro I _ u v h a
  have he : FrameEq D.toSpace (D.frame u) (D.frame v) := by
    obtain ⟨_, g⟩ := h
    exact (covers g).same
  cases a with
  | x a =>
    obtain ⟨b, m⟩ := liftX D.toSpace a _ _ (D.full u) (D.full v) he
    exact ⟨.x b, D.diagram.symm (addX h m)⟩
  | y a =>
    obtain ⟨b, m⟩ := liftY D.toSpace a _ _ (D.full u) (D.full v) he
    exact ⟨.y b, D.diagram.symm (addY h m)⟩
  | t a =>
    obtain ⟨b, m⟩ := liftT D.toSpace a _ _ (D.full u) (D.full v) he
    exact ⟨.t b, D.diagram.symm (addT h m)⟩

/-- Two rows with constant cross diagrams admit as many matching
instances as requested on at least one side, for any single element. -/
theorem single (D : Context X Y) : D.diagram.Single := by
  intro T B k
  refine ⟨rowBound (Option B.idx) (k+1), ?_⟩
  intro d e a h
  exact singleRows D le_rfl (B.get ∘ d) (B.get ∘ e) h a

end Simon.Context
