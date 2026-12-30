module

public import Simon.PointAPI
public import Simon.ReductionDefs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! Partial isomorphisms. We allow one named point and coloring. -/
namespace Simon
abbrev G := WithTop ℚ
inductive Obj (X Y : Type) where
  | x (a : X)
  | y (a : Y)
  | t (a : G)

structure Context (X Y : Type) extends Space X Y where
  x₀ : X
  y₀ : Y

variable {X Y I J : Type} (D : Context X Y)
namespace Context
def px : Obj X Y → X
  | .x x => x
  | _ => D.x₀
def py : Obj X Y → Y
  | .y y => y
  | _ => D.y₀
def pt : Obj X Y → G
  | .t t => t
  | _ => ⊤
def tag : Obj X Y → Fin 3
  | .x _ => 0
  | .y _ => 1
  | .t _ => 2
end Context

structure Link (D : Context X Y) where
  x : X → X → Prop
  y : Y → Y → Prop
  t : G → G → Prop
  x₀ : x D.x₀ D.x₀
  y₀ : y D.y₀ D.y₀
  top : t ⊤ ⊤
  lev : ∀ {a b}, x a b → t (D.level a) (D.level b)
  val : ∀ {a b c d}, y a b → y c d → t (D.v a c) (D.v b d)
  col : ∀ {a b c d}, x a b → y c d → (D.R a c ↔ D.R b d)
  eq : ∀ {a b c d}, x a b → x c d → (a = c ↔ b = d)
  le : ∀ {a b c d}, t a b → t c d → (a ≤ c ↔ b ≤ d)

namespace Link
variable {D} (p : Link D)
theorem teq {a b c d} (h : p.t a b) (g : p.t c d) : a = c ↔ b = d := by
  rw [le_antisymm_iff, le_antisymm_iff, p.le h g, p.le g h]
theorem yeq {a b c d} (h : p.y a b) (g : p.y c d) : a = c ↔ b = d := by
  rw [← D.top a c, ← D.top b d]
  exact p.teq (p.val h g) p.top

structure At (a b : Obj X Y) : Prop where
  tag : Context.tag a = Context.tag b
  x : p.x (D.px a) (D.px b)
  y : p.y (D.py a) (D.py b)
  t : p.t (Context.pt a) (Context.pt b)

theorem atX {a b} (h : p.x a b) : p.At (.x a) (.x b) := ⟨rfl,h,p.y₀,p.top⟩
theorem atY {a b} (h : p.y a b) : p.At (.y a) (.y b) := ⟨rfl,p.x₀,h,p.top⟩
theorem atT {a b} (h : p.t a b) : p.At (.t a) (.t b) := ⟨rfl,p.x₀,p.y₀,h⟩

def rev : Link D where
  x a b := p.x b a
  y a b := p.y b a
  t a b := p.t b a
  x₀ := p.x₀
  y₀ := p.y₀
  top := p.top
  lev := fun h => p.lev h
  val := fun h g => p.val h g
  col := fun h g => (p.col h g).symm
  eq := fun h g => (p.eq h g).symm
  le := fun h g => (p.le h g).symm

def comp (q : Link D) : Link D where
  x a c := ∃ b, p.x a b ∧ q.x b c
  y a c := ∃ b, p.y a b ∧ q.y b c
  t a c := ∃ b, p.t a b ∧ q.t b c
  x₀ := ⟨_,p.x₀,q.x₀⟩
  y₀ := ⟨_,p.y₀,q.y₀⟩
  top := ⟨_,p.top,q.top⟩
  lev := by rintro _ _ ⟨_,h,g⟩; exact ⟨_,p.lev h,q.lev g⟩
  val := by rintro _ _ _ _ ⟨_,h,g⟩ ⟨_,a,b⟩; exact ⟨_,p.val h a,q.val g b⟩
  col := by rintro _ _ _ _ ⟨_,h,g⟩ ⟨_,a,b⟩; exact (p.col h a).trans (q.col g b)
  eq := by rintro _ _ _ _ ⟨_,h,g⟩ ⟨_,a,b⟩; exact (p.eq h a).trans (q.eq g b)
  le := by rintro _ _ _ _ ⟨_,h,g⟩ ⟨_,a,b⟩; exact (p.le h a).trans (q.le g b)

def ident (D : Context X Y) : Link D where
  x := Eq
  y := Eq
  t := Eq
  x₀ := rfl
  y₀ := rfl
  top := rfl
  lev := by rintro _ _ rfl; rfl
  val := by rintro _ _ _ _ rfl rfl; rfl
  col := by rintro _ _ _ _ rfl rfl; rfl
  eq := by rintro _ _ _ _ rfl rfl; rfl
  le := by rintro _ _ _ _ rfl rfl; rfl
end Link

namespace Context
def diagram : Diagram (Obj X Y) where
  rel u v := ∃ p : Link D, ∀ i, p.At (u i) (v i)
  refl u := ⟨Link.ident D, fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
  symm := by
    rintro _ _ _ ⟨p,h⟩
    exact ⟨p.rev, fun i => ⟨(h i).tag.symm,(h i).x,(h i).y,(h i).t⟩⟩
  trans := by
    rintro _ _ _ _ ⟨p,h⟩ ⟨q,g⟩
    exact ⟨p.comp q, fun i => ⟨(h i).tag.trans (g i).tag, ⟨_,(h i).x,(g i).x⟩,
      ⟨_,(h i).y,(g i).y⟩, ⟨_,(h i).t,(g i).t⟩⟩⟩
  restrict := by rintro _ _ _ _ f ⟨p,h⟩; exact ⟨p, fun i => h (f i)⟩

abbrev Terms (I : Type) := Option (I ⊕ Option I ⊕ (Option I × Option I))
abbrev Params (X Y I : Type) := Frame X Y (Option I) (Option I) (Terms I)

def frame (u : I → Obj X Y) : Params X Y I :=
  let x := fun i : Option I => i.elim D.x₀ (D.px ∘ u)
  let y := fun i : Option I => i.elim D.y₀ (D.py ∘ u)
  ⟨x,y,fun
    | none => ⊤
    | some (.inl i) => pt (u i)
    | some (.inr (.inl i)) => D.level (x i)
    | some (.inr (.inr (i,j))) => D.v (y i) (y j)⟩

theorem full (u : I → Obj X Y) : Frame.Full D.toSpace (D.frame u) :=
  ⟨⟨none,rfl⟩, fun i => ⟨some (.inr (.inl i)),rfl⟩,
    fun i j => ⟨some (.inr (.inr (i,j))),rfl⟩⟩

structure Covers (p : Link D) (u v : I → Obj X Y) : Prop where
  tag : ∀ i, Context.tag (u i) = Context.tag (v i)
  x : ∀ i, p.x ((D.frame u).x i) ((D.frame v).x i)
  y : ∀ i, p.y ((D.frame u).y i) ((D.frame v).y i)
  t : ∀ i, p.t ((D.frame u).t i) ((D.frame v).t i)


variable {D} {u v : I → Obj X Y} {p : Link D}
theorem covers (h : ∀ i, p.At (u i) (v i)) : D.Covers p u v := by
  have hx : ∀ i, p.x ((D.frame u).x i) ((D.frame v).x i) :=
    fun | none => p.x₀ | some i => (h i).x
  have hy : ∀ i, p.y ((D.frame u).y i) ((D.frame v).y i) :=
    fun | none => p.y₀ | some i => (h i).y
  refine ⟨fun i => (h i).tag, hx, hy, ?_⟩
  rintro (_| (i|i|⟨i,j⟩))
  · exact p.top
  · exact (h i).t
  · exact p.lev (hx i)
  · exact p.val (hy i) (hy j)

theorem Covers.same (h : D.Covers p u v) :
    FrameEq D.toSpace (D.frame u) (D.frame v) :=
  ⟨fun i j => p.le (h.t i) (h.t j), fun i => p.teq (h.t i) p.top,
    fun i j => p.teq (h.t i) (p.lev (h.x j)),
    fun i j k => p.teq (h.t i) (p.val (h.y j) (h.y k)),
    fun i j => p.col (h.x i) (h.y j), fun i j => p.eq (h.x i) (h.x j)⟩

theorem Covers.cross {w : I → Obj X Y} (h : D.Covers p u v) (g : D.Covers p w w) :
    CrossEq D.toSpace (D.frame w) (D.frame u) (D.frame v) :=
  ⟨h.same, fun i j => ⟨p.le (g.t i) (h.t j),p.le (h.t j) (g.t i)⟩,
    fun i j k => ⟨p.le (p.val (g.y i) (h.y j)) (g.t k),p.le (g.t k) (p.val (g.y i) (h.y j))⟩,
    fun i j k => ⟨p.le (p.val (g.y i) (h.y j)) (h.t k),p.le (h.t k) (p.val (g.y i) (h.y j))⟩,
    fun i j => p.col (h.x i) (g.y j)⟩

def span (D : Context X Y) (u v : I → Obj X Y)
    (h : FrameEq D.toSpace (D.frame u) (D.frame v)) : Link D where
  x a b := ∃ i, (D.frame u).x i = a ∧ (D.frame v).x i = b
  y a b := ∃ i, (D.frame u).y i = a ∧ (D.frame v).y i = b
  t a b := ∃ i, (D.frame u).t i = a ∧ (D.frame v).t i = b
  x₀ := ⟨none,rfl,rfl⟩
  y₀ := ⟨none,rfl,rfl⟩
  top := ⟨none,rfl,rfl⟩
  lev := by rintro _ _ ⟨i,rfl,rfl⟩; exact ⟨some (.inr (.inl i)),rfl,rfl⟩
  val := by
    rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
    exact ⟨some (.inr (.inr (i,j))),rfl,rfl⟩
  eq := by rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩; exact h.eq i j
  col := by rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩; exact h.col i j
  le := by rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩; exact h.le i j

theorem span_covers (h : FrameEq D.toSpace (D.frame u) (D.frame v))
    (ht : ∀ i, tag (u i) = tag (v i)) : D.Covers (D.span u v h) u v :=
  ⟨ht, fun i => ⟨i,rfl,rfl⟩,fun i => ⟨i,rfl,rfl⟩,fun i => ⟨i,rfl,rfl⟩⟩

theorem Covers.hits (h : D.Covers p u v) (i : I) : p.At (u i) (v i) :=
  ⟨h.tag i, h.x (some i), h.y (some i), h.t (some (.inl i))⟩


theorem small (D : Context X Y) : D.diagram.Small := by
  intro I _
  let code := fun u : I → Obj X Y =>
    (tag ∘ u, (fun i j => (D.frame u).t i ≤ (D.frame u).t j),
      (fun i j => (D.frame u).x i = (D.frame u).x j),
      fun i j => D.R ((D.frame u).x i) ((D.frame u).y j))
  refine ⟨_,?_,code,?_⟩
  · infer_instance
  intro u v e
  simp only [code, Prod.mk.injEq] at e
  have ord (i j) := Iff.of_eq (congrFun (congrFun e.2.1 i) j)
  have eqt (i j) : (D.frame u).t i = (D.frame u).t j ↔
      (D.frame v).t i = (D.frame v).t j := by
    rw [le_antisymm_iff, le_antisymm_iff, ord, ord]
  have h : FrameEq D.toSpace (D.frame u) (D.frame v) :=
    ⟨ord,fun i => eqt i none,fun i j => eqt i (some (.inr (.inl j))),
      fun i j k => eqt i (some (.inr (.inr (j,k)))),
      fun i j => Iff.of_eq (congrFun (congrFun e.2.2.2 i) j),
      fun i j => Iff.of_eq (congrFun (congrFun e.2.2.1 i) j)⟩
  exact ⟨_,(span_covers h (congrFun e.1)).hits⟩
end Context
end Simon
