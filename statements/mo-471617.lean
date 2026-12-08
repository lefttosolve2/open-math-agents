import Mathlib.Data.Fin.Tuple.Basic

/-!
# Relative Interpretability of Structure Theory in ZFC

Source: https://mathoverflow.net/questions/471617

MathOverflow question 471617 ("Which is richer Set or Graph Theory?") introduces a
single-sorted first-order theory called *Structure Theory* in the language `{=, ε, :⇀, 𝔖}`
consisting of equality, binary rudimentary membership `x ε y`, the ternary directed-edge
relation `x : a ⇀ b`, and the partial unary structure operation `𝔖` (represented in pure
relational first-order logic by its functional graph `a = 𝔖(X)`), with axiom groups:

* **I (Equality)**: standard first-order identity.
* **II (Rudimentary membership)**: Extensionality (II.a), Elements (II.b), Flatness (II.c),
  and the first-order Comprehension schema over `elm(y) ↔ ∃ x, y ε x` (II.d), with
  `atom(a) ↔ a = [a]`.
* **III (Edges)**: Directionality (III.a), Simplicity (III.b), Dichotomy (III.c), and
  Edges (III.d), with derived predicates `Node`, `Edge`, and `Graph`.
* **IV (Structures)**: Domain (IV.a), Abstraction up to graphical isomorphism (IV.b),
  Structures (IV.c), and Freedum `¬ Node(𝔖(G)) ∧ ¬ Edge(𝔖(G))` (IV.d).
* **V (Graphs)**: Nodes (V.a) asserting that for every simple continuous graph (`scg`) `G`
  there exists a node `a` with `¬ (a ε G)`, and Actuation (V.b) for sets of structures of
  continuous graphs under any of the three stated conditions (continuous linear ordering,
  substructures of a single `scg`, or bijection with a set of nodes of an `scg`), with
  internal relations and bijections represented as sets of directed edges and continuous
  graphs formalized as graphs not decomposing as the union of two disjoint separate graphs.

The question asks whether `ZFC` can relatively interpret Structure Theory. We formalize a
general finite-dimensional first-order relative interpretation (allowing parameters,
relativized domain, and definable congruence relation) from the language `{=, ∈}` of `ZFC`
to `{=, ε, :⇀, 𝔖}`, valid across all first-order models of `ZFC`.
-/

namespace OMA.S_mo_471617

/-- First-order formulas in the language `{=, ∈}` of set theory with `n` free variables. -/
inductive SetFormula : ℕ → Type where
  | eq {n : ℕ} (i j : Fin n) : SetFormula n
  | mem {n : ℕ} (i j : Fin n) : SetFormula n
  | neg {n : ℕ} (φ : SetFormula n) : SetFormula n
  | conj {n : ℕ} (φ ψ : SetFormula n) : SetFormula n
  | all {n : ℕ} (φ : SetFormula (n + 1)) : SetFormula n

/-- Tarski satisfaction of a set-theoretic formula in `(M, mem)`. -/
def SetFormula.realize {M : Type*} (mem : M → M → Prop) :
    {n : ℕ} → SetFormula n → (Fin n → M) → Prop
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => mem (v i) (v j)
  | _, .neg φ, v => ¬ φ.realize mem v
  | _, .conj φ ψ, v => φ.realize mem v ∧ ψ.realize mem v
  | _, .all φ, v => ∀ x : M, φ.realize mem (Fin.cons x v)

/-- `(M, mem)` is a first-order model of Zermelo–Fraenkel set theory with Choice (`ZFC`). -/
structure IsZFCModel (M : Type*) (mem : M → M → Prop) : Prop where
  nonempty : Nonempty M
  ext : ∀ x y : M, (∀ z : M, mem z x ↔ mem z y) → x = y
  empty : ∃ e : M, ∀ z : M, ¬ mem z e
  pairing : ∀ a b : M, ∃ p : M, ∀ z : M, mem z p ↔ z = a ∨ z = b
  sUnion : ∀ x : M, ∃ u : M, ∀ z : M, mem z u ↔ ∃ y : M, mem y x ∧ mem z y
  powerset : ∀ x : M, ∃ p : M, ∀ z : M, mem z p ↔ ∀ w : M, mem w z → mem w x
  infinity : ∃ w : M, (∃ e : M, mem e w ∧ ∀ z : M, ¬ mem z e) ∧
    ∀ x : M, mem x w → ∃ s : M, mem s w ∧ ∀ z : M, mem z s ↔ mem z x ∨ z = x
  regularity : ∀ x : M, (∃ y : M, mem y x) →
    ∃ y : M, mem y x ∧ ∀ z : M, ¬ (mem z x ∧ mem z y)
  separation : ∀ (k : ℕ) (φ : SetFormula (k + 1)) (p : Fin k → M) (x : M),
    ∃ s : M, ∀ z : M, mem z s ↔ mem z x ∧ φ.realize mem (Fin.cons z p)
  replacement : ∀ (k : ℕ) (φ : SetFormula (k + 2)) (p : Fin k → M) (x : M),
    (∀ u : M, mem u x → ∀ v₁ v₂ : M,
      φ.realize mem (Fin.cons u (Fin.cons v₁ p)) →
      φ.realize mem (Fin.cons u (Fin.cons v₂ p)) → v₁ = v₂) →
    ∃ y : M, ∀ v : M,
      (∃ u : M, mem u x ∧ φ.realize mem (Fin.cons u (Fin.cons v p))) → mem v y
  choice : ∀ x : M,
    (∀ a : M, mem a x → (∃ z : M, mem z a) ∧
      ∀ b : M, mem b x → a ≠ b → ∀ z : M, ¬ (mem z a ∧ mem z b)) →
    ∃ c : M, ∀ a : M, mem a x →
      ∃ z : M, (mem z a ∧ mem z c) ∧ ∀ w : M, mem w a ∧ mem w c → w = z

/-- First-order formulas in the language `{=, ε, :⇀, 𝔖}` of Structure Theory, with `isStruct X a`
representing the functional graph `a = 𝔖(X)` of the partial unary structure operation `𝔖`. -/
inductive STFormula : ℕ → Type where
  | eq {n : ℕ} (i j : Fin n) : STFormula n
  | rmem {n : ℕ} (i j : Fin n) : STFormula n
  | dedge {n : ℕ} (x a b : Fin n) : STFormula n
  | isStruct {n : ℕ} (X a : Fin n) : STFormula n
  | neg {n : ℕ} (φ : STFormula n) : STFormula n
  | conj {n : ℕ} (φ ψ : STFormula n) : STFormula n
  | all {n : ℕ} (φ : STFormula (n + 1)) : STFormula n

/-- A first-order structure interpreting the primitives `(ε, :⇀, 𝔖)` of Structure Theory. -/
structure STStruct (M : Type*) where
  rmem : M → M → Prop
  dedge : M → M → M → Prop
  isStruct : M → M → Prop

namespace STStruct

variable {M : Type*} (S : STStruct M)

/-- Tarski satisfaction of a Structure Theory formula in `S`. -/
def realize : {n : ℕ} → STFormula n → (Fin n → M) → Prop
  | _, .eq i j, v => v i = v j
  | _, .rmem i j, v => S.rmem (v i) (v j)
  | _, .dedge x a b, v => S.dedge (v x) (v a) (v b)
  | _, .isStruct X a, v => S.isStruct (v X) (v a)
  | _, .neg φ, v => ¬ realize φ v
  | _, .conj φ ψ, v => realize φ v ∧ realize ψ v
  | _, .all φ, v => ∀ x : M, realize φ (Fin.cons x v)

/-- `elm(y) ↔ ∃ x, y ε x`. -/
def IsElm (y : M) : Prop := ∃ x : M, S.rmem y x

/-- `atom(a) ↔ a = [a]`, i.e. `∀ y, y ε a ↔ elm(y) ∧ y = a`. -/
def IsAtom (a : M) : Prop := ∀ y : M, S.rmem y a ↔ S.IsElm y ∧ y = a

/-- `Node(a) ↔ ∃ b x, (x : a ⇀ b) ∨ (x : b ⇀ a)`. -/
def IsNode (a : M) : Prop := ∃ b x : M, S.dedge x a b ∨ S.dedge x b a

/-- `Edge(x) ↔ ∃ a b, x : a ⇀ b`. -/
def IsEdge (x : M) : Prop := ∃ a b : M, S.dedge x a b

/-- `Graph(X)`: every edge belonging to `X` has both of its incident nodes in `X`. -/
def IsGraph (X : M) : Prop :=
  ∀ x a b : M, S.rmem x X → S.dedge x a b → S.rmem a X ∧ S.rmem b X

/-- `R` represents a bijection as a set of directed edges from elements satisfying `P` to
elements satisfying `Q`. -/
def EdgeBijection (R : M) (P Q : M → Prop) : Prop :=
  (∀ e : M, S.rmem e R → ∃ a b : M, P a ∧ Q b ∧ S.dedge e a b) ∧
  (∀ a : M, P a → ∃ b : M, (Q b ∧ ∃ e : M, S.rmem e R ∧ S.dedge e a b) ∧
    ∀ b' : M, Q b' → (∃ e : M, S.rmem e R ∧ S.dedge e a b') → b' = b) ∧
  (∀ b : M, Q b → ∃ a : M, (P a ∧ ∃ e : M, S.rmem e R ∧ S.dedge e a b) ∧
    ∀ a' : M, P a' → (∃ e : M, S.rmem e R ∧ S.dedge e a' b) → a' = a)

/-- Graphical isomorphism `G ~ F`: an edge-preserving bijection `Nodes_G → Nodes_F` (vacuous when
both graphs have no nodes, and implemented as a set of directed edges otherwise). -/
def GraphIso (G F : M) : Prop :=
  ((¬ ∃ a : M, S.IsNode a ∧ S.rmem a G) ∧ (¬ ∃ b : M, S.IsNode b ∧ S.rmem b F)) ∨
  ∃ R : M,
    S.EdgeBijection R (fun a => S.IsNode a ∧ S.rmem a G) (fun b => S.IsNode b ∧ S.rmem b F) ∧
    ∀ a b a' b' : M,
      S.IsNode a → S.rmem a G → S.IsNode b → S.rmem b G →
      S.IsNode a' → S.rmem a' F → S.IsNode b' → S.rmem b' F →
      (∃ e : M, S.rmem e R ∧ S.dedge e a a') →
      (∃ e : M, S.rmem e R ∧ S.dedge e b b') →
      ((∃ x : M, S.rmem x G ∧ S.dedge x a b) ↔ (∃ y : M, S.rmem y F ∧ S.dedge y a' b'))

/-- A graph is simple if at most one edge occurs between any two of its nodes. -/
def IsSimpleGraph (G : M) : Prop :=
  S.IsGraph G ∧
  ∀ x y a b : M, S.rmem x G → S.rmem y G →
    (S.dedge x a b ∨ S.dedge x b a) → (S.dedge y a b ∨ S.dedge y b a) → x = y

/-- Two graphs are connected iff a node of one is joined by an edge to a node of the other. -/
def GraphsConnected (G₁ G₂ : M) : Prop :=
  ∃ x a b : M, S.rmem a G₁ ∧ S.rmem b G₂ ∧
    (S.rmem x G₁ ∨ S.rmem x G₂) ∧ (S.dedge x a b ∨ S.dedge x b a)

/-- Two graphs are separate if they are not connected. -/
def GraphsSeparate (G₁ G₂ : M) : Prop := ¬ S.GraphsConnected G₁ G₂

/-- A continuous graph is a graph that is not the union of two disjoint separate graphs. -/
def IsContinuousGraph (G : M) : Prop :=
  S.IsGraph G ∧
  ¬ ∃ G₁ G₂ : M, S.IsGraph G₁ ∧ S.IsGraph G₂ ∧
    (∀ z : M, ¬ (S.rmem z G₁ ∧ S.rmem z G₂)) ∧
    S.GraphsSeparate G₁ G₂ ∧
    (∀ z : M, S.rmem z G ↔ S.rmem z G₁ ∨ S.rmem z G₂)

/-- A discrete graph is a graph that is not continuous. -/
def IsDiscreteGraph (G : M) : Prop := S.IsGraph G ∧ ¬ S.IsContinuousGraph G

/-- `scg`: a simple continuous graph. -/
def IsSCG (G : M) : Prop := S.IsSimpleGraph G ∧ S.IsContinuousGraph G

/-- A subgraph of `G` is a subset of `G` that is a graph. -/
def IsSubgraph (H G : M) : Prop := S.IsGraph H ∧ ∀ z : M, S.rmem z H → S.rmem z G

/-- A unit `d` of a discrete graph `D` is a continuous subgraph of `D` separate from `D \ d`. -/
def IsUnitOf (d D : M) : Prop :=
  S.IsContinuousGraph d ∧ S.IsSubgraph d D ∧
  ∃ C : M, (∀ z : M, S.rmem z C ↔ S.rmem z D ∧ ¬ S.rmem z d) ∧
    S.IsGraph C ∧ S.GraphsSeparate d C

/-- A set of structures of continuous graphs. -/
def IsSetOfContStructs (X : M) : Prop :=
  ∀ s : M, S.rmem s X → ∃ G : M, S.IsContinuousGraph G ∧ S.isStruct G s

/-- A set `X` of structures of continuous graphs is actuated iff some discrete graph `D` has,
for each `s ε X`, a single unit `d` satisfying `s = 𝔖(d)`. -/
def IsActuated (X : M) : Prop :=
  ∃ D : M, S.IsDiscreteGraph D ∧
    ∀ s : M, S.rmem s X →
      ∃ d : M, (S.IsUnitOf d D ∧ S.isStruct d s) ∧
        ∀ d' : M, S.IsUnitOf d' D ∧ S.isStruct d' s → d' = d

/-- Elements of `X` admit a Dedekind-complete strict linear ordering implemented as a set of
directed edges. -/
def HasContinuousLinearOrder (X : M) : Prop :=
  ∃ R : M,
    (∀ e : M, S.rmem e R → ∃ u v : M, S.rmem u X ∧ S.rmem v X ∧ S.dedge e u v) ∧
    (∀ u : M, S.rmem u X → ¬ ∃ e : M, S.rmem e R ∧ S.dedge e u u) ∧
    (∀ u v w : M, S.rmem u X → S.rmem v X → S.rmem w X →
      (∃ e : M, S.rmem e R ∧ S.dedge e u v) →
      (∃ e : M, S.rmem e R ∧ S.dedge e v w) →
      (∃ e : M, S.rmem e R ∧ S.dedge e u w)) ∧
    (∀ u v : M, S.rmem u X → S.rmem v X → u ≠ v →
      (∃ e : M, S.rmem e R ∧ S.dedge e u v) ∨ (∃ e : M, S.rmem e R ∧ S.dedge e v u)) ∧
    (∀ A b : M, (∀ a : M, S.rmem a A → S.rmem a X) → S.rmem b X →
      (∀ a : M, S.rmem a A → a = b ∨ ∃ e : M, S.rmem e R ∧ S.dedge e a b) →
      ∃ m : M, S.rmem m X ∧
        (∀ a : M, S.rmem a A → a = m ∨ ∃ e : M, S.rmem e R ∧ S.dedge e a m) ∧
        (∀ u : M, S.rmem u X →
          (∀ a : M, S.rmem a A → a = u ∨ ∃ e : M, S.rmem e R ∧ S.dedge e a u) →
          m = u ∨ ∃ e : M, S.rmem e R ∧ S.dedge e m u))

/-- All elements of `X` are structures of continuous subgraphs of a single `scg`. -/
def AllSubstructuresOfSCG (X : M) : Prop :=
  ∃ G : M, S.IsSCG G ∧
    ∀ s : M, S.rmem s X → ∃ H : M, S.IsSubgraph H G ∧ S.IsContinuousGraph H ∧ S.isStruct H s

/-- Elements of `X` are in one-to-one correspondence with a set of nodes of an `scg`. -/
def InBijectionWithSCGNodes (X : M) : Prop :=
  ∃ G A R : M, S.IsSCG G ∧
    (∀ a : M, S.rmem a A → S.IsNode a ∧ S.rmem a G) ∧
    S.EdgeBijection R (fun s => S.rmem s X) (fun a => S.rmem a A)

/-- `S` is a first-order model of Structure Theory (Axioms I, II.a–d, III.a–d, IV.a–d, V.a–b). -/
structure IsModel : Prop where
  nonempty : Nonempty M
  struct_functional : ∀ X a b : M, S.isStruct X a → S.isStruct X b → a = b
  extensionality : ∀ x y : M, (∀ z : M, S.rmem z x ↔ S.rmem z y) → x = y
  elements : ∀ x : M, ∃ y : M, S.rmem y x
  flatness : ∀ x y z : M, S.rmem x y → y ≠ x → ¬ S.rmem y z
  comprehension : ∀ (k : ℕ) (φ : STFormula (k + 1)) (p : Fin k → M),
    (∃ y : M, S.IsElm y ∧ S.realize φ (Fin.cons y p)) →
    ∃ x : M, ∀ y : M, S.rmem y x ↔ S.IsElm y ∧ S.realize φ (Fin.cons y p)
  directionality : ∀ x a b y c d : M,
    S.dedge x a b → S.dedge y c d → (x = y ↔ a = c ∧ b = d)
  simplicity : ∀ x a b : M, S.dedge x a b → S.IsAtom x ∧ S.IsAtom a ∧ S.IsAtom b
  dichotomy : ∀ a : M, S.IsNode a → ¬ S.IsEdge a
  edges : ∀ a b : M, S.IsNode a → S.IsNode b → ∃ x y : M, S.dedge x a b ∧ S.dedge y b a
  domain : ∀ X : M, (∃ a : M, S.isStruct X a) ↔ S.IsGraph X
  abstraction : ∀ G F a b : M, S.IsGraph G → S.IsGraph F →
    S.isStruct G a → S.isStruct F b → (a = b ↔ S.GraphIso G F)
  structures : ∀ G a : M, S.isStruct G a → S.IsAtom a
  freedum : ∀ G a : M, S.isStruct G a → ¬ S.IsNode a ∧ ¬ S.IsEdge a
  nodes : ∀ G : M, S.IsSCG G → ∃ a : M, S.IsNode a ∧ ¬ S.rmem a G
  actuation : ∀ X : M, S.IsSetOfContStructs X →
    (S.HasContinuousLinearOrder X ∨ S.AllSubstructuresOfSCG X ∨ S.InBijectionWithSCGNodes X) →
    S.IsActuated X

end STStruct

/-- Concatenation of three `d`-tuples over `M`. -/
def append3 {M : Type*} {d : ℕ} (x y z : Fin d → M) : Fin (d + d + d) → M :=
  Fin.append (Fin.append x y) z

/-- A finite-dimensional first-order relative interpretation (with parameters, relativized
domain, and definable congruence relation) of Structure Theory in `{=, ∈}`. -/
structure RelativeInterpretation where
  dim : ℕ
  params : ℕ
  dom : SetFormula (dim + params)
  eqv : SetFormula ((dim + dim) + params)
  rmem : SetFormula ((dim + dim) + params)
  dedge : SetFormula ((dim + dim + dim) + params)
  isStruct : SetFormula ((dim + dim) + params)

/-- `I` relatively interprets Structure Theory in `ZFC`: in every model `(M, mem)` of `ZFC`, for
some parameter tuple `p`, the definable congruence `I.eqv` on the relativized domain `I.dom`
respects the translated primitives and the quotient structure satisfies `STStruct.IsModel`. -/
def RelativeInterpretation.ValidInZFC (I : RelativeInterpretation) : Prop :=
  ∀ (M : Type) (mem : M → M → Prop), IsZFCModel M mem →
    ∃ p : Fin I.params → M,
      let D : Type := {x : Fin I.dim → M // I.dom.realize mem (Fin.append x p)}
      let E : D → D → Prop := fun x y =>
        I.eqv.realize mem (Fin.append (Fin.append x.1 y.1) p)
      let R : D → D → Prop := fun x y =>
        I.rmem.realize mem (Fin.append (Fin.append x.1 y.1) p)
      let A : D → D → D → Prop := fun x a b =>
        I.dedge.realize mem (Fin.append (append3 x.1 a.1 b.1) p)
      let F : D → D → Prop := fun X a =>
        I.isStruct.realize mem (Fin.append (Fin.append X.1 a.1) p)
      Equivalence E ∧
      (∀ x₁ x₂ y₁ y₂ : D, E x₁ x₂ → E y₁ y₂ → (R x₁ y₁ ↔ R x₂ y₂)) ∧
      (∀ x₁ x₂ a₁ a₂ b₁ b₂ : D, E x₁ x₂ → E a₁ a₂ → E b₁ b₂ → (A x₁ a₁ b₁ ↔ A x₂ a₂ b₂)) ∧
      (∀ X₁ X₂ a₁ a₂ : D, E X₁ X₂ → E a₁ a₂ → (F X₁ a₁ ↔ F X₂ a₂)) ∧
      ∃ (Q : Type) (π : D → Q),
        Function.Surjective π ∧
        (∀ x y : D, π x = π y ↔ E x y) ∧
        ∃ S : STStruct Q,
          (∀ x y : D, S.rmem (π x) (π y) ↔ R x y) ∧
          (∀ x a b : D, S.dedge (π x) (π a) (π b) ↔ A x a b) ∧
          (∀ X a : D, S.isStruct (π X) (π a) ↔ F X a) ∧
          S.IsModel

/-- Can `ZFC` relatively interpret Structure Theory? -/
theorem main : ∃ I : RelativeInterpretation, I.ValidInZFC := by
  sorry

end OMA.S_mo_471617
