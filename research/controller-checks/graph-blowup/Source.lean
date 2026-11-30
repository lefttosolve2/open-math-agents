import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Color-cover extensions of simple graphs

The vertex type is V ⊕ Option J. Originals are Sum.inl v, clones
are Sum.inr (some j), and Sum.inr none is the apex.

Original-original adjacency is inherited from G. Clone j is adjacent
exactly to the originals in I j and to the apex. Clones are pairwise
nonadjacent, and the apex has no original neighbors.

The coloring equivalences include arbitrary vertex types, clone types,
palettes, and neighborhoods, including empty palettes and clone types.
Triangle-freeness is characterized separately.

These are research helpers. They do not prove the uniform adjacent-ratio
bound in Erdos1013 R2.H2 or the minimum-cover recurrence.
-/

universe u v w

namespace MathFleetColorCover

variable {V : Type u} {J : Type v}

/-- Adjacency for the color-cover extension. -/
def extensionAdj (G : SimpleGraph V) (I : J → Set V) :
    (V ⊕ Option J) → (V ⊕ Option J) → Prop
  | Sum.inl x, Sum.inl y => G.Adj x y
  | Sum.inl x, Sum.inr (some j) => x ∈ I j
  | Sum.inr (some j), Sum.inl x => x ∈ I j
  | Sum.inr (some _), Sum.inr none => True
  | Sum.inr none, Sum.inr (some _) => True
  | _, _ => False

/-- The graph obtained by adding independent clones and one apex. -/
def extension (G : SimpleGraph V) (I : J → Set V) :
    SimpleGraph (V ⊕ Option J) where
  Adj := extensionAdj G I
  symm := ⟨by
    intro x y h
    rcases x with x | (_ | i)
    · rcases y with y | (_ | j)
      · exact G.adj_symm h
      · exact False.elim h
      · exact h
    · rcases y with y | (_ | j)
      · exact False.elim h
      · exact False.elim h
      · trivial
    · rcases y with y | (_ | j)
      · exact h
      · trivial
      · exact False.elim h
    ⟩
  loopless := ⟨by
    rintro (x | (_ | j)) h
    · exact G.loopless.irrefl x h
    · exact h
    · exact h
    ⟩

/-- Assemble original, clone, and apex colors into one function. -/
def extensionColor {α : Type w}
    (c : V → α) (d : J → α) (a : α) :
    V ⊕ Option J → α
  | Sum.inl x => c x
  | Sum.inr none => a
  | Sum.inr (some j) => d j

/-- Restrict a coloring of the extension to the original vertices. -/
def restrictColoring (G : SimpleGraph V) (I : J → Set V)
    {α : Type w} (C : (extension G I).Coloring α) :
    G.Coloring α :=
  SimpleGraph.Coloring.mk (fun x => C (Sum.inl x)) (by
    intro x y h
    exact C.valid
      (show (extension G I).Adj (Sum.inl x) (Sum.inl y) from h))

/-- Construct a coloring from permissible clone and apex colors. -/
def extendColoring (G : SimpleGraph V) (I : J → Set V)
    {α : Type w} (c : G.Coloring α) (d : J → α) (a : α)
    (hA : ∀ j : J, d j ≠ a)
    (hI : ∀ j : J, ∀ x : V, x ∈ I j → c x ≠ d j) :
    (extension G I).Coloring α :=
  SimpleGraph.Coloring.mk (extensionColor c d a) (by
    rintro (x | (_ | i)) (y | (_ | j)) h
    · exact c.valid h
    · exact False.elim h
    · exact hI j x h
    · exact False.elim h
    · exact False.elim h
    · exact (hA j).symm
    · exact (hI i y h).symm
    · exact hA i
    · exact False.elim h)

/--
An extension coloring is equivalent to a proper base coloring,
an apex color, and an available color for every clone.
No finiteness or independence assumptions are needed.
-/
theorem coloring_exists_iff
    (G : SimpleGraph V) (I : J → Set V) (α : Type w) :
    Nonempty ((extension G I).Coloring α) ↔
      ∃ c : G.Coloring α, ∃ a : α,
        ∀ j : J, ∃ b : α,
          b ≠ a ∧ ∀ x : V, x ∈ I j → c x ≠ b := by
  constructor
  · rintro ⟨C⟩
    refine ⟨restrictColoring G I C, C (Sum.inr none), ?_⟩
    intro j
    refine ⟨C (Sum.inr (some j)), ?_, ?_⟩
    · exact C.valid
        (show (extension G I).Adj
          (Sum.inr (some j)) (Sum.inr none) from trivial)
    · intro x hx
      exact C.valid
        (show (extension G I).Adj
          (Sum.inl x) (Sum.inr (some j)) from hx)
  · rintro ⟨c, a, h⟩
    let d : J → α := fun j => Classical.choose (h j)
    refine ⟨extendColoring G I c d a ?_ ?_⟩
    · intro j
      exact (Classical.choose_spec (h j)).1
    · intro j x hx
      exact (Classical.choose_spec (h j)).2 x hx

/-- Exact noncolorability criterion for an arbitrary palette. -/
theorem not_coloring_exists_iff
    (G : SimpleGraph V) (I : J → Set V) (α : Type w) :
    ¬ Nonempty ((extension G I).Coloring α) ↔
      ∀ c : G.Coloring α, ∀ a : α,
        ∃ j : J, ∀ b : α, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b := by
  classical
  constructor
  · intro h c a
    by_contra hmiss
    have havailable :
        ∀ j : J, ∃ b : α,
          b ≠ a ∧ ∀ x : V, x ∈ I j → c x ≠ b := by
      intro j
      by_contra hnone
      apply hmiss
      refine ⟨j, ?_⟩
      intro b hb
      by_contra hnohit
      apply hnone
      refine ⟨b, hb, ?_⟩
      intro x hx hcx
      exact hnohit ⟨x, hx, hcx⟩
    exact h ((coloring_exists_iff G I α).mpr ⟨c, a, havailable⟩)
  · intro h hC
    rcases (coloring_exists_iff G I α).mp hC with ⟨c, a, havailable⟩
    obtain ⟨j, hj⟩ := h c a
    obtain ⟨b, hba, hb⟩ := havailable j
    obtain ⟨x, hx, hcx⟩ := hj b hba
    exact hb x hx hcx

/-- The finite-palette specialization of the coloring criterion. -/
theorem colorable_iff
    (G : SimpleGraph V) (I : J → Set V) (k : ℕ) :
    (extension G I).Colorable k ↔
      ∃ c : G.Coloring (Fin k), ∃ a : Fin k,
        ∀ j : J, ∃ b : Fin k,
          b ≠ a ∧ ∀ x : V, x ∈ I j → c x ≠ b :=
  coloring_exists_iff G I (Fin k)

/-- The exact finite color-cover criterion. -/
theorem not_colorable_iff
    (G : SimpleGraph V) (I : J → Set V) (k : ℕ) :
    ¬ (extension G I).Colorable k ↔
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b :=
  not_coloring_exists_iff G I (Fin k)

/-- One extra color suffices when the original palette is nonempty. -/
theorem colorable_succ
    (G : SimpleGraph V) (I : J → Set V)
    {k : ℕ} (hk : 0 < k) (hc : G.Colorable k) :
    (extension G I).Colorable (k + 1) := by
  rcases hc with ⟨c⟩
  let c' : G.Coloring (Fin (k + 1)) :=
    SimpleGraph.Coloring.mk (fun x => (c x).castSucc) (by
      intro x y h hEq
      exact c.valid h (Fin.castSucc_injective k hEq))
  let a : Fin k := ⟨0, hk⟩
  refine ⟨extendColoring G I c' (fun _ => Fin.last k) a.castSucc ?_ ?_⟩
  · intro j
    exact (Fin.castSucc_lt_last a).ne'
  · intro j x hx
    exact (Fin.castSucc_lt_last (c x)).ne

/-- The cover criterion characterizes chromatic number k+1. -/
theorem chromaticNumber_eq_succ_iff
    (G : SimpleGraph V) (I : J → Set V)
    {k : ℕ} (hk : 0 < k) (hc : G.Colorable k) :
    (extension G I).chromaticNumber = (k : ℕ∞) + 1 ↔
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b := by
  rw [SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  constructor
  · intro h
    exact (not_colorable_iff G I k).mp h.2
  · intro h
    exact ⟨colorable_succ G I hk hc, (not_colorable_iff G I k).mpr h⟩

/-- Independent clone neighborhoods preserve triangle-freeness. -/
theorem cliqueFree_three
    (G : SimpleGraph V) (I : J → Set V)
    (hG : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j)) :
    (extension G I).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
    SimpleGraph.is3Clique_iff.mp hs
  rcases x with x | (_ | i) <;>
    rcases y with y | (_ | j) <;>
      rcases z with z | (_ | l) <;>
        simp only [extension, extensionAdj] at hxy hxz hyz
  · exact hG {x, y, z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  · exact hI l hxz hyz (G.ne_of_adj hxy) hxy
  · exact hI j hxy hyz (G.ne_of_adj hxz) hxz
  · exact hI i hxy hxz (G.ne_of_adj hyz) hyz

/-- Triangle-freeness is exactly characterized by the base and neighborhoods. -/
theorem cliqueFree_three_iff
    (G : SimpleGraph V) (I : J → Set V) :
    (extension G I).CliqueFree 3 ↔
      G.CliqueFree 3 ∧ ∀ j : J, G.IsIndepSet (I j) := by
  classical
  constructor
  · intro h
    constructor
    · intro s hs
      obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
        SimpleGraph.is3Clique_iff.mp hs
      exact h {Sum.inl x, Sum.inl y, Sum.inl z}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
    · intro j x hx y hy hne hxy
      exact h {Sum.inl x, Sum.inl y, Sum.inr (some j)}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx, hy⟩)
  · rintro ⟨hG, hI⟩
    exact cliqueFree_three G I hG hI

end MathFleetColorCover


/-!
# Independent blowups preserve color-cover feasibility

The blowup graph is G.comap f: two vertices are adjacent exactly when
their images are adjacent in G. Thus every fiber of f is independent.
A surjection has a section, which allows an arbitrary blowup coloring
to supply a coloring on G.

All cover predicates below are the literal condition in
not_colorable_iff, with neighborhood independence retained separately.
The index type is unchanged. The finite statement specializes it to
Fin r; it requires no finite-vertex, nonempty-palette, triangle-free,
or chromatic-number hypothesis.

These are complementary research helpers, not a catalog solution.
-/

namespace MathFleetColorCover

universe u_b v_b j_b

variable {V : Type u_b} {W : Type v_b} {J : Type j_b}

/-- Lift an independent covering family through a surjection by preimage. -/
theorem independent_color_cover_preimage
    (G : SimpleGraph V) (f : W → V) (hf : Function.Surjective f)
    (I : J → Set V) (k : ℕ)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b) :
    (∀ j : J, (G.comap f).IsIndepSet (f ⁻¹' I j)) ∧
      ∀ C : (G.comap f).Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : W, x ∈ f ⁻¹' I j ∧ C x = b := by
  classical
  constructor
  · intro j x hx y hy hne hxy
    have hG : G.Adj (f x) (f y) := hxy
    exact hI j hx hy (G.ne_of_adj hG) hG
  · intro C a
    let s : V → W := fun x => Classical.choose (hf x)
    have hs : ∀ x : V, f (s x) = x :=
      fun x => Classical.choose_spec (hf x)
    let c : G.Coloring (Fin k) :=
      SimpleGraph.Coloring.mk (fun x => C (s x)) (by
        intro x y hxy
        apply C.valid
        change G.Adj (f (s x)) (f (s y))
        simpa only [hs] using hxy)
    obtain ⟨j, hj⟩ := hcover c a
    refine ⟨j, ?_⟩
    intro b hba
    obtain ⟨x, hx, hcx⟩ := hj b hba
    refine ⟨s x, ?_, ?_⟩
    · change f (s x) ∈ I j
      simpa only [hs] using hx
    · exact hcx

/--
Project an independent covering family by image.
This direction does not require the map to be surjective.
-/
theorem independent_color_cover_image
    (G : SimpleGraph V) (f : W → V)
    (I : J → Set W) (k : ℕ)
    (hI : ∀ j : J, (G.comap f).IsIndepSet (I j))
    (hcover :
      ∀ C : (G.comap f).Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : W, x ∈ I j ∧ C x = b) :
    (∀ j : J, G.IsIndepSet (f '' I j)) ∧
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ f '' I j ∧ c x = b := by
  constructor
  · intro j x hx y hy hne hxy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    have hxy' : (G.comap f).Adj x' y' := hxy
    exact hI j hx' hy' ((G.comap f).ne_of_adj hxy') hxy'
  · intro c a
    let C : (G.comap f).Coloring (Fin k) :=
      SimpleGraph.Coloring.mk (fun x => c (f x)) (by
        intro x y hxy
        exact c.valid hxy)
    obtain ⟨j, hj⟩ := hcover C a
    refine ⟨j, ?_⟩
    intro b hba
    obtain ⟨x, hx, hCx⟩ := hj b hba
    refine ⟨f x, ?_, ?_⟩
    · exact ⟨x, hx, rfl⟩
    · exact hCx

/-- Independent blowups preserve feasible covering families with the same index type. -/
theorem independent_color_cover_comap_iff
    (G : SimpleGraph V) (f : W → V) (hf : Function.Surjective f)
    (k : ℕ) :
    (∃ I : J → Set W,
      (∀ j : J, (G.comap f).IsIndepSet (I j)) ∧
        ∀ C : (G.comap f).Coloring (Fin k), ∀ a : Fin k,
          ∃ j : J, ∀ b : Fin k, b ≠ a →
            ∃ x : W, x ∈ I j ∧ C x = b) ↔
    (∃ I : J → Set V,
      (∀ j : J, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : J, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b) := by
  constructor
  · rintro ⟨I, hI, hcover⟩
    refine ⟨fun j => f '' I j, ?_⟩
    exact independent_color_cover_image G f I k hI hcover
  · rintro ⟨I, hI, hcover⟩
    refine ⟨fun j => f ⁻¹' I j, ?_⟩
    exact independent_color_cover_preimage G f hf I k hI hcover

/-- Independent blowups preserve every finite feasible clone count r. -/
theorem finite_independent_color_cover_comap_iff
    (G : SimpleGraph V) (f : W → V) (hf : Function.Surjective f)
    (k r : ℕ) :
    (∃ I : Fin r → Set W,
      (∀ j : Fin r, (G.comap f).IsIndepSet (I j)) ∧
        ∀ C : (G.comap f).Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : W, x ∈ I j ∧ C x = b) ↔
    (∃ I : Fin r → Set V,
      (∀ j : Fin r, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b) :=
  independent_color_cover_comap_iff (J := Fin r) G f hf k

end MathFleetColorCover


/-!
# Isolated vertices preserve independent color-cover feasibility

isolatedExtension G W has vertex type V ⊕ W, and its only edges
are the original edges between two Sum.inl vertices. Every Sum.inr
vertex is isolated.

A covering family lifts along Sum.inl. In the reverse direction,
restrict the family along Sum.inl and extend each input coloring by
giving every isolated vertex the selected apex color a. Witnesses of
colors b ≠ a must then be original vertices.

The palette k and family index type J are arbitrary. In particular,
there is no hidden k > 0 or finite-vertex hypothesis. These are
complementary research helpers, not an exact catalog solution.
-/

namespace MathFleetColorCover

universe u_i v_i j_i

variable {V : Type u_i} {J : Type j_i}

/-- Adjacency after adjoining a type W of isolated vertices. -/
def isolatedExtensionAdj (G : SimpleGraph V) (W : Type v_i) :
    (V ⊕ W) → (V ⊕ W) → Prop
  | Sum.inl x, Sum.inl y => G.Adj x y
  | _, _ => False

/-- The original graph with every Sum.inr vertex isolated. -/
def isolatedExtension (G : SimpleGraph V) (W : Type v_i) :
    SimpleGraph (V ⊕ W) where
  Adj := isolatedExtensionAdj G W
  symm := ⟨by
    intro x y h
    rcases x with x | x
    · rcases y with y | y
      · exact G.adj_symm h
      · exact False.elim h
    · rcases y with y | y
      · exact False.elim h
      · exact False.elim h
    ⟩
  loopless := ⟨by
    rintro (x | w) h
    · exact G.loopless.irrefl x h
    · exact h
    ⟩

/-- Adjoin isolated vertices without changing the index of a covering family. -/
theorem independent_color_cover_add_isolates
    (G : SimpleGraph V) (W : Type v_i)
    (I : J → Set V) (k : ℕ)
    (hI : ∀ j : J, G.IsIndepSet (I j))
    (hcover :
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b) :
    (∀ j : J, (isolatedExtension G W).IsIndepSet
      ((Sum.inl : V → V ⊕ W) '' I j)) ∧
      ∀ C : (isolatedExtension G W).Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V ⊕ W, x ∈ (Sum.inl : V → V ⊕ W) '' I j ∧ C x = b := by
  constructor
  · intro j x hx y hy hne hxy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    have hG : G.Adj x' y' := hxy
    exact hI j hx' hy' (G.ne_of_adj hG) hG
  · intro C a
    let c : G.Coloring (Fin k) :=
      SimpleGraph.Coloring.mk (fun x => C (Sum.inl x)) (by
        intro x y hxy
        exact C.valid
          (show (isolatedExtension G W).Adj (Sum.inl x) (Sum.inl y)
            from hxy))
    obtain ⟨j, hj⟩ := hcover c a
    refine ⟨j, ?_⟩
    intro b hba
    obtain ⟨x, hx, hcx⟩ := hj b hba
    refine ⟨Sum.inl x, ?_, ?_⟩
    · exact ⟨x, hx, rfl⟩
    · exact hcx

/--
Remove isolated vertices by preimage along Sum.inl.
The chosen apex color is used on all isolated vertices.
-/
theorem independent_color_cover_remove_isolates
    (G : SimpleGraph V) (W : Type v_i)
    (I : J → Set (V ⊕ W)) (k : ℕ)
    (hI : ∀ j : J, (isolatedExtension G W).IsIndepSet (I j))
    (hcover :
      ∀ C : (isolatedExtension G W).Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V ⊕ W, x ∈ I j ∧ C x = b) :
    (∀ j : J, G.IsIndepSet ((Sum.inl : V → V ⊕ W) ⁻¹' I j)) ∧
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ (Sum.inl : V → V ⊕ W) ⁻¹' I j ∧ c x = b := by
  constructor
  · intro j x hx y hy hne hxy
    have hB : (isolatedExtension G W).Adj (Sum.inl x) (Sum.inl y) := hxy
    exact hI j hx hy ((isolatedExtension G W).ne_of_adj hB) hB
  · intro c a
    let C : (isolatedExtension G W).Coloring (Fin k) :=
      SimpleGraph.Coloring.mk
        (fun x => match x with
          | Sum.inl v => c v
          | Sum.inr _ => a)
        (by
          rintro (x | x) (y | y) hxy
          · exact c.valid hxy
          · exact False.elim hxy
          · exact False.elim hxy
          · exact False.elim hxy)
    obtain ⟨j, hj⟩ := hcover C a
    refine ⟨j, ?_⟩
    intro b hba
    obtain ⟨x, hx, hCx⟩ := hj b hba
    rcases x with x | w
    · exact ⟨x, hx, hCx⟩
    · have hab : a = b := hCx
      exact False.elim (hba hab.symm)

/-- Isolated vertices preserve independent covers with any fixed index type. -/
theorem independent_color_cover_isolates_iff
    (G : SimpleGraph V) (W : Type v_i) (k : ℕ) :
    (∃ I : J → Set (V ⊕ W),
      (∀ j : J, (isolatedExtension G W).IsIndepSet (I j)) ∧
        ∀ C : (isolatedExtension G W).Coloring (Fin k), ∀ a : Fin k,
          ∃ j : J, ∀ b : Fin k, b ≠ a →
            ∃ x : V ⊕ W, x ∈ I j ∧ C x = b) ↔
    (∃ I : J → Set V,
      (∀ j : J, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : J, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b) := by
  constructor
  · rintro ⟨I, hI, hcover⟩
    refine ⟨fun j => (Sum.inl : V → V ⊕ W) ⁻¹' I j, ?_⟩
    exact independent_color_cover_remove_isolates G W I k hI hcover
  · rintro ⟨I, hI, hcover⟩
    refine ⟨fun j => (Sum.inl : V → V ⊕ W) '' I j, ?_⟩
    exact independent_color_cover_add_isolates G W I k hI hcover

/-- Isolated vertices preserve every finite feasible clone count r. -/
theorem finite_independent_color_cover_isolates_iff
    (G : SimpleGraph V) (W : Type v_i) (k r : ℕ) :
    (∃ I : Fin r → Set (V ⊕ W),
      (∀ j : Fin r, (isolatedExtension G W).IsIndepSet (I j)) ∧
        ∀ C : (isolatedExtension G W).Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V ⊕ W, x ∈ I j ∧ C x = b) ↔
    (∃ I : Fin r → Set V,
      (∀ j : Fin r, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b) :=
  independent_color_cover_isolates_iff (J := Fin r) G W k

end MathFleetColorCover


/-!
# Coloring and triangle-freeness prerequisites for base normalization

These helpers preserve coloring existence and triangle-freeness under
surjective independent blowups, and under adjoining isolated vertices.

The coloring equivalence for isolated vertices assumes a nonempty
finite palette explicitly. At k = 0, an empty original graph and a
nonempty isolated-vertex type would violate that equivalence.

These are generic complementary prerequisites; no minimum-cover
attainment, base-cost minimizer, or catalog theorem is claimed here.
-/

namespace MathFleetColorCover

universe u_n v_n w_n

variable {V : Type u_n} {W : Type v_n}

/-- A surjective independent blowup preserves existence of any palette coloring. -/
theorem surjective_comap_coloring_exists_iff
    (G : SimpleGraph V) (f : W → V) (hf : Function.Surjective f)
    (α : Type w_n) :
    Nonempty ((G.comap f).Coloring α) ↔ Nonempty (G.Coloring α) := by
  classical
  constructor
  · rintro ⟨C⟩
    let s : V → W := fun x => Classical.choose (hf x)
    have hs : ∀ x : V, f (s x) = x :=
      fun x => Classical.choose_spec (hf x)
    refine ⟨SimpleGraph.Coloring.mk (fun x => C (s x)) ?_⟩
    intro x y hxy
    apply C.valid
    change G.Adj (f (s x)) (f (s y))
    simpa only [hs] using hxy
  · rintro ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk (fun x => c (f x)) ?_⟩
    intro x y hxy
    exact c.valid hxy

/-- A surjective independent blowup is triangle-free exactly when its base is. -/
theorem surjective_comap_cliqueFree_three_iff
    (G : SimpleGraph V) (f : W → V) (hf : Function.Surjective f) :
    (G.comap f).CliqueFree 3 ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro hB s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
      SimpleGraph.is3Clique_iff.mp hs
    obtain ⟨x', hx'⟩ := hf x
    obtain ⟨y', hy'⟩ := hf y
    obtain ⟨z', hz'⟩ := hf z
    refine hB {x', y', z'}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩)
    · change G.Adj (f x') (f y')
      simpa only [hx', hy'] using hxy
    · change G.Adj (f x') (f z')
      simpa only [hx', hz'] using hxz
    · change G.Adj (f y') (f z')
      simpa only [hy', hz'] using hyz
  · intro hG s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
      SimpleGraph.is3Clique_iff.mp hs
    exact hG {f x, f y, f z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

/-- Adjoining isolated vertices preserves colorability for every positive k. -/
theorem isolatedExtension_colorable_iff
    (G : SimpleGraph V) (W : Type v_n) (k : ℕ) (hk : 0 < k) :
    (isolatedExtension G W).Colorable k ↔ G.Colorable k := by
  constructor
  · rintro ⟨C⟩
    refine ⟨SimpleGraph.Coloring.mk (fun x => C (Sum.inl x)) ?_⟩
    intro x y hxy
    exact C.valid
      (show (isolatedExtension G W).Adj (Sum.inl x) (Sum.inl y)
        from hxy)
  · rintro ⟨c⟩
    let a : Fin k := ⟨0, hk⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun x => match x with
        | Sum.inl v => c v
        | Sum.inr _ => a) ?_⟩
    rintro (x | x) (y | y) hxy
    · exact c.valid hxy
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hxy

/-- Adjoining isolated vertices preserves and reflects triangle-freeness. -/
theorem isolatedExtension_cliqueFree_three_iff
    (G : SimpleGraph V) (W : Type v_n) :
    (isolatedExtension G W).CliqueFree 3 ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro hB s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
      SimpleGraph.is3Clique_iff.mp hs
    exact hB {Sum.inl x, Sum.inl y, Sum.inl z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  · intro hG s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
      SimpleGraph.is3Clique_iff.mp hs
    rcases x with x | x <;>
      rcases y with y | y <;>
        rcases z with z | z <;>
          simp only [isolatedExtension, isolatedExtensionAdj] at hxy hxz hyz
    exact hG {x, y, z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

end MathFleetColorCover



/-!
# False-twin folding and isomorphism transport for color covers

Equal open neighborhoods permit deleting one of two distinct vertices
as an exact surjective independent blowup. The separate transport
lemma preserves the literal finite independent-cover predicate under
a graph isomorphism. Neither lemma assumes finite vertex types,
minimum attainment, a positive palette, or a catalog statement.
-/

namespace MathFleetColorCover

universe u_tf v_tf

/-- Fold one of two distinct vertices with equal open neighborhoods onto the other. -/
theorem exists_falseTwin_fold
    {V : Type u_tf} (G : SimpleGraph V)
    (x y : V) (hxy : x ≠ y)
    (hN : G.neighborSet x = G.neighborSet y) :
    ∃ q : V → {z : V // z ≠ y},
      Function.Surjective q ∧
        (G.induce {z : V | z ≠ y}).comap q = G := by
  classical
  let q : V → {z : V // z ≠ y} := fun z =>
    if hz : z = y then ⟨x, hxy⟩ else ⟨z, hz⟩
  have hq_y : (q y).val = x := by
    simp only [q, dif_pos rfl]
  have hq_ne (z : V) (hz : z ≠ y) : (q z).val = z := by
    simp only [q, dif_neg hz]
  have hrow (z : V) : G.Adj x z ↔ G.Adj y z := by
    change z ∈ G.neighborSet x ↔ z ∈ G.neighborSet y
    rw [hN]
  have hcol (z : V) : G.Adj z x ↔ G.Adj z y := by
    constructor
    · intro hz
      exact ((hrow z).mp hz.symm).symm
    · intro hz
      exact ((hrow z).mpr hz.symm).symm
  refine ⟨q, ?_, ?_⟩
  · intro z
    refine ⟨z.val, ?_⟩
    apply Subtype.ext
    exact hq_ne z.val z.property
  · ext u v
    change G.Adj (q u).val (q v).val ↔ G.Adj u v
    by_cases hu : u = y
    · subst u
      by_cases hv : v = y
      · subst v
        simp only [hq_y]
        constructor
        · intro h
          exact False.elim (G.loopless.irrefl x h)
        · intro h
          exact False.elim (G.loopless.irrefl y h)
      · simpa only [hq_y, hq_ne v hv] using hrow v
    · by_cases hv : v = y
      · subst v
        simpa only [hq_ne u hu, hq_y] using hcol u
      · simp only [hq_ne u hu, hq_ne v hv]

/-- A graph isomorphism preserves every finite feasible independent-cover count. -/
theorem independent_color_cover_iso_iff
    {V : Type u_tf} {W : Type v_tf}
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H)
    (k r : ℕ) :
    (∃ I : Fin r → Set V,
      (∀ j : Fin r, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b) ↔
    (∃ I : Fin r → Set W,
      (∀ j : Fin r, H.IsIndepSet (I j)) ∧
        ∀ c : H.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : W, x ∈ I j ∧ c x = b) := by
  have hsurjective : Function.Surjective (fun x : V => e x) :=
    e.toEquiv.surjective
  have hcomap : H.comap (fun x : V => e x) = G := by
    ext x y
    exact e.map_adj_iff
  let P : SimpleGraph V → Prop := fun K =>
    ∃ I : Fin r → Set V,
      (∀ j : Fin r, K.IsIndepSet (I j)) ∧
        ∀ c : K.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b
  have htransport : P (H.comap (fun x : V => e x)) = P G :=
    congrArg P hcomap
  have hcover :=
    finite_independent_color_cover_comap_iff
      H (fun x : V => e x) hsurjective k r
  constructor
  · intro hG
    exact hcover.mp (Eq.mpr htransport hG)
  · intro hH
    exact Eq.mp htransport (hcover.mpr hH)

end MathFleetColorCover

/-! Decompose an arbitrary graph at one isolated vertex. -/

namespace MathFleetColorCover

universe u_isolated_decomposition

/-- Removing an isolated vertex and adjoining one isolated point recovers the graph. -/
theorem isolated_vertex_induced_decomposition
    {V : Type u_isolated_decomposition}
    (G : SimpleGraph V) (a : V)
    (hisolated : ∀ x : V, ¬ G.Adj a x) :
    Nonempty (isolatedExtension (G.induce {x : V | x ≠ a}) Unit ≃g G) := by
  classical
  let e : ({x : V // x ≠ a} ⊕ Unit) ≃ V :=
    { toFun := Sum.elim (fun x => x.1) (fun _ => a)
      invFun := fun x => if h : x = a then Sum.inr () else Sum.inl ⟨x, h⟩
      left_inv := by
        rintro (x | w)
        · change (if h : x.1 = a then
              (Sum.inr () : {z : V // z ≠ a} ⊕ Unit) else Sum.inl ⟨x.1, h⟩) =
            Sum.inl x
          simp only [dif_neg x.2]
        · cases w
          change (if h : a = a then
              (Sum.inr () : {z : V // z ≠ a} ⊕ Unit) else Sum.inl ⟨a, h⟩) =
            Sum.inr ()
          simp
      right_inv := by
        intro x
        by_cases h : x = a
        · subst x
          simp [Sum.elim]
        · simp [Sum.elim, h] }
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  rintro (x | w) (y | z)
  · change G.Adj x.1 y.1 ↔ G.Adj x.1 y.1
    exact Iff.rfl
  · change G.Adj x.1 a ↔ False
    constructor
    · intro h
      exact hisolated x.1 (G.adj_symm h)
    · exact False.elim
  · change G.Adj a y.1 ↔ False
    constructor
    · exact hisolated y.1
    · exact False.elim
  · change G.Adj a a ↔ False
    constructor
    · exact hisolated a
    · exact False.elim

end MathFleetColorCover

/-!
# Conditional normalization of a minimizing feasible graph/cover pair

This extension expects the color-cover, blowup, isolated-vertex,
normalization, false-twin-fold, and graph-isomorphism transport helpers
to have been loaded. It introduces no minimum or tau definition.

The minimum hypothesis is literal: the current order plus clone count
is at most the order plus clone count of every finite triangle-free
graph on Fin n of the same exact chromatic number with a feasible
independent cover. Existence of a minimizing pair is not claimed.
-/

namespace MathFleetColorCover

universe u_cost

/-- Any smaller feasible base with the same clone count contradicts the stated bound. -/
theorem smaller_feasible_base_contradicts_bound
    {V : Type u_cost} (D : SimpleGraph V) [Fintype V]
    (m k r : ℕ) (hsmall : Fintype.card V < m)
    (htriangle : D.CliqueFree 3)
    (hchromatic : D.chromaticNumber = (k : ℕ∞))
    (hcover : (∃ I : Fin r → Set V,
      (∀ j : Fin r, D.IsIndepSet (I j)) ∧
        ∀ c : D.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b))
    (hmin : (∀ n : ℕ, ∀ H : SimpleGraph (Fin n), ∀ s : ℕ,
      H.CliqueFree 3 → H.chromaticNumber = (k : ℕ∞) →
      (∃ I : Fin s → Set (Fin n),
        (∀ j : Fin s, H.IsIndepSet (I j)) ∧
          ∀ c : H.Coloring (Fin k), ∀ a : Fin k,
            ∃ j : Fin s, ∀ b : Fin k, b ≠ a →
              ∃ x : Fin n, x ∈ I j ∧ c x = b) →
      m + r ≤ n + s)) :
    False := by
  classical
  let n : ℕ := Fintype.card V
  let H : SimpleGraph (Fin n) := D.overFin (n := n) rfl
  let e : D ≃g H := D.overFinIso (n := n) rfl
  have hHtriangle : H.CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩ htriangle
  have hHchromatic : H.chromaticNumber = (k : ℕ∞) :=
    (SimpleGraph.chromaticNumber_congr e).symm.trans hchromatic
  have hHcover : (∃ I : Fin r → Set (Fin n),
      (∀ j : Fin r, H.IsIndepSet (I j)) ∧
        ∀ c : H.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : (Fin n), x ∈ I j ∧ c x = b) :=
    (independent_color_cover_iso_iff D H e k r).mp hcover
  have hcost : m + r ≤ n + r :=
    hmin n H r hHtriangle hHchromatic hHcover
  have horder : m ≤ n := Nat.le_of_add_le_add_right hcost
  exact Nat.lt_irrefl (Fintype.card V) (Nat.lt_of_lt_of_le hsmall horder)

/-- A minimizing feasible pair has no distinct vertices with equal open neighborhoods. -/
theorem minimizing_cover_pair_no_false_twins
    {V : Type u_cost} (G : SimpleGraph V) [Fintype V]
    (k r : ℕ)
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞))
    (hcover : (∃ I : Fin r → Set V,
      (∀ j : Fin r, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b))
    (hmin : (∀ n : ℕ, ∀ H : SimpleGraph (Fin n), ∀ s : ℕ,
      H.CliqueFree 3 → H.chromaticNumber = (k : ℕ∞) →
      (∃ I : Fin s → Set (Fin n),
        (∀ j : Fin s, H.IsIndepSet (I j)) ∧
          ∀ c : H.Coloring (Fin k), ∀ a : Fin k,
            ∃ j : Fin s, ∀ b : Fin k, b ≠ a →
              ∃ x : Fin n, x ∈ I j ∧ c x = b) →
      Fintype.card V + r ≤ n + s)) :
    ∀ x y : V, x ≠ y → G.neighborSet x ≠ G.neighborSet y := by
  classical
  intro x y hxy hN
  let D : SimpleGraph {z : V // z ≠ y} := G.induce {z : V | z ≠ y}
  obtain ⟨q, hq, heq⟩ := exists_falseTwin_fold G x y hxy hN
  have hqeq : D.comap q = G := heq
  have hDtriangle : D.CliqueFree 3 := by
    apply (surjective_comap_cliqueFree_three_iff D q hq).mp
    simpa only [hqeq] using htriangle
  have hcolors : ∀ n : ℕ, G.Colorable n ↔ D.Colorable n := by
    intro n
    have hcomap : (D.comap q).Colorable n ↔ D.Colorable n := by
      unfold SimpleGraph.Colorable
      exact surjective_comap_coloring_exists_iff D q hq (Fin n)
    exact Eq.mp
      (congrArg (fun H : SimpleGraph V => H.Colorable n ↔ D.Colorable n) hqeq)
      hcomap
  have hDle : D.chromaticNumber ≤ G.chromaticNumber :=
    SimpleGraph.chromaticNumber_le_of_forall_imp
      (fun n h => (hcolors n).mp h)
  have hGle : G.chromaticNumber ≤ D.chromaticNumber :=
    SimpleGraph.chromaticNumber_le_of_forall_imp
      (fun n h => (hcolors n).mpr h)
  have hDchromatic : D.chromaticNumber = (k : ℕ∞) :=
    (le_antisymm hDle hGle).trans hchromatic
  have hDcover : (∃ I : Fin r → Set {z : V // z ≠ y},
      (∀ j : Fin r, D.IsIndepSet (I j)) ∧
        ∀ c : D.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : {z : V // z ≠ y}, x ∈ I j ∧ c x = b) := by
    apply (finite_independent_color_cover_comap_iff D q hq k r).mp
    exact Eq.mp
      (congrArg
        (fun H : SimpleGraph V =>
          ∃ I : Fin r → Set V,
            (∀ j : Fin r, H.IsIndepSet (I j)) ∧
              ∀ c : H.Coloring (Fin k), ∀ col : Fin k,
                ∃ j : Fin r, ∀ b : Fin k, b ≠ col →
                  ∃ w : V, w ∈ I j ∧ c w = b)
        hqeq.symm)
      hcover
  have hsmall : Fintype.card {z : V // z ≠ y} < Fintype.card V :=
    Fintype.card_subtype_lt
      (p := fun z : V => z ≠ y) (x := y) (fun h => h rfl)
  exact smaller_feasible_base_contradicts_bound D (Fintype.card V) k r
    hsmall hDtriangle hDchromatic hDcover hmin

/-- At chromatic number at least two, a minimizing feasible pair has no isolated vertex. -/
theorem minimizing_cover_pair_no_isolated_vertices
    {V : Type u_cost} (G : SimpleGraph V) [Fintype V]
    (k r : ℕ) (hk : 2 ≤ k)
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞))
    (hcover : (∃ I : Fin r → Set V,
      (∀ j : Fin r, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b))
    (hmin : (∀ n : ℕ, ∀ H : SimpleGraph (Fin n), ∀ s : ℕ,
      H.CliqueFree 3 → H.chromaticNumber = (k : ℕ∞) →
      (∃ I : Fin s → Set (Fin n),
        (∀ j : Fin s, H.IsIndepSet (I j)) ∧
          ∀ c : H.Coloring (Fin k), ∀ a : Fin k,
            ∃ j : Fin s, ∀ b : Fin k, b ≠ a →
              ∃ x : Fin n, x ∈ I j ∧ c x = b) →
      Fintype.card V + r ≤ n + s)) :
    ∀ a : V, ∃ x : V, G.Adj a x := by
  classical
  intro v0
  by_contra hnone
  have hisolated : ∀ x : V, ¬ G.Adj v0 x := by
    intro x hax
    exact hnone ⟨x, hax⟩
  let D : SimpleGraph {x : V // x ≠ v0} := G.induce {x : V | x ≠ v0}
  obtain ⟨e⟩ := isolated_vertex_induced_decomposition G v0 hisolated
  have hexttriangle : (isolatedExtension D Unit).CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap ⟨e.toCopy⟩ htriangle
  have hDtriangle : D.CliqueFree 3 :=
    (isolatedExtension_cliqueFree_three_iff D Unit).mp hexttriangle
  have hpositive : ∀ n : ℕ, 0 < n → (G.Colorable n ↔ D.Colorable n) := by
    intro n hn
    exact (SimpleGraph.colorable_congr e).symm.trans
      (isolatedExtension_colorable_iff D Unit n hn)
  have hDchromatic : D.chromaticNumber = (k : ℕ∞) := by
    cases k with
    | zero =>
        have hnot : ¬ (2 ≤ (0 : ℕ)) := by decide
        exact False.elim (hnot hk)
    | succ l =>
        have hl : 0 < l :=
          lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_succ_le_succ hk)
        have hGsucc : G.chromaticNumber = (l : ℕ∞) + 1 := by
          simpa only [Nat.cast_succ] using hchromatic
        have hpair : G.Colorable (l + 1) ∧ ¬ G.Colorable l :=
          SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp hGsucc
        have hDcolor : D.Colorable (l + 1) :=
          (hpositive (l + 1) (Nat.succ_pos l)).mp hpair.1
        have hDnot : ¬ D.Colorable l := by
          intro h
          exact hpair.2 ((hpositive l hl).mpr h)
        have hDsucc : D.chromaticNumber = (l : ℕ∞) + 1 :=
          SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
            ⟨hDcolor, hDnot⟩
        simpa only [Nat.cast_succ] using hDsucc
  have hextcover : (∃ I : Fin r → Set ({x : V // x ≠ v0} ⊕ Unit),
      (∀ j : Fin r, (isolatedExtension D Unit).IsIndepSet (I j)) ∧
        ∀ c : (isolatedExtension D Unit).Coloring (Fin k), ∀ col : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ col →
            ∃ x : ({x : V // x ≠ v0} ⊕ Unit), x ∈ I j ∧ c x = b) :=
    (independent_color_cover_iso_iff (isolatedExtension D Unit) G e k r).mpr hcover
  have hDcover : (∃ I : Fin r → Set {x : V // x ≠ v0},
      (∀ j : Fin r, D.IsIndepSet (I j)) ∧
        ∀ c : D.Coloring (Fin k), ∀ col : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ col →
            ∃ x : {x : V // x ≠ v0}, x ∈ I j ∧ c x = b) :=
    (finite_independent_color_cover_isolates_iff D Unit k r).mp hextcover
  have hsmall : Fintype.card {x : V // x ≠ v0} < Fintype.card V :=
    Fintype.card_subtype_lt
      (p := fun x : V => x ≠ v0) (x := v0) (fun h => h rfl)
  exact smaller_feasible_base_contradicts_bound D (Fintype.card V) k r
    hsmall hDtriangle hDchromatic hDcover hmin

/-- Every minimizing feasible pair at chromatic number at least two is normalized. -/
theorem minimizing_cover_pair_normalized
    {V : Type u_cost} (G : SimpleGraph V) [Fintype V]
    (k r : ℕ) (hk : 2 ≤ k)
    (htriangle : G.CliqueFree 3)
    (hchromatic : G.chromaticNumber = (k : ℕ∞))
    (hcover : (∃ I : Fin r → Set V,
      (∀ j : Fin r, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b))
    (hmin : (∀ n : ℕ, ∀ H : SimpleGraph (Fin n), ∀ s : ℕ,
      H.CliqueFree 3 → H.chromaticNumber = (k : ℕ∞) →
      (∃ I : Fin s → Set (Fin n),
        (∀ j : Fin s, H.IsIndepSet (I j)) ∧
          ∀ c : H.Coloring (Fin k), ∀ a : Fin k,
            ∃ j : Fin s, ∀ b : Fin k, b ≠ a →
              ∃ x : Fin n, x ∈ I j ∧ c x = b) →
      Fintype.card V + r ≤ n + s)) :
    (∀ a : V, ∃ x : V, G.Adj a x) ∧
      ∀ x y : V, x ≠ y → G.neighborSet x ≠ G.neighborSet y := by
  exact ⟨minimizing_cover_pair_no_isolated_vertices G k r hk
      htriangle hchromatic hcover hmin,
    minimizing_cover_pair_no_false_twins G k r
      htriangle hchromatic hcover hmin⟩

end MathFleetColorCover



/-!
# Identifying two nonadjacent vertices

The retained vertex type deletes y. The vertex x represents the pair
{x,y}; its neighbors are the union of their original neighbors.
Nonadjacency of x and y supplies looplessness. Every original edge
maps to an edge, so every coloring of the identified graph pulls back.

A triangle through the merged vertex lifts either to an original
triangle or to a three-edge walk from x to y. Thus the absence of both
obstructions ensures that the identified graph is triangle-free.

These helpers impose no finiteness, positive-palette, chromatic-value,
minimum-attainment, or catalog hypothesis.
-/

namespace MathFleetColorCover

universe u_ident

/-- The literal adjacency relation after merging y into x. -/
def identificationAdj {V : Type u_ident}
    (G : SimpleGraph V) (x y : V) :
    {z : V // z ≠ y} → {z : V // z ≠ y} → Prop :=
  fun u v => G.Adj u.val v.val ∨
    (u.val = x ∧ G.Adj y v.val) ∨
    (v.val = x ∧ G.Adj u.val y)

/-- Identify two nonadjacent vertices, retaining the type with y deleted. -/
def identificationGraph {V : Type u_ident}
    (G : SimpleGraph V) (x y : V) (hnonadj : ¬ G.Adj x y) :
    SimpleGraph {z : V // z ≠ y} where
  Adj := identificationAdj G x y
  symm := ⟨by
    intro u v h
    rcases h with h | ⟨hu, h⟩ | ⟨hv, h⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨hu, h.symm⟩)
    · exact Or.inr (Or.inl ⟨hv, h.symm⟩)
    ⟩
  loopless := ⟨by
    intro u h
    rcases h with h | ⟨hu, h⟩ | ⟨hu, h⟩
    · exact G.loopless.irrefl u.val h
    · apply hnonadj
      simpa only [hu] using h.symm
    · apply hnonadj
      simpa only [hu] using h
    ⟩

/-- The identified graph has exactly the three displayed adjacency cases. -/
theorem identificationGraph_adj_iff
    {V : Type u_ident} (G : SimpleGraph V)
    (x y : V) (hnonadj : ¬ G.Adj x y)
    (u v : {z : V // z ≠ y}) :
    (identificationGraph G x y hnonadj).Adj u v ↔
      G.Adj u.val v.val ∨
        (u.val = x ∧ G.Adj y v.val) ∨
        (v.val = x ∧ G.Adj u.val y) := Iff.rfl

/-- Send y to the retained representative x and fix every other vertex. -/
noncomputable def identificationMap {V : Type u_ident}
    (x y : V) (hxy : x ≠ y) : V → {z : V // z ≠ y} := by
  classical
  exact fun z => if hz : z = y then ⟨x, hxy⟩ else ⟨z, hz⟩

/-- Every retained vertex is represented by itself. -/
theorem identificationMap_surjective
    {V : Type u_ident} (x y : V) (hxy : x ≠ y) :
    Function.Surjective (identificationMap x y hxy) := by
  classical
  intro z
  refine ⟨z.val, ?_⟩
  apply Subtype.ext
  simp only [identificationMap, dif_neg z.property]

/-- Every original edge remains an edge under the identification map. -/
theorem identificationMap_adj
    {V : Type u_ident} (G : SimpleGraph V)
    (x y : V) (hxy : x ≠ y) (hnonadj : ¬ G.Adj x y)
    {u v : V} (h : G.Adj u v) :
    (identificationGraph G x y hnonadj).Adj
      (identificationMap x y hxy u) (identificationMap x y hxy v) := by
  classical
  let q : V → {z : V // z ≠ y} := identificationMap x y hxy
  have hq_y : (q y).val = x := by
    simp only [q, identificationMap, dif_pos rfl]
  have hq_ne (z : V) (hz : z ≠ y) : (q z).val = z := by
    simp only [q, identificationMap, dif_neg hz]
  change identificationAdj G x y (q u) (q v)
  by_cases hu : u = y
  · subst u
    by_cases hv : v = y
    · subst v
      exact False.elim (G.loopless.irrefl y h)
    · refine Or.inr (Or.inl ⟨hq_y, ?_⟩)
      simpa only [hq_ne v hv] using h
  · by_cases hv : v = y
    · subst v
      refine Or.inr (Or.inr ⟨hq_y, ?_⟩)
      simpa only [hq_ne u hu] using h
    · apply Or.inl
      simpa only [hq_ne u hu, hq_ne v hv] using h

/-- No original triangle and no three-edge walk prevent a triangle after merging. -/
theorem identificationGraph_cliqueFree_three
    {V : Type u_ident} (G : SimpleGraph V)
    (x y : V) (hxy : x ≠ y) (hnonadj : ¬ G.Adj x y)
    (htriangle : G.CliqueFree 3)
    (hno : ¬ ∃ a b : V, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y) :
    (identificationGraph G x y hnonadj).CliqueFree 3 := by
  classical
  let D : SimpleGraph {z : V // z ≠ y} :=
    identificationGraph G x y hnonadj
  let X : {z : V // z ≠ y} := ⟨x, hxy⟩
  have hoff
      (u v : {z : V // z ≠ y}) (hu : u.val ≠ x) (hv : v.val ≠ x)
      (h : D.Adj u v) : G.Adj u.val v.val := by
    rcases h with h | ⟨hu', h⟩ | ⟨hv', h⟩
    · exact h
    · exact False.elim (hu hu')
    · exact False.elim (hv hv')
  have hcenter
      (u : {z : V // z ≠ y}) (h : D.Adj X u) :
      G.Adj x u.val ∨ G.Adj y u.val := by
    rcases h with h | ⟨hX, h⟩ | ⟨hu, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hnonadj h)
  have hcenter_triangle
      (u v : {z : V // z ≠ y})
      (hXu : D.Adj X u) (hXv : D.Adj X v) (huv : D.Adj u v) : False := by
    have hu : u.val ≠ x := by
      intro hu
      have huX : u = X := Subtype.ext hu
      exact (D.ne_of_adj hXu) huX.symm
    have hv : v.val ≠ x := by
      intro hv
      have hvX : v = X := Subtype.ext hv
      exact (D.ne_of_adj hXv) hvX.symm
    have huvG : G.Adj u.val v.val := hoff u v hu hv huv
    rcases hcenter u hXu with hxu | hyu
    · rcases hcenter v hXv with hxv | hyv
      · exact htriangle {x, u.val, v.val}
          (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxu, hxv, huvG⟩)
      · exact hno ⟨u.val, v.val, hxu, huvG, hyv.symm⟩
    · rcases hcenter v hXv with hxv | hyv
      · exact hno ⟨v.val, u.val, hxv, huvG.symm, hyu.symm⟩
      · exact htriangle {y, u.val, v.val}
          (SimpleGraph.is3Clique_triple_iff.mpr ⟨hyu, hyv, huvG⟩)
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have huvD : D.Adj u v := huv
  have huwD : D.Adj u w := huw
  have hvwD : D.Adj v w := hvw
  by_cases hu : u.val = x
  · have huX : u = X := Subtype.ext hu
    subst u
    exact hcenter_triangle v w huvD huwD hvwD
  · by_cases hv : v.val = x
    · have hvX : v = X := Subtype.ext hv
      subst v
      exact hcenter_triangle u w huvD.symm hvwD huwD
    · by_cases hw : w.val = x
      · have hwX : w = X := Subtype.ext hw
        subst w
        exact hcenter_triangle u v huwD.symm hvwD.symm huvD
      · exact htriangle {u.val, v.val, w.val}
          (SimpleGraph.is3Clique_triple_iff.mpr
            ⟨hoff u v hu hv huvD, hoff u w hu hw huwD, hoff v w hv hw hvwD⟩)

/-- A coloring of the identified graph pulls back for every finite palette. -/
theorem identificationGraph_colorable_pullback
    {V : Type u_ident} (G : SimpleGraph V)
    (x y : V) (hxy : x ≠ y) (hnonadj : ¬ G.Adj x y)
    (k : ℕ) (hc : (identificationGraph G x y hnonadj).Colorable k) :
    G.Colorable k := by
  rcases hc with ⟨c⟩
  refine ⟨SimpleGraph.Coloring.mk
    (fun z => c (identificationMap x y hxy z)) ?_⟩
  intro u v h
  exact c.valid (identificationMap_adj G x y hxy hnonadj h)

/-- The smaller retained type supports the graph needed by the minimality argument. -/
theorem exists_identification_graph_of_no_three_walk
    {V : Type u_ident} (G : SimpleGraph V)
    (x y : V) (hxy : x ≠ y) (hnonadj : ¬ G.Adj x y)
    (htriangle : G.CliqueFree 3)
    (hno : ¬ ∃ a b : V, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y) :
    ∃ D : SimpleGraph {z : V // z ≠ y},
      D.CliqueFree 3 ∧ ∀ k : ℕ, D.Colorable k → G.Colorable k := by
  refine ⟨identificationGraph G x y hnonadj, ?_, ?_⟩
  · exact identificationGraph_cliqueFree_three G x y hxy hnonadj htriangle hno
  · intro k hc
    exact identificationGraph_colorable_pullback G x y hxy hnonadj k hc

end MathFleetColorCover

/-!
# Three-edge walks forced by strict chromatic order minimality

A triangle-free graph that is not k-colorable, while every strictly
smaller triangle-free graph is k-colorable, permits no identification
of distinct nonadjacent vertices that remains triangle-free.

The identification helper shows that an absent three-edge walk makes
exactly such a smaller graph. Relabel it onto Fin n and apply the
explicit order-minimality premise. No positive-palette hypothesis,
minimum-cover premise, or catalog statement is assumed here.
-/

namespace MathFleetColorCover

universe u_identification_minimal

/--
Every two distinct nonadjacent vertices of a strictly order-minimal
non-k-colorable triangle-free graph have a three-edge walk between them.
-/
theorem nonadjacent_three_edge_walk_of_order_minimality
    {V : Type u_identification_minimal}
    (G : SimpleGraph V) [Fintype V] (k : ℕ)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable k)
    (hsmall :
      ∀ n : ℕ, n < Fintype.card V →
        ∀ H : SimpleGraph (Fin n), H.CliqueFree 3 → H.Colorable k) :
    ∀ x y : V, x ≠ y → ¬ G.Adj x y →
      ∃ a b : V, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y := by
  classical
  intro x y hxy hnonadj
  by_contra hno
  obtain ⟨D, hDtriangle, hpullback⟩ :=
    exists_identification_graph_of_no_three_walk
      G x y hxy hnonadj htriangle hno
  let n : ℕ := Fintype.card {z : V // z ≠ y}
  let H : SimpleGraph (Fin n) := D.overFin (n := n) rfl
  let e : D ≃g H := D.overFinIso (n := n) rfl
  have hn : n < Fintype.card V :=
    Fintype.card_subtype_lt
      (p := fun z : V => z ≠ y) (x := y) (fun h => h rfl)
  have hHtriangle : H.CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩ hDtriangle
  have hHcolor : H.Colorable k := hsmall n hn H hHtriangle
  have hDcolor : D.Colorable k :=
    (SimpleGraph.colorable_congr e).mpr hHcolor
  exact hnot (hpullback k hDcolor)

end MathFleetColorCover


/-!
# Every two-edge path extends to a five-cycle under order minimality

The witness records five pairwise distinct vertices and the three closing
edges. Its first two edges are the path hypotheses. The endpoint inequality
excludes a backtracking walk. No positive-palette hypothesis is needed.
-/

namespace MathFleetColorCover

universe u_five_cycle

/-- Every two-edge path in the stated order-minimal graph lies on a five-cycle. -/
theorem two_edge_path_five_cycle_of_order_minimality
    {V : Type u_five_cycle}
    (G : SimpleGraph V) [Fintype V] (k : ℕ)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable k)
    (hsmall :
      ∀ n : ℕ, n < Fintype.card V →
        ∀ H : SimpleGraph (Fin n), H.CliqueFree 3 → H.Colorable k)
    (x z y : V) (hxz : G.Adj x z) (hzy : G.Adj z y) (hxy : x ≠ y) :
    ∃ a b : V,
      List.Pairwise (fun u v : V => u ≠ v) [x, z, y, b, a] ∧
        G.Adj y b ∧ G.Adj b a ∧ G.Adj a x := by
  classical
  have hnonadj : ¬ G.Adj x y := by
    intro h
    exact htriangle {x, z, y}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxz, h, hzy⟩)
  obtain ⟨a, b, hxa, hab, hby⟩ :=
    nonadjacent_three_edge_walk_of_order_minimality
      G k htriangle hnot hsmall x y hxy hnonadj
  have hneq_of_adj {u v : V} (h : G.Adj u v) : u ≠ v := by
    intro huv
    subst v
    exact G.loopless.irrefl u h
  have hxz_ne : x ≠ z := hneq_of_adj hxz
  have hxa_ne : x ≠ a := hneq_of_adj hxa
  have hzy_ne : z ≠ y := hneq_of_adj hzy
  have hyb_ne : y ≠ b := hneq_of_adj (G.adj_symm hby)
  have hba_ne : b ≠ a := hneq_of_adj (G.adj_symm hab)
  have hxb : x ≠ b := by
    intro h
    subst b
    exact hnonadj hby
  have hya : y ≠ a := by
    intro h
    subst a
    exact hnonadj hxa
  have hzb : z ≠ b := by
    intro h
    subst b
    exact htriangle {x, a, z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxa, hxz, hab⟩)
  have hza : z ≠ a := by
    intro h
    subst a
    exact htriangle {z, b, y}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hzy, hby⟩)
  refine ⟨a, b, ?_, G.adj_symm hby, G.adj_symm hab, G.adj_symm hxa⟩
  simp [List.pairwise_cons, hxz_ne, hxy, hxb, hxa_ne,
    hzy_ne, hzb, hza, hyb_ne, hya, hba_ne]

end MathFleetColorCover
