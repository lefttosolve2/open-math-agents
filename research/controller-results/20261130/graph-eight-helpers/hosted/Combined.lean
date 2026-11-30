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


/-! Named full-type guards for the complementary blowup helpers. -/

namespace MathFleetBlowupGuards

universe u_g v_g j_g

theorem guard_independent_color_cover_preimage :
  (∀ {V : Type u_g} {W : Type v_g} {J : Type j_g}
    (G : SimpleGraph V) (f : W → V) (hf : Function.Surjective f)
    (I : J → Set V) (k : ℕ),
    (∀ j : J, G.IsIndepSet (I j)) →
    (∀ c : G.Coloring (Fin k), ∀ a : Fin k,
      ∃ j : J, ∀ b : Fin k, b ≠ a →
        ∃ x : V, x ∈ I j ∧ c x = b) →
    (∀ j : J, (G.comap f).IsIndepSet (f ⁻¹' I j)) ∧
      ∀ C : (G.comap f).Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : W, x ∈ f ⁻¹' I j ∧ C x = b) :=
  @_root_.MathFleetColorCover.independent_color_cover_preimage

theorem guard_independent_color_cover_image :
  (∀ {V : Type u_g} {W : Type v_g} {J : Type j_g}
    (G : SimpleGraph V) (f : W → V)
    (I : J → Set W) (k : ℕ),
    (∀ j : J, (G.comap f).IsIndepSet (I j)) →
    (∀ C : (G.comap f).Coloring (Fin k), ∀ a : Fin k,
      ∃ j : J, ∀ b : Fin k, b ≠ a →
        ∃ x : W, x ∈ I j ∧ C x = b) →
    (∀ j : J, G.IsIndepSet (f '' I j)) ∧
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ f '' I j ∧ c x = b) :=
  @_root_.MathFleetColorCover.independent_color_cover_image

theorem guard_independent_color_cover_comap_iff :
  (∀ {V : Type u_g} {W : Type v_g} {J : Type j_g}
    (G : SimpleGraph V) (f : W → V) (hf : Function.Surjective f)
    (k : ℕ),
    (∃ I : J → Set W,
      (∀ j : J, (G.comap f).IsIndepSet (I j)) ∧
        ∀ C : (G.comap f).Coloring (Fin k), ∀ a : Fin k,
          ∃ j : J, ∀ b : Fin k, b ≠ a →
            ∃ x : W, x ∈ I j ∧ C x = b) ↔
    (∃ I : J → Set V,
      (∀ j : J, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : J, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :=
  @_root_.MathFleetColorCover.independent_color_cover_comap_iff

theorem guard_finite_independent_color_cover_comap_iff :
  (∀ {V : Type u_g} {W : Type v_g}
    (G : SimpleGraph V) (f : W → V) (hf : Function.Surjective f)
    (k r : ℕ),
    (∃ I : Fin r → Set W,
      (∀ j : Fin r, (G.comap f).IsIndepSet (I j)) ∧
        ∀ C : (G.comap f).Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : W, x ∈ I j ∧ C x = b) ↔
    (∃ I : Fin r → Set V,
      (∀ j : Fin r, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :=
  @_root_.MathFleetColorCover.finite_independent_color_cover_comap_iff

end MathFleetBlowupGuards

/-! Named full-type guards for isolated-vertex color-cover invariance.
This file is appended to Source.lean by the helper verifier.
-/

namespace MathFleetIsolatesGuards

universe u_iso_guard v_iso_guard j_iso_guard

theorem guard_independent_color_cover_add_isolates :
  (∀ {V : Type u_iso_guard} {J : Type j_iso_guard}
    (G : SimpleGraph V) (W : Type v_iso_guard)
    (I : J → Set V) (k : ℕ),
    (∀ j : J, G.IsIndepSet (I j)) →
    (∀ c : G.Coloring (Fin k), ∀ a : Fin k,
      ∃ j : J, ∀ b : Fin k, b ≠ a →
        ∃ x : V, x ∈ I j ∧ c x = b) →
    (∀ j : J, (MathFleetColorCover.isolatedExtension G W).IsIndepSet
      ((Sum.inl : V → V ⊕ W) '' I j)) ∧
      ∀ C : (MathFleetColorCover.isolatedExtension G W).Coloring (Fin k),
        ∀ a : Fin k, ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V ⊕ W, x ∈ (Sum.inl : V → V ⊕ W) '' I j ∧ C x = b) :=
  @_root_.MathFleetColorCover.independent_color_cover_add_isolates

theorem guard_independent_color_cover_remove_isolates :
  (∀ {V : Type u_iso_guard} {J : Type j_iso_guard}
    (G : SimpleGraph V) (W : Type v_iso_guard)
    (I : J → Set (V ⊕ W)) (k : ℕ),
    (∀ j : J, (MathFleetColorCover.isolatedExtension G W).IsIndepSet (I j)) →
    (∀ C : (MathFleetColorCover.isolatedExtension G W).Coloring (Fin k),
      ∀ a : Fin k, ∃ j : J, ∀ b : Fin k, b ≠ a →
        ∃ x : V ⊕ W, x ∈ I j ∧ C x = b) →
    (∀ j : J, G.IsIndepSet ((Sum.inl : V → V ⊕ W) ⁻¹' I j)) ∧
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ (Sum.inl : V → V ⊕ W) ⁻¹' I j ∧ c x = b) :=
  @_root_.MathFleetColorCover.independent_color_cover_remove_isolates

theorem guard_independent_color_cover_isolates_iff :
  (∀ {V : Type u_iso_guard} {J : Type j_iso_guard}
    (G : SimpleGraph V) (W : Type v_iso_guard) (k : ℕ),
    (∃ I : J → Set (V ⊕ W),
      (∀ j : J, (MathFleetColorCover.isolatedExtension G W).IsIndepSet (I j)) ∧
        ∀ C : (MathFleetColorCover.isolatedExtension G W).Coloring (Fin k),
          ∀ a : Fin k, ∃ j : J, ∀ b : Fin k, b ≠ a →
            ∃ x : V ⊕ W, x ∈ I j ∧ C x = b) ↔
    (∃ I : J → Set V,
      (∀ j : J, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : J, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :=
  @_root_.MathFleetColorCover.independent_color_cover_isolates_iff

theorem guard_finite_independent_color_cover_isolates_iff :
  (∀ {V : Type u_iso_guard}
    (G : SimpleGraph V) (W : Type v_iso_guard) (k r : ℕ),
    (∃ I : Fin r → Set (V ⊕ W),
      (∀ j : Fin r, (MathFleetColorCover.isolatedExtension G W).IsIndepSet (I j)) ∧
        ∀ C : (MathFleetColorCover.isolatedExtension G W).Coloring (Fin k),
          ∀ a : Fin k, ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V ⊕ W, x ∈ I j ∧ C x = b) ↔
    (∃ I : Fin r → Set V,
      (∀ j : Fin r, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b)) :=
  @_root_.MathFleetColorCover.finite_independent_color_cover_isolates_iff

end MathFleetIsolatesGuards


#print axioms _root_.MathFleetColorCover.independent_color_cover_preimage
#print axioms _root_.MathFleetBlowupGuards.guard_independent_color_cover_preimage
#print axioms _root_.MathFleetColorCover.independent_color_cover_image
#print axioms _root_.MathFleetBlowupGuards.guard_independent_color_cover_image
#print axioms _root_.MathFleetColorCover.independent_color_cover_comap_iff
#print axioms _root_.MathFleetBlowupGuards.guard_independent_color_cover_comap_iff
#print axioms _root_.MathFleetColorCover.finite_independent_color_cover_comap_iff
#print axioms _root_.MathFleetBlowupGuards.guard_finite_independent_color_cover_comap_iff
#print axioms _root_.MathFleetColorCover.independent_color_cover_add_isolates
#print axioms _root_.MathFleetIsolatesGuards.guard_independent_color_cover_add_isolates
#print axioms _root_.MathFleetColorCover.independent_color_cover_remove_isolates
#print axioms _root_.MathFleetIsolatesGuards.guard_independent_color_cover_remove_isolates
#print axioms _root_.MathFleetColorCover.independent_color_cover_isolates_iff
#print axioms _root_.MathFleetIsolatesGuards.guard_independent_color_cover_isolates_iff
#print axioms _root_.MathFleetColorCover.finite_independent_color_cover_isolates_iff
#print axioms _root_.MathFleetIsolatesGuards.guard_finite_independent_color_cover_isolates_iff
