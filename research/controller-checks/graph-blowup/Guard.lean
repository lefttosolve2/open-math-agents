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


/-! Named full-type guards for four base-normalization prerequisites.
Append this file to the corresponding Source.lean before checking.
-/

namespace MathFleetNormalizationGuards

universe u_norm_guard v_norm_guard w_norm_guard

theorem guard_surjective_comap_coloring_exists_iff :
  (∀ {V : Type u_norm_guard} {W : Type v_norm_guard}
    (G : SimpleGraph V) (f : W → V) (hf : Function.Surjective f)
    (α : Type w_norm_guard),
    Nonempty ((G.comap f).Coloring α) ↔ Nonempty (G.Coloring α)) :=
  @_root_.MathFleetColorCover.surjective_comap_coloring_exists_iff

theorem guard_surjective_comap_cliqueFree_three_iff :
  (∀ {V : Type u_norm_guard} {W : Type v_norm_guard}
    (G : SimpleGraph V) (f : W → V) (hf : Function.Surjective f),
    (G.comap f).CliqueFree 3 ↔ G.CliqueFree 3) :=
  @_root_.MathFleetColorCover.surjective_comap_cliqueFree_three_iff

theorem guard_isolatedExtension_colorable_iff :
  (∀ {V : Type u_norm_guard}
    (G : SimpleGraph V) (W : Type v_norm_guard) (k : ℕ) (hk : 0 < k),
    (MathFleetColorCover.isolatedExtension G W).Colorable k ↔ G.Colorable k) :=
  @_root_.MathFleetColorCover.isolatedExtension_colorable_iff

theorem guard_isolatedExtension_cliqueFree_three_iff :
  (∀ {V : Type u_norm_guard}
    (G : SimpleGraph V) (W : Type v_norm_guard),
    (MathFleetColorCover.isolatedExtension G W).CliqueFree 3 ↔ G.CliqueFree 3) :=
  @_root_.MathFleetColorCover.isolatedExtension_cliqueFree_three_iff

end MathFleetNormalizationGuards


/-! Named full-type guards for the false-twin and isomorphism bridges. -/

namespace MathFleetStructureTwinsGuards

universe u_tfg v_tfg

theorem guard_exists_falseTwin_fold :
  (∀ {V : Type u_tfg} (G : SimpleGraph V)
    (x y : V) (hxy : x ≠ y)
    (hN : G.neighborSet x = G.neighborSet y),
    ∃ q : V → {z : V // z ≠ y},
      Function.Surjective q ∧
        (G.induce {z : V | z ≠ y}).comap q = G) :=
  @_root_.MathFleetColorCover.exists_falseTwin_fold

theorem guard_independent_color_cover_iso_iff :
  (∀ {V : Type u_tfg} {W : Type v_tfg}
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H)
    (k r : ℕ),
    (∃ I : Fin r → Set V,
      (∀ j : Fin r, G.IsIndepSet (I j)) ∧
        ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : V, x ∈ I j ∧ c x = b) ↔
    (∃ I : Fin r → Set W,
      (∀ j : Fin r, H.IsIndepSet (I j)) ∧
        ∀ c : H.Coloring (Fin k), ∀ a : Fin k,
          ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
            ∃ x : W, x ∈ I j ∧ c x = b)) :=
  @_root_.MathFleetColorCover.independent_color_cover_iso_iff

end MathFleetStructureTwinsGuards

/-! Named full-type guard for the isolated-vertex decomposition. -/

namespace MathFleetIsolatedDecompositionGuards

universe u_isolated_decomposition_guard

theorem guard_isolated_vertex_induced_decomposition :
    (∀ {V : Type u_isolated_decomposition_guard}
      (G : SimpleGraph V) (a : V),
      (∀ x : V, ¬ G.Adj a x) →
        Nonempty
          (MathFleetColorCover.isolatedExtension
            (G.induce {x : V | x ≠ a}) Unit ≃g G)) :=
  @_root_.MathFleetColorCover.isolated_vertex_induced_decomposition

end MathFleetIsolatedDecompositionGuards

/-!
Independent full-type guards for conditional minimum-cost normalization.

ExpectedFeasible and ExpectedMin are defined here from their literal
mathematical content. They do not reference any source-side predicate
or alias. The source declarations are used only as proof terms.
-/

namespace MathFleetMinimizerGuards

universe u_cost_guard

def ExpectedFeasible {V : Type u_cost_guard}
    (G : SimpleGraph V) (k r : ℕ) : Prop :=
  ∃ I : Fin r → Set V,
    (∀ j : Fin r, G.IsIndepSet (I j)) ∧
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : Fin r, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b

def ExpectedMin (m k r : ℕ) : Prop :=
  ∀ n : ℕ, ∀ H : SimpleGraph (Fin n), ∀ s : ℕ,
    H.CliqueFree 3 → H.chromaticNumber = (k : ℕ∞) →
      ExpectedFeasible H k s → m + r ≤ n + s

theorem guard_smaller_feasible_base_contradicts_bound :
  (∀ {V : Type u_cost_guard} (D : SimpleGraph V) [Fintype V]
    (m k r : ℕ),
    Fintype.card V < m →
    D.CliqueFree 3 →
    D.chromaticNumber = (k : ℕ∞) →
    ExpectedFeasible D k r →
    ExpectedMin m k r →
    False) :=
  @_root_.MathFleetColorCover.smaller_feasible_base_contradicts_bound

theorem guard_minimizing_cover_pair_no_false_twins :
  (∀ {V : Type u_cost_guard} (G : SimpleGraph V) [Fintype V]
    (k r : ℕ),
    G.CliqueFree 3 →
    G.chromaticNumber = (k : ℕ∞) →
    ExpectedFeasible G k r →
    ExpectedMin (Fintype.card V) k r →
    ∀ x y : V, x ≠ y → G.neighborSet x ≠ G.neighborSet y) :=
  @_root_.MathFleetColorCover.minimizing_cover_pair_no_false_twins

theorem guard_minimizing_cover_pair_no_isolated_vertices :
  (∀ {V : Type u_cost_guard} (G : SimpleGraph V) [Fintype V]
    (k r : ℕ), 2 ≤ k →
    G.CliqueFree 3 →
    G.chromaticNumber = (k : ℕ∞) →
    ExpectedFeasible G k r →
    ExpectedMin (Fintype.card V) k r →
    ∀ a : V, ∃ x : V, G.Adj a x) :=
  @_root_.MathFleetColorCover.minimizing_cover_pair_no_isolated_vertices

theorem guard_minimizing_cover_pair_normalized :
  (∀ {V : Type u_cost_guard} (G : SimpleGraph V) [Fintype V]
    (k r : ℕ), 2 ≤ k →
    G.CliqueFree 3 →
    G.chromaticNumber = (k : ℕ∞) →
    ExpectedFeasible G k r →
    ExpectedMin (Fintype.card V) k r →
    (∀ a : V, ∃ x : V, G.Adj a x) ∧
      ∀ x y : V, x ≠ y → G.neighborSet x ≠ G.neighborSet y) :=
  @_root_.MathFleetColorCover.minimizing_cover_pair_normalized

end MathFleetMinimizerGuards


/-! Named literal-type guards for nonadjacent vertex identification. -/

namespace MathFleetIdentificationGuards

universe u_ident_guard

theorem guard_identificationGraph_adj_iff :
  (∀ {V : Type u_ident_guard} (G : SimpleGraph V)
    (x y : V) (hnonadj : ¬ G.Adj x y)
    (u v : {z : V // z ≠ y}),
    (MathFleetColorCover.identificationGraph G x y hnonadj).Adj u v ↔
      G.Adj u.val v.val ∨
        (u.val = x ∧ G.Adj y v.val) ∨
        (v.val = x ∧ G.Adj u.val y)) :=
  @_root_.MathFleetColorCover.identificationGraph_adj_iff

theorem guard_identificationMap_surjective :
  (∀ {V : Type u_ident_guard} (x y : V) (hxy : x ≠ y),
    Function.Surjective (MathFleetColorCover.identificationMap x y hxy)) :=
  @_root_.MathFleetColorCover.identificationMap_surjective

theorem guard_identificationMap_adj :
  (∀ {V : Type u_ident_guard} (G : SimpleGraph V)
    (x y : V) (hxy : x ≠ y) (hnonadj : ¬ G.Adj x y)
    {u v : V}, G.Adj u v →
    (MathFleetColorCover.identificationGraph G x y hnonadj).Adj
      (MathFleetColorCover.identificationMap x y hxy u)
      (MathFleetColorCover.identificationMap x y hxy v)) :=
  @_root_.MathFleetColorCover.identificationMap_adj

theorem guard_identificationGraph_cliqueFree_three :
  (∀ {V : Type u_ident_guard} (G : SimpleGraph V)
    (x y : V) (hxy : x ≠ y) (hnonadj : ¬ G.Adj x y),
    G.CliqueFree 3 →
    (¬ ∃ a b : V, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y) →
    (MathFleetColorCover.identificationGraph G x y hnonadj).CliqueFree 3) :=
  @_root_.MathFleetColorCover.identificationGraph_cliqueFree_three

theorem guard_identificationGraph_colorable_pullback :
  (∀ {V : Type u_ident_guard} (G : SimpleGraph V)
    (x y : V) (hxy : x ≠ y) (hnonadj : ¬ G.Adj x y)
    (k : ℕ),
    (MathFleetColorCover.identificationGraph G x y hnonadj).Colorable k →
      G.Colorable k) :=
  @_root_.MathFleetColorCover.identificationGraph_colorable_pullback

theorem guard_exists_identification_graph_of_no_three_walk :
  (∀ {V : Type u_ident_guard} (G : SimpleGraph V)
    (x y : V) (hxy : x ≠ y) (hnonadj : ¬ G.Adj x y),
    G.CliqueFree 3 →
    (¬ ∃ a b : V, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y) →
    ∃ D : SimpleGraph {z : V // z ≠ y},
      D.CliqueFree 3 ∧ ∀ k : ℕ, D.Colorable k → G.Colorable k) :=
  @_root_.MathFleetColorCover.exists_identification_graph_of_no_three_walk

end MathFleetIdentificationGuards

/-! Independent full-type guard for the strict-order-minimality walk theorem. -/

namespace MathFleetIdentificationMinimalGuards

universe u_identification_guard

theorem guard_nonadjacent_three_edge_walk_of_order_minimality :
  (∀ {V : Type u_identification_guard}
    (G : SimpleGraph V) [Fintype V] (k : ℕ),
    G.CliqueFree 3 →
    ¬ G.Colorable k →
    (∀ n : ℕ, n < Fintype.card V →
      ∀ H : SimpleGraph (Fin n), H.CliqueFree 3 → H.Colorable k) →
    ∀ x y : V, x ≠ y → ¬ G.Adj x y →
      ∃ a b : V, G.Adj x a ∧ G.Adj a b ∧ G.Adj b y) :=
  @_root_.MathFleetColorCover.nonadjacent_three_edge_walk_of_order_minimality

end MathFleetIdentificationMinimalGuards


/-! Independent full-type guard for the five-cycle witness. -/

namespace MathFleetFiveCycleGuards

universe u_five_cycle_guard

theorem guard_two_edge_path_five_cycle_of_order_minimality :
  (∀ {V : Type u_five_cycle_guard}
    (G : SimpleGraph V) [Fintype V] (k : ℕ),
    G.CliqueFree 3 →
    ¬ G.Colorable k →
    (∀ n : ℕ, n < Fintype.card V →
      ∀ H : SimpleGraph (Fin n), H.CliqueFree 3 → H.Colorable k) →
    ∀ x z y : V, G.Adj x z → G.Adj z y → x ≠ y →
      ∃ a b : V,
        List.Pairwise (fun u v : V => u ≠ v) [x, z, y, b, a] ∧
          G.Adj y b ∧ G.Adj b a ∧ G.Adj a x) :=
  @_root_.MathFleetColorCover.two_edge_path_five_cycle_of_order_minimality

end MathFleetFiveCycleGuards
