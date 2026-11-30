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

