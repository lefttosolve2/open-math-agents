import OMAStatements.S_mo_385925
import Mathlib

/-!
# Two-step nilpotent Lie algebras are isomorphic to their associated graded (MathOverflow 385925)

For a two-step nilpotent Lie algebra `L` over a field `k` with commutator ideal `D`, any
`k`-linear section `s : L ⧸ D →ₗ[k] L` of `D.mkQ` gives a `k`-linear isomorphism
`e : L ≃ₗ[k] (L ⧸ D) × D` via `x ↦ (D.mkQ x, x - s (D.mkQ x))`. Since `⁅D, L⁆ = 0` and
`⁅L, D⁆ = 0`, we have `⁅x, y⁆ = ⁅s (D.mkQ x), s (D.mkQ y)⁆` for all `x, y : L`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ h2 D
  let b := Module.Free.chooseBasis k (L ⧸ D)
  let s : (L ⧸ D) →ₗ[k] L :=
    b.constr k (fun i => Classical.choose (Submodule.mkQ_surjective D (b i)))
  have hs : ∀ q : L ⧸ D, D.mkQ (s q) = q := by
    have hcomp : D.mkQ.comp s = LinearMap.id := by
      refine b.ext fun i => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
      exact Classical.choose_spec (Submodule.mkQ_surjective D (b i))
    exact LinearMap.congr_fun hcomp
  have hcomm_mem : ∀ x y : L, ⁅x, y⁆ ∈ D := fun x y =>
    Submodule.subset_span ⟨(x, y), rfl⟩
  have hright : ∀ x : L, ∀ d ∈ D, ⁅x, d⁆ = 0 := by
    intro x d hd
    refine Submodule.span_induction (p := fun d _ => ⁅x, d⁆ = 0) ?_ ?_ ?_ ?_ hd
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      exact h2 x a b
    · exact lie_zero x
    · intro a b _ _ ha hb
      rw [lie_add, ha, hb, add_zero]
    · intro c a _ ha
      rw [lie_smul, ha, smul_zero]
  have hleft : ∀ d ∈ D, ∀ y : L, ⁅d, y⁆ = 0 := by
    intro d hd y
    rw [← lie_skew, hright y d hd, neg_zero]
  have hsub_mem : ∀ x : L, x - s (D.mkQ x) ∈ D := by
    intro x
    have hk : x - s (D.mkQ x) ∈ LinearMap.ker D.mkQ := by
      rw [LinearMap.mem_ker, map_sub, hs (D.mkQ x), sub_self]
    rwa [Submodule.ker_mkQ] at hk
  let e : L ≃ₗ[k] ((L ⧸ D) × D) :=
    { toFun := fun x => (D.mkQ x, ⟨x - s (D.mkQ x), hsub_mem x⟩)
      map_add' := fun x y => by
        ext
        · exact map_add D.mkQ x y
        · change (x + y) - s (D.mkQ (x + y)) = (x - s (D.mkQ x)) + (y - s (D.mkQ y))
          rw [map_add, map_add]
          abel
      map_smul' := fun c x => by
        ext
        · exact map_smul D.mkQ c x
        · change (c • x) - s (D.mkQ (c • x)) = c • (x - s (D.mkQ x))
          rw [map_smul, map_smul, smul_sub]
      invFun := fun p => s p.1 + (p.2 : L)
      left_inv := fun x => by
        dsimp
        abel
      right_inv := fun ⟨q, d⟩ => by
        have hd0 : D.mkQ (d : L) = 0 := by
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact d.prop
        ext
        · change D.mkQ (s q + (d : L)) = q
          rw [map_add, hs q, hd0, add_zero]
        · change s q + (d : L) - s (D.mkQ (s q + (d : L))) = (d : L)
          rw [map_add, hs q, hd0, add_zero, add_sub_cancel_left] }
  refine ⟨s, e, hs, fun _ => rfl, fun x y => ⟨?_, ?_⟩⟩
  · change D.mkQ ⁅x, y⁆ = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hcomm_mem x y
  · have hq0 : D.mkQ ⁅x, y⁆ = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hcomm_mem x y
    have hsplit_x : x = s (D.mkQ x) + (x - s (D.mkQ x)) := (add_sub_cancel _ _).symm
    have hsplit_y : y = s (D.mkQ y) + (y - s (D.mkQ y)) := (add_sub_cancel _ _).symm
    calc ((e ⁅x, y⁆).2 : L) = ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) := rfl
      _ = ⁅x, y⁆ := by rw [hq0, map_zero, sub_zero]
      _ = ⁅s (D.mkQ x) + (x - s (D.mkQ x)), s (D.mkQ y) + (y - s (D.mkQ y))⁆ := by
          conv_lhs => rw [hsplit_x, hsplit_y]
      _ = ⁅s (D.mkQ x), s (D.mkQ y)⁆ + ⁅s (D.mkQ x), y - s (D.mkQ y)⁆ +
          (⁅x - s (D.mkQ x), s (D.mkQ y)⁆ + ⁅x - s (D.mkQ x), y - s (D.mkQ y)⁆) := by
          rw [add_lie, lie_add, lie_add]
      _ = ⁅s (D.mkQ x), s (D.mkQ y)⁆ := by
          rw [hright (s (D.mkQ x)) _ (hsub_mem y),
              hleft _ (hsub_mem x) (s (D.mkQ y)),
              hleft _ (hsub_mem x) (y - s (D.mkQ y))]
          simp only [add_zero]
