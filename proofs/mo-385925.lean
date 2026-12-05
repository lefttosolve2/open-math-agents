import OMAStatements.S_mo_385925
import Mathlib

open OMA.S_mo_385925

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ h
  intro D
  have hD : ∀ z : L, ∀ d ∈ D, ⁅z, d⁆ = 0 := by
    intro z d hd
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      exact h z a b
    | zero => simp
    | add a b _ _ ha hb => rw [lie_add, ha, hb, add_zero]
    | smul c a _ ha => rw [lie_smul, ha, smul_zero]
  have hD' : ∀ z : L, ∀ d ∈ D, ⁅d, z⁆ = 0 := by
    intro z d hd
    rw [← lie_skew, hD z d hd, neg_zero]
  have hbr : ∀ x y : L, ⁅x, y⁆ ∈ D := fun x y => Submodule.subset_span ⟨(x, y), rfl⟩
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.mkQ (Submodule.range_mkQ D)
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  have hzero : ∀ x : L, D.mkQ x = 0 ↔ x ∈ D := by
    intro x
    rw [Submodule.mkQ_apply]
    exact Submodule.Quotient.mk_eq_zero D
  have hmem : ∀ x : L, x - s (D.mkQ x) ∈ D := by
    intro x
    rw [← hzero, map_sub, hs', sub_self]
  let f : L →ₗ[k] (L ⧸ D) × D :=
    D.mkQ.prod ((LinearMap.id - s ∘ₗ D.mkQ).codRestrict D (fun x => hmem x))
  let g : (L ⧸ D) × D →ₗ[k] L := s.coprod D.subtype
  have hfg : f ∘ₗ g = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨q, d⟩
    have hd0 : D.mkQ (d : L) = 0 := (hzero _).mpr d.2
    have h1 : D.mkQ (s q + (d : L)) = q := by rw [map_add, hs', hd0, add_zero]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show D.mkQ (s q + (d : L)) = q
      exact h1
    · show (s q + (d : L)) - s (D.mkQ (s q + (d : L))) = d
      rw [h1, add_sub_cancel_left]
  have hgf : g ∘ₗ f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    show s (D.mkQ x) + (x - s (D.mkQ x)) = x
    abel
  refine ⟨s, LinearEquiv.ofLinear f g hfg hgf, hs', fun x => rfl, fun x y => ⟨?_, ?_⟩⟩
  · show D.mkQ ⁅x, y⁆ = 0
    exact (hzero _).mpr (hbr x y)
  · show ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = ⁅s (D.mkQ x), s (D.mkQ y)⁆
    rw [(hzero _).mpr (hbr x y), map_zero, sub_zero]
    have ex : x = s (D.mkQ x) + (x - s (D.mkQ x)) := by abel
    have ey : y = s (D.mkQ y) + (y - s (D.mkQ y)) := by abel
    conv_lhs => rw [ex, ey]
    rw [add_lie, lie_add, lie_add, hD _ _ (hmem y), hD' _ _ (hmem x), hD' _ _ (hmem x)]
    simp
