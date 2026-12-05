import OMAStatements.S_mo_385925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ h D
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.mkQ
    (LinearMap.range_eq_top.2 D.mkQ_surjective)
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  have hD : ∀ x, x - s (D.mkQ x) ∈ D := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero D, ← Submodule.mkQ_apply, map_sub, hs', sub_self]
  have hc : ∀ d ∈ D, ∀ y : L, ⁅d, y⁆ = 0 := by
    intro d hd y
    change d ∈ Submodule.span k _ at hd
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      rw [← lie_skew, h, neg_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [add_lie, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_lie, ha, smul_zero]
  have hc' : ∀ d ∈ D, ∀ y : L, ⁅y, d⁆ = 0 := fun d hd y => by
    rw [← lie_skew, hc d hd, neg_zero]
  have hbr : ∀ x y : L, ⁅x, y⁆ ∈ D := fun x y => Submodule.subset_span ⟨(x, y), rfl⟩
  have hq : ∀ d ∈ D, D.mkQ d = 0 := fun d hd => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hd
  refine ⟨s,
    { toFun := fun x => (D.mkQ x, ⟨x - s (D.mkQ x), hD x⟩)
      map_add' := ?_
      map_smul' := ?_
      invFun := fun p => s p.1 + (p.2 : L)
      left_inv := ?_
      right_inv := ?_ }, hs', fun x => rfl, ?_⟩
  · intro x y
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp
    · simp only [map_add, Prod.snd_add, Submodule.coe_add]
      abel
  · intro c x
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp
    · simp only [map_smul, Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply, smul_sub]
  · intro x
    simp
  · rintro ⟨q, d, hd⟩
    have h1 : D.mkQ (s q + d) = q := by rw [map_add, hs', hq d hd, add_zero]
    refine Prod.ext h1 (Subtype.ext ?_)
    simp only [h1]
    abel
  · intro x y
    have key : ⁅x, y⁆ = ⁅s (D.mkQ x), s (D.mkQ y)⁆ := by
      have h1 := hc _ (hD x) y
      have h2 := hc' _ (hD y) (s (D.mkQ x))
      rw [sub_lie, sub_eq_zero] at h1
      rw [lie_sub, sub_eq_zero] at h2
      rw [h1, h2]
    refine ⟨hq _ (hbr x y), ?_⟩
    change ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = _
    rw [hq _ (hbr x y), map_zero, sub_zero, key]
