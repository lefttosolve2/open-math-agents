import OMAStatements.S_mo_342792
import Mathlib

theorem orbit_pushforward_map {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    OMA.S_mo_342792.IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_refl _, ?_⟩
  intro Y _ u hu
  have hK : ∀ k ∈ K, f k • u (QuotientGroup.mk 1) = u (QuotientGroup.mk 1) := by
    intro k hk
    rw [← hu, MulAction.Quotient.smul_mk]
    congr 1
    exact QuotientGroup.eq.2 (by simpa using hk)
  have hu1 : ∀ a : G, u (QuotientGroup.mk a) = f a • u (QuotientGroup.mk 1) := by
    intro a
    rw [← hu, MulAction.Quotient.smul_mk]
    simp
  refine ⟨fun q => Quotient.liftOn' q (fun h => h • u (QuotientGroup.mk 1)) ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    obtain ⟨k, hk, hkeq⟩ := Subgroup.mem_map.1 hab
    have hb : b = a * f k := by rw [hkeq]; group
    show a • u (QuotientGroup.mk 1) = b • u (QuotientGroup.mk 1)
    rw [hb, mul_smul, hK k hk]
  · intro h x
    induction x using QuotientGroup.induction_on with
    | H h' =>
      show (h * h') • u _ = h • (h' • u _)
      exact mul_smul _ _ _
  · intro a
    show f a • u (QuotientGroup.mk 1) = u (QuotientGroup.mk a)
    exact (hu1 a).symm
  · rintro v' ⟨hv1, hv2⟩
    funext x
    induction x using QuotientGroup.induction_on with
    | H h =>
      show v' (QuotientGroup.mk h) = h • u (QuotientGroup.mk 1)
      have h1 : (QuotientGroup.mk h : H ⧸ K.map f) = h • (QuotientGroup.mk 1 : H ⧸ K.map f) := by
        rw [MulAction.Quotient.smul_mk]; simp
      have h2 := hv2 1
      rw [map_one] at h2
      rw [h1, hv1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨fun f K => orbit_pushforward_map f K, ?_⟩
  intro n k _ _
  have h : (OMA.S_mo_342792.period n).map (OMA.S_mo_342792.circleMap k)
      = OMA.S_mo_342792.period (k * n) := by
    unfold OMA.S_mo_342792.period OMA.S_mo_342792.circleMap
    rw [MonoidHom.map_zpowers]
    congr 1
    rw [zpowersHom_apply, ← ofAdd_zsmul]
    congr 1
    push_cast
    simp [mul_comm]
  rw [← h]
  exact orbit_pushforward_map _ _
