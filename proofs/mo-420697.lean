import OMAStatements.S_mo_420697

open Metric NormedSpace Set
open scoped ContDiff InnerProductSpace Manifold

namespace MO420697Proof

open OMA.S_mo_420697

lemma inner_eq_one_iff {n : ℕ} {a b : E n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ⟪a, b⟫_ℝ = 1 ↔ a = b := by
  constructor
  · intro h
    have h0 : ‖a - b‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, ha, hb, h]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rintro rfl
    rw [real_inner_self_eq_norm_sq, ha, one_pow]

lemma inner_lt_one_of_ne {n : ℕ} {a b : E n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ b) :
    ⟪a, b⟫_ℝ < 1 := by
  have hpos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, ha, hb] at hpos
  linarith

lemma g_eq_id {n : ℕ} (g : SphereDiffeomorph n) (hg : MonotoneRadialExtension g) (v : Sphere n) :
    g v = v := by
  obtain ⟨u, hu0⟩ := g.surjective v
  have hu : g u = v := hu0
  suffices huv : u = v by subst huv; exact hu
  by_contra huv
  have hu_norm : ‖(u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv_norm : ‖(v : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hu_ne : (u : E n) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu_norm
    norm_num at hu_norm
  have hv_ne : (v : E n) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv_norm
    norm_num at hv_norm
  have h2_ne : (u : E n) + (2 : ℝ) • (v : E n) ≠ 0 := by
    intro h
    have h1 : (2 : ℝ) • (v : E n) = -(u : E n) := eq_neg_of_add_eq_zero_right h
    have hnorm := congr_arg norm h1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hv_norm, mul_one,
      norm_neg, hu_norm] at hnorm
    norm_num at hnorm
  let w : Sphere n :=
    ⟨normalize ((u : E n) + (2 : ℝ) • (v : E n)),
      mem_sphere_zero_iff_norm.mpr (norm_normalize h2_ne)⟩
  have hwu : w ≠ u := by
    intro hw
    have hweq : normalize ((u : E n) + (2 : ℝ) • (v : E n)) = (u : E n) :=
      congr_arg Subtype.val hw
    have hsmul : (u : E n) + (2 : ℝ) • (v : E n) =
        ‖(u : E n) + (2 : ℝ) • (v : E n)‖ • (u : E n) := by
      have h1 := norm_smul_normalize ((u : E n) + (2 : ℝ) • (v : E n))
      rw [hweq] at h1
      exact h1.symm
    set c : ℝ := ‖(u : E n) + (2 : ℝ) • (v : E n)‖
    have h2v : (2 : ℝ) • (v : E n) = (c - 1) • (u : E n) := by
      rw [sub_smul, one_smul]
      exact eq_sub_of_add_eq' hsmul
    have hinner := congr_arg (fun z => ⟪z, (u : E n)⟫_ℝ) h2v
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at hinner
    have hnorm2 := congr_arg norm h2v
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      hv_norm, hu_norm, mul_one, mul_one] at hnorm2
    have hc_abs : |c - 1| = 2 := by simpa [Real.norm_eq_abs] using hnorm2.symm
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hc_abs with hc1 | hc1
    · have hvu : ⟪(v : E n), (u : E n)⟫_ℝ = 1 := by linarith
      have hveq : (v : E n) = (u : E n) := (inner_eq_one_iff hv_norm hu_norm).mp hvu
      exact huv (Subtype.ext hveq.symm)
    · have hc_pos : 0 < c := norm_pos_iff.mpr h2_ne
      linarith
  have hgw_ne : (g w : E n) ≠ (v : E n) := by
    intro heq
    have hgweq : g w = g u := by
      rw [hu]
      exact Subtype.ext heq
    exact hwu (g.injective hgweq)
  have hlt : ⟪(g w : E n), (v : E n)⟫_ℝ < 1 :=
    inner_lt_one_of_ne (mem_sphere_zero_iff_norm.mp (g w).2) hv_norm hgw_ne
  have hmono := hg (u : E n) hu_ne (v : E n) hv_ne
  have h0mem : (0 : ℝ) ∈ {t : ℝ | (u : E n) + t • (v : E n) ≠ 0} := by
    simp [hu_ne]
  have h2mem : (2 : ℝ) ∈ {t : ℝ | (u : E n) + t • (v : E n) ≠ 0} := h2_ne
  have hle := hmono h0mem h2mem (by norm_num : (0 : ℝ) ≤ 2)
  have hrad0 : radialExtension g ((u : E n) + (0 : ℝ) • (v : E n)) = (v : E n) := by
    simp only [zero_smul, add_zero, radialExtension, dif_neg hu_ne]
    have hnormu : NormedSpace.normalize (u : E n) = (u : E n) := by
      simp [NormedSpace.normalize, hu_norm]
    have hsub : (⟨NormedSpace.normalize (u : E n), mem_sphere_zero_iff_norm.mpr (norm_normalize hu_ne)⟩ : Sphere n) = u :=
      Subtype.ext hnormu
    rw [hsub, hu]
  have hrad2 : radialExtension g ((u : E n) + (2 : ℝ) • (v : E n)) = (g w : E n) := by
    simp only [radialExtension, dif_neg h2_ne, w]
  dsimp only at hle
  rw [hrad0, hrad2, real_inner_self_eq_norm_sq, hv_norm, one_pow] at hle
  linarith

lemma main_proof : type_of% @OMA.S_mo_420697.main := by
  intro n g hg
  refine ⟨closedBall (0 : E n) 1, isCompact_closedBall 0 1, convex_closedBall 0 1, ?_, ?_⟩
  · exact interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)
  · intro v
    have hfront : frontier (closedBall (0 : E n) 1) = sphere (0 : E n) 1 :=
      frontier_closedBall (0 : E n) one_ne_zero
    have hv_norm : ‖(v : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    refine ⟨(v : E n), ?_, ?_⟩
    · ext p
      simp only [hfront, mem_inter_iff, mem_sphere_zero_iff_norm, positiveRay, mem_setOf_eq,
        mem_singleton_iff]
      constructor
      · rintro ⟨hpnorm, t, ht, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg ht.le, hv_norm, mul_one] at hpnorm
        rw [hpnorm, one_smul]
      · rintro rfl
        exact ⟨hv_norm, 1, zero_lt_one, (one_smul ℝ _).symm⟩
    · rw [g_eq_id g hg v]
      ext u
      simp only [mem_setOf_eq, mem_singleton_iff]
      have hu_norm : ‖(u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      constructor
      · intro hu
        have h1 := hu (u : E n) (by simp [mem_closedBall_zero_iff, hu_norm])
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu_norm, one_pow] at h1
        have hcs : ⟪(u : E n), (v : E n)⟫_ℝ ≤ 1 := by
          calc ⟪(u : E n), (v : E n)⟫_ℝ ≤ ‖(u : E n)‖ * ‖(v : E n)‖ := real_inner_le_norm _ _
            _ = 1 := by rw [hu_norm, hv_norm, mul_one]
        exact Subtype.ext ((inner_eq_one_iff hu_norm hv_norm).mp (by linarith))
      · rintro rfl z hz
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu_norm, one_pow]
        have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
        have hcs : ⟪(u : E n), z⟫_ℝ ≤ ‖(u : E n)‖ * ‖z‖ := real_inner_le_norm _ _
        rw [hu_norm, one_mul] at hcs
        linarith

end MO420697Proof

theorem OMA.solution : type_of% @OMA.S_mo_420697.main :=
  MO420697Proof.main_proof
