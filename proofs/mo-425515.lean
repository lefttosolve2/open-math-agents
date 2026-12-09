import OMAStatements.S_mo_425515
import Mathlib

-- Problem: mo-425515
-- Upstream: https://mathoverflow.net/questions/425515
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux425515

open OMA.S_mo_425515

noncomputable def cc (p : ℝ) : ℝ := (1 / 2 : ℝ) ^ p⁻¹

noncomputable def uu (p : ℝ) (D : ℕ) (i : Fin D) : SequenceSpace p :=
  lp.single _ (i : ℕ) (cc p) + lp.single _ (D + (i : ℕ)) (cc p)

theorem uu_apply (p : ℝ) (D : ℕ) (i : Fin D) (k : ℕ) :
    (uu p D i : ℕ → ℝ) k =
      (if k = (i : ℕ) then cc p else 0) + (if k = D + (i : ℕ) then cc p else 0) := by
  simp [uu, lp.single_apply, Pi.single_apply]

theorem comb_apply (p : ℝ) (D : ℕ) (B : Finset (Fin D)) (a : Fin D → ℝ) (k : ℕ) :
    ((∑ i ∈ B, a i • uu p D i : SequenceSpace p) : ℕ → ℝ) k =
      ∑ i ∈ B, a i * ((if k = (i : ℕ) then cc p else 0) + (if k = D + (i : ℕ) then cc p else 0)) := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, uu_apply]

theorem comb_lo (p : ℝ) (D : ℕ) (B : Finset (Fin D)) (a : Fin D → ℝ) (j : Fin D) (hj : j ∈ B) :
    ((∑ i ∈ B, a i • uu p D i : SequenceSpace p) : ℕ → ℝ) (j : ℕ) = a j * cc p := by
  rw [comb_apply, Finset.sum_eq_single j]
  · have h2 : (j : ℕ) ≠ D + (j : ℕ) := by have := j.isLt; omega
    rw [if_pos rfl, if_neg h2, add_zero]
  · intro i _ hij
    have h1 : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
    have h2 : (j : ℕ) ≠ D + (i : ℕ) := by have := j.isLt; omega
    rw [if_neg h1, if_neg h2, add_zero, mul_zero]
  · intro h; exact absurd hj h

theorem comb_hi (p : ℝ) (D : ℕ) (B : Finset (Fin D)) (a : Fin D → ℝ) (j : Fin D) (hj : j ∈ B) :
    ((∑ i ∈ B, a i • uu p D i : SequenceSpace p) : ℕ → ℝ) (D + (j : ℕ)) = a j * cc p := by
  rw [comb_apply, Finset.sum_eq_single j]
  · have h2 : D + (j : ℕ) ≠ (j : ℕ) := by have := j.isLt; omega
    rw [if_neg h2, if_pos rfl, zero_add]
  · intro i _ hij
    have h1 : D + (j : ℕ) ≠ (i : ℕ) := by have := i.isLt; omega
    have h2 : D + (j : ℕ) ≠ D + (i : ℕ) := fun h => hij (Fin.ext (by omega))
    rw [if_neg h1, if_neg h2, add_zero, mul_zero]
  · intro h; exact absurd hj h

theorem comb_zero (p : ℝ) (D : ℕ) (B : Finset (Fin D)) (a : Fin D → ℝ) (k : ℕ)
    (hk : ∀ i : Fin D, k ≠ (i : ℕ) ∧ k ≠ D + (i : ℕ)) :
    ((∑ i ∈ B, a i • uu p D i : SequenceSpace p) : ℕ → ℝ) k = 0 := by
  rw [comb_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg (hk i).1, if_neg (hk i).2, add_zero, mul_zero]

theorem term (p : ℝ) (hp : 1 < p) (x : ℝ) : ‖x * cc p‖ ^ p = |x| ^ p * (1 / 2) := by
  have hc : 0 ≤ cc p := Real.rpow_nonneg (by norm_num) _
  rw [Real.norm_eq_abs, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_nonneg hc,
    cc, Real.rpow_inv_rpow (by norm_num) (by linarith)]

theorem part1 (p : ℝ) (hp : 1 < p) (D : ℕ) (a : Fin D → ℝ) :
    ‖(∑ i : Fin D, a i • uu p D i : SequenceSpace p)‖ ^ p = ∑ i : Fin D, |a i| ^ p := by
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have h := lp.norm_rpow_eq_tsum (by rw [hpt]; linarith)
    (∑ i : Fin D, a i • uu p D i : SequenceSpace p)
  rw [hpt] at h
  rw [h]
  have hinj1 : Set.InjOn (fun i : Fin D => (i : ℕ)) (Finset.univ : Finset (Fin D)) :=
    fun i _ j _ hij => Fin.ext hij
  have hinj2 : Set.InjOn (fun i : Fin D => D + (i : ℕ)) (Finset.univ : Finset (Fin D)) :=
    fun i _ j _ hij => Fin.ext (by simpa using hij)
  rw [tsum_eq_sum (s := (Finset.univ : Finset (Fin D)).image (fun i : Fin D => (i : ℕ)) ∪
    (Finset.univ : Finset (Fin D)).image (fun i : Fin D => D + (i : ℕ)))]
  · rw [Finset.sum_union, Finset.sum_image hinj1, Finset.sum_image hinj2, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [comb_lo p D _ a j hj, comb_hi p D _ a j hj, term p hp]
      ring
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk1 hk2
      obtain ⟨i, rfl⟩ := hk1
      obtain ⟨j, hj⟩ := hk2
      have := i.isLt
      omega
  · intro k hk
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hk
    rw [comb_zero p D _ a k (fun i => ⟨fun h => hk.1 i h.symm, fun h => hk.2 i h.symm⟩),
      norm_zero, Real.zero_rpow (by linarith)]

theorem lower (p : ℝ) (hp : 1 < p) (D : ℕ) (B : Finset (Fin D)) (a : Fin D → ℝ)
    (hB : ∑ i ∈ B, |a i| ^ p = 1) (z : SequenceSpace p) (e : Fin D → ℕ)
    (he : Function.Injective e)
    (hval : ∀ j ∈ B, ((∑ i ∈ B, a i • uu p D i : SequenceSpace p) : ℕ → ℝ) (e j) = a j * cc p)
    (hz : ∀ j ∈ B, (z : ℕ → ℝ) (e j) = 0) :
    1 / 4 < ‖(∑ i ∈ B, a i • uu p D i : SequenceSpace p) - z‖ := by
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  have h := lp.sum_rpow_le_norm_rpow (by rw [hpt]; linarith)
    ((∑ i ∈ B, a i • uu p D i : SequenceSpace p) - z) (B.image e)
  rw [hpt, Finset.sum_image (fun i _ j _ hij => he hij)] at h
  have h2 : ∑ j ∈ B, ‖(((∑ i ∈ B, a i • uu p D i : SequenceSpace p) - z : SequenceSpace p) :
      ℕ → ℝ) (e j)‖ ^ p = 1 / 2 := by
    have h5 : (1 / 2 : ℝ) = (∑ i ∈ B, |a i| ^ p) * (1 / 2) := by rw [hB, one_mul]
    rw [h5, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [lp.coeFn_sub, Pi.sub_apply, hval j hj, hz j hj, sub_zero, term p hp]
  rw [h2] at h
  by_contra hc
  rw [not_lt] at hc
  have h3 := Real.rpow_le_rpow (lp.norm_nonneg' _) hc (by linarith : (0 : ℝ) ≤ p)
  have h4 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) hp.le
  rw [Real.rpow_one] at h4
  linarith

end OMA.Aux425515

open OMA.S_mo_425515 OMA.Aux425515 in
theorem OMA.solution : type_of% @OMA.S_mo_425515.main := by
  intro p hp D
  refine ⟨uu p D, part1 p hp D, ?_⟩
  rintro ⟨r, t, a, z₀, z₁, hr, hrt, htD, h0, h1, -, -, -, -, hord, hle⟩
  by_cases h : ∀ j, (z₀ : ℕ → ℝ) j ≠ 0 → j < D
  · have hz : ∀ j ∈ blockIndices D 0 r, (z₀ : ℕ → ℝ) (D + (j : ℕ)) = 0 := by
      intro j _
      by_contra hne
      have := h _ hne
      omega
    have hl := lower p hp D (blockIndices D 0 r) a h0 z₀ (fun j => D + (j : ℕ))
      (fun i j hij => Fin.ext (by simpa using hij))
      (fun j hj => comb_hi p D _ a j hj) hz
    have := lp.norm_nonneg' ((∑ i ∈ blockIndices D r t, a i • uu p D i) - z₁)
    linarith
  · simp only [not_forall, not_lt] at h
    obtain ⟨j, hj, hDj⟩ := h
    have hz : ∀ i ∈ blockIndices D r t, (z₁ : ℕ → ℝ) (i : ℕ) = 0 := by
      intro i _
      by_contra hne
      have := hord j i hj hne
      have := i.isLt
      omega
    have hl := lower p hp D (blockIndices D r t) a h1 z₁ (fun j => (j : ℕ))
      (fun i j hij => Fin.ext hij)
      (fun j hj => comb_lo p D _ a j hj) hz
    have := lp.norm_nonneg' ((∑ i ∈ blockIndices D 0 r, a i • uu p D i) - z₀)
    linarith
