import OMAStatements.S_mo_369409

open OMA.S_mo_369409

namespace MO369409

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem forward (p q x y : A) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hxy : x * y = q) (hyx : y * x = p) : ∃ v : A, star v * v = p ∧ v * star v = q := by
  have pp : p * p = p := hp.isIdempotentElem.eq
  have qq : q * q = q := hq.isIdempotentElem.eq
  have ps : star p = p := hp.isSelfAdjoint.star_eq
  have qs : star q = q := hq.isSelfAdjoint.star_eq
  -- compress x and y to the corners
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : A, x₁ = q * x * p := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : A, y₁ = p * y * q := ⟨_, rfl⟩
  have hx1p : x₁ * p = x₁ := by rw [hx₁, mul_assoc, pp]
  have hqx1 : q * x₁ = x₁ := by rw [hx₁]; simp only [← mul_assoc, qq]
  have hpy1 : p * y₁ = y₁ := by rw [hy₁]; simp only [← mul_assoc, pp]
  have hy1q : y₁ * q = y₁ := by rw [hy₁, mul_assoc, qq]
  have hyx1 : y₁ * x₁ = p := by
    have e1 : y₁ * x₁ = p * y * (x * y) * x * p := by
      rw [hy₁, hx₁, hxy]; simp only [mul_assoc]; rw [← mul_assoc q q, qq]
    rw [e1]
    have e2 : p * y * (x * y) * x * p = p * (y * x) * (y * x) * p := by simp only [mul_assoc]
    rw [e2, hyx, pp, pp, pp]
  have hxy1 : x₁ * y₁ = q := by
    have e1 : x₁ * y₁ = q * x * (y * x) * y * q := by
      rw [hy₁, hx₁, hyx]; simp only [mul_assoc]; rw [← mul_assoc p p, pp]
    rw [e1]
    have e2 : q * x * (y * x) * y * q = q * (x * y) * (x * y) * q := by simp only [mul_assoc]
    rw [e2, hxy, qq, qq, qq]
  -- the positive invertible element c = x₁* x₁ + (1 - p) and its inverse
  have hsy : q * star y₁ = star y₁ := by rw [← qs, ← star_mul, hy1q]
  have hsx : star x₁ * q = star x₁ := by rw [← qs, ← star_mul, hqx1]
  have h1 : star x₁ * x₁ * (y₁ * star y₁) = p := by
    have : star x₁ * x₁ * (y₁ * star y₁) = star x₁ * (x₁ * y₁) * star y₁ := by
      simp only [mul_assoc]
    rw [this, hxy1, mul_assoc, hsy, ← star_mul, hyx1, ps]
  have h2 : star x₁ * x₁ * p = star x₁ * x₁ := by rw [mul_assoc, hx1p]
  have h3 : p * (y₁ * star y₁) = y₁ * star y₁ := by rw [← mul_assoc, hpy1]
  have hcc : (star x₁ * x₁ + (1 - p)) * (y₁ * star y₁ + (1 - p)) = 1 := by
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, h1, h2, h3, pp]
    abel
  have hc_sa : star (star x₁ * x₁ + (1 - p)) = star x₁ * x₁ + (1 - p) := by
    simp [star_add, star_sub, star_mul, ps]
  have hc'_sa : star (y₁ * star y₁ + (1 - p)) = y₁ * star y₁ + (1 - p) := by
    simp [star_add, star_sub, star_mul, ps]
  have hcc2 : (y₁ * star y₁ + (1 - p)) * (star x₁ * x₁ + (1 - p)) = 1 := by
    have := congrArg star hcc
    rw [star_mul, hc_sa, hc'_sa, star_one] at this
    exact this
  set c : A := star x₁ * x₁ + (1 - p) with hc
  set c' : A := y₁ * star y₁ + (1 - p) with hc'
  have hcu : IsUnit c := ⟨⟨c, c', hcc, hcc2⟩, rfl⟩
  have h1p : (0 : A) ≤ 1 - p := by
    have : (1 : A) - p = star (1 - p) * (1 - p) := by
      rw [star_sub, star_one, ps, mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, pp]
      abel
    rw [this]
    exact star_mul_self_nonneg _
  have hc0 : (0 : A) ≤ c := add_nonneg (star_mul_self_nonneg x₁) h1p
  have hcpos : IsStrictlyPositive c := hcu.isStrictlyPositive hc0
  -- b = c ^ (-1/2)
  obtain ⟨b, hb⟩ : ∃ b : A, b = c ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hbsa : star b = b := by
    rw [hb]; exact (CFC.rpow_nonneg).isSelfAdjoint.star_eq
  have hbb : b * b = c' := by
    have e : b * b = c ^ (-(1 : ℝ)) := by
      rw [hb, ← CFC.rpow_add hcu]; norm_num
    rw [e]
    have e2 : c ^ (-(1 : ℝ)) * c = 1 := by
      have := CFC.rpow_neg_mul_rpow (a := c) (1 : ℝ) hcpos
      rwa [CFC.rpow_one c hc0] at this
    calc c ^ (-(1 : ℝ)) = c ^ (-(1 : ℝ)) * (c * c') := by rw [hcc, mul_one]
      _ = (c ^ (-(1 : ℝ)) * c) * c' := by rw [mul_assoc]
      _ = c' := by rw [e2, one_mul]
  have hbcb : b * c * b = 1 := by
    have e1 : b * c = c ^ (1 / 2 : ℝ) := by
      have e0 : c ^ (-(1 / 2 : ℝ)) * c ^ (1 : ℝ) = c ^ (1 / 2 : ℝ) := by
        rw [← CFC.rpow_add hcu]; norm_num
      rw [CFC.rpow_one c hc0] at e0
      rw [hb, e0]
    rw [e1, hb, ← CFC.rpow_add hcu]
    norm_num
    exact CFC.rpow_zero c hc0
  have hcp : c * p = star x₁ * x₁ := by
    rw [hc, add_mul, h2, sub_mul, one_mul, pp, sub_self, add_zero]
  have hpc : p * c = star x₁ * x₁ := by
    have e : p * star x₁ = star x₁ := by rw [← ps, ← star_mul, hx1p]
    rw [hc, mul_add, ← mul_assoc, e, mul_sub, mul_one, pp, sub_self, add_zero]
  have hcomm_c : Commute c p := by
    show c * p = p * c
    rw [hcp, hpc]
  have hcomm_b : Commute b p := by
    rw [hb, CFC.rpow_def]
    exact hcomm_c.cfc_nnreal _
  refine ⟨x₁ * b, ?_, ?_⟩
  · -- star v * v = b * x₁* x₁ * b = b * c * p * b = b * c * b * p = p
    rw [star_mul, hbsa]
    calc b * star x₁ * (x₁ * b) = b * (star x₁ * x₁) * b := by simp only [mul_assoc]
      _ = b * (c * p) * b := by rw [hcp]
      _ = b * c * (p * b) := by simp only [mul_assoc]
      _ = b * c * (b * p) := by rw [hcomm_b.eq]
      _ = (b * c * b) * p := by simp only [mul_assoc]
      _ = p := by rw [hbcb, one_mul]
  · -- v * star v = x₁ * c' * x₁* = q
    rw [star_mul, hbsa]
    have hx1q : x₁ * (1 - p) = 0 := by rw [mul_sub, mul_one, hx1p, sub_self]
    calc x₁ * b * (b * star x₁) = x₁ * (b * b) * star x₁ := by simp only [mul_assoc]
      _ = x₁ * c' * star x₁ := by rw [hbb]
      _ = x₁ * (y₁ * star y₁) * star x₁ + x₁ * (1 - p) * star x₁ := by
          rw [hc', mul_add, add_mul]
      _ = (x₁ * y₁) * star (x₁ * y₁) := by
          rw [hx1q, zero_mul, add_zero, star_mul]; simp only [mul_assoc]
      _ = q := by rw [hxy1, qs, qq]

end MO369409

theorem OMA.solution : type_of% @OMA.S_mo_369409.main := by
  intro A _ p q hp hq
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  constructor
  · rintro ⟨x, y, hxy, hyx⟩
    exact MO369409.forward p q x y hp hq hxy hyx
  · rintro ⟨v, hv1, hv2⟩
    exact ⟨v, star v, hv2, hv1⟩
