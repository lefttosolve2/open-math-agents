import OMAStatements.S_mo_394533
import Mathlib

open MeasureTheory intervalIntegral Filter Asymptotics

namespace OMA_mo_394533_disproof

noncomputable def psi (R x : ℝ) : ℝ := (x - R) ^ 3 * (2 * R - x) ^ 3
noncomputable def psi1 (R x : ℝ) : ℝ :=
  3 * (x - R) ^ 2 * (2 * R - x) ^ 3 - 3 * (x - R) ^ 3 * (2 * R - x) ^ 2
noncomputable def psi2 (R x : ℝ) : ℝ :=
  6 * (x - R) * (2 * R - x) ^ 3 - 18 * (x - R) ^ 2 * (2 * R - x) ^ 2 +
    6 * (x - R) ^ 3 * (2 * R - x)
noncomputable def psi3 (R x : ℝ) : ℝ :=
  6 * (2 * R - x) ^ 3 - 54 * (x - R) * (2 * R - x) ^ 2 +
    54 * (x - R) ^ 2 * (2 * R - x) - 6 * (x - R) ^ 3

lemma hasDerivAt_psi (R x : ℝ) : HasDerivAt (psi R) (psi1 R x) x := by
  unfold psi psi1
  have h1 : HasDerivAt (fun t : ℝ => (t - R) ^ 3) (3 * (x - R) ^ 2) x :=
    (((hasDerivAt_id' x).sub_const R).pow 3).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (2 * R - t) ^ 3) (3 * (2 * R - x) ^ 2 * (-1)) x :=
    (((hasDerivAt_id' x).const_sub (2 * R)).pow 3).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

lemma hasDerivAt_psi1 (R x : ℝ) : HasDerivAt (psi1 R) (psi2 R x) x := by
  unfold psi1 psi2
  have h1a : HasDerivAt (fun t : ℝ => 3 * (t - R) ^ 2) (3 * (2 * (x - R))) x :=
    ((((hasDerivAt_id' x).sub_const R).pow 2).const_mul 3).congr_deriv (by ring)
  have h1b : HasDerivAt (fun t : ℝ => (2 * R - t) ^ 3) (3 * (2 * R - x) ^ 2 * (-1)) x :=
    (((hasDerivAt_id' x).const_sub (2 * R)).pow 3).congr_deriv (by ring)
  have h2a : HasDerivAt (fun t : ℝ => 3 * (t - R) ^ 3) (3 * (3 * (x - R) ^ 2)) x :=
    ((((hasDerivAt_id' x).sub_const R).pow 3).const_mul 3).congr_deriv (by ring)
  have h2b : HasDerivAt (fun t : ℝ => (2 * R - t) ^ 2) (2 * (2 * R - x) * (-1)) x :=
    (((hasDerivAt_id' x).const_sub (2 * R)).pow 2).congr_deriv (by ring)
  exact ((h1a.mul h1b).sub (h2a.mul h2b)).congr_deriv (by ring)

lemma hasDerivAt_psi2 (R x : ℝ) : HasDerivAt (psi2 R) (psi3 R x) x := by
  unfold psi2 psi3
  have h1a : HasDerivAt (fun t : ℝ => 6 * (t - R)) (6 * 1) x :=
    (((hasDerivAt_id' x).sub_const R).const_mul 6).congr_deriv (by ring)
  have h1b : HasDerivAt (fun t : ℝ => (2 * R - t) ^ 3) (3 * (2 * R - x) ^ 2 * (-1)) x :=
    (((hasDerivAt_id' x).const_sub (2 * R)).pow 3).congr_deriv (by ring)
  have h2a : HasDerivAt (fun t : ℝ => 18 * (t - R) ^ 2) (18 * (2 * (x - R))) x :=
    ((((hasDerivAt_id' x).sub_const R).pow 2).const_mul 18).congr_deriv (by ring)
  have h2b : HasDerivAt (fun t : ℝ => (2 * R - t) ^ 2) (2 * (2 * R - x) * (-1)) x :=
    (((hasDerivAt_id' x).const_sub (2 * R)).pow 2).congr_deriv (by ring)
  have h3a : HasDerivAt (fun t : ℝ => 6 * (t - R) ^ 3) (6 * (3 * (x - R) ^ 2)) x :=
    ((((hasDerivAt_id' x).sub_const R).pow 3).const_mul 6).congr_deriv (by ring)
  have h3b : HasDerivAt (fun t : ℝ => 2 * R - t) (-1) x :=
    ((hasDerivAt_id' x).const_sub (2 * R)).congr_deriv (by ring)
  exact (((h1a.mul h1b).sub (h2a.mul h2b)).add (h3a.mul h3b)).congr_deriv (by ring)

noncomputable def phi (R x : ℝ) : ℝ := psi R x * Real.exp (x ^ 2 / 2)
noncomputable def phi1 (R x : ℝ) : ℝ := (psi1 R x + x * psi R x) * Real.exp (x ^ 2 / 2)
noncomputable def phi2 (R x : ℝ) : ℝ :=
  (psi2 R x + 2 * x * psi1 R x + (x ^ 2 + 1) * psi R x) * Real.exp (x ^ 2 / 2)
noncomputable def phi3 (R x : ℝ) : ℝ :=
  (psi3 R x + 3 * x * psi2 R x + (3 * x ^ 2 + 3) * psi1 R x + (x ^ 3 + 3 * x) * psi R x) *
    Real.exp (x ^ 2 / 2)

lemma hasDerivAt_exp_half_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (x * Real.exp (x ^ 2 / 2)) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x :=
    (((hasDerivAt_id' x).pow 2).div_const 2).congr_deriv (by ring)
  exact hpow.exp.congr_deriv (by ring)

lemma hasDerivAt_phi (R x : ℝ) : HasDerivAt (phi R) (phi1 R x) x := by
  unfold phi phi1
  exact ((hasDerivAt_psi R x).mul (hasDerivAt_exp_half_sq x)).congr_deriv (by ring)

lemma hasDerivAt_phi1 (R x : ℝ) : HasDerivAt (phi1 R) (phi2 R x) x := by
  unfold phi1 phi2
  have hp : HasDerivAt (fun t : ℝ => psi1 R t + t * psi R t)
      (psi2 R x + (1 * psi R x + x * psi1 R x)) x :=
    (hasDerivAt_psi1 R x).add ((hasDerivAt_id' x).mul (hasDerivAt_psi R x))
  exact (hp.mul (hasDerivAt_exp_half_sq x)).congr_deriv (by ring)

lemma hasDerivAt_phi2 (R x : ℝ) : HasDerivAt (phi2 R) (phi3 R x) x := by
  unfold phi2 phi3
  have h1 : HasDerivAt (fun t : ℝ => psi2 R t + 2 * t * psi1 R t)
      (psi3 R x + (2 * 1 * psi1 R x + 2 * x * psi2 R x)) x :=
    (hasDerivAt_psi2 R x).add (((hasDerivAt_id' x).const_mul 2).mul (hasDerivAt_psi1 R x))
  have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 + 1) * psi R t)
      (2 * x * psi R x + (x ^ 2 + 1) * psi1 R x) x := by
    have hq : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * x) x :=
      (((hasDerivAt_id' x).pow 2).add_const 1).congr_deriv (by ring)
    exact (hq.mul (hasDerivAt_psi R x)).congr_deriv (by ring)
  exact ((h1.add h2).mul (hasDerivAt_exp_half_sq x)).congr_deriv (by simp only [Pi.add_apply]; ring)

lemma phi_endpoints (R : ℝ) :
    phi R R = 0 ∧ phi1 R R = 0 ∧ phi2 R R = 0 ∧
    phi R (2 * R) = 0 ∧ phi1 R (2 * R) = 0 ∧ phi2 R (2 * R) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [phi, phi1, phi2, psi, psi1, psi2]
    try ring

noncomputable def L (R x : ℝ) : ℝ :=
  psi3 R x + 3 * x * psi2 R x + (3 * x ^ 2 + 3) * psi1 R x + 3 * x * psi R x

noncomputable def rem (R x : ℝ) : ℝ :=
  psi3 R x + 3 * x * psi2 R x + 3 * psi1 R x

lemma psi_nonneg {R x : ℝ} (hx : x ∈ Set.Icc R (2 * R)) : 0 ≤ psi R x := by
  unfold psi
  exact mul_nonneg (pow_nonneg (by linarith [hx.1]) 3) (pow_nonneg (by linarith [hx.2]) 3)

lemma psi_le {R x : ℝ} (hx : x ∈ Set.Icc R (2 * R)) : psi R x ≤ R ^ 6 := by
  unfold psi
  have hR0 : 0 ≤ R := by linarith [hx.1, hx.2]
  have ha : 0 ≤ x - R := by linarith [hx.1]
  have ha_le : x - R ≤ R := by linarith [hx.2]
  have hb : 0 ≤ 2 * R - x := by linarith [hx.2]
  have hb_le : 2 * R - x ≤ R := by linarith [hx.1]
  calc (x - R) ^ 3 * (2 * R - x) ^ 3 ≤ R ^ 3 * R ^ 3 := by gcongr
  _ = R ^ 6 := by ring

lemma psi1_abs {R x : ℝ} (hx : x ∈ Set.Icc R (2 * R)) : |psi1 R x| ≤ 6 * R ^ 5 := by
  unfold psi1
  have hR0 : 0 ≤ R := by linarith [hx.1, hx.2]
  have ha : 0 ≤ x - R := by linarith [hx.1]
  have ha_le : x - R ≤ R := by linarith [hx.2]
  have hb : 0 ≤ 2 * R - x := by linarith [hx.2]
  have hb_le : 2 * R - x ≤ R := by linarith [hx.1]
  have h1 : |3 * (x - R) ^ 2 * (2 * R - x) ^ 3| ≤ 3 * R ^ 5 := by
    rw [abs_of_nonneg (by positivity)]
    calc 3 * (x - R) ^ 2 * (2 * R - x) ^ 3 ≤ 3 * R ^ 2 * R ^ 3 := by gcongr
    _ = 3 * R ^ 5 := by ring
  have h2 : |3 * (x - R) ^ 3 * (2 * R - x) ^ 2| ≤ 3 * R ^ 5 := by
    rw [abs_of_nonneg (by positivity)]
    calc 3 * (x - R) ^ 3 * (2 * R - x) ^ 2 ≤ 3 * R ^ 3 * R ^ 2 := by gcongr
    _ = 3 * R ^ 5 := by ring
  linarith [abs_sub (3 * (x - R) ^ 2 * (2 * R - x) ^ 3) (3 * (x - R) ^ 3 * (2 * R - x) ^ 2)]

lemma psi2_abs {R x : ℝ} (hx : x ∈ Set.Icc R (2 * R)) : |psi2 R x| ≤ 30 * R ^ 4 := by
  unfold psi2
  have hR0 : 0 ≤ R := by linarith [hx.1, hx.2]
  have ha : 0 ≤ x - R := by linarith [hx.1]
  have ha_le : x - R ≤ R := by linarith [hx.2]
  have hb : 0 ≤ 2 * R - x := by linarith [hx.2]
  have hb_le : 2 * R - x ≤ R := by linarith [hx.1]
  have h1 : |6 * (x - R) * (2 * R - x) ^ 3| ≤ 6 * R ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    calc 6 * (x - R) * (2 * R - x) ^ 3 ≤ 6 * R * R ^ 3 := by gcongr
    _ = 6 * R ^ 4 := by ring
  have h2 : |18 * (x - R) ^ 2 * (2 * R - x) ^ 2| ≤ 18 * R ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    calc 18 * (x - R) ^ 2 * (2 * R - x) ^ 2 ≤ 18 * R ^ 2 * R ^ 2 := by gcongr
    _ = 18 * R ^ 4 := by ring
  have h3 : |6 * (x - R) ^ 3 * (2 * R - x)| ≤ 6 * R ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    calc 6 * (x - R) ^ 3 * (2 * R - x) ≤ 6 * R ^ 3 * R := by gcongr
    _ = 6 * R ^ 4 := by ring
  have htri1 := abs_add_le
    (6 * (x - R) * (2 * R - x) ^ 3 - 18 * (x - R) ^ 2 * (2 * R - x) ^ 2)
    (6 * (x - R) ^ 3 * (2 * R - x))
  have htri2 := abs_sub (6 * (x - R) * (2 * R - x) ^ 3) (18 * (x - R) ^ 2 * (2 * R - x) ^ 2)
  linarith

lemma psi3_abs {R x : ℝ} (hx : x ∈ Set.Icc R (2 * R)) : |psi3 R x| ≤ 120 * R ^ 3 := by
  unfold psi3
  have hR0 : 0 ≤ R := by linarith [hx.1, hx.2]
  have ha : 0 ≤ x - R := by linarith [hx.1]
  have ha_le : x - R ≤ R := by linarith [hx.2]
  have hb : 0 ≤ 2 * R - x := by linarith [hx.2]
  have hb_le : 2 * R - x ≤ R := by linarith [hx.1]
  have h1 : |6 * (2 * R - x) ^ 3| ≤ 6 * R ^ 3 := by
    rw [abs_of_nonneg (by positivity)]; gcongr
  have h2 : |54 * (x - R) * (2 * R - x) ^ 2| ≤ 54 * R ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    calc 54 * (x - R) * (2 * R - x) ^ 2 ≤ 54 * R * R ^ 2 := by gcongr
    _ = 54 * R ^ 3 := by ring
  have h3 : |54 * (x - R) ^ 2 * (2 * R - x)| ≤ 54 * R ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    calc 54 * (x - R) ^ 2 * (2 * R - x) ≤ 54 * R ^ 2 * R := by gcongr
    _ = 54 * R ^ 3 := by ring
  have h4 : |6 * (x - R) ^ 3| ≤ 6 * R ^ 3 := by
    rw [abs_of_nonneg (by positivity)]; gcongr
  have ht1 := abs_sub (6 * (2 * R - x) ^ 3) (54 * (x - R) * (2 * R - x) ^ 2)
  have ht2 := abs_add_le (6 * (2 * R - x) ^ 3 - 54 * (x - R) * (2 * R - x) ^ 2)
    (54 * (x - R) ^ 2 * (2 * R - x))
  have ht3 := abs_sub (6 * (2 * R - x) ^ 3 - 54 * (x - R) * (2 * R - x) ^ 2 +
    54 * (x - R) ^ 2 * (2 * R - x)) (6 * (x - R) ^ 3)
  linarith

lemma rem_abs_le {R x : ℝ} (hR1 : 1 ≤ R) (hx : x ∈ Set.Icc R (2 * R)) :
    |rem R x| ≤ 318 * R ^ 5 := by
  unfold rem
  have h3 := psi3_abs hx
  have h2 := psi2_abs hx
  have h1 := psi1_abs hx
  have hxle : |3 * x| ≤ 6 * R := by
    rw [abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  have hprod2 : |3 * x * psi2 R x| ≤ 180 * R ^ 5 := by
    rw [abs_mul]
    calc |3 * x| * |psi2 R x| ≤ (6 * R) * (30 * R ^ 4) :=
          mul_le_mul hxle h2 (abs_nonneg _) (by linarith)
      _ = 180 * R ^ 5 := by ring
  have hprod1 : |3 * psi1 R x| ≤ 18 * R ^ 5 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hR35 : R ^ 3 ≤ R ^ 5 := pow_le_pow_right₀ hR1 (by norm_num)
  have ht1 := abs_add_le (psi3 R x + 3 * x * psi2 R x) (3 * psi1 R x)
  have ht2 := abs_add_le (psi3 R x) (3 * x * psi2 R x)
  linarith

lemma L_abs_le {R x : ℝ} (hR1 : 1 ≤ R) (hx : x ∈ Set.Icc R (2 * R)) :
    |L R x| ≤ 396 * R ^ 7 := by
  unfold L
  have h3 := psi3_abs hx
  have h2 := psi2_abs hx
  have h1 := psi1_abs hx
  have h0a : |psi R x| ≤ R ^ 6 := by
    rw [abs_of_nonneg (psi_nonneg hx)]
    exact psi_le hx
  have hxle : |3 * x| ≤ 6 * R := by
    rw [abs_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  have hx2le : |3 * x ^ 2 + 3| ≤ 12 * R ^ 2 + 3 := by
    rw [abs_of_nonneg (by positivity)]
    have hxsq : x ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2
    linarith
  have hp2 : |3 * x * psi2 R x| ≤ 180 * R ^ 5 := by
    rw [abs_mul]
    calc |3 * x| * |psi2 R x| ≤ (6 * R) * (30 * R ^ 4) :=
          mul_le_mul hxle h2 (abs_nonneg _) (by linarith)
      _ = 180 * R ^ 5 := by ring
  have hp1 : |(3 * x ^ 2 + 3) * psi1 R x| ≤ 72 * R ^ 7 + 18 * R ^ 5 := by
    rw [abs_mul]
    calc |3 * x ^ 2 + 3| * |psi1 R x| ≤ (12 * R ^ 2 + 3) * (6 * R ^ 5) :=
          mul_le_mul hx2le h1 (abs_nonneg _) (by positivity)
      _ = 72 * R ^ 7 + 18 * R ^ 5 := by ring
  have hp0 : |3 * x * psi R x| ≤ 6 * R ^ 7 := by
    rw [abs_mul]
    calc |3 * x| * |psi R x| ≤ (6 * R) * R ^ 6 :=
          mul_le_mul hxle h0a (abs_nonneg _) (by linarith)
      _ = 6 * R ^ 7 := by ring
  have hR37 : R ^ 3 ≤ R ^ 7 := pow_le_pow_right₀ hR1 (by norm_num)
  have hR57 : R ^ 5 ≤ R ^ 7 := pow_le_pow_right₀ hR1 (by norm_num)
  have ht1 := abs_add_le (psi3 R x + 3 * x * psi2 R x + (3 * x ^ 2 + 3) * psi1 R x) (3 * x * psi R x)
  have ht2 := abs_add_le (psi3 R x + 3 * x * psi2 R x) ((3 * x ^ 2 + 3) * psi1 R x)
  have ht3 := abs_add_le (psi3 R x) (3 * x * psi2 R x)
  linarith

lemma integral_u_L_eq_zero {f : ℝ → ℝ} (hC : ContDiffOn ℝ 3 f (Set.Ioi 0))
    (hODE : ∀ x : ℝ, 0 < x → iteratedDerivWithin 3 f (Set.Ioi 0) x = (-1) ^ 3 * x ^ (3 : ℝ) * f x)
    {R : ℝ} (hR : 0 < R) :
    ∫ x in R..(2 * R), (f x * Real.exp (x ^ 2 / 2)) * L R x = 0 := by
  have hdiff : ∀ m : ℕ, m < 3 → DifferentiableOn ℝ (iteratedDerivWithin m f (Set.Ioi 0)) (Set.Ioi 0) :=
    ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv isOpen_Ioi.uniqueDiffOn).mp hC).2
  have hcont0 : ContinuousOn f (Set.Ioi 0) :=
    (((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv isOpen_Ioi.uniqueDiffOn).mp hC).1 0
      (by norm_num)).congr (fun x _ => by simp)
  have hf_eq : ∀ m : ℕ, Set.EqOn (iteratedDerivWithin m f (Set.Ioi 0)) (iteratedDeriv m f) (Set.Ioi 0) :=
    fun m => iteratedDerivWithin_of_isOpen isOpen_Ioi
  have hDerivAt : ∀ m : ℕ, m < 3 → ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f x) x := by
    intro m hm x hx
    have hdon : DifferentiableOn ℝ (iteratedDeriv m f) (Set.Ioi 0) :=
      (hdiff m hm).congr (fun y hy => (hf_eq m hy).symm)
    have hdat : DifferentiableAt ℝ (iteratedDeriv m f) x :=
      hdon.differentiableAt (isOpen_Ioi.mem_nhds hx)
    rw [iteratedDeriv_succ]
    exact hdat.hasDerivAt
  let G : ℝ → ℝ := fun x =>
    iteratedDeriv 2 f x * phi R x - iteratedDeriv 1 f x * phi1 R x + f x * phi2 R x
  have hGd : ∀ x ∈ Set.uIcc R (2 * R),
      HasDerivAt G ((f x * Real.exp (x ^ 2 / 2)) * L R x) x := by
    intro x hx
    have hxpos : 0 < x := by
      rw [Set.uIcc_of_le (by linarith)] at hx
      linarith [hx.1]
    have hf0 : HasDerivAt f (iteratedDeriv 1 f x) x := by
      simpa using hDerivAt 0 (by norm_num) x hxpos
    have hf1 : HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f x) x :=
      hDerivAt 1 (by norm_num) x hxpos
    have hf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x :=
      hDerivAt 2 (by norm_num) x hxpos
    have hG1 : HasDerivAt G
        ((iteratedDeriv 3 f x * phi R x + iteratedDeriv 2 f x * phi1 R x) -
          (iteratedDeriv 2 f x * phi1 R x + iteratedDeriv 1 f x * phi2 R x) +
          (iteratedDeriv 1 f x * phi2 R x + f x * phi3 R x)) x :=
      ((hf2.mul (hasDerivAt_phi R x)).sub (hf1.mul (hasDerivAt_phi1 R x))).add
        (hf0.mul (hasDerivAt_phi2 R x))
    have h3 : iteratedDeriv 3 f x = -(x ^ 3 * f x) := by
      rw [← hf_eq 3 hxpos, hODE x hxpos]
      have hxpow : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by norm_cast
      rw [hxpow]
      ring
    convert hG1 using 1
    rw [h3]
    unfold L phi phi3
    ring
  have hContL : ContinuousOn (fun x => (f x * Real.exp (x ^ 2 / 2)) * L R x) (Set.uIcc R (2 * R)) := by
    have hsub : Set.uIcc R (2 * R) ⊆ Set.Ioi 0 := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      change 0 < x
      linarith [hx.1]
    refine ((hcont0.mono hsub).mul (Continuous.continuousOn (by fun_prop))).mul ?_
    exact Continuous.continuousOn (by unfold L psi psi1 psi2 psi3; fun_prop)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hContL.intervalIntegrable
  have hp := phi_endpoints R
  have hGR : G R = 0 := by simp [G, hp.1, hp.2.1, hp.2.2.1]
  have hG2R : G (2 * R) = 0 := by simp [G, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2]
  linarith

end OMA_mo_394533_disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394533.main) := by
  intro hmain
  obtain ⟨f, hf, -⟩ := hmain 3 (by norm_num) 3 (by norm_num)
  rcases hf with ⟨hC, hODE, hEq⟩
  let δ : ℝ := 1 / 10000000
  have hδpos : 0 < δ := by positivity
  have hbd : ∀ᶠ x in Filter.atTop,
      ‖f x - OMA.S_mo_394533.profile 3 3 x‖ ≤ δ * ‖OMA.S_mo_394533.profile 3 3 x‖ :=
    hEq.isLittleO.bound hδpos
  rw [Filter.eventually_atTop] at hbd
  obtain ⟨R0, hR0⟩ := hbd
  let R : ℝ := max R0 3000
  have hR_ge_R0 : R0 ≤ R := le_max_left R0 3000
  have hR_ge_3000 : (3000 : ℝ) ≤ R := le_max_right R0 3000
  have hR_pos : 0 < R := by linarith
  have hR_ge_1 : 1 ≤ R := by linarith
  have hint0 := OMA_mo_394533_disproof.integral_u_L_eq_zero hC hODE hR_pos
  have hu_bound : ∀ x ∈ Set.Icc R (2 * R),
      |f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)| ≤ δ * x ^ (-1 / 2 : ℝ) := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_ge : R0 ≤ x := le_trans hR_ge_R0 hx.1
    have hbx := hR0 x hx_ge
    have hprof : OMA.S_mo_394533.profile 3 3 x = x ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2)) := by
      unfold OMA.S_mo_394533.profile
      have h1 : -((3 : ℝ) / (2 * (3 : ℕ))) = -1 / 2 := by norm_num
      have h2 : (1 : ℝ) + (3 : ℝ) / (3 : ℕ) = 2 := by norm_num
      have hpow : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by norm_cast
      rw [h1, h2, hpow]
      ring_nf
    rw [hprof] at hbx
    have hexp_pos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
    have hrpow_pos : 0 < x ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hcancel : Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]
      simp
    have hprof_pos : 0 < x ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2)) :=
      mul_pos hrpow_pos (Real.exp_pos _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hprof_pos] at hbx
    calc
      |f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)|
          = |(f x - x ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2))) * Real.exp (x ^ 2 / 2)| := by
            congr 1
            calc
              f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)
                  = f x * Real.exp (x ^ 2 / 2) -
                    x ^ (-1 / 2 : ℝ) * (Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2)) := by
                      rw [hcancel, mul_one]
              _ = (f x - x ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2))) * Real.exp (x ^ 2 / 2) := by ring
      _ = |f x - x ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2))| * Real.exp (x ^ 2 / 2) := by
            rw [abs_mul, abs_of_pos hexp_pos]
      _ ≤ (δ * (x ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2)))) * Real.exp (x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hbx hexp_pos.le
      _ = δ * x ^ (-1 / 2 : ℝ) := by
            calc
              (δ * (x ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2)))) * Real.exp (x ^ 2 / 2)
                  = δ * x ^ (-1 / 2 : ℝ) * (Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2)) := by ring
              _ = δ * x ^ (-1 / 2 : ℝ) := by rw [hcancel, mul_one]
  let main_deriv : ℝ → ℝ := fun x => 3 * x ^ (3 / 2 : ℝ) * OMA_mo_394533_disproof.psi R x
  have hmain_deriv : ∀ x ∈ Set.uIcc R (2 * R),
      HasDerivAt main_deriv ((9 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * OMA_mo_394533_disproof.psi R x +
        3 * x ^ (3 / 2 : ℝ) * OMA_mo_394533_disproof.psi1 R x) x := by
    intro x hx
    have hx_pos : 0 < x := by
      rw [Set.uIcc_of_le (by linarith)] at hx
      linarith [hx.1]
    have hrpow0 : HasDerivAt (fun t : ℝ => t ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).congr_deriv
        (by rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num])
    exact ((hrpow0.const_mul 3).mul (OMA_mo_394533_disproof.hasDerivAt_psi R x)).congr_deriv (by ring)
  have hsub_Ioi : Set.uIcc R (2 * R) ⊆ Set.Ioi 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    change 0 < x
    linarith [hx.1]
  have hmain_cont : ContinuousOn
      (fun x => (9 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * OMA_mo_394533_disproof.psi R x +
        3 * x ^ (3 / 2 : ℝ) * OMA_mo_394533_disproof.psi1 R x) (Set.uIcc R (2 * R)) := by
    refine ContinuousOn.add ?_ ?_
    · refine ((ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (hsub_Ioi hx).ne')).const_mul _).mul ?_
      exact Continuous.continuousOn (by unfold OMA_mo_394533_disproof.psi; fun_prop)
    · refine ((ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (hsub_Ioi hx).ne')).const_mul _).mul ?_
      exact Continuous.continuousOn (by unfold OMA_mo_394533_disproof.psi1; fun_prop)
  have hderiv_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hmain_deriv hmain_cont.intervalIntegrable
  have hmdR : main_deriv R = 0 := by simp [main_deriv, OMA_mo_394533_disproof.psi]
  have hmd2R : main_deriv (2 * R) = 0 := by simp [main_deriv, OMA_mo_394533_disproof.psi]
  rw [hmdR, hmd2R, sub_zero] at hderiv_int
  have hcont_f : ContinuousOn f (Set.uIcc R (2 * R)) :=
    ((((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv isOpen_Ioi.uniqueDiffOn).mp hC).1 0
      (by norm_num)).congr (fun x _ => by simp)).mono hsub_Ioi
  have hcont_u : ContinuousOn (fun x => f x * Real.exp (x ^ 2 / 2)) (Set.uIcc R (2 * R)) :=
    hcont_f.mul (Continuous.continuousOn (by fun_prop))
  have hcont_rpow_neg : ContinuousOn (fun x : ℝ => x ^ (-1 / 2 : ℝ)) (Set.uIcc R (2 * R)) :=
    ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (hsub_Ioi hx).ne')
  have hcont_rpow_pos : ContinuousOn (fun x : ℝ => x ^ (1 / 2 : ℝ)) (Set.uIcc R (2 * R)) :=
    ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (hsub_Ioi hx).ne')
  have hcont_L : ContinuousOn (OMA_mo_394533_disproof.L R) (Set.uIcc R (2 * R)) :=
    Continuous.continuousOn (by
      unfold OMA_mo_394533_disproof.L OMA_mo_394533_disproof.psi OMA_mo_394533_disproof.psi1
        OMA_mo_394533_disproof.psi2 OMA_mo_394533_disproof.psi3
      fun_prop)
  have hint_err : IntervalIntegrable
      (fun x => (f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)) * OMA_mo_394533_disproof.L R x)
      volume R (2 * R) :=
    ((hcont_u.sub hcont_rpow_neg).mul hcont_L).intervalIntegrable
  have hint_main : IntervalIntegrable
      (fun x => x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.L R x) volume R (2 * R) :=
    (hcont_rpow_neg.mul hcont_L).intervalIntegrable
  have hcont_rem : ContinuousOn (fun x => x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.rem R x)
      (Set.uIcc R (2 * R)) := by
    refine hcont_rpow_neg.mul (Continuous.continuousOn ?_)
    unfold OMA_mo_394533_disproof.rem OMA_mo_394533_disproof.psi1 OMA_mo_394533_disproof.psi2
      OMA_mo_394533_disproof.psi3
    fun_prop
  have hcont_lead : ContinuousOn (fun x => x ^ (1 / 2 : ℝ) * OMA_mo_394533_disproof.psi R x)
      (Set.uIcc R (2 * R)) :=
    hcont_rpow_pos.mul (Continuous.continuousOn (by unfold OMA_mo_394533_disproof.psi; fun_prop))
  have hsplit_eq : ∫ x in R..(2 * R), x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.L R x =
      -(3 / 2 : ℝ) * (∫ x in R..(2 * R), x ^ (1 / 2 : ℝ) * OMA_mo_394533_disproof.psi R x) +
        ∫ x in R..(2 * R), x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.rem R x := by
    have hpt : Set.EqOn (fun x => x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.L R x)
        (fun x => ((9 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * OMA_mo_394533_disproof.psi R x +
            3 * x ^ (3 / 2 : ℝ) * OMA_mo_394533_disproof.psi1 R x) -
          (3 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) * OMA_mo_394533_disproof.psi R x) +
          x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.rem R x) (Set.uIcc R (2 * R)) := by
      intro x hx
      have hx_pos := hsub_Ioi hx
      have hx1 : x ^ (-1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx_pos]
        norm_num
      have hx2 : x ^ (-1 / 2 : ℝ) * x ^ 2 = x ^ (3 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_natCast x 2]
        rw [← Real.rpow_add hx_pos]
        norm_num
      dsimp only [OMA_mo_394533_disproof.L, OMA_mo_394533_disproof.rem]
      linear_combination (3 * OMA_mo_394533_disproof.psi R x) * hx1 +
        (3 * OMA_mo_394533_disproof.psi1 R x) * hx2
    rw [intervalIntegral.integral_congr hpt]
    rw [intervalIntegral.integral_add
      (hmain_cont.intervalIntegrable.sub (hcont_lead.const_mul _).intervalIntegrable)
      hcont_rem.intervalIntegrable]
    rw [intervalIntegral.integral_sub hmain_cont.intervalIntegrable
      (hcont_lead.const_mul _).intervalIntegrable]
    rw [hderiv_int, zero_sub, intervalIntegral.integral_const_mul]
    ring
  have htotal_split :
      ∫ x in R..(2 * R), (f x * Real.exp (x ^ 2 / 2)) * OMA_mo_394533_disproof.L R x =
      (∫ x in R..(2 * R), x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.L R x) +
      ∫ x in R..(2 * R), (f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)) *
        OMA_mo_394533_disproof.L R x := by
    rw [← intervalIntegral.integral_add hint_main hint_err]
    congr 1
    ext x
    ring
  have hlead_lower : R ^ 8 * R ^ (-1 / 2 : ℝ) / 8192 ≤
      ∫ x in R..(2 * R), x ^ (1 / 2 : ℝ) * OMA_mo_394533_disproof.psi R x := by
    let g : ℝ → ℝ := fun x => x ^ (1 / 2 : ℝ) * OMA_mo_394533_disproof.psi R x
    have hg_nonneg : ∀ x ∈ Set.Icc R (2 * R), 0 ≤ g x := fun x hx =>
      mul_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _) (OMA_mo_394533_disproof.psi_nonneg hx)
    have hI1 : IntervalIntegrable g volume R (5 * R / 4) :=
      hcont_lead.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith)
        (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith)) |>.intervalIntegrable
    have hI2 : IntervalIntegrable g volume (5 * R / 4) (7 * R / 4) :=
      hcont_lead.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith)
        (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith)) |>.intervalIntegrable
    have hI3 : IntervalIntegrable g volume (7 * R / 4) (2 * R) :=
      hcont_lead.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith)
        (by rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith)) |>.intervalIntegrable
    have hsum123 : ∫ x in R..(2 * R), g x =
        (∫ x in R..(5 * R / 4), g x) + (∫ x in (5 * R / 4)..(7 * R / 4), g x) +
          ∫ x in (7 * R / 4)..(2 * R), g x := by
      rw [intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
      exact (intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3).symm
    have hp1 : 0 ≤ ∫ x in R..(5 * R / 4), g x :=
      intervalIntegral.integral_nonneg (by linarith) (fun x hx => hg_nonneg x ⟨hx.1, by linarith [hx.2]⟩)
    have hp3 : 0 ≤ ∫ x in (7 * R / 4)..(2 * R), g x :=
      intervalIntegral.integral_nonneg (by linarith) (fun x hx => hg_nonneg x ⟨by linarith [hx.1], hx.2⟩)
    have hmid : R ^ 8 * R ^ (-1 / 2 : ℝ) / 8192 ≤ ∫ x in (5 * R / 4)..(7 * R / 4), g x := by
      have hconst_le : ∀ x ∈ Set.Icc (5 * R / 4) (7 * R / 4), R ^ (1 / 2 : ℝ) * (R / 4) ^ 6 ≤ g x := by
        intro x hx
        have hrx : R ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hR_pos.le (by linarith [hx.1]) (by norm_num)
        have hpx : (R / 4) ^ 6 ≤ OMA_mo_394533_disproof.psi R x := by
          unfold OMA_mo_394533_disproof.psi
          have h1 : R / 4 ≤ x - R := by linarith [hx.1]
          have h2 : R / 4 ≤ 2 * R - x := by linarith [hx.2]
          calc (R / 4) ^ 6 = (R / 4) ^ 3 * (R / 4) ^ 3 := by ring
          _ ≤ (x - R) ^ 3 * (2 * R - x) ^ 3 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h1 3)
              (pow_le_pow_left₀ (by positivity) h2 3) (by positivity) (pow_nonneg (by linarith [h1, hR_pos]) 3)
        exact mul_le_mul hrx hpx (by positivity) (Real.rpow_nonneg (by linarith [hx.1]) _)
      have hmid_int := intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const hI2 hconst_le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmid_int
      have hr1 : R ^ (1 / 2 : ℝ) = R * R ^ (-1 / 2 : ℝ) := by
        conv_lhs => rw [show (1 / 2 : ℝ) = 1 + (-1 / 2 : ℝ) by norm_num]
        rw [Real.rpow_add hR_pos, Real.rpow_one]
      have hval : (7 * R / 4 - 5 * R / 4) * (R ^ (1 / 2 : ℝ) * (R / 4) ^ 6) =
          R ^ 8 * R ^ (-1 / 2 : ℝ) / 8192 := by
        rw [hr1]
        ring
      linarith
    linarith
  have hrem_upper : |∫ x in R..(2 * R), x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.rem R x| ≤
      318 * R ^ 6 * R ^ (-1 / 2 : ℝ) := by
    have hpt : ∀ x ∈ Set.Icc R (2 * R),
        ‖x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.rem R x‖ ≤ 318 * R ^ 5 * R ^ (-1 / 2 : ℝ) := by
      intro x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hx_pos : 0 < x := by linarith [hx.1]
      have hrpow_le : |x ^ (-1 / 2 : ℝ)| ≤ R ^ (-1 / 2 : ℝ) := by
        rw [abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
        exact Real.rpow_le_rpow_of_nonpos hR_pos hx.1 (by norm_num)
      have hrem_le := OMA_mo_394533_disproof.rem_abs_le hR_ge_1 hx
      calc |x ^ (-1 / 2 : ℝ)| * |OMA_mo_394533_disproof.rem R x|
            ≤ R ^ (-1 / 2 : ℝ) * (318 * R ^ 5) :=
              mul_le_mul hrpow_le hrem_le (abs_nonneg _) (Real.rpow_nonneg hR_pos.le _)
        _ = 318 * R ^ 5 * R ^ (-1 / 2 : ℝ) := by ring
    have hnorm : ‖∫ x in R..(2 * R), x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.rem R x‖ ≤
        318 * R ^ 5 * R ^ (-1 / 2 : ℝ) * |2 * R - R| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun x hx => hpt x (by rw [Set.uIoc_of_le (by linarith)] at hx; exact ⟨hx.1.le, hx.2⟩))
    rw [Real.norm_eq_abs] at hnorm
    have h2R : |2 * R - R| = R := by rw [abs_of_nonneg (by linarith)]; ring
    rw [h2R] at hnorm
    calc |∫ x in R..(2 * R), x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.rem R x|
        ≤ 318 * R ^ 5 * R ^ (-1 / 2 : ℝ) * R := hnorm
      _ = 318 * R ^ 6 * R ^ (-1 / 2 : ℝ) := by ring
  have herr_upper : |∫ x in R..(2 * R), (f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)) *
      OMA_mo_394533_disproof.L R x| ≤ 396 * δ * R ^ 8 * R ^ (-1 / 2 : ℝ) := by
    have hpt : ∀ x ∈ Set.Icc R (2 * R),
        ‖(f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)) * OMA_mo_394533_disproof.L R x‖ ≤
          396 * δ * R ^ 7 * R ^ (-1 / 2 : ℝ) := by
      intro x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hu := hu_bound x hx
      have hrpow_le : x ^ (-1 / 2 : ℝ) ≤ R ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hR_pos hx.1 (by norm_num)
      have hL_le := OMA_mo_394533_disproof.L_abs_le hR_ge_1 hx
      calc |f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)| * |OMA_mo_394533_disproof.L R x|
          ≤ (δ * R ^ (-1 / 2 : ℝ)) * (396 * R ^ 7) :=
            mul_le_mul (le_trans hu (mul_le_mul_of_nonneg_left hrpow_le hδpos.le))
              hL_le (abs_nonneg _) (by positivity)
        _ = 396 * δ * R ^ 7 * R ^ (-1 / 2 : ℝ) := by ring
    have hnorm : ‖∫ x in R..(2 * R), (f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)) *
        OMA_mo_394533_disproof.L R x‖ ≤ 396 * δ * R ^ 7 * R ^ (-1 / 2 : ℝ) * |2 * R - R| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun x hx => hpt x (by rw [Set.uIoc_of_le (by linarith)] at hx; exact ⟨hx.1.le, hx.2⟩))
    rw [Real.norm_eq_abs] at hnorm
    have h2R : |2 * R - R| = R := by rw [abs_of_nonneg (by linarith)]; ring
    rw [h2R] at hnorm
    calc |∫ x in R..(2 * R), (f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)) *
          OMA_mo_394533_disproof.L R x|
        ≤ 396 * δ * R ^ 7 * R ^ (-1 / 2 : ℝ) * R := hnorm
      _ = 396 * δ * R ^ 8 * R ^ (-1 / 2 : ℝ) := by ring
  have hrem_abs := (abs_le.mp hrem_upper).2
  have herr_abs := (abs_le.mp herr_upper).2
  have h0_eq : 0 = -(3 / 2 : ℝ) * (∫ x in R..(2 * R), x ^ (1 / 2 : ℝ) * OMA_mo_394533_disproof.psi R x) +
      (∫ x in R..(2 * R), x ^ (-1 / 2 : ℝ) * OMA_mo_394533_disproof.rem R x) +
      ∫ x in R..(2 * R), (f x * Real.exp (x ^ 2 / 2) - x ^ (-1 / 2 : ℝ)) *
        OMA_mo_394533_disproof.L R x := by
    rw [← hsplit_eq, ← htotal_split, hint0]
  have hrneg_pos : 0 < R ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hR_pos _
  have hR2 : 9000000 * R ^ 6 ≤ R ^ 8 := by
    calc 9000000 * R ^ 6 = (3000 * 3000) * R ^ 6 := by ring
      _ ≤ (R * R) * R ^ 6 := by gcongr
      _ = R ^ 8 := by ring
  have h318 : 318 * R ^ 6 * R ^ (-1 / 2 : ℝ) ≤ (318 / 9000000 : ℝ) * R ^ 8 * R ^ (-1 / 2 : ℝ) := by
    have : 318 * R ^ 6 ≤ (318 / 9000000 : ℝ) * R ^ 8 := by linarith
    exact mul_le_mul_of_nonneg_right this hrneg_pos.le
  have hnum : (318 / 9000000 : ℝ) + 396 * δ < (3 / 2 : ℝ) / 8192 := by norm_num [δ]
  have hR8_pos : 0 < R ^ 8 * R ^ (-1 / 2 : ℝ) := mul_pos (pow_pos hR_pos 8) hrneg_pos
  have hcmp : 318 * R ^ 6 * R ^ (-1 / 2 : ℝ) + 396 * δ * R ^ 8 * R ^ (-1 / 2 : ℝ) <
      (3 / 2 : ℝ) * (R ^ 8 * R ^ (-1 / 2 : ℝ) / 8192) := by
    have hlt := mul_lt_mul_of_pos_right hnum hR8_pos
    linarith
  linarith
