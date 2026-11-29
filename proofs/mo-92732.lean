import OMAStatements.S_mo_92732
import Mathlib

open Matrix Finset OMA.S_mo_92732

private theorem abs_eigen_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {r : ℝ}
    (hr : 0 < r) (hv : A *ᵥ (1 : Fin n → ℝ) = r • 1)
    (hp : ∀ i j, 0 ≤ (A ^ 2) i j) (i₀ : Fin n) :
    ∀ μ ∈ spectrum ℝ A, |μ| ≤ r := by
  have hh : (A ^ 2) *ᵥ (1 : Fin n → ℝ) = r ^ 2 • 1 := by
    rw [pow_two, ← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, pow_two]
  have hrw (i : Fin n) : ∑ j, (A ^ 2) i j = r ^ 2 := by
    simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hh i
  intro μ hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv', hnz⟩ := hμ.exists_hasEigenvector
  have he : A *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv'
  have h2 : (A ^ 2) *ᵥ v = μ ^ 2 • v := by
    rw [pow_two, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, pow_two]
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun i => |v i|) ⟨i₀, mem_univ _⟩
  have hpos : 0 < |v k| := by
    by_contra! h
    apply hnz
    funext i
    exact abs_eq_zero.mp (le_antisymm ((hk i (mem_univ i)).trans h) (abs_nonneg _))
  have hc : (∑ j, (A ^ 2) k j * v j) = μ ^ 2 * v k := congrFun h2 k
  have hb : |μ| ^ 2 * |v k| ≤ r ^ 2 * |v k| := calc
    _ = |∑ j, (A ^ 2) k j * v j| := by rw [hc, abs_mul, abs_pow]
    _ ≤ ∑ j, |(A ^ 2) k j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (A ^ 2) k j * |v k| := by
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hp k j)]
      exact mul_le_mul_of_nonneg_left (hk j (mem_univ j)) (hp k j)
    _ = _ := by rw [← Finset.sum_mul, hrw]
  have hd := le_of_mul_le_mul_right hb hpos
  nlinarith [abs_nonneg μ, sq_nonneg (|μ| - r)]

theorem OMA.solution : type_of% @OMA.S_mo_92732.main := by
  classical
  intro n a b c A α M β r hab hca hcb _ hα hβ hr hsmall hneg hpos hsum
  have hsafeL (i : Fin n) : ¬ exceptional a b i c := by
    rintro (⟨_,h⟩ | ⟨_,h⟩)
    · exact hcb h
    · exact hca h
  have hsafeR (j : Fin n) : ¬ exceptional a b c j := by
    rintro (⟨h,_⟩ | ⟨h,_⟩)
    · exact hca h
    · exact hcb h
  have hM : 0 ≤ M := hα.le.trans ((hpos c c (hsafeL c)).1.trans (hpos c c (hsafeL c)).2)
  have hprod (i j k : Fin n) : - (β*M) ≤ A i k * A k j := by
    by_cases h₁ : exceptional a b i k <;> by_cases h₂ : exceptional a b k j
    · rw [hneg i k h₁, hneg k j h₂]
      nlinarith [mul_nonneg hβ.le hM, sq_nonneg β]
    · rw [hneg i k h₁, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hpos k j h₂).2 hβ.le)
    · rw [hneg k j h₂, mul_neg, mul_comm (A i k)]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hpos i k h₁).2 hβ.le)
    · exact (neg_nonpos.mpr (mul_nonneg hβ.le hM)).trans
        (mul_nonneg (hα.le.trans (hpos i k h₁).1) (hα.le.trans (hpos k j h₂).1))
  have hsq (i j : Fin n) : 0 ≤ (A ^ 2) i j := by
    rw [pow_two, mul_apply]
    let φ (k : Fin n) : ℝ :=
      (if k = c then α^2 else 0) - (if k = a then β*M else 0) - (if k = b then β*M else 0)
    have hφ (k : Fin n) : φ k ≤ A i k * A k j := by
      by_cases hkc : k = c
      · subst k
        simp [φ, hca, hcb]
        rw [pow_two]
        exact mul_le_mul (hpos i c (hsafeL i)).1 (hpos c j (hsafeR j)).1 hα.le
          (hα.le.trans (hpos i c (hsafeL i)).1)
      by_cases hka : k = a
      · subst k
        simpa [φ, hkc, hab] using hprod i j a
      by_cases hkb : k = b
      · subst k
        simpa [φ, hkc, hka] using hprod i j b
      have h₁ : ¬ exceptional a b i k := by
        rintro (⟨_,h⟩ | ⟨_,h⟩)
        · exact hkb h
        · exact hka h
      have h₂ : ¬ exceptional a b k j := by
        rintro (⟨h,_⟩ | ⟨h,_⟩)
        · exact hka h
        · exact hkb h
      simpa [φ, hkc, hka, hkb] using
        mul_nonneg (hα.le.trans (hpos i k h₁).1) (hα.le.trans (hpos k j h₂).1)
    have he : ∑ k : Fin n, φ k = α ^ 2 - 2*β*M := by
      simp [φ, sum_sub_distrib]
      ring
    exact (sub_nonneg.mpr hsmall.le).trans (he ▸ sum_le_sum (fun k _ => hφ k))
  have hv : A *ᵥ (1 : Fin n → ℝ) = r • 1 := by
    funext i
    simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hsum i
  exact ⟨1, fun _ => zero_lt_one, hv, abs_eigen_bound A hr hv hsq c⟩
