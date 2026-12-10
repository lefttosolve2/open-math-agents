import OMAStatements.S_mo_258891

open OMA.S_mo_258891
open Matrix Finset
open scoped BigOperators

namespace OMA.P_mo_258891

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma charneg (h : Fintype.card F % 4 = 1) : quadraticChar F (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).2
    (FiniteField.isSquare_neg_one_iff.2 (by omega))

lemma corr (h : Fintype.card F % 4 = 1) (a b : F) :
    ∑ k : F, quadraticChar F (k - a) * quadraticChar F (k - b) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  classical
  by_cases hab : a = b
  · subst b
    simp only [if_pos rfl]
    calc
      _ = ∑ k : F, if k = a then (0 : ℤ) else 1 := by
        apply sum_congr rfl
        intro k _
        by_cases hk : k = a
        · simp [hk, quadraticChar_zero]
        · simpa [hk, pow_two] using quadraticChar_sq_one (sub_ne_zero.mpr hk)
      _ = _ := by
        have hfilter : (univ.filter fun k : F => k ≠ a) = univ.erase a := by
          ext k; simp
        simp [sum_ite, hfilter, card_erase_of_mem, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]
  · simp only [hab, if_false]
    have hd : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hc : ringChar F ≠ 2 := by
      intro he
      have := FiniteField.even_card_of_char_two he
      omega
    have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one hc)
    rw [(quadraticChar_isQuadratic F).inv, charneg h] at hj
    let e := (Equiv.mulLeft₀ (b - a) hd).trans (Equiv.addRight a)
    rw [← e.sum_comp]
    change (∑ x : F, quadraticChar F ((b-a)*x+a-a) *
      quadraticChar F ((b-a)*x+a-b)) = -1
    rw [← hj, jacobiSum]
    apply sum_congr rfl
    intro x _
    rw [show (b-a)*x+a-a = (b-a)*x by ring,
      show (b-a)*x+a-b = (b-a)*((-1)*(1-x)) by ring]
    simp only [map_mul, charneg h, one_mul]
    have hh := quadraticChar_sq_one hd
    simp only [pow_two] at hh
    linear_combination (quadraticChar F x * quadraticChar F (1-x)) * hh

lemma bounded (h : Fintype.card F % 4 = 1) (S : Finset F) :
    SecondEigBounded S (Real.sqrt (Fintype.card F : ℝ)) := by
  classical
  let q : ℝ := Fintype.card F
  let A := paleyInducedAdj S
  let K : Matrix F S ℝ := Matrix.of fun k a => (quadraticChar F (k - (a : F)) : ℝ)
  let J : Matrix S S ℝ := Matrix.of fun _ _ => 1
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [A, paleyInducedAdj, of_apply, star_trivial]
    have hs : IsSquare ((i : F) - (j : F)) ↔ IsSquare ((j : F) - (i : F)) := by
      have hn := FiniteField.isSquare_neg_one_iff (F := F) |>.2 (by omega : Fintype.card F % 4 ≠ 3)
      constructor <;> intro hi
      · simpa only [neg_one_mul, neg_sub] using hn.mul hi
      · simpa only [neg_one_mul, neg_sub] using hn.mul hi
    simp [hs, ne_comm]
  have hK : Kᵀ * K = q • (1 : Matrix S S ℝ) - J := by
    ext a b
    simp only [Matrix.mul_apply, transpose_apply, K, of_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, one_apply, J, q]
    have hc := corr h (a : F) (b : F)
    by_cases hab : a = b
    · subst b
      simp at hc ⊢
      exact_mod_cast hc
    · have hn : (a : F) ≠ (b : F) := fun he => hab (Subtype.ext he)
      simp [hn] at hc
      simp [hab]
      exact_mod_cast hc
  have hentry (a b : S) : K a b = 2 * A a b + (if a = b then 1 else 0) - 1 := by
    by_cases hab : a = b
    · subst b
      simp [K, A, paleyInducedAdj]
    · have hn : (a : F) ≠ (b : F) := fun he => hab (Subtype.ext he)
      by_cases hs : IsSquare ((a : F) - (b : F))
      · norm_num [K, A, paleyInducedAdj, quadraticCharFun, hab, hn, hs, sub_ne_zero.mpr hn]
      · norm_num [K, A, paleyInducedAdj, quadraticCharFun, hab, hn, hs, sub_ne_zero.mpr hn]
  have hkvec (v : S → ℝ) (hv : ∑ i, v i = 0) (a : S) :
      (K *ᵥ v) a = 2 * (A *ᵥ v) a + v a := by
    simp only [mulVec, dotProduct, hentry, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
      one_mul, hv, sub_zero, ite_mul, zero_mul]
    simp [mul_assoc, ← mul_sum]
  have hn (v : S → ℝ) (hv : ∑ i, v i = 0) :
      (fun a : S => (K *ᵥ v) a) ⬝ᵥ (fun a : S => (K *ᵥ v) a) ≤ q * (v ⬝ᵥ v) := by
    have hnorm : (K *ᵥ v) ⬝ᵥ (K *ᵥ v) = q * (v ⬝ᵥ v) := by
      rw [← dotProduct_transpose_mulVec K v (K *ᵥ v), mulVec_mulVec, hK, sub_mulVec, smul_mulVec,
        one_mulVec]
      have hj : J *ᵥ v = 0 := by
        ext i
        simpa only [J, mulVec, dotProduct, of_apply, one_mul, Pi.zero_apply] using hv
      simp [hj, dotProduct_smul, smul_eq_mul]
    rw [← hnorm]
    unfold dotProduct
    rw [← Finset.sum_subtype S (p := fun i => i ∈ S) (by simp)
      (fun i => (K *ᵥ v) i * (K *ᵥ v) i)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_self_nonneg _)
  refine ⟨hA, card_le_one.2 ?_⟩
  intro i hi j hj
  simp only [mem_filter, mem_univ, true_and] at hi hj
  by_contra hij
  let u : S → ℝ := hA.eigenvectorBasis i
  let w : S → ℝ := hA.eigenvectorBasis j
  have huu : u ⬝ᵥ u = 1 := by
    simpa only [u, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, if_pos rfl, if_true] using
      (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i i)
  have hww : w ⬝ᵥ w = 1 := by
    simpa only [w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, if_pos rfl, if_true] using
      (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal j j)
  have huw : u ⬝ᵥ w = 0 := by
    simpa only [u, w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, if_neg (Ne.symm hij)] using
      (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal j i)
  have normcomb (c d : ℝ) : (c • u + d • w) ⬝ᵥ (c • u + d • w) = c^2+d^2 := by
    have hwu : w ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
    simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, huu, hww, huw, hwu, smul_eq_mul, pow_two]
  obtain ⟨c,d,hcd,hzero⟩ : ∃ c d : ℝ, 0 < c^2+d^2 ∧ c*(∑ a, u a)+d*(∑ a,w a)=0 := by
    by_cases hz : ∑ a, u a = 0
    · exact ⟨1,0,by norm_num,by simp only [one_mul, zero_mul, add_zero, hz]⟩
    · refine ⟨-(∑ a,w a),∑ a,u a,?_,by ring⟩
      positivity
  let v := c • u + d • w
  have hz : ∑ a, v a = 0 := by simpa [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum] using hzero
  have hv : (fun a : S => (K *ᵥ v) a) =
      ((2*hA.eigenvalues i+1)*c) • u + ((2*hA.eigenvalues j+1)*d) • w := by
    funext a
    rw [hkvec v hz]
    simp only [v, mulVec_add, mulVec_smul, u, w, hA.mulVec_eigenvectorBasis,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hb := hn v hz
  rw [hv, normcomb, show v ⬝ᵥ v = c^2+d^2 from normcomb c d] at hb
  have hq : 1 ≤ q := by
    change 1 ≤ (Fintype.card F : ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card F by exact Nat.succ_le_of_lt Fintype.card_pos)
  have hs := Real.sq_sqrt (show 0 ≤ q by positivity)
  have hs1 : 1 ≤ Real.sqrt q := by nlinarith [Real.sqrt_nonneg q]
  have big (t : ℝ) (ht : Real.sqrt q < |t|) : q < (2*t+1)^2 := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at ht
      nlinarith [sq_nonneg (2*t+1-Real.sqrt q), mul_pos (show 0 < 2*t+1-Real.sqrt q by linarith) (show 0 < 2*t+1+Real.sqrt q by linarith)]
    · rw [abs_of_nonpos ht0] at ht
      nlinarith [mul_pos (show 0 < -(2*t+1)-Real.sqrt q by linarith) (show 0 < -(2*t+1)+Real.sqrt q by linarith)]
  have bi := big _ hi
  have bj := big _ hj
  have hmin := lt_min bi bj
  have hm := mul_lt_mul_of_pos_right hmin hcd
  have hbc : min ((2*hA.eigenvalues i+1)^2) ((2*hA.eigenvalues j+1)^2) * c^2 ≤ ((2*hA.eigenvalues i+1)*c)^2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hbd : min ((2*hA.eigenvalues i+1)^2) ((2*hA.eigenvalues j+1)^2) * d^2 ≤ ((2*hA.eigenvalues j+1)*d)^2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  linarith [mul_add (min ((2*hA.eigenvalues i+1)^2) ((2*hA.eigenvalues j+1)^2)) (c^2) (d^2)]

end OMA.P_mo_258891

open OMA.P_mo_258891

theorem OMA.solution : type_of% @OMA.S_mo_258891.main := by
  classical
  intro p hp hp1
  refine ⟨1 / Real.sqrt p, by positivity, fun ε he => ⟨0, ?_⟩⟩
  intro F _ _ _ h _
  have heq : 1 / Real.sqrt p * Real.sqrt (p * (Fintype.card F : ℝ)) = Real.sqrt (Fintype.card F : ℝ) := by
    rw [Real.sqrt_mul hp.le]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hp)]
  rw [heq, probSecondEigBounded]
  have hf : (Finset.univ : Finset (Finset F)).filter (fun S => SecondEigBounded S (Real.sqrt (Fintype.card F : ℝ))) = univ := by
    ext S; simp [bounded h S]
  rw [hf]
  have hsum := Fintype.prod_add (fun _ : F => p) (fun _ : F => 1-p)
  simp [Finset.prod_const, Finset.card_compl] at hsum
  linarith
