import OMAStatements.S_mo_384909

open OMA.S_mo_384909 Polynomial
open scoped Matrix ComplexOrder

lemma mo384909_JJ (n : ℕ) : J n * J n = -1 := by
  unfold J
  rw [Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.neg_apply]

lemma mo384909_transpose (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hsp : Mᵀ * J n + J n * M = 0) : Mᵀ = J n * M * J n := by
  have h1 : Mᵀ * J n = -(J n * M) := eq_neg_of_add_eq_zero_left hsp
  have h2 : Mᵀ * J n * J n = -(J n * M) * J n := by rw [h1]
  rw [Matrix.mul_assoc, mo384909_JJ] at h2
  simpa using h2

lemma mo384909_coeff_comp (p : ℂ[X]) (k : ℕ) : (p.comp (-X)).coeff k = (-1) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial m a =>
    have h0 : (-X : ℂ[X]) = C (-1 : ℂ) * X := by simp
    have h1 : ((-X : ℂ[X]) ^ m) = C ((-1 : ℂ) ^ m) * X ^ m := by rw [h0, mul_pow, C_pow]
    rw [monomial_comp, h1, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : m = k
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

lemma mo384909_even (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hsp : Mᵀ * J n + J n * M = 0) (z : ℂ) :
    M.charpoly.eval z = M.charpoly.eval (-z) := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hT := mo384909_transpose n M hsp
  have hJ := mo384909_JJ n
  have e1 : (Matrix.scalar (Fin n ⊕ Fin n) z - M).det
      = (Matrix.scalar (Fin n ⊕ Fin n) z - Mᵀ).det := by
    rw [← Matrix.det_transpose]
    simp [Matrix.transpose_sub]
  have e2 : Matrix.scalar (Fin n ⊕ Fin n) z - Mᵀ
      = J n * (Matrix.scalar (Fin n ⊕ Fin n) (-z) - M) * J n := by
    rw [hT]
    have : J n * (Matrix.scalar (Fin n ⊕ Fin n) (-z)) * J n = Matrix.scalar (Fin n ⊕ Fin n) z := by
      have hc : (Matrix.scalar (Fin n ⊕ Fin n) (-z)) = (-z) • (1 : Matrix _ _ ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
      have hc2 : (Matrix.scalar (Fin n ⊕ Fin n) z) = z • (1 : Matrix _ _ ℂ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
      rw [hc, hc2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hJ]
      simp
    have h3 : J n * (Matrix.scalar (Fin n ⊕ Fin n) (-z) - M) * J n
        = J n * (Matrix.scalar (Fin n ⊕ Fin n) (-z)) * J n - J n * M * J n := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [h3, this]
  rw [e1, e2, Matrix.det_mul, Matrix.det_mul]
  have hd : (J n).det * (J n).det = 1 := by
    rw [← Matrix.det_mul, hJ]
    simp [Matrix.det_neg, Fintype.card_sum, ← two_mul, pow_mul]
  linear_combination (Matrix.scalar (Fin n ⊕ Fin n) (-z) - M).det * hd

lemma mo384909_root (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hskew : Mᴴ = -M) (t : ℂ) (ht : M.charpoly.eval t = 0) : t.re = 0 := by
  rw [Matrix.eval_charpoly] at ht
  obtain ⟨v, hv, hvt⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 ht
  have hMv : M *ᵥ v = t • v := by
    have : (Matrix.scalar (Fin n ⊕ Fin n) t - M) *ᵥ v = t • v - M *ᵥ v := by
      rw [Matrix.sub_mulVec]; congr 1
      ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [this] at hvt
    exact (sub_eq_zero.1 hvt).symm
  have hc : star v ⬝ᵥ v ≠ 0 := by
    intro h
    exact hv (dotProduct_star_self_eq_zero.1 h)
  have h1 : star v ⬝ᵥ (M *ᵥ v) = t * (star v ⬝ᵥ v) := by
    rw [hMv]; simp [dotProduct_smul]
  have h2 : star v ⬝ᵥ (M *ᵥ v) = -(star t * (star v ⬝ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec]
    have : star v ᵥ* M = star (Mᴴ *ᵥ v) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [this, hskew, Matrix.neg_mulVec, hMv]
    simp [star_neg, star_smul, smul_dotProduct]
  have h3 : t = -star t := by
    have := h1.symm.trans h2
    have h4 : (t + star t) * (star v ⬝ᵥ v) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h4 with h | h
    · exact eq_neg_of_add_eq_zero_left h
    · exact absurd h hc
  have := congrArg Complex.re h3
  simp at this
  linarith

lemma mo384909_prod (S : Multiset ℂ) (h : ∀ s ∈ S, s.im = 0 ∧ s.re ≤ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ (S.map Neg.neg).prod = (r : ℂ) := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | cons a S ih =>
    obtain ⟨r, hr, hr'⟩ := ih (fun s hs => h s (Multiset.mem_cons_of_mem hs))
    have ha := h a (Multiset.mem_cons_self a S)
    refine ⟨(-a.re) * r, mul_nonneg (by linarith [ha.2]) hr, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, hr']
    have : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [ha.1])
    rw [this]; simp

theorem OMA.solution : type_of% @OMA.S_mo_384909.main := by
  intro n M hskew hsp
  set p := M.charpoly with hp
  have hpm : p.Monic := Matrix.charpoly_monic M
  have hcomp : p.comp (-X) = p := by
    apply Polynomial.funext
    intro z
    simp [eval_comp]
    exact (mo384909_even n M hsp z).symm
  have hodd : ∀ k, ¬ 2 ∣ k → p.coeff k = 0 := by
    intro k hk
    have h := mo384909_coeff_comp p k
    rw [hcomp] at h
    have hodd : Odd k := Nat.odd_iff.2 (by omega)
    rw [hodd.neg_one_pow] at h
    have : (2 : ℂ) * p.coeff k = 0 := by linear_combination h
    simpa using this
  set q := contract 2 p with hq
  have hexp : expand ℂ 2 q = p := by
    ext k
    rw [coeff_expand (by norm_num), hq, coeff_contract (by norm_num)]
    split_ifs with h
    · rw [Nat.div_mul_cancel h]
    · exact (hodd k h).symm
  have hqm : q.Monic := by
    rw [← monic_expand_iff (p := 2) (by norm_num), hexp]; exact hpm
  have hspl : q.Splits := IsAlgClosed.splits q
  have hdet : M.det = q.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hp]
    have : p.coeff 0 = q.coeff 0 := by
      rw [← hexp, coeff_expand (by norm_num)]; simp
    rw [this]
    simp [Fintype.card_sum, ← two_mul, pow_mul]
  have hroots : ∀ s ∈ q.roots, s.im = 0 ∧ s.re ≤ 0 := by
    intro s hs
    have hq0 : q ≠ 0 := hqm.ne_zero
    have hroot : q.eval s = 0 := (mem_roots hq0).1 hs
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq s (by norm_num : 0 < 2)
    have hpt : p.eval t = 0 := by
      rw [← hexp, expand_eval, ht]; exact hroot
    have hre := mo384909_root n M hskew t hpt
    have : s = t ^ 2 := ht.symm
    rw [this]
    simp [sq, hre]
    nlinarith [sq_nonneg t.im]
  obtain ⟨r, hr, hr'⟩ := mo384909_prod q.roots hroots
  refine ⟨r, hr, ?_⟩
  rw [hdet, hspl.coeff_zero_eq_prod_roots_of_monic hqm, ← hr', Multiset.prod_map_neg,
    ← hspl.natDegree_eq_card_roots]
