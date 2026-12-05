import OMAStatements.S_mo_100254

/-!
Proof of `OMA.S_mo_100254.main`:
Suppose `contribution : List ℕ → ℝ` is nonnegative and satisfies
`HasSum (fun w => contribution w * likelihood p w) (exp μ)` for every `UnboundedLaw p μ`.
- If `contribution ≡ 0`, testing `p₀ n = (1/2)^(n+1)` yields `0 = exp μ₀ > 0`.
- If `contribution w₀ > 0`, let `K` exceed all entries of `w₀`, fix `p n = 1 / (2K)` for `n < K`
  (so `likelihood p w₀ = (1 / (2K))^w₀.length` is fixed and positive), and split the remaining
  `1/2` probability mass between a geometric tail `(1/4) * (1/2)^(n - K + 1)` on `n ≥ K` and an
  atom `1/4` at a sufficiently large index `M ≥ K`. Then `μ ≤ -M/4`, forcing
  `contribution w₀ * (1 / (2K))^w₀.length ≤ exp μ ≤ exp (-M/4)`, contradicting the choice of `M`.
-/

namespace OMA.Proof_mo_100254

private lemma mem_le_foldr_max : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => by simp at hx
  | a :: t, x, hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxt
      · exact Nat.le_max_left _ _
      · exact (mem_le_foldr_max t x hxt).trans (Nat.le_max_right _ _)

private lemma nat_le_two_mul_pow (n : ℕ) : (n : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith

private lemma summable_nat_mul_half_pow :
    Summable (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1))
  calc
    (n : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
        ≤ 2 * (3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (nat_le_two_mul_pow n) (by positivity)
    _ = (2 * (1 / 2 : ℝ)) * ((3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by
          rw [pow_succ (1 / 2 : ℝ) n]; ring
    _ = (3 / 4 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num

private lemma hasSum_half_pow_succ :
    HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have hg : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) (1 - 1 / 2 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hg' : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)
      ((1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹) := hg.mul_left (1 / 2 : ℝ)
  have heq : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) =
      fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; rw [pow_succ]; ring
  rw [heq]
  convert hg' using 1
  norm_num

private lemma hasSum_finset_ite (s : Finset ℕ) (f : ℕ → ℝ) :
    HasSum (fun n : ℕ => ∑ i ∈ s, if n = i then f i else 0) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hasSum_ite_eq a (f a)).add ih

private lemma hasSum_ite_lt (K : ℕ) (f : ℕ → ℝ) :
    HasSum (fun n : ℕ => if n < K then f n else 0) (∑ i ∈ Finset.range K, f i) := by
  have h := hasSum_finset_ite (Finset.range K) f
  have heq : (fun n : ℕ => ∑ i ∈ Finset.range K, if n = i then f i else 0) =
      fun n : ℕ => if n < K then f n else 0 := by
    ext n
    by_cases hn : n < K
    · rw [if_pos hn, Finset.sum_eq_single n]
      · simp
      · intro i _ hin; simp [hin.symm]
      · intro hnmem; exact absurd (Finset.mem_range.mpr hn) hnmem
    · rw [if_neg hn, Finset.sum_eq_zero]
      intro i hi
      have hik : i < K := Finset.mem_range.mp hi
      have hni : n ≠ i := fun h => hn (h ▸ hik)
      simp [hni]
  simpa only [heq] using h

private lemma hasSum_shift_ge (K : ℕ) (g : ℕ → ℝ) {a : ℝ} (hg : HasSum g a) :
    HasSum (fun n : ℕ => if n < K then 0 else g (n - K)) a := by
  let f : ℕ → ℝ := fun n => if n < K then 0 else g (n - K)
  have heq : (fun m : ℕ => f (m + K)) = g := by
    ext m
    have hnot : ¬ m + K < K := by omega
    simp [f, hnot]
  have hsum : (∑ i ∈ Finset.range K, f i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [f, Finset.mem_range.mp hi]
  have h1 : HasSum f (a + ∑ i ∈ Finset.range K, f i) :=
    (hasSum_nat_add_iff K).mp (by simpa only [heq] using hg)
  simpa only [hsum, add_zero] using h1

private noncomputable def pTest (K M n : ℕ) : ℝ :=
  if n < K then 1 / (2 * (K : ℝ))
  else (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - K + 1) + if n = M then (1 / 4 : ℝ) else 0

private lemma pTest_nonneg (K M n : ℕ) : 0 ≤ pTest K M n := by
  dsimp [pTest]; split_ifs <;> positivity

private lemma pTest_pos (K M : ℕ) (hK : 0 < K) (n : ℕ) : 0 < pTest K M n := by
  dsimp [pTest]; split_ifs <;> positivity

private lemma pTest_hasSum_one (K M : ℕ) (hK : 0 < K) (hMK : K ≤ M) :
    HasSum (pTest K M) 1 := by
  have hK_real : (0 : ℝ) < K := by positivity
  have hnotMK : ¬ M < K := Nat.not_lt.mpr hMK
  have hs1 : HasSum (fun n : ℕ => if n < K then 1 / (2 * (K : ℝ)) else 0) (1 / 2 : ℝ) := by
    have h := hasSum_ite_lt K (fun _ => (1 / (2 * (K : ℝ))))
    have hsum_val : (∑ _i ∈ Finset.range K, (1 / (2 * (K : ℝ)))) = 1 / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hK_real.ne']
    rw [hsum_val] at h
    exact h
  have hs2 : HasSum
      (fun n : ℕ => if n < K then 0 else (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - K + 1))
      (1 / 4 : ℝ) := by
    have h : HasSum (fun m : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) (1 / 4 : ℝ) := by
      simpa only [mul_one] using hasSum_half_pow_succ.mul_left (1 / 4 : ℝ)
    exact hasSum_shift_ge K (fun m : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) h
  have hs3 : HasSum (fun n : ℕ => if n = M then (1 / 4 : ℝ) else 0) (1 / 4 : ℝ) :=
    hasSum_ite_eq M (1 / 4 : ℝ)
  have heq_p : pTest K M = fun n =>
      (if n < K then 1 / (2 * (K : ℝ)) else 0) +
        ((if n < K then 0 else (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - K + 1)) +
          (if n = M then (1 / 4 : ℝ) else 0)) := by
    ext n
    dsimp [pTest]
    by_cases hnK : n < K
    · have hneM : n ≠ M := fun h => hnotMK (h ▸ hnK)
      simp [hnK, hneM]
    · by_cases hnM : n = M
      · subst hnM; simp [hnotMK]
      · simp [hnK, hnM]
  rw [heq_p]
  have hadd := hs1.add (hs2.add hs3)
  have h1 : (1 / 2 : ℝ) + (1 / 4 + 1 / 4) = 1 := by norm_num
  rwa [h1] at hadd

private lemma pTest_mean (K M : ℕ) (hMK : K ≤ M) :
    ∃ μ : ℝ, HasSum (fun n : ℕ => -(n : ℝ) * pTest K M n) μ ∧ μ ≤ -(M : ℝ) / 4 := by
  have hnotMK : ¬ M < K := Nat.not_lt.mpr hMK
  have hsumm_g : Summable
      (fun m : ℕ => -(((m + K : ℕ) : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))) := by
    have h1 : Summable (fun m : ℕ => (1 / 4 : ℝ) * ((m : ℝ) * (1 / 2 : ℝ) ^ (m + 1))) :=
      summable_nat_mul_half_pow.mul_left (1 / 4 : ℝ)
    have h2 : Summable (fun m : ℕ => ((K : ℝ) / 4) * (1 / 2 : ℝ) ^ (m + 1)) :=
      hasSum_half_pow_succ.summable.mul_left ((K : ℝ) / 4)
    have hadd := (h1.add h2).neg
    have heq : (fun m : ℕ =>
        -((1 / 4 : ℝ) * ((m : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) +
          ((K : ℝ) / 4) * (1 / 2 : ℝ) ^ (m + 1))) =
        fun m : ℕ => -(((m + K : ℕ) : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 1))) := by
      ext m; push_cast; ring
    rw [← heq]
    exact hadd
  obtain ⟨s2, hs2g⟩ := hsumm_g
  have hs2_shift := hasSum_shift_ge K
    (fun m : ℕ => -(((m + K : ℕ) : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))) hs2g
  have heq2 : (fun n : ℕ =>
      if n < K then 0 else -(((n - K + K : ℕ) : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - K + 1)))) =
      fun n : ℕ => if n < K then 0 else -((n : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - K + 1))) := by
    ext n
    by_cases hn : n < K
    · simp [hn]
    · have hge : K ≤ n := Nat.le_of_not_lt hn
      simp [hn, Nat.sub_add_cancel hge]
  have hs2 : HasSum
      (fun n : ℕ => if n < K then 0 else -((n : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - K + 1))))
      s2 := by
    rw [← heq2]
    exact hs2_shift
  have hs2_le : s2 ≤ 0 := by
    refine hasSum_le (fun n => ?_) hs2 hasSum_zero
    by_cases hn : n < K
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact neg_nonpos.mpr (by positivity)
  have hs1 := hasSum_ite_lt K (fun n : ℕ => -(n : ℝ) * (1 / (2 * (K : ℝ))))
  set s1 : ℝ := ∑ i ∈ Finset.range K, -(i : ℝ) * (1 / (2 * (K : ℝ)))
  have hs1_le : s1 ≤ 0 := Finset.sum_nonpos fun i _ => by
    have hi : (0 : ℝ) ≤ (i : ℝ) * (1 / (2 * (K : ℝ))) := by positivity
    linarith only [hi]
  have hs3 : HasSum (fun n : ℕ => if n = M then -(M : ℝ) * (1 / 4 : ℝ) else 0)
      (-(M : ℝ) * (1 / 4 : ℝ)) :=
    hasSum_ite_eq M (-(M : ℝ) * (1 / 4 : ℝ))
  refine ⟨s1 + (s2 + -(M : ℝ) * (1 / 4 : ℝ)), ?_, by linarith only [hs1_le, hs2_le]⟩
  have heq_q : (fun n : ℕ => -(n : ℝ) * pTest K M n) = fun n =>
      (if n < K then -(n : ℝ) * (1 / (2 * (K : ℝ))) else 0) +
        ((if n < K then 0 else -((n : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - K + 1)))) +
          (if n = M then -(M : ℝ) * (1 / 4 : ℝ) else 0)) := by
    ext n
    dsimp [pTest]
    by_cases hnK : n < K
    · have hneM : n ≠ M := fun h => hnotMK (h ▸ hnK)
      simp [hnK, hneM]
    · by_cases hnM : n = M
      · subst hnM; simp [hnotMK]; ring
      · simp [hnK, hnM]
  rw [heq_q]
  exact hs1.add (hs2.add hs3)

private lemma case_pos (c : List ℕ → ℝ) (hc_nn : ∀ w, 0 ≤ c w)
    (hc_sum : ∀ (p : ℕ → ℝ) (μ : ℝ), OMA.S_mo_100254.UnboundedLaw p μ →
      HasSum (fun w => c w * OMA.S_mo_100254.likelihood p w) (Real.exp μ))
    (w0 : List ℕ) (K M : ℕ) (hK_pos : 0 < K) (hK_mem : ∀ x ∈ w0, x < K) (hMK : K ≤ M)
    (hexp_lt : Real.exp (-(M : ℝ) / 4) < c w0 * (1 / (2 * (K : ℝ))) ^ w0.length) :
    False := by
  obtain ⟨μ, hμ_sum, hμ_le⟩ := pTest_mean K M hMK
  have hlaw : OMA.S_mo_100254.UnboundedLaw (pTest K M) μ :=
    ⟨pTest_nonneg K M, pTest_hasSum_one K M hK_pos hMK, hμ_sum,
      fun N => ⟨N, le_rfl, pTest_pos K M hK_pos N⟩⟩
  have hexp := hc_sum (pTest K M) μ hlaw
  have hterm_le : c w0 * OMA.S_mo_100254.likelihood (pTest K M) w0 ≤ Real.exp μ := by
    refine hasSum_le (fun w => ?_)
      (hasSum_ite_eq w0 (c w0 * OMA.S_mo_100254.likelihood (pTest K M) w0)) hexp
    by_cases hw : w = w0
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      exact mul_nonneg (hc_nn w) (List.prod_nonneg (fun x hx => by
        rcases List.mem_map.mp hx with ⟨n, _, rfl⟩
        exact pTest_nonneg K M n))
  have hlik_eq : OMA.S_mo_100254.likelihood (pTest K M) w0 = (1 / (2 * (K : ℝ))) ^ w0.length := by
    unfold OMA.S_mo_100254.likelihood
    have hmap : w0.map (pTest K M) = List.replicate w0.length (1 / (2 * (K : ℝ))) := by
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      have hj_len : j < w0.length := by simpa using hj1
      simp only [List.getElem_map, List.getElem_replicate]
      have hj_mem : w0[j]'hj_len ∈ w0 := List.getElem_mem hj_len
      have hj_lt : w0[j]'hj_len < K := hK_mem _ hj_mem
      simp [pTest, hj_lt]
    rw [hmap, List.prod_replicate]
  have hle_exp : c w0 * (1 / (2 * (K : ℝ))) ^ w0.length ≤ Real.exp μ := by
    rwa [hlik_eq] at hterm_le
  have hexp_le : Real.exp μ ≤ Real.exp (-(M : ℝ) / 4) := Real.exp_le_exp.mpr hμ_le
  linarith only [hle_exp, hexp_le, hexp_lt]

end OMA.Proof_mo_100254

theorem OMA.solution : type_of% @OMA.S_mo_100254.main := by
  rintro ⟨c, hc_nn, hc_sum⟩
  by_cases hzero : ∀ w : List ℕ, c w = 0
  · let p0 : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
    have hμ0 : Summable (fun n : ℕ => -(n : ℝ) * p0 n) := by
      have := OMA.Proof_mo_100254.summable_nat_mul_half_pow.neg
      simpa only [neg_mul] using this
    obtain ⟨μ0, hμ0_sum⟩ := hμ0
    have hlaw0 : OMA.S_mo_100254.UnboundedLaw p0 μ0 := by
      refine ⟨fun n => by positivity, OMA.Proof_mo_100254.hasSum_half_pow_succ, hμ0_sum, ?_⟩
      intro N
      exact ⟨N, le_rfl, by positivity⟩
    have hexp0 := hc_sum p0 μ0 hlaw0
    have hzero_fun : (fun w => c w * OMA.S_mo_100254.likelihood p0 w) = fun _ => 0 := by
      ext w; simp [hzero w]
    rw [hzero_fun] at hexp0
    have h0eq : Real.exp μ0 = 0 := hexp0.unique hasSum_zero
    exact (Real.exp_pos μ0).ne' h0eq
  · push Not at hzero
    obtain ⟨w0, hw0_ne⟩ := hzero
    have hw0_pos : 0 < c w0 := lt_of_le_of_ne (hc_nn w0) hw0_ne.symm
    obtain ⟨K, hK_pos, hK_mem⟩ : ∃ K : ℕ, 0 < K ∧ ∀ x ∈ w0, x < K :=
      ⟨w0.foldr max 0 + 1, Nat.succ_pos _, fun x hx =>
        Nat.lt_succ_of_le (OMA.Proof_mo_100254.mem_le_foldr_max w0 x hx)⟩
    have hK_real : (0 : ℝ) < K := by positivity
    set δ : ℝ := c w0 * (1 / (2 * (K : ℝ))) ^ w0.length
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (K : ℝ) (4 / δ))
    have hMK : K ≤ M := by
      have h1 : (K : ℝ) < (M : ℝ) := (le_max_left _ _).trans_lt hM_gt
      exact_mod_cast h1.le
    have hM_δ : (4 : ℝ) / δ < M := (le_max_right _ _).trans_lt hM_gt
    have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le hK_real (by exact_mod_cast hMK)
    have hexp_lt : Real.exp (-(M : ℝ) / 4) < δ := by
      have h2 : (M : ℝ) / 4 < Real.exp ((M : ℝ) / 4) := by
        linarith only [Real.add_one_le_exp ((M : ℝ) / 4)]
      have h3 : Real.exp (-(M : ℝ) / 4) < 4 / (M : ℝ) := by
        rw [show -(M : ℝ) / 4 = -((M : ℝ) / 4) by ring, Real.exp_neg,
          show (4 : ℝ) / (M : ℝ) = ((M : ℝ) / 4)⁻¹ by ring]
        exact inv_strictAnti₀ (by positivity) h2
      have h4 : (4 : ℝ) / (M : ℝ) < δ := by
        rw [div_lt_iff₀ hM_pos]
        have := (div_lt_iff₀ hδ_pos).mp hM_δ
        linarith only [this]
      exact h3.trans h4
    exact OMA.Proof_mo_100254.case_pos c hc_nn hc_sum w0 K M hK_pos hK_mem hMK hexp_lt
