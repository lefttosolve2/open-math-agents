import OMAStatements.S_mo_512090

namespace OMA.S_mo_512090.Aux

open Finset

noncomputable def tt (i : ℕ) : ℝ := ((2:ℝ) ^ (10*i^2+3*i+4))⁻¹
noncomputable def xs (i : ℕ) : ℝ := Real.exp (-tt i)
noncomputable def eD (j : ℕ) : ℝ := (2:ℝ) ^ (10*j^2)
noncomputable def eN (j : ℕ) : ℝ := (2:ℝ) ^ (10*j^2+4*j+8)

lemma pow_ratio_le (a b k : ℕ) (h : a + k ≤ b) :
    (2:ℝ) ^ a * ((2:ℝ) ^ b)⁻¹ ≤ ((2:ℝ) ^ k)⁻¹ := by
  have h1 : (2:ℝ) ^ a * 2 ^ k ≤ 2 ^ b := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) h
  have h2 : (0:ℝ) < 2 ^ b := by positivity
  have h3 : (0:ℝ) < 2 ^ k := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ h2]
  calc (2:ℝ) ^ a = 2 ^ a * 2 ^ k * (2 ^ k)⁻¹ := by field_simp
    _ ≤ 2 ^ b * (2 ^ k)⁻¹ := by gcongr
    _ = _ := by ring

lemma rpow_xs (i : ℕ) (e : ℝ) : xs i ^ e = Real.exp (-(tt i * e)) := by
  rw [xs, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf

lemma one_sub_exp_le (y : ℝ) : 1 - Real.exp (-y) ≤ y := by
  have := Real.add_one_le_exp (-y); linarith

lemma exp_neg_le_inv (y : ℝ) (hy : 0 < y) : Real.exp (-y) ≤ y⁻¹ := by
  rw [Real.exp_neg]
  have := Real.add_one_le_exp y
  exact inv_anti₀ hy (by linarith)

lemma entry (y B : ℝ) (hy : 0 < y) (b : Prop) [Decidable b] (h1 : b → y ≤ B)
    (h0 : ¬ b → y⁻¹ ≤ B) : |Real.exp (-y) - (if b then 1 else 0)| ≤ B := by
  split_ifs with hb
  · have h1' := h1 hb
    have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonpos (by linarith)]
    have := one_sub_exp_le y; linarith
  · rw [sub_zero, abs_of_pos (Real.exp_pos _)]
    exact (exp_neg_le_inv y hy).trans (h0 hb)

lemma tt_pos (i : ℕ) : 0 < tt i := by unfold tt; positivity

lemma geom_sum_le (n : ℕ) : ∑ j ∈ range n, ((2:ℝ) ^ (j+4))⁻¹ ≤ 1/8 := by
  have h := sum_geometric_two_le n
  have : ∀ j, ((2:ℝ) ^ (j+4))⁻¹ = (1/16) * (1/2:ℝ)^j := by
    intro j; rw [pow_add, mul_inv, div_pow, one_pow]; norm_num; ring
  simp_rw [this, ← mul_sum]
  linarith

lemma dense_entry (i j : ℕ) :
    |xs i ^ eD j - (if j ≤ i then 1 else 0)| ≤ ((2:ℝ) ^ (j+4))⁻¹ := by
  rw [rpow_xs]
  apply entry _ _ (mul_pos (tt_pos i) (by unfold eD; positivity))
  · intro h
    unfold tt eD
    rw [mul_comm]
    exact (pow_ratio_le _ _ (i+j+4) (by nlinarith)).trans
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  · intro h
    have h' : i + 1 ≤ j := by omega
    unfold tt eD
    rw [mul_inv, inv_inv]
    refine pow_ratio_le _ _ (j+4) ?_; nlinarith

lemma dense_tail (i j : ℕ) (h : j ≤ i) :
    1 - xs i ^ eD j ≤ ((2:ℝ) ^ (j + i + 4))⁻¹ := by
  rw [rpow_xs]
  refine (one_sub_exp_le _).trans ?_
  unfold tt eD
  rw [mul_comm]
  refine pow_ratio_le _ _ (j+i+4) ?_; nlinarith

lemma nd_entry (i j : ℕ) :
    |xs (i+1) ^ eN j - (if j ≤ i then 1 else 0)| ≤ ((2:ℝ) ^ (j+4))⁻¹ := by
  rw [rpow_xs]
  apply entry _ _ (mul_pos (tt_pos _) (by unfold eN; positivity))
  · intro h
    unfold tt eN
    rw [mul_comm]
    refine pow_ratio_le _ _ (j+4) ?_; nlinarith
  · intro h
    have h' : i + 1 ≤ j := by omega
    unfold tt eN
    rw [mul_inv, inv_inv]
    refine pow_ratio_le _ _ (j+4) ?_; nlinarith

lemma nd_zero (j : ℕ) : xs 0 ^ eN j ≤ ((2:ℝ) ^ (j+4))⁻¹ := by
  have := entry (tt 0 * eN j) ((2:ℝ) ^ (j+4))⁻¹ (mul_pos (tt_pos _) (by unfold eN; positivity))
    False (fun h => h.elim) (fun _ => by
      unfold tt eN
      rw [mul_inv, inv_inv]
      refine pow_ratio_le _ _ (j+4) ?_; nlinarith)
  rw [rpow_xs]
  simpa [abs_of_pos (Real.exp_pos _)] using this

lemma key (N : ℕ) (m : ℕ → ℕ → ℝ)
    (hm : ∀ i < N, ∑ j ∈ range N, |m i j - (if j ≤ i then 1 else 0)| ≤ 1/4)
    (c : ℕ → ℝ) (B : ℝ)
    (hB : ∀ i < N, |∑ j ∈ range N, c j * m i j| ≤ B) : ∀ j < N, |c j| ≤ 4 * B := by
  intro j0 hj0
  have hne : (range N).Nonempty := ⟨j0, mem_range.2 hj0⟩
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range N) (fun j => |c j|) hne
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB j0 hj0)
  have dec : ∀ i < N, |∑ j ∈ range N, c j * m i j -
      ∑ j ∈ range N, c j * (if j ≤ i then 1 else 0)| ≤ |c k| / 4 := by
    intro i hi
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ j ∈ range N, |c j * m i j - c j * (if j ≤ i then 1 else 0)| :=
          abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ range N, |c j| * |m i j - (if j ≤ i then 1 else 0)| := by
          apply sum_congr rfl; intro j _; rw [← mul_sub, abs_mul]
      _ ≤ ∑ j ∈ range N, |c k| * |m i j - (if j ≤ i then 1 else 0)| := by
          apply sum_le_sum; intro j hj
          exact mul_le_mul_of_nonneg_right (hmax j hj) (abs_nonneg _)
      _ = |c k| * ∑ j ∈ range N, |m i j - (if j ≤ i then 1 else 0)| := by rw [mul_sum]
      _ ≤ |c k| * (1/4) := mul_le_mul_of_nonneg_left (hm i hi) (abs_nonneg _)
      _ = |c k| / 4 := by ring
  have hkN := mem_range.1 hk
  have hCk : |c k| ≤ 4 * B := by
    rcases k with _ | k'
    · have h1 := abs_le.1 (dec 0 hkN)
      have hs : ∑ j ∈ range N, c j * (if j ≤ 0 then 1 else 0) = c 0 := by
        rw [sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd hk h
      rw [hs] at h1
      have h2 := abs_le.1 (hB 0 hkN)
      have : |c 0| ≤ B + |c 0| / 4 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · have h1 := abs_le.1 (dec (k'+1) hkN)
      have h2 := abs_le.1 (dec k' (by omega))
      have hs : ∑ j ∈ range N, c j * (if j ≤ k' + 1 then 1 else 0) -
          ∑ j ∈ range N, c j * (if j ≤ k' then 1 else 0) = c (k'+1) := by
        rw [← sum_sub_distrib, sum_eq_single (k'+1)]
        · simp
        · intro b _ hb
          by_cases h3 : b ≤ k'
          · rw [if_pos h3, if_pos (by omega)]; ring
          · rw [if_neg h3, if_neg (by omega)]; ring
        · intro h; exact absurd hk h
      have h3 := abs_le.1 (hB _ hkN)
      have h4 := abs_le.1 (hB k' (by omega))
      have : |c (k'+1)| ≤ 2 * B + |c (k'+1)| / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
  exact (hmax j0 (mem_range.2 hj0)).trans hCk

lemma fin_sum (n : ℕ) (c : Fin n → ℝ) (g : ℕ → ℝ) :
    ∑ j : Fin n, g j * c j = ∑ j ∈ range n, (if h : j < n then c ⟨j, h⟩ else 0) * g j := by
  rw [Finset.sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro j hj
  rw [dif_pos (mem_range.1 hj), dif_pos (mem_range.1 hj), mul_comm]

lemma solve (n : ℕ) (m : ℕ → ℕ → ℝ)
    (hm : ∀ i < n, ∑ j ∈ range n, |m i j - (if j ≤ i then 1 else 0)| ≤ 1/4)
    (v : ℕ → ℝ) (M : ℝ) (hv : ∀ i < n, |v i| ≤ M) :
    ∃ c : ℕ → ℝ, (∀ i < n, ∑ j ∈ range n, c j * m i j = v i) ∧ ∀ j < n, |c j| ≤ 4 * M := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => m i j
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hk := key n m hm (fun j => if h : j < n then c ⟨j, h⟩ else 0) 0 (by
      intro i hi
      have := congrFun hc ⟨i, hi⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← fin_sum n c (fun j => m i j), this]; simp)
    funext j
    have := hk j j.isLt
    simp only [Fin.eta, dif_pos j.isLt] at this
    simp only [Pi.zero_apply]
    exact abs_nonpos_iff.1 (by linarith)
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective.1 hinj) (fun i : Fin n => v i)
  have heq : ∀ i < n, ∑ j ∈ range n, (fun j => if h : j < n then c ⟨j, h⟩ else 0) j * m i j
      = v i := by
    intro i hi
    have := congrFun hc ⟨i, hi⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at this
    rw [← fin_sum n c (fun j => m i j), this]
  refine ⟨_, heq, key n m hm _ M ?_⟩
  intro i hi
  rw [heq i hi]; exact hv i hi

lemma tt_lt (i : ℕ) : tt (i+1) < tt i := by
  unfold tt
  apply inv_strictAnti₀ (by positivity)
  exact pow_lt_pow_right₀ (by norm_num) (by nlinarith)

lemma xs_mono : StrictMono xs := by
  apply strictMono_nat_of_lt_succ
  intro i; unfold xs
  exact Real.exp_lt_exp.2 (by linarith [tt_lt i])

lemma xs_bounds (i : ℕ) : 0 < xs i ∧ xs i < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  unfold xs; rw [Real.exp_lt_one_iff]; linarith [tt_pos i]

lemma xs_tendsto : Filter.Tendsto xs Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto tt Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun i => (tt_pos i).le) (g := fun i => (1/2:ℝ)^i)
    · intro i; unfold tt
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith))
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := h1.neg
  rw [neg_zero] at h3
  have h2 := (Real.continuous_exp.tendsto 0).comp h3
  rw [Real.exp_zero] at h2
  exact h2

lemma sparse_of (a : ℕ → ℕ) (ha : StrictMono a) (hj : ∀ j, j ≤ a j) :
    SparseExponents (fun j => (2:ℝ) ^ (a j)) := by
  refine ⟨?_, fun j => by positivity, ?_⟩
  · intro i j h; exact pow_lt_pow_right₀ (by norm_num) (ha h)
  · apply Summable.of_nonneg_of_le (fun j => by positivity) _ summable_geometric_two
    intro j
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hj j))

noncomputable def Kpt (i : ℕ) : pointSet xs := ⟨xs i, Set.mem_insert_of_mem _ ⟨i, rfl⟩⟩
noncomputable def Kone : pointSet xs := ⟨1, Set.mem_insert _ _⟩

lemma sum_ext_range (s : Finset ℕ) (N : ℕ) (hs : s ⊆ range N) (a : ℕ → ℝ) (u : ℕ → ℝ) :
    ∑ j ∈ s, a j * u j = ∑ j ∈ range N, (if j ∈ s then a j else 0) * u j := by
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hs]

lemma nondense : ¬ UniformlyComplete (pointSet xs) eN := by
  intro h
  have hδ : 0 < xs 1 - xs 0 := by linarith [xs_mono (show 0 < 1 by norm_num)]
  let g : ℝ → ℝ := fun y => max 0 (1 - |y - xs 0| / (xs 1 - xs 0))
  have hg : Continuous g := by fun_prop
  let f : ContinuousMap (pointSet xs) ℝ := ⟨fun z => g z, hg.comp continuous_subtype_val⟩
  have hf0 : f (Kpt 0) = 1 := by
    show g (xs 0) = 1
    simp [g]
  have hfz : ∀ y : ℝ, xs 1 ≤ y → g y = 0 := by
    intro y hy
    simp only [g]
    apply max_eq_left
    rw [abs_of_nonneg (by linarith), sub_nonpos, le_div_iff₀ hδ]
    linarith
  obtain ⟨s, a, ha⟩ := h f (1/2) (by norm_num)
  simp only [Real.rpow_eq_pow] at ha
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  have hrw : ∀ y : ℝ, ∑ j ∈ s, a j * y ^ eN j
      = ∑ j ∈ range N, (if j ∈ s then a j else 0) * y ^ eN j :=
    fun y => sum_ext_range s N hN a _
  have hc := key N (fun i j => xs (i+1) ^ eN j) (by
      intro i _
      exact (sum_le_sum (fun j _ => nd_entry i j)).trans ((geom_sum_le N).trans (by norm_num)))
    (fun j => if j ∈ s then a j else 0) (1/2) (by
      intro i _
      have := ha (Kpt (i+1))
      have h0 : f (Kpt (i+1)) = 0 := hfz _ (xs_mono.monotone (by omega))
      rw [h0, zero_sub, abs_neg, hrw] at this
      exact this.le)
  have h1 := ha (Kpt 0)
  rw [hf0, hrw] at h1
  have h2 : ∑ j ∈ range N, (if j ∈ s then a j else 0) * xs 0 ^ eN j ≤ 1/4 := by
    calc _ ≤ ∑ j ∈ range N, 2 * ((2:ℝ) ^ (j+4))⁻¹ := by
          apply sum_le_sum
          intro j hj
          have hcj := hc j (mem_range.1 hj)
          have hp : 0 ≤ xs 0 ^ eN j := Real.rpow_nonneg (xs_bounds 0).1.le _
          calc _ ≤ |(if j ∈ s then a j else 0) * xs 0 ^ eN j| := le_abs_self _
            _ = |(if j ∈ s then a j else 0)| * xs 0 ^ eN j := by rw [abs_mul, abs_of_nonneg hp]
            _ ≤ 2 * ((2:ℝ) ^ (j+4))⁻¹ := mul_le_mul (by linarith) (nd_zero j) hp (by norm_num)
      _ = 2 * ∑ j ∈ range N, ((2:ℝ) ^ (j+4))⁻¹ := by rw [mul_sum]
      _ ≤ 2 * (1/8) := by linarith [geom_sum_le N]
      _ = 1/4 := by norm_num
  have := (abs_lt.1 h1).2
  have hK : ((Kpt 0 : pointSet xs) : ℝ) = xs 0 := rfl
  rw [hK] at this
  linarith

lemma dense : UniformlyComplete (pointSet xs) eD := by
  intro f ε hε
  try simp only [Real.rpow_eq_pow]
  have hT : Filter.Tendsto (fun i => f (Kpt i)) Filter.atTop (nhds (f Kone)) := by
    have : Filter.Tendsto Kpt Filter.atTop (nhds Kone) := by
      rw [tendsto_subtype_rng]; exact xs_tendsto
    exact (f.continuous.tendsto _).comp this
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hT (ε/2) (by linarith)
  have hS0 : 0 ≤ ∑ i ∈ range N0, |f (Kpt i)| := sum_nonneg (fun _ _ => abs_nonneg _)
  set M := ∑ i ∈ range N0, |f (Kpt i)| + |f Kone| + ε with hM
  have hM0 : 0 ≤ M := by have := abs_nonneg (f Kone); linarith
  have hfb : ∀ i, |f (Kpt i)| ≤ M := by
    intro i
    by_cases hi : i < N0
    · have := single_le_sum (f := fun i => |f (Kpt i)|) (fun i _ => abs_nonneg _)
        (mem_range.2 hi)
      have := abs_nonneg (f Kone)

      linarith
    · have h1 := hN0 i (by omega)
      rw [Real.dist_eq] at h1
      have := abs_sub_abs_le_abs_sub (f (Kpt i)) (f Kone)
      linarith
  have hfone : |f Kone| ≤ M := by linarith
  obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt (M/ε) (by norm_num : (1:ℝ) < 2)
  set N := max n1 N0 with hNdef
  have hMN : M * ((2:ℝ)^N)⁻¹ < ε := by
    have h1 : M/ε < 2^N := hn1.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
    rw [div_lt_iff₀ hε] at h1
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨c, hc, hcb⟩ := solve (N+1) (fun i j => if i < N then xs i ^ eD j else 1) (by
      intro i hi
      refine (sum_le_sum (fun j hj => ?_)).trans ((geom_sum_le (N+1)).trans (by norm_num))
      have hj' := mem_range.1 hj
      by_cases h1 : i < N
      · rw [if_pos h1]; exact dense_entry i j
      · rw [if_neg h1, if_pos (by omega)]; simp only [sub_self, abs_zero]; positivity)
    (fun i => if i < N then f (Kpt i) else f Kone) M (by
      intro i _
      by_cases h1 : i < N
      · rw [if_pos h1]; exact hfb i
      · rw [if_neg h1]; exact hfone)
  have e1 := hc N (by omega)
  simp only [lt_irrefl, if_false, mul_one] at e1
  refine ⟨range (N+1), c, ?_⟩
  rintro ⟨y, hy⟩
  rcases hy with rfl | ⟨i, rfl⟩
  · show |f Kone - ∑ j ∈ range (N+1), c j * (1:ℝ) ^ eD j| < ε
    simp only [Real.one_rpow, mul_one]
    rw [e1, sub_self, abs_zero]; exact hε
  · show |f (Kpt i) - ∑ j ∈ range (N+1), c j * xs i ^ eD j| < ε
    by_cases hi : i < N
    · have := hc i (by omega)
      simp only [if_pos hi] at this
      rw [this, sub_self, abs_zero]; exact hε
    · have hNi : N ≤ i := by omega
      have hd := hN0 i (by omega)
      rw [Real.dist_eq] at hd
      have hbound : |∑ j ∈ range (N+1), c j - ∑ j ∈ range (N+1), c j * xs i ^ eD j|
          ≤ M * ((2:ℝ)^N)⁻¹ / 2 := by
        rw [← sum_sub_distrib]
        calc _ ≤ ∑ j ∈ range (N+1), |c j - c j * xs i ^ eD j| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ range (N+1), (4*M) * (((2:ℝ)^N)⁻¹ * ((2:ℝ)^(j+4))⁻¹) := by
              apply sum_le_sum; intro j hj
              have hj' := mem_range.1 hj
              rw [show c j - c j * xs i ^ eD j = c j * (1 - xs i ^ eD j) by ring, abs_mul]
              have ht := dense_tail i j (by omega)
              have hle : xs i ^ eD j ≤ 1 := Real.rpow_le_one (xs_bounds i).1.le
                (xs_bounds i).2.le (by unfold eD; positivity)
              rw [abs_of_nonneg (by linarith : 0 ≤ 1 - xs i ^ eD j)]
              apply mul_le_mul (hcb j hj') _ (by linarith) (by linarith [abs_nonneg (c j)])
              refine ht.trans ?_
              rw [show j + i + 4 = i + (j+4) by ring, pow_add, mul_inv]
              exact mul_le_mul_of_nonneg_right
                (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hNi)) (by positivity)
          _ = 4*M*((2:ℝ)^N)⁻¹ * ∑ j ∈ range (N+1), ((2:ℝ)^(j+4))⁻¹ := by
              rw [mul_sum]; apply sum_congr rfl; intros; ring
          _ ≤ 4*M*((2:ℝ)^N)⁻¹ * (1/8) :=
              mul_le_mul_of_nonneg_left (geom_sum_le _) (by positivity)
          _ = M*((2:ℝ)^N)⁻¹/2 := by ring
      rw [e1] at hbound
      have h1 := abs_lt.1 hd
      have h2 := abs_le.1 hbound
      exact abs_lt.2 ⟨by linarith, by linarith⟩

end OMA.S_mo_512090.Aux

theorem OMA.solution : type_of% @OMA.S_mo_512090.main := by
  refine ⟨OMA.S_mo_512090.Aux.xs, OMA.S_mo_512090.Aux.xs_mono, OMA.S_mo_512090.Aux.xs_bounds,
    OMA.S_mo_512090.Aux.xs_tendsto, OMA.S_mo_512090.Aux.eD, OMA.S_mo_512090.Aux.eN,
    OMA.S_mo_512090.Aux.sparse_of (fun j => 10*j^2) ?_ ?_,
    OMA.S_mo_512090.Aux.sparse_of (fun j => 10*j^2+4*j+8) ?_ ?_,
    OMA.S_mo_512090.Aux.dense, OMA.S_mo_512090.Aux.nondense⟩
  · intro a b h; nlinarith
  · intro j; nlinarith
  · intro a b h; nlinarith
  · intro j; nlinarith

