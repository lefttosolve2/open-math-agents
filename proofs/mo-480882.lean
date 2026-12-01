import OMAStatements.S_mo_480882
import Mathlib

open Filter Finset Polynomial
open scoped Topology BigOperators

namespace OMA.MO480882

private noncomputable def factors (d : ℕ → ℝ) (k : ℕ) : ℝ[X] :=
  ∏ j ∈ range k, (X + C (d j))

private noncomputable def weight (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, (1 + d j)⁻¹

private noncomputable def basis (d : ℕ → ℝ) (k : ℕ) : ℂ[X] :=
  C (weight d k : ℂ) * (factors d k).map Complex.ofRealHom

private lemma weight_pos {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (k : ℕ) :
    0 < weight d k :=
  prod_pos fun i _ ↦ inv_pos.mpr (by linarith [hd i])

private lemma weight_succ (d : ℕ → ℝ) (k : ℕ) :
    weight d (k + 1) = weight d k * (1 + d k)⁻¹ :=
  prod_range_succ _ _

private lemma weight_antitone {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Antitone (weight d) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [weight_succ]
  exact mul_le_of_le_one_right (weight_pos hd k).le
    (inv_le_one_of_one_le₀ (by linarith [hd k]))

private lemma weight_mono {a b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hba : ∀ i, b i ≤ a i) (k : ℕ) : weight a k ≤ weight b k := by
  unfold weight
  refine prod_le_prod (fun i _ ↦ inv_nonneg.mpr (by linarith [hb i, hba i])) ?_
  intro i _
  exact inv_anti₀ (by linarith [hb i]) (by linarith [hba i])

private lemma weight_gap {a b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hba : ∀ i, b i ≤ a i) (j : ℕ) :
    ∀ n, j + 1 ≤ n → weight a n ≤ ((1 + b j) / (1 + a j)) * weight b n := by
  have hj : 0 < 1 + b j := by linarith [hb j]
  have hj' : 0 < 1 + a j := by linarith [hb j, hba j]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [weight_succ, weight_succ]
    calc
      _ ≤ weight b j * (1 + a j)⁻¹ :=
        mul_le_mul_of_nonneg_right (weight_mono hb hba j) (inv_nonneg.mpr hj'.le)
      _ = _ := by field_simp
  | succ n hn ih =>
    rw [weight_succ, weight_succ]
    have hn' : 0 < 1 + b n := by linarith [hb n]
    have hInv : (1 + a n)⁻¹ ≤ (1 + b n)⁻¹ :=
      inv_anti₀ hn' (by linarith [hba n])
    calc
      _ ≤ (((1 + b j) / (1 + a j)) * weight b n) * (1 + b n)⁻¹ :=
        mul_le_mul ih hInv (inv_nonneg.mpr (by linarith [hb n, hba n]))
          (mul_nonneg (div_nonneg hj.le hj'.le) (weight_pos hb n).le)
      _ = _ := mul_assoc _ _ _

private lemma factors_degree (d : ℕ → ℝ) (k : ℕ) :
    (factors d k).natDegree = k := by
  unfold factors
  rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_add_C (d i))]
  simp

private lemma factors_monic (d : ℕ → ℝ) (k : ℕ) : (factors d k).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_add_C (d i)

private lemma factors_coeff_bounds {d : ℕ → ℝ} {M : ℝ} (hd : ∀ i, 0 ≤ d i)
    (hM : ∀ i, d i ≤ M) (k n : ℕ) :
    0 ≤ (factors d k).coeff n ∧ (factors d k).coeff n ≤ ((X + C M) ^ k).coeff n := by
  induction k generalizing n with
  | zero => cases n <;> simp [factors, coeff_one]
  | succ k ih =>
    rw [factors, prod_range_succ, ← factors, pow_succ]
    simp only [mul_add, coeff_add, coeff_mul_C]
    cases n with
    | zero =>
      simp only [coeff_mul_X_zero, zero_add]
      exact ⟨mul_nonneg (ih 0).1 (hd k),
        mul_le_mul (ih 0).2 (hM k) (hd k) ((ih 0).1.trans (ih 0).2)⟩
    | succ n =>
      simp only [coeff_mul_X]
      exact ⟨add_nonneg (ih n).1 (mul_nonneg (ih (n + 1)).1 (hd k)),
        add_le_add (ih n).2
          (mul_le_mul (ih (n + 1)).2 (hM k) (hd k) ((ih (n + 1)).1.trans (ih (n + 1)).2))⟩

private lemma basis_coeff (d : ℕ → ℝ) (k n : ℕ) :
    (basis d k).coeff n = ((weight d k * (factors d k).coeff n : ℝ) : ℂ) := by
  simp [basis, coeff_map]

private lemma basis_degree_le (d : ℕ → ℝ) (k : ℕ) : (basis d k).natDegree ≤ k := by
  calc
    _ ≤ ((factors d k).map Complex.ofRealHom).natDegree := natDegree_C_mul_le _ _
    _ ≤ (factors d k).natDegree := natDegree_map_le
    _ = k := factors_degree d k

private lemma basis_leading (d : ℕ → ℝ) (k : ℕ) :
    (basis d k).coeff k = (weight d k : ℂ) := by
  have h : (factors d k).coeff k = 1 := by
    exact (congrArg (factors d k).coeff (factors_degree d k).symm).trans
      (factors_monic d k).leadingCoeff
  rw [basis_coeff, h, mul_one]

private lemma basis_eval (d : ℕ → ℝ) (k : ℕ) (z : ℂ) :
    (basis d k).eval z = ∏ j ∈ range k, (z + (d j : ℂ)) / (1 + (d j : ℂ)) := by
  classical
  simp only [basis, weight, factors, Polynomial.eval_mul, eval_C, Complex.ofReal_prod,
    Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, Polynomial.map_prod,
    Polynomial.map_add, map_X, map_C, eval_prod, eval_add, eval_X]
  simp only [div_eq_mul_inv, prod_mul_distrib]
  exact mul_comm _ _

private lemma basis_coeff_norm {d : ℕ → ℝ} {M : ℝ} (hd : ∀ i, 0 ≤ d i)
    (hM : ∀ i, d i ≤ M) (k n : ℕ) :
    ‖(basis d k).coeff n‖ = weight d k * (factors d k).coeff n := by
  rw [basis_coeff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (weight_pos hd k).le (factors_coeff_bounds hd hM k n).1

private noncomputable def gaussian (q : ℝ) (k : ℕ) : ℝ :=
  q ^ ((k : ℝ) ^ 2 / 3)

private lemma gaussian_pos {q : ℝ} (hq : 0 < q) (k : ℕ) :
    0 < gaussian q k :=
  Real.rpow_pos_of_pos hq _

private lemma summable_gaussian_mul_pow {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {R : ℝ} (hR : 0 ≤ R) (B : ℝ) :
    Summable (fun k : ℕ ↦ B * gaussian q k * R ^ k) := by
  let t : ℝ := q ^ (1 / 3 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hq.1.le _
  have ht' : t < 1 := Real.rpow_lt_one hq.1.le hq.2 (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ R * t ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht ht').const_mul R
  refine ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).mul_left ‖B‖).of_norm_bounded_eventually_nat ?_
  filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk
  have heq : gaussian q k = (t ^ k) ^ k := by
    unfold gaussian t
    rw [← Real.rpow_mul_natCast hq.1.le, ← Real.rpow_mul_natCast hq.1.le]
    congr 1
    ring
  rw [heq, mul_assoc, ← mul_pow, mul_comm (t ^ k), norm_mul,
    Real.norm_of_nonneg (pow_nonneg (mul_nonneg hR (pow_nonneg ht k)) _)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hR (pow_nonneg ht k)) hk.le _) (norm_nonneg _)

private lemma summable_matrix {q B M : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ B * gaussian q k)
    {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (hM : ∀ i, d i ≤ M) (z : ℂ) :
    Summable (fun p : ℕ × ℕ ↦ ‖c p.1 * (basis d p.1).coeff p.2 * z ^ p.2‖) := by
  classical
  have hzero (k n : ℕ) (hn : n ∉ range (k + 1)) :
      (basis d k).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt ((basis_degree_le d k).trans_lt (by simpa using hn))
  have hrow (k : ℕ) :
      ∑' n : ℕ, ‖c k * (basis d k).coeff n * z ^ n‖ =
        (‖c k‖ * weight d k) * (factors d k).eval ‖z‖ := by
    rw [tsum_eq_sum (s := range (k + 1)), eval_eq_sum_range, factors_degree, mul_sum]
    · apply sum_congr rfl
      intro n _
      rw [norm_mul, norm_mul, basis_coeff_norm hd hM, norm_pow]
      ring
    · intro n hn
      simp [hzero k n hn]
  apply (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
  constructor
  · intro k
    exact summable_of_ne_finset_zero (s := range (k + 1)) fun n hn ↦ by
      simp [hzero k n hn]
  · have hM₀ : 0 ≤ M := (hd 0).trans (hM 0)
    refine (summable_gaussian_mul_pow hq (add_nonneg (norm_nonneg z) hM₀) B).of_nonneg_of_le
      (fun k ↦ tsum_nonneg fun n ↦ norm_nonneg _) ?_
    intro k
    rw [hrow]
    have heval : 0 ≤ (factors d k).eval ‖z‖ ∧
        (factors d k).eval ‖z‖ ≤ (‖z‖ + M) ^ k := by
      simp only [factors, eval_prod, eval_add, eval_X, eval_C]
      refine ⟨prod_nonneg (fun i _ ↦ add_nonneg (norm_nonneg z) (hd i)), ?_⟩
      rw [← card_range k, ← prod_const, card_range]
      exact prod_le_prod (fun i _ ↦ add_nonneg (norm_nonneg z) (hd i))
        (fun i _ ↦ add_le_add_right (hM i) ‖z‖)
    have hw : weight d k ≤ 1 := (weight_antitone hd (Nat.zero_le k)).trans_eq (by simp [weight])
    exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hc k))
      heval.2 heval.1 ((norm_nonneg _).trans (hc k))

private noncomputable def taylor (c : ℕ → ℂ) (d : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∑' k, c k * (basis d k).coeff n

private lemma expansion_series {q B M : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ B * gaussian q k)
    {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (hM : ∀ i, d i ≤ M) :
    HasFPowerSeriesAt (S_mo_480882.expansion c d)
      (FormalMultilinearSeries.ofScalars ℂ (taylor c d)) 0 := by
  classical
  have hmatrix (z : ℂ) :
      Summable (fun p : ℕ × ℕ ↦ c p.1 * (basis d p.1).coeff p.2 * z ^ p.2) :=
    (summable_matrix hq hc hd hM z).of_norm
  have hcol (z : ℂ) (n : ℕ) :
      (∑' k, c k * (basis d k).coeff n * z ^ n) = taylor c d n * z ^ n :=
    tsum_mul_right
  have htaylor (z : ℂ) : Summable (fun n ↦ taylor c d n * z ^ n) :=
    ((hmatrix z).prod_symm.prod).congr (hcol z)
  refine ⟨1, ?_, by norm_num, ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_summable_norm _ (r := 1)
    simpa only [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
      using (by simpa only [one_pow, mul_one] using (htaylor 1).norm :
        Summable fun n ↦ ‖taylor c d n‖)
  · intro z _
    simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have heq : S_mo_480882.expansion c d z = ∑' n, taylor c d n * z ^ n := by
      unfold S_mo_480882.expansion
      simp_rw [← basis_eval]
      calc
        _ = ∑' k : ℕ, ∑' n : ℕ, c k * (basis d k).coeff n * z ^ n := by
          apply tsum_congr
          intro k
          rw [tsum_eq_sum (s := range (k + 1)),
            eval_eq_sum_range' ((basis_degree_le d k).trans_lt (Nat.lt_succ_self k)),
            mul_sum]
          · exact sum_congr rfl fun n _ ↦ (mul_assoc _ _ _).symm
          · intro n hn
            rw [coeff_eq_zero_of_natDegree_lt ((basis_degree_le d k).trans_lt (by simpa using hn))]
            simp
        _ = ∑' n : ℕ, ∑' k : ℕ, c k * (basis d k).coeff n * z ^ n :=
          (hmatrix z).tsum_comm.symm
        _ = ∑' n, taylor c d n * z ^ n := tsum_congr (hcol z)
    exact heq ▸ (htaylor z).hasSum

private lemma taylor_gap {c : ℕ → ℂ} {a b : ℕ → ℝ}
    (hsa : ∀ n, Summable (fun k ↦ c k * (basis a k).coeff n))
    (hsb : ∀ n, Summable (fun k ↦ c k * (basis b k).coeff n))
    (heq : taylor c a = taylor c b) (n : ℕ) :
    ((weight b n : ℂ) - (weight a n : ℂ)) * c n =
      ∑' l : ℕ, c (l + (n + 1)) *
        ((basis a (l + (n + 1))).coeff n - (basis b (l + (n + 1))).coeff n) := by
  let f : ℕ → ℂ := fun k ↦ c k * ((basis a k).coeff n - (basis b k).coeff n)
  have hf : Summable f := by
    simpa only [f, mul_sub] using (hsa n).sub (hsb n)
  have hz : ∑' k, f k = 0 := by
    simp only [f, mul_sub, (hsa n).tsum_sub (hsb n)]
    change taylor c a n - taylor c b n = 0
    rw [heq, sub_self]
  have hpre : ∑ k ∈ range n, f k = 0 := by
    apply sum_eq_zero
    intro k hk
    have hkn : k < n := mem_range.mp hk
    simp [f, coeff_eq_zero_of_natDegree_lt ((basis_degree_le a k).trans_lt hkn),
      coeff_eq_zero_of_natDegree_lt ((basis_degree_le b k).trans_lt hkn)]
  rw [← hf.sum_add_tsum_nat_add (n + 1), sum_range_succ, hpre, zero_add] at hz
  have hn : f n = c n * ((weight a n : ℂ) - (weight b n : ℂ)) := by
    simp only [f, basis_leading]
  rw [hn] at hz
  change c n * ((weight a n : ℂ) - (weight b n : ℂ)) +
    (∑' l : ℕ, c (l + (n + 1)) *
      ((basis a (l + (n + 1))).coeff n - (basis b (l + (n + 1))).coeff n)) = 0 at hz
  linear_combination -hz

private lemma gaussian_shift {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (n l : ℕ) :
    gaussian q (n + l) ≤ gaussian q n * ((q ^ (2 / 3 : ℝ)) ^ n) ^ l := by
  unfold gaussian
  rw [← Real.rpow_mul_natCast hq.1.le, ← Real.rpow_mul_natCast hq.1.le, ← Real.rpow_add hq.1]
  apply Real.rpow_le_rpow_of_exponent_ge hq.1 hq.2.le
  push_cast
  nlinarith [sq_nonneg (l : ℝ)]

private lemma basis_coeff_bound {d : ℕ → ℝ} {M : ℝ} (hd : ∀ i, 0 ≤ d i)
    (hM : ∀ i, d i ≤ M) (n l : ℕ) :
    ‖(basis d (n + l)).coeff n‖ ≤ weight d (n + l) * (((n : ℝ) + 1) * M) ^ l := by
  rw [basis_coeff_norm hd hM]
  apply mul_le_mul_of_nonneg_left _ (weight_pos hd _).le
  refine (factors_coeff_bounds hd hM _ _).2.trans ?_
  rw [coeff_X_add_C_pow, Nat.add_sub_cancel_left, mul_pow, mul_comm (M ^ l)]
  have hchoose : (((n + l).choose n : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ l := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.choose_add_le_add_one_pow n l
  exact mul_le_mul_of_nonneg_right hchoose (pow_nonneg ((hd 0).trans (hM 0)) _)

private lemma rate_zero {q M : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) * M) * (q ^ (2 / 3 : ℝ)) ^ n) atTop (𝓝 0) := by
  let t : ℝ := q ^ (2 / 3 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hq.1.le _
  have ht' : t < 1 := Real.rpow_lt_one hq.1.le hq.2 (by norm_num)
  have h₁ := tendsto_self_mul_const_pow_of_lt_one ht ht'
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one ht ht'
  have h₃ : Tendsto (fun n : ℕ ↦ ((n : ℝ) * t ^ n + t ^ n) * M) atTop (𝓝 0) := by
    simpa using (h₁.add h₂).mul_const M
  apply h₃.congr
  intro n
  change ((n : ℝ) * t ^ n + t ^ n) * M = (((n : ℝ) + 1) * M) * t ^ n
  ring


private lemma tail_vanishes {q B M : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ B * gaussian q k)
    {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hba : ∀ i, b i ≤ a i) (haM : ∀ i, a i ≤ M) (hbM : ∀ i, b i ≤ M)
    (j : ℕ) (hj : b j < a j) (heq : taylor c a = taylor c b) :
    ∃ N : ℕ, ∀ n ≥ N, c n = 0 := by
  let δ : ℝ := 1 - (1 + b j) / (1 + a j)
  have hδ : 0 < δ := by
    have hp : 0 < 1 + a j := by linarith [ha j]
    exact sub_pos.mpr ((div_lt_iff₀ hp).2 (by linarith))
  let ρ : ℝ := min (1 / 2) (δ / 8)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρhalf : ρ ≤ 1 / 2 := min_le_left _ _
  have hρδ : ρ ≤ δ / 8 := min_le_right _ _
  have hρone : ρ < 1 := hρhalf.trans_lt (by norm_num)
  have hgeometric : 2 * (ρ * (1 - ρ)⁻¹) ≤ δ / 2 := by
    have hinv : (1 - ρ)⁻¹ ≤ 2 := by
      apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr hρone)).2
      linarith
    have hm := mul_le_mul hρδ hinv (inv_nonneg.mpr (sub_nonneg.mpr hρone.le))
      (show 0 ≤ δ / 8 by positivity)
    linarith
  let r : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) * M) * (q ^ (2 / 3 : ℝ)) ^ n
  have hlim : Tendsto r atTop (𝓝 0) := rate_zero hq
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually_lt_const hρ)
  let N : ℕ := max (j + 1) K
  let x : ℕ → ℝ := fun n ↦ ‖c n‖ / gaussian q n
  have hxnonneg (n : ℕ) : 0 ≤ x n := div_nonneg (norm_nonneg _) (gaussian_pos hq.1 n).le
  let T : Set ℝ := x '' Set.Ici N
  let S : ℝ := sSup T
  have hTne : T.Nonempty := ⟨x N, N, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hTbd : BddAbove T := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact (div_le_iff₀ (gaussian_pos hq.1 n)).2 (hc n)
  have hxS (n : ℕ) (hn : N ≤ n) : x n ≤ S := le_csSup hTbd ⟨n, hn, rfl⟩
  have hS : 0 ≤ S := (hxnonneg N).trans (hxS N le_rfl)
  have hsm (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hdM : ∀ i, d i ≤ M) (n : ℕ) :
      Summable (fun k ↦ c k * (basis d k).coeff n) := by
    have hm := (summable_matrix hq hc hd hdM 1).of_norm
    have hcol : Summable (fun k ↦ c k * (basis d k).coeff n * (1 : ℂ) ^ n) :=
      hm.prod_symm.prod_factor n
    simpa only [one_pow, mul_one] using hcol
  have hcontract (n : ℕ) (hn : N ≤ n) : x n ≤ S / 2 := by
    have hjn : j + 1 ≤ n := (le_max_left _ _).trans hn
    have hr : r n ≤ ρ := (hK n ((le_max_right _ _).trans hn)).le
    have hM₀ : 0 ≤ M := (ha 0).trans (haM 0)
    have hr₀ : 0 ≤ r n := mul_nonneg (mul_nonneg (by positivity) hM₀)
      (pow_nonneg (Real.rpow_nonneg hq.1.le _) _)
    have hW : 0 < weight b n := weight_pos hb n
    have hw : 0 < gaussian q n := gaussian_pos hq.1 n
    have hgap : δ * weight b n ≤ weight b n - weight a n := by
      dsimp [δ]
      linarith [weight_gap hb hba j n hjn]
    have hdiff : 0 ≤ weight b n - weight a n := (mul_nonneg hδ.le hW.le).trans hgap
    let F : ℕ → ℂ := fun l ↦ c (l + (n + 1)) *
        ((basis a (l + (n + 1))).coeff n - (basis b (l + (n + 1))).coeff n)
    have hseries : ((weight b n : ℂ) - (weight a n : ℂ)) * c n = ∑' l, F l :=
      taylor_gap (hsm a ha haM) (hsm b hb hbM) heq n
    let A : ℝ := ((n : ℝ) + 1) * M
    let G : ℝ := (q ^ (2 / 3 : ℝ)) ^ n
    have hA : 0 ≤ A := mul_nonneg (by positivity) hM₀
    have hG : 0 ≤ G := pow_nonneg (Real.rpow_nonneg hq.1.le _) _
    have hterm (l : ℕ) :
        ‖F l‖ ≤ (2 * weight b n * gaussian q n * S) * ρ ^ (l + 1) := by
      let m := l + 1
      have hnm : n ≤ n + m := Nat.le_add_right _ _
      have hnml : l + (n + 1) = n + m := by dsimp [m]; omega
      have hcb : ‖c (n + m)‖ ≤ S * (gaussian q n * G ^ m) :=
        ((div_le_iff₀ (gaussian_pos hq.1 _)).1 (hxS _ (hn.trans hnm))).trans
          (mul_le_mul_of_nonneg_left (gaussian_shift hq n m) hS)
      have hbcoeff :
          ‖(basis b (n + m)).coeff n‖ ≤ weight b n * A ^ m :=
        (basis_coeff_bound hb hbM n m).trans
          (mul_le_mul_of_nonneg_right (weight_antitone hb hnm) (pow_nonneg hA _))
      have hacoeff :
          ‖(basis a (n + m)).coeff n‖ ≤ weight b n * A ^ m :=
        (basis_coeff_bound ha haM n m).trans
          (mul_le_mul_of_nonneg_right
            ((weight_mono hb hba _).trans (weight_antitone hb hnm)) (pow_nonneg hA _))
      have hcoeff :
          ‖(basis a (n + m)).coeff n - (basis b (n + m)).coeff n‖ ≤
            2 * (weight b n * A ^ m) := by
        refine (norm_sub_le _ _).trans ?_
        linarith
      dsimp only [F]
      rw [hnml, norm_mul]
      calc
        _ ≤ (S * (gaussian q n * G ^ m)) * (2 * (weight b n * A ^ m)) :=
          mul_le_mul hcb hcoeff (norm_nonneg _) (mul_nonneg hS (mul_nonneg hw.le (pow_nonneg hG _)))
        _ = (2 * weight b n * gaussian q n * S) * (r n) ^ m := by
          change _ = _ * (A * G) ^ m
          simp only [A, mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ hr _)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW.le) hw.le) hS)
    have hsgeom := summable_geometric_of_lt_one hρ.le hρone
    have hsmajor : Summable (fun l : ℕ ↦
        (2 * weight b n * gaussian q n * S) * ρ ^ (l + 1)) := by
      simp only [pow_succ, ← mul_assoc]
      exact (hsgeom.mul_left _).mul_right _
    have hsF := hsmajor.of_nonneg_of_le (fun l ↦ norm_nonneg (F l)) hterm
    have hbound : (weight b n - weight a n) * ‖c n‖ ≤
        (2 * weight b n * gaussian q n * S) * (ρ * (1 - ρ)⁻¹) := by
      calc
        _ = ‖∑' l, F l‖ := by
          rw [← hseries, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hdiff]
        _ ≤ ∑' l, ‖F l‖ := norm_tsum_le_tsum_norm hsF
        _ ≤ ∑' l : ℕ, (2 * weight b n * gaussian q n * S) * ρ ^ (l + 1) :=
          hsF.tsum_le_tsum hterm hsmajor
        _ = _ := by
          simp only [tsum_mul_left, pow_succ, tsum_mul_right,
            tsum_geometric_of_lt_one hρ.le hρone]
          ring
    have hcancel : δ * ‖c n‖ ≤ gaussian q n * (δ * (S / 2)) := by
      apply le_of_mul_le_mul_left _ hW
      calc
        weight b n * (δ * ‖c n‖) = (δ * weight b n) * ‖c n‖ := by ring
        _ ≤ (weight b n - weight a n) * ‖c n‖ :=
          mul_le_mul_of_nonneg_right hgap (norm_nonneg _)
        _ ≤ (2 * weight b n * gaussian q n * S) * (ρ * (1 - ρ)⁻¹) := hbound
        _ = (weight b n * gaussian q n * S) * (2 * (ρ * (1 - ρ)⁻¹)) := by ring
        _ ≤ (weight b n * gaussian q n * S) * (δ / 2) :=
          mul_le_mul_of_nonneg_left hgeometric (mul_nonneg (mul_nonneg hW.le hw.le) hS)
        _ = _ := by ring
    apply (div_le_iff₀ hw).2
    apply le_of_mul_le_mul_left _ hδ
    calc
      δ * ‖c n‖ ≤ gaussian q n * (δ * (S / 2)) := hcancel
      _ = δ * (S / 2 * gaussian q n) := by ring
  have hShalf : S ≤ S / 2 := csSup_le hTne (by
    rintro _ ⟨n, hn, rfl⟩
    exact hcontract n hn)
  have hSzero : S = 0 := by linarith
  refine ⟨N, fun n hn ↦ norm_eq_zero.mp ?_⟩
  have h := (div_le_iff₀ (gaussian_pos hq.1 n)).1 (hxS n hn)
  rw [hSzero, zero_mul] at h
  exact le_antisymm h (norm_nonneg _)

end OMA.MO480882

open OMA.MO480882

theorem OMA.solution : type_of% @OMA.S_mo_480882.main := by
  classical
  intro q B hq c hc a b ha hb ham _ halim _ hba heq
  by_cases hab : ∀ k, a k = b k
  · exact Or.inr hab
  · left
    obtain ⟨j, hj⟩ := not_forall.mp hab
    have hj' : b j < a j := lt_of_le_of_ne (hba j) (Ne.symm hj)
    obtain ⟨A, hA⟩ := halim
    have haA : ∀ i, a i ≤ A := ham.ge_of_tendsto hA
    have hbA : ∀ i, b i ≤ A := fun i ↦ (hba i).trans (haA i)
    have hsa := expansion_series hq hc ha haA
    have hsb := expansion_series hq hc hb hbA
    rw [← funext heq] at hsb
    have ht : taylor c a = taylor c b :=
      FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
        (hsa.eq_formalMultilinearSeries hsb)
    obtain ⟨N, hN⟩ := tail_vanishes hq hc ha hb hba haA hbA j hj' ht
    refine ⟨∑ k ∈ range N, C (c k) * basis a k, fun z ↦ ?_⟩
    unfold S_mo_480882.expansion
    simp only [eval_finsetSum, eval_mul, eval_C, basis_eval]
    apply tsum_eq_sum
    intro k hk
    simp [hN k (by simpa using hk)]
