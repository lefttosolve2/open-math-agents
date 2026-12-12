import OMAStatements.S_mo_233457

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace Mo233457Proof

private def D (q n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range n, (q ^ n - q ^ k)

private lemma D_zero (q : ℕ) : D q 0 = 1 := by
  simp [D]

private lemma D_succ (q n : ℕ) :
    D q (n + 1) = q ^ n * (q ^ (n + 1) - 1) * D q n := by
  unfold D
  rw [Finset.prod_range_succ']
  have h1 : ∀ k ∈ Finset.range n, q ^ (n + 1) - q ^ (k + 1) = q * (q ^ n - q ^ k) := by
    intro k _
    rw [pow_succ', pow_succ', ← Nat.mul_sub_left_distrib]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, pow_zero]
  ring

private lemma D_pos {q : ℕ} (hq : 2 ≤ q) : ∀ n, 0 < D q n
  | 0 => by simp [D]
  | n + 1 => by
    rw [D_succ]
    have h1 : 0 < q ^ n := pow_pos (by omega) n
    have h2 : 1 < q ^ (n + 1) := by
      calc 1 < 2 := by omega
        _ = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos n)
        _ ≤ q ^ (n + 1) := Nat.pow_le_pow_left hq (n + 1)
    have h3 : 0 < D q n := D_pos hq n
    exact Nat.mul_pos (Nat.mul_pos h1 (Nat.sub_pos_of_lt h2)) h3

private lemma D_dvd_of_le {q : ℕ} {m n : ℕ} (hmn : m ≤ n) : D q m ∣ D q n := by
  induction hmn with
  | refl => exact dvd_refl _
  | @step k _ ih =>
    rw [D_succ]
    exact dvd_mul_of_dvd_right ih _

private lemma D_step_ge_two {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    2 * D q n ≤ D q (n + 1) := by
  rw [D_succ]
  have h1 : 2 ≤ q ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      _ ≤ q ^ n := Nat.pow_le_pow_left hq n
  have h2 : 1 ≤ q ^ (n + 1) - 1 := by
    have : 2 ≤ q ^ (n + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ q ^ (n + 1) := Nat.pow_le_pow_left hq (n + 1)
    omega
  have h3 : 2 ≤ q ^ n * (q ^ (n + 1) - 1) := by
    calc 2 = 2 * 1 := by ring
      _ ≤ q ^ n * (q ^ (n + 1) - 1) := Nat.mul_le_mul h1 h2
  exact Nat.mul_le_mul_right (D q n) h3

private lemma D_add_ge_two_pow {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, 2 ^ k * D q n ≤ D q (k + n)
  | 0 => by simp
  | k + 1 => by
    have ih := D_add_ge_two_pow hq hn k
    have hstep := D_step_ge_two hq (n := k + n) (by omega)
    have hadd : k + 1 + n = (k + n) + 1 := by omega
    rw [hadd, pow_succ', mul_assoc]
    exact le_trans (Nat.mul_le_mul_left 2 ih) hstep

private lemma D_cast_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (D q n : ℝ) = ∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k) := by
  unfold D
  push_cast
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hle : q ^ k ≤ q ^ n := Nat.pow_le_pow_right (by omega) (le_of_lt hkn)
  rw [Nat.cast_sub hle]
  push_cast
  rfl

private lemma summable_inv_D {q : ℕ} (hq : 2 ≤ q) :
    Summable (fun n : ℕ => (1 : ℝ) / (D q n : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
  have h1 : 1 ≤ D q 1 := D_pos hq 1
  have h2 : 2 ^ k ≤ D q (k + 1) := by
    calc 2 ^ k = 2 ^ k * 1 := (mul_one _).symm
      _ ≤ 2 ^ k * D q 1 := Nat.mul_le_mul_left _ h1
      _ ≤ D q (k + 1) := D_add_ge_two_pow hq le_rfl k
  have h2' : ((2 : ℝ) ^ k) ≤ (D q (k + 1) : ℝ) := by exact_mod_cast h2
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) h2'

end Mo233457Proof

open Mo233457Proof in
theorem OMA.solution : type_of% @OMA.S_mo_233457.main := by
  intro q hq
  have hrewrite :
      (∑' n : ℕ, 1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k))) =
        ∑' n : ℕ, (1 : ℝ) / (D q n : ℝ) := by
    congr 1
    ext n
    rw [D_cast_eq hq n]
  rw [hrewrite]
  intro ⟨r, hr⟩
  set b : ℕ := r.den
  set a : ℤ := r.num
  have hb_pos : 0 < b := r.pos
  have hr_eq : (r : ℝ) = (a : ℝ) / (b : ℝ) := Rat.cast_def r
  set N : ℕ := b + 1
  set f : ℕ → ℝ := fun n => (1 : ℝ) / (D q n : ℝ)
  have hf : Summable f := summable_inv_D hq
  have hsplit := hf.sum_add_tsum_nat_add (N + 1)
  rw [← hr, hr_eq] at hsplit
  set T : ℝ := (b : ℝ) * (D q N : ℝ) * ∑' k : ℕ, f (k + (N + 1))
  set prefixSum : ℕ := ∑ n ∈ Finset.range (N + 1), b * (D q N / D q n)
  have hprefix :
      (b : ℝ) * (D q N : ℝ) * (∑ n ∈ Finset.range (N + 1), f n) = (prefixSum : ℝ) := by
    rw [Finset.mul_sum]
    simp only [prefixSum, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hdvd : D q n ∣ D q N := D_dvd_of_le hnle
    have hDpos : (0 : ℝ) < (D q n : ℝ) := by exact_mod_cast D_pos hq n
    rw [Nat.cast_div hdvd hDpos.ne']
    simp only [f]
    ring
  have hrhs : (b : ℝ) * (D q N : ℝ) * ((a : ℝ) / (b : ℝ)) = ((a * (D q N : ℤ) : ℤ) : ℝ) := by
    have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
    push_cast
    field_simp [hbne]
  set M : ℤ := a * (D q N : ℤ) - (prefixSum : ℤ)
  have hTM : T = (M : ℝ) := by
    have hmul := congr_arg (fun x => (b : ℝ) * (D q N : ℝ) * x) hsplit
    simp only [mul_add] at hmul
    rw [hprefix, hrhs] at hmul
    have : T = ((a * (D q N : ℤ) : ℤ) : ℝ) - (prefixSum : ℝ) := by linarith
    rw [this]
    simp only [M, Int.cast_sub, Int.cast_natCast]
  have hf_tail : Summable (fun k : ℕ => f (k + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr hf
  have hT_pos : 0 < T := by
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    have hDNR : (0 : ℝ) < (D q N : ℝ) := by exact_mod_cast D_pos hq N
    have h0_pos : (0 : ℝ) < f (0 + (N + 1)) := by
      have : (0 : ℝ) < (D q (0 + (N + 1)) : ℝ) := by exact_mod_cast D_pos hq (0 + (N + 1))
      exact one_div_pos.mpr this
    have htail_pos : 0 < ∑' k : ℕ, f (k + (N + 1)) :=
      lt_of_lt_of_le h0_pos (hf_tail.le_tsum 0 (fun k _ => by
        have : (0 : ℝ) ≤ (D q (k + (N + 1)) : ℝ) := by positivity
        exact one_div_nonneg.mpr this))
    exact mul_pos (mul_pos hbR hDNR) htail_pos
  have hT_lt_one : T < 1 := by
    have hgeom : Summable (fun k : ℕ => (1 / (D q (N + 1) : ℝ)) * ((1 : ℝ) / 2) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_term : ∀ k : ℕ,
        f (k + (N + 1)) ≤ (1 / (D q (N + 1) : ℝ)) * ((1 : ℝ) / 2) ^ k := by
      intro k
      have hbound : 2 ^ k * D q (N + 1) ≤ D q (k + (N + 1)) :=
        D_add_ge_two_pow hq (Nat.succ_pos N) k
      have hboundR : (2 : ℝ) ^ k * (D q (N + 1) : ℝ) ≤ (D q (k + (N + 1)) : ℝ) := by
        exact_mod_cast hbound
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k * (D q (N + 1) : ℝ) := by
        have : (0 : ℝ) < (D q (N + 1) : ℝ) := by exact_mod_cast D_pos hq (N + 1)
        positivity
      calc f (k + (N + 1))
          = 1 / (D q (k + (N + 1)) : ℝ) := rfl
        _ ≤ 1 / ((2 : ℝ) ^ k * (D q (N + 1) : ℝ)) := one_div_le_one_div_of_le hpos hboundR
        _ = (1 / (D q (N + 1) : ℝ)) * ((1 : ℝ) / 2) ^ k := by
            rw [one_div_pow]
            ring
    have htail_le : ∑' k : ℕ, f (k + (N + 1)) ≤ 2 / (D q (N + 1) : ℝ) := by
      calc ∑' k : ℕ, f (k + (N + 1))
          ≤ ∑' k : ℕ, (1 / (D q (N + 1) : ℝ)) * ((1 : ℝ) / 2) ^ k :=
            hf_tail.tsum_le_tsum hle_term hgeom
        _ = (1 / (D q (N + 1) : ℝ)) * ∑' k : ℕ, ((1 : ℝ) / 2) ^ k := tsum_mul_left
        _ = (1 / (D q (N + 1) : ℝ)) * (1 - (1 : ℝ) / 2)⁻¹ := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 2 / (D q (N + 1) : ℝ) := by ring
    have hT_le : T ≤ (b : ℝ) * (D q N : ℝ) * (2 / (D q (N + 1) : ℝ)) := by
      have hpos : (0 : ℝ) ≤ (b : ℝ) * (D q N : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left htail_le hpos
    have hnat_lt : 2 * b * D q N < D q (N + 1) := by
      rw [D_succ q N]
      have h1 : 2 * b < q ^ N := by
        have hlt : b < 2 ^ b := Nat.lt_two_pow_self
        calc 2 * b < 2 * 2 ^ b := Nat.mul_lt_mul_of_pos_left hlt (by omega)
          _ = 2 ^ (b + 1) := by rw [pow_succ']
          _ = 2 ^ N := rfl
          _ ≤ q ^ N := Nat.pow_le_pow_left hq N
      have h2 : 1 ≤ q ^ (N + 1) - 1 := by
        have : 2 ≤ q ^ (N + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ q ^ (N + 1) := Nat.pow_le_pow_left hq (N + 1)
        omega
      have h3 : 2 * b < q ^ N * (q ^ (N + 1) - 1) := by
        calc 2 * b < q ^ N := h1
          _ = q ^ N * 1 := (mul_one _).symm
          _ ≤ q ^ N * (q ^ (N + 1) - 1) := Nat.mul_le_mul_left _ h2
      exact Nat.mul_lt_mul_of_pos_right h3 (D_pos hq N)
    have hreal_lt : 2 * (b : ℝ) * (D q N : ℝ) < (D q (N + 1) : ℝ) := by exact_mod_cast hnat_lt
    have hDN1_pos : (0 : ℝ) < (D q (N + 1) : ℝ) := by exact_mod_cast D_pos hq (N + 1)
    have hfrac_lt : (b : ℝ) * (D q N : ℝ) * (2 / (D q (N + 1) : ℝ)) < 1 := by
      rw [show (b : ℝ) * (D q N : ℝ) * (2 / (D q (N + 1) : ℝ)) =
        (2 * (b : ℝ) * (D q N : ℝ)) / (D q (N + 1) : ℝ) by ring]
      exact (div_lt_one hDN1_pos).mpr hreal_lt
    exact lt_of_le_of_lt hT_le hfrac_lt
  rw [hTM] at hT_pos hT_lt_one
  have hM_pos : (0 : ℤ) < M := by exact_mod_cast hT_pos
  have hM_lt : M < (1 : ℤ) := by exact_mod_cast hT_lt_one
  omega
