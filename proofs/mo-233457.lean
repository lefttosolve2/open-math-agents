import OMAStatements.S_mo_233457

open scoped BigOperators

private def P (q n : ℕ) : ℕ := ∏ k ∈ Finset.range n, (q ^ n - q ^ k)

private lemma P_pos {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : 0 < P q n := by
  unfold P
  refine Finset.prod_pos fun k hk => ?_
  rw [Finset.mem_range] at hk
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by omega) hk)

private lemma P_cast_real {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k)) = (P q n : ℝ) := by
  unfold P
  push_cast
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hle : q ^ k ≤ q ^ n := Nat.pow_le_pow_right (by omega) hk.le
  rw [Nat.cast_sub hle]
  push_cast
  rfl

private lemma P_succ_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    P q (n + 1) = (q ^ (n + 1) - 1) * q ^ n * P q n := by
  unfold P
  rw [Finset.prod_range_succ']
  simp only [pow_zero]
  have hsub : ∀ k ∈ Finset.range n, q ^ (n + 1) - q ^ (k + 1) = q * (q ^ n - q ^ k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hle : q ^ k ≤ q ^ n := Nat.pow_le_pow_right (by omega) hk.le
    rw [pow_succ', pow_succ', ← Nat.mul_sub_left_distrib]
  rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

private lemma P_dvd_add {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) : P q n ∣ P q (n + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, P_succ_eq hq]
      exact dvd_mul_of_dvd_right ih _

private lemma P_dvd_of_le {q : ℕ} (hq : 2 ≤ q) {k n : ℕ} (hkn : k ≤ n) : P q k ∣ P q n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  exact P_dvd_add hq k d

private lemma P_ratio_step_ge {q : ℕ} (hq : 2 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    6 * P q m ≤ P q (m + 1) := by
  rw [P_succ_eq hq]
  have h1 : 3 ≤ q ^ (m + 1) - 1 := by
    have : 2 ^ 2 ≤ q ^ (m + 1) := Nat.pow_le_pow_left (by omega) 2 |>.trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have h2 : 2 ≤ q ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ q ^ 1 := Nat.pow_le_pow_left hq 1
    _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm
  have h6 : 6 ≤ (q ^ (m + 1) - 1) * q ^ m := by nlinarith
  exact Nat.mul_le_mul_right (P q m) h6

private lemma P_add_ge_mul_two_pow {q : ℕ} (hq : 2 ≤ q) {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    2 ^ d * P q m ≤ P q (m + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [← add_assoc, pow_succ']
      have hm_d : 1 ≤ m + d := by omega
      have hstep := P_ratio_step_ge hq hm_d
      calc
        2 * 2 ^ d * P q m = 2 * (2 ^ d * P q m) := by ring
        _ ≤ 2 * P q (m + d) := Nat.mul_le_mul_left 2 ih
        _ ≤ 6 * P q (m + d) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ P q (m + d + 1) := hstep

private lemma summable_inv_P {q : ℕ} (hq : 2 ≤ q) :
    Summable (fun n : ℕ => (1 : ℝ) / (P q n : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable (fun d : ℕ => (1 / 2 : ℝ) ^ d) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun d => by positivity) (fun d => ?_) hgeom
  have hge := P_add_ge_mul_two_pow hq (m := 1) (le_refl 1) d
  have hP1 : 1 ≤ P q 1 := P_pos hq 1
  have hpow : (2 ^ d : ℕ) ≤ P q (1 + d) := by nlinarith
  have hpowR : (2 : ℝ) ^ d ≤ (P q (d + 1) : ℝ) := by
    rw [add_comm d 1]
    exact_mod_cast hpow
  simp only [one_div, inv_pow]
  exact inv_anti₀ (by positivity) hpowR

theorem OMA.solution : type_of% @OMA.S_mo_233457.main := by
  intro q hq
  have hsum : Summable (fun n : ℕ => 1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k))) := by
    refine (summable_inv_P hq).congr fun n => ?_
    rw [P_cast_real hq n]
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  let N : ℕ := b.natAbs
  have hNpos : 1 ≤ N := Int.natAbs_pos.mpr hb
  have hS_eq : (∑' n : ℕ, 1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k))) =
      ∑' n : ℕ, (1 : ℝ) / (P q n : ℝ) := by
    refine tsum_congr fun n => ?_
    rw [P_cast_real hq n]
  rw [hS_eq] at hab
  have hsplit : (∑' n : ℕ, (1 : ℝ) / (P q n : ℝ)) =
      (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (P q n : ℝ)) +
        ∑' d : ℕ, (1 : ℝ) / (P q (d + (N + 1)) : ℝ) :=
    ((summable_inv_P hq).sum_add_tsum_nat_add (N + 1)).symm
  let tail : ℝ := (b.natAbs : ℝ) * (P q N : ℝ) *
    ∑' d : ℕ, (1 : ℝ) / (P q (d + (N + 1)) : ℝ)
  have hmain_int : ∃ M : ℤ,
      (b.natAbs : ℝ) * (P q N : ℝ) *
        (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (P q n : ℝ)) = (M : ℝ) := by
    refine ⟨∑ n ∈ Finset.range (N + 1), (b.natAbs : ℤ) * ((P q N / P q n : ℕ) : ℤ), ?_⟩
    rw [Finset.mul_sum]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    have hdvd : P q n ∣ P q N := P_dvd_of_le hq (by omega)
    have hPnpos : (P q n : ℝ) ≠ 0 := by exact_mod_cast (P_pos hq n).ne'
    have hmul : (P q N : ℝ) = ((P q N / P q n : ℕ) : ℝ) * (P q n : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    rw [hmul]
    field_simp [hPnpos]
  have hLHS_int : ∃ L : ℤ, (b.natAbs : ℝ) * (P q N : ℝ) * ((a : ℝ) / (b : ℝ)) = (L : ℝ) := by
    rcases Int.natAbs_eq b with hb_eq | hb_eq
    · refine ⟨a * (P q N : ℤ), ?_⟩
      have hcast : (b : ℝ) = (b.natAbs : ℝ) :=
        (congrArg (Int.cast : ℤ → ℝ) hb_eq).trans (Int.cast_natCast _)
      rw [hcast]
      have hNne : (b.natAbs : ℝ) ≠ 0 := by exact_mod_cast (by omega : b.natAbs ≠ 0)
      field_simp [hNne]
      simp only [Int.cast_mul, Int.cast_natCast]
      ring
    · refine ⟨-a * (P q N : ℤ), ?_⟩
      have hcast : (b : ℝ) = -(b.natAbs : ℝ) :=
        (congrArg (Int.cast : ℤ → ℝ) hb_eq).trans (by rw [Int.cast_neg, Int.cast_natCast])
      rw [hcast]
      have hNne : (b.natAbs : ℝ) ≠ 0 := by exact_mod_cast (by omega : b.natAbs ≠ 0)
      field_simp [hNne]
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      ring
  have htail_pos : 0 < tail := by
    have htsum_tail : Summable (fun d : ℕ => (1 : ℝ) / (P q (d + (N + 1)) : ℝ)) :=
      (summable_nat_add_iff (N + 1) (f := fun n => (1 : ℝ) / (P q n : ℝ))).mpr (summable_inv_P hq)
    have hterm0 : 0 < (1 : ℝ) / (P q (0 + (N + 1)) : ℝ) := by
      have := P_pos hq (0 + (N + 1))
      positivity
    have hnonneg : ∀ d : ℕ, 0 ≤ (1 : ℝ) / (P q (d + (N + 1)) : ℝ) := fun d => by positivity
    have htsum_pos : 0 < ∑' d : ℕ, (1 : ℝ) / (P q (d + (N + 1)) : ℝ) :=
      lt_of_lt_of_le hterm0 (htsum_tail.le_tsum 0 (fun d _ => hnonneg d))
    have hPNpos : 0 < (P q N : ℝ) := by exact_mod_cast P_pos hq N
    have hNreal : 0 < (b.natAbs : ℝ) := by exact_mod_cast hNpos
    exact mul_pos (mul_pos hNreal hPNpos) htsum_pos
  have htail_lt_one : tail < 1 := by
    have htsum_tail : Summable (fun d : ℕ => (1 : ℝ) / (P q (d + (N + 1)) : ℝ)) :=
      (summable_nat_add_iff (N + 1) (f := fun n => (1 : ℝ) / (P q n : ℝ))).mpr (summable_inv_P hq)
    have hgeom : Summable (fun d : ℕ => ((1 : ℝ) / (P q (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ d) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_sum : (∑' d : ℕ, (1 : ℝ) / (P q (d + (N + 1)) : ℝ)) ≤
        ∑' d : ℕ, ((1 : ℝ) / (P q (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ d := by
      refine htsum_tail.tsum_le_tsum (fun d => ?_) hgeom
      rw [add_comm d (N + 1)]
      have hge := P_add_ge_mul_two_pow hq (m := N + 1) (by omega) d
      have hgeR : (2 : ℝ) ^ d * (P q (N + 1) : ℝ) ≤ (P q (N + 1 + d) : ℝ) := by exact_mod_cast hge
      have hpos : 0 < (2 : ℝ) ^ d * (P q (N + 1) : ℝ) := by
        have := P_pos hq (N + 1)
        positivity
      simp only [one_div, inv_pow]
      rw [← mul_inv, mul_comm (P q (N + 1) : ℝ) ((2 : ℝ) ^ d)]
      exact inv_anti₀ hpos hgeR
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle_sum
    have hPN1 : P q (N + 1) = (q ^ (N + 1) - 1) * q ^ N * P q N := P_succ_eq hq N
    have hqN : N + 1 ≤ q ^ N := by
      have h2N : N < 2 ^ N := Nat.lt_two_pow_self
      have hq2 : 2 ^ N ≤ q ^ N := Nat.pow_le_pow_left hq N
      omega
    have hq1 : 3 ≤ q ^ (N + 1) - 1 := by
      have h22 : 2 ^ 2 ≤ q ^ (N + 1) := (Nat.pow_le_pow_left hq 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hmul_lt : 2 * N < (q ^ (N + 1) - 1) * q ^ N := by nlinarith
    have hPNpos : 0 < (P q N : ℝ) := by exact_mod_cast P_pos hq N
    have hNreal : 0 ≤ (b.natAbs : ℝ) := by exact_mod_cast Nat.zero_le _
    calc
      tail ≤ (b.natAbs : ℝ) * (P q N : ℝ) *
          (((1 : ℝ) / (P q (N + 1) : ℝ)) * (1 - (1 / 2 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hle_sum (by positivity)
      _ = 2 * (N : ℝ) / (((q ^ (N + 1) - 1 : ℕ) : ℝ) * ((q ^ N : ℕ) : ℝ)) := by
            have hhalf : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
            have hPN1R : (P q (N + 1) : ℝ) =
                ((q ^ (N + 1) - 1 : ℕ) : ℝ) * ((q ^ N : ℕ) : ℝ) * (P q N : ℝ) := by
              exact_mod_cast hPN1
            have h1ne : ((q ^ (N + 1) - 1 : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (by omega : q ^ (N + 1) - 1 ≠ 0)
            have h2ne : ((q ^ N : ℕ) : ℝ) ≠ 0 := by
              have : 1 ≤ q ^ N := Nat.one_le_pow N q (by omega)
              exact_mod_cast (by omega : q ^ N ≠ 0)
            have hPne : (P q N : ℝ) ≠ 0 := hPNpos.ne'
            rw [hhalf, hPN1R]
            dsimp [N] at h1ne h2ne hPne ⊢
            field_simp [h1ne, h2ne, hPne]
      _ < 1 := by
            rw [div_lt_one]
            · exact_mod_cast hmul_lt
            · have : 0 < (q ^ (N + 1) - 1) * q ^ N := by nlinarith
              exact_mod_cast this
  obtain ⟨M, hM⟩ := hmain_int
  obtain ⟨L, hL⟩ := hLHS_int
  have heq : (L : ℝ) = (M : ℝ) + tail := by
    calc
      (L : ℝ) = (b.natAbs : ℝ) * (P q N : ℝ) * ((a : ℝ) / (b : ℝ)) := hL.symm
      _ = (b.natAbs : ℝ) * (P q N : ℝ) * (∑' n : ℕ, (1 : ℝ) / (P q n : ℝ)) := by rw [hab]
      _ = (b.natAbs : ℝ) * (P q N : ℝ) *
            ((∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (P q n : ℝ)) +
              ∑' d : ℕ, (1 : ℝ) / (P q (d + (N + 1)) : ℝ)) := by rw [hsplit]
      _ = (b.natAbs : ℝ) * (P q N : ℝ) *
            (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (P q n : ℝ)) + tail := by
            dsimp [tail]; ring
      _ = (M : ℝ) + tail := by rw [hM]
  have hdiff : ((L - M : ℤ) : ℝ) = tail := by push_cast; linarith
  have hlt1 : L - M < 1 := by exact_mod_cast (show ((L - M : ℤ) : ℝ) < 1 by linarith)
  have hgt0 : 0 < L - M := by exact_mod_cast (show (0 : ℝ) < ((L - M : ℤ) : ℝ) by linarith)
  omega
