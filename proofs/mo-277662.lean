import OMAStatements.S_mo_277662

/-!
# Proof of MathOverflow 277662 (Entropy of binomial decay for N = 2, T = ∞)

For `0 < p < 1`, write `q = 1 - p ∈ (0, 1)`. Both the diagonal series
`∑' i, Pdiag p i * Real.log (Pdiag p i)` and the off-diagonal series
`∑' x : ℕ × ℕ, Poff p x * Real.log (Poff p x)` decompose into finite linear combinations of
separable geometric and arithmetico-geometric series `∑' n, r ^ n = (1 - r)⁻¹` and
`∑' n, (n : ℝ) * r ^ n = r / (1 - r) ^ 2` for `r ∈ {q, q ^ 2}`. Simplifying the rational
coefficients of `Real.log 2`, `Real.log p`, and `Real.log (1 - p)` gives the closed form.
-/

namespace OMA.P_mo_277662

open OMA.S_mo_277662

private lemma sum_range_nat_mul_pow (r : ℝ) (N : ℕ) :
    (1 - r) * (∑ n ∈ Finset.range (N + 1), (n : ℝ) * r ^ n) =
      (∑ n ∈ Finset.range N, r ^ (n + 1)) - (N : ℝ) * r ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    push_cast
    ring

private lemma tendsto_nat_mul_pow_succ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) Filter.atTop (nhds 0) := by
  let δ : ℝ := (1 - r) / r
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr1) hr0
  have hinv : r⁻¹ = 1 + δ := by
    dsimp [δ]
    field_simp
    ring
  have hbound : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * r ^ (N + 1) ≤ (2 / δ ^ 2) * ((N : ℝ) + 1)⁻¹ := by
    intro N hN
    have hpow_ge : ((N * (N + 1) / 2 : ℕ) : ℝ) * δ ^ 2 ≤ (1 + δ) ^ (N + 1) := by
      have hmem : 2 ∈ Finset.range (N + 2) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun m => δ ^ m * 1 ^ (N + 1 - m) * ((N + 1).choose m : ℝ))
        (fun m _ => by positivity) hmem
      simp only [one_pow, mul_one] at hle
      have hch : (N + 1).choose 2 = N * (N + 1) / 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
      rw [add_comm 1 δ, add_pow]
      calc ((N * (N + 1) / 2 : ℕ) : ℝ) * δ ^ 2
          = δ ^ 2 * ((N + 1).choose 2 : ℝ) := by rw [hch]; ring
        _ ≤ ∑ x ∈ Finset.range (N + 2), δ ^ x * ↑((N + 1).choose x) := hle
        _ = ∑ m ∈ Finset.range (N + 1 + 1), δ ^ m * 1 ^ (N + 1 - m) * ↑((N + 1).choose m) := by
            simp [one_pow, mul_one]
    have hchoose_cast : (N : ℝ) * ((N : ℝ) + 1) / 2 ≤ ((N * (N + 1) / 2 : ℕ) : ℝ) := by
      have hdvd : 2 ∣ N * (N + 1) := by
        rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * ((k + k) + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      have hcast : ((N * (N + 1) / 2 : ℕ) : ℝ) * 2 = ((N * (N + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      push_cast at hcast
      linarith
    have hpow_ge' : (N : ℝ) * ((N : ℝ) + 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ (N + 1) :=
      le_trans (mul_le_mul_of_nonneg_right hchoose_cast (sq_nonneg δ)) hpow_ge
    have hrpow : r ^ (N + 1) = ((1 + δ) ^ (N + 1))⁻¹ := by
      rw [← hinv, inv_pow, inv_inv]
    have hpos_den : 0 < (N : ℝ) * ((N : ℝ) + 1) / 2 * δ ^ 2 := by positivity
    rw [hrpow]
    have hinv_le : ((1 + δ) ^ (N + 1))⁻¹ ≤ ((N : ℝ) * ((N : ℝ) + 1) / 2 * δ ^ 2)⁻¹ :=
      inv_anti₀ hpos_den hpow_ge'
    calc (N : ℝ) * ((1 + δ) ^ (N + 1))⁻¹
        ≤ (N : ℝ) * ((N : ℝ) * ((N : ℝ) + 1) / 2 * δ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg N)
      _ = (2 / δ ^ 2) * ((N : ℝ) + 1)⁻¹ := by
          have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
          field_simp
  have hlim : Filter.Tendsto (fun N : ℕ => (2 / δ ^ 2) * ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa using Filter.Tendsto.const_mul (2 / δ ^ 2) h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with N
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact hbound N hN

private lemma summable_nat_mul_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
  refine summable_of_sum_range_le (fun n => by positivity) (c := r / (1 - r) ^ 2) ?_
  intro N
  cases N with
  | zero => simp; positivity
  | succ N =>
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hid := sum_range_nat_mul_pow r N
    have hsub : (∑ n ∈ Finset.range N, r ^ (n + 1)) ≤ r / (1 - r) := by
      have hgeom : (∑ n ∈ Finset.range N, r ^ (n + 1)) = r * ∑ n ∈ Finset.range N, r ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [hgeom]
      have hle : ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r)⁻¹ :=
        ((summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum (Finset.range N)
          (fun n _ => by positivity)).trans_eq (tsum_geometric_of_lt_one hr0.le hr1)
      calc r * ∑ n ∈ Finset.range N, r ^ n
          ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hle hr0.le
        _ = r / (1 - r) := div_eq_mul_inv r (1 - r) |>.symm
    have hle1 : (1 - r) * (∑ n ∈ Finset.range (N + 1), (n : ℝ) * r ^ n) ≤ r / (1 - r) := by
      rw [hid]
      have hnn : 0 ≤ (N : ℝ) * r ^ (N + 1) := by positivity
      linarith
    calc ∑ n ∈ Finset.range (N + 1), (n : ℝ) * r ^ n
        ≤ (r / (1 - r)) / (1 - r) := (le_div_iff₀' h1r).mpr hle1
      _ = r / (1 - r) ^ 2 := by rw [div_div, sq]

private lemma tsum_nat_mul_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∑' n : ℕ, (n : ℝ) * r ^ n) = r / (1 - r) ^ 2 := by
  have hs := summable_nat_mul_pow hr0 hr1
  have ht : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (n : ℝ) * r ^ n)
      Filter.atTop (nhds (∑' n : ℕ, (n : ℝ) * r ^ n)) :=
    (hs.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_ne : 1 - r ≠ 0 := h1r.ne'
  have hgeom_sum : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, r ^ (n + 1))
      Filter.atTop (nhds (r / (1 - r))) := by
    have h0 : Filter.Tendsto (fun N : ℕ => r * ∑ n ∈ Finset.range N, r ^ n)
        Filter.atTop (nhds (r * (1 - r)⁻¹)) :=
      Filter.Tendsto.const_mul r
        ((summable_geometric_of_lt_one hr0.le hr1).hasSum.tendsto_sum_nat.trans
          (by rw [tsum_geometric_of_lt_one hr0.le hr1]))
    simpa [Finset.mul_sum, pow_succ', div_eq_mul_inv] using h0
  have hrhs : Filter.Tendsto
      (fun N : ℕ => (∑ n ∈ Finset.range N, r ^ (n + 1)) - (N : ℝ) * r ^ (N + 1))
      Filter.atTop (nhds (r / (1 - r) - 0)) :=
    hgeom_sum.sub (tendsto_nat_mul_pow_succ hr0 hr1)
  have hlhs : Filter.Tendsto
      (fun N : ℕ => (1 - r) * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * r ^ n)
      Filter.atTop (nhds ((1 - r) * ∑' n : ℕ, (n : ℝ) * r ^ n)) :=
    Filter.Tendsto.const_mul (1 - r) ht
  have heq_lim : (1 - r) * (∑' n : ℕ, (n : ℝ) * r ^ n) = r / (1 - r) := by
    have hfn : (fun N : ℕ => (1 - r) * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * r ^ n) =
        (fun N : ℕ => (∑ n ∈ Finset.range N, r ^ (n + 1)) - (N : ℝ) * r ^ (N + 1)) :=
      funext (sum_range_nat_mul_pow r)
    rw [hfn] at hlhs
    simpa using tendsto_nhds_unique hlhs hrhs
  calc (∑' n : ℕ, (n : ℝ) * r ^ n)
      = ((1 - r) * ∑' n : ℕ, (n : ℝ) * r ^ n) / (1 - r) := by field_simp
    _ = (r / (1 - r)) / (1 - r) := by rw [heq_lim]
    _ = r / (1 - r) ^ 2 := by rw [div_div, sq]

private lemma prod_tsum_of_nonneg {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    Summable (fun x : ℕ × ℕ => f x.1 * g x.2) ∧
      (∑' x : ℕ × ℕ, f x.1 * g x.2) = (∑' i, f i) * (∑' j, g j) := by
  have hsum : Summable (fun x : ℕ × ℕ => f x.1 * g x.2) := by
    refine (summable_prod_of_nonneg (fun x => mul_nonneg (hf0 x.1) (hg0 x.2))).mpr ⟨?_, ?_⟩
    · intro i
      exact hg.mul_left (f i)
    · simp_rw [tsum_mul_left]
      exact hf.mul_right (∑' j, g j)
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod]
  simp_rw [tsum_mul_left, tsum_mul_right]

end OMA.P_mo_277662

theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by
  intro p hp0 hp1
  let q : ℝ := 1 - p
  have hq0 : 0 < q := sub_pos.mpr hp1
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hq2_0 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq2_1 : q ^ 2 < 1 := by nlinarith
  have hs_q : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0.le hq1
  have hs_q2 : Summable (fun n : ℕ => (q ^ 2) ^ n) := summable_geometric_of_lt_one hq2_0.le hq2_1
  have hs_nq : Summable (fun n : ℕ => (n : ℝ) * q ^ n) := OMA.P_mo_277662.summable_nat_mul_pow hq0 hq1
  have hs_nq2 : Summable (fun n : ℕ => (n : ℝ) * (q ^ 2) ^ n) :=
    OMA.P_mo_277662.summable_nat_mul_pow hq2_0 hq2_1
  have ht_q : (∑' n : ℕ, q ^ n) = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0.le hq1
  have ht_q2 : (∑' n : ℕ, (q ^ 2) ^ n) = (1 - q ^ 2)⁻¹ := tsum_geometric_of_lt_one hq2_0.le hq2_1
  have ht_nq : (∑' n : ℕ, (n : ℝ) * q ^ n) = q / (1 - q) ^ 2 :=
    OMA.P_mo_277662.tsum_nat_mul_pow hq0 hq1
  have ht_nq2 : (∑' n : ℕ, (n : ℝ) * (q ^ 2) ^ n) = q ^ 2 / (1 - q ^ 2) ^ 2 :=
    OMA.P_mo_277662.tsum_nat_mul_pow hq2_0 hq2_1
  have hdiag_eq : ∀ i : ℕ, OMA.S_mo_277662.Pdiag p i * Real.log (OMA.S_mo_277662.Pdiag p i) =
      (2 * p ^ 2 * Real.log p) * (q ^ 2) ^ i +
        (2 * p ^ 2 * Real.log q) * ((i : ℝ) * (q ^ 2) ^ i) := by
    intro i
    dsimp [OMA.S_mo_277662.Pdiag]
    change ((q ^ i * p) ^ 2) * Real.log ((q ^ i * p) ^ 2) = _
    have hqp : 0 < q ^ i * p := mul_pos (pow_pos hq0 i) hp0
    rw [Real.log_pow, Real.log_mul (pow_pos hq0 i).ne' hp0.ne', Real.log_pow]
    have hpow : (q ^ i * p) ^ 2 = p ^ 2 * (q ^ 2) ^ i := by ring
    rw [hpow]
    push_cast
    ring
  have hdiag_sum :
      (∑' i : ℕ, OMA.S_mo_277662.Pdiag p i * Real.log (OMA.S_mo_277662.Pdiag p i)) =
        (2 * p ^ 2 * Real.log p) * (1 - q ^ 2)⁻¹ +
          (2 * p ^ 2 * Real.log q) * (q ^ 2 / (1 - q ^ 2) ^ 2) := by
    simp_rw [hdiag_eq]
    rw [Summable.tsum_add (hs_q2.mul_left _) (hs_nq2.mul_left _),
      tsum_mul_left, tsum_mul_left, ht_q2, ht_nq2]
  have hoff_eq : ∀ x : ℕ × ℕ, OMA.S_mo_277662.Poff p x * Real.log (OMA.S_mo_277662.Poff p x) =
      (2 * p ^ 2 * q * (Real.log 2 + 2 * Real.log p + Real.log q)) * ((q ^ 2) ^ x.1 * q ^ x.2) +
        (4 * p ^ 2 * q * Real.log q) * (((x.1 : ℝ) * (q ^ 2) ^ x.1) * q ^ x.2) +
        (2 * p ^ 2 * q * Real.log q) * ((q ^ 2) ^ x.1 * ((x.2 : ℝ) * q ^ x.2)) := by
    intro ⟨i, d⟩
    dsimp [OMA.S_mo_277662.Poff]
    change 2 * (q ^ i * p) * (q ^ (i + d + 1) * p) *
        Real.log (2 * (q ^ i * p) * (q ^ (i + d + 1) * p)) = _
    have hval : 2 * (q ^ i * p) * (q ^ (i + d + 1) * p) =
        2 * p ^ 2 * q ^ (2 * i + d + 1) := by ring
    rw [hval]
    have hqpow : q ^ (2 * i + d + 1) ≠ 0 := (pow_pos hq0 _).ne'
    have hp2 : p ^ 2 ≠ 0 := (pow_pos hp0 2).ne'
    rw [Real.log_mul (mul_pos (by norm_num) (pow_pos hp0 2)).ne' hqpow,
      Real.log_mul (by norm_num) hp2, Real.log_pow, Real.log_pow]
    have hval2 : 2 * p ^ 2 * q ^ (2 * i + d + 1) = 2 * p ^ 2 * q * ((q ^ 2) ^ i * q ^ d) := by
      ring
    rw [hval2]
    push_cast
    ring
  have hp1_pair := OMA.P_mo_277662.prod_tsum_of_nonneg hs_q2 hs_q
    (fun i => pow_nonneg hq2_0.le i) (fun d => pow_nonneg hq0.le d)
  have hp2_pair := OMA.P_mo_277662.prod_tsum_of_nonneg hs_nq2 hs_q
    (fun i => mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hq2_0.le i)) (fun d => pow_nonneg hq0.le d)
  have hp3_pair := OMA.P_mo_277662.prod_tsum_of_nonneg hs_q2 hs_nq
    (fun i => pow_nonneg hq2_0.le i) (fun d => mul_nonneg (Nat.cast_nonneg d) (pow_nonneg hq0.le d))
  have hoff_sum :
      (∑' x : ℕ × ℕ, OMA.S_mo_277662.Poff p x * Real.log (OMA.S_mo_277662.Poff p x)) =
        (2 * p ^ 2 * q * (Real.log 2 + 2 * Real.log p + Real.log q)) * ((1 - q ^ 2)⁻¹ * (1 - q)⁻¹) +
          (4 * p ^ 2 * q * Real.log q) * ((q ^ 2 / (1 - q ^ 2) ^ 2) * (1 - q)⁻¹) +
          (2 * p ^ 2 * q * Real.log q) * ((1 - q ^ 2)⁻¹ * (q / (1 - q) ^ 2)) := by
    simp_rw [hoff_eq]
    rw [Summable.tsum_add ((hp1_pair.1.mul_left _).add (hp2_pair.1.mul_left _)) (hp3_pair.1.mul_left _),
      Summable.tsum_add (hp1_pair.1.mul_left _) (hp2_pair.1.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      hp1_pair.2, hp2_pair.2, hp3_pair.2, ht_q, ht_q2, ht_nq, ht_nq2]
  rw [OMA.S_mo_277662.entropy2, hdiag_sum, hoff_sum]
  have hq_def : q = 1 - p := rfl
  have h1q : 1 - q ≠ 0 := by linarith
  have h1q2 : 1 - q ^ 2 ≠ 0 := by nlinarith
  have hp_ne : p ≠ 0 := hp0.ne'
  have h2p_ne : 2 - p ≠ 0 := by linarith
  rw [← hq_def]
  field_simp
  rw [hq_def]
  ring
