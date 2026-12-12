import OMAStatements.S_mo_510668

/-!
The weighted convergence estimate is a special case of Terry Tao's argument at
https://mathoverflow.net/a/282290. The second hypothesis concerns only finite
sums: the scaled truncations approach integers from above at arbitrarily late
indices. The truncation length is chosen so the omitted positive tail still
tends to zero after scaling. A rational sum with denominator b has a gap of
at least 1/b above every integer after scaling by an integer.
-/

namespace OMA.R_mo_510668_R1

open Filter
open scoped Topology

private theorem scaled_tail {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hw : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (1 / 32 : ℝ) * f n))
    (k : ℕ) :
    let P := ∑ n ∈ Finset.range ((16 ^ k) ^ 32), f n
    let M := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (1 / 32 : ℝ) * f n
    0 ≤ (2 : ℝ) ^ k * ((∑' n, f n) - P) ∧
      (2 : ℝ) ^ k * ((∑' n, f n) - P) ≤ M * (1 / 8 : ℝ) ^ k := by
  let N : ℕ := (16 ^ k) ^ 32
  let w (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / 32 : ℝ) * f n
  have hw0 (n : ℕ) : 0 ≤ w n := mul_nonneg (Real.rpow_nonneg (by positivity) _) (hf n)
  have hs : Summable f := by
    apply Summable.of_nonneg_of_le hf _ hw
    intro n
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hn
      (show (0 : ℝ) ≤ 1 / 32 by norm_num)
    simpa only [w, Real.one_rpow, one_mul] using mul_le_mul_of_nonneg_right h (hf n)
  have ht : Summable (fun n => f (n + N)) := (summable_nat_add_iff N).2 hs
  have hwt : Summable (fun n => w (n + N)) := (summable_nat_add_iff N).2 hw
  have hN : (N : ℝ) ^ (1 / 32 : ℝ) = (16 : ℝ) ^ k := by
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast_mul (by positivity) 32]
    norm_num
  have hweighted : (16 : ℝ) ^ k * (∑' n, f (n + N)) ≤ ∑' n, w n := by
    rw [← tsum_mul_left]
    refine (Summable.tsum_le_tsum (fun n => ?_) (ht.mul_left _) hwt).trans ?_
    · rw [← hN]
      apply mul_le_mul_of_nonneg_right _ (hf _)
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show N ≤ n + N + 1 by omega))
        (by norm_num)
    · rw [← (hw.sum_add_tsum_nat_add N)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => hw0 n)
  have htail : (∑' n, f n) - (∑ n ∈ Finset.range N, f n) = ∑' n, f (n + N) := by
    rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  change 0 ≤ (2 : ℝ) ^ k * ((∑' n, f n) - (∑ n ∈ Finset.range N, f n)) ∧
    (2 : ℝ) ^ k * ((∑' n, f n) - (∑ n ∈ Finset.range N, f n)) ≤
      (∑' n, w n) * (1 / 8 : ℝ) ^ k
  rw [htail]
  refine ⟨mul_nonneg (by positivity) (tsum_nonneg fun n => hf (n + N)), ?_⟩
  calc
    (2 : ℝ) ^ k * (∑' n, f (n + N)) =
        (1 / 8 : ℝ) ^ k * ((16 : ℝ) ^ k * (∑' n, f (n + N))) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ (1 / 8 : ℝ) ^ k * (∑' n, w n) := mul_le_mul_of_nonneg_left hweighted (by positivity)
    _ = _ := mul_comm _ _

/-- A power saving for the absolute-sine series. -/
def H1 : Prop :=
  Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (1 / 32 : ℝ) *
    (|Real.sin ((n + 1 : ℕ) : ℝ)| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))

/-- Finite truncations scaled by `2^k` lie just above integers at arbitrarily late indices. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ, ∃ k ≥ K, ∃ z : ℤ,
    0 < (2 : ℝ) ^ k * (∑ n ∈ Finset.range ((16 ^ k) ^ 32),
      |Real.sin ((n + 1 : ℕ) : ℝ)| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) - z ∧
    (2 : ℝ) ^ k * (∑ n ∈ Finset.range ((16 ^ k) ^ 32),
      |Real.sin ((n + 1 : ℕ) : ℝ)| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) - z < ε

theorem main : H1 → H2 → type_of% @OMA.S_mo_510668.main := by
  intro hw hreturn
  let f (n : ℕ) : ℝ := |Real.sin ((n + 1 : ℕ) : ℝ)| ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
  let S := ∑' n, f n
  let M := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (1 / 32 : ℝ) * f n
  change Irrational S
  have hposden (a b : ℤ) (hb : 0 < b) : S ≠ (a : ℝ) / b := by
    intro hrat
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    let ε : ℝ := 1 / (2 * (b : ℝ))
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hlim : Tendsto (fun k : ℕ => M * (1 / 8 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
          (by norm_num : (1 / 8 : ℝ) < 1)).const_mul M
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).2 ε hε)
    obtain ⟨k, hk, z, hlo, hhi⟩ := hreturn ε hε K
    let P := ∑ n ∈ Finset.range ((16 ^ k) ^ 32), f n
    change 0 < (2 : ℝ) ^ k * P - z at hlo
    change (2 : ℝ) ^ k * P - z < ε at hhi
    obtain ⟨htail0, htail⟩ := scaled_tail (f := f) (fun n => by dsimp [f]; positivity) hw k
    change 0 ≤ (2 : ℝ) ^ k * (S - P) at htail0
    change (2 : ℝ) ^ k * (S - P) ≤ M * (1 / 8 : ℝ) ^ k at htail
    have hsmall := htail.trans_lt (hK k hk)
    have hrange : 0 < (2 : ℝ) ^ k * S - z ∧ (2 : ℝ) ^ k * S - z < ε + ε := by
      constructor <;> linarith only [hlo, hhi, htail0, hsmall]
    have hunit : ε + ε = 1 / (b : ℝ) := by dsimp [ε]; ring
    let j : ℤ := (2 : ℤ) ^ k * a - z * b
    have hj : (j : ℝ) = (b : ℝ) * ((2 : ℝ) ^ k * S - z) := by
      dsimp [j]
      push_cast
      rw [hrat]
      field_simp
    have hj0 : (0 : ℝ) < j := hj ▸ mul_pos hbR hrange.1
    have hj1 : (j : ℝ) < 1 := by
      rw [hunit] at hrange
      rw [hj]
      have h := mul_lt_mul_of_pos_left hrange.2 hbR
      simpa only [mul_one_div_cancel hbR.ne'] using h
    have hjint : 0 < j := by exact_mod_cast hj0
    have hjint' : j < 1 := by exact_mod_cast hj1
    omega
  refine (irrational_iff_ne_rational S).2 fun a b hb => ?_
  by_cases h : 0 < b
  · exact hposden a b h
  · have hneg : 0 < -b := by omega
    simpa only [Int.cast_neg, neg_div_neg_eq] using hposden (-a) (-b) hneg

end OMA.R_mo_510668_R1
