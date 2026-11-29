import OMAStatements.S_oeis_a382237
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Log

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Finset Filter OMA.S_oeis_a382237

namespace OMA_A382237_Proof

/-! ### Part 1: Infinitely many admissible integers -/

private lemma sums_zero_cons (ds : List ℕ) : sums (0 :: ds) = sums ds := by
  simp [sums]

private lemma sums_digits_seven_mul_ten_pow :
    ∀ k : ℕ, sums (Nat.digits 10 (7 * 10 ^ k)) = {0, 7}
  | 0 => by decide
  | k + 1 => by
    have hpos : 0 < 7 * 10 ^ (k + 1) := by positivity
    rw [Nat.digits_def' (by omega) hpos]
    have hmod : 7 * 10 ^ (k + 1) % 10 = 0 := by
      rw [pow_succ, ← mul_assoc, Nat.mul_mod_left]
    have hdiv : 7 * 10 ^ (k + 1) / 10 = 7 * 10 ^ k := by
      rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by omega)]
    rw [hmod, hdiv, sums_zero_cons, sums_digits_seven_mul_ten_pow k]

private lemma sums_digits_family (k : ℕ) :
    sums (Nat.digits 10 (7 * 10 ^ (k + 1) + 9)) = {0, 7, 9, 16} := by
  have hpos : 0 < 7 * 10 ^ (k + 1) + 9 := by positivity
  rw [Nat.digits_def' (by omega) hpos]
  have hmod : (7 * 10 ^ (k + 1) + 9) % 10 = 9 := by
    rw [pow_succ, ← mul_assoc]
    omega
  have hdiv : (7 * 10 ^ (k + 1) + 9) / 10 = 7 * 10 ^ k := by
    rw [pow_succ, ← mul_assoc]
    omega
  rw [hmod, hdiv, sums, sums_digits_seven_mul_ten_pow k]
  decide

private lemma ten_pow_mod_nine : ∀ k : ℕ, 10 ^ k % 9 = 1
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, Nat.mul_mod, ten_pow_mod_nine k]

private lemma admissible_family (k : ℕ) : admissible (7 * 10 ^ (k + 1) + 9) := by
  refine ⟨by positivity, fun s hs hs0 hdvd => ?_⟩
  rw [sums_digits_family k] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact hs0 rfl
  · have h7 : 7 ∣ 7 * 10 ^ (k + 1) := dvd_mul_right 7 _
    have : 7 ∣ 9 := (Nat.dvd_add_right h7).mp hdvd
    omega
  · have hmod : (7 * 10 ^ (k + 1) + 9) % 9 = 7 := by
      rw [Nat.add_mod, Nat.mul_mod, ten_pow_mod_nine (k + 1)]
    have h0 : (7 * 10 ^ (k + 1) + 9) % 9 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  · have h2 : 2 ∣ 7 * 10 ^ (k + 1) + 9 := dvd_trans (by decide : 2 ∣ 16) hdvd
    have h2' : 2 ∣ 7 * 10 ^ (k + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _
    have : 2 ∣ 9 := (Nat.dvd_add_right h2').mp h2
    omega

private lemma infinite_admissible : (Set.ofPred admissible).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k => 7 * 10 ^ (k + 1) + 9) ?_ admissible_family
  refine StrictMono.injective fun a b hab => ?_
  have hpow : 10 ^ (a + 1) < 10 ^ (b + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-! ### Part 2: Lower bound on `Nat.nth admissible n` -/

private lemma zero_mem_sums : ∀ l : List ℕ, 0 ∈ sums l
  | [] => by simp [sums]
  | d :: ds => Finset.mem_union_left _ (zero_mem_sums ds)

private lemma mem_sums_of_mem : ∀ {l : List ℕ} {d : ℕ}, d ∈ l → d ∈ sums l
  | [], _, h => by simp at h
  | x :: xs, d, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hxs
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, zero_mem_sums xs, by omega⟩)
    · exact Finset.mem_union_left _ (mem_sums_of_mem hxs)

private lemma one_not_mem_digits_of_admissible {n : ℕ} (hn : admissible n) :
    1 ∉ Nat.digits 10 n := by
  intro h1
  exact hn.2 1 (mem_sums_of_mem h1) one_ne_zero (one_dvd n)

private lemma card_filter_noOne_le :
    ∀ d : ℕ, ((Finset.range (10 ^ d)).filter (fun n => 1 ∉ Nat.digits 10 n)).card ≤ 9 ^ d
  | 0 => by
    calc ((Finset.range (10 ^ 0)).filter (fun n => 1 ∉ Nat.digits 10 n)).card
        ≤ (Finset.range 1).card := Finset.card_filter_le _ _
      _ = 9 ^ 0 := by simp
  | d + 1 => by
    let S (k : ℕ) := (Finset.range (10 ^ k)).filter (fun n => 1 ∉ Nat.digits 10 n)
    let T := S d ×ˢ ((Finset.range 10).erase 1)
    have hle : (S (d + 1)).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun n => (n / 10, n % 10)) ?_ ?_
      · intro n hn
        simp only [S, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
          Finset.mem_product, Finset.mem_erase] at hn ⊢
        rcases hn with ⟨hnlt, hno1⟩
        have hdiv : n / 10 < 10 ^ d := by
          rw [pow_succ] at hnlt
          exact Nat.div_lt_of_lt_mul (by linarith)
        have hmod : n % 10 < 10 := Nat.mod_lt n (by omega)
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp [hdiv]
        · rw [Nat.digits_def' (by omega) hpos, List.mem_cons, not_or] at hno1
          exact ⟨⟨hdiv, hno1.2⟩, Ne.symm hno1.1, hmod⟩
      · intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        omega
    have hT : T.card = (S d).card * 9 := by
      simp only [T, Finset.card_product]
      have h9 : ((Finset.range 10).erase 1).card = 9 := by decide
      rw [h9]
    calc (S (d + 1)).card ≤ T.card := hle
      _ = (S d).card * 9 := hT
      _ ≤ 9 ^ d * 9 := Nat.mul_le_mul_right 9 (card_filter_noOne_le d)
      _ = 9 ^ (d + 1) := by rw [pow_succ]

private lemma pow_ten_le_nth_admissible {d n : ℕ} (h : 9 ^ d ≤ n) :
    10 ^ d ≤ Nat.nth admissible n := by
  by_contra hlt
  have hlt : Nat.nth admissible n < 10 ^ d := lt_of_not_ge hlt
  let S := (Finset.range (10 ^ d)).filter (fun m => 1 ∉ Nat.digits 10 m)
  have hmono : StrictMono (Nat.nth admissible) := Nat.nth_strictMono infinite_admissible
  have hcard : (Finset.range (n + 1)).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (Nat.nth admissible) ?_ ?_
    · intro k hk
      simp only [S, Finset.mem_coe, Finset.mem_range, Finset.mem_filter] at hk ⊢
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
      exact ⟨lt_of_le_of_lt (hmono.monotone hkn) hlt,
        one_not_mem_digits_of_admissible (Nat.nth_mem_of_infinite infinite_admissible k)⟩
    · intro a _ b _ hab
      exact hmono.injective hab
  have hS : S.card ≤ 9 ^ d := card_filter_noOne_le d
  rw [Finset.card_range] at hcard
  omega

/-! ### Part 3: Upper bound on `Nat.nth Nat.Prime n` via Chebyshev's `pi_ge` -/

private lemma primeCounting_nth_prime (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos (Nat.prime_nth_prime n)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq n)

private lemma log_pow_le_mul_self {p : ℝ} (hp : 1 ≤ p) (k : ℕ) (hk : 0 < k) :
    (Real.log p) ^ k ≤ (k : ℝ) ^ k * p := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp
  have h1 : Real.log p / k ≤ Real.exp (Real.log p / k) := by
    linarith [Real.add_one_le_exp (Real.log p / k)]
  have h2 : (Real.log p / k) ^ k ≤ (Real.exp (Real.log p / k)) ^ k :=
    pow_le_pow_left₀ (div_nonneg hlog0 hkpos.le) h1 k
  have h3 : (Real.exp (Real.log p / k)) ^ k = p := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hkpos.ne', Real.exp_log (by linarith)]
  rw [h3, div_pow, div_le_iff₀ (pow_pos hkpos k)] at h2
  linarith

private lemma nth_prime_pow_le (n : ℕ) :
    (Nat.nth Nat.Prime n : ℝ) ^ 25 ≤ (26 / Real.log 2) ^ 26 * ((n : ℝ) + 3) ^ 26 := by
  set p : ℝ := (Nat.nth Nat.Prime n : ℝ)
  have hp2 : (2 : ℝ) ≤ p := by
    dsimp only [p]
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hppos : 0 < p := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hlogp : 0 < Real.log p := lt_of_lt_of_le hlog2 hlog2_le
  have hpi := Chebyshev.pi_ge (Nat.nth Nat.Prime n)
  rw [primeCounting_nth_prime n, Nat.cast_add, Nat.cast_one] at hpi
  change (p * Real.log 2 - Real.log (p + 1)) / Real.log p ≤ (n : ℝ) + 1 at hpi
  have hmul : p * Real.log 2 - Real.log (p + 1) ≤ ((n : ℝ) + 1) * Real.log p :=
    (div_le_iff₀ hlogp).mp hpi
  have hlogp1 : Real.log (p + 1) ≤ 2 * Real.log p := by
    have hle : Real.log (p + 1) ≤ Real.log (2 * p) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hppos.ne'] at hle
    linarith
  have hlin : p * Real.log 2 ≤ ((n : ℝ) + 3) * Real.log p := by linarith
  have hpow : (p * Real.log 2) ^ 26 ≤ (((n : ℝ) + 3) * Real.log p) ^ 26 :=
    pow_le_pow_left₀ (by positivity) hlin 26
  have hlogpow : (Real.log p) ^ 26 ≤ (26 : ℝ) ^ 26 * p :=
    log_pow_le_mul_self (by linarith) 26 (by omega)
  have hcomb : p ^ 26 * (Real.log 2) ^ 26 ≤ ((n : ℝ) + 3) ^ 26 * ((26 : ℝ) ^ 26 * p) := by
    calc p ^ 26 * (Real.log 2) ^ 26
        = (p * Real.log 2) ^ 26 := by ring
      _ ≤ (((n : ℝ) + 3) * Real.log p) ^ 26 := hpow
      _ = ((n : ℝ) + 3) ^ 26 * (Real.log p) ^ 26 := by ring
      _ ≤ ((n : ℝ) + 3) ^ 26 * ((26 : ℝ) ^ 26 * p) := by gcongr
  have hcancel : p ^ 25 * (Real.log 2) ^ 26 ≤ (26 : ℝ) ^ 26 * ((n : ℝ) + 3) ^ 26 := by
    have hrew : p ^ 26 * (Real.log 2) ^ 26 = p * (p ^ 25 * (Real.log 2) ^ 26) := by ring
    have hrew2 : ((n : ℝ) + 3) ^ 26 * ((26 : ℝ) ^ 26 * p) =
        p * ((26 : ℝ) ^ 26 * ((n : ℝ) + 3) ^ 26) := by ring
    rw [hrew, hrew2] at hcomb
    exact le_of_mul_le_mul_left hcomb hppos
  rw [div_pow, mul_comm ((26 : ℝ) ^ 26 / _), ← mul_div_assoc]
  rw [le_div_iff₀ (pow_pos hlog2 26)]
  linarith

/-! ### Part 4: Ratio divergence -/

private lemma tendsto_nat_log_nine : Tendsto (Nat.log 9) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨9 ^ b, fun n hn => Nat.le_log_of_pow_le (by omega) hn⟩

private lemma tendsto_of_pow_tendsto {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {k : ℕ} (hk : 0 < k)
    (h : Tendsto (fun n => (f n) ^ k) atTop atTop) : Tendsto f atTop atTop := by
  rw [tendsto_atTop_atTop] at h ⊢
  intro M
  obtain ⟨N, hN⟩ := h ((max M 0) ^ k)
  refine ⟨N, fun n hn => ?_⟩
  have hfn := hN n hn
  have hle : max M 0 ≤ f n := by
    by_contra hlt
    have hlt : f n < max M 0 := lt_of_not_ge hlt
    have : (f n) ^ k < (max M 0) ^ k := pow_lt_pow_left₀ hlt (hf n) hk.ne'
    linarith
  exact le_trans (le_max_left M 0) hle

private lemma ratio_tendsto :
    Tendsto (fun n : ℕ => (Nat.nth admissible n : ℝ) / Nat.nth Nat.Prime n) atTop atTop := by
  refine tendsto_of_pow_tendsto (fun n => by positivity) (k := 25) (by omega) ?_
  set c : ℝ := (Real.log 2 / (26 * 18)) ^ 26
  set r : ℝ := (10 ^ 25 : ℝ) / (9 ^ 26 : ℝ)
  have hc : 0 < c := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hr : 1 < r := by
    dsimp only [r]
    rw [one_lt_div (by positivity)]
    norm_num
  have hlower : Tendsto (fun n : ℕ => c * r ^ (Nat.log 9 n)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc
      ((tendsto_pow_atTop_atTop_of_one_lt hr).comp tendsto_nat_log_nine)
  refine tendsto_atTop_mono' atTop ?_ hlower
  filter_upwards [eventually_ge_atTop 3] with n hn
  set d := Nat.log 9 n
  have hd_le : 9 ^ d ≤ n := Nat.pow_log_le_self 9 (by omega)
  have hd_lt : n < 9 ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have ha : (10 : ℝ) ^ d ≤ (Nat.nth admissible n : ℝ) := by
    exact_mod_cast pow_ten_le_nth_admissible hd_le
  have ha25 : ((10 ^ 25 : ℝ)) ^ d ≤ (Nat.nth admissible n : ℝ) ^ 25 := by
    calc ((10 ^ 25 : ℝ)) ^ d = ((10 : ℝ) ^ d) ^ 25 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (Nat.nth admissible n : ℝ) ^ 25 := pow_le_pow_left₀ (by positivity) ha 25
  have hn3 : (n : ℝ) + 3 ≤ 18 * (9 : ℝ) ^ d := by
    have h1 : (n : ℝ) < 9 * (9 : ℝ) ^ d := by
      have : n < 9 * 9 ^ d := by simpa [pow_succ'] using hd_lt
      exact_mod_cast this
    have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp25 : (Nat.nth Nat.Prime n : ℝ) ^ 25 ≤
      (26 * 18 / Real.log 2) ^ 26 * ((9 ^ 26 : ℝ)) ^ d := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc (Nat.nth Nat.Prime n : ℝ) ^ 25
        ≤ (26 / Real.log 2) ^ 26 * ((n : ℝ) + 3) ^ 26 := nth_prime_pow_le n
      _ ≤ (26 / Real.log 2) ^ 26 * (18 * (9 : ℝ) ^ d) ^ 26 := by
          gcongr
      _ = (26 * 18 / Real.log 2) ^ 26 * ((9 ^ 26 : ℝ)) ^ d := by
          rw [mul_pow, ← pow_mul, mul_comm d 26, pow_mul]
          ring
  have hppos : (0 : ℝ) < (Nat.nth Nat.Prime n : ℝ) ^ 25 := by
    have : 0 < Nat.nth Nat.Prime n := (Nat.prime_nth_prime n).pos
    positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_pow (Nat.nth admissible n : ℝ), le_div_iff₀ hppos]
  calc c * r ^ d * (Nat.nth Nat.Prime n : ℝ) ^ 25
      ≤ c * r ^ d * ((26 * 18 / Real.log 2) ^ 26 * ((9 ^ 26 : ℝ)) ^ d) := by gcongr
    _ = ((10 ^ 25 : ℝ)) ^ d := by
        dsimp only [c, r]
        rw [div_pow, div_pow, div_pow]
        field_simp
    _ ≤ (Nat.nth admissible n : ℝ) ^ 25 := ha25

end OMA_A382237_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a382237.main :=
  ⟨OMA_A382237_Proof.infinite_admissible, OMA_A382237_Proof.ratio_tendsto⟩
