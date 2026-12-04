import OMAReductions.R_Erdos479_erdos_479_R1_H2_R2
import Mathlib

-- Proof of step Erdos479.erdos_479.R1.H2.R2.H1
-- Credit: @Oceanswave

/-!
# Proof of `Erdos479.erdos_479.R1.H2.R2.H1`

Given a seed `L` (`L % 4 = 2`, `L ∣ 2 ^ L + 2`, `L - 1 ∣ 2 ^ L + 1`) and an odd divisor `D` of
`2 ^ (2 * L) + 1`, the recursion `s_{k+1} = 2 ^ s_k + 2` generates a strictly increasing sequence
of seeds with `2 ^ (2 * s_k) + 1 ∣ 2 ^ (2 * s_{k+1}) + 1`, so `D ∣ 2 ^ (2 * s_k) + 1` for every
`k`. For each seed `s = s_k`, writing `2 ^ s + 2 = s * r` with odd `r` gives
`2 ^ (2 * s) = 2 * s * q + 4` with odd `q > 0`. Setting `m = D * (2 ^ (2 * s) + 1)`, we obtain
`m = 5 * D + 2 * s * (D * q)` and `m ∣ (2 ^ (2 * s)) ^ D + 1 ∣ (2 ^ (2 * s)) ^ (D * q) + 1`,
whence `m ∣ 2 ^ m + 2 ^ (5 * D)`, i.e. `2 ^ m ≡ -2 ^ (5 * D) [ZMOD m]`.
-/

namespace Erdos479R1H2R2H1

private lemma int_add_one_dvd_pow_add_one_of_odd (x : ℤ) {r : ℕ} (hr : Odd r) :
    x + 1 ∣ x ^ r + 1 := by
  obtain ⟨k, rfl⟩ := hr
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨x ^ 2 * c - x + 1, ?_⟩
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hexp, pow_add]
    linear_combination x ^ 2 * hc

private lemma nat_add_one_dvd_pow_add_one_of_odd (x : ℕ) {r : ℕ} (hr : Odd r) :
    x + 1 ∣ x ^ r + 1 := by
  refine Int.natCast_dvd_natCast.mp ?_
  push_cast
  exact int_add_one_dvd_pow_add_one_of_odd (x : ℤ) hr

private lemma int_mul_dvd_pow_add_one_of_odd (x : ℤ) {D : ℕ} (hD : Odd D)
    (hdvd : (D : ℤ) ∣ x + 1) : (D : ℤ) * (x + 1) ∣ x ^ D + 1 := by
  obtain ⟨k, rfl⟩ := hD
  have hgeom : ∀ m : ℕ,
      x ^ (2 * m + 1) + 1 = (x + 1) * ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ j * x ^ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
      rw [e1, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, ← ih]
      have hneg1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      have hneg2 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
        rw [pow_succ, hneg1]
        norm_num
      rw [hneg1, hneg2]
      simp only [pow_succ]
      ring
  have hterm : ∀ j : ℕ, ((2 * k + 1 : ℕ) : ℤ) ∣ (-1 : ℤ) ^ j * x ^ j - 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have heq : (-1 : ℤ) ^ (j + 1) * x ^ (j + 1) - 1 =
          ((-1 : ℤ) ^ j * x ^ j - 1) * (-x) - (x + 1) := by
        rw [pow_succ, pow_succ]
        ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_left ih _) hdvd
  have hsum_sub : ((2 * k + 1 : ℕ) : ℤ) ∣
      ∑ j ∈ Finset.range (2 * k + 1), ((-1 : ℤ) ^ j * x ^ j - 1) :=
    Finset.dvd_sum fun j _ => hterm j
  have hsum_eq : ∑ j ∈ Finset.range (2 * k + 1), ((-1 : ℤ) ^ j * x ^ j - 1) =
      (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ j * x ^ j) - ((2 * k + 1 : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsum_dvd : ((2 * k + 1 : ℕ) : ℤ) ∣
      ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ j * x ^ j := by
    rw [hsum_eq] at hsum_sub
    have hadd := dvd_add hsum_sub (dvd_refl ((2 * k + 1 : ℕ) : ℤ))
    rwa [sub_add_cancel] at hadd
  rw [hgeom k, mul_comm ((2 * k + 1 : ℕ) : ℤ) (x + 1)]
  exact mul_dvd_mul_left (x + 1) hsum_dvd

private lemma odd_quot_of_seed {s r : ℕ} (hs4 : s % 4 = 2) (hr : 2 ^ s + 2 = s * r) : Odd r := by
  have h4dvd : 4 ∣ 2 ^ s := by
    have h : 2 ^ 2 ∣ 2 ^ s := pow_dvd_pow 2 (by omega)
    simpa using h
  have hs'4 : (2 ^ s + 2) % 4 = 2 := by
    obtain ⟨u, hu⟩ := h4dvd
    omega
  rw [Nat.odd_iff]
  by_contra hne
  have hre : r % 2 = 0 := by omega
  have h2s : 2 ∣ s := by omega
  have h2r : 2 ∣ r := by omega
  obtain ⟨a, ha⟩ := h2s
  obtain ⟨b, hb⟩ := h2r
  have h4 : 4 ∣ s * r := ⟨a * b, by rw [ha, hb]; ring⟩
  rw [← hr] at h4
  omega

private lemma seed_step {s : ℕ} (hs4 : s % 4 = 2) (hs1 : s ∣ 2 ^ s + 2) (hs2 : s - 1 ∣ 2 ^ s + 1) :
    s < 2 ^ s + 2 ∧
    (2 ^ s + 2) % 4 = 2 ∧
    2 ^ s + 2 ∣ 2 ^ (2 ^ s + 2) + 2 ∧
    (2 ^ s + 2) - 1 ∣ 2 ^ (2 ^ s + 2) + 1 ∧
    2 ^ (2 * s) + 1 ∣ 2 ^ (2 * (2 ^ s + 2)) + 1 := by
  have hlt : s < 2 ^ s + 2 := lt_trans Nat.lt_two_pow_self (by omega)
  have h4dvd : 4 ∣ 2 ^ s := by
    have h : 2 ^ 2 ∣ 2 ^ s := pow_dvd_pow 2 (by omega)
    simpa using h
  have hs'4 : (2 ^ s + 2) % 4 = 2 := by
    obtain ⟨u, hu⟩ := h4dvd
    omega
  obtain ⟨r, hr⟩ := hs1
  have hr_odd : Odd r := odd_quot_of_seed hs4 hr
  have hs'm1 : (2 ^ s + 2) - 1 ∣ 2 ^ (2 ^ s + 2) + 1 := by
    rw [show (2 ^ s + 2) - 1 = 2 ^ s + 1 by omega, hr, pow_mul]
    exact nat_add_one_dvd_pow_add_one_of_odd (2 ^ s) hr_odd
  have hs'dvd : 2 ^ s + 2 ∣ 2 ^ (2 ^ s + 2) + 2 := by
    obtain ⟨t, ht⟩ := hs2
    have ht_odd : Odd t := by
      rw [Nat.odd_iff]
      obtain ⟨u, hu⟩ := h4dvd
      by_contra hne
      have hte : t % 2 = 0 := by omega
      obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero hte
      have heven : 2 ∣ 2 ^ s + 1 := ⟨(s - 1) * b, by rw [ht, hb]; ring⟩
      obtain ⟨c, hc⟩ := heven
      omega
    have h1 : 2 ^ (s - 1) + 1 ∣ 2 ^ (2 ^ s + 1) + 1 := by
      rw [ht, pow_mul]
      exact nat_add_one_dvd_pow_add_one_of_odd (2 ^ (s - 1)) ht_odd
    have h2 : 2 * (2 ^ (s - 1) + 1) = 2 ^ s + 2 := by
      have hsub : s = (s - 1) + 1 := by omega
      conv_rhs => rw [hsub, pow_succ]
      ring
    have h3 : 2 * (2 ^ (2 ^ s + 1) + 1) = 2 ^ (2 ^ s + 2) + 2 := by
      rw [show 2 ^ s + 2 = (2 ^ s + 1) + 1 by omega, pow_succ]
      ring
    rw [← h3, ← h2]
    exact mul_dvd_mul_left 2 h1
  have hchain : 2 ^ (2 * s) + 1 ∣ 2 ^ (2 * (2 ^ s + 2)) + 1 := by
    rw [show 2 * (2 ^ s + 2) = (2 * s) * r by rw [hr]; ring, pow_mul 2 (2 * s) r]
    exact nat_add_one_dvd_pow_add_one_of_odd (2 ^ (2 * s)) hr_odd
  exact ⟨hlt, hs'4, hs'dvd, hs'm1, hchain⟩

private lemma seed_mem {s D : ℕ} (hs4 : s % 4 = 2) (hs1 : s ∣ 2 ^ s + 2)
    (hD1 : D % 2 = 1) (hD2 : D ∣ 2 ^ (2 * s) + 1) :
    let m := D * (2 ^ (2 * s) + 1)
    (2 : ℤ) ^ m ≡ -(2 ^ (5 * D)) [ZMOD (m : ℤ)] := by
  intro m
  obtain ⟨r, hr⟩ := hs1
  have hr_odd : Odd r := odd_quot_of_seed hs4 hr
  obtain ⟨u, hu⟩ : ∃ u, s = 4 * u + 2 := ⟨s / 4, by omega⟩
  let v : ℕ := 2 * u + 1
  have h2s_gt4 : 4 < 2 ^ (2 * s) := by
    calc
      4 < 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : (2 : ℤ) ^ (2 * s) =
      (2 * s : ℤ) * ((v : ℤ) * (r : ℤ) ^ 2 - 2 * (r : ℤ)) + 4 := by
    have h1 : (2 : ℤ) ^ s = (s : ℤ) * (r : ℤ) - 2 := by
      have hcast : ((2 ^ s + 2 : ℕ) : ℤ) = ((s * r : ℕ) : ℤ) := congrArg Nat.cast hr
      push_cast at hcast
      linarith
    have h2 : (2 : ℤ) ^ (2 * s) = ((2 : ℤ) ^ s) ^ 2 := by rw [← pow_mul, mul_comm]
    have h3 : (s : ℤ) = 2 * (v : ℤ) := by dsimp [v]; omega
    rw [h2, h1]
    linear_combination (r : ℤ) ^ 2 * (s : ℤ) * h3
  set qz : ℤ := (v : ℤ) * (r : ℤ) ^ 2 - 2 * (r : ℤ)
  have hqz_pos : 0 < qz := by
    have hgt : (4 : ℤ) < (2 : ℤ) ^ (2 * s) := by exact_mod_cast h2s_gt4
    have hs_pos : (0 : ℤ) < (s : ℤ) := by omega
    nlinarith
  set q : ℕ := qz.toNat
  have hq_cast : (q : ℤ) = qz := Int.toNat_of_nonneg hqz_pos.le
  have hq_odd : Odd q := by
    obtain ⟨k, hk⟩ := hr_odd
    have hqz_odd : qz % 2 = 1 := by
      have heq : qz = 2 * ((u : ℤ) * (2 * (k : ℤ) + 1) ^ 2 +
          2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) - (2 * (k : ℤ) + 1)) + 1 := by
        dsimp [qz, v]
        rw [hk]
        push_cast
        ring
      omega
    rw [← hq_cast] at hqz_odd
    rw [Nat.odd_iff]
    omega
  have h2s_eq : 2 ^ (2 * s) = 2 * s * q + 4 := by
    have hcast : ((2 ^ (2 * s) : ℕ) : ℤ) = ((2 * s * q + 4 : ℕ) : ℤ) := by
      push_cast
      rw [hq_cast]
      exact hsq
    exact_mod_cast hcast
  have hm_eq : m = 5 * D + 2 * s * (D * q) := by
    dsimp [m]
    rw [h2s_eq]
    ring
  have hD_odd : Odd D := Nat.odd_iff.mpr hD1
  have h1 : (D : ℤ) * ((2 : ℤ) ^ (2 * s) + 1) ∣ ((2 : ℤ) ^ (2 * s)) ^ D + 1 :=
    int_mul_dvd_pow_add_one_of_odd ((2 : ℤ) ^ (2 * s)) hD_odd (by exact_mod_cast hD2)
  have h2 : ((2 : ℤ) ^ (2 * s)) ^ D + 1 ∣ (((2 : ℤ) ^ (2 * s)) ^ D) ^ q + 1 :=
    int_add_one_dvd_pow_add_one_of_odd (((2 : ℤ) ^ (2 * s)) ^ D) hq_odd
  have h3 : (m : ℤ) ∣ (2 : ℤ) ^ (2 * s * (D * q)) + 1 := by
    have htrans := h1.trans h2
    rw [← pow_mul, ← pow_mul] at htrans
    have hm_cast : (m : ℤ) = (D : ℤ) * ((2 : ℤ) ^ (2 * s) + 1) := by
      simp [m]
    rw [hm_cast]
    exact htrans
  have h4 : (m : ℤ) ∣ (2 : ℤ) ^ m + (2 : ℤ) ^ (5 * D) := by
    have hmul := dvd_mul_of_dvd_right h3 ((2 : ℤ) ^ (5 * D))
    have heq : (2 : ℤ) ^ (5 * D) * ((2 : ℤ) ^ (2 * s * (D * q)) + 1) =
        (2 : ℤ) ^ m + (2 : ℤ) ^ (5 * D) := by
      rw [mul_add, mul_one, ← pow_add, ← hm_eq]
    rwa [heq] at hmul
  rw [Int.modEq_iff_dvd]
  have hneg : -(2 : ℤ) ^ (5 * D) - (2 : ℤ) ^ m = -((2 : ℤ) ^ m + (2 : ℤ) ^ (5 * D)) := by ring
  rw [hneg]
  exact dvd_neg.mpr h4

end Erdos479R1H2R2H1

theorem OMA.solution : OMA.R_Erdos479_erdos_479_R1_H2_R2.H1 := by
  intro L D hL4 hL1 hL2 hD1 hD2
  let seq : ℕ → ℕ := fun k => (fun s => 2 ^ s + 2)^[k] L
  have hinv : ∀ k : ℕ,
      seq k % 4 = 2 ∧ seq k ∣ 2 ^ seq k + 2 ∧ seq k - 1 ∣ 2 ^ seq k + 1 ∧
      D ∣ 2 ^ (2 * seq k) + 1 := by
    intro k
    induction k with
    | zero => exact ⟨hL4, hL1, hL2, hD2⟩
    | succ k ih =>
      obtain ⟨hs4, hs1, hs2, hDk⟩ := ih
      have hstep := Erdos479R1H2R2H1.seed_step hs4 hs1 hs2
      have hsucc : seq (k + 1) = 2 ^ seq k + 2 := Function.iterate_succ_apply' _ k L
      rw [hsucc]
      exact ⟨hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hDk.trans hstep.2.2.2.2⟩
  have hseq_mono : StrictMono seq := by
    apply strictMono_nat_of_lt_succ
    intro k
    have hsucc : seq (k + 1) = 2 ^ seq k + 2 := Function.iterate_succ_apply' _ k L
    rw [hsucc]
    exact lt_trans Nat.lt_two_pow_self (by omega)
  let f : ℕ → ℕ := fun k => D * (2 ^ (2 * seq k) + 1)
  have hf_mono : StrictMono f := by
    intro a b hab
    have hDpos : 0 < D := by omega
    have hlt : seq a < seq b := hseq_mono hab
    have hpow : 2 ^ (2 * seq a) < 2 ^ (2 * seq b) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    dsimp [f]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hDpos
  refine Set.infinite_of_injective_forall_mem hf_mono.injective fun k => ?_
  obtain ⟨hs4, hs1, _, hDk⟩ := hinv k
  exact Erdos479R1H2R2H1.seed_mem hs4 hs1 hD1 hDk
