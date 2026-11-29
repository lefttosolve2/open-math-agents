import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Arithmetic-progression parametrization, prime-square elimination, and carry decoupling

Parametrizing `n = B!^(k+1) * (u + 1) - 1` (`B ≥ 2k`, `k ≥ 5`), we prove unconditionally:
1. Small and medium primes `p ≤ B`: all three clauses of `Erdos396...R3.H2` hold automatically.
2. Prime-square exception bound: for `4 * C * (k + 1) ≤ B` and sufficiently large `T`, at most
   `T / C` values `u < T` have some prime `p > B` with `p ^ 2 ∣ n - i` (`i ≤ k`).
3. Mid-high prime window: any simple prime factor `p` of `n - i` with `n - i < p ^ 2 ≤ 2(n - i)`
   satisfies `p ∣ Nat.centralBinom ((n - i) / p)`.
4. Kummer carry witness: a single carry `p ^ j ≤ 2 * (q % p ^ j)` (`1 ≤ j`) gives
   `1 ≤ (Nat.centralBinom q).factorization p`.

This reduces the open core to two `centralBinom`-free and `factorization`-free statements:
- `H1`: positive lower density of consecutive `sqrt(2m)`-smooth tuples along the AP, and
- `H2`: positive survival ratio of base-`p` carry witnesses for moderate primes `B < p ≤ sqrt(n - i)`.

-- Credit: @AndreaCicca, building on @dogaozden and @scott-cmd11
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R3_H2_R1

open Finset
open scoped Classical

private lemma k_succ_le_param_n {k B u : ℕ} (hk : 5 ≤ k) (hB : 2 * k ≤ B) :
    k + 1 ≤ B.factorial ^ (k + 1) * (u + 1) - 1 := by
  have hfac_ge : B ≤ B.factorial := Nat.self_le_factorial B
  have hpow_ge : B.factorial ^ 2 ≤ B.factorial ^ (k + 1) :=
    Nat.pow_le_pow_right (Nat.factorial_pos B) (by omega)
  have hsq : k + 2 ≤ B.factorial ^ 2 := by nlinarith
  have hmul : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

private lemma not_dvd_sub_of_dvd_succ {n i p : ℕ} (hi : i < n)
    (hdvd : p ∣ n + 1) (hlt : i + 1 < p) : ¬ p ∣ n - i := by
  intro hsub
  have heq : (n - i) + (i + 1) = n + 1 := by omega
  have hi1 : p ∣ i + 1 := (Nat.dvd_add_right hsub).mp (heq ▸ hdvd)
  exact Nat.not_dvd_of_pos_of_lt (by omega) hlt hi1

private lemma fac_eq_one_of_dvd_not_sq {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hdvd : p ∣ m) (hnsq : ¬ p ^ 2 ∣ m) : m.factorization p = 1 := by
  have hpos : 0 < m.factorization p := hp.factorization_pos_of_dvd hm hdvd
  have hle : m.factorization p ≤ 1 := by
    by_contra hgt
    exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr (by omega))
  omega

private lemma centralBinom_dvd_of_mid_range {m p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ m) (hlt : m < p ^ 2) (hle : p ^ 2 ≤ 2 * m) :
    1 ≤ (Nat.centralBinom (m / p)).factorization p := by
  set q := m / p
  have hm_eq : p * q = m := Nat.mul_div_cancel' hdvd
  have hqp : q < p := by
    have : p * q < p * p := by rw [hm_eq, ← sq]; exact hlt
    exact Nat.lt_of_mul_lt_mul_left this
  have hp2q : p ≤ 2 * q := by
    have : p * p ≤ p * (2 * q) := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ 2 * m := hle
        _ = 2 * (p * q) := by rw [hm_eq]
        _ = p * (2 * q) := by ring
    exact Nat.le_of_mul_le_mul_left this hp.pos
  have hbin : Nat.centralBinom q * q.factorial * q.factorial = (2 * q).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    simpa [two_mul, mul_assoc] using Nat.choose_mul_factorial_mul_factorial (by omega : q ≤ 2 * q)
  have hpdvd2q : p ∣ (2 * q).factorial := hp.dvd_factorial.mpr hp2q
  have hpndvdq : ¬ p ∣ q.factorial := by
    rw [hp.dvd_factorial]
    omega
  have hpdvd_prod : p ∣ Nat.centralBinom q * (q.factorial * q.factorial) := by
    rw [← mul_assoc, hbin]
    exact hpdvd2q
  have hpndvd_sq : ¬ p ∣ q.factorial * q.factorial := by
    intro hd
    rcases hp.dvd_mul.mp hd with h | h <;> exact hpndvdq h
  have hp_cb : p ∣ Nat.centralBinom q := (hp.dvd_mul.mp hpdvd_prod).resolve_right hpndvd_sq
  exact hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) hp_cb

private lemma kummer_carry_witness {p q j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (q % p ^ j)) :
    1 ≤ (Nat.centralBinom q).factorization p := by
  have hmod_le : q % p ^ j ≤ q := Nat.mod_le q (p ^ j)
  have hpj_le : p ^ j ≤ q + q := by omega
  have hj_le : j ≤ Nat.log p (q + q) := Nat.le_log_of_pow_le hp.one_lt hpj_le
  have hcb : (Nat.centralBinom q).factorization p =
      ((Finset.Ico 1 (Nat.log p (q + q) + 1)).filter
        (fun j' => p ^ j' ≤ q % p ^ j' + q % p ^ j')).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' (n := q) (k := q) (b := Nat.log p (q + q) + 1) hp (by omega)
  rw [hcb]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩

private lemma sum_inv_sq_ico_le {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    ∑ m ∈ Finset.Ico (B + 1) (B + n + 1), (1 : ℚ) / (m : ℚ) ^ 2 ≤
      1 / (B : ℚ) - 1 / ((B + n : ℕ) : ℚ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [show B + (n + 1) + 1 = (B + n + 1) + 1 by omega]
    rw [Finset.sum_Ico_succ_top (by omega : B + 1 ≤ B + n + 1)]
    set a : ℚ := ((B + n : ℕ) : ℚ)
    have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast (by omega : 1 ≤ B + n)
    have ha1 : ((B + (n + 1) : ℕ) : ℚ) = a + 1 := by dsimp [a]; push_cast; ring
    have hstep : (1 : ℚ) / ((B + n + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / a - 1 / (a + 1) := by
      have hc : ((B + n + 1 : ℕ) : ℚ) = a + 1 := by dsimp [a]; push_cast; ring
      rw [hc, div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [ha1]
    linarith

private lemma sum_inv_sq_icc_le {B M : ℕ} (hB : 1 ≤ B) :
    ∑ m ∈ Finset.Icc (B + 1) M, (1 : ℚ) / (m : ℚ) ^ 2 ≤ 1 / (B : ℚ) := by
  by_cases hM : B ≤ M
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hM
    have h_eq : Finset.Icc (B + 1) (B + n) = Finset.Ico (B + 1) (B + n + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [h_eq]
    have h := sum_inv_sq_ico_le hB n
    have hpos : (0 : ℚ) ≤ 1 / ((B + n : ℕ) : ℚ) := by positivity
    linarith
  · have hemp : Finset.Icc (B + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

private lemma prime_square_density_bound {k C B T : ℕ} (hk : 5 ≤ k) (hC : 2 ≤ C)
    (hB : max (4 * C * (k + 1)) (2 * k) ≤ B)
    (hT : (4 * C * (k + 1)) ^ 2 * B.factorial ^ (k + 1) ≤ T) :
    C * ((Finset.range T).filter (fun u =>
      let n := B.factorial ^ (k + 1) * (u + 1) - 1
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T := by
  set A := B.factorial ^ (k + 1)
  set M := Nat.sqrt (A * T)
  have hB_lin : 4 * C * (k + 1) ≤ B := le_trans (le_max_left _ _) hB
  have hB2k : 2 * k ≤ B := le_trans (le_max_right _ _) hB
  have hA_pos : 0 < A := pow_pos (Nat.factorial_pos B) _
  let piece : ℕ → ℕ → Finset ℕ := fun i p =>
    (Finset.range T).filter (fun u => p ^ 2 ∣ A * (u + 1) - 1 - i)
  let primes := (Finset.Icc (B + 1) M).filter Nat.Prime
  let Bad := (Finset.range T).filter (fun u =>
    let n := A * (u + 1) - 1
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)
  have hsub : Bad ⊆ (Finset.range (k + 1)).biUnion (fun i => primes.biUnion (fun p => piece i p)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu with ⟨huT, i, hik, p, hp, hBp, hdvd⟩
    have hu_lt : u < T := Finset.mem_range.mp huT
    have hn_ge : k + 1 ≤ A * (u + 1) - 1 := k_succ_le_param_n hk hB2k
    have hmi_pos : 0 < A * (u + 1) - 1 - i := by omega
    have hmi_le : A * (u + 1) - 1 - i ≤ A * T := by
      have : A * (u + 1) ≤ A * T := Nat.mul_le_mul_left A (by omega)
      omega
    have hp2_le : p ^ 2 ≤ A * T := (Nat.le_of_dvd hmi_pos hdvd).trans hmi_le
    have hp_le_M : p ≤ M := Nat.le_sqrt.mpr (by rw [← sq]; exact hp2_le)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hBp, hp_le_M⟩, hp⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨huT, hdvd⟩
  have hpiece_card : ∀ i ≤ k, ∀ p ∈ primes, (piece i p).card ≤ T / p ^ 2 + 1 := by
    intro i hik p hp_mem
    have hp_icc := (Finset.mem_filter.mp hp_mem).1
    have hp : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hBp : B + 1 ≤ p := (Finset.mem_Icc.mp hp_icc).1
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hndvd_fac : ¬ p ∣ B.factorial := by
      rw [hp.dvd_factorial]
      omega
    have hcop : Nat.Coprime (p ^ 2) A :=
      ((hp.coprime_iff_not_dvd.mpr hndvd_fac).pow_left 2).pow_right (k + 1)
    have himg : (piece i p).image (fun u => u / p ^ 2) ⊆ Finset.range (T / p ^ 2 + 1) := by
      intro q hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      have hu_lt : u < T := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu_lt.le))
    have hinj : Set.InjOn (fun u => u / p ^ 2) (piece i p : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hdiv_step : ∀ a b : ℕ, a ∈ piece i p → b ∈ piece i p →
          a ≤ b → a / p ^ 2 = b / p ^ 2 → a = b := by
        intro a b ha hb hab hqeq
        have ha_dvd : p ^ 2 ∣ A * (a + 1) - 1 - i := (Finset.mem_filter.mp ha).2
        have hb_dvd : p ^ 2 ∣ A * (b + 1) - 1 - i := (Finset.mem_filter.mp hb).2
        have hka : k + 1 ≤ A * (a + 1) - 1 := k_succ_le_param_n hk hB2k
        have hsum_A : A * (a + 1) + A * (b - a) = A * (b + 1) := by
          rw [← mul_add, show (a + 1) + (b - a) = b + 1 by omega]
        have hsum_m : (A * (a + 1) - 1 - i) + A * (b - a) = A * (b + 1) - 1 - i := by
          have : i ≤ k := ‹i ≤ k›
          omega
        have hdvd_mul : p ^ 2 ∣ A * (b - a) := (Nat.dvd_add_iff_right ha_dvd).mpr (hsum_m ▸ hb_dvd)
        have hdvd_diff : p ^ 2 ∣ b - a := hcop.dvd_of_dvd_mul_left hdvd_mul
        have hlt_diff : b - a < p ^ 2 := by
          have hle1 : p ^ 2 * (a / p ^ 2) ≤ a := by
            rw [mul_comm]
            exact Nat.div_mul_le_self a (p ^ 2)
          have hlt2 : b < p ^ 2 * (a / p ^ 2) + p ^ 2 := by
            have hb_eq : p ^ 2 * (b / p ^ 2) + b % p ^ 2 = b := Nat.div_add_mod b (p ^ 2)
            have hm2 : b % p ^ 2 < p ^ 2 := Nat.mod_lt b hp2_pos
            calc b = p ^ 2 * (b / p ^ 2) + b % p ^ 2 := hb_eq.symm
              _ < p ^ 2 * (b / p ^ 2) + p ^ 2 := Nat.add_lt_add_left hm2 _
              _ = p ^ 2 * (a / p ^ 2) + p ^ 2 := by rw [hqeq]
          omega
        have hdiff0 : b - a = 0 := by
          by_contra hnz
          have := Nat.le_of_dvd (by omega) hdvd_diff
          omega
        omega
      rcases le_total u₁ u₂ with hle | hle
      · exact hdiv_step u₁ u₂ hu₁ hu₂ hle heq
      · exact (hdiv_step u₂ u₁ hu₂ hu₁ hle heq.symm).symm
    calc (piece i p).card
        = ((piece i p).image (fun u => u / p ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (T / p ^ 2 + 1)).card := Finset.card_le_card himg
      _ = T / p ^ 2 + 1 := Finset.card_range _
  have hinner : ∀ i ∈ Finset.range (k + 1),
      (primes.biUnion (fun p => piece i p)).card ≤ (∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2) + M := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc (primes.biUnion (fun p => piece i p)).card
        ≤ ∑ p ∈ primes, (piece i p).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ primes, (T / p ^ 2 + 1) :=
          Finset.sum_le_sum (fun p hp => hpiece_card i hik p hp)
      _ ≤ ∑ m ∈ Finset.Icc (B + 1) M, (T / m ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = (∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2) + (Finset.Icc (B + 1) M).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ (∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2) + M := by
          rw [Nat.card_Icc]
          exact Nat.add_le_add_left (by omega) _
  have hBad_nat : Bad.card ≤ (k + 1) * ((∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2) + M) := by
    calc Bad.card
        ≤ ((Finset.range (k + 1)).biUnion (fun i => primes.biUnion (fun p => piece i p))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i ∈ Finset.range (k + 1), (primes.biUnion (fun p => piece i p)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (k + 1), ((∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2) + M) :=
          Finset.sum_le_sum hinner
      _ = (k + 1) * ((∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2) + M) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum_q : ((∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
    push_cast
    calc ∑ m ∈ Finset.Icc (B + 1) M, ((T / m ^ 2 : ℕ) : ℚ)
        ≤ ∑ m ∈ Finset.Icc (B + 1) M, (T : ℚ) * ((1 : ℚ) / (m : ℚ) ^ 2) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm0 : 0 < m := by
            have := (Finset.mem_Icc.mp hm).1
            omega
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self T (m ^ 2)
      _ = (T : ℚ) * ∑ m ∈ Finset.Icc (B + 1) M, (1 : ℚ) / (m : ℚ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (T : ℚ) * (1 / (B : ℚ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_icc_le (by omega)) (by positivity)
      _ = (T : ℚ) / (B : ℚ) := by rw [mul_one_div]
  have hB_q : (4 : ℚ) * (C : ℚ) * ((k + 1 : ℕ) : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB_lin
  have hB_pos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast (by omega : 0 < B)
  have hpart1 : (C : ℚ) * ((k + 1 : ℕ) : ℚ) * ((T : ℚ) / (B : ℚ)) ≤ (T : ℚ) / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hB_pos (by norm_num)]
    nlinarith
  have hM_sq : (M : ℕ) ^ 2 ≤ A * T := by
    rw [sq]
    exact Nat.sqrt_le (A * T)
  have hMT_sq : ((4 * C * (k + 1) * M : ℕ) : ℚ) ^ 2 ≤ (T : ℚ) ^ 2 := by
    have hnat : (4 * C * (k + 1) * M) ^ 2 ≤ T ^ 2 := by
      calc (4 * C * (k + 1) * M) ^ 2
          = (4 * C * (k + 1)) ^ 2 * M ^ 2 := by ring
        _ ≤ (4 * C * (k + 1)) ^ 2 * (A * T) := Nat.mul_le_mul_left _ hM_sq
        _ = ((4 * C * (k + 1)) ^ 2 * A) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right T hT
        _ = T ^ 2 := (sq T).symm
    exact_mod_cast hnat
  have hMT : (4 : ℚ) * (C : ℚ) * ((k + 1 : ℕ) : ℚ) * (M : ℚ) ≤ (T : ℚ) := by
    have h1 : (0 : ℚ) ≤ (4 : ℚ) * (C : ℚ) * ((k + 1 : ℕ) : ℚ) * (M : ℚ) := by positivity
    have h2 : (0 : ℚ) ≤ (T : ℚ) := by positivity
    nlinarith [show ((4 * C * (k + 1) * M : ℕ) : ℚ) = (4 : ℚ) * (C : ℚ) * ((k + 1 : ℕ) : ℚ) * (M : ℚ) by push_cast; ring]
  have hpart2 : (C : ℚ) * ((k + 1 : ℕ) : ℚ) * (M : ℚ) ≤ (T : ℚ) / 4 := by linarith
  have hBad_q : ((C * Bad.card : ℕ) : ℚ) ≤ (T : ℚ) := by
    have hbn : ((C * Bad.card : ℕ) : ℚ) ≤
        (C : ℚ) * ((k + 1 : ℕ) : ℚ) * (((∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2 : ℕ) : ℚ) + (M : ℚ)) := by
      exact_mod_cast (by
        calc C * Bad.card
            ≤ C * ((k + 1) * ((∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2) + M)) :=
              Nat.mul_le_mul_left C hBad_nat
          _ = C * (k + 1) * ((∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2) + M) := by ring)
    have hstep1 : ((∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2 : ℕ) : ℚ) + (M : ℚ) ≤
        (T : ℚ) / (B : ℚ) + (M : ℚ) := by linarith [hsum_q]
    have hcoeff_nn : (0 : ℚ) ≤ (C : ℚ) * ((k + 1 : ℕ) : ℚ) := by positivity
    have hstep2 : (C : ℚ) * ((k + 1 : ℕ) : ℚ) *
        (((∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2 : ℕ) : ℚ) + (M : ℚ)) ≤
        (C : ℚ) * ((k + 1 : ℕ) : ℚ) * ((T : ℚ) / (B : ℚ) + (M : ℚ)) :=
      mul_le_mul_of_nonneg_left hstep1 hcoeff_nn
    calc ((C * Bad.card : ℕ) : ℚ)
        ≤ (C : ℚ) * ((k + 1 : ℕ) : ℚ) * (((∑ m ∈ Finset.Icc (B + 1) M, T / m ^ 2 : ℕ) : ℚ) + (M : ℚ)) := hbn
      _ ≤ (C : ℚ) * ((k + 1 : ℕ) : ℚ) * ((T : ℚ) / (B : ℚ) + (M : ℚ)) := hstep2
      _ = (C : ℚ) * ((k + 1 : ℕ) : ℚ) * ((T : ℚ) / (B : ℚ)) + (C : ℚ) * ((k + 1 : ℕ) : ℚ) * (M : ℚ) := by ring
      _ ≤ (T : ℚ) / 4 + (T : ℚ) / 4 := add_le_add hpart1 hpart2
      _ ≤ (T : ℚ) := by linarith [show (0 : ℚ) ≤ (T : ℚ) by positivity]
  exact_mod_cast hBad_q

/-- Positive lower density of consecutive `sqrt(2m)`-smooth tuples along `n = B!^(k+1)*(u+1)-1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (2 * k), ∀ T₀ : ℕ, ∃ T ≥ T₀,
      T < C * ((Finset.range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ 2 * (n - i))).card

/-- Positive survival ratio of base-`p` carry witnesses for moderate primes `B < p ≤ sqrt(n-i)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ D : ℕ, 1 ≤ D ∧
    ∃ B₁ : ℕ, ∀ B ≥ max B₁ (2 * k), ∃ T₁ : ℕ, ∀ T ≥ T₁,
      ((Finset.range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ 2 * (n - i))).card
      ≤ D * ((Finset.range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        (∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ 2 * (n - i)) ∧
        (∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ n - i → p ∣ n - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, hC2, hSmooth⟩ := h1 k hk
  obtain ⟨D, hD1, B₁, hSurv⟩ := h2 k hk
  have hCD2 : 2 ≤ C * D := by nlinarith
  let B₀ := max B₁ (4 * (C * D) * (k + 1))
  obtain ⟨B, hBge, hT⟩ := hSmooth B₀
  have hBB₁ : max B₁ (2 * k) ≤ B := by
    have h1 : B₀ ≤ B := le_trans (le_max_left _ _) hBge
    have h2 : 2 * k ≤ B := le_trans (le_max_right _ _) hBge
    exact max_le (le_trans (le_max_left _ _) h1) h2
  have hBsq : max (4 * (C * D) * (k + 1)) (2 * k) ≤ B := by
    have h1 : B₀ ≤ B := le_trans (le_max_left _ _) hBge
    have h2 : 2 * k ≤ B := le_trans (le_max_right _ _) hBge
    exact max_le (le_trans (le_max_right _ _) h1) h2
  have hB2k : 2 * k ≤ B := le_trans (le_max_right _ _) hBge
  obtain ⟨T₁, hT₁⟩ := hSurv B hBB₁
  let T₀ := max T₁ ((4 * (C * D) * (k + 1)) ^ 2 * B.factorial ^ (k + 1))
  obtain ⟨T, hTge, hSmoothCard⟩ := hT T₀
  let Smooth := (Finset.range T).filter (fun u =>
    let n := B.factorial ^ (k + 1) * (u + 1) - 1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ 2 * (n - i))
  let Good := (Finset.range T).filter (fun u =>
    let n := B.factorial ^ (k + 1) * (u + 1) - 1
    (∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ 2 * (n - i)) ∧
    (∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ n - i → p ∣ n - i →
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)))
  let Bad := (Finset.range T).filter (fun u =>
    let n := B.factorial ^ (k + 1) * (u + 1) - 1
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)
  have hSurvBound : Smooth.card ≤ D * Good.card :=
    hT₁ T (le_trans (le_max_left _ _) hTge)
  have hBadBound : (C * D) * Bad.card ≤ T :=
    prime_square_density_bound hk hCD2 hBsq (le_trans (le_max_right _ _) hTge)
  have hGoodLower : T < (C * D) * Good.card := by
    calc T < C * Smooth.card := hSmoothCard
      _ ≤ C * (D * Good.card) := Nat.mul_le_mul_left C hSurvBound
      _ = (C * D) * Good.card := (Nat.mul_assoc C D _).symm
  have hlt : Bad.card < Good.card := by nlinarith
  have hne : (Good \ Bad).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have := Finset.card_le_card hemp
    omega
  obtain ⟨u, hu⟩ := hne
  rw [Finset.mem_sdiff] at hu
  rcases hu with ⟨huGood, huBad⟩
  have hu_range : u ∈ Finset.range T := (Finset.mem_filter.mp huGood).1
  obtain ⟨huSmooth, huCarry⟩ := (Finset.mem_filter.mp huGood).2
  let A := B.factorial ^ (k + 1)
  let n := A * (u + 1) - 1
  have hkn : k + 1 ≤ n := k_succ_le_param_n hk hB2k
  have hApos : 1 ≤ A * (u + 1) :=
    Nat.mul_pos (pow_pos (Nat.factorial_pos B) _) (by omega)
  have hn1 : n + 1 = A * (u + 1) := by omega
  have hsmall_dvd : ∀ p : ℕ, p.Prime → p ≤ B → p ^ (k + 1) ∣ n + 1 := by
    intro p hp hpB
    rw [hn1]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpB) (k + 1)) (u + 1)
  refine ⟨n, hkn, ?_, ?_, ?_⟩
  · intro p hp hpk
    exact hsmall_dvd p hp (by omega)
  · intro p hp _ hp2k i hik
    have hpB : p ≤ B := by omega
    have hpn1 : p ∣ n + 1 :=
      (dvd_pow_self p (Nat.succ_ne_zero k)).trans (hsmall_dvd p hp hpB)
    have hndvd : ¬ p ∣ n - i := not_dvd_sub_of_dvd_succ (by omega) hpn1 (by omega)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
    exact Nat.zero_le _
  · intro p hp h2kp i hik hpdvd
    by_cases hpB : p ≤ B
    · have hpn1 : p ∣ n + 1 :=
        (dvd_pow_self p (Nat.succ_ne_zero k)).trans (hsmall_dvd p hp hpB)
      exact (not_dvd_sub_of_dvd_succ (by omega) hpn1 (by omega) hpdvd).elim
    · have hBp : B < p := by omega
      have hnsq : ¬ p ^ 2 ∣ n - i := by
        intro hsq
        apply huBad
        exact Finset.mem_filter.mpr ⟨hu_range, i, hik, p, hp, hBp, hsq⟩
      have hfac1 : (n - i).factorization p = 1 :=
        fac_eq_one_of_dvd_not_sq hp (by omega) hpdvd hnsq
      rw [hfac1, pow_one]
      have hle2m : p ^ 2 ≤ 2 * (n - i) := huSmooth i hik p hp hpdvd
      by_cases hp2_le : p ^ 2 ≤ n - i
      · obtain ⟨j, hj1, hcar⟩ := huCarry i hik p hp hBp hp2_le hpdvd
        exact kummer_carry_witness hp hj1 hcar
      · have hltm : n - i < p ^ 2 := by omega
        exact centralBinom_dvd_of_mid_range hp hpdvd hltm hle2m

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R3_H2_R1
