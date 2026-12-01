import OMAStatements.S_mo_103716
import Mathlib

open Filter Topology

namespace X103716

/-- the necklace sum in ℕ -/
def S (m : ℕ) : ℕ := ∑ d ∈ m.divisors, Nat.totient d * 2 ^ (m / d)

lemma S_le (m : ℕ) (hm : 1 ≤ m) : S m ≤ 2 ^ m + m * (m * 2 ^ (m / 2)) := by
  unfold S
  have h1 : (1 : ℕ) ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h1]
  simp only [Nat.totient_one, Nat.div_one, one_mul]
  gcongr
  calc ∑ d ∈ m.divisors.erase 1, Nat.totient d * 2 ^ (m / d)
      ≤ ∑ _d ∈ m.divisors.erase 1, m * 2 ^ (m / 2) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 : d ≠ 1 := Finset.ne_of_mem_erase hd
        have hdm : d ∈ m.divisors := Finset.mem_of_mem_erase hd
        have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hdm
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hdm
        have hd2 : 2 ≤ d := by omega
        have hle : d ≤ m := Nat.divisor_le hdm
        apply Nat.mul_le_mul
        · exact (Nat.totient_le d).trans hle
        · exact Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_left hd2 (by norm_num))
    _ = (m.divisors.erase 1).card * (m * 2 ^ (m / 2)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ m * (m * 2 ^ (m / 2)) := by
        apply Nat.mul_le_mul_right
        exact (Finset.card_erase_le).trans (Nat.card_divisors_le_self m)

lemma grow (k : ℕ) (hk : 10 ≤ k) : 2 * ((2 * k + 1) * (2 * k + 1)) * 2 ^ k + 3 ≤ 2 ^ (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have e1 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    rw [e1, e2]
    have h : (2 * (k + 1) + 1) * (2 * (k + 1) + 1) ≤ 2 * ((2 * k + 1) * (2 * k + 1)) := by nlinarith
    have h' := Nat.mul_le_mul_right (2 ^ k) h
    nlinarith

lemma key (m : ℕ) (hm : 20 ≤ m) : 2 * S m + 3 ≤ 3 * 2 ^ m := by
  have hS := S_le m (by omega)
  set k := m / 2 with hk
  have hk10 : 10 ≤ k := by omega
  have hmk : m ≤ 2 * k + 1 := by omega
  have h2k : 2 ^ (2 * k) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hg := grow k hk10
  have hmm : m * m ≤ (2 * k + 1) * (2 * k + 1) := Nat.mul_le_mul hmk hmk
  have : m * (m * 2 ^ k) ≤ (2 * k + 1) * (2 * k + 1) * 2 ^ k := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hmm
  have e : 2 * ((2 * k + 1) * (2 * k + 1)) * 2 ^ k = 2 * ((2 * k + 1) * (2 * k + 1) * 2 ^ k) := by ring
  rw [e] at hg
  omega

lemma N_two (m : ℕ) (hm : 1 ≤ m) : OMA.S_mo_103716.N m 2 * (m : ℝ) = (S m : ℝ) := by
  unfold OMA.S_mo_103716.N S
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  push_cast
  field_simp

lemma N_pos (m : ℕ) (hm : 1 ≤ m) : 0 < OMA.S_mo_103716.N m 2 := by
  have h := N_two m hm
  have hS : 0 < S m := by
    unfold S
    apply Finset.sum_pos'
    · intro i _; positivity
    · exact ⟨1, Nat.one_mem_divisors.mpr (by omega), by simp⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  by_contra hc
  push_neg at hc
  have : OMA.S_mo_103716.N m 2 * (m : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hmpos.le
  have : (0 : ℝ) < S m := by exact_mod_cast hS
  linarith

end X103716

open X103716 in

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103716.main) := by
  intro h
  have hT := h 2 le_rfl
  set L : ℕ → ℝ := fun n => ∏ p ∈ Finset.Icc 1 n, OMA.S_mo_103716.N p 2 with hL
  set P : ℕ → ℝ := fun n => ∏ p ∈ Finset.Icc 1 n, (1 - ((2:ℕ):ℝ) ^ p) / (1 - ((2:ℕ):ℝ)) with hP
  set r : ℕ → ℝ := fun n => L n / (((2:ℕ):ℝ) ^ n / (n.factorial : ℝ) * P n) with hr
  have hfac : ∀ p : ℕ, (1 - ((2:ℕ):ℝ) ^ p) / (1 - ((2:ℕ):ℝ)) = (2:ℝ) ^ p - 1 := by
    intro p; push_cast; ring
  have hPpos : ∀ n, 0 < P n := by
    intro n
    simp only [hP, hfac]
    apply Finset.prod_pos
    intro p hp
    have : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have : (2:ℝ) ≤ 2 ^ p := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) this
    linarith
  have hLpos : ∀ n, 0 < L n := by
    intro n
    apply Finset.prod_pos
    intro p hp
    exact N_pos p (Finset.mem_Icc.mp hp).1
  have hrpos : ∀ n, 0 < r n := by
    intro n
    simp only [hr]
    have := hPpos n; have := hLpos n
    positivity
  have hstep : ∀ n, r (n + 1) = r n * (OMA.S_mo_103716.N (n + 1) 2 * ((n:ℝ) + 1) / (2 * ((2:ℝ) ^ (n + 1) - 1))) := by
    intro n
    have hPs : P (n + 1) = P n * ((2:ℝ) ^ (n + 1) - 1) := by
      simp only [hP]
      rw [Finset.prod_Icc_succ_top (by omega), hfac]
    have hLs : L (n + 1) = L n * OMA.S_mo_103716.N (n + 1) 2 := by
      simp only [hL]
      rw [Finset.prod_Icc_succ_top (by omega)]
    have h2 : (2:ℝ) ^ (n + 1) - 1 ≠ 0 := by
      have : (2:ℝ) ≤ 2 ^ (n + 1) := by
        calc (2:ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hPn := (hPpos n).ne'
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    simp only [hr]
    rw [hPs, hLs, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hq : ∀ n, 20 ≤ n + 1 → OMA.S_mo_103716.N (n + 1) 2 * ((n:ℝ) + 1) / (2 * ((2:ℝ) ^ (n + 1) - 1)) ≤ 3 / 4 := by
    intro n hn
    have hN := N_two (n + 1) (by omega)
    push_cast at hN
    rw [hN]
    have hk := key (n + 1) hn
    have hk' : 2 * (S (n + 1) : ℝ) + 3 ≤ 3 * (2:ℝ) ^ (n + 1) := by exact_mod_cast hk
    have hpos : (0:ℝ) < 2 * ((2:ℝ) ^ (n + 1) - 1) := by
      have : (2:ℝ) ≤ 2 ^ (n + 1) := by
        calc (2:ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [div_le_iff₀ hpos]
    linarith
  have hT' : Tendsto r atTop (𝓝 1) := hT
  have hT1 : Tendsto (fun n => r (n + 1)) atTop (𝓝 1) := hT'.comp (tendsto_add_atTop_nat 1)
  have hT2 : Tendsto (fun n => (3 / 4 : ℝ) * r n) atTop (𝓝 ((3 / 4 : ℝ) * 1)) := hT'.const_mul _
  have hle : (1 : ℝ) ≤ 3 / 4 * 1 := by
    apply le_of_tendsto_of_tendsto hT1 hT2
    filter_upwards [eventually_ge_atTop 19] with n hn
    rw [hstep n]
    have := hq n (by omega)
    have := hrpos n
    nlinarith
  norm_num at hle
