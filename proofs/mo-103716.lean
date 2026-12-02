import OMAStatements.S_mo_103716
import Mathlib

lemma OMA.aux103716_pow (p : ℕ) (hp : 5 ≤ p) : 4 * p ≤ 2 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

lemma OMA.aux103716_N (p : ℕ) (hp : p.Prime) :
    OMA.S_mo_103716.N p 2 * p = 2 ^ p + 2 * ((p : ℝ) - 1) := by
  unfold OMA.S_mo_103716.N
  rw [hp.divisors, Finset.sum_pair (Ne.symm hp.one_lt.ne')]
  simp only [Nat.totient_one, Nat.div_one, Nat.div_self hp.pos, Nat.totient_prime hp, pow_one]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Nat.cast_sub hp.one_le]
  field_simp
  push_cast
  ring

lemma OMA.aux103716_D (n : ℕ) :
    (0 : ℝ) < (2 : ℝ) ^ n / (n.factorial : ℝ) *
      ∏ p ∈ Finset.Icc 1 n, (1 - (2 : ℝ) ^ p) / (1 - (2 : ℝ)) := by
  apply mul_pos (by positivity)
  apply Finset.prod_pos
  intro p hp
  have h1 : 1 ≤ p := (Finset.mem_Icc.1 hp).1
  have : (2 : ℝ) ≤ 2 ^ p := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) h1
  apply div_pos_of_neg_of_neg <;> linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103716.main) := by
  intro h
  have h2 := h 2 le_rfl
  set L : ℕ → ℝ := fun n => ∏ p ∈ Finset.Icc 1 n, OMA.S_mo_103716.N p 2 with hL
  set D : ℕ → ℝ := fun n => (2 : ℝ) ^ n / (n.factorial : ℝ) *
      ∏ p ∈ Finset.Icc 1 n, (1 - (2 : ℝ) ^ p) / (1 - (2 : ℝ)) with hD
  have hLs : ∀ n, L (n + 1) = L n * OMA.S_mo_103716.N (n + 1) 2 := by
    intro n; simp only [hL]; rw [Finset.prod_Icc_succ_top (by omega)]
  have hDs : ∀ n, D (n + 1) = D n * (2 * (2 ^ (n + 1) - 1) / ((n : ℝ) + 1)) := by
    intro n; simp only [hD]; rw [Finset.prod_Icc_succ_top (by omega), Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hDp : ∀ n, 0 < D n := fun n => OMA.aux103716_D n
  have hr : Filter.Tendsto (fun n => L n / D n) Filter.atTop (nhds 1) := h2
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hr (1 / 10) (by norm_num)
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + 5)
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have a1 := hM n (by omega)
  have a2 := hM (n + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at a1 a2
  have hN := OMA.aux103716_N (n + 1) hp
  have hpow := OMA.aux103716_pow (n + 1) (by omega)
  have hpowR : (4 : ℝ) * ((n : ℝ) + 1) ≤ 2 ^ (n + 1) := by exact_mod_cast hpow
  have hDn := hDp n
  have e : L (n + 1) / D (n + 1) = L n / D n *
      (OMA.S_mo_103716.N (n + 1) 2 * ((n : ℝ) + 1) / (2 * (2 ^ (n + 1) - 1))) := by
    rw [hLs, hDs]
    have : (2 : ℝ) * (2 ^ (n + 1) - 1) ≠ 0 := by nlinarith
    field_simp
  push_cast at hN
  have hf : OMA.S_mo_103716.N (n + 1) 2 * ((n : ℝ) + 1) / (2 * (2 ^ (n + 1) - 1)) ≤ 3 / 4 := by
    rw [hN, div_le_iff₀ (by nlinarith)]
    nlinarith
  have hf0 : 0 ≤ OMA.S_mo_103716.N (n + 1) 2 * ((n : ℝ) + 1) / (2 * (2 ^ (n + 1) - 1)) := by
    rw [hN]; apply div_nonneg <;> nlinarith
  rw [e] at a2
  nlinarith
