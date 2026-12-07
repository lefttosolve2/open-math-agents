import OMAReductions.R_Erdos955_erdos_955_R1_H2_R1

-- Step Erdos955.erdos_955.R1.H2.R1.H1: hypothesis H1 of reduction Erdos955.erdos_955.R1.H2.R1
-- Credit: @tushargupta-hy
-- A composite x has the proper divisor x / minFac x ≥ √x, so s(x)^3 ≤ N forces
-- x^3 ≤ N^2 and x < N/(4m) + 1 once N ≥ 64 m^3 + 4m. The primes are handled by
-- Chebyshev's bound π(N) ≤ (log 4 + 1) N / log N (Chebyshev.eventually_primeCounting_le).

open Filter Real

namespace Erdos955Small

lemma cube_le_of_not_prime {x N : ℕ} (hx : 2 ≤ x) (hp : ¬ x.Prime)
    (hs : (∑ d ∈ x.properDivisors, d) ^ 3 ≤ N) : x ^ 3 ≤ N ^ 2 := by
  set p := x.minFac
  have hp2 : 2 ≤ p := (Nat.minFac_prime (by omega)).two_le
  have hpd : p ∣ x := Nat.minFac_dvd x
  set d := x / p
  have hxd : x = p * d := (Nat.mul_div_cancel' hpd).symm
  have hsq : p ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hp
  have hpd' : p ≤ d := by
    rw [hxd, pow_two] at hsq
    exact Nat.le_of_mul_le_mul_left hsq (by omega)
  have hdmem : d ∈ x.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨Nat.div_dvd_of_dvd hpd, ?_⟩
    rw [hxd]
    have : 0 < d := by omega
    nlinarith
  have hds : d ≤ ∑ e ∈ x.properDivisors, e :=
    Finset.single_le_sum (f := fun e => e) (fun _ _ => Nat.zero_le _) hdmem
  have hxdd : x ≤ d * d := by rw [hxd]; exact Nat.mul_le_mul_right d hpd'
  have h1 : d ^ 3 ≤ N := (Nat.pow_le_pow_left hds 3).trans hs
  calc x ^ 3 ≤ (d * d) ^ 3 := Nat.pow_le_pow_left hxdd 3
    _ = (d ^ 3) ^ 2 := by ring
    _ ≤ N ^ 2 := Nat.pow_le_pow_left h1 2

lemma primes_small (m : ℕ) (hm : 1 ≤ m) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 * (m * ((Finset.range N).filter Nat.Prime).card) ≤ N := by
  have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have hlog : ∀ᶠ x : ℝ in atTop, 2 * m * (log 4 + 1) ≤ log x :=
    tendsto_log_atTop.eventually_ge_atTop _
  have hpos : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  have hall := (hcheb.and (hlog.and hpos))
  have hnat := tendsto_natCast_atTop_atTop.eventually hall
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hnat
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN₁ N hN
  rw [Nat.floor_natCast] at h1
  have hlogpos : 0 < log (N : ℝ) := log_pos h3
  have hcard : ((Finset.range N).filter Nat.Prime).card ≤ Nat.primeCounting N := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hx.2⟩
  have key : (2 * (m * Nat.primeCounting N) : ℝ) ≤ N := by
    have hA : (2 * m : ℝ) * ((log 4 + 1) * N / log N) ≤ N := by
      rw [mul_div_assoc', div_le_iff₀ hlogpos]
      have hN0 : (0 : ℝ) ≤ N := by positivity
      nlinarith
    have hm0 : (0 : ℝ) ≤ 2 * m := by positivity
    calc (2 * (m * Nat.primeCounting N) : ℝ) = (2 * m) * Nat.primeCounting N := by ring
      _ ≤ (2 * m) * ((log 4 + 1) * N / log N) := mul_le_mul_of_nonneg_left h1 hm0
      _ ≤ N := hA
  have key' : 2 * (m * Nat.primeCounting N) ≤ N := by exact_mod_cast key
  calc 2 * (m * ((Finset.range N).filter Nat.Prime).card) ≤ 2 * (m * Nat.primeCounting N) := by
        gcongr
    _ ≤ N := key'

open scoped Classical in
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  m * ((Finset.range N).filter (fun x => x.Prime ∨ (∑ d ∈ x.properDivisors, d)^3 ≤ N)).card ≤ N := by
  intro m hm
  obtain ⟨N₁, hN₁⟩ := primes_small m hm
  refine ⟨max N₁ (64 * m ^ 3 + 4 * m), fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_of_max_le_left hN
  have hN2 : 64 * m ^ 3 + 4 * m ≤ N := le_of_max_le_right hN
  set K := N / (4 * m) + 1 with hK
  have hKcube : N ^ 2 < K ^ 3 := by
    have hlt : N < 4 * m * K := by rw [hK]; exact Nat.lt_mul_div_succ N (by omega)
    have hm3 : (4 * m) ^ 3 ≤ N := by nlinarith
    have hNpos : 0 < N := by omega
    have h1 : N ^ 3 < (4 * m * K) ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
    have h2 : (4 * m * K) ^ 3 = (4 * m) ^ 3 * K ^ 3 := by ring
    have h3 : (4 * m) ^ 3 * K ^ 3 ≤ N * K ^ 3 := Nat.mul_le_mul_right _ hm3
    have h4 : N * N ^ 2 < N * K ^ 3 := by
      calc N * N ^ 2 = N ^ 3 := by ring
        _ < _ := by rw [← h2] at h3; exact lt_of_lt_of_le h1 h3
    exact Nat.lt_of_mul_lt_mul_left h4
  have hsub : (Finset.range N).filter (fun x => x.Prime ∨ (∑ d ∈ x.properDivisors, d)^3 ≤ N) ⊆
      (Finset.range N).filter Nat.Prime ∪ Finset.range K := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxN, hP | hS⟩ := hx
    · exact Finset.mem_union_left _ (by simp [hxN, hP])
    · by_cases hpr : x.Prime
      · exact Finset.mem_union_left _ (by simp [hxN, hpr])
      · apply Finset.mem_union_right
        rw [Finset.mem_range]
        by_cases hx2 : x < 2
        · have : 1 ≤ N / (4 * m) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          omega
        · have hc := cube_le_of_not_prime (by omega) hpr hS
          exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp (lt_of_le_of_lt hc hKcube)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hcard
  have hp := hN₁ N hN1
  have hdiv : 4 * (m * (N / (4 * m))) ≤ N := by
    have := Nat.div_mul_le_self N (4 * m)
    calc 4 * (m * (N / (4 * m))) = N / (4 * m) * (4 * m) := by ring
      _ ≤ N := this
  have hmK : m * K = m * (N / (4 * m)) + m := by rw [hK]; ring
  calc m * ((Finset.range N).filter _).card
      ≤ m * (((Finset.range N).filter Nat.Prime).card + K) := Nat.mul_le_mul_left m hcard
    _ = m * ((Finset.range N).filter Nat.Prime).card + m * K := by ring
    _ ≤ N := by omega

end Erdos955Small

theorem OMA.solution : OMA.R_Erdos955_erdos_955_R1_H2_R1.H1 :=
  Erdos955Small.main
