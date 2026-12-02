import OMAReductions.R_Erdos943_erdos_943_R1
import Mathlib

/-! # Erdős 943, step `R1.H1`: from a fixed-exponent family to a single `o(1)` error -/

open Filter Finset Set
open AdditiveCombinatorics Nat

namespace E943R1H1

/-- The predicate used by the reduction for "powerful". -/
def P (x : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x

instance decP : DecidablePred P := fun x =>
  decidable_of_iff (∀ p ∈ x.primeFactors, p ^ 2 ∣ x) (by
    constructor
    · intro h p hpp hpx
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · exact h p (Nat.mem_primeFactors.mpr ⟨hpp, hpx, hx⟩)
    · intro h p hp
      obtain ⟨hpp, hpx, hx⟩ := Nat.mem_primeFactors.mp hp
      exact h p hpp hpx)

lemma P_iff (x : ℕ) : P x ↔ Powerful x := by
  unfold P Powerful Nat.Full
  constructor
  · intro h p hp
    exact h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
  · intro h p hpp hpx
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact h p (Nat.mem_primeFactors.mpr ⟨hpp, hpx, hx⟩)

/-- The two counts agree: antidiagonal pairs with both entries powerful, and `x ≤ n` with
both `x` and `n - x` powerful. -/
theorem sumRep_eq_card (n : ℕ) :
    sumRep Powerful n
      = ((Finset.range (n + 1)).filter (fun x => P x ∧ P (n - x))).card := by
  classical
  have hdef : sumRep Powerful n
      = ((antidiagonal n).filter (fun p : ℕ × ℕ => Powerful p.1 ∧ Powerful p.2)).card := by
    simp only [sumRep, sumConv, indicatorOne, indicator, mul_ite, mul_one, mul_zero]
    push_cast [← ite_and, card_filter, and_comm]
    congr!
  rw [hdef]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, HasAntidiagonal.mem_antidiagonal] at hp ⊢
    obtain ⟨hsum, hp1, hp2⟩ := hp
    have hle : p.1 ≤ n := by omega
    have hsub : n - p.1 = p.2 := by omega
    exact ⟨by omega, (P_iff p.1).mpr hp1,
      by rw [hsub]; exact (P_iff p.2).mpr hp2⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp hq
    obtain ⟨hp1, -, -⟩ := hp
    obtain ⟨hq1, -, -⟩ := hq
    exact Prod.ext hpq (by omega)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxn, h1, h2⟩ := hx
    exact ⟨(x, n - x), by
      simp only [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, (P_iff x).mp h1, (P_iff (n - x)).mp h2⟩, rfl⟩

/-- `S j = max_{i ≤ j} M i` (running maximum of the thresholds). -/
def S (M : ℕ → ℕ) (j : ℕ) : ℕ := (Finset.range (j + 1)).sup M

/-- `U j = S j + j + 1`: strictly increasing envelope of the thresholds. -/
def U (M : ℕ → ℕ) (j : ℕ) : ℕ := S M j + j + 1

/-- `k n` is the largest `j ≤ n` with `U j ≤ n` (`0` if there is none). -/
def kk (M : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun j => U M j ≤ n) n

lemma M_le_S (M : ℕ → ℕ) (j : ℕ) : M j ≤ S M j :=
  Finset.le_sup (f := M) (Finset.self_mem_range_succ j)

lemma monotone_S (M : ℕ → ℕ) : Monotone (S M) := by
  intro i j hij
  have hsub : Finset.range (i + 1) ⊆ Finset.range (j + 1) := fun b hb => by
    simp only [Finset.mem_range] at hb ⊢
    omega
  simpa only [S] using Finset.sup_mono (f := M) hsub

lemma lt_U_succ (M : ℕ → ℕ) (j : ℕ) : U M j < U M (j + 1) := by
  simp only [U]
  have h : S M j ≤ S M (j + 1) := monotone_S M (by omega)
  omega

lemma le_U (M : ℕ → ℕ) (j : ℕ) : j ≤ U M j := by
  simp only [U]
  have h := M_le_S M j
  omega

lemma M_le_U (M : ℕ → ℕ) (j : ℕ) : M j ≤ U M j := by
  simp only [U]
  have h := M_le_S M j
  omega

lemma kk_le (M : ℕ → ℕ) (n : ℕ) : kk M n ≤ n := Nat.findGreatest_le n

lemma le_kk (M : ℕ → ℕ) {j n : ℕ} (hj : j ≤ n) (h : U M j ≤ n) : j ≤ kk M n :=
  Nat.le_findGreatest hj h

lemma U_kk_le (M : ℕ → ℕ) {n : ℕ} (h : U M 0 ≤ n) : U M (kk M n) ≤ n :=
  Nat.findGreatest_spec (P := fun j => U M j ≤ n) (Nat.zero_le n) h

lemma kk_tendsto (M : ℕ → ℕ) : Tendsto (kk M) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro J
  rw [Filter.eventually_atTop]
  exact ⟨U M J, fun n hn => le_kk M (le_trans (le_U M J) hn) hn⟩

end E943R1H1


theorem OMA.solution : OMA.R_Erdos943_erdos_943_R1.H1 := by
  intro h
  classical
  have hcard : ∀ n : ℕ, sumRep Powerful n = ((Finset.range (n + 1)).filter (fun x =>
      (∀ p : ℕ, p.Prime → p ∣ x → p ^ 2 ∣ x) ∧
      (∀ p : ℕ, p.Prime → p ∣ (n - x) → p ^ 2 ∣ (n - x)))).card := by
    intro n
    have hdef : sumRep Powerful n
        = ((antidiagonal n).filter (fun p : ℕ × ℕ => Powerful p.1 ∧ Powerful p.2)).card := by
      simp only [sumRep, sumConv, indicatorOne, indicator, mul_ite, mul_one, mul_zero]
      push_cast [← ite_and, card_filter, and_comm]
      congr!
    rw [hdef]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range, HasAntidiagonal.mem_antidiagonal] at hp ⊢
      obtain ⟨hsum, hp1, hp2⟩ := hp
      have hle : p.1 ≤ n := by omega
      have hsub : n - p.1 = p.2 := by omega
      exact ⟨by omega, (E943R1H1.P_iff p.1).mpr hp1,
        by rw [hsub]; exact (E943R1H1.P_iff p.2).mpr hp2⟩
    · intro p hp q hq hpq
      simp only [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp hq
      obtain ⟨hp1, -, -⟩ := hp
      obtain ⟨hq1, -, -⟩ := hq
      exact Prod.ext hpq (by omega)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨hxn, h1, h2⟩ := hx
      exact ⟨(x, n - x), by
        simp only [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, (E943R1H1.P_iff x).mp h1, (E943R1H1.P_iff (n - x)).mp h2⟩, rfl⟩
  have h2 : ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (sumRep Powerful n) ^ (j + 1) ≤ n := by
    intro j
    obtain ⟨N, hN⟩ := h (j + 1) (by omega)
    exact ⟨N, fun n hn => by rw [hcard n]; exact hN n hn⟩
  choose M hM using h2
  refine ⟨fun n => (((E943R1H1.kk M n + 1 : ℕ)) : ℝ)⁻¹, ?_, ?_⟩
  · refine (Asymptotics.isLittleO_one_iff ℝ).mpr ?_
    have hk := E943R1H1.kk_tendsto M
    have hfun : (fun n => (((E943R1H1.kk M n + 1 : ℕ)) : ℝ)⁻¹)
        = fun n => 1 / ((E943R1H1.kk M n : ℝ) + 1) := by
      funext n
      push_cast
      ring
    rw [hfun]
    simpa only [Function.comp_def] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  · rw [Filter.eventually_atTop]
    refine ⟨E943R1H1.U M 0, fun n hn => ?_⟩
    have hUkk : E943R1H1.U M (E943R1H1.kk M n) ≤ n := E943R1H1.U_kk_le M hn
    have hMk : M (E943R1H1.kk M n) ≤ n := le_trans (E943R1H1.M_le_U M _) hUkk
    have hpow := hM (E943R1H1.kk M n) n hMk
    have hcast : ((sumRep Powerful n : ℝ)) ^ (E943R1H1.kk M n + 1) ≤ (n : ℝ) := by
      exact_mod_cast hpow
    have hbase : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hc : (0 : ℝ) ≤ ((sumRep Powerful n : ℝ)) := by positivity
    have key : ((n : ℝ) ^ ((((E943R1H1.kk M n + 1 : ℕ)) : ℝ)⁻¹)) ^ (E943R1H1.kk M n + 1)
        = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
      have hne : (((E943R1H1.kk M n + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hne, Real.rpow_one]
    refine le_of_pow_le_pow_left₀ (by positivity : E943R1H1.kk M n + 1 ≠ 0) (by positivity) ?_
    rw [key]
    exact hcast
