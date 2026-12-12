import OMAStatements.S_oeis_a032450

/- Two-step Poulet dynamics and certified finite descent or recurrence. -/
namespace OMA.R_oeis_a032450_R1

open OMA.S_oeis_a032450
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem divisorSum_eq (n : ℕ) : divisorSum n = σ 1 n := by
  classical
  rw [divisorSum, sigma_one_apply]
  congr 1

private def step (n : ℕ) : ℕ := (σ 1 n).totient

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let ps := n.primeFactorsList
    ∏ p ∈ ps.toFinset, ∑ i ∈ range (ps.count p + 1), p ^ i

private theorem sigmaFast_eq (n : ℕ) : sigmaFast n = σ 1 n := by
  by_cases h : n = 0
  · simp [h, sigmaFast]
  · simp only [sigmaFast, if_neg h, Nat.toFinset_factors, Nat.primeFactorsList_count_eq]
    rw [sigma_one_apply, Nat.sum_divisors h]

private def totientFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    let ps := n.primeFactorsList
    ∏ p ∈ ps.toFinset, p ^ (ps.count p - 1) * (p - 1)

private theorem totientFast_eq (n : ℕ) : totientFast n = n.totient := by
  by_cases h : n = 0
  · simp [h, totientFast]
  · simp only [totientFast, if_neg h, Nat.toFinset_factors, Nat.primeFactorsList_count_eq,
      Nat.totient_eq_prod_factorization h] <;> rfl

private def stepFast (n : ℕ) : ℕ := totientFast (sigmaFast n)

private theorem stepFast_eq (n : ℕ) : stepFast n = step n := by
  rw [stepFast, totientFast_eq, sigmaFast_eq, step]

private theorem step_even {n : ℕ} (hn : 1 < n) : Even (step n) := by
  apply Nat.totient_even
  by_cases h : n = 2
  · subst n
    rw [← sigmaFast_eq]
    decide +kernel
  · have hsum : n ≤ σ 1 n := by
      rw [sigma_one_apply]
      exact single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
    omega

private def Repeats (n : ℕ) : Prop := ∃ i p : ℕ, 0 < p ∧ step^[i] n = step^[i + p] n

private def Descends (n : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ step^[k] n < n

private theorem repeats_shift {n k : ℕ} (h : Repeats (step^[k] n)) : Repeats n := by
  obtain ⟨i, p, hp, he⟩ := h
  refine ⟨i + k, p, hp, ?_⟩
  rw [show i + k + p = i + p + k by omega, Function.iterate_add_apply,
    Function.iterate_add_apply]
  exact he

private def find (n slow fast : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let s := stepFast slow
    let t := stepFast (stepFast fast)
    (decide (s ≤ n) || decide (s = t)) || find n s t fuel

private theorem find_sound (n k fuel : ℕ)
    (h : find n (step^[k] n) (step^[2 * k] n) fuel = true) : Descends n ∨ Repeats n := by
  induction fuel generalizing k with
  | zero => contradiction
  | succ fuel ih =>
    have ht : step (step (step^[2 * k] n)) = step^[2 * (k + 1)] n := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [find, stepFast_eq, ← Function.iterate_succ_apply' step k, ht, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · by_cases he : step^[k + 1] n = n
      · exact Or.inr ⟨0, k + 1, by omega, by simpa using he.symm⟩
      · exact Or.inl ⟨k + 1, by omega, lt_of_le_of_ne h he⟩
    · exact Or.inr ⟨k + 1, k + 1, by omega,
        by simpa only [two_mul] using h⟩
    · exact ih (k + 1) h

private def checkBlock (i : ℕ) : Bool :=
  (List.range' (128 * i) 128).all (fun k => find (2 * k) (2 * k) (2 * k) 16)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 16000000 in
private theorem block_checked (i : ℕ) (hi : i < 64) : checkBlock i = true := by
  interval_cases i <;> decide +kernel

private theorem finite_checked (n : ℕ) (hn : n ≤ 16384) (he : Even n) :
    Descends n ∨ Repeats n := by
  obtain ⟨j, rfl⟩ := he
  rw [← two_mul]
  have hj : j ≤ 8192 := by omega
  have h : find (2 * j) (2 * j) (2 * j) 16 = true := by
    by_cases hlt : j < 8192
    · have hc := block_checked (j / 128) (by omega)
      exact List.all_eq_true.mp hc j (List.mem_range'_1.mpr (by omega))
    · have heq : j = 8192 := by omega
      subst j
      decide +kernel
  exact find_sound (2 * j) 0 16 (by simpa using h)

private theorem recurrence_at_odd (n k : ℕ) :
    pouletSeq n (2 * k + 1) = σ 1 (pouletSeq n (2 * k)) := by
  rw [pouletSeq, if_pos (even_two_mul k), divisorSum_eq]

private theorem recurrence_two (n k : ℕ) : pouletSeq n (2 * (k + 1)) = step (pouletSeq n (2 * k)) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pouletSeq,
    if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega))), recurrence_at_odd, step]

private theorem recurrence_at_even (n k : ℕ) : pouletSeq n (2 * k) = step^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [recurrence_two, ih, Function.iterate_succ_apply']

private theorem period_from_repeat {n : ℕ} (h : Repeats n) :
    ∃ N P : ℕ, 0 < P ∧ ∀ k : ℕ, N ≤ k → pouletSeq n k = pouletSeq n (k + P) := by
  obtain ⟨i, p, hp, hr⟩ := h
  have htail (t : ℕ) (ht : i ≤ t) : step^[t] n = step^[t + p] n := by
    have h₁ : t = (t - i) + i := by omega
    have h₂ : t + p = (t - i) + (i + p) := by omega
    conv_lhs => rw [h₁, Function.iterate_add_apply]
    conv_rhs => rw [h₂, Function.iterate_add_apply]
    rw [hr]
  refine ⟨2 * i, 2 * p, by omega, ?_⟩
  intro k hk
  let t := k / 2
  have ht : i ≤ t := by dsimp [t]; omega
  by_cases he : k % 2 = 0
  · have hh : k = 2 * t := by dsimp [t]; omega
    rw [hh, ← Nat.mul_add, recurrence_at_even, recurrence_at_even, htail t ht]
  · have hh : k = 2 * t + 1 := by dsimp [t]; omega
    rw [hh, show 2 * t + 1 + 2 * p = 2 * (t + p) + 1 by omega,
      recurrence_at_odd, recurrence_at_odd, recurrence_at_even, recurrence_at_even, htail t ht]

/-- Every even state in the finite interval either descends or repeats. -/
def H1 : Prop := ∀ n : ℕ, Even n → n ≤ 16384 → Descends n ∨ Repeats n

/-- Even states above the certified interval that never descend must eventually repeat. -/
def H2 : Prop := ∀ n : ℕ, Even n → 16384 < n → ¬ Descends n → Repeats n

private theorem iterate_even {n : ℕ} (he : Even n) (k : ℕ) : Even (step^[k] n) := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : step^[k] n = 0
    · rw [h]
      exact ⟨0, by decide⟩
    · apply step_even
      obtain ⟨j, hj⟩ := ih
      omega

theorem H1_holds : H1 := fun n he hn => finite_checked n hn he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a032450.main := by
  intro hfinite htail
  have allEven (n : ℕ) : Even n → Repeats n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro he
      have hr : Descends n ∨ Repeats n := by
        by_cases hb : n ≤ 16384
        · exact hfinite n he hb
        · by_cases hd : Descends n
          · exact Or.inl hd
          · exact Or.inr (htail n he (by omega) hd)
      rcases hr with h | h
      · obtain ⟨k, _, hlt⟩ := h
        exact repeats_shift (ih _ hlt (iterate_even he k))
      · exact h
  intro n
  apply period_from_repeat
  by_cases h : n ≤ 1
  · interval_cases n <;> exact ⟨0, 1, by decide, by decide⟩
  · exact repeats_shift (n := n) (k := 1) (by simpa using allEven (step n) (step_even (by omega)))

end OMA.R_oeis_a032450_R1
