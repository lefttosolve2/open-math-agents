import OMAReductions.R_PellNumbers_infinite_pellNumber_primes_R1

namespace PellNumbersNegPellDescent

open PellNumbers

private def companionPell : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 1 + 1 => 2 * companionPell (n + 1) + companionPell n

private lemma pell_step (n : ℕ) :
    pellNumber (n + 1) = companionPell n + pellNumber n ∧
    companionPell (n + 1) = companionPell n + 2 * pellNumber n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hP, hQ⟩ := ih
    have hP2 : pellNumber (k + 1 + 1) = 2 * pellNumber (k + 1) + pellNumber k := rfl
    have hQ2 : companionPell (k + 1 + 1) = 2 * companionPell (k + 1) + companionPell k := rfl
    omega

private lemma pell_step2 (n : ℕ) :
    companionPell (n + 2) = 3 * companionPell n + 4 * pellNumber n ∧
    pellNumber (n + 2) = 2 * companionPell n + 3 * pellNumber n := by
  have h0 := pell_step n
  have h1 := pell_step (n + 1)
  change companionPell (n + 1 + 1) = _ ∧ pellNumber (n + 1 + 1) = _
  omega

private lemma neg_pell_is_pell (y : ℕ) :
    ∀ x : ℕ, x ^ 2 + 1 = 2 * y ^ 2 → ∃ n : ℕ, companionPell n = x ∧ pellNumber n = y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x hxy
    rcases eq_or_ne y 0 with rfl | hy0
    · nlinarith
    rcases eq_or_ne y 1 with rfl | hy1
    · have hx : x = 1 := by nlinarith
      exact ⟨1, by simp [companionPell, hx], rfl⟩
    rcases eq_or_ne y 2 with rfl | hy2
    · exfalso
      by_cases hx : x ≤ 2 <;> nlinarith
    have hy3 : 3 ≤ y := by omega
    have hyltx : y < x := by nlinarith
    have h4y3x : 4 * y < 3 * x := by nlinarith
    have h2x3y : 2 * x < 3 * y := by nlinarith
    let x' : ℕ := 3 * x - 4 * y
    let y' : ℕ := 3 * y - 2 * x
    have hy'lt : y' < y := by omega
    have heq' : x' ^ 2 + 1 = 2 * y' ^ 2 := by
      have h1 : (4 * y : ℕ) ≤ 3 * x := by omega
      have h2 : (2 * x : ℕ) ≤ 3 * y := by omega
      dsimp only [x', y']
      zify [h1, h2]
      have hz : (x : ℤ) ^ 2 + 1 = 2 * (y : ℤ) ^ 2 := by exact_mod_cast hxy
      nlinarith
    obtain ⟨n, hQn, hPn⟩ := ih y' hy'lt x' heq'
    have hstep := pell_step2 n
    refine ⟨n + 2, ?_, ?_⟩
    · rw [hstep.1, hQn, hPn]
      omega
    · rw [hstep.2, hQn, hPn]
      omega

end PellNumbersNegPellDescent

theorem OMA.solution : OMA.R_PellNumbers_infinite_pellNumber_primes_R1.H1 := by
  intro x y hxy
  obtain ⟨n, _, hn⟩ := PellNumbersNegPellDescent.neg_pell_is_pell y x hxy
  exact ⟨n, hn⟩
