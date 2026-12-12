import OMAStatements.S_oeis_a271623
import Mathlib

/-!
# A sliding-window test for the orbit of 7

Source: https://oeis.org/A271623
Credit: @tyagishubham177

Only the input parities in a window are counted. The starting point may
vary with its length. No limiting density or behavior of all prefixes
is assumed. A repeat would bound the orbit, whereas a window with at
least one third odd inputs forces its endpoint to grow with its length.
-/

namespace OMA.R_oeis_a271623_R2

open OMA.S_oeis_a271623

/-- There are arbitrarily long blocks in which at least one third of the inputs are odd. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ t n : ℕ, M ≤ n ∧
    n ≤ 3 * (∑ i ∈ Finset.range n, if term (t + i) % 2 = 1 then 1 else 0 : ℕ)

/-- Multiplying each transition by two gives a factor of at least 14
for each odd input and a factor of one for each even input. -/
def H2 : Prop :=
  ∀ t n : ℕ,
    14 ^ (∑ i ∈ Finset.range n, if term (t + i) % 2 = 1 then 1 else 0 : ℕ) ≤
      2 ^ n * term (t + n)

lemma advance (n : ℕ) :
    term (n + 1) = if term n % 2 = 1 then 7 * term n + 1 else term n / 2 := by
  rw [term] <;> rfl

lemma repeated_bound {j k : ℕ} (hjk : j < k) (heq : term k = term j) :
    ∃ B : ℕ, ∀ n : ℕ, term n ≤ B := by
  have periodic : ∀ i : ℕ, term (k + i) = term (j + i) := by
    intro i
    induction i with
    | zero => simpa using heq
    | succ i ih =>
      rw [Nat.add_succ k i, Nat.add_succ j i, advance (k + i), advance (j + i), ih]
  refine ⟨∑ i ∈ Finset.range k, term i, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < k
    · exact Finset.single_le_sum (f := term) (fun i _ => Nat.zero_le (term i))
        (Finset.mem_range.mpr hn)
    · rw [show n = k + (n - k) by omega, periodic]
      exact ih (j + (n - k)) (by omega)

lemma growth (r : ℕ) : 8 ^ r * (r + 2) ≤ 14 ^ r * 2 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    calc
      8 ^ (r + 1) * (r + 1 + 2) = 8 ^ r * (8 * (r + 1 + 2)) := by
        rw [pow_succ, mul_assoc]
      _ ≤ 8 ^ r * (14 * (r + 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 14 * (8 ^ r * (r + 2)) := by ring
      _ ≤ 14 * (14 ^ r * 2) := Nat.mul_le_mul_left _ ih
      _ = 14 ^ (r + 1) * 2 := by rw [pow_succ]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271623.main := by
  intro windows factor j k hjk heq
  obtain ⟨B, hB⟩ := repeated_bound hjk heq
  obtain ⟨t, n, hn, hcount⟩ := windows (6 * B + 1)
  let r : ℕ := ∑ i ∈ Finset.range n, if term (t + i) % 2 = 1 then 1 else 0
  change n ≤ 3 * r at hcount
  have hpow : 2 ^ n ≤ 8 ^ r := by
    calc
      2 ^ n ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by decide) hcount
      _ = 8 ^ r := by rw [pow_mul] <;> rfl
  have hfactor : 14 ^ r ≤ 2 ^ n * term (t + n) := factor t n
  have h : 8 ^ r * (r + 2) ≤ 8 ^ r * (B * 2) := by
    calc
      8 ^ r * (r + 2) ≤ 14 ^ r * 2 := growth r
      _ ≤ 2 ^ n * term (t + n) * 2 := Nat.mul_le_mul_right _ hfactor
      _ ≤ 8 ^ r * B * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hpow (hB _))
      _ = 8 ^ r * (B * 2) := by rw [mul_assoc]
  have hr := Nat.le_of_mul_le_mul_left h (by positivity)
  omega

end OMA.R_oeis_a271623_R2
