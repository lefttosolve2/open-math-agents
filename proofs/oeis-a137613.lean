import OMAStatements.S_oeis_a137613

-- Problem: A137613 = A168008(2n+4): Rowland blocks from f(K) = 3K aligned with the jumping divisor sequence
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a137613.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open OMA.S_oeis_a137613

namespace A137613

def oddAt (k : ℕ) : ℕ := 2 * k - 1
def primeAt (k : ℕ) : ℕ := Nat.minFac (oddAt k)
def stepLen (k : ℕ) : ℕ := (primeAt k - 1) / 2

theorem odd_mod {k : ℕ} (hk : 3 ≤ k) : oddAt k % 2 = 1 := by
  unfold oddAt
  omega

theorem prime_dvd (k : ℕ) : primeAt k ∣ oddAt k := Nat.minFac_dvd _

theorem prime_mod {k : ℕ} (hk : 3 ≤ k) : primeAt k % 2 = 1 := by
  have hu := odd_mod hk
  by_contra h
  have htwo : 2 ∣ primeAt k := Nat.dvd_of_mod_eq_zero (by omega)
  have hd := Nat.mod_eq_zero_of_dvd (htwo.trans (prime_dvd k))
  omega

theorem prime_ge {k : ℕ} (hk : 3 ≤ k) : 3 ≤ primeAt k := by
  have hn : oddAt k ≠ 1 := by unfold oddAt; omega
  have hlow : 2 ≤ primeAt k := (Nat.minFac_prime hn).two_le
  have := prime_mod hk
  omega

theorem length_spec {k : ℕ} (hk : 3 ≤ k) :
    1 ≤ stepLen k ∧ 2 * stepLen k + 1 = primeAt k := by
  have := prime_ge hk
  have := prime_mod hk
  unfold stepLen
  omega

theorem row_step {n : ℕ} (hn : 1 ≤ n) :
    f (n + 1) = f n + Nat.gcd (n + 1) (f n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [f]

theorem row_gcd {k : ℕ} (hk : 3 ≤ k) (j : ℕ) :
    Nat.gcd (k + j + 1) (3 * k + j) = Nat.gcd (oddAt k) (2 * j + 3) := by
  have hodd : Odd (oddAt k) := ⟨k - 1, by unfold oddAt; omega⟩
  have hc : Nat.Coprime 2 (oddAt k) := Nat.coprime_two_left.mpr hodd
  calc
    _ = Nat.gcd (oddAt k) (k + j + 1) := by
      rw [show 3 * k + j = (k + j + 1) + oddAt k by unfold oddAt; omega,
        Nat.gcd_self_add_right, Nat.gcd_comm]
    _ = Nat.gcd (oddAt k) (2 * (k + j + 1)) := (hc.gcd_mul_left_cancel_right _).symm
    _ = _ := by
      rw [show 2 * (k + j + 1) = oddAt k + (2 * j + 3) by unfold oddAt; omega,
        Nat.gcd_self_add_right]

theorem unit_gcd {k j : ℕ} (hk : 3 ≤ k) (hj : j + 1 < stepLen k) :
    Nat.gcd (k + j + 1) (3 * k + j) = 1 := by
  rw [row_gcd hk]
  apply Nat.gcd_eq_one_of_lt_minFac (by omega)
  change 2 * j + 3 < primeAt k
  have := (length_spec hk).2
  omega

theorem before_end {k : ℕ} (hk : 3 ≤ k) (hf : f k = 3 * k)
    (j : ℕ) (hj : j < stepLen k) : f (k + j) = 3 * k + j := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    change f (k + j + 1) = 3 * k + j + 1
    rw [row_step (by omega), ih (by omega), unit_gcd hk hj]

theorem last_gcd {k j : ℕ} (hk : 3 ≤ k) (hj : j + 1 = stepLen k) :
    Nat.gcd (k + j + 1) (3 * k + j) = primeAt k := by
  rw [row_gcd hk]
  have hp := (length_spec hk).2
  rw [show 2 * j + 3 = primeAt k by omega]
  exact Nat.gcd_eq_right (prime_dvd k)

theorem end_value {k : ℕ} (hk : 3 ≤ k) (hf : f k = 3 * k) :
    f (k + stepLen k) = 3 * (k + stepLen k) := by
  obtain ⟨hl, hp⟩ := length_spec hk
  let j := stepLen k - 1
  have hj : j + 1 = stepLen k := by dsimp [j]; omega
  have he : k + stepLen k = k + j + 1 := by omega
  rw [he, row_step (by omega), before_end hk hf j (by omega), last_gcd hk hj]
  omega

def K : ℕ → ℕ
  | 0 => 3
  | r + 1 => K r + stepLen (K r)

theorem K_zero : K 0 = 3 := rfl
theorem K_succ (r : ℕ) : K (r + 1) = K r + stepLen (K r) := rfl

theorem K_ge (r : ℕ) : 3 ≤ K r := by
  induction r with
  | zero => decide
  | succ r ih => rw [K_succ]; omega

theorem K_growth (r : ℕ) : K r < K (r + 1) := by
  rw [K_succ]
  have := (length_spec (K_ge r)).1
  omega

theorem K_value (r : ℕ) : f (K r) = 3 * K r := by
  induction r with
  | zero => decide
  | succ r ih => rw [K_succ]; exact end_value (K_ge r) ih

theorem diff_eq (i : ℕ) : D i = Nat.gcd (i + 2) (f (i + 1)) := by
  unfold D
  rw [f]
  omega

theorem block_inside (r i : ℕ) (h₁ : K r - 1 ≤ i) (h₂ : i < K (r + 1) - 2) :
    D i = 1 := by
  have hk := K_ge r
  rw [K_succ] at h₂
  let j := i + 1 - K r
  have h₃ : i + 1 = K r + j := by dsimp [j]; omega
  have hj : j + 1 < stepLen (K r) := by omega
  rw [diff_eq, show i + 2 = K r + j + 1 by omega, h₃,
    before_end hk (K_value r) j (by omega), unit_gcd hk hj]

theorem block_hit (r : ℕ) : D (K (r + 1) - 2) = primeAt (K r) := by
  have hk := K_ge r
  have ht := (length_spec hk).1
  let j := stepLen (K r) - 1
  have hj : j + 1 = stepLen (K r) := by dsimp [j]; omega
  rw [diff_eq, K_succ]
  rw [show K r + stepLen (K r) - 2 + 2 = K r + j + 1 by omega,
    show K r + stepLen (K r) - 2 + 1 = K r + j by omega,
    before_end hk (K_value r) j (by omega), last_gcd hk hj]

theorem enumerated (r : ℕ) : a (r + 1) = primeAt (K r) := by
  classical
  let P : ℕ → Prop := fun i => D i ≠ 1
  have flat (i : ℕ) : Nat.count P (K (i + 1) - 2) = Nat.count P (K i - 1) := by
    have hg := K_growth i
    apply le_antisymm _ (Nat.count_monotone P (by omega))
    by_contra! h
    obtain ⟨j, hj, hP⟩ := Nat.exists_of_count_lt_count h
    exact hP (block_inside i j hj.1 hj.2)
  have hit (i : ℕ) : P (K (i + 1) - 2) := by
    change D (K (i + 1) - 2) ≠ 1
    rw [block_hit]
    have := prime_ge (K_ge i)
    omega
  have tally (i : ℕ) : Nat.count P (K i - 1) = i := by
    induction i with
    | zero =>
      change Nat.count P 2 = 0
      apply Nat.count_of_forall_not
      intro j hj
      interval_cases j <;> exact fun h => h rfl
    | succ i ih =>
      have hc := (flat i).trans ih
      have hg := K_ge (i + 1)
      change Nat.count P (K (i + 1) - 1) = i + 1
      rw [show K (i + 1) - 1 = (K (i + 1) - 2) + 1 by omega, Nat.count_succ,
        if_pos (hit i), hc]
  have hc := (flat r).trans (tally r)
  have hn := Nat.nth_count (hit r)
  rw [hc] at hn
  change D (Nat.nth P ((r + 1) - 1)) = primeAt (K r)
  rw [show (r + 1) - 1 = r by omega, hn, block_hit]

theorem jump_step {n : ℕ} (hn : 3 ≤ n) : jump (n + 1) =
    if jump n % 2 = 1 then jump n + Nat.minFac (jump n) else jump n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [jump]

theorem jump_pair (r : ℕ) :
    jump (2 * r + 6) = oddAt (K r) ∧
      jump (2 * r + 6 + 1) = oddAt (K r) + primeAt (K r) := by
  have next (i : ℕ) (h : jump (2 * i + 6) = oddAt (K i)) :
      jump (2 * i + 6 + 1) = oddAt (K i) + primeAt (K i) := by
    rw [jump_step (by omega), h, if_pos (odd_mod (K_ge i))]
    rfl
  induction r with
  | zero =>
    have h : jump (2 * 0 + 6) = oddAt (K 0) := by
      change jump 6 = 5
      norm_num [jump, Nat.prime_three.minFac_eq]
    exact ⟨h, next 0 h⟩
  | succ r ih =>
    have ho := odd_mod (K_ge r)
    have hp := prime_mod (K_ge r)
    have hlen := (length_spec (K_ge r)).2
    have hk := K_ge r
    have h : jump (2 * (r + 1) + 6) = oddAt (K (r + 1)) := by
      rw [show 2 * (r + 1) + 6 = (2 * r + 6 + 1) + 1 by omega,
        jump_step (by omega), ih.2, if_neg (by omega), K_succ]
      unfold oddAt at *
      omega
    exact ⟨h, next (r + 1) h⟩

end A137613

theorem OMA.solution : type_of% @OMA.S_oeis_a137613.main := by
  intro n hn
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h₀, h₁⟩ := A137613.jump_pair r
  rw [A137613.enumerated, show 2 * (r + 1) + 4 = 2 * r + 6 by omega, A168008, h₁, h₀]
  omega

