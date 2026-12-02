import OMAStatements.S_oeis_a254041

-- Reduction oeis-a254041.R2 of A254041: Number of decompositions of 2n into an unordered sum of two sexy primes.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A254041: a kernel-checked initial range, and the open tail

A *sexy prime* is a prime `p` with `p - 6` or `p + 6` prime (OEIS A136207).

* `H1`: for every `n` with `4 < n <= 2000`, `2 * n` is a sum of two sexy primes. Proved here
  inside the Lean kernel: a verified trial-division search (`pr`, sound by
  `Nat.prime_def_le_sqrt`) checks the claim for all `n` in the range by `decide +kernel`.
* `H2`: the same for every `n > 2000`. This is the open part of the OEIS conjecture.

`main` splits on `n <= 2000` and does nothing else.
-/

namespace OMA.R_oeis_a254041_R2

open OMA.S_oeis_a254041

/-- Trial division up to the integer square root: `pr n` is `true` exactly when `n` has no
divisor `d` with `2 <= d <= sqrt n`. By `Nat.prime_def_le_sqrt`, `pr n = true` implies `n` prime. -/
private def pr (n : ℕ) : Bool :=
  2 ≤ n && (List.range (Nat.sqrt n + 1)).all (fun d => d < 2 || n % d != 0)

/-- Boolean form of membership in A136207. -/
private def sexyB (p : ℕ) : Bool := pr p && (pr (p - 6) || pr (p + 6))

/-- Bounded search for a decomposition `2 * n = p + q` into two sexy primes with `p <= n`. -/
private def search (n : ℕ) : Bool :=
  (List.range (n + 1)).any (fun p => sexyB p && sexyB (2 * n - p))

lemma pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  rw [pr] at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, ?_⟩
  intro m hm2 hms hdvd
  have hmem : m ∈ List.range (Nat.sqrt n + 1) := by
    simp only [List.mem_range]; omega
  have hh := hall m hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hh
  rcases hh with hlt | hmod
  · omega
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)

lemma sexyB_sound {p : ℕ} (h : sexyB p = true) : IsA136207 p := by
  simp only [sexyB, Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨pr_sound h.1, ?_⟩
  rcases h.2 with h | h
  · exact Or.inl (pr_sound h)
  · exact Or.inr (pr_sound h)

lemma search_sound {n : ℕ} (h : search n = true) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
  simp only [search, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨p, hp, hs⟩ := h
  simp only [List.mem_range] at hp
  refine ⟨p, 2 * n - p, sexyB_sound hs.1, sexyB_sound hs.2, by omega⟩

-- The finite verification: all `n` from `5` to `2000`, checked in the kernel.
set_option maxHeartbeats 4000000 in
lemma finite_check : (List.range 1996).all (fun k => search (k + 5)) = true := by
  decide +kernel

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 2000 → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

lemma h1 : H1 := by
  intro n hn hN
  have hk : n - 5 ∈ List.range 1996 := by
    simp only [List.mem_range]; omega
  have h := (List.all_eq_true).mp finite_check (n - 5) hk
  have hn' : n - 5 + 5 = n := by omega
  rw [hn'] at h
  exact search_sound h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a254041.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 2000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a254041_R2
