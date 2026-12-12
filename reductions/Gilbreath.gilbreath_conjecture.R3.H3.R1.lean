import OMAReductions.R_Gilbreath_gilbreath_conjecture_R3

-- Reduction Gilbreath.gilbreath_conjecture.R3.H3.R1 of step Gilbreath.gilbreath_conjecture.R3.H3.
-- Credit: @scootermi
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# No long zero runs from the residues of the primes mod 4

The step asks that in every row `r ≥ 100` of the Gilbreath array a run of zeros starting at
column `a ≥ 1` has length less than `L = ⌊(a + r)^{1/4}⌋ + 64`. This file turns that into a
statement about the primes alone, by reducing the array mod `4`.

For `k ≥ 1` and `i ≥ 1` every entry `d k i` is even. Since `|x - y| ≡ x + y (mod 2)`, halving
gives `d (k+1) i / 2 ≡ d k i / 2 + d k (i+1) / 2 (mod 2)`. In row `1`,
`d 1 i / 2 = (p_{i+1} - p_i) / 2 ≡ c_i + c_{i+1} (mod 2)`, where `c_j = (p_j mod 4) / 2` is `1`
when `p_j ≡ 3 (mod 4)` and `0` when `p_j ≡ 1 (mod 4)`. Pascal's rule then gives, for `r, i ≥ 1`,

  `d r i / 2 ≡ ∑_{m ≤ r} C(r, m) · c_{i+m} (mod 2)`

(lemma `half_parity`). A zero entry has even half, so it is enough that, near every column, this
binomial sum is odd for some column of the window. By Lucas, the sum is the XOR of `c_{i+m}` over
the binary submasks `m` of `r`: row `r` mod `4` is row `r` of the rule-60 cellular automaton run on
the sequence of residues of the primes mod `4`.

The statement is split three ways.

* `H1` (finite range): the parity statement for `a + r < 1024`. This is a finite computation
  (primes up to index about `8200`). It has been checked numerically (with exact integer
  arithmetic, outside Lean) for `a + r < 200000`, where the longest run of even halves in rows
  `100 ≤ r` is below `36`; it is not proved in Lean.
* `H2` (rows `r = 2^k`, `k ≥ 7`): here `C(2^k, m)` is odd only for `m = 0, 2^k`, so the sum is
  `c_i + c_{i + 2^k}` and the statement says: in every window of `L` consecutive indices `i`
  there is one with `p_i` and `p_{i + 2^k}` in different classes mod `4`. That is, the residue
  sequence of the primes mod `4` is not `2^k`-periodic along a stretch of length `L`. Open.
* `H3` (all other rows, `a + r ≥ 1024`, `r` not a power of two): the general parity statement.
  Open; no standard conjecture is known to imply it.

The split separates the decidable part and the simplest infinite family (two-term sums) from
the general case, so that each can be attacked on its own.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R3_H3_R1

open Finset

/-- Finite range `a + r < 1024`: some column of the window has an odd binomial sum of the
residues `(p_j mod 4) / 2`. -/
def H1 : Prop :=
  ∀ r a : ℕ, 100 ≤ r → 1 ≤ a → a + r < 1024 →
    ∃ t, t < Nat.sqrt (Nat.sqrt (a + r)) + 64 ∧
      (∑ m ∈ Finset.range (r + 1), Nat.choose r m * (Nat.nth Nat.Prime (a + t + m) % 4 / 2)) % 2 = 1

/-- Rows `r = 2^k` with `k ≥ 7` and `a + r ≥ 1024`: in each window some `p_{a+t}` and
`p_{a+t+2^k}` lie in different classes mod `4`. -/
def H2 : Prop :=
  ∀ k a : ℕ, 7 ≤ k → 1 ≤ a → 1024 ≤ a + 2 ^ k →
    ∃ t, t < Nat.sqrt (Nat.sqrt (a + 2 ^ k)) + 64 ∧
      Nat.nth Nat.Prime (a + t) % 4 ≠ Nat.nth Nat.Prime (a + t + 2 ^ k) % 4

/-- All other rows `r ≥ 100` (not a power of two) with `a + r ≥ 1024`: some column of the window
has an odd binomial sum of the residues `(p_j mod 4) / 2`. -/
def H3 : Prop :=
  ∀ r a : ℕ, 100 ≤ r → 1 ≤ a → 1024 ≤ a + r → (∀ k : ℕ, r ≠ 2 ^ k) →
    ∃ t, t < Nat.sqrt (Nat.sqrt (a + r)) + 64 ∧
      (∑ m ∈ Finset.range (r + 1), Nat.choose r m * (Nat.nth Nat.Prime (a + t + m) % 4 / 2)) % 2 = 1

open OMA.R_Gilbreath_gilbreath_conjecture_R3 in
lemma prime_odd (j : ℕ) (hj : 1 ≤ j) : Nat.nth Nat.Prime j % 2 = 1 :=
  d_zero_odd j hj

/-- Pascal's rule inside a binomial sum. -/
lemma pascal_sum (f : ℕ → ℕ) (r : ℕ) :
    ∑ m ∈ range (r + 2), (r + 1).choose m * f m =
      ∑ m ∈ range (r + 1), r.choose m * f m + ∑ m ∈ range (r + 1), r.choose m * f (m + 1) := by
  rw [Finset.sum_range_succ' _ (r + 1)]
  have hs : ∑ m ∈ range (r + 1), (r + 1).choose (m + 1) * f (m + 1) =
      ∑ m ∈ range (r + 1), r.choose m * f (m + 1) +
        ∑ m ∈ range (r + 1), r.choose (m + 1) * f (m + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ => by rw [Nat.choose_succ_succ, add_mul])
  rw [hs, Nat.choose_zero_right]
  have h2 : ∑ m ∈ range (r + 1), r.choose (m + 1) * f (m + 1) + 1 * f 0 =
      ∑ m ∈ range (r + 1), r.choose m * f m := by
    rw [Finset.sum_range_succ (fun m => r.choose (m + 1) * f (m + 1)), Nat.choose_succ_self,
      Finset.sum_range_succ' (fun m => r.choose m * f m)]
    simp
  omega

/-- The parity linearisation: `d r i / 2 ≡ ∑_{m ≤ r} C(r,m) c_{i+m} (mod 2)` for `r, i ≥ 1`. -/
lemma half_parity (r : ℕ) (hr : 1 ≤ r) : ∀ i : ℕ, 1 ≤ i →
    Gilbreath.d r i / 2 % 2 =
      (∑ m ∈ range (r + 1), r.choose m * (Nat.nth Nat.Prime (i + m) % 4 / 2)) % 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · rw [OMA.R_Gilbreath_gilbreath_conjecture_R3.d_succ]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
        Nat.choose_self, one_mul, zero_add, add_zero]
      have hsm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) := hsm (by omega)
      have h1 := prime_odd i hi
      have h2 := prime_odd (i + 1) (by omega)
      show Int.natAbs ((Nat.nth Nat.Prime (i + 1) : ℤ) - (Nat.nth Nat.Prime i : ℤ)) / 2 % 2 =
        (Nat.nth Nat.Prime i % 4 / 2 + Nat.nth Nat.Prime (i + 1) % 4 / 2) % 2
      omega
    · rw [OMA.R_Gilbreath_gilbreath_conjecture_R3.d_succ,
        pascal_sum (fun m => Nat.nth Nat.Prime (i + m) % 4 / 2) r]
      have e1 := OMA.R_Gilbreath_gilbreath_conjecture_R3.d_even r hr' i hi
      have e2 := OMA.R_Gilbreath_gilbreath_conjecture_R3.d_even r hr' (i + 1) (by omega)
      have i1 := ih hr' i hi
      have i2 := ih hr' (i + 1) (by omega)
      have hs : ∑ m ∈ range (r + 1), r.choose m * (Nat.nth Nat.Prime (i + (m + 1)) % 4 / 2) =
          ∑ m ∈ range (r + 1), r.choose m * (Nat.nth Nat.Prime (i + 1 + m) % 4 / 2) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [show i + (m + 1) = i + 1 + m by omega]
      rw [hs]
      omega

/-- If all inner binomial coefficients `C(N, m)`, `0 < m < N`, are even, only the two end
terms of the binomial sum survive mod `2`. -/
lemma ends_sum (N : ℕ) (hN : 1 ≤ N) (hev : ∀ m, 0 < m → m < N → 2 ∣ N.choose m) (f : ℕ → ℕ) :
    (∑ m ∈ range (N + 1), N.choose m * f m) % 2 = (f 0 + f N) % 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.choose_zero_right]
  have hdvd : 2 ∣ ∑ m ∈ range n, (n + 1).choose (m + 1) * f (m + 1) := by
    apply Finset.dvd_sum
    intro m hm
    rw [Finset.mem_range] at hm
    exact Dvd.dvd.mul_right (hev (m + 1) (by omega) (by omega)) _
  obtain ⟨q, hq⟩ := hdvd
  omega

/-- For `r = 2^k`, `k ≥ 1`, the binomial sum is `c_i + c_{i + 2^k}` mod `2` (Lucas). -/
lemma pow_two_sum (k : ℕ) (hk : 1 ≤ k) (f : ℕ → ℕ) :
    (∑ m ∈ range (2 ^ k + 1), (2 ^ k).choose m * f m) % 2 = (f 0 + f (2 ^ k)) % 2 :=
  ends_sum (2 ^ k) (Nat.one_le_two_pow) (fun m h0 h1 =>
    Nat.Prime.dvd_choose_pow Nat.prime_two (by omega) (by omega)) f

theorem main : H1 → H2 → H3 → OMA.R_Gilbreath_gilbreath_conjecture_R3.H3 := by
  intro h1 h2 h3 r a hr ha
  suffices hpar : ∃ t, t < Nat.sqrt (Nat.sqrt (a + r)) + 64 ∧
      (∑ m ∈ range (r + 1), r.choose m * (Nat.nth Nat.Prime (a + t + m) % 4 / 2)) % 2 = 1 by
    obtain ⟨t, ht, hodd⟩ := hpar
    refine ⟨t, ht, fun h0 => ?_⟩
    have := half_parity r (by omega) (a + t) (by omega)
    rw [h0] at this
    omega
  by_cases hsmall : a + r < 1024
  · exact h1 r a hr ha hsmall
  by_cases hpow : ∃ k : ℕ, r = 2 ^ k
  · obtain ⟨k, rfl⟩ := hpow
    have hk : 7 ≤ k := by
      by_contra hk
      have : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this
      omega
    obtain ⟨t, ht, hne⟩ := h2 k a hk ha (by omega)
    refine ⟨t, ht, ?_⟩
    rw [pow_two_sum k (by omega)]
    have o1 := prime_odd (a + t) (by omega)
    have o2 := prime_odd (a + t + 2 ^ k) (by omega)
    simp only [Nat.add_zero]
    omega
  · push_neg at hpow
    exact h3 r a hr ha (by omega) hpow

end OMA.R_Gilbreath_gilbreath_conjecture_R3_H3_R1
