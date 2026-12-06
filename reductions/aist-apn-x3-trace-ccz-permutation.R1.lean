import OMAStatements.S_aist_apn_x3_trace_ccz_permutation

/-!
# Reduction R1 for `aist-apn-x3-trace-ccz-permutation`

Splits Bellini's conjecture (`OMA.S_aist_apn_x3_trace_ccz_permutation.main`) on the
non-existence of CCZ-equivalent permutations in the Budaghyan–Carlet–Leander APN family
`F_a(x) = x^3 + a⁻¹ · Tr(a^3 · x^9)` over `𝔽₂ⁿ` (even `n > 0`) by `n mod 4`:

* `H1`: `4 ∣ n` (proved in the literature by Göloğlu and Pavlů, *Cryptogr. Commun.* 13 (2021)
  377–391).
* `H2`: `n ≡ 2 (mod 4)` (verified computationally for `n ≤ 24` except `n = 18`; open for
  `n = 18` and `n ≥ 26`).
-/

namespace OMA.R_aist_apn_x3_trace_ccz_permutation_R1

open OMA.S_aist_apn_x3_trace_ccz_permutation

/-- Case `4 ∣ n` (Göloğlu–Pavlů 2021): `F_a` is not CCZ-equivalent to any permutation. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → ∀ a : GaloisField 2 n, a ≠ 0 →
    ¬ ∃ g : GaloisField 2 n → GaloisField 2 n,
      CCZEquiv n (F n a) g ∧ Function.Bijective g

/-- Case `n ≡ 2 (mod 4)` (contains open cases `n = 18` and `n ≥ 26`): `F_a` is not
CCZ-equivalent to any permutation. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 = 2 → ∀ a : GaloisField 2 n, a ≠ 0 →
    ¬ ∃ g : GaloisField 2 n → GaloisField 2 n,
      CCZEquiv n (F n a) g ∧ Function.Bijective g

theorem main : H1 → H2 → type_of% @OMA.S_aist_apn_x3_trace_ccz_permutation.main := by
  intro h1 h2 n hn_pos hn_even a ha
  rcases hn_even with ⟨k, rfl⟩
  by_cases hk : Even k
  · rcases hk with ⟨m, rfl⟩
    exact h1 (m + m + (m + m)) hn_pos ⟨m, by omega⟩ a ha
  · have hmod : (k + k) % 4 = 2 := by
      rcases Nat.not_even_iff_odd.mp hk with ⟨m, rfl⟩
      omega
    exact h2 (k + k) hn_pos hmod a ha

end OMA.R_aist_apn_x3_trace_ccz_permutation_R1
