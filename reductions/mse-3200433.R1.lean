import OMAStatements.S_mse_3200433

/-!
# Reduction mse-3200433.R1: the smaller row needs the larger column (`k < l`)

If `C(n, k) = C(m, l)` with `m < n`, `2 ≤ k ≤ n/2` and `2 ≤ l ≤ m/2`, then `l > k`. This is proved in
`main`: if `l ≤ k`, put `j = min k (m/2)`; then `l ≤ j`, and since `C(N, ·)` increases up to `N/2` and
`C(·, j)` strictly increases in the row for `1 ≤ j ≤ m`,
`C(m, l) ≤ C(m, j) < C(n, j) ≤ C(n, k)`, a contradiction. What is left is the classification for
`k < l`, split into the classical case `k = 2` (`C(n, 2) = C(m, l)`, which contains the six sporadic
pairs with `k = 2`) and the case `k ≥ 3`:

* `H1`: `k = 2`, `l ≥ 3`;
* `H2`: `3 ≤ k < l`.
-/

namespace OMA.R_mse_3200433_R1

open OMA.S_mse_3200433

/-- `k = 2`: every `C(n, 2) = C(m, l)` with `3 ≤ l ≤ m/2`, `m < n` is a known pair. -/
def H1 : Prop :=
  ∀ n m l : ℕ, 4 ≤ n → 3 ≤ l → 2 * l ≤ m → m < n →
    n.choose 2 = m.choose l → IsKnownPair n 2 m l

/-- `3 ≤ k < l`: every `C(n, k) = C(m, l)` with `2k ≤ n`, `2l ≤ m`, `m < n` is a known pair. -/
def H2 : Prop :=
  ∀ n k m l : ℕ, 3 ≤ k → k < l → 2 * k ≤ n → 2 * l ≤ m → m < n →
    n.choose k = m.choose l → IsKnownPair n k m l

/-- `C(N, ·)` is monotone on `[0, N/2]`. -/
theorem choose_mono_half {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N / 2) :
    N.choose a ≤ N.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- `C(·, j)` strictly increases from row `m` to a later row when `1 ≤ j ≤ m`. -/
theorem choose_lt_row {m n j : ℕ} (hmn : m < n) (hj : 1 ≤ j) (hjm : j ≤ m) :
    m.choose j < n.choose j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 : (m + 1).choose (i + 1) = m.choose i + m.choose (i + 1) := Nat.choose_succ_succ m i
  have h2 : 0 < m.choose i := Nat.choose_pos (by omega)
  have h3 : (m + 1).choose (i + 1) ≤ n.choose (i + 1) := Nat.choose_le_choose _ (by omega)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_3200433.main := by
  intro h1 h2 n k m l hk hkn hl hlm hmn he
  have hkl : k < l := by
    by_contra hle
    push_neg at hle
    have a1 : m.choose l ≤ m.choose (min k (m / 2)) :=
      choose_mono_half (le_min hle (by omega)) (min_le_right _ _)
    have a2 : m.choose (min k (m / 2)) < n.choose (min k (m / 2)) :=
      choose_lt_row hmn (le_min (by omega) (by omega)) (by omega)
    have a3 : n.choose (min k (m / 2)) ≤ n.choose k :=
      choose_mono_half (min_le_left _ _) (by omega)
    omega
  rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | h3
  · exact h1 n m l hkn (by omega) hlm hmn he
  · exact h2 n k m l h3 hkl hkn hlm hmn he

end OMA.R_mse_3200433_R1
