import OMAStatements.S_arxiv_2502_20935
import Mathlib

/-!
The conjecture holds with `q = 0`. For even `n` take `x₀ = n / 2` and `t₀ = 1`: then
`4 x₀ - n = n` and both terms equal `n^2`. For odd `n` choose `x₀` with `4 x₀ - n = ±1`
(`x₀ = (n - 1) / 4` or `(n + 1) / 4`) and `t₀ = 2 n x₀`: then both terms equal `t₀^2`.
-/

/-- Even `n`: take `x₀ = n / 2`, `t₀ = 1`, `q = 0`. -/
private lemma even_case (k : ℕ) (hk : 1 ≤ k) :
    ∃ x₀ t₀ : ℕ, 0 < x₀ ∧ 0 < t₀ ∧
      ∃ q : ℕ, (t₀ : ℤ) ^ 2 * (4 * (x₀ : ℤ) - ((2 * k : ℕ) : ℤ)) ^ 2
        - 2 * ((2 * k : ℕ) : ℤ) * x₀ * t₀ = (q : ℤ) ^ 2 :=
  ⟨k, 1, hk, one_pos, 0, by push_cast; ring⟩

/-- `n = 4 k + 1`: take `x₀ = k`, `t₀ = 2 n k`, `q = 0` (here `4 x₀ - n = -1`). -/
private lemma one_mod_four_case (k : ℕ) (hk : 1 ≤ k) :
    ∃ x₀ t₀ : ℕ, 0 < x₀ ∧ 0 < t₀ ∧
      ∃ q : ℕ, (t₀ : ℤ) ^ 2 * (4 * (x₀ : ℤ) - ((4 * k + 1 : ℕ) : ℤ)) ^ 2
        - 2 * ((4 * k + 1 : ℕ) : ℤ) * x₀ * t₀ = (q : ℤ) ^ 2 :=
  ⟨k, 2 * (4 * k + 1) * k, hk, by positivity, 0, by push_cast; ring⟩

/-- `n = 4 k + 3`: take `x₀ = k + 1`, `t₀ = 2 n (k + 1)`, `q = 0` (here `4 x₀ - n = 1`). -/
private lemma three_mod_four_case (k : ℕ) :
    ∃ x₀ t₀ : ℕ, 0 < x₀ ∧ 0 < t₀ ∧
      ∃ q : ℕ, (t₀ : ℤ) ^ 2 * (4 * (x₀ : ℤ) - ((4 * k + 3 : ℕ) : ℤ)) ^ 2
        - 2 * ((4 * k + 3 : ℕ) : ℤ) * x₀ * t₀ = (q : ℤ) ^ 2 :=
  ⟨k + 1, 2 * (4 * k + 3) * (k + 1), by omega, by positivity, 0, by push_cast; ring⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_20935.main := by
  intro n hn
  obtain ⟨k, rfl | rfl | rfl | rfl⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨
      n = 4 * k + 3 := ⟨n / 4, by omega⟩
  · have h := even_case (2 * k) (by omega)
    rwa [show 2 * (2 * k) = 4 * k by ring] at h
  · exact one_mod_four_case k (by omega)
  · have h := even_case (2 * k + 1) (by omega)
    rwa [show 2 * (2 * k + 1) = 4 * k + 2 by ring] at h
  · exact three_mod_four_case k
