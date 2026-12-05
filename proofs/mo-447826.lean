import OMAStatements.S_mo_447826

namespace OMA.S_mo_447826

/-- A binomial coefficient computed from factorials (fast to evaluate). -/
def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

lemma ch_eq (n k : ℕ) : n.choose k = ch n k := Nat.choose_eq_descFactorial_div_factorial n k

def alpha' (n : ℕ) : ℤ :=
  (-1) ^ n * ((ch (2 * n) n : ℕ) : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-432 : ℤ) ^ (n - j) * ((ch n j * ch (3 * j) j * ch (6 * j) (3 * j) : ℕ) : ℤ)

def beta' (n : ℕ) : ℤ :=
  (-1) ^ n * ((ch (2 * n) n : ℕ) : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-64 : ℤ) ^ (n - j) * ((ch n j * ch (2 * j) j * ch (4 * j) (2 * j) : ℕ) : ℤ)

def gamma' (n : ℕ) : ℤ :=
  (-1) ^ n * ((ch (2 * n) n : ℕ) : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-27 : ℤ) ^ (n - j) * ((ch n j * ch (2 * j) j * ch (3 * j) j : ℕ) : ℤ)

def delta' (n : ℕ) : ℤ :=
  (-1) ^ n * ((ch (2 * n) n : ℕ) : ℤ) *
    ∑ j ∈ Finset.range (n + 1), (-16 : ℤ) ^ (n - j) * ((ch n j * ch (2 * j) j * ch (2 * j) j : ℕ) : ℤ)

lemma alpha_eq : alpha = alpha' := by
  funext n; simp only [alpha, alpha', ch_eq]

lemma beta_eq : beta = beta' := by
  funext n; simp only [beta, beta', ch_eq]

lemma gamma_eq : gamma = gamma' := by
  funext n; simp only [gamma, gamma', ch_eq]

lemma delta_eq : delta = delta' := by
  funext n; simp only [delta, delta', ch_eq]

end OMA.S_mo_447826

open OMA.S_mo_447826 in
theorem OMA.solution : type_of% @OMA.S_mo_447826.main := by
  rw [alpha_eq, beta_eq, gamma_eq, delta_eq]
  decide +kernel
