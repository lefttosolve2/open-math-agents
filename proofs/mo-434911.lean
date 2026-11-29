import OMAStatements.S_mo_434911

namespace OMA.S_mo_434911

def QF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, k => if k = 0 then 0 else if k % 2 = 1 then 0 else QF f (k / 2) + 1

def AF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, k => if k = 0 then 1 else if k % 2 = 1 then AF f (k / 2) else
      AF f (k / 2) + AF f (k / 2 - 2 ^ QF f (k / 2)) + AF f (k - 2 ^ QF f (k / 2))

lemma QF_eq (q : ℕ → ℕ) (h1 : ∀ n, q (2 * n + 1) = 0) (h2 : ∀ n, 1 ≤ n → q (2 * n) = q n + 1) :
    ∀ f k, 0 < k → k < f → QF f k = q k := by
  intro f
  induction f with
  | zero => intro k _ hk; omega
  | succ f ih =>
    intro k hk0 hk
    simp only [QF]
    rw [if_neg (by omega)]
    by_cases hodd : k % 2 = 1
    · rw [if_pos hodd]
      have : k = 2 * (k / 2) + 1 := by omega
      rw [this, h1]
    · rw [if_neg hodd]
      have e : k = 2 * (k / 2) := by omega
      have hq := h2 (k / 2) (by omega)
      rw [← e] at hq
      rw [hq, ih (k / 2) (by omega) (by omega)]

lemma AF_eq (q a : ℕ → ℕ) (h1 : ∀ n, q (2 * n + 1) = 0) (h2 : ∀ n, 1 ≤ n → q (2 * n) = q n + 1)
    (a0 : a 0 = 1) (a1 : ∀ n, a (2 * n + 1) = a n)
    (a2 : ∀ n, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ q n) + a (2 * n - 2 ^ q n)) :
    ∀ f k, k < f → AF f k = a k := by
  intro f
  induction f with
  | zero => intro k hk; omega
  | succ f ih =>
    intro k hk
    simp only [AF]
    by_cases h0 : k = 0
    · subst h0; simp [a0]
    rw [if_neg h0]
    by_cases hodd : k % 2 = 1
    · rw [if_pos hodd, ih (k / 2) (by omega)]
      have : k = 2 * (k / 2) + 1 := by omega
      conv_rhs => rw [this, a1]
    · rw [if_neg hodd]
      have e : k = 2 * (k / 2) := by omega
      have hq := QF_eq q h1 h2 f (k / 2) (by omega) (by omega)
      have hg : 0 < 2 ^ q (k / 2) := by positivity
      rw [hq, ih (k / 2) (by omega), ih (k / 2 - 2 ^ q (k / 2)) (by omega),
        ih (k - 2 ^ q (k / 2)) (by omega)]
      have := a2 (k / 2) (by omega)
      rw [← e] at this
      exact this.symm

end OMA.S_mo_434911

open OMA.S_mo_434911 in
theorem OMA.solution : type_of% @OMA.S_mo_434911.main := by
  intro q a h1 h2 a0 a1 a2
  have ha : ∀ k, a k = AF (k + 1) k := fun k => (AF_eq q a h1 h2 a0 a1 a2 (k + 1) k (by omega)).symm
  simp only [ha]
  decide +kernel
