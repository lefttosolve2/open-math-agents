import OMAStatements.S_oeis_a346696

-- Reduction oeis-a346696.R1 of A346696: a(n) is the least positive k such that A000041(n) divides A000041(n+k), or 0 if no such k exists.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a346696_R1

open OMA.S_oeis_a346696 (p)

/-- The cofinal divisibility consequence of Ahlgren's congruence theorem for moduli
coprime to `6`. -/
def H1 : Prop := ∀ d : ℕ, d.Coprime 6 → ∀ N : ℕ, ∃ m : ℕ, N < m ∧ d ∣ p m

/-- Lift cofinal divisibility by `d` to divisibility by `2 * d`, provided this
stronger divisibility has already occurred at some index. -/
def H2 : Prop := ∀ d : ℕ, (∃ i : ℕ, 2 * d ∣ p i) →
  (∀ N : ℕ, ∃ m : ℕ, N < m ∧ d ∣ p m) →
    ∀ N : ℕ, ∃ m : ℕ, N < m ∧ 2 * d ∣ p m

/-- The corresponding single-prime lift by `3`. -/
def H3 : Prop := ∀ d : ℕ, (∃ i : ℕ, 3 * d ∣ p i) →
  (∀ N : ℕ, ∃ m : ℕ, N < m ∧ d ∣ p m) →
    ∀ N : ℕ, ∃ m : ℕ, N < m ∧ 3 * d ∣ p m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a346696.main := by
  intro h₁ h₂ h₃
  have cofinal (d : ℕ) (hit : ∃ i : ℕ, d ∣ p i) :
      ∀ N : ℕ, ∃ m : ℕ, N < m ∧ d ∣ p m := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      have hd : 0 < d := by
        obtain ⟨i, hi⟩ := hit
        have hp : 0 < p i := Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete i⟩
        exact Nat.pos_of_dvd_of_pos hi hp
      by_cases hTwo : 2 ∣ d
      · obtain ⟨e, rfl⟩ := hTwo
        refine h₂ e hit (ih e (by omega) ?_)
        obtain ⟨i, hi⟩ := hit
        exact ⟨i, (dvd_mul_left e 2).trans hi⟩
      by_cases hThree : 3 ∣ d
      · obtain ⟨e, rfl⟩ := hThree
        refine h₃ e hit (ih e (by omega) ?_)
        obtain ⟨i, hi⟩ := hit
        exact ⟨i, (dvd_mul_left e 3).trans hi⟩
      have h2 : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hTwo).symm
      have h3 : Nat.Coprime d 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hThree).symm
      exact h₁ d (show Nat.Coprime d (2 * 3) from h2.mul_right h3)
  intro n
  obtain ⟨m, hnm, hm⟩ := cofinal (p n) ⟨n, dvd_rfl⟩ n
  refine ⟨m - n, by omega, ?_⟩
  rwa [show n + (m - n) = m by omega]

-- The iteration from a single hit was observed by @thejaytang in the desk notes.
private theorem cofinal_of_target (h : type_of% @OMA.S_oeis_a346696.main)
    {d i : ℕ} (hi : d ∣ p i) (N : ℕ) : ∃ m : ℕ, N < m ∧ d ∣ p m := by
  have later {j : ℕ} (hj : d ∣ p j) : ∃ m : ℕ, j < m ∧ d ∣ p m := by
    obtain ⟨k, hk, hd⟩ := h j
    exact ⟨j + k, by omega, hj.trans hd⟩
  induction N with
  | zero =>
    obtain ⟨m, hm, hd⟩ := later hi
    exact ⟨m, by omega, hd⟩
  | succ N ih =>
    obtain ⟨j, hj, hd⟩ := ih
    obtain ⟨m, hm, hmd⟩ := later hd
    exact ⟨m, by omega, hmd⟩

/-- Given the coprime-modulus case, the two prime lifts are equivalent to the original target. -/
theorem iff_prime_lifts (h₁ : H1) : (type_of% @OMA.S_oeis_a346696.main) ↔ H2 ∧ H3 := by
  constructor
  · intro h
    constructor
    · intro d hit _
      obtain ⟨i, hi⟩ := hit
      exact cofinal_of_target h hi
    · intro d hit _
      obtain ⟨i, hi⟩ := hit
      exact cofinal_of_target h hi
  · rintro ⟨h₂, h₃⟩
    exact main h₁ h₂ h₃

end OMA.R_oeis_a346696_R1
