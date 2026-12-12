import OMAStatements.S_mo_500007

/-!
# Reduction mo-500007.R1: the moduli `k ≤ 2` reduce to the plain non-Wieferich statement

For modulus `k = 1` the residue condition is empty. For `k = 2` it only says that `p` is odd,
because `b` coprime to `2` is odd, and dropping the single prime `2` changes nothing about
infiniteness. `main` proves both of these. Both small moduli therefore follow from the classical
open problem (known under abc, Silverman 1988) of infinitely many non-Wieferich primes to base `a`.
Genuine arithmetic progressions are those of modulus `k ≥ 3`.

* `H1`: for every `a ≥ 2` there are infinitely many primes `p` with `a^(p-1) ≢ 1 (mod p²)`;
* `H2`: the statement for every modulus `k ≥ 3`.
-/

namespace OMA.R_mo_500007_R1

/-- Infinitely many non-Wieferich primes to every base `a ≥ 2`. -/
def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ a → {p : ℕ | p.Prime ∧ ¬ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}.Infinite

/-- Infinitely many non-Wieferich primes in every coprime class of modulus `k ≥ 3`. -/
def H2 : Prop :=
  ∀ a k b : ℕ, 2 ≤ a → 3 ≤ k → Nat.Coprime b k →
    {p : ℕ | p.Prime ∧ p % k = b % k ∧ ¬ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_500007.main := by
  intro h1 h2 a k b ha hk hb
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · refine (h1 a ha).mono ?_
    intro p hp
    exact ⟨hp.1, by simp only [Nat.mod_one], hp.2⟩
  · have hb2 : b % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ b := by omega
      have := Nat.dvd_gcd h2 (dvd_refl 2)
      rw [Nat.Coprime.gcd_eq_one hb] at this
      norm_num at this
    refine ((h1 a ha).diff (Set.finite_singleton 2)).mono ?_
    rintro p ⟨⟨hp, hw⟩, hne⟩
    have hp2 : p ≠ 2 := hne
    have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    exact ⟨hp, by omega, hw⟩
  · exact h2 a k b ha hk3 hb

end OMA.R_mo_500007_R1
