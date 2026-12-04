import OMAStatements.S_mo_416024

-- Problem: Solving x^k + y^k + z^k = w^k non-trivially (infinitely many primitive solutions for k = 3)
-- Upstream: formal-conjectures statements/mo-416024.lean:0 (declaration OMA.S_mo_416024.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Ramanujan's family (3n^2+5n-5)^3 + (4n^2-4n+6)^3 + (5n^2-5n-3)^3 = (6n^2-4n+4)^3 at n = 21 (m + 1):
-- A = 1323 m^2 + 2751 m + 1423, B = 1764 m^2 + 3444 m + 1686, C = 2205 m^2 + 4305 m + 2097,
-- D = 2646 m^2 + 5208 m + 2566. Since (63 m + 71) D = 42 + (126 m + 128) A the gcd divides 42, and
-- A is odd and congruent to 16 mod 21, so the gcd is 1. A is strictly increasing in m.

namespace OMA.Mo416024

def A (m : ℕ) : ℕ := 1323 * m ^ 2 + 2751 * m + 1423
def B (m : ℕ) : ℕ := 1764 * m ^ 2 + 3444 * m + 1686
def C (m : ℕ) : ℕ := 2205 * m ^ 2 + 4305 * m + 2097
def D (m : ℕ) : ℕ := 2646 * m ^ 2 + 5208 * m + 2566

theorem cubes (m : ℕ) : A m ^ 3 + B m ^ 3 + C m ^ 3 = D m ^ 3 := by
  unfold A B C D
  ring

theorem bezout (m : ℕ) : (63 * m + 71) * D m = 42 + (126 * m + 128) * A m := by
  unfold A D
  ring

theorem A_coprime (m : ℕ) : Nat.Coprime 42 (A m) := by
  have h21 : A m = 21 * (63 * m ^ 2 + 131 * m + 67) + 16 := by
    unfold A
    ring
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
  have hodd : A m = 2 * (1323 * t + 714 * m + 711) + 1 := by
    unfold A
    have : m ^ 2 + m = t + t := by
      rw [← ht]
      ring
    nlinarith
  have h2 : Nat.Coprime 2 (A m) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have h3 : Nat.Coprime 3 (A m) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
  have h7 : Nat.Coprime 7 (A m) :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)).mpr (by omega)
  have h := (h2.mul_left h3).mul_left h7
  exact h

theorem primitive (m : ℕ) : Nat.gcd (Nat.gcd (A m) (B m)) (Nat.gcd (C m) (D m)) = 1 := by
  have hA : Nat.gcd (Nat.gcd (A m) (B m)) (Nat.gcd (C m) (D m)) ∣ A m :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hD : Nat.gcd (Nat.gcd (A m) (B m)) (Nat.gcd (C m) (D m)) ∣ D m :=
    (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have h42 : Nat.gcd (Nat.gcd (A m) (B m)) (Nat.gcd (C m) (D m)) ∣ 42 := by
    have h1 : Nat.gcd (Nat.gcd (A m) (B m)) (Nat.gcd (C m) (D m)) ∣
        42 + (126 * m + 128) * A m := by
      rw [← bezout]
      exact Dvd.dvd.mul_left hD _
    exact (Nat.dvd_add_left (Dvd.dvd.mul_left hA _)).mp h1
  exact Nat.dvd_one.mp ((A_coprime m) ▸ Nat.dvd_gcd h42 hA)

end OMA.Mo416024

open OMA.Mo416024 in
theorem OMA.solution : type_of% @OMA.S_mo_416024.main := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (A m, B m, C m, D m)) ?_ ?_
  · intro m m' h
    have hA : A m = A m' := congrArg Prod.fst h
    unfold A at hA
    rcases lt_trichotomy m m' with hlt | heq | hgt
    · exfalso
      have := Nat.pow_lt_pow_left hlt (two_ne_zero)
      omega
    · exact heq
    · exfalso
      have := Nat.pow_lt_pow_left hgt (two_ne_zero)
      omega
  · intro m
    refine ⟨by unfold A; positivity, by unfold B; positivity, by unfold C; positivity,
      by unfold D; positivity, primitive m, cubes m⟩
