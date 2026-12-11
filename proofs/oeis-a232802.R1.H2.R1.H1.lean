import OMAReductions.R_oeis_a232802_R1_H2_R1
/-!
The direct bounded check below only needs indices through 693. Much larger
classical computational exclusions are due to B. Berndt and W. Galway,
*On the Brocard–Ramanujan Diophantine Equation n! + 1 = m²* (2000).
https://doi.org/10.1023/A:1009873805276
-/
namespace BrocardBounds

private theorem two_part_bound (n : ℕ) : 2 ^ (n.factorial.factorization 2 - 2) ≤ 2^n := by
  have h := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  norm_num at h
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- An elementary size estimate, independent of the auxiliary residue and the parity of k. -/
private theorem factorial_dominates {n k d : ℕ}
    (big : 4*(2^(2*(d+1)))^n < n.factorial) :
    let B := 2^(n.factorial.factorization 2-2)
    k ≤ B^d → n.factorial ≠ 4*(B*k-1)*(B*k) := by
  intro B small eq
  have size : B ≤ 2^n := two_part_bound n
  have bk : B*k ≤ (2^n)^(d+1) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (small.trans (Nat.pow_le_pow_left size _)) size
  have powers : ((2^n)^(d+1))^2 = (2^(2*(d+1)))^n := by
    rw [←pow_mul,←pow_mul,←pow_mul]
    congr 1
    ring
  have upper : 4*(B*k-1)*(B*k) ≤ 4*(2^(2*(d+1)))^n := by
    rw [←powers,pow_two,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul ((Nat.sub_le _ _).trans bk) bk)
  omega

/-- Along any hypothetical unbounded sequence of such factorial solutions, k
eventually exceeds *every fixed power* of normalized 2-part B. -/
theorem eventually_all_fixed_exponents (d : ℕ) : ∀ᶠ n : ℕ in Filter.atTop,
    let B := 2^(n.factorial.factorization 2-2)
    ∀ k : ℕ, n.factorial = 4*(B*k-1)*(B*k) → B^d < k := by
  have growth := Nat.eventually_mul_pow_lt_factorial_sub 4 (2^(2*(d+1))) 0
  filter_upwards [growth] with n hn
  intro B k eq
  by_contra! small
  exact factorial_dominates (d:=d) (by simpa using hn) small eq

private theorem growth_694 {n : ℕ} (hn : 694 ≤ n) : 4*256^n < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc
      _ = 256*(4*256^n) := by ring
      _ < 256*n.factorial := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (n+1)*n.factorial := Nat.mul_le_mul_right _ (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem finite_nonsquare : ∀ i : Fin 694, 8 ≤ i.val →
    (i.val.factorial+1).sqrt ^ 2 ≠ i.val.factorial+1 := by decide +kernel

/-- The cube bound holds for every n≥8, beginning immediately after the last
known factorial-square solution 7!+1=71². The finite range is recertified here. -/
theorem normalized_factor_exceeds_cube {n k : ℕ} (hn : 8≤n) :
    let B := 2^(n.factorial.factorization 2-2)
    n.factorial = 4*(B*k-1)*(B*k) → B^3 < k := by
  intro B eq
  by_contra! small
  by_cases big : 694≤n
  · exact factorial_dominates (d:=3) (by simpa using growth_694 big) small eq
  · have h := finite_nonsquare ⟨n,by omega⟩ hn
    have nz : B*k≠0 := by
      intro hz
      exact n.factorial_ne_zero (by simpa [hz] using eq)
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have sq : n.factorial+1=(2*u+1)^2 := by rw [eq,hu]; simp; ring
    exact h (by simp only [sq,Nat.sqrt_eq'])

end BrocardBounds

/-- This branch closes without using either the oddness or the cubic residue
of the parameter. -/
theorem OMA.solution : OMA.R_oeis_a232802_R1_H2_R1.H1 := by
  intro n k hn _ B _ small _ eq
  exact (Nat.not_lt_of_ge small.le) (BrocardBounds.normalized_factor_exceeds_cube (by omega : 8≤n) eq)
