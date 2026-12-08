import OMAStatements.S_oeis_a248142

-- Reduction oeis-a248142.R1 of A248142: Least positive integer m such that m + n divides A(m) + A(n), where A(.) is given by A005259.
-- Credit: @perturbedmuffin
-- Idea (criterion from the fleet worker 3 note on this problem): for a prime p and j < p the Apery
-- numbers satisfy A(p-1-j) = A(j) (mod p). Indeed T(n,k) = C(n,k) C(n+k,k) obeys
-- T(n,k+1) (k+1)^2 = T(n,k) (n(n+1) - k(k+1)), so mod p (k < p) it only depends on n(n+1), and
-- (p-1-j)(p-j) = j(j+1) (mod p); T(n,k) = 0 for n < k < p. Hence if a prime p > n divides
-- A(n) + A(n-1), then m = p - n > 0 works: m + n = p and A(m) = A(p-1-(n-1)) = A(n-1) (mod p).
-- main proves this reflection lemma in ZMod p. H1 is the finite range 1 <= n <= 13 (least primes
-- 2, 3, 11, 5741, 17, 29, 571, 11, 4003, 61357, 13, 17, 61). H2 is the open tail n >= 14, i.e.
-- A(n) + A(n-1) is not n-smooth (checked exactly for all n <= 2500; it is about 33.97^n, so this is
-- plausible by size but needs control of v_p(A(n) + A(n-1)) for all primes p <= n).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a248142_R1
open OMA.S_oeis_a248142

private theorem T_succ (n k : ℕ) :
    n.choose (k + 1) * (n + k + 1).choose (k + 1) * ((k + 1) * (k + 1)) =
      n.choose k * (n + k).choose k * ((n - k) * (n + k + 1)) := by
  have h1 := Nat.choose_succ_right_eq n k
  have h2 := Nat.add_one_mul_choose_eq (n + k) k
  calc n.choose (k + 1) * (n + k + 1).choose (k + 1) * ((k + 1) * (k + 1))
      = (n.choose (k + 1) * (k + 1)) * ((n + k + 1).choose (k + 1) * (k + 1)) := by ring
    _ = (n.choose k * (n - k)) * ((n + k + 1) * (n + k).choose k) := by rw [h1, h2]
    _ = n.choose k * (n + k).choose k * ((n - k) * (n + k + 1)) := by ring

/-- `g x k` is `prod_{i=1..k} (x - (i-1) i) / i^2`; with `x = n (n+1)` it is `C(n,k) C(n+k,k)` mod p. -/
private def g {p : ℕ} (x : ZMod p) : ℕ → ZMod p
  | 0 => 1
  | k + 1 => g x k * (x - (k : ZMod p) * ((k : ZMod p) + 1)) * (((k : ZMod p) + 1) ^ 2)⁻¹

private theorem T_cast {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ∀ k : ℕ, k < p →
      ((n.choose k * (n + k).choose k : ℕ) : ZMod p) = g ((n : ZMod p) * ((n : ZMod p) + 1)) k := by
  intro k
  induction k with
  | zero => intro _; simp [g]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hne : ((k : ZMod p) + 1) ≠ 0 := by
      have h : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      exact_mod_cast h
    have hT := congrArg (Nat.cast : ℕ → ZMod p) (T_succ n k)
    have hkey : ((n.choose k * (n + k).choose k * ((n - k) * (n + k + 1)) : ℕ) : ZMod p) =
        ((n.choose k * (n + k).choose k : ℕ) : ZMod p) *
          ((n : ZMod p) * ((n : ZMod p) + 1) - (k : ZMod p) * ((k : ZMod p) + 1)) := by
      rcases le_or_gt k n with hkn | hkn
      · push_cast [Nat.cast_sub hkn]
        ring
      · rw [Nat.choose_eq_zero_of_lt hkn]
        simp
    rw [hkey] at hT
    show ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ZMod p) = _
    rw [show n + (k + 1) = n + k + 1 by ring]
    simp only [g]
    rw [← ih']
    have hsq : ((k : ZMod p) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    rw [eq_mul_inv_iff_mul_eq₀ hsq]
    push_cast at hT ⊢
    linear_combination hT

private theorem A_cast {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : n < p) :
    ((A n : ℕ) : ZMod p) =
      ∑ k ∈ Finset.range p, g ((n : ZMod p) * ((n : ZMod p) + 1)) k ^ 2 := by
  have hsub : Finset.range (n + 1) ⊆ Finset.range p := Finset.range_subset_range.mpr (by omega)
  have hext : ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n + k).choose k ^ 2 =
      ∑ k ∈ Finset.range p, n.choose k ^ 2 * (n + k).choose k ^ 2 := by
    apply Finset.sum_subset hsub
    intro k _ hk'
    have hnk : n < k := by
      simp only [Finset.mem_range] at hk'
      omega
    simp [Nat.choose_eq_zero_of_lt hnk]
  unfold A
  rw [hext]
  push_cast
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkp : k < p := Finset.mem_range.mp hk
  rw [← T_cast n k hkp]
  push_cast
  ring

private theorem reflect {p : ℕ} [Fact p.Prime] (j : ℕ) (hj : j < p) :
    ((A (p - 1 - j) : ℕ) : ZMod p) = ((A j : ℕ) : ZMod p) := by
  rw [A_cast (p - 1 - j) (by omega), A_cast j hj]
  have hx : (((p - 1 - j : ℕ) : ZMod p)) * (((p - 1 - j : ℕ) : ZMod p) + 1) =
      (j : ZMod p) * ((j : ZMod p) + 1) := by
    have h1 : 1 ≤ p - j := by omega
    rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + j ≤ p), ZMod.natCast_self]
    push_cast
    ring
  rw [hx]

private theorem criterion {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : n < p)
    (hdvd : p ∣ A n + A (n - 1)) : ∃ m : ℕ, 0 < m ∧ m + n ∣ A m + A n := by
  have := Fact.mk hp
  refine ⟨p - n, by omega, ?_⟩
  rw [show p - n + n = p by omega]
  rw [← ZMod.natCast_eq_zero_iff] at hdvd ⊢
  have hm : p - n = p - 1 - (n - 1) := by omega
  have hr := reflect (p := p) (n - 1) (by omega)
  rw [← hm] at hr
  push_cast at hdvd ⊢
  rw [hr]
  linear_combination hdvd

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 13 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ A n + A (n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 13 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ A n + A (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248142.main := by
  intro h1 h2 n hn
  have hp : ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ A n + A (n - 1) := by
    by_cases hN : n ≤ 13
    · exact h1 n hn hN
    · exact h2 n (by omega)
  obtain ⟨p, hp, hnp, hdvd⟩ := hp
  exact criterion hn hp hnp hdvd

end OMA.R_oeis_a248142_R1
