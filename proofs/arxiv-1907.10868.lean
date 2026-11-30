import OMAStatements.S_arxiv_1907_10868
import Mathlib

-- Problem: arXiv 1907.10868, Lemma lem:el (norms from Q(i))
-- Credit: @yhay81
-- Proof: every m j is odd, so A_j = 2 (m j)^4 + 1 = 3 mod 4 and (two-squares theorem) some prime
-- q = 3 mod 4 divides A_j to an odd power; a rational sum of two squares n has every such
-- valuation even (clear denominators: n c^2 is a sum of two integer squares). A_l divides m k for
-- l < k, so A_j, A_k are coprime and v_q(A_j A_k) = v_q(A_j) is odd for the quotient case.

namespace OMA.PArxiv1907_10868

open OMA.S_arxiv_1907_10868

theorem m_succ (j : ℕ) : m (j + 1) = ∏ l ∈ Finset.range (j + 1), (2 * m l ^ 4 + 1) := by
  rw [m, Fin.prod_univ_eq_prod_range (fun l => 2 * m l ^ 4 + 1)]

theorem m_odd : ∀ j, Odd (m j) := by
  intro j
  cases j with
  | zero => simp [m]
  | succ j =>
    rw [m_succ]
    exact Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
      (fun l _ => ⟨m l ^ 4, by ring⟩)

theorem A_mod (j : ℕ) : (2 * m j ^ 4 + 1) % 4 = 3 := by
  obtain ⟨t, ht⟩ := m_odd j
  rw [ht]; ring_nf; omega

theorem A_dvd (l k : ℕ) (h : l < k) : 2 * m l ^ 4 + 1 ∣ m k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [m_succ]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)

theorem A_cop (j k : ℕ) (hjk : j ≠ k) (q : ℕ) (hq : q.Prime) (h1 : q ∣ 2 * m j ^ 4 + 1)
    (h2 : q ∣ 2 * m k ^ 4 + 1) : False := by
  have key : ∀ a b, a < b → q ∣ 2 * m a ^ 4 + 1 → q ∣ 2 * m b ^ 4 + 1 → False := by
    intro a b hab ha hb
    have hm : q ∣ m b := ha.trans (A_dvd a b hab)
    have : q ∣ 2 * m b ^ 4 := Dvd.dvd.mul_left (dvd_pow hm (by norm_num)) 2
    have h1 : q ∣ 1 := (Nat.dvd_add_right this).1 hb
    exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h h1 h2
  · exact key k j h h2 h1

theorem ratSq (n : ℕ) (hn : n ≠ 0) (x y : ℚ) (h : x ^ 2 + y ^ 2 = n) (q : ℕ) (hq : q.Prime)
    (hq4 : q % 4 = 3) : Even (padicValNat q n) := by
  have := Fact.mk hq
  set c : ℕ := x.den * y.den with hc
  have hc0 : c ≠ 0 := by positivity
  have hX : (x.num * y.den : ℚ) = x * c := by
    rw [hc]; push_cast; rw [← Rat.mul_den_eq_num x]; ring
  have hY : (y.num * x.den : ℚ) = y * c := by
    rw [hc]; push_cast; rw [← Rat.mul_den_eq_num y]; ring
  have hZ : ((x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 : ℤ) = ((n * c ^ 2 : ℕ) : ℤ) := by
    have : ((x.num * y.den : ℤ) : ℚ) ^ 2 + ((y.num * x.den : ℤ) : ℚ) ^ 2 = (n * c ^ 2 : ℕ) := by
      push_cast at hX hY ⊢; rw [hX, hY]; linear_combination (c : ℚ) ^ 2 * h
    exact_mod_cast this
  have hN : n * c ^ 2 = (x.num * y.den).natAbs ^ 2 + (y.num * x.den).natAbs ^ 2 := by
    have := hZ
    rw [← Int.natAbs_sq (x.num * y.den), ← Int.natAbs_sq (y.num * x.den)] at this
    exact_mod_cast this.symm
  have hall := Nat.eq_sq_add_sq_iff.1 ⟨_, _, hN⟩
  by_cases hqn : q ∣ n
  · have hmem : q ∈ (n * c ^ 2).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hq, hqn.mul_right _, by positivity⟩
    have := hall q hmem hq4
    rw [padicValNat.mul hn (by positivity), padicValNat.pow] at this
    exact (Nat.even_add.1 this).2 (even_two_mul _)
  · rw [padicValNat.eq_zero_of_not_dvd hqn]; exact ⟨0, rfl⟩

theorem mod3 (A : ℕ) (hA : A % 4 = 3) :
    ∃ q, q.Prime ∧ q % 4 = 3 ∧ ¬ Even (padicValNat q A) := by
  by_contra hc
  push Not at hc
  obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_iff.2 (fun q hq hq4 =>
    hc q (Nat.prime_of_mem_primeFactors hq) hq4)
  have sq4 : ∀ t : ℕ, t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
    intro t
    rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> ring_nf <;> omega
  have := sq4 a; have := sq4 b
  omega

end OMA.PArxiv1907_10868

open OMA.S_arxiv_1907_10868 OMA.PArxiv1907_10868 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := by
  constructor
  · rintro j ⟨x, y, _, h⟩
    obtain ⟨q, hq, hq4, hodd⟩ := mod3 _ (A_mod j)
    exact hodd (ratSq _ (by positivity) x y h q hq hq4)
  · rintro j k hjk ⟨x, y, _, h⟩
    obtain ⟨q, hq, hq4, hodd⟩ := mod3 _ (A_mod j)
    have := Fact.mk hq
    have hk0 : ((2 * m k ^ 4 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * m k ^ 4 + 1 : ℕ) * x) ^ 2 + ((2 * m k ^ 4 + 1 : ℕ) * y) ^ 2 =
        (((2 * m j ^ 4 + 1) * (2 * m k ^ 4 + 1) : ℕ) : ℚ) := by
      rw [mul_pow, mul_pow, ← mul_add, h]; push_cast; field_simp
    have he := ratSq _ (by positivity) _ _ h2 q hq hq4
    rw [padicValNat.mul (by positivity) (by positivity)] at he
    have hqj : q ∣ 2 * m j ^ 4 + 1 := by
      by_contra hn; exact hodd (by rw [padicValNat.eq_zero_of_not_dvd hn]; exact ⟨0, rfl⟩)
    have hqk : ¬ q ∣ 2 * m k ^ 4 + 1 := fun hk => A_cop j k hjk q hq hqj hk
    rw [padicValNat.eq_zero_of_not_dvd hqk, add_zero] at he
    exact hodd he

