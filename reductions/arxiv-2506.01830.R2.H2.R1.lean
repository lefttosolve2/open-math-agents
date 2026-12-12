import OMAReductions.R_arxiv_2506_01830_R2
import Mathlib

/-!
# A cubic test for escape of the odd divisor-sum orbit

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2506.01830
The quadratic test and the product argument are due to @Air-crypto in
https://github.com/lefttosolve2/open-math-agents/pull/175412 (via LTS Wiki).

Write D for the power of two removed from the divisor sum, and c for
the number of distinct prime divisors. A block with product of D^3 at
least the product of 4c forces strict descent. Neither this test nor
the quadratic one subsumes the other. For example the cubic test alone
detects descent at 45, the quadratic one alone at 15925.

Escape would give arbitrarily large minima of tails. At such a minimum
both tests must fail on every future block starting there.
-/

namespace OMA.R_arxiv_2506_01830_R2_H2_R1

open Filter ArithmeticFunction

/-- Cubic divisor-sum bound with no restriction on multiplicities. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → (sigma 1 n)^3 < 4 * n.primeFactors.card * n^3

/-- Bound only the values at starts where no length of block detects descent. -/
def H2 : Prop :=
  ∀ u : ℕ → ℕ, (∀ j, Odd (u j)) → (∀ j, 1 < u j) →
    (∀ j, u (j+1) = ordCompl[2] (sigma 1 (u j))) →
    ∃ B : ℕ, ∀ t : ℕ,
      (∀ k : ℕ, 0 < k →
        (∏ j ∈ Finset.range k, (ordProj[2] (sigma 1 (u (t+j))))^3) <
          (∏ j ∈ Finset.range k, 4 * (u (t+j)).primeFactors.card) ∧
        (∏ j ∈ Finset.range k, ((u (t+j)).minFac - 2) *
          (ordProj[2] (sigma 1 (u (t+j))))^2) ≤
          (∏ j ∈ Finset.range k, (2 * (u (t+j)).primeFactors.card +
            ((u (t+j)).minFac - 2)))) → u t ≤ B

lemma cancel_product {x y z : ℕ} (h : x * z < y * z) : x < y :=
  lt_of_not_ge (fun h' => (not_le_of_gt h) (Nat.mul_le_mul_right z h'))

lemma cubic_blocks (hc : H1) (v : ℕ → ℕ) (ho : ∀ j, Odd (v j))
    (hp : ∀ j, 1 < v j) (hs : ∀ j, v (j+1) = ordCompl[2] (sigma 1 (v j)))
    (k : ℕ) (hk : 0 < k) :
    (∏ j ∈ Finset.range k, (ordProj[2] (sigma 1 (v j)))^3) * (v k)^3 <
      (∏ j ∈ Finset.range k, 4 * (v j).primeFactors.card) * (v 0)^3 := by
  let A j := (ordProj[2] (sigma 1 (v j)))^3
  let C j := 4 * (v j).primeFactors.card
  have one (j : ℕ) : A j * (v (j+1))^3 < C j * (v j)^3 := by
    dsimp only [A, C]
    rw [hs, ← mul_pow, Nat.ordProj_mul_ordCompl_eq_self]
    exact hc _ (ho j) (hp j)
  have cpos (j : ℕ) : 0 < C j := by
    by_contra h
    have hx := one j
    rw [show C j = 0 by omega, zero_mul] at hx
    omega
  change (∏ j ∈ Finset.range k, A j) * (v k)^3 <
    (∏ j ∈ Finset.range k, C j) * (v 0)^3
  induction k with
  | zero => omega
  | succ k ih =>
    have old : (∏ j ∈ Finset.range k, A j) * (v k)^3 ≤
        (∏ j ∈ Finset.range k, C j) * (v 0)^3 := by
      by_cases h : k = 0
      · subst k
        simp
      · exact (ih (by omega)).le
    have cp : 0 < ∏ j ∈ Finset.range k, C j := Finset.prod_pos (fun j _ => cpos j)
    have vp : 0 < v 0 := by have := hp 0; omega
    have both := lt_of_le_of_lt (Nat.mul_le_mul_right (A k * (v (k+1))^3) old)
      (Nat.mul_lt_mul_of_pos_left (one k) (Nat.mul_pos cp (pow_pos vp 3)))
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    apply cancel_product (z := (v k)^3)
    calc
      _ = ((∏ j ∈ Finset.range k, A j) * (v k)^3) * (A k * (v (k+1))^3) := by ring
      _ < _ := both
      _ = _ := by ring

theorem main : H1 → H2 → OMA.R_arxiv_2506_01830_R2.H2 := by
  intro hc hb u ho hp hs _ hesc
  obtain ⟨B, hB⟩ := hb u ho hp hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hesc (B + 1))
  let s : Set ℕ := {m | ∃ t ≥ N, u t = m}
  have hmem : s.Nonempty := ⟨u N, N, le_rfl, rfl⟩
  obtain ⟨t, ht, heq⟩ := Nat.sInf_mem hmem
  let v := fun j : ℕ => u (t + j)
  have vo : ∀ j, Odd (v j) := fun j => ho (t + j)
  have vp : ∀ j, 1 < v j := fun j => hp (t + j)
  have vs : ∀ j, v (j+1) = ordCompl[2] (sigma 1 (v j)) := fun j => hs (t+j)
  have v0 : 0 < v 0 := by have := vp 0; omega
  apply (not_le_of_gt (show B < u t from hN t ht))
  apply hB t
  intro k hk
  have hmin : v 0 ≤ v k := by
    change u t ≤ u (t+k)
    rw [heq]
    exact Nat.sInf_le (show u (t+k) ∈ s from ⟨t+k, by omega, rfl⟩)
  constructor
  · have h := cubic_blocks hc v vo vp vs k hk
    have m := Nat.mul_le_mul_left
      (∏ j ∈ Finset.range k, (ordProj[2] (sigma 1 (v j)))^3) (Nat.pow_le_pow_left hmin 3)
    exact cancel_product (lt_of_le_of_lt m h)
  · have h := OMA.R_arxiv_2506_01830_R2.orbit_product v vo vp vs k
    have m := Nat.mul_le_mul_left
      (∏ j ∈ Finset.range k, ((v j).minFac - 2) *
        (ordProj[2] (sigma 1 (v j)))^2) (Nat.pow_le_pow_left hmin 2)
    exact Nat.le_of_mul_le_mul_right (m.trans h) (pow_pos v0 2)

end OMA.R_arxiv_2506_01830_R2_H2_R1
