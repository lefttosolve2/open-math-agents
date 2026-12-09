import Mathlib

/-! Every positive cubefull number is a cube times a fourth power times a fifth power. -/

namespace CubeCheck
open Finset

/-- Every prime factor occurs to at least the third power. This specializes
the formal-conjectures definition of Nat.Full at three. -/
def Cubefull (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^3 ∣ n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/305ce9bb707b48e7fa50bd6cc6c8a2fefbacba94/reductions/Erdos366.erdos_366.variants.weaker.R2.lean#L22-L60 (via LTS Wiki)
theorem exists_power_product {n : ℕ} (hn : 0 < n) (hf : Cubefull n) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n = a^3*b^4*c^5 := by
  let e := n.factorization
  let A (p : ℕ) := p ^ (e p / 3 - if e p % 3 = 0 then 0 else 1)
  let B (p : ℕ) := if e p % 3 = 1 then p else 1
  let C (p : ℕ) := if e p % 3 = 2 then p else 1
  let P := n.primeFactors
  have hp (p : ℕ) (h : p ∈ P) := (Nat.mem_primeFactors.mp h).1
  have hpos (p : ℕ) (h : p ∈ P) := (hp p h).pos
  have hA : 0 < ∏ p ∈ P, A p := Finset.prod_pos (fun p h => pow_pos (hpos p h) _)
  have hB : 0 < ∏ p ∈ P, B p := Finset.prod_pos (fun p h => by dsimp [B]; split; exact hpos p h; decide)
  have hC : 0 < ∏ p ∈ P, C p := Finset.prod_pos (fun p h => by dsimp [C]; split; exact hpos p h; decide)
  refine ⟨∏ p ∈ P,A p,∏ p ∈ P,B p,∏ p ∈ P,C p,hA,hB,hC,?_⟩
  rw [← prod_pow,← prod_pow,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
  change (∏ p ∈ P,p ^ e p) = _
  apply prod_congr rfl
  intro p hpP
  have he : 3 ≤ e p := ((hp p hpP).pow_dvd_iff_le_factorization hn.ne').mp (hf p hpP)
  have hnorm (j : ℕ) (hj : j < 3) (h : e p % 3 = j) :
      e p = (e p/3 - if j=0 then 0 else 1)*3 +
        (if j=1 then 4 else 0) + (if j=2 then 5 else 0) := by
    interval_cases j <;> simp_all <;> omega
  have hmod : e p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  by_cases hz : e p % 3 = 0
  · have h : (e p/3)*3 = e p := by omega
    simp [A,B,C,hz,← pow_mul,h]
  by_cases ho : e p % 3 = 1
  · simp [A,B,C,ho,← pow_mul,← pow_add]
    congr 1
    have h := hnorm _ (by norm_num) ho
    simp at h
    omega
  have ht : e p % 3 = 2 := by omega
  simp [A,B,C,ht,← pow_mul,← pow_add]
  congr 1
  have h := hnorm _ (by norm_num) ht
  simp at h
  omega

end CubeCheck
