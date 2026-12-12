import OMAStatements.S_oeis_a255257

/-!
Source: https://oeis.org/A255257

The coefficient at `k` is the signed count of representations of `8*k+1`
by `(2*j+1)^2 + 16*a^2 + 16*b^2`. Its square counts ordered pairs of
representations with the same sign positively and those with opposite signs
negatively. Separate these two unsigned counting problems.
-/

namespace OMA.R_oeis_a255257_R1

open OMA.S_oeis_a255257 Filter
open scoped Topology

private theorem shell_equation (j x y k : ℕ) :
    (2 * j + 1) ^ 2 + 16 * x ^ 2 + 16 * y ^ 2 = 8 * k + 1 ↔
      j * (j + 1) / 2 + 2 * x ^ 2 + 2 * y ^ 2 = k := by
  have hdiv : 2 ∣ j * (j + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self j)
  have htri := Nat.div_mul_cancel hdiv
  have hsquare : (2 * j + 1) ^ 2 = 4 * (j * (j + 1)) + 1 := by ring
  rw [hsquare]
  omega

private theorem coefficient_shell (k : ℕ) :
    let shell := ((Finset.range (k + 1)) ×ˢ
      ((Finset.Icc (-(k : ℤ)) k) ×ˢ (Finset.Icc (-(k : ℤ)) k))).filter
      (fun v : ℕ × ℤ × ℤ => (2 * v.1 + 1) ^ 2 + 16 * v.2.1.natAbs ^ 2 +
        16 * v.2.2.natAbs ^ 2 = 8 * k + 1)
    (thetaCoefficient k : ℝ) = ∑ v ∈ shell,
      if Even (v.2.1.natAbs ^ 2 + v.2.2.natAbs ^ 2) then (1 : ℝ) else -1 := by
  dsimp only
  rw [Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_product, shell_equation]
  unfold thetaCoefficient
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : j * (j + 1) / 2 + 2 * x.natAbs ^ 2 + 2 * y.natAbs ^ 2 = k
  · simp [h, neg_one_pow_eq_ite]
  · simp [h]

private theorem parity_pair_square {α : Type*} [DecidableEq α] (s : Finset α)
    (e : α → Prop) [DecidablePred e] :
    (∑ x ∈ s, if e x then (1 : ℝ) else -1) ^ 2 =
      (((s ×ˢ s).filter (fun p => e p.1 ↔ e p.2)).card : ℝ) -
        (((s ×ˢ s).filter (fun p => ¬ (e p.1 ↔ e p.2))).card : ℝ) := by
  rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_product']
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨x, y⟩ _
  by_cases hx : e x <;> by_cases hy : e y <;> simp [hx, hy]

/-- The normalized number of ordered representation pairs with matching
parity of `a²+b²` has a finite limit. -/
def H1 : Prop := by
  classical
  let shell := fun k : ℕ => ((Finset.range (k + 1)) ×ˢ
      ((Finset.Icc (-(k : ℤ)) k) ×ˢ (Finset.Icc (-(k : ℤ)) k))).filter
      (fun v : ℕ × ℤ × ℤ => (2 * v.1 + 1) ^ 2 + 16 * v.2.1.natAbs ^ 2 +
        16 * v.2.2.natAbs ^ 2 = 8 * k + 1)
  let e := fun v : ℕ × ℤ × ℤ => Even (v.2.1.natAbs ^ 2 + v.2.2.natAbs ^ 2)
  let moment := fun N : ℕ => (∑ i ∈ Finset.range N,
    (((shell (i + 1) ×ˢ shell (i + 1)).filter (fun p => e p.1 ↔ e p.2)).card : ℝ)) /
      (N : ℝ) ^ (3 / 2 : ℝ)
  exact ∃ L : ℝ, Tendsto moment atTop (𝓝 L)

/-- The opposite-parity pair moment has a limit whose difference from the
matching-parity limit falls in the reported interval. -/
def H2 : Prop := by
  classical
  let shell := fun k : ℕ => ((Finset.range (k + 1)) ×ˢ
      ((Finset.Icc (-(k : ℤ)) k) ×ˢ (Finset.Icc (-(k : ℤ)) k))).filter
      (fun v : ℕ × ℤ × ℤ => (2 * v.1 + 1) ^ 2 + 16 * v.2.1.natAbs ^ 2 +
        16 * v.2.2.natAbs ^ 2 = 8 * k + 1)
  let e := fun v : ℕ × ℤ × ℤ => Even (v.2.1.natAbs ^ 2 + v.2.2.natAbs ^ 2)
  let moment := fun (matchParity : Bool) (N : ℕ) => (∑ i ∈ Finset.range N,
    (((shell (i + 1) ×ˢ shell (i + 1)).filter
      (fun p => if matchParity then (e p.1 ↔ e p.2) else ¬ (e p.1 ↔ e p.2))).card : ℝ)) /
      (N : ℝ) ^ (3 / 2 : ℝ)
  exact ∃ D : ℝ, Tendsto (moment false) atTop (𝓝 D) ∧
    3147 / 1000 ≤ limUnder atTop (moment true) - D ∧
    limUnder atTop (moment true) - D < 3148 / 1000

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a255257.main := by
  classical
  intro hmatch hopp
  let shell := fun k : ℕ => ((Finset.range (k + 1)) ×ˢ
      ((Finset.Icc (-(k : ℤ)) k) ×ˢ (Finset.Icc (-(k : ℤ)) k))).filter
      (fun v : ℕ × ℤ × ℤ => (2 * v.1 + 1) ^ 2 + 16 * v.2.1.natAbs ^ 2 +
        16 * v.2.2.natAbs ^ 2 = 8 * k + 1)
  let e := fun v : ℕ × ℤ × ℤ => Even (v.2.1.natAbs ^ 2 + v.2.2.natAbs ^ 2)
  let same := fun k : ℕ => (((shell k ×ˢ shell k).filter (fun p => e p.1 ↔ e p.2)).card : ℝ)
  let opp := fun k : ℕ => (((shell k ×ˢ shell k).filter (fun p => ¬ (e p.1 ↔ e p.2))).card : ℝ)
  let mean := fun f : (ℕ → ℝ) => fun N : ℕ => (∑ i ∈ Finset.range N, f (i + 1)) /
    (N : ℝ) ^ (3 / 2 : ℝ)
  obtain ⟨L, hL⟩ := hmatch
  obtain ⟨D, hD, hlo, hhi⟩ := hopp
  have hl : Tendsto (mean same) atTop (𝓝 L) := hL
  have hd : Tendsto (mean opp) atTop (𝓝 D) := by simpa only [Bool.false_eq_true, if_false] using hD
  have hlo' : 3147 / 1000 ≤ limUnder atTop (mean same) - D := by
    simpa only [if_true] using hlo
  have hhi' : limUnder atTop (mean same) - D < 3148 / 1000 := by
    simpa only [if_true] using hhi
  rw [hl.limUnder_eq] at hlo' hhi'
  have hpoint (k : ℕ) : (thetaCoefficient k : ℝ) ^ 2 = same k - opp k := by
    rw [coefficient_shell k]
    exact parity_pair_square (shell k) e
  refine ⟨L - D, hlo', hhi', (hl.sub hd).congr fun N => ?_⟩
  simp only [mean, hpoint, Finset.sum_sub_distrib, sub_div]

end OMA.R_oeis_a255257_R1
