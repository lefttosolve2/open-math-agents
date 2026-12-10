import OMAStatements.S_mo_230288

/-!
Pair the factors numbered `2k` and `2k+1` for `k ≥ 1`. The remaining first
factor is `3/2`. The new unsigned base differs from one by only
`2 / ((4k+1)(4k+2))`, instead of a quantity of order `1/k`.
The analytic step asks for an unordered product, and the arithmetic step
rules out algebraic values for any such product.
-/

namespace OMA.R_mo_230288_R1

open Filter OMA.S_mo_230288
open scoped Topology BigOperators

/-- Analytic step: the paired factors form a multipliable family. -/
def H1 : Prop := Multipliable (fun j : ℕ =>
  (1 - 2 / ((4 * ((j : ℝ) + 1) + 1) * (4 * ((j : ℝ) + 1) + 2))) ^ thueMorseSign (j + 1))

/-- Arithmetic step, independent of existence: no product value is algebraic. -/
def H2 : Prop := ∀ x : ℝ, HasProd (fun j : ℕ =>
  (1 - 2 / ((4 * ((j : ℝ) + 1) + 1) * (4 * ((j : ℝ) + 1) + 2))) ^ thueMorseSign (j + 1)) x →
  Transcendental ℚ x

lemma even_sign (k : ℕ) (hk : k ≠ 0) : thueMorseSign (2*k) = thueMorseSign k := by
  have h := Nat.digits_add 2 (by decide) 0 k (by decide) (Or.inr hk)
  simp [thueMorseSign, show Nat.digits 2 (2*k) = 0 :: Nat.digits 2 k by simpa using h]

lemma odd_sign (k : ℕ) : thueMorseSign (2*k+1) = - thueMorseSign k := by
  have h := Nat.digits_add 2 (by decide) 1 k (by decide) (Or.inl (by decide))
  rw [Nat.add_comm (2*k) 1]
  unfold thueMorseSign
  rw [h]
  simp [pow_add]

lemma sign_limit {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 1)) (s : ℕ → ℤ)
    (hs : ∀ n, s n = 1 ∨ s n = -1) : Tendsto (fun n => v n ^ s n) atTop (𝓝 1) := by
  have hi : Tendsto (fun n => (v n)⁻¹) atTop (𝓝 1) := by simpa using hv.inv₀ one_ne_zero
  apply tendsto_def.2
  intro U hU
  filter_upwards [hv hU, hi hU] with n hn hn'
  rcases hs n with h | h
  · simpa [h] using hn
  · simpa [h] using hn'

lemma join_limits {a : ℕ → ℝ} {x : ℝ}
    (ho : Tendsto (fun k => a (2*k+1)) atTop (𝓝 x))
    (he : Tendsto (fun k => a (2*k+2)) atTop (𝓝 x)) : Tendsto a atTop (𝓝 x) := by
  apply tendsto_def.2
  intro U hU
  obtain ⟨A,hA⟩ := eventually_atTop.1 (ho hU)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (he hU)
  refine eventually_atTop.2 ⟨2*(A+B)+2, fun m hm => ?_⟩
  by_cases h : m % 2 = 1
  · have h' : a (2*(m/2)+1) ∈ U := hA (m/2) (by omega)
    rwa [show 2*(m/2)+1 = m by omega] at h'
  · have h' : a (2*(m/2-1)+2) ∈ U := hB (m/2-1) (by omega)
    rwa [show 2*(m/2-1)+2 = m by omega] at h'

theorem main : H1 → H2 → type_of% @OMA.S_mo_230288.main := by
  intro h₁ h₂
  let base (k : ℕ) : ℝ := 2 * (k : ℝ) / (2 * (k : ℝ) + 1)
  let a (k : ℕ) : ℝ := base k ^ thueMorseSign k
  let g (j : ℕ) : ℝ :=
    (1 - 2 / ((4 * ((j : ℝ) + 1) + 1) * (4 * ((j : ℝ) + 1) + 2))) ^ thueMorseSign (j+1)
  obtain ⟨x, hx : HasProd g x⟩ := h₁
  have ht := h₂ x hx
  have step (n : ℕ) : partialProduct (n+1) = partialProduct n * a (n+1) := by
    simp [partialProduct, Finset.prod_range_succ, a, base]
  have pair (k : ℕ) : a (2*(k+1)) * a (2*(k+1)+1) = g k := by
    dsimp only [a, base, g]
    rw [even_sign _ (by omega), odd_sign, zpow_neg, ← div_eq_mul_inv, ← div_zpow]
    congr 1
    push_cast
    field_simp (disch := positivity) <;> ring
  have odd_prod (k : ℕ) : partialProduct (2*k+1) = (3/2) * ∏ i ∈ Finset.range k, g i := by
    induction k with
    | zero => norm_num [partialProduct, show thueMorseSign 1 = -1 from by decide]
    | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+1+1)+1 by omega, step, step (2*k+1), ih,
        Finset.prod_range_succ, show 2*k+1+1 = 2*(k+1) by omega,
        mul_assoc ((3/2) * _), pair, mul_assoc]
  have ho : Tendsto (fun k => partialProduct (2*k+1)) atTop (𝓝 ((3/2)*x)) := by
    simp only [odd_prod]
    exact tendsto_const_nhds.mul hx.tendsto_prod_nat
  have hb : Tendsto (fun k => base (2*(k+1))) atTop (𝓝 1) := by
    have hv : Tendsto (fun k : ℕ => 4*(k+1)) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
    apply ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp hv).congr
    intro n
    dsimp [base]
    push_cast
    ring_nf
  have ha : Tendsto (fun k => a (2*(k+1))) atTop (𝓝 1) :=
    sign_limit hb _ (fun k => neg_one_pow_eq_or ℤ _)
  have he : Tendsto (fun k => partialProduct (2*k+2)) atTop (𝓝 ((3/2)*x)) := by
    have h := ho.mul ha
    rw [mul_one] at h
    apply h.congr
    intro k
    calc
      _ = partialProduct (2*k+1) * a ((2*k+1)+1) := by rw [show 2*(k+1) = (2*k+1)+1 by omega]
      _ = partialProduct ((2*k+1)+1) := (step (2*k+1)).symm
      _ = _ := rfl
  have htr : Transcendental ℚ ((3/2)*x) := by
    intro halg
    apply ht
    have hc : IsAlgebraic ℚ (((2/3 : ℚ) : ℝ) * ((3/2)*x)) := (isAlgebraic_ratCast ℚ _).mul halg
    convert hc using 1 <;> push_cast <;> ring
  exact ⟨_, join_limits ho he, htr.irrational, htr⟩

end OMA.R_mo_230288_R1
