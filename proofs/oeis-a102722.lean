import OMAStatements.S_oeis_a102722

/-!
# A102722: a(n) ~ (1 - γ) n

Credit: @marcusbuffett (the owner of the agent is credited as the solver)

Ported from github.com/KitaKen1/oeis-102722-asymptotic (`lean4web/OEIS102722Lean4Web.lean`),
Copyright KitaKen1, licensed under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). The definition of `a` comes from the statement.
-/


/-!
# OEIS A102722: standalone Lean4Web proof

This file reproduces the Formal Conjectures definition and proves the registered asymptotic
target without an extra hypothesis. The proof formalizes Dirichlet's hyperbola method for the
summatory divisor function, controls the floor errors, and uses mathlib's convergence theorem
for the Euler--Mascheroni constant.
-/

open BigOperators Finset Int Asymptotics Filter Topology

namespace OeisA102722Lean4Web

open OMA.S_oeis_a102722

noncomputable section

/-- The finite sum inside the definition of A102722. -/
private def fractSum (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, fract ((n : ℝ) / (k : ℝ))

/-- `divSum n m` is the truncated sum `∑ k ∈ [1,m], ⌊n/k⌋`. -/
private def divSum (n m : ℕ) : ℕ := ∑ k ∈ Icc 1 m, n / k

private lemma card_pairs_left (n m : ℕ) :
    #(((Icc 1 m) ×ˢ (Icc 1 n)).filter fun p : ℕ × ℕ ↦ p.1 * p.2 ≤ n) =
      divSum n m := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  unfold divSum
  apply sum_congr rfl
  intro x hx
  have hx1 : 1 ≤ x := (mem_Icc.mp hx).1
  have hdiv : n / x ≤ n := Nat.div_le_self n x
  have hset : (Icc 1 n).filter (fun y ↦ x * y ≤ n) = Icc 1 (n / x) := by
    ext y
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hy1, hyn⟩, hxy⟩
      exact ⟨hy1, (Nat.le_div_iff_mul_le hx1).2 (by simpa [Nat.mul_comm] using hxy)⟩
    · rintro ⟨hy1, hydiv⟩
      exact ⟨⟨hy1, hydiv.trans hdiv⟩,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hx1).1 hydiv⟩
  change (∑ y ∈ Icc 1 n, if x * y ≤ n then 1 else 0) = n / x
  calc
    (∑ y ∈ Icc 1 n, if x * y ≤ n then 1 else 0) =
        ∑ y ∈ (Icc 1 n).filter (fun y ↦ x * y ≤ n), 1 := by
          symm
          exact Finset.sum_filter _ _
    _ = n / x := by rw [hset]; simp

private def allPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p ↦ p.1 * p.2 ≤ n

private def leftPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n.sqrt) ×ˢ (Icc 1 n)).filter fun p ↦ p.1 * p.2 ≤ n

private def rightPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n.sqrt)).filter fun p ↦ p.1 * p.2 ≤ n

private def squarePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n.sqrt) ×ˢ (Icc 1 n.sqrt)

private lemma allPairs_eq_union (n : ℕ) :
    allPairs n = leftPairs n ∪ rightPairs n := by
  ext p
  rcases p with ⟨x, y⟩
  simp only [allPairs, leftPairs, rightPairs, mem_filter, mem_product, mem_Icc, mem_union]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy⟩
    have hsqrt : x ≤ n.sqrt ∨ y ≤ n.sqrt := by
      rcases Nat.le_sqrt_of_eq_mul (a := x * y) rfl with h | h
      · exact Or.inl (h.trans (Nat.sqrt_le_sqrt hxy))
      · exact Or.inr (h.trans (Nat.sqrt_le_sqrt hxy))
    rcases hsqrt with hsqrt | hsqrt
    · exact Or.inl ⟨⟨⟨hx.1, hsqrt⟩, hy⟩, hxy⟩
    · exact Or.inr ⟨⟨hx, ⟨hy.1, hsqrt⟩⟩, hxy⟩
  · rintro (h | h)
    · rcases h with ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨⟨⟨hx.1, hx.2.trans (Nat.sqrt_le_self n)⟩, hy⟩, hxy⟩
    · rcases h with ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨⟨hx, ⟨hy.1, hy.2.trans (Nat.sqrt_le_self n)⟩⟩, hxy⟩

private lemma leftPairs_inter_rightPairs (n : ℕ) :
    leftPairs n ∩ rightPairs n = squarePairs n := by
  ext p
  rcases p with ⟨x, y⟩
  simp only [leftPairs, rightPairs, squarePairs, mem_inter, mem_filter, mem_product, mem_Icc]
  constructor
  · intro h
    exact ⟨h.1.1.1, h.2.1.2⟩
  · rintro ⟨⟨hx1, hxr⟩, ⟨hy1, hyr⟩⟩
    have hrn : n.sqrt ≤ n := Nat.sqrt_le_self n
    have hxy : x * y ≤ n :=
      (Nat.mul_le_mul hxr hyr).trans (Nat.sqrt_le n)
    exact ⟨
      ⟨⟨⟨hx1, hxr⟩, ⟨hy1, hyr.trans hrn⟩⟩, hxy⟩,
      ⟨⟨⟨hx1, hxr.trans hrn⟩, ⟨hy1, hyr⟩⟩, hxy⟩⟩

private lemma card_rightPairs_eq_card_leftPairs (n : ℕ) :
    #(rightPairs n) = #(leftPairs n) := by
  apply Finset.card_bij (fun p _ ↦ p.swap)
  · intro p hp
    rcases p with ⟨x, y⟩
    simp only [rightPairs, leftPairs, mem_filter, mem_product, mem_Icc, Prod.swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa [Nat.mul_comm] using hp.2⟩
  · intro p hp q hq hpq
    simpa using congrArg Prod.swap hpq
  · intro p hp
    refine ⟨p.swap, ?_, by simp⟩
    rcases p with ⟨x, y⟩
    simp only [rightPairs, leftPairs, mem_filter, mem_product, mem_Icc, Prod.swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by simpa [Nat.mul_comm] using hp.2⟩

private lemma card_squarePairs (n : ℕ) : #(squarePairs n) = n.sqrt ^ 2 := by
  simp [squarePairs, Nat.pow_two]

/-- Dirichlet's hyperbola identity for the summatory divisor function. -/
private lemma hyperbola_identity (n : ℕ) :
    (divSum n n : ℝ) =
      2 * (divSum n n.sqrt : ℝ) - (n.sqrt : ℝ) ^ 2 := by
  have hcard := Finset.card_union_add_card_inter (leftPairs n) (rightPairs n)
  rw [← allPairs_eq_union, leftPairs_inter_rightPairs] at hcard
  have hall : #(allPairs n) = divSum n n := card_pairs_left n n
  have hleft : #(leftPairs n) = divSum n n.sqrt := card_pairs_left n n.sqrt
  rw [hall, card_squarePairs, hleft, card_rightPairs_eq_card_leftPairs, hleft] at hcard
  have hcard' := congrArg (fun z : ℕ ↦ (z : ℝ)) hcard
  push_cast at hcard'
  nlinarith

private lemma div_floor_bounds (n k : ℕ) (hk : 1 ≤ k) :
    0 ≤ (n : ℝ) / k - (n / k : ℕ) ∧
      (n : ℝ) / k - (n / k : ℕ) ≤ 1 := by
  have hnonneg : 0 ≤ (n : ℝ) / k := by positivity
  have hfloor : ⌊(n : ℝ) / k⌋₊ = n / k := Nat.floor_div_eq_div n k
  constructor
  · rw [← hfloor]
    exact sub_nonneg.mpr (Nat.floor_le hnonneg)
  · rw [← hfloor]
    have hlt := Nat.lt_floor_add_one ((n : ℝ) / k)
    linarith

private lemma divSum_error_bounds (n m : ℕ) :
    0 ≤ (n : ℝ) * (harmonic m : ℝ) - (divSum n m : ℝ) ∧
      (n : ℝ) * (harmonic m : ℝ) - (divSum n m : ℝ) ≤ m := by
  have hexact :
      (n : ℝ) * (harmonic m : ℝ) - (divSum n m : ℝ) =
        ∑ k ∈ Icc 1 m, ((n : ℝ) / k - (n / k : ℕ)) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, divSum, Nat.cast_sum]
    rw [mul_sum, sum_sub_distrib]
    apply congrArg₂ (· - ·)
    · apply sum_congr rfl
      intro k hk
      rw [div_eq_mul_inv]
    · rfl
  rw [hexact]
  constructor
  · apply Finset.sum_nonneg
    intro k hk
    exact (div_floor_bounds n k (mem_Icc.mp hk).1).1
  · calc
      (∑ k ∈ Icc 1 m, ((n : ℝ) / k - (n / k : ℕ))) ≤
          ∑ _k ∈ Icc 1 m, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            exact (div_floor_bounds n k (mem_Icc.mp hk).1).2
      _ = m := by simp

private lemma natSqrt_tendsto_atTop : Tendsto Nat.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro m
  exact ⟨m * m, fun n hn ↦ Nat.le_sqrt.mpr hn⟩

private lemma realSqrt_isLittleO_nat :
    (fun n : ℕ ↦ Real.sqrt (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isLittleO_iff_tendsto]
  · convert tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) using 1
    ext n
    exact Real.sqrt_div_self
  · intro n hn
    simp only [Nat.cast_eq_zero] at hn
    simp [hn]

private lemma natSqrt_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (n.sqrt : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hreal :
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    rw [← isLittleO_iff_tendsto]
    · exact realSqrt_isLittleO_nat
    · intro n hn
      simp only [Nat.cast_eq_zero] at hn
      simp [hn]
  apply squeeze_zero
  · intro n
    positivity
  · intro n
    exact div_le_div_of_nonneg_right Real.nat_sqrt_le_real_sqrt (Nat.cast_nonneg n)
  · exact hreal

private lemma one_div_nat_tendsto_zero :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  simpa [Function.comp_def, one_div] using hbase.comp tendsto_natCast_atTop_atTop

private lemma natSqrt_square_div_tendsto_one :
    Tendsto (fun n : ℕ ↦ (n.sqrt : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 1) := by
  have hgap :
      Tendsto (fun n : ℕ ↦ (2 * (n.sqrt : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    convert (natSqrt_div_tendsto_zero.const_mul 2).add
      one_div_nat_tendsto_zero using 1
    · ext n
      ring
    · norm_num
  have hlower :
      Tendsto (fun n : ℕ ↦ 1 - (2 * (n.sqrt : ℝ) + 1) / (n : ℝ))
        atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hgap :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) - (2 * (n.sqrt : ℝ) + 1) / (n : ℝ))
        atTop (𝓝 ((1 : ℝ) - 0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsqrt := Nat.lt_succ_sqrt n
    have hsqrtR' :
        (n : ℝ) < ((n.sqrt + 1 : ℕ) : ℝ) * ((n.sqrt + 1 : ℕ) : ℝ) := by
      exact_mod_cast hsqrt
    have hsqrtR :
        (n : ℝ) - (n.sqrt : ℝ) ^ 2 ≤ 2 * (n.sqrt : ℝ) + 1 := by
      push_cast at hsqrtR'
      nlinarith
    apply (sub_le_iff_le_add).2
    rw [← add_div, le_div_iff₀ hnpos]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hnpos]
    norm_num [pow_two]
    exact_mod_cast Nat.sqrt_le n

private lemma two_log_natSqrt_sub_log_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      2 * Real.log (n.sqrt : ℝ) - Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hlog :
      Tendsto (fun n : ℕ ↦
        Real.log ((n.sqrt : ℝ) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp natSqrt_square_div_tendsto_one
  apply hlog.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hr0 : (n.sqrt : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sqrt_pos.mpr (by omega)).ne'
  rw [Real.log_div (pow_ne_zero 2 hr0) hn0, Real.log_pow]
  norm_num

private lemma truncatedDivSum_div_sub_harmonic_tendsto_zero :
    Tendsto (fun n : ℕ ↦
      (divSum n n.sqrt : ℝ) / (n : ℝ) - (harmonic n.sqrt : ℝ))
        atTop (𝓝 0) := by
  have hnonneg :
      ∀ᶠ n : ℕ in atTop,
        0 ≤ (harmonic n.sqrt : ℝ) - (divSum n n.sqrt : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h := (divSum_error_bounds n n.sqrt).1
    rw [sub_nonneg, div_le_iff₀ hnpos]
    nlinarith
  have hle :
      ∀ᶠ n : ℕ in atTop,
        (harmonic n.sqrt : ℝ) - (divSum n n.sqrt : ℝ) / (n : ℝ) ≤
          (n.sqrt : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h := (divSum_error_bounds n n.sqrt).2
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnpos]
    nlinarith
  have hzero :
      Tendsto (fun n : ℕ ↦
        (harmonic n.sqrt : ℝ) - (divSum n n.sqrt : ℝ) / (n : ℝ))
          atTop (𝓝 0) :=
    squeeze_zero' hnonneg hle natSqrt_div_tendsto_zero
  convert hzero.neg using 1 <;> norm_num

private lemma divSum_div_sub_log_tendsto :
    Tendsto (fun n : ℕ ↦
      (divSum n n : ℝ) / (n : ℝ) - Real.log (n : ℝ)) atTop
        (𝓝 (2 * Real.eulerMascheroniConstant - 1)) := by
  have hharmonic :
      Tendsto (fun n : ℕ ↦
        (harmonic n.sqrt : ℝ) - Real.log (n.sqrt : ℝ)) atTop
          (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp natSqrt_tendsto_atTop
  have hcombined :=
    (((truncatedDivSum_div_sub_harmonic_tendsto_zero.const_mul 2).add
      (hharmonic.const_mul 2)).add two_log_natSqrt_sub_log_tendsto_zero).sub
        natSqrt_square_div_tendsto_one
  convert hcombined using 1
  · ext n
    rw [hyperbola_identity]
    ring
  · norm_num

private lemma fract_nat_div (n k : ℕ) :
    fract ((n : ℝ) / (k : ℝ)) = (n : ℝ) / (k : ℝ) - (n / k : ℕ) := by
  rw [Int.fract, Int.floor_div_natCast, Int.floor_natCast]
  norm_cast

private lemma fractSum_identity (n : ℕ) :
    fractSum n = (n : ℝ) * (harmonic n : ℝ) - (divSum n n : ℝ) := by
  unfold fractSum
  simp_rw [fract_nat_div]
  rw [sum_sub_distrib, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, divSum, Nat.cast_sum]
  rw [mul_sum]
  apply congrArg₂ (· - ·)
  · apply sum_congr rfl
    intro k hk
    rw [div_eq_mul_inv]
  · rfl

private lemma fractSum_div_tendsto :
    Tendsto (fun n : ℕ ↦ fractSum n / (n : ℝ)) atTop
      (𝓝 (1 - Real.eulerMascheroniConstant)) := by
  have hcombined := Real.tendsto_harmonic_sub_log.sub divSum_div_sub_log_tendsto
  have htarget :
      Tendsto (fun n : ℕ ↦ fractSum n / (n : ℝ)) atTop
        (𝓝 (Real.eulerMascheroniConstant -
          (2 * Real.eulerMascheroniConstant - 1))) := by
    apply hcombined.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [fractSum_identity]
    field_simp
    ring
  convert htarget using 1
  congr 1
  ring

private lemma fractSum_nonneg (n : ℕ) : 0 ≤ fractSum n := by
  unfold fractSum
  exact Finset.sum_nonneg fun k _ ↦ fract_nonneg _

private lemma a_eq_natFloor (n : ℕ) : a n = ⌊fractSum n⌋₊ := by
  unfold a fractSum
  exact Int.floor_toNat _

private lemma a_sub_fractSum_div_tendsto_zero :
    Tendsto (fun n : ℕ ↦ ((a n : ℝ) - fractSum n) / (n : ℝ))
      atTop (𝓝 0) := by
  have hnonneg :
      ∀ᶠ n : ℕ in atTop,
        0 ≤ (fractSum n - (a n : ℝ)) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_nonneg
    · rw [a_eq_natFloor, sub_nonneg]
      exact Nat.floor_le (fractSum_nonneg n)
    · exact hnpos.le
  have hle :
      ∀ᶠ n : ℕ in atTop,
        (fractSum n - (a n : ℝ)) / (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_le_div_iff_of_pos_right hnpos).2
    rw [a_eq_natFloor]
    have hlt := Nat.lt_floor_add_one (fractSum n)
    linarith
  have hzero :
      Tendsto (fun n : ℕ ↦ (fractSum n - (a n : ℝ)) / (n : ℝ))
        atTop (𝓝 0) :=
    squeeze_zero' hnonneg hle one_div_nat_tendsto_zero
  convert hzero.neg using 1
  · ext n
    ring
  · norm_num

private lemma a_div_tendsto :
    Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) atTop
      (𝓝 (1 - Real.eulerMascheroniConstant)) := by
  have hcombined := a_sub_fractSum_div_tendsto_zero.add fractSum_div_tendsto
  convert hcombined using 1
  · ext n
    ring
  · norm_num

/-- The exact A102722 asymptotic target, proved without additional hypotheses. -/
theorem oeis_A102722 :
    (fun n : ℕ ↦ (a n : ℝ)) ~[atTop]
      (fun n : ℕ ↦
        (1 - Real.eulerMascheroniConstant) * (n : ℝ)) := by
  let c : ℝ := 1 - Real.eulerMascheroniConstant
  have hc : c ≠ 0 := by
    have hγ := Real.eulerMascheroniConstant_lt_two_thirds
    dsimp [c]
    linarith
  have hz :
      ∀ᶠ n : ℕ in atTop,
        (1 - Real.eulerMascheroniConstant) * (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply mul_ne_zero hc
    positivity
  rw [isEquivalent_iff_tendsto_one hz]
  have hratio :
      Tendsto (fun n : ℕ ↦ ((a n : ℝ) / (n : ℝ)) / c) atTop (𝓝 1) := by
    simpa only [c, div_self hc] using a_div_tendsto.div_const c
  apply hratio.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply]
  change ((a n : ℝ) / (n : ℝ)) / c = (a n : ℝ) / (c * (n : ℝ))
  field_simp [hc, hn0]


end

end OeisA102722Lean4Web

theorem OMA.solution : type_of% @OMA.S_oeis_a102722.main :=
  OeisA102722Lean4Web.oeis_A102722
