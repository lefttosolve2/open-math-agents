import OMAStatements.S_oeis_a007185

-- Reduction oeis-a007185.R1 of A007185: Automorphic numbers ending in digit 5: a(n) = 5^(2^n) mod 10^n.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a007185_R1

open Filter Topology
open scoped BigOperators

/-- Fourier cancellation at frequencies of prime-power order. -/
def H1 : Prop := ∀ (m : ℕ) [NeZero m], Nat.Coprime m 10 →
  ∀ j : ZMod m, j ≠ 0 → IsPrimePow (addOrderOf j) →
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, ZMod.stdAddChar (-((OMA.S_oeis_a007185.a n : ZMod m) * j))) /
        (N : ℂ)) atTop (𝓝 0)

/-- Fourier cancellation at frequencies whose orders involve distinct primes. -/
def H2 : Prop := ∀ (m : ℕ) [NeZero m], Nat.Coprime m 10 →
  ∀ j : ZMod m, j ≠ 0 → ¬ IsPrimePow (addOrderOf j) →
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, ZMod.stdAddChar (-((OMA.S_oeis_a007185.a n : ZMod m) * j))) /
        (N : ℂ)) atTop (𝓝 0)

private theorem dft_histogram {m : ℕ} [NeZero m] (b : ℕ → ZMod m) (N : ℕ)
    (j : ZMod m) :
    ZMod.dft (fun r => (((Finset.Icc 1 N).filter (fun n => b n = r)).card : ℂ) / N) j =
      (∑ n ∈ Finset.Icc 1 N, ZMod.stdAddChar (-(b n * j))) / (N : ℂ) := by
  classical
  simp only [ZMod.dft_apply, smul_eq_mul, ← mul_div_assoc, ← Finset.sum_div]
  apply congrArg (fun z : ℂ => z / (N : ℂ))
  calc
    _ = ∑ r : ZMod m, ∑ n ∈ Finset.Icc 1 N,
        if b n = r then ZMod.stdAddChar (-(r * j)) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ n ∈ Finset.Icc 1 N, ZMod.stdAddChar (-(b n * j)) := by
      rw [Finset.sum_comm]
      simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007185.main := by
  intro hPrimePower hMixed m hm hc k hk
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let b (n : ℕ) : ZMod m := OMA.S_oeis_a007185.a n
  let density (N : ℕ) (r : ZMod m) : ℂ :=
    (((Finset.Icc 1 N).filter fun n => b n = r).card : ℂ) / N
  let spike (j : ZMod m) : ℂ := if j = 0 then 1 else 0
  have hFourier (j : ZMod m) :
      Tendsto (fun N => ZMod.dft (density N) j) atTop (𝓝 (spike j)) := by
    have heq : (fun N => ZMod.dft (density N) j) =
        fun N => (∑ n ∈ Finset.Icc 1 N, ZMod.stdAddChar (-(b n * j))) / (N : ℂ) :=
      funext fun N => dft_histogram b N j
    rw [heq]
    by_cases hj : j = 0
    · subst j
      simp only [spike, if_pos rfl, mul_zero, neg_zero, AddChar.map_zero_eq_one,
        Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact (div_self (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0)).symm
    · simp only [spike, if_neg hj]
      by_cases hp : IsPrimePow (addOrderOf j)
      · exact hPrimePower m hc j hj hp
      · exact hMixed m hc j hj hp
  have hDensity (r : ZMod m) : Tendsto (fun N => density N r) atTop (𝓝 ((m : ℂ)⁻¹)) := by
    have hinv (N : ℕ) : density N r = (ZMod.dft (N := m) (E := ℂ)).symm
        (ZMod.dft (density N)) r := by simp
    simp_rw [hinv, ZMod.invDFT_apply]
    have hsum := tendsto_finsetSum (f := fun j N =>
      ZMod.stdAddChar (j * r) • ZMod.dft (density N) j) (Finset.univ : Finset (ZMod m))
      (fun j _ => tendsto_const_nhds.smul (hFourier j))
    have h := tendsto_const_nhds.smul hsum (c := (m : ℂ)⁻¹)
    simpa [spike, smul_ite] using h
  have hr := (Complex.continuous_re.tendsto _).comp (hDensity (k : ZMod m))
  have hresidue (n : ℕ) : b n = (k : ZMod m) ↔ OMA.S_oeis_a007185.a n % m = k := by
    change ((OMA.S_oeis_a007185.a n : ℕ) : ZMod m) = (k : ZMod m) ↔ _
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk]
  simpa [Function.comp_def, density, hresidue, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, ← Complex.ofReal_inv, one_div] using hr

end OMA.R_oeis_a007185_R1
