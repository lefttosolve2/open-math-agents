import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3
-- Credit: @Deathtr0yer

/-!
# Analytic-rank split for the modular 2-Selmer growth step of weak BSD

Splits `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3` into three disjoint regimes by the
analytic rank `a = analyticOrderAt (ModularForm.L 2 f) 1`:
- `H1`: analytic rank `0` (Kolyvagin, known theorem): `L(f, 1) ≠ 0` gives eventual constancy of
  `D n * s n`.
- `H2`: analytic rank `1` (Gross-Zagier and Kolyvagin, known theorem): `L(f, 1) = 0` and
  `L'(f, 1) ≠ 0` gives eventual doubling of `D n * s n`.
- `H3`: analytic rank `≥ 2` (open higher-rank BSD core): for `a ≥ 2` with vanishing derivatives
  below `a` and nonzero `a`-th derivative at `1`, `D n * s n` eventually grows by `2 ^ a`.

`main` proves unconditionally in Lean that for every modular elliptic curve `E` over `ℚ` with
associated weight-two cusp form `f` on `Γ₀(N)`:
1. every local Euler factor is multiplicative, so `E.LFunction 1 = 1`;
2. by Hecke's cusp-form coefficient bound the Dirichlet series has finite abscissa of absolute
   convergence and hence `ModularForm.L 2 f x → 1` as `x → +∞`;
3. therefore the entire function `ModularForm.L 2 f` is not identically zero on `ℂ`, so its
   analytic order at `s = 1` is finite, giving a unique natural analytic rank `a : ℕ` and a
   clean split into `a = 0`, `a = 1`, and `a ≥ 2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1

/-- Analytic rank 0 (Kolyvagin): when `L(f, 1) ≠ 0`, the 2-descent / Sha products
`#(E(ℚ)/2ⁿE(ℚ)) · #Ш(E)[2ⁿ]` are eventually nonzero and constant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = D n * s n

/-- Analytic rank 1 (Gross-Zagier and Kolyvagin): when `L(f, 1) = 0` and `L'(f, 1) ≠ 0`,
the products `#(E(ℚ)/2ⁿE(ℚ)) · #Ш(E)[2ⁿ]` are eventually nonzero and double at each step. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 * (D n * s n)

/-- Analytic rank at least 2 (open higher-rank BSD core): for a modular elliptic curve with
vanishing order `a ≥ 2` at `s = 1`, the products `#(E(ℚ)/2ⁿE(ℚ)) · #Ш(E)[2ⁿ]` are eventually
nonzero and grow by `2 ^ a` at each step. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ a : ℕ, 2 ≤ a →
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

/-- Every local Euler factor of a Weierstrass curve over a fraction field of a DVR is
multiplicative, whether the residue field is finite (prime-power cardinality) or infinite
(where `Nat.card = 0` and `ofPowerSeries 0` reduces to the constant `1`). -/
lemma localEulerFactor_isMultiplicative (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have hconst : (W.localPowerSeries R).constantCoeff = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
    have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ hconst
  · have hinf : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
    have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := Nat.card_eq_zero_of_infinite
    rw [hzero]
    have h1 : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      simp [ArithmeticFunction.ofPowerSeries, hconst]
    rw [h1]
    exact ArithmeticFunction.isMultiplicative_one

/-- The formal L-function of any Weierstrass curve over a number field is multiplicative,
and in particular has leading coefficient `W.LFunction 1 = 1`. -/
lemma LFunction_apply_one {K : Type*} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  have hmul : W.LFunction.IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    exact ArithmeticFunction.isMultiplicative_eulerProduct _ fun p ↦
      localEulerFactor_isMultiplicative (p.adicCompletionIntegers K)
        (W.baseChange (p.adicCompletion K))
  exact hmul.1

/-- The Dirichlet series of a weight-two cusp form matching `c` on `n ≥ 1` has finite abscissa
of absolute convergence (at most `2`), by Hecke's cusp-form coefficient bound. -/
lemma abscissaOfAbsConv_lt_top_of_cuspForm {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = c n) :
    LSeries.abscissaOfAbsConv c < ⊤ := by
  have hwidth :
      ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty = 1 :=
    CongruenceSubgroup.strictWidthInfty_Gamma0 N
  have hO : (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n)
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - 1) := by
    have h := CuspFormClass.qExpansion_isBigO f
    rw [hwidth] at h
    convert h using 2
    norm_num
  have hOc : c =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - 1) := by
    refine hO.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact hc n hn
  have hsum : LSeriesSummable c (3 : ℂ) :=
    LSeriesSummable_of_isBigO_rpow (x := 2) (by norm_num) hOc
  exact lt_of_le_of_lt hsum.abscissaOfAbsConv_le (by simp)

/-- If the `q`-expansion of a weight-two cusp form on `Γ₀(N)` agrees with `E.LFunction`, then
its Hecke L-function tends to `1` along the positive real axis and is therefore not identically
zero on `ℂ`. -/
lemma modularForm_L_not_identically_zero (E : WeierstrassCurve.Affine ℚ) (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    ∃ z : ℂ, ModularForm.L (two_pos : (0 : ℤ) < 2) f z ≠ 0 := by
  let c : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have habs : LSeries.abscissaOfAbsConv c < ⊤ := abscissaOfAbsConv_lt_top_of_cuspForm f c hc
  have htend : Filter.Tendsto (fun x : ℝ ↦ LSeries c x) Filter.atTop (nhds (c 1)) :=
    LSeries.tendsto_atTop habs
  have hc1 : c 1 = 1 := by
    dsimp [c]
    rw [LFunction_apply_one E]
    norm_num
  rw [hc1] at htend
  have hev : (fun x : ℝ ↦ ModularForm.L (two_pos : (0 : ℤ) < 2) f x) =ᶠ[Filter.atTop]
      fun x : ℝ ↦ LSeries c x := by
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
    exact OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
      (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f c hc (by simpa using hx)
  have htendL : Filter.Tendsto (fun x : ℝ ↦ ModularForm.L (two_pos : (0 : ℤ) < 2) f x)
      Filter.atTop (nhds (1 : ℂ)) := htend.congr' hev.symm
  by_contra hzero
  push Not at hzero
  have htend0 : Filter.Tendsto (fun x : ℝ ↦ ModularForm.L (two_pos : (0 : ℤ) < 2) f x)
      Filter.atTop (nhds (0 : ℂ)) := by
    simp [hzero]
  exact one_ne_zero (tendsto_nhds_unique htendL htend0)

/-- Unconditional existence of the finite analytic rank of a modular elliptic curve: the entire
function `ModularForm.L 2 f` has a finite vanishing order `a : ℕ` at `s = 1`. -/
lemma exists_finite_analytic_rank (E : WeierstrassCurve.Affine ℚ) (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    ∃ a : ℕ,
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 := by
  let M : ℂ → ℂ := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hdiff : Differentiable ℂ M := CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f
  have han : AnalyticOnNhd ℂ M Set.univ := fun z _ ↦ hdiff.analyticAt z
  have hntop : analyticOrderAt M 1 ≠ ⊤ := by
    intro htop
    have hev : M =ᶠ[nhds (1 : ℂ)] 0 := analyticOrderAt_eq_top.mp htop
    have hall : Set.EqOn M 0 Set.univ :=
      han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 1) hev
    obtain ⟨z, hz⟩ := modularForm_L_not_identically_zero E N f hc
    exact hz (hall (Set.mem_univ z))
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hntop
  refine ⟨a, (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hdiff.analyticAt 1)).mp ha.symm⟩

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 := by
  intro h1 h2 h3 E hE N hN f hc
  obtain ⟨a, hlow, hne⟩ := exists_finite_analytic_rank E N f hc
  rcases a with _ | _ | a
  · have hval : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 := by
      simpa [iteratedDeriv_zero] using hne
    obtain ⟨M, hM⟩ := h1 E N f hc hval
    refine ⟨0, hlow, hne, M, fun n hn ↦ ?_⟩
    simpa using hM n hn
  · have h0 : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 := by
      simpa [iteratedDeriv_zero] using hlow 0 (by omega)
    have h1' : deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 := by
      simpa [iteratedDeriv_one] using hne
    obtain ⟨M, hM⟩ := h2 E N f hc h0 h1'
    refine ⟨1, hlow, hne, M, fun n hn ↦ ?_⟩
    simpa using hM n hn
  · obtain ⟨M, hM⟩ := h3 E N f hc (a + 2) (by omega) hlow hne
    exact ⟨a + 2, hlow, hne, M, hM⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1
