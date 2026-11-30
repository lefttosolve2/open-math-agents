import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1
import Mathlib

/-!
The normalized Euler product gives the first Dirichlet coefficient one. Hecke's
coefficient bound gives absolute convergence far to the right, where the series
tends to that coefficient. The identity theorem then gives finite Taylor order
at the central point, leaving three arithmetic cases according to that order.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3
-- Credit: @samuelkahessay

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1

/-- The rank-zero consequence of Kolyvagin's theorem: the counts eventually stabilize. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = D n * s n

/-- The Gross–Zagier–Kolyvagin rank-one case: the counts eventually double. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 → deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 * (D n * s n)

/-- In higher analytic rank, the order of vanishing predicts the eventual growth factor. -/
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

/-- The local Euler factors at rational primes are multiplicative and normalized at one. -/
theorem elliptic_first_coefficient (E : WeierstrassCurve ℚ) : E.LFunction 1 = 1 := by
  suffices h : E.LFunction.IsMultiplicative from h.1
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro v
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let er : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e).trans PadicInt.residueField
  apply ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow
  · rw [Nat.card_congr er.toEquiv, Nat.card_zmod]
    exact p.2.isPrimePow
  · exact PowerSeries.constantCoeff_invOfUnit _ 1

open Filter in
/-- On the real axis at positive infinity the Hecke L-function tends to its first coefficient. -/
theorem hecke_tendsto_first_coefficient {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F) :
    Tendsto (fun x : ℝ ↦ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) x) atTop
      (nhds ((UpperHalfPlane.qExpansion 1 f).coeff 1)) := by
  let c := fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
  have hb := CuspFormClass.qExpansion_isBigO f
  rw [hw] at hb
  have hσ := LSeries.abscissaOfAbsConv_le_of_isBigO_rpow hb
  have hfin : LSeries.abscissaOfAbsConv c < ⊤ := hσ.trans_lt (by
    rw [← EReal.coe_one, ← EReal.coe_add]
    exact EReal.coe_lt_top _)
  apply (LSeries.tendsto_atTop hfin).congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  exact (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
    hw f c (fun _ _ ↦ rfl) (s := (x : ℂ)) hx).symm

open Filter in
/-- An entire function tending to one along the positive real axis has a unique finite
Taylor order at one. Infinite order would force it to vanish on the whole complex plane. -/
theorem existsUnique_taylor_order {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hlim : Tendsto (fun x : ℝ ↦ L x) atTop (nhds 1)) :
    ∃! a : ℕ, (∀ j : ℕ, j < a → iteratedDeriv j L 1 = 0) ∧ iteratedDeriv a L 1 ≠ 0 := by
  have hfin : analyticOrderAt L 1 ≠ ⊤ := by
    intro htop
    have hz := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hL.analyticAt).mp htop
    rw [hz] at hlim
    exact one_ne_zero (tendsto_nhds_unique hlim (tendsto_const_nhds (x := (0 : ℂ))))
  let a := (analyticOrderAt L 1).toNat
  have ha : analyticOrderAt L 1 = a := (ENat.natCast_toNat hfin).symm
  have hcrit := fun (k : ℕ) ↦
    analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := k) (hL.analyticAt 1)
  refine ⟨a, (hcrit a).mp ha, fun b hb ↦ ?_⟩
  exact_mod_cast ((hcrit b).mpr hb).symm.trans ha

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 := by
  intro h1 h2 h3 E _ N _ f hc
  have hlim := hecke_tendsto_first_coefficient (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f
  rw [hc 1 le_rfl, elliptic_first_coefficient E, Int.cast_one] at hlim
  obtain ⟨a, ⟨hlow, hne⟩, _⟩ := existsUnique_taylor_order (CuspForm.differentiable_L _ f) hlim
  refine ⟨a, hlow, hne, ?_⟩
  match a with
  | 0 => simpa using h1 E N f hc (by simpa using hne)
  | 1 => simpa using h2 E N f hc (by simpa using hlow 0 Nat.zero_lt_one) (by simpa using hne)
  | a + 2 => exact h3 E N f hc (a + 2) (by omega) hlow hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1
