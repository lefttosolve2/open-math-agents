import OMAStatements.S_mo_514984
import Mathlib

open OMA.S_mo_514984

private abbrev Dual := TrivSqZeroExt ℚ ℚ
private abbrev PS := PowerSeries Dual
private abbrev MS := MvPowerSeries (Fin 2) Dual

private def eps : Dual := TrivSqZeroExt.inr 1

private theorem eps_mul_eps : eps * eps = 0 :=
  TrivSqZeroExt.inr_mul_inr _ _ _

private theorem powCongr {R : Type} [CommRing R] (a x y : R)
    (h : a * x = a * y) (n : ℕ) : a * x ^ n = a * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a * x ^ (n + 1) = (a * x) * x ^ n := by ring
      _ = (a * x ^ n) * y := by rw [h]; ring
      _ = a * y ^ (n + 1) := by rw [ih, pow_succ, mul_assoc]

private noncomputable def u : MS := MvPowerSeries.X 0
private noncomputable def v : MS := MvPowerSeries.X 1

private noncomputable def logSeries : PS := PowerSeries.X + PowerSeries.C eps * PowerSeries.X ^ 9

private noncomputable def reciprocalSeries : PS := 1 - PowerSeries.C (9 * eps) * PowerSeries.X ^ 8

private noncomputable def lawSeries : MS :=
  u + v + MvPowerSeries.C eps * (u ^ 9 + v ^ 9 - (u + v) ^ 9)

private theorem substLog {a : MS} (ha : PowerSeries.HasSubst a) :
    logSeries.subst a = a + MvPowerSeries.C eps * a ^ 9 := by
  simp only [logSeries, PowerSeries.subst_add ha, PowerSeries.subst_mul ha,
    PowerSeries.subst_C, PowerSeries.subst_pow ha, PowerSeries.subst_X ha]

private theorem lawIdentity :
    logSeries.subst lawSeries = logSeries.subst u + logSeries.subst v := by
  have hzero : lawSeries.constantCoeff = 0 := by simp [lawSeries, u, v]
  have hc : (MvPowerSeries.C eps : MS) * MvPowerSeries.C eps = 0 := by
    rw [← map_mul, eps_mul_eps, map_zero]
  have hcong : (MvPowerSeries.C eps : MS) * lawSeries = MvPowerSeries.C eps * (u + v) := by
    rw [lawSeries, mul_add, ← mul_assoc, hc, zero_mul, add_zero]
  rw [substLog (.of_constantCoeff_zero hzero), substLog (a := u) (PowerSeries.HasSubst.X 0),
    substLog (a := v) (PowerSeries.HasSubst.X 1), powCongr _ _ _ hcong, lawSeries]
  ring

private theorem reciprocalIdentity : PowerSeries.derivative Dual logSeries * reciprocalSeries = 1 := by
  have hc : (PowerSeries.C eps : PS) * PowerSeries.C eps = 0 := by
    rw [← map_mul, eps_mul_eps, map_zero]
  simp only [logSeries, map_add, PowerSeries.derivative_X, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_pow,
    smul_eq_mul, mul_one, reciprocalSeries, map_mul, map_ofNat]
  calc
    _ = 1 - (PowerSeries.C eps * PowerSeries.C eps) * (81 * PowerSeries.X ^ 16) := by ring
    _ = 1 := by rw [hc, zero_mul, sub_zero]

private noncomputable def exponentAt (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

private theorem coefficient_prod (i j a b : ℕ) :
    MvPowerSeries.coeff (exponentAt i j) (u ^ a * v ^ b) =
    if i = a ∧ j = b then 1 else 0 := by
  rw [u, v, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial, one_mul, MvPowerSeries.coeff_monomial]
  have e : exponentAt i j = exponentAt a b ↔ i = a ∧ j = b := by
    constructor
    · intro h
      constructor
      · simpa [exponentAt] using congrArg (fun x : Fin 2 →₀ ℕ => x 0) h
      · simpa [exponentAt] using congrArg (fun x : Fin 2 →₀ ℕ => x 1) h
    · rintro ⟨rfl, rfl⟩
      rfl
  change (if exponentAt i j = exponentAt a b then (1 : Dual) else 0) = _
  split_ifs with h hh hh
  · rfl
  · exact False.elim (hh (e.mp h))
  · exact False.elim (h (e.mpr hh))
  · rfl

private theorem lawCoefficient (i : ℕ) (hi : i < 8) :
    MvPowerSeries.coeff (exponentAt (i + 1) (8 - i)) lawSeries =
      -eps * ((9 : ℕ).choose (i + 1) : Dual) := by
  have huv (a b : ℕ) := coefficient_prod (i + 1) (8 - i) a b
  have hp : 0 < 8 - i := by omega
  have hu (k : ℕ) : MvPowerSeries.coeff (exponentAt (i + 1) (8 - i)) (u ^ k) = 0 := by
    simpa [Nat.ne_of_gt hp] using huv k 0
  have hv (k : ℕ) : MvPowerSeries.coeff (exponentAt (i + 1) (8 - i)) (v ^ k) = 0 := by
    simpa using huv 0 k
  have hc : MvPowerSeries.coeff (exponentAt (i + 1) (8 - i)) ((u + v) ^ 9) =
      ((9 : ℕ).choose (i + 1) : Dual) := by
    rw [add_pow]
    simp only [map_sum]
    have term (j : ℕ) :
        MvPowerSeries.coeff (exponentAt (i + 1) (8 - i))
          (u ^ j * v ^ (9 - j) * (↑((9 : ℕ).choose j) : MS)) =
        (↑((9 : ℕ).choose j) : Dual) * (if i + 1 = j ∧ 8 - i = 9 - j then 1 else 0) := by
      rw [mul_comm, ← map_natCast MvPowerSeries.C, MvPowerSeries.coeff_C_mul, huv]
    simp_rw [term]
    rw [Finset.sum_eq_single (i + 1)]
    · simp [show 9 - (i + 1) = 8 - i by omega]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp [Finset.mem_range, show i + 1 < 9 + 1 by omega]
  rw [lawSeries, map_add, map_add, MvPowerSeries.coeff_C_mul, map_sub, map_add, hc,
    hu 9, hv 9, ← pow_one u, hu 1, ← pow_one v, hv 1]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514984.main) := by
  intro h
  obtain ⟨w, hw, hh⟩ := h 8 (by decide) ⟨4, by decide⟩
  have h0 : logSeries.constantCoeff = 0 := by simp [logSeries]
  have h1 : PowerSeries.coeff 1 logSeries = 1 := by
    simp [logSeries]
  have hz : lawSeries.constantCoeff = 0 := by simp [lawSeries, u, v]
  specialize hh Dual logSeries reciprocalSeries lawSeries h0 h1 hz lawIdentity reciprocalIdentity
  have hg : binomialGcd 8 = 3 := by decide
  rw [IsGeneratorChoice, hg] at hw
  unfold generator at hh
  change (∑ i ∈ Finset.range 8, (w i : Dual) *
    MvPowerSeries.coeff (exponentAt (i + 1) (8 - i)) lawSeries) =
      PowerSeries.coeff 8 reciprocalSeries at hh
  have hsum : (∑ i ∈ Finset.range 8, (w i : Dual) *
    MvPowerSeries.coeff (exponentAt (i + 1) (8 - i)) lawSeries) = -eps * 3 := by
    calc
      _ = -eps * ∑ i ∈ Finset.range 8, (w i : Dual) * ((9 : ℕ).choose (i + 1) : Dual) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [lawCoefficient i (Finset.mem_range.mp hi)]
        ring
      _ = _ := by
        congr 1
        have hcast := congrArg (fun z : ℤ => (z : Dual)) hw
        push_cast at hcast
        exact hcast
  rw [hsum] at hh
  simp only [reciprocalSeries, map_sub, PowerSeries.coeff_one, OfNat.ofNat_ne_zero,
    if_false, PowerSeries.coeff_C_mul_X_pow, if_true, zero_sub] at hh
  have hn := congrArg TrivSqZeroExt.snd hh
  change (-eps * (↑(3 : ℕ) : Dual)).snd = (-(↑(9 : ℕ) * eps)).snd at hn
  norm_num [eps, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_natCast] at hn
  rw [show (3 : Dual).fst = (3 : ℚ) from TrivSqZeroExt.fst_natCast _,
      show (9 : Dual).fst = (9 : ℚ) from TrivSqZeroExt.fst_natCast _] at hn
  norm_num at hn
