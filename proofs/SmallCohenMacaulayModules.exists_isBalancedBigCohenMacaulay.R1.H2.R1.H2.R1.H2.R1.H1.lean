import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Primitive element and p-regular conductor over W(k)[[X_0, ..., X_{m-1}]]
-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.{PerfectoidTower,AndreLemma,MonicSplitting,MixedSplitting,MixedConductor})
-- Credit: @Oceanswave

/-!
# Primitive Element and `p`-Regular Conductor over `W(k)[[X_0, ..., X_{m-1}]]`

Proves `OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1_H2_R1.H1`:
for any prime `p`, `m : ℕ`, perfect field `k` of characteristic `p`, integral domain `R_1`, and
injective module-finite ring homomorphism `φ : W(k)[[X_0, ..., X_{m-1}]] ->+* R_1`, there exist
`θ : R_1`, `g : A`, `a : ℕ`, and a monic polynomial `F : Polynomial A` of degree >= 1 such that
`ker (eval₂RingHom φ θ) = Ideal.span {F}`, `g` is regular modulo `p`, `g ≠ 0`, and
`(p ^ a * g) * R_1 ⊆ A[θ]`.

We first establish that `A = MvPowerSeries (Fin m) (WittVector p k)` is completely integrally
closed (hence integrally closed) by induction on `m` starting from the discrete valuation ring
`WittVector p k`, then apply the primitive element theorem over `FractionRing A` and extract the
maximal power of `p` dividing a nonzero conductor element using `A ⧸ (p) ↪ MvPowerSeries (Fin m) k`.
-/

namespace PrimitiveConductorProof

open Ideal
open scoped nonZeroDivisors

private def IsCompletelyIntegrallyClosed (R : Type*) [CommRing R] : Prop :=
  ∀ (a b c : R), b ≠ 0 → c ≠ 0 → (∀ n : ℕ, b ^ n ∣ c * a ^ n) → b ∣ a

private lemma isCompletelyIntegrallyClosed_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hR : IsCompletelyIntegrallyClosed R) : IsCompletelyIntegrallyClosed S := by
  intro a b c hb hc hdvd
  have hb' : e.symm b ≠ 0 := fun h ↦ hb (by simpa using congrArg e h)
  have hc' : e.symm c ≠ 0 := fun h ↦ hc (by simpa using congrArg e h)
  have hdvd' : ∀ n : ℕ, (e.symm b) ^ n ∣ e.symm c * (e.symm a) ^ n := fun n ↦ by
    obtain ⟨q, hq⟩ := hdvd n
    refine ⟨e.symm q, ?_⟩
    have h1 := congrArg e.symm hq
    simpa only [map_mul, map_pow] using h1
  obtain ⟨q, hq⟩ := hR (e.symm a) (e.symm b) (e.symm c) hb' hc' hdvd'
  refine ⟨e q, ?_⟩
  have h1 := congrArg e hq
  simpa only [map_mul, RingEquiv.apply_symm_apply] using h1

private lemma isCompletelyIntegrallyClosed_of_dvr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : IsCompletelyIntegrallyClosed R := by
  intro a b c hb hc hdvd
  rcases eq_or_ne a 0 with rfl | ha
  · exact dvd_zero b
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  obtain ⟨va, hva⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hϖ
  obtain ⟨vb, hvb⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hϖ
  obtain ⟨vc, hvc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc hϖ
  have hle : vb ≤ va := by
    by_contra hlt
    have hlt' : va < vb := Nat.lt_of_not_ge hlt
    let n := vc + 1
    have hpow_dvd : ϖ ^ (n * vb) ∣ ϖ ^ (vc + n * va) := by
      have h1 : ϖ ^ (n * vb) ∣ b ^ n := by
        rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd hvb.symm.dvd n
      have h2 : c * a ^ n ∣ ϖ ^ (vc + n * va) := by
        have h2a : c * a ^ n ∣ ϖ ^ vc * (ϖ ^ va) ^ n :=
          mul_dvd_mul hvc.dvd (pow_dvd_pow_of_dvd hva.dvd n)
        have h2b : ϖ ^ vc * (ϖ ^ va) ^ n = ϖ ^ (vc + n * va) := by
          rw [← pow_mul, mul_comm va n, ← pow_add]
        rwa [h2b] at h2a
      exact h1.trans ((hdvd n).trans h2)
    have hgt : vc + n * va < n * vb := by
      have h1 : n * va + n ≤ n * vb := by
        calc n * va + n = n * (va + 1) := by ring
          _ ≤ n * vb := Nat.mul_le_mul_left n hlt'
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
    have hpow_eq : ϖ ^ (n * vb) = ϖ ^ (vc + n * va) * (ϖ ^ k * ϖ) := by
      rw [hk, pow_succ, pow_add, mul_assoc]
    rw [hpow_eq] at hpow_dvd
    have hne : ϖ ^ (vc + n * va) ≠ 0 := pow_ne_zero _ hϖ_ne
    have hdvd1 : ϖ ^ k * ϖ ∣ 1 := by
      obtain ⟨q, hq⟩ := hpow_dvd
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ hne
      calc ϖ ^ (vc + n * va) * 1 = ϖ ^ (vc + n * va) := mul_one _
        _ = ϖ ^ (vc + n * va) * (ϖ ^ k * ϖ) * q := hq
        _ = ϖ ^ (vc + n * va) * (ϖ ^ k * ϖ * q) := by ring
    exact hϖ.not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_mul_left ϖ (ϖ ^ k)) hdvd1))
  exact hvb.dvd.trans ((pow_dvd_pow ϖ hle).trans hva.symm.dvd)

private lemma X_pow_dvd_of_dvd_mul_of_coeff_zero_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {g v : PowerSeries R} (hg0 : PowerSeries.constantCoeff g ≠ 0) :
    ∀ k : ℕ, (PowerSeries.X : PowerSeries R) ^ k ∣ g * v →
      (PowerSeries.X : PowerSeries R) ^ k ∣ v := by
  intro k
  induction k generalizing v with
  | zero => intro _; rw [pow_zero]; exact one_dvd v
  | succ k ih =>
    intro hdiv
    have hX_ne : (PowerSeries.X : PowerSeries R) ≠ 0 := PowerSeries.X_ne_zero
    have hv0 : PowerSeries.constantCoeff v = 0 := by
      obtain ⟨q, hq⟩ := hdiv
      have h0 := congrArg PowerSeries.constantCoeff hq
      rw [map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (Nat.succ_ne_zero k), zero_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hg0
    have hv_shift : v = PowerSeries.X * PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) v) := by
      have h := PowerSeries.sub_const_eq_X_mul_shift v
      rw [hv0, map_zero, sub_zero] at h
      exact h
    set v' := PowerSeries.mk (fun n ↦ PowerSeries.coeff (n + 1) v)
    have hdiv' : (PowerSeries.X : PowerSeries R) ^ k ∣ g * v' := by
      obtain ⟨q, hq⟩ := hdiv
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ hX_ne
      calc PowerSeries.X * (g * v') = g * (PowerSeries.X * v') := by ring
        _ = g * v := by rw [← hv_shift]
        _ = PowerSeries.X ^ (k + 1) * q := hq
        _ = PowerSeries.X * (PowerSeries.X ^ k * q) := by rw [pow_succ', mul_assoc]
    obtain ⟨w, hw⟩ := ih hdiv'
    exact ⟨w, by rw [hv_shift, hw, pow_succ', mul_assoc]⟩

private lemma exists_eq_X_pow_mul_coeff_zero_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (f : PowerSeries R) (hf : f ≠ 0) :
    ∃ (k : ℕ) (f' : PowerSeries R),
      PowerSeries.constantCoeff f' ≠ 0 ∧ f = (PowerSeries.X : PowerSeries R) ^ k * f' := by
  classical
  have hex : ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (PowerSeries.ext h)
  let k := Nat.find hex
  have hk_ne : PowerSeries.coeff k f ≠ 0 := Nat.find_spec hex
  have hk_min : ∀ n < k, PowerSeries.coeff n f = 0 := fun n hn ↦
    not_not.mp (Nat.find_min hex hn)
  let f' : PowerSeries R := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + k) f
  refine ⟨k, f', ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add]
    exact hk_ne
  · ext n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hkn
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hkn]
    · exact hk_min n (Nat.lt_of_not_ge hkn)

private lemma dvd_of_cic_powerSeries_coeff_zero_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (hR : IsCompletelyIntegrallyClosed R) {g' h' : PowerSeries R}
    (hg'0 : PowerSeries.constantCoeff g' ≠ 0) (hh'0 : PowerSeries.constantCoeff h' ≠ 0)
    (f₁ : PowerSeries R) (hdvd₁ : ∀ n : ℕ, g' ^ n ∣ h' * f₁ ^ n) : g' ∣ f₁ := by
  classical
  have hX_ne : (PowerSeries.X : PowerSeries R) ≠ 0 := PowerSeries.X_ne_zero
  have hstep : ∀ s : PowerSeries R, (∀ n : ℕ, g' ^ n ∣ h' * s ^ n) →
      ∃ (c : R) (s' : PowerSeries R),
        s = g' * PowerSeries.C c + PowerSeries.X * s' ∧ (∀ n : ℕ, g' ^ n ∣ h' * s' ^ n) := by
    intro s hs
    have hc_dvd : ∀ n : ℕ, (PowerSeries.constantCoeff g') ^ n ∣
        PowerSeries.constantCoeff h' * (PowerSeries.constantCoeff s) ^ n := fun n ↦ by
      obtain ⟨q, hq⟩ := hs n
      refine ⟨PowerSeries.constantCoeff q, ?_⟩
      have h0 := congrArg PowerSeries.constantCoeff hq
      simpa only [map_mul, map_pow] using h0
    obtain ⟨c, hc⟩ := hR (PowerSeries.constantCoeff s) (PowerSeries.constantCoeff g')
      (PowerSeries.constantCoeff h') hg'0 hh'0 hc_dvd
    let t : PowerSeries R := s - g' * PowerSeries.C c
    have ht0 : PowerSeries.constantCoeff t = 0 := by
      dsimp only [t]
      rw [map_sub, map_mul, PowerSeries.constantCoeff_C, hc, sub_self]
    let s' : PowerSeries R := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) t
    have ht_eq : t = PowerSeries.X * s' := by
      have h1 := PowerSeries.sub_const_eq_X_mul_shift t
      rw [ht0, map_zero, sub_zero] at h1
      exact h1
    have hs_eq : s = g' * PowerSeries.C c + PowerSeries.X * s' := by
      rw [← ht_eq]
      exact (add_sub_cancel _ _).symm
    refine ⟨c, s', hs_eq, fun n ↦ ?_⟩
    have hgn_div : g' ^ n ∣ (PowerSeries.X : PowerSeries R) ^ n * (h' * s' ^ n) := by
      have hrew : (PowerSeries.X : PowerSeries R) ^ n * (h' * s' ^ n) =
          h' * (s + -(g' * PowerSeries.C c)) ^ n := by
        have ht' : PowerSeries.X * s' = s + -(g' * PowerSeries.C c) := by
          rw [← ht_eq]
          exact sub_eq_add_neg s (g' * PowerSeries.C c)
        rw [← ht', mul_pow, mul_left_comm]
      rw [hrew, add_pow, Finset.mul_sum]
      refine Finset.dvd_sum fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      obtain ⟨q, hq⟩ := hs k
      refine ⟨q * (-PowerSeries.C c) ^ (n - k) * (n.choose k : PowerSeries R), ?_⟩
      have hpow : g' ^ n = g' ^ k * g' ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkn]
      have hneg : -(g' * PowerSeries.C c) = g' * (-PowerSeries.C c) := (mul_neg g' _).symm
      rw [hneg, mul_pow, hpow]
      calc h' * (s ^ k * (g' ^ (n - k) * (-PowerSeries.C c) ^ (n - k)) *
            (n.choose k : PowerSeries R))
          = (h' * s ^ k) * (g' ^ (n - k) * (-PowerSeries.C c) ^ (n - k)) *
              (n.choose k : PowerSeries R) := by rw [← mul_assoc, ← mul_assoc]
        _ = (g' ^ k * q) * (g' ^ (n - k) * (-PowerSeries.C c) ^ (n - k)) *
              (n.choose k : PowerSeries R) := by rw [hq]
        _ = g' ^ k * g' ^ (n - k) *
              (q * (-PowerSeries.C c) ^ (n - k) * (n.choose k : PowerSeries R)) := by
            simp only [mul_assoc, mul_left_comm]
    obtain ⟨w, hw⟩ := hgn_div
    have hg'n0 : PowerSeries.constantCoeff (g' ^ n) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero n hg'0
    have hXw : (PowerSeries.X : PowerSeries R) ^ n ∣ w :=
      X_pow_dvd_of_dvd_mul_of_coeff_zero_ne_zero hg'n0 n ⟨h' * s' ^ n, hw.symm⟩
    obtain ⟨w', rfl⟩ := hXw
    refine ⟨w', ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero n hX_ne)
    rw [hw, mul_left_comm]
  let State := { s : PowerSeries R // ∀ n : ℕ, g' ^ n ∣ h' * s ^ n }
  let stepFn (st : State) : R × State :=
    let c := (hstep st.1 st.2).choose
    let s' := (hstep st.1 st.2).choose_spec.choose
    (c, ⟨s', (hstep st.1 st.2).choose_spec.choose_spec.2⟩)
  let seq : ℕ → State := fun d ↦ Nat.rec ⟨f₁, hdvd₁⟩ (fun _ st ↦ (stepFn st).2) d
  let qCoeff : ℕ → R := fun d ↦ (stepFn (seq d)).1
  have hseq_step : ∀ d : ℕ,
      (seq d).1 = g' * PowerSeries.C (qCoeff d) + PowerSeries.X * (seq (d + 1)).1 := fun d ↦
    (hstep (seq d).1 (seq d).2).choose_spec.choose_spec.1
  have hdecomp : ∀ d : ℕ,
      f₁ = g' * (∑ i ∈ Finset.range d, PowerSeries.monomial i (qCoeff i)) +
        (PowerSeries.X : PowerSeries R) ^ d * (seq d).1 := by
    intro d
    induction d with
    | zero => simp [seq]
    | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, PowerSeries.monomial_eq_C_mul_X_pow]
      rw [ih, hseq_step d, mul_add, add_assoc]
      congr 1
      rw [mul_left_comm g', mul_comm (PowerSeries.X ^ d) (g' * _), pow_succ, mul_assoc,
        mul_left_comm (PowerSeries.C (qCoeff d)), mul_assoc]
  let q : PowerSeries R := PowerSeries.mk qCoeff
  refine ⟨q, ?_⟩
  ext d
  have hdiff : f₁ - g' * q =
      g' * ((∑ i ∈ Finset.range (d + 1), PowerSeries.monomial i (qCoeff i)) - q) +
        (PowerSeries.X : PowerSeries R) ^ (d + 1) * (seq (d + 1)).1 := by
    rw [hdecomp (d + 1), mul_sub, add_sub_right_comm]
  rw [← sub_eq_zero, ← map_sub, hdiff, map_add, PowerSeries.coeff_mul]
  have hX0 : PowerSeries.coeff d
      ((PowerSeries.X : PowerSeries R) ^ (d + 1) * (seq (d + 1)).1) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  rw [hX0, add_zero]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hx2 : x.2 < d + 1 := by
    have hsum : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    omega
  have hsub0 : PowerSeries.coeff x.2
      ((∑ i ∈ Finset.range (d + 1), PowerSeries.monomial i (qCoeff i)) - q) = 0 := by
    rw [map_sub, map_sum, PowerSeries.coeff_mk]
    have hsum_i : (∑ i ∈ Finset.range (d + 1),
        PowerSeries.coeff x.2 (PowerSeries.monomial i (qCoeff i))) = qCoeff x.2 := by
      rw [Finset.sum_eq_single x.2]
      · simp
      · intro i _ hix; simp [PowerSeries.coeff_monomial, hix.symm]
      · intro hmem; exact (hmem (Finset.mem_range.mpr hx2)).elim
    rw [hsum_i, sub_self]
  rw [hsub0, mul_zero]

private lemma isCompletelyIntegrallyClosed_powerSeries {R : Type*} [CommRing R] [IsDomain R]
    (hR : IsCompletelyIntegrallyClosed R) : IsCompletelyIntegrallyClosed (PowerSeries R) := by
  intro f g h hg hh hdvd
  rcases eq_or_ne f 0 with rfl | hf
  · exact dvd_zero g
  obtain ⟨vf, f', hf'0, hf_eq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero f hf
  obtain ⟨vg, g', hg'0, hg_eq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero g hg
  obtain ⟨vh, h', hh'0, hh_eq⟩ := exists_eq_X_pow_mul_coeff_zero_ne_zero h hh
  have hX_ne : (PowerSeries.X : PowerSeries R) ≠ 0 := PowerSeries.X_ne_zero
  have hvg_le : vg ≤ vf := by
    by_contra hlt
    have hlt' : vf < vg := Nat.lt_of_not_ge hlt
    let n := vh + 1
    have hgt : vh + n * vf < n * vg := by
      have h1 : n * vf + n ≤ n * vg := by
        calc n * vf + n = n * (vf + 1) := by ring
          _ ≤ n * vg := Nat.mul_le_mul_left n hlt'
      omega
    obtain ⟨q, hq⟩ := hdvd n
    rw [hf_eq, hg_eq, hh_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hq
    have hX_div : (PowerSeries.X : PowerSeries R) ^ (n * vg) ∣
        (PowerSeries.X : PowerSeries R) ^ (vh + n * vf) * (h' * f' ^ n) := by
      refine ⟨g' ^ n * q, ?_⟩
      have hL : (PowerSeries.X : PowerSeries R) ^ (vh + n * vf) * (h' * f' ^ n) =
          ((PowerSeries.X : PowerSeries R) ^ vh * h') *
            ((PowerSeries.X : PowerSeries R) ^ (vf * n) * f' ^ n) := by
        rw [pow_add, mul_comm n vf, mul_mul_mul_comm]
      rw [hL, hq, mul_comm vg n, mul_assoc]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
    have hXpow : (PowerSeries.X : PowerSeries R) ^ (n * vg) =
        (PowerSeries.X : PowerSeries R) ^ (vh + n * vf) *
          ((PowerSeries.X : PowerSeries R) ^ k * PowerSeries.X) := by
      rw [hk, pow_succ, pow_add, mul_assoc]
    rw [hXpow] at hX_div
    obtain ⟨r, hr⟩ := hX_div
    have hmul : h' * f' ^ n = PowerSeries.X ^ k * PowerSeries.X * r := by
      apply mul_left_cancel₀ (pow_ne_zero (vh + n * vf) hX_ne)
      rw [hr, mul_assoc]
    have hc0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_pow, map_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul] at hc0
    exact mul_ne_zero hh'0 (pow_ne_zero n hf'0) hc0
  let f₁ : PowerSeries R := (PowerSeries.X : PowerSeries R) ^ (vf - vg) * f'
  have hf₁_eq : f = (PowerSeries.X : PowerSeries R) ^ vg * f₁ := by
    dsimp only [f₁]
    rw [hf_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hvg_le]
  have hdvd₁ : ∀ n : ℕ, g' ^ n ∣ h' * f₁ ^ n := by
    intro n
    obtain ⟨q, hq⟩ := hdvd n
    have hq' : ((PowerSeries.X : PowerSeries R) ^ vh * h') *
        ((PowerSeries.X : PowerSeries R) ^ (vg * n) * f₁ ^ n) =
        ((PowerSeries.X : PowerSeries R) ^ (vg * n) * g' ^ n) * q := by
      have h1 : f ^ n = (PowerSeries.X : PowerSeries R) ^ (vg * n) * f₁ ^ n := by
        rw [hf₁_eq, mul_pow, ← pow_mul]
      have h2 : g ^ n = (PowerSeries.X : PowerSeries R) ^ (vg * n) * g' ^ n := by
        rw [hg_eq, mul_pow, ← pow_mul]
      rw [← h1, ← h2, ← hh_eq]
      exact hq
    have hcancel : (PowerSeries.X : PowerSeries R) ^ vh * (h' * f₁ ^ n) = g' ^ n * q := by
      apply mul_left_cancel₀ (pow_ne_zero (vg * n) hX_ne)
      have hL : (PowerSeries.X : PowerSeries R) ^ (vg * n) *
          ((PowerSeries.X : PowerSeries R) ^ vh * (h' * f₁ ^ n)) =
          ((PowerSeries.X : PowerSeries R) ^ vh * h') *
            ((PowerSeries.X : PowerSeries R) ^ (vg * n) * f₁ ^ n) := by
        rw [mul_left_comm (PowerSeries.X ^ (vg * n)), mul_assoc (PowerSeries.X ^ vh),
          mul_left_comm h', ← mul_assoc (PowerSeries.X ^ vh)]
      rw [hL, hq', mul_assoc]
    have hg'n0 : PowerSeries.constantCoeff (g' ^ n) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero n hg'0
    have hXq : (PowerSeries.X : PowerSeries R) ^ vh ∣ q :=
      X_pow_dvd_of_dvd_mul_of_coeff_zero_ne_zero hg'n0 vh ⟨h' * f₁ ^ n, hcancel.symm⟩
    obtain ⟨q', rfl⟩ := hXq
    refine ⟨q', ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero vh hX_ne)
    rw [hcancel, mul_left_comm]
  obtain ⟨q, hq⟩ := dvd_of_cic_powerSeries_coeff_zero_ne_zero hR hg'0 hh'0 f₁ hdvd₁
  refine ⟨q, ?_⟩
  rw [hf₁_eq, hq, hg_eq, mul_assoc]

private lemma isDomain_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] [IsDomain R]
    (e : R ≃+* S) : IsDomain S :=
  Function.Injective.isDomain e.symm.toRingHom e.symm.injective

private lemma isDomain_mvPowerSeries (m : ℕ) {R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries (Fin m) R) := by
  induction m with
  | zero =>
    exact isDomain_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).symm.toRingEquiv
  | succ m ih =>
    let _ : IsDomain (MvPowerSeries (Fin m) R) := ih
    exact isDomain_of_ringEquiv (MvPowerSeries.finSuccEquiv R m).symm.toRingEquiv

private lemma isCompletelyIntegrallyClosed_mvPowerSeries (m : ℕ) {R : Type*} [CommRing R]
    [IsDomain R] (hR : IsCompletelyIntegrallyClosed R) :
    IsCompletelyIntegrallyClosed (MvPowerSeries (Fin m) R) := by
  induction m with
  | zero =>
    exact isCompletelyIntegrallyClosed_of_ringEquiv
      (MvPowerSeries.isEmptyEquiv (Fin 0) R).symm.toRingEquiv hR
  | succ m ih =>
    let _ : IsDomain (MvPowerSeries (Fin m) R) := isDomain_mvPowerSeries m
    exact isCompletelyIntegrallyClosed_of_ringEquiv
      (MvPowerSeries.finSuccEquiv R m).symm.toRingEquiv
      (isCompletelyIntegrallyClosed_powerSeries ih)

private lemma isIntegrallyClosed_of_isCompletelyIntegrallyClosed {R : Type*} [CommRing R]
    [IsDomain R] (hR : IsCompletelyIntegrallyClosed R) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  let K := FractionRing R
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK_ne : algebraMap R K b ≠ 0 :=
    fun h ↦ hb_ne (IsFractionRing.injective R K (by rw [h, map_zero]))
  obtain ⟨P, hP_monic, hP_eval⟩ := hx
  let z : K := algebraMap R K a / algebraMap R K b
  let d : ℕ := P.natDegree
  have hspan : ∀ n : ℕ, ∃ r : Fin d → R,
      z ^ n = ∑ i : Fin d, algebraMap R K (r i) * z ^ (i : ℕ) := by
    cases hd_eq : d with
    | zero =>
      exfalso
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hd_eq
      rw [hP1, Polynomial.eval₂_one] at hP_eval
      exact one_ne_zero hP_eval
    | succ d' =>
      have hdeg : P.natDegree = d' + 1 := hd_eq
      have hzd : z ^ (d' + 1) =
          ∑ i : Fin (d' + 1), algebraMap R K (-P.coeff i) * z ^ (i : ℕ) := by
        have heval : Polynomial.eval₂ (algebraMap R K) z P =
            (∑ i : Fin (d' + 1), algebraMap R K (P.coeff i) * z ^ (i : ℕ)) + z ^ (d' + 1) := by
          rw [Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg,
            hP_monic.coeff_natDegree, map_one, one_mul, hdeg, ← Fin.sum_univ_eq_sum_range]
        rw [hP_eval] at heval
        have hneg : z ^ (d' + 1) =
            -(∑ i : Fin (d' + 1), algebraMap R K (P.coeff i) * z ^ (i : ℕ)) :=
          eq_neg_of_add_eq_zero_right heval.symm
        rw [hneg, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_neg, neg_mul]
      intro n
      induction n with
      | zero =>
        refine ⟨fun i ↦ if i.val = 0 then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single (0 : Fin (d' + 1))]
        · simp
        · intro i _ hi
          have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [hi0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | succ n ih =>
        obtain ⟨r, hr⟩ := ih
        let r' : Fin (d' + 1) → R := fun i ↦
          (if h : 0 < i.val then r ⟨i.val - 1, by omega⟩ else 0) +
            r (Fin.last d') * (-P.coeff i.val)
        refine ⟨r', ?_⟩
        rw [pow_succ, hr, Finset.sum_mul]
        have hsplit : (∑ i : Fin (d' + 1), algebraMap R K (r i) * z ^ (i : ℕ) * z) =
            (∑ i : Fin (d' + 1), if h : 0 < i.val then
              algebraMap R K (r ⟨i.val - 1, by omega⟩) * z ^ (i : ℕ) else 0) +
            algebraMap R K (r (Fin.last d')) * z ^ (d' + 1) := by
          have hrew : ∀ i : Fin (d' + 1), algebraMap R K (r i) * z ^ (i : ℕ) * z =
              algebraMap R K (r i) * z ^ (i.val + 1) := fun i ↦ by rw [mul_assoc, ← pow_succ]
          simp_rw [hrew]
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
            Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel, Fin.val_last, Fin.val_castSucc]
          exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ rfl)
        rw [hsplit, hzd, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [r', map_add, map_mul, add_mul, mul_assoc]
        split_ifs <;> simp
  let c : R := b ^ d
  have hc_ne : c ≠ 0 := pow_ne_zero d hb_ne
  have hdvd : ∀ n : ℕ, b ^ n ∣ c * a ^ n := by
    intro n
    obtain ⟨r, hr⟩ := hspan n
    let y : R := ∑ i : Fin d, r i * (b ^ (d - i.val) * a ^ i.val)
    refine ⟨y, IsFractionRing.injective R K ?_⟩
    have hbn_ne : algebraMap R K b ^ n ≠ 0 := pow_ne_zero n hbK_ne
    have hclear : algebraMap R K c * z ^ n = algebraMap R K y := by
      rw [hr, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : i.val ≤ d := le_of_lt i.isLt
      have hbi_ne : algebraMap R K b ^ i.val ≠ 0 := pow_ne_zero i.val hbK_ne
      dsimp only [c, z]
      rw [map_pow, map_mul, map_mul, map_pow, map_pow, div_pow]
      have hpow : algebraMap R K b ^ d =
          algebraMap R K b ^ (d - i.val) * algebraMap R K b ^ i.val := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]
      calc algebraMap R K b ^ (d - i.val) * algebraMap R K b ^ i.val *
            (algebraMap R K (r i) * (algebraMap R K a ^ i.val / algebraMap R K b ^ i.val))
          = algebraMap R K (r i) * (algebraMap R K b ^ (d - i.val) *
              (algebraMap R K a ^ i.val / algebraMap R K b ^ i.val * algebraMap R K b ^ i.val)) := by
            ring
        _ = algebraMap R K (r i) * (algebraMap R K b ^ (d - i.val) * algebraMap R K a ^ i.val) := by
            rw [div_mul_cancel₀ _ hbi_ne]
    dsimp only [c, z] at hclear
    rw [map_pow, div_pow] at hclear
    dsimp only [c]
    rw [map_mul, map_pow, map_pow, map_mul, map_pow]
    calc algebraMap R K b ^ d * algebraMap R K a ^ n
        = algebraMap R K b ^ d *
            (algebraMap R K a ^ n / algebraMap R K b ^ n * algebraMap R K b ^ n) := by
          rw [div_mul_cancel₀ _ hbn_ne]
      _ = (algebraMap R K b ^ d * (algebraMap R K a ^ n / algebraMap R K b ^ n)) *
            algebraMap R K b ^ n := by ring
      _ = algebraMap R K y * algebraMap R K b ^ n := by rw [hclear]
      _ = algebraMap R K b ^ n * algebraMap R K y := mul_comm _ _
  obtain ⟨y, hy⟩ := hR a b c hb_ne hc_ne hdvd
  refine ⟨y, ?_⟩
  rw [hy, map_mul, mul_div_cancel_left₀ _ hbK_ne]

private lemma charZero_wittVector (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    CharZero (WittVector p k) := by
  have hsub : ∀ n : ℕ, (n : WittVector p k) = 0 → n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h0 : n = 0
      · exact h0
      · have hmod : (n : k) = 0 := by
          have hc := congrArg (WittVector.constantCoeff (p := p) (R := k)) hn
          simpa using hc
        obtain ⟨q, rfl⟩ := (CharP.cast_eq_zero_iff k p n).mp hmod
        have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h ↦ h0 (by simp [h])
        have hq_lt : q < p * q := by nlinarith [(Fact.out : p.Prime).one_lt]
        have hp_ne : (p : WittVector p k) ≠ 0 := WittVector.p_nonzero p k
        rw [Nat.cast_mul] at hn
        have hq0 : (q : WittVector p k) = 0 := (mul_eq_zero.mp hn).resolve_left hp_ne
        simp [ih q hq_lt hq0]
  refine ⟨fun a b hab ↦ ?_⟩
  rcases le_total a b with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hd : (d : WittVector p k) = 0 := by
      rw [Nat.cast_add] at hab
      exact add_left_cancel (hab.symm.trans (add_zero _).symm)
    simp [hsub d hd]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hd : (d : WittVector p k) = 0 := by
      rw [Nat.cast_add] at hab
      exact add_left_cancel (hab.trans (add_zero _).symm)
    simp [hsub d hd]

private lemma clear_denom_fractionRing {A R₁ : Type}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing R₁] [IsDomain R₁] [Algebra A R₁] [Module.Finite A R₁] [FaithfulSMul A R₁]
    (x : FractionRing R₁) :
    ∃ (s : R₁) (r : A), r ≠ 0 ∧
      x = algebraMap R₁ (FractionRing R₁) s / algebraMap A (FractionRing R₁) r := by
  let L := FractionRing R₁
  have : FaithfulSMul A L := inferInstance
  have hAR₁_int : Algebra.IsIntegral A R₁ := Algebra.IsIntegral.of_finite A R₁
  obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := R₁) x
  have ht_int : IsIntegral A t := hAR₁_int.isIntegral t
  let q := minpoly A t
  have hq_ne : q ≠ 0 := minpoly.ne_zero ht_int
  have hq_c0 : q.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨q', hq'⟩ := hdvd
    have hq'_ne : q' ≠ 0 := fun h ↦ hq_ne (by rw [hq', h, mul_zero])
    have heval : t * Polynomial.aeval t q' = 0 := by
      have h1 : Polynomial.aeval t q = 0 := minpoly.aeval A t
      rw [hq', map_mul, Polynomial.aeval_X] at h1
      exact h1
    have hq'_zero : Polynomial.aeval t q' = 0 :=
      (mul_eq_zero.mp heval).resolve_left (nonZeroDivisors.ne_zero ht)
    have hq_dvd : q ∣ q' := (minpoly.isIntegrallyClosed_dvd_iff ht_int q').mp hq'_zero
    have hdeg_le : q.natDegree ≤ q'.natDegree := Polynomial.natDegree_le_of_dvd hq_dvd hq'_ne
    have hdeg_eq : q.natDegree = q'.natDegree + 1 := by
      rw [hq', Polynomial.natDegree_X_mul hq'_ne]
    omega
  obtain ⟨q', hq'⟩ :
      ∃ q' : Polynomial A, q = Polynomial.C (q.coeff 0) + Polynomial.X * q' := by
    refine ⟨q.divX, ?_⟩
    simpa only [add_comm] using (Polynomial.X_mul_divX_add q).symm
  have hmul_eq : t * (-Polynomial.aeval t q') = algebraMap A R₁ (q.coeff 0) := by
    have h1 : Polynomial.aeval t q = 0 := minpoly.aeval A t
    rw [hq', map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h1
    linear_combination -h1
  refine ⟨s * (-Polynomial.aeval t q'), q.coeff 0, hq_c0, ?_⟩
  have htL : algebraMap R₁ L t ≠ 0 :=
    fun h ↦ nonZeroDivisors.ne_zero ht (IsFractionRing.injective R₁ L (by rw [h, map_zero]))
  have hrL : algebraMap A L (q.coeff 0) ≠ 0 :=
    fun h ↦ hq_c0 (FaithfulSMul.algebraMap_injective A L (by rw [h, map_zero]))
  rw [div_eq_div_iff htL hrL, ← map_mul, mul_assoc, mul_comm (-Polynomial.aeval t q') t,
    hmul_eq, IsScalarTower.algebraMap_apply A R₁ L, map_mul]

private lemma exists_primitive_conductor_of_isIntegrallyClosed {A R₁ : Type}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A]
    [CommRing R₁] [IsDomain R₁] [Algebra A R₁] [Module.Finite A R₁]
    (hinj : Function.Injective (algebraMap A R₁)) :
    ∃ (θ : R₁) (h₀ : A) (F : Polynomial A),
      F.Monic ∧
      1 ≤ F.natDegree ∧
      RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A →+* R₁) = Ideal.span {F} ∧
      h₀ ≠ 0 ∧
      ∀ s : R₁, algebraMap A R₁ h₀ * s ∈ Algebra.adjoin A ({θ} : Set R₁) := by
  classical
  have : FaithfulSMul A R₁ :=
    ⟨fun h ↦ hinj (by simpa only [Algebra.smul_def, mul_one] using h 1)⟩
  let K := FractionRing A
  let L := FractionRing R₁
  have : FaithfulSMul A L := inferInstance
  let _ : Algebra K L := FractionRing.liftAlgebra A L
  have : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  have hK_char0 : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  have hAR₁_int : Algebra.IsIntegral A R₁ := Algebra.IsIntegral.of_finite A R₁
  have hKL_fin : Module.Finite K L := by
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := A) (M := R₁)
    have hs_L : ∀ s : R₁,
        algebraMap R₁ L s ∈ Submodule.span K (G.image (algebraMap R₁ L) : Set L) := by
      intro s
      have hs_mem : s ∈ Submodule.span A (G : Set R₁) := hG ▸ Submodule.mem_top
      induction hs_mem using Submodule.span_induction with
      | mem g hg =>
        exact Submodule.subset_span (by rw [Finset.coe_image]; exact ⟨g, hg, rfl⟩)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha =>
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A R₁ L,
          IsScalarTower.algebraMap_apply A K L, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ ha
    refine Module.Finite.of_fg_top ⟨G.image (algebraMap R₁ L), eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨s, r, _, rfl⟩ := clear_denom_fractionRing (A := A) x
    rw [div_eq_mul_inv, mul_comm, IsScalarTower.algebraMap_apply A K L, ← map_inv₀,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hs_L s)
  have hKL_int : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite K L
  have hKL_sep : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral K L
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element K L
  obtain ⟨θ, _, _, hθ₀_eq⟩ := clear_denom_fractionRing (A := A) θ₀
  have hθ_gen : IntermediateField.adjoin K ({algebraMap R₁ L θ} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hθ₀, IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, hθ₀_eq, div_eq_mul_inv, mul_comm,
      IsScalarTower.algebraMap_apply A K L, ← map_inv₀]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin K _ rfl)
  have hθ_int : IsIntegral A θ := hAR₁_int.isIntegral θ
  let F : Polynomial A := minpoly A θ
  have hF_monic : F.Monic := minpoly.monic hθ_int
  have hF_deg : 1 ≤ F.natDegree := by
    by_contra hlt
    have h0 : F.natDegree = 0 := by omega
    have h1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF_monic h0
    have hzero := minpoly.aeval A θ
    change Polynomial.aeval θ F = 0 at hzero
    rw [h1, map_one] at hzero
    exact one_ne_zero hzero
  have hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A →+* R₁) =
      Ideal.span {F} := minpoly.ker_eval hθ_int
  have hmult_adjoin : ∀ s : R₁, ∃ d : A, d ≠ 0 ∧
      algebraMap A R₁ d * s ∈ Algebra.adjoin A ({θ} : Set R₁) := by
    intro s
    have hmem : algebraMap R₁ L s ∈ Algebra.adjoin K ({algebraMap R₁ L θ} : Set L) := by
      have h1 : algebraMap R₁ L s ∈
          (IntermediateField.adjoin K ({algebraMap R₁ L θ} : Set L)).toSubalgebra := by
        rw [hθ_gen]; trivial
      rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        fun _ _ ↦ (hKL_int.isIntegral _).isAlgebraic] at h1
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    have hcoeff : ∀ i : ℕ, ∃ (a b : A), b ≠ 0 ∧
        Q.coeff i = algebraMap A K a / algebraMap A K b := fun i ↦ by
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := A) (Q.coeff i)
      exact ⟨a, b, nonZeroDivisors.ne_zero hb, hab.symm⟩
    choose a b hb hQb using hcoeff
    let d : A := ∏ i ∈ Finset.range (Q.natDegree + 1), b i
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i
    have hclear_i : ∀ i ∈ Finset.range (Q.natDegree + 1),
        ∃ c : A, algebraMap A K d * Q.coeff i = algebraMap A K c := fun i hi ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem b hi
      refine ⟨q * a i, ?_⟩
      have hbi : algebraMap A K (b i) ≠ 0 :=
        fun h ↦ hb i (IsFractionRing.injective A K (by rw [h, map_zero]))
      dsimp only [d]
      rw [hq, map_mul, hQb i, map_mul]
      have hcancel : algebraMap A K (b i) * algebraMap A K q *
          (algebraMap A K (a i) / algebraMap A K (b i)) =
          algebraMap A K q *
            (algebraMap A K (a i) / algebraMap A K (b i) * algebraMap A K (b i)) := by ring
      rw [hcancel, div_mul_cancel₀ _ hbi]
    choose c hc using fun i : Fin (Q.natDegree + 1) ↦ hclear_i i.val (Finset.mem_range.mpr i.isLt)
    let rhs : R₁ := ∑ i : Fin (Q.natDegree + 1), algebraMap A R₁ (c i) * θ ^ (i : ℕ)
    refine ⟨d, hd_ne, ?_⟩
    have heq : algebraMap A R₁ d * s = rhs := by
      apply IsFractionRing.injective R₁ L
      have hQ' : Polynomial.aeval (algebraMap R₁ L θ) Q = algebraMap R₁ L s := hQ
      rw [map_mul, ← IsScalarTower.algebraMap_apply A R₁ L, IsScalarTower.algebraMap_apply A K L,
        ← hQ', Polynomial.aeval_eq_sum_range, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range,
        map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, hc i, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A R₁ L]
    rw [heq]
    let Rθ : Subalgebra A R₁ := Algebra.adjoin A ({θ} : Set R₁)
    have hθ_mem : θ ∈ Rθ := Algebra.subset_adjoin (Set.mem_singleton θ)
    refine Subalgebra.sum_mem Rθ fun i _ ↦
      Subalgebra.mul_mem Rθ (Subalgebra.algebraMap_mem Rθ (c i))
        (Subalgebra.pow_mem Rθ hθ_mem (i : ℕ))
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := A) (M := R₁)
  choose d hd_ne hd_mem using hmult_adjoin
  refine ⟨θ, ∏ x ∈ G, d x, F, hF_monic, hF_deg, hF_ker,
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ hd_ne x, fun s ↦ ?_⟩
  have hs : s ∈ Submodule.span A (G : Set R₁) := hG ▸ Submodule.mem_top
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d hx
    rw [hq, map_mul, mul_comm (algebraMap A R₁ (d x)), mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ q) (hd_mem x)
  | zero => rw [mul_zero]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Subalgebra.add_mem _ hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_left_comm]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hx

end PrimitiveConductorProof

theorem OMA.solution :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro p m _ k _ _ _ R₁ _ _ φ hφinj hφfin
  let W := WittVector p k
  let A := MvPowerSeries (Fin m) W
  let _ : Algebra A R₁ := φ.toAlgebra
  have hAR₁_fin : Module.Finite A R₁ := hφfin
  let _ : IsDomain A := PrimitiveConductorProof.isDomain_mvPowerSeries m
  let _ : IsDomain (MvPowerSeries (Fin m) k) := PrimitiveConductorProof.isDomain_mvPowerSeries m
  have hA_cic : PrimitiveConductorProof.IsCompletelyIntegrallyClosed A :=
    PrimitiveConductorProof.isCompletelyIntegrallyClosed_mvPowerSeries m
      PrimitiveConductorProof.isCompletelyIntegrallyClosed_of_dvr
  have : IsIntegrallyClosed A :=
    PrimitiveConductorProof.isIntegrallyClosed_of_isCompletelyIntegrallyClosed hA_cic
  have hW_cz : CharZero W := PrimitiveConductorProof.charZero_wittVector p k
  have hA_cz : CharZero A :=
    charZero_of_injective_algebraMap (MvPowerSeries.C_injective (σ := Fin m) (R := W))
  obtain ⟨θ, h₀, F, hF_monic, hF_deg, hF_ker, hh₀_ne, hh₀_cond⟩ :=
    PrimitiveConductorProof.exists_primitive_conductor_of_isIntegrallyClosed
      (A := A) (R₁ := R₁) hφinj
  -- Factor out the maximal power of `p` dividing `h₀` in `A = MvPowerSeries (Fin m) W`.
  have hex_not_dvd : ∃ n : ℕ, ¬ ((p : A) ^ (n + 1) ∣ h₀) := by
    have hcoeff_ne : ∃ α : Fin m →₀ ℕ, MvPowerSeries.coeff α h₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hh₀_ne (MvPowerSeries.ext h)
    obtain ⟨α, hα⟩ := hcoeff_ne
    obtain ⟨N, u, hu⟩ := WittVector.exists_eq_pow_p_mul' (MvPowerSeries.coeff α h₀) hα
    refine ⟨N, fun hdvd ↦ ?_⟩
    obtain ⟨q, hq⟩ := hdvd
    have hnat : (p : A) ^ (N + 1) = MvPowerSeries.C ((p : W) ^ (N + 1)) := by
      rw [map_pow, map_natCast]
    have hc := congrArg (MvPowerSeries.coeff α) hq
    rw [hu, hnat, MvPowerSeries.coeff_C_mul] at hc
    have hpW_ne : (p : W) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hu_eq : (u : W) = (p : W) * MvPowerSeries.coeff α q := by
      apply mul_left_cancel₀ (pow_ne_zero N hpW_ne)
      rw [hc, pow_succ, mul_assoc]
    have hp_unit : IsUnit (p : W) := isUnit_of_mul_isUnit_left (hu_eq ▸ u.isUnit)
    exact (WittVector.irreducible p (k := k)).not_isUnit hp_unit
  let a : ℕ := Nat.find hex_not_dvd
  have ha_not_dvd : ¬ ((p : A) ^ (a + 1) ∣ h₀) := Nat.find_spec hex_not_dvd
  have ha_dvd : (p : A) ^ a ∣ h₀ := by
    cases ha_eq : a with
    | zero => rw [pow_zero]; exact one_dvd h₀
    | succ a' =>
      have hlt : a' < a := by omega
      exact not_not.mp (Nat.find_min hex_not_dvd hlt)
  obtain ⟨g, hg_eq⟩ := ha_dvd
  have hg_ne : g ≠ 0 := fun h0 ↦ hh₀_ne (by rw [hg_eq, h0, mul_zero])
  have hp_ndvd_g : ¬ ((p : A) ∣ g) := fun ⟨g', hg'⟩ ↦
    ha_not_dvd ⟨g', by rw [hg_eq, hg', pow_succ, mul_assoc]⟩
  -- `A ⧸ (p) ↪ MvPowerSeries (Fin m) k` is a domain, so `¬ (p ∣ g)` implies `g` is regular mod `p`.
  let ψ : A →+* MvPowerSeries (Fin m) k :=
    MvPowerSeries.map (WittVector.constantCoeff (p := p) (R := k))
  have hker_ψ : RingHom.ker ψ = Ideal.span {(p : A)} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have hdiv_coeff : ∀ α : Fin m →₀ ℕ, ∃ c : W, MvPowerSeries.coeff α f = (p : W) * c := by
        intro α
        have hc0 : (MvPowerSeries.coeff α f).coeff 0 = 0 := by
          have h1 := congrArg (MvPowerSeries.coeff α) hf
          dsimp only [ψ] at h1
          rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero] at h1
          exact h1
        rcases eq_or_ne (MvPowerSeries.coeff α f) 0 with h0 | hne
        · exact ⟨0, by rw [h0, mul_zero]⟩
        · obtain ⟨n, u, hn⟩ := WittVector.exists_eq_pow_p_mul' (MvPowerSeries.coeff α f) hne
          cases n with
          | zero =>
            rw [pow_zero, one_mul] at hn
            have hu0 : IsUnit ((MvPowerSeries.coeff α f).coeff 0) :=
              (hn ▸ u.isUnit).map (WittVector.constantCoeff (p := p) (R := k))
            rw [hc0] at hu0
            exact (not_isUnit_zero hu0).elim
          | succ n' =>
            exact ⟨(p : W) ^ n' * (u : W), by rw [hn, pow_succ', mul_assoc]⟩
      choose c hc using hdiv_coeff
      let c' : A := c
      refine ⟨c', MvPowerSeries.ext fun α ↦ ?_⟩
      have hnat : (p : A) = MvPowerSeries.C (p : W) := (map_natCast (MvPowerSeries.C) p).symm
      rw [hnat, MvPowerSeries.coeff_C_mul]
      exact hc α
    · rintro ⟨q, rfl⟩
      ext α
      have hnat : (p : A) = MvPowerSeries.C (p : W) := (map_natCast (MvPowerSeries.C) p).symm
      rw [hnat, MvPowerSeries.coeff_zero]
      change WittVector.constantCoeff (MvPowerSeries.coeff α (MvPowerSeries.C (p : W) * q)) = 0
      rw [MvPowerSeries.coeff_C_mul, map_mul, WittVector.constantCoeff_apply,
        WittVector.coeff_p_zero, zero_mul]
  have hψ_g_ne : ψ g ≠ 0 := by
    intro h0
    have hmem : g ∈ Ideal.span {(p : A)} := hker_ψ ▸ RingHom.mem_ker.mpr h0
    exact hp_ndvd_g (Ideal.mem_span_singleton.mp hmem)
  have hg_reg_modp : IsSMulRegular (A ⧸ Ideal.span {(p : A)}) g := by
    intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    have hmem : g * (x₁ - x₂) ∈ Ideal.span {(p : A)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, sub_eq_zero]
      exact hq
    have hmul0 : ψ g * ψ (x₁ - x₂) = 0 := by
      rw [← map_mul]
      exact RingHom.mem_ker.mp (hker_ψ.symm ▸ hmem)
    have hx0 : ψ (x₁ - x₂) = 0 := (mul_eq_zero.mp hmul0).resolve_left hψ_g_ne
    have hsub : x₁ - x₂ ∈ Ideal.span {(p : A)} := hker_ψ ▸ RingHom.mem_ker.mpr hx0
    exact Ideal.Quotient.eq.mpr hsub
  have hF_ker' : RingHom.ker (Polynomial.eval₂RingHom φ θ) = Ideal.span {F} := hF_ker
  refine ⟨θ, g, a, F, hF_monic, hF_deg, hF_ker', hg_reg_modp, hg_ne, fun s ↦ ?_⟩
  have hmem : φ ((p : A) ^ a * g) * s ∈ Algebra.adjoin A ({θ} : Set R₁) := by
    rw [← hg_eq]
    exact hh₀_cond s
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, hP⟩
