import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1
import Mathlib

/-!
Decompose the Mordell-Weil group E(K) over an imaginary quadratic Heegner field K
into the plus and minus eigenspaces of complex conjugation c : K ≃ₐ[ℚ] K via the
identity `2 • T = (T + c T) + (T - c T)`:
- H1: When L(E, 1) ≠ 0, every c-invariant point of E(K) is torsion (plus-eigenspace).
- H2: Under the Heegner hypothesis with ord_{s=1} L(E/K, s) = 1, the minus-eigenspace
  of c contains a non-torsion point Q that generates E(K)⁻ up to torsion.
From H1 and H2, we construct the unique nontrivial Galois involution c of K/ℚ and
assemble the full finite-index generation `m • T = k • Q` on E(K).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R2

open NumberField IsDedekindDomain WeierstrassCurve

private lemma exists_quad_involution (K : Type) [Field K] [NumberField K] [Algebra ℚ K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ c : K ≃ₐ[ℚ] K, c ≠ AlgEquiv.refl ∧ ∀ x : K, c (c x) = x := by
  classical
  have : Normal ℚ K := by
    refine ⟨fun x ↦ ?_⟩
    have hdeg_le : (minpoly ℚ x).natDegree ≤ 2 := by
      have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) x)
      have h2 : Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {x}) ≤ Module.finrank ℚ K :=
        Submodule.finrank_le (IntermediateField.adjoin ℚ {x}).toSubmodule
      omega
    have hmap_deg : ((minpoly ℚ x).map (algebraMap ℚ K)).natDegree ≤ 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective]
      exact hdeg_le
    by_cases h1 : ((minpoly ℚ x).map (algebraMap ℚ K)).natDegree ≤ 1
    · exact Polynomial.Splits.of_natDegree_le_one h1
    · have h2 : ((minpoly ℚ x).map (algebraMap ℚ K)).natDegree = 2 := by omega
      have hroot : Polynomial.IsRoot ((minpoly ℚ x).map (algebraMap ℚ K)) x := by
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hq_ne : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        have : ((minpoly ℚ x).map (algebraMap ℚ K)).natDegree = 0 := by rw [hq]; simp
        omega
      have hq_deg : q.natDegree = 1 := by
        have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq_ne
        rw [← hq, Polynomial.natDegree_X_sub_C] at hmul
        omega
      rw [hq]
      exact (Polynomial.Splits.X_sub_C x).mul (Polynomial.Splits.of_natDegree_le_one (by omega))
  have : IsGalois ℚ K := {}
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  have hne : ∃ c : K ≃ₐ[ℚ] K, c ≠ (1 : K ≃ₐ[ℚ] K) := by
    by_contra h
    push Not at h
    have hsub : Subsingleton (K ≃ₐ[ℚ] K) := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    have hle : Fintype.card (K ≃ₐ[ℚ] K) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, hc, fun x ↦ ?_⟩
  have hsq : c ^ 2 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  have hmul : c * c = 1 := by simpa [sq] using hsq
  have hx := congrArg (fun f : K ≃ₐ[ℚ] K ↦ f x) hmul
  simpa using hx

private lemma point_map_involutive (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [Algebra ℚ K] [DecidableEq K]
    (c : K ≃ₐ[ℚ] K) (hc : ∀ x : K, c (c x) = x)
    (P : (E.baseChange K).Point) :
    Affine.Point.map (W' := E) c.toAlgHom (Affine.Point.map (W' := E) c.toAlgHom P) = P := by
  cases P with
  | zero => exact map_zero _
  | some h =>
    simp only [Affine.Point.map_some]
    congr 1
    · exact hc _
    · exact hc _

/-- Plus-eigenspace torsion: when `L(E, 1) ≠ 0`, every Galois-invariant point of
`E(K)` under a nontrivial involution of a quadratic field `K/ℚ` has finite order. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    ∀ (c : K ≃ₐ[ℚ] K), c ≠ AlgEquiv.refl →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
    ∀ P : (E.baseChange K).Point,
      Affine.Point.map (W' := E) c.toAlgHom P = P → IsOfFinAddOrder P

/-- Minus-eigenspace rank-one generation: under the Heegner hypothesis with
`ord_{s=1} L(E/K, s) = 1`, there is a non-torsion anti-invariant point `Q ∈ E(K)⁻`
such that every anti-invariant point of `E(K)` has a positive multiple in `ℤ • Q`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K] [Algebra ℚ K] [DecidableEq K],
    Module.finrank ℚ K = 2 → ¬ IsTotallyReal K →
    (∀ p : HeightOneSpectrum (𝓞 ℚ),
      ¬ ((E.baseChange (p.adicCompletion ℚ)).minimal (p.adicCompletionIntegers ℚ)).HasGoodReduction
        (p.adicCompletionIntegers ℚ) →
      ∃ I J : Ideal (𝓞 K), I.IsPrime ∧ J.IsPrime ∧ I ≠ J ∧
        I * J = Ideal.map (algebraMap (𝓞 ℚ) (𝓞 K)) p.asIdeal) →
    ∀ (c : K ≃ₐ[ℚ] K), c ≠ AlgEquiv.refl →
    ∀ U : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E.baseChange K) U →
      meromorphicOrderAt U 1 = 1 →
    ∃ Q : (E.baseChange K).Point,
      Affine.Point.map (W' := E) c.toAlgHom Q = -Q ∧ ¬ IsOfFinAddOrder Q ∧
      ∀ R : (E.baseChange K).Point,
        Affine.Point.map (W' := E) c.toAlgHom R = -R →
        ∃ (m : ℕ), 0 < m ∧ ∃ k : ℤ, m • R = k • Q

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1.H2 := by
  intro h1 h2 E hE K _ _ _ _ hdeg hnr hheeg L U hL hL0 hU hU1
  obtain ⟨c, hcne, hcinv⟩ := exists_quad_involution K hdeg
  obtain ⟨Q, hQanti, hQnt, hQgen⟩ := h2 E K hdeg hnr hheeg c hcne U hU hU1
  refine ⟨c, Q, hQanti, hQnt, fun T ↦ ?_⟩
  let f : (E.baseChange K).Point →+ (E.baseChange K).Point :=
    Affine.Point.map (W' := E) c.toAlgHom
  have hfinv : ∀ P, f (f P) = P := point_map_involutive E K c hcinv
  have hplus_fix : f (T + f T) = T + f T := by
    rw [map_add, hfinv, add_comm]
  have hminus_anti : f (T - f T) = -(T - f T) := by
    rw [map_sub, hfinv, neg_sub]
  have hplus_tor : IsOfFinAddOrder (T + f T) :=
    h1 E K hdeg hnr c hcne L hL hL0 (T + f T) hplus_fix
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hplus_tor
  obtain ⟨n, hn_pos, hn_zero⟩ := hplus_tor
  obtain ⟨m, hm_pos, k, hmk⟩ := hQgen (T - f T) hminus_anti
  refine ⟨n * m * 2, by positivity, (n : ℤ) * k, ?_⟩
  have h2T : (2 : ℕ) • T = (T + f T) + (T - f T) := by
    rw [two_nsmul]
    abel
  calc (n * m * 2) • T = (n * m) • ((2 : ℕ) • T) := by rw [mul_nsmul']
    _ = (n * m) • ((T + f T) + (T - f T)) := by rw [h2T]
    _ = (n * m) • (T + f T) + (n * m) • (T - f T) := by rw [nsmul_add]
    _ = m • (n • (T + f T)) + n • (m • (T - f T)) := by
          rw [mul_nsmul, mul_nsmul']
    _ = m • 0 + n • (k • Q) := by rw [hn_zero, hmk]
    _ = ((n : ℤ) * k) • Q := by
          rw [nsmul_zero, zero_add, ← natCast_zsmul (k • Q) n, ← mul_zsmul]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R2
