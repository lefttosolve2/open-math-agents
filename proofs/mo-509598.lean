import OMAStatements.S_mo_509598
import Mathlib

/-!
# Proof of mo-509598

Proves the Trotter-Kato product formula `(T (t/n) ∘ (T (t/n))*)^n → Ttilde t` strongly
for the symmetric form sum `Ẽ(f, g) = E(f, g) + E(g, f)` of a coercive closed bilinear
form `(E, F)` on a real separable Hilbert space `H`.
-/

namespace OMA.Proof_mo_509598

open OMA.S_mo_509598 Filter MeasureTheory
open scoped Topology RealInnerProductSpace

-- =============================================================================
-- Section 1: The Form Hilbert Space `FormVec`
-- =============================================================================

section FormSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private structure FormVec (F : Submodule ℝ H) (E : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hnonneg : ∀ f : F, 0 ≤ E f f) where
  val : F

namespace FormVec

variable {F : Submodule ℝ H} {E : F →ₗ[ℝ] F →ₗ[ℝ] ℝ} {hnonneg : ∀ f : F, 0 ≤ E f f}

private lemma val_inj {u v : FormVec F E hnonneg} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

private instance : Zero (FormVec F E hnonneg) := ⟨⟨0⟩⟩
private instance : Add (FormVec F E hnonneg) := ⟨fun u v => ⟨u.val + v.val⟩⟩
private instance : Neg (FormVec F E hnonneg) := ⟨fun u => ⟨-u.val⟩⟩
private instance : Sub (FormVec F E hnonneg) := ⟨fun u v => ⟨u.val - v.val⟩⟩

private instance : AddCommGroup (FormVec F E hnonneg) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc u v w := val_inj (add_assoc u.val v.val w.val)
  zero_add u := val_inj (zero_add u.val)
  add_zero u := val_inj (add_zero u.val)
  neg_add_cancel u := val_inj (neg_add_cancel u.val)
  add_comm u v := val_inj (add_comm u.val v.val)
  sub_eq_add_neg u v := val_inj (sub_eq_add_neg u.val v.val)

private instance : Module ℝ (FormVec F E hnonneg) where
  smul c u := ⟨c • u.val⟩
  one_smul u := val_inj (one_smul ℝ u.val)
  mul_smul a b u := val_inj (mul_smul a b u.val)
  smul_zero a := val_inj (smul_zero a)
  smul_add a u v := val_inj (smul_add a u.val v.val)
  add_smul a b u := val_inj (add_smul a b u.val)
  zero_smul u := val_inj (zero_smul ℝ u.val)

@[simp] private lemma val_zero : ((0 : FormVec F E hnonneg).val) = 0 := rfl
@[simp] private lemma val_add (u v : FormVec F E hnonneg) : (u + v).val = u.val + v.val := rfl
@[simp] private lemma val_sub (u v : FormVec F E hnonneg) : (u - v).val = u.val - v.val := rfl
@[simp] private lemma val_neg (u : FormVec F E hnonneg) : (-u).val = -u.val := rfl
@[simp] private lemma val_smul (c : ℝ) (u : FormVec F E hnonneg) : (c • u).val = c • u.val := rfl

private abbrev formCore (F : Submodule ℝ H) (E : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hnonneg : ∀ f : F, 0 ≤ E f f) :
    InnerProductSpace.Core ℝ (FormVec F E hnonneg) where
  inner u v := inner ℝ (u.val : H) (v.val : H) + (E u.val v.val + E v.val u.val)
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    rw [real_inner_comm]
    ring
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    have h1 : 0 ≤ inner ℝ (u.val : H) (u.val : H) := real_inner_self_nonneg
    have h2 : 0 ≤ E u.val u.val := hnonneg u.val
    linarith
  definite u hu := by
    have h1 : 0 ≤ inner ℝ (u.val : H) (u.val : H) := real_inner_self_nonneg
    have h2 : 0 ≤ E u.val u.val := hnonneg u.val
    have h0 : inner ℝ (u.val : H) (u.val : H) = 0 := by linarith
    have hv : (u.val : H) = 0 := inner_self_eq_zero.mp h0
    exact val_inj (Subtype.ext hv)
  add_left u v w := by
    simp only [val_add, Submodule.coe_add, inner_add_left, map_add, LinearMap.add_apply]
    ring
  smul_left u v c := by
    simp only [val_smul, Submodule.coe_smul, inner_smul_left, map_smul, LinearMap.smul_apply,
      smul_eq_mul, starRingEnd_apply, star_trivial]
    ring

private noncomputable instance : NormedAddCommGroup (FormVec F E hnonneg) :=
  (formCore F E hnonneg).toNormedAddCommGroup

private noncomputable instance : InnerProductSpace ℝ (FormVec F E hnonneg) :=
  InnerProductSpace.ofCore (formCore F E hnonneg).toCore

private lemma inner_eq (u v : FormVec F E hnonneg) :
    inner ℝ u v = inner ℝ (u.val : H) (v.val : H) + (E u.val v.val + E v.val u.val) := rfl

private lemma norm_sq_eq (u : FormVec F E hnonneg) :
    ‖u‖ ^ 2 = ‖(u.val : H)‖ ^ 2 + 2 * E u.val u.val := by
  have h1 : ‖u‖ ^ 2 = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
  rw [h1, inner_eq, real_inner_self_eq_norm_sq]
  ring

private lemma norm_H_le (u : FormVec F E hnonneg) : ‖(u.val : H)‖ ≤ ‖u‖ := by
  have hsq : ‖(u.val : H)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]
    linarith [hnonneg u.val]
  nlinarith [norm_nonneg (u.val : H), norm_nonneg u]

private lemma E_self_le (u : FormVec F E hnonneg) : E u.val u.val ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq]
  linarith [sq_nonneg ‖(u.val : H)‖, hnonneg u.val]

private lemma completeSpace_of_closed
    (hclosed : ∀ u : ℕ → F,
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
        ‖(u m : H) - (u n : H)‖ ^ 2 + E (u m - u n) (u m - u n) < ε) →
      ∃ u₀ : F, Tendsto
        (fun n : ℕ => ‖(u n : H) - (u₀ : H)‖ ^ 2 + E (u n - u₀) (u n - u₀))
        atTop (nhds 0)) :
    CompleteSpace (FormVec F E hnonneg) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      ‖((u m).val : H) - ((u n).val : H)‖ ^ 2 +
        E ((u m).val - (u n).val) ((u m).val - (u n).val) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hd : ‖u m - u n‖ < Real.sqrt ε := by
      simpa [dist_eq_norm] using hN m hm n hn
    have hsq : ‖u m - u n‖ ^ 2 < ε := by
      have := mul_self_lt_mul_self (norm_nonneg _) hd
      rwa [← sq, Real.mul_self_sqrt hε.le] at this
    rw [norm_sq_eq] at hsq
    simp only [val_sub, Submodule.coe_sub] at hsq
    linarith [hnonneg ((u m).val - (u n).val)]
  obtain ⟨u₀, hu₀⟩ := hclosed (fun n => (u n).val) hcauchy
  refine ⟨⟨u₀⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu₀ (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h1
  · have h2 : ‖u n - ⟨u₀⟩‖ ^ 2 < ε ^ 2 := by
      rw [norm_sq_eq]
      simp only [val_sub, Submodule.coe_sub]
      linarith [sq_nonneg ‖((u n).val : H) - (u₀ : H)‖]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (u n - ⟨u₀⟩)]
  · exact add_nonneg (sq_nonneg _) (hnonneg _)

private noncomputable def inclCLM : FormVec F E hnonneg →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => (u.val : H)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun u => by simpa using norm_H_le u)

private lemma abs_E_le {K : ℝ}
    (hsec : ∀ f g : F, E f g ≤ K * Real.sqrt (E f f) * Real.sqrt (E g g))
    (f g : F) : |E f g| ≤ K * Real.sqrt (E f f) * Real.sqrt (E g g) := by
  rw [abs_le]
  refine ⟨?_, hsec f g⟩
  have hneg := hsec (-f) g
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at hneg
  linarith

private noncomputable def bilinA {K : ℝ} (hK : 0 < K)
    (hsec : ∀ f g : F, E f g ≤ K * Real.sqrt (E f f) * Real.sqrt (E g g)) :
    FormVec F E hnonneg →L[ℝ] FormVec F E hnonneg →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => inner ℝ (u.val : H) (v.val : H) + E u.val v.val
          map_add' := fun v w => by
            simp only [val_add, Submodule.coe_add, inner_add_right, map_add]
            ring
          map_smul' := fun c v => by
            simp only [val_smul, Submodule.coe_smul, inner_smul_right, map_smul, smul_eq_mul,
              RingHom.id_apply]
            ring }
      map_add' := fun u w => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, val_add,
          Submodule.coe_add, inner_add_left, map_add]
        ring
      map_smul' := fun c u => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, val_smul,
          Submodule.coe_smul, inner_smul_left, map_smul, smul_eq_mul, starRingEnd_apply,
          star_trivial, RingHom.id_apply]
        ring }
    (1 + K)
    (fun u v => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have h1 : |inner ℝ (u.val : H) (v.val : H)| ≤ ‖(u.val : H)‖ * ‖(v.val : H)‖ :=
        abs_real_inner_le_norm _ _
      have h2 : |E u.val v.val| ≤ K * Real.sqrt (E u.val u.val) * Real.sqrt (E v.val v.val) :=
        abs_E_le hsec u.val v.val
      have hru : Real.sqrt (E u.val u.val) ≤ ‖u‖ :=
        (Real.sqrt_le_iff).mpr ⟨norm_nonneg u, E_self_le u⟩
      have hrv : Real.sqrt (E v.val v.val) ≤ ‖v‖ :=
        (Real.sqrt_le_iff).mpr ⟨norm_nonneg v, E_self_le v⟩
      have h1' : ‖(u.val : H)‖ * ‖(v.val : H)‖ ≤ ‖u‖ * ‖v‖ :=
        mul_le_mul (norm_H_le u) (norm_H_le v) (norm_nonneg _) (norm_nonneg _)
      have h2' : K * Real.sqrt (E u.val u.val) * Real.sqrt (E v.val v.val) ≤ K * ‖u‖ * ‖v‖ := by
        have hmul := mul_le_mul hru hrv (Real.sqrt_nonneg _) (norm_nonneg u)
        nlinarith
      calc |inner ℝ (u.val : H) (v.val : H) + E u.val v.val|
          ≤ |inner ℝ (u.val : H) (v.val : H)| + |E u.val v.val| := abs_add_le _ _
        _ ≤ ‖u‖ * ‖v‖ + K * ‖u‖ * ‖v‖ := by linarith
        _ = (1 + K) * ‖u‖ * ‖v‖ := by ring)

private lemma bilinA_coercive {K : ℝ} (hK : 0 < K)
    (hsec : ∀ f g : F, E f g ≤ K * Real.sqrt (E f f) * Real.sqrt (E g g)) :
    IsCoercive (bilinA (hnonneg := hnonneg) hK hsec) := by
  refine ⟨1 / 2, by norm_num, fun u => ?_⟩
  change (1 / 2 : ℝ) * ‖u‖ * ‖u‖ ≤ inner ℝ (u.val : H) (u.val : H) + E u.val u.val
  rw [mul_assoc, ← sq, norm_sq_eq, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖(u.val : H)‖]

private lemma bilinA_flip_coercive {K : ℝ} (hK : 0 < K)
    (hsec : ∀ f g : F, E f g ≤ K * Real.sqrt (E f f) * Real.sqrt (E g g)) :
    IsCoercive (bilinA (hnonneg := hnonneg) hK hsec).flip := by
  refine ⟨1 / 2, by norm_num, fun u => ?_⟩
  change (1 / 2 : ℝ) * ‖u‖ * ‖u‖ ≤ inner ℝ (u.val : H) (u.val : H) + E u.val u.val
  rw [mul_assoc, ← sq, norm_sq_eq, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖(u.val : H)‖]

end FormVec

end FormSpace

-- =============================================================================
-- Section 2: `C₀` Contraction Semigroups & Laplace-Transform Resolvent
-- =============================================================================

section Semigroups

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma semigroup_comm {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : (T s).comp (T t) = (T t).comp (T s) := by
  rw [← hT.2.1 s t hs ht, ← hT.2.1 t s ht hs, add_comm]

private lemma semigroup_norm_apply_le {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T)
    {t : ℝ} (ht : 0 ≤ t) (x : H) : ‖T t x‖ ≤ ‖x‖ := by
  calc ‖T t x‖ ≤ ‖T t‖ * ‖x‖ := (T t).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hT.2.2.1 t ht) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

private lemma semigroup_continuousOn {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T)
    (x : H) : ContinuousOn (fun t : ℝ => T t x) (Set.Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hT.2.2.2 x) ε hε
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  rw [Real.dist_eq] at hst
  rw [dist_eq_norm]
  rcases le_total t s with hts | hst_le
  · have hd : s - t ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hts
    have hdist : dist (s - t) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hd]
      linarith [abs_lt.mp hst]
    have hcomp : T s x = T t (T (s - t) x) := by
      have h := congr_arg (fun f : H →L[ℝ] H => f x) (hT.2.1 t (s - t) ht hd)
      rwa [add_sub_cancel] at h
    rw [hcomp, ← map_sub]
    calc ‖T t (T (s - t) x - x)‖ ≤ ‖T (s - t) x - x‖ := semigroup_norm_apply_le hT ht _
      _ < ε := by simpa [dist_eq_norm] using hclose hd hdist
  · have hd : t - s ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hst_le
    have hdist : dist (t - s) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hd]
      linarith [abs_lt.mp hst]
    have hcomp : T t x = T s (T (t - s) x) := by
      have h := congr_arg (fun f : H →L[ℝ] H => f x) (hT.2.1 s (t - s) hs hd)
      rwa [add_sub_cancel] at h
    rw [hcomp, ← map_sub]
    calc ‖T s (x - T (t - s) x)‖ ≤ ‖x - T (t - s) x‖ := semigroup_norm_apply_le hT hs _
      _ = ‖T (t - s) x - x‖ := norm_sub_rev _ _
      _ < ε := by simpa [dist_eq_norm] using hclose hd hdist

private lemma semigroup_hasDerivWithinAt {T : ℝ → H →L[ℝ] H}
    (hT : IsC0ContractionSemigroup T) {x y : H}
    (hd0 : HasDerivWithinAt (fun t : ℝ => T t x) y (Set.Ici 0) 0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => T s x) (T t y) (Set.Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hd0_slope := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp hd0) (ε / 2) (by positivity)
  obtain ⟨δ₁, hδ₁, hclose₁⟩ := hd0_slope
  have hcont_y := Metric.tendsto_nhdsWithin_nhds.mp
    (semigroup_continuousOn hT y t ht) (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hclose₂⟩ := hcont_y
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hst => ?_⟩
  rcases hs with ⟨hs0, hsne⟩
  rw [Set.mem_singleton_iff] at hsne
  rw [slope_def_module]
  rcases lt_or_gt_of_ne hsne with hlt | hgt
  · have hdiff : 0 < t - s := sub_pos.mpr hlt
    have hcomp : T t x = T s (T (t - s) x) := by
      have h := congr_arg (fun f : H →L[ℝ] H => f x) (hT.2.1 s (t - s) hs0 hdiff.le)
      rwa [add_sub_cancel] at h
    have hslope_eq : (s - t)⁻¹ • (T s x - T t x) = T s ((t - s)⁻¹ • (T (t - s) x - x)) := by
      rw [hcomp, ← map_sub, ← map_smul]
      congr 1
      have : s - t = -(t - s) := by ring
      rw [this, inv_neg, neg_smul, ← smul_neg, neg_sub]
    rw [hslope_eq, dist_eq_norm]
    have htri : ‖T s ((t - s)⁻¹ • (T (t - s) x - x)) - T t y‖ ≤
        ‖T s ((t - s)⁻¹ • (T (t - s) x - x) - y)‖ + ‖T s y - T t y‖ := by
      have : T s ((t - s)⁻¹ • (T (t - s) x - x)) - T t y =
          T s ((t - s)⁻¹ • (T (t - s) x - x) - y) + (T s y - T t y) := by
        rw [map_sub]; abel
      rw [this]
      exact norm_add_le _ _
    have hterm1 : ‖T s ((t - s)⁻¹ • (T (t - s) x - x) - y)‖ < ε / 2 := by
      calc ‖T s ((t - s)⁻¹ • (T (t - s) x - x) - y)‖
          ≤ ‖(t - s)⁻¹ • (T (t - s) x - x) - y‖ := semigroup_norm_apply_le hT hs0 _
        _ < ε / 2 := by
          have hm : t - s ∈ Set.Ici (0 : ℝ) \ {0} := ⟨hdiff.le, ne_of_gt hdiff⟩
          have hd : dist (t - s) 0 < δ₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hdiff]
            have : |s - t| < min δ₁ δ₂ := by simpa [Real.dist_eq] using hst
            have : t - s = |s - t| := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
            linarith [min_le_left δ₁ δ₂]
          have hc := hclose₁ hm hd
          simpa [slope_def_module, hT.1, dist_eq_norm] using hc
    have hterm2 : ‖T s y - T t y‖ < ε / 2 := by
      have hd : dist s t < δ₂ := lt_of_lt_of_le hst (min_le_right _ _)
      simpa [dist_eq_norm] using hclose₂ hs0 hd
    linarith
  · have hdiff : 0 < s - t := sub_pos.mpr hgt
    have hcomp : T s x = T t (T (s - t) x) := by
      have h := congr_arg (fun f : H →L[ℝ] H => f x) (hT.2.1 t (s - t) ht hdiff.le)
      rwa [add_sub_cancel] at h
    have hslope_eq : (s - t)⁻¹ • (T s x - T t x) = T t ((s - t)⁻¹ • (T (s - t) x - x)) := by
      rw [hcomp, ← map_sub, ← map_smul]
    rw [hslope_eq, dist_eq_norm, ← map_sub]
    calc ‖T t ((s - t)⁻¹ • (T (s - t) x - x) - y)‖
        ≤ ‖(s - t)⁻¹ • (T (s - t) x - x) - y‖ := semigroup_norm_apply_le hT ht _
      _ < ε / 2 := by
        have hm : s - t ∈ Set.Ici (0 : ℝ) \ {0} := ⟨hdiff.le, ne_of_gt hdiff⟩
        have hd : dist (s - t) 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hdiff]
          have : |s - t| < min δ₁ δ₂ := by simpa [Real.dist_eq] using hst
          rw [abs_of_pos hdiff] at this
          exact lt_of_lt_of_le this (min_le_left _ _)
        have hc := hclose₁ hm hd
        simpa [slope_def_module, hT.1, dist_eq_norm] using hc
      _ < ε := half_lt_self hε

variable [CompleteSpace H]

private lemma semigroup_adjoint {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T) :
    IsC0ContractionSemigroup (fun t => (T t).adjoint) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hT.1, ContinuousLinearMap.adjoint_id]
  · intro s t hs ht
    dsimp only
    rw [add_comm s t, hT.2.1 t s ht hs, ContinuousLinearMap.adjoint_comp]
  · intro t ht
    dsimp only
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hT.2.2.1 t ht
  · intro x
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    by_cases hx : x = 0
    · refine ⟨1, zero_lt_one, fun t _ _ => ?_⟩
      simp [hx, hε]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨δ, hδ, hclose⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp (hT.2.2.2 x) (ε ^ 2 / (2 * ‖x‖)) (by positivity)
      refine ⟨δ, hδ, fun t ht htd => ?_⟩
      have hnt : ‖(T t).adjoint x‖ ≤ ‖x‖ := by
        calc ‖(T t).adjoint x‖ ≤ ‖(T t).adjoint‖ * ‖x‖ := (T t).adjoint.le_opNorm x
          _ = ‖T t‖ * ‖x‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hT.2.2.1 t ht) (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      have hsq : ‖(T t).adjoint x - x‖ ^ 2 ≤ 2 * ‖x‖ * ‖T t x - x‖ := by
        have h1 : ‖(T t).adjoint x - x‖ ^ 2 =
            ‖(T t).adjoint x‖ ^ 2 - 2 * inner ℝ ((T t).adjoint x) x + ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real]
        have h2 : inner ℝ ((T t).adjoint x) x = inner ℝ x (T t x) :=
          ContinuousLinearMap.adjoint_inner_left (T t) x x
        have h3 : ‖x‖ ^ 2 - inner ℝ x (T t x) = inner ℝ x (x - T t x) := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq]
        have h4 : inner ℝ x (x - T t x) ≤ ‖x‖ * ‖T t x - x‖ := by
          rw [norm_sub_rev (T t x) x]
          exact real_inner_le_norm x (x - T t x)
        have h5 : ‖(T t).adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnt 2
        linarith
      have hlt : ‖T t x - x‖ < ε ^ 2 / (2 * ‖x‖) := by
        simpa [dist_eq_norm] using hclose ht htd
      have hsq_lt : ‖(T t).adjoint x - x‖ ^ 2 < ε ^ 2 := by
        calc ‖(T t).adjoint x - x‖ ^ 2 ≤ 2 * ‖x‖ * ‖T t x - x‖ := hsq
          _ < 2 * ‖x‖ * (ε ^ 2 / (2 * ‖x‖)) := by
            exact mul_lt_mul_of_pos_left hlt (by positivity)
          _ = ε ^ 2 := by field_simp
      rw [dist_eq_norm]
      nlinarith [norm_nonneg ((T t).adjoint x - x)]

omit [CompleteSpace H] in
private lemma semigroup_integrableOn_exp {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T)
    (x : H) : IntegrableOn (fun t : ℝ => Real.exp (-t) • T t x) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (-t) • T t x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) • T t x) (Set.Ioi 0) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn.smul
        ((semigroup_continuousOn hT x).mono Set.Ioi_subset_Ici_self)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖x‖) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-1 * t)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have h2 : (fun t : ℝ => Real.exp (-t) * ‖x‖) = (fun t : ℝ => Real.exp (-1 * t) * ‖x‖) := by
      ext t; ring_nf
    rw [h2]
    exact h1.mul_const ‖x‖
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (semigroup_norm_apply_le hT (le_of_lt ht) x) (Real.exp_pos _).le

private lemma integral_exp_neg_Ioi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) = 1 := by
  have h1 := integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-1 * t ^ (1 : ℝ)) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Real.rpow_one, neg_one_mul]
  rw [hcongr] at h1
  simpa [Real.Gamma_add_one, Real.Gamma_one] using h1

private noncomputable def resolventOp (T : ℝ → H →L[ℝ] H) (hT : IsC0ContractionSemigroup T) :
    H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • T t x
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (semigroup_integrableOn_exp hT x) (semigroup_integrableOn_exp hT y)
      map_smul' := fun c x => by
        simp only [map_smul, smul_comm (Real.exp _) c, RingHom.id_apply]
        exact integral_smul c _ }
    1
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • T t x‖
          ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Real.exp (-t) • T t x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * ‖x‖ := by
          refine setIntegral_mono_on (semigroup_integrableOn_exp hT x).norm ?_
            measurableSet_Ioi fun t ht => ?_
          · have h1 : IntegrableOn (fun t : ℝ => Real.exp (-1 * t)) (Set.Ioi 0) volume :=
              integrableOn_exp_mul_Ioi (by norm_num) 0
            have h2 : (fun t : ℝ => Real.exp (-t) * ‖x‖) =
                (fun t : ℝ => Real.exp (-1 * t) * ‖x‖) := by ext t; ring_nf
            rw [h2]
            exact h1.mul_const ‖x‖
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (semigroup_norm_apply_le hT (le_of_lt ht) x)
              (Real.exp_pos _).le
        _ = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t)) * ‖x‖ := integral_mul_const _ _
        _ = ‖x‖ := by rw [integral_exp_neg_Ioi, one_mul])

omit [CompleteSpace H] in
private lemma resolventOp_apply {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T) (x : H) :
    resolventOp T hT x = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • T t x := rfl

omit [CompleteSpace H] in
private lemma resolventOp_norm_le {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T) :
    ‖resolventOp T hT‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma resolventOp_comm {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T)
    {s : ℝ} (hs : 0 ≤ s) (x : H) :
    T s (resolventOp T hT x) = resolventOp T hT (T s x) := by
  rw [resolventOp_apply, resolventOp_apply,
    ← ContinuousLinearMap.integral_comp_comm (T s) (semigroup_integrableOn_exp hT x)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [map_smul]
  congr 1
  have h1 := congr_arg (fun f : H →L[ℝ] H => f x) (semigroup_comm hT hs (le_of_lt ht))
  exact h1

private lemma resolventOp_adjoint {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T) :
    (resolventOp T hT).adjoint = resolventOp (fun t => (T t).adjoint) (semigroup_adjoint hT) := by
  ext x
  refine ext_inner_left ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, resolventOp_apply, resolventOp_apply]
  have hL : inner ℝ (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • T t y) x =
      ∫ t in Set.Ioi (0 : ℝ), inner ℝ (Real.exp (-t) • T t y) x :=
    (ContinuousLinearMap.integral_comp_comm
      ((innerSL ℝ).flip x) (semigroup_integrableOn_exp hT y)).symm
  have hR : inner ℝ y (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • (T t).adjoint x) =
      ∫ t in Set.Ioi (0 : ℝ), inner ℝ y (Real.exp (-t) • (T t).adjoint x) :=
    (ContinuousLinearMap.integral_comp_comm
      (innerSL ℝ y) (semigroup_integrableOn_exp (semigroup_adjoint hT) x)).symm
  rw [hL, hR]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [inner_smul_left, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  simp

private lemma resolventOp_hasDerivWithinAt {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T)
    (x : H) :
    HasDerivWithinAt (fun t : ℝ => T t (resolventOp T hT x)) (resolventOp T hT x - x)
      (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ s : ℝ, 0 < s →
      slope (fun t : ℝ => T t (resolventOp T hT x)) 0 s =
        ((Real.exp s - 1) / s) • (∫ u in Set.Ioi s, Real.exp (-u) • T u x) -
        s⁻¹ • (∫ u in Set.Ioc 0 s, Real.exp (-u) • T u x) := by
    intro s hs
    rw [slope_def_module, sub_zero, hT.1, ContinuousLinearMap.id_apply]
    have hTs : T s (resolventOp T hT x) =
        Real.exp s • ∫ u in Set.Ioi s, Real.exp (-u) • T u x := by
      rw [resolventOp_apply,
        ← ContinuousLinearMap.integral_comp_comm (T s) (semigroup_integrableOn_exp hT x)]
      have hEq : ∫ t in Set.Ioi (0 : ℝ), T s (Real.exp (-t) • T t x) =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp s • (Real.exp (-(t + s)) • T (t + s) x) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [map_smul, smul_smul, ← Real.exp_add]
        have : s + -(t + s) = -t := by ring
        rw [this, add_comm t s, hT.2.1 s t hs.le (le_of_lt ht)]
        rfl
      rw [hEq, integral_smul]
      congr 1
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have hind :
          (fun t : ℝ => (Set.Ioi (0 : ℝ)).indicator
            (fun r => Real.exp (-(r + s)) • T (r + s) x) t) =
          (fun t : ℝ => (Set.Ioi s).indicator (fun u => Real.exp (-u) • T u x) (t + s)) := by
        ext t
        by_cases ht : 0 < t
        · have hts : s < t + s := by linarith
          simp [Set.indicator_of_mem, ht, hts]
        · have hts : ¬ s < t + s := by linarith
          simp [Set.indicator_of_notMem, ht, hts]
      rw [hind]
      exact MeasureTheory.integral_add_right_eq_self _ s
    have hsplit : resolventOp T hT x =
        (∫ u in Set.Ioc 0 s, Real.exp (-u) • T u x) +
        (∫ u in Set.Ioi s, Real.exp (-u) • T u x) := by
      rw [resolventOp_apply]
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 s ∪ Set.Ioi s :=
        (Set.Ioc_union_Ioi_eq_Ioi hs.le).symm
      rw [hunion]
      exact setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        ((semigroup_integrableOn_exp hT x).mono_set Set.Ioc_subset_Ioi_self)
        ((semigroup_integrableOn_exp hT x).mono_set (Set.Ioi_subset_Ioi hs.le))
    rw [hTs, hsplit]
    have hsub : Real.exp s • (∫ u in Set.Ioi s, Real.exp (-u) • T u x) -
        ((∫ u in Set.Ioc 0 s, Real.exp (-u) • T u x) +
         (∫ u in Set.Ioi s, Real.exp (-u) • T u x)) =
        (Real.exp s - 1) • (∫ u in Set.Ioi s, Real.exp (-u) • T u x) -
        (∫ u in Set.Ioc 0 s, Real.exp (-u) • T u x) := by
      rw [sub_smul, one_smul]; abel
    rw [hsub, smul_sub, smul_smul, div_eq_inv_mul]
  -- Now prove the limit as s → 0⁺
  have h1 : Tendsto (fun s : ℝ => (Real.exp s - 1) / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun y hy => ne_of_gt hy
    refine Tendsto.congr' ?_ (by
      have := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 hsub)
      simpa [div_eq_inv_mul] using this)
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [div_eq_inv_mul]
  have h2 : Tendsto (fun s : ℝ => ∫ u in Set.Ioi s, Real.exp (-u) • T u x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (resolventOp T hT x)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε / (‖x‖ + 1), by positivity, fun s hs hsd => ?_⟩
    have hsplit : resolventOp T hT x - (∫ u in Set.Ioi s, Real.exp (-u) • T u x) =
        ∫ u in Set.Ioc 0 s, Real.exp (-u) • T u x := by
      rw [resolventOp_apply]
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 s ∪ Set.Ioi s :=
        (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hs)).symm
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((semigroup_integrableOn_exp hT x).mono_set Set.Ioc_subset_Ioi_self)
        ((semigroup_integrableOn_exp hT x).mono_set (Set.Ioi_subset_Ioi (le_of_lt hs)))]
      abel
    rw [dist_eq_norm, norm_sub_rev, hsplit]
    have hbound : ‖∫ u in Set.Ioc 0 s, Real.exp (-u) • T u x‖ ≤ s * ‖x‖ := by
      calc ‖∫ u in Set.Ioc 0 s, Real.exp (-u) • T u x‖
          ≤ ∫ u in Set.Ioc 0 s, ‖Real.exp (-u) • T u x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Ioc 0 s, ‖x‖ := by
          refine setIntegral_mono_on
            ((semigroup_integrableOn_exp hT x).mono_set Set.Ioc_subset_Ioi_self).norm
            (integrableOn_const (by simp)) measurableSet_Ioc fun u hu => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
          calc Real.exp (-u) * ‖T u x‖ ≤ 1 * ‖x‖ :=
              mul_le_mul hexp (semigroup_norm_apply_le hT (le_of_lt hu.1) x)
                (norm_nonneg _) zero_le_one
            _ = ‖x‖ := one_mul _
        _ = s * ‖x‖ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (le_of_lt hs), sub_zero]
    have hs_lt : s < ε / (‖x‖ + 1) := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hsd
      exact hsd
    have hmul : s * ‖x‖ < (ε / (‖x‖ + 1)) * (‖x‖ + 1) := by
      have hs0 : 0 < s := hs
      calc s * ‖x‖ ≤ s * (‖x‖ + 1) := by nlinarith [hs0]
        _ < (ε / (‖x‖ + 1)) * (‖x‖ + 1) := mul_lt_mul_of_pos_right hs_lt (by positivity)
    have hcancel : (ε / (‖x‖ + 1)) * (‖x‖ + 1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  have h3 : Tendsto (fun s : ℝ => s⁻¹ • ∫ u in Set.Ioc 0 s, Real.exp (-u) • T u x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont : ContinuousWithinAt (fun u : ℝ => Real.exp (-u) • T u x) (Set.Ici 0) 0 :=
      (Real.continuous_exp.comp continuous_neg).continuousWithinAt.smul
        (semigroup_continuousOn hT x 0 (le_refl (0 : ℝ)))
    have h0 : Real.exp (-(0 : ℝ)) • T 0 x = x := by simp [hT.1]
    rw [ContinuousWithinAt, h0] at hcont
    obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun s hs hsd => ?_⟩
    have hs_lt : s < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hsd
      exact hsd
    have hx_eq : x = s⁻¹ • ∫ _ in Set.Ioc 0 s, x := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (le_of_lt hs), sub_zero, smul_smul,
        inv_mul_cancel₀ (ne_of_gt hs), one_smul]
    have hsub : (s⁻¹ • ∫ u in Set.Ioc 0 s, Real.exp (-u) • T u x) - x =
        s⁻¹ • ∫ u in Set.Ioc 0 s, (Real.exp (-u) • T u x - x) := by
      rw [integral_sub ((semigroup_integrableOn_exp hT x).mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_const (by simp)), smul_sub, ← hx_eq]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have hint : ‖∫ u in Set.Ioc 0 s, (Real.exp (-u) • T u x - x)‖ ≤ s * (ε / 2) := by
      calc ‖∫ u in Set.Ioc 0 s, (Real.exp (-u) • T u x - x)‖
          ≤ ∫ u in Set.Ioc 0 s, ‖Real.exp (-u) • T u x - x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Ioc 0 s, ε / 2 := by
          refine setIntegral_mono_on
            (((semigroup_integrableOn_exp hT x).mono_set Set.Ioc_subset_Ioi_self).sub
              (integrableOn_const (by simp))).norm
            (integrableOn_const (by simp)) measurableSet_Ioc fun u hu => ?_
          have hu_dist : dist u 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
            exact lt_of_le_of_lt hu.2 hs_lt
          exact le_of_lt (by simpa [dist_eq_norm] using hclose (le_of_lt hu.1) hu_dist)
        _ = s * (ε / 2) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (le_of_lt hs), sub_zero]
    calc s⁻¹ * ‖∫ u in Set.Ioc 0 s, (Real.exp (-u) • T u x - x)‖
        ≤ s⁻¹ * (s * (ε / 2)) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hs.le)
      _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
      _ < ε := half_lt_self hε
  have hcomb : Tendsto (fun s : ℝ =>
      ((Real.exp s - 1) / s) • (∫ u in Set.Ioi s, Real.exp (-u) • T u x) -
      s⁻¹ • (∫ u in Set.Ioc 0 s, Real.exp (-u) • T u x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : ℝ) • resolventOp T hT x - x)) :=
    (h1.smul h2).sub h3
  rw [one_smul] at hcomb
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext s; simp [lt_iff_le_and_ne, ne_comm]
  rw [hset]
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (hslope_eq s hs).symm

private lemma avg_tendsto {T : ℝ → H →L[ℝ] H} (hT : IsC0ContractionSemigroup T) (x : H) :
    Tendsto (fun s : ℝ => s⁻¹ • ∫ τ in (0 : ℝ)..s, T τ x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hT.2.2.2 x) (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun s hs hsd => ?_⟩
  have hs_lt : s < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hsd
    exact hsd
  have hcont : ContinuousOn (fun τ : ℝ => T τ x) (Set.uIcc 0 s) := by
    rw [Set.uIcc_of_le hs.le]
    exact (semigroup_continuousOn hT x).mono (fun τ hτ => hτ.1)
  have hx_eq : x = s⁻¹ • ∫ _ in (0 : ℝ)..s, x := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ (ne_of_gt hs),
      one_smul]
  have hsub : (s⁻¹ • ∫ τ in (0 : ℝ)..s, T τ x) - x = s⁻¹ • ∫ τ in (0 : ℝ)..s, (T τ x - x) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable) intervalIntegrable_const,
      smul_sub, ← hx_eq]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  have hint : ‖∫ τ in (0 : ℝ)..s, (T τ x - x)‖ ≤ s * (ε / 2) := by
    calc ‖∫ τ in (0 : ℝ)..s, (T τ x - x)‖
        ≤ ∫ τ in (0 : ℝ)..s, ‖T τ x - x‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.le
      _ ≤ ∫ _ in (0 : ℝ)..s, (ε / 2) := by
        refine intervalIntegral.integral_mono_on hs.le
          ((hcont.sub continuousOn_const).norm.intervalIntegrable)
          intervalIntegrable_const fun τ hτ => ?_
        have hτ_dist : dist τ 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
          exact lt_of_le_of_lt hτ.2 hs_lt
        exact le_of_lt (by simpa [dist_eq_norm] using hclose hτ.1 hτ_dist)
      _ = s * (ε / 2) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  calc s⁻¹ * ‖∫ τ in (0 : ℝ)..s, (T τ x - x)‖
      ≤ s⁻¹ * (s * (ε / 2)) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hs.le)
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
    _ < ε := half_lt_self hε

end Semigroups

-- =============================================================================
-- Section 3: Chernoff's `√n` Lemma & Bounded Exponential Contraction
-- =============================================================================

section Chernoff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma contraction_pow_apply_le {C : H →L[ℝ] H} (hC : ‖C‖ ≤ 1) (v : H) :
    ∀ m : ℕ, ‖(C ^ m) v‖ ≤ ‖v‖
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ']
    change ‖C ((C ^ m) v)‖ ≤ ‖v‖
    calc ‖C ((C ^ m) v)‖ ≤ ‖C‖ * ‖(C ^ m) v‖ := C.le_opNorm _
      _ ≤ 1 * ‖(C ^ m) v‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)
      _ = ‖(C ^ m) v‖ := one_mul _
      _ ≤ ‖v‖ := contraction_pow_apply_le hC v m

private lemma contraction_pow_sub_le {C : H →L[ℝ] H} (hC : ‖C‖ ≤ 1) (u : H) :
    ∀ m : ℕ, ‖(C ^ m) u - u‖ ≤ (m : ℝ) * ‖C u - u‖ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : (C ^ (m + 1)) u - u = C ((C ^ m) u - u) + (C u - u) := by
      rw [pow_succ', map_sub]
      change C ((C ^ m) u) - u = C ((C ^ m) u) - C u + (C u - u)
      abel
    rw [hpow, Nat.cast_succ, add_mul, one_mul]
    have h1 : ‖C ((C ^ m) u - u)‖ ≤ ‖(C ^ m) u - u‖ := by
      calc ‖C ((C ^ m) u - u)‖ ≤ ‖C‖ * ‖(C ^ m) u - u‖ := C.le_opNorm _
        _ ≤ 1 * ‖(C ^ m) u - u‖ := mul_le_mul_of_nonneg_right hC (norm_nonneg _)
        _ = ‖(C ^ m) u - u‖ := one_mul _
    linarith [norm_add_le (C ((C ^ m) u - u)) (C u - u)]

private lemma contraction_pow_diff_le {C : H →L[ℝ] H} (hC : ‖C‖ ≤ 1) (u : H) (n k : ℕ) :
    ‖(C ^ n) u - (C ^ k) u‖ ≤ |(n : ℝ) - (k : ℝ)| * ‖C u - u‖ := by
  rcases le_total k n with hkn | hnk
  · have h1 : (C ^ n) u - (C ^ k) u = (C ^ k) ((C ^ (n - k)) u - u) := by
      rw [map_sub]
      change (C ^ n) u - (C ^ k) u = (C ^ k * C ^ (n - k)) u - (C ^ k) u
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [h1]
    have h2 : ‖(C ^ k) ((C ^ (n - k)) u - u)‖ ≤ ‖(C ^ (n - k)) u - u‖ :=
      contraction_pow_apply_le hC _ k
    have habs : ((n - k : ℕ) : ℝ) = |(n : ℝ) - (k : ℝ)| := by
      rw [Nat.cast_sub hkn, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkn))]
    have hsub := contraction_pow_sub_le hC u (n - k)
    rw [habs] at hsub
    linarith
  · rw [norm_sub_rev]
    have h1 : (C ^ k) u - (C ^ n) u = (C ^ n) ((C ^ (k - n)) u - u) := by
      rw [map_sub]
      change (C ^ k) u - (C ^ n) u = (C ^ n * C ^ (k - n)) u - (C ^ n) u
      rw [← pow_add, Nat.add_sub_of_le hnk]
    rw [h1]
    have h2 : ‖(C ^ n) ((C ^ (k - n)) u - u)‖ ≤ ‖(C ^ (k - n)) u - u‖ :=
      contraction_pow_apply_le hC _ n
    have habs : ((k - n : ℕ) : ℝ) = |(n : ℝ) - (k : ℝ)| := by
      rw [Nat.cast_sub hnk, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnk))]
    have hsub := contraction_pow_sub_le hC u (k - n)
    rw [habs] at hsub
    linarith

private lemma real_hasSum_exp (x : ℝ) :
    HasSum (fun k : ℕ => x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  have h1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • x ^ k) (NormedSpace.exp x) := by
    have hexp : NormedSpace.exp x = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • x ^ k :=
      congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) x
    rw [hexp]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) x).hasSum
  rw [← Real.exp_eq_exp_ℝ] at h1
  refine h1.congr_fun fun k => ?_
  rw [smul_eq_mul, div_eq_inv_mul]

private lemma hasSum_norm_le {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} {g : ℕ → ℝ} {a : E} {b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hle : ∀ k, ‖f k‖ ≤ g k) : ‖a‖ ≤ b := by
  have h1 : Tendsto (fun n : ℕ => ‖∑ k ∈ Finset.range n, f k‖) atTop (nhds ‖a‖) :=
    hf.tendsto_sum_nat.norm
  have h2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, g k) atTop (nhds b) :=
    hg.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hle k))

private lemma hasSum_poisson_prob (x : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-x) * (x ^ k / (k.factorial : ℝ))) 1 := by
  have h := (real_hasSum_exp x).mul_left (Real.exp (-x))
  have h1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simpa [h1] using h

private lemma hasSum_poisson_mean (x : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * (Real.exp (-x) * (x ^ k / (k.factorial : ℝ)))) x := by
  have h0 := (hasSum_poisson_prob x).mul_left x
  rw [mul_one] at h0
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine h0.congr_fun fun k => ?_
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma hasSum_poisson_second_moment (x : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * (Real.exp (-x) * (x ^ k / (k.factorial : ℝ))))
      (x ^ 2 + x) := by
  have hfall : HasSum (fun k : ℕ =>
      (k : ℝ) * ((k : ℝ) - 1) * (Real.exp (-x) * (x ^ k / (k.factorial : ℝ)))) (x ^ 2) := by
    have h0 := (hasSum_poisson_prob x).mul_left (x ^ 2)
    rw [mul_one] at h0
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_mul, sub_self, mul_zero, add_zero, sub_zero]
    refine h0.congr_fun fun k => ?_
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ', pow_succ']
    have h1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hsum := hfall.add (hasSum_poisson_mean x)
  refine hsum.congr_fun fun k => ?_
  ring

variable [CompleteSpace H]

omit [CompleteSpace H] in
private lemma op_norm_pow_le (X : H →L[ℝ] H) : ∀ m : ℕ, ‖X ^ m‖ ≤ ‖X‖ ^ m
  | 0 => by
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound (1 : H →L[ℝ] H) zero_le_one (fun x => by simp)
  | m + 1 => norm_pow_le' X (Nat.succ_pos m)

private lemma op_norm_exp_le (A : H →L[ℝ] H) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have h1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) (NormedSpace.exp A) := by
    rw [congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) A]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).hasSum
  refine hasSum_norm_le h1 (real_hasSum_exp ‖A‖) fun k => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (op_norm_pow_le A k) (by positivity)

private lemma op_exp_smul_one (a : ℝ) :
    NormedSpace.exp (a • (1 : H →L[ℝ] H)) = Real.exp a • (1 : H →L[ℝ] H) := by
  have h1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (a • (1 : H →L[ℝ] H)) ^ k)
      (NormedSpace.exp (a • (1 : H →L[ℝ] H))) := by
    rw [congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) _]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) _).hasSum
  have h2 : HasSum (fun k : ℕ => (a ^ k / (k.factorial : ℝ)) • (1 : H →L[ℝ] H))
      (Real.exp a • (1 : H →L[ℝ] H)) :=
    (real_hasSum_exp a).smul_const (1 : H →L[ℝ] H)
  refine h1.unique (h2.congr_fun fun k => ?_)
  rw [smul_pow, one_pow, smul_smul, div_eq_inv_mul]

omit [CompleteSpace H] in
private lemma sum_range_triangle {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M) :
    ∀ N : ℕ, ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (k + 1), g m (k - m) =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => p.1 + p.2 < N),
        g p.1 p.2
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_range_triangle g N]
    let S := (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => p.1 + p.2 < N)
    let D := (Finset.range (N + 1)).image (fun m : ℕ => (m, N - m))
    have hunion :
        (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p : ℕ × ℕ => p.1 + p.2 < N + 1) = S ∪ D := by
      ext ⟨i, j⟩
      simp only [S, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hij⟩
        by_cases hlt : i + j < N
        · exact Or.inl ⟨⟨by omega, by omega⟩, hlt⟩
        · exact Or.inr ⟨i, by omega, rfl, by omega⟩
      · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨m, hm, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hdisj : Disjoint S D := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ hS hD
      simp only [S, D, Finset.mem_filter, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq] at hS hD
      rcases hD with ⟨m, hm, rfl, rfl⟩
      omega
    have hD : ∑ p ∈ D, g p.1 p.2 = ∑ m ∈ Finset.range (N + 1), g m (N - m) := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact (Prod.mk.inj hab).1
    rw [hunion, Finset.sum_union hdisj, hD]

private lemma op_exp_add_of_commute {X Y : H →L[ℝ] H} (hXY : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := by
  let f : (H →L[ℝ] H) → ℕ → H →L[ℝ] H := fun A k => (k.factorial : ℝ)⁻¹ • A ^ k
  have hf_sum : ∀ A : H →L[ℝ] H, HasSum (f A) (NormedSpace.exp A) := fun A => by
    rw [congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) A]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).hasSum
  have hterm : ∀ k : ℕ, f (X + Y) k = ∑ m ∈ Finset.range (k + 1), f X m * f Y (k - m) := by
    intro k
    dsimp only [f]
    rw [hXY.add_pow k, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hch : (k.choose m : ℝ) * (k.factorial : ℝ)⁻¹ =
        (m.factorial : ℝ)⁻¹ * ((k - m).factorial : ℝ)⁻¹ := by
      have hnat : (k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) =
          (k.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
      have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
      have h2 : ((k - m).factorial : ℝ) ≠ 0 := by positivity
      have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      linarith
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm, hch, ← smul_smul,
      ← mul_smul_comm, ← smul_mul_assoc]
  have hterm_R : ∀ (a b : ℝ) (k : ℕ),
      (a + b) ^ k / (k.factorial : ℝ) =
        ∑ m ∈ Finset.range (k + 1),
          (a ^ m / (m.factorial : ℝ)) * (b ^ (k - m) / ((k - m).factorial : ℝ)) := by
    intro a b k
    rw [add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hnat : (k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((k - m).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    rw [← hnat]
    ring
  have hdiff_eq : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, f X i) * (∑ j ∈ Finset.range N, f Y j) -
        (∑ k ∈ Finset.range N, f (X + Y) k) =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => ¬ p.1 + p.2 < N),
        f X p.1 * f Y p.2 := by
    intro N
    have hL : (∑ i ∈ Finset.range N, f X i) * (∑ j ∈ Finset.range N, f Y j) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, f X p.1 * f Y p.2 :=
      (Finset.sum_mul_sum _ _ _ _).trans
        (Finset.sum_product (Finset.range N) (Finset.range N)
          (fun p : ℕ × ℕ => f X p.1 * f Y p.2)).symm
    have hR : ∑ k ∈ Finset.range N, f (X + Y) k =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => p.1 + p.2 < N),
          f X p.1 * f Y p.2 := by
      rw [← sum_range_triangle (fun i j => f X i * f Y j) N]
      exact Finset.sum_congr rfl fun k _ => hterm k
    rw [hL, hR]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
      (fun p : ℕ × ℕ => p.1 + p.2 < N) (fun p => f X p.1 * f Y p.2)
    rw [← hsplit]
    abel
  have hdiff_R : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, ‖X‖ ^ i / (i.factorial : ℝ)) *
        (∑ j ∈ Finset.range N, ‖Y‖ ^ j / (j.factorial : ℝ)) -
        (∑ k ∈ Finset.range N, (‖X‖ + ‖Y‖) ^ k / (k.factorial : ℝ)) =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => ¬ p.1 + p.2 < N),
        (‖X‖ ^ p.1 / (p.1.factorial : ℝ)) * (‖Y‖ ^ p.2 / (p.2.factorial : ℝ)) := by
    intro N
    have hL : (∑ i ∈ Finset.range N, ‖X‖ ^ i / (i.factorial : ℝ)) *
        (∑ j ∈ Finset.range N, ‖Y‖ ^ j / (j.factorial : ℝ)) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          (‖X‖ ^ p.1 / (p.1.factorial : ℝ)) * (‖Y‖ ^ p.2 / (p.2.factorial : ℝ)) :=
      (Finset.sum_mul_sum _ _ _ _).trans
        (Finset.sum_product (Finset.range N) (Finset.range N)
          (fun p : ℕ × ℕ =>
            (‖X‖ ^ p.1 / (p.1.factorial : ℝ)) * (‖Y‖ ^ p.2 / (p.2.factorial : ℝ)))).symm
    have hR : ∑ k ∈ Finset.range N, (‖X‖ + ‖Y‖) ^ k / (k.factorial : ℝ) =
        ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => p.1 + p.2 < N),
          (‖X‖ ^ p.1 / (p.1.factorial : ℝ)) * (‖Y‖ ^ p.2 / (p.2.factorial : ℝ)) := by
      rw [← sum_range_triangle
        (fun i j => (‖X‖ ^ i / (i.factorial : ℝ)) * (‖Y‖ ^ j / (j.factorial : ℝ))) N]
      exact Finset.sum_congr rfl fun k _ => hterm_R ‖X‖ ‖Y‖ k
    rw [hL, hR]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
      (fun p : ℕ × ℕ => p.1 + p.2 < N)
      (fun p => (‖X‖ ^ p.1 / (p.1.factorial : ℝ)) * (‖Y‖ ^ p.2 / (p.2.factorial : ℝ)))
    linarith
  have hnorm_bound : ∀ N : ℕ,
      ‖(∑ i ∈ Finset.range N, f X i) * (∑ j ∈ Finset.range N, f Y j) -
        (∑ k ∈ Finset.range N, f (X + Y) k)‖ ≤
      (∑ i ∈ Finset.range N, ‖X‖ ^ i / (i.factorial : ℝ)) *
        (∑ j ∈ Finset.range N, ‖Y‖ ^ j / (j.factorial : ℝ)) -
        (∑ k ∈ Finset.range N, (‖X‖ + ‖Y‖) ^ k / (k.factorial : ℝ)) := by
    intro N
    rw [hdiff_eq N, hdiff_R N]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    have hf_le : ∀ (A : H →L[ℝ] H) (m : ℕ), ‖f A m‖ ≤ ‖A‖ ^ m / (m.factorial : ℝ) := by
      intro A m
      dsimp only [f]
      rw [norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (op_norm_pow_le A m) (by positivity)
    calc ‖f X p.1 * f Y p.2‖ ≤ ‖f X p.1‖ * ‖f Y p.2‖ := norm_mul_le _ _
      _ ≤ (‖X‖ ^ p.1 / (p.1.factorial : ℝ)) * (‖Y‖ ^ p.2 / (p.2.factorial : ℝ)) :=
        mul_le_mul (hf_le X p.1) (hf_le Y p.2) (norm_nonneg _) (by positivity)
  have htend_R : Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, ‖X‖ ^ i / (i.factorial : ℝ)) *
        (∑ j ∈ Finset.range N, ‖Y‖ ^ j / (j.factorial : ℝ)) -
        (∑ k ∈ Finset.range N, (‖X‖ + ‖Y‖) ^ k / (k.factorial : ℝ))) atTop (nhds 0) := by
    have h1 := (real_hasSum_exp ‖X‖).tendsto_sum_nat
    have h2 := (real_hasSum_exp ‖Y‖).tendsto_sum_nat
    have h3 := (real_hasSum_exp (‖X‖ + ‖Y‖)).tendsto_sum_nat
    have htot := (h1.mul h2).sub h3
    rw [← Real.exp_add, sub_self] at htot
    exact htot
  have htend_zero : Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, f X i) * (∑ j ∈ Finset.range N, f Y j) -
        (∑ k ∈ Finset.range N, f (X + Y) k)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun N => norm_nonneg _) hnorm_bound htend_R
  have htend_prod : Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, f X i) * (∑ j ∈ Finset.range N, f Y j) -
        (∑ k ∈ Finset.range N, f (X + Y) k)) atTop
      (nhds (NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y))) :=
    (((hf_sum X).tendsto_sum_nat).mul ((hf_sum Y).tendsto_sum_nat)).sub
      ((hf_sum (X + Y)).tendsto_sum_nat)
  have hsub0 : NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp (X + Y) = 0 :=
    tendsto_nhds_unique htend_prod htend_zero
  exact (sub_eq_zero.mp hsub0).symm

private lemma chernoff_sqrt_bound {C : H →L[ℝ] H} (hC : ‖C‖ ≤ 1) (n : ℕ) (u : H) :
    ‖(C ^ n - NormedSpace.exp ((n : ℝ) • (C - 1))) u‖ ≤
      Real.sqrt (n : ℝ) * ‖(C - 1) u‖ := by
  have hexp_split : NormedSpace.exp ((n : ℝ) • (C - 1)) =
      Real.exp (-(n : ℝ)) • NormedSpace.exp ((n : ℝ) • C) := by
    have hcomm : Commute ((n : ℝ) • C) ((-(n : ℝ)) • (1 : H →L[ℝ] H)) := by
      simp [Commute, SemiconjBy]
    have hadd : (n : ℝ) • (C - 1) = (n : ℝ) • C + (-(n : ℝ)) • (1 : H →L[ℝ] H) := by
      rw [smul_sub, neg_smul, sub_eq_add_neg]
    rw [hadd, op_exp_add_of_commute hcomm, op_exp_smul_one, mul_smul_comm, mul_one]
  have hsumm_C : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • ((n : ℝ) • C) ^ k)) :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) ((n : ℝ) • C)
  have hsum_eval : HasSum (fun k : ℕ => (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))) •
      (C ^ k) u) (NormedSpace.exp ((n : ℝ) • (C - 1)) u) := by
    rw [hexp_split, FunLike.coe_smul, Pi.smul_apply]
    have heval : HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹ • ((n : ℝ) • C) ^ k) u))
        (NormedSpace.exp ((n : ℝ) • C) u) := by
      have hexp : NormedSpace.exp ((n : ℝ) • C) =
          ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • ((n : ℝ) • C) ^ k :=
        congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) _
      have h1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • ((n : ℝ) • C) ^ k)
          (NormedSpace.exp ((n : ℝ) • C)) := by
        rw [hexp]
        exact hsumm_C.hasSum
      rw [HasSum] at h1 ⊢
      have hcont : Continuous (fun L : H →L[ℝ] H => L u) :=
        (ContinuousLinearMap.apply ℝ H u).continuous
      refine ((hcont.tendsto _).comp h1).congr fun s => ?_
      exact map_sum (ContinuousLinearMap.apply ℝ H u) _ s
    have h2 := heval.const_smul (Real.exp (-(n : ℝ)))
    refine h2.congr_fun fun k => ?_
    rw [smul_pow]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_smul, div_eq_inv_mul]
  have hsum_Cn : HasSum (fun k : ℕ => (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))) •
      (C ^ n) u) ((C ^ n) u) := by
    simpa using (hasSum_poisson_prob (n : ℝ)).smul_const ((C ^ n) u)
  have hsum_diff : HasSum (fun k : ℕ =>
      (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))) • ((C ^ n) u - (C ^ k) u))
      ((C ^ n - NormedSpace.exp ((n : ℝ) • (C - 1))) u) := by
    have := hsum_Cn.sub hsum_eval
    refine this.congr_fun fun k => ?_
    rw [smul_sub]
  -- Variance of Poisson(n) is n
  have hvar : HasSum (fun k : ℕ =>
      ((n : ℝ) - (k : ℝ)) ^ 2 * (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))))
      (n : ℝ) := by
    have h1 := (hasSum_poisson_prob (n : ℝ)).mul_left ((n : ℝ) ^ 2)
    have h2 := (hasSum_poisson_mean (n : ℝ)).mul_left (-2 * (n : ℝ))
    have h3 := hasSum_poisson_second_moment (n : ℝ)
    have htot := (h1.add h2).add h3
    have hrhs : (n : ℝ) ^ 2 * 1 + -2 * (n : ℝ) * (n : ℝ) + ((n : ℝ) ^ 2 + (n : ℝ)) = (n : ℝ) := by
      ring
    rw [hrhs] at htot
    refine htot.congr_fun fun k => ?_
    ring
  have hp_nonneg : ∀ k : ℕ, 0 ≤ Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) :=
    fun k => by positivity
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have ha_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsum_maj : HasSum (fun k : ℕ =>
        ((Real.sqrt (n : ℝ) / 2) * (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))) +
        (1 / (2 * Real.sqrt (n : ℝ))) *
          (((n : ℝ) - (k : ℝ)) ^ 2 * (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))))) *
        ‖(C - 1) u‖)
        (Real.sqrt (n : ℝ) * ‖(C - 1) u‖) := by
      have hA := (hasSum_poisson_prob (n : ℝ)).mul_left (Real.sqrt (n : ℝ) / 2)
      have hB := hvar.mul_left (1 / (2 * Real.sqrt (n : ℝ)))
      have hAB := (hA.add hB).mul_right ‖(C - 1) u‖
      have hrhs : (Real.sqrt (n : ℝ) / 2 * 1 + 1 / (2 * Real.sqrt (n : ℝ)) * (n : ℝ)) *
          ‖(C - 1) u‖ = Real.sqrt (n : ℝ) * ‖(C - 1) u‖ := by
        have hcoef : Real.sqrt (n : ℝ) / 2 * 1 + 1 / (2 * Real.sqrt (n : ℝ)) * (n : ℝ) =
            Real.sqrt (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          field_simp
          linarith
        rw [hcoef]
      rwa [hrhs] at hAB
    refine hasSum_norm_le hsum_diff hsum_maj fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp_nonneg k)]
    have hdiff_le : ‖(C ^ n) u - (C ^ k) u‖ ≤ |(n : ℝ) - (k : ℝ)| * ‖(C - 1) u‖ := by
      simpa using contraction_pow_diff_le hC u n k
    have hamgm : |(n : ℝ) - (k : ℝ)| ≤
        Real.sqrt (n : ℝ) / 2 + ((n : ℝ) - (k : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ)) := by
      have hsq_nn : 0 ≤ (Real.sqrt (n : ℝ) - |(n : ℝ) - (k : ℝ)|) ^ 2 := sq_nonneg _
      have hsq_abs : |(n : ℝ) - (k : ℝ)| ^ 2 = ((n : ℝ) - (k : ℝ)) ^ 2 := sq_abs _
      have : 2 * Real.sqrt (n : ℝ) * |(n : ℝ) - (k : ℝ)| ≤
          Real.sqrt (n : ℝ) ^ 2 + ((n : ℝ) - (k : ℝ)) ^ 2 := by nlinarith
      rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (n : ℝ))]
      calc 2 * Real.sqrt (n : ℝ) * |(n : ℝ) - (k : ℝ)|
          ≤ Real.sqrt (n : ℝ) ^ 2 + ((n : ℝ) - (k : ℝ)) ^ 2 := this
        _ = 2 * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) / 2 + ((n : ℝ) - (k : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ))) := by
            field_simp
    calc Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) * ‖(C ^ n) u - (C ^ k) u‖
        ≤ Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) *
          (|(n : ℝ) - (k : ℝ)| * ‖(C - 1) u‖) :=
          mul_le_mul_of_nonneg_left hdiff_le (hp_nonneg k)
      _ ≤ Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ)) *
          ((Real.sqrt (n : ℝ) / 2 + ((n : ℝ) - (k : ℝ)) ^ 2 / (2 * Real.sqrt (n : ℝ))) *
            ‖(C - 1) u‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg k)
          exact mul_le_mul_of_nonneg_right hamgm (norm_nonneg _)
      _ = ((Real.sqrt (n : ℝ) / 2) * (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))) +
          (1 / (2 * Real.sqrt (n : ℝ))) *
            (((n : ℝ) - (k : ℝ)) ^ 2 *
              (Real.exp (-(n : ℝ)) * ((n : ℝ) ^ k / (k.factorial : ℝ))))) *
          ‖(C - 1) u‖ := by ring

private lemma norm_exp_neg_L_le_one {F_op : H →L[ℝ] H} (hF : ‖F_op‖ ≤ 1)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((-t) • (s⁻¹ • (1 - F_op)))‖ ≤ 1 := by
  have hcomm : Commute ((t / s) • F_op) ((-(t / s)) • (1 : H →L[ℝ] H)) := by
    simp [Commute, SemiconjBy]
  have heq : (-t) • (s⁻¹ • (1 - F_op)) = (t / s) • F_op + (-(t / s)) • (1 : H →L[ℝ] H) := by
    rw [smul_smul, smul_sub, sub_eq_add_neg, add_comm]
    have h1 : -t * s⁻¹ = -(t / s) := by ring
    rw [h1, neg_smul, neg_neg]
  rw [heq, op_exp_add_of_commute hcomm, op_exp_smul_one, mul_smul_comm, mul_one,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : ‖NormedSpace.exp ((t / s) • F_op)‖ ≤ Real.exp ‖(t / s) • F_op‖ :=
    op_norm_exp_le ((t / s) • F_op)
  have h2 : ‖(t / s) • F_op‖ ≤ t / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht hs.le)]
    calc (t / s) * ‖F_op‖ ≤ (t / s) * 1 := mul_le_mul_of_nonneg_left hF (div_nonneg ht hs.le)
      _ = t / s := mul_one _
  calc Real.exp (-(t / s)) * ‖NormedSpace.exp ((t / s) • F_op)‖
      ≤ Real.exp (-(t / s)) * Real.exp (t / s) :=
        mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.mpr h2)) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

omit [CompleteSpace H] in
private lemma hasDerivAt_comp_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {τ c : ℝ} (hf : HasDerivAt f f' (τ - c)) :
    HasDerivAt (fun r : ℝ => f (r - c)) f' τ := by
  have hsub : HasDerivAt (fun r : ℝ => r - c) 1 τ := (hasDerivAt_id τ).sub_const c
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt τ hsub

private lemma hasDerivAt_exp_smul_op (A : H →L[ℝ] H) (τ : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A))
      (NormedSpace.exp (τ • A) * A) τ := by
  have h0 : HasDerivAt (fun h : ℝ => NormedSpace.exp (h • A)) A 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    by_cases hA : A = 0
    · refine ⟨1, zero_lt_one, fun h _ _ => ?_⟩
      simp [hA, hε]
    · have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hA
      have hbound : ∀ h : ℝ, h ≠ 0 →
          ‖h⁻¹ • (NormedSpace.exp (h • A) - 1) - A‖ ≤
            |h| * ‖A‖ ^ 2 * Real.exp (|h| * ‖A‖) := by
        intro h hh
        have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (h • A) ^ k) :=
          NormedSpace.expSeries_summable' (𝕂 := ℝ) (h • A)
        have hsum_tail : HasSum
            (fun k : ℕ => h⁻¹ • (((k + 2).factorial : ℝ)⁻¹ • (h • A) ^ (k + 2)))
            (h⁻¹ • (NormedSpace.exp (h • A) - 1) - A) := by
          have hexp : NormedSpace.exp (h • A) =
              ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (h • A) ^ k :=
            congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) _
          have h1 : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (h • A) ^ k)
              (NormedSpace.exp (h • A)) := by
            rw [hexp]
            exact hsumm.hasSum
          have h2 := (hasSum_nat_add_iff' 2).mpr h1
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
            Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_smul, zero_add] at h2
          have h3 := h2.const_smul h⁻¹
          have hrhs : h⁻¹ • (NormedSpace.exp (h • A) - (1 + h • A)) =
              h⁻¹ • (NormedSpace.exp (h • A) - 1) - A := by
            rw [sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ hh, one_smul]
          rwa [hrhs] at h3
        have hmaj : HasSum
            (fun k : ℕ => |h| * ‖A‖ ^ 2 * ((|h| * ‖A‖) ^ k / (k.factorial : ℝ)))
            (|h| * ‖A‖ ^ 2 * Real.exp (|h| * ‖A‖)) :=
          (real_hasSum_exp (|h| * ‖A‖)).mul_left (|h| * ‖A‖ ^ 2)
        refine hasSum_norm_le hsum_tail hmaj fun k => ?_
        rw [smul_pow, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_inv, abs_inv, abs_pow]
        have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (k + 2))
        rw [abs_of_pos hfac_pos]
        have hpow_le : ‖A ^ (k + 2)‖ ≤ ‖A‖ ^ (k + 2) := norm_pow_le' A (by omega : 0 < k + 2)
        have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le (by omega))
        have hinv : (((k + 2).factorial : ℝ))⁻¹ ≤ ((k.factorial : ℝ))⁻¹ :=
          inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
        have hpow_h : |h|⁻¹ * |h| ^ (k + 2) = |h| * |h| ^ k := by
          rw [pow_succ', pow_succ']
          have : |h| ≠ 0 := abs_ne_zero.mpr hh
          field_simp
        calc |h|⁻¹ * ((k + 2).factorial : ℝ)⁻¹ * |h| ^ (k + 2) * ‖A ^ (k + 2)‖
            = (|h|⁻¹ * |h| ^ (k + 2)) * ((k + 2).factorial : ℝ)⁻¹ * ‖A ^ (k + 2)‖ := by ring
          _ = |h| * |h| ^ k * ((k + 2).factorial : ℝ)⁻¹ * ‖A ^ (k + 2)‖ := by rw [hpow_h]
          _ ≤ |h| * |h| ^ k * (k.factorial : ℝ)⁻¹ * ‖A‖ ^ (k + 2) := by
            have h1 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ |h| * |h| ^ k)
            exact mul_le_mul h1 hpow_le (norm_nonneg _) (by positivity)
          _ = |h| * ‖A‖ ^ 2 * ((|h| * ‖A‖) ^ k / (k.factorial : ℝ)) := by
            rw [mul_pow, pow_succ', pow_succ', div_eq_mul_inv]; ring
      let δ := min (1 / ‖A‖) (ε / (2 * ‖A‖ ^ 2 * Real.exp 1))
      refine ⟨δ, lt_min (by positivity) (by positivity), fun h hh hhd => ?_⟩
      have habs : |h| < δ := by simpa [Real.dist_eq] using hhd
      have h1 : |h| * ‖A‖ ≤ 1 := by
        have := (lt_of_lt_of_le habs (min_le_left _ _)).le
        calc |h| * ‖A‖ ≤ (1 / ‖A‖) * ‖A‖ := mul_le_mul_of_nonneg_right this (norm_nonneg A)
          _ = 1 := one_div_mul_cancel (ne_of_gt hApos)
      have h2 : |h| < ε / (2 * ‖A‖ ^ 2 * Real.exp 1) := lt_of_lt_of_le habs (min_le_right _ _)
      rw [dist_eq_norm]
      have h3 := hbound h (by simpa using hh)
      have h4 : |h| * ‖A‖ ^ 2 * Real.exp (|h| * ‖A‖) ≤ |h| * ‖A‖ ^ 2 * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by positivity)
      have h5 : |h| * ‖A‖ ^ 2 * Real.exp 1 < ε / 2 := by
        calc |h| * ‖A‖ ^ 2 * Real.exp 1
            < (ε / (2 * ‖A‖ ^ 2 * Real.exp 1)) * ‖A‖ ^ 2 * Real.exp 1 := by
              have := mul_lt_mul_of_pos_right h2 (by positivity : 0 < ‖A‖ ^ 2 * Real.exp 1)
              linarith
          _ = ε / 2 := by field_simp
      have h6 : NormedSpace.exp ((0 : ℝ) • A) = 1 := by simp
      rw [zero_add, h6]
      linarith
  have hshift : (fun r : ℝ => NormedSpace.exp (r • A)) =
      (fun r : ℝ => NormedSpace.exp (τ • A) * NormedSpace.exp ((r - τ) • A)) := by
    ext r
    have hcomm : Commute (τ • A) ((r - τ) • A) := (Commute.refl A).smul_left τ |>.smul_right (r - τ)
    rw [← op_exp_add_of_commute hcomm, ← add_smul, add_sub_cancel]
  rw [hshift]
  have hcomp : HasDerivAt (fun r : ℝ => NormedSpace.exp ((r - τ) • A)) A τ :=
    hasDerivAt_comp_sub_const (f := fun r : ℝ => NormedSpace.exp (r • A)) (by simpa using h0)
  let mulL : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    LinearMap.mkContinuous
      { toFun := fun X => NormedSpace.exp (τ • A) * X
        map_add' := mul_add _
        map_smul' := fun c X => by simp }
      ‖NormedSpace.exp (τ • A)‖ (fun X => norm_mul_le _ X)
  exact mulL.hasFDerivAt.comp_hasDerivAt τ hcomp

end Chernoff

-- =============================================================================
-- Section 4: Main Proof of `mo-509598`
-- =============================================================================

section MainProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma semidef_cauchy_schwarz {F : Submodule ℝ H} (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hsymm : ∀ f g : F, B f g = B g f) (hnn : ∀ f : F, 0 ≤ B f f) (f g : F) :
    B f g ≤ Real.sqrt (B f f) * Real.sqrt (B g g) := by
  by_cases hgg : B g g = 0
  · rw [hgg, Real.sqrt_zero, mul_zero]
    by_contra hpos
    push Not at hpos
    let t := -(B f f + 1) / (2 * B f g)
    have h0 : 0 ≤ B (f + t • g) (f + t • g) := hnn _
    have hexp : B (f + t • g) (f + t • g) = B f f + 2 * t * B f g + t ^ 2 * B g g := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hsymm g f]
      ring
    rw [hexp, hgg, mul_zero, add_zero] at h0
    have : 2 * t * B f g = -(B f f + 1) := by
      dsimp only [t]
      field_simp
    linarith
  · have hgpos : 0 < B g g := lt_of_le_of_ne (hnn g) (Ne.symm hgg)
    let t := -(B f g) / (B g g)
    have h0 : 0 ≤ B (f + t • g) (f + t • g) := hnn _
    have hexp : B (f + t • g) (f + t • g) = B f f + 2 * t * B f g + t ^ 2 * B g g := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hsymm g f]
      ring
    rw [hexp] at h0
    have hsimp : B f f + 2 * t * B f g + t ^ 2 * B g g = B f f - (B f g) ^ 2 / B g g := by
      dsimp only [t]; field_simp; ring
    rw [hsimp] at h0
    have hsq : (B f g) ^ 2 ≤ B f f * B g g := by
      have hmul := mul_le_mul_of_nonneg_right h0 hgpos.le
      have h1 : (B f f - (B f g) ^ 2 / B g g) * B g g = B f f * B g g - (B f g) ^ 2 := by
        field_simp
      rw [zero_mul, h1] at hmul
      linarith
    have hrhs : (Real.sqrt (B f f) * Real.sqrt (B g g)) ^ 2 = B f f * B g g := by
      rw [mul_pow, Real.sq_sqrt (hnn f), Real.sq_sqrt (hnn g)]
    have hprod_nn : 0 ≤ Real.sqrt (B f f) * Real.sqrt (B g g) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (B f g), hprod_nn]

private lemma dense_of_orthogonal_eq_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (S : Submodule ℝ E) (hbot : Sᗮ = ⊥) : Dense (S : Set E) := by
  have hbot_cl : S.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hzS : z ∈ Sᗮ := fun y hy => hz y (S.le_topologicalClosure hy)
    rw [hbot] at hzS
    exact hzS
  have : CompleteSpace S.topologicalClosure :=
    S.isClosed_topologicalClosure.completeSpace_coe
  have htop : S.topologicalClosure = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp hbot_cl
  rw [dense_iff_closure_eq]
  change (S.topologicalClosure : Set E) = Set.univ
  rw [htop]
  rfl

variable [CompleteSpace H]

private structure FormCtx (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  F : Submodule ℝ H
  E : F →ₗ[ℝ] F →ₗ[ℝ] ℝ
  hF_dense : Dense (F : Set H)
  hnonneg : ∀ f : F, 0 ≤ E f f
  K : ℝ
  hK : 0 < K
  hsec : ∀ f g : F, E f g ≤ K * Real.sqrt (E f f) * Real.sqrt (E g g)
  hcomp : CompleteSpace (FormVec F E hnonneg)
  T : ℝ → H →L[ℝ] H
  Ttilde : ℝ → H →L[ℝ] H
  hT_form : IsSemigroupOfForm F E T
  hTt_form : IsSemigroupOfForm F (symmForm F E) Ttilde

namespace FormCtx

private abbrev FV (ctx : FormCtx H) := FormVec ctx.F ctx.E ctx.hnonneg

private instance instCompleteFV (ctx : FormCtx H) : CompleteSpace ctx.FV := ctx.hcomp

private lemma hT (ctx : FormCtx H) : IsC0ContractionSemigroup ctx.T := ctx.hT_form.1
private lemma hTt (ctx : FormCtx H) : IsC0ContractionSemigroup ctx.Ttilde := ctx.hTt_form.1

private noncomputable def Ts (ctx : FormCtx H) (s : ℝ) : H →L[ℝ] H := (ctx.T s).adjoint

private lemma hTs (ctx : FormCtx H) : IsC0ContractionSemigroup ctx.Ts :=
  semigroup_adjoint ctx.hT

private noncomputable def R (ctx : FormCtx H) : H →L[ℝ] H := resolventOp ctx.T ctx.hT
private noncomputable def R_adj (ctx : FormCtx H) : H →L[ℝ] H := resolventOp ctx.Ts ctx.hTs
private noncomputable def R_star (ctx : FormCtx H) : H →L[ℝ] H := resolventOp ctx.Ttilde ctx.hTt

private lemma R_adj_eq (ctx : FormCtx H) : ctx.R.adjoint = ctx.R_adj :=
  resolventOp_adjoint ctx.hT

-- Step 1: Characterize R and R_star and prove density of ran(Rsfv), ran(R_star), ran(R_star^2)

private lemma R_gen (ctx : FormCtx H) (h : H) :
    IsFormGenerator ctx.F ctx.E (ctx.R h) (h - ctx.R h) := by
  have hd : HasDerivWithinAt (fun t : ℝ => ctx.T t (ctx.R h)) (ctx.R h - h) (Set.Ici 0) 0 :=
    resolventOp_hasDerivWithinAt ctx.hT h
  have hneg : ctx.R h - h = -(h - ctx.R h) := by abel
  rw [hneg] at hd
  exact (ctx.hT_form.2 (ctx.R h) (h - ctx.R h)).mp hd

private lemma R_star_gen (ctx : FormCtx H) (h : H) :
    IsFormGenerator ctx.F (symmForm ctx.F ctx.E) (ctx.R_star h) (h - ctx.R_star h) := by
  have hd : HasDerivWithinAt (fun t : ℝ => ctx.Ttilde t (ctx.R_star h))
      (ctx.R_star h - h) (Set.Ici 0) 0 :=
    resolventOp_hasDerivWithinAt ctx.hTt h
  have hneg : ctx.R_star h - h = -(h - ctx.R_star h) := by abel
  rw [hneg] at hd
  exact (ctx.hTt_form.2 (ctx.R_star h) (h - ctx.R_star h)).mp hd

private noncomputable def Rfv (ctx : FormCtx H) (h : H) : ctx.FV :=
  ⟨⟨ctx.R h, (ctx.R_gen h).1⟩⟩

private noncomputable def Rsfv (ctx : FormCtx H) (h : H) : ctx.FV :=
  ⟨⟨ctx.R_star h, (ctx.R_star_gen h).1⟩⟩

private lemma R_var (ctx : FormCtx H) (h : H) (g : ctx.FV) :
    inner ℝ (ctx.R h) (g.val : H) + ctx.E (ctx.Rfv h).val g.val = inner ℝ h (g.val : H) := by
  have h1 : ctx.E (ctx.Rfv h).val g.val = inner ℝ (h - ctx.R h) (g.val : H) :=
    (ctx.R_gen h).2 g.val
  rw [inner_sub_left] at h1
  linarith

private lemma Rs_inner (ctx : FormCtx H) (h : H) (g : ctx.FV) :
    inner ℝ (ctx.Rsfv h) g = inner ℝ h (g.val : H) := by
  rw [FormVec.inner_eq]
  have := (ctx.R_star_gen h).2 g.val
  change ctx.E (ctx.Rsfv h).val g.val + ctx.E g.val (ctx.Rsfv h).val =
    inner ℝ (h - ctx.R_star h) (g.val : H) at this
  rw [inner_sub_left] at this
  change inner ℝ (ctx.R_star h) (g.val : H) +
    (ctx.E (ctx.Rsfv h).val g.val + ctx.E g.val (ctx.Rsfv h).val) =
    inner ℝ h (g.val : H)
  linarith

private lemma Rs_sa (ctx : FormCtx H) (x y : H) :
    inner ℝ (ctx.R_star x) y = inner ℝ x (ctx.R_star y) := by
  calc inner ℝ (ctx.R_star x) y = inner ℝ y (ctx.R_star x) := real_inner_comm _ _
    _ = inner ℝ (ctx.Rsfv y) (ctx.Rsfv x) := (ctx.Rs_inner y (ctx.Rsfv x)).symm
    _ = inner ℝ (ctx.Rsfv x) (ctx.Rsfv y) := real_inner_comm _ _
    _ = inner ℝ x (ctx.R_star y) := ctx.Rs_inner x (ctx.Rsfv y)

private lemma Rsfv_dense (ctx : FormCtx H) : Dense (Set.range ctx.Rsfv) := by
  let S : Submodule ℝ ctx.FV :=
    { carrier := Set.range ctx.Rsfv
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, FormVec.val_inj (Subtype.ext (map_add ctx.R_star x y))⟩
      zero_mem' := ⟨0, FormVec.val_inj (Subtype.ext (map_zero ctx.R_star))⟩
      smul_mem' := by
        rintro c _ ⟨x, rfl⟩
        exact ⟨c • x, FormVec.val_inj (Subtype.ext (map_smul ctx.R_star c x))⟩ }
  have hbot : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have h0 : inner ℝ (ctx.Rsfv (z.val : H)) z = 0 :=
      hz (ctx.Rsfv (z.val : H)) ⟨(z.val : H), rfl⟩
    rw [ctx.Rs_inner] at h0
    exact FormVec.val_inj (Subtype.ext (inner_self_eq_zero.mp h0))
  exact dense_of_orthogonal_eq_bot S hbot

private lemma R_star_dense_H (ctx : FormCtx H) : Dense (Set.range ctx.R_star) := by
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨f, hfy, hfF⟩ := Metric.dense_iff.mp ctx.hF_dense y (ε / 2) (by positivity)
  obtain ⟨_, hhf, ⟨h, rfl⟩⟩ :=
    Metric.dense_iff.mp ctx.Rsfv_dense (⟨⟨f, hfF⟩⟩ : ctx.FV) (ε / 2) (by positivity)
  refine ⟨ctx.R_star h, ?_, ⟨h, rfl⟩⟩
  rw [Metric.mem_ball]
  have hfy' : dist f y < ε / 2 := Metric.mem_ball.mp hfy
  have hhf' : dist (ctx.Rsfv h) ⟨⟨f, hfF⟩⟩ < ε / 2 := Metric.mem_ball.mp hhf
  have h1 : dist (ctx.R_star h) f ≤ dist (ctx.Rsfv h) ⟨⟨f, hfF⟩⟩ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact FormVec.norm_H_le (ctx.Rsfv h - ⟨⟨f, hfF⟩⟩)
  exact lt_of_le_of_lt (dist_triangle _ f _) (by linarith)

private lemma R_star_sq_dense_H (ctx : FormCtx H) :
    Dense (Set.range (fun v : H => ctx.R_star (ctx.R_star v))) := by
  let S : Submodule ℝ H :=
    { carrier := Set.range (fun v : H => ctx.R_star (ctx.R_star v))
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u + v, by simp [map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c _ ⟨u, rfl⟩
        exact ⟨c • u, by simp [map_smul]⟩ }
  have hbot : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have h0 : inner ℝ (ctx.R_star (ctx.R_star z)) z = 0 :=
      hz (ctx.R_star (ctx.R_star z)) ⟨z, rfl⟩
    rw [ctx.Rs_sa] at h0
    have hRz : ctx.R_star z = 0 := inner_self_eq_zero.mp h0
    have hzg : ∀ g : ctx.F, inner ℝ z (g : H) = 0 := by
      intro g
      have := (ctx.Rs_inner z ⟨g⟩).symm
      have hzero : ctx.Rsfv z = 0 := FormVec.val_inj (Subtype.ext hRz)
      rw [hzero, inner_zero_left] at this
      exact this
    by_contra hzne
    obtain ⟨f, hfz, hfF⟩ := Metric.dense_iff.mp ctx.hF_dense z (‖z‖ / 2)
      (half_pos (norm_pos_iff.mpr hzne))
    have h1 : ‖z‖ ^ 2 = inner ℝ z (z - f) := by
      rw [inner_sub_right, hzg ⟨f, hfF⟩, sub_zero, real_inner_self_eq_norm_sq]
    have h2 : inner ℝ z (z - f) ≤ ‖z‖ * ‖z - f‖ := real_inner_le_norm _ _
    have h3 : ‖z - f‖ < ‖z‖ / 2 := by
      rw [norm_sub_rev]
      simpa [dist_eq_norm] using Metric.mem_ball.mp hfz
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    nlinarith
  exact dense_of_orthogonal_eq_bot S hbot

-- Step 2: Lift R_adj into FormVec via Lax-Milgram and prove density of ran(Radjfv)

private lemma Radj_lift (ctx : FormCtx H) (h : H) :
    ∃ v : ctx.FV,
      (v.val : H) = ctx.R_adj h ∧
      ∀ u : ctx.FV,
        inner ℝ (u.val : H) (v.val : H) + ctx.E u.val v.val = inner ℝ (u.val : H) h := by
  let B_flip := (FormVec.bilinA (hnonneg := ctx.hnonneg) ctx.hK ctx.hsec).flip
  have hB_flip_coerc : IsCoercive B_flip := FormVec.bilinA_flip_coercive ctx.hK ctx.hsec
  let Φ_flip : ctx.FV ≃L[ℝ] ctx.FV := hB_flip_coerc.continuousLinearEquivOfBilin
  let v : ctx.FV := Φ_flip.symm (ctx.Rsfv h)
  have hv_var : ∀ u : ctx.FV,
      inner ℝ (u.val : H) (v.val : H) + ctx.E u.val v.val = inner ℝ (u.val : H) h := by
    intro u
    have h1 := hB_flip_coerc.continuousLinearEquivOfBilin_apply v u
    change inner ℝ (Φ_flip v) u = inner ℝ (u.val : H) (v.val : H) + ctx.E u.val v.val at h1
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [← h1, ctx.Rs_inner h u, real_inner_comm]
  have hv_eq : (v.val : H) = ctx.R_adj h := by
    refine ext_inner_left ℝ fun w => ?_
    have h1 : inner ℝ (ctx.R w) (v.val : H) + ctx.E (ctx.Rfv w).val v.val =
        inner ℝ (ctx.R w) h := hv_var (ctx.Rfv w)
    have h2 := ctx.R_var w v
    rw [h2] at h1
    rw [← ctx.R_adj_eq, ContinuousLinearMap.adjoint_inner_right]
    exact h1
  exact ⟨v, hv_eq, hv_var⟩

private noncomputable def Radjfv (ctx : FormCtx H) (h : H) : ctx.FV :=
  Classical.choose (ctx.Radj_lift h)

private lemma Radjfv_val (ctx : FormCtx H) (h : H) : ((ctx.Radjfv h).val : H) = ctx.R_adj h :=
  (Classical.choose_spec (ctx.Radj_lift h)).1

private lemma Radjfv_var (ctx : FormCtx H) (h : H) (u : ctx.FV) :
    inner ℝ (u.val : H) (ctx.R_adj h) + ctx.E u.val (ctx.Radjfv h).val =
      inner ℝ (u.val : H) h := by
  have h1 : inner ℝ (u.val : H) ((ctx.Radjfv h).val : H) + ctx.E u.val (ctx.Radjfv h).val =
      inner ℝ (u.val : H) h := (Classical.choose_spec (ctx.Radj_lift h)).2 u
  rwa [ctx.Radjfv_val h] at h1

private lemma Radjfv_E (ctx : FormCtx H) (h : H) (u : ctx.FV) :
    ctx.E u.val (ctx.Radjfv h).val = inner ℝ (u.val : H) (h - ctx.R_adj h) := by
  rw [inner_sub_right]
  linarith [ctx.Radjfv_var h u]

private lemma Radjfv_dense (ctx : FormCtx H) : Dense (Set.range ctx.Radjfv) := by
  let S : Submodule ℝ ctx.FV :=
    { carrier := Set.range ctx.Radjfv
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, FormVec.val_inj (Subtype.ext (by simp [ctx.Radjfv_val, map_add]))⟩
      zero_mem' := ⟨0, FormVec.val_inj (Subtype.ext (by simp [ctx.Radjfv_val]))⟩
      smul_mem' := by
        rintro c _ ⟨x, rfl⟩
        exact ⟨c • x, FormVec.val_inj (Subtype.ext (by simp [ctx.Radjfv_val, map_smul]))⟩ }
  have hbot : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    let B_A := FormVec.bilinA (hnonneg := ctx.hnonneg) ctx.hK ctx.hsec
    have hB_A_coerc : IsCoercive B_A := FormVec.bilinA_coercive ctx.hK ctx.hsec
    let u₀ : ctx.FV := hB_A_coerc.continuousLinearEquivOfBilin.symm z
    have hu₀_eq : ∀ v : ctx.FV,
        inner ℝ z v = inner ℝ (u₀.val : H) (v.val : H) + ctx.E u₀.val v.val := by
      intro v
      have h1 := hB_A_coerc.continuousLinearEquivOfBilin_apply u₀ v
      change inner ℝ (hB_A_coerc.continuousLinearEquivOfBilin u₀) v =
        inner ℝ (u₀.val : H) (v.val : H) + ctx.E u₀.val v.val at h1
      simpa [u₀] using h1
    have hu₀_zero_H : ∀ h : H, inner ℝ (u₀.val : H) h = 0 := by
      intro h
      have h1 : inner ℝ z (ctx.Radjfv h) = 0 := by
        rw [real_inner_comm]
        exact hz (ctx.Radjfv h) ⟨h, rfl⟩
      rw [hu₀_eq (ctx.Radjfv h), ctx.Radjfv_val h, ctx.Radjfv_var h u₀] at h1
      exact h1
    have hu₀_zero : u₀ = 0 :=
      FormVec.val_inj (Subtype.ext (inner_self_eq_zero.mp (hu₀_zero_H (u₀.val : H))))
    have := hu₀_eq z
    rw [hu₀_zero, FormVec.val_zero, Submodule.coe_zero, inner_zero_left, map_zero,
      LinearMap.zero_apply, add_zero] at this
    exact inner_self_eq_zero.mp this
  exact dense_of_orthogonal_eq_bot S hbot

private lemma Radj_dense_H (ctx : FormCtx H) : Dense (Set.range ctx.R_adj) := by
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨f, hfy, hfF⟩ := Metric.dense_iff.mp ctx.hF_dense y (ε / 2) (by positivity)
  obtain ⟨_, hhf, ⟨h, rfl⟩⟩ :=
    Metric.dense_iff.mp ctx.Radjfv_dense (⟨⟨f, hfF⟩⟩ : ctx.FV) (ε / 2) (by positivity)
  refine ⟨ctx.R_adj h, ?_, ⟨h, rfl⟩⟩
  rw [Metric.mem_ball]
  have hfy' : dist f y < ε / 2 := Metric.mem_ball.mp hfy
  have hhf' : dist (ctx.Radjfv h) ⟨⟨f, hfF⟩⟩ < ε / 2 := Metric.mem_ball.mp hhf
  have h1 : dist (ctx.R_adj h) f ≤ dist (ctx.Radjfv h) ⟨⟨f, hfF⟩⟩ := by
    rw [dist_eq_norm, dist_eq_norm, ← ctx.Radjfv_val h]
    exact FormVec.norm_H_le (ctx.Radjfv h - ⟨⟨f, hfF⟩⟩)
  exact lt_of_le_of_lt (dist_triangle _ f _) (by linarith)

-- Step 3: Operators F_op, L_op, and resolvent R_s

private noncomputable def F_op (ctx : FormCtx H) (s : ℝ) : H →L[ℝ] H :=
  (ctx.T s).comp (ctx.Ts s)

private noncomputable def L_op (ctx : FormCtx H) (s : ℝ) : H →L[ℝ] H :=
  s⁻¹ • (ContinuousLinearMap.id ℝ H - ctx.F_op s)

private lemma F_op_norm (ctx : FormCtx H) {s : ℝ} (hs : 0 ≤ s) : ‖ctx.F_op s‖ ≤ 1 := by
  calc ‖(ctx.T s).comp (ctx.Ts s)‖ ≤ ‖ctx.T s‖ * ‖ctx.Ts s‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (ctx.hT.2.2.1 s hs) (ctx.hTs.2.2.1 s hs) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma L_inner (ctx : FormCtx H) (s : ℝ) (u : H) :
    inner ℝ (ctx.L_op s u) u = s⁻¹ * (‖u‖ ^ 2 - ‖ctx.Ts s u‖ ^ 2) := by
  change inner ℝ (s⁻¹ • (u - ctx.T s (ctx.Ts s u))) u = s⁻¹ * (‖u‖ ^ 2 - ‖ctx.Ts s u‖ ^ 2)
  rw [inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_right (ctx.T s) (ctx.Ts s u) u]
  change ‖u‖ ^ 2 - inner ℝ (ctx.Ts s u) (ctx.Ts s u) = ‖u‖ ^ 2 - ‖ctx.Ts s u‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

private lemma L_nonneg (ctx : FormCtx H) {s : ℝ} (hs : 0 < s) (u : H) :
    0 ≤ inner ℝ (ctx.L_op s u) u := by
  rw [ctx.L_inner]
  have hle : ‖ctx.Ts s u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (semigroup_norm_apply_le ctx.hTs hs.le u) 2
  exact mul_nonneg (inv_nonneg.mpr hs.le) (sub_nonneg.mpr hle)

private lemma L_sa (ctx : FormCtx H) (s : ℝ) (u v : H) :
    inner ℝ (ctx.L_op s u) v = inner ℝ u (ctx.L_op s v) := by
  change inner ℝ (s⁻¹ • (u - ctx.T s (ctx.Ts s u))) v =
    inner ℝ u (s⁻¹ • (v - ctx.T s (ctx.Ts s v)))
  rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, starRingEnd_apply,
    star_trivial]
  congr 1
  have h1 : inner ℝ (ctx.T s (ctx.Ts s u)) v = inner ℝ (ctx.Ts s u) (ctx.Ts s v) :=
    (ContinuousLinearMap.adjoint_inner_right (ctx.T s) (ctx.Ts s u) v).symm
  have h2 : inner ℝ u (ctx.T s (ctx.Ts s v)) = inner ℝ (ctx.Ts s u) (ctx.Ts s v) :=
    (ContinuousLinearMap.adjoint_inner_left (ctx.T s) (ctx.Ts s v) u).symm
  rw [h1, h2]

private lemma Rs_exists (ctx : FormCtx H) {s : ℝ} (hs : 0 < s) :
    ∃ Rs : H →L[ℝ] H,
      (∀ h : H, Rs h + ctx.L_op s (Rs h) = h) ∧
      (∀ u : H, Rs (u + ctx.L_op s u) = u) ∧
      (∀ h : H, ‖Rs h‖ ≤ ‖h‖) ∧
      (∀ x y : H, inner ℝ (Rs x) y = inner ℝ x (Rs y)) := by
  let B_s : H →L[ℝ] H →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u =>
          { toFun := fun v => inner ℝ (u + ctx.L_op s u) v
            map_add' := fun v w => inner_add_right _ _ _
            map_smul' := fun c v => by simp [inner_smul_right] }
        map_add' := fun u w => by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, inner_add_left]
          ring
        map_smul' := fun c u => by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
            ← smul_add, inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul,
            RingHom.id_apply] }
      (1 + ‖ctx.L_op s‖)
      (fun u v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        calc |inner ℝ (u + ctx.L_op s u) v|
            ≤ ‖u + ctx.L_op s u‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖u‖ + ‖ctx.L_op s u‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg v)
          _ ≤ (‖u‖ + ‖ctx.L_op s‖ * ‖u‖) * ‖v‖ := by
            have := (ctx.L_op s).le_opNorm u
            nlinarith [norm_nonneg v]
          _ = (1 + ‖ctx.L_op s‖) * ‖u‖ * ‖v‖ := by ring)
  have hBs_coerc : IsCoercive B_s := by
    refine ⟨1, zero_lt_one, fun u => ?_⟩
    change 1 * ‖u‖ * ‖u‖ ≤ inner ℝ (u + ctx.L_op s u) u
    rw [inner_add_left, real_inner_self_eq_norm_sq]
    nlinarith [ctx.L_nonneg hs u]
  let Φ_s : H ≃L[ℝ] H := hBs_coerc.continuousLinearEquivOfBilin
  have hΦ_eq : ∀ u : H, Φ_s u = u + ctx.L_op s u := fun u =>
    ext_inner_right ℝ fun v => hBs_coerc.continuousLinearEquivOfBilin_apply u v
  refine ⟨Φ_s.symm.toContinuousLinearMap, ?_, ?_, ?_, ?_⟩
  · intro h
    simpa using (hΦ_eq (Φ_s.symm h)).symm
  · intro u
    change Φ_s.symm (u + ctx.L_op s u) = u
    rw [← hΦ_eq u]
    exact Φ_s.symm_apply_apply u
  · intro h
    change ‖Φ_s.symm h‖ ≤ ‖h‖
    have h1 : Φ_s.symm h + ctx.L_op s (Φ_s.symm h) = h := by
      simpa using (hΦ_eq (Φ_s.symm h)).symm
    have h2 : ‖Φ_s.symm h‖ ^ 2 ≤ inner ℝ h (Φ_s.symm h) := by
      have := congr_arg (fun z => inner ℝ z (Φ_s.symm h)) h1
      rw [inner_add_left, real_inner_self_eq_norm_sq] at this
      linarith [ctx.L_nonneg hs (Φ_s.symm h)]
    have h3 : inner ℝ h (Φ_s.symm h) ≤ ‖h‖ * ‖Φ_s.symm h‖ := real_inner_le_norm _ _
    by_cases hz : Φ_s.symm h = 0
    · simp [hz]
    · have hpos : 0 < ‖Φ_s.symm h‖ := norm_pos_iff.mpr hz
      nlinarith
  · intro x y
    change inner ℝ (Φ_s.symm x) y = inner ℝ x (Φ_s.symm y)
    have hx : Φ_s.symm x + ctx.L_op s (Φ_s.symm x) = x := by
      simpa using (hΦ_eq (Φ_s.symm x)).symm
    have hy : Φ_s.symm y + ctx.L_op s (Φ_s.symm y) = y := by
      simpa using (hΦ_eq (Φ_s.symm y)).symm
    calc inner ℝ (Φ_s.symm x) y
        = inner ℝ (Φ_s.symm x) (Φ_s.symm y + ctx.L_op s (Φ_s.symm y)) := by rw [hy]
      _ = inner ℝ (Φ_s.symm x) (Φ_s.symm y) + inner ℝ (Φ_s.symm x) (ctx.L_op s (Φ_s.symm y)) :=
        inner_add_right _ _ _
      _ = inner ℝ (Φ_s.symm x) (Φ_s.symm y) + inner ℝ (ctx.L_op s (Φ_s.symm x)) (Φ_s.symm y) := by
        rw [ctx.L_sa]
      _ = inner ℝ (Φ_s.symm x + ctx.L_op s (Φ_s.symm x)) (Φ_s.symm y) := (inner_add_left _ _ _).symm
      _ = inner ℝ x (Φ_s.symm y) := by rw [hx]

private noncomputable def R_s (ctx : FormCtx H) (s : ℝ) : H →L[ℝ] H :=
  if hs : 0 < s then Classical.choose (ctx.Rs_exists hs) else ContinuousLinearMap.id ℝ H

private lemma Rs_eq_id (ctx : FormCtx H) {s : ℝ} (hs : 0 < s) (h : H) :
    ctx.R_s s h + ctx.L_op s (ctx.R_s s h) = h := by
  simp only [R_s, dif_pos hs]
  exact (Classical.choose_spec (ctx.Rs_exists hs)).1 h

private lemma Rs_norm (ctx : FormCtx H) {s : ℝ} (hs : 0 < s) (h : H) :
    ‖ctx.R_s s h‖ ≤ ‖h‖ := by
  simp only [R_s, dif_pos hs]
  exact (Classical.choose_spec (ctx.Rs_exists hs)).2.2.1 h

-- Step 4: Energy identity, upper limit, and Jensen lower bound on core `R_adj`

private lemma energy_core (ctx : FormCtx H) (k : H) {s : ℝ} (hs : 0 < s) :
    inner ℝ (ctx.L_op s (ctx.R_adj k)) (ctx.R_adj k) =
      s⁻¹ * ∫ τ in (0 : ℝ)..s,
        2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val := by
  let u := ctx.R_adj k
  let y := k - u
  have hd0 : HasDerivWithinAt (fun τ : ℝ => ctx.Ts τ u) (-y) (Set.Ici 0) 0 := by
    have h1 : HasDerivWithinAt (fun τ : ℝ => ctx.Ts τ u) (u - k) (Set.Ici 0) 0 :=
      resolventOp_hasDerivWithinAt ctx.hTs k
    have hneg : u - k = -y := by dsimp only [y]; abel
    rwa [hneg] at h1
  have hcomm_τ : ∀ τ : ℝ, 0 ≤ τ → ctx.Ts τ u = ctx.R_adj (ctx.Ts τ k) := fun τ hτ =>
    resolventOp_comm ctx.hTs hτ k
  have hE_eq_fn : ∀ τ : ℝ, 0 ≤ τ →
      ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val =
        inner ℝ (ctx.Ts τ u) (ctx.Ts τ y) := by
    intro τ hτ
    rw [ctx.Radjfv_E (ctx.Ts τ k) (ctx.Radjfv (ctx.Ts τ k)), ctx.Radjfv_val (ctx.Ts τ k),
      ← hcomm_τ τ hτ]
    congr 1
    dsimp only [y]
    rw [map_sub, hcomm_τ τ hτ]
  have hd_sq : ∀ τ ∈ Set.uIcc (0 : ℝ) s,
      HasDerivWithinAt (fun r : ℝ => ‖ctx.Ts r u‖ ^ 2)
        (-(2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val))
        (Set.Icc 0 s) τ := by
    intro τ hτ
    rw [Set.uIcc_of_le hs.le] at hτ
    have hd1 : HasDerivWithinAt (fun r : ℝ => ctx.Ts r u) (ctx.Ts τ (-y)) (Set.Icc 0 s) τ :=
      (semigroup_hasDerivWithinAt ctx.hTs hd0 hτ.1).mono (fun r hr => hr.1)
    have hd2 := hd1.inner (𝕜 := ℝ) hd1
    have hfun_eq : (fun r : ℝ => ‖ctx.Ts r u‖ ^ 2) =
        (fun r : ℝ => inner ℝ (ctx.Ts r u) (ctx.Ts r u)) := by
      ext r; exact (real_inner_self_eq_norm_sq _).symm
    rw [hfun_eq]
    have hval : inner ℝ (ctx.Ts τ u) (ctx.Ts τ (-y)) + inner ℝ (ctx.Ts τ (-y)) (ctx.Ts τ u) =
        -(2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val) := by
      rw [real_inner_comm (ctx.Ts τ u) (ctx.Ts τ (-y)), map_neg, inner_neg_right,
        hE_eq_fn τ hτ.1]
      ring
    rwa [hval] at hd2
  have hE_cont : ContinuousOn (fun τ : ℝ =>
      2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val) (Set.Icc 0 s) := by
    have hEq : Set.EqOn
        (fun τ : ℝ => 2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val)
        (fun τ : ℝ => 2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y)) (Set.Icc 0 s) := by
      intro τ hτ
      dsimp only
      rw [hE_eq_fn τ hτ.1]
    exact (continuousOn_const.mul
      (((semigroup_continuousOn ctx.hTs u).mono (fun τ hτ => hτ.1)).inner
        ((semigroup_continuousOn ctx.hTs y).mono (fun τ hτ => hτ.1)))).congr hEq
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le
    (((semigroup_continuousOn ctx.hTs u).mono (fun r hr => hr.1)).norm.pow 2)
    (fun τ hτ => by
      have hmem : Set.Icc (0 : ℝ) s ∈ nhds τ := Icc_mem_nhds hτ.1 hτ.2
      exact (hd_sq τ (by rw [Set.uIcc_of_le hs.le]; exact Set.Ioo_subset_Icc_self hτ)).hasDerivAt
        hmem)
    (by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
      exact hE_cont.neg.integrableOn_Icc)
  dsimp only [Pi.pow_apply] at hftc
  rw [intervalIntegral.integral_neg, ctx.hTs.1, ContinuousLinearMap.id_apply] at hftc
  rw [ctx.L_inner]
  congr 1
  linarith

private lemma L_tendsto_core (ctx : FormCtx H) (k : H) :
    Tendsto (fun s : ℝ => inner ℝ (ctx.L_op s (ctx.R_adj k)) (ctx.R_adj k))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * ctx.E (ctx.Radjfv k).val (ctx.Radjfv k).val)) := by
  let u := ctx.R_adj k
  let y := k - u
  have hcomm_τ : ∀ τ : ℝ, 0 ≤ τ → ctx.Ts τ u = ctx.R_adj (ctx.Ts τ k) := fun τ hτ =>
    resolventOp_comm ctx.hTs hτ k
  have hcont : ContinuousWithinAt (fun τ : ℝ => 2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y))
      (Set.Ici 0) 0 :=
    continuousWithinAt_const.mul
      ((semigroup_continuousOn ctx.hTs u 0 (le_refl (0 : ℝ))).inner
        (semigroup_continuousOn ctx.hTs y 0 (le_refl (0 : ℝ))))
  have hval0 : 2 * inner ℝ (ctx.Ts 0 u) (ctx.Ts 0 y) =
      2 * ctx.E (ctx.Radjfv k).val (ctx.Radjfv k).val := by
    rw [ctx.hTs.1, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      ctx.Radjfv_E k (ctx.Radjfv k), ctx.Radjfv_val k]
  rw [ContinuousWithinAt, hval0] at hcont
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun s hs hsd => ?_⟩
  have hs_lt : s < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hsd
    exact hsd
  rw [ctx.energy_core k hs, dist_eq_norm, Real.norm_eq_abs]
  have hEq : ∫ τ in (0 : ℝ)..s,
      2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val =
      ∫ τ in (0 : ℝ)..s, 2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le hs.le] at hτ
    rw [ctx.Radjfv_E (ctx.Ts τ k) (ctx.Radjfv (ctx.Ts τ k)), ctx.Radjfv_val (ctx.Ts τ k),
      ← hcomm_τ τ hτ.1]
    congr 2
    dsimp only [y]; rw [map_sub, hcomm_τ τ hτ.1]
  rw [hEq]
  let c0 := 2 * ctx.E (ctx.Radjfv k).val (ctx.Radjfv k).val
  have hc0 : c0 = s⁻¹ * ∫ _ in (0 : ℝ)..s, c0 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hs), one_mul]
  have hint_c : IntervalIntegrable (fun τ : ℝ => 2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y))
      volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
    exact (continuousOn_const.mul
      (((semigroup_continuousOn ctx.hTs u).mono (fun τ hτ => hτ.1)).inner
        ((semigroup_continuousOn ctx.hTs y).mono (fun τ hτ => hτ.1)))).integrableOn_Icc
  have hsub : s⁻¹ * (∫ τ in (0 : ℝ)..s, 2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y)) - c0 =
      s⁻¹ * ∫ τ in (0 : ℝ)..s, (2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y) - c0) := by
    rw [intervalIntegral.integral_sub hint_c intervalIntegrable_const, mul_sub, ← hc0]
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  have hint : |∫ τ in (0 : ℝ)..s, (2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y) - c0)| ≤ s * (ε / 2) := by
    calc |∫ τ in (0 : ℝ)..s, (2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y) - c0)|
        ≤ ∫ τ in (0 : ℝ)..s, |2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y) - c0| := by
          change ‖∫ τ in (0 : ℝ)..s, (2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y) - c0)‖ ≤
            ∫ τ in (0 : ℝ)..s, ‖2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y) - c0‖
          exact intervalIntegral.norm_integral_le_integral_norm hs.le
      _ ≤ ∫ _ in (0 : ℝ)..s, (ε / 2) := by
        refine intervalIntegral.integral_mono_on hs.le ?_ intervalIntegrable_const fun τ hτ => ?_
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
          exact ((continuousOn_const.mul
            (((semigroup_continuousOn ctx.hTs u).mono (fun τ hτ => hτ.1)).inner
              ((semigroup_continuousOn ctx.hTs y).mono (fun τ hτ => hτ.1)))).sub
            continuousOn_const).abs.integrableOn_Icc
        · have hτd : dist τ 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
            exact lt_of_le_of_lt hτ.2 hs_lt
          exact le_of_lt (by simpa [Real.dist_eq] using hclose hτ.1 hτd)
      _ = s * (ε / 2) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  calc s⁻¹ * |∫ τ in (0 : ℝ)..s, (2 * inner ℝ (ctx.Ts τ u) (ctx.Ts τ y) - c0)|
      ≤ s⁻¹ * (s * (ε / 2)) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hs.le)
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
    _ < ε := half_lt_self hε

private lemma jensen_core (ctx : FormCtx H) (k : H) {s : ℝ} (hs : 0 < s) :
    ∃ w : ctx.FV,
      (w.val : H) = s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.Ts τ (ctx.R_adj k) ∧
      2 * ctx.E w.val w.val ≤ inner ℝ (ctx.L_op s (ctx.R_adj k)) (ctx.R_adj k) := by
  let u := ctx.R_adj k
  let y := k - u
  have hcomm_τ : ∀ τ : ℝ, 0 ≤ τ → ctx.Ts τ u = ctx.R_adj (ctx.Ts τ k) := fun τ hτ =>
    resolventOp_comm ctx.hTs hτ k
  have hcont_FV : ContinuousOn (fun τ : ℝ => ctx.Radjfv (ctx.Ts τ k)) (Set.Icc 0 s) := by
    intro τ hτ
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcu := Metric.tendsto_nhdsWithin_nhds.mp (semigroup_continuousOn ctx.hTs u τ hτ.1)
    obtain ⟨δ₁, hδ₁, h1⟩ := hcu (min (ε / 2) (ε ^ 2 / (8 * (‖y‖ + 1)))) (by positivity)
    refine ⟨δ₁, hδ₁, fun r hr hrd => ?_⟩
    have hdiff_val : ((ctx.Radjfv (ctx.Ts r k) - ctx.Radjfv (ctx.Ts τ k)).val : H) =
        ctx.Ts r u - ctx.Ts τ u := by
      simp [ctx.Radjfv_val, hcomm_τ r hr.1, hcomm_τ τ hτ.1]
    have hdiff_E : ctx.E (ctx.Radjfv (ctx.Ts r k) - ctx.Radjfv (ctx.Ts τ k)).val
        (ctx.Radjfv (ctx.Ts r k) - ctx.Radjfv (ctx.Ts τ k)).val =
        inner ℝ (ctx.Ts r u - ctx.Ts τ u) (ctx.Ts r y - ctx.Ts τ y) := by
      simp only [FormVec.val_sub, map_sub, LinearMap.sub_apply]
      have hrr := ctx.Radjfv_E (ctx.Ts r k) (ctx.Radjfv (ctx.Ts r k))
      have hrt := ctx.Radjfv_E (ctx.Ts τ k) (ctx.Radjfv (ctx.Ts r k))
      have htr := ctx.Radjfv_E (ctx.Ts r k) (ctx.Radjfv (ctx.Ts τ k))
      have htt := ctx.Radjfv_E (ctx.Ts τ k) (ctx.Radjfv (ctx.Ts τ k))
      simp only [ctx.Radjfv_val, ← hcomm_τ r hr.1, ← hcomm_τ τ hτ.1] at hrr hrt htr htt
      have hyr : ctx.Ts r k - ctx.Ts r u = ctx.Ts r y := by dsimp only [y]; rw [map_sub]
      have hyt : ctx.Ts τ k - ctx.Ts τ u = ctx.Ts τ y := by dsimp only [y]; rw [map_sub]
      rw [hyr] at hrr htr
      rw [hyt] at hrt htt
      rw [hrr, hrt, htr, htt, inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    rw [dist_eq_norm]
    have hnsq : ‖ctx.Radjfv (ctx.Ts r k) - ctx.Radjfv (ctx.Ts τ k)‖ ^ 2 =
        ‖ctx.Ts r u - ctx.Ts τ u‖ ^ 2 +
          2 * inner ℝ (ctx.Ts r u - ctx.Ts τ u) (ctx.Ts r y - ctx.Ts τ y) := by
      rw [FormVec.norm_sq_eq, hdiff_val, hdiff_E]
    have hu_lt : ‖ctx.Ts r u - ctx.Ts τ u‖ < min (ε / 2) (ε ^ 2 / (8 * (‖y‖ + 1))) := by
      simpa [dist_eq_norm] using h1 hr.1 hrd
    have hu1 : ‖ctx.Ts r u - ctx.Ts τ u‖ < ε / 2 := lt_of_lt_of_le hu_lt (min_le_left _ _)
    have hu2 : ‖ctx.Ts r u - ctx.Ts τ u‖ < ε ^ 2 / (8 * (‖y‖ + 1)) :=
      lt_of_lt_of_le hu_lt (min_le_right _ _)
    have hy_bd : ‖ctx.Ts r y - ctx.Ts τ y‖ ≤ 2 * (‖y‖ + 1) := by
      calc ‖ctx.Ts r y - ctx.Ts τ y‖ ≤ ‖ctx.Ts r y‖ + ‖ctx.Ts τ y‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + ‖y‖ := add_le_add (semigroup_norm_apply_le ctx.hTs hr.1 y)
          (semigroup_norm_apply_le ctx.hTs hτ.1 y)
        _ ≤ 2 * (‖y‖ + 1) := by linarith
    have hcross : 2 * inner ℝ (ctx.Ts r u - ctx.Ts τ u) (ctx.Ts r y - ctx.Ts τ y) < ε ^ 2 / 2 := by
      calc 2 * inner ℝ (ctx.Ts r u - ctx.Ts τ u) (ctx.Ts r y - ctx.Ts τ y)
          ≤ 2 * (‖ctx.Ts r u - ctx.Ts τ u‖ * ‖ctx.Ts r y - ctx.Ts τ y‖) := by
            linarith [real_inner_le_norm (ctx.Ts r u - ctx.Ts τ u) (ctx.Ts r y - ctx.Ts τ y)]
        _ ≤ 2 * (‖ctx.Ts r u - ctx.Ts τ u‖ * (2 * (‖y‖ + 1))) := by
            have := mul_le_mul_of_nonneg_left hy_bd (norm_nonneg (ctx.Ts r u - ctx.Ts τ u))
            linarith
        _ < 2 * ((ε ^ 2 / (8 * (‖y‖ + 1))) * (2 * (‖y‖ + 1))) := by
            have := mul_lt_mul_of_pos_right hu2 (by positivity : 0 < 2 * (‖y‖ + 1))
            linarith
        _ = ε ^ 2 / 2 := by field_simp; ring
    have hsq_lt : ‖ctx.Radjfv (ctx.Ts r k) - ctx.Radjfv (ctx.Ts τ k)‖ ^ 2 < ε ^ 2 := by
      nlinarith [norm_nonneg (ctx.Ts r u - ctx.Ts τ u)]
    nlinarith [norm_nonneg (ctx.Radjfv (ctx.Ts r k) - ctx.Radjfv (ctx.Ts τ k))]
  let w : ctx.FV := s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.Radjfv (ctx.Ts τ k)
  have hint_FV : IntervalIntegrable (fun τ : ℝ => ctx.Radjfv (ctx.Ts τ k)) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
    exact hcont_FV.integrableOn_Icc
  have hw_val : (w.val : H) = s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.Ts τ u := by
    change FormVec.inclCLM w = _
    simp only [w, map_smul]
    congr 1
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm FormVec.inclCLM hint_FV]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le hs.le] at hτ
    change ((ctx.Radjfv (ctx.Ts τ k)).val : H) = ctx.Ts τ u
    rw [ctx.Radjfv_val, hcomm_τ τ hτ.1]
  let φw : ctx.FV →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun z => inner ℝ z w - inner ℝ (z.val : H) (w.val : H)
          map_add' := fun a b => by
            simp only [inner_add_left, FormVec.val_add, Submodule.coe_add]; ring
          map_smul' := fun c a => by
            simp only [inner_smul_left, FormVec.val_smul, Submodule.coe_smul,
              starRingEnd_apply, star_trivial, smul_eq_mul, RingHom.id_apply]; ring }
      cont := ((innerSL ℝ).flip w).continuous.sub
        (((innerSL ℝ).flip (w.val : H)).continuous.comp FormVec.inclCLM.continuous) }
  have hφw_eq : ∀ z : ctx.FV, φw z = symmForm ctx.F ctx.E z.val w.val := fun z => by
    change inner ℝ z w - inner ℝ (z.val : H) (w.val : H) =
      ctx.E z.val w.val + ctx.E w.val z.val
    rw [FormVec.inner_eq]
    ring
  have hφw_w : φw w = 2 * ctx.E w.val w.val := by
    rw [hφw_eq]; change ctx.E w.val w.val + ctx.E w.val w.val = _; ring
  have hsymm_symm : ∀ a b : ctx.F, symmForm ctx.F ctx.E a b = symmForm ctx.F ctx.E b a :=
    fun a b => by change ctx.E a b + ctx.E b a = ctx.E b a + ctx.E a b; ring
  have hsymm_nn : ∀ a : ctx.F, 0 ≤ symmForm ctx.F ctx.E a a := fun a => by
    change 0 ≤ ctx.E a a + ctx.E a a; linarith [ctx.hnonneg a]
  have hE_int : 2 * ctx.E w.val w.val =
      s⁻¹ * ∫ τ in (0 : ℝ)..s, symmForm ctx.F ctx.E (ctx.Radjfv (ctx.Ts τ k)).val w.val := by
    rw [← hφw_w]
    dsimp only [w]
    rw [map_smul, smul_eq_mul, ← ContinuousLinearMap.intervalIntegral_comp_comm φw hint_FV]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => hφw_eq _
  have hE_c : ContinuousOn (fun τ : ℝ =>
      2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val) (Set.Icc 0 s) := by
    have : (fun τ : ℝ => 2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val) =
        (fun τ : ℝ => ‖ctx.Radjfv (ctx.Ts τ k)‖ ^ 2 -
          ‖((ctx.Radjfv (ctx.Ts τ k)).val : H)‖ ^ 2) := by
      ext τ; rw [FormVec.norm_sq_eq]; ring
    rw [this]
    exact (hcont_FV.norm.pow 2).sub
      ((FormVec.inclCLM.continuous.comp_continuousOn hcont_FV).norm.pow 2)
  have h2E_le : 2 * ctx.E w.val w.val ≤ inner ℝ (ctx.L_op s (ctx.R_adj k)) (ctx.R_adj k) := by
    rw [ctx.energy_core k hs]
    have hle_int : ∫ τ in (0 : ℝ)..s, symmForm ctx.F ctx.E (ctx.Radjfv (ctx.Ts τ k)).val w.val ≤
        ∫ τ in (0 : ℝ)..s,
          ((2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val +
            2 * ctx.E w.val w.val) / 2) := by
      refine intervalIntegral.integral_mono_on hs.le ?_ ?_ fun τ _ => ?_
      · have h1 : ContinuousOn (fun τ : ℝ =>
            symmForm ctx.F ctx.E (ctx.Radjfv (ctx.Ts τ k)).val w.val) (Set.Icc 0 s) :=
          (φw.continuous.comp_continuousOn hcont_FV).congr (fun τ _ => (hφw_eq _).symm)
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
        exact h1.integrableOn_Icc
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
        exact ((hE_c.add continuousOn_const).div_const 2).integrableOn_Icc
      · have hcs := semidef_cauchy_schwarz (symmForm ctx.F ctx.E) hsymm_symm hsymm_nn
          (ctx.Radjfv (ctx.Ts τ k)).val w.val
        have h1 : symmForm ctx.F ctx.E (ctx.Radjfv (ctx.Ts τ k)).val
            (ctx.Radjfv (ctx.Ts τ k)).val =
            2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val := by
          change ctx.E _ _ + ctx.E _ _ = _; ring
        have h2 : symmForm ctx.F ctx.E w.val w.val = 2 * ctx.E w.val w.val := by
          change ctx.E _ _ + ctx.E _ _ = _; ring
        rw [h1, h2] at hcs
        have h3 : 0 ≤ (Real.sqrt
            (2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val) -
            Real.sqrt (2 * ctx.E w.val w.val)) ^ 2 := sq_nonneg _
        have h4 : Real.sqrt
            (2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val) ^ 2 =
            2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val :=
          Real.sq_sqrt (by linarith [ctx.hnonneg (ctx.Radjfv (ctx.Ts τ k)).val])
        have h5 : Real.sqrt (2 * ctx.E w.val w.val) ^ 2 = 2 * ctx.E w.val w.val :=
          Real.sq_sqrt (by linarith [ctx.hnonneg w.val])
        nlinarith
    have hE_int' : IntervalIntegrable (fun τ : ℝ =>
        2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
      exact hE_c.integrableOn_Icc
    have hsplit : ∫ τ in (0 : ℝ)..s,
        ((2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val +
          2 * ctx.E w.val w.val) / 2) =
        (∫ τ in (0 : ℝ)..s,
          2 * ctx.E (ctx.Radjfv (ctx.Ts τ k)).val (ctx.Radjfv (ctx.Ts τ k)).val) / 2 +
        s * (2 * ctx.E w.val w.val) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hE_int'
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, add_div]
    rw [hsplit] at hle_int
    have hmul := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hs.le)
    rw [← hE_int] at hmul
    have hcancel : s⁻¹ * (s * (2 * ctx.E w.val w.val) / 2) = (2 * ctx.E w.val w.val) / 2 := by
      have hsne : s ≠ 0 := ne_of_gt hs
      field_simp [hsne]
    rw [mul_add, hcancel] at hmul
    linarith
  exact ⟨w, hw_val, h2E_le⟩

-- Step 5: Extend Jensen lower bound from core `R_adj` to ALL `u : H` via Hahn-Banach + Riesz

private lemma jensen_all (ctx : FormCtx H) (u : H) {s : ℝ} (hs : 0 < s) :
    ∃ w : ctx.FV,
      (w.val : H) = s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.Ts τ u ∧
      2 * ctx.E w.val w.val ≤ inner ℝ (ctx.L_op s u) u := by
  let y : H := s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.Ts τ u
  have hseq : ∀ m : ℕ, ∃ k : H, dist (ctx.R_adj k) u < (1 : ℝ) / ((m : ℝ) + 1) := fun m => by
    obtain ⟨_, hdist, ⟨k, rfl⟩⟩ :=
      Metric.dense_iff.mp ctx.Radj_dense_H u (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨k, Metric.mem_ball.mp hdist⟩
  choose km hkm using hseq
  have hkm_tend : Tendsto (fun m : ℕ => ctx.R_adj (km m)) atTop (nhds u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm => lt_trans (hkm m) ?_⟩
    have hm_gt : 1 / ε < (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hm_gt
    linarith
  choose wm hwm_val hwm_E using fun m => ctx.jensen_core (km m) hs
  have hwm_tend_H : Tendsto (fun m : ℕ => ((wm m).val : H)) atTop (nhds y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hkm_tend ε hε
    refine ⟨N, fun m hm => ?_⟩
    rw [hwm_val m, dist_eq_norm]
    dsimp only [y]
    rw [← smul_sub, ← intervalIntegral.integral_sub
      (((semigroup_continuousOn ctx.hTs (ctx.R_adj (km m))).mono (fun τ hτ => by
        rw [Set.uIcc_of_le hs.le] at hτ; exact hτ.1)).intervalIntegrable)
      (((semigroup_continuousOn ctx.hTs u).mono (fun τ hτ => by
        rw [Set.uIcc_of_le hs.le] at hτ; exact hτ.1)).intervalIntegrable),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have hint : ‖∫ τ in (0 : ℝ)..s, (ctx.Ts τ (ctx.R_adj (km m)) - ctx.Ts τ u)‖ ≤
        s * ‖ctx.R_adj (km m) - u‖ := by
      calc ‖∫ τ in (0 : ℝ)..s, (ctx.Ts τ (ctx.R_adj (km m)) - ctx.Ts τ u)‖
          ≤ ∫ τ in (0 : ℝ)..s, ‖ctx.Ts τ (ctx.R_adj (km m)) - ctx.Ts τ u‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs.le
        _ ≤ ∫ _ in (0 : ℝ)..s, ‖ctx.R_adj (km m) - u‖ := by
          refine intervalIntegral.integral_mono_on hs.le ?_ intervalIntegrable_const fun τ hτ => ?_
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
            exact ((((semigroup_continuousOn ctx.hTs (ctx.R_adj (km m))).mono
              (fun r hr => hr.1)).sub
              ((semigroup_continuousOn ctx.hTs u).mono (fun r hr => hr.1))).norm).integrableOn_Icc
          · rw [← map_sub]
            exact semigroup_norm_apply_le ctx.hTs hτ.1 _
        _ = s * ‖ctx.R_adj (km m) - u‖ := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc s⁻¹ * ‖∫ τ in (0 : ℝ)..s, (ctx.Ts τ (ctx.R_adj (km m)) - ctx.Ts τ u)‖
        ≤ s⁻¹ * (s * ‖ctx.R_adj (km m) - u‖) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hs.le)
      _ = ‖ctx.R_adj (km m) - u‖ := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
      _ < ε := by simpa [dist_eq_norm] using hN m hm
  let M : ℝ := Real.sqrt (‖y‖ ^ 2 + inner ℝ (ctx.L_op s u) u)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hbound_g : ∀ g : H, |inner ℝ y g| ≤ M * ‖ctx.Rsfv g‖ := by
    intro g
    have hLHS : Tendsto (fun m : ℕ => |inner ℝ ((wm m).val : H) g|) atTop (nhds |inner ℝ y g|) :=
      (hwm_tend_H.inner tendsto_const_nhds).abs
    have hRHS_sq : Tendsto (fun m : ℕ => ‖((wm m).val : H)‖ ^ 2 +
        inner ℝ (ctx.L_op s (ctx.R_adj (km m))) (ctx.R_adj (km m))) atTop
        (nhds (‖y‖ ^ 2 + inner ℝ (ctx.L_op s u) u)) :=
      (hwm_tend_H.norm.pow 2).add
        ((((ctx.L_op s).continuous.tendsto u).comp hkm_tend).inner hkm_tend)
    have hRHS : Tendsto (fun m : ℕ =>
        Real.sqrt (‖((wm m).val : H)‖ ^ 2 +
          inner ℝ (ctx.L_op s (ctx.R_adj (km m))) (ctx.R_adj (km m))) *
          ‖ctx.Rsfv g‖) atTop (nhds (M * ‖ctx.Rsfv g‖)) :=
      hRHS_sq.sqrt.mul tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun m => ?_)
    dsimp only
    have h1 : inner ℝ ((wm m).val : H) g = inner ℝ (wm m) (ctx.Rsfv g) := by
      rw [real_inner_comm g ((wm m).val : H), real_inner_comm (ctx.Rsfv g) (wm m)]
      exact (ctx.Rs_inner g (wm m)).symm
    rw [h1]
    have h2 : |inner ℝ (wm m) (ctx.Rsfv g)| ≤ ‖wm m‖ * ‖ctx.Rsfv g‖ := abs_real_inner_le_norm _ _
    have h3 : ‖wm m‖ ≤ Real.sqrt (‖((wm m).val : H)‖ ^ 2 +
        inner ℝ (ctx.L_op s (ctx.R_adj (km m))) (ctx.R_adj (km m))) := by
      rw [Real.le_sqrt (norm_nonneg _) (add_nonneg (sq_nonneg _) (ctx.L_nonneg hs _)),
        FormVec.norm_sq_eq]
      linarith [hwm_E m]
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  let S_sub : Submodule ℝ ctx.FV :=
    { carrier := Set.range ctx.Rsfv
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, FormVec.val_inj (Subtype.ext (map_add ctx.R_star a b))⟩
      zero_mem' := ⟨0, FormVec.val_inj (Subtype.ext (map_zero ctx.R_star))⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        exact ⟨c • a, FormVec.val_inj (Subtype.ext (map_smul ctx.R_star c a))⟩ }
  have hRs_inj : Function.Injective ctx.Rsfv := by
    intro a b hab
    have h1 : ∀ z : ctx.FV, inner ℝ a (z.val : H) = inner ℝ b (z.val : H) := fun z => by
      rw [← ctx.Rs_inner a z, ← ctx.Rs_inner b z, hab]
    have hsub : ∀ f : ctx.F, inner ℝ (a - b) (f : H) = 0 := fun f => by
      rw [inner_sub_left, h1 ⟨f⟩, sub_self]
    by_contra hne
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨f, hdist, hfF⟩ := Metric.dense_iff.mp ctx.hF_dense (a - b) (‖a - b‖ / 2)
      (half_pos (norm_pos_iff.mpr hab_ne))
    have h2 : ‖a - b‖ ^ 2 = inner ℝ (a - b) ((a - b) - f) := by
      rw [inner_sub_right, hsub ⟨f, hfF⟩, sub_zero, real_inner_self_eq_norm_sq]
    have h3 : inner ℝ (a - b) ((a - b) - f) ≤ ‖a - b‖ * ‖(a - b) - f‖ := real_inner_le_norm _ _
    have h4 : ‖(a - b) - f‖ < ‖a - b‖ / 2 := by
      rw [norm_sub_rev]
      simpa [dist_eq_norm] using Metric.mem_ball.mp hdist
    nlinarith [norm_pos_iff.mpr hab_ne]
  let φ_sub : S_sub →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v => inner ℝ y (Classical.choose v.2)
        map_add' := fun v w => by
          have hv := Classical.choose_spec v.2
          have hw := Classical.choose_spec w.2
          have hvw := Classical.choose_spec (v + w).2
          have heq : Classical.choose (v + w).2 = Classical.choose v.2 + Classical.choose w.2 := by
            apply hRs_inj
            have hadd : ctx.Rsfv (Classical.choose v.2 + Classical.choose w.2) =
                ctx.Rsfv (Classical.choose v.2) + ctx.Rsfv (Classical.choose w.2) :=
              FormVec.val_inj (Subtype.ext (map_add ctx.R_star _ _))
            rw [hadd, hv, hw, hvw]
            rfl
          rw [heq, inner_add_right]
        map_smul' := fun c v => by
          have hv := Classical.choose_spec v.2
          have hcv := Classical.choose_spec (c • v).2
          have heq : Classical.choose (c • v).2 = c • Classical.choose v.2 := by
            apply hRs_inj
            have hsm : ctx.Rsfv (c • Classical.choose v.2) = c • ctx.Rsfv (Classical.choose v.2) :=
              FormVec.val_inj (Subtype.ext (map_smul ctx.R_star _ _))
            rw [hsm, hv, hcv]
            rfl
          rw [heq, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      M
      (fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        have hv := Classical.choose_spec v.2
        have := hbound_g (Classical.choose v.2)
        rwa [hv] at this)
  have hφ_sub_norm : ‖φ_sub‖ ≤ M := LinearMap.mkContinuous_norm_le _ hM_nn _
  obtain ⟨φ_ext, hφ_ext_eq, hφ_ext_norm⟩ := exists_extension_norm_eq S_sub φ_sub
  let w_star : ctx.FV := (InnerProductSpace.toDual ℝ ctx.FV).symm φ_ext
  have hw_star_inner : ∀ z : ctx.FV, inner ℝ w_star z = φ_ext z := fun z => by
    simp [w_star]
  have hw_star_val : (w_star.val : H) = y := by
    refine ext_inner_right ℝ fun g => ?_
    rw [real_inner_comm g (w_star.val : H), ← ctx.Rs_inner g w_star,
      real_inner_comm w_star (ctx.Rsfv g), hw_star_inner (ctx.Rsfv g)]
    have hmem : ctx.Rsfv g ∈ S_sub := ⟨g, rfl⟩
    rw [hφ_ext_eq ⟨ctx.Rsfv g, hmem⟩]
    change inner ℝ y (Classical.choose hmem) = inner ℝ y g
    rw [hRs_inj (Classical.choose_spec hmem)]
  have hw_star_norm : ‖w_star‖ ≤ M := by
    have h1 : ‖w_star‖ = ‖φ_ext‖ :=
      (InnerProductSpace.toDual ℝ ctx.FV).symm.norm_map φ_ext
    rw [h1, hφ_ext_norm]
    exact hφ_sub_norm
  have hw_star_E : 2 * ctx.E w_star.val w_star.val ≤ inner ℝ (ctx.L_op s u) u := by
    have hsq : ‖w_star‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_star_norm 2
    rw [FormVec.norm_sq_eq, hw_star_val] at hsq
    have hMsq : M ^ 2 = ‖y‖ ^ 2 + inner ℝ (ctx.L_op s u) u :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (ctx.L_nonneg hs u))
    linarith
  exact ⟨w_star, hw_star_val, hw_star_E⟩

-- Step 6: Strong resolvent convergence `R_s s h → R_star h` as `s → 0⁺`

private lemma inner_avg_swap (ctx : FormCtx H) {s : ℝ} (hs : 0 < s) (u z : H) :
    inner ℝ z (s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.Ts τ u) =
      inner ℝ u (s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ z) := by
  rw [inner_smul_right, inner_smul_right]
  congr 1
  have hint_Ts : IntervalIntegrable (fun τ : ℝ => ctx.Ts τ u) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
    exact ((semigroup_continuousOn ctx.hTs u).mono (fun r hr => hr.1)).integrableOn_Icc
  have hint_T : IntervalIntegrable (fun τ : ℝ => ctx.T τ z) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
    exact ((semigroup_continuousOn ctx.hT z).mono (fun r hr => hr.1)).integrableOn_Icc
  change (innerSL ℝ z) (∫ τ in (0 : ℝ)..s, ctx.Ts τ u) =
    (innerSL ℝ u) (∫ τ in (0 : ℝ)..s, ctx.T τ z)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ z) hint_Ts,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ u) hint_T]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  change inner ℝ z (ctx.Ts τ u) = inner ℝ u (ctx.T τ z)
  rw [real_inner_comm (ctx.Ts τ u) z]
  exact ContinuousLinearMap.adjoint_inner_left (ctx.T τ) z u

private lemma w_tendsto_FV (ctx : FormCtx H) (h : H) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ →
      ∀ w : ctx.FV,
        (w.val : H) = s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.Ts τ (ctx.R_s s h) →
        2 * ctx.E w.val w.val ≤ inner ℝ (ctx.L_op s (ctx.R_s s h)) (ctx.R_s s h) →
        ‖w - ctx.Rsfv h‖ ^ 2 < ε := by
  let u_star : ctx.FV := ctx.Rsfv h
  obtain ⟨_, hvk, ⟨k, rfl⟩⟩ :=
    Metric.dense_iff.mp ctx.Radjfv_dense u_star (Real.sqrt (ε / 4))
      (Real.sqrt_pos.mpr (by positivity))
  let v : ctx.FV := ctx.Radjfv k
  have hv_sq : ‖v - u_star‖ ^ 2 < ε / 4 := by
    have hd : ‖v - u_star‖ < Real.sqrt (ε / 4) := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hvk
    have := mul_self_lt_mul_self (norm_nonneg _) hd
    rwa [← sq, Real.mul_self_sqrt (by positivity)] at this
  obtain ⟨δ₁, hδ₁, hL_close⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (ctx.L_tendsto_core k) (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, havg_close⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (avg_tendsto ctx.hT h)
      (ε / (8 * (‖h‖ + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hsd w hw_val hw_E => ?_⟩
  let u_s : H := ctx.R_s s h
  have hu_sq : ‖u_star‖ ^ 2 = inner ℝ h (ctx.R_star h) := by
    rw [← real_inner_self_eq_norm_sq, ctx.Rs_inner h u_star]; rfl
  have hvar_w : ‖w - u_star‖ ^ 2 =
      ‖(w.val : H)‖ ^ 2 + 2 * ctx.E w.val w.val - 2 * inner ℝ h (w.val : H) +
        inner ℝ h (ctx.R_star h) := by
    rw [norm_sub_sq_real, FormVec.norm_sq_eq, hu_sq, real_inner_comm u_star w, ctx.Rs_inner h w]
  have hvar_v : ‖v - u_star‖ ^ 2 =
      ‖(v.val : H)‖ ^ 2 + 2 * ctx.E v.val v.val - 2 * inner ℝ h (v.val : H) +
        inner ℝ h (ctx.R_star h) := by
    rw [norm_sub_sq_real, FormVec.norm_sq_eq, hu_sq, real_inner_comm u_star v, ctx.Rs_inner h v]
  have hw_norm_le : ‖(w.val : H)‖ ≤ ‖u_s‖ := by
    rw [hw_val, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have hint : ‖∫ τ in (0 : ℝ)..s, ctx.Ts τ u_s‖ ≤ s * ‖u_s‖ := by
      calc ‖∫ τ in (0 : ℝ)..s, ctx.Ts τ u_s‖
          ≤ ∫ τ in (0 : ℝ)..s, ‖ctx.Ts τ u_s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs.le
        _ ≤ ∫ _ in (0 : ℝ)..s, ‖u_s‖ := by
          refine intervalIntegral.integral_mono_on hs.le ?_ intervalIntegrable_const fun τ hτ =>
            semigroup_norm_apply_le ctx.hTs hτ.1 u_s
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.le]
          exact ((semigroup_continuousOn ctx.hTs u_s).mono (fun r hr => hr.1)).norm.integrableOn_Icc
        _ = s * ‖u_s‖ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc s⁻¹ * ‖∫ τ in (0 : ℝ)..s, ctx.Ts τ u_s‖
        ≤ s⁻¹ * (s * ‖u_s‖) := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hs.le)
      _ = ‖u_s‖ := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hs), one_mul]
  have hJs_min : ‖u_s‖ ^ 2 + inner ℝ (ctx.L_op s u_s) u_s - 2 * inner ℝ h u_s ≤
      ‖(v.val : H)‖ ^ 2 + inner ℝ (ctx.L_op s (v.val : H)) (v.val : H) -
        2 * inner ℝ h (v.val : H) := by
    have hdiff_nn : 0 ≤ ‖(v.val : H) - u_s‖ ^ 2 +
        inner ℝ (ctx.L_op s ((v.val : H) - u_s)) ((v.val : H) - u_s) :=
      add_nonneg (sq_nonneg _) (ctx.L_nonneg hs _)
    have hu_eq : u_s + ctx.L_op s u_s = h := ctx.Rs_eq_id hs h
    have hL_exp : inner ℝ (ctx.L_op s ((v.val : H) - u_s)) ((v.val : H) - u_s) =
        inner ℝ (ctx.L_op s (v.val : H)) (v.val : H) - 2 * inner ℝ (ctx.L_op s u_s) (v.val : H) +
          inner ℝ (ctx.L_op s u_s) u_s := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        ctx.L_sa s (v.val : H) u_s, real_inner_comm (ctx.L_op s u_s) (v.val : H)]
      ring
    have hnorm_exp : ‖(v.val : H) - u_s‖ ^ 2 =
        ‖(v.val : H)‖ ^ 2 - 2 * inner ℝ u_s (v.val : H) + ‖u_s‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm u_s (v.val : H)]
    have hinner_h : inner ℝ u_s (v.val : H) + inner ℝ (ctx.L_op s u_s) (v.val : H) =
        inner ℝ h (v.val : H) := by
      rw [← inner_add_left, hu_eq]
    have hinner_hu : ‖u_s‖ ^ 2 + inner ℝ (ctx.L_op s u_s) u_s = inner ℝ h u_s := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_left, hu_eq]
    linarith
  have hinner_diff : |inner ℝ h (u_s - (w.val : H))| < ε / 8 := by
    have hswap : inner ℝ h (w.val : H) =
        inner ℝ u_s (s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h) := by
      rw [hw_val]; exact ctx.inner_avg_swap hs u_s h
    rw [inner_sub_right, hswap, real_inner_comm u_s h, ← inner_sub_right]
    have hcs : |inner ℝ u_s (h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h)| ≤
        ‖u_s‖ * ‖h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h‖ := abs_real_inner_le_norm _ _
    have hus_le : ‖u_s‖ ≤ ‖h‖ := ctx.Rs_norm hs h
    have hsd2 : dist s 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs]
      exact lt_of_lt_of_le hsd (min_le_right _ _)
    have havg_lt : ‖h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h‖ < ε / (8 * (‖h‖ + 1)) := by
      rw [norm_sub_rev]
      simpa [dist_eq_norm] using havg_close hs hsd2
    calc |inner ℝ u_s (h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h)|
        ≤ ‖h‖ * ‖h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h‖ :=
          hcs.trans (mul_le_mul_of_nonneg_right hus_le (norm_nonneg _))
      _ ≤ (‖h‖ + 1) * ‖h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h‖ := by
          nlinarith [norm_nonneg (h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h)]
      _ < (‖h‖ + 1) * (ε / (8 * (‖h‖ + 1))) :=
          mul_lt_mul_of_pos_left havg_lt (by positivity)
      _ = ε / 8 := by field_simp
  have hsd1 : dist s 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact lt_of_lt_of_le hsd (min_le_left _ _)
  have hL_lt : inner ℝ (ctx.L_op s (v.val : H)) (v.val : H) - 2 * ctx.E v.val v.val < ε / 4 := by
    have := hL_close hs hsd1
    rw [Real.dist_eq, abs_lt] at this
    simpa [v, ctx.Radjfv_val k] using this.2
  have hsq_le : ‖(w.val : H)‖ ^ 2 ≤ ‖u_s‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm_le 2
  have hdiff_2 : 2 * inner ℝ h u_s - 2 * inner ℝ h (w.val : H) < ε / 4 := by
    have : inner ℝ h u_s - inner ℝ h (w.val : H) = inner ℝ h (u_s - (w.val : H)) :=
      (inner_sub_right _ _ _).symm
    have := (abs_lt.mp hinner_diff).2
    linarith
  linarith

private lemma E_diff_lt_of_FV_close (ctx : FormCtx H) (h : H) {ε η : ℝ}
    (hη_pos : 0 < η) (hη1 : η ≤ ε ^ 2 / 16)
    (hη2 : η ≤ ε ^ 2 / (16 * (‖h‖ + ‖ctx.R_star h‖ + 1)))
    {w : ctx.FV}
    (hw_sq : ‖w - ctx.Rsfv h‖ ^ 2 < min η (η ^ 2 / (16 * (‖ctx.Rsfv h‖ + 1) ^ 2))) :
    2 * ctx.E (ctx.Rsfv h).val (ctx.Rsfv h).val - 2 * ctx.E w.val w.val < ε ^ 2 / 4 := by
  let u_star : ctx.FV := ctx.Rsfv h
  have hw_norm_lt : ‖w - u_star‖ < η / (4 * (‖u_star‖ + 1)) := by
    have h1 : ‖w - u_star‖ ^ 2 < (η / (4 * (‖u_star‖ + 1))) ^ 2 := by
      calc ‖w - u_star‖ ^ 2 < min η (η ^ 2 / (16 * (‖u_star‖ + 1) ^ 2)) := hw_sq
        _ ≤ η ^ 2 / (16 * (‖u_star‖ + 1) ^ 2) := min_le_right _ _
        _ = (η / (4 * (‖u_star‖ + 1))) ^ 2 := by rw [div_pow, mul_pow]; norm_num
    have hpos : 0 < η / (4 * (‖u_star‖ + 1)) := by positivity
    nlinarith [norm_nonneg (w - u_star), hpos]
  have hw_H_lt : ‖(w.val : H) - ctx.R_star h‖ < η := by
    have h1 : ‖(w.val : H) - ctx.R_star h‖ ≤ ‖w - u_star‖ := FormVec.norm_H_le (w - u_star)
    have h3 : η / (4 * (‖u_star‖ + 1)) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg u_star, hη_pos]
    linarith
  have hdiff_F : ‖u_star‖ ^ 2 - ‖w‖ ^ 2 ≤ 2 * ‖u_star‖ * ‖w - u_star‖ := by
    by_cases hle : ‖u_star‖ ≤ ‖w‖
    · have hsq : ‖u_star‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hrhs : 0 ≤ 2 * ‖u_star‖ * ‖w - u_star‖ := by positivity
      linarith
    · push Not at hle
      have htri : ‖u_star‖ ≤ ‖w‖ + ‖w - u_star‖ := by
        have := norm_add_le w (u_star - w)
        rw [add_sub_cancel, norm_sub_rev] at this
        exact this
      have hsub : ‖u_star‖ - ‖w‖ ≤ ‖w - u_star‖ := by linarith
      nlinarith [norm_nonneg u_star, norm_nonneg w, norm_nonneg (w - u_star), hle, hsub]
  have hdiff_F_lt : ‖u_star‖ ^ 2 - ‖w‖ ^ 2 < ε ^ 2 / 16 := by
    have h1 : 2 * ‖u_star‖ * ‖w - u_star‖ < η / 2 := by
      calc 2 * ‖u_star‖ * ‖w - u_star‖
          ≤ 2 * (‖u_star‖ + 1) * ‖w - u_star‖ := by nlinarith [norm_nonneg (w - u_star)]
        _ < 2 * (‖u_star‖ + 1) * (η / (4 * (‖u_star‖ + 1))) :=
            mul_lt_mul_of_pos_left hw_norm_lt (by positivity)
        _ = η / 2 := by field_simp; ring
    linarith
  have hdiff_H : ‖(w.val : H)‖ ^ 2 - ‖ctx.R_star h‖ ^ 2 < 3 * ε ^ 2 / 16 := by
    have htri : ‖(w.val : H)‖ ≤ ‖ctx.R_star h‖ + ‖(w.val : H) - ctx.R_star h‖ := by
      have := norm_add_le (ctx.R_star h) ((w.val : H) - ctx.R_star h)
      rwa [add_sub_cancel] at this
    have h1 : ‖(w.val : H)‖ ^ 2 - ‖ctx.R_star h‖ ^ 2 ≤
        2 * ‖ctx.R_star h‖ * ‖(w.val : H) - ctx.R_star h‖ +
          ‖(w.val : H) - ctx.R_star h‖ ^ 2 := by
      nlinarith [norm_nonneg (w.val : H), norm_nonneg (ctx.R_star h),
        norm_nonneg ((w.val : H) - ctx.R_star h)]
    have h2 : 2 * ‖ctx.R_star h‖ * ‖(w.val : H) - ctx.R_star h‖ < ε ^ 2 / 8 := by
      have hle_c : 2 * ‖ctx.R_star h‖ ≤ 2 * (‖h‖ + ‖ctx.R_star h‖ + 1) := by
        linarith [norm_nonneg h]
      calc 2 * ‖ctx.R_star h‖ * ‖(w.val : H) - ctx.R_star h‖
          ≤ 2 * (‖h‖ + ‖ctx.R_star h‖ + 1) * ‖(w.val : H) - ctx.R_star h‖ :=
            mul_le_mul_of_nonneg_right hle_c (norm_nonneg _)
        _ < 2 * (‖h‖ + ‖ctx.R_star h‖ + 1) * η :=
            mul_lt_mul_of_pos_left hw_H_lt (by positivity)
        _ ≤ 2 * (‖h‖ + ‖ctx.R_star h‖ + 1) * (ε ^ 2 / (16 * (‖h‖ + ‖ctx.R_star h‖ + 1))) :=
            mul_le_mul_of_nonneg_left hη2 (by positivity)
        _ = ε ^ 2 / 8 := by field_simp; ring
    have h3 : ‖(w.val : H) - ctx.R_star h‖ ^ 2 < ε ^ 2 / 16 := by
      calc ‖(w.val : H) - ctx.R_star h‖ ^ 2 ≤ ‖w - u_star‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (FormVec.norm_H_le (w - u_star)) 2
        _ < min η (η ^ 2 / (16 * (‖u_star‖ + 1) ^ 2)) := hw_sq
        _ ≤ η := min_le_left _ _
        _ ≤ ε ^ 2 / 16 := hη1
    linarith
  have heq1 := FormVec.norm_sq_eq u_star
  have heq2 := FormVec.norm_sq_eq w
  change ‖u_star‖ ^ 2 = ‖ctx.R_star h‖ ^ 2 + 2 * ctx.E u_star.val u_star.val at heq1
  linarith

private lemma Rs_tendsto (ctx : FormCtx H) (h : H) :
    Tendsto (fun s : ℝ => ctx.R_s s h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ctx.R_star h)) := by
  let u_star : ctx.FV := ctx.Rsfv h
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let η : ℝ := min (ε ^ 2 / 16) (ε ^ 2 / (16 * (‖h‖ + ‖ctx.R_star h‖ + 1)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  let η_fv : ℝ := min η (η ^ 2 / (16 * (‖u_star‖ + 1) ^ 2))
  obtain ⟨δ₁, hδ₁, hw_close⟩ := ctx.w_tendsto_FV h η_fv (lt_min hη_pos (by positivity))
  obtain ⟨δ₂, hδ₂, havg_h⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (avg_tendsto ctx.hT h)
      (ε ^ 2 / (16 * (‖h‖ + 1))) (by positivity)
  obtain ⟨δ₃, hδ₃, havg_u⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (avg_tendsto ctx.hT (ctx.R_star h))
      (ε ^ 2 / (16 * (‖h‖ + 1))) (by positivity)
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun s hs hsd => ?_⟩
  have hs_lt : s < min δ₁ (min δ₂ δ₃) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hsd
    exact hsd
  have hs1 : s < δ₁ := lt_of_lt_of_le hs_lt (min_le_left _ _)
  have hs2 : s < δ₂ := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : s < δ₃ := lt_of_lt_of_le hs_lt ((min_le_right _ _).trans (min_le_right _ _))
  let u_s := ctx.R_s s h
  obtain ⟨w, hw_val, hw_E⟩ := ctx.jensen_all u_s hs
  have hw_sq : ‖w - u_star‖ ^ 2 < η_fv := hw_close s hs hs1 w hw_val hw_E
  have hw_H_lt : ‖(w.val : H) - ctx.R_star h‖ < η := by
    have h1 : ‖w - u_star‖ ^ 2 < (η / (4 * (‖u_star‖ + 1))) ^ 2 := by
      calc ‖w - u_star‖ ^ 2 < η_fv := hw_sq
        _ ≤ η ^ 2 / (16 * (‖u_star‖ + 1) ^ 2) := min_le_right _ _
        _ = (η / (4 * (‖u_star‖ + 1))) ^ 2 := by rw [div_pow, mul_pow]; norm_num
    have hpos : 0 < η / (4 * (‖u_star‖ + 1)) := by positivity
    have hnorm : ‖w - u_star‖ < η / (4 * (‖u_star‖ + 1)) := by
      nlinarith [norm_nonneg (w - u_star), hpos]
    have h3 : η / (4 * (‖u_star‖ + 1)) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg u_star, hη_pos]
    exact lt_of_le_of_lt (FormVec.norm_H_le (w - u_star)) (lt_of_lt_of_le hnorm h3)
  have hinner_swap : ∀ z : H, inner ℝ z u_s - inner ℝ z (w.val : H) =
      inner ℝ u_s (z - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ z) := fun z => by
    rw [hw_val, ctx.inner_avg_swap hs u_s z, real_inner_comm u_s z, ← inner_sub_right]
  have hu_energy : ‖u_s‖ ^ 2 + 2 * ctx.E w.val w.val ≤ inner ℝ h u_s := by
    have h1 : ‖u_s‖ ^ 2 + inner ℝ (ctx.L_op s u_s) u_s = inner ℝ h u_s := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_left, ctx.Rs_eq_id hs h]
    linarith
  have hustar_energy : ‖ctx.R_star h‖ ^ 2 + 2 * ctx.E u_star.val u_star.val =
      inner ℝ h (ctx.R_star h) := by
    have h1 := ctx.Rs_inner h u_star
    rw [FormVec.inner_eq, real_inner_self_eq_norm_sq] at h1
    change ‖ctx.R_star h‖ ^ 2 + (ctx.E u_star.val u_star.val + ctx.E u_star.val u_star.val) =
      inner ℝ h (ctx.R_star h) at h1
    linarith
  have hus_le : ‖u_s‖ ≤ ‖h‖ + 1 := by linarith [ctx.Rs_norm hs h]
  have hp1a : |inner ℝ h u_s - inner ℝ h (w.val : H)| < ε ^ 2 / 16 := by
    rw [hinner_swap h]
    have hlt : ‖h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h‖ < ε ^ 2 / (16 * (‖h‖ + 1)) := by
      rw [norm_sub_rev]
      have hd : dist s 0 < δ₂ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hs2
      simpa [dist_eq_norm] using havg_h hs hd
    calc |inner ℝ u_s (h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h)|
        ≤ ‖u_s‖ * ‖h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖h‖ + 1) * ‖h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ h‖ :=
          mul_le_mul_of_nonneg_right hus_le (norm_nonneg _)
      _ < (‖h‖ + 1) * (ε ^ 2 / (16 * (‖h‖ + 1))) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε ^ 2 / 16 := by field_simp
  have hp1b : |inner ℝ h (w.val : H) - inner ℝ h (ctx.R_star h)| < ε ^ 2 / 16 := by
    rw [← inner_sub_right]
    have hle_c : ‖h‖ ≤ ‖h‖ + ‖ctx.R_star h‖ + 1 := by linarith [norm_nonneg (ctx.R_star h)]
    calc |inner ℝ h ((w.val : H) - ctx.R_star h)|
        ≤ ‖h‖ * ‖(w.val : H) - ctx.R_star h‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖h‖ + ‖ctx.R_star h‖ + 1) * ‖(w.val : H) - ctx.R_star h‖ :=
          mul_le_mul_of_nonneg_right hle_c (norm_nonneg _)
      _ < (‖h‖ + ‖ctx.R_star h‖ + 1) * η := mul_lt_mul_of_pos_left hw_H_lt (by positivity)
      _ ≤ (‖h‖ + ‖ctx.R_star h‖ + 1) * (ε ^ 2 / (16 * (‖h‖ + ‖ctx.R_star h‖ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε ^ 2 / 16 := by field_simp
  have hp2a : |inner ℝ (ctx.R_star h) u_s - inner ℝ (ctx.R_star h) (w.val : H)| < ε ^ 2 / 16 := by
    rw [hinner_swap (ctx.R_star h)]
    have hlt : ‖ctx.R_star h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ (ctx.R_star h)‖ <
        ε ^ 2 / (16 * (‖h‖ + 1)) := by
      rw [norm_sub_rev]
      have hd : dist s 0 < δ₃ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact hs3
      simpa [dist_eq_norm] using havg_u hs hd
    calc |inner ℝ u_s (ctx.R_star h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ (ctx.R_star h))|
        ≤ ‖u_s‖ * ‖ctx.R_star h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ (ctx.R_star h)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖h‖ + 1) * ‖ctx.R_star h - s⁻¹ • ∫ τ in (0 : ℝ)..s, ctx.T τ (ctx.R_star h)‖ :=
          mul_le_mul_of_nonneg_right hus_le (norm_nonneg _)
      _ < (‖h‖ + 1) * (ε ^ 2 / (16 * (‖h‖ + 1))) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε ^ 2 / 16 := by field_simp
  have hp2b : |inner ℝ (ctx.R_star h) (w.val : H) - ‖ctx.R_star h‖ ^ 2| < ε ^ 2 / 16 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_sub_right]
    have hle_c : ‖ctx.R_star h‖ ≤ ‖h‖ + ‖ctx.R_star h‖ + 1 := by linarith [norm_nonneg h]
    calc |inner ℝ (ctx.R_star h) ((w.val : H) - ctx.R_star h)|
        ≤ ‖ctx.R_star h‖ * ‖(w.val : H) - ctx.R_star h‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖h‖ + ‖ctx.R_star h‖ + 1) * ‖(w.val : H) - ctx.R_star h‖ :=
          mul_le_mul_of_nonneg_right hle_c (norm_nonneg _)
      _ < (‖h‖ + ‖ctx.R_star h‖ + 1) * η := mul_lt_mul_of_pos_left hw_H_lt (by positivity)
      _ ≤ (‖h‖ + ‖ctx.R_star h‖ + 1) * (ε ^ 2 / (16 * (‖h‖ + ‖ctx.R_star h‖ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε ^ 2 / 16 := by field_simp
  have hp3 : 2 * ctx.E u_star.val u_star.val - 2 * ctx.E w.val w.val < ε ^ 2 / 4 :=
    ctx.E_diff_lt_of_FV_close h hη_pos (min_le_left _ _) (min_le_right _ _) hw_sq
  rw [dist_eq_norm]
  have hsq_lt : ‖u_s - ctx.R_star h‖ ^ 2 < ε ^ 2 := by
    have h1 : ‖u_s - ctx.R_star h‖ ^ 2 =
        ‖u_s‖ ^ 2 - 2 * inner ℝ (ctx.R_star h) u_s + ‖ctx.R_star h‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm (ctx.R_star h) u_s]
    have ha1 := (abs_lt.mp hp1a).2
    have ha2 := (abs_lt.mp hp1b).2
    have hb1 := (abs_lt.mp hp2a).1
    have hb2 := (abs_lt.mp hp2b).1
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    linarith
  nlinarith [norm_nonneg (u_s - ctx.R_star h)]

-- Step 7: Duhamel convergence `exp (-t • L_op s) → Ttilde t` strongly on `H`

private lemma duhamel_ftc_bound (ctx : FormCtx H) {t s : ℝ} (ht_pos : 0 < t) (hs : 0 < s)
    (v : H) :
    ‖ctx.R_s s (ctx.Ttilde t (ctx.R_star v)) -
      NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_s s (ctx.R_star v))‖ ≤
      ∫ τ in (0 : ℝ)..t, ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖ := by
  let g : ℝ → H := fun τ =>
    NormedSpace.exp ((τ - t) • ctx.L_op s) (ctx.R_s s (ctx.Ttilde τ (ctx.R_star v)))
  let g' : ℝ → H := fun τ =>
    NormedSpace.exp ((τ - t) • ctx.L_op s)
      (ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v))
  have hd_Tt : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivWithinAt (fun r : ℝ => ctx.Ttilde r (ctx.R_star v))
        (ctx.Ttilde τ (ctx.R_star v - v)) (Set.Ici 0) τ :=
    fun τ hτ => semigroup_hasDerivWithinAt ctx.hTt (resolventOp_hasDerivWithinAt ctx.hTt v) hτ
  have hd_g : ∀ τ ∈ Set.Ioo (0 : ℝ) t, HasDerivAt g (g' τ) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((r - t) • ctx.L_op s))
        (NormedSpace.exp ((τ - t) • ctx.L_op s) * ctx.L_op s) τ :=
      hasDerivAt_comp_sub_const (f := fun r : ℝ => NormedSpace.exp (r • ctx.L_op s))
        (hasDerivAt_exp_smul_op (ctx.L_op s) (τ - t))
    have h2 : HasDerivAt (fun r : ℝ => ctx.R_s s (ctx.Ttilde r (ctx.R_star v)))
        (ctx.R_s s (ctx.Ttilde τ (ctx.R_star v - v))) τ := by
      have hmem : Set.Ici (0 : ℝ) ∈ nhds τ := Ici_mem_nhds hτ.1
      exact (ctx.R_s s).hasFDerivAt.comp_hasDerivAt τ ((hd_Tt τ hτ.1.le).hasDerivAt hmem)
    have hprod := h1.clm_apply h2
    refine hprod.congr_deriv ?_
    dsimp only [g']
    change (NormedSpace.exp ((τ - t) • ctx.L_op s))
        (ctx.L_op s (ctx.R_s s (ctx.Ttilde τ (ctx.R_star v)))) +
      (NormedSpace.exp ((τ - t) • ctx.L_op s))
        (ctx.R_s s (ctx.Ttilde τ (ctx.R_star v - v))) = _
    rw [← map_add]
    congr 1
    have hLR : ctx.L_op s (ctx.R_s s (ctx.Ttilde τ (ctx.R_star v))) =
        ctx.Ttilde τ (ctx.R_star v) - ctx.R_s s (ctx.Ttilde τ (ctx.R_star v)) :=
      eq_sub_of_add_eq' (ctx.Rs_eq_id hs (ctx.Ttilde τ (ctx.R_star v)))
    have hcomm : ctx.Ttilde τ (ctx.R_star v) = ctx.R_star (ctx.Ttilde τ v) :=
      resolventOp_comm ctx.hTt hτ.1.le v
    rw [hLR, map_sub, map_sub, hcomm]
    abel
  have hexp_cont : Continuous (fun r : ℝ => NormedSpace.exp ((r - t) • ctx.L_op s)) :=
    continuous_iff_continuousAt.mpr fun τ =>
      (hasDerivAt_comp_sub_const (f := fun r : ℝ => NormedSpace.exp (r • ctx.L_op s))
        (hasDerivAt_exp_smul_op (ctx.L_op s) (τ - t))).continuousAt
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    hexp_cont.continuousOn.clm_apply
      ((ctx.R_s s).continuous.comp_continuousOn
        ((semigroup_continuousOn ctx.hTt (ctx.R_star v)).mono (fun r hr => hr.1)))
  have hdiff_cont : ContinuousOn (fun r : ℝ =>
      ctx.R_star (ctx.Ttilde r v) - ctx.R_s s (ctx.Ttilde r v)) (Set.Icc 0 t) :=
    (ctx.R_star.continuous.comp_continuousOn
      ((semigroup_continuousOn ctx.hTt v).mono (fun r hr => hr.1))).sub
    ((ctx.R_s s).continuous.comp_continuousOn
      ((semigroup_continuousOn ctx.hTt v).mono (fun r hr => hr.1)))
  have hg'_cont : ContinuousOn g' (Set.Icc 0 t) := hexp_cont.continuousOn.clm_apply hdiff_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hg_cont hd_g
    (by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le]
      exact hg'_cont.integrableOn_Icc)
  have hgt : g t = ctx.R_s s (ctx.Ttilde t (ctx.R_star v)) := by simp [g]
  have hg0 : g 0 = NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_s s (ctx.R_star v)) := by
    simp [g, ctx.hTt.1]
  rw [hgt, hg0] at hftc
  rw [← hftc]
  calc ‖∫ τ in (0 : ℝ)..t, g' τ‖
      ≤ ∫ τ in (0 : ℝ)..t, ‖g' τ‖ := intervalIntegral.norm_integral_le_integral_norm ht_pos.le
    _ ≤ ∫ τ in (0 : ℝ)..t, ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖ := by
      refine intervalIntegral.integral_mono_on ht_pos.le ?_ ?_ fun τ hτ => ?_
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le]
        exact hg'_cont.norm.integrableOn_Icc
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le]
        exact hdiff_cont.norm.integrableOn_Icc
      · have hnorm_exp : ‖NormedSpace.exp ((τ - t) • ctx.L_op s)‖ ≤ 1 := by
          have : (τ - t) • ctx.L_op s = (-(t - τ)) • (s⁻¹ • (1 - ctx.F_op s)) := by
            have hneg : τ - t = -(t - τ) := by ring
            rw [hneg]; rfl
          rw [this]
          exact norm_exp_neg_L_le_one (ctx.F_op_norm hs.le) hs (sub_nonneg.mpr hτ.2)
        calc ‖g' τ‖ ≤ ‖NormedSpace.exp ((τ - t) • ctx.L_op s)‖ *
              ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖ :=
              (NormedSpace.exp ((τ - t) • ctx.L_op s)).le_opNorm _
          _ ≤ 1 * ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖ :=
              mul_le_mul_of_nonneg_right hnorm_exp (norm_nonneg _)
          _ = ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖ := one_mul _

private lemma duhamel_dense (ctx : FormCtx H) {t : ℝ} (ht_pos : 0 < t) (v : H) :
    Tendsto (fun s : ℝ => NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_star (ctx.R_star v)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ctx.Ttilde t (ctx.R_star (ctx.R_star v)))) := by
  have hint_tend : Tendsto (fun s : ℝ =>
      ∫ τ in (0 : ℝ)..t, ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have htend : Tendsto (fun s : ℝ =>
        ∫ τ in (0 : ℝ)..t, ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ _ in (0 : ℝ)..t, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (l := nhdsWithin 0 (Set.Ioi (0 : ℝ)))
        (F := fun s τ => ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖)
        (fun _ => 2 * ‖v‖) ?_ ?_ (intervalIntegrable_const (μ := volume)) ?_
      · filter_upwards [self_mem_nhdsWithin] with s _
        have hcont : ContinuousOn (fun τ : ℝ =>
            ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖) (Set.uIcc 0 t) := by
          rw [Set.uIcc_of_le ht_pos.le]
          exact ((ctx.R_star.continuous.comp_continuousOn
            ((semigroup_continuousOn ctx.hTt v).mono (fun r hr => hr.1))).sub
            ((ctx.R_s s).continuous.comp_continuousOn
              ((semigroup_continuousOn ctx.hTt v).mono (fun r hr => hr.1)))).norm
        exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [self_mem_nhdsWithin] with s hs
        filter_upwards with τ hτ
        rw [Set.uIoc_of_le ht_pos.le] at hτ
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have h1 : ‖ctx.R_star (ctx.Ttilde τ v)‖ ≤ ‖ctx.Ttilde τ v‖ := by
          calc ‖ctx.R_star (ctx.Ttilde τ v)‖ ≤ ‖ctx.R_star‖ * ‖ctx.Ttilde τ v‖ :=
                ctx.R_star.le_opNorm _
            _ ≤ 1 * ‖ctx.Ttilde τ v‖ :=
                mul_le_mul_of_nonneg_right (resolventOp_norm_le ctx.hTt) (norm_nonneg _)
            _ = ‖ctx.Ttilde τ v‖ := one_mul _
        have h2 : ‖ctx.R_s s (ctx.Ttilde τ v)‖ ≤ ‖ctx.Ttilde τ v‖ :=
          ctx.Rs_norm hs (ctx.Ttilde τ v)
        have h3 : ‖ctx.Ttilde τ v‖ ≤ ‖v‖ := semigroup_norm_apply_le ctx.hTt (le_of_lt hτ.1) v
        calc ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖
            ≤ ‖ctx.R_star (ctx.Ttilde τ v)‖ + ‖ctx.R_s s (ctx.Ttilde τ v)‖ := norm_sub_le _ _
          _ ≤ 2 * ‖v‖ := by linarith
      · filter_upwards with τ _
        have ht := (tendsto_const_nhds (x := ctx.R_star (ctx.Ttilde τ v))).sub
          (ctx.Rs_tendsto (ctx.Ttilde τ v))
        simpa using ht.norm
    simpa using htend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero'
    (g := fun s : ℝ =>
      ‖ctx.R_star (ctx.R_star v) - ctx.R_s s (ctx.R_star v)‖ +
      (∫ τ in (0 : ℝ)..t, ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖) +
      ‖ctx.R_s s (ctx.Ttilde t (ctx.R_star v)) - ctx.R_star (ctx.Ttilde t (ctx.R_star v))‖)
    (Eventually.of_forall fun (s : ℝ) => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hcomm_Rs : ctx.Ttilde t (ctx.R_star (ctx.R_star v)) =
        ctx.R_star (ctx.Ttilde t (ctx.R_star v)) :=
      resolventOp_comm ctx.hTt ht_pos.le (ctx.R_star v)
    rw [hcomm_Rs]
    have hsplit : NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_star (ctx.R_star v)) -
        ctx.R_star (ctx.Ttilde t (ctx.R_star v)) =
        NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_star (ctx.R_star v) - ctx.R_s s (ctx.R_star v)) +
        (NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_s s (ctx.R_star v)) -
          ctx.R_s s (ctx.Ttilde t (ctx.R_star v))) +
        (ctx.R_s s (ctx.Ttilde t (ctx.R_star v)) - ctx.R_star (ctx.Ttilde t (ctx.R_star v))) := by
      rw [map_sub]; abel
    rw [hsplit]
    have hnorm_exp : ‖NormedSpace.exp ((-t) • ctx.L_op s)‖ ≤ 1 :=
      norm_exp_neg_L_le_one (ctx.F_op_norm hs.le) hs ht_pos.le
    have hA : ‖NormedSpace.exp ((-t) • ctx.L_op s)
        (ctx.R_star (ctx.R_star v) - ctx.R_s s (ctx.R_star v))‖ ≤
        ‖ctx.R_star (ctx.R_star v) - ctx.R_s s (ctx.R_star v)‖ := by
      calc _ ≤ ‖NormedSpace.exp ((-t) • ctx.L_op s)‖ *
            ‖ctx.R_star (ctx.R_star v) - ctx.R_s s (ctx.R_star v)‖ :=
            (NormedSpace.exp ((-t) • ctx.L_op s)).le_opNorm _
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hnorm_exp (norm_nonneg _)
        _ = _ := one_mul _
    have hB : ‖NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_s s (ctx.R_star v)) -
        ctx.R_s s (ctx.Ttilde t (ctx.R_star v))‖ ≤
        ∫ τ in (0 : ℝ)..t, ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖ := by
      rw [norm_sub_rev]
      exact ctx.duhamel_ftc_bound ht_pos hs v
    calc ‖NormedSpace.exp ((-t) • ctx.L_op s)
          (ctx.R_star (ctx.R_star v) - ctx.R_s s (ctx.R_star v)) +
          (NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_s s (ctx.R_star v)) -
            ctx.R_s s (ctx.Ttilde t (ctx.R_star v))) +
          (ctx.R_s s (ctx.Ttilde t (ctx.R_star v)) - ctx.R_star (ctx.Ttilde t (ctx.R_star v)))‖
        ≤ ‖NormedSpace.exp ((-t) • ctx.L_op s)
            (ctx.R_star (ctx.R_star v) - ctx.R_s s (ctx.R_star v))‖ +
          ‖NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_s s (ctx.R_star v)) -
            ctx.R_s s (ctx.Ttilde t (ctx.R_star v))‖ +
          ‖ctx.R_s s (ctx.Ttilde t (ctx.R_star v)) - ctx.R_star (ctx.Ttilde t (ctx.R_star v))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖ctx.R_star (ctx.R_star v) - ctx.R_s s (ctx.R_star v)‖ +
          (∫ τ in (0 : ℝ)..t, ‖ctx.R_star (ctx.Ttilde τ v) - ctx.R_s s (ctx.Ttilde τ v)‖) +
          ‖ctx.R_s s (ctx.Ttilde t (ctx.R_star v)) - ctx.R_star (ctx.Ttilde t (ctx.R_star v))‖ := by
          linarith
  · have h1 : Tendsto (fun s : ℝ => ‖ctx.R_star (ctx.R_star v) - ctx.R_s s (ctx.R_star v)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht := (tendsto_const_nhds (x := ctx.R_star (ctx.R_star v))).sub
        (ctx.Rs_tendsto (ctx.R_star v))
      simpa using ht.norm
    have h3 : Tendsto (fun s : ℝ =>
        ‖ctx.R_s s (ctx.Ttilde t (ctx.R_star v)) - ctx.R_star (ctx.Ttilde t (ctx.R_star v))‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ht := (ctx.Rs_tendsto (ctx.Ttilde t (ctx.R_star v))).sub
        (tendsto_const_nhds (x := ctx.R_star (ctx.Ttilde t (ctx.R_star v))))
      simpa using ht.norm
    simpa using (h1.add hint_tend).add h3

private lemma duhamel_all (ctx : FormCtx H) {t : ℝ} (ht_pos : 0 < t) (y : H) :
    Tendsto (fun s : ℝ => NormedSpace.exp ((-t) • ctx.L_op s) y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ctx.Ttilde t y)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨_, hvy, ⟨v, rfl⟩⟩ :=
    Metric.dense_iff.mp ctx.R_star_sq_dense_H y (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (ctx.duhamel_dense ht_pos v) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun s hs hsd => ?_⟩
  rw [dist_eq_norm]
  have hsplit : NormedSpace.exp ((-t) • ctx.L_op s) y - ctx.Ttilde t y =
      NormedSpace.exp ((-t) • ctx.L_op s) (y - ctx.R_star (ctx.R_star v)) +
      (NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_star (ctx.R_star v)) -
        ctx.Ttilde t (ctx.R_star (ctx.R_star v))) +
      ctx.Ttilde t (ctx.R_star (ctx.R_star v) - y) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have hA : ‖NormedSpace.exp ((-t) • ctx.L_op s) (y - ctx.R_star (ctx.R_star v))‖ < ε / 3 := by
    have hnorm_exp := norm_exp_neg_L_le_one (ctx.F_op_norm hs.le) hs ht_pos.le
    calc _ ≤ ‖NormedSpace.exp ((-t) • ctx.L_op s)‖ * ‖y - ctx.R_star (ctx.R_star v)‖ :=
          (NormedSpace.exp ((-t) • ctx.L_op s)).le_opNorm _
      _ ≤ 1 * ‖y - ctx.R_star (ctx.R_star v)‖ :=
          mul_le_mul_of_nonneg_right hnorm_exp (norm_nonneg _)
      _ = ‖ctx.R_star (ctx.R_star v) - y‖ := by rw [one_mul, norm_sub_rev]
      _ < ε / 3 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hvy
  have hB : ‖NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_star (ctx.R_star v)) -
      ctx.Ttilde t (ctx.R_star (ctx.R_star v))‖ < ε / 3 := by
    simpa [dist_eq_norm] using hclose hs hsd
  have hC : ‖ctx.Ttilde t (ctx.R_star (ctx.R_star v) - y)‖ < ε / 3 :=
    lt_of_le_of_lt (semigroup_norm_apply_le ctx.hTt ht_pos.le _)
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hvy)
  calc ‖NormedSpace.exp ((-t) • ctx.L_op s) (y - ctx.R_star (ctx.R_star v)) +
        (NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_star (ctx.R_star v)) -
          ctx.Ttilde t (ctx.R_star (ctx.R_star v))) +
        ctx.Ttilde t (ctx.R_star (ctx.R_star v) - y)‖
      ≤ ‖NormedSpace.exp ((-t) • ctx.L_op s) (y - ctx.R_star (ctx.R_star v))‖ +
        ‖NormedSpace.exp ((-t) • ctx.L_op s) (ctx.R_star (ctx.R_star v)) -
          ctx.Ttilde t (ctx.R_star (ctx.R_star v))‖ +
        ‖ctx.Ttilde t (ctx.R_star (ctx.R_star v) - y)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

-- Step 8: Combine Chernoff `√n` lemma + Duhamel on dense `ran(R_star)` and extend to all `x : H`

private lemma trotter_dense (ctx : FormCtx H) {t : ℝ} (ht_pos : 0 < t) (v : H) :
    Tendsto (fun n : ℕ => ((ctx.F_op (t / (n : ℝ))) ^ n) (ctx.R_star v))
      atTop (nhds (ctx.Ttilde t (ctx.R_star v))) := by
  have hsn : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_pos ht_pos (Nat.cast_pos.mpr hn)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero'
    (g := fun n : ℕ =>
      2 * ‖ctx.R_star v - ctx.R_s (t / (n : ℝ)) v‖ +
      (2 * t / Real.sqrt (n : ℝ)) * ‖v‖ +
      ‖NormedSpace.exp ((-t) • ctx.L_op (t / (n : ℝ))) (ctx.R_star v) -
        ctx.Ttilde t (ctx.R_star v)‖)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let s := t / (n : ℝ)
    have hs : 0 < s := div_pos ht_pos hn_pos
    let u := ctx.R_star v
    let u_n := ctx.R_s s v
    have hexp_eq : NormedSpace.exp ((n : ℝ) • (ctx.F_op s - 1)) =
        NormedSpace.exp ((-t) • ctx.L_op s) := by
      congr 1
      change (n : ℝ) • (ctx.F_op s - 1) = (-t) • (s⁻¹ • (1 - ctx.F_op s))
      have hcoeff : -t * s⁻¹ = -(n : ℝ) := by dsimp only [s]; field_simp
      rw [smul_smul, hcoeff, neg_smul, ← smul_neg, neg_sub]
    have hsplit : ((ctx.F_op s) ^ n) u - ctx.Ttilde t u =
        ((ctx.F_op s) ^ n) (u - u_n) +
        (((ctx.F_op s) ^ n - NormedSpace.exp ((n : ℝ) • (ctx.F_op s - 1))) u_n) +
        NormedSpace.exp ((-t) • ctx.L_op s) (u_n - u) +
        (NormedSpace.exp ((-t) • ctx.L_op s) u - ctx.Ttilde t u) := by
      rw [hexp_eq]
      change ((ctx.F_op s) ^ n) u - ctx.Ttilde t u =
        ((ctx.F_op s) ^ n) (u - u_n) +
        (((ctx.F_op s) ^ n) u_n - NormedSpace.exp ((-t) • ctx.L_op s) u_n) +
        NormedSpace.exp ((-t) • ctx.L_op s) (u_n - u) +
        (NormedSpace.exp ((-t) • ctx.L_op s) u - ctx.Ttilde t u)
      rw [map_sub, map_sub]
      abel
    rw [hsplit]
    have h1 : ‖((ctx.F_op s) ^ n) (u - u_n)‖ ≤ ‖u - u_n‖ :=
      contraction_pow_apply_le (ctx.F_op_norm hs.le) (u - u_n) n
    have h2 : ‖((ctx.F_op s) ^ n - NormedSpace.exp ((n : ℝ) • (ctx.F_op s - 1))) u_n‖ ≤
        (2 * t / Real.sqrt (n : ℝ)) * ‖v‖ := by
      have hch := chernoff_sqrt_bound (ctx.F_op_norm hs.le) n u_n
      have hCu : ‖(ctx.F_op s - 1) u_n‖ = s * ‖ctx.L_op s u_n‖ := by
        have : (ctx.F_op s - 1) u_n = (-s) • ctx.L_op s u_n := by
          change ctx.F_op s u_n - u_n = (-s) • (s⁻¹ • (u_n - ctx.F_op s u_n))
          rw [smul_smul, neg_mul, mul_inv_cancel₀ (ne_of_gt hs), neg_one_smul, neg_sub]
        rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs]
      have hLu : ‖ctx.L_op s u_n‖ ≤ 2 * ‖v‖ := by
        have hEq : ctx.L_op s u_n = v - u_n := eq_sub_of_add_eq' (ctx.Rs_eq_id hs v)
        rw [hEq]
        calc ‖v - u_n‖ ≤ ‖v‖ + ‖u_n‖ := norm_sub_le _ _
          _ ≤ ‖v‖ + ‖v‖ := add_le_add le_rfl (ctx.Rs_norm hs v)
          _ = 2 * ‖v‖ := by ring
      calc ‖((ctx.F_op s) ^ n - NormedSpace.exp ((n : ℝ) • (ctx.F_op s - 1))) u_n‖
          ≤ Real.sqrt (n : ℝ) * (s * (2 * ‖v‖)) := by
            rw [hCu] at hch
            exact hch.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hLu hs.le) (Real.sqrt_nonneg _))
        _ = (2 * t / Real.sqrt (n : ℝ)) * ‖v‖ := by
            dsimp only [s]
            have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
            have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
            field_simp [hsqrt_ne]
            rw [hsq]
    have h3 : ‖NormedSpace.exp ((-t) • ctx.L_op s) (u_n - u)‖ ≤ ‖u - u_n‖ := by
      have hexp_n := norm_exp_neg_L_le_one (ctx.F_op_norm hs.le) hs ht_pos.le
      calc _ ≤ ‖NormedSpace.exp ((-t) • ctx.L_op s)‖ * ‖u_n - u‖ :=
            (NormedSpace.exp ((-t) • ctx.L_op s)).le_opNorm _
        _ ≤ 1 * ‖u_n - u‖ := mul_le_mul_of_nonneg_right hexp_n (norm_nonneg _)
        _ = ‖u - u_n‖ := by rw [one_mul, norm_sub_rev]
    have t1 := norm_add_le
      (((ctx.F_op s) ^ n) (u - u_n) +
        (((ctx.F_op s) ^ n - NormedSpace.exp ((n : ℝ) • (ctx.F_op s - 1))) u_n) +
        NormedSpace.exp ((-t) • ctx.L_op s) (u_n - u))
      (NormedSpace.exp ((-t) • ctx.L_op s) u - ctx.Ttilde t u)
    have t2 := norm_add_le
      (((ctx.F_op s) ^ n) (u - u_n) +
        (((ctx.F_op s) ^ n - NormedSpace.exp ((n : ℝ) • (ctx.F_op s - 1))) u_n))
      (NormedSpace.exp ((-t) • ctx.L_op s) (u_n - u))
    have t3 := norm_add_le
      (((ctx.F_op s) ^ n) (u - u_n))
      (((ctx.F_op s) ^ n - NormedSpace.exp ((n : ℝ) • (ctx.F_op s - 1))) u_n)
    linarith
  · have h1 : Tendsto (fun n : ℕ => 2 * ‖ctx.R_star v - ctx.R_s (t / (n : ℝ)) v‖)
        atTop (nhds 0) := by
      have ht := ((tendsto_const_nhds (x := ctx.R_star v)).sub ((ctx.Rs_tendsto v).comp hsn)).norm
      simpa using ht.const_mul 2
    have h2 : Tendsto (fun n : ℕ => (2 * t / Real.sqrt (n : ℝ)) * ‖v‖) atTop (nhds 0) := by
      have hsq_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        (Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop
      have hdiv : Tendsto (fun n : ℕ => (2 * t) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hsq_top
      simpa using hdiv.mul_const ‖v‖
    have h3 : Tendsto (fun n : ℕ =>
        ‖NormedSpace.exp ((-t) • ctx.L_op (t / (n : ℝ))) (ctx.R_star v) -
          ctx.Ttilde t (ctx.R_star v)‖)
        atTop (nhds 0) := by
      have htend := ((ctx.duhamel_all ht_pos (ctx.R_star v)).comp hsn).sub
        (tendsto_const_nhds (x := ctx.Ttilde t (ctx.R_star v)))
      simpa using htend.norm
    simpa using (h1.add h2).add h3

private lemma trotter (ctx : FormCtx H) (t : ℝ) (ht : 0 ≤ t) (x : H) :
    Tendsto (fun n : ℕ => ((ctx.F_op (t / (n : ℝ))) ^ n) x) atTop (nhds (ctx.Ttilde t x)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_div, F_op, Ts, ctx.hT.1, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id, ctx.hTt.1, ContinuousLinearMap.id_apply]
    have h1 : ∀ n : ℕ, ((ContinuousLinearMap.id ℝ H) ^ n) x = x := fun n => by
      have : (ContinuousLinearMap.id ℝ H) ^ n = 1 := one_pow n
      rw [this]; rfl
    simp only [h1]
    exact tendsto_const_nhds
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, hvx, ⟨v, rfl⟩⟩ := Metric.dense_iff.mp ctx.R_star_dense_H x (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (ctx.trotter_dense ht_pos v) (ε / 3) (by positivity)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hs : 0 ≤ t / (n : ℝ) := div_nonneg ht_pos.le (Nat.cast_nonneg n)
  rw [dist_eq_norm]
  have hsplit : ((ctx.F_op (t / (n : ℝ))) ^ n) x - ctx.Ttilde t x =
      ((ctx.F_op (t / (n : ℝ))) ^ n) (x - ctx.R_star v) +
      (((ctx.F_op (t / (n : ℝ))) ^ n) (ctx.R_star v) - ctx.Ttilde t (ctx.R_star v)) +
      ctx.Ttilde t (ctx.R_star v - x) := by
    rw [map_sub, map_sub]; abel
  rw [hsplit]
  have hA : ‖((ctx.F_op (t / (n : ℝ))) ^ n) (x - ctx.R_star v)‖ < ε / 3 := by
    calc _ ≤ ‖x - ctx.R_star v‖ :=
          contraction_pow_apply_le (ctx.F_op_norm hs) (x - ctx.R_star v) n
      _ = ‖ctx.R_star v - x‖ := norm_sub_rev _ _
      _ < ε / 3 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hvx
  have hB : ‖((ctx.F_op (t / (n : ℝ))) ^ n) (ctx.R_star v) -
      ctx.Ttilde t (ctx.R_star v)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n hnN
  have hC : ‖ctx.Ttilde t (ctx.R_star v - x)‖ < ε / 3 :=
    lt_of_le_of_lt (semigroup_norm_apply_le ctx.hTt ht_pos.le _)
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hvx)
  calc ‖((ctx.F_op (t / (n : ℝ))) ^ n) (x - ctx.R_star v) +
        (((ctx.F_op (t / (n : ℝ))) ^ n) (ctx.R_star v) - ctx.Ttilde t (ctx.R_star v)) +
        ctx.Ttilde t (ctx.R_star v - x)‖
      ≤ ‖((ctx.F_op (t / (n : ℝ))) ^ n) (x - ctx.R_star v)‖ +
        ‖((ctx.F_op (t / (n : ℝ))) ^ n) (ctx.R_star v) - ctx.Ttilde t (ctx.R_star v)‖ +
        ‖ctx.Ttilde t (ctx.R_star v - x)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

end FormCtx

lemma trotter_form_sum_proof
    (F : Submodule ℝ H) (E : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hE : IsCoerciveClosedForm F E)
    (T Ttilde : ℝ → H →L[ℝ] H)
    (hT_form : IsSemigroupOfForm F E T)
    (hTt_form : IsSemigroupOfForm F (symmForm F E) Ttilde)
    (t : ℝ) (ht : 0 ≤ t) (x : H) :
    Tendsto
      (fun n : ℕ => (((T (t / (n : ℝ))).comp (T (t / (n : ℝ))).adjoint) ^ n) x)
      atTop (nhds (Ttilde t x)) := by
  rcases hE with ⟨hF_dense, hnonneg, ⟨K, hK, hsec⟩, hclosed⟩
  let ctx : FormCtx H :=
    { F := F
      E := E
      hF_dense := hF_dense
      hnonneg := hnonneg
      K := K
      hK := hK
      hsec := hsec
      hcomp := FormVec.completeSpace_of_closed (hnonneg := hnonneg) hclosed
      T := T
      Ttilde := Ttilde
      hT_form := hT_form
      hTt_form := hTt_form }
  exact ctx.trotter t ht x

end MainProof

end OMA.Proof_mo_509598

theorem OMA.solution : type_of% @OMA.S_mo_509598.main :=
  fun _ _ _ _ _ F E hE T Ttilde hT hTt t ht x =>
    OMA.Proof_mo_509598.trotter_form_sum_proof F E hE T Ttilde hT hTt t ht x
