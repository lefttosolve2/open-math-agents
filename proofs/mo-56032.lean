import OMAStatements.S_mo_56032
import Mathlib

namespace OMA.W280b

open AddCircle MeasureTheory Set ComplexConjugate

variable {T : ℝ} [hT : Fact (0 < T)]

lemma fourier_norm_apply (n : ℤ) (x : AddCircle T) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

lemma fourier_integrable (n : ℤ) : Integrable (fun x => fourier n x) (@haarAddCircle T _) :=
  (L1.integrable_coeFn (fourierLp (T := T) 1 n)).congr (coeFn_fourierLp 1 n)

lemma integral_fourier (n : ℤ) :
    ∫ x, fourier n x ∂(@haarAddCircle T _) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := T) n) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, smul_eq_mul, one_mul] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

lemma norm_fourierLp (n : ℤ) : ‖fourierLp (T := T) 1 n‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  rw [integral_congr_ae ((coeFn_fourierLp (T := T) 1 n).mono fun x hx => by
    show ‖_‖ = ‖fourier n x‖; rw [hx])]
  simp only [fourier_norm_apply, integral_const, smul_eq_mul, mul_one, probReal_univ]

lemma neBot0 : (nhdsWithin (0 : AddCircle T) {0}ᶜ).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have ht : Filter.Tendsto (fun n : ℕ => ((T / n : ℝ) : AddCircle T)) Filter.atTop
      (nhds ((0:ℝ) : AddCircle T)) :=
    ((AddCircle.continuous_mk' T).tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat T)
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simp only [mem_compl_iff, mem_singleton_iff]
  rw [AddCircle.coe_eq_zero_iff]
  rintro ⟨m, hm⟩
  have hT0 := hT.out
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : T / n < T := div_lt_self hT0 (by linarith)
  have h2 : 0 < T / n := div_pos hT0 (by linarith)
  rw [zsmul_eq_mul] at hm
  rcases le_or_gt m 0 with hm0 | hm0
  · have : (m:ℝ) ≤ 0 := by exact_mod_cast hm0
    nlinarith
  · have : (1:ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith

instance nullSingleton : NullSingletonClass (@haarAddCircle T _) := by
  haveI := (neBot0 (T := T))
  infer_instance

end OMA.W280b
namespace OMA.W280b

open AddCircle MeasureTheory Set ComplexConjugate

variable {T : ℝ} [hT : Fact (0 < T)]

lemma null_eq (m : ℤ) (hm : m ≠ 0) :
    (@haarAddCircle T _) {x : AddCircle T | fourier m x = 1} = 0 := by
  apply Set.Countable.measure_zero _
  have hsub : {x : AddCircle T | fourier m x = 1} ⊆
      range (fun j : ℤ => ((j * T / m : ℝ) : AddCircle T)) := by
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    simp only [mem_setOf_eq] at hx
    rw [show (QuotientAddGroup.mk y : AddCircle T) = (y : AddCircle T) from rfl,
      fourier_coe_apply, Complex.exp_eq_one_iff] at hx
    obtain ⟨j, hj⟩ := hx
    refine ⟨j, ?_⟩
    show ((j * T / m : ℝ) : AddCircle T) = (y : AddCircle T)
    congr 1
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.out.ne'
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h3 : ((y * m : ℝ) : ℂ) = ((j * T : ℝ) : ℂ) := by
      push_cast
      field_simp at hj
      linear_combination hj
    have h4 : y * m = j * T := by exact_mod_cast h3
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp
    linarith
  exact (countable_range _).mono hsub

end OMA.W280b
namespace OMA.W280b

open AddCircle MeasureTheory Set ComplexConjugate
open scoped ComplexOrder

variable {T : ℝ} [hT : Fact (0 < T)]

lemma ae_phase (f : AddCircle T → ℂ) (hf : Integrable f haarAddCircle)
    (h1 : ∫ x, ‖f x‖ ∂haarAddCircle = 1) (k : ℤ) (hk : fourierCoeff f k = 1) :
    ∀ᵐ x ∂(@haarAddCircle T _), fourier (-k) x * f x = (‖f x‖ : ℂ) := by
  set g : AddCircle T → ℂ := fun x => fourier (-k) x * f x with hgdef
  have hg : Integrable g haarAddCircle := hf.fourier_smul (-k)
  have hng : ∀ x, ‖g x‖ = ‖f x‖ := by
    intro x; simp only [hgdef, norm_mul, fourier_norm_apply, one_mul]
  have hint : ∫ x, g x ∂haarAddCircle = 1 := hk
  have h0 : ∫ x, (‖g x‖ - (g x).re) ∂haarAddCircle = 0 := by
    have e1 : ∫ x, (‖g x‖ - (g x).re) ∂haarAddCircle =
        ∫ x, ‖g x‖ ∂haarAddCircle - ∫ x, (g x).re ∂haarAddCircle :=
      integral_sub hg.norm (by exact hg.re)
    have e2 : ∫ x, (g x).re ∂haarAddCircle = (∫ x, g x ∂haarAddCircle).re := by
      exact integral_re hg
    rw [e1, e2, hint]
    simp only [hng, h1, Complex.one_re, sub_self]
  have hnn : (0 : AddCircle T → ℝ) ≤ᵐ[haarAddCircle] fun x => ‖g x‖ - (g x).re :=
    Filter.Eventually.of_forall fun x => sub_nonneg.2 (Complex.re_le_norm _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn (hg.norm.sub (by exact hg.re))).1 h0
  filter_upwards [hz] with x hx
  have hx' : ‖g x‖ - (g x).re = 0 := hx
  rw [← hng x]
  apply Complex.ext
  · simp only [Complex.ofReal_re]; linarith
  · have hpos : 0 ≤ g x := Complex.re_eq_norm.1 (by linarith)
    rw [Complex.nonneg_iff] at hpos
    simp only [Complex.ofReal_im]
    exact hpos.2.symm

lemma two_coeffs_false (f : AddCircle T → ℂ) (hf : Integrable f haarAddCircle)
    (h1 : ∫ x, ‖f x‖ ∂haarAddCircle = 1) (k l : ℤ) (hkl : k ≠ l)
    (hk : fourierCoeff f k = 1) (hl : fourierCoeff f l = 1) : False := by
  have A := ae_phase f hf h1 k hk
  have B := ae_phase f hf h1 l hl
  have N : ∀ᵐ x ∂(@haarAddCircle T _), fourier (l - k) x ≠ 1 := by
    rw [ae_iff]
    simpa using null_eq (T := T) (l - k) (sub_ne_zero.2 hkl.symm)
  have C : ∀ᵐ x ∂(@haarAddCircle T _), f x = 0 := by
    filter_upwards [A, B, N] with x ha hb hn
    by_contra hfx
    apply hn
    have : fourier (-k) x = fourier (-l) x := mul_right_cancel₀ hfx (ha.trans hb.symm)
    rw [sub_eq_add_neg, fourier_add, this, ← fourier_add, add_neg_cancel, fourier_zero]
  have : ∫ x, ‖f x‖ ∂haarAddCircle = 0 :=
    integral_eq_zero_of_ae (C.mono fun x hx => by simp [hx])
  linarith

lemma clauseA (F : Set ℤ) : (∃ f : AddCircle T → ℂ, Integrable f haarAddCircle ∧
      (∫ x, ‖f x‖ ∂haarAddCircle) = 1 ∧ ∀ k ∈ F, fourierCoeff f k = 1) ↔ F.Subsingleton := by
  constructor
  · rintro ⟨f, hf, h1, hF⟩ k hk l hl
    by_contra hkl
    exact two_coeffs_false f hf h1 k l hkl (hF k hk) (hF l hl)
  · intro hs
    obtain ⟨k, hk⟩ : ∃ k : ℤ, F ⊆ {k} := by
      rcases hs.eq_empty_or_singleton with h | ⟨k, h⟩
      · exact ⟨0, by simp [h]⟩
      · exact ⟨k, h.le⟩
    refine ⟨fun x => fourier k x, fourier_integrable k, ?_, ?_⟩
    · simp only [fourier_norm_apply, integral_const, smul_eq_mul, mul_one, probReal_univ]
    · intro l hl
      have := hk hl
      simp only [mem_singleton_iff] at this
      subst this
      have h := congrFun (fourierCoeff_fourier (T := T) l) l
      rw [Pi.single_eq_same] at h
      exact h

end OMA.W280b
namespace OMA.W280b

open AddCircle MeasureTheory Set ComplexConjugate

variable {T : ℝ} [hT : Fact (0 < T)]

lemma norm_coeff_le (u : Lp ℂ 1 (@haarAddCircle T _)) (k : ℤ) :
    ‖fourierCoeff (u : AddCircle T → ℂ) k‖ ≤ ‖u‖ := by
  rw [L1.norm_eq_integral_norm]
  unfold fourierCoeff
  calc ‖∫ t, fourier (-k) t • u t ∂haarAddCircle‖
      ≤ ∫ t, ‖fourier (-k) t • u t‖ ∂haarAddCircle := norm_integral_le_integral_norm _
    _ = ∫ t, ‖u t‖ ∂haarAddCircle := by
      simp only [norm_smul, fourier_norm_apply, one_mul]

noncomputable def coeffL (k : ℤ) : Lp ℂ 1 (@haarAddCircle T _) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => fourierCoeff (u : AddCircle T → ℂ) k
      map_add' := fun u w => by
        rw [fourierCoeff_congr_ae (Lp.coeFn_add u w),
          fourierCoeff.add (L1.integrable_coeFn u) (L1.integrable_coeFn w)]
        rfl
      map_smul' := fun c u => by
        simp only [RingHom.id_apply]
        rw [fourierCoeff_congr_ae (Lp.coeFn_smul c u)]
        exact fourierCoeff.const_smul _ c k }
    1 (fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        exact norm_coeff_le u k)

lemma coeffL_apply (k : ℤ) (u : Lp ℂ 1 (@haarAddCircle T _)) :
    coeffL k u = fourierCoeff (u : AddCircle T → ℂ) k := rfl

lemma coeffL_fourier (n k : ℤ) : coeffL k (fourierLp (T := T) 1 n) = if k = n then 1 else 0 := by
  rw [coeffL_apply, fourierCoeff_congr_ae (coeFn_fourierLp 1 n), fourierCoeff_fourier,
    Pi.single_apply]

lemma coeffL_sum (F : Finset ℤ) (k : ℤ) :
    coeffL k (OMA.S_mo_56032.sumChars (T := T) F) = if k ∈ F then 1 else 0 := by
  unfold OMA.S_mo_56032.sumChars
  rw [map_sum]
  simp only [coeffL_fourier]
  rw [Finset.sum_ite_eq]

lemma coeffL_outside (F : Finset ℤ) (k : ℤ) (hk : k ∈ F) (v : Lp ℂ 1 (@haarAddCircle T _))
    (hv : v ∈ OMA.S_mo_56032.outside (T := T) F) : coeffL k v = 0 := by
  have hle : OMA.S_mo_56032.outside (T := T) F ≤
      LinearMap.ker (coeffL (T := T) k : Lp ℂ 1 (@haarAddCircle T _) →ₗ[ℂ] ℂ) := by
    unfold OMA.S_mo_56032.outside
    apply Submodule.topologicalClosure_minimal _ _ (coeffL (T := T) k).isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    show coeffL k (fourierLp 1 n) = 0
    rw [coeffL_fourier]
    have : k ≠ n := by
      rintro rfl
      exact hn hk
    simp [this]
  exact hle hv

lemma lower (F : Finset ℤ) (k : ℤ) (hk : k ∈ F) (v : Lp ℂ 1 (@haarAddCircle T _))
    (hv : v ∈ OMA.S_mo_56032.outside (T := T) F) :
    coeffL k (OMA.S_mo_56032.sumChars (T := T) F - v) = 1 := by
  rw [map_sub, coeffL_sum, coeffL_outside F k hk v hv, if_pos hk, sub_zero]

lemma clauseD (F : Finset ℤ) :
    (∃ v ∈ OMA.S_mo_56032.outside (T := T) F, dist (OMA.S_mo_56032.sumChars F) v = 1) ↔
      (F : Set ℤ).Subsingleton := by
  constructor
  · rintro ⟨v, hv, hd⟩
    rw [← clauseA (T := T)]
    set w := OMA.S_mo_56032.sumChars (T := T) F - v with hw
    refine ⟨(w : AddCircle T → ℂ), L1.integrable_coeFn w, ?_, ?_⟩
    · rw [← L1.norm_eq_integral_norm, hw, ← dist_eq_norm, hd]
    · intro k hk
      rw [← coeffL_apply, hw, lower F k hk v hv]
  · intro hs
    by_cases hF : F.Nonempty
    · obtain ⟨k, hk⟩ := hF
      have hFk : F = {k} := by
        apply Finset.eq_singleton_iff_unique_mem.2 ⟨hk, fun l hl => hs hl hk⟩
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [dist_zero_right, hFk]
      unfold OMA.S_mo_56032.sumChars
      rw [Finset.sum_singleton, norm_fourierLp]
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      subst hF
      refine ⟨fourierLp 1 0, ?_, ?_⟩
      · unfold OMA.S_mo_56032.outside
        apply Submodule.le_topologicalClosure
        apply Submodule.subset_span
        exact ⟨0, by simp, rfl⟩
      · unfold OMA.S_mo_56032.sumChars
        rw [Finset.sum_empty, dist_zero_left, norm_fourierLp]

end OMA.W280b
namespace OMA.W280b

open AddCircle MeasureTheory Set ComplexConjugate

def PP (N : ℕ) : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N

def dd (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

def cnt (N : ℕ) (k : ℤ) : ℕ := ((PP N).filter (fun p => dd p = k)).card

lemma cnt_le (N : ℕ) (k : ℤ) : cnt N k ≤ N := by
  unfold cnt
  have h := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2)
    (s := (PP N).filter (fun p => dd p = k)) (t := Finset.range N) ?_ ?_
  · simpa using h
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, PP, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_range]
    exact hp.1.2
  · intro p hp q hq hpq
    have hp' : dd p = k := (Finset.mem_filter.1 hp).2
    have hq' : dd q = k := (Finset.mem_filter.1 hq).2
    unfold dd at hp' hq'
    have h2 : p.2 = q.2 := hpq
    ext
    · omega
    · exact h2

lemma cnt_ge (N : ℕ) (k : ℤ) : N - k.natAbs ≤ cnt N k := by
  unfold cnt
  have h := Finset.card_le_card_of_injOn (fun j : ℕ => (j + k.toNat, j + (-k).toNat))
    (s := Finset.range (N - k.natAbs)) (t := (PP N).filter (fun p => dd p = k)) ?_ ?_
  · simpa using h
  · intro j hj
    have hj' : j < N - k.natAbs := Finset.mem_range.1 hj
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, ?_⟩
    · show j + k.toNat < N
      omega
    · show j + (-k).toNat < N
      omega
    · show ((j + k.toNat : ℕ) : ℤ) - ((j + (-k).toNat : ℕ) : ℤ) = k
      omega
  · intro i _ j _ hij
    simp only [Prod.mk.injEq] at hij
    omega

lemma cnt_zero (N : ℕ) : cnt N 0 = N := by
  have := cnt_le N 0
  have := cnt_ge N 0
  simp at this
  omega

variable {T : ℝ} [hT : Fact (0 < T)]

noncomputable def Kc (N : ℕ) : C(AddCircle T, ℂ) :=
  ∑ p ∈ PP N, ((N : ℂ)⁻¹) • fourier (dd p)

lemma Kc_apply (N : ℕ) (x : AddCircle T) :
    Kc N x = (((N : ℝ)⁻¹ * Complex.normSq (∑ j ∈ Finset.range N, fourier (j : ℤ) x) : ℝ) : ℂ) := by
  push_cast
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
  unfold Kc
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [ContinuousMap.smul_apply, smul_eq_mul, dd, sub_eq_add_neg, fourier_add, fourier_neg]

lemma integral_norm_Kc (N : ℕ) (hN : 0 < N) :
    ∫ x, ‖(Kc N : C(AddCircle T, ℂ)) x‖ ∂haarAddCircle = 1 := by
  have hpt : ∀ x : AddCircle T, ((‖(Kc N : C(AddCircle T, ℂ)) x‖ : ℝ) : ℂ) = Kc N x := by
    intro x
    rw [Kc_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [hpt]
  unfold Kc
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_finset_sum _ (fun p _ => (fourier_integrable (dd p)).const_mul _)]
  simp only [integral_const_mul, integral_fourier]
  rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have : ((PP N).filter (fun p => dd p = 0)).card = N := cnt_zero N
  rw [this, Complex.ofReal_one]
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

lemma norm_toLp (g : C(AddCircle T, ℂ)) :
    ‖ContinuousMap.toLp (E := ℂ) 1 haarAddCircle ℂ g‖ = ∫ x, ‖g x‖ ∂haarAddCircle := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (μ := haarAddCircle) (𝕜 := ℂ) g]
    with x hx
  simp only [hx]

end OMA.W280b
namespace OMA.W280b

open AddCircle MeasureTheory Set ComplexConjugate

variable {T : ℝ} [hT : Fact (0 < T)]

lemma regroup (N : ℕ) (F : Finset ℤ) :
    ∑ p ∈ PP N, ((N : ℂ)⁻¹) • fourierLp (T := T) 1 (dd p) =
      ∑ k ∈ F, ((cnt N k : ℂ) / N) • fourierLp (T := T) 1 k +
      ∑ p ∈ (PP N).filter (fun p => dd p ∉ F), ((N : ℂ)⁻¹) • fourierLp (T := T) 1 (dd p) := by
  rw [← Finset.sum_filter_add_sum_filter_not (PP N) (fun p => dd p ∈ F)]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to' (s := (PP N).filter (fun p => dd p ∈ F)) (t := F)
    (g := dd) (fun p hp => (Finset.mem_filter.1 hp).2)
    (fun k => ((N : ℂ)⁻¹) • fourierLp (T := T) 1 k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_const, Finset.filter_filter]
  have hc : ((PP N).filter (fun p => dd p ∈ F ∧ dd p = k)).card = cnt N k := by
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · exact And.right
    · intro h
      exact ⟨h ▸ hk, h⟩
  rw [hc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, div_eq_mul_inv]

lemma coef_bound (N : ℕ) (hN : 0 < N) (k : ℤ) :
    ‖(1 : ℂ) - (cnt N k : ℂ) / N‖ ≤ (k.natAbs : ℝ) / N := by
  have h1 := cnt_le N k
  have h2 := cnt_ge N k
  have h3 : N ≤ cnt N k + k.natAbs := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (1 : ℂ) - (cnt N k : ℂ) / N = (((N - cnt N k : ℝ) / N : ℝ) : ℂ) := by
    push_cast
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [sub_div, div_self hN0]
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  have h1r : (cnt N k : ℝ) ≤ N := by exact_mod_cast h1
  have h3r : (N : ℝ) ≤ cnt N k + k.natAbs := by exact_mod_cast h3
  rw [abs_of_nonneg (div_nonneg (by linarith) hNr.le)]
  apply div_le_div_of_nonneg_right _ hNr.le
  linarith

lemma upper (F : Finset ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ OMA.S_mo_56032.outside (T := T) F,
      dist (OMA.S_mo_56032.sumChars (T := T) F) v < 1 + ε := by
  set S : ℝ := ∑ k ∈ F, (k.natAbs : ℝ) with hSdef
  obtain ⟨N, hN⟩ := exists_nat_gt (S / ε)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => by positivity)
  have hNr : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hS hε.le) hN
  have hNpos : 0 < N := by exact_mod_cast hNr
  set rest := ∑ p ∈ (PP N).filter (fun p => dd p ∉ F),
    ((N : ℂ)⁻¹) • fourierLp (T := T) 1 (dd p) with hrest
  set u := ContinuousMap.toLp (E := ℂ) 1 (@haarAddCircle T _) ℂ (Kc N) +
    ∑ k ∈ F, ((1 : ℂ) - (cnt N k : ℂ) / N) • fourierLp (T := T) 1 k with hu
  have hK : ContinuousMap.toLp (E := ℂ) 1 (@haarAddCircle T _) ℂ (Kc N) =
      ∑ p ∈ PP N, ((N : ℂ)⁻¹) • fourierLp (T := T) 1 (dd p) := by
    unfold Kc
    simp only [map_sum, map_smul]
  refine ⟨OMA.S_mo_56032.sumChars F - u, ?_, ?_⟩
  · have hv : OMA.S_mo_56032.sumChars (T := T) F - u = -rest := by
      have hs : OMA.S_mo_56032.sumChars (T := T) F =
          ∑ k ∈ F, ((cnt N k : ℂ) / N) • fourierLp (T := T) 1 k +
          ∑ k ∈ F, ((1 : ℂ) - (cnt N k : ℂ) / N) • fourierLp (T := T) 1 k := by
        unfold OMA.S_mo_56032.sumChars
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [← add_smul, add_sub_cancel, one_smul]
      rw [hu, hK, regroup N F, hs]
      abel
    rw [hv]
    apply Submodule.neg_mem
    apply Submodule.le_topologicalClosure
    apply Submodule.sum_mem
    intro p hp
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨dd p, (Finset.mem_filter.1 hp).2, rfl⟩
  · rw [dist_eq_norm, sub_sub_cancel]
    calc ‖u‖ ≤ ‖ContinuousMap.toLp (E := ℂ) 1 (@haarAddCircle T _) ℂ (Kc N)‖ +
          ‖∑ k ∈ F, ((1 : ℂ) - (cnt N k : ℂ) / N) • fourierLp (T := T) 1 k‖ := norm_add_le _ _
      _ ≤ 1 + ∑ k ∈ F, (k.natAbs : ℝ) / N := by
          apply add_le_add
          · rw [norm_toLp, integral_norm_Kc N hNpos]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_smul, norm_fourierLp, mul_one]
            exact coef_bound N hNpos k
      _ < 1 + ε := by
          rw [← Finset.sum_div, ← hSdef]
          have : S < ε * N := by
            rw [div_lt_iff₀ hε] at hN
            linarith
          have : S / N < ε := by
            rw [div_lt_iff₀ hNr]; linarith
          linarith

end OMA.W280b

open OMA.W280b in
theorem OMA.solution : type_of% @OMA.S_mo_56032.main := by
  intro T _
  refine ⟨clauseA, ?_, ?_, clauseD⟩
  · unfold OMA.S_mo_56032.sumChars
    rw [Finset.sum_empty]
    exact Metric.infDist_zero_of_mem (Submodule.zero_mem _)
  · intro F hF
    obtain ⟨k, hk⟩ := hF
    apply le_antisymm
    · apply le_of_forall_pos_lt_add
      intro ε hε
      obtain ⟨v, hv, hd⟩ := upper (T := T) F ε hε
      exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hv) hd
    · rw [Metric.le_infDist ⟨0, Submodule.zero_mem _⟩]
      intro v hv
      rw [dist_eq_norm]
      have h := lower (T := T) F k hk v hv
      calc (1 : ℝ) = ‖coeffL k (OMA.S_mo_56032.sumChars F - v)‖ := by rw [h, norm_one]
        _ ≤ ‖OMA.S_mo_56032.sumChars F - v‖ := by
          rw [coeffL_apply]; exact norm_coeff_le _ k
