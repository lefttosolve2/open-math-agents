import OMAStatements.S_mo_324647
import Mathlib

open Filter Topology Set
open OMA.S_mo_324647

namespace Mo324647Proof

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma inner_self_eq_ofReal_norm_sq (v : H) : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v

lemma inner_self_re (v : H) : (inner ℂ v v).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]

lemma isClosed_eigenspace (K : H →L[ℂ] H) (μ : ℂ) :
    IsClosed (Module.End.eigenspace K.toLinearMap μ : Set H) := by
  have heq : (Module.End.eigenspace K.toLinearMap μ : Set H) =
      (fun v : H => K v - μ • v) ⁻¹' {(0 : H)} := by
    ext v
    simp only [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe,
      mem_preimage, mem_singleton_iff, sub_eq_zero]
  rw [heq]
  exact isClosed_singleton.preimage (K.continuous.sub (continuous_const.smul continuous_id))

lemma hasOrthogonalProjection_eigenspace (K : H →L[ℂ] H) (μ : ℂ) :
    (Module.End.eigenspace K.toLinearMap μ).HasOrthogonalProjection := by
  haveI : CompleteSpace (Module.End.eigenspace K.toLinearMap μ) :=
    (isClosed_eigenspace K μ).completeSpace_coe
  infer_instance

lemma eigenComponent_mem (K : H →L[ℂ] H) (μ : ℂ) (x : H) :
    eigenComponent K μ x ∈ Module.End.eigenspace K.toLinearMap μ := by
  haveI := hasOrthogonalProjection_eigenspace K μ
  exact Submodule.starProjection_apply_mem _ x

lemma sub_eigenComponent_mem_orthogonal (K : H →L[ℂ] H) (μ : ℂ) (x : H) :
    x - eigenComponent K μ x ∈ (Module.End.eigenspace K.toLinearMap μ)ᗮ := by
  haveI := hasOrthogonalProjection_eigenspace K μ
  exact Submodule.sub_starProjection_mem_orthogonal x

lemma inner_eigenComponent_eq {K : H →L[ℂ] H} {μ : ℂ} {v x : H}
    (hv : v ∈ Module.End.eigenspace K.toLinearMap μ) :
    inner ℂ v (eigenComponent K μ x) = inner ℂ v x := by
  have horth := sub_eigenComponent_mem_orthogonal K μ x
  have h0 : inner ℂ v (x - eigenComponent K μ x) = 0 := horth v hv
  rw [inner_sub_right, sub_eq_zero] at h0
  exact h0.symm

lemma eigenvalue_conj_eq {K : H →L[ℂ] H} (hK : K.IsSymmetric) {μ : ℂ} {v : H}
    (hv : K v = μ • v) (hne : v ≠ 0) : (starRingEnd ℂ) μ = μ := by
  have h1 : inner ℂ (K v) v = inner ℂ v (K v) := hK v v
  rw [hv, inner_smul_left, inner_smul_right] at h1
  have hvv : inner ℂ v v ≠ 0 := inner_self_ne_zero.mpr hne
  exact mul_right_cancel₀ hvv h1

lemma eigenspace_orthogonal {K : H →L[ℂ] H} (hK : K.IsSymmetric) {μ ν : ℂ} (hne : μ ≠ ν)
    {u v : H} (hu : u ∈ Module.End.eigenspace K.toLinearMap μ)
    (hv : v ∈ Module.End.eigenspace K.toLinearMap ν) :
    inner ℂ u v = 0 := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hKu : K u = μ • u := Module.End.mem_eigenspace_iff.mp hu
    have hKv : K v = ν • v := Module.End.mem_eigenspace_iff.mp hv
    have hreal : (starRingEnd ℂ) μ = μ := eigenvalue_conj_eq hK hKu hu0
    have hsym : inner ℂ (K u) v = inner ℂ u (K v) := hK u v
    rw [hKu, hKv, inner_smul_left, inner_smul_right, hreal] at hsym
    have hsub : (μ - ν) * inner ℂ u v = 0 := by
      linear_combination hsym
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

lemma eigenComponent_residual {K : H →L[ℂ] H} (hK : K.IsSymmetric) (μ z : ℂ) (x : H) :
    eigenComponent K μ (K x - z • x) = (μ - z) • eigenComponent K μ x := by
  set E := Module.End.eigenspace K.toLinearMap μ
  set lhs := eigenComponent K μ (K x - z • x)
  set rhs := (μ - z) • eigenComponent K μ x
  have hlhs : lhs ∈ E := eigenComponent_mem K μ (K x - z • x)
  have hrhs : rhs ∈ E := E.smul_mem (μ - z) (eigenComponent_mem K μ x)
  have hdiff : lhs - rhs ∈ E := E.sub_mem hlhs hrhs
  have hinner : ∀ v ∈ E, inner ℂ v (lhs - rhs) = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; simp
    · have hKv : K v = μ • v := Module.End.mem_eigenspace_iff.mp hv
      have hreal : (starRingEnd ℂ) μ = μ := eigenvalue_conj_eq hK hKv hv0
      have hsym : inner ℂ (K v) x = inner ℂ v (K x) := hK v x
      rw [inner_sub_right, inner_eigenComponent_eq hv, inner_sub_right, ← hsym, hKv,
          inner_smul_left, hreal, inner_smul_right, inner_smul_right, inner_eigenComponent_eq hv]
      ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hinner (lhs - rhs) hdiff))

lemma sum_norm_sq_eigenComponent_le {K : H →L[ℂ] H} (hK : K.IsSymmetric)
    (F : Finset ℂ) (y : H) :
    ∑ μ ∈ F, ‖eigenComponent K μ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  let s : H := ∑ μ ∈ F, eigenComponent K μ y
  have hpair : ∀ μ ∈ F, ∀ ν ∈ F, μ ≠ ν →
      inner ℂ (eigenComponent K μ y) (eigenComponent K ν y) = 0 :=
    fun μ _ ν _ hne =>
      eigenspace_orthogonal hK hne (eigenComponent_mem K μ y) (eigenComponent_mem K ν y)
  have hs_norm : ‖s‖ ^ 2 = ∑ μ ∈ F, ‖eigenComponent K μ y‖ ^ 2 := by
    have hinner : inner ℂ s s = ∑ μ ∈ F, ((‖eigenComponent K μ y‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [s]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [inner_sum]
      rw [Finset.sum_eq_single μ]
      · exact inner_self_eq_ofReal_norm_sq _
      · intro ν hν hne
        exact hpair μ hμ ν hν (Ne.symm hne)
      · intro hnot; exact False.elim (hnot hμ)
    have hre := congr_arg Complex.re hinner
    rw [inner_self_re] at hre
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre
  have hinner_sy : inner ℂ s y = ∑ μ ∈ F, ((‖eigenComponent K μ y‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [s]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← inner_eigenComponent_eq (eigenComponent_mem K μ y), inner_self_eq_ofReal_norm_sq]
  have hnn : 0 ≤ ‖y - s‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq (𝕜 := ℂ)] at hnn
  have hre_ys : RCLike.re (inner ℂ y s) = ∑ μ ∈ F, ‖eigenComponent K μ y‖ ^ 2 := by
    change (inner ℂ y s).re = _
    rw [← inner_conj_symm, Complex.conj_re]
    have h := congr_arg Complex.re hinner_sy
    simp only [Complex.re_sum, Complex.ofReal_re] at h
    exact h
  rw [hs_norm, hre_ys] at hnn
  linarith

lemma part1 {K : H →L[ℂ] H} (hK : K.IsSymmetric) {x : H} {z : ℂ} {ε δ : ℝ}
    (hres : ‖K x - z • x‖ ≤ ε) (hδ : 0 < δ) :
    (∑' μ : ℂ, if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤ (ε / δ) ^ 2 := by
  set y := K x - z • x
  have hfin : ∀ F : Finset ℂ,
      ∑ μ ∈ F, (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤ (ε / δ) ^ 2 := by
    intro F
    have hterm : ∀ μ ∈ F,
        δ ^ 2 * (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤
          ‖eigenComponent K μ y‖ ^ 2 := by
      intro μ _
      split_ifs with hle
      · rw [eigenComponent_residual hK μ z x, norm_smul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hle 2) (sq_nonneg _)
      · rw [mul_zero]; exact sq_nonneg _
    have hsum_le : δ ^ 2 * ∑ μ ∈ F, (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) ≤
        ε ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ μ ∈ F, δ ^ 2 * (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0)
          ≤ ∑ μ ∈ F, ‖eigenComponent K μ y‖ ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ‖y‖ ^ 2 := sum_norm_sq_eigenComponent_le hK F y
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hres 2
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hδ)]
    linarith
  have hnn : ∀ μ : ℂ, 0 ≤ (if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) := fun μ => by
    split_ifs <;> positivity
  have hsumm : Summable (fun μ : ℂ => if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0) :=
    summable_of_sum_le hnn hfin
  exact hsumm.tsum_le_of_sum_le hfin

lemma symmetric_norm_le_of_quadratic {T : H →L[ℂ] H} (hT : T.IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ u : H, ‖u‖ = 1 → ‖inner ℂ u (T u)‖ ≤ M) :
    ‖T‖ ≤ M := by
  have hquad_all : ∀ u : H, ‖inner ℂ u (T u)‖ ≤ M * ‖u‖ ^ 2 := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let w : H := ((‖u‖⁻¹ : ℝ) : ℂ) • u
      have hw : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
            inv_mul_cancel₀ hnorm_pos.ne']
      have h1 := hquad w hw
      dsimp only [w] at h1
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos)] at h1
      have h2 : (‖u‖⁻¹ * (‖u‖⁻¹ * ‖inner ℂ u (T u)‖)) * ‖u‖ ^ 2 ≤ M * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have heq : (‖u‖⁻¹ * (‖u‖⁻¹ * ‖inner ℂ u (T u)‖)) * ‖u‖ ^ 2 = ‖inner ℂ u (T u)‖ := by
        field_simp [hnorm_pos.ne']
      linarith
  refine ContinuousLinearMap.opNorm_le_bound T hM fun x => ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; positivity
  · by_cases hx : x = 0
    · subst hx; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
      let u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      let v : H := ((‖T x‖⁻¹ : ℝ) : ℂ) • T x
      have hu : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
            inv_mul_cancel₀ hx_pos.ne']
      have hv : ‖v‖ = 1 := by
        dsimp only [v]
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTx_pos),
            inv_mul_cancel₀ hTx_pos.ne']
      have hpol : inner ℂ (u + v) (T (u + v)) - inner ℂ (u - v) (T (u - v)) =
          2 * (inner ℂ u (T v) + inner ℂ v (T u)) := by
        rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
            inner_sub_left, inner_sub_right, inner_sub_right]
        ring
      have hsym_uv : inner ℂ u (T v) = star (inner ℂ v (T u)) := by
        have hsym : inner ℂ (T u) v = inner ℂ u (T v) := hT u v
        rw [← hsym, ← inner_conj_symm]
        rfl
      have hre_pol : 4 * (inner ℂ v (T u)).re =
          (inner ℂ (u + v) (T (u + v))).re - (inner ℂ (u - v) (T (u - v))).re := by
        have h := congr_arg Complex.re hpol
        have h2 : (2 : ℂ) * (inner ℂ u (T v) + inner ℂ v (T u)) =
            ((2 : ℝ) : ℂ) * (inner ℂ u (T v) + inner ℂ v (T u)) := by norm_num
        rw [h2, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re, hsym_uv,
            Complex.star_def, Complex.conj_re] at h
        linarith
      have hre_vu : (inner ℂ v (T u)).re = ‖T x‖ / ‖x‖ := by
        dsimp only [u, v]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            inner_self_eq_ofReal_norm_sq]
        have hre : (((‖T x‖⁻¹ : ℝ) : ℂ) * (((‖x‖⁻¹ : ℝ) : ℂ) * ((‖T x‖ ^ 2 : ℝ) : ℂ))).re =
            ‖T x‖⁻¹ * (‖x‖⁻¹ * ‖T x‖ ^ 2) := by
          norm_cast
        rw [hre]
        field_simp [hx_pos.ne', hTx_pos.ne']
      have hbd1 : (inner ℂ (u + v) (T (u + v))).re ≤ M * ‖u + v‖ ^ 2 :=
        (Complex.re_le_norm _).trans (hquad_all (u + v))
      have hbd2 : -(inner ℂ (u - v) (T (u - v))).re ≤ M * ‖u - v‖ ^ 2 := by
        have := (Complex.abs_re_le_norm (inner ℂ (u - v) (T (u - v)))).trans (hquad_all (u - v))
        linarith [neg_le_abs (inner ℂ (u - v) (T (u - v))).re]
      have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        have h1 := norm_add_sq (𝕜 := ℂ) u v
        have h2 := norm_sub_sq (𝕜 := ℂ) u v
        linarith
      have hle4 : 4 * (‖T x‖ / ‖x‖) ≤ 4 * M := by
        calc 4 * (‖T x‖ / ‖x‖)
            = (inner ℂ (u + v) (T (u + v))).re - (inner ℂ (u - v) (T (u - v))).re := by
                rw [← hre_vu, hre_pol]
          _ ≤ M * ‖u + v‖ ^ 2 + M * ‖u - v‖ ^ 2 := by linarith
          _ = M * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by ring
          _ = M * (2 * (1 ^ 2 + 1 ^ 2)) := by rw [hpara, hu, hv]
          _ = 4 * M := by ring
      have hdiv : ‖T x‖ / ‖x‖ ≤ M := by linarith
      exact (div_le_iff₀ hx_pos).mp hdiv

lemma exists_nonzero_eigenvector_of_compact_symm {K : H →L[ℂ] H}
    (hK_comp : IsCompactOperator K) (hK_sym : K.IsSymmetric)
    (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (hM_inv : ∀ u ∈ Mᗮ, K u ∈ Mᗮ)
    (hT_ne : K.comp Mᗮ.starProjection ≠ 0) :
    ∃ (μ : ℂ) (v : H), μ ≠ 0 ∧ v ≠ 0 ∧ v ∈ Mᗮ ∧ K v = μ • v := by
  set T : H →L[ℂ] H := K.comp Mᗮ.starProjection
  have hT_sym : T.IsSymmetric := by
    intro a b
    dsimp only [T, ContinuousLinearMap.comp_apply]
    have hKa : K (Mᗮ.starProjection a) ∈ Mᗮ := hM_inv _ (Submodule.starProjection_apply_mem Mᗮ a)
    have hKb : K (Mᗮ.starProjection b) ∈ Mᗮ := hM_inv _ (Submodule.starProjection_apply_mem Mᗮ b)
    have h1 : inner ℂ (K (Mᗮ.starProjection a)) b =
        inner ℂ (K (Mᗮ.starProjection a)) (Mᗮ.starProjection b) := by
      have horth := Submodule.sub_starProjection_mem_orthogonal (K := Mᗮ) b
      have h0 : inner ℂ (K (Mᗮ.starProjection a)) (b - Mᗮ.starProjection b) = 0 :=
        horth _ hKa
      rw [inner_sub_right, sub_eq_zero] at h0
      exact h0
    have h2 : inner ℂ a (K (Mᗮ.starProjection b)) =
        inner ℂ (Mᗮ.starProjection a) (K (Mᗮ.starProjection b)) := by
      have horth := Submodule.sub_starProjection_mem_orthogonal (K := Mᗮ) a
      have h0 : inner ℂ (a - Mᗮ.starProjection a) (K (Mᗮ.starProjection b)) = 0 := by
        have hs := congr_arg (starRingEnd ℂ) (horth _ hKb)
        rw [inner_conj_symm, map_zero] at hs
        exact hs
      rw [inner_sub_left, sub_eq_zero] at h0
      exact h0
    change inner ℂ (K (Mᗮ.starProjection a)) b = inner ℂ a (K (Mᗮ.starProjection b))
    rw [h1, h2]
    exact hK_sym _ _
  have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT_ne
  -- Choose sequence u_n with ‖u_n‖ = 1 and ‖⟨u_n, T u_n⟩‖ → ‖T‖
  have hex : ∀ n : ℕ, ∃ u : H, ‖u‖ = 1 ∧ ‖T‖ - 1 / ((n : ℝ) + 1) < ‖inner ℂ u (T u)‖ := by
    intro n
    by_contra hall
    push Not at hall
    have hbd : ‖T‖ ≤ max (‖T‖ - 1 / ((n : ℝ) + 1)) 0 :=
      symmetric_norm_le_of_quadratic hT_sym (le_max_right _ _)
        (fun u hu => (hall u hu).trans (le_max_left _ _))
    have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    rcases max_choice (‖T‖ - 1 / ((n : ℝ) + 1)) 0 with hmax | hmax
    · rw [hmax] at hbd; linarith
    · rw [hmax] at hbd; linarith
  choose u hu_norm hu_gt using hex
  have hreal_inner : ∀ n : ℕ, (inner ℂ (u n) (T (u n))).im = 0 := fun n => by
    have h : inner ℂ (T (u n)) (u n) = inner ℂ (u n) (T (u n)) := hT_sym (u n) (u n)
    rw [← inner_conj_symm] at h
    have him := congr_arg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  have hnorm_inner : ∀ n : ℕ, ‖inner ℂ (u n) (T (u n))‖ = |(inner ℂ (u n) (T (u n))).re| := fun n => by
    have heq : inner ℂ (u n) (T (u n)) = (((inner ℂ (u n) (T (u n))).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [hreal_inner n])
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hle_T : ∀ n : ℕ, |(inner ℂ (u n) (T (u n))).re| ≤ ‖T‖ := fun n => by
    rw [← hnorm_inner n]
    calc ‖inner ℂ (u n) (T (u n))‖ ≤ ‖u n‖ * ‖T (u n)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u n‖ * (‖T‖ * ‖u n‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ := by rw [hu_norm n]; ring
  -- Pick a sign λ ∈ {‖T‖, -‖T‖} attained infinitely often
  have hsign : ∃ (lam : ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧ (lam = ‖T‖ ∨ lam = -‖T‖) ∧
      Tendsto (fun k => (inner ℂ (u (ψ k)) (T (u (ψ k)))).re) atTop (𝓝 lam) := by
    have hpos_or_neg : (∀ N : ℕ, ∃ n ≥ N, 0 ≤ (inner ℂ (u n) (T (u n))).re) ∨
        (∀ N : ℕ, ∃ n ≥ N, (inner ℂ (u n) (T (u n))).re ≤ 0) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨N1, hN1⟩, ⟨N2, hN2⟩⟩ := hboth
      have h1 := hN1 (max N1 N2) (le_max_left _ _)
      have h2 := hN2 (max N1 N2) (le_max_right _ _)
      linarith
    rcases hpos_or_neg with hfreq | hfreq
    · obtain ⟨ψ, hψ_mono, hψ_nn⟩ := extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
      refine ⟨‖T‖, ψ, hψ_mono, Or.inl rfl, ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun k => ‖T‖ - 1 / ((ψ k : ℝ) + 1)) (h := fun _ => ‖T‖) ?_ tendsto_const_nhds ?_ ?_
      · have hzero : Tendsto (fun k : ℕ => 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
          have htop : Tendsto (fun k : ℕ => (ψ k : ℝ) + 1) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop htop
        simpa using tendsto_const_nhds.sub hzero
      · intro k
        have hgt := hu_gt (ψ k)
        rw [hnorm_inner (ψ k), abs_of_nonneg (hψ_nn k)] at hgt
        exact hgt.le
      · intro k
        have hle := hle_T (ψ k)
        rw [abs_of_nonneg (hψ_nn k)] at hle
        exact hle
    · obtain ⟨ψ, hψ_mono, hψ_np⟩ := extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
      refine ⟨-‖T‖, ψ, hψ_mono, Or.inr rfl, ?_⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ => -‖T‖) (h := fun k => -(‖T‖ - 1 / ((ψ k : ℝ) + 1))) tendsto_const_nhds ?_ ?_ ?_
      · have hzero : Tendsto (fun k : ℕ => 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
          have htop : Tendsto (fun k : ℕ => (ψ k : ℝ) + 1) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
          exact tendsto_const_nhds.div_atTop htop
        simpa using (tendsto_const_nhds.sub hzero).neg
      · intro k
        have hle := hle_T (ψ k)
        rw [abs_of_nonpos (hψ_np k)] at hle
        linarith
      · intro k
        have hgt := hu_gt (ψ k)
        rw [hnorm_inner (ψ k), abs_of_nonpos (hψ_np k)] at hgt
        linarith
  obtain ⟨lam, ψ, _, hlam_cases, hlam_lim⟩ := hsign
  have hlam_sq : lam ^ 2 = ‖T‖ ^ 2 := by
    rcases hlam_cases with rfl | rfl <;> ring
  have hlam_ne : (lam : ℂ) ≠ 0 := by
    have : lam ≠ 0 := by rcases hlam_cases with rfl | rfl <;> linarith
    exact_mod_cast this
  -- Show T (u (ψ k)) - lam • u (ψ k) → 0
  have hres_zero : Tendsto (fun k => T (u (ψ k)) - (lam : ℂ) • u (ψ k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_lim : Tendsto (fun k => ‖T (u (ψ k)) - (lam : ℂ) • u (ψ k)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => sq_nonneg _) (g := fun k => 2 * lam ^ 2 - 2 * lam * (inner ℂ (u (ψ k)) (T (u (ψ k)))).re) ?_ ?_
      · intro k
        rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm (ψ k),
            mul_one, sq_abs]
        have hTu_le : ‖T (u (ψ k))‖ ^ 2 ≤ lam ^ 2 := by
          rw [hlam_sq]
          have h1 := T.le_opNorm (u (ψ k))
          rw [hu_norm (ψ k), mul_one] at h1
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hin : RCLike.re (inner ℂ (T (u (ψ k))) ((lam : ℂ) • u (ψ k))) =
            lam * (inner ℂ (u (ψ k)) (T (u (ψ k)))).re := by
          change (inner ℂ (T (u (ψ k))) ((lam : ℂ) • u (ψ k))).re = _
          rw [inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm, Complex.conj_re]
        rw [hin]
        linarith
      · have h0 : 2 * lam ^ 2 - 2 * lam * lam = 0 := by ring
        rw [← h0]
        exact (tendsto_const_nhds (x := 2 * lam ^ 2)).sub (hlam_lim.const_mul (2 * lam))
    have hsqrt : Tendsto (fun k => Real.sqrt (‖T (u (ψ k)) - (lam : ℂ) • u (ψ k)‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k => Real.sqrt_sq (norm_nonneg _)
  -- Extract convergent subsequence of T (u (ψ k)) using compactness of K
  have hcomp_cl : IsCompact (closure (K '' Metric.closedBall (0 : H) 1)) :=
    hK_comp.isCompact_closure_image_closedBall 1
  have hmem_cl : ∀ k : ℕ, T (u (ψ k)) ∈ closure (K '' Metric.closedBall (0 : H) 1) := fun k => by
    refine subset_closure ⟨Mᗮ.starProjection (u (ψ k)), ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖Mᗮ.starProjection (u (ψ k))‖ ≤ ‖u (ψ k)‖ :=
          Submodule.norm_starProjection_apply_le _ _
      _ = 1 := hu_norm (ψ k)
  obtain ⟨w, _, φ, hφ_mono, hw_lim⟩ := hcomp_cl.tendsto_subseq hmem_cl
  -- Deduce u (ψ (φ j)) → lam⁻¹ • w
  let v : H := (lam : ℂ)⁻¹ • w
  have hv_lim : Tendsto (fun j => u (ψ (φ j))) atTop (𝓝 v) := by
    have hsub : Tendsto (fun j => T (u (ψ (φ j))) - (T (u (ψ (φ j))) - (lam : ℂ) • u (ψ (φ j))))
        atTop (𝓝 (w - 0)) :=
      hw_lim.sub (hres_zero.comp hφ_mono.tendsto_atTop)
    rw [sub_zero] at hsub
    have h1 : Tendsto (fun j => (lam : ℂ) • u (ψ (φ j))) atTop (𝓝 w) :=
      hsub.congr fun j => by abel
    have h2 : Tendsto (fun j => (lam : ℂ)⁻¹ • ((lam : ℂ) • u (ψ (φ j)))) atTop (𝓝 v) :=
      h1.const_smul (lam : ℂ)⁻¹
    exact h2.congr fun j => by rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
  have hv_norm : ‖v‖ = 1 := by
    have hnorm_lim := hv_lim.norm
    have hconst : (fun j : ℕ => ‖u (ψ (φ j))‖) = fun _ => (1 : ℝ) := funext fun j => hu_norm _
    rw [hconst] at hnorm_lim
    exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hTv : T v = (lam : ℂ) • v := by
    have hTv_lim : Tendsto (fun j => T (u (ψ (φ j)))) atTop (𝓝 (T v)) :=
      (T.continuous.tendsto v).comp hv_lim
    have hTw : T v = w := tendsto_nhds_unique hTv_lim hw_lim
    rw [hTw]
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
  have hv_M : v ∈ Mᗮ := by
    have hTv_M : T v ∈ Mᗮ := hM_inv _ (Submodule.starProjection_apply_mem Mᗮ v)
    have hv_eq : v = (lam : ℂ)⁻¹ • T v := by
      rw [hTv, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    rw [hv_eq]
    exact Mᗮ.smul_mem _ hTv_M
  have hKv : K v = (lam : ℂ) • v := by
    have hPv : Mᗮ.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv_M
    have h1 : T v = K v := by
      dsimp only [T, ContinuousLinearMap.comp_apply]
      rw [hPv]
    rw [← h1, hTv]
  exact ⟨(lam : ℂ), v, hlam_ne, hv_ne, hv_M, hKv⟩

lemma eigenspace_span_orthogonal_eq_bot {K : H →L[ℂ] H}
    (hK_comp : IsCompactOperator K) (hK_sym : K.IsSymmetric) :
    ((⨆ μ : ℂ, Module.End.eigenspace K.toLinearMap μ).topologicalClosure)ᗮ = ⊥ := by
  set M := (⨆ μ : ℂ, Module.End.eigenspace K.toLinearMap μ).topologicalClosure
  have hM_closed : IsClosed (M : Set H) :=
    Submodule.isClosed_topologicalClosure (⨆ μ : ℂ, Module.End.eigenspace K.toLinearMap μ)
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hM_le : ∀ μ : ℂ, Module.End.eigenspace K.toLinearMap μ ≤ M := fun μ =>
    (le_iSup (fun ν : ℂ => Module.End.eigenspace K.toLinearMap ν) μ).trans
      (Submodule.le_topologicalClosure _)
  have hK_maps_M : ∀ u ∈ M, K u ∈ M := by
    intro u hu
    have hpre : (⨆ μ : ℂ, Module.End.eigenspace K.toLinearMap μ) ≤ M.comap K.toLinearMap := by
      refine iSup_le fun μ v hv => ?_
      change K v ∈ M
      have hKv : K v = μ • v := Module.End.mem_eigenspace_iff.mp hv
      rw [hKv]
      exact M.smul_mem μ (hM_le μ hv)
    have hcl_closed : IsClosed (M.comap K.toLinearMap : Set H) :=
      hM_closed.preimage K.continuous
    have hcl_le : M ≤ M.comap K.toLinearMap :=
      Submodule.topologicalClosure_minimal _ hpre hcl_closed
    exact hcl_le hu
  have hM_inv : ∀ u ∈ Mᗮ, K u ∈ Mᗮ := by
    intro u hu v hv
    have hsym : inner ℂ (K v) u = inner ℂ v (K u) := hK_sym v u
    rw [← hsym]
    exact hu (K v) (hK_maps_M v hv)
  have hT_zero : K.comp Mᗮ.starProjection = 0 := by
    by_contra hne
    obtain ⟨μ, v, _, hv_ne, hv_M, hKv⟩ :=
      exists_nonzero_eigenvector_of_compact_symm hK_comp hK_sym M hM_inv hne
    have hv_in_M : v ∈ M := hM_le μ (Module.End.mem_eigenspace_iff.mpr hKv)
    have h0 : inner ℂ v v = 0 := hv_M v hv_in_M
    exact hv_ne (inner_self_eq_zero.mp h0)
  rw [eq_bot_iff]
  intro u hu
  have hPu : Mᗮ.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr hu
  have hKu : K u = 0 := by
    have h := congr_arg (fun L : H →L[ℂ] H => L u) hT_zero
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, hPu] at h
    exact h
  have hu_M : u ∈ M := hM_le 0 (Module.End.mem_eigenspace_iff.mpr (by simpa using hKu))
  have h0 : inner ℂ u u = 0 := hu u hu_M
  exact inner_self_eq_zero.mp h0

lemma parseval_eigenComponent {K : H →L[ℂ] H}
    (hK_comp : IsCompactOperator K) (hK_sym : K.IsSymmetric) (x : H) :
    (∑' μ : ℂ, ‖eigenComponent K μ x‖ ^ 2) = ‖x‖ ^ 2 := by
  -- Show HasSum (fun μ => eigenComponent K μ x) x
  have hsumm_sq : Summable (fun μ : ℂ => ‖eigenComponent K μ x‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (fun F => sum_norm_sq_eigenComponent_le hK_sym F x)
  have hcauchy : CauchySeq (fun F : Finset ℂ => ∑ μ ∈ F, eigenComponent K μ x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsq_cauchy : CauchySeq (fun F : Finset ℂ => ∑ μ ∈ F, ‖eigenComponent K μ x‖ ^ 2) :=
      hsumm_sq.hasSum.cauchySeq
    rw [Metric.cauchySeq_iff] at hsq_cauchy
    obtain ⟨F0, hF0⟩ := hsq_cauchy (ε ^ 2 / 4) (by positivity)
    refine ⟨F0, fun F1 hF1 F2 hF2 => ?_⟩
    -- Compare both F1 and F2 to F0 via triangle inequality
    have hdist_F0 : ∀ F : Finset ℂ, F0 ⊆ F →
        dist (∑ μ ∈ F, eigenComponent K μ x) (∑ μ ∈ F0, eigenComponent K μ x) < ε / 2 := by
      intro F hF
      rw [dist_eq_norm]
      have hdiff : (∑ μ ∈ F, eigenComponent K μ x) - (∑ μ ∈ F0, eigenComponent K μ x) =
          ∑ μ ∈ F \ F0, eigenComponent K μ x := by
        rw [← Finset.sum_sdiff hF]; abel
      rw [hdiff]
      have hsq : ‖∑ μ ∈ F \ F0, eigenComponent K μ x‖ ^ 2 =
          ∑ μ ∈ F \ F0, ‖eigenComponent K μ x‖ ^ 2 := by
        have hinner : inner ℂ (∑ μ ∈ F \ F0, eigenComponent K μ x)
            (∑ μ ∈ F \ F0, eigenComponent K μ x) =
            ∑ μ ∈ F \ F0, ((‖eigenComponent K μ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun μ hμ => ?_
          rw [inner_sum, Finset.sum_eq_single μ]
          · exact inner_self_eq_ofReal_norm_sq _
          · intro ν hν hne
            exact eigenspace_orthogonal hK_sym (Ne.symm hne)
              (eigenComponent_mem K μ x) (eigenComponent_mem K ν x)
          · intro hnot; exact False.elim (hnot hμ)
        have hre := congr_arg Complex.re hinner
        rw [inner_self_re] at hre
        simp only [Complex.re_sum, Complex.ofReal_re] at hre
        exact hre
      have hdiff_sq : ∑ μ ∈ F \ F0, ‖eigenComponent K μ x‖ ^ 2 =
          (∑ μ ∈ F, ‖eigenComponent K μ x‖ ^ 2) - (∑ μ ∈ F0, ‖eigenComponent K μ x‖ ^ 2) := by
        rw [← Finset.sum_sdiff hF]; ring
      have hlt : ∑ μ ∈ F \ F0, ‖eigenComponent K μ x‖ ^ 2 < ε ^ 2 / 4 := by
        have h := hF0 F hF F0 le_rfl
        rw [Real.dist_eq, ← hdiff_sq,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
        exact h
      have hsq_lt : ‖∑ μ ∈ F \ F0, eigenComponent K μ x‖ ^ 2 < (ε / 2) ^ 2 := by
        rw [hsq]; linarith
      nlinarith [norm_nonneg (∑ μ ∈ F \ F0, eigenComponent K μ x)]
    calc dist (∑ μ ∈ F1, eigenComponent K μ x) (∑ μ ∈ F2, eigenComponent K μ x)
        ≤ dist (∑ μ ∈ F1, eigenComponent K μ x) (∑ μ ∈ F0, eigenComponent K μ x) +
          dist (∑ μ ∈ F0, eigenComponent K μ x) (∑ μ ∈ F2, eigenComponent K μ x) :=
            dist_triangle _ _ _
      _ = dist (∑ μ ∈ F1, eigenComponent K μ x) (∑ μ ∈ F0, eigenComponent K μ x) +
          dist (∑ μ ∈ F2, eigenComponent K μ x) (∑ μ ∈ F0, eigenComponent K μ x) := by
            rw [dist_comm (∑ μ ∈ F0, eigenComponent K μ x)]
      _ < ε / 2 + ε / 2 := add_lt_add (hdist_F0 F1 hF1) (hdist_F0 F2 hF2)
      _ = ε := by ring
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hHasSum : HasSum (fun μ : ℂ => eigenComponent K μ x) s := hs
  -- Show x - s ∈ Mᗮ, hence s = x
  set M := (⨆ μ : ℂ, Module.End.eigenspace K.toLinearMap μ).topologicalClosure
  have hxs_orth : x - s ∈ Mᗮ := by
    have hpre : (⨆ μ : ℂ, Module.End.eigenspace K.toLinearMap μ) ≤
        (Submodule.span ℂ {x - s})ᗮ := by
      refine iSup_le fun μ v hv => ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hlim : Tendsto (fun F : Finset ℂ => inner ℂ v (∑ ν ∈ F, eigenComponent K ν x))
          atTop (𝓝 (inner ℂ v s)) :=
        ((innerSL ℂ v).continuous.tendsto s).comp hHasSum
      have hev : ∀ᶠ F : Finset ℂ in atTop,
          inner ℂ v (∑ ν ∈ F, eigenComponent K ν x) = inner ℂ v x := by
        filter_upwards [Filter.eventually_ge_atTop ({μ} : Finset ℂ)] with F hF
        have hμF : μ ∈ F := hF (Finset.mem_singleton_self μ)
        rw [inner_sum, Finset.sum_eq_single μ]
        · exact inner_eigenComponent_eq hv
        · intro ν _ hne
          exact eigenspace_orthogonal hK_sym (Ne.symm hne) hv (eigenComponent_mem K ν x)
        · intro hnot; exact False.elim (hnot hμF)
      have hvs : inner ℂ v s = inner ℂ v x :=
        tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      rw [inner_sub_right, hvs, sub_self]
    have hcl : M ≤ (Submodule.span ℂ {x - s})ᗮ :=
      Submodule.topologicalClosure_minimal _ hpre (Submodule.isClosed_orthogonal _)
    intro v hv
    have := hcl hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at this
    exact this
  have hbot := eigenspace_span_orthogonal_eq_bot hK_comp hK_sym
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hxs_orth
  subst hxs_orth
  -- Now take inner product with x
  have hlim : Tendsto (fun F : Finset ℂ => (inner ℂ (∑ μ ∈ F, eigenComponent K μ x) x).re)
      atTop (𝓝 (inner ℂ x x).re) :=
    (Complex.continuous_re.comp ((innerSL ℂ).flip x).continuous).tendsto x |>.comp hHasSum
  have heq : (fun F : Finset ℂ => (inner ℂ (∑ μ ∈ F, eigenComponent K μ x) x).re) =
      fun F : Finset ℂ => ∑ μ ∈ F, ‖eigenComponent K μ x‖ ^ 2 := by
    ext F
    rw [sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← inner_eigenComponent_eq (eigenComponent_mem K μ x), inner_self_re]
  rw [heq, inner_self_re] at hlim
  exact tendsto_nhds_unique hsumm_sq.hasSum hlim

end Mo324647Proof

theorem OMA.solution : type_of% @OMA.S_mo_324647.main := by
  intro H _ _ _ K hK_comp hK_sym x z ε hx hres
  refine ⟨fun δ hδ => Mo324647Proof.part1 hK_sym hres hδ, fun δ hεδ => ?_⟩
  have hε_nn : 0 ≤ ε := (norm_nonneg _).trans hres
  have hδ_pos : 0 < δ := lt_of_le_of_lt hε_nn hεδ
  by_contra hno
  push Not at hno
  have hzero_near : ∀ μ : ℂ, ‖μ - z‖ < δ → eigenComponent K μ x = 0 := by
    intro μ hlt
    have hv_eig : K (eigenComponent K μ x) = μ • eigenComponent K μ x :=
      Module.End.mem_eigenspace_iff.mp (Mo324647Proof.eigenComponent_mem K μ x)
    have h0 := hno μ (eigenComponent K μ x) hlt hv_eig
    rw [← Mo324647Proof.inner_eigenComponent_eq (Mo324647Proof.eigenComponent_mem K μ x)] at h0
    exact inner_self_eq_zero.mp h0
  have hfun_eq : (fun μ : ℂ => ‖eigenComponent K μ x‖ ^ 2) =
      fun μ : ℂ => if δ ≤ ‖μ - z‖ then ‖eigenComponent K μ x‖ ^ 2 else 0 := by
    ext μ
    split_ifs with hle
    · rfl
    · push Not at hle
      rw [hzero_near μ hle, norm_zero, zero_pow two_ne_zero]
  have hparseval := Mo324647Proof.parseval_eigenComponent hK_comp hK_sym x
  rw [hx, one_pow, hfun_eq] at hparseval
  have hpart1 := Mo324647Proof.part1 hK_sym hres hδ_pos
  rw [hparseval] at hpart1
  have hlt1 : (ε / δ) ^ 2 < 1 := by
    have hdiv : ε / δ < 1 := (div_lt_one hδ_pos).mpr hεδ
    have hdiv_nn : 0 ≤ ε / δ := div_nonneg hε_nn hδ_pos.le
    nlinarith
  linarith
