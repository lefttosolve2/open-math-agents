import OMAStatements.S_mo_486565
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Star

open MeasureTheory
open scoped ComplexConjugate Matrix

namespace Mo486565

open OMA.S_mo_486565

/-! ### Section 1: Abstract Jordan-block obstruction to weighted-shift form -/

private lemma not_unitaryConj_weightedShift
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : ClosedLinearOperator H) (e₀ : ℕ → H)
    (he_ne : ∀ n, e₀ n ≠ 0)
    (he_orth : Pairwise fun m n => inner ℂ (e₀ m) (e₀ n) = 0)
    (he_dense : Dense ((Submodule.span ℂ (Set.range e₀) : Submodule ℂ H) : Set H))
    (u v : H) (hu_ne : u ≠ 0)
    (hu_adj : ∀ x : D.domain, inner ℂ (D.toFun x) u = inner ℂ (x : H) ((2⁻¹ : ℂ) • u))
    (hv_adj : ∀ x : D.domain, inner ℂ (D.toFun x) v = inner ℂ (x : H) ((2⁻¹ : ℂ) • v + u))
    (hno_i : ∀ η : H,
      (∀ x : D.domain, inner ℂ (D.toFun x) η = inner ℂ (x : H) ((Complex.I / 2) • η)) → η = 0)
    (W : H ≃ₗᵢ[ℂ] H) (T : ClosedLinearOperator H) (lam : ℕ → ℂ) (ψ : ℕ → ℕ)
    (hWT : IsUnitaryConjugate W D T) (hT : HasWeightedShiftForm e₀ T lam ψ) : False := by
  classical
  let e : ℕ → H := fun n => ((‖e₀ n‖⁻¹ : ℝ) : ℂ) • e₀ n
  have he_on : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro m n
    simp only [e, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    by_cases hmn : m = n
    · subst hmn
      have hn : ((‖e₀ m‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (he_ne m))
      rw [inner_self_eq_norm_sq_to_K, if_pos rfl, Complex.ofReal_inv]
      exact (by field_simp [hn] :
        ((‖e₀ m‖ : ℝ) : ℂ)⁻¹ * (((‖e₀ m‖ : ℝ) : ℂ)⁻¹ * ((‖e₀ m‖ : ℝ) : ℂ) ^ 2) = 1)
    · rw [he_orth hmn, if_neg hmn, mul_zero, mul_zero]
  have hspan_eq : Submodule.span ℂ (Set.range e) = Submodule.span ℂ (Set.range e₀) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
      have hn : ((‖e₀ n‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (he_ne n))
      have : e₀ n = ((‖e₀ n‖ : ℝ) : ℂ) • e n := by
        simp only [e, smul_smul]; push_cast
        rw [mul_inv_cancel₀ hn, one_smul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have htop : ⊤ ≤ (Submodule.span ℂ (Set.range e)).topologicalClosure := by
    rw [hspan_eq]; intro x _; exact he_dense x
  let B : HilbertBasis ℕ ℂ H := HilbertBasis.mk he_on htop
  have hB : ∀ n, B n = e n := fun n => by simp [B]
  let μ : ℕ → ℂ := fun n => lam n * ((‖e₀ (ψ n)‖ / ‖e₀ n‖ : ℝ) : ℂ)
  have hTe : ∀ n, ∃ hn : e n ∈ T.domain, T.toFun ⟨e n, hn⟩ = μ n • e (ψ n) := fun n => by
    obtain ⟨hn0, hfn0⟩ := hT.1 n
    refine ⟨T.domain.smul_mem _ hn0, ?_⟩
    have : (⟨e n, T.domain.smul_mem _ hn0⟩ : T.domain) =
        ((‖e₀ n‖⁻¹ : ℝ) : ℂ) • ⟨e₀ n, hn0⟩ := rfl
    rw [this, map_smul, hfn0]
    have hψ : ((‖e₀ (ψ n)‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (he_ne (ψ n)))
    simp only [e, μ, smul_smul]; push_cast; field_simp [hψ]
  have hTadj_u : ∀ x : T.domain, inner ℂ (T.toFun x) (W u) = (2⁻¹ : ℂ) * inner ℂ (x : H) (W u) := by
    intro x
    have hx' : W.symm (x : H) ∈ D.domain := (hWT.1 (x : H)).mp x.2
    rw [hWT.2 (x : H) x.2 hx', W.inner_map_map, hu_adj ⟨W.symm (x : H), hx'⟩,
      inner_smul_right, ← W.inner_map_map, W.apply_symm_apply]
  have hTadj_v : ∀ x : T.domain,
      inner ℂ (T.toFun x) (W v) = (2⁻¹ : ℂ) * inner ℂ (x : H) (W v) + inner ℂ (x : H) (W u) := by
    intro x
    have hx' : W.symm (x : H) ∈ D.domain := (hWT.1 (x : H)).mp x.2
    rw [hWT.2 (x : H) x.2 hx', W.inner_map_map, hv_adj ⟨W.symm (x : H), hx'⟩,
      inner_add_right, inner_smul_right, ← W.inner_map_map (W.symm (x : H)) v,
      ← W.inner_map_map (W.symm (x : H)) u, W.apply_symm_apply]
  let a : ℕ → ℂ := fun n => inner ℂ (e n) (W u)
  let gv : ℕ → ℂ := fun n => inner ℂ (e n) (W v)
  have ha_rec : ∀ n, conj (μ n) * a (ψ n) = (2⁻¹ : ℂ) * a n := fun n => by
    obtain ⟨hn, hfn⟩ := hTe n
    have h := hTadj_u ⟨e n, hn⟩
    rwa [hfn, inner_smul_left] at h
  have hv_rec : ∀ n, conj (μ n) * gv (ψ n) = (2⁻¹ : ℂ) * gv n + a n := fun n => by
    obtain ⟨hn, hfn⟩ := hTe n
    have h := hTadj_v ⟨e n, hn⟩
    rwa [hfn, inner_smul_left] at h
  have hex_n0 : ∃ n₀ : ℕ, a n₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : B.repr (W u) = B.repr 0 := by
      ext n; rw [map_zero, B.repr_apply_apply, hB]; exact hall n
    exact hu_ne (W.injective (by simpa only [map_zero] using B.repr.injective h0))
  obtain ⟨n₀, hn₀⟩ := hex_n0
  have horb : ∀ j : ℕ, a (ψ^[j] n₀) ≠ 0 ∧
      gv (ψ^[j] n₀) / a (ψ^[j] n₀) = gv n₀ / a n₀ + 2 * (j : ℂ) := by
    intro j; induction j with
    | zero => simp [hn₀]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      set m := ψ^[j] n₀
      have hne : conj (μ m) * a (ψ m) ≠ 0 := by
        rw [ha_rec m]; exact mul_ne_zero (by norm_num) ih.1
      have hμ_ne : conj (μ m) ≠ 0 := left_ne_zero_of_mul hne
      have ha_ne : a (ψ m) ≠ 0 := right_ne_zero_of_mul hne
      refine ⟨ha_ne, ?_⟩
      have hdiv : gv (ψ m) / a (ψ m) = gv m / a m + 2 := by
        calc gv (ψ m) / a (ψ m)
            = (conj (μ m) * gv (ψ m)) / (conj (μ m) * a (ψ m)) :=
              (mul_div_mul_left _ _ hμ_ne).symm
          _ = ((2⁻¹ : ℂ) * gv m + a m) / ((2⁻¹ : ℂ) * a m) := by rw [hv_rec m, ha_rec m]
          _ = gv m / a m + 2 := by have := ih.1; field_simp [this]
      rw [hdiv, ih.2]; push_cast; ring
  have horb_inj : Function.Injective (fun j : ℕ => ψ^[j] n₀) := by
    intro j₁ j₂ hj
    have h1 := (horb j₁).2; have h2 := (horb j₂).2
    dsimp only at hj; rw [hj, h2] at h1
    have hjc : (j₁ : ℂ) = (j₂ : ℂ) :=
      mul_left_cancel₀ (two_ne_zero' ℂ) (add_left_cancel h1.symm)
    exact Nat.cast_injective hjc
  let comp : Set ℕ := {n | ∃ p q : ℕ, ψ^[p] n = ψ^[q] n₀}
  have hcomp_iff : ∀ n, n ∈ comp ↔ ψ n ∈ comp := fun n =>
    ⟨fun ⟨p, q, hpq⟩ => ⟨p, q + 1, by
      rw [← Function.iterate_succ_apply ψ p n, Function.iterate_succ_apply' ψ p n, hpq,
        ← Function.iterate_succ_apply' ψ q n₀]⟩,
     fun ⟨p, q, hpq⟩ => ⟨p + 1, q, by rwa [Function.iterate_succ_apply]⟩⟩
  let ht : ∀ n, n ∈ comp → ℤ := fun n hn => (hn.choose_spec.choose : ℤ) - (hn.choose : ℤ)
  have hht_spec : ∀ (n : ℕ) (hn : n ∈ comp) (p q : ℕ),
      ψ^[p] n = ψ^[q] n₀ → ht n hn = (q : ℤ) - (p : ℤ) := by
    intro n hn p q hpq
    set p₀ := hn.choose; set q₀ := hn.choose_spec.choose
    have h₀ : ψ^[p₀] n = ψ^[q₀] n₀ := hn.choose_spec.choose_spec
    have heq : ψ^[p + q₀] n₀ = ψ^[p₀ + q] n₀ := by
      rw [Function.iterate_add_apply, ← h₀, ← Function.iterate_add_apply, add_comm p p₀,
        Function.iterate_add_apply, hpq, ← Function.iterate_add_apply]
    have hnat : p + q₀ = p₀ + q := horb_inj heq
    change (q₀ : ℤ) - (p₀ : ℤ) = (q : ℤ) - (p : ℤ); omega
  have hn0_mem : n₀ ∈ comp := ⟨0, 0, rfl⟩
  have hht_step : ∀ (n : ℕ) (hn : n ∈ comp),
      ht (ψ n) ((hcomp_iff n).mp hn) = ht n hn + 1 := by
    intro n hn
    set p := hn.choose; set q := hn.choose_spec.choose
    have hpq : ψ^[p] n = ψ^[q] n₀ := hn.choose_spec.choose_spec
    have hψpq : ψ^[p] (ψ n) = ψ^[q + 1] n₀ := by
      rw [← Function.iterate_succ_apply ψ p n, Function.iterate_succ_apply' ψ p n, hpq,
        ← Function.iterate_succ_apply' ψ q n₀]
    rw [hht_spec (ψ n) _ p (q + 1) hψpq, hht_spec n hn p q hpq]; push_cast; ring
  let c : ℕ → ℂ := fun n => if hn : n ∈ comp then Complex.I ^ ht n hn * a n else 0
  have hc_lp : Memℓp c 2 := by
    have h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff h2pos]
    refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun n => ?_)
      ((memℓp_gen_iff h2pos).mp (B.repr (W u)).2)
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2pos.le
    rw [B.repr_apply_apply, hB]
    by_cases hn : n ∈ comp
    · simp [c, dif_pos hn, a]
    · simp [c, dif_neg hn]
  let w : H := B.repr.symm ⟨c, hc_lp⟩
  have hw_coeff : ∀ n, inner ℂ (e n) w = c n := fun n => by
    rw [← hB, ← B.repr_apply_apply]; simp [w]
  have hw_ne : w ≠ 0 := fun h0 => by
    have := hw_coeff n₀
    rw [h0, inner_zero_right] at this
    simp only [c, dif_pos hn0_mem, hht_spec n₀ hn0_mem 0 0 rfl, sub_self, zpow_zero,
      one_mul] at this
    exact hn₀ this.symm
  have hw_e0 : ∀ n, ∀ hn : e₀ n ∈ T.domain,
      inner ℂ (T.toFun ⟨e₀ n, hn⟩) w = inner ℂ (e₀ n) ((Complex.I / 2) • w) := by
    intro n hn
    have h1 : inner ℂ (T.toFun ⟨e n, T.domain.smul_mem _ hn⟩) w =
        inner ℂ (e n) ((Complex.I / 2) • w) := by
      obtain ⟨hn', hfn'⟩ := hTe n
      have heq_sub : (⟨e n, T.domain.smul_mem _ hn⟩ : T.domain) = ⟨e n, hn'⟩ := rfl
      rw [heq_sub, hfn', inner_smul_left, inner_smul_right, hw_coeff, hw_coeff]
      by_cases hnc : n ∈ comp
      · have hψc : ψ n ∈ comp := (hcomp_iff n).mp hnc
        simp only [c, dif_pos hnc, dif_pos hψc, hht_step n hnc, zpow_add₀ Complex.I_ne_zero,
          zpow_one]
        calc conj (μ n) * (Complex.I ^ ht n hnc * Complex.I * a (ψ n))
            = Complex.I * Complex.I ^ ht n hnc * (conj (μ n) * a (ψ n)) := by ring
          _ = Complex.I / 2 * (Complex.I ^ ht n hnc * a n) := by rw [ha_rec n]; ring
      · have hψnc : ψ n ∉ comp := mt (hcomp_iff n).mpr hnc
        simp [c, dif_neg hnc, dif_neg hψnc]
    have hne : ((‖e₀ n‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (he_ne n)))
    have hsm : (⟨e n, T.domain.smul_mem _ hn⟩ : T.domain) =
        ((‖e₀ n‖⁻¹ : ℝ) : ℂ) • ⟨e₀ n, hn⟩ := rfl
    rw [hsm, map_smul, inner_smul_left] at h1
    simp only [e, inner_smul_left] at h1
    exact mul_left_cancel₀ (star_ne_zero.mpr hne) h1
  let S : Set (H × H) := {p | inner ℂ p.2 w = inner ℂ p.1 ((Complex.I / 2) • w)}
  have hS_closed : IsClosed S := isClosed_eq
    (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  have hspan_dom : Submodule.span ℂ (Set.range e₀) ≤ T.domain := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩; exact (hT.1 n).choose
  have hcore_sub : {p : H × H | ∃ x : T.domain,
      (x : H) ∈ Submodule.span ℂ (Set.range e₀) ∧ (x : H) = p.1 ∧ T.toFun x = p.2} ⊆ S := by
    intro pt hpt
    obtain ⟨x, hxs, hp1, hp2⟩ := hpt
    change inner ℂ pt.2 w = inner ℂ pt.1 ((Complex.I / 2) • w)
    rw [← hp1, ← hp2]
    exact Submodule.span_induction
      (p := fun y _ => ∀ hy : y ∈ T.domain,
        inner ℂ (T.toFun ⟨y, hy⟩) w = inner ℂ y ((Complex.I / 2) • w))
      (fun y hy hyT => by rcases hy with ⟨n, rfl⟩; exact hw_e0 n hyT)
      (fun hy => by
        have : (⟨0, hy⟩ : T.domain) = 0 := rfl
        rw [this, map_zero, inner_zero_left, inner_zero_left])
      (fun y₁ y₂ hy₁s hy₂s ih₁ ih₂ _ => by
        have n₁ := hspan_dom hy₁s; have n₂ := hspan_dom hy₂s
        have : (⟨y₁ + y₂, T.domain.add_mem n₁ n₂⟩ : T.domain) = ⟨y₁, n₁⟩ + ⟨y₂, n₂⟩ := rfl
        rw [this, map_add, inner_add_left, inner_add_left, ih₁ n₁, ih₂ n₂])
      (fun c y hys ih _ => by
        have hy := hspan_dom hys
        have : (⟨c • y, T.domain.smul_mem c hy⟩ : T.domain) = c • ⟨y, hy⟩ := rfl
        rw [this, map_smul, inner_smul_left, inner_smul_left, ih hy])
      hxs x.2
  have hgraph_sub : T.graph ⊆ S := by rw [← hT.2]; exact closure_minimal hcore_sub hS_closed
  have hη : W.symm w = 0 := hno_i (W.symm w) fun x => by
    have hWx : W (x : H) ∈ T.domain := (hWT.1 (W (x : H))).mpr (by simp)
    have hmem : (W (x : H), T.toFun ⟨W (x : H), hWx⟩) ∈ S :=
      hgraph_sub ⟨⟨W (x : H), hWx⟩, rfl, rfl⟩
    change inner ℂ (T.toFun ⟨W (x : H), hWx⟩) w = inner ℂ (W (x : H)) ((Complex.I / 2) • w) at hmem
    have hxs : W.symm (W (x : H)) ∈ D.domain := by simp
    rw [hWT.2 (W (x : H)) hWx hxs] at hmem
    have hsub : (⟨W.symm (W (x : H)), hxs⟩ : D.domain) = x := Subtype.ext (W.symm_apply_apply _)
    rw [hsub] at hmem
    rw [← W.inner_map_map, W.apply_symm_apply, hmem, ← W.symm.inner_map_map,
      W.symm_apply_apply, map_smul]
  exact hw_ne (W.symm.injective (by simp [hη]))

/-! ### Section 2: Block-diagonal operator `D`, exact modulus `|D|`, and compact resolvent -/

/-- Explicit nilpotent `6 × 6` matrix `N` acting on the two `2 × 2` blocks `(2,3)` and `(4,5)`. -/
private def nilMat : Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j => if (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5) then 1 else 0

private lemma nilMat_sq : nilMat * nilMat = 0 := by
  ext i j; simp only [Matrix.mul_apply, nilMat, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `6 × 6` block matrix `A_k = (k + 1/2) I_6 + N` of `D` on Fourier mode `k ∈ ℤ`. -/
private noncomputable def diracBlock (k : ℤ) : Matrix (Fin 6) (Fin 6) ℂ :=
  ((k : ℂ) + 2⁻¹) • (1 : Matrix (Fin 6) (Fin 6) ℂ) + nilMat

/-- Explicit positive definite `2 × 2` square root of `[[c², c], [c, c² + 1]]` (`c = k + 1/2`). -/
private noncomputable def modBlock (k : ℤ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let c : ℝ := (k : ℝ) + 2⁻¹
  let t : ℝ := Real.sqrt (4 * c ^ 2 + 1)
  let p : ℂ := ((2 * c ^ 2 / t : ℝ) : ℂ)
  let q : ℂ := ((c / t : ℝ) : ℂ)
  let r : ℂ := (((2 * c ^ 2 + 1) / t : ℝ) : ℂ)
  let a : ℂ := ((|c| : ℝ) : ℂ)
  ![![a, 0, 0, 0, 0, 0],
    ![0, a, 0, 0, 0, 0],
    ![0, 0, p, q, 0, 0],
    ![0, 0, q, r, 0, 0],
    ![0, 0, 0, 0, p, q],
    ![0, 0, 0, 0, q, r]]

private lemma modBlock_conjTranspose (k : ℤ) : (modBlock k)ᴴ = modBlock k := by
  ext i j
  change conj (modBlock k j i) = modBlock k i j
  fin_cases i <;> fin_cases j <;> simp [modBlock, Complex.conj_ofReal, Complex.conj_ofNat]

private lemma modBlock_sq (k : ℤ) : modBlock k * modBlock k = (diracBlock k)ᴴ * diracBlock k := by
  set c : ℝ := (k : ℝ) + 2⁻¹
  have ht_pos : 0 < 4 * c ^ 2 + 1 := by positivity
  set t : ℝ := Real.sqrt (4 * c ^ 2 + 1)
  have ht2 : t ^ 2 = 4 * c ^ 2 + 1 := Real.sq_sqrt ht_pos.le
  have ht_ne : t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
  have habs : ((|c| : ℝ) : ℂ) * ((|c| : ℝ) : ℂ) = (c : ℂ) * (c : ℂ) := by
    exact_mod_cast (show |c| * |c| = c * c by simpa only [sq] using sq_abs c)
  have hp2 : ((2 * c ^ 2 / t : ℝ) : ℂ) * ((2 * c ^ 2 / t : ℝ) : ℂ) +
      ((c / t : ℝ) : ℂ) * ((c / t : ℝ) : ℂ) = (c : ℂ) * (c : ℂ) := by
    exact_mod_cast (show (2 * c ^ 2 / t) * (2 * c ^ 2 / t) + (c / t) * (c / t) = c * c by
      field_simp [ht_ne]; linear_combination -c ^ 2 * ht2)
  have hpq : ((2 * c ^ 2 / t : ℝ) : ℂ) * ((c / t : ℝ) : ℂ) +
      ((c / t : ℝ) : ℂ) * (((2 * c ^ 2 + 1) / t : ℝ) : ℂ) = (c : ℂ) := by
    exact_mod_cast (show (2 * c ^ 2 / t) * (c / t) + (c / t) * ((2 * c ^ 2 + 1) / t) = c by
      field_simp [ht_ne]; linear_combination -c * ht2)
  have hqp : ((c / t : ℝ) : ℂ) * ((2 * c ^ 2 / t : ℝ) : ℂ) +
      (((2 * c ^ 2 + 1) / t : ℝ) : ℂ) * ((c / t : ℝ) : ℂ) = (c : ℂ) := by
    exact_mod_cast (show (c / t) * (2 * c ^ 2 / t) + ((2 * c ^ 2 + 1) / t) * (c / t) = c by
      field_simp [ht_ne]; linear_combination -c * ht2)
  have hr2 : ((c / t : ℝ) : ℂ) * ((c / t : ℝ) : ℂ) +
      (((2 * c ^ 2 + 1) / t : ℝ) : ℂ) * (((2 * c ^ 2 + 1) / t : ℝ) : ℂ) = (c : ℂ) * (c : ℂ) + 1 := by
    exact_mod_cast (show (c / t) * (c / t) + ((2 * c ^ 2 + 1) / t) * ((2 * c ^ 2 + 1) / t) =
        c * c + 1 by field_simp [ht_ne]; linear_combination -(c ^ 2 + 1) * ht2)
  have hc_eq : ((k : ℂ) + 2⁻¹) = (c : ℂ) := by simp [c]
  have hmb : modBlock k =
      ![![((|c| : ℝ) : ℂ), 0, 0, 0, 0, 0],
        ![0, ((|c| : ℝ) : ℂ), 0, 0, 0, 0],
        ![0, 0, ((2 * c ^ 2 / t : ℝ) : ℂ), ((c / t : ℝ) : ℂ), 0, 0],
        ![0, 0, ((c / t : ℝ) : ℂ), (((2 * c ^ 2 + 1) / t : ℝ) : ℂ), 0, 0],
        ![0, 0, 0, 0, ((2 * c ^ 2 / t : ℝ) : ℂ), ((c / t : ℝ) : ℂ)],
        ![0, 0, 0, 0, ((c / t : ℝ) : ℂ), (((2 * c ^ 2 + 1) / t : ℝ) : ℂ)]] := rfl
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, hmb, Fin.sum_univ_six, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, RCLike.star_def, diracBlock, nilMat, hc_eq]
  all_goals first
    | exact habs
    | (push_cast at hp2 ⊢; linear_combination hp2)
    | (push_cast at hpq ⊢; linear_combination hpq)
    | (push_cast at hqp ⊢; linear_combination hqp)
    | (push_cast at hr2 ⊢; linear_combination hr2)

private lemma modBlock_pos (k : ℤ) (v : Fin 6 → ℂ) :
    0 ≤ (∑ i : Fin 6, conj (v i) * (modBlock k).mulVec v i).re := by
  set c : ℝ := (k : ℝ) + 2⁻¹
  have ht_pos : 0 < Real.sqrt (4 * c ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2x2 : ∀ z w : ℂ, 0 ≤
      (conj z * (((2 * c ^ 2 / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * z +
        ((c / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * w) +
       conj w * (((c / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * z +
        (((2 * c ^ 2 + 1) / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * w)).re := by
    intro z w
    set t := Real.sqrt (4 * c ^ 2 + 1)
    have hre : (conj z * (((2 * c ^ 2 / t : ℝ) : ℂ) * z + ((c / t : ℝ) : ℂ) * w) +
        conj w * (((c / t : ℝ) : ℂ) * z + (((2 * c ^ 2 + 1) / t : ℝ) : ℂ) * w)).re =
        ((c * z.re + w.re) ^ 2 + (c * z.im + w.im) ^ 2 +
          c ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * c ^ 2 * (w.re ^ 2 + w.im ^ 2)) / t := by
      have hne := ht_pos.ne'
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hne]; ring
    rw [hre]; exact div_nonneg (by positivity) ht_pos.le
  have h1x1 : ∀ z : ℂ, 0 ≤ (conj z * (((|c| : ℝ) : ℂ) * z)).re := fun z => by
    have : (conj z * (((|c| : ℝ) : ℂ) * z)).re = |c| * (z.re ^ 2 + z.im ^ 2) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [this]; positivity
  have hsum : (∑ i : Fin 6, conj (v i) * (modBlock k).mulVec v i).re =
      (conj (v 0) * (((|c| : ℝ) : ℂ) * v 0)).re +
      (conj (v 1) * (((|c| : ℝ) : ℂ) * v 1)).re +
      (conj (v 2) * (((2 * c ^ 2 / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * v 2 +
        ((c / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * v 3) +
       conj (v 3) * (((c / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * v 2 +
        (((2 * c ^ 2 + 1) / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * v 3)).re +
      (conj (v 4) * (((2 * c ^ 2 / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * v 4 +
        ((c / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * v 5) +
       conj (v 5) * (((c / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * v 4 +
        (((2 * c ^ 2 + 1) / Real.sqrt (4 * c ^ 2 + 1) : ℝ) : ℂ) * v 5)).re := by
    simp only [Fin.sum_univ_six, Matrix.mulVec, dotProduct, modBlock, c]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero, zero_add, Complex.add_re]; ring
  rw [hsum]
  linarith [h1x1 (v 0), h1x1 (v 1), h2x2 (v 2) (v 3), h2x2 (v 4) (v 5)]

/-- Explicit inverse `(M_k + I_6)⁻¹` on Fourier mode `k ∈ ℤ`. -/
private noncomputable def resBlock (k : ℤ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let c : ℝ := (k : ℝ) + 2⁻¹
  let t : ℝ := Real.sqrt (4 * c ^ 2 + 1)
  let d : ℝ := c ^ 2 + t + 1
  let p' : ℂ := ((((2 * c ^ 2 + 1) / t + 1) / d : ℝ) : ℂ)
  let q' : ℂ := ((-(c / t) / d : ℝ) : ℂ)
  let r' : ℂ := (((2 * c ^ 2 / t + 1) / d : ℝ) : ℂ)
  let a' : ℂ := (((|c| + 1)⁻¹ : ℝ) : ℂ)
  ![![a', 0, 0, 0, 0, 0],
    ![0, a', 0, 0, 0, 0],
    ![0, 0, p', q', 0, 0],
    ![0, 0, q', r', 0, 0],
    ![0, 0, 0, 0, p', q'],
    ![0, 0, 0, 0, q', r']]

private lemma resBlock_mul_left (k : ℤ) : resBlock k * (modBlock k + 1) = 1 := by
  set c : ℝ := (k : ℝ) + 2⁻¹
  have ht_pos : 0 < Real.sqrt (4 * c ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  set t : ℝ := Real.sqrt (4 * c ^ 2 + 1)
  have ht2 : t ^ 2 = 4 * c ^ 2 + 1 := Real.sq_sqrt (by positivity)
  set d : ℝ := c ^ 2 + t + 1
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have ha : ((|c| + 1)⁻¹ : ℝ) * (|c| + 1) = 1 := inv_mul_cancel₀ (by positivity)
  have hac : (((|c| + 1)⁻¹ : ℝ) : ℂ) * (((|c| : ℝ) : ℂ) + 1) = 1 := by exact_mod_cast ha
  have h11 : ((((2 * c ^ 2 + 1) / t + 1) / d : ℝ) : ℂ) * (((2 * c ^ 2 / t : ℝ) : ℂ) + 1) +
      ((-(c / t) / d : ℝ) : ℂ) * ((c / t : ℝ) : ℂ) = 1 := by
    have hr : (((2 * c ^ 2 + 1) / t + 1) / d) * (2 * c ^ 2 / t + 1) +
        (-(c / t) / d) * (c / t) = 1 := by
      field_simp [ht_pos.ne', hd_pos.ne']; dsimp only [d]; linear_combination -(c ^ 2 + t) * ht2
    exact_mod_cast hr
  have h12 : ((((2 * c ^ 2 + 1) / t + 1) / d : ℝ) : ℂ) * ((c / t : ℝ) : ℂ) +
      ((-(c / t) / d : ℝ) : ℂ) * ((((2 * c ^ 2 + 1) / t : ℝ) : ℂ) + 1) = 0 := by
    push_cast; ring
  have h21 : ((-(c / t) / d : ℝ) : ℂ) * (((2 * c ^ 2 / t : ℝ) : ℂ) + 1) +
      (((2 * c ^ 2 / t + 1) / d : ℝ) : ℂ) * ((c / t : ℝ) : ℂ) = 0 := by
    push_cast; ring
  have h22 : ((-(c / t) / d : ℝ) : ℂ) * ((c / t : ℝ) : ℂ) +
      (((2 * c ^ 2 / t + 1) / d : ℝ) : ℂ) * ((((2 * c ^ 2 + 1) / t : ℝ) : ℂ) + 1) = 1 := by
    have hr : (-(c / t) / d) * (c / t) +
        ((2 * c ^ 2 / t + 1) / d) * ((2 * c ^ 2 + 1) / t + 1) = 1 := by
      field_simp [ht_pos.ne', hd_pos.ne']; dsimp only [d]; linear_combination -(c ^ 2 + t) * ht2
    exact_mod_cast hr
  have hrb : resBlock k =
      ![![(((|c| + 1)⁻¹ : ℝ) : ℂ), 0, 0, 0, 0, 0],
        ![0, (((|c| + 1)⁻¹ : ℝ) : ℂ), 0, 0, 0, 0],
        ![0, 0, ((((2 * c ^ 2 + 1) / t + 1) / d : ℝ) : ℂ), ((-(c / t) / d : ℝ) : ℂ), 0, 0],
        ![0, 0, ((-(c / t) / d : ℝ) : ℂ), (((2 * c ^ 2 / t + 1) / d : ℝ) : ℂ), 0, 0],
        ![0, 0, 0, 0, ((((2 * c ^ 2 + 1) / t + 1) / d : ℝ) : ℂ), ((-(c / t) / d : ℝ) : ℂ)],
        ![0, 0, 0, 0, ((-(c / t) / d : ℝ) : ℂ), (((2 * c ^ 2 / t + 1) / d : ℝ) : ℂ)]] := rfl
  have hmb : modBlock k =
      ![![((|c| : ℝ) : ℂ), 0, 0, 0, 0, 0],
        ![0, ((|c| : ℝ) : ℂ), 0, 0, 0, 0],
        ![0, 0, ((2 * c ^ 2 / t : ℝ) : ℂ), ((c / t : ℝ) : ℂ), 0, 0],
        ![0, 0, ((c / t : ℝ) : ℂ), (((2 * c ^ 2 + 1) / t : ℝ) : ℂ), 0, 0],
        ![0, 0, 0, 0, ((2 * c ^ 2 / t : ℝ) : ℂ), ((c / t : ℝ) : ℂ)],
        ![0, 0, 0, 0, ((c / t : ℝ) : ℂ), (((2 * c ^ 2 + 1) / t : ℝ) : ℂ)]] := rfl
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_six]
  simp only [Matrix.add_apply, Matrix.one_apply]
  rw [hrb, hmb]
  fin_cases i <;> fin_cases j <;> simp
  all_goals first
    | (push_cast at hac ⊢; linear_combination hac)
    | (push_cast at h11 ⊢; linear_combination h11)
    | (push_cast at h12 ⊢; linear_combination h12)

private lemma resBlock_mul_right (k : ℤ) : (modBlock k + 1) * resBlock k = 1 := by
  have h := congrArg Matrix.conjTranspose (resBlock_mul_left k)
  have hr : (resBlock k)ᴴ = resBlock k := by
    ext i j; change conj (resBlock k j i) = resBlock k i j
    fin_cases i <;> fin_cases j <;> simp [resBlock, Complex.conj_ofReal, Complex.conj_ofNat]
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, modBlock_conjTranspose,
    Matrix.conjTranspose_one, hr] using h

private lemma resBlock_entry_bound (k : ℤ) (i j : Fin 6) :
    ‖resBlock k i j‖ ≤ 4 / (|(k : ℝ) + 2⁻¹| + 1) := by
  set c : ℝ := (k : ℝ) + 2⁻¹
  set t : ℝ := Real.sqrt (4 * c ^ 2 + 1)
  set d : ℝ := c ^ 2 + t + 1
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_ge1 : 1 ≤ t := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])
  have ht_ge2c : 2 * |c| ≤ t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |c|)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, sq_abs]; linarith)
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hden_pos : 0 < |c| + 1 := by positivity
  have h0 : (0 : ℝ) ≤ 4 / (|c| + 1) := by positivity
  have ha : (|c| + 1)⁻¹ ≤ 4 / (|c| + 1) := by
    rw [← one_div]; exact div_le_div_of_nonneg_right (by norm_num) hden_pos.le
  have hp : ((2 * c ^ 2 + 1) / t + 1) / d ≤ 4 / (|c| + 1) := by
    have hnum : (2 * c ^ 2 + 1) / t + 1 ≤ |c| + 2 := by
      have : (2 * c ^ 2 + 1) / t ≤ |c| + 1 := (div_le_iff₀ ht_pos).mpr
        (by nlinarith [sq_abs c, ht_ge1, ht_ge2c,
          mul_nonneg (abs_nonneg c) (sub_nonneg.mpr ht_ge2c)])
      linarith
    rw [div_le_div_iff₀ hd_pos hden_pos]
    have h1 : ((2 * c ^ 2 + 1) / t + 1) * (|c| + 1) ≤ (|c| + 2) * (|c| + 1) :=
      mul_le_mul_of_nonneg_right hnum hden_pos.le
    have h2 : d = c ^ 2 + t + 1 := rfl
    nlinarith [sq_abs c, ht_ge1, ht_ge2c, h1, h2]
  have hr : (2 * c ^ 2 / t + 1) / d ≤ 4 / (|c| + 1) :=
    le_trans (div_le_div_of_nonneg_right
      (add_le_add_left (div_le_div_of_nonneg_right (by linarith) ht_pos.le) 1) hd_pos.le) hp
  have hq : |-(c / t) / d| ≤ 4 / (|c| + 1) := by
    rw [abs_div, abs_neg, abs_div, abs_of_pos ht_pos, abs_of_pos hd_pos]
    have hct : |c| / t ≤ 1 := (div_le_one ht_pos).mpr (by linarith [abs_nonneg c])
    rw [div_le_div_iff₀ hd_pos hden_pos]
    have h2 : d = c ^ 2 + t + 1 := rfl
    nlinarith [sq_abs c, ht_ge1, ht_ge2c, h2, mul_le_mul_of_nonneg_right hct hden_pos.le]
  have hna : ‖(((|c| + 1)⁻¹ : ℝ) : ℂ)‖ ≤ 4 / (|c| + 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact ha
  have hnp : ‖((((2 * c ^ 2 + 1) / t + 1) / d : ℝ) : ℂ)‖ ≤ 4 / (|c| + 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hp
  have hnr : ‖(((2 * c ^ 2 / t + 1) / d : ℝ) : ℂ)‖ ≤ 4 / (|c| + 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hr
  have hnq : ‖((-(c / t) / d : ℝ) : ℂ)‖ ≤ 4 / (|c| + 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hq
  have hn0 : ‖(0 : ℂ)‖ ≤ 4 / (|c| + 1) := by rw [norm_zero]; exact h0
  have hmat : resBlock k =
      ![![(((|c| + 1)⁻¹ : ℝ) : ℂ), 0, 0, 0, 0, 0],
        ![0, (((|c| + 1)⁻¹ : ℝ) : ℂ), 0, 0, 0, 0],
        ![0, 0, ((((2 * c ^ 2 + 1) / t + 1) / d : ℝ) : ℂ), ((-(c / t) / d : ℝ) : ℂ), 0, 0],
        ![0, 0, ((-(c / t) / d : ℝ) : ℂ), (((2 * c ^ 2 / t + 1) / d : ℝ) : ℂ), 0, 0],
        ![0, 0, 0, 0, ((((2 * c ^ 2 + 1) / t + 1) / d : ℝ) : ℂ), ((-(c / t) / d : ℝ) : ℂ)],
        ![0, 0, 0, 0, ((-(c / t) / d : ℝ) : ℂ), (((2 * c ^ 2 / t + 1) / d : ℝ) : ℂ)]] := rfl
  rw [hmat]
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  all_goals first | exact hn0 | exact hna | exact hnp | exact hnr | exact hnq

private lemma mulVec_norm_sq_le (M : Matrix (Fin 6) (Fin 6) ℂ) (v : Fin 6 → ℂ) (C : ℝ)
    (_hC : 0 ≤ C) (hM : ∀ i j, ‖M i j‖ ≤ C) :
    ∑ i : Fin 6, ‖M.mulVec v i‖ ^ 2 ≤ (36 * C ^ 2) * ∑ j : Fin 6, ‖v j‖ ^ 2 := by
  have hrow : ∀ i : Fin 6, ‖M.mulVec v i‖ ^ 2 ≤ (6 * C ^ 2) * ∑ j : Fin 6, ‖v j‖ ^ 2 := by
    intro i
    have h1 : ‖M.mulVec v i‖ ≤ C * ∑ j : Fin 6, ‖v j‖ := by
      calc ‖∑ j : Fin 6, M i j * v j‖
          ≤ ∑ j : Fin 6, ‖M i j‖ * ‖v j‖ := by
            simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => M i j * v j)
        _ ≤ ∑ j : Fin 6, C * ‖v j‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hM i j) (norm_nonneg _)
        _ = C * ∑ j : Fin 6, ‖v j‖ := (Finset.mul_sum _ _ _).symm
    have h2 : (∑ j : Fin 6, ‖v j‖) ^ 2 ≤ 6 * ∑ j : Fin 6, ‖v j‖ ^ 2 := by
      simp only [Fin.sum_univ_six]
      nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖), sq_nonneg (‖v 0‖ - ‖v 2‖), sq_nonneg (‖v 0‖ - ‖v 3‖),
        sq_nonneg (‖v 0‖ - ‖v 4‖), sq_nonneg (‖v 0‖ - ‖v 5‖), sq_nonneg (‖v 1‖ - ‖v 2‖),
        sq_nonneg (‖v 1‖ - ‖v 3‖), sq_nonneg (‖v 1‖ - ‖v 4‖), sq_nonneg (‖v 1‖ - ‖v 5‖),
        sq_nonneg (‖v 2‖ - ‖v 3‖), sq_nonneg (‖v 2‖ - ‖v 4‖), sq_nonneg (‖v 2‖ - ‖v 5‖),
        sq_nonneg (‖v 3‖ - ‖v 4‖), sq_nonneg (‖v 3‖ - ‖v 5‖), sq_nonneg (‖v 4‖ - ‖v 5‖)]
    calc ‖M.mulVec v i‖ ^ 2 ≤ (C * ∑ j : Fin 6, ‖v j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 * (∑ j : Fin 6, ‖v j‖) ^ 2 := by ring
      _ ≤ C ^ 2 * (6 * ∑ j : Fin 6, ‖v j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg C)
      _ = (6 * C ^ 2) * ∑ j : Fin 6, ‖v j‖ ^ 2 := by ring
  calc ∑ i : Fin 6, ‖M.mulVec v i‖ ^ 2
      ≤ ∑ _i : Fin 6, (6 * C ^ 2) * ∑ j : Fin 6, ‖v j‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = (36 * C ^ 2) * ∑ j : Fin 6, ‖v j‖ ^ 2 := by simp [Finset.sum_const]; ring

private lemma hilb_ext
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) {x y : H} (h : ∀ q, B.repr x q = B.repr y q) : x = y :=
  B.repr.injective (by ext q; exact h q)

private lemma hilb_repr_symm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (f : ℤ × Fin 6 → ℂ) (hf : Memℓp f 2) (q : ℤ × Fin 6) :
    B.repr (B.repr.symm ⟨f, hf⟩) q = f q := by
  rw [LinearIsometryEquiv.apply_symm_apply]

private lemma hilb_repr_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (x y : H) (q : ℤ × Fin 6) :
    B.repr (x + y) q = B.repr x q + B.repr y q := by
  simp only [B.repr_apply_apply, inner_add_right]

private lemma hilb_repr_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (c : ℂ) (x : H) (q : ℤ × Fin 6) :
    B.repr (c • x) q = c * B.repr x q := by
  simp only [B.repr_apply_apply, inner_smul_right]

private lemma memℓp2_iff {f : ℤ × Fin 6 → ℂ} :
    Memℓp f 2 ↔ Summable (fun q => ‖f q‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma summable_sq_of_memℓp {f g : ℤ × Fin 6 → ℂ} (h : ∀ q, f q = g q) (hg : Memℓp g 2) :
    Summable fun q => ‖f q‖ ^ 2 := by
  simpa only [h] using memℓp2_iff.mp hg

private noncomputable def hilbBuild
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (f : ℤ × Fin 6 → ℂ)
    (hf : Summable fun q => ‖f q‖ ^ 2) : H :=
  B.repr.symm ⟨f, memℓp2_iff.mpr hf⟩

private lemma hilbBuild_repr
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (f : ℤ × Fin 6 → ℂ)
    (hf : Summable fun q => ‖f q‖ ^ 2) (q : ℤ × Fin 6) :
    B.repr (hilbBuild B f hf) q = f q :=
  hilb_repr_symm B f (memℓp2_iff.mpr hf) q

private lemma hilb_summable_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (y : H) :
    Summable fun q : ℤ × Fin 6 => ‖B.repr y q‖ ^ 2 :=
  memℓp2_iff.mp (B.repr y).2

private lemma hilbBuild_coord
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (f : ℤ × Fin 6 → ℂ)
    (hf : Summable fun q => ‖f q‖ ^ 2) (q : ℤ × Fin 6) :
    inner ℂ (B q) (hilbBuild B f hf) = f q := by
  rw [← B.repr_apply_apply, hilbBuild_repr]

private lemma hilb_ext_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) {x y : H}
    (h : ∀ q, inner ℂ (B q) x = inner ℂ (B q) y) : x = y :=
  hilb_ext B fun q => by simp only [B.repr_apply_apply, h q]

private lemma hilb_summable_inner_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (y : H) :
    Summable fun q : ℤ × Fin 6 => ‖inner ℂ (B q) y‖ ^ 2 := by
  have h := hilb_summable_sq B y; simp only [B.repr_apply_apply] at h; exact h

private def mkBlockDom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (K : ℤ → Matrix (Fin 6) (Fin 6) ℂ) :
    Submodule ℂ H where
  carrier := {x : H | Summable fun p : ℤ × Fin 6 =>
    ‖(K p.1).mulVec (fun j => inner ℂ (B (p.1, j)) x) p.2‖ ^ 2}
  zero_mem' := (summable_congr fun ⟨k, i⟩ => by
    simp [Matrix.mulVec, dotProduct]).mpr summable_zero
  add_mem' := fun {x y} hx hy => by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun ⟨k, i⟩ => ?_)
      ((hx.add hy).mul_left 2)
    have heq : (K k).mulVec (fun j => inner ℂ (B (k, j)) (x + y)) i =
        (K k).mulVec (fun j => inner ℂ (B (k, j)) x) i +
        (K k).mulVec (fun j => inner ℂ (B (k, j)) y) i := by
      simp only [inner_add_right, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    have htr : ‖(K k).mulVec (fun j => inner ℂ (B (k, j)) (x + y)) i‖ ≤
        ‖(K k).mulVec (fun j => inner ℂ (B (k, j)) x) i‖ +
        ‖(K k).mulVec (fun j => inner ℂ (B (k, j)) y) i‖ := by
      rw [heq]; exact norm_add_le _ _
    nlinarith [norm_nonneg ((K k).mulVec (fun j => inner ℂ (B (k, j)) (x + y)) i),
      sq_nonneg (‖(K k).mulVec (fun j => inner ℂ (B (k, j)) x) i‖ -
        ‖(K k).mulVec (fun j => inner ℂ (B (k, j)) y) i‖)]
  smul_mem' := fun c {x} hx => (summable_congr fun ⟨k, i⟩ => by
    have : (K k).mulVec (fun j => inner ℂ (B (k, j)) (c • x)) i =
        c * (K k).mulVec (fun j => inner ℂ (B (k, j)) x) i := by
      simp only [inner_smul_right, Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum]
    rw [this, norm_mul, mul_pow]).mpr (hx.mul_left (‖c‖ ^ 2))

/-- General closed block-diagonal operator on `H` with `6 × 6` blocks `K k` along a Hilbert basis
`B : HilbertBasis (ℤ × Fin 6) ℂ H`. -/
private noncomputable def mkBlockOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (K : ℤ → Matrix (Fin 6) (Fin 6) ℂ) :
    ClosedLinearOperator H where
  domain := mkBlockDom B K
  toFun :=
    { toFun := fun x => hilbBuild B
        (fun p => (K p.1).mulVec (fun j => inner ℂ (B (p.1, j)) (x : H)) p.2) x.2
      map_add' := fun x y => hilb_ext_inner B fun ⟨k, i⟩ => by
        simp only [hilbBuild_coord, inner_add_right, Submodule.coe_add, Matrix.mulVec, dotProduct,
          mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => hilb_ext_inner B fun ⟨k, i⟩ => by
        simp only [RingHom.id_apply, hilbBuild_coord, inner_smul_right, Submodule.coe_smul_of_tower,
          Matrix.mulVec, dotProduct, mul_left_comm, Finset.mul_sum] }
  dense_domain := by
    have hbasis : ∀ q : ℤ × Fin 6, B q ∈ mkBlockDom B K := by
      intro ⟨k₀, j₀⟩
      let s : Finset (ℤ × Fin 6) :=
        Finset.univ.map ⟨fun i : Fin 6 => (k₀, i), fun _ _ h => (Prod.mk.inj h).2⟩
      refine summable_of_ne_finset_zero (s := s) fun ⟨k, i⟩ hnot => ?_
      have hk : k ≠ k₀ := fun he => hnot (by subst he; exact Finset.mem_map.mpr ⟨i, by simp, rfl⟩)
      have h0 : ∀ j : Fin 6, inner ℂ (B (k, j)) (B (k₀, j₀)) = 0 := fun j => by
        rw [orthonormal_iff_ite.mp B.orthonormal]
        exact if_neg (fun h => hk (Prod.mk.inj h).1)
      simp [Matrix.mulVec, dotProduct, h0]
    intro x
    have hx : x ∈ closure ((Submodule.span ℂ (Set.range B) : Submodule ℂ H) : Set H) := by
      rw [← Submodule.topologicalClosure_coe, B.dense_span]; trivial
    exact closure_mono (show ((Submodule.span ℂ (Set.range B) : Submodule ℂ H) : Set H) ⊆
      (mkBlockDom B K : Set H) from
      Submodule.span_le.mpr fun _ hq => by obtain ⟨q, rfl⟩ := hq; exact hbasis q) hx
  isClosed_graph := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq p hmem hlim
    have hfst : Filter.Tendsto (fun n => (seq n).1) Filter.atTop (nhds p.1) :=
      (continuous_fst.tendsto p).comp hlim
    have hsnd : Filter.Tendsto (fun n => (seq n).2) Filter.atTop (nhds p.2) :=
      (continuous_snd.tendsto p).comp hlim
    have heval : ∀ (q : ℤ × Fin 6) {u : ℕ → H} {v : H},
        Filter.Tendsto u Filter.atTop (nhds v) →
        Filter.Tendsto (fun n => inner ℂ (B q) (u n)) Filter.atTop (nhds (inner ℂ (B q) v)) :=
      fun q _ v huv => ((continuous_const.inner continuous_id).tendsto v).comp huv
    have hcoord : ∀ q : ℤ × Fin 6,
        (K q.1).mulVec (fun j => inner ℂ (B (q.1, j)) p.1) q.2 = inner ℂ (B q) p.2 := by
      intro ⟨k, i⟩
      have h1 : Filter.Tendsto
          (fun n => (K k).mulVec (fun j => inner ℂ (B (k, j)) (seq n).1) i)
          Filter.atTop (nhds ((K k).mulVec (fun j => inner ℂ (B (k, j)) p.1) i)) := by
        simp only [Matrix.mulVec, dotProduct]
        exact tendsto_finsetSum _ fun j _ => (heval (k, j) hfst).const_mul _
      have h2 := heval (k, i) hsnd
      have heq : (fun n => (K k).mulVec (fun j => inner ℂ (B (k, j)) (seq n).1) i) =
          (fun n => inner ℂ (B (k, i)) (seq n).2) := by
        ext n; obtain ⟨x, hx1, hx2⟩ := hmem n
        rw [← hx1, ← hx2]; exact (hilbBuild_coord B _ x.2 (k, i)).symm
      rw [heq] at h1; exact tendsto_nhds_unique h1 h2
    have hp1 : p.1 ∈ mkBlockDom B K := by
      change Summable _; simpa only [hcoord] using hilb_summable_inner_sq B p.2
    exact ⟨⟨p.1, hp1⟩, rfl,
      hilb_ext_inner B fun q => (hilbBuild_coord B _ hp1 q).trans (hcoord q)⟩

private lemma mkBlockOp_mem_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (K : ℤ → Matrix (Fin 6) (Fin 6) ℂ) (x : H) :
    x ∈ (mkBlockOp B K).domain ↔
      Summable fun p : ℤ × Fin 6 => ‖(K p.1).mulVec (fun j => B.repr x (p.1, j)) p.2‖ ^ 2 := by
  simp only [B.repr_apply_apply]; rfl

private lemma mkBlockOp_mem_of_memℓp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (K : ℤ → Matrix (Fin 6) (Fin 6) ℂ)
    {x : H} {g : ℤ × Fin 6 → ℂ}
    (h : ∀ q, (K q.1).mulVec (fun j => B.repr x (q.1, j)) q.2 = g q)
    (hg : Memℓp g 2) : x ∈ (mkBlockOp B K).domain :=
  (mkBlockOp_mem_iff B K x).mpr (summable_sq_of_memℓp h hg)

private lemma mkBlockOp_repr
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (K : ℤ → Matrix (Fin 6) (Fin 6) ℂ)
    (x : (mkBlockOp B K).domain) (k : ℤ) (i : Fin 6) :
    B.repr ((mkBlockOp B K).toFun x) (k, i) =
      (K k).mulVec (fun j => B.repr (x : H) (k, j)) i := by
  simp only [B.repr_apply_apply]; exact hilbBuild_coord B _ x.2 (k, i)

private lemma mkBlockOp_basis_mem
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (K : ℤ → Matrix (Fin 6) (Fin 6) ℂ) (q : ℤ × Fin 6) :
    B q ∈ (mkBlockOp B K).domain := by
  let s : Finset (ℤ × Fin 6) :=
    Finset.univ.map ⟨fun i : Fin 6 => (q.1, i), fun _ _ h => (Prod.mk.inj h).2⟩
  refine summable_of_ne_finset_zero (s := s) fun ⟨k, i⟩ hnot => ?_
  have hk : k ≠ q.1 := fun he => hnot (by subst he; exact Finset.mem_map.mpr ⟨i, by simp, rfl⟩)
  have h0 : ∀ j : Fin 6, inner ℂ (B (k, j)) (B q) = 0 := fun j => by
    rw [orthonormal_iff_ite.mp B.orthonormal]
    exact if_neg (fun h => hk (Prod.mk.inj h).1)
  simp [Matrix.mulVec, dotProduct, h0]

private lemma mkBlockOp_inner_adj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (K : ℤ → Matrix (Fin 6) (Fin 6) ℂ)
    (x z : H) :
    (∀ y : (mkBlockOp B K).domain, inner ℂ ((mkBlockOp B K).toFun y) x = inner ℂ (y : H) z) ↔
    (∀ (k : ℤ) (i : Fin 6), (K k)ᴴ.mulVec (fun j => B.repr x (k, j)) i = B.repr z (k, i)) := by
  constructor
  · intro hadj k i
    have h := hadj ⟨B (k, i), mkBlockOp_basis_mem B K (k, i)⟩
    have hrhs : inner ℂ (B (k, i)) z = B.repr z (k, i) := (B.repr_apply_apply z (k, i)).symm
    have hrepr : ∀ q : ℤ × Fin 6,
        B.repr ((mkBlockOp B K).toFun ⟨B (k, i), mkBlockOp_basis_mem B K (k, i)⟩) q =
        if q.1 = k then K k q.2 i else 0 := by
      rintro ⟨k', j⟩
      rw [mkBlockOp_repr]
      simp only [Matrix.mulVec, dotProduct, B.repr_apply_apply,
        orthonormal_iff_ite.mp B.orthonormal]
      by_cases hk : k' = k
      · subst hk; simp
      · simp [hk]
    rw [hrhs, ← B.repr.inner_map_map, lp.inner_eq_tsum] at h
    rw [tsum_eq_sum (s := Finset.univ.map ⟨fun j : Fin 6 => (k, j), fun _ _ he =>
      (Prod.mk.inj he).2⟩)] at h
    · rw [Finset.sum_map] at h
      have h' : ∑ j : Fin 6, conj (K k j i) * B.repr x (k, j) = B.repr z (k, i) := by
        rw [← h]; refine Finset.sum_congr rfl fun j _ => ?_
        have hj := hrepr (k, j); simp only [↓reduceIte] at hj
        change conj (K k j i) * B.repr x (k, j) =
          inner ℂ (B.repr ((mkBlockOp B K).toFun ⟨B (k, i), mkBlockOp_basis_mem B K (k, i)⟩)
            (k, j)) (B.repr x (k, j))
        rw [hj, RCLike.inner_apply, mul_comm]
      simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def] using h'
    · rintro ⟨k', j⟩ hnot
      have hk : k' ≠ k := fun he => hnot (by subst he; exact Finset.mem_map.mpr ⟨j, by simp, rfl⟩)
      simp [hrepr, hk]
  · intro hcoord y
    rw [← B.repr.inner_map_map, ← B.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum,
      Summable.tsum_prod' (lp.summable_inner (B.repr ((mkBlockOp B K).toFun y)) (B.repr x))
        (fun _ => (hasSum_fintype _).summable),
      Summable.tsum_prod' (lp.summable_inner (B.repr (y : H)) (B.repr z))
        (fun _ => (hasSum_fintype _).summable)]
    congr 1; ext k
    simp only [tsum_fintype, RCLike.inner_apply, mkBlockOp_repr, ← hcoord k, Matrix.mulVec,
      dotProduct, Matrix.conjTranspose_apply, RCLike.star_def, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring

private lemma prod_summable_iff {f : ℤ × Fin 6 → ℝ} (hf : ∀ q, 0 ≤ f q) :
    Summable f ↔ Summable (fun k : ℤ => ∑ i : Fin 6, f (k, i)) := by
  constructor
  · intro h
    have hi : ∀ i : Fin 6, Summable (fun k : ℤ => f (k, i)) := fun i =>
      h.comp_injective (fun _ _ he => (Prod.mk.inj he).1)
    exact summable_sum fun i _ => hi i
  · intro h
    refine (summable_prod_of_nonneg hf).mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa only [tsum_fintype] using h

private lemma modOp_isOperatorModulus
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) :
    IsOperatorModulus (mkBlockOp B diracBlock) (mkBlockOp B modBlock) := by
  let D := mkBlockOp B diracBlock
  let M := mkBlockOp B modBlock
  have hM_sa : ∀ x z : H, (∃ hx : x ∈ M.domain, M.toFun ⟨x, hx⟩ = z) ↔
      ∀ y : M.domain, inner ℂ (M.toFun y) x = inner ℂ (y : H) z := by
    intro x z
    rw [mkBlockOp_inner_adj]
    simp only [modBlock_conjTranspose]
    constructor
    · rintro ⟨hx, rfl⟩ k i; exact (mkBlockOp_repr B modBlock ⟨x, hx⟩ k i).symm
    · intro hc
      have hx : x ∈ M.domain :=
        mkBlockOp_mem_of_memℓp B modBlock (fun ⟨k, i⟩ => hc k i) (B.repr z).2
      exact ⟨hx, hilb_ext B fun ⟨k, i⟩ => (mkBlockOp_repr B modBlock _ k i).trans (hc k i)⟩
  have hM_pos : ∀ x : M.domain, 0 ≤ (inner ℂ (x : H) (M.toFun x)).re := by
    intro x
    have hsum : Summable (fun q : ℤ × Fin 6 =>
        inner ℂ (B.repr (x : H) q) (B.repr (M.toFun x) q)) :=
      lp.summable_inner (B.repr (x : H)) (B.repr (M.toFun x))
    have hsum_re : Summable (fun q : ℤ × Fin 6 =>
        (inner ℂ (B.repr (x : H) q) (B.repr (M.toFun x) q)).re) :=
      Complex.reCLM.summable hsum
    have hre : (inner ℂ (x : H) (M.toFun x)).re =
        ∑' q : ℤ × Fin 6, (inner ℂ (B.repr (x : H) q) (B.repr (M.toFun x) q)).re := by
      rw [← B.repr.inner_map_map, lp.inner_eq_tsum]; exact Complex.re_tsum hsum
    rw [hre, Summable.tsum_prod' hsum_re (fun _ => (hasSum_fintype _).summable)]
    refine tsum_nonneg fun k => ?_
    simp only [tsum_fintype]; rw [← Complex.re_sum]
    have hsum_eq : (∑ i : Fin 6, inner ℂ (B.repr (x : H) (k, i)) (B.repr (M.toFun x) (k, i))) =
        ∑ i : Fin 6, conj (B.repr (x : H) (k, i)) *
          (modBlock k).mulVec (fun j => B.repr (x : H) (k, j)) i :=
      Finset.sum_congr rfl fun i _ => by
        simp only [RCLike.inner_apply, M, mkBlockOp_repr]; exact mul_comm _ _
    rw [hsum_eq]; exact modBlock_pos k (fun j => B.repr (x : H) (k, j))
  have hnorm_eq : ∀ (k : ℤ) (v : Fin 6 → ℂ),
      ∑ i : Fin 6, ‖(modBlock k).mulVec v i‖ ^ 2 =
      ∑ i : Fin 6, ‖(diracBlock k).mulVec v i‖ ^ 2 := by
    intro k v
    have hsq : ∀ (L : Matrix (Fin 6) (Fin 6) ℂ),
        ((∑ i : Fin 6, ‖L.mulVec v i‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin 6, conj (v j) * (Lᴴ * L).mulVec v j := by
      intro L
      have hterm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := fun z => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
      rw [Complex.ofReal_sum]
      trans ∑ i : Fin 6, conj (L.mulVec v i) * L.mulVec v i
      · exact Finset.sum_congr rfl fun i _ => hterm _
      · simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          RCLike.star_def, Fin.sum_univ_six, map_add, map_mul]; ring
    exact Complex.ofReal_injective (by
      rw [hsq (modBlock k), hsq (diracBlock k), ← modBlock_sq k, modBlock_conjTranspose])
  have hdom_eq : ∀ x : H, x ∈ M.domain ↔ x ∈ D.domain := by
    intro x
    have hiff : ∀ (K : ℤ → Matrix (Fin 6) (Fin 6) ℂ),
        x ∈ (mkBlockOp B K).domain ↔
        Summable (fun k : ℤ => ∑ i : Fin 6, ‖(K k).mulVec (fun j => B.repr x (k, j)) i‖ ^ 2) :=
      fun K => (mkBlockOp_mem_iff B K x).trans (prod_summable_iff (fun _ => sq_nonneg _))
    rw [hiff, hiff]; simp only [hnorm_eq]
  refine ⟨⟨hM_sa, hM_pos⟩, fun x z => ?_⟩
  simp only [mkBlockOp_inner_adj B diracBlock]
  have hmul : ∀ (k : ℤ) (v : Fin 6 → ℂ) (i : Fin 6),
      (diracBlock k)ᴴ.mulVec ((diracBlock k).mulVec v) i =
      (modBlock k).mulVec ((modBlock k).mulVec v) i := fun k v i => by
    rw [Matrix.mulVec_mulVec, ← modBlock_sq k, ← Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨hx, hmx, rfl⟩
    refine ⟨(hdom_eq x).mp hx, fun k i => ?_⟩
    have h1 := mkBlockOp_repr B modBlock ⟨M.toFun ⟨x, hx⟩, hmx⟩ k i
    have h2 : ∀ j, B.repr (M.toFun ⟨x, hx⟩) (k, j) =
        (modBlock k).mulVec (fun r => B.repr x (k, r)) j :=
      fun j => mkBlockOp_repr B modBlock ⟨x, hx⟩ k j
    have hd : ∀ j, B.repr (D.toFun ⟨x, (hdom_eq x).mp hx⟩) (k, j) =
        (diracBlock k).mulVec (fun r => B.repr x (k, r)) j :=
      fun j => mkBlockOp_repr B diracBlock ⟨x, (hdom_eq x).mp hx⟩ k j
    simp only [h2] at h1
    change (diracBlock k)ᴴ.mulVec (fun j => B.repr (D.toFun ⟨x, (hdom_eq x).mp hx⟩) (k, j)) i =
      B.repr (M.toFun ⟨M.toFun ⟨x, hx⟩, hmx⟩) (k, i)
    simp only [hd]
    exact (hmul k (fun j => B.repr x (k, j)) i).trans h1.symm
  · rintro ⟨hx, hc⟩
    have hxM : x ∈ M.domain := (hdom_eq x).mpr hx
    have h2 : ∀ (k : ℤ) (j : Fin 6), B.repr (M.toFun ⟨x, hxM⟩) (k, j) =
        (modBlock k).mulVec (fun r => B.repr x (k, r)) j :=
      fun k j => mkBlockOp_repr B modBlock ⟨x, hxM⟩ k j
    have hd : ∀ (k : ℤ) (j : Fin 6), B.repr (D.toFun ⟨x, hx⟩) (k, j) =
        (diracBlock k).mulVec (fun r => B.repr x (k, r)) j :=
      fun k j => mkBlockOp_repr B diracBlock ⟨x, hx⟩ k j
    have hc' : ∀ (k : ℤ) (i : Fin 6),
        (modBlock k).mulVec (fun j => B.repr (M.toFun ⟨x, hxM⟩) (k, j)) i = B.repr z (k, i) :=
      fun k i => by
        have hck : (diracBlock k)ᴴ.mulVec (fun j => B.repr (D.toFun ⟨x, hx⟩) (k, j)) i =
            B.repr z (k, i) := hc k i
        simp only [hd k] at hck
        simp only [h2 k]; exact (hmul k _ i).symm.trans hck
    have hmx : M.toFun ⟨x, hxM⟩ ∈ M.domain :=
      mkBlockOp_mem_of_memℓp B modBlock (fun ⟨k, i⟩ => hc' k i) (B.repr z).2
    refine ⟨hxM, hmx, hilb_ext B fun ⟨k, i⟩ => ?_⟩
    exact (mkBlockOp_repr B modBlock ⟨M.toFun ⟨x, hxM⟩, hmx⟩ k i).trans (hc' k i)

private lemma hilb_tsum_inner_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (y : H) :
    ∑' q : ℤ × Fin 6, ‖inner ℂ (B q) y‖ ^ 2 = ‖y‖ ^ 2 := by
  have hs := B.hasSum_inner_mul_inner y y
  have hre : HasSum (fun q : ℤ × Fin 6 => (inner ℂ y (B q) * inner ℂ (B q) y).re)
      (inner ℂ y y).re := Complex.reCLM.hasSum hs
  have hin : (inner ℂ y y).re = ‖y‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) y
  rw [hin] at hre
  refine (hre.congr_fun fun q => ?_).tsum_eq
  symm
  have hcs : inner ℂ y (B q) = conj (inner ℂ (B q) y) := (inner_conj_symm y (B q)).symm
  rw [hcs, mul_comm, Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma mkBlockCLM_aux
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H)
    (S : ℤ → Matrix (Fin 6) (Fin 6) ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ k i j, ‖S k i j‖ ≤ C) (y : H) :
    (Summable fun q : ℤ × Fin 6 =>
        ‖(S q.1).mulVec (fun j => inner ℂ (B (q.1, j)) y) q.2‖ ^ 2) ∧
      ∑' q : ℤ × Fin 6, ‖(S q.1).mulVec (fun j => inner ℂ (B (q.1, j)) y) q.2‖ ^ 2 ≤
        (6 * C) ^ 2 * ‖y‖ ^ 2 := by
  have hy : Summable (fun q : ℤ × Fin 6 => ‖inner ℂ (B q) y‖ ^ 2) :=
    hilb_summable_inner_sq B y
  have hbound : ∀ F : Finset (ℤ × Fin 6),
      ∑ q ∈ F, ‖(S q.1).mulVec (fun j => inner ℂ (B (q.1, j)) y) q.2‖ ^ 2 ≤
        (6 * C) ^ 2 * ‖y‖ ^ 2 := fun F => by
    let K : Finset ℤ := F.image Prod.fst
    have hsub : F ⊆ K ×ˢ Finset.univ := fun q hq =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_univ _⟩
    calc ∑ q ∈ F, ‖(S q.1).mulVec (fun j => inner ℂ (B (q.1, j)) y) q.2‖ ^ 2
        ≤ ∑ q ∈ K ×ˢ (Finset.univ : Finset (Fin 6)),
            ‖(S q.1).mulVec (fun j => inner ℂ (B (q.1, j)) y) q.2‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ = ∑ k ∈ K, ∑ i : Fin 6, ‖(S k).mulVec (fun j => inner ℂ (B (k, j)) y) i‖ ^ 2 :=
          Finset.sum_product _ _ _
      _ ≤ ∑ k ∈ K, (36 * C ^ 2) * ∑ j : Fin 6, ‖inner ℂ (B (k, j)) y‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => mulVec_norm_sq_le (S k) _ C hC (hb k)
      _ = (6 * C) ^ 2 * ∑ q ∈ K ×ˢ (Finset.univ : Finset (Fin 6)), ‖inner ℂ (B q) y‖ ^ 2 := by
          rw [Finset.sum_product, ← Finset.mul_sum]; ring
      _ ≤ (6 * C) ^ 2 * ‖y‖ ^ 2 := by
          rw [← hilb_tsum_inner_sq B y]
          exact mul_le_mul_of_nonneg_left
            (hy.sum_le_tsum _ fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hf : Summable (fun q : ℤ × Fin 6 =>
      ‖(S q.1).mulVec (fun j => inner ℂ (B (q.1, j)) y) q.2‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hbound
  exact ⟨hf, hf.tsum_le_of_sum_le hbound⟩

private noncomputable def mkBlockCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H)
    (S : ℤ → Matrix (Fin 6) (Fin 6) ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ k i j, ‖S k i j‖ ≤ C) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun y => hilbBuild B _ (mkBlockCLM_aux B S C hC hb y).1
      map_add' := fun x y => hilb_ext_inner B fun ⟨k, i⟩ => by
        rw [hilbBuild_coord, inner_add_right, hilbBuild_coord, hilbBuild_coord]
        simp only [inner_add_right, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => hilb_ext_inner B fun ⟨k, i⟩ => by
        simp only [RingHom.id_apply, hilbBuild_coord, inner_smul_right,
          Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] }
    (6 * C) fun y => by
      let z : H := hilbBuild B _ (mkBlockCLM_aux B S C hC hb y).1
      have hts := (mkBlockCLM_aux B S C hC hb y).2
      have hnorm : ‖z‖ ^ 2 =
          ∑' q : ℤ × Fin 6, ‖(S q.1).mulVec (fun j => inner ℂ (B (q.1, j)) y) q.2‖ ^ 2 := by
        rw [← hilb_tsum_inner_sq B z]
        exact tsum_congr fun q => by dsimp only [z]; rw [hilbBuild_coord]
      have hts' : ‖z‖ ^ 2 ≤ (6 * C * ‖y‖) ^ 2 := by rw [hnorm, mul_pow]; exact hts
      exact le_of_sq_le_sq hts' (by positivity)

private lemma mkBlockCLM_repr
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H)
    (S : ℤ → Matrix (Fin 6) (Fin 6) ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ k i j, ‖S k i j‖ ≤ C) (y : H) (k : ℤ) (i : Fin 6) :
    B.repr (mkBlockCLM B S C hC hb y) (k, i) =
      (S k).mulVec (fun j => B.repr y (k, j)) i := by
  simp only [B.repr_apply_apply]; exact hilbBuild_coord B _ (mkBlockCLM_aux B S C hC hb y).1 (k, i)

private lemma modOp_hasCompactResolvent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) :
    HasCompactResolvent (mkBlockOp B modBlock) := by
  let M := mkBlockOp B modBlock
  have hb_all : ∀ k i j, ‖resBlock k i j‖ ≤ 4 := fun k i j =>
    le_trans (resBlock_entry_bound k i j)
      (div_le_self (by norm_num) (by linarith [abs_nonneg ((k : ℝ) + 2⁻¹)]))
  let R : H →L[ℂ] H := mkBlockCLM B resBlock 4 (by norm_num) hb_all
  refine ⟨-1, R, ?_, ?_, ?_⟩
  · let Strunc (n : ℕ) (k : ℤ) : Matrix (Fin 6) (Fin 6) ℂ :=
      if k.natAbs ≤ n then resBlock k else 0
    let Rn (n : ℕ) : H →L[ℂ] H := mkBlockCLM B (Strunc n) 4 (by norm_num) fun k i j => by
      dsimp only [Strunc]; split_ifs
      · exact hb_all k i j
      · simp only [Matrix.zero_apply, norm_zero]; norm_num
    have hRn_cpt : ∀ n : ℕ, IsCompactOperator (Rn n) := fun n => by
      let idx : Finset (ℤ × Fin 6) :=
        Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ (Finset.univ : Finset (Fin 6))
      let W : Submodule ℂ H := Submodule.span ℂ (B '' (idx : Set (ℤ × Fin 6)))
      have : FiniteDimensional ℂ W :=
        FiniteDimensional.span_of_finite ℂ (idx.finite_toSet.image B)
      have : ProperSpace W := FiniteDimensional.proper ℂ W
      let fW : H →L[ℂ] W := (Rn n).codRestrict W fun y => by
        have hrepr : ∀ q ∉ idx, B.repr (Rn n y) q = 0 := by
          rintro ⟨k, i⟩ hnot
          have hk : ¬ k.natAbs ≤ n := fun hle => hnot (by
            have h1 : -(n : ℤ) ≤ k ∧ k ≤ (n : ℤ) :=
              abs_le.mp (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hle)
            exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1, Finset.mem_univ i⟩)
          rw [mkBlockCLM_repr]; simp [Strunc, hk, Matrix.mulVec, dotProduct]
        have heq : Rn n y = ∑ q ∈ idx, B.repr (Rn n y) q • B q := by
          apply B.repr.injective; ext q
          simp only [B.repr_apply_apply, inner_sum, inner_smul_right,
            orthonormal_iff_ite.mp B.orthonormal, mul_ite, mul_one, mul_zero]
          by_cases hq : q ∈ idx
          · rw [Finset.sum_eq_single q (fun r _ hr => if_neg (fun he => hr he.symm))
              (fun h => absurd hq h), if_pos rfl]
          · rw [← B.repr_apply_apply, hrepr q hq,
              Finset.sum_eq_zero fun r hr => if_neg (fun he => hq (by rwa [he]))]
        rw [heq]
        exact Submodule.sum_mem W fun q hq =>
          W.smul_mem _ (Submodule.subset_span ⟨q, Finset.mem_coe.mpr hq, rfl⟩)
      have hcomp : Rn n = W.subtypeL.comp fW := by ext y; rfl
      have hfW_cpt : IsCompactOperator fW := by
        have hopen : IsOpen (fW ⁻¹' Metric.ball (0 : W) 1) :=
          Metric.isOpen_ball.preimage fW.continuous
        have h0mem : (0 : H) ∈ fW ⁻¹' Metric.ball (0 : W) 1 := by
          simp [map_zero]
        exact ⟨Metric.closedBall (0 : W) 1, ProperSpace.isCompact_closedBall 0 1,
          Filter.mem_of_superset (hopen.mem_nhds h0mem)
            fun _ hx => Metric.ball_subset_closedBall hx⟩
      rw [hcomp]; exact hfW_cpt.clm_comp W.subtypeL
    have htend : Filter.Tendsto Rn Filter.atTop (nhds R) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (24 / ε)
      refine ⟨N + 1, fun n hn => ?_⟩
      let Sdiff (k : ℤ) : Matrix (Fin 6) (Fin 6) ℂ :=
        if k.natAbs ≤ n then 0 else resBlock k
      have hcd_pos : (0 : ℝ) ≤ 4 / ((n : ℝ) + 1) := by positivity
      have hb_diff : ∀ k i j, ‖Sdiff k i j‖ ≤ 4 / ((n : ℝ) + 1) := fun k i j => by
        dsimp only [Sdiff]; split_ifs with hk
        · simp [hcd_pos]
        · refine le_trans (resBlock_entry_bound k i j)
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
          have hkn : (n : ℝ) + 1 ≤ |(k : ℝ)| := by
            have hnat : n + 1 ≤ k.natAbs := by omega
            have hcast : ((n + 1 : ℕ) : ℝ) ≤ (k.natAbs : ℝ) := Nat.cast_le.mpr hnat
            simpa [Nat.cast_add] using hcast
          have htri : |(k : ℝ)| - 2⁻¹ ≤ |(k : ℝ) + 2⁻¹| := by
            have := abs_sub_abs_le_abs_sub (k : ℝ) (-2⁻¹ : ℝ)
            norm_num at this; simpa [sub_eq_add_neg] using this
          linarith
      let Dclm := mkBlockCLM B Sdiff (4 / ((n : ℝ) + 1)) hcd_pos hb_diff
      have hsub : Rn n - R = -Dclm := by
        ext y; apply B.repr.injective; ext ⟨k, i⟩
        simp only [FunLike.coe_sub, neg_apply, Pi.sub_apply, map_sub, map_neg, lp.coeFn_sub,
          lp.coeFn_neg, Pi.neg_apply, Rn, R, Dclm, mkBlockCLM_repr, Strunc, Sdiff]
        split_ifs <;> simp [Matrix.mulVec, dotProduct]
      rw [dist_eq_norm, hsub, norm_neg]
      have hle : ‖Dclm‖ ≤ 6 * (4 / ((n : ℝ) + 1)) :=
        LinearMap.mkContinuous_norm_le _ (by positivity) _
      refine lt_of_le_of_lt hle ?_
      have hnN : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (show N < n + 1 by omega)
      rw [show 6 * (4 / ((n : ℝ) + 1)) = 24 / ((n : ℝ) + 1) by ring,
        div_lt_iff₀ (by positivity)]
      have hN' : 24 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall hRn_cpt)
  · intro x
    apply B.repr.injective; ext ⟨k, i⟩
    rw [mkBlockCLM_repr]
    have hsum_rem : (fun j : Fin 6 => B.repr (M.toFun x - (-1 : ℂ) • (x : H)) (k, j)) =
        (modBlock k + 1).mulVec (fun r => B.repr (x : H) (k, r)) := by
      ext j; simp [M, mkBlockOp_repr, Matrix.add_mulVec]
    rw [hsum_rem, Matrix.mulVec_mulVec, resBlock_mul_left, Matrix.one_mulVec]
  · intro y
    have hmul : ∀ (k : ℤ) (i : Fin 6),
        (modBlock k).mulVec (fun j => B.repr (R y) (k, j)) i =
        B.repr y (k, i) - B.repr (R y) (k, i) := fun k i => by
      have h := congrFun (congrArg (fun L => L.mulVec (fun r => B.repr y (k, r)))
        (resBlock_mul_right k)) i
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec] at h
      simp only [R, mkBlockCLM_repr]; exact eq_sub_of_add_eq h
    have hy_mem : R y ∈ M.domain :=
      mkBlockOp_mem_of_memℓp B modBlock (fun ⟨k, i⟩ => hmul k i)
        ((B.repr y).2.sub (B.repr (R y)).2)
    refine ⟨hy_mem, B.repr.injective ?_⟩
    ext ⟨k, i⟩
    simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, neg_mul, one_mul, sub_neg_eq_add, mkBlockOp_repr]
    rw [hmul k i, sub_add_cancel]

private lemma diracOp_not_weightedShift
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis (ℤ × Fin 6) ℂ H) (e₀ : ℕ → H)
    (he_ne : ∀ n, e₀ n ≠ 0)
    (he_orth : Pairwise fun m n => inner ℂ (e₀ m) (e₀ n) = 0)
    (he_dense : Dense ((Submodule.span ℂ (Set.range e₀) : Submodule ℂ H) : Set H))
    (W : H ≃ₗᵢ[ℂ] H) (T : ClosedLinearOperator H) (lam : ℕ → ℂ) (ψ : ℕ → ℕ)
    (hWT : IsUnitaryConjugate W (mkBlockOp B diracBlock) T)
    (hT : HasWeightedShiftForm e₀ T lam ψ) : False := by
  let D := mkBlockOp B diracBlock
  let u : H := B (0, 3)
  let v : H := B (0, 2)
  have hu_ne : u ≠ 0 := by
    intro h0; have := B.orthonormal.1 (0, 3); rw [show B (0, 3) = 0 from h0, norm_zero] at this
    norm_num at this
  have hreprB : ∀ (p q : ℤ × Fin 6), B.repr (B p) q = if p = q then 1 else 0 := fun p q => by
    rw [B.repr_apply_apply]; rw [orthonormal_iff_ite.mp B.orthonormal]
    by_cases h : p = q <;> simp [h, eq_comm]
  have hu_adj : ∀ x : D.domain, inner ℂ (D.toFun x) u = inner ℂ (x : H) ((2⁻¹ : ℂ) • u) := by
    rw [mkBlockOp_inner_adj]; intro k i
    simp only [u, hilb_repr_smul, hreprB, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      Matrix.conjTranspose_apply]
    by_cases hk : 0 = k
    · subst hk; fin_cases i <;> simp [diracBlock, nilMat]
    · simp [Prod.mk.injEq, hk]
  have hv_adj : ∀ x : D.domain, inner ℂ (D.toFun x) v = inner ℂ (x : H) ((2⁻¹ : ℂ) • v + u) := by
    rw [mkBlockOp_inner_adj]; intro k i
    simp only [u, v, hilb_repr_add, hilb_repr_smul, hreprB, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Matrix.conjTranspose_apply]
    by_cases hk : 0 = k
    · subst hk; fin_cases i <;> simp [diracBlock, nilMat]
    · simp [Prod.mk.injEq, hk]
  have hno_i : ∀ η : H,
      (∀ x : D.domain, inner ℂ (D.toFun x) η = inner ℂ (x : H) ((Complex.I / 2) • η)) → η = 0 := by
    intro η hη
    rw [mkBlockOp_inner_adj] at hη
    apply B.repr.injective; ext ⟨k, i⟩
    simp only [map_zero, lp.coeFn_zero, Pi.zero_apply]
    set w : Fin 6 → ℂ := fun j => B.repr η (k, j)
    set α : ℂ := (k : ℂ) + 2⁻¹ - Complex.I / 2
    have hα : α ≠ 0 := fun h0 => by have := congrArg Complex.im h0; simp [α] at this
    have hN : nilMatᴴ.mulVec w = (-α) • w := by
      ext r; have hr := hη k r
      have hdb : (diracBlock k)ᴴ = ((k : ℂ) + 2⁻¹) • 1 + nilMatᴴ := by
        ext a b; by_cases hab : a = b <;>
          simp [diracBlock, hab, eq_comm, Matrix.conjTranspose_apply, RCLike.star_def]
      rw [hdb, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hr
      change nilMatᴴ.mulVec w r = -α * w r
      dsimp only [α]; linear_combination hr
    have h0 : (0 : Fin 6 → ℂ) = (α ^ 2) • w := by
      have h2 := congrArg nilMatᴴ.mulVec hN
      rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, nilMat_sq, Matrix.conjTranspose_zero,
        Matrix.zero_mulVec, Matrix.mulVec_smul, hN, smul_smul] at h2
      simpa [sq] using h2
    have hi := congrFun h0 i
    exact (mul_eq_zero.mp hi.symm).resolve_left (pow_ne_zero 2 hα)
  exact not_unitaryConj_weightedShift D e₀ he_ne he_orth he_dense u v hu_ne hu_adj hv_adj hno_i
    W T lam ψ hWT hT

/-! ### Section 3: Compact group `G = Multiplicative (AddCircle 1) × Perm (Fin 3)` -/

private abbrev T1 := Multiplicative (AddCircle (1 : ℝ))
private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev CG := T1 × S3

private noncomputable instance : TopologicalSpace T1 :=
  inferInstanceAs (TopologicalSpace (AddCircle (1 : ℝ)))

private instance : IsTopologicalGroup T1 :=
  { continuous_mul := (continuous_add : Continuous fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => p.1 + p.2)
    continuous_inv := (continuous_neg : Continuous fun x : AddCircle (1 : ℝ) => -x) }

private instance : CompactSpace T1 :=
  inferInstanceAs (CompactSpace (AddCircle (1 : ℝ)))

private instance : T2Space T1 :=
  inferInstanceAs (T2Space (AddCircle (1 : ℝ)))

private noncomputable instance : MeasurableSpace T1 :=
  inferInstanceAs (MeasurableSpace (AddCircle (1 : ℝ)))

private instance : BorelSpace T1 :=
  inferInstanceAs (BorelSpace (AddCircle (1 : ℝ)))

private instance : TopologicalSpace S3 := ⊥
private instance : DiscreteTopology S3 := ⟨rfl⟩
private instance : IsTopologicalGroup S3 :=
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }
private instance : MeasurableSpace S3 := ⊤
private instance : BorelSpace S3 := ⟨(@borel_eq_top_of_discrete S3 _ _).symm⟩

private instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

private noncomputable def muT : Measure T1 :=
  (AddCircle.haarAddCircle (T := (1 : ℝ))).map Multiplicative.ofAdd

private lemma muT_isProb : IsProbabilityMeasure muT :=
  Measure.isProbabilityMeasure_map (f := (Multiplicative.ofAdd : AddCircle (1 : ℝ) → T1))
    measurable_id.aemeasurable

private lemma muT_isHaar : muT.IsHaarMeasure :=
  { map_mul_left_eq_self := fun g => by
      ext s hs
      have hm : Measurable (Multiplicative.ofAdd : AddCircle (1 : ℝ) → T1) := measurable_id
      rw [Measure.map_apply (measurable_const_mul g) hs, muT,
        Measure.map_apply hm ((measurable_const_mul g) hs), Measure.map_apply hm hs]
      have hinv := congrArg (fun ν : Measure (AddCircle (1 : ℝ)) => ν s)
        (map_add_left_eq_self (AddCircle.haarAddCircle (T := (1 : ℝ))) (Multiplicative.toAdd g))
      rwa [Measure.map_apply (measurable_const_add (Multiplicative.toAdd g)) hs] at hinv
    lt_top_of_isCompact := fun K _ => by
      have := muT_isProb; exact measure_lt_top muT K
    open_pos := fun U hU hne => by
      have hm : Measurable (Multiplicative.ofAdd : AddCircle (1 : ℝ) → T1) := measurable_id
      rw [muT, Measure.map_apply hm hU.measurableSet]
      have hU' : IsOpen (Multiplicative.ofAdd ⁻¹' U) := hU
      have hne' : (Multiplicative.ofAdd ⁻¹' U).Nonempty := hne
      exact IsOpen.measure_ne_zero (AddCircle.haarAddCircle (T := (1 : ℝ))) hU' hne' }

private noncomputable def muS : Measure S3 := ((6 : ENNReal)⁻¹) • Measure.count

private lemma card_S3 : Fintype.card S3 = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

private lemma muS_isProb : IsProbabilityMeasure muS := by
  refine ⟨?_⟩
  simp only [muS, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    card_S3, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma muS_isHaar : muS.IsHaarMeasure :=
  { map_mul_left_eq_self := fun g => by
      ext s _
      simp only [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
        muS, Measure.smul_apply, smul_eq_mul]
      congr 1
      let t : Set S3 := (fun x => g * x) ⁻¹' s
      rw [Measure.count_apply_finite t t.toFinite, Measure.count_apply_finite s s.toFinite]
      congr 1
      refine Finset.card_bij (fun x _ => g * x)
        (fun x hx => s.toFinite.mem_toFinset.mpr (t.toFinite.mem_toFinset.mp hx))
        (fun _ _ _ _ h => mul_left_cancel h)
        (fun y hy => ⟨g⁻¹ * y, t.toFinite.mem_toFinset.mpr (by
          change g * (g⁻¹ * y) ∈ s; rw [mul_inv_cancel_left]; exact s.toFinite.mem_toFinset.mp hy),
          mul_inv_cancel_left g y⟩)
    lt_top_of_isCompact := fun K _ => by
      have := muS_isProb; exact measure_lt_top muS K
    open_pos := fun U _ ⟨x, hx⟩ => by
      simp only [muS, Measure.smul_apply, smul_eq_mul]
      refine (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num)) ?_).ne'
      exact ne_of_gt (lt_of_lt_of_le (by simp : (0 : ENNReal) < Measure.count ({x} : Set S3))
        (measure_mono (Set.singleton_subset_iff.mpr hx))) }

private noncomputable def muG : Measure CG :=
  have := muT_isProb; have := muS_isProb; muT.prod muS

private noncomputable instance : muG.IsHaarMeasure := by
  have := muT_isHaar; have := muS_isHaar; have := muT_isProb; have := muS_isProb
  dsimp only [muG]; infer_instance

private instance : IsProbabilityMeasure muG := by
  have := muT_isProb; have := muS_isProb; dsimp only [muG]; infer_instance

/-- Cube root of unity `ω = -1/2 + (√3 / 2) I` for the standard `2`-dim unitary irrep of `S₃`. -/
private noncomputable def omega3 : ℂ := -2⁻¹ + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

private lemma omega3_props :
    omega3 ^ 3 = 1 ∧ omega3 ^ 2 + omega3 + 1 = 0 ∧ conj omega3 = omega3 ^ 2 ∧
    omega3 * omega3 ^ 2 = 1 ∧ omega3 ≠ omega3 ^ 2 := by
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h2 : omega3 ^ 2 + omega3 + 1 = 0 := by
    simp only [omega3, Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination ((4⁻¹ : ℂ) * Complex.I ^ 2) * hs3 + ((3 / 4 : ℂ)) * hI2
  have h3 : omega3 ^ 3 = 1 := by linear_combination (omega3 - 1) * h2
  have hc : conj omega3 = omega3 ^ 2 := by
    have hre : (conj omega3).re = (omega3 ^ 2).re := by
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      simp only [omega3, sq, Complex.conj_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
        Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      norm_num; nlinarith [hs]
    have him : (conj omega3).im = (omega3 ^ 2).im := by
      simp only [omega3, sq, Complex.conj_im, Complex.add_re, Complex.neg_re, Complex.mul_re,
        Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      norm_num; ring
    exact Complex.ext hre him
  refine ⟨h3, h2, hc, by rw [← pow_succ']; exact h3, fun heq => ?_⟩
  have him := congrArg Complex.im heq
  rw [← hc, Complex.conj_im] at him
  have him_pos : 0 < omega3.im := by simp [omega3]
  linarith

private def s3Elems : Fin 6 → S3
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 2 => Equiv.swap 1 2 * Equiv.swap 0 1
  | 3 => Equiv.swap 1 2
  | 4 => Equiv.swap 0 1
  | 5 => Equiv.swap 0 2

private lemma s3Elems_sign (i : Fin 6) :
    Equiv.Perm.sign (s3Elems i) = if i.1 < 3 then 1 else -1 := by
  fin_cases i <;> simp [s3Elems]

private lemma s3Elems_zero (i : Fin 6) : (s3Elems i 0).1 = i.1 % 3 := by
  fin_cases i <;> simp [s3Elems, Equiv.swap_apply_def]

private lemma s3Elems_bij : Function.Bijective s3Elems := by
  refine (Fintype.bijective_iff_injective_and_card s3Elems).mpr ⟨fun i j hij => ?_, by simp [card_S3]⟩
  have hs := congrArg Equiv.Perm.sign hij
  have hz := congrArg (fun σ : S3 => (σ 0).1) hij
  rw [s3Elems_sign, s3Elems_sign] at hs
  rw [s3Elems_zero, s3Elems_zero] at hz
  fin_cases i <;> fin_cases j <;> simp_all

private lemma sum_S3 {α : Type*} [AddCommMonoid α] (f : S3 → α) :
    ∑ σ : S3, f σ = ∑ i : Fin 6, f (s3Elems i) :=
  (Fintype.sum_bijective s3Elems s3Elems_bij _ _ fun _ => rfl).symm

/-- Explicit monomial `2 × 2` unitary matrix of `σ ∈ S₃`: `(0 1 2) ↦ diag(ω, ω²)`,
`(1 2) ↦ [[0, 1], [1, 0]]`. -/
private noncomputable def stdMat (σ : S3) : Matrix (Fin 2) (Fin 2) ℂ :=
  let e : ℕ := (σ 0).1
  if Equiv.Perm.sign σ = 1 then
    ![![omega3 ^ e, 0], ![0, omega3 ^ ((3 - e) % 3)]]
  else
    ![![0, omega3 ^ e], ![omega3 ^ ((3 - e) % 3), 0]]

private lemma stdMat_s3Elems (a : Fin 6) : stdMat (s3Elems a) = match a with
    | 0 => ![![1, 0], ![0, 1]]
    | 1 => ![![omega3, 0], ![0, omega3 ^ 2]]
    | 2 => ![![omega3 ^ 2, 0], ![0, omega3]]
    | 3 => ![![0, 1], ![1, 0]]
    | 4 => ![![0, omega3], ![omega3 ^ 2, 0]]
    | 5 => ![![0, omega3 ^ 2], ![omega3, 0]] := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [stdMat, s3Elems_sign, s3Elems_zero]

private def s3MulIdx (p q : Fin 6) : Fin 6 :=
  if p.1 < 3 then
    if q.1 < 3 then ⟨(p.1 + q.1) % 3, by omega⟩ else ⟨3 + (p.1 + q.1) % 3, by omega⟩
  else
    if q.1 < 3 then ⟨3 + (p.1 + 3 - q.1) % 3, by omega⟩ else ⟨(p.1 + 3 - q.1 % 3) % 3, by omega⟩

private lemma stdMat_mul (σ τ : S3) : stdMat (σ * τ) = stdMat σ * stdMat τ := by
  obtain ⟨a, rfl⟩ := s3Elems_bij.2 σ
  obtain ⟨b, rfl⟩ := s3Elems_bij.2 τ
  obtain ⟨h3, _, _, _, _⟩ := omega3_props
  have happ : s3Elems a * s3Elems b = s3Elems (s3MulIdx a b) := by
    fin_cases a <;> fin_cases b <;> ext x <;> fin_cases x <;>
      simp [s3Elems, s3MulIdx, Equiv.swap_apply_def]
  have h4 : omega3 ^ 4 = omega3 := by linear_combination omega3 * h3
  rw [happ]
  fin_cases a <;> fin_cases b <;> ext i j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
    fin_cases i <;> fin_cases j <;>
    simp [s3MulIdx, stdMat_s3Elems] <;>
    (try ring_nf) <;> simp [h3, h4]

private lemma stdMat_unitary (σ : S3) : stdMat σ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  obtain ⟨a, rfl⟩ := s3Elems_bij.2 σ
  obtain ⟨h3, _, hc, _, _⟩ := omega3_props
  have h6 : omega3 ^ 6 = 1 := by linear_combination (omega3 ^ 3 + 1) * h3
  rw [Matrix.mem_unitaryGroup_iff]
  change stdMat (s3Elems a) * (stdMat (s3Elems a))ᴴ = 1
  fin_cases a <;> ext i j <;>
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;>
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] <;>
    fin_cases i <;> fin_cases j <;>
    simp [stdMat_s3Elems, hc]
  all_goals ((try ring_nf); try simp only [h3, h6])

private noncomputable def stdRep : S3 →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun σ := ⟨stdMat σ, stdMat_unitary σ⟩
  map_one' := Subtype.ext (by
    ext i j
    change stdMat (s3Elems 0) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    rw [stdMat_s3Elems, Matrix.one_apply]; fin_cases i <;> fin_cases j <;> simp)
  map_mul' σ τ := Subtype.ext (stdMat_mul σ τ)

private lemma stdRep_irred : IsIrreducibleUnitaryRep stdRep := by
  obtain ⟨_, _, _, _, hne⟩ := omega3_props
  refine ⟨by norm_num, fun W hinv => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · refine Or.inr (eq_top_iff.mpr fun u _ => ?_)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hc3 : (stdRep (s3Elems 1)).1 = ![![omega3, 0], ![0, omega3 ^ 2]] := stdMat_s3Elems 1
    have hs12 : (stdRep (s3Elems 3)).1 = ![![0, 1], ![1, 0]] := stdMat_s3Elems 3
    have hproj0 : ∀ w ∈ W, w 0 ≠ 0 → (![1, 0] : Fin 2 → ℂ) ∈ W := by
      intro w hw hw0
      have h1 : (stdRep (s3Elems 1)).1.mulVec w - (omega3 ^ 2) • w ∈ W :=
        W.sub_mem (hinv (s3Elems 1) w hw) (W.smul_mem _ hw)
      have heq : (stdRep (s3Elems 1)).1.mulVec w - (omega3 ^ 2) • w =
          ((omega3 - omega3 ^ 2) * w 0) • (![1, 0] : Fin 2 → ℂ) := by
        ext i; fin_cases i <;> simp [hc3, Matrix.mulVec, dotProduct]; ring
      rw [heq] at h1
      have hc_ne : (omega3 - omega3 ^ 2) * w 0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hw0
      have h2 := W.smul_mem ((omega3 - omega3 ^ 2) * w 0)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at h2
    have he0 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
      by_cases hv00 : v 0 ≠ 0
      · exact hproj0 v hvW hv00
      · push Not at hv00
        have hv1 : v 1 ≠ 0 := fun h1 => hv0 (by ext i; fin_cases i <;> assumption)
        have hw : (stdRep (s3Elems 3)).1.mulVec v ∈ W := hinv (s3Elems 3) v hvW
        exact hproj0 _ hw (by simpa [hs12, Matrix.mulVec, dotProduct] using hv1)
    have he1 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
      have hw := hinv (s3Elems 3) (![1, 0] : Fin 2 → ℂ) he0
      have heq : (stdRep (s3Elems 3)).1.mulVec (![1, 0] : Fin 2 → ℂ) = (![0, 1] : Fin 2 → ℂ) := by
        ext i; fin_cases i <;> simp [hs12, Matrix.mulVec, dotProduct]
      rwa [heq] at hw
    have hu : u = u 0 • (![1, 0] : Fin 2 → ℂ) + u 1 • (![0, 1] : Fin 2 → ℂ) := by
      ext i; fin_cases i <;> simp
    rw [hu]; exact W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)

/-- The `6` unnormalized irreducible unitary matrix coefficients of `S₃` and their inverse norms. -/
private noncomputable def phiS3 (r : Fin 6) (σ : S3) : ℂ :=
  match r with
  | 0 => 1
  | 1 => ((Equiv.Perm.sign σ : ℤ) : ℂ)
  | 2 => stdMat σ 0 0
  | 3 => stdMat σ 0 1
  | 4 => stdMat σ 1 0
  | 5 => stdMat σ 1 1

private noncomputable def scaleS3 (r : Fin 6) : ℝ :=
  if r.1 < 2 then 1 else Real.sqrt 2

private lemma phiS3_orth (r s : Fin 6) :
    ((6 : ℝ)⁻¹ : ℂ) * ∑ σ : S3, conj (phiS3 r σ) * phiS3 s σ =
    if r = s then (((scaleS3 r) ^ 2 : ℝ)⁻¹ : ℂ) else 0 := by
  obtain ⟨h3, h2, hc, _, _⟩ := omega3_props
  have h4 : omega3 ^ 4 = omega3 := by linear_combination omega3 * h3
  have h5 : omega3 ^ 5 = omega3 ^ 2 := by linear_combination omega3 ^ 2 * h3
  have h6 : omega3 ^ 6 = 1 := by linear_combination (omega3 ^ 3 + 1) * h3
  have hw2 : omega3 ^ 2 = -omega3 - 1 := by linear_combination h2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [sum_S3]
  fin_cases r <;> fin_cases s <;>
    simp [Fin.sum_univ_six, phiS3, stdMat_s3Elems, s3Elems_sign, scaleS3, hc]
  all_goals ((try ring_nf); (try simp only [h6, h5, h4, h3, hw2]); try ring)

/-! ### Section 3b: Peter-Weyl basis, GNS representation, left regular action, and disproof -/

private lemma scaleS3_pos (r : Fin 6) : 0 < scaleS3 r := by
  dsimp only [scaleS3]; split_ifs <;> positivity

private lemma phiS3_span_top : Submodule.span ℂ (Set.range phiS3) = ⊤ := by
  have hli : LinearIndependent ℂ phiS3 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have h0 : ((6 : ℝ)⁻¹ : ℂ) * ∑ σ : S3, conj (phiS3 r σ) * (∑ s : Fin 6, g s • phiS3 s) σ = 0 := by
      rw [hg]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h0
    rw [Finset.sum_comm] at h0
    have h1 : ∑ s : Fin 6, g s * (((6 : ℝ)⁻¹ : ℂ) * ∑ σ : S3, conj (phiS3 r σ) * phiS3 s σ) = 0 := by
      rw [← h0]; refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    simp only [phiS3_orth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    have hsc : (((scaleS3 r ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (scaleS3_pos r).ne'))
    exact (mul_eq_zero.mp h1).resolve_right (by simpa using hsc)
  exact hli.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_pi, card_S3, Fintype.card_fin])

private lemma cont_snd_S3 {X : Type*} [TopologicalSpace X] (u : S3 → X) :
    Continuous (fun g : CG => u g.2) :=
  (continuous_of_discreteTopology (f := u)).comp continuous_snd

private noncomputable def chiPair (p : ℤ × Fin 6) : C(CG, ℂ) where
  toFun g := fourier (T := (1 : ℝ)) p.1 (Multiplicative.toAdd g.1) * phiS3 p.2 g.2
  continuous_toFun :=
    ((fourier (T := (1 : ℝ)) p.1).continuous.comp continuous_fst).mul (cont_snd_S3 (phiS3 p.2))

private lemma integral_CG_cont (F : C(CG, ℂ)) :
    ∫ g, F g ∂muG = ((6 : ℝ)⁻¹ : ℂ) * ∑ σ : S3,
      ∫ θ : AddCircle (1 : ℝ), F (Multiplicative.ofAdd θ, σ)
        ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  have := muT_isProb; have := muS_isProb
  rw [show muG = muT.prod muS from rfl,
    MeasureTheory.integral_prod_symm F
      (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)),
    show muS = (6 : ENNReal)⁻¹ • Measure.count from rfl, integral_smul_measure,
    integral_fintype]; swap
  · exact Integrable.of_finite
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
  have hct : Continuous (fun t : T1 => F (t, σ)) :=
    F.continuous.comp (continuous_id.prodMk continuous_const)
  exact integral_map (φ := (Multiplicative.ofAdd : AddCircle (1 : ℝ) → T1))
    measurable_id.aemeasurable hct.aestronglyMeasurable

private lemma fourier_orth (k m : ℤ) :
    ∫ θ : AddCircle (1 : ℝ),
      conj (fourier (T := (1 : ℝ)) k θ) * fourier (T := (1 : ℝ)) m θ
        ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) = if k = m then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_fourier (T := (1 : ℝ))) k m
  rw [ContinuousMap.inner_toLp] at h
  simpa only [RCLike.inner_apply, mul_comm] using h

private lemma chiPair_inner (p q : ℤ × Fin 6) :
    inner ℂ (ContinuousMap.toLp 2 muG ℂ (chiPair p))
      (ContinuousMap.toLp 2 muG ℂ (chiPair q)) =
    if p = q then (((scaleS3 p.2 ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [ContinuousMap.inner_toLp]
  let F : C(CG, ℂ) := star (chiPair p) * chiPair q
  have hi : (∫ g, chiPair q g * conj (chiPair p g) ∂muG) = ∫ g, F g ∂muG :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  change (∫ g, chiPair q g * conj (chiPair p g) ∂muG) = _
  rw [hi, integral_CG_cont F]
  have hfac : ((6 : ℝ)⁻¹ : ℂ) * ∑ σ : S3,
      ∫ θ : AddCircle (1 : ℝ), F (Multiplicative.ofAdd θ, σ)
        ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) =
      (∫ θ : AddCircle (1 : ℝ),
        conj (fourier (T := (1 : ℝ)) p.1 θ) * fourier (T := (1 : ℝ)) q.1 θ
          ∂(AddCircle.haarAddCircle (T := (1 : ℝ)))) *
      (((6 : ℝ)⁻¹ : ℂ) * ∑ σ : S3, conj (phiS3 p.2 σ) * phiS3 q.2 σ) := by
    have hstep : ∀ σ : S3,
        ∫ θ : AddCircle (1 : ℝ), F (Multiplicative.ofAdd θ, σ)
          ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) =
        (conj (phiS3 p.2 σ) * phiS3 q.2 σ) *
        ∫ θ : AddCircle (1 : ℝ),
          conj (fourier (T := (1 : ℝ)) p.1 θ) * fourier (T := (1 : ℝ)) q.1 θ
            ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) := fun σ => by
      rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      change conj (fourier (T := (1 : ℝ)) p.1 θ * phiS3 p.2 σ) *
        (fourier (T := (1 : ℝ)) q.1 θ * phiS3 q.2 σ) = _
      rw [map_mul]; ring
    simp only [hstep, ← Finset.sum_mul]; ring
  rw [hfac, fourier_orth, phiS3_orth]
  rcases p with ⟨k, r⟩; rcases q with ⟨m, s⟩
  by_cases hkm : k = m <;> by_cases hrs : r = s <;> simp [Prod.mk.injEq, hkm, hrs]

private lemma chiPair_toLp_ne_zero (p : ℤ × Fin 6) :
    ContinuousMap.toLp 2 muG ℂ (chiPair p) ≠ 0 := fun h0 => by
  have h := chiPair_inner p p
  rw [h0, inner_zero_right, if_pos rfl] at h
  exact inv_ne_zero (pow_ne_zero 2 (scaleS3_pos p.2).ne') (Complex.ofReal_injective h.symm)

private lemma chiPair_dense :
    Dense ((Submodule.span ℂ
      (Set.range fun p : ℤ × Fin 6 => ContinuousMap.toLp 2 muG ℂ (chiPair p)) :
        Submodule ℂ (Lp ℂ 2 muG)) : Set (Lp ℂ 2 muG)) := by
  let S : Submodule ℂ (Lp ℂ 2 muG) :=
    Submodule.span ℂ (Set.range fun p : ℤ × Fin 6 => ContinuousMap.toLp 2 muG ℂ (chiPair p))
  have hcont_mem : ∀ F : C(CG, ℂ), ContinuousMap.toLp 2 muG ℂ F ∈ closure (S : Set (Lp ℂ 2 muG)) := by
    intro F
    have hslice : ∀ (f : C(AddCircle (1 : ℝ), ℂ)) (σ₀ : S3),
        let Gf : C(CG, ℂ) :=
          ⟨fun g => f (Multiplicative.toAdd g.1) * if g.2 = σ₀ then 1 else 0,
            (f.continuous.comp continuous_fst).mul
              (cont_snd_S3 fun σ => if σ = σ₀ then (1 : ℂ) else 0)⟩
        ContinuousMap.toLp 2 muG ℂ Gf ∈ closure (S : Set (Lp ℂ 2 muG)) := by
      intro f σ₀ Gf
      rw [Metric.mem_closure_iff]
      intro ε hε
      let sf : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) :=
        Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))
      have hfd : f ∈ closure (sf : Set C(AddCircle (1 : ℝ), ℂ)) := by
        have hcl : sf.topologicalClosure = ⊤ := span_fourier_closure_eq_top (T := (1 : ℝ))
        have : f ∈ (sf.topologicalClosure : Set C(AddCircle (1 : ℝ), ℂ)) := hcl ▸ Submodule.mem_top
        rwa [Submodule.topologicalClosure_coe] at this
      obtain ⟨p, hps, hfp⟩ := Metric.mem_closure_iff.mp hfd ε hε
      let ind : S3 → ℂ := fun σ => if σ = σ₀ then 1 else 0
      let Gp : C(CG, ℂ) :=
        ⟨fun g => p (Multiplicative.toAdd g.1) * ind g.2,
          (p.continuous.comp continuous_fst).mul (cont_snd_S3 ind)⟩
      have hGp_mem : ContinuousMap.toLp 2 muG ℂ Gp ∈ S := by
        have hδ : ind ∈ Submodule.span ℂ (Set.range phiS3) := by rw [phiS3_span_top]; trivial
        let mkP (k : ℤ) (h : S3 → ℂ) : C(CG, ℂ) :=
          ⟨fun g => fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) * h g.2,
            ((fourier (T := (1 : ℝ)) k).continuous.comp continuous_fst).mul (cont_snd_S3 h)⟩
        have hfour : ∀ k : ℤ, ContinuousMap.toLp 2 muG ℂ (mkP k ind) ∈ S := fun k =>
          Submodule.span_induction
            (p := fun h _ => ContinuousMap.toLp 2 muG ℂ (mkP k h) ∈ S)
            (fun _ hr => by obtain ⟨r, rfl⟩ := hr; exact Submodule.subset_span ⟨(k, r), rfl⟩)
            (by rw [show mkP k 0 = 0 by ext g; simp [mkP], map_zero]; exact S.zero_mem)
            (fun h₁ h₂ _ _ ih₁ ih₂ => by
              rw [show mkP k (h₁ + h₂) = mkP k h₁ + mkP k h₂ by ext g; simp [mkP, mul_add], map_add]
              exact S.add_mem ih₁ ih₂)
            (fun c h _ ih => by
              rw [show mkP k (c • h) = c • mkP k h by ext g; simp [mkP, mul_left_comm], map_smul]
              exact S.smul_mem c ih)
            hδ
        let mkQ (q : C(AddCircle (1 : ℝ), ℂ)) : C(CG, ℂ) :=
          ⟨fun g => q (Multiplicative.toAdd g.1) * ind g.2,
            (q.continuous.comp continuous_fst).mul (cont_snd_S3 ind)⟩
        exact Submodule.span_induction
          (p := fun q _ => ContinuousMap.toLp 2 muG ℂ (mkQ q) ∈ S)
          (fun _ hk => by obtain ⟨k, rfl⟩ := hk; exact hfour k)
          (by rw [show mkQ 0 = 0 by ext g; simp [mkQ], map_zero]; exact S.zero_mem)
          (fun q₁ q₂ _ _ ih₁ ih₂ => by
            have hs : mkQ (q₁ + q₂) = mkQ q₁ + mkQ q₂ := by
              ext g; exact add_mul _ _ _
            rw [hs, map_add]; exact S.add_mem ih₁ ih₂)
          (fun c q _ ih => by
            have hs : mkQ (c • q) = c • mkQ q := by
              ext g; exact mul_assoc _ _ _
            rw [hs, map_smul]; exact S.smul_mem c ih)
          hps
      refine ⟨ContinuousMap.toLp 2 muG ℂ Gp, hGp_mem, ?_⟩
      rw [dist_eq_norm, ← map_sub]
      have hsup : ‖Gf - Gp‖ ≤ ‖f - p‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun g => by
          change ‖f (Multiplicative.toAdd g.1) * (if g.2 = σ₀ then 1 else 0) -
            p (Multiplicative.toAdd g.1) * (if g.2 = σ₀ then 1 else 0)‖ ≤ ‖f - p‖
          by_cases hs : g.2 = σ₀
          · simp only [hs, ↓reduceIte, mul_one]
            exact ContinuousMap.norm_coe_le_norm (f - p) (Multiplicative.toAdd g.1)
          · simp only [hs, ↓reduceIte, mul_zero, sub_self, norm_zero, norm_nonneg]
      have hlp_le : ‖ContinuousMap.toLp 2 muG ℂ (Gf - Gp)‖ ≤ ‖Gf - Gp‖ := by
        have hcoe : (ContinuousMap.toLp 2 muG ℂ (Gf - Gp) : CG → ℂ) =ᵐ[muG] (Gf - Gp) :=
          (Gf - Gp).coeFn_toLp muG
        have hae : ∀ᵐ x ∂muG, ‖(ContinuousMap.toLp 2 muG ℂ (Gf - Gp) : CG → ℂ) x‖ ≤ ‖Gf - Gp‖ := by
          filter_upwards [hcoe] with x hx
          rw [hx]; exact ContinuousMap.norm_coe_le_norm (Gf - Gp) x
        have hb := Lp.norm_le_of_ae_bound (norm_nonneg (Gf - Gp)) hae
        have hmu1 : (measureUnivNNReal muG : ℝ) = 1 := by
          simp [measureUnivNNReal, measure_univ]
        simpa [hmu1] using hb
      rw [dist_eq_norm] at hfp
      exact lt_of_le_of_lt (hlp_le.trans hsup) hfp
    have hF_eq : F = ∑ σ₀ : S3, (⟨fun g : CG =>
        F (g.1, σ₀) * if g.2 = σ₀ then 1 else 0,
        (F.continuous.comp (continuous_fst.prodMk continuous_const)).mul
          (cont_snd_S3 fun σ => if σ = σ₀ then (1 : ℂ) else 0)⟩ : C(CG, ℂ)) := by
      ext ⟨t, σ⟩; simp [ContinuousMap.coe_sum]
    rw [hF_eq, map_sum, ← Submodule.topologicalClosure_coe]
    refine Submodule.sum_mem S.topologicalClosure fun σ₀ _ => ?_
    change ContinuousMap.toLp 2 muG ℂ _ ∈ (S.topologicalClosure : Set (Lp ℂ 2 muG))
    rw [Submodule.topologicalClosure_coe]
    exact hslice ⟨fun θ => F (Multiplicative.ofAdd θ, σ₀),
      F.continuous.comp (continuous_id.prodMk continuous_const)⟩ σ₀
  have : SecondCountableTopology T1 :=
    inferInstanceAs (SecondCountableTopology (AddCircle (1 : ℝ)))
  have : TopologicalSpace.PseudoMetrizableSpace T1 :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (AddCircle (1 : ℝ)))
  have hd : DenseRange (ContinuousMap.toLp 2 muG ℂ : C(CG, ℂ) → Lp ℂ 2 muG) :=
    ContinuousMap.toLp_denseRange ℂ muG ℂ (ENNReal.ofNat_ne_top (n := 2))
  intro x
  have hx : x ∈ closure (Set.range (ContinuousMap.toLp 2 muG ℂ : C(CG, ℂ) → Lp ℂ 2 muG)) := hd x
  have hsub : Set.range (ContinuousMap.toLp 2 muG ℂ : C(CG, ℂ) → Lp ℂ 2 muG) ⊆
      closure (S : Set (Lp ℂ 2 muG)) := by
    rintro _ ⟨F, rfl⟩; exact hcont_mem F
  simpa only [closure_closure] using closure_mono hsub hx

private noncomputable def ePair (p : ℤ × Fin 6) : Lp ℂ 2 muG :=
  ((scaleS3 p.2 : ℝ) : ℂ) • ContinuousMap.toLp 2 muG ℂ (chiPair p)

private lemma ePair_orthonormal : Orthonormal ℂ ePair := by
  rw [orthonormal_iff_ite]; intro p q
  simp only [ePair, inner_smul_left, inner_smul_right, Complex.conj_ofReal, chiPair_inner]
  by_cases hpq : p = q
  · subst hpq
    have hne : ((scaleS3 p.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scaleS3_pos p.2).ne'
    simp only [↓reduceIte, Complex.ofReal_inv, Complex.ofReal_pow]
    field_simp [hne]
  · simp [hpq]

private noncomputable def basisG : HilbertBasis (ℤ × Fin 6) ℂ (Lp ℂ 2 muG) :=
  HilbertBasis.mk ePair_orthonormal (by
    have hsp : Submodule.span ℂ (Set.range ePair) =
        Submodule.span ℂ (Set.range fun p => ContinuousMap.toLp 2 muG ℂ (chiPair p)) := by
      apply le_antisymm
      · exact Submodule.span_le.mpr fun _ ⟨p, hp⟩ =>
          hp ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
      · refine Submodule.span_le.mpr fun _ h => ?_
        obtain ⟨p, rfl⟩ := h
        have hne : ((scaleS3 p.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scaleS3_pos p.2).ne'
        have heq : ContinuousMap.toLp 2 muG ℂ (chiPair p) = ((scaleS3 p.2 : ℝ) : ℂ)⁻¹ • ePair p := by
          rw [ePair, smul_smul, inv_mul_cancel₀ hne, one_smul]
        change ContinuousMap.toLp 2 muG ℂ (chiPair p) ∈ _
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    rw [hsp]; intro x _
    change x ∈ ((Submodule.span ℂ
      (Set.range fun p => ContinuousMap.toLp 2 muG ℂ (chiPair p))).topologicalClosure :
        Set (Lp ℂ 2 muG))
    rw [Submodule.topologicalClosure_coe]; exact chiPair_dense x)

private lemma basisG_apply (p : ℤ × Fin 6) : basisG p = ePair p := by simp [basisG]

/-- Explicit bijection `ℕ ≃ ℤ × Fin 6` indexing the Peter-Weyl basis `{χₙ : n ∈ ℕ}`. -/
private def natEquivInt : ℕ ≃ ℤ where
  toFun n := if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)
  invFun k := if 0 ≤ k then 2 * k.natAbs else 2 * (k.natAbs - 1) + 1
  left_inv n := by
    by_cases h : n % 2 = 0
    · simp only [if_pos h]
      have hnn : (0 : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
      simp only [if_pos hnn, Int.natAbs_natCast]; omega
    · simp only [if_neg h]
      have hlt : ¬ (0 : ℤ) ≤ -((n / 2 + 1 : ℕ) : ℤ) := by omega
      have habs : (-((n / 2 + 1 : ℕ) : ℤ)).natAbs = n / 2 + 1 := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
      simp only [if_neg hlt, habs]; omega
  right_inv k := by
    by_cases h : 0 ≤ k
    · have hm : (2 * k.natAbs) % 2 = 0 := by omega
      have hd : (2 * k.natAbs) / 2 = k.natAbs := by omega
      simp only [if_pos h, if_pos hm, hd]; omega
    · have hm : ¬ (2 * (k.natAbs - 1) + 1) % 2 = 0 := by omega
      have hd : (2 * (k.natAbs - 1) + 1) / 2 = k.natAbs - 1 := by omega
      simp only [if_neg h, if_neg hm, hd]; omega

private def natEquivPair : ℕ ≃ ℤ × Fin 6 where
  toFun n := (natEquivInt (n / 6), ⟨n % 6, Nat.mod_lt n (by norm_num)⟩)
  invFun p := 6 * natEquivInt.symm p.1 + p.2.1
  left_inv n := by simp only [Equiv.symm_apply_apply]; omega
  right_inv := fun ⟨k, r⟩ => by
    have hr := r.2
    have hd : (6 * natEquivInt.symm k + r.1) / 6 = natEquivInt.symm k := by omega
    have hm : (6 * natEquivInt.symm k + r.1) % 6 = r.1 := by omega
    ext <;> simp [hd, hm]

private noncomputable def chiG (n : ℕ) : C(CG, ℂ) := chiPair (natEquivPair n)

private lemma fourier_mul_add (k : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier (T := (1 : ℝ)) k (x + y) =
      fourier (T := (1 : ℝ)) k x * fourier (T := (1 : ℝ)) k y := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma fourier_add_idx (k m : ℤ) (x : AddCircle (1 : ℝ)) :
    fourier (T := (1 : ℝ)) (k + m) x =
      fourier (T := (1 : ℝ)) k x * fourier (T := (1 : ℝ)) m x := by
  rw [fourier_apply, fourier_apply, fourier_apply, add_smul, AddCircle.toCircle_add, Circle.coe_mul]

private lemma fourier_zero_val (k : ℤ) : fourier (T := (1 : ℝ)) k 0 = 1 := by
  simp [fourier_apply]

private lemma fourier_conj_mul (k : ℤ) (x : AddCircle (1 : ℝ)) :
    conj (fourier (T := (1 : ℝ)) k x) * fourier (T := (1 : ℝ)) k x = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, fourier_apply, Circle.norm_coe,
    one_pow, Complex.ofReal_one]

private lemma fourier_conj (k : ℤ) (x : AddCircle (1 : ℝ)) :
    conj (fourier (T := (1 : ℝ)) k x) = fourier (T := (1 : ℝ)) (-k) x := by
  have h1 := fourier_conj_mul k x
  have h2 : fourier (T := (1 : ℝ)) (-k) x * fourier (T := (1 : ℝ)) k x = 1 := by
    rw [fourier_apply, fourier_apply, ← Circle.coe_mul, ← AddCircle.toCircle_add, neg_smul,
      neg_add_cancel, AddCircle.toCircle_zero, Circle.coe_one]
  have hne : fourier (T := (1 : ℝ)) k x ≠ 0 := right_ne_zero_of_mul_eq_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma chiPair_isIrredCoeff (p : ℤ × Fin 6) :
    ∃ (d : ℕ) (ρ : CG →* Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d),
      Continuous ρ ∧ IsIrreducibleUnitaryRep ρ ∧ ∀ g : CG, chiPair p g = (ρ g).1 i j := by
  rcases p with ⟨k, r⟩
  have hirr1 : ∀ (ρ : CG →* Matrix.unitaryGroup (Fin 1) ℂ), IsIrreducibleUnitaryRep ρ :=
    fun ρ => ⟨by norm_num, fun W _ => by
      by_cases hW : W = ⊥
      · exact Or.inl hW
      · refine Or.inr (eq_top_iff.mpr fun u _ => ?_)
        obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
        have hv : v 0 ≠ 0 := fun h => hv0 (by ext i; fin_cases i; exact h)
        have : u = (u 0 * (v 0)⁻¹) • v := by
          ext i; fin_cases i; simp [mul_assoc, inv_mul_cancel₀ hv]
        rw [this]; exact W.smul_mem _ hvW⟩
  have h1d : ∀ (ψ : S3 →* ℂ) (hψu : ∀ σ, conj (ψ σ) * ψ σ = 1),
      ∃ ρ : CG →* Matrix.unitaryGroup (Fin 1) ℂ, Continuous ρ ∧ IsIrreducibleUnitaryRep ρ ∧
        ∀ g : CG, (ρ g).1 0 0 = fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) * ψ g.2 := by
    intro ψ hψu
    let ρ : CG →* Matrix.unitaryGroup (Fin 1) ℂ :=
      { toFun := fun g => ⟨(fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) * ψ g.2) • 1, by
          rw [Matrix.mem_unitaryGroup_iff]
          let z : ℂ := fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) * ψ g.2
          change (z • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * (z • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ = 1
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def,
            Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]
          have hz : z * conj z = 1 := by
            simp only [z, map_mul]
            calc (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) * ψ g.2) *
                  (conj (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1)) * conj (ψ g.2))
                = (conj (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1)) *
                    fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1)) *
                  (conj (ψ g.2) * ψ g.2) := by ring
              _ = 1 := by rw [fourier_conj_mul, hψu, mul_one]
          rw [hz, one_smul]⟩
        map_one' := Subtype.ext (by
          change (fourier (T := (1 : ℝ)) k 0 * ψ 1) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
          rw [fourier_zero_val, ψ.map_one, mul_one, one_smul])
        map_mul' := fun g h => Subtype.ext (by
          change (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1 + Multiplicative.toAdd h.1) *
              ψ (g.2 * h.2)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
            ((fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) * ψ g.2) • 1) *
              ((fourier (T := (1 : ℝ)) k (Multiplicative.toAdd h.1) * ψ h.2) • 1)
          rw [fourier_mul_add, ψ.map_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]
          congr 1; ring) }
    have hcont : Continuous ρ := Continuous.subtype_mk
      ((((fourier (T := (1 : ℝ)) k).continuous.comp continuous_fst).mul
        (cont_snd_S3 ψ)).smul continuous_const) _
    exact ⟨ρ, hcont, hirr1 ρ, fun g => by simp [ρ]⟩
  let ρ2 : CG →* Matrix.unitaryGroup (Fin 2) ℂ :=
    { toFun := fun g =>
        ⟨fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) • stdMat g.2, by
          rw [Matrix.mem_unitaryGroup_iff]
          change (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) • stdMat g.2) *
            (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) • stdMat g.2)ᴴ = 1
          rw [Matrix.conjTranspose_smul, RCLike.star_def,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            mul_comm (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1)),
            fourier_conj_mul, one_smul]
          exact Matrix.mem_unitaryGroup_iff.mp (stdMat_unitary g.2)⟩
      map_one' := Subtype.ext (by
        change fourier (T := (1 : ℝ)) k 0 • stdMat (s3Elems 0) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
        rw [fourier_zero_val, one_smul, stdMat_s3Elems]
        ext i j; rw [Matrix.one_apply]; fin_cases i <;> fin_cases j <;> simp)
      map_mul' := fun g h => Subtype.ext (by
        change fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1 + Multiplicative.toAdd h.1) •
            stdMat (g.2 * h.2) =
          (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) • stdMat g.2) *
            (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd h.1) • stdMat h.2)
        rw [fourier_mul_add, stdMat_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]) }
  have hρ2_cont : Continuous ρ2 := Continuous.subtype_mk
    (((fourier (T := (1 : ℝ)) k).continuous.comp continuous_fst).smul (cont_snd_S3 stdMat)) _
  have hρ2_irr : IsIrreducibleUnitaryRep ρ2 :=
    ⟨by norm_num, fun W hinv => stdRep_irred.2 W fun σ v hv => by
      have h1 := hinv (1, σ) v hv
      have heq : (ρ2 (1, σ)).1 = (stdRep σ).1 := by
        change fourier (T := (1 : ℝ)) k 0 • stdMat σ = stdMat σ
        rw [fourier_zero_val, one_smul]
      rwa [heq] at h1⟩
  fin_cases r
  · let trivHom : S3 →* ℂ :=
      { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (mul_one 1).symm }
    obtain ⟨ρ, hc, hi, hf⟩ := h1d trivHom (fun _ => by simp [trivHom])
    exact ⟨1, ρ, 0, 0, hc, hi, fun g => by rw [hf]; rfl⟩
  · let sgnHom : S3 →* ℂ :=
      { toFun := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ)
        map_one' := by simp
        map_mul' := fun a b => by simp [map_mul] }
    obtain ⟨ρ, hc, hi, hf⟩ := h1d sgnHom (fun σ => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [sgnHom, h])
    exact ⟨1, ρ, 0, 0, hc, hi, fun g => by rw [hf]; rfl⟩
  · exact ⟨2, ρ2, 0, 0, hρ2_cont, hρ2_irr, fun _ => rfl⟩
  · exact ⟨2, ρ2, 0, 1, hρ2_cont, hρ2_irr, fun _ => rfl⟩
  · exact ⟨2, ρ2, 1, 0, hρ2_cont, hρ2_irr, fun _ => rfl⟩
  · exact ⟨2, ρ2, 1, 1, hρ2_cont, hρ2_irr, fun _ => rfl⟩

private lemma matrix_entry_cont {X : Type*} [TopologicalSpace X] {d : ℕ}
    {β : X → Matrix (Fin d) (Fin d) ℂ} (hβ : Continuous β) (a b : Fin d) :
    Continuous (fun x => β x a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp hβ)

/-- Every matrix entry of a continuous unitary representation of `AddCircle 1` is a finite `ℂ`-linear
combination of Fourier characters `fourier k` (`k ∈ ℤ`), proved via Fourier projection idempotents
`P_m * P_k = δ_{m,k} P_k`. -/
private lemma circle_unitaryRep_mem_span_fourier {d : ℕ}
    (α : AddCircle (1 : ℝ) → Matrix.unitaryGroup (Fin d) ℂ)
    (hα_add : ∀ x y, α (x + y) = α x * α y) (hα : Continuous α)
    (i l : Fin d) :
    ContinuousMap.mk (fun θ => (α θ).1 i l)
        (matrix_entry_cont (continuous_subtype_val.comp hα) i l) ∈
      Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) := by
  let ν : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle (T := (1 : ℝ))
  have : ν.IsAddHaarMeasure :=
    inferInstanceAs (AddCircle.haarAddCircle (T := (1 : ℝ))).IsAddHaarMeasure
  have hcont_entry : ∀ a b : Fin d, Continuous (fun θ => (α θ).1 a b) :=
    matrix_entry_cont (continuous_subtype_val.comp hα)
  let P (k : ℤ) : Matrix (Fin d) (Fin d) ℂ := fun a b =>
    ∫ θ, conj (fourier (T := (1 : ℝ)) k θ) * (α θ).1 a b ∂ν
  have hαP : ∀ (k : ℤ) (φ : AddCircle (1 : ℝ)),
      (α φ).1 * P k = fourier (T := (1 : ℝ)) k φ • P k := by
    intro k φ; ext a b
    change ∑ r : Fin d, (α φ).1 a r * P k r b = fourier (T := (1 : ℝ)) k φ * P k a b
    dsimp only [P]
    have hsum : ∑ r : Fin d, (α φ).1 a r * ∫ θ, conj (fourier (T := (1 : ℝ)) k θ) * (α θ).1 r b ∂ν =
        ∫ θ, conj (fourier (T := (1 : ℝ)) k θ) * (α (φ + θ)).1 a b ∂ν := by
      have hint_r : ∀ r : Fin d,
          Integrable (fun θ => (α φ).1 a r * (conj (fourier (T := (1 : ℝ)) k θ) * (α θ).1 r b)) ν :=
        fun r => (((Complex.conjCLE.continuous.comp (fourier k).continuous).mul
          (hcont_entry r b)).const_mul _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      trans ∑ r : Fin d, ∫ θ, (α φ).1 a r * (conj (fourier (T := (1 : ℝ)) k θ) * (α θ).1 r b) ∂ν
      · exact Finset.sum_congr rfl fun r _ => (integral_const_mul _ _).symm
      · rw [← integral_finsetSum Finset.univ fun r _ => hint_r r]
        refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
        dsimp only
        have hm : (α (φ + θ)).1 a b = ∑ r : Fin d, (α φ).1 a r * (α θ).1 r b := by
          rw [hα_add]; exact Matrix.mul_apply
        rw [hm, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]
    have htr : (∫ θ, conj (fourier (T := (1 : ℝ)) k (φ + θ - φ)) * (α (φ + θ)).1 a b ∂ν) =
        ∫ θ, conj (fourier (T := (1 : ℝ)) k (θ - φ)) * (α θ).1 a b ∂ν :=
      integral_add_left_eq_self (μ := ν)
        (fun θ => conj (fourier (T := (1 : ℝ)) k (θ - φ)) * (α θ).1 a b) φ
    simp only [add_sub_cancel_left] at htr
    rw [htr, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    have hsub : conj (fourier (T := (1 : ℝ)) k (θ - φ)) =
        fourier (T := (1 : ℝ)) k φ * conj (fourier (T := (1 : ℝ)) k θ) := by
      have : fourier (T := (1 : ℝ)) k θ =
          fourier (T := (1 : ℝ)) k (θ - φ) * fourier (T := (1 : ℝ)) k φ := by
        rw [← fourier_mul_add, sub_add_cancel]
      calc conj (fourier (T := (1 : ℝ)) k (θ - φ))
          = conj (fourier (T := (1 : ℝ)) k (θ - φ)) *
              (conj (fourier (T := (1 : ℝ)) k φ) * fourier (T := (1 : ℝ)) k φ) := by
            rw [fourier_conj_mul, mul_one]
        _ = fourier (T := (1 : ℝ)) k φ * conj (fourier (T := (1 : ℝ)) k θ) := by
            rw [this, map_mul]; ring
    dsimp only; rw [hsub, mul_assoc]
  have hPP : ∀ m k : ℤ, P m * P k = if m = k then P k else 0 := by
    intro m k; ext a b
    have hint : ∀ r, Integrable (fun φ =>
        conj (fourier (T := (1 : ℝ)) m φ) * (α φ).1 a r * P k r b) ν := fun r =>
      (((Complex.conjCLE.continuous.comp (fourier m).continuous).mul
        (hcont_entry a r)).mul_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc (P m * P k) a b
        = ∑ r : Fin d, (∫ φ, conj (fourier (T := (1 : ℝ)) m φ) * (α φ).1 a r ∂ν) * P k r b := rfl
      _ = ∫ φ, conj (fourier (T := (1 : ℝ)) m φ) * ((α φ).1 * P k) a b ∂ν := by
          simp_rw [← integral_mul_const]
          rw [← integral_finsetSum _ fun r _ => hint r]
          refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
          simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      _ = (∫ φ, conj (fourier (T := (1 : ℝ)) m φ) * fourier (T := (1 : ℝ)) k φ ∂ν) * P k a b := by
          simp_rw [hαP k, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, integral_mul_const]
      _ = (if m = k then P k else 0) a b := by
          rw [fourier_orth]; by_cases h : m = k <;> simp [h]
  have hfin : {k : ℤ | P k ≠ 0}.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (d + 1)
    have hcol : ∀ k : F, ∃ b : Fin d, (fun a => P k.1 a b) ≠ 0 := by
      rintro ⟨k, hk⟩
      have hne : P k ≠ 0 := hFsub hk
      by_contra hall; push Not at hall
      exact hne (by ext a b; exact congrFun (hall b) a)
    choose bcol hb_ne using hcol
    let v : F → Fin d → ℂ := fun k a => P k.1 a (bcol k)
    have hPv : ∀ m k : F, (P m.1).mulVec (v k) = if m = k then v k else 0 := by
      intro m k; ext a
      change (P m.1 * P k.1) a (bcol k) = _; rw [hPP]
      by_cases hmk : m = k
      · subst hmk; simp [v]
      · have hne : m.1 ≠ k.1 := fun h => hmk (Subtype.ext h)
        simp [hmk, hne]
    have hli : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc m
      have h0 := congrArg (P m.1).mulVec hc
      rw [Matrix.mulVec_zero] at h0
      have hsum_mv : (P m.1).mulVec (∑ k : F, c k • v k) = c m • v m := by
        trans ∑ k : F, c k • (P m.1).mulVec (v k)
        · ext a
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
        · simp only [hPv, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hsum_mv] at h0
      exact (smul_eq_zero.mp h0).resolve_right (hb_ne m)
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hFcard, Module.finrank_pi, Fintype.card_fin] at hcard
    omega
  let F := hfin.toFinset
  let f : C(AddCircle (1 : ℝ), ℂ) := ⟨fun θ => (α θ).1 i l, hcont_entry i l⟩
  let g : C(AddCircle (1 : ℝ), ℂ) := ∑ k ∈ F, P k i l • fourier (T := (1 : ℝ)) k
  have hlp_eq : ContinuousMap.toLp 2 ν ℂ f = ContinuousMap.toLp 2 ν ℂ g := by
    refine (fourierBasis (T := (1 : ℝ))).repr.injective (by
      ext k; simp only [HilbertBasis.repr_apply_apply]
      have hfk : inner ℂ (fourierBasis (T := (1 : ℝ)) k) (ContinuousMap.toLp 2 ν ℂ f) =
          P k i l := by
        rw [coe_fourierBasis, ContinuousMap.inner_toLp]
        exact integral_congr_ae (Filter.Eventually.of_forall fun θ => mul_comm _ _)
      have hgk : inner ℂ (fourierBasis (T := (1 : ℝ)) k) (ContinuousMap.toLp 2 ν ℂ g) =
          if k ∈ F then P k i l else 0 := by
        have hg_lp : ContinuousMap.toLp 2 ν ℂ g =
            ∑ m ∈ F, P m i l • fourierBasis (T := (1 : ℝ)) m := by
          simp only [g, map_sum, map_smul]
          exact Finset.sum_congr rfl fun m _ => by rw [coe_fourierBasis]
        rw [hg_lp, inner_sum]
        have hon := orthonormal_iff_ite.mp (fourierBasis (T := (1 : ℝ))).orthonormal
        simp only [inner_smul_right, hon, mul_ite, mul_one, mul_zero]
        by_cases hk : k ∈ F
        · rw [Finset.sum_eq_single k (fun m _ hm => if_neg (Ne.symm hm)) (fun h => absurd hk h),
            if_pos rfl, if_pos hk]
        · rw [if_neg hk, Finset.sum_eq_zero fun m hm =>
            if_neg (fun (he : k = m) => hk (by subst he; exact hm))]
      rw [hfk, hgk]
      by_cases hk : k ∈ F
      · rw [if_pos hk]
      · rw [if_neg hk]
        have hnot : P k = 0 := by
          by_contra hne; exact hk (hfin.mem_toFinset.mpr hne)
        rw [hnot]; rfl)
  have hfg : f = g := by
    have hcoe : (ContinuousMap.toLp 2 ν ℂ f : AddCircle (1 : ℝ) → ℂ) =ᵐ[ν]
        (ContinuousMap.toLp 2 ν ℂ g : AddCircle (1 : ℝ) → ℂ) := by rw [hlp_eq]
    have : IsFiniteMeasure ν :=
      inferInstanceAs (IsFiniteMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))
    have hae : (f : AddCircle (1 : ℝ) → ℂ) =ᵐ[ν] (g : AddCircle (1 : ℝ) → ℂ) :=
      (f.coeFn_toLp ν).symm.trans (hcoe.trans (g.coeFn_toLp ν))
    have : ν.IsOpenPosMeasure :=
      inferInstanceAs (AddCircle.haarAddCircle (T := (1 : ℝ))).IsOpenPosMeasure
    have heq : (f : AddCircle (1 : ℝ) → ℂ) = (g : AddCircle (1 : ℝ) → ℂ) :=
      MeasureTheory.Measure.eq_of_ae_eq hae f.continuous g.continuous
    ext θ; exact congr_fun heq θ
  rw [show (⟨fun θ => (α θ).1 i l, _⟩ : C(AddCircle (1 : ℝ), ℂ)) = f from rfl, hfg]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private lemma chiG_span_eq :
    Submodule.span ℂ (Set.range chiG) =
      Subalgebra.toSubmodule (matrixCoeffStarAlg CG).toSubalgebra := by
  have hrange : Set.range chiG = Set.range chiPair := by
    ext f; simp only [Set.mem_range, chiG]
    exact ⟨fun ⟨n, hn⟩ => ⟨natEquivPair n, hn⟩,
      fun ⟨p, hp⟩ => ⟨natEquivPair.symm p, by simpa using hp⟩⟩
  rw [hrange]
  let W : Submodule ℂ C(CG, ℂ) := Submodule.span ℂ (Set.range chiPair)
  apply le_antisymm
  · refine Submodule.span_le.mpr fun _ ⟨p, hp⟩ => hp ▸ ?_
    obtain ⟨d, ρ, i, j, hcont, _, hf⟩ := chiPair_isIrredCoeff p
    exact StarAlgebra.subset_adjoin ℂ _ ⟨d, ρ, i, j, hcont, hf⟩
  · let mkProd (k : ℤ) (u : S3 → ℂ) : C(CG, ℂ) :=
      ⟨fun g => fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) * u g.2,
        ((fourier (T := (1 : ℝ)) k).continuous.comp continuous_fst).mul (cont_snd_S3 u)⟩
    have hprod_mem : ∀ (k : ℤ) (h : S3 → ℂ), mkProd k h ∈ W := fun k h => by
      have hh : h ∈ Submodule.span ℂ (Set.range phiS3) := by rw [phiS3_span_top]; trivial
      exact Submodule.span_induction
        (p := fun u _ => mkProd k u ∈ W)
        (fun _ hr => by obtain ⟨r, rfl⟩ := hr; exact Submodule.subset_span ⟨(k, r), rfl⟩)
        (by rw [show mkProd k 0 = 0 by ext g; simp [mkProd]]; exact W.zero_mem)
        (fun u₁ u₂ _ _ ih₁ ih₂ => by
          rw [show mkProd k (u₁ + u₂) = mkProd k u₁ + mkProd k u₂ by ext g; simp [mkProd, mul_add]]
          exact W.add_mem ih₁ ih₂)
        (fun c u _ ih => by
          rw [show mkProd k (c • u) = c • mkProd k u by ext g; simp [mkProd, mul_left_comm]]
          exact W.smul_mem c ih)
        hh
    have hone : (1 : C(CG, ℂ)) ∈ W := by
      have h1 : (1 : C(CG, ℂ)) = chiPair (0, 0) := by
        ext g; change (1 : ℂ) = fourier (T := (1 : ℝ)) 0 (Multiplicative.toAdd g.1) * 1
        simp [fourier_apply]
      rw [h1]; exact Submodule.subset_span ⟨(0, 0), rfl⟩
    have hmul : ∀ {a b : C(CG, ℂ)}, a ∈ W → b ∈ W → a * b ∈ W := fun {a b} ha hb =>
      Submodule.span_induction
        (p := fun a _ => a * b ∈ W)
        (fun _ hp => by
          obtain ⟨⟨k, r⟩, rfl⟩ := hp
          exact Submodule.span_induction
            (p := fun b _ => chiPair (k, r) * b ∈ W)
            (fun _ hq => by
              obtain ⟨⟨m, s⟩, rfl⟩ := hq
              have heq : chiPair (k, r) * chiPair (m, s) =
                  mkProd (k + m) (fun σ => phiS3 r σ * phiS3 s σ) := by
                ext g
                change (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) * phiS3 r g.2) *
                    (fourier (T := (1 : ℝ)) m (Multiplicative.toAdd g.1) * phiS3 s g.2) =
                  fourier (T := (1 : ℝ)) (k + m) (Multiplicative.toAdd g.1) *
                    (phiS3 r g.2 * phiS3 s g.2)
                rw [fourier_add_idx]; ring
              rw [heq]; exact hprod_mem (k + m) fun σ => phiS3 r σ * phiS3 s σ)
            (by simp [W.zero_mem])
            (fun b₁ b₂ _ _ ih₁ ih₂ => by rw [mul_add]; exact W.add_mem ih₁ ih₂)
            (fun c b₁ _ ih => by rw [mul_smul_comm]; exact W.smul_mem c ih)
            hb)
        (by simp [W.zero_mem])
        (fun a₁ a₂ _ _ ih₁ ih₂ => by rw [add_mul]; exact W.add_mem ih₁ ih₂)
        (fun c a₁ _ ih => by rw [smul_mul_assoc]; exact W.smul_mem c ih)
        ha
    have hstar : ∀ {a : C(CG, ℂ)}, a ∈ W → star a ∈ W := fun {a} ha =>
      Submodule.span_induction
        (p := fun a _ => star a ∈ W)
        (fun _ hp => by
          obtain ⟨⟨k, r⟩, rfl⟩ := hp
          have heq : star (chiPair (k, r)) = mkProd (-k) (fun σ => conj (phiS3 r σ)) := by
            ext g
            change conj (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1) * phiS3 r g.2) =
              fourier (T := (1 : ℝ)) (-k) (Multiplicative.toAdd g.1) * conj (phiS3 r g.2)
            rw [map_mul, fourier_conj]
          rw [heq]; exact hprod_mem (-k) fun σ => conj (phiS3 r σ))
        (by simp [W.zero_mem])
        (fun a₁ a₂ _ _ ih₁ ih₂ => by rw [star_add]; exact W.add_mem ih₁ ih₂)
        (fun c a₁ _ ih => by rw [star_smul]; exact W.smul_mem (star c) ih)
        ha
    let S : StarSubalgebra ℂ C(CG, ℂ) :=
      { carrier := (W : Set C(CG, ℂ))
        mul_mem' := hmul
        one_mem' := hone
        add_mem' := W.add_mem
        zero_mem' := W.zero_mem
        algebraMap_mem' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one]; exact W.smul_mem c hone
        star_mem' := hstar }
    have hadj : matrixCoeffStarAlg CG ≤ S := StarAlgebra.adjoin_le fun f hf => by
      obtain ⟨d, ρ, i, j, hcont, hfg⟩ := hf
      let α : AddCircle (1 : ℝ) → Matrix.unitaryGroup (Fin d) ℂ :=
        fun θ => ρ (Multiplicative.ofAdd θ, 1)
      have hα_add : ∀ x y, α (x + y) = α x * α y := fun x y => by
        change ρ ((Multiplicative.ofAdd x, 1) * (Multiplicative.ofAdd y, 1)) = _
        exact ρ.map_mul _ _
      have hαc : Continuous α := hcont.comp (continuous_id.prodMk continuous_const)
      let mkSlice (l : Fin d) (q : C(AddCircle (1 : ℝ), ℂ)) : C(CG, ℂ) :=
        ⟨fun g => q (Multiplicative.toAdd g.1) * (ρ (1, g.2)).1 l j,
          (q.continuous.comp continuous_fst).mul (cont_snd_S3 fun σ => (ρ (1, σ)).1 l j)⟩
      have hf_sum : f = ∑ l : Fin d, mkSlice l
          (ContinuousMap.mk (fun θ => (α θ).1 i l)
            (matrix_entry_cont (continuous_subtype_val.comp hαc) i l)) := by
        ext ⟨t, σ⟩
        have hdecomp : (t, σ) = ((t, (1 : S3)) * ((1 : T1), σ) : CG) := by simp
        have hm : (ρ (t, σ)).1 = (ρ (t, (1 : S3))).1 * (ρ ((1 : T1), σ)).1 := by
          rw [hdecomp, ρ.map_mul]; rfl
        rw [hfg, hm, Matrix.mul_apply]; simp [ContinuousMap.coe_sum, mkSlice, α]
      change f ∈ W; rw [hf_sum]
      refine Submodule.sum_mem W fun l _ => ?_
      have hsp := circle_unitaryRep_mem_span_fourier α hα_add hαc i l
      exact Submodule.span_induction
        (p := fun q _ => mkSlice l q ∈ W)
        (fun _ hk => by obtain ⟨k, rfl⟩ := hk; exact hprod_mem k (fun σ => (ρ (1, σ)).1 l j))
        (by rw [show mkSlice l 0 = 0 by ext g; simp [mkSlice]]; exact W.zero_mem)
        (fun q₁ q₂ _ _ ih₁ ih₂ => by
          have hs : mkSlice l (q₁ + q₂) = mkSlice l q₁ + mkSlice l q₂ := by
            ext g; exact add_mul _ _ _
          rw [hs]; exact W.add_mem ih₁ ih₂)
        (fun c q _ ih => by
          have hs : mkSlice l (c • q) = c • mkSlice l q := by
            ext g; exact mul_assoc _ _ _
          rw [hs]; exact W.smul_mem c ih)
        hsp
    intro a ha; exact hadj ha

private lemma chiG_isPeterWeyl : IsPeterWeylBasis CG muG chiG := by
  refine ⟨fun n => chiPair_isIrredCoeff (natEquivPair n),
    fun n => chiPair_toLp_ne_zero (natEquivPair n),
    fun m n hmn => by
      simp only [chiG, chiPair_inner, if_neg (natEquivPair.injective.ne hmn)],
    ?_, chiG_span_eq⟩
  have hrng : (Set.range fun n : ℕ => ContinuousMap.toLp 2 muG ℂ (chiG n)) =
      Set.range fun p : ℤ × Fin 6 => ContinuousMap.toLp 2 muG ℂ (chiPair p) := by
    ext x; simp only [Set.mem_range, chiG]
    exact ⟨fun ⟨n, hn⟩ => ⟨natEquivPair n, hn⟩,
      fun ⟨p, hp⟩ => ⟨natEquivPair.symm p, by simpa using hp⟩⟩
  rw [hrng]; exact chiPair_dense

/-- Left regular unitary action `(U_g f)(x) = f(g⁻¹ x)` on `L²(CG, muG)`. -/
private noncomputable def leftRegLI (g : CG) : Lp ℂ 2 muG →ₗᵢ[ℂ] Lp ℂ 2 muG :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : CG => g⁻¹ * x) (measurePreserving_mul_left muG g⁻¹)

private lemma leftRegLI_ae (g : CG) (f : Lp ℂ 2 muG) :
    (leftRegLI g f : CG → ℂ) =ᵐ[muG] fun x => (f : CG → ℂ) (g⁻¹ * x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left muG g⁻¹)

private lemma leftRegLI_comp (g h : CG) (f : Lp ℂ 2 muG) :
    leftRegLI g (leftRegLI h f) = leftRegLI (g * h) f := by
  have hpt : ((fun x => (f : CG → ℂ) (h⁻¹ * x)) ∘ fun x => g⁻¹ * x) =ᵐ[muG]
      fun x => (f : CG → ℂ) ((g * h)⁻¹ * x) :=
    Filter.Eventually.of_forall fun x => by dsimp only [Function.comp_apply]; rw [mul_inv_rev, mul_assoc]
  exact Lp.ext_iff.mpr ((leftRegLI_ae g (leftRegLI h f)).trans
    (((measurePreserving_mul_left muG g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (leftRegLI_ae h f)).trans (hpt.trans (leftRegLI_ae (g * h) f).symm)))

private lemma leftRegLI_one (f : Lp ℂ 2 muG) : leftRegLI 1 f = f :=
  Lp.ext_iff.mpr ((leftRegLI_ae 1 f).trans (Filter.Eventually.of_forall fun x => by simp))

private noncomputable def leftRegG (g : CG) : Lp ℂ 2 muG ≃ₗᵢ[ℂ] Lp ℂ 2 muG where
  toLinearEquiv :=
    { toLinearMap := (leftRegLI g).toLinearMap
      invFun := leftRegLI g⁻¹
      left_inv := fun f => by
        change leftRegLI g⁻¹ (leftRegLI g f) = f
        rw [leftRegLI_comp, inv_mul_cancel, leftRegLI_one]
      right_inv := fun f => by
        change leftRegLI g (leftRegLI g⁻¹ f) = f
        rw [leftRegLI_comp, mul_inv_cancel, leftRegLI_one] }
  norm_map' := (leftRegLI g).norm_map

private lemma leftRegG_spec : IsLeftRegularAction muG leftRegG := leftRegLI_ae

private lemma leftRegG_symm (g : CG) : (leftRegG g).symm = leftRegG g⁻¹ := by
  ext1 f; rfl

/-- GNS `*-representation` `π : C(CG, ℂ) →⋆ₐ[ℂ] ℒ(L²(CG, muG))` acting by pointwise multiplication. -/
private lemma memLp_cont_mul (a : C(CG, ℂ)) (f : Lp ℂ 2 muG) :
    MemLp (fun x => a x * (f : CG → ℂ) x) 2 muG :=
  MemLp.mono' ((Lp.memLp f).norm.const_mul ‖a‖)
    (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm a x) (norm_nonneg _))

private noncomputable def gnsMulCLM (a : C(CG, ℂ)) : Lp ℂ 2 muG →L[ℂ] Lp ℂ 2 muG :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_cont_mul a f).toLp (fun x => a x * (f : CG → ℂ) x)
      map_add' := fun f₁ f₂ => Lp.ext_iff.mpr (by
        refine (MemLp.coeFn_toLp (memLp_cont_mul a (f₁ + f₂))).trans ?_
        filter_upwards [Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((memLp_cont_mul a f₁).toLp _) ((memLp_cont_mul a f₂).toLp _),
          MemLp.coeFn_toLp (memLp_cont_mul a f₁),
          MemLp.coeFn_toLp (memLp_cont_mul a f₂)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, mul_add])
      map_smul' := fun c f => Lp.ext_iff.mpr (by
        refine (MemLp.coeFn_toLp (memLp_cont_mul a (c • f))).trans ?_
        filter_upwards [Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_cont_mul a f).toLp _),
          MemLp.coeFn_toLp (memLp_cont_mul a f)] with x h1 h2 h3
        simp only [RingHom.id_apply]; rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3,
          smul_eq_mul, smul_eq_mul, mul_left_comm]) }
    ‖a‖ fun f => by
      have hae : ∀ᵐ x ∂muG,
          ‖((memLp_cont_mul a f).toLp (fun x => a x * (f : CG → ℂ) x) : CG → ℂ) x‖ ≤
          ‖a‖ * ‖(f : CG → ℂ) x‖ := by
        filter_upwards [MemLp.coeFn_toLp (memLp_cont_mul a f)] with x hx
        rw [hx, norm_mul]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm a x) (norm_nonneg _)
      exact Lp.norm_le_mul_norm_of_ae_le_mul hae

private lemma gnsMulCLM_ae (a : C(CG, ℂ)) (f : Lp ℂ 2 muG) :
    ∀ᵐ x ∂muG, (gnsMulCLM a f : CG → ℂ) x = a x * (f : CG → ℂ) x :=
  MemLp.coeFn_toLp (memLp_cont_mul a f)

private noncomputable def gnsRepG : C(CG, ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 muG →L[ℂ] Lp ℂ 2 muG) where
  toFun := gnsMulCLM
  map_one' := ContinuousLinearMap.ext fun f => Lp.ext_iff.mpr (by
    filter_upwards [gnsMulCLM_ae 1 f] with x hx; simp [hx])
  map_mul' a b := ContinuousLinearMap.ext fun f => Lp.ext_iff.mpr (by
    filter_upwards [gnsMulCLM_ae (a * b) f, gnsMulCLM_ae a (gnsMulCLM b f),
      gnsMulCLM_ae b f] with x h1 h2 h3
    simp [h1, h2, h3, mul_assoc])
  map_zero' := ContinuousLinearMap.ext fun f => Lp.ext_iff.mpr (by
    change (gnsMulCLM 0 f : CG → ℂ) =ᵐ[muG] ((0 : Lp ℂ 2 muG) : CG → ℂ)
    filter_upwards [gnsMulCLM_ae 0 f, Lp.coeFn_zero ℂ 2 muG] with x h1 h2
    rw [h1, h2]; simp)
  map_add' a b := ContinuousLinearMap.ext fun f => Lp.ext_iff.mpr (by
    rw [add_apply]
    filter_upwards [gnsMulCLM_ae (a + b) f, Lp.coeFn_add (gnsMulCLM a f) (gnsMulCLM b f),
      gnsMulCLM_ae a f, gnsMulCLM_ae b f] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; exact add_mul (a x) (b x) _)
  commutes' c := ContinuousLinearMap.ext fun f => Lp.ext_iff.mpr (by
    rw [Algebra.algebraMap_eq_smul_one (A := Lp ℂ 2 muG →L[ℂ] Lp ℂ 2 muG), smul_apply,
      show (1 : Lp ℂ 2 muG →L[ℂ] Lp ℂ 2 muG) f = f from rfl]
    filter_upwards [gnsMulCLM_ae (algebraMap ℂ C(CG, ℂ) c) f, Lp.coeFn_smul c f] with x h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_eq_smul_one]
    change (c * 1) * _ = c * _; rw [mul_one])
  map_star' a := ContinuousLinearMap.ext fun h => ext_inner_left ℂ fun f => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gnsMulCLM_ae a f, gnsMulCLM_ae (star a) h] with x h1 h2
    simp only [RCLike.inner_apply, h1, h2, ContinuousMap.star_apply, RCLike.star_def, map_mul]
    ring

private lemma gnsRepG_spec : IsGNSRepresentation muG gnsRepG := gnsMulCLM_ae

private lemma gnsRepG_toLp (a f : C(CG, ℂ)) :
    gnsRepG a (ContinuousMap.toLp 2 muG ℂ f) = ContinuousMap.toLp 2 muG ℂ (a * f) := by
  have hf : (ContinuousMap.toLp 2 muG ℂ f : CG → ℂ) =ᵐ[muG] f := f.coeFn_toLp muG
  have haf : (ContinuousMap.toLp 2 muG ℂ (a * f) : CG → ℂ) =ᵐ[muG] (a * f : C(CG, ℂ)) :=
    (a * f).coeFn_toLp muG
  refine Lp.ext_iff.mpr ?_
  filter_upwards [gnsRepG_spec a (ContinuousMap.toLp 2 muG ℂ f), hf, haf] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

/-- The closed non-selfadjoint equivariant Dirac operator `D` on `L²(CG, muG)`. -/
private noncomputable def diracOpG : ClosedLinearOperator (Lp ℂ 2 muG) :=
  mkBlockOp basisG diracBlock

/-- Left regular `S₃`-action matrix in the orthonormal basis `(scaleS3 r) · phiS3 r`. -/
private noncomputable def leftS3Mat (τ : S3) : Matrix (Fin 6) (Fin 6) ℂ :=
  let s : ℂ := ((Equiv.Perm.sign τ : ℤ) : ℂ)
  let m := stdMat τ⁻¹
  ![![1, 0, 0, 0, 0, 0],
    ![0, s, 0, 0, 0, 0],
    ![0, 0, m 0 0, 0, m 1 0, 0],
    ![0, 0, 0, m 0 0, 0, m 1 0],
    ![0, 0, m 0 1, 0, m 1 1, 0],
    ![0, 0, 0, m 0 1, 0, m 1 1]]

private lemma leftS3Mat_comm_diracBlock (τ : S3) (k : ℤ) :
    leftS3Mat τ * diracBlock k = diracBlock k * leftS3Mat τ := by
  have hN : leftS3Mat τ * nilMat = nilMat * leftS3Mat τ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_six]
    fin_cases i <;> fin_cases j <;> simp [leftS3Mat, nilMat]
  simp only [diracBlock, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, hN]

private lemma leftS3Mat_phi (τ σ : S3) (r : Fin 6) :
    ((scaleS3 r : ℝ) : ℂ) * phiS3 r (τ⁻¹ * σ) =
    ∑ s : Fin 6, leftS3Mat τ s r * (((scaleS3 s : ℝ) : ℂ) * phiS3 s σ) := by
  have hm := stdMat_mul τ⁻¹ σ
  have hsgn : ((Equiv.Perm.sign (τ⁻¹ * σ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [map_mul, map_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [Fin.sum_univ_six]
  fin_cases r <;>
    simp [leftS3Mat, phiS3, scaleS3, hm, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first | exact hsgn | ring

private lemma leftS3Mat_conjTranspose (τ : S3) : (leftS3Mat τ)ᴴ = leftS3Mat τ⁻¹ := by
  have hu : (stdMat τ⁻¹)ᴴ = stdMat τ := by
    have h1 : stdMat τ⁻¹ * (stdMat τ⁻¹)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (stdMat_unitary τ⁻¹)
    have h2 : stdMat τ * stdMat τ⁻¹ = 1 := by
      rw [← stdMat_mul, mul_inv_cancel]
      ext a b; change stdMat (s3Elems 0) a b = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b
      rw [stdMat_s3Elems, Matrix.one_apply]; fin_cases a <;> fin_cases b <;> simp
    calc (stdMat τ⁻¹)ᴴ = (stdMat τ * stdMat τ⁻¹) * (stdMat τ⁻¹)ᴴ := by rw [h2, Matrix.one_mul]
      _ = stdMat τ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have hu' : ∀ a b : Fin 2, conj (stdMat τ⁻¹ b a) = stdMat τ a b := fun a b => by
    simpa only [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hu a) b
  have hsgn : conj ((Equiv.Perm.sign τ : ℤ) : ℂ) = ((Equiv.Perm.sign τ⁻¹ : ℤ) : ℂ) := by
    rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  ext i j
  rw [Matrix.conjTranspose_apply, RCLike.star_def]
  fin_cases i <;> fin_cases j <;> simp [leftS3Mat, hu', hsgn]

private lemma leftRegG_basis (h : CG) (k : ℤ) (r : Fin 6) :
    leftRegG h (basisG (k, r)) =
      fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd h.1) •
        ∑ s : Fin 6, leftS3Mat h.2 s r • basisG (k, s) := by
  have hbas : (basisG (k, r) : CG → ℂ) =ᵐ[muG]
      fun y : CG => ((scaleS3 r : ℝ) : ℂ) * chiPair (k, r) y := by
    rw [basisG_apply, ePair]
    have hc : (ContinuousMap.toLp 2 muG ℂ (chiPair (k, r)) : CG → ℂ) =ᵐ[muG] chiPair (k, r) :=
      (chiPair (k, r)).coeFn_toLp muG
    filter_upwards [Lp.coeFn_smul ((scaleS3 r : ℝ) : ℂ)
      (ContinuousMap.toLp 2 muG ℂ (chiPair (k, r))), hc] with y h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hlhs : (leftRegG h (basisG (k, r)) : CG → ℂ) =ᵐ[muG]
      fun x : CG => ((scaleS3 r : ℝ) : ℂ) * chiPair (k, r) (h⁻¹ * x) :=
    (leftRegLI_ae h (basisG (k, r))).trans
      ((measurePreserving_mul_left muG h⁻¹).quasiMeasurePreserving.ae_eq_comp hbas)
  let F : C(CG, ℂ) := fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd h.1) •
    ∑ s : Fin 6, (leftS3Mat h.2 s r * ((scaleS3 s : ℝ) : ℂ)) • chiPair (k, s)
  have hF_toLp : ContinuousMap.toLp 2 muG ℂ F =
      fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd h.1) •
        ∑ s : Fin 6, leftS3Mat h.2 s r • basisG (k, s) := by
    simp only [F, map_smul, map_sum, basisG_apply, ePair, smul_smul]
  have hpt : (fun x : CG => ((scaleS3 r : ℝ) : ℂ) * chiPair (k, r) (h⁻¹ * x)) =ᵐ[muG]
      (F : CG → ℂ) := Filter.Eventually.of_forall fun x => by
    have hf : fourier (T := (1 : ℝ)) k (Multiplicative.toAdd (h⁻¹ * x).1) =
        fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd h.1) *
          fourier (T := (1 : ℝ)) k (Multiplicative.toAdd x.1) := by
      change fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd h.1 + Multiplicative.toAdd x.1) = _
      exact fourier_mul_add k _ _
    have hFx : F x = fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd h.1) *
        ∑ s : Fin 6, (leftS3Mat h.2 s r * ((scaleS3 s : ℝ) : ℂ)) *
          (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd x.1) * phiS3 s x.2) := by
      simp only [F, ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        smul_eq_mul]; rfl
    rw [hFx]
    change ((scaleS3 r : ℝ) : ℂ) *
        (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd (h⁻¹ * x).1) * phiS3 r (h.2⁻¹ * x.2)) = _
    rw [hf, show ((scaleS3 r : ℝ) : ℂ) *
        (fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd h.1) *
          fourier (T := (1 : ℝ)) k (Multiplicative.toAdd x.1) * phiS3 r (h.2⁻¹ * x.2)) =
      fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd h.1) *
        (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd x.1) *
          (((scaleS3 r : ℝ) : ℂ) * phiS3 r (h.2⁻¹ * x.2))) by ring,
      leftS3Mat_phi h.2 x.2 r, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ => by ring
  have hFc : (ContinuousMap.toLp 2 muG ℂ F : CG → ℂ) =ᵐ[muG] F := F.coeFn_toLp muG
  rw [← hF_toLp]
  exact Lp.ext_iff.mpr (hlhs.trans (hpt.trans hFc.symm))

private lemma leftRegG_repr (g : CG) (y : Lp ℂ 2 muG) (k : ℤ) (r : Fin 6) :
    basisG.repr (leftRegG g y) (k, r) =
      fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd g.1) *
        (leftS3Mat g.2).mulVec (fun s => basisG.repr y (k, s)) r := by
  rw [basisG.repr_apply_apply, ← (leftRegG g).symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply, leftRegG_symm, leftRegG_basis]
  have hneg : -Multiplicative.toAdd (g⁻¹).1 = Multiplicative.toAdd g.1 := neg_neg _
  have hcm : conj (fourier (T := (1 : ℝ)) k (Multiplicative.toAdd g.1)) =
      fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd g.1) := by
    rw [fourier_conj]; simp [fourier_apply]
  rw [hneg, inner_smul_left, hcm, sum_inner]; congr 1
  simp only [inner_smul_left, ← basisG.repr_apply_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hct := congrFun (congrFun (leftS3Mat_conjTranspose g.2) s) r
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at hct
  change conj (leftS3Mat g.2⁻¹ s r) * _ = _
  rw [← hct, starRingEnd_self_apply]

private lemma leftRegG_equivariant (g : CG) : IsUnitaryConjugate (leftRegG g) diracOpG diracOpG := by
  have hshift : ∀ (h : CG) (x : Lp ℂ 2 muG) (k : ℤ) (r : Fin 6),
      (diracBlock k).mulVec (fun s => basisG.repr (leftRegG h x) (k, s)) r =
      fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd h.1) *
        (leftS3Mat h.2).mulVec
          (fun s => (diracBlock k).mulVec (fun j => basisG.repr x (k, j)) s) r := by
    intro h x k r
    have hv : (fun s => basisG.repr (leftRegG h x) (k, s)) =
        fourier (T := (1 : ℝ)) k (-Multiplicative.toAdd h.1) •
          (leftS3Mat h.2).mulVec (fun j => basisG.repr x (k, j)) :=
      funext fun s => leftRegG_repr h x k s
    rw [hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← leftS3Mat_comm_diracBlock,
      ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
  have hpres : ∀ (h : CG) (x : diracOpG.domain),
      ∃ hx : leftRegG h (x : Lp ℂ 2 muG) ∈ diracOpG.domain,
        diracOpG.toFun ⟨leftRegG h (x : Lp ℂ 2 muG), hx⟩ = leftRegG h (diracOpG.toFun x) := by
    intro h x
    have hcoord : ∀ q : ℤ × Fin 6,
        (diracBlock q.1).mulVec (fun s => basisG.repr (leftRegG h (x : Lp ℂ 2 muG)) (q.1, s)) q.2 =
        basisG.repr (leftRegG h (diracOpG.toFun x)) q := fun ⟨k, r⟩ => by
      rw [hshift, leftRegG_repr]
      congr 2; ext s; exact (mkBlockOp_repr basisG diracBlock x k s).symm
    have hmem : leftRegG h (x : Lp ℂ 2 muG) ∈ diracOpG.domain :=
      mkBlockOp_mem_of_memℓp basisG diracBlock hcoord
        (basisG.repr (leftRegG h (diracOpG.toFun x))).2
    exact ⟨hmem, hilb_ext basisG fun ⟨k, r⟩ =>
      (mkBlockOp_repr basisG diracBlock _ k r).trans (hcoord (k, r))⟩
  refine ⟨fun x => ⟨fun hx => by rw [leftRegG_symm]; exact (hpres g⁻¹ ⟨x, hx⟩).1,
    fun hx => ?_⟩, fun x hx hx' => ?_⟩
  · obtain ⟨hmem, _⟩ := hpres g ⟨(leftRegG g).symm x, hx⟩
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hmem
  · obtain ⟨hmem, heq⟩ := hpres g ⟨(leftRegG g).symm x, hx'⟩
    have hsub : (⟨leftRegG g ((leftRegG g).symm x), hmem⟩ : diracOpG.domain) = ⟨x, hx⟩ :=
      Subtype.ext ((leftRegG g).apply_symm_apply x)
    rw [hsub] at heq; exact heq

private lemma diracOpG_boundedComm (a : C(CG, ℂ)) (ha : a ∈ matrixCoeffStarAlg CG) :
    HasBoundedCommutator diracOpG (gnsRepG a) := by
  let nilCLM : Lp ℂ 2 muG →L[ℂ] Lp ℂ 2 muG :=
    mkBlockCLM basisG (fun _ => nilMat) 1 (by norm_num) fun _ i j => by
      dsimp only [nilMat]; split_ifs <;> norm_num
  let diagOp : ClosedLinearOperator (Lp ℂ 2 muG) :=
    mkBlockOp basisG (fun k => ((k : ℂ) + 2⁻¹) • 1)
  have hsq_add : ∀ {u w : ℤ × Fin 6 → ℂ},
      (Summable fun q => ‖u q‖ ^ 2) → (Summable fun q => ‖w q‖ ^ 2) →
      Summable fun q => ‖u q + w q‖ ^ 2 := fun {u w} hu hw =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun q => by
        have h1 := norm_add_le (u q) (w q)
        nlinarith [norm_nonneg (u q + w q), sq_nonneg (‖u q‖ - ‖w q‖)])
      ((hu.add hw).mul_left 2)
  have hdom : ∀ x : Lp ℂ 2 muG, x ∈ diracOpG.domain ↔ x ∈ diagOp.domain := fun x => by
    have hnil : Summable fun q : ℤ × Fin 6 =>
        ‖nilMat.mulVec (fun j => inner ℂ (basisG (q.1, j)) x) q.2‖ ^ 2 :=
      (mkBlockCLM_aux basisG (fun _ => nilMat) 1 (by norm_num)
        (fun _ i j => by dsimp only [nilMat]; split_ifs <;> norm_num) x).1
    have hneg_nil : Summable fun q : ℤ × Fin 6 =>
        ‖-(nilMat.mulVec (fun j => inner ℂ (basisG (q.1, j)) x) q.2)‖ ^ 2 := by
      simpa only [norm_neg] using hnil
    constructor <;> intro hx
    · exact (summable_congr fun ⟨k, i⟩ => by
        congr 2; simp [diracBlock, Matrix.add_mulVec]).mpr (hsq_add hx hneg_nil)
    · exact (summable_congr fun ⟨k, i⟩ => by
        congr 2; simp [diracBlock, Matrix.add_mulVec]).mpr (hsq_add hx hnil)
  have hdecomp : ∀ (x : Lp ℂ 2 muG) (hx : x ∈ diracOpG.domain),
      diracOpG.toFun ⟨x, hx⟩ = diagOp.toFun ⟨x, (hdom x).mp hx⟩ + nilCLM x := fun x hx =>
    hilb_ext basisG fun ⟨k, i⟩ => by
      have h1 : basisG.repr (diracOpG.toFun ⟨x, hx⟩) (k, i) = _ :=
        mkBlockOp_repr basisG diracBlock ⟨x, hx⟩ k i
      have h2 : basisG.repr (diagOp.toFun ⟨x, (hdom x).mp hx⟩) (k, i) = _ :=
        mkBlockOp_repr basisG (fun k => ((k : ℂ) + 2⁻¹) • 1) ⟨x, (hdom x).mp hx⟩ k i
      have h3 : basisG.repr (nilCLM x) (k, i) = _ :=
        mkBlockCLM_repr basisG (fun _ => nilMat) 1 (by norm_num)
          (fun _ a b => by dsimp only [nilMat]; split_ifs <;> norm_num) x k i
      rw [hilb_repr_add, h1, h2, h3]; simp [diracBlock, Matrix.add_mulVec]
  have hgen : ∀ p : ℤ × Fin 6, HasBoundedCommutator diracOpG (gnsRepG (chiPair p)) := by
    rintro ⟨m, r₀⟩
    let A := gnsRepG (chiPair (m, r₀))
    let Mmat : Matrix (Fin 6) (Fin 6) ℂ := fun r s =>
      ((6 : ℝ)⁻¹ : ℂ) * ∑ σ : S3,
        conj (((scaleS3 r : ℝ) : ℂ) * phiS3 r σ) *
          (phiS3 r₀ σ * (((scaleS3 s : ℝ) : ℂ) * phiS3 s σ))
    have hArepr : ∀ (y : Lp ℂ 2 muG) (k : ℤ) (r : Fin 6),
        basisG.repr (A y) (k, r) =
          (Mmat.mulVec (fun s => basisG.repr y (k - m, s))) r := by
      intro y k r
      rw [basisG.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star gnsRepG]
      have hadj_b : gnsRepG (star (chiPair (m, r₀))) (basisG (k, r)) =
          ∑ s : Fin 6, conj (Mmat r s) • basisG (k - m, s) := by
        refine hilb_ext basisG fun ⟨k', s'⟩ => ?_
        have hlhs : basisG.repr (gnsRepG (star (chiPair (m, r₀))) (basisG (k, r))) (k', s') =
            if k' = k - m then conj (Mmat r s') else 0 := by
          rw [basisG.repr_apply_apply, basisG_apply, basisG_apply, ePair, ePair, map_smul,
            gnsRepG_toLp, inner_smul_left, inner_smul_right, ContinuousMap.inner_toLp]
          let F : C(CG, ℂ) := star (chiPair (k', s')) * (star (chiPair (m, r₀)) * chiPair (k, r))
          have hi : (∫ g, (star (chiPair (m, r₀)) * chiPair (k, r)) g *
              conj (chiPair (k', s') g) ∂muG) = ∫ g, F g ∂muG :=
            integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
          change _ * (_ * ∫ g, (star (chiPair (m, r₀)) * chiPair (k, r)) g *
            conj (chiPair (k', s') g) ∂muG) = _
          rw [hi, integral_CG_cont F]
          have hstep : ∀ σ : S3,
              ∫ θ : AddCircle (1 : ℝ), F (Multiplicative.ofAdd θ, σ)
                ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) =
              (conj (phiS3 s' σ) * (conj (phiS3 r₀ σ) * phiS3 r σ)) *
              ∫ θ : AddCircle (1 : ℝ),
                conj (fourier (T := (1 : ℝ)) k' θ) * fourier (T := (1 : ℝ)) (k - m) θ
                  ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) := fun σ => by
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
            have hfkm : conj (fourier (T := (1 : ℝ)) m θ) * fourier (T := (1 : ℝ)) k θ =
                fourier (T := (1 : ℝ)) (k - m) θ := by
              rw [fourier_conj, sub_eq_add_neg, add_comm, fourier_add_idx]
            change conj (fourier (T := (1 : ℝ)) k' θ * phiS3 s' σ) *
              (conj (fourier (T := (1 : ℝ)) m θ * phiS3 r₀ σ) *
                (fourier (T := (1 : ℝ)) k θ * phiS3 r σ)) = _
            simp only [map_mul]
            calc conj (fourier (T := (1 : ℝ)) k' θ) * conj (phiS3 s' σ) *
                  (conj (fourier (T := (1 : ℝ)) m θ) * conj (phiS3 r₀ σ) *
                    (fourier (T := (1 : ℝ)) k θ * phiS3 r σ))
                = (conj (phiS3 s' σ) * (conj (phiS3 r₀ σ) * phiS3 r σ)) *
                  (conj (fourier (T := (1 : ℝ)) k' θ) *
                    (conj (fourier (T := (1 : ℝ)) m θ) * fourier (T := (1 : ℝ)) k θ)) := by ring
              _ = _ := by rw [hfkm]
          simp only [hstep, ← Finset.sum_mul, fourier_orth]
          by_cases hk' : k' = k - m
          · rw [if_pos hk', if_pos hk']
            simp only [Mmat, map_mul, map_sum, map_inv₀, map_ofNat, Complex.conj_ofReal,
              starRingEnd_self_apply, Complex.ofReal_ofNat, Finset.mul_sum, mul_one]
            refine Finset.sum_congr rfl fun σ _ => by ring
          · simp [hk']
        rw [hlhs, basisG.repr_apply_apply, inner_sum]
        simp only [inner_smul_right, orthonormal_iff_ite.mp basisG.orthonormal,
          mul_ite, mul_one, mul_zero]
        by_cases hk' : k' = k - m
        · subst hk'
          rw [if_pos rfl, Finset.sum_eq_single s'
            (fun s _ hs => if_neg (fun he => hs (Prod.mk.inj he).2.symm))
            (fun h => absurd (Finset.mem_univ s') h), if_pos rfl]
        · rw [if_neg hk', Finset.sum_eq_zero fun s _ =>
            if_neg (fun he => hk' (Prod.mk.inj he).1)]
      rw [hadj_b, sum_inner]
      simp only [inner_smul_left, starRingEnd_self_apply, ← basisG.repr_apply_apply,
        Matrix.mulVec, dotProduct]
    have hdiag_comm : ∀ x : diagOp.domain,
        ∃ hAx : A (x : Lp ℂ 2 muG) ∈ diagOp.domain,
          diagOp.toFun ⟨A (x : Lp ℂ 2 muG), hAx⟩ - A (diagOp.toFun x) =
            ((m : ℂ) • A) (x : Lp ℂ 2 muG) := by
      intro x
      have hcoord : ∀ q : ℤ × Fin 6,
          (((q.1 : ℂ) + 2⁻¹) • (1 : Matrix (Fin 6) (Fin 6) ℂ)).mulVec
            (fun j => basisG.repr (A (x : Lp ℂ 2 muG)) (q.1, j)) q.2 =
          basisG.repr (A (diagOp.toFun x) + (m : ℂ) • A (x : Lp ℂ 2 muG)) q := by
        rintro ⟨k, r⟩
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, hilb_repr_add, hilb_repr_smul]
        simp only [Pi.smul_apply, smul_eq_mul, hArepr, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hdx : basisG.repr (diagOp.toFun x) (k - m, s) =
            (((k - m : ℤ) : ℂ) + 2⁻¹) * basisG.repr (x : Lp ℂ 2 muG) (k - m, s) := by
          rw [mkBlockOp_repr, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
        rw [hdx]; push_cast; ring
      have hAx : A (x : Lp ℂ 2 muG) ∈ diagOp.domain :=
        mkBlockOp_mem_of_memℓp basisG _ hcoord
          (basisG.repr (A (diagOp.toFun x) + (m : ℂ) • A (x : Lp ℂ 2 muG))).2
      refine ⟨hAx, ?_⟩
      rw [sub_eq_iff_eq_add']
      exact hilb_ext basisG fun ⟨k, r⟩ =>
        (mkBlockOp_repr basisG _ ⟨A (x : Lp ℂ 2 muG), hAx⟩ k r).trans (hcoord (k, r))
    refine ⟨fun x => (hdom _).mpr (hdiag_comm ⟨(x : Lp ℂ 2 muG), (hdom _).mp x.2⟩).1,
      ⟨(m : ℂ) • A + nilCLM.comp A - A.comp nilCLM, fun x hAx => ?_⟩⟩
    obtain ⟨hAx0, hcomm0⟩ := hdiag_comm ⟨(x : Lp ℂ 2 muG), (hdom _).mp x.2⟩
    rw [hdecomp (A (x : Lp ℂ 2 muG)) hAx, hdecomp (x : Lp ℂ 2 muG) x.2, map_add]
    have hsub : (⟨A (x : Lp ℂ 2 muG), (hdom _).mp hAx⟩ : diagOp.domain) =
        ⟨A (x : Lp ℂ 2 muG), hAx0⟩ := rfl
    rw [hsub]
    simp only [FunLike.coe_sub, add_apply, ContinuousLinearMap.comp_apply, Pi.sub_apply]
    rw [← hcomm0]; abel
  have haW : a ∈ Submodule.span ℂ (Set.range chiPair) := by
    have h := chiG_span_eq
    have hrange : Set.range chiG = Set.range chiPair := by
      ext f; simp only [Set.mem_range, chiG]
      exact ⟨fun ⟨n, hn⟩ => ⟨natEquivPair n, hn⟩,
        fun ⟨p, hp⟩ => ⟨natEquivPair.symm p, by simpa using hp⟩⟩
    rw [hrange] at h
    have : a ∈ Subalgebra.toSubmodule (matrixCoeffStarAlg CG).toSubalgebra := ha
    rwa [← h] at this
  exact Submodule.span_induction
    (p := fun b _ => HasBoundedCommutator diracOpG (gnsRepG b))
    (fun _ hp => by obtain ⟨p, rfl⟩ := hp; exact hgen p)
    (by
      rw [map_zero]
      exact ⟨fun _ => by simp [diracOpG.domain.zero_mem], ⟨0, fun x h0 => by
        have hz : (⟨(0 : Lp ℂ 2 muG →L[ℂ] Lp ℂ 2 muG) (x : Lp ℂ 2 muG), h0⟩ :
            diracOpG.domain) = 0 := rfl
        rw [hz, map_zero]; simp⟩⟩)
    (fun b₁ b₂ _ _ ⟨hd₁, B₁, hB₁⟩ ⟨hd₂, B₂, hB₂⟩ => by
      rw [map_add]
      refine ⟨fun x => diracOpG.domain.add_mem (hd₁ x) (hd₂ x), ⟨B₁ + B₂, fun x hAx => ?_⟩⟩
      have : (⟨(gnsRepG b₁ + gnsRepG b₂) (x : Lp ℂ 2 muG), hAx⟩ : diracOpG.domain) =
          ⟨gnsRepG b₁ (x : Lp ℂ 2 muG), hd₁ x⟩ + ⟨gnsRepG b₂ (x : Lp ℂ 2 muG), hd₂ x⟩ := rfl
      rw [this, map_add, add_apply, add_apply, ← hB₁ x (hd₁ x), ← hB₂ x (hd₂ x)]; abel)
    (fun c b _ ⟨hd, B, hB⟩ => by
      rw [map_smul]
      refine ⟨fun x => diracOpG.domain.smul_mem c (hd x), ⟨c • B, fun x hAx => ?_⟩⟩
      have : (⟨(c • gnsRepG b) (x : Lp ℂ 2 muG), hAx⟩ : diracOpG.domain) =
          c • ⟨gnsRepG b (x : Lp ℂ 2 muG), hd x⟩ := rfl
      rw [this, map_smul, smul_apply, smul_apply, ← hB x (hd x), smul_sub])
    haW

private lemma diracOpG_isEquivariantDirac :
    IsEquivariantDiracOperator CG muG leftRegG gnsRepG diracOpG := by
  refine ⟨?_, ⟨mkBlockOp basisG modBlock, modOp_isOperatorModulus basisG,
    modOp_hasCompactResolvent basisG⟩, diracOpG_boundedComm, leftRegG_equivariant⟩
  intro a ha
  have haW : a ∈ Submodule.span ℂ (Set.range chiG) := by
    rw [chiG_span_eq]; exact ha
  exact Submodule.span_induction
    (p := fun b _ => ContinuousMap.toLp 2 muG ℂ b ∈ diracOpG.domain)
    (fun _ hn => by
      obtain ⟨n, rfl⟩ := hn
      set p := natEquivPair n
      have hne : ((scaleS3 p.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scaleS3_pos p.2).ne'
      have heq : ContinuousMap.toLp 2 muG ℂ (chiG n) = ((scaleS3 p.2 : ℝ) : ℂ)⁻¹ • basisG p := by
        rw [chiG, show natEquivPair n = p from rfl, basisG_apply, ePair, smul_smul,
          inv_mul_cancel₀ hne, one_smul]
      rw [heq]; exact diracOpG.domain.smul_mem _ (mkBlockOp_basis_mem basisG diracBlock p))
    (by simp [diracOpG.domain.zero_mem])
    (fun b₁ b₂ _ _ ih₁ ih₂ => by rw [map_add]; exact diracOpG.domain.add_mem ih₁ ih₂)
    (fun c b _ ih => by rw [map_smul]; exact diracOpG.domain.smul_mem c ih)
    haW

end Mo486565

/-- Disproof of MO-486565: the closed left-invariant non-selfadjoint Dirac operator
`D = (-i ∂_θ + 1/2) ⊗ I + I ⊗ N` on `L²(𝕋 × S₃)` satisfies all four hypotheses yet is not
unitarily equivalent to any closed operator of the form `T(χₙ) = λₙ χ_{ψ(n)}`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486565.main) := by
  intro hmain
  obtain ⟨W, T, lam, ψ, hWT, hT⟩ := hmain Mo486565.CG Mo486565.muG Mo486565.leftRegG
    Mo486565.gnsRepG Mo486565.chiG Mo486565.diracOpG Mo486565.leftRegG_spec
    Mo486565.gnsRepG_spec Mo486565.chiG_isPeterWeyl Mo486565.diracOpG_isEquivariantDirac
  exact Mo486565.diracOp_not_weightedShift Mo486565.basisG
    (fun n => ContinuousMap.toLp 2 Mo486565.muG ℂ (Mo486565.chiG n))
    Mo486565.chiG_isPeterWeyl.2.1 Mo486565.chiG_isPeterWeyl.2.2.1
    Mo486565.chiG_isPeterWeyl.2.2.2.1 W T lam ψ hWT hT
