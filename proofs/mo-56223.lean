import OMAStatements.S_mo_56223
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic
open MeasureTheory SchwartzMap LineDeriv Set Filter
open scoped ContDiff Topology BigOperators
namespace D56223
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
noncomputable def P (μ : Measure E) (f : E → ℝ) (h : E) (t : ℝ) (φ : 𝓢(E,ℝ)) : ℝ :=
  ∫ x, f x*φ (x+t • h) ∂μ
lemma pair_int {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ)
    (h : E) (t : ℝ) (φ : 𝓢(E,ℝ)) : Integrable (fun x => f x*φ (x+t • h)) μ := by
  apply hf.mul_bdd
    ((φ.continuous.comp (continuous_id.add continuous_const)).measurable.aestronglyMeasurable)
  exact ae_of_all μ (fun x => φ.norm_le_seminorm ℝ _)
lemma pair_bound {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ)
    (h : E) (t : ℝ) (φ : 𝓢(E,ℝ)) :
    ‖P μ f h t φ‖ ≤ (∫ x, ‖f x‖ ∂μ)*SchwartzMap.seminorm ℝ 0 0 φ := by
  calc
    ‖P μ f h t φ‖ ≤ ∫ x, ‖f x‖*SchwartzMap.seminorm ℝ 0 0 φ ∂μ := by
      apply norm_integral_le_of_norm_le (hf.norm.mul_const _)
      exact ae_of_all μ (fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℝ _) (norm_nonneg _))
    _ = _ := integral_mul_const _ _
noncomputable def T (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (t : ℝ) :
    𝓢(E,ℝ) →L[ℝ] ℝ :=
  SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℝ) (P μ f h t)
    (by
      intro φ ψ
      change (∫ x, f x*(φ (x+t • h)+ψ (x+t • h)) ∂μ) = _
      simp_rw [mul_add]
      exact integral_add (pair_int hf h t φ) (pair_int hf h t ψ))
    (by
      intro a φ
      change (∫ x, f x*(a*φ (x+t • h)) ∂μ) = a*(∫ x, f x*φ (x+t • h) ∂μ)
      simpa only [mul_assoc,mul_comm,mul_left_comm] using
        (integral_const_mul a (fun x => f x*φ (x+t • h))))
    (by
      refine ⟨{(0,0)},∫ x, ‖f x‖ ∂μ,integral_nonneg (fun _ => norm_nonneg _),?_⟩
      intro φ
      simpa only [Finset.sup_singleton,SchwartzMap.schwartzSeminormFamily_apply] using pair_bound hf h t φ)
lemma T_apply (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (t : ℝ) (φ : 𝓢(E,ℝ)) :
    T μ f hf h t φ = P μ f h t φ := rfl
lemma pair_hasDeriv {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ)
    (h : E) (φ : 𝓢(E,ℝ)) (t : ℝ) :
    HasDerivAt (fun s => P μ f h s φ) (P μ f h t (∂_{h} φ)) t := by
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s x => f x*φ (x+s • h))
    (F' := fun s x => f x*(∂_{h} φ) (x+s • h))
    (bound := fun x => ‖f x‖*SchwartzMap.seminorm ℝ 0 0 (∂_{h} φ))
    (s := Set.univ) (x₀ := t) Filter.univ_mem
    (Eventually.of_forall (fun s => (pair_int hf h s φ).aestronglyMeasurable))
    (pair_int hf h t φ) (pair_int hf h t (∂_{h} φ)).aestronglyMeasurable
    (ae_of_all μ (fun x s hs => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((∂_{h} φ).norm_le_seminorm ℝ _) (norm_nonneg _)))
    (hf.norm.mul_const _)
    (ae_of_all μ (fun x s hs => by
      have hd : HasDerivAt (fun w : ℝ => x+w • h) h s := by
        convert! ((hasDerivAt_id s).smul_const h).const_add x using 1 <;> simp only [one_smul,id_eq]
      convert! ((φ.hasFDerivAt (x+s • h)).comp_hasDerivAt s hd).const_mul (f x) using 1 <;>
        simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,Function.comp_def]))
  exact hh.2
lemma pair_smooth {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ)
    (h : E) (φ : 𝓢(E,ℝ)) : ContDiff ℝ ∞ (fun s => P μ f h s φ) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing φ with
  | zero =>
    apply contDiff_zero.mpr
    exact continuous_iff_continuousAt.mpr (fun t => (pair_hasDeriv hf h φ t).continuousAt)
  | succ n ih =>
    simp only [Nat.cast_add,Nat.cast_one]
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun t => (pair_hasDeriv hf h φ t).differentiableAt,?_,?_⟩
    · intro he
      norm_num at he
    · have he : deriv (fun s => P μ f h s φ) = (fun s => P μ f h s (∂_{h} φ)) :=
        funext (fun s => (pair_hasDeriv hf h φ s).deriv)
      rw [he]
      exact ih (∂_{h} φ)

lemma pair_iterated {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ)
    (h : E) (φ : 𝓢(E,ℝ)) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s => P μ f h s φ) t =
      P μ f h t ((fun ψ : 𝓢(E,ℝ) => ∂_{h} ψ)^[k] φ) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k (fun s => P μ f h s φ) =
        (fun s => P μ f h s ((fun ψ : 𝓢(E,ℝ) => ∂_{h} ψ)^[k] φ)) := funext ih
    rw [he,(pair_hasDeriv hf h _ t).deriv]
    rw [Function.iterate_succ_apply']
lemma pair_taylor {μ : Measure E} {f : E → ℝ} (hf : Integrable f μ)
    (h : E) (φ : 𝓢(E,ℝ)) (n : ℕ) (a b : ℝ) (hab : a ≠ b) :
    P μ f h b φ - ∑ k ∈ Finset.range (n+1), ((k.factorial:ℝ)⁻¹*(b-a)^k) •
      P μ f h a ((fun ψ : 𝓢(E,ℝ) => ∂_{h} ψ)^[k] φ) =
        ∫ t in a..b, ((b-t)^n/n.factorial) •
          P μ f h t ((fun ψ : 𝓢(E,ℝ) => ∂_{h} ψ)^[n+1] φ) := by
  have hg := pair_smooth hf h φ
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_uIcc hab
  have hd (k : ℕ) (t : ℝ) (ht : t ∈ uIcc a b) :
      iteratedDerivWithin k (fun s => P μ f h s φ) (uIcc a b) t =
        P μ f h t ((fun ψ : 𝓢(E,ℝ) => ∂_{h} ψ)^[k] φ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le (by exact_mod_cast le_top)) ht]
    exact pair_iterated hf h φ k t
  have ht := taylor_integral_remainder (f := fun s => P μ f h s φ)
    (x := b) (x₀ := a) (n := n) ((hg.of_le (by exact_mod_cast le_top)).contDiffOn)
  rw [taylor_within_apply] at ht
  have hs : (∑ k ∈ Finset.range (n+1), ((k.factorial:ℝ)⁻¹*(b-a)^k) •
      iteratedDerivWithin k (fun s => P μ f h s φ) (uIcc a b) a) =
        ∑ k ∈ Finset.range (n+1), ((k.factorial:ℝ)⁻¹*(b-a)^k) •
          P μ f h a ((fun ψ : 𝓢(E,ℝ) => ∂_{h} ψ)^[k] φ) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hd k a (left_mem_uIcc)]
  rw [hs] at ht
  rw [ht]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [hd (n+1) t ht]
lemma whole (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) :
    ∃ T : ℝ → (𝓢(E,ℝ) →L[ℝ] ℝ),
      (∀ t φ, T t φ = ∫ x, f x*φ (x+t • h) ∂μ) ∧
      (∀ φ, ContDiff ℝ ∞ (fun t => T t φ)) ∧
      (∀ φ (k : ℕ) t, iteratedDeriv k (fun s => T s φ) t =
        T t ((fun ψ : 𝓢(E,ℝ) => ∂_{h} ψ)^[k] φ)) ∧
      (∀ φ (n : ℕ) (a b : ℝ), a ≠ b →
        T b φ - ∑ k ∈ Finset.range (n+1), ((k.factorial:ℝ)⁻¹*(b-a)^k) •
          T a ((fun ψ : 𝓢(E,ℝ) => ∂_{h} ψ)^[k] φ) =
          ∫ t in a..b, ((b-t)^n/n.factorial) •
            T t ((fun ψ : 𝓢(E,ℝ) => ∂_{h} ψ)^[n+1] φ)) := by
  refine ⟨T μ f hf h,?_,?_,?_,?_⟩
  · intro t φ; rfl
  · intro φ; simpa only [T_apply] using pair_smooth hf h φ
  · intro φ k t; simpa only [T_apply] using pair_iterated hf h φ k t
  · intro φ n a b hab; simpa only [T_apply] using pair_taylor hf h φ n a b hab
end D56223

theorem OMA.solution : type_of% @OMA.S_mo_56223.main := by
  intro E _ _ _ _ μ f hf h
  exact D56223.whole μ f hf h
