import OMAStatements.S_arxiv_2501_04676

/-!
A scalar counterexample to the registered USPP conjecture (Conjecture 2.15 of
Castañeda--Gallegos--Jara, arXiv:2501.04676). The growth is exp(n), the fundamental
solution is exp(min(n,0)), and Phi(k,n) is its ratio times the identity.
All trajectories are bounded. The zero projector has a slow dichotomy, while
forward constancy forces every slow projector to be zero. Thus UPP holds and USP
fails. The argument and Lean development below are independent.
-/

open Set Filter
open scoped Topology
namespace D7USPP
open OMA.S_arxiv_2501_04676

noncomputable def mu (n : ℤ) : ℝ := Real.exp (n:ℝ)
noncomputable def a (n : ℤ) : ℝ := Real.exp (min (n:ℝ) 0)
noncomputable def Phi (k n : ℤ) : ℝ →L[ℝ] ℝ := (a k/a n) • 1

lemma mu_pos (n : ℤ) : 0 < mu n := Real.exp_pos _
lemma a_pos (n : ℤ) : 0<a n := Real.exp_pos _
lemma a_le_one (n : ℤ) : a n≤1 := Real.exp_le_one_iff.mpr (min_le_right _ _)
lemma a_zero : a 0=1 := by simp [a]
lemma a_nonneg {k : ℤ} (hk : 0≤k) : a k=1 := by
  have hkR : (0:ℝ)≤(k:ℝ) := by exact_mod_cast hk
  simp [a,min_eq_right hkR]

lemma growth : IsGrowth mu := by
  refine ⟨mu_pos,?_,by simp [mu],?_,?_⟩
  · intro k n h
    exact Real.exp_monotone (by exact_mod_cast h)
  · exact Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop
  · exact Real.tendsto_exp_atBot.comp (tendsto_intCast_atBot_iff.mpr tendsto_id)

lemma evolution : IsEvolution Phi := by
  constructor
  · intro n
    simp [Phi,(a_pos n).ne']
  · intro k m n
    simp only [Phi,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul]
    congr 1
    field_simp [(a_pos m).ne',(a_pos n).ne']

lemma Phi_norm (k n : ℤ) : ‖Phi k n‖=a k/a n := by
  simp only [Phi,norm_smul,norm_one,mul_one,Real.norm_eq_abs,
    abs_of_pos (div_pos (a_pos k) (a_pos n))]

lemma sign_cast (n : ℤ) : (n:ℝ)*(n.sign:ℝ)=|(n:ℝ)| := by
  rw [mul_comm]
  exact_mod_cast Int.sign_mul_self n

lemma backward_bound {k n : ℤ} (hkn : k≤n) :
    ‖Phi k n‖ ≤ (mu k/mu n)*(mu n)^((n.sign:ℝ)) := by
  have hR : (k:ℝ)≤(n:ℝ) := by exact_mod_cast hkn
  have hlog : min (k:ℝ) 0-min (n:ℝ) 0 ≤ (k:ℝ)-(n:ℝ)+|(n:ℝ)| := by
    by_cases hn : (0:ℝ)≤(n:ℝ)
    · rw [min_eq_right hn,abs_of_nonneg hn]
      linarith [min_le_left (k:ℝ) 0]
    · have hn0 : (n:ℝ)≤0 := le_of_not_ge hn
      have hk0 : (k:ℝ)≤0 := hR.trans hn0
      rw [min_eq_left hn0,min_eq_left hk0,abs_of_nonpos hn0]
      linarith
  rw [Phi_norm]
  change Real.exp (min (k:ℝ) 0)/Real.exp (min (n:ℝ) 0) ≤
    (Real.exp (k:ℝ)/Real.exp (n:ℝ))*(Real.exp (n:ℝ))^((n.sign:ℝ))
  rw [← Real.exp_sub,← Real.exp_sub,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    ← Real.exp_add,sign_cast]
  exact Real.exp_le_exp.mpr hlog

lemma slow_zero : SlowDichotomy mu Phi (fun _ => 0) := by
  refine ⟨?_,?_,1,-1,1,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · intro n; simp
  · intro k n; simp
  · intro k n hkn
    have hk := mu_pos k
    have hn := mu_pos n
    simp only [mul_zero,norm_zero]
    positivity
  · intro k n hkn
    simpa only [sub_zero,mul_one,one_mul,Real.rpow_one] using backward_bound hkn

lemma not_USP : ¬ USP Phi := by
  intro h
  have hb : ∀ k, ‖Phi k 0 (1:ℝ)‖ ≤ 1 := by
    intro k
    simpa only [Phi,a_zero,div_one,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,smul_eq_mul,mul_one,Real.norm_eq_abs,abs_of_pos (a_pos k)] using a_le_one k
  have he := h 1 ⟨1,hb⟩
  norm_num at he

lemma every_projector_zero {P : ℤ → ℝ →L[ℝ] ℝ}
    (hD : SlowDichotomy mu Phi P) (n : ℤ) : P n = 0 := by
  rcases hD with ⟨_,_,K,α,β,θ,ν,_,hα,_,_,_,hf,_⟩
  have ht : Tendsto (fun k : ℤ => mu k / mu n) atTop atTop :=
    (Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop).atTop_div_const (mu_pos n)
  have hp : Tendsto (fun x : ℝ => x ^ α) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (y := -α) (by linarith)
  have hB : Tendsto
      (fun k : ℤ => K * (mu k/mu n)^α * (mu n)^((n.sign:ℝ)*θ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using ((hp.comp ht).const_mul K).mul_const
      ((mu n)^((n.sign:ℝ)*θ))
  have hbound : ∀ᶠ k : ℤ in atTop,
      ‖(a n)⁻¹ • P n‖ ≤ K*(mu k/mu n)^α*(mu n)^((n.sign:ℝ)*θ) := by
    filter_upwards [eventually_ge_atTop (max n 0)] with k hk
    have hk0 : 0 ≤ k := (le_max_right n 0).trans hk
    have hkn : n ≤ k := (le_max_left n 0).trans hk
    have he : Phi k n * P n = (a n)⁻¹ • P n := by
      simp only [Phi,a_nonneg hk0,one_div,smul_mul_assoc,one_mul]
    rw [←he]
    exact hf k n hkn
  have hz : ‖(a n)⁻¹ • P n‖ = 0 :=
    le_antisymm (ge_of_tendsto hB hbound) (norm_nonneg _)
  exact (smul_eq_zero.mp (norm_eq_zero.mp hz)).resolve_left (inv_ne_zero (a_pos n).ne')

lemma upp : UPP mu Phi := by
  intro P Q hP hQ
  funext n
  rw [every_projector_zero hP n,every_projector_zero hQ n]

lemma whole : ¬ (type_of% @OMA.S_arxiv_2501_04676.main) := by
  intro h
  have he := (h ℝ mu Phi growth evolution ⟨fun _ => 0,slow_zero⟩).1
  exact not_USP (he.mpr upp)

end D7USPP

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_04676.main) := D7USPP.whole
