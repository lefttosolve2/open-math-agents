import OMAStatements.S_arxiv_2312_14875
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
The whole finite iteration-matrix power criterion.
Source: Jonas Schmitt, Automating the Design of Multigrid Methods with
Evolutionary Program Synthesis,doctoral thesis,FAU Erlangen-Nurnberg,
2024,Theorem1 in Section2.2, https://arxiv.org/abs/2312.14875 ,
DOI10.48550/arXiv.2312.14875. This is an examined doctoral thesis,
not a refereed journal article. The primary HTML Theorem1 was checked.
The stale site brief names no canonical formalizer/PR.

The blocking/Gelfand/spectral-value proof and Lean code are authored here.
Mathlib's generic Gelfand formula and spectral mapping are ingredients.
A contracting positive power gives geometric decay times a finite bound
on residual powers. Conversely, power convergence forces every spectral
value to have norm less than one; the attained spectral radius gives the
strict inequality. All canonical matrix dimensions and the stated row-sum
norm are retained. The source states this as a classical criterion; this
file does not claim a new multigrid algorithm or PDE solver theorem.
No external target proof code, other agent mathematical note or merged
proof ingredient is used.
-/
namespace OwnIteration
open OMA.S_arxiv_2312_14875
open Filter Topology
open scoped BigOperators Matrix.Norms.Operator

lemma decay_of_contracting_power {A : Type*} [NormedRing A] [NormOneClass A]
    (a : A) (N : ℕ) (hN : 0<N) (hsmall : ‖a^N‖<1) :
    Tendsto (fun n : ℕ => a^n) atTop (𝓝 0) := by
  let M : ℝ := ∑ j∈Finset.range N,‖a^j‖
  have hdiv : Tendsto (fun n : ℕ => n/N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k*N)] with n hn
    exact (Nat.le_div_iff_mul_le hN).mpr hn
  have hgeo : Tendsto (fun n : ℕ => ‖a^N‖^(n/N)*M) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (a^N)) hsmall).comp hdiv
    simpa using hh.mul_const M
  apply squeeze_zero_norm _ hgeo
  intro n
  have hres : ‖a^(n%N)‖≤M :=
    Finset.single_le_sum (fun j _ => norm_nonneg (a^j))
      (Finset.mem_range.mpr (Nat.mod_lt n hN))
  have he : a^n=(a^N)^(n/N)*a^(n%N) := by
    rw [←pow_mul,←pow_add,Nat.div_add_mod]
  calc
    ‖a^n‖ = ‖(a^N)^(n/N)*a^(n%N)‖ := congrArg norm he
    _ ≤ ‖(a^N)^(n/N)‖*‖a^(n%N)‖ := norm_mul_le _ _
    _ ≤ ‖a^N‖^(n/N)*M := mul_le_mul (norm_pow_le _ _) hres (norm_nonneg _)
      (pow_nonneg (norm_nonneg _) _)

lemma power_criterion {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Nontrivial A] (a : A) :
    Tendsto (fun n : ℕ => a^n) atTop (𝓝 0) ↔ spectralRadius ℂ a<1 := by
  constructor
  · intro ht
    have ht0 : Tendsto (fun n : ℕ => ‖a^n‖) atTop (𝓝 (0:ℝ)) := by
      simpa only [norm_zero] using ht.norm
    have he : ∀ᶠ n : ℕ in atTop, ‖a^n‖<1 :=
      ht0.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
    obtain ⟨N,hN,hs⟩ := ((eventually_ge_atTop 1).and he).exists
    have hr : spectralRadius ℂ a < (1 : NNReal) := by
      apply spectrum.spectralRadius_lt_of_forall_lt a
      intro z hz
      have hzp : z^N∈spectrum ℂ (a^N) := spectrum.pow_mem_pow a N hz
      have hn : ‖z‖^N<1 := (norm_pow z N).symm.trans_le (spectrum.norm_le_norm_of_mem hzp) |>.trans_lt hs
      have hz1 : ‖z‖<1 := by
        by_contra hh
        exact not_lt_of_ge (one_le_pow₀ (le_of_not_gt hh)) hn
      exact_mod_cast hz1
    simpa only [ENNReal.coe_one] using hr
  · intro hr
    have he : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖a^n‖^(1/(n:ℝ)))<1 :=
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).eventually (gt_mem_nhds hr)
    obtain ⟨N,hN,hs⟩ := ((eventually_ge_atTop 1).and he).exists
    have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hroot : ‖a^N‖^(1/(N:ℝ))<1 := ENNReal.ofReal_lt_one.mp hs
    have hsmall : ‖a^N‖<1 :=
      (Real.rpow_lt_one_iff' (norm_nonneg _) (one_div_pos.mpr hNp)).mp hroot
    exact decay_of_contracting_power a N (by omega) hsmall

lemma own_root : type_of% @OMA.S_arxiv_2312_14875.main := by
  intro n G
  exact power_criterion G
end OwnIteration

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14875.main := OwnIteration.own_root
