import OMAStatements.S_mo_349777
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

open Set Filter Complex
open scoped Topology
namespace K349777
abbrev P := Fin 1 → ℂ
noncomputable def k (n : ℕ) (p : P × P) : ℂ :=
  Complex.exp ((n : ℂ) * ((p.1 0 - (starRingEnd ℂ) (p.2 0)) ^ 2 - 1))

def HermitianSesqui {d : ℕ} (X : Set (Fin d → ℂ))
    (K : ((Fin d → ℂ) × (Fin d → ℂ)) → ℂ) : Prop :=
  (∀ w ∈ X, DifferentiableOn ℂ (fun z => K (z, w)) X) ∧
  (∀ z ∈ X, DifferentiableOn ℂ (fun w => (starRingEnd ℂ) (K (z, w))) X) ∧
  (∀ z ∈ X, ∀ w ∈ X, K (w, z) = (starRingEnd ℂ) (K (z, w)))

lemma k_swap (n : ℕ) (z w : P) : k n (w,z) = (starRingEnd ℂ) (k n (z,w)) := by
  unfold k
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_sub, map_pow, map_natCast, map_one, Complex.conj_conj]
  ring
lemma k_diff (n : ℕ) (w : P) : Differentiable ℂ (fun z => k n (z,w)) := by
  have heval : Differentiable ℂ (fun z : P => z 0) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) (0 : Fin 1)).differentiable
  have hsub : Differentiable ℂ (fun z : P => z 0 - (starRingEnd ℂ) (w 0)) :=
    heval.sub_const _
  have hsq : Differentiable ℂ (fun z : P => (z 0 - (starRingEnd ℂ) (w 0)) ^ 2 - 1) :=
    (hsub.pow 2).sub_const 1
  have harg : Differentiable ℂ (fun z : P => (n : ℂ) * ((z 0 - (starRingEnd ℂ) (w 0)) ^ 2 - 1)) :=
    (differentiable_const (n : ℂ)).mul hsq
  exact Complex.differentiable_exp.comp harg
lemma k_H (n : ℕ) : HermitianSesqui univ (k n) := by
  refine ⟨fun w _ => (k_diff n w).differentiableOn, ?_, fun z _ w _ => k_swap n z w⟩
  intro z _
  have he : (fun w => (starRingEnd ℂ) (k n (z,w))) = (fun w => k n (w,z)) := by
    funext w
    exact (k_swap n z w).symm
  rw [he]
  exact (k_diff n z).differentiableOn
lemma k_diag_bound (n : ℕ) (z : P) : ‖k n (z,z)‖ ≤ Real.exp (-(n : ℝ)) := by
  rw [k, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have he : ((n : ℂ) * ((z 0 - (starRingEnd ℂ) (z 0)) ^ 2 - 1)).re =
      -(n : ℝ) * (4 * (z 0).im ^ 2 + 1) := by
    simp [Complex.mul_re, pow_two]
    <;> ring
  rw [he]
  have hp := mul_nonneg (show (0 : ℝ) ≤ n by positivity) (sq_nonneg (z 0).im)
  nlinarith
lemma k_diag_uniform (C : Set P) : TendstoUniformlyOn (fun n z => k n (z,z)) (fun _ => 0) atTop C := by
  have he : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp he).2 ε hε] with n hn
  intro z _
  simpa only [dist_zero_left] using lt_of_le_of_lt (k_diag_bound n z) hn
lemma k_off_lower (n : ℕ) : 1 ≤ ‖k n ((fun _ => 1), (fun _ => -1))‖ := by
  rw [k, Complex.norm_exp]
  apply Real.one_le_exp_iff.mpr
  norm_num [Complex.mul_re]

lemma whole : ¬ (∀ (d : ℕ) (X : Set (Fin d → ℂ)),
    IsOpen X → IsConnected X →
    ∀ (Ks : ℕ → ((Fin d → ℂ) × (Fin d → ℂ)) → ℂ)
      (K : ((Fin d → ℂ) × (Fin d → ℂ)) → ℂ),
    (∀ n, HermitianSesqui X (Ks n)) → HermitianSesqui X K →
    (∀ C : Set (Fin d → ℂ), IsCompact C → C ⊆ X →
      TendstoUniformlyOn (fun n z => Ks n (z, z)) (fun z => K (z, z)) atTop C) →
    ∀ C : Set ((Fin d → ℂ) × (Fin d → ℂ)), IsCompact C → C ⊆ X ×ˢ X →
      TendstoUniformlyOn Ks K atTop C) := by
  intro h
  have hz : HermitianSesqui (univ : Set P) (fun _ => 0) := by
    exact ⟨fun w _ => differentiableOn_const _, fun z _ => differentiableOn_const _, by simp⟩
  have hh := h 1 univ isOpen_univ isConnected_univ k (fun _ => 0) k_H hz (fun C _ _ => k_diag_uniform C)
  let p : P × P := ((fun _ => 1),(fun _ => -1))
  have ht := (hh {p} (isCompact_singleton) (by simp)).tendsto_at (show p ∈ ({p} : Set (P × P)) by simp)
  have hnorm : Tendsto (fun n => ‖k n p‖) atTop (𝓝 (0 : ℝ)) := by simpa using ht.norm
  have hp : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm (Eventually.of_forall k_off_lower)
  norm_num at hp
end K349777

theorem OMA.solution : type_of% @OMA.S_mo_349777.main := by
  exact K349777.whole
