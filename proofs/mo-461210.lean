import OMAStatements.S_mo_461210
import Mathlib

universe u

namespace OMA.S_mo_461210
open MeasureTheory
open scoped ENNReal ZeroAtInfty

section Bounds
variable {X Y F TX TY A : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup TX] [NormedSpace ℂ TX] [NormedAddCommGroup TY] [NormedSpace ℂ TY]

private theorem projCrossNorm_nonneg (t : TensorProduct ℂ X F) :
    0 ≤ projCrossNorm X F t := by
  obtain ⟨n, x, z, ht⟩ := TensorProduct.exists_sum_tmul_eq t
  refine le_csInf ?_ ?_
  · exact ⟨_, n, x, z, ht, rfl⟩
  · rintro r ⟨n, x, z, ht, rfl⟩
    positivity

private theorem projCrossNorm_le (t : TensorProduct ℂ X F) (n : ℕ) (x : Fin n → X)
    (z : Fin n → F) (ht : t = ∑ i, TensorProduct.tmul ℂ (x i) (z i)) :
    projCrossNorm X F t ≤ ∑ i, ‖x i‖ * ‖z i‖ := by
  apply csInf_le (a := ∑ i, ‖x i‖ * ‖z i‖)
  · use 0
    rintro r ⟨n, a, b, ht, rfl⟩
    positivity
  · exact ⟨n, x, z, ht, rfl⟩

private theorem map_projCrossNorm_le (ξ : X →L[ℂ] Y) (hξ : Isometry ξ)
    (t : TensorProduct ℂ X F) :
    projCrossNorm Y F (TensorProduct.map ξ.toLinearMap LinearMap.id t) ≤
      projCrossNorm X F t := by
  obtain ⟨n, x, z, ht⟩ := TensorProduct.exists_sum_tmul_eq t
  refine le_csInf ?_ ?_
  · exact ⟨_, n, x, z, ht, rfl⟩
  · rintro r ⟨n, x, z, ht, rfl⟩
    have hnorm (x : X) : ‖ξ x‖ = ‖x‖ := by
      simpa only [dist_zero_right, map_zero] using hξ.dist_eq x 0
    have h := projCrossNorm_le (TensorProduct.map ξ.toLinearMap LinearMap.id t) n
      (fun i => ξ (x i)) z (by simp [ht, map_sum])
    simpa only [hnorm] using h

private theorem map_mem_balancingSubmodule {actX : X → A → X} {actY : Y → A → Y}
    {actF : A → F → F} (ξ : X →L[ℂ] Y) (hξ : IsRightModuleMorphism actX actY ξ)
    {t : TensorProduct ℂ X F} (ht : t ∈ balancingSubmodule actX actF) :
    TensorProduct.map ξ.toLinearMap LinearMap.id t ∈ balancingSubmodule actY actF := by
  refine Submodule.span_induction (fun v hv => ?_) (by simp)
    (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ hv => by rw [map_smul]; exact Submodule.smul_mem _ c hv) ht
  obtain ⟨x, a, z, rfl⟩ := hv
  exact Submodule.subset_span ⟨ξ x, a, z, by simp [hξ x a]⟩

theorem modProjTensorNorm_map_le {actX : X → A → X} {actY : Y → A → Y}
    {actF : A → F → F} (ξ : X →L[ℂ] Y) (hξ : IsRightModuleMorphism actX actY ξ)
    (hiso : Isometry ξ) (t : TensorProduct ℂ X F) :
    modProjTensorNorm actY actF (TensorProduct.map ξ.toLinearMap LinearMap.id t) ≤
      modProjTensorNorm actX actF t := by
  refine le_csInf ?_ ?_
  · exact ⟨_, 0, Submodule.zero_mem _, rfl⟩
  · rintro r ⟨b, hb, rfl⟩
    let M : TensorProduct ℂ X F →ₗ[ℂ] TensorProduct ℂ Y F :=
      TensorProduct.map ξ.toLinearMap LinearMap.id
    have h₁ : modProjTensorNorm actY actF (M t) ≤ projCrossNorm Y F (M t - M b) := by
      apply csInf_le
      · use 0
        rintro r ⟨c, hc, rfl⟩
        exact projCrossNorm_nonneg _
      · exact ⟨M b, map_mem_balancingSubmodule ξ hξ hb, rfl⟩
    rw [← map_sub] at h₁
    exact h₁.trans (map_projCrossNorm_le ξ hiso (t - b))

theorem norm_lift_le_modProjTensorNorm {actX : X → A → X} {actF : A → F → F}
    (L : X →ₗ[ℂ] F →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 < C)
    (hL : ∀ x z, ‖L x z‖ ≤ C * (‖x‖ * ‖z‖))
    (hbal : ∀ x a z, L (actX x a) z = L x (actF a z)) (t : TensorProduct ℂ X F) :
    ‖TensorProduct.lift L t‖ ≤ C * modProjTensorNorm actX actF t := by
  have hb (b : TensorProduct ℂ X F) (h : b ∈ balancingSubmodule actX actF) :
      TensorProduct.lift L b = 0 := by
    refine Submodule.span_induction (fun v hv => ?_) (by simp)
      (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun _ _ _ h => by simp [h]) h
    obtain ⟨x, a, z, rfl⟩ := hv
    simp [hbal]
  have hp (w : TensorProduct ℂ X F) : ‖TensorProduct.lift L w‖ ≤ C * projCrossNorm X F w := by
    rw [mul_comm C, ← div_le_iff₀ hC]
    obtain ⟨n, x, z, hw⟩ := TensorProduct.exists_sum_tmul_eq w
    refine le_csInf ?_ ?_
    · exact ⟨_, n, x, z, hw, rfl⟩
    · rintro r ⟨n, x, z, hw, rfl⟩
      rw [div_le_iff₀ hC, mul_comm, hw, map_sum]
      simp only [TensorProduct.lift.tmul]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hL (x i) (z i)).trans_eq
        (Finset.mul_sum ..).symm)
  rw [mul_comm C, ← div_le_iff₀ hC]
  refine le_csInf ?_ ?_
  · exact ⟨_, 0, Submodule.zero_mem _, rfl⟩
  · rintro r ⟨b, h, rfl⟩
    rw [div_le_iff₀ hC, mul_comm]
    simpa only [map_sub, hb b h, sub_zero] using hp (t - b)

theorem extend_induced_map {actX : X → A → X} {actY : Y → A → Y} {actF : A → F → F}
    (ξ : X →L[ℂ] Y) (hξ : IsRightModuleMorphism actX actY ξ) (hiso : Isometry ξ)
    (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX) (hX : IsModuleProjectiveTensor actX actF TX ιX)
    (ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY) (hY : IsModuleProjectiveTensor actY actF TY ιY)
    (c : ℝ)
    (hbound : ∀ t, c * modProjTensorNorm actX actF t ≤
      modProjTensorNorm actY actF (TensorProduct.map ξ.toLinearMap LinearMap.id t)) :
    ∃ op : TX →L[ℂ] TY,
      (∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) ∧
      ∀ t, c * ‖t‖ ≤ ‖op t‖ := by
  let : CompleteSpace TY := hY.1
  let M : TensorProduct ℂ X F →ₗ[ℂ] TensorProduct ℂ Y F :=
    TensorProduct.map ξ.toLinearMap LinearMap.id
  let f := ιY.comp M
  have hf (t : TensorProduct ℂ X F) : ‖f t‖ ≤ 1 * ‖ιX t‖ := by
    simp only [f, LinearMap.comp_apply, hY.2.2, one_mul, hX.2.2]
    exact modProjTensorNorm_map_le ξ hξ hiso t
  let op := f.extendOfNorm ιX
  have hop (t : TensorProduct ℂ X F) : op (ιX t) = f t :=
    LinearMap.extendOfNorm_eq hX.2.1 ⟨1, hf⟩ t
  refine ⟨op, fun x z => ?_, fun t => ?_⟩
  · rw [hop]
    simp [f, M]
  · refine hX.2.1.induction_on t (isClosed_le (continuous_const.mul continuous_norm)
        (continuous_norm.comp op.continuous)) ?_
    intro v
    simpa only [hop, hX.2.2, f, LinearMap.comp_apply, hY.2.2] using hbound v

private theorem projCrossNorm_exists_lt (t : TensorProduct ℂ X F) {r : ℝ}
    (h : projCrossNorm X F t < r) : ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
      t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧ (∑ i, ‖x i‖ * ‖z i‖) < r := by
  obtain ⟨n, x, z, ht⟩ := TensorProduct.exists_sum_tmul_eq t
  obtain ⟨_, ⟨k, a, b, htab, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
    (s := {c : ℝ | ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
      t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧ c = ∑ i, ‖x i‖ * ‖z i‖})
      ⟨_, n, x, z, ht, rfl⟩ h
  exact ⟨k, a, b, htab, hr⟩

private theorem projCrossNorm_zero : projCrossNorm X F (0 : TensorProduct ℂ X F) = 0 := by
  apply le_antisymm _ (projCrossNorm_nonneg _)
  simpa using projCrossNorm_le (0 : TensorProduct ℂ X F) 0 (fun _ => 0) (fun _ => 0) (by simp)

private theorem projCrossNorm_add_le (t s : TensorProduct ℂ X F) :
    projCrossNorm X F (t + s) ≤ projCrossNorm X F t + projCrossNorm X F s := by
  apply le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, x, z, ht, hs₁⟩ := projCrossNorm_exists_lt t (lt_add_of_pos_right _ (by positivity : 0 < ε / 2))
  obtain ⟨m, y, w, hs, hs₂⟩ := projCrossNorm_exists_lt s (lt_add_of_pos_right _ (by positivity : 0 < ε / 2))
  have hb := projCrossNorm_le (t + s) (n + m) (Fin.addCases x y) (Fin.addCases z w)
    (by simp [Fin.sum_univ_add, ht, hs])
  simp [Fin.sum_univ_add] at hb
  linarith

private theorem projCrossNorm_smul_le (c : ℂ) (t : TensorProduct ℂ X F) :
    projCrossNorm X F (c • t) ≤ ‖c‖ * projCrossNorm X F t := by
  by_cases hc : c = 0
  · simp [hc, projCrossNorm_zero]
  have hcn := norm_pos_iff.mpr hc
  apply le_of_forall_pos_le_add fun ε hε => ?_
  have hh : 0 < ε / ‖c‖ := div_pos hε hcn
  obtain ⟨n, x, z, ht, hs⟩ := projCrossNorm_exists_lt t (lt_add_of_pos_right _ hh)
  have hb := projCrossNorm_le (c • t) n (fun i => c • x i) z
    (by simp only [ht, Finset.smul_sum, TensorProduct.smul_tmul'])
  apply hb.trans
  simp only [norm_smul, mul_assoc, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hs.le hcn.le).trans_eq (by rw [mul_add]; congr 1; field_simp)

private theorem modProjTensorNorm_le {actX : X → A → X} {actF : A → F → F}
    (t b : TensorProduct ℂ X F) (hb : b ∈ balancingSubmodule actX actF) :
    modProjTensorNorm actX actF t ≤ projCrossNorm X F (t - b) := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨b, hb, hr⟩ => hr.symm ▸ projCrossNorm_nonneg _⟩
  · exact ⟨b, hb, rfl⟩

private theorem modProjTensorNorm_exists_lt {actX : X → A → X} {actF : A → F → F}
    (t : TensorProduct ℂ X F) {r : ℝ} (h : modProjTensorNorm actX actF t < r) :
    ∃ b ∈ balancingSubmodule actX actF, projCrossNorm X F (t - b) < r := by
  obtain ⟨_, ⟨b, hb, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
    (s := {a : ℝ | ∃ b ∈ balancingSubmodule actX actF, a = projCrossNorm X F (t - b)})
      ⟨_, 0, Submodule.zero_mem _, rfl⟩ h
  exact ⟨b, hb, hr⟩

private theorem modProjTensorNorm_zero {actX : X → A → X} {actF : A → F → F} :
    modProjTensorNorm actX actF (0 : TensorProduct ℂ X F) = 0 := by
  apply le_antisymm
  · simpa [projCrossNorm_zero] using modProjTensorNorm_le (actX := actX) (actF := actF)
      0 0 (Submodule.zero_mem _)
  · exact le_csInf ⟨_, 0, Submodule.zero_mem _, rfl⟩ (fun _ ⟨b, hb, hr⟩ =>
      hr.symm ▸ projCrossNorm_nonneg _)

private theorem modProjTensorNorm_add_le {actX : X → A → X} {actF : A → F → F}
    (t s : TensorProduct ℂ X F) : modProjTensorNorm actX actF (t + s) ≤
      modProjTensorNorm actX actF t + modProjTensorNorm actX actF s := by
  apply le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, hb, hbt⟩ := modProjTensorNorm_exists_lt (actX := actX) (actF := actF) t (lt_add_of_pos_right _ (by positivity : 0 < ε / 2))
  obtain ⟨d, hd, hds⟩ := modProjTensorNorm_exists_lt (actX := actX) (actF := actF) s (lt_add_of_pos_right _ (by positivity : 0 < ε / 2))
  have h := modProjTensorNorm_le (t + s) (b + d) (Submodule.add_mem _ hb hd)
  rw [add_sub_add_comm] at h
  linarith [projCrossNorm_add_le (t - b) (s - d)]

private theorem modProjTensorNorm_smul_le {actX : X → A → X} {actF : A → F → F}
    (c : ℂ) (t : TensorProduct ℂ X F) : modProjTensorNorm actX actF (c • t) ≤
      ‖c‖ * modProjTensorNorm actX actF t := by
  by_cases hc : c = 0
  · simp [hc, modProjTensorNorm_zero]
  have hcn := norm_pos_iff.mpr hc
  apply le_of_forall_pos_le_add fun ε hε => ?_
  have hh : 0 < ε / ‖c‖ := div_pos hε hcn
  obtain ⟨b, hb, hbt⟩ := modProjTensorNorm_exists_lt (actX := actX) (actF := actF) t (lt_add_of_pos_right _ hh)
  have h := modProjTensorNorm_le (c • t) (c • b) (Submodule.smul_mem _ c hb)
  rw [← smul_sub] at h
  calc
    _ ≤ _ := h
    _ ≤ _ := projCrossNorm_smul_le c (t - b)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbt.le hcn.le).trans_eq
      (by rw [mul_add]; congr 1; field_simp)

structure TensorModel (actX : X → A → X) (actF : A → F → F) where
  carrier : Type u
  [group : NormedAddCommGroup carrier]
  [space : NormedSpace ℂ carrier]
  inclusion : TensorProduct ℂ X F →ₗ[ℂ] carrier
  correct : IsModuleProjectiveTensor actX actF carrier inclusion

noncomputable def tensorModel (actX : X → A → X) (actF : A → F → F) :
    TensorModel actX actF := by
  let T := TensorProduct ℂ X F
  let p : Seminorm ℂ T := Seminorm.ofSMulLE (modProjTensorNorm actX actF)
    modProjTensorNorm_zero modProjTensorNorm_add_le modProjTensorNorm_smul_le
  letI : SeminormedAddCommGroup T := AddGroupSeminorm.toSeminormedAddCommGroup p.toAddGroupSeminorm
  letI : NormedSpace ℂ T := ⟨modProjTensorNorm_smul_le⟩
  let U := UniformSpace.Completion T
  let i := (UniformSpace.Completion.toComplL : T →L[ℂ] U).toLinearMap
  exact ⟨U, i, inferInstance, UniformSpace.Completion.denseRange_coe,
    UniformSpace.Completion.norm_coe⟩

open Filter
open scoped Topology

private theorem norm_lift_le_projCrossNorm (L : X →ₗ[ℂ] F →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 < C)
    (hL : ∀ x z, ‖L x z‖ ≤ C * (‖x‖ * ‖z‖)) (t : TensorProduct ℂ X F) :
    ‖TensorProduct.lift L t‖ ≤ C * projCrossNorm X F t := by
  rw [mul_comm C, ← div_le_iff₀ hC]
  obtain ⟨n, x, z, ht⟩ := TensorProduct.exists_sum_tmul_eq t
  refine le_csInf ?_ ?_
  · exact ⟨_, n, x, z, ht, rfl⟩
  · rintro r ⟨n, x, z, ht, rfl⟩
    rw [div_le_iff₀ hC, mul_comm, ht, map_sum]
    simp only [TensorProduct.lift.tmul]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hL (x i) (z i)).trans_eq
      (Finset.mul_sum ..).symm)

theorem modProjTensorNorm_le_of_approximate_extension
    {actX : X → A → X} {actY : Y → A → Y} {actF : A → F → F} (ξ : X →L[ℂ] Y)
    (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX) (hX : IsModuleProjectiveTensor actX actF TX ιX)
    {C : ℝ} (hC : 0 < C)
    (hext : ∀ B : X →ₗ[ℂ] F →ₗ[ℂ] ℂ, (∀ x z, ‖B x z‖ ≤ ‖x‖ * ‖z‖) →
      (∀ x a z, B (actX x a) z = B x (actF a z)) →
      ∃ (κ : Type u) (l : Filter κ), l.NeBot ∧ ∃ L : κ → (Y →ₗ[ℂ] F →ₗ[ℂ] ℂ),
        (∀ i y z, ‖L i y z‖ ≤ C * (‖y‖ * ‖z‖)) ∧
        (∀ x z, Tendsto (fun i => L i (ξ x) z) l (𝓝 (B x z))) ∧
        ∀ y a z, Tendsto (fun i => L i (actY y a) z - L i y (actF a z)) l (𝓝 0))
    (t : TensorProduct ℂ X F) : modProjTensorNorm actX actF t ≤
      C * modProjTensorNorm actY actF (TensorProduct.map ξ.toLinearMap LinearMap.id t) := by
  obtain ⟨φ, hφn, hφt⟩ := exists_dual_vector'' ℂ (ιX t)
  let B := TensorProduct.curry (φ.toLinearMap.comp ιX)
  have hB (x : X) (z : F) : B x z = φ (ιX (TensorProduct.tmul ℂ x z)) := by rfl
  have hBn (x : X) (z : F) : ‖B x z‖ ≤ ‖x‖ * ‖z‖ := by
    rw [hB]
    refine (φ.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hφn (norm_nonneg _)).trans ?_)
    rw [one_mul, hX.2.2]
    refine (modProjTensorNorm_le _ 0 (Submodule.zero_mem _)).trans ?_
    simpa using projCrossNorm_le (TensorProduct.tmul ℂ x z) 1 (fun _ => x) (fun _ => z) (by simp)
  have hBbal (x : X) (a : A) (z : F) : B (actX x a) z = B x (actF a z) := by
    rw [hB, hB, ← sub_eq_zero, ← map_sub, ← map_sub]
    let b := TensorProduct.tmul ℂ (actX x a) z - TensorProduct.tmul ℂ x (actF a z)
    have hm : b ∈ balancingSubmodule actX actF := Submodule.subset_span ⟨x, a, z, rfl⟩
    have hz : ιX b = 0 := by
      apply norm_le_zero_iff.mp
      rw [hX.2.2]
      simpa [projCrossNorm_zero] using modProjTensorNorm_le b b hm
    exact hz ▸ map_zero φ
  obtain ⟨κ, l, hne, L, hLn, hLt, hLb⟩ := hext B hBn hBbal
  let : l.NeBot := hne
  let M : TensorProduct ℂ X F →ₗ[ℂ] TensorProduct ℂ Y F :=
    TensorProduct.map ξ.toLinearMap LinearMap.id
  have hlimit (v : TensorProduct ℂ X F) :
      Tendsto (fun i => TensorProduct.lift (L i) (M v)) l (𝓝 (φ (ιX v))) := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul x z => simpa only [M, TensorProduct.map_tmul, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe, TensorProduct.lift.tmul, ← hB] using hLt x z
    | add t s ht hs => simpa only [map_add] using ht.add hs
  have hlimitBal (b : TensorProduct ℂ Y F) (hb : b ∈ balancingSubmodule actY actF) :
      Tendsto (fun i => TensorProduct.lift (L i) b) l (𝓝 0) := by
    refine Submodule.span_induction (fun b hb => ?_) (by simp)
      (fun _ _ _ _ ht hs => by simpa only [map_add, add_zero] using ht.add hs)
      (fun c _ _ ht => by simpa only [map_smul, smul_zero] using ht.const_smul c) hb
    obtain ⟨y, a, z, rfl⟩ := hb
    simpa only [map_sub, TensorProduct.lift.tmul] using hLb y a z
  rw [mul_comm C, ← div_le_iff₀ hC]
  refine le_csInf ?_ ?_
  · exact ⟨_, 0, Submodule.zero_mem _, rfl⟩
  · rintro r ⟨b, hb, rfl⟩
    have ht := ((hlimit t).sub (hlimitBal b hb)).norm
    have hnr : ‖algebraMap ℝ ℂ ‖ιX t‖‖ = ‖ιX t‖ := by simp
    simp only [← map_sub, sub_zero, hφt] at ht
    rw [hnr, hX.2.2] at ht
    rw [div_le_iff₀ hC, mul_comm]
    exact le_of_tendsto ht (Eventually.of_forall fun i => norm_lift_le_projCrossNorm (L i) hC (hLn i) _)

end Bounds
end OMA.S_mo_461210

open scoped BigOperators

namespace MO461210

private def sign (b : Bool) : ℂ := if b then 1 else -1

private theorem sign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

private theorem norm_sign (b : Bool) : ‖sign b‖ = 1 := by
  cases b <;> simp [sign]

private def flip {ι : Type*} [DecidableEq ι] (i : ι) : (ι → Bool) ≃ (ι → Bool) :=
  (show Function.Involutive (fun s : ι → Bool => Function.update s i (!s i)) from by
    intro s
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]).toPerm _

private theorem sign_correlation {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ s : ι → Bool, sign (s i) * sign (s j)) =
      if i = j then (Fintype.card (ι → Bool) : ℂ) else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp [sign_sq]
  · simp only [h, if_false]
    let f : (ι → Bool) → ℂ := fun s => sign (s i) * sign (s j)
    have hf (s : ι → Bool) : f (flip i s) = -f s := by
      simp [f, flip, Function.update_of_ne (Ne.symm h), sign_not]
    have hs := (flip i).sum_comp f
    simp only [hf, Finset.sum_neg_distrib] at hs
    change (∑ s, f s) = 0
    linear_combination -hs / 2

theorem recover_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ι → ℂ) :
    (∑ s : ι → Bool, ∑ i, ∑ j, sign (s i) * sign (s j) * a i j) =
      (Fintype.card (ι → Bool) : ℂ) * ∑ i, a i i := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, ∑ j, ∑ s : ι → Bool, sign (s i) * sign (s j) * a i j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_mul, sign_correlation]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [ite_mul]

end MO461210

open scoped BigOperators

namespace MO461210

private def rsign (b : Bool) : ℝ := if b then 1 else -1

private def rsum {n : ℕ} (a : Fin n → ℝ) (b : Fin n → Bool) : ℝ :=
  ∑ i, a i * rsign (b i)

private theorem rsum_cons {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Bool) (w : Fin n → Bool) :
    rsum a (Fin.cons b w) = a 0 * rsign b + rsum (fun j => a j.succ) w := by
  simp only [rsum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem sum_sign_split {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    (∑ w, f w) = ∑ w : Fin n → Bool, (f (Fin.cons false w) + f (Fin.cons true w)) := by
  let e : ((Fin n → Bool) × Bool) ≃ (Fin (n+1) → Bool) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ : Fin (n + 1) => Bool)
  calc
    _ = ∑ wb, f (e wb) := (e.sum_comp f).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp [e, Fin.consEquiv, add_comm]

private theorem sign_sq_sum {n : ℕ} (a : Fin n → ℝ) :
    (∑ b, rsum a b ^ 2) = (2 : ℝ)^n * ∑ i, a i ^ 2 := by
  induction n with
  | zero => simp [rsum]
  | succ n ih =>
    rw [sum_sign_split]
    simp only [rsum_cons, rsign, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, Fin.sum_univ_succ]
    have hre (w : Fin n → Bool) :
        (- a 0 + rsum (fun j => a j.succ) w)^2 +
          (a 0 + rsum (fun j => a j.succ) w)^2 =
          2 * (a 0)^2 + 2 * (rsum (fun j => a j.succ) w)^2 := by ring
    simp only [hre, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ih,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    ring

private theorem sign_fourth_sum {n : ℕ} (a : Fin n → ℝ) :
    (∑ b, rsum a b ^ 4) ≤ (2 : ℝ)^n * 3 * (∑ i, a i ^ 2)^2 := by
  induction n with
  | zero => simp [rsum]
  | succ n ih =>
    rw [sum_sign_split]
    simp only [rsum_cons, rsign, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, Fin.sum_univ_succ]
    let v (w : Fin n → Bool) := rsum (fun j => a j.succ) w
    change (∑ w, ((-a 0 + v w)^4 + (a 0 + v w)^4)) ≤ _
    have hre (w : Fin n → Bool) : (-a 0 + v w)^4 + (a 0 + v w)^4 =
        2 * (a 0)^4 + (12 * (a 0)^2) * (v w)^2 + 2 * (v w)^4 := by ring
    simp only [hre, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    change (2 : ℝ)^n * (2 * a 0 ^ 4) + 12 * (a 0)^2 * (∑ w, v w ^ 2) +
      2 * (∑ w, v w ^ 4) ≤ _
    rw [show (∑ w, v w^2) = _ from sign_sq_sum (fun j => a j.succ)]
    have h := ih (fun j => a j.succ)
    change (∑ w, v w ^ 4) ≤ (2 : ℝ)^n * 3 * (∑ i : Fin n, a i.succ ^ 2)^2 at h
    have hp : 0 ≤ (2 : ℝ)^n * (a 0)^4 := by positivity
    rw [pow_succ (2 : ℝ) n]
    nlinarith only [h, hp]

private theorem real_sign_lower {n : ℕ} (a : Fin n → ℝ) :
    (2 : ℝ)^n * Real.sqrt (∑ i, a i ^ 2) ≤ 5 * ∑ b, |rsum a b| := by
  let σ := Real.sqrt (∑ i, a i ^ 2)
  have hnn : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs2 : σ ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt hnn
  have hs0 : 0 ≤ σ := Real.sqrt_nonneg _
  change (2 : ℝ)^n * σ ≤ _
  by_cases hs : σ = 0
  · rw [hs, mul_zero]
    positivity
  have hs' : 0 < σ := hs0.lt_of_ne (Ne.symm hs)
  have H (t : ℝ) : 9 * σ^2 * t^2 ≤ (27 * σ^3) * |t| + t^4 := by
    have ha : 0 ≤ |t| := abs_nonneg _
    have hat : |t|^2 = t^2 := sq_abs t
    by_cases hn : |t| ≤ 3 * σ
    · have h := mul_le_mul_of_nonneg_right hn (show 0 ≤ 9 * σ^2 * |t| by positivity)
      have h' : 9 * σ^2 * |t|^2 ≤ (27 * σ^3) * |t| := by nlinarith only [h]
      rw [hat] at h'
      exact h'.trans (le_add_of_nonneg_right (by positivity))
    · have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hn)) (show 0 ≤ |t| + 3 * σ by positivity)
      have hx : 9 * σ^2 ≤ |t|^2 := by nlinarith only [hm]
      have h := mul_le_mul_of_nonneg_right hx (sq_nonneg t)
      rw [hat] at h
      have h' : 9 * σ^2 * t^2 ≤ t^4 := by nlinarith only [h]
      exact h'.trans (le_add_of_nonneg_left (by positivity))
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ => H (rsum a b)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [sign_sq_sum, ← hs2] at h
  have h4 := sign_fourth_sum a
  rw [← hs2] at h4
  have hsabs : 0 ≤ ∑ b, |rsum a b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine le_of_mul_le_mul_left ?_ (show 0 < 6 * σ^3 by positivity)
  nlinarith only [h, h4, mul_nonneg (pow_nonneg hs0 3) hsabs]

private theorem sum_abs_coeff_bound {n : ℕ} (a : Fin n → ℝ) :
    (∑ i, |a i|) ≤ Real.sqrt n * Real.sqrt (∑ i, a i ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => |a i|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fin] at h
  have hn : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ha : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (sq_le_sq₀ ha (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn]
  exact h

private theorem real_sign_sum_coeff_bound {n : ℕ} (a : Fin n → ℝ) :
    (2 : ℝ)^n * (∑ i, |a i|) ≤ 5 * Real.sqrt n * ∑ b, |rsum a b| := by
  have h₁ := mul_le_mul_of_nonneg_left (sum_abs_coeff_bound a) (by positivity : 0 ≤ (2 : ℝ)^n)
  have h₂ := mul_le_mul_of_nonneg_left (real_sign_lower a) (Real.sqrt_nonneg n)
  nlinarith only [h₁, h₂]

def complexSign {n : ℕ} (a : Fin n → ℂ) (b : Fin n → Bool) : ℂ :=
  ∑ i, a i * (rsign (b i) : ℂ)

theorem complex_sign_sum_coeff_bound {n : ℕ} (a : Fin n → ℂ) :
    (2 : ℝ)^n * (∑ i, ‖a i‖) ≤ 10 * Real.sqrt n * ∑ b, ‖complexSign a b‖ := by
  have h₁ := real_sign_sum_coeff_bound (fun i => (a i).re)
  have h₂ := real_sign_sum_coeff_bound (fun i => (a i).im)
  have h₃ : (∑ i, ‖a i‖) ≤ (∑ i, |(a i).re|) + ∑ i, |(a i).im| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im (a i)
  have h₄ : (∑ b, |rsum (fun i => (a i).re) b|) ≤ ∑ b, ‖complexSign a b‖ := by
    refine Finset.sum_le_sum fun b _ => ?_
    have he : (complexSign a b).re = rsum (fun i => (a i).re) b := by
      simp [complexSign, rsum, Complex.mul_re]
    rw [← he]
    exact Complex.abs_re_le_norm _
  have h₅ : (∑ b, |rsum (fun i => (a i).im) b|) ≤ ∑ b, ‖complexSign a b‖ := by
    refine Finset.sum_le_sum fun b _ => ?_
    have he : (complexSign a b).im = rsum (fun i => (a i).im) b := by
      simp [complexSign, rsum, Complex.mul_im]
    rw [← he]
    exact Complex.abs_im_le_norm _
  have h₆ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2 : ℝ)^n)
  have h₇ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 5 * Real.sqrt n)
  have h₈ := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 5 * Real.sqrt n)
  nlinarith only [h₁, h₂, h₆, h₇, h₈]

end MO461210

namespace MO461210
open scoped ENNReal

private abbrev SignIndex := ULift.{u} (Σ n : ℕ, Fin n → Bool)
private noncomputable abbrev SignY := lp (fun _ : SignIndex.{u} => ℂ) 1

private def idx (n : ℕ) (b : Fin n → Bool) : SignIndex.{u} := ULift.up (Sigma.mk (β := fun n => Fin n → Bool) n b)
private theorem idx_injective (n : ℕ) : Function.Injective (idx.{u} n) := by
  intro a b h
  simpa [idx] using h

private noncomputable def ev (n : ℕ) (b : Fin n → Bool) : SignY.{u} →L[ℂ] ℂ :=
  lp.evalCLM ℂ (fun _ : SignIndex => ℂ) 1 (idx n b)

private noncomputable def coeff (n : ℕ) (i : Fin n) : SignY.{u} →L[ℂ] ℂ :=
  ((2 : ℂ)^n)⁻¹ • ∑ b : Fin n → Bool, sign (b i) • ev n b

private noncomputable def remainder (n : ℕ) (b : Fin n → Bool) : SignY.{u} →L[ℂ] ℂ :=
  ev n b - ∑ i, sign (b i) • coeff n i

private noncomputable def signSubspace : Submodule ℂ SignY.{u} :=
  ⨅ (n : ℕ) (b : Fin n → Bool), (remainder n b).ker

private noncomputable abbrev SignX := signSubspace.{u}

private theorem signSubspace_closed : IsClosed (signSubspace.{u} : Set SignY.{u}) := by
  simp only [signSubspace, Submodule.coe_iInf]
  exact isClosed_iInter fun n => isClosed_iInter fun b => (remainder n b).isClosed_ker

private instance : CompleteSpace SignX.{u} := signSubspace_closed.completeSpace_coe

private theorem rsign_cast (b : Bool) : (rsign b : ℂ) = sign b := by
  cases b <;> simp [sign, rsign]

private theorem complexSign_coeff (x : SignX.{u}) (n : ℕ) (b : Fin n → Bool) :
    complexSign (fun i => coeff n i x.val) b = x.val (idx n b) := by
  have h := x.property
  simp only [signSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at h
  have h' : remainder n b x.val = 0 := h n b
  rw [remainder, sub_apply, sub_eq_zero] at h'
  simp only [sum_apply, smul_apply, smul_eq_mul] at h'
  change complexSign (fun i => coeff n i x.val) b = ev n b x.val
  rw [complexSign]
  simpa only [rsign_cast, mul_comm] using h'.symm

private noncomputable def rvec (n : ℕ) (i : Fin n) : SignY.{u} :=
  ∑ b : Fin n → Bool, lp.single 1 (idx n b) (sign (b i))

private theorem rvec_same (n : ℕ) (i : Fin n) (b : Fin n → Bool) :
    rvec.{u} n i (idx n b) = sign (b i) := by
  classical
  rw [rvec, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single b]
  · exact lp.single_apply_self ..
  · intro c hc hcb
    exact lp.single_apply_ne 1 _ _ (fun h => hcb ((idx_injective n) h.symm))
  · simp

private theorem rvec_different {n m : ℕ} (h : n ≠ m) (i : Fin n) (b : Fin m → Bool) :
    rvec.{u} n i (idx m b) = 0 := by
  rw [rvec, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun c _ => lp.single_apply_ne 1 _ _ ?_
  exact fun he => h (congrArg (fun z : SignIndex.{u} => z.down.1) he.symm)

private theorem coeff_rvec_same (n : ℕ) (i j : Fin n) :
    coeff n j (rvec.{u} n i) = if j = i then 1 else 0 := by
  classical
  simp only [coeff, smul_apply, sum_apply, smul_eq_mul]
  simp_rw [show ∀ b, ev n b (rvec.{u} n i) = sign (b i) from rvec_same n i]
  rw [sign_correlation]
  split_ifs with h
  · simp
  · simp

private theorem coeff_rvec_different {n m : ℕ} (h : n ≠ m) (i : Fin n) (j : Fin m) :
    coeff m j (rvec.{u} n i) = 0 := by
  simp only [coeff, smul_apply, sum_apply, smul_eq_mul]
  simp_rw [show ∀ b, ev m b (rvec.{u} n i) = 0 from rvec_different h i]
  simp

private noncomputable def rx (n : ℕ) (i : Fin n) : SignX.{u} := by
  classical
  refine ⟨rvec n i, ?_⟩
  simp only [signSubspace, Submodule.mem_iInf, LinearMap.mem_ker]
  intro m b
  change remainder m b (rvec n i) = 0
  simp only [remainder, sub_apply, sum_apply,
    smul_apply, smul_eq_mul, sub_eq_zero]
  by_cases h : n = m
  · subst m
    simp [show ev n b (rvec.{u} n i) = sign (b i) from rvec_same n i b, coeff_rvec_same, mul_ite]
  · simp [show ev m b (rvec.{u} n i) = 0 from rvec_different h i b, coeff_rvec_different h]

private theorem sum_block_norm_le (x : SignY.{u}) (n : ℕ) :
    (∑ b : Fin n → Bool, ‖x (idx n b)‖) ≤ ‖x‖ := by
  classical
  let e : (Fin n → Bool) ↪ SignIndex.{u} := ⟨idx n, idx_injective n⟩
  have h := lp.sum_rpow_le_norm_rpow (p := 1) (by norm_num) x (Finset.univ.map e)
  simpa [e] using h

theorem sign_coeff_bound (x : SignX.{u}) (n : ℕ) :
    (2 : ℝ)^n * (∑ i, ‖coeff n i x.val‖) ≤ 10 * Real.sqrt n * ‖x‖ := by
  have h := complex_sign_sum_coeff_bound (fun i => coeff n i x.val)
  simp_rw [complexSign_coeff] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_block_norm_le x.val n) (by positivity))

end MO461210

namespace MO461210
open OMA.S_mo_461210
open scoped ENNReal TensorProduct
universe v

private theorem scalar_right_module {A X : Type v} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (χ : A →ₙₐ[ℂ] ℂ) (hχ : ∀ a, ‖χ a‖ ≤ ‖a‖) :
    IsRightBanachModule (fun (x : X) a => χ a • x) := by
  refine ⟨fun x y a => smul_add .., fun x a b => ?_, fun c x a => ?_, fun c x a => ?_,
    fun x a b => ?_, fun x a => ?_⟩
  · simp only [map_add, add_smul]
  · exact smul_comm _ _ _
  · simp only [map_smul, smul_eq_mul, ← mul_smul]
  · simp only [map_mul, smul_smul, mul_comm]
  · rw [norm_smul, mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_right (hχ a) (norm_nonneg _)

private noncomputable def signInclusion : SignX.{v} →L[ℂ] SignY.{v} := signSubspace.subtypeL

private theorem rvec_decompose (n : ℕ) (i : Fin n) :
    rvec.{v} n i = ∑ b : Fin n → Bool, sign (b i) • lp.single 1 (idx n b) (1 : ℂ) := by
  apply Finset.sum_congr rfl
  intro b _
  rw [← lp.single_smul, smul_eq_mul, mul_one]

private theorem sign_tensor_upper {A F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (act : SignY.{v} → A → SignY.{v}) (actF : A → F → F) (n : ℕ) (g : Fin n → F)
    (hg : ∀ b : Fin n → Bool, ‖∑ i, sign (b i) • g i‖ ≤ 1) :
    modProjTensorNorm act actF (∑ i, rvec.{v} n i ⊗ₜ[ℂ] g i) ≤ (2 : ℝ)^n := by
  classical
  let e := (Fintype.equivFin (Fin n → Bool)).symm
  let v (b : Fin n → Bool) : SignY.{v} := lp.single 1 (idx n b) (1 : ℂ)
  let w (b : Fin n → Bool) : F := ∑ i, sign (b i) • g i
  have heq : (∑ i, rvec.{v} n i ⊗ₜ[ℂ] g i) = ∑ b, v b ⊗ₜ[ℂ] w b := by
    simp_rw [rvec_decompose, TensorProduct.sum_tmul, w, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    exact Finset.sum_comm
  refine (modProjTensorNorm_le _ 0 (Submodule.zero_mem _)).trans ?_
  rw [sub_zero, heq]
  have hp := projCrossNorm_le (∑ b, v b ⊗ₜ[ℂ] w b) (Fintype.card (Fin n → Bool)) (v ∘ e) (w ∘ e)
    (by simpa only [Function.comp_apply] using (e.sum_comp fun b => v b ⊗ₜ[ℂ] w b).symm)
  refine hp.trans ?_
  have h (b : Fin n → Bool) : ‖v b‖ * ‖w b‖ ≤ 1 := by
    simpa only [v, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one, one_mul] using hg b
  calc
    _ ≤ ∑ _ : Fin (Fintype.card (Fin n → Bool)), (1 : ℝ) := Finset.sum_le_sum fun i _ => h (e i)
    _ = _ := by simp

/-- A single scalar-action embedding witnesses failure of strict flatness whenever it detects
arbitrarily large families of mutually disjoint unit-norm sign combinations. -/
theorem not_strictlyFlat_of_sign_patterns {A F : Type v} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F)
    (χ : A →ₙₐ[ℂ] ℂ) (hχ : ∀ a, ‖χ a‖ ≤ ‖a‖)
    (hpattern : ∀ n, ∃ (g : Fin n → F) (l : Fin n → F →L[ℂ] ℂ), (∀ i, ‖l i‖ ≤ 1) ∧
      (∀ i a z, l i (actF a z) = χ a * l i z) ∧
      (∀ i j, l i (g j) = if i = j then 1 else 0) ∧
      ∀ b : Fin n → Bool, ‖∑ i, sign (b i) • g i‖ ≤ 1) : ¬ IsStrictlyFlat actF := by
  classical
  intro hflat
  let actX (x : SignX.{v}) (a : A) := χ a • x
  let actY (y : SignY.{v}) (a : A) := χ a • y
  let TX := tensorModel actX actF
  let TY := tensorModel actY actF
  let := TX.group
  let := TX.space
  let := TY.group
  let := TY.space
  have hξ : IsRightModuleMorphism actX actY signInclusion := by
    intro x a
    exact map_smul signInclusion (χ a) x
  obtain ⟨op, c, hop, hc, hbound⟩ := hflat _ actX (scalar_right_module χ hχ) _ actY
    (scalar_right_module χ hχ) signInclusion hξ (fun _ _ => rfl)
    _ TX.inclusion TX.correct _ TY.inclusion TY.correct
  have hall (n : ℕ) (hn : 0 < n) : c * n ≤ 10 * Real.sqrt n := by
    obtain ⟨g, l, hl, hlau, hδ, hg⟩ := hpattern n
    let B : SignX.{v} →ₗ[ℂ] F →ₗ[ℂ] ℂ := (2 : ℂ)^n • ∑ i,
      ((coeff n i).comp signInclusion).toLinearMap.smulRight (l i).toLinearMap
    have hB (x : SignX.{v}) (z : F) : B x z = (2 : ℂ)^n * ∑ i, coeff n i x.val * l i z := by
      simp [B, LinearMap.sum_apply, LinearMap.smulRight_apply, smul_eq_mul, signInclusion]
    have hBn (x : SignX.{v}) (z : F) : ‖B x z‖ ≤ (10 * Real.sqrt n) * (‖x‖ * ‖z‖) := by
      rw [hB, norm_mul, norm_pow]
      norm_num only [Complex.norm_ofNat]
      have h₂ : ‖∑ i, coeff n i x.val * l i z‖ ≤ (∑ i, ‖coeff n i x.val‖) * ‖z‖ := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        have h₃ := (l i).le_opNorm z
        have h₄ : ‖l i‖ * ‖z‖ ≤ ‖z‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hl i) (norm_nonneg z)
        exact mul_le_mul_of_nonneg_left (h₃.trans h₄) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans <| by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (sign_coeff_bound x n) (norm_nonneg z)
    have hBbal (x : SignX.{v}) (a : A) (z : F) : B (actX x a) z = B x (actF a z) := by
      rw [hB, hB]
      suffices he : (∑ i, coeff n i (actX x a).val * l i z) =
          ∑ i, coeff n i x.val * l i (actF a z) by rw [he]
      refine Finset.sum_congr rfl fun i _ => ?_
      change coeff n i (χ a • x.val) * l i z = _
      rw [map_smul, hlau, smul_eq_mul]
      ring
    let t : TensorProduct ℂ SignX.{v} F := ∑ i, rx n i ⊗ₜ[ℂ] g i
    have ht : TensorProduct.lift B t = (2 : ℂ)^n * n := by
      simp only [t, map_sum, TensorProduct.lift.tmul, hB, ← Finset.mul_sum]
      congr 1
      have hx (i j : Fin n) : coeff n j (rx n i).val = if j = i then 1 else 0 := coeff_rvec_same n i j
      simp only [hδ, mul_ite, mul_one, mul_zero]
      calc
        _ = ∑ _ : Fin n, (1 : ℂ) := Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
          simpa using hx i i
        _ = _ := by simp
    have hlow := norm_lift_le_modProjTensorNorm B (show 0 < 10 * Real.sqrt n by positivity) hBn hBbal t
    rw [ht, norm_mul, norm_pow, ← TX.correct.2.2] at hlow
    norm_num only [Complex.norm_ofNat, Complex.norm_natCast] at hlow
    have hu : ‖op (TX.inclusion t)‖ ≤ (2 : ℝ)^n := by
      have h := sign_tensor_upper actY actF n g hg
      rw [← TY.correct.2.2] at h
      have heq : op (TX.inclusion t) = TY.inclusion (∑ i, rvec n i ⊗ₜ[ℂ] g i) := by
        simp only [t, map_sum, hop]
        rfl
      simpa only [heq] using h
    have hc' := (hbound (TX.inclusion t)).trans hu
    have hmul := mul_le_mul_of_nonneg_left hlow hc.le
    have hmul' := mul_le_mul_of_nonneg_left hc' (show 0 ≤ 10 * Real.sqrt n by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ)^n by positivity)
    nlinarith only [hmul, hmul']
  obtain ⟨n, hn⟩ := exists_nat_gt ((10 / c)^2)
  have hn' : 0 < n := by exact_mod_cast (sq_nonneg (10 / c)).trans_lt hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn')
  have h := hall n hn'
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  have hM : c * Real.sqrt n * Real.sqrt n ≤ 10 * Real.sqrt n := by
    rwa [mul_assoc, ← sq, hsq]
  have ht := le_of_mul_le_mul_right hM hs
  have ht' : Real.sqrt n ≤ 10 / c := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using ht)
  nlinarith only [hn, hsq, ht', mul_nonneg (sub_nonneg.mpr ht')
    (show 0 ≤ 10 / c + Real.sqrt n by positivity)]

end MO461210

namespace OMA.S_mo_461210

open MeasureTheory Filter OnePoint
open scoped ENNReal Topology ZeroAtInfty BoundedContinuousFunction

section Unitization
variable {S : Type u} [TopologicalSpace S] [T2Space S]

private noncomputable def extension (a : C₀(S, ℂ)) : C(OnePoint S, ℂ) :=
  OnePoint.continuousMapMk a.toContinuousMap 0 (by
    simpa only [coclosedCompact_eq_cocompact, ZeroAtInftyContinuousMap.coe_toContinuousMap]
      using zero_at_infty a)

@[simp] private theorem extension_infty (a : C₀(S, ℂ)) : extension a ∞ = 0 := rfl
@[simp] private theorem extension_coe (a : C₀(S, ℂ)) (s : S) :
    extension a (s : OnePoint S) = a s := rfl

private noncomputable def evalCharacter (p : OnePoint S) : C₀(S, ℂ) →ₙₐ[ℂ] ℂ where
  toFun a := extension a p
  map_zero' := by cases p using OnePoint.rec <;> simp
  map_add' a b := by cases p using OnePoint.rec <;> simp
  map_mul' a b := by cases p using OnePoint.rec <;> simp
  map_smul' c a := by cases p using OnePoint.rec <;> simp

private theorem norm_evalCharacter_le (p : OnePoint S) (a : C₀(S, ℂ)) :
    ‖evalCharacter p a‖ ≤ ‖a‖ := by
  cases p using OnePoint.rec with
  | infty => simp [evalCharacter]
  | coe s => exact BoundedContinuousFunction.norm_coe_le_norm a.toBCF s

private noncomputable def zeroRestriction (h : C(OnePoint S, ℂ)) : C₀(S, ℂ) :=
  ⟨⟨fun s => h (s : OnePoint S) - h ∞,
      (h.continuous.comp OnePoint.continuous_coe).sub continuous_const⟩, by
    have ht := (OnePoint.continuous_iff h).mp h.continuous |>.1
    have ht' := ht.sub (tendsto_const_nhds (x := h ∞) (f := coclosedCompact S))
    simpa only [coclosedCompact_eq_cocompact, sub_self] using ht'⟩

@[simp] private theorem zeroRestriction_apply (h : C(OnePoint S, ℂ)) (s : S) :
    zeroRestriction h s = h (s : OnePoint S) - h ∞ := rfl

private theorem norm_zeroRestriction_le (h : C(OnePoint S, ℂ)) : ‖zeroRestriction h‖ ≤ 2 * ‖h‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
  change ‖zeroRestriction h s‖ ≤ _
  rw [zeroRestriction_apply, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _))

private theorem zeroRestriction_mul_extension (a : C₀(S, ℂ)) (h : C(OnePoint S, ℂ)) :
    zeroRestriction (extension a * h) = a * zeroRestriction h + h ∞ • a := by
  ext s
  simp
  ring

private theorem zeroRestriction_extension (a : C₀(S, ℂ)) : zeroRestriction (extension a) = a := by
  ext s
  simp

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private noncomputable def fullAct (act : X → C₀(S, ℂ) → X) (x : X) (h : C(OnePoint S, ℂ)) : X :=
  act x (zeroRestriction h) + h ∞ • x

private theorem norm_fullAct_le {act : X → C₀(S, ℂ) → X} (hact : IsRightBanachModule act)
    (x : X) (h : C(OnePoint S, ℂ)) : ‖fullAct act x h‖ ≤ (3 * ‖h‖) * ‖x‖ := by
  have hb := hact.2.2.2.2.2 x (zeroRestriction h)
  have hc : ‖h ∞‖ ≤ ‖h‖ := ContinuousMap.norm_coe_le_norm _ _
  calc
    _ ≤ ‖act x (zeroRestriction h)‖ + ‖h ∞ • x‖ := norm_add_le ..
    _ ≤ ‖x‖ * (2 * ‖h‖) + ‖h‖ * ‖x‖ := by
      rw [norm_smul]
      exact add_le_add (hb.trans (mul_le_mul_of_nonneg_left (norm_zeroRestriction_le h) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    _ = _ := by ring

private noncomputable def fullActBilinear {act : X → C₀(S, ℂ) → X} (hact : IsRightBanachModule act) :
    X →ₗ[ℂ] C(OnePoint S, ℂ) →ₗ[ℂ] X :=
  LinearMap.mk₂ ℂ (fullAct act)
    (fun x y h => by simp [fullAct, hact.1, smul_add, add_add_add_comm])
    (fun c x h => by simp [fullAct, hact.2.2.1, smul_add, smul_comm (h ∞) c])
    (fun x h k => by
      have hz : zeroRestriction (h + k) = zeroRestriction h + zeroRestriction k := by
        ext s
        simp
        ring
      simp [fullAct, hz, hact.2.1, add_smul, add_add_add_comm])
    (fun c x h => by
      have hz : zeroRestriction (c • h) = c • zeroRestriction h := by
        ext s
        simp [mul_sub]
      simp [fullAct, hz, hact.2.2.2.1, smul_add, smul_smul, smul_eq_mul])

private theorem fullAct_mul_extension {act : X → C₀(S, ℂ) → X} (hact : IsRightBanachModule act)
    (x : X) (a : C₀(S, ℂ)) (h : C(OnePoint S, ℂ)) :
    fullAct act (act x a) h = fullAct act x (extension a * h) := by
  simp [fullAct, zeroRestriction_mul_extension, hact.2.1, hact.2.2.2.1, hact.2.2.2.2.1]

private theorem fullAct_morphism {actX : X → C₀(S, ℂ) → X} {actY : Y → C₀(S, ℂ) → Y}
    (ξ : X →L[ℂ] Y) (hξ : IsRightModuleMorphism actX actY ξ) (x : X) (h : C(OnePoint S, ℂ)) :
    ξ (fullAct actX x h) = fullAct actY (ξ x) h := by
  simp [fullAct, map_add, _root_.map_smul, hξ x (zeroRestriction h)]

end Unitization
end OMA.S_mo_461210

namespace OMA.S_mo_461210
open MeasureTheory
open scoped ENNReal ZeroAtInfty
/-- Disjoint open neighborhoods with arbitrarily many measurable germs transfer to a cluster
point of their centers. The tail condition allows the witness families to have growing sizes. -/
theorem hasMultiplicityAtLeast_of_cluster {S : Type u} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure S) (s : S)
    (x : ℕ → S) (U : ℕ → Set S) (hU : ∀ n, IsOpen (U n)) (hxU : ∀ n, x n ∈ U n)
    (hd : Pairwise (fun n m => Disjoint (U n) (U m)))
    (hx : ∀ V, IsOpen V → s ∈ V → ∀ k : ℕ, ∃ n ≥ k, x n ∈ V)
    (hM : ∀ n, HasMultiplicityAtLeast μ (x n) n) (k : ℕ) :
    HasMultiplicityAtLeast μ s k := by
  classical
  choose E hE hEd hEp using hM
  let G (i : Fin k) : Set S := ⋃ n : ℕ, ⋃ h : i.val < n, E n ⟨i.val, h⟩ ∩ U n
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun h =>
      (hE n ⟨i.val, h⟩).inter (hU n).measurableSet
  · intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    simp only [G, Set.mem_iUnion, Set.mem_inter_iff] at hyi hyj
    obtain ⟨n, hn, hen, hun⟩ := hyi
    obtain ⟨m, hm, hem, hum⟩ := hyj
    by_cases hnm : n = m
    · subst m
      have hne : (⟨i.val, hn⟩ : Fin n) ≠ ⟨j.val, hm⟩ := fun h => hij (Fin.ext (congrArg (fun z : Fin n => z.val) h))
      exact Set.disjoint_left.mp (hEd n hne) hen hem
    · exact Set.disjoint_left.mp (hd hnm) hun hum
  · intro i V hV hsV
    obtain ⟨n, hn, hxn⟩ := hx V hV hsV k
    have hin : i.val < n := i.isLt.trans_le hn
    have hp := hEp n ⟨i.val, hin⟩ (U n ∩ V) ((hU n).inter hV) ⟨hxU n, hxn⟩
    refine hp.trans_le (measure_mono fun y hy => ?_)
    refine ⟨?_, hy.2.2⟩
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hin, hy.1, hy.2.1⟩⟩

theorem essentialMultiplicity_eq_top_of_cluster {S : Type u} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure S) (s : S)
    (x : ℕ → S) (U : ℕ → Set S) (hU : ∀ n, IsOpen (U n)) (hxU : ∀ n, x n ∈ U n)
    (hd : Pairwise (fun n m => Disjoint (U n) (U m)))
    (hx : ∀ V, IsOpen V → s ∈ V → ∀ k : ℕ, ∃ n ≥ k, x n ∈ V)
    (hM : ∀ n, HasMultiplicityAtLeast μ (x n) n) : essentialMultiplicity μ s = ⊤ := by
  apply ENat.eq_top_iff_forall_ge.mpr
  intro k
  exact le_sSup ⟨k, rfl, hasMultiplicityAtLeast_of_cluster μ s x U hU hxU hd hx hM k⟩

private theorem hasMultiplicityAtLeast_mono {S : Type u} [TopologicalSpace S]
    [MeasurableSpace S] {μ : Measure S} {s : S} {m n : ℕ} (hmn : m ≤ n)
    (h : HasMultiplicityAtLeast μ s n) : HasMultiplicityAtLeast μ s m := by
  obtain ⟨E, hE, hEd, hEp⟩ := h
  refine ⟨E ∘ Fin.castLE hmn, fun i => hE _, fun i j hij => ?_, fun i => hEp _⟩
  exact hEd (fun h => hij (Fin.ext (congrArg (fun z : Fin n => z.val) h)))

/-- Finite local essential multiplicity on a compact Hausdorff base has a uniform bound. -/
theorem exists_uniform_essentialMultiplicity_bound {S : Type u} [TopologicalSpace S]
    [T2Space S] [CompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure S)
    (hm : ∀ s, essentialMultiplicity μ s < ⊤) :
    ∃ n : ℕ, ∀ s, essentialMultiplicity μ s ≤ n := by
  classical
  by_contra! hn
  let P (n : ℕ) : Set S := {s | HasMultiplicityAtLeast μ s n}
  have hPmono : Antitone P := fun _ _ h _ hs => hasMultiplicityAtLeast_mono h hs
  have hPne (n : ℕ) : (P n).Nonempty := by
    obtain ⟨s, hs⟩ := hn n
    by_contra hne
    have hbound : essentialMultiplicity μ s ≤ n := by
      refine sSup_le ?_
      rintro _ ⟨m, rfl, h⟩
      by_contra! hnm
      exact hne ⟨s, hPmono (by exact_mod_cast hnm.le : n ≤ m) h⟩
    exact hs.not_ge hbound
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => closure (P n)) (fun n => closure_mono (hPmono (Nat.le_succ n)))
    (fun n => (hPne n).mono subset_closure) isClosed_closure.isCompact (fun _ => isClosed_closure)
  have hpcl (n : ℕ) : p ∈ closure (P n) := Set.mem_iInter.mp hp n
  obtain ⟨k, hk⟩ := ENat.exists_nat_gt (ne_of_lt (hm p))
  have hpk {n : ℕ} (h : k ≤ n) : p ∉ P n := by
    intro hn
    have hb : (n : ℕ∞) ≤ essentialMultiplicity μ p := le_sSup ⟨n, rfl, hn⟩
    exact hk.not_ge ((by exact_mod_cast h : (k : ℕ∞) ≤ n).trans hb)
  let N := {W : Set S // IsOpen W ∧ p ∈ W}
  have hstep (n : ℕ) (W : N) : ∃ (W' : N) (U : Set S) (q : S),
      (W' : Set S) ⊆ W ∧ IsOpen U ∧ U ⊆ W ∧ Disjoint U (W' : Set S) ∧
        q ∈ U ∧ q ∈ P n := by
    obtain ⟨q, hqW, hqP⟩ := mem_closure_iff.mp (hpcl (k + n)) W W.2.1 W.2.2
    have hqp : q ≠ p := fun h => hpk (Nat.le_add_right k n) (h ▸ hqP)
    obtain ⟨U, V, hU, hV, hqU, hpV, hd⟩ := t2_separation hqp
    refine ⟨⟨V ∩ W, hV.inter W.2.1, hpV, W.2.2⟩, U ∩ W, q,
      Set.inter_subset_right, hU.inter W.2.1, Set.inter_subset_right, ?_, ⟨hqU, hqW⟩, ?_⟩
    · exact hd.mono Set.inter_subset_left Set.inter_subset_left
    · exact hPmono (Nat.le_add_left n k) hqP
  choose Wnext Unext qnext hs using hstep
  let W : ℕ → N := Nat.rec ⟨Set.univ, isOpen_univ, Set.mem_univ p⟩ (fun n W => Wnext n W)
  let U (n : ℕ) := Unext n (W n)
  let q (n : ℕ) := qnext n (W n)
  have hW : Antitone (fun n : ℕ => (W n).val) := by
    apply antitone_nat_of_succ_le
    intro n
    exact (hs n (W n)).1
  have hUno (n : ℕ) : IsOpen (U n) := (hs n (W n)).2.1
  have hqU (n : ℕ) : q n ∈ U n := (hs n (W n)).2.2.2.2.1
  have hqP (n : ℕ) : q n ∈ P n := (hs n (W n)).2.2.2.2.2
  have hUd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    have hlt {i j : ℕ} (h : i < j) : Disjoint (U i) (U j) :=
      ((hs i (W i)).2.2.2.1).mono_right (((hs j (W j)).2.2.1).trans (hW h))
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hlt hij
    · exact (hlt hji).symm
  let Q (n : ℕ) : Set S := {s | ∃ j ≥ n, q j = s}
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => closure (Q n)) (fun n => closure_mono (by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j, (Nat.le_succ n).trans hj, rfl⟩))
    (fun n => ((show (Q n).Nonempty from ⟨q n, n, le_rfl, rfl⟩)).mono subset_closure)
    isClosed_closure.isCompact (fun _ => isClosed_closure)
  have hz' (V : Set S) (hV : IsOpen V) (hzV : z ∈ V) (n : ℕ) : ∃ j ≥ n, q j ∈ V := by
    have h := Set.mem_iInter.mp hz n
    obtain ⟨_, hV, j, hj, rfl⟩ := mem_closure_iff.mp h V hV hzV
    exact ⟨j, hj, hV⟩
  exact (hm z).ne (essentialMultiplicity_eq_top_of_cluster μ z q U hUno hqU hUd hz' hqP)

section OnePoint
open OnePoint

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [MeasurableSpace S] [BorelSpace S]

local instance : MeasurableSpace (OnePoint S) := borel _
local instance : BorelSpace (OnePoint S) := ⟨rfl⟩

omit [T2Space S] [LocallyCompactSpace S] in
private theorem coe_measurableEmbedding : MeasurableEmbedding ((↑) : S → OnePoint S) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding

omit [T2Space S] [LocallyCompactSpace S] in
private theorem hasMultiplicityAtLeast_map_coe (μ : Measure S) (s : S) (n : ℕ) :
    HasMultiplicityAtLeast (μ.map ((↑) : S → OnePoint S)) (s : OnePoint S) n ↔
      HasMultiplicityAtLeast μ s n := by
  constructor
  · rintro ⟨E, hE, hEd, hEp⟩
    refine ⟨fun i => ((↑) : S → OnePoint S) ⁻¹' E i,
      fun i => (hE i).preimage coe_measurableEmbedding.measurable,
      fun i j hij => (hEd hij).preimage _, ?_⟩
    intro i U hU hs
    have h := hEp i (((↑) : S → OnePoint S) '' U) (OnePoint.isOpen_image_coe.mpr hU)
      (Set.mem_image_of_mem _ hs)
    rwa [coe_measurableEmbedding.map_apply, Set.preimage_inter,
      Set.preimage_image_eq _ OnePoint.coe_injective] at h
  · rintro ⟨E, hE, hEd, hEp⟩
    refine ⟨fun i => ((↑) : S → OnePoint S) '' E i,
      fun i => coe_measurableEmbedding.measurableSet_image.mpr (hE i), ?_, ?_⟩
    · intro i j hij
      exact Set.disjoint_image_of_injective OnePoint.coe_injective (hEd hij)
    · intro i U hU hs
      rw [coe_measurableEmbedding.map_apply, Set.preimage_inter,
        Set.preimage_image_eq _ OnePoint.coe_injective]
      exact hEp i _ (hU.preimage OnePoint.continuous_coe) hs

omit [LocallyCompactSpace S] in
private theorem hasMultiplicityAtLeast_map_infty (μ : Measure S) (n : ℕ) :
    HasMultiplicityAtLeast (μ.map ((↑) : S → OnePoint S)) ∞ n ↔
      HasInftyMultiplicityAtLeast μ n := by
  constructor
  · rintro ⟨E, hE, hEd, hEp⟩
    refine ⟨fun i => ((↑) : S → OnePoint S) ⁻¹' E i,
      fun i => (hE i).preimage coe_measurableEmbedding.measurable,
      fun i j hij => (hEd hij).preimage _, ?_⟩
    intro i K hK
    have h := hEp i (((↑) : S → OnePoint S) '' K)ᶜ
      (OnePoint.isOpen_compl_image_coe.mpr ⟨hK.isClosed, hK⟩) OnePoint.infty_notMem_image_coe
    rwa [coe_measurableEmbedding.map_apply, Set.preimage_inter, Set.preimage_compl,
      Set.preimage_image_eq _ OnePoint.coe_injective] at h
  · rintro ⟨E, hE, hEd, hEp⟩
    refine ⟨fun i => ((↑) : S → OnePoint S) '' E i,
      fun i => coe_measurableEmbedding.measurableSet_image.mpr (hE i), ?_, ?_⟩
    · intro i j hij
      exact Set.disjoint_image_of_injective OnePoint.coe_injective (hEd hij)
    · intro i U hU hs
      have hK := (OnePoint.isOpen_iff_of_mem hs).mp hU |>.2
      rw [coe_measurableEmbedding.map_apply, Set.preimage_inter,
        Set.preimage_image_eq _ OnePoint.coe_injective]
      simpa only [Set.sdiff_eq, compl_compl] using hEp i _ hK

theorem exists_uniform_bound_with_infty (μ : Measure S)
    (hs : ∀ s, essentialMultiplicity μ s < ⊤) (hi : essentialMultiplicityAtInfty μ < ⊤) :
    ∃ n : ℕ, (∀ s, essentialMultiplicity μ s ≤ n) ∧ essentialMultiplicityAtInfty μ ≤ n := by
  let ν := μ.map ((↑) : S → OnePoint S)
  have h₁ (s : S) : essentialMultiplicity ν (s : OnePoint S) = essentialMultiplicity μ s := by
    simp only [essentialMultiplicity, ν, hasMultiplicityAtLeast_map_coe]
  have h₂ : essentialMultiplicity ν ∞ = essentialMultiplicityAtInfty μ := by
    simp only [essentialMultiplicity, essentialMultiplicityAtInfty, ν, hasMultiplicityAtLeast_map_infty]
  have h (p : OnePoint S) : essentialMultiplicity ν p < ⊤ := by
    cases p using OnePoint.rec with
    | infty => simpa only [h₂] using hi
    | coe s => simpa only [h₁] using hs s
  obtain ⟨n, hn⟩ := exists_uniform_essentialMultiplicity_bound ν h
  exact ⟨n, fun s => h₁ s ▸ hn (s : OnePoint S), h₂ ▸ hn ∞⟩

end OnePoint

theorem support_overlap_bound {S : Type u} {ι : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [Fintype ι] (μ : Measure S)
    (E : ι → Set S) (hE : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j))) (N : ℕ)
    (hN : ∀ s, essentialMultiplicity μ s ≤ N) (s : S) :
    Nat.card {i // s ∈ (μ.restrict (E i)).support} ≤ N := by
  classical
  let I := {i // s ∈ (μ.restrict (E i)).support}
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hM : HasMultiplicityAtLeast μ s (Fintype.card I) := by
    refine ⟨fun i => E (e i).val, fun i => hE _, fun i j hij => ?_, fun i U hU hs => ?_⟩
    · exact hdisj fun h => hij (e.injective (Subtype.ext h))
    · have hh := (e i).property
      rw [Measure.support_eq_forall_isOpen] at hh
      have h := hh U hs hU
      simpa [Measure.restrict_apply hU.measurableSet, Set.inter_comm] using h
  have h := (le_sSup ⟨_, rfl, hM⟩ : (Fintype.card I : ℕ∞) ≤ essentialMultiplicity μ s).trans (hN s)
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast h

theorem restrict_supported_ae {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] (E : Set S) :
    ∀ᵐ s ∂μ, s ∈ E → s ∈ (μ.restrict E).support := by
  have hz := (μ.restrict E).measure_compl_support_of_innerRegular
  rw [Measure.restrict_apply (μ.restrict E).isOpen_compl_support.measurableSet] at hz
  rw [ae_iff]
  convert hz using 2
  ext s
  simp only [Set.mem_ofPred_eq, Classical.not_imp, Set.mem_inter_iff, Set.mem_compl_iff, and_comm]

end OMA.S_mo_461210

open MeasureTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace MO461210

variable {S T : Type*} [MeasurableSpace S] [TopologicalSpace S] [TopologicalSpace T] [BorelSpace S]

omit [TopologicalSpace S] [BorelSpace S] in
private theorem ae_norm_le_lp_top (μ : Measure S) (g : Lp ℂ ∞ μ) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ := by
  have h := enorm_ae_le_eLpNormEssSup g μ
  rw [← eLpNorm_exponent_top, ← Lp.enorm_def] at h
  exact h.mono fun x hx => by simpa only [toReal_enorm] using ENNReal.toReal_mono (by simp) hx

omit [TopologicalSpace S] [BorelSpace S] in
private theorem exists_ultralimit_lp_top {μ : Measure S} (l : Ultrafilter S)
    (hlae : (l : Filter S) ≤ ae μ) (g : Lp ℂ ∞ μ) :
    ∃ z : ℂ, ‖z‖ ≤ ‖g‖ ∧ Tendsto g (l : Filter S) (𝓝 z) := by
  have hb : Metric.closedBall (0 : ℂ) ‖g‖ ∈ l.map g := by
    have h := hlae (ae_norm_le_lp_top μ g)
    change g ⁻¹' Metric.closedBall 0 ‖g‖ ∈ (l : Filter S)
    simpa only [preimage, Metric.mem_closedBall, dist_zero_right] using h
  obtain ⟨z, hz, hzl⟩ := (isCompact_closedBall (0 : ℂ) ‖g‖).ultrafilter_le_nhds' (l.map g) hb
  exact ⟨z, by simpa using hz, hzl⟩

/-- Evaluation through an ultrafilter concentrated in a measurable set and tending to a chosen
point on the base gives a norm-one functional with the expected module character. -/
theorem lp_top_eigenfunctional (μ : Measure S) [IsFiniteMeasure μ]
    (j : S → T) (p : T) (E : Set S) (hE : MeasurableSet E)
    (hp : ∀ U ∈ 𝓝 p, 0 < μ (E ∩ j ⁻¹' U)) :
    ∃ L : Lp ℂ ∞ μ →L[ℂ] ℂ, ‖L‖ ≤ 1 ∧
      L (indicatorConstLp ∞ hE (measure_ne_top μ E) (1 : ℂ)) = 1 ∧
      (∀ (D : Set S) (hD : MeasurableSet D), Disjoint E D →
        L (indicatorConstLp ∞ hD (measure_ne_top μ D) (1 : ℂ)) = 0) ∧
      (∀ (g : Lp ℂ ∞ μ) (z : ℂ) (r : ℝ),
        (∀ᵐ x ∂μ.restrict E, ‖g x - z‖ ≤ r) → ‖L g - z‖ ≤ r) ∧
      ∀ (a : T →ᵇ ℂ) (b : S →ᵇ ℂ), (∀ s, b s = a (j s)) → ∀ g : Lp ℂ ∞ μ,
        L ((BoundedContinuousFunction.memLp_top (μ := μ) b).toLp b • g) = a p * L g := by
  let r := μ.restrict E
  have hr (U : Set T) (hU : U ∈ 𝓝 p) : 0 < r (j ⁻¹' U) := by
    rw [Measure.restrict_apply' hE, Set.inter_comm]
    exact hp U hU
  have hn : (ae r ⊓ Filter.comap j (𝓝 p)).NeBot := by
    refine Filter.inf_neBot_iff.mpr fun A hA B hB => ?_
    obtain ⟨U, hU, hUB⟩ := Filter.mem_comap.mp hB
    have hU' : 0 < r (j ⁻¹' U ∩ A) := by
      rw [measure_inter_conull hA]
      exact hr U hU
    have he : (j ⁻¹' U ∩ A).Nonempty := MeasureTheory.nonempty_of_measure_ne_zero hU'.ne'
    exact he.mono fun s hs => ⟨hs.2, hUB hs.1⟩
  let : (ae r ⊓ Filter.comap j (𝓝 p)).NeBot := hn
  let l := Ultrafilter.of (ae r ⊓ Filter.comap j (𝓝 p))
  have hl : (l : Filter S) ≤ ae r ⊓ Filter.comap j (𝓝 p) := Ultrafilter.of_le _
  have hlae : (l : Filter S) ≤ ae μ := hl.trans (inf_le_left.trans ae_restrict_le)
  have hlt : Tendsto j (l : Filter S) (𝓝 p) := map_le_iff_le_comap.mpr (hl.trans inf_le_right)
  have hlE : ∀ᶠ s in (l : Filter S), s ∈ E := (hl.trans inf_le_left) (ae_restrict_mem hE)
  choose lim hlimn hlim using exists_ultralimit_lp_top l hlae
  let lin : Lp ℂ ∞ μ →ₗ[ℂ] ℂ :=
    { toFun := lim
      map_add' := fun x y => tendsto_nhds_unique (hlim (x + y))
        ((hlim x).add (hlim y) |>.congr' ((Lp.coeFn_add x y).filter_mono hlae).symm)
      map_smul' := fun a g => tendsto_nhds_unique (hlim (a • g))
        ((hlim g).const_smul a |>.congr' ((Lp.coeFn_smul a g).filter_mono hlae).symm) }
  let L := lin.mkContinuous 1 fun g => by simpa [lin] using hlimn g
  refine ⟨L, LinearMap.mkContinuous_norm_le _ (by positivity) _, ?_, ?_, ?_, ?_⟩
  · apply tendsto_nhds_unique (hlim _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlE, (indicatorConstLp_coeFn_mem (p := ∞) (hs := hE)
      (hμs := measure_ne_top μ E) (c := (1 : ℂ))).filter_mono hlae] with s hs h
    exact (h hs).symm
  · intro D hD hd
    apply tendsto_nhds_unique (hlim _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlE, (indicatorConstLp_coeFn_notMem (p := ∞) (hs := hD)
      (hμs := measure_ne_top μ D) (c := (1 : ℂ))).filter_mono hlae] with s hs h
    exact (h (fun hs' => Set.disjoint_left.mp hd hs hs')).symm
  · intro g z r hg
    have ht := ((hlim g).sub (tendsto_const_nhds (x := z) (f := (l : Filter S)))).norm
    exact le_of_tendsto ht (hg.filter_mono (hl.trans inf_le_left))
  · intro a b hab g
    let f := (BoundedContinuousFunction.memLp_top (μ := μ) b).toLp b
    have hb : Tendsto f (l : Filter S) (𝓝 (a p)) := by
      have h := (a.continuous.tendsto p).comp hlt
      apply h.congr'
      filter_upwards [(MemLp.coeFn_toLp (BoundedContinuousFunction.memLp_top (μ := μ) b)).filter_mono hlae]
        with s hs
      exact (hs.trans (hab s)).symm
    apply tendsto_nhds_unique (hlim _)
    exact (hb.mul (hlim g)).congr' ((Lp.coeFn_lpSMul f g).filter_mono hlae).symm

end MO461210

namespace MO461210
open MeasureTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

variable {S : Type*} [MeasurableSpace S]

private theorem ae_lp_sum {ι : Type*} (μ : Measure S) (s : Finset ι) (f : ι → Lp ℂ ∞ μ) :
    ((∑ i ∈ s, f i : Lp ℂ ∞ μ) : S → ℂ) =ᵐ[μ] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ ∞ μ
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    refine (Lp.coeFn_add (f i) (∑ j ∈ s, f j)).trans (ih.mono fun x hx => ?_)
    change f i x + (∑ j ∈ s, f j : Lp ℂ ∞ μ) x = f i x + ∑ j ∈ s, f j x
    exact congrArg (f i x + ·) hx

private theorem norm_lp_of_ae_le {μ : Measure S} (f : Lp ℂ ∞ μ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ r) : ‖f‖ ≤ r := by
  rw [Lp.norm_def, eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal hr (eLpNormEssSup_le_of_ae_bound h)

private noncomputable def ind (μ : Measure S) [IsFiniteMeasure μ] {E : Set S} (hE : MeasurableSet E) :
    Lp ℂ ∞ μ := indicatorConstLp ∞ hE (measure_ne_top μ E) 1

private theorem ae_sum_ind {ι : Type*} [Fintype ι] (μ : Measure S) [IsFiniteMeasure μ]
    (E : ι → Set S) (hE : ∀ i, MeasurableSet (E i)) (c : ι → ℂ) :
    ((∑ i, c i • ind μ (hE i) : Lp ℂ ∞ μ) : S → ℂ) =ᵐ[μ]
      fun s => ∑ i, (E i).indicator (fun _ => c i) s := by
  classical
  refine (ae_lp_sum μ Finset.univ _).trans ?_
  have h (i : ι) : ∀ᵐ x ∂μ, (c i • ind μ (hE i) : Lp ℂ ∞ μ) x = (E i).indicator (fun _ => c i) x := by
    filter_upwards [Lp.coeFn_smul (c i) (ind μ (hE i)),
      indicatorConstLp_coeFn (p := ∞) (hs := hE i) (hμs := measure_ne_top μ (E i)) (c := (1 : ℂ))]
      with x hx hi


    rw [hx, Pi.smul_apply, show ind μ (hE i) x = _ from hi]
    by_cases hh : x ∈ E i <;> simp [hh]
  have hh : ∀ᵐ x ∂μ, ∀ i, (c i • ind μ (hE i) : Lp ℂ ∞ μ) x =
      (E i).indicator (fun _ => c i) x := ae_all_iff.mpr h
  exact hh.mono fun x hx => Finset.sum_congr rfl fun i _ => hx i

private theorem norm_sum_ind_le {ι : Type*} [Fintype ι] (μ : Measure S) [IsFiniteMeasure μ]
    (E : ι → Set S) (hE : ∀ i, MeasurableSet (E i)) (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    (c : ι → ℂ) {r : ℝ} (hr : 0 ≤ r) (hc : ∀ i, ‖c i‖ ≤ r) :
    ‖(∑ i, c i • ind μ (hE i) : Lp ℂ ∞ μ)‖ ≤ r := by
  classical
  apply norm_lp_of_ae_le _ hr
  filter_upwards [ae_sum_ind μ E hE c] with x hx
  rw [hx]
  by_cases h : ∃ i, x ∈ E i
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i, Set.indicator_of_mem hi]
    · exact hc i
    · intro j _ hji
      exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.mp (hd hji) hj hi) _
    · simp
  · have ht : (∑ i, (E i).indicator (fun _ => c i) x) = 0 := by
      exact Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun hi => h ⟨i, hi⟩) _
    simpa [ht] using hr

end MO461210

namespace OMA.S_mo_461210
open MeasureTheory Filter OnePoint
open scoped ENNReal ZeroAtInfty BoundedContinuousFunction Topology

section Bridge
variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [MeasurableSpace S] [BorelSpace S]

local instance : MeasurableSpace (OnePoint S) := borel _
local instance : BorelSpace (OnePoint S) := ⟨rfl⟩

private theorem all_multiplicities_of_top {T : Type u} [TopologicalSpace T] [MeasurableSpace T]
    {μ : Measure T} {p : T} (h : essentialMultiplicity μ p = ⊤) (n : ℕ) :
    HasMultiplicityAtLeast μ p n := by
  by_contra hn
  have hb : essentialMultiplicity μ p ≤ (n : ℕ∞) := by
    refine sSup_le ?_
    rintro _ ⟨m, rfl, hm⟩
    by_contra! hb
    exact hn (hasMultiplicityAtLeast_mono (by exact_mod_cast hb.le : n ≤ m) hm)
  exact (not_le_of_gt (ENat.natCast_lt_top n)) (h ▸ hb)

omit [LocallyCompactSpace S] in
private theorem not_flat_of_infinite (μ : Measure S) [IsFiniteMeasure μ]
    (p : OnePoint S) (h : essentialMultiplicity (μ.map ((↑) : S → OnePoint S)) p = ⊤) :
    ¬ IsStrictlyFlat (c0LinftyAction μ) := by
  classical
  apply MO461210.not_strictlyFlat_of_sign_patterns _ (evalCharacter p) (norm_evalCharacter_le p)
  intro n
  obtain ⟨E, hE, hEd, hEp⟩ := all_multiplicities_of_top h n
  let G (i : Fin n) : Set S := ((↑) : S → OnePoint S) ⁻¹' E i
  have hG (i : Fin n) : MeasurableSet (G i) := (hE i).preimage coe_measurableEmbedding.measurable
  have hGd : Pairwise (fun i j => Disjoint (G i) (G j)) := fun i j hij => (hEd hij).preimage _
  have hGp (i : Fin n) (U : Set (OnePoint S)) (hU : U ∈ 𝓝 p) :
      0 < μ (G i ∩ ((↑) : S → OnePoint S) ⁻¹' U) := by
    obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
    have h := hEp i V hV hpV
    rw [coe_measurableEmbedding.map_apply, Set.preimage_inter] at h
    exact h.trans_le (measure_mono (Set.inter_subset_inter_right _ (Set.preimage_mono hVU)))
  choose l hl hself hother hlocal heigen using fun i =>
    MO461210.lp_top_eigenfunctional μ ((↑) : S → OnePoint S) p (G i) (hG i) (hGp i)
  refine ⟨fun i => MO461210.ind μ (hG i), l, hl, ?_, ?_, ?_⟩
  · intro i a z
    exact heigen i (BoundedContinuousFunction.mkOfCompact (extension a)) a.toBCF (fun _ => rfl) z
  · intro i j
    split_ifs with hij
    · subst j
      exact hself i
    · exact hother i (G j) (hG j) (hGd hij)
  · intro b
    apply MO461210.norm_sum_ind_le μ G hG hGd _ zero_le_one
    intro i
    rw [MO461210.norm_sign]

omit [LocallyCompactSpace S] in
private theorem multiplicity_necessary (μ : Measure S) [IsFiniteMeasure μ]
    (h : IsStrictlyFlat (c0LinftyAction μ)) :
    (∀ s, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤ := by
  constructor
  · intro s
    refine lt_top_iff_ne_top.mpr fun h' => ?_
    have he : essentialMultiplicity (μ.map ((↑) : S → OnePoint S)) (s : OnePoint S) = ⊤ := by
      simpa only [essentialMultiplicity, hasMultiplicityAtLeast_map_coe] using h'
    exact not_flat_of_infinite μ _ he h
  · refine lt_top_iff_ne_top.mpr fun h' => ?_
    have he : essentialMultiplicity (μ.map ((↑) : S → OnePoint S)) ∞ = ⊤ := by
      simpa only [essentialMultiplicity, essentialMultiplicityAtInfty, hasMultiplicityAtLeast_map_infty] using h'
    exact not_flat_of_infinite μ _ he h

end Bridge
end OMA.S_mo_461210

open Set
open scoped BigOperators Topology

namespace MO461210

/-- Cutoffs around a finite family of closed sets whose sum obeys the same overlap bound. -/
theorem exists_bounded_cutoffs {S ι : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [Fintype ι] (K W : ι → Set S) (hK : ∀ i, IsClosed (K i))
    (hW : ∀ i, IsOpen (W i)) (hKW : ∀ i, K i ⊆ W i) (N : ℕ)
    (hN : ∀ x : S, Nat.card {i // x ∈ K i} ≤ N) :
    ∃ u : ι → C(S, ℝ), (∀ i x, 0 ≤ u i x) ∧ (∀ i, ∀ x ∈ K i, u i x = 1) ∧
      (∀ i x, x ∉ W i → u i x = 0) ∧ ∀ x, ∑ i, u i x ≤ (N : ℝ) := by
  classical
  let V (p : S) : Set S := ⋂ i, if p ∈ K i then W i else (K i)ᶜ
  have hV (p : S) : IsOpen (V p) := by
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : p ∈ K i
    · simpa [hi] using hW i
    · simpa [hi] using (hK i).isOpen_compl
  have hpV (p : S) : p ∈ V p := by
    refine Set.mem_iInter.mpr fun i => ?_
    by_cases hi : p ∈ K i
    · simpa [hi] using hKW i hi
    · simp [hi]
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun p _ => mem_iUnion.mpr ⟨p, hpV p⟩)
  let p : Fin J.card → S := fun j => (J.equivFin.symm j).val
  have hp (y : S) : y ∈ ⋃ j, V (p j) := by
    have hy := hJ (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy ⊢
    obtain ⟨x, hx, hy⟩ := hy
    refine ⟨J.equivFin ⟨x, hx⟩, ?_⟩
    simpa [p] using hy
  obtain ⟨f, hfsub, hfone, hfrange, _⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun j => hV (p j)) isCompact_univ (fun y _ => hp y)
  have hsum (x : S) : ∑ j, f j x = 1 := by
    simpa only [Finset.sum_apply, Pi.one_apply] using hfone (mem_univ x)
  have hf0 (j : Fin J.card) (x : S) (hx : x ∉ V (p j)) : f j x = 0 := by
    by_contra hn
    exact hx (hfsub j (subset_tsupport _ hn))
  let u (i : ι) := ∑ j, if p j ∈ K i then f j else 0
  refine ⟨u, fun i x => ?_, fun i x hx => ?_, fun i x hx => ?_, fun x => ?_⟩
  · simp only [u, ContinuousMap.sum_apply]
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact (hfrange j x).1
    · exact le_rfl
  · rw [← hsum x]
    simp only [u, ContinuousMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hi
    · rfl
    · refine (hf0 j x (fun hv => ?_)).symm
      exact (by simpa only [hi, if_false, Set.mem_compl_iff] using Set.mem_iInter.mp hv i : x ∉ K i) hx
  · simp only [u, ContinuousMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hi
    · refine hf0 j x fun hv => hx ?_
      simpa only [hi, if_true] using Set.mem_iInter.mp hv i
    · rfl
  · simp only [u, ContinuousMap.sum_apply]
    rw [Finset.sum_comm, ← mul_one (N : ℝ), ← hsum x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcard : ((Finset.univ.filter fun i => p j ∈ K i).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show (Finset.univ.filter fun i => p j ∈ K i).card ≤ N by
        simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hN (p j))
    calc
      _ = ∑ i, if p j ∈ K i then f j x else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> rfl
      _ = ((Finset.univ.filter fun i => p j ∈ K i).card : ℝ) * f j x := by
        rw [← Finset.sum_filter]
        simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (hfrange j x).1

end MO461210

namespace MO461210
open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A finite common measurable partition on which a finite family of essentially bounded
functions is uniformly close to cell constants. -/
private theorem finite_lp_partition {S κ : Type u} [MeasurableSpace S] [Fintype κ]
    (μ : Measure S) (f : κ → Lp ℂ ∞ μ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (ι : Type u) (_ : Fintype ι) (E : ι → Set S) (c : ι → κ → ℂ),
      (∀ i, MeasurableSet (E i)) ∧ (∀ i, μ (E i) ≠ 0) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) ∧ (∀ᵐ x ∂μ, ∃ i, x ∈ E i) ∧
      ∀ i k, ∀ᵐ x ∂μ.restrict (E i), ‖f k x - c i k‖ ≤ 2 * δ := by
  classical
  let q (s : S) (k : κ) := (Lp.aestronglyMeasurable (f k)).mk (f k) s
  have hq : Measurable q := measurable_pi_iff.mpr fun k => (Lp.aestronglyMeasurable (f k)).measurable_mk
  let good : Set S := {s | ∀ k, q s k = f k s ∧ ‖f k s‖ ≤ ‖f k‖}
  have hgood : ∀ᵐ s ∂μ, s ∈ good := ae_all_iff.mpr fun k =>
    ((Lp.aestronglyMeasurable (f k)).ae_eq_mk.symm).and (ae_norm_le_lp_top μ (f k))
  let R := ∑ k, ‖f k‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hb (s : S) (hs : s ∈ good) : q s ∈ Metric.closedBall (0 : κ → ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro k
    rw [(hs k).1]
    exact (hs k).2.trans (Finset.single_le_sum (fun i _ => norm_nonneg (f i)) (Finset.mem_univ k))
  obtain ⟨J, hJ⟩ := (isCompact_closedBall (0 : κ → ℂ) R).elim_finite_subcover
    (fun a => Metric.ball a δ) (fun _ => Metric.isOpen_ball)
    (fun a _ => Set.mem_iUnion.mpr ⟨a, Metric.mem_ball_self hδ⟩)
  let P := J → Bool
  let A (b : P) : Set S := ⋂ j : J, if b j then q ⁻¹' Metric.ball j.val δ
    else (q ⁻¹' Metric.ball j.val δ)ᶜ
  have hA (b : P) : MeasurableSet (A b) := by
    refine MeasurableSet.iInter fun j => ?_
    split_ifs
    · exact hq Metric.isOpen_ball.measurableSet
    · exact (hq Metric.isOpen_ball.measurableSet).compl
  have hAd : Pairwise (fun a b => Disjoint (A a) (A b)) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun x hxa hxb => hab ?_
    funext j
    have ha := Set.mem_iInter.mp hxa j
    have hb := Set.mem_iInter.mp hxb j
    cases h1 : a j <;> cases h2 : b j <;> simp_all; linarith
  have hAc (x : S) : ∃ b, x ∈ A b := by
    refine ⟨fun j => decide (q x ∈ Metric.ball j.val δ), Set.mem_iInter.mpr fun j => ?_⟩
    by_cases hj : q x ∈ Metric.ball j.val δ <;> simp [hj]
  let I := {b : P // μ (A b) ≠ 0}
  have hcover : ∀ᵐ x ∂μ, ∃ i : I, x ∈ A i.val := by
    rw [ae_iff]
    apply measure_mono_null (t := ⋃ b : P, if μ (A b) = 0 then A b else ∅) ?_
      (measure_iUnion_null fun b => by split_ifs with h <;> simp [h])
    intro x hx
    obtain ⟨b, hxb⟩ := hAc x
    by_cases h : μ (A b) = 0
    · exact Set.mem_iUnion.mpr ⟨b, by simpa [h] using hxb⟩
    · exact False.elim (hx ⟨⟨b, h⟩, hxb⟩)
  have hp (i : I) : ∃ s ∈ A i.val, s ∈ good := by
    have h : μ (A i.val ∩ good) ≠ 0 := by
      rw [measure_inter_conull (ae_iff.mp hgood)]
      exact i.property
    exact nonempty_of_measure_ne_zero h
  choose p hpA hpg using hp
  refine ⟨I, inferInstance, fun i => A i.val, fun i k => q (p i) k, fun i => hA _,
    fun i => i.property, fun i j hij => hAd (fun h => hij (Subtype.ext h)), hcover, ?_⟩
  intro i k
  apply (ae_restrict_iff' (hA i.val)).mpr
  filter_upwards [hgood] with x hx hxi
  obtain ⟨a, haJ, hpa⟩ := Set.mem_iUnion₂.mp (hJ (hb (p i) (hpg i)))
  let j : J := ⟨a, haJ⟩
  have ha : i.val j = true := by
    by_contra ha
    have hfalse := Bool.eq_false_of_not_eq_true ha
    have hh := Set.mem_iInter.mp (hpA i) j
    simp only [hfalse, Bool.false_eq_true, if_false, Set.mem_compl_iff, Set.mem_preimage] at hh
    exact hh hpa
  have hxa := Set.mem_iInter.mp hxi j
  simp only [ha, if_true, Set.mem_preimage, Metric.mem_ball] at hxa
  have hpa' : dist a (q (p i)) < δ := by simpa only [Metric.mem_ball, dist_comm] using hpa
  have hdist := dist_le_pi_dist (q x) (q (p i)) k
  rw [← (hx k).1, ← dist_eq_norm]
  exact hdist.trans ((dist_triangle _ a _).trans (by linarith))

end MO461210

namespace OMA.S_mo_461210
open MeasureTheory Filter OnePoint Set
open scoped ENNReal ZeroAtInfty BoundedContinuousFunction Topology

section SuffData
variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [MeasurableSpace S] [BorelSpace S]

local instance : MeasurableSpace (OnePoint S) := borel _
local instance : BorelSpace (OnePoint S) := ⟨rfl⟩

private noncomputable def boundedRestriction (h : C(OnePoint S, ℂ)) : S →ᵇ ℂ :=
  (BoundedContinuousFunction.mkOfCompact h).compContinuous ⟨_, OnePoint.continuous_coe⟩

private noncomputable def fullLp (μ : Measure S) (h : C(OnePoint S, ℂ)) : Lp ℂ ⊤ μ :=
  (BoundedContinuousFunction.memLp_top (μ := μ) (boundedRestriction h)).toLp (boundedRestriction h)

omit [T2Space S] [LocallyCompactSpace S] in
private theorem fullLp_apply_ae (μ : Measure S) (h : C(OnePoint S, ℂ)) :
    (fullLp μ h : S → ℂ) =ᵐ[μ] fun s => h (s : OnePoint S) := MemLp.coeFn_toLp _

omit [T2Space S] [LocallyCompactSpace S] in
private theorem fullLp_mul_ae (μ : Measure S) (h : C(OnePoint S, ℂ)) (g : Lp ℂ ⊤ μ) :
    ((fullLp μ h • g : Lp ℂ ⊤ μ) : S → ℂ) =ᵐ[μ] fun s => h (s : OnePoint S) * g s := by
  exact (Lp.coeFn_lpSMul (fullLp μ h) g).trans ((fullLp_apply_ae μ h).mono fun s hs => by
    change fullLp μ h s * g s = _
    rw [hs])

private noncomputable def liftReal (f : C(OnePoint S, ℝ)) : C(OnePoint S, ℂ) :=
  ⟨fun s => f s, Complex.continuous_ofReal.comp f.continuous⟩

omit [T2Space S] [LocallyCompactSpace S] in
private theorem support_of_restriction (μ : Measure S) (E : Set S) (hE : MeasurableSet E) :
    (μ.restrict E).map ((↑) : S → OnePoint S) =
      (μ.map ((↑) : S → OnePoint S)).restrict (((↑) : S → OnePoint S) '' E) := by
  ext U hU
  rw [coe_measurableEmbedding.map_apply, Measure.restrict_apply' hE, Measure.restrict_apply hU,
    coe_measurableEmbedding.map_apply, Set.preimage_inter, Set.preimage_image_eq _ OnePoint.coe_injective]

private theorem uniform_on_onePoint (μ : Measure S)
    (hs : ∀ s, essentialMultiplicity μ s < ⊤) (hi : essentialMultiplicityAtInfty μ < ⊤) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : OnePoint S,
      essentialMultiplicity (μ.map ((↑) : S → OnePoint S)) p ≤ N := by
  obtain ⟨n, hn, hni⟩ := exists_uniform_bound_with_infty μ hs hi
  refine ⟨n + 1, Nat.succ_pos n, fun p => ?_⟩
  suffices essentialMultiplicity (μ.map ((↑) : S → OnePoint S)) p ≤ n from
    this.trans (by exact_mod_cast Nat.le_succ n)
  cases p using OnePoint.rec with
  | infty => simpa only [essentialMultiplicity, essentialMultiplicityAtInfty, hasMultiplicityAtLeast_map_infty] using hni
  | coe s => simpa only [essentialMultiplicity, hasMultiplicityAtLeast_map_coe] using hn s

private theorem finite_local_data (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular]
    (N : ℕ) (hN : ∀ p : OnePoint S, essentialMultiplicity (μ.map ((↑) : S → OnePoint S)) p ≤ N)
    (G : Finset (Lp ℂ ⊤ μ)) (A : Finset C(OnePoint S, ℂ)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → Lp ℂ ⊤ μ) (l : ι → Lp ℂ ⊤ μ →L[ℂ] ℂ)
      (p : ι → OnePoint S) (w : ι → C(OnePoint S, ℝ)),
      (∀ i, ‖l i‖ ≤ 1) ∧ (∀ i s, 0 ≤ w i s) ∧ (∀ s, ∑ i, w i s ≤ N) ∧
      (∀ (b : ι → Bool), ‖∑ i, MO461210.sign (b i) • e i‖ ≤ 1) ∧
      (∀ i, fullLp μ (liftReal (w i)) • e i = e i) ∧
      (∀ i (h : C(OnePoint S, ℂ)) z, l i (fullLp μ h • z) = h (p i) * l i z) ∧
      (∀ h ∈ A, ∀ i s, w i s ≠ 0 → ‖h s - h (p i)‖ < 5 * δ) ∧
      ∀ g ∈ G, ‖(∑ i, (l i g) • e i) - g‖ ≤ 4 * δ := by
  classical
  let f : (G ⊕ A) → Lp ℂ ⊤ μ := Sum.elim Subtype.val (fun a => fullLp μ a.val)
  obtain ⟨ι, inst, E, c, hE, hEn, hEd, hEc, hsmall⟩ := MO461210.finite_lp_partition μ f δ hδ
  let j : S → OnePoint S := (↑)
  let ν := μ.map j
  let ρ (i : ι) := (μ.restrict (E i)).map j
  let K (i : ι) := (ρ i).support
  let (i : ι) : (ρ i).InnerRegular := Measure.InnerRegular.map_of_continuous OnePoint.continuous_coe
  have hKn (i : ι) : (K i).Nonempty := by
    by_contra hn
    have hzero : ρ i univ = 0 := by
      simpa [K, Set.not_nonempty_iff_eq_empty.mp hn] using (ρ i).measure_compl_support_of_innerRegular
    rw [show ρ i univ = μ (E i) by simp [ρ, j, coe_measurableEmbedding.map_apply]] at hzero
    exact hEn i hzero
  choose p hp using hKn
  have hKcount (s : OnePoint S) : Nat.card {i // s ∈ K i} ≤ N := by
    have him (i : ι) : MeasurableSet (j '' E i) := coe_measurableEmbedding.measurableSet_image.mpr (hE i)
    have hdim : Pairwise (fun i k => Disjoint (j '' E i) (j '' E k)) := fun _ _ h =>
      Set.disjoint_image_of_injective OnePoint.coe_injective (hEd h)
    simpa only [K, ρ, j, support_of_restriction μ _ (hE _)] using support_overlap_bound ν _ him hdim N hN s
  have hKae (i : ι) : ∀ᵐ s ∂μ.restrict (E i), j s ∈ K i := by
    have h := (ρ i).measure_compl_support_of_innerRegular
    change (μ.restrict (E i)).map j ((K i)ᶜ) = 0 at h
    rw [coe_measurableEmbedding.map_apply] at h
    exact ae_iff.mpr h
  have hgerm (i : ι) (U : Set (OnePoint S)) (hU : U ∈ 𝓝 (p i)) :
      0 < μ (E i ∩ j ⁻¹' U) := by
    obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
    have hh := hp i
    change p i ∈ (ρ i).support at hh
    rw [Measure.support_eq_forall_isOpen] at hh
    have h := hh V hpV hV
    rw [show ρ i V = μ (E i ∩ j ⁻¹' V) by
      rw [show ρ i V = (μ.restrict (E i)).map j V by rfl, coe_measurableEmbedding.map_apply,
        Measure.restrict_apply' (hE i), Set.inter_comm]] at h
    exact h.trans_le (measure_mono (Set.inter_subset_inter_right _ (Set.preimage_mono hVU)))
  choose l hl hself hother hlocal heigen using fun i =>
    MO461210.lp_top_eigenfunctional μ j (p i) (E i) (hE i) (hgerm i)
  have hXa (i : ι) (a : A) : K i ⊆ {s | ‖a.val s - c i (Sum.inr a)‖ ≤ 2 * δ} := by
    refine Measure.support_subset_of_isClosed (isClosed_le
      (continuous_norm.comp (a.val.continuous.sub continuous_const)) continuous_const) ?_
    rw [show ρ i = (μ.restrict (E i)).map j by rfl]
    apply (ae_map_iff coe_measurableEmbedding.measurable.aemeasurable ?_).mpr
    · have ha := (fullLp_apply_ae μ a.val).filter_mono (ae_restrict_le (s := E i))
      filter_upwards [hsmall i (Sum.inr a), ha] with s hs hse
      exact hse ▸ hs
    · exact (isClosed_le (continuous_norm.comp (a.val.continuous.sub continuous_const)) continuous_const).measurableSet
  let W (i : ι) : Set (OnePoint S) := ⋂ a : A, {s | ‖a.val s - a.val (p i)‖ < 5 * δ}
  have hWo (i : ι) : IsOpen (W i) := isOpen_iInter_of_finite fun a =>
    isOpen_lt (continuous_norm.comp (a.val.continuous.sub continuous_const)) continuous_const
  have hWK (i : ι) : K i ⊆ W i := by
    intro s hs
    apply Set.mem_iInter.mpr
    intro a
    have h₁ : ‖a.val s - c i (Sum.inr a)‖ ≤ 2 * δ := hXa i a hs
    have h₂ : ‖a.val (p i) - c i (Sum.inr a)‖ ≤ 2 * δ := hXa i a (hp i)
    have h₃ := norm_sub_le (a.val s - c i (Sum.inr a)) (a.val (p i) - c i (Sum.inr a))
    rw [sub_sub_sub_cancel_right] at h₃
    exact h₃.trans_lt (by linarith)
  obtain ⟨w, hwn, hwK, hwW, hws⟩ := MO461210.exists_bounded_cutoffs K W
    (fun i => (ρ i).isClosed_support) hWo hWK N hKcount
  let e (i : ι) := MO461210.ind μ (hE i)
  refine ⟨ι, inst, e, l, p, w, hl, hwn, hws, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact MO461210.norm_sum_ind_le μ E hE hEd _ zero_le_one fun i => (MO461210.norm_sign _).le
  · intro i
    apply Lp.ext
    refine (fullLp_mul_ae μ (liftReal (w i)) (e i)).trans ?_
    have hs := (ae_restrict_iff' (hE i)).mp (hKae i)
    filter_upwards [hs, indicatorConstLp_coeFn (p := ⊤) (hs := hE i)
      (hμs := measure_ne_top μ (E i)) (c := (1 : ℂ))] with s hs hse
    by_cases h : s ∈ E i
    · change (w i (j s) : ℂ) * e i s = e i s
      rw [hwK i (j s) (hs h), Complex.ofReal_one, one_mul]
    · have hz : e i s = 0 := hse.trans (Set.indicator_of_notMem h _)
      simp [hz]
  · exact fun i h z => heigen i (BoundedContinuousFunction.mkOfCompact h) (boundedRestriction h) (fun _ => rfl) z
  · intro h hh i s hwi
    exact Set.mem_iInter.mp (not_imp_comm.mp (hwW i s) hwi) ⟨h, hh⟩
  · intro g hg
    let a : G := ⟨g, hg⟩
    have hcst (i : ι) : ‖l i g - c i (Sum.inl a)‖ ≤ 2 * δ := hlocal i _ _ _ (hsmall i (Sum.inl a))
    have hpoint : ∀ᵐ s ∂μ, ∀ i, s ∈ E i → ‖g s - c i (Sum.inl a)‖ ≤ 2 * δ :=
      ae_all_iff.mpr fun i => (ae_restrict_iff' (hE i)).mp (hsmall i (Sum.inl a))
    apply MO461210.norm_lp_of_ae_le _ (by positivity)
    filter_upwards [hEc, hpoint, MO461210.ae_sum_ind μ E hE (fun i => l i g),
      Lp.coeFn_sub (∑ i, (l i g) • e i) g] with s hs hp hs' hs''
    obtain ⟨i, hi⟩ := hs
    rw [hs'', Pi.sub_apply, show (∑ i, (l i g) • e i : Lp ℂ ⊤ μ) s = _ from hs',
      Finset.sum_eq_single i, Set.indicator_of_mem hi]
    · have ht := norm_sub_le (l i g - c i (Sum.inl a)) (g s - c i (Sum.inl a))
      rw [sub_sub_sub_cancel_right] at ht
      exact ht.trans (by linarith [hcst i, hp i hi])
    · intro k _ hki
      exact Set.indicator_of_notMem (fun hk => Set.disjoint_left.mp (hEd hki) hk hi) _
    · simp

end SuffData
end OMA.S_mo_461210

namespace OMA.S_mo_461210
open MeasureTheory Filter Set
open scoped ENNReal ZeroAtInfty BoundedContinuousFunction Topology

section SuffAnalytic
variable {S X Y : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private theorem exists_hb_isometry (ξ : X →L[ℂ] Y) (hξ : Isometry ξ)
    (L : X →ₗ[ℂ] ℂ) (hL : ∀ x, ‖L x‖ ≤ ‖x‖) :
    ∃ L' : Y →L[ℂ] ℂ, ‖L'‖ ≤ 1 ∧ ∀ x, L' (ξ x) = L x := by
  let e := LinearEquiv.ofInjective ξ.toLinearMap hξ.injective
  let l := L.comp e.symm.toLinearMap
  have he (x : X) : ‖e x‖ = ‖x‖ := by
    change ‖ξ x‖ = ‖x‖
    simpa only [dist_zero_right, map_zero] using hξ.dist_eq x 0
  have hl (z : ξ.toLinearMap.range) : ‖l z‖ ≤ 1 * ‖z‖ := by
    obtain ⟨x, rfl⟩ := e.surjective z
    simpa [l, he] using hL x
  let l' := l.mkContinuous 1 hl
  obtain ⟨L', hL', hL'n⟩ := exists_extension_norm_eq ξ.toLinearMap.range l'
  refine ⟨L', hL'n ▸ LinearMap.mkContinuous_norm_le l zero_le_one hl, fun x => ?_⟩
  exact (hL' (e x)).trans (by simp [l', l])

private theorem c0_action_as_full (μ : Measure S) (a : C₀(S, ℂ)) (z : Lp ℂ ⊤ μ) :
    c0LinftyAction μ a z = fullLp μ (extension a) • z := by
  apply Lp.ext
  refine ((Lp.coeFn_lpSMul _ _).trans ?_).trans (fullLp_mul_ae μ (extension a) z).symm
  filter_upwards [MemLp.coeFn_toLp (BoundedContinuousFunction.memLp_top (μ := μ) a.toBCF)] with s hs
  change ((BoundedContinuousFunction.memLp_top (μ := μ) a.toBCF).toLp a.toBCF) s * z s = _
  rw [hs, extension_coe]
  rfl

private theorem full_balance (μ : Measure S) {actX : X → C₀(S, ℂ) → X}
    (B : X →ₗ[ℂ] Lp ℂ ⊤ μ →ₗ[ℂ] ℂ)
    (hB : ∀ x a z, B (actX x a) z = B x (c0LinftyAction μ a z))
    (x : X) (h : C(OnePoint S, ℂ)) (z : Lp ℂ ⊤ μ) :
    B (fullAct actX x h) z = B x (fullLp μ h • z) := by
  have he : fullLp μ h • z = c0LinftyAction μ (zeroRestriction h) z + h OnePoint.infty • z := by
    apply Lp.ext
    rw [c0_action_as_full]
    filter_upwards [fullLp_mul_ae μ h z, fullLp_mul_ae μ (extension (zeroRestriction h)) z,
      Lp.coeFn_add (fullLp μ (extension (zeroRestriction h)) • z) (h OnePoint.infty • z),
      Lp.coeFn_smul (h OnePoint.infty) z] with s hs hsa hsp hsm
    rw [hs, hsp, Pi.add_apply, hsa, hsm, Pi.smul_apply, extension_coe, zeroRestriction_apply]
    change _ = _ + h OnePoint.infty * z s
    ring
  simp only [fullAct, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, he, hB]

private theorem norm_average_le {ι : Type u} [Fintype ι] [Nonempty ι] (x : ι → ℂ) (C : ℝ)
    (h : ∀ i, ‖x i‖ ≤ C) : ‖(Fintype.card ι : ℂ)⁻¹ * ∑ i, x i‖ ≤ C := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

local instance : MeasurableSpace (OnePoint S) := borel _
local instance : BorelSpace (OnePoint S) := ⟨rfl⟩

private theorem finite_balanced_approximation (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular]
    (N : ℕ) (hN : ∀ p : OnePoint S,
      essentialMultiplicity (μ.map ((↑) : S → OnePoint S)) p ≤ N)
    {actX : X → C₀(S, ℂ) → X} {actY : Y → C₀(S, ℂ) → Y}
    (hX : IsRightBanachModule actX) (hY : IsRightBanachModule actY)
    (ξ : X →L[ℂ] Y) (hξ : IsRightModuleMorphism actX actY ξ) (hiso : Isometry ξ)
    (B : X →ₗ[ℂ] Lp ℂ ⊤ μ →ₗ[ℂ] ℂ) (hB : ∀ x z, ‖B x z‖ ≤ ‖x‖ * ‖z‖)
    (hbal : ∀ x a z, B (actX x a) z = B x (c0LinftyAction μ a z))
    (G : Finset (Lp ℂ ⊤ μ)) (A : Finset C₀(S, ℂ)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : Y →ₗ[ℂ] Lp ℂ ⊤ μ →ₗ[ℂ] ℂ,
      (∀ y z, ‖L y z‖ ≤ (3 * N) * (‖y‖ * ‖z‖)) ∧
      (∀ g ∈ G, ∀ x, ‖L (ξ x) g - B x g‖ ≤ (4 * δ) * ‖x‖) ∧
      ∀ a ∈ A, ∀ y z, ‖L (actY y a) z - L y (c0LinftyAction μ a z)‖ ≤
        (15 * δ * N) * (‖y‖ * ‖z‖) := by
  classical
  obtain ⟨ι, inst, e, l, p, w, hl, hwn, hws, hesign, hew, heig, hwδ, hG⟩ :=
    finite_local_data μ N hN G (A.image extension) δ hδ
  let es (b : ι → Bool) := ∑ i, MO461210.sign (b i) • e i
  have hsb (b : ι → Bool) (x : X) : ‖B x (es b)‖ ≤ ‖x‖ :=
    (hB x _).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hesign b) (norm_nonneg x))
  let Be (b : ι → Bool) : X →ₗ[ℂ] ℂ := (LinearMap.applyₗ (es b)).comp B
  choose φ hφ hφξ using fun b => exists_hb_isometry ξ hiso (Be b) (hsb b)
  let H (b : ι → Bool) : Lp ℂ ⊤ μ →ₗ[ℂ] C(OnePoint S, ℂ) :=
    ∑ i, ((MO461210.sign (b i)) • (l i).toLinearMap).smulRight (liftReal (w i))
  have hH (b : ι → Bool) (g : Lp ℂ ⊤ μ) : H b g =
      ∑ i, (MO461210.sign (b i) * l i g) • liftReal (w i) := by simp [H, LinearMap.sum_apply, smul_eq_mul]
  let P (b : ι → Bool) : Y →ₗ[ℂ] Lp ℂ ⊤ μ →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun y z => φ b (fullActBilinear hY y (H b z)))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  let d := Fintype.card (ι → Bool)
  let L : Y →ₗ[ℂ] Lp ℂ ⊤ μ →ₗ[ℂ] ℂ := (d : ℂ)⁻¹ • ∑ b, P b
  have hL (y : Y) (z : Lp ℂ ⊤ μ) : L y z =
      (d : ℂ)⁻¹ * ∑ b, φ b (fullAct actY y (H b z)) := by
    simp [L, P, fullActBilinear, LinearMap.sum_apply, smul_eq_mul]
  have hlz (i : ι) (z : Lp ℂ ⊤ μ) : ‖l i z‖ ≤ ‖z‖ :=
    ((l i).le_opNorm z).trans (by simpa using mul_le_mul_of_nonneg_right (hl i) (norm_nonneg z))
  have hφz (b : ι → Bool) (y : Y) : ‖φ b y‖ ≤ ‖y‖ :=
    ((φ b).le_opNorm y).trans (by simpa using mul_le_mul_of_nonneg_right (hφ b) (norm_nonneg y))
  have hHn (b : ι → Bool) (z : Lp ℂ ⊤ μ) : ‖H b z‖ ≤ (N : ℝ) * ‖z‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
    rw [hH, ContinuousMap.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [ContinuousMap.smul_apply, norm_smul, norm_mul, MO461210.norm_sign, one_mul]
    have he (i : ι) : ‖liftReal (w i) s‖ = w i s := by
      change ‖(w i s : ℂ)‖ = w i s
      simp [abs_of_nonneg (hwn i s)]
    simp only [he]
    calc
      _ ≤ ∑ i, ‖z‖ * w i s := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlz i z) (hwn i s)
      _ ≤ _ := by rw [← Finset.mul_sum, mul_comm (N : ℝ)]; gcongr; exact hws s
  refine ⟨L, ?_, ?_, ?_⟩
  · intro y z
    rw [hL]
    apply norm_average_le
    intro b
    refine (hφz b _).trans ((norm_fullAct_le hY ..).trans ?_)
    calc
      _ ≤ (3 * ((N : ℝ) * ‖z‖)) * ‖y‖ := by gcongr; exact hHn b z
      _ = _ := by ring
  · intro g hg x
    have hrec : L (ξ x) g = B x (∑ i, (l i g) • e i) := by
      rw [hL]
      simp_rw [← fullAct_morphism ξ hξ, hφξ]
      have heval (b : ι → Bool) : Be b (fullAct actX x (H b g)) =
          ∑ i, ∑ j, MO461210.sign (b i) * MO461210.sign (b j) *
            (l i g * B (fullAct actX x (liftReal (w i))) (e j)) := by
        change B (fullAct actX x (H b g)) (es b) = _
        rw [hH]
        change B (fullActBilinear hX x (∑ i, _)) (es b) = _
        simp only [es, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum, fullActBilinear, LinearMap.mk₂_apply]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [heval]
      rw [MO461210.recover_diagonal, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
      simp only [full_balance μ B hbal, hew, map_sum, map_smul, smul_eq_mul]
    rw [hrec, ← map_sub]
    exact (hB x _).trans ((mul_le_mul_of_nonneg_left (hG g hg) (norm_nonneg x)).trans_eq (mul_comm ..))
  · intro a ha y z
    rw [hL, hL, ← mul_sub, ← Finset.sum_sub_distrib]
    apply norm_average_le
    intro b
    rw [fullAct_mul_extension hY, ← map_sub]
    change ‖φ b (fullActBilinear hY y (extension a * H b z) -
      fullActBilinear hY y (H b (c0LinftyAction μ a z)))‖ ≤ _
    rw [← map_sub]
    refine (hφz b _).trans ((norm_fullAct_le hY ..).trans ?_)
    have hδn : ‖extension a * H b z - H b (c0LinftyAction μ a z)‖ ≤ (5 * δ * N) * ‖z‖ := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
      have hm (i : ι) : l i (c0LinftyAction μ a z) = extension a (p i) * l i z :=
        c0_action_as_full μ a z ▸ heig i (extension a) z
      rw [ContinuousMap.sub_apply, ContinuousMap.mul_apply, hH, hH]
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, hm]
      refine (norm_sum_le _ _).trans ?_
      have he (i : ι) : ‖extension a s * (MO461210.sign (b i) * l i z * liftReal (w i) s) -
          MO461210.sign (b i) * (extension a (p i) * l i z) * liftReal (w i) s‖ ≤
            (5 * δ * ‖z‖) * w i s := by
        have hf : ‖liftReal (w i) s‖ = w i s := by
          change ‖(w i s : ℂ)‖ = w i s
          simp [abs_of_nonneg (hwn i s)]
        rw [show extension a s * (MO461210.sign (b i) * l i z * liftReal (w i) s) -
          MO461210.sign (b i) * (extension a (p i) * l i z) * liftReal (w i) s =
          (‖(1 : ℂ)‖ : ℂ) * (extension a s - extension a (p i)) *
            MO461210.sign (b i) * l i z * liftReal (w i) s by simp; ring]
        simp only [norm_mul, norm_one, Complex.ofReal_one, one_mul, MO461210.norm_sign, mul_one, hf]
        by_cases hwz : w i s = 0
        · simp [hwz]
        · have hh := hwδ (extension a) (Finset.mem_image_of_mem extension ha) i s hwz
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hh.le (hlz i z) (norm_nonneg _) (by positivity)) (hwn i s)
      calc
        _ ≤ ∑ i, (5 * δ * ‖z‖) * w i s := Finset.sum_le_sum fun i _ => he i
        _ ≤ (5 * δ * ‖z‖) * N := by rw [← Finset.mul_sum]; gcongr; exact hws s
        _ = _ := by ring
    calc
      _ ≤ (3 * ((5 * δ * N) * ‖z‖)) * ‖y‖ := by gcongr
      _ = _ := by ring

end SuffAnalytic
end OMA.S_mo_461210

namespace OMA.S_mo_461210
open MeasureTheory Filter
open scoped ENNReal ZeroAtInfty Topology

private theorem approx_net_tendsto {F A : Type u} {f : (Finset F × Finset A × ℕ) → ℂ}
    (G₀ : Finset F) (A₀ : Finset A) (g : ℂ) (R : ℝ)
    (h : ∀ i : Finset F × Finset A × ℕ, G₀ ⊆ i.1 → A₀ ⊆ i.2.1 →
      ‖f i - g‖ ≤ (1 / ((i.2.2 : ℝ) + 1)) * R) : Tendsto f atTop (𝓝 g) := by
  have hcoord : Tendsto (fun i : Finset F × Finset A × ℕ => i.2.2) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (G₀, A₀, n)] with i hi
    exact hi.2.2
  have hlim : Tendsto (fun i : Finset F × Finset A × ℕ =>
      (1 / ((i.2.2 : ℝ) + 1)) * R) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hcoord).mul_const R
  have hm : ∀ᶠ i : Finset F × Finset A × ℕ in atTop, ‖f i - g‖ ≤ (1 / ((i.2.2 : ℝ) + 1)) * R := by
    filter_upwards [eventually_ge_atTop (G₀, A₀, 0)] with i hi
    exact h i hi.1 hi.2.1
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hm hlim

private theorem multiplicity_sufficient {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular]
    (h : (∀ s, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤) :
    IsStrictlyFlat (c0LinftyAction μ) := by
  classical
  obtain ⟨N, hNpos, hN⟩ := uniform_on_onePoint μ h.1 h.2
  intro X _ _ _ actX hX Y _ _ _ actY hY ξ hξ hiso TX _ _ ιX hTX TY _ _ ιY hTY
  have hC : 0 < (3 * N : ℝ) := by positivity
  have hcomparison := modProjTensorNorm_le_of_approximate_extension (actY := actY) ξ ιX hTX hC
  have hcmp (t : TensorProduct ℂ X (Lp ℂ ⊤ μ)) :
      modProjTensorNorm actX (c0LinftyAction μ) t ≤ (3 * N : ℝ) *
        modProjTensorNorm actY (c0LinftyAction μ) (TensorProduct.map ξ.toLinearMap LinearMap.id t) := by
    refine hcomparison ?_ t
    intro B hB hbalance
    let I := Finset (Lp ℂ ⊤ μ) × Finset C₀(S, ℂ) × ℕ
    let δ (i : I) := 1 / ((i.2.2 : ℝ) + 1)
    have hδ (i : I) : 0 < δ i := by dsimp [δ]; positivity
    choose L hLn hLclose hLdefect using fun i : I =>
      finite_balanced_approximation μ N hN hX hY ξ hξ hiso B hB hbalance i.1 i.2.1 (δ i) (hδ i)
    refine ⟨I, atTop, atTop_neBot, L, hLn, ?_, ?_⟩
    · intro x z
      apply approx_net_tendsto {z} ∅ (B x z) (4 * ‖x‖)
      intro i hi _
      simpa only [δ, mul_assoc, mul_left_comm] using hLclose i z (hi (Finset.mem_singleton_self z)) x
    · intro y a z
      apply approx_net_tendsto ∅ {a} 0 (15 * N * (‖y‖ * ‖z‖))
      intro i _ hi
      simpa only [δ, sub_zero, mul_assoc, mul_left_comm] using
        hLdefect i a (hi (Finset.mem_singleton_self a)) y z
  let c : ℝ := (3 * N)⁻¹
  have hc : 0 < c := inv_pos.mpr hC
  obtain ⟨op, hop, hopn⟩ := extend_induced_map ξ hξ hiso ιX hTX ιY hTY c (fun t => by
    rw [show c * modProjTensorNorm actX (c0LinftyAction μ) t =
      modProjTensorNorm actX (c0LinftyAction μ) t / (3 * N : ℝ) by simp [c, div_eq_mul_inv, mul_comm]]
    exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hcmp t))
  exact ⟨op, c, hop, hc, hopn⟩

end OMA.S_mo_461210

open OMA.S_mo_461210
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_461210.main := by
  intro S _ _ _ _ _ μ _ _
  exact ⟨multiplicity_necessary μ, multiplicity_sufficient μ⟩
