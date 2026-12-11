import OMAStatements.S_mo_357957
import Mathlib

-- Problem: mo-357957
-- Upstream: https://mathoverflow.net/questions/357957
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_357957

open OMA.S_mo_357957
open scoped ContDiff

theorem smooth_near_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E → E) (hF : ContDiff ℝ ∞ F)
    (hL : LipschitzWith (1 / 2) (fun x => F x - x)) :
    ∃ e : E ≃ₜ E, (⇑e) = F ∧ ContDiff ℝ ∞ (⇑e.symm) := by
  let I : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hA : ApproximatesLinearOn F (I : E →L[ℝ] E) Set.univ (1 / 2) :=
    (lipschitzOnWith_univ.mpr hL).approximatesLinearOn
  have hsmall : Subsingleton E ∨ (1 / 2 : NNReal) < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ := by
    by_cases h : Subsingleton E
    · exact Or.inl h
    · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp h
      right
      change (1 / 2 : NNReal) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id]
      norm_num
  let e := hA.toHomeomorph F hsmall
  have he : (⇑e) = F := rfl
  refine ⟨e, he, ?_⟩
  have hDf : ContDiff ℝ ∞ (fun x => F x - x) := hF.sub contDiff_id
  have hnorm (x : E) : ‖-(fderiv ℝ (fun x => F x - x) x)‖ < 1 := by
    rw [norm_neg]
    have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hL
    exact h.trans_lt (by norm_num)
  let D : E → E ≃L[ℝ] E := fun x =>
    ContinuousLinearEquiv.ofUnit (Units.oneSub _ (hnorm x))
  apply e.contDiff_symm (f₀' := D)
  · intro x
    rw [he]
    have hd := (hDf.differentiable (by simp) x).hasFDerivAt
    have hh := (hasFDerivAt_id (𝕜 := ℝ) x).add hd
    have hfun : (id : E → E) + (fun y => F y - y) = F := by
      funext y
      simp [Pi.add_apply]
    rw [hfun] at hh
    have hD : (D x : E →L[ℝ] E) = 1 - (-(fderiv ℝ (fun y => F y - y) x)) := by
      change (↑(Units.oneSub _ (hnorm x)) : E →L[ℝ] E) = _
      exact Units.val_oneSub _ _
    rw [hD, sub_neg_eq_add]
    exact hh
  · rw [he]
    exact hF


def replaceCoords {d : ℕ} (s : Finset (Fin d)) (f : (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (j : Fin d) : ℝ :=
  if j ∈ s then f x j else x j

theorem replace_smooth {d : ℕ} (s : Finset (Fin d)) (f : SmoothPerm d)
    (hf : LipschitzWith (1 / 2) (fun x => f.val x - x)) :
    ∃ g : SmoothPerm d, ∀ x, g.val x = replaceCoords s f.val x := by
  have hF : ContDiff ℝ ∞ (replaceCoords s f.val) := by
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j ∈ s
    · simpa only [replaceCoords, if_pos hj] using (contDiff_pi.mp f.property.1 j)
    · simpa only [replaceCoords, if_neg hj] using (contDiff_apply ℝ ℝ (n := ∞) j)
  have hL : LipschitzWith (1 / 2) (fun x => replaceCoords s f.val x - x) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    simp only [Pi.sub_apply, replaceCoords]
    by_cases hj : j ∈ s
    · simp only [if_pos hj]
      exact (norm_le_pi_norm ((f.val x - x) - (f.val y - y)) j).trans (hf.norm_sub_le x y)
    · simp [hj]
  obtain ⟨e, he, hs⟩ := smooth_near_id _ hF hL
  refine ⟨⟨e.toEquiv, ?_⟩, ?_⟩
  · change ContDiff ℝ ∞ (⇑e) ∧ ContDiff ℝ ∞ (⇑e.symm)
    exact ⟨he.symm ▸ hF, hs⟩
  · intro x
    exact congrFun he x

theorem near_id_mem {d : ℕ} (H : Subgroup (SmoothPerm d))
    (hcoord : ∀ (i : Fin d) (g : SmoothPerm d), ChangesOnly i g → g ∈ H)
    (f : SmoothPerm d) (hf : LipschitzWith (1 / 2) (fun x => f.val x - x)) :
    f ∈ H := by
  classical
  choose G hG using fun s : Finset (Fin d) => replace_smooth s f hf
  have hmem (s : Finset (Fin d)) : G s ∈ H := by
    induction s using Finset.induction_on with
    | empty =>
      have he : G ∅ = 1 := by
        apply Subtype.ext
        apply Equiv.ext
        intro x
        rw [hG]
        funext j
        simp [replaceCoords]
      rw [he]
      exact H.one_mem
    | insert i s hi ih =>
      let g : SmoothPerm d := G (insert i s) * (G s)⁻¹
      have hg : ChangesOnly i g := by
        intro x j hj
        let y := (G s).val.symm x
        change (G (insert i s)).val y j = x j
        have hy : (G s).val y = x := (G s).val.apply_symm_apply x
        rw [← hy, hG (insert i s), hG s]
        simp [replaceCoords, hj]
      have h := H.mul_mem (hcoord i g hg) ih
      simpa [g, mul_assoc] using h
  have he : G Finset.univ = f := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rw [hG]
    funext j
    simp [replaceCoords]
  rw [← he]
  exact hmem _

end OMA.Aux_mo_357957

theorem OMA.solution : type_of% @OMA.S_mo_357957.main := by
  intro d _ _ X hcoord happ
  let H := (Subgroup.closure X).topologicalClosure
  have hH : ∀ (i : Fin d) (g : OMA.S_mo_357957.SmoothPerm d),
      OMA.S_mo_357957.ChangesOnly i g → g ∈ H := hcoord
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro f
  obtain ⟨g, hg, hfg⟩ := happ f
  have hg' : g ∈ H := (Subgroup.closure X).le_topologicalClosure hg
  have hf' := OMA.Aux_mo_357957.near_id_mem H hH (f * g⁻¹) hfg
  have hf := H.mul_mem hf' hg'
  change f ∈ H
  simpa [mul_assoc] using hf
