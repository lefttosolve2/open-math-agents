import OMAStatements.S_mo_357957

open Set
open scoped ContDiff NNReal

namespace OMA.S_mo_357957

private theorem perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : E → E} (hu : ContDiff ℝ ∞ u) (hl : LipschitzWith (1 / 2) u) :
    ∃ p : Equiv.Perm E, (∀ x, p x = x + u x) ∧
      ContDiff ℝ ∞ (⇑p) ∧ ContDiff ℝ ∞ (⇑p⁻¹) := by
  let F : E → E := fun x => x + u x
  have hF : ContDiff ℝ ∞ F := contDiff_id.add hu
  let I : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have ha : ApproximatesLinearOn F (I : E →L[ℝ] E) univ (1 / 2) := by
    apply ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.mpr
    convert hl.lipschitzOnWith (s := univ) using 1
    ext x
    change x + u x - x = u x
    abel
  have hs : Subsingleton E ∨ (1 / 2 : ℝ≥0) < ‖(I.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · have := h
      right
      change (1 / 2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id, inv_one]
      norm_num
  let e : E ≃ₜ E := ha.toHomeomorph F hs
  have he (x : E) : e x = F x := rfl
  let linearPart (a : E) : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofUnit (Units.oneSub (-fderiv ℝ u a) (by
      rw [norm_neg]
      exact (norm_fderiv_le_of_lipschitz ℝ hl).trans_lt (by norm_num)))
  have hder (a : E) : HasFDerivAt F (linearPart a : E →L[ℝ] E) a := by
    have hd := (hasFDerivAt_id a).add ((hu.differentiable (by simp) a).hasFDerivAt)
    change HasFDerivAt F (1 - -fderiv ℝ u a) a
    rw [sub_neg_eq_add]
    exact hd
  refine ⟨e.toEquiv, he, hF, e.contDiff_symm (f₀' := linearPart) ?_ hF⟩
  exact hder

private def mixed {d : ℕ} (f : Fin d → ℝ) (x : Fin d → ℝ) (k : ℕ) : Fin d → ℝ :=
  fun j => if j.val < k then f j else x j

private theorem mixed_smooth {d : ℕ} (p : SmoothPerm d)
    (hp : LipschitzWith (1 / 2) (fun x => p.val x - x)) (k : ℕ) :
    ∃ q : SmoothPerm d, ∀ x, q.val x = mixed (p.val x) x k := by
  let u : (Fin d → ℝ) → (Fin d → ℝ) :=
    fun x j => if j.val < k then p.val x j - x j else 0
  have hc : ContDiff ℝ ∞ (⇑p.val) := p.property.1
  have hu : ContDiff ℝ ∞ u := by
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j.val < k
    · simpa only [u, if_pos hj, Function.comp_apply] using
        (((contDiff_apply ℝ ℝ j).comp hc).sub (contDiff_apply ℝ ℝ j))
    · simp only [u, if_neg hj]
      exact contDiff_const
  have hl : LipschitzWith (1 / 2) u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) dist_nonneg)).mpr
    intro j
    by_cases hj : j.val < k
    · change ‖u x j - u y j‖ ≤ _
      simp only [u, if_pos hj]
      have hb := norm_le_pi_norm ((p.val x - x) - (p.val y - y)) j
      exact hb.trans (by simpa only [dist_eq_norm] using hp.dist_le_mul x y)
    · simp only [Pi.sub_apply, u, if_neg hj, sub_zero, norm_zero]
      positivity
  obtain ⟨q, hq, hq₁, hq₂⟩ := perturbation hu hl
  refine ⟨⟨q, hq₁, hq₂⟩, ?_⟩
  intro x
  funext j
  change q x j = _
  rw [hq]
  by_cases hj : j.val < k
  · simp only [Pi.add_apply, u, mixed, if_pos hj]
    abel
  · simp [u, mixed, hj]

private theorem small_mem {d : ℕ} (H : Subgroup (SmoothPerm d))
    (coordinate : ∀ (i : Fin d) (g : SmoothPerm d), ChangesOnly i g → g ∈ H)
    (p : SmoothPerm d) (hp : LipschitzWith (1 / 2) (fun x => p.val x - x)) :
    p ∈ H := by
  classical
  choose q hq using mixed_smooth p hp
  have member (k : ℕ) (hk : k ≤ d) : q k ∈ H := by
    induction k with
    | zero =>
      have h0 : q 0 = 1 := by
        apply Subtype.ext
        apply Equiv.ext
        intro x
        funext j
        change (q 0).val x j = x j
        rw [hq]
        simp [mixed]
      rw [h0]
      exact H.one_mem
    | succ k ih =>
      let i : Fin d := ⟨k, by omega⟩
      have hstep : ChangesOnly i (q (k + 1) * (q k)⁻¹) := by
        intro x j hji
        let y := ((q k).val)⁻¹ x
        have hxy : (q k).val y = x := Equiv.apply_symm_apply _ _
        change (q (k + 1)).val y j = x j
        rw [← hxy, hq, hq]
        have hne : j.val ≠ k := fun h => hji (Fin.ext h)
        have hh : (j.val < k + 1) ↔ (j.val < k) := by omega
        simp [mixed, hh]
      have hm := H.mul_mem (coordinate i _ hstep) (ih (by omega))
      simpa using hm
  have hlast : q d = p := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    funext j
    change (q d).val x j = p.val x j
    rw [hq]
    simp [mixed, j.isLt]
  simpa only [hlast] using member d le_rfl

end OMA.S_mo_357957

theorem OMA.solution : type_of% @OMA.S_mo_357957.main := by
  intro d _ _ X coordinate coarse
  let H := (Subgroup.closure X).topologicalClosure
  intro f
  change f ∈ H
  obtain ⟨g, hg, hsmall⟩ := coarse f
  have hcoord : ∀ (i : Fin d) (p : OMA.S_mo_357957.SmoothPerm d),
      OMA.S_mo_357957.ChangesOnly i p → p ∈ H := coordinate
  have hq := OMA.S_mo_357957.small_mem H hcoord (f * g⁻¹) hsmall
  have hg' : g ∈ H := Subgroup.le_topologicalClosure _ hg
  simpa using H.mul_mem hq hg'
