import OMAStatements.S_mo_357957

open OMA.S_mo_357957
open scoped ContDiff NNReal

namespace OMA.P_mo_357957

abbrev E (d : ℕ) := Fin d → ℝ

lemma near_bij {d : ℕ} (u : E d → E d)
    (hu : LipschitzWith (1 / 2) u) :
    Function.Bijective (fun x => x + u x) := by
  have ha : AntilipschitzWith ((1⁻¹ - (1 / 2 : ℝ≥0))⁻¹) (fun x => id x + u x) :=
    AntilipschitzWith.id.add_lipschitzWith hu (by norm_num)
  refine ⟨ha.injective, ?_⟩
  intro y
  let v : E d → E d := fun x => y - u x
  have hv : ContractingWith (1 / 2) v := by
    refine ⟨by norm_num, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x z
    have h := hu.dist_le_mul x z
    rw [dist_eq_norm] at h ⊢
    change ‖y - u x - (y - u z)‖ ≤ _ 
    rw [show y - u x - (y - u z) = -(u x - u z) by abel, norm_neg]
    exact h
  let x := hv.fixedPoint v
  have hx : y - u x = x := hv.fixedPoint_isFixedPt
  exact ⟨x, calc
    x + u x = (y - u x) + u x := congrArg (fun z => z + u x) hx.symm
    _ = y := sub_add_cancel _ _⟩

lemma near_smooth {d : ℕ} (u : E d → E d)
    (hu : LipschitzWith (1 / 2) u) (hs : ContDiff ℝ ∞ u) :
    ∃ p : SmoothPerm d, ∀ x, p.val x = x + u x := by
  classical
  let F : E d → E d := fun x => x + u x
  let e : Equiv.Perm (E d) := Equiv.ofBijective F (near_bij u hu)
  have hF : ContDiff ℝ ∞ F := contDiff_id.add hs
  have ha : AntilipschitzWith ((1⁻¹ - (1 / 2 : ℝ≥0))⁻¹) F :=
    AntilipschitzWith.id.add_lipschitzWith hu (by norm_num)
  have hi : Continuous (e.symm : E d → E d) := by
    apply LipschitzWith.continuous (K := ((1⁻¹ - (1 / 2 : ℝ≥0))⁻¹))
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := ha.le_mul_dist (e.symm x) (e.symm y)
    change _ ≤ _ * dist (e (e.symm x)) (e (e.symm y)) at h
    simpa only [e.apply_symm_apply] using h
  let H : E d ≃ₜ E d :=
    { toEquiv := e
      continuous_toFun := hF.continuous
      continuous_invFun := hi }
  have hd (x : E d) : ∃ L : E d ≃L[ℝ] E d,
      HasFDerivAt F (L : E d →L[ℝ] E d) x := by
    let D := fderiv ℝ u x
    let A := ContinuousLinearMap.id ℝ (E d) + D
    have hb : LipschitzWith (1 / 2) D :=
      ContinuousLinearMap.lipschitzWith_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hu)
    have hA : Function.Bijective A := near_bij D hb
    let L := ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hA.1) (LinearMap.range_eq_top.mpr hA.2)
    refine ⟨L, ?_⟩
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hasFDerivAt_id x).add ((hs.differentiable (by simp) x).hasFDerivAt)
  choose L hL using hd
  have hinv : ContDiff ℝ ∞ (H.symm : E d → E d) :=
    H.contDiff_symm hL hF
  exact ⟨⟨e, hF, hinv⟩, fun _ => rfl⟩

lemma small_mem {d : ℕ} (G : Subgroup (SmoothPerm d))
    (hc : ∀ (i : Fin d) (g : SmoothPerm d), ChangesOnly i g → g ∈ G)
    (f : SmoothPerm d) (hf : LipschitzWith (1 / 2) (fun x => f.val x - x)) :
    f ∈ G := by
  classical
  let u (k : ℕ) (x : E d) (j : Fin d) :=
    if j.val < k then f.val x j - x j else 0
  have hu (k : ℕ) : LipschitzWith (1 / 2) (u k) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    change ‖u k x j - u k y j‖ ≤ _
    by_cases hj : j.val < k
    · simp only [u, hj, if_true]
      have h := hf.dist_le_mul x y
      rw [dist_eq_norm] at h
      exact (norm_le_pi_norm (f.val x - x - (f.val y - y)) j).trans h
    · simp [u, hj]
  have hs (k : ℕ) : ContDiff ℝ ∞ (u k) := by
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j.val < k
    · simp only [u, hj, if_true]
      exact ((contDiff_apply ℝ ℝ j).comp f.property.1).sub (contDiff_apply ℝ ℝ j)
    · simpa [u, hj] using (contDiff_const : ContDiff ℝ ∞ (fun _ : E d => (0 : ℝ)))
  choose p hp using fun k => near_smooth (u k) (hu k) (hs k)
  have hpk (k : ℕ) (x : E d) (j : Fin d) :
      (p k).val x j = if j.val < k then f.val x j else x j := by
    have h := congrFun (hp k x) j
    change (p k).val x j = x j + u k x j at h
    by_cases hj : j.val < k
    · simp only [u, hj, if_true] at h ⊢
      linarith
    · simp only [u, hj, if_false, add_zero] at h ⊢
      exact h
  have hm (k : ℕ) (hk : k ≤ d) : p k ∈ G := by
    induction k with
    | zero =>
      have he : p 0 = 1 := by
        apply Subtype.ext
        ext x j
        simp [hpk]
      simpa [he] using G.one_mem
    | succ k ih =>
      have hk' : k < d := by omega
      let i : Fin d := ⟨k, hk'⟩
      have hstep : ChangesOnly i (p (k+1) * (p k)⁻¹) := by
        intro x j hj
        let y := (p k).val.symm x
        have hy : (p k).val y = x := (p k).val.apply_symm_apply x
        change (p (k+1)).val y j = x j
        rw [← hy, hpk, hpk]
        have hn : j.val ≠ k := fun h => hj (Fin.ext h)
        have he : (j.val < k+1) = (j.val < k) := propext (by omega)
        simp only [he]
      have h1 := G.mul_mem (hc i _ hstep) (ih (by omega))
      simpa using h1
  have he : p d = f := by
    apply Subtype.ext
    ext x j
    simp [hpk, j.isLt]
  simpa [he] using hm d le_rfl

end OMA.P_mo_357957

theorem OMA.solution : type_of% @OMA.S_mo_357957.main := by
  intro d _ _ X hc ha
  intro f
  let G := (Subgroup.closure X).topologicalClosure
  obtain ⟨g, hg, hfg⟩ := ha f
  have h1 : f * g⁻¹ ∈ G := OMA.P_mo_357957.small_mem G hc _ hfg
  have h2 : g ∈ G := Subgroup.le_topologicalClosure _ hg
  have h := G.mul_mem h1 h2
  change f ∈ G
  simpa using h
