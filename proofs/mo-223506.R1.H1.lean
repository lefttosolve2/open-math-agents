import OMAReductions.R_mo_223506_R1
import Mathlib

-- The signed-superlevel argument follows Mateusz Kwaśnicki (MO 223506).
open Set Filter Topology InnerProductSpace Laplacian

namespace HarmonicSuperlevel

private lemma second_nonpos {g : ℝ → ℝ} (hc : ContinuousAt g 0)
    (hm : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have heq : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hm, hmin] with z hz hz' using le_antisymm hz hz'
  have hz := heq.deriv.deriv_eq
  simp at hz
  linarith

private lemma dir_second {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) (x v : EuclideanSpace ℝ (Fin N)) :
    deriv (deriv (fun s : ℝ => u (x + s • v))) 0 = fderiv ℝ (fderiv ℝ u) x v v := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have h1 : deriv (fun s : ℝ => u (x + s • v)) = fun s => fderiv ℝ u (x + s • v) v := by
    funext s
    exact ((hd _).hasFDerivAt.comp_hasDerivAt s (hpath s)).deriv
  rw [h1]
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • v))
      (fderiv ℝ (fderiv ℝ u) x v) 0 := by
    have := (hd2 (x + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hpath 0)
    rw [zero_smul, add_zero] at this
    exact this
  exact (h2.clm_apply (hasDerivAt_const (0:ℝ) v)).deriv.trans (by simp)

private lemma lap_nonpos {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiff ℝ 2 u) {x} (hm : IsLocalMax u x) : Δ u x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin N) ℝ)]
  apply Finset.sum_nonpos
  intro j _
  set v := EuclideanSpace.basisFun (Fin N) ℝ j
  have hg : IsLocalMax (fun s : ℝ => u (x + s • v)) 0 := by
    have hh : IsLocalMax u ((fun s : ℝ => x + s • v) 0) := by
      have : (fun s : ℝ => x + s • v) 0 = x := by simp
      rw [this]; exact hm
    exact IsLocalMax.comp_continuous (g := fun s : ℝ => x + s • v) (b := 0) hh (by fun_prop)
  have hc : ContinuousAt (fun s : ℝ => u (x + s • v)) 0 :=
    (hu.continuous.comp (by fun_prop : Continuous fun s : ℝ => x + s • v)).continuousAt
  have h := second_nonpos hc hg
  rw [dir_second hu x v] at h
  rw [iteratedFDeriv_two_apply]
  simpa using h

private lemma lap_norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    Δ (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ 2) x = 2 * (N : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  let I : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := innerSL ℝ
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ 2) = ⇑(I + I) := by
    funext y; rw [fderiv_norm_sq, two_smul]; rfl
  have h (j : Fin N) : iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ 2)
      x ![b j, b j] = 2 := by
    rw [iteratedFDeriv_two_apply, hf, ContinuousLinearMap.fderiv]
    have h1 : I (b j) (b j) = 1 := by
      change inner ℝ (b j) (b j) = 1
      rw [real_inner_self_eq_norm_sq, b.norm_eq_one]; norm_num
    change I (b j) (b j) + I (b j) (b j) = 2
    rw [h1]; norm_num
  simp [h, mul_comm]

private lemma signed {N : ℕ} (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (hu : ∀ y, HarmonicAt u y) (M : ℝ) {x} (hx : M < u x) :
    ∃ C : Set _, C ⊆ {y | M < u y} ∧ x ∈ C ∧ IsConnected C ∧
      ∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K := by
  classical
  have hc : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.mpr fun y => (hu y).1
  let S := {y | M < u y}
  let C := connectedComponentIn S x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCS : C ⊆ S := connectedComponentIn_subset _ _
  have hop : IsOpen C := (isOpen_lt continuous_const hc.continuous).connectedComponentIn
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  refine ⟨C, hCS, hxC, hconn, ?_⟩
  intro K hK
  by_contra! hk
  have hcompact : IsCompact (closure C) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hk hK.isClosed)
  have hxc := subset_closure hxC
  let q := fun y : EuclideanSpace ℝ (Fin N) => ‖y‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_norm_sq ℝ
  obtain ⟨b, hb, hbound⟩ := hcompact.exists_isMaxOn ⟨x, hxc⟩ hq.continuous.continuousOn
  let e := (u x - M) / (q b + 1)
  have hqb : 0 ≤ q b := sq_nonneg _
  have he : 0 < e := div_pos (sub_pos.mpr hx) (by linarith)
  have heq : e * (q b + 1) = u x - M := div_mul_cancel₀ _ (by linarith)
  let F := u + e • q
  have hF : ContDiff ℝ 2 F := hc.add (hq.const_smul e)
  obtain ⟨z, hz, hzmax⟩ := hcompact.exists_isMaxOn ⟨x, hxc⟩ hF.continuous.continuousOn
  have hzx : F x ≤ F z := hzmax hxc
  have hzbound : q z ≤ q b := hbound hz
  have hzS : z ∈ S := by
    change M < u z
    change u x + e * q x ≤ u z + e * q z at hzx
    have hqx : 0 ≤ q x := sq_nonneg _
    nlinarith [mul_nonneg he.le hqx, mul_le_mul_of_nonneg_left hzbound he.le]
  have hins : IsPreconnected (insert z C) :=
    hconn.2.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
  have hzC : z ∈ C := hins.subset_connectedComponentIn (mem_insert_of_mem _ hxC)
    (insert_subset hzS hCS) (mem_insert _ _)
  have hloc : IsLocalMax F z :=
    hzmax.isLocalMax (Filter.mem_of_superset (hop.mem_nhds hzC) subset_closure)
  have hbad := lap_nonpos hF hloc
  change Δ (u + e • q) z ≤ 0 at hbad
  have hqe : ContDiffAt ℝ 2 (e • q) z := hq.contDiffAt.const_smul e
  rw [hc.contDiffAt.laplacian_add hqe, laplacian_smul e hq.contDiffAt,
    (hu z).2.eq_of_nhds] at hbad
  have hl : Δ q z = 2 * (N : ℝ) := lap_norm z
  rw [hl] at hbad
  simp only [Pi.zero_apply, smul_eq_mul, zero_add] at hbad
  have : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  nlinarith [mul_pos he this]

end HarmonicSuperlevel

theorem OMA.solution : OMA.R_mo_223506_R1.H1 := by
  intro N hN u hu M _ x hx
  change M < |u x| at hx
  rcases lt_abs.mp hx with hp | hn
  · obtain ⟨C, hC, hxc, hconn, hesc⟩ := HarmonicSuperlevel.signed hN u hu M hp
    exact ⟨C, fun y hy => show M < |u y| from lt_of_lt_of_le (hC hy) (le_abs_self _), hxc, hconn, hesc⟩
  · obtain ⟨C, hC, hxc, hconn, hesc⟩ := HarmonicSuperlevel.signed hN (-u)
        (fun y => (hu y).neg) M (x := x) (by simpa using hn)
    exact ⟨C, fun y hy => show M < |u y| from lt_of_lt_of_le (hC hy) (neg_le_abs _), hxc, hconn, hesc⟩
