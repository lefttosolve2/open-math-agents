import OMAStatements.S_mo_211499
import Mathlib.Tactic

namespace OMA.P_mo_211499

open OMA.S_mo_211499

private lemma cos2_periodic : Function.Periodic (fun t : ℝ => Real.cos (2 * t)) (2 * Real.pi) := by
  intro t
  dsimp only
  have h : 2 * (t + 2 * Real.pi) = 2 * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [h, Real.cos_periodic.nat_mul 2]

private lemma dimH_slice (m : ℕ) :
    dimH ({p : Torus (m + 1) | p 0 = 0} : Set (Torus (m + 1))) = (m : ENNReal) := by
  let g : (Fin m → ℝ) → Torus (m + 1) :=
    fun y => Fin.cons (0 : AddCircle (2 * Real.pi)) (fun j => (y j : AddCircle (2 * Real.pi)))
  have hrange : Set.range g = {p : Torus (m + 1) | p 0 = 0} := by
    ext p
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      simp [g]
    · intro hp0
      have hsurj : ∀ j : Fin m, ∃ r : ℝ, (r : AddCircle (2 * Real.pi)) = p j.succ :=
        fun j => QuotientAddGroup.mk_surjective (p j.succ)
      choose y hy using hsurj
      refine ⟨y, ?_⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [g, hp0]
      · intro j
        simp [g, hy j]
  have hlip : LipschitzWith 1 g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [g, dist_nonneg]
    · intro j
      simp only [g, Fin.cons_succ]
      have hsub : dist (y₁ j : AddCircle (2 * Real.pi)) (y₂ j : AddCircle (2 * Real.pi)) ≤
          dist (y₁ j) (y₂ j) := by
        rw [dist_eq_norm, dist_eq_norm]
        exact QuotientAddGroup.norm_mk_le_norm
      exact hsub.trans (dist_le_pi_dist y₁ y₂ j)
  have hupper : dimH ({p : Torus (m + 1) | p 0 = 0} : Set (Torus (m + 1))) ≤ (m : ENNReal) := by
    rw [← hrange, ← Set.image_univ]
    calc dimH (g '' Set.univ)
        ≤ dimH (Set.univ : Set (Fin m → ℝ)) := hlip.dimH_image_le Set.univ
      _ = (m : ENNReal) := Real.dimH_univ_pi_fin m
  let U : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hU_ne : U.Nonempty := ⟨fun _ => (1 / 2 : ℝ), fun _ _ => by norm_num⟩
  have hU_dim : dimH U = (m : ENNReal) := by
    have hint : (interior U).Nonempty := by rwa [hU_open.interior_eq]
    rw [Real.dimH_of_nonempty_interior hint, Module.finrank_fin_fun]
  have hiso : Isometry (fun u : U => g u.1) := by
    rw [isometry_iff_dist_eq]
    intro u₁ u₂
    apply le_antisymm
    · simpa [Subtype.dist_eq] using hlip.dist_le_mul u₁.1 u₂.1
    · change dist u₁.1 u₂.1 ≤ dist (g u₁.1) (g u₂.1)
      rw [dist_pi_le_iff dist_nonneg]
      intro j
      have h1 : u₁.1 j ∈ Set.Ioo (0 : ℝ) 1 := u₁.2 j (Set.mem_univ j)
      have h2 : u₂.1 j ∈ Set.Ioo (0 : ℝ) 1 := u₂.2 j (Set.mem_univ j)
      have hlt : |u₁.1 j - u₂.1 j| ≤ |2 * Real.pi| / 2 := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have habs : |u₁.1 j - u₂.1 j| < 1 :=
          abs_sub_lt_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
        rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        linarith
      have hdist : dist (u₁.1 j : AddCircle (2 * Real.pi)) (u₂.1 j : AddCircle (2 * Real.pi)) =
          dist (u₁.1 j) (u₂.1 j) := by
        rw [dist_eq_norm, Real.dist_eq, ← QuotientAddGroup.mk_sub]
        exact (@AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (u₁.1 j - u₂.1 j)
          (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mpr hlt
      calc dist (u₁.1 j) (u₂.1 j)
          = dist (g u₁.1 j.succ) (g u₂.1 j.succ) := by simp [g, hdist]
        _ ≤ dist (g u₁.1) (g u₂.1) := dist_le_pi_dist (g u₁.1) (g u₂.1) j.succ
  have hlower : (m : ENNReal) ≤ dimH ({p : Torus (m + 1) | p 0 = 0} : Set (Torus (m + 1))) := by
    have hsub : (fun u : U => g u.1) '' Set.univ ⊆ {p : Torus (m + 1) | p 0 = 0} := by
      rintro _ ⟨u, _, rfl⟩
      simp [g]
    have hU_univ : dimH (Set.univ : Set U) = dimH U := by
      have hval : Isometry (Subtype.val : U → (Fin m → ℝ)) := isometry_subtype_coe
      have himg : (Subtype.val : U → (Fin m → ℝ)) '' Set.univ = U := by simp
      exact (hval.dimH_image Set.univ).symm.trans (by rw [himg])
    calc (m : ENNReal) = dimH U := hU_dim.symm
      _ = dimH (Set.univ : Set U) := hU_univ.symm
      _ = dimH ((fun u : U => g u.1) '' Set.univ) := (hiso.dimH_image Set.univ).symm
      _ ≤ dimH ({p : Torus (m + 1) | p 0 = 0} : Set (Torus (m + 1))) := dimH_mono hsub
  exact le_antisymm hupper hlower

lemma main_proof : type_of% @OMA.S_mo_211499.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let φ₁ : Torus (m + 1) → ℝ := fun p => cos2_periodic.lift (p 0)
  let φ₂ : Torus (m + 1) → ℝ := fun p => -(Real.cos_periodic.lift (p 0))
  have hφ₁_comp : (φ₁ ∘ proj (m + 1)) = fun x : Fin (m + 1) → ℝ => Real.cos (2 * x 0) := by
    ext x
    simp [φ₁, proj, Function.Periodic.lift_coe]
  have hφ₂_comp : (φ₂ ∘ proj (m + 1)) = fun x : Fin (m + 1) → ℝ => -Real.cos (x 0) := by
    ext x
    simp [φ₂, proj, Function.Periodic.lift_coe]
  have hφ₁_eig : IsEigenfunction φ₁ 4 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hφ₁_comp]
      fun_prop
    · refine ⟨proj (m + 1) 0, ?_⟩
      change (φ₁ ∘ proj (m + 1)) 0 ≠ 0
      rw [hφ₁_comp]
      norm_num
    · intro x
      rw [hφ₁_comp, laplacian]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · have hupd : (fun t : ℝ => Real.cos (2 * Function.update x 0 t 0)) = fun t : ℝ => Real.cos (2 * t) := by
          ext t; simp
        rw [hupd, iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv (fun t : ℝ => Real.cos (2 * t)) = fun t : ℝ => -2 * Real.sin (2 * t) := by
          ext t
          have h := ((hasDerivAt_id' t).const_mul 2).cos
          exact (h.congr_deriv (by ring)).deriv
        rw [hd1]
        have hd2 : HasDerivAt (fun t : ℝ => -2 * Real.sin (2 * t)) (-4 * Real.cos (2 * x 0)) (x 0) := by
          have h := (((hasDerivAt_id' (x 0)).const_mul 2).sin).const_mul (-2)
          exact h.congr_deriv (by ring)
        exact hd2.deriv
      · intro i _ hi0
        have hupd : (fun t : ℝ => Real.cos (2 * Function.update x i t 0)) = fun _ : ℝ => Real.cos (2 * x 0) := by
          ext t; simp [Function.update_of_ne (Ne.symm hi0)]
        rw [hupd, iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hφ₂_eig : IsEigenfunction φ₂ 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hφ₂_comp]
      fun_prop
    · refine ⟨proj (m + 1) 0, ?_⟩
      change (φ₂ ∘ proj (m + 1)) 0 ≠ 0
      rw [hφ₂_comp]
      norm_num
    · intro x
      rw [hφ₂_comp, laplacian]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · have hupd : (fun t : ℝ => -Real.cos (Function.update x 0 t 0)) = fun t : ℝ => -Real.cos t := by
          ext t; simp
        rw [hupd, iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv (fun t : ℝ => -Real.cos t) = fun t : ℝ => Real.sin t := by
          ext t
          have h : HasDerivAt (fun s : ℝ => -Real.cos s) (Real.sin t) t := by
            simpa [neg_neg] using ((Real.hasDerivAt_cos t).const_mul (-1)).congr_deriv (by ring)
          exact h.deriv
        rw [hd1]
        have hd2 : HasDerivAt Real.sin (Real.cos (x 0)) (x 0) := Real.hasDerivAt_sin (x 0)
        simp [hd2.deriv]
      · intro i _ hi0
        have hupd : (fun t : ℝ => -Real.cos (Function.update x i t 0)) = fun _ : ℝ => -Real.cos (x 0) := by
          ext t; simp [Function.update_of_ne (Ne.symm hi0)]
        rw [hupd, iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_ne : ∃ p : Torus (m + 1), φ₁ p + φ₂ p ≠ 0 := by
    refine ⟨proj (m + 1) (fun _ => Real.pi), ?_⟩
    change (φ₁ ∘ proj (m + 1)) (fun _ => Real.pi) + (φ₂ ∘ proj (m + 1)) (fun _ => Real.pi) ≠ 0
    rw [hφ₁_comp, hφ₂_comp]
    simp [Real.cos_two_pi, Real.cos_pi]
  have hsing : singularSet (fun p => φ₁ p + φ₂ p) = {p : Torus (m + 1) | p 0 = 0} := by
    have hcomp : ((fun p => φ₁ p + φ₂ p) ∘ proj (m + 1)) =
        fun x : Fin (m + 1) → ℝ => Real.cos (2 * x 0) - Real.cos (x 0) := by
      ext x
      have h1 := congrFun hφ₁_comp x
      have h2 := congrFun hφ₂_comp x
      dsimp only [Function.comp_apply] at h1 h2 ⊢
      rw [h1, h2]
      ring
    have hfderiv : ∀ x : Fin (m + 1) → ℝ,
        fderiv ℝ ((fun p => φ₁ p + φ₂ p) ∘ proj (m + 1)) x =
        (-2 * Real.sin (2 * x 0) + Real.sin (x 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin (m + 1)) := by
      intro x
      rw [hcomp]
      have h0 : HasFDerivAt (fun y : Fin (m + 1) → ℝ => y 0)
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (m + 1))) x :=
        hasFDerivAt_apply (0 : Fin (m + 1)) x
      have h1 : HasDerivAt (fun t : ℝ => Real.cos (2 * t) - Real.cos t)
          (-2 * Real.sin (2 * x 0) + Real.sin (x 0)) (x 0) := by
        have ha := ((hasDerivAt_id' (x 0)).const_mul 2).cos
        have hb := Real.hasDerivAt_cos (x 0)
        exact (ha.sub hb).congr_deriv (by ring)
      have hc := h1.comp_hasFDerivAt x h0
      exact hc.fderiv
    ext p
    simp only [singularSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp0, hgrad⟩
      have hsurj : ∀ i : Fin (m + 1), ∃ r : ℝ, (r : AddCircle (2 * Real.pi)) = p i :=
        fun i => QuotientAddGroup.mk_surjective (p i)
      choose x hx using hsurj
      have hproj : proj (m + 1) x = p := funext hx
      have hval : Real.cos (2 * x 0) - Real.cos (x 0) = 0 := by
        have := congrFun hcomp x
        dsimp only [Function.comp_apply] at this
        rw [hproj, hp0] at this
        exact this.symm
      have hdf : (-2 * Real.sin (2 * x 0) + Real.sin (x 0)) = 0 := by
        have hg := hgrad x hproj
        rw [hfderiv x] at hg
        have h1 := congrArg (fun L => L (Pi.single 0 1)) hg
        simpa using h1
      have hcos_eq : Real.cos (x 0) = 1 := by
        rw [Real.cos_two_mul] at hval
        rw [Real.sin_two_mul] at hdf
        have hfac : (2 * Real.cos (x 0) + 1) * (Real.cos (x 0) - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hc | hc
        · have hcos_neg : Real.cos (x 0) = -(1 / 2 : ℝ) := by linarith
          have hsin0 : Real.sin (x 0) = 0 := by
            rw [hcos_neg] at hdf
            linarith
          have hpyth := Real.sin_sq_add_cos_sq (x 0)
          rw [hsin0, hcos_neg] at hpyth
          norm_num at hpyth
        · linarith
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (x 0)).mp hcos_eq
      rw [← hx 0, ← hk]
      exact (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mpr ⟨k, by simp [zsmul_eq_mul]⟩
    · intro hp0
      refine ⟨?_, ?_⟩
      · have h0 : p 0 = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by simpa using hp0
        simp only [φ₁, φ₂, h0, Function.Periodic.lift_coe]
        norm_num
      · intro x hx
        have hx0 : (x 0 : AddCircle (2 * Real.pi)) = 0 := by
          have := congrFun hx 0
          simpa [proj, hp0] using this
        obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hx0
        rw [hfderiv x, ← hk, zsmul_eq_mul]
        have hs1 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
          rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
          exact Real.sin_int_mul_pi (2 * k)
        have hs2 : Real.sin (2 * ((k : ℝ) * (2 * Real.pi))) = 0 := by
          rw [show 2 * ((k : ℝ) * (2 * Real.pi)) = ((4 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
          exact Real.sin_int_mul_pi (4 * k)
        rw [hs1, hs2]
        simp
  refine ⟨φ₁, φ₂, 4, 1, by norm_num, by norm_num, by norm_num, hφ₁_eig, hφ₂_eig, hsum_ne, ?_, ?_⟩
  · rw [hsing, dimH_slice m]
    simp
  · rw [hsing, dimH_slice m]
    have hlt : m + 1 - 2 < m := by omega
    exact_mod_cast hlt

end OMA.P_mo_211499

theorem OMA.solution : type_of% @OMA.S_mo_211499.main :=
  OMA.P_mo_211499.main_proof
