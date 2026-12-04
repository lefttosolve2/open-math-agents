import OMAStatements.S_mo_441273

namespace OMA.P_mo_441273

open OMA.S_mo_441273 Set
open scoped ContDiff

theorem disproof : ¬ (type_of% @OMA.S_mo_441273.main) := by
  intro h
  -- Take Y = 1 and w v t = 1 - Real.smoothTransition (t - v)
  let φ : ℝ → ℝ := fun u => 1 - Real.smoothTransition u
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    contDiff_const.sub Real.smoothTransition.contDiff
  have hφ_le0 : ∀ u : ℝ, u ≤ 0 → φ u = 1 := fun u hu => by
    dsimp only [φ]
    rw [Real.smoothTransition.zero_of_nonpos hu, sub_zero]
  have hφ_ge1 : ∀ u : ℝ, 1 ≤ u → φ u = 0 := fun u hu => by
    dsimp only [φ]
    rw [Real.smoothTransition.one_of_one_le hu, sub_self]
  let w : ℝ → ℝ → ℝ := fun v t => φ (t - v)
  have hcut : Cutoff 1 w := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      exact hφ_smooth.comp (contDiff_id.sub contDiff_const)
    · intro t
      exact hφ_smooth.comp (contDiff_const.sub contDiff_id)
    · intro v t _ htv
      exact hφ_le0 (t - v) (by linarith)
    · intro v t htv
      exact hφ_ge1 (t - v) (by linarith)
    · intro n
      have hcont_n : Continuous (iteratedDeriv n φ) :=
        hφ_smooth.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) 1) hcont_n.continuousOn
      refine ⟨max M 1 + 1, by positivity, fun v t => ?_⟩
      rw [one_pow, div_one]
      have hshift_all : ∀ (k : ℕ) (x : ℝ),
          iteratedDeriv k (fun u => φ (u - v)) x = iteratedDeriv k φ (x - v) := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have hfun : iteratedDeriv k (fun u => φ (u - v)) = fun u => iteratedDeriv k φ (u - v) :=
            funext ih
          rw [hfun]
          have hdk : DifferentiableAt ℝ (iteratedDeriv k φ) (x - v) :=
            (hφ_smooth.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) (x - v))
          have hdsub : HasDerivAt (fun u : ℝ => u - v) 1 x := by
            have h := (hasDerivAt_id x).sub (hasDerivAt_const x v)
            rwa [sub_zero] at h
          have hcomp := hdk.hasDerivAt.comp x hdsub
          have hres := hcomp.deriv
          rw [mul_one] at hres
          exact hres
      have hshift : iteratedDeriv n (w v) t = iteratedDeriv n φ (t - v) := hshift_all n t
      rw [hshift]
      by_cases hu : t - v ∈ Icc (0 : ℝ) 1
      · exact (hM (t - v) hu).trans (by linarith [le_max_left M 1])
      · rcases n with _ | n
        · simp only [iteratedDeriv_zero]
          have h01 : t - v < 0 ∨ 1 < t - v := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hu
            exact hu
          rcases h01 with hlt | hgt
          · rw [hφ_le0 _ hlt.le, Real.norm_eq_abs, abs_one]
            linarith [le_max_right M 1]
          · rw [hφ_ge1 _ hgt.le, norm_zero]
            positivity
        · have hzero : iteratedDeriv (n + 1) φ (t - v) = 0 := by
            have h01 : t - v < 0 ∨ 1 < t - v := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hu
              exact hu
            rcases h01 with hlt | hgt
            · have hev : φ =ᶠ[nhds (t - v)] fun _ => (1 : ℝ) := by
                filter_upwards [Iio_mem_nhds hlt] with u (hu' : u < 0)
                exact hφ_le0 u hu'.le
              rw [hev.iteratedDeriv_eq (n + 1), iteratedDeriv_const, if_neg (Nat.succ_ne_zero n)]
            · have hev : φ =ᶠ[nhds (t - v)] fun _ => (0 : ℝ) := by
                filter_upwards [Ioi_mem_nhds hgt] with u (hu' : 1 < u)
                exact hφ_ge1 u hu'.le
              rw [hev.iteratedDeriv_eq (n + 1), iteratedDeriv_const, if_neg (Nat.succ_ne_zero n)]
          rw [hzero, norm_zero]
          positivity
  obtain ⟨C, hC_pos, hbound⟩ := h 1 zero_lt_one w hcut
  -- By MVT on [0, 1], there is u₀ ∈ (0, 1) with deriv φ u₀ = -1
  have hmvt : ∃ u₀ ∈ Ioo (0 : ℝ) 1, deriv φ u₀ = (φ 1 - φ 0) / (1 - 0) :=
    exists_deriv_eq_slope φ zero_lt_one hφ_smooth.continuous.continuousOn
      (fun x _ => (hφ_smooth.differentiable (by simp) x).differentiableWithinAt)
  obtain ⟨u₀, _, hu₀⟩ := hmvt
  rw [hφ_ge1 1 le_rfl, hφ_le0 0 le_rfl] at hu₀
  norm_num at hu₀
  -- Pick v = C + 2 > 1 and t = v + u₀
  let v : ℝ := C + 2
  have hv1 : 1 < v := by linarith
  have hderiv_v : deriv (fun x => w x (v + u₀)) v = -deriv φ u₀ := by
    have hd1 : HasDerivAt (fun x : ℝ => v + u₀ - x) (-1) v := by
      have hsub := (hasDerivAt_const v (v + u₀)).sub (hasDerivAt_id v)
      rw [zero_sub] at hsub
      exact hsub
    have hd2 : HasDerivAt φ (deriv φ u₀) (v + u₀ - v) := by
      rw [add_sub_cancel_left]
      exact (hφ_smooth.differentiable (by simp) u₀).hasDerivAt
    have hcomp := hd2.comp v hd1
    have hres := hcomp.deriv
    change deriv (fun x => w x (v + u₀)) v = deriv φ u₀ * (-1) at hres
    linarith
  have hle := hbound v (v + u₀) hv1
  rw [hderiv_v, hu₀, neg_neg, Real.norm_eq_abs, abs_one] at hle
  have hv_pos : 0 < v := by linarith
  have := (le_div_iff₀ hv_pos).mp hle
  linarith

end OMA.P_mo_441273

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) :=
  OMA.P_mo_441273.disproof
