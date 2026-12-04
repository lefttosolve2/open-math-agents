import OMAStatements.S_mo_23454
open OMA.S_mo_23454

theorem OMA.solution : type_of% @OMA.S_mo_23454.main := by
  let A : P → P := fun _ => (0, 0)
  let B : P → P := fun p => (0, p.1)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · exact contDiff_const
  · exact contDiff_const.prodMk contDiff_fst
  rintro ⟨g, k, hg, hk, hleft, hright, h⟩
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hx (x y z : ℝ) :
      HasDerivAt (fun t : ℝ => g ((t, y), z)) 0 x := by
    have hp : HasDerivAt (fun t : ℝ => ((t, y), z)) (((1, 0), 0) : E) x :=
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)).prodMk
        (hasDerivAt_const x z)
    have he : fderiv ℝ g ((x, y), z) (((1, 0), 0) : E) = 0 := by
      simpa [A, B, liftV] using h ((x, y), z) (1, 0)
    rw [← he]
    exact (hd ((x, y), z)).hasFDerivAt.comp_hasDerivAt x hp
  have hy (x y z : ℝ) :
      HasDerivAt (fun t : ℝ => g ((x, t), z)) (g ((x, y), z) * x) y := by
    have hp : HasDerivAt (fun t : ℝ => ((x, t), z)) (((0, 1), 0) : E) y :=
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).prodMk
        (hasDerivAt_const y z)
    have he : fderiv ℝ g ((x, y), z) (((0, 1), 0) : E) =
        g ((x, y), z) * x := by
      simpa [A, B, liftV] using h ((x, y), z) (0, 1)
    rw [← he]
    exact (hd ((x, y), z)).hasFDerivAt.comp_hasDerivAt y hp
  have hsame (y z : ℝ) : g ((0, y), z) = g ((1, y), z) := by
    exact is_const_of_deriv_eq_zero
      (fun x => (hx x y z).differentiableAt) (fun x => (hx x y z).deriv) 0 1
  have hz (z : ℝ) : g ((1, 0), z) = 0 := by
    have hfun : (fun t : ℝ => g ((0, t), z)) = fun t : ℝ => g ((1, t), z) :=
      funext fun y => hsame y z
    have hzero := (hy 0 0 z).deriv
    rw [hfun, (hy 1 0 z).deriv] at hzero
    simpa using hzero
  have h0 := hleft ((1, 0) : P) 0
  have h1 := hleft ((1, 0) : P) 1
  rw [hz 0] at h0
  rw [hz 1] at h1
  exact zero_ne_one (h0.symm.trans h1)
