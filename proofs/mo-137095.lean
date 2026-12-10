import OMAStatements.S_mo_137095
import Mathlib

open OMA.S_mo_137095

theorem OMA.solution : type_of% @OMA.S_mo_137095.main := by
  intro N w hN hcont hpos hrad hmax hw0 hpde hmem
  have hcoord : ∀ i : Fin N, coordinateDeriv i w (0 : Point N) = 0 := by
    intro i
    let v : Point N := Pi.single i (1 : ℝ)
    have hlocal : IsLocalMax (fun t : ℝ => w ((0 : Point N) + t • v)) 0 := by
      refine Filter.Eventually.of_forall ?_
      intro t
      simpa using hmax ((0 : Point N) + t • v)
    have hderiv0 : deriv (fun t : ℝ => w ((0 : Point N) + t • v)) 0 = 0 :=
      hlocal.deriv_eq_zero
    simpa [coordinateDeriv, v] using hderiv0

  let a : ℝ := ((N : ℝ) - 2) / 2
  have hdil : dilationMode w (0 : Point N) = a := by
    have hfun : (fun scale : ℝ => dilated w scale (0 : Point N)) =
        fun s : ℝ => Real.rpow s a := by
      funext s
      simp [dilated, hw0, a]
    have hderiv : HasDerivAt (fun s : ℝ => Real.rpow s a) a 1 := by
      have hraw : HasDerivAt (fun s : ℝ => Real.rpow s a)
          (a * Real.rpow (1 : ℝ) (a - 1)) 1 := by
        apply Real.hasDerivAt_rpow_const
        exact Or.inl (by norm_num : (1 : ℝ) ≠ 0)
      simpa [Real.one_rpow, mul_one] using hraw
    calc
      dilationMode w (0 : Point N) = deriv (fun s : ℝ => Real.rpow s a) 1 := by
        simp [dilationMode, hfun]
      _ = a := hderiv.deriv

  have hzero : dilationMode w (0 : Point N) = 0 := by
    let ev : (Point N → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => f (0 : Point N)
        map_add' := by
          intro f g
          simp
        map_smul' := by
          intro c f
          simp }
    have hle : Submodule.span ℝ (Set.range (fun i : Fin N => coordinateDeriv i w)) ≤
        LinearMap.ker ev := by
      rw [Submodule.span_le]
      rintro f ⟨i, rfl⟩
      change ev (coordinateDeriv i w) = 0
      simp [ev, hcoord i]
    have hmemker : ev (dilationMode w) = 0 := by
      have h := hle hmem
      change ev (dilationMode w) = 0 at h
      exact h
    simpa [ev] using hmemker

  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hN
  have ha_pos : 0 < a := by
    dsimp [a]
    nlinarith [hNreal]
  have hne : dilationMode w (0 : Point N) ≠ 0 := by
    rw [hdil]
    exact ne_of_gt ha_pos
  exact hne hzero
