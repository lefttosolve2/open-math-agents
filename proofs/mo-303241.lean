import OMAStatements.S_mo_303241
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_303241.main := by
  constructor
  · intro x u v hu hv
    have hu' : u 2 = x 1 * u 0 := by
      dsimp [OMA.S_mo_303241.alpha] at hu
      linarith
    have hv' : v 2 = x 1 * v 0 := by
      dsimp [OMA.S_mo_303241.alpha] at hv
      linarith
    dsimp [OMA.S_mo_303241.Omega]
    rw [hu', hv']
    ring
  · intro U hU f hf hp x hx
    let e : Fin 3 → (Fin 3 → ℝ) := fun i => Pi.single i 1
    let Q (y : Fin 3 → ℝ) :
        (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
      fderiv ℝ (fderiv ℝ f) y
    have hA (y : Fin 3 → ℝ) (hy : y ∈ U) :
        fderiv ℝ f y (e 0) + y 1 * fderiv ℝ f y (e 2) + y 2 * f y = 0 := by
      have h := hp y hy (e 0 + y 1 • e 2) (by
        simp [OMA.S_mo_303241.alpha, e])
      simpa [OMA.S_mo_303241.omega, e] using h
    have hB (y : Fin 3 → ℝ) (hy : y ∈ U) :
        fderiv ℝ f y (e 1) = 0 := by
      have h := hp y hy (e 1) (by
        simp [OMA.S_mo_303241.alpha, e])
      simpa [OMA.S_mo_303241.omega, e] using h
    have hfAt (y : Fin 3 → ℝ) (hy : y ∈ U) : ContDiffAt ℝ 2 f y :=
      hf.contDiffAt (hU.mem_nhds hy)
    have hDdiff (y : Fin 3 → ℝ) (hy : y ∈ U) :
        DifferentiableAt ℝ (fderiv ℝ f) y := by
      have htwo : ContDiffAt ℝ (1 + 1) f y := by
        norm_num
        exact hfAt y hy
      have hD : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
        htwo.fderiv_right (by norm_num)
      exact hD.differentiableAt (by norm_num)
    have hfix (y : Fin 3 → ℝ) (hy : y ∈ U) (w : Fin 3 → ℝ) :
        HasFDerivAt (fun z : Fin 3 → ℝ => fderiv ℝ f z w) ((Q y).flip w) y := by
      simpa [Q] using
        (hDdiff y hy).hasFDerivAt.clm_apply (hasFDerivAt_const (x := y) w)
    have hsymm (y : Fin 3 → ℝ) (hy : y ∈ U) (a b : Fin 3 → ℝ) :
        Q y a b = Q y b a := by
      have hs : IsSymmSndFDerivAt ℝ f y :=
        (hfAt y hy).isSymmSndFDerivAt (by norm_num)
      simpa [Q] using hs a b
    have hcoord (y : Fin 3 → ℝ) (i : Fin 3) :
        HasFDerivAt (fun z : Fin 3 → ℝ => z i)
          (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) y :=
      (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    have hzero (y : Fin 3 → ℝ) (hy : y ∈ U) (g : (Fin 3 → ℝ) → ℝ)
        (hg : ∀ z ∈ U, g z = 0) : fderiv ℝ g y = 0 := by
      have heq : g =ᶠ[nhds y] (fun _ => 0) := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact hg z hz
      simpa using heq.fderiv_eq
    have hQzero (y : Fin 3 → ℝ) (hy : y ∈ U) (w : Fin 3 → ℝ)
        (hw : ∀ z ∈ U, fderiv ℝ f z w = 0) (v : Fin 3 → ℝ) :
        Q y v w = 0 := by
      have h0 := hzero y hy (fun z => fderiv ℝ f z w) hw
      have hder := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L v)
        ((hfix y hy w).fderiv)
      calc
        Q y v w = fderiv ℝ (fun z => fderiv ℝ f z w) y v := by
          simpa using hder.symm
        _ = 0 := by simp [h0]
    have hAcalc (y : Fin 3 → ℝ) (hy : y ∈ U) (z : Fin 3 → ℝ) :
        fderiv ℝ (fun t : Fin 3 → ℝ =>
          fderiv ℝ f t (e 0) + t 1 * fderiv ℝ f t (e 2) + t 2 * f t) y z =
          Q y z (e 0) + z 1 * fderiv ℝ f y (e 2) + y 1 * Q y z (e 2) +
            (z 2 * f y + y 2 * fderiv ℝ f y z) := by
      have h : HasFDerivAt (fun t : Fin 3 → ℝ =>
          fderiv ℝ f t (e 0) + t 1 * fderiv ℝ f t (e 2) + t 2 * f t) _ y :=
        ((hfix y hy (e 0)).add
          ((hcoord y 1).mul (hfix y hy (e 2)))).add
          ((hcoord y 2).mul
            ((hfAt y hy).differentiableAt (by norm_num)).hasFDerivAt)
      have hz := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L z) h.fderiv
      simp at hz
      linear_combination hz
    have hD2 (y : Fin 3 → ℝ) (hy : y ∈ U) : fderiv ℝ f y (e 2) = 0 := by
      have hcalc := hAcalc y hy (e 1)
      have h0 := hzero y hy (fun t : Fin 3 → ℝ =>
        fderiv ℝ f t (e 0) + t 1 * fderiv ℝ f t (e 2) + t 2 * f t) hA
      rw [h0] at hcalc
      have hcalc' :
          0 = Q y (e 1) (e 0) + fderiv ℝ f y (e 2) + y 1 * Q y (e 1) (e 2) := by
        simpa [e, hB y hy] using hcalc
      have hq0 : Q y (e 1) (e 0) = 0 := by
        rw [hsymm y hy (e 1) (e 0)]
        exact hQzero y hy (e 1) hB (e 0)
      have hq2 : Q y (e 1) (e 2) = 0 := by
        rw [hsymm y hy (e 1) (e 2)]
        exact hQzero y hy (e 1) hB (e 2)
      rw [hq0, hq2] at hcalc'
      simpa using hcalc'.symm
    have hC (y : Fin 3 → ℝ) (hy : y ∈ U) :
        fderiv ℝ f y (e 0) + y 2 * f y = 0 := by
      have h := hA y hy
      rw [hD2 y hy] at h
      simpa using h
    have h : HasFDerivAt (fun t : Fin 3 → ℝ =>
        fderiv ℝ f t (e 0) + t 2 * f t) _ x :=
      (hfix x hx (e 0)).add
        ((hcoord x 2).mul
          ((hfAt x hx).differentiableAt (by norm_num)).hasFDerivAt)
    have hcalc := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (e 2)) h.fderiv
    have h0 := hzero x hx (fun t : Fin 3 → ℝ =>
      fderiv ℝ f t (e 0) + t 2 * f t) hC
    rw [h0] at hcalc
    have hcalc' : 0 = Q x (e 2) (e 0) + f x := by
      simpa [e, hD2 x hx] using hcalc
    have hq : Q x (e 2) (e 0) = 0 := by
      rw [hsymm x hx (e 2) (e 0)]
      exact hQzero x hx (e 2) hD2 (e 0)
    rw [hq] at hcalc'
    simpa using hcalc'.symm
