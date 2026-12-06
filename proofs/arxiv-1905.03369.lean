import OMAStatements.S_arxiv_1905_03369
import Mathlib

namespace A1905

open OMA.S_arxiv_1905_03369

abbrev Sm (P : ℝ × ℝ → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P

noncomputable def X (P : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ P p (1, 0)
noncomputable def T (P : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ P p (0, 1)

theorem sm_fderiv {P : ℝ × ℝ → ℝ} (hP : Sm P) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ P) :=
  (contDiff_infty_iff_fderiv.mp hP).2

theorem sm_diff {P : ℝ × ℝ → ℝ} (hP : Sm P) : Differentiable ℝ P :=
  (contDiff_infty_iff_fderiv.mp hP).1

theorem sm_X {P : ℝ × ℝ → ℝ} (hP : Sm P) : Sm (X P) :=
  (sm_fderiv hP).clm_apply contDiff_const

theorem sm_T {P : ℝ × ℝ → ℝ} (hP : Sm P) : Sm (T P) :=
  (sm_fderiv hP).clm_apply contDiff_const

theorem hX {P : ℝ × ℝ → ℝ} (hP : Sm P) (y s : ℝ) :
    HasDerivAt (fun y => P (y, s)) (X P (y, s)) y := by
  have h1 : HasDerivAt (fun y : ℝ => ((y, s) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
  exact ((sm_diff hP) (y, s)).hasFDerivAt.comp_hasDerivAt y h1

theorem hT {P : ℝ × ℝ → ℝ} (hP : Sm P) (y s : ℝ) :
    HasDerivAt (fun s => P (y, s)) (T P (y, s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((y, s) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) s :=
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  exact ((sm_diff hP) (y, s)).hasFDerivAt.comp_hasDerivAt s h1

theorem dX {P : ℝ × ℝ → ℝ} (hP : Sm P) (s : ℝ) :
    deriv (fun y => P (y, s)) = fun y => X P (y, s) := by
  funext y; exact (hX hP y s).deriv

theorem symm {P : ℝ × ℝ → ℝ} (hP : Sm P) (p : ℝ × ℝ) : T (X P) p = X (T P) p := by
  have hs : IsSymmSndFDerivAt ℝ P p :=
    (hP.contDiffAt).isSymmSndFDerivAt (by simp; first | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.mpr le_top)
  have hd : DifferentiableAt ℝ (fderiv ℝ P) p := ((sm_fderiv hP).differentiable (by simp)) p
  unfold X T
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, fderiv_const_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add]
  exact hs _ _

theorem kdv_gen (q : ℝ → ℝ → ℝ) (hq : Sm (fun p : ℝ × ℝ => q p.1 p.2)) (hm : IsMKdV q)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : IsKdV (fun x t => q x t ^ 2 + σ * dx q x t) := by
  set Q : ℝ × ℝ → ℝ := fun p => q p.1 p.2 with hQdef
  have q0s : Sm Q := hq
  have q1s := sm_X q0s
  have q2s := sm_X q1s
  have q3s := sm_X q2s
  have q4s := sm_X q3s
  have tqs := sm_T q0s
  have hdx : ∀ y s, dx q y s = X Q (y, s) := fun y s => (hX q0s y s).deriv
  have hdt : ∀ y s, dt q y s = T Q (y, s) := fun y s => (hT q0s y s).deriv
  have hdxxx : ∀ y s, dxxx q y s = X (X (X Q)) (y, s) := by
    intro y s
    unfold dxxx
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have e0 : (fun y => q y s) = fun y => Q (y, s) := rfl
    rw [e0, dX q0s, dX q1s, dX q2s]
  have mk : ∀ y s, T Q (y, s) = 6 * Q (y, s) ^ 2 * X Q (y, s) - X (X (X Q)) (y, s) := by
    intro y s
    have := hm y s
    rw [hdt, hdx, hdxxx] at this
    have e : q y s = Q (y, s) := rfl
    rw [e] at this
    linarith
  intro x t
  -- mixed derivative
  have hmix : T (X Q) (x, t) = 12 * Q (x, t) * X Q (x, t) ^ 2 + 6 * Q (x, t) ^ 2 * X (X Q) (x, t)
      - X (X (X (X Q))) (x, t) := by
    rw [symm q0s]
    have e : (fun y => T Q (y, t)) = fun y => 6 * Q (y, t) ^ 2 * X Q (y, t) - X (X (X Q)) (y, t) := by
      funext y; exact mk y t
    have hd : HasDerivAt (fun y => 6 * Q (y, t) ^ 2 * X Q (y, t) - X (X (X Q)) (y, t))
        (6 * (2 * Q (x, t) * X Q (x, t)) * X Q (x, t) + 6 * Q (x, t) ^ 2 * X (X Q) (x, t)
          - X (X (X (X Q))) (x, t)) x := by
      have a0 := hX q0s x t
      have a1 := hX q1s x t
      have a3 := hX q3s x t
      have h : HasDerivAt (fun y => 6 * Q (y, t) ^ 2 * X Q (y, t) - X (X (X Q)) (y, t))
          (6 * ((2 : ℕ) * Q (x, t) ^ (2 - 1) * X Q (x, t)) * X Q (x, t) + 6 * Q (x, t) ^ 2 * X (X Q) (x, t)
            - X (X (X (X Q))) (x, t)) x :=
        (((a0.pow 2).const_mul 6).mul a1).sub a3
      convert h using 1
      push_cast
      ring
    have := (hX tqs x t).deriv
    rw [← this, e, hd.deriv]
    ring
  -- the function u in slices
  have hu_x : ∀ s, (fun y => q y s ^ 2 + σ * dx q y s) = fun y => Q (y, s) ^ 2 + σ * X Q (y, s) := by
    intro s; funext y; rw [hdx]
  have hu_t : (fun s => q x s ^ 2 + σ * dx q x s) = fun s => Q (x, s) ^ 2 + σ * X Q (x, s) := by
    funext s; rw [hdx]
  -- dt u
  have hDt : dt (fun x t => q x t ^ 2 + σ * dx q x t) x t =
      2 * Q (x, t) * T Q (x, t) + σ * T (X Q) (x, t) := by
    show deriv (fun s => q x s ^ 2 + σ * dx q x s) t = _
    rw [hu_t]
    have h : HasDerivAt (fun s => Q (x, s) ^ 2 + σ * X Q (x, s))
        ((2 : ℕ) * Q (x, t) ^ (2 - 1) * T Q (x, t) + σ * T (X Q) (x, t)) t :=
      ((hT q0s x t).pow 2).add ((hT q1s x t).const_mul σ)
    rw [h.deriv]
    push_cast; ring
  -- x derivatives as functions
  have g1 : deriv (fun y => Q (y, t) ^ 2 + σ * X Q (y, t)) =
      fun y => 2 * Q (y, t) * X Q (y, t) + σ * X (X Q) (y, t) := by
    funext y
    have h : HasDerivAt (fun y => Q (y, t) ^ 2 + σ * X Q (y, t))
        ((2 : ℕ) * Q (y, t) ^ (2 - 1) * X Q (y, t) + σ * X (X Q) (y, t)) y :=
      ((hX q0s y t).pow 2).add ((hX q1s y t).const_mul σ)
    rw [h.deriv]; push_cast; ring
  have g2 : deriv (fun y => 2 * Q (y, t) * X Q (y, t) + σ * X (X Q) (y, t)) =
      fun y => 2 * X Q (y, t) ^ 2 + 2 * Q (y, t) * X (X Q) (y, t) + σ * X (X (X Q)) (y, t) := by
    funext y
    have h : HasDerivAt (fun y => 2 * Q (y, t) * X Q (y, t) + σ * X (X Q) (y, t))
        (2 * X Q (y, t) * X Q (y, t) + 2 * Q (y, t) * X (X Q) (y, t) + σ * X (X (X Q)) (y, t)) y :=
      (((hX q0s y t).const_mul 2).mul (hX q1s y t)).add ((hX q2s y t).const_mul σ)
    rw [h.deriv]; ring
  have g3 : deriv (fun y => 2 * X Q (y, t) ^ 2 + 2 * Q (y, t) * X (X Q) (y, t) + σ * X (X (X Q)) (y, t)) x =
      6 * X Q (x, t) * X (X Q) (x, t) + 2 * Q (x, t) * X (X (X Q)) (x, t) + σ * X (X (X (X Q))) (x, t) := by
    have h : HasDerivAt (fun y => 2 * X Q (y, t) ^ 2 + 2 * Q (y, t) * X (X Q) (y, t) + σ * X (X (X Q)) (y, t))
        (2 * ((2 : ℕ) * X Q (x, t) ^ (2 - 1) * X (X Q) (x, t)) +
          (2 * X Q (x, t) * X (X Q) (x, t) + 2 * Q (x, t) * X (X (X Q)) (x, t)) +
          σ * X (X (X (X Q))) (x, t)) x :=
      ((((hX q1s x t).pow 2).const_mul 2).add (((hX q0s x t).const_mul 2).mul (hX q2s x t))).add
        ((hX q3s x t).const_mul σ)
    rw [h.deriv]; push_cast; ring
  have hDx : dx (fun x t => q x t ^ 2 + σ * dx q x t) x t =
      2 * Q (x, t) * X Q (x, t) + σ * X (X Q) (x, t) := by
    show deriv (fun y => q y t ^ 2 + σ * dx q y t) x = _
    rw [hu_x, g1]
  have hDxxx : dxxx (fun x t => q x t ^ 2 + σ * dx q x t) x t =
      6 * X Q (x, t) * X (X Q) (x, t) + 2 * Q (x, t) * X (X (X Q)) (x, t) + σ * X (X (X (X Q))) (x, t) := by
    show iteratedDeriv 3 (fun y => q y t ^ 2 + σ * dx q y t) x = _
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hu_x, g1, g2, g3]
  rw [hDt, hDx, hDxxx, hmix, mk x t]
  show _ - 6 * (q x t ^ 2 + σ * dx q x t) * _ + _ = 0
  rw [hdx]
  have e : q x t = Q (x, t) := rfl
  rw [e]
  rcases hσ with rfl | rfl <;> ring

end A1905

open OMA.S_arxiv_1905_03369 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hq hm
  have e1 : (fun x t => q x t ^ 2 - dx q x t) = fun x t => q x t ^ 2 + (-1) * dx q x t := by
    funext x t; ring
  have e2 : (fun x t => q x t ^ 2 + dx q x t) = fun x t => q x t ^ 2 + 1 * dx q x t := by
    funext x t; ring
  rw [e1, e2]
  exact ⟨A1905.kdv_gen q hq hm (-1) (Or.inr rfl), A1905.kdv_gen q hq hm 1 (Or.inl rfl)⟩
