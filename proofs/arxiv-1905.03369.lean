import OMAStatements.S_arxiv_1905_03369
import Mathlib

open OMA.S_arxiv_1905_03369

private lemma partial_comm (q : ℝ → ℝ → ℝ)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q p.1 p.2)) (x t : ℝ) :
    dt (dx q) x t = dx (dt q) x t := by
  let F : ℝ × ℝ → ℝ := fun p => q p.1 p.2
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := hq
  have hdx_eq : ∀ y s, dx q y s = fderiv ℝ F (y, s) (1, 0) := by
    intro y s
    have h1 : HasFDerivAt F (fderiv ℝ F (y, s)) (y, s) :=
      (hF.differentiable (by simp) (y, s)).hasFDerivAt
    have h2 : HasDerivAt (fun z : ℝ => (z, s)) (1, 0) y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
    exact (h1.comp_hasDerivAt y h2).deriv
  have hdt_eq : ∀ y s, dt q y s = fderiv ℝ F (y, s) (0, 1) := by
    intro y s
    have h1 : HasFDerivAt F (fderiv ℝ F (y, s)) (y, s) :=
      (hF.differentiable (by simp) (y, s)).hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ => (y, r)) (0, 1) s :=
      (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
    exact (h1.comp_hasDerivAt s h2).deriv
  have hF' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ F) :=
    hF.fderiv_right (by simp)
  have h1 : HasDerivAt (fun s => dx q x s) (fderiv ℝ (fderiv ℝ F) (x, t) (0, 1) (1, 0)) t := by
    have hev : (fun s => dx q x s) = fun s => (fderiv ℝ F (x, s)) (1, 0) :=
      funext (fun s => hdx_eq x s)
    rw [hev]
    have hd1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x, t)) (x, t) :=
      (hF'.differentiable (by simp) (x, t)).hasFDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hd3 := hd1.comp_hasDerivAt t hd2
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t hd3
  have h2 : HasDerivAt (fun y => dt q y t) (fderiv ℝ (fderiv ℝ F) (x, t) (1, 0) (0, 1)) x := by
    have hev : (fun y => dt q y t) = fun y => (fderiv ℝ F (y, t)) (0, 1) :=
      funext (fun y => hdt_eq y t)
    rw [hev]
    have hd1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x, t)) (x, t) :=
      (hF'.differentiable (by simp) (x, t)).hasFDerivAt
    have hd2 : HasDerivAt (fun y : ℝ => (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hd3 := hd1.comp_hasDerivAt x hd2
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x hd3
  have hsym := ((hF.contDiffAt (x := (x, t))).isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) (0, 1) (1, 0)
  change deriv (fun s => dx q x s) t = deriv (fun y => dt q y t) x
  rw [h1.deriv, h2.deriv, hsym]

private lemma contDiff_deriv_of_smooth {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) := by
  have heq : deriv f = fun x => fderiv ℝ f x 1 := by
    ext x
    exact (hf.differentiable (by simp) x).hasFDerivAt.hasDerivAt.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hf.fderiv_right (by simp))

private lemma miura_minus (q : ℝ → ℝ → ℝ)
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q p.1 p.2)) (hm : IsMKdV q) :
    IsKdV (fun x t => q x t ^ 2 - dx q x t) := by
  intro x t
  have hslice_x : ∀ s, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => q y s) := fun s =>
    hq.comp (contDiff_id.prodMk contDiff_const)
  have hslice_t : ∀ y, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => q y s) := fun y =>
    hq.comp (contDiff_const.prodMk contDiff_id)
  have hdx_cont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => dx q p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ => dx q p.1 p.2) =
        fun p => fderiv ℝ (fun r : ℝ × ℝ => q r.1 r.2) p (1, 0) := by
      ext ⟨y, s⟩
      have h1 : HasFDerivAt (fun r : ℝ × ℝ => q r.1 r.2)
          (fderiv ℝ (fun r : ℝ × ℝ => q r.1 r.2) (y, s)) (y, s) :=
        (hq.differentiable (by simp) (y, s)).hasFDerivAt
      have h2 : HasDerivAt (fun z : ℝ => (z, s)) (1, 0) y :=
        (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
      exact (h1.comp_hasDerivAt y h2).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hq.fderiv_right (by simp))
  have hdt_cont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => dt q p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ => dt q p.1 p.2) =
        fun p => fderiv ℝ (fun r : ℝ × ℝ => q r.1 r.2) p (0, 1) := by
      ext ⟨y, s⟩
      have h1 : HasFDerivAt (fun r : ℝ × ℝ => q r.1 r.2)
          (fderiv ℝ (fun r : ℝ × ℝ => q r.1 r.2) (y, s)) (y, s) :=
        (hq.differentiable (by simp) (y, s)).hasFDerivAt
      have h2 : HasDerivAt (fun z : ℝ => (y, z)) (0, 1) s :=
        (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
      exact (h1.comp_hasDerivAt s h2).deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hq.fderiv_right (by simp))
  let q0 : ℝ → ℝ := fun y => q y t
  let q1 : ℝ → ℝ := deriv q0
  let q2 : ℝ → ℝ := deriv q1
  let q3 : ℝ → ℝ := deriv q2
  let q4 : ℝ → ℝ := deriv q3
  have hq0_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q0 := hslice_x t
  have hq1_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q1 := contDiff_deriv_of_smooth hq0_sm
  have hq2_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q2 := contDiff_deriv_of_smooth hq1_sm
  have hq3_sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q3 := contDiff_deriv_of_smooth hq2_sm
  have hq1_eq : ∀ y, q1 y = dx q y t := fun _ => rfl
  have hq3_eq : ∀ y, q3 y = dxxx q y t := fun y => by
    dsimp only [q3, q2, q1, dxxx]
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hd_q0 : ∀ y, HasDerivAt q0 (q1 y) y := fun y =>
    (hq0_sm.differentiable (by simp) y).hasDerivAt
  have hd_q1 : ∀ y, HasDerivAt q1 (q2 y) y := fun y =>
    (hq1_sm.differentiable (by simp) y).hasDerivAt
  have hd_q2 : ∀ y, HasDerivAt q2 (q3 y) y := fun y =>
    (hq2_sm.differentiable (by simp) y).hasDerivAt
  have hd_q3 : ∀ y, HasDerivAt q3 (q4 y) y := fun y =>
    (hq3_sm.differentiable (by simp) y).hasDerivAt
  let u0 : ℝ → ℝ := fun y => q0 y ^ 2 - q1 y
  have hu0_eq : u0 = fun y => q y t ^ 2 - dx q y t := rfl
  have hd_u0 : ∀ y, HasDerivAt u0 (2 * q0 y * q1 y - q2 y) y := fun y => by
    have hsq : HasDerivAt (fun z => q0 z ^ 2) (2 * q0 y * q1 y) y := by
      have h := (hd_q0 y).pow 2
      have heq : ((2 : ℕ) : ℝ) * q0 y ^ (2 - 1) * q1 y = 2 * q0 y * q1 y := by norm_num
      rwa [heq] at h
    exact hsq.sub (hd_q1 y)
  have hu1_eq : deriv u0 = fun y => 2 * q0 y * q1 y - q2 y := funext fun y => (hd_u0 y).deriv
  have hd_u1 : ∀ y, HasDerivAt (deriv u0) (2 * q1 y ^ 2 + 2 * q0 y * q2 y - q3 y) y := fun y => by
    rw [hu1_eq]
    have h1 : HasDerivAt (fun z => 2 * q0 z * q1 z) (2 * q1 y * q1 y + 2 * q0 y * q2 y) y :=
      ((hd_q0 y).const_mul 2).mul (hd_q1 y)
    have h2 := h1.sub (hd_q2 y)
    have heq : 2 * q1 y * q1 y + 2 * q0 y * q2 y - q3 y = 2 * q1 y ^ 2 + 2 * q0 y * q2 y - q3 y := by ring
    rwa [heq] at h2
  have hu2_eq : deriv (deriv u0) = fun y => 2 * q1 y ^ 2 + 2 * q0 y * q2 y - q3 y :=
    funext fun y => (hd_u1 y).deriv
  have hd_u2 : HasDerivAt (deriv (deriv u0)) (6 * q1 x * q2 x + 2 * q0 x * q3 x - q4 x) x := by
    rw [hu2_eq]
    have hsq : HasDerivAt (fun z => 2 * q1 z ^ 2) (4 * q1 x * q2 x) x := by
      have h := ((hd_q1 x).pow 2).const_mul 2
      have heq : 2 * (((2 : ℕ) : ℝ) * q1 x ^ (2 - 1) * q2 x) = 4 * q1 x * q2 x := by norm_num; ring
      rwa [heq] at h
    have hmul : HasDerivAt (fun z => 2 * q0 z * q2 z) (2 * q1 x * q2 x + 2 * q0 x * q3 x) x :=
      ((hd_q0 x).const_mul 2).mul (hd_q2 x)
    have h := (hsq.add hmul).sub (hd_q3 x)
    have heq : 4 * q1 x * q2 x + (2 * q1 x * q2 x + 2 * q0 x * q3 x) - q4 x =
        6 * q1 x * q2 x + 2 * q0 x * q3 x - q4 x := by ring
    rwa [heq] at h
  have hu_dx : dx (fun y s => q y s ^ 2 - dx q y s) x t = 2 * q0 x * q1 x - q2 x := by
    change deriv u0 x = _
    exact (hd_u0 x).deriv
  have hu_dxxx : dxxx (fun y s => q y s ^ 2 - dx q y s) x t =
      6 * q1 x * q2 x + 2 * q0 x * q3 x - q4 x := by
    change iteratedDeriv 3 u0 x = _
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    exact hd_u2.deriv
  have hu_dt : dt (fun y s => q y s ^ 2 - dx q y s) x t =
      2 * q0 x * dt q x t - dt (dx q) x t := by
    have hd_qt : HasDerivAt (fun s => q x s) (dt q x t) t :=
      ((hslice_t x).differentiable (by simp) t).hasDerivAt
    have hd_dxt : HasDerivAt (fun s => dx q x s) (dt (dx q) x t) t :=
      ((hdx_cont.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
    have hsq : HasDerivAt (fun s => q x s ^ 2) (2 * q0 x * dt q x t) t := by
      have h := hd_qt.pow 2
      have heq : ((2 : ℕ) : ℝ) * q x t ^ (2 - 1) * dt q x t = 2 * q0 x * dt q x t := by
        dsimp only [q0]; norm_num
      rwa [heq] at h
    exact (hsq.sub hd_dxt).deriv
  have hmkdv_dx : dx (dt q) x t - (12 * q0 x * q1 x ^ 2 + 6 * q0 x ^ 2 * q2 x) + q4 x = 0 := by
    have h0fun : (fun y => dt q y t - 6 * q0 y ^ 2 * q1 y + q3 y) = fun _ => (0 : ℝ) := by
      ext y; simpa [q0, hq1_eq, hq3_eq] using hm y t
    have hd_dt : HasDerivAt (fun y => dt q y t) (dx (dt q) x t) x :=
      ((hdt_cont.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x).hasDerivAt
    have hsq : HasDerivAt (fun y => 6 * q0 y ^ 2 * q1 y)
        (12 * q0 x * q1 x ^ 2 + 6 * q0 x ^ 2 * q2 x) x := by
      have h1 := ((hd_q0 x).pow 2).const_mul 6
      have h2 : HasDerivAt (fun y => 6 * q0 y ^ 2 * q1 y)
          (6 * (((2 : ℕ) : ℝ) * q0 x ^ (2 - 1) * q1 x) * q1 x + 6 * q0 x ^ 2 * q2 x) x :=
        h1.mul (hd_q1 x)
      have heq : 6 * (((2 : ℕ) : ℝ) * q0 x ^ (2 - 1) * q1 x) * q1 x + 6 * q0 x ^ 2 * q2 x =
          12 * q0 x * q1 x ^ 2 + 6 * q0 x ^ 2 * q2 x := by norm_num; ring
      rwa [heq] at h2
    have hsum : HasDerivAt (fun y => dt q y t - 6 * q0 y ^ 2 * q1 y + q3 y)
        (dx (dt q) x t - (12 * q0 x * q1 x ^ 2 + 6 * q0 x ^ 2 * q2 x) + q4 x) x :=
      (hd_dt.sub hsq).add (hd_q3 x)
    have hderiv0 := hsum.deriv
    rw [h0fun, deriv_const] at hderiv0
    exact hderiv0.symm
  have hmkdv_pt : dt q x t - 6 * q0 x ^ 2 * q1 x + q3 x = 0 := by
    simpa [q0, hq1_eq, hq3_eq] using hm x t
  have hcomm := partial_comm q hq x t
  rw [hu_dt, hu_dx, hu_dxxx, hcomm]
  dsimp only
  rw [← hq1_eq x]
  change 2 * q0 x * dt q x t - dx (dt q) x t -
      6 * (q0 x ^ 2 - q1 x) * (2 * q0 x * q1 x - q2 x) +
      (6 * q1 x * q2 x + 2 * q0 x * q3 x - q4 x) = 0
  linear_combination 2 * q0 x * hmkdv_pt - hmkdv_dx

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hq hm
  refine ⟨miura_minus q hq hm, ?_⟩
  let q' : ℝ → ℝ → ℝ := fun x t => -q x t
  have hq' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => q' p.1 p.2) := hq.neg
  have hdx_neg : ∀ x t, dx q' x t = -dx q x t := fun x t => by
    dsimp [dx, q']; rw [show (fun y => -q y t) = -(fun y => q y t) from rfl, deriv.neg]
  have hdt_neg : ∀ x t, dt q' x t = -dt q x t := fun x t => by
    dsimp [dt, q']; rw [show (fun s => -q x s) = -(fun s => q x s) from rfl, deriv.neg]
  have hdxxx_neg : ∀ x t, dxxx q' x t = -dxxx q x t := fun x t => by
    dsimp [dxxx, q']
    rw [show (fun y => -q y t) = -(fun y => q y t) from rfl, iteratedDeriv_neg]
  have hm' : IsMKdV q' := fun x t => by
    rw [hdt_neg, hdx_neg, hdxxx_neg]
    dsimp [q']
    linear_combination -hm x t
  have hkdv' := miura_minus q' hq' hm'
  have heq : (fun x t => q' x t ^ 2 - dx q' x t) = fun x t => q x t ^ 2 + dx q x t := by
    ext x t
    rw [hdx_neg]
    dsimp [q']
    ring
  rwa [heq] at hkdv'
