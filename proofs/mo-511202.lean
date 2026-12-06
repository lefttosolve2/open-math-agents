import OMAStatements.S_mo_511202

/-!
# Disproof of mo-511202

Source: https://mathoverflow.net/questions/511202
Credit: @kent234535

At `a01 = 1, a02 = -1, a10 = 1`, we have `a10 ≠ 0`, `a01 ≠ 0`, and `a02 = -(a10 / a01)`,
yet the system `x' = y^2`, `y' = -y^2 + y + x` admits no non-constant real-analytic first
integral on any connected open neighborhood `U` of `(0, 0)`:
changing coordinates via `u = y + x` (`G(x, u) = H(x, u - x)`), the PDE becomes
`(u - x)^2 ∂_x G + u ∂_u G = 0`. Differentiating `k` times in `u` at `u = 0` shows
`f_0(x) = H(0, 0)` and `x^2 f_k'(x) + k f_k(x) = 0` for `k ≥ 1`. Integrating on `(0, r)`
with factor `e^{-k / x}` forces `f_k(x) = 0` on `(0, r)`, so `G` is constant on an open
rectangle inside `U`, hence constant on all of `U` by the identity principle.
-/

namespace OMA.P_mo_511202

open OMA.S_mo_511202

section Helpers

open Filter Topology

private noncomputable def dx (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (1, 0)

private noncomputable def du (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ F p (0, 1)

private lemma contDiffOn_dx {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ⊤ F W) : ContDiffOn ℝ ⊤ (dx F) W := by
  intro p hp
  exact (((hF.contDiffAt (hW.mem_nhds hp)).fderiv_right (m := ⊤) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

private lemma contDiffOn_du {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ⊤ F W) : ContDiffOn ℝ ⊤ (du F) W := by
  intro p hp
  exact (((hF.contDiffAt (hW.mem_nhds hp)).fderiv_right (m := ⊤) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

private lemma du_dx_eq_dx_du {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ⊤ F W) {p : ℝ × ℝ} (hp : p ∈ W) :
    du (dx F) p = dx (du F) p := by
  have hFp : ContDiffAt ℝ ⊤ F p := hF.contDiffAt (hW.mem_nhds hp)
  have hfd_p : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
    ((hFp.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h1 : fderiv ℝ (dx F) p (0, 1) = fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) := by
    have hcomp : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℝ (1, 0)) (fderiv ℝ F q))
        ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp p hfd_p
    have hcomp' : HasFDerivAt (dx F)
        ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ F) p)) p := hcomp
    simpa using congr_fun (congr_arg DFunLike.coe hcomp'.fderiv) (0, 1)
  have h2 : fderiv ℝ (du F) p (1, 0) = fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1) := by
    have hcomp : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℝ (0, 1)) (fderiv ℝ F q))
        ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp p hfd_p
    have hcomp' : HasFDerivAt (du F)
        ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp (fderiv ℝ (fderiv ℝ F) p)) p := hcomp
    simpa using congr_fun (congr_arg DFunLike.coe hcomp'.fderiv) (1, 0)
  have hsymm : IsSymmSndFDerivAt ℝ F p := hFp.isSymmSndFDerivAt (by simp)
  dsimp [du, dx]
  rw [h1, h2]
  exact hsymm.eq (0, 1) (1, 0)

private lemma hasDerivAt_slice_u {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ⊤ F W) {x u : ℝ} (hxu : (x, u) ∈ W) :
    HasDerivAt (fun v => F (x, v)) (du F (x, u)) u := by
  have hFdiff : DifferentiableAt ℝ F (x, u) :=
    (hF.contDiffAt (hW.mem_nhds hxu)).differentiableAt (by simp)
  have hlin : HasDerivAt (fun v : ℝ => (x, v)) (0, 1) u := by
    simpa using (hasDerivAt_const u x).prodMk (hasDerivAt_id u)
  exact hFdiff.hasFDerivAt.comp_hasDerivAt u hlin

private lemma hasDerivAt_slice_x {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ⊤ F W) {x u : ℝ} (hxu : (x, u) ∈ W) :
    HasDerivAt (fun t => F (t, u)) (dx F (x, u)) x := by
  have hFdiff : DifferentiableAt ℝ F (x, u) :=
    (hF.contDiffAt (hW.mem_nhds hxu)).differentiableAt (by simp)
  have hlin : HasDerivAt (fun t : ℝ => (t, u)) (1, 0) x := by
    simpa using (hasDerivAt_id x).prodMk (hasDerivAt_const x u)
  exact hFdiff.hasFDerivAt.comp_hasDerivAt x hlin

private lemma iteratedDeriv_u_succ_du (k : ℕ) {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ ⊤ F W)
    {r : ℝ} (hr : ∀ t ∈ Set.Ioo (-r) r, ∀ s ∈ Set.Ioo (-r) r, (t, s) ∈ W)
    {x u : ℝ} (hx : x ∈ Set.Ioo (-r) r) (hu : u ∈ Set.Ioo (-r) r) :
    iteratedDeriv (k + 1) (fun v => F (x, v)) u =
      iteratedDeriv k (fun v => du F (x, v)) u := by
  rw [iteratedDeriv_succ']
  have hev : ∀ᶠ v in 𝓝 u, deriv (fun s => F (x, s)) v = du F (x, v) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (hasDerivAt_slice_u hW hF (hr x hx v hv)).deriv
  exact Filter.EventuallyEq.iteratedDeriv_eq k hev

private lemma hasDerivAt_iteratedDeriv_u (k : ℕ) :
    ∀ (F : ℝ × ℝ → ℝ) {W : Set (ℝ × ℝ)} (hW : IsOpen W), ContDiffOn ℝ ⊤ F W →
      ∀ {r : ℝ}, 0 < r → (∀ t ∈ Set.Ioo (-r) r, ∀ s ∈ Set.Ioo (-r) r, (t, s) ∈ W) →
        ∀ x ∈ Set.Ioo (-r) r,
          HasDerivAt (fun t => iteratedDeriv k (fun v => F (t, v)) 0)
            (iteratedDeriv k (fun v => dx F (x, v)) 0) x := by
  induction k with
  | zero =>
    intro F W hW hF r hr0 hr x hx
    simp only [iteratedDeriv_zero]
    exact hasDerivAt_slice_x hW hF (hr x hx 0 ⟨neg_lt_zero.mpr hr0, hr0⟩)
  | succ k ih =>
    intro F W hW hF r hr0 hr x hx
    have hdu : ContDiffOn ℝ ⊤ (du F) W := contDiffOn_du hW hF
    have hdx : ContDiffOn ℝ ⊤ (dx F) W := contDiffOn_dx hW hF
    have ih_du := ih (du F) hW hdu hr0 hr x hx
    have hev : ∀ t ∈ Set.Ioo (-r) r,
        iteratedDeriv (k + 1) (fun v => F (t, v)) 0 =
          iteratedDeriv k (fun v => du F (t, v)) 0 := by
      intro t ht
      exact iteratedDeriv_u_succ_du k hW hF hr ht ⟨neg_lt_zero.mpr hr0, hr0⟩
    have hev_nhds : (fun t => iteratedDeriv (k + 1) (fun v => F (t, v)) 0) =ᶠ[𝓝 x]
        (fun t => iteratedDeriv k (fun v => du F (t, v)) 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact hev t ht
    have hRHS : iteratedDeriv k (fun v => dx (du F) (x, v)) 0 =
        iteratedDeriv (k + 1) (fun v => dx F (x, v)) 0 := by
      rw [iteratedDeriv_u_succ_du k hW hdx hr hx ⟨neg_lt_zero.mpr hr0, hr0⟩]
      refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr0, hr0⟩] with v hv
      exact (du_dx_eq_dx_du hW hF (hr x hx v hv)).symm
    rw [← hRHS]
    exact ih_du.congr_of_eventuallyEq hev_nhds

private lemma contDiffAt_slice_u {F : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ⊤ F W) {x u : ℝ} (hxu : (x, u) ∈ W) :
    ContDiffAt ℝ ⊤ (fun v => F (x, v)) u := by
  have h1 : ContDiffAt ℝ ⊤ (fun v : ℝ => (x, v)) u :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (hF.contDiffAt (hW.mem_nhds hxu)).comp u h1

private lemma contDiffAt_iteratedDeriv_1d (k : ℕ) :
    ∀ {B : ℝ → ℝ} {u : ℝ}, ContDiffAt ℝ ⊤ B u → ContDiffAt ℝ ⊤ (iteratedDeriv k B) u := by
  induction k with
  | zero =>
    intro B u hB
    simpa [iteratedDeriv_zero] using hB
  | succ k ih =>
    intro B u hB
    have hderiv : ContDiffAt ℝ ⊤ (deriv B) u := by
      have h := (hB.fderiv_right (m := ⊤) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
      have h_eq : deriv B = fun v => fderiv ℝ B v 1 := funext fun v => rfl
      rw [h_eq]
      exact h
    have h_eq : iteratedDeriv (k + 1) B = iteratedDeriv k (deriv B) := iteratedDeriv_succ'
    rw [h_eq]
    exact ih hderiv

private lemma iteratedDeriv_mul_id_at (k : ℕ) :
    ∀ (B : ℝ → ℝ) (u : ℝ), ContDiffAt ℝ ⊤ B u →
      iteratedDeriv k (fun v => v * B v) u =
        u * iteratedDeriv k B u + (k : ℝ) * iteratedDeriv (k - 1) B u := by
  induction k with
  | zero =>
    intro B u _
    simp
  | succ k ih =>
    intro B u hB
    have hevB : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ⊤ B v := hB.eventually (by simp)
    have hderiv_at : ∀ᶠ v in 𝓝 u,
        iteratedDeriv k (fun w => w * B w) v =
          v * iteratedDeriv k B v + (k : ℝ) * iteratedDeriv (k - 1) B v := by
      filter_upwards [hevB] with v hv
      exact ih B v hv
    rw [iteratedDeriv_succ]
    have hB_k : DifferentiableAt ℝ (iteratedDeriv k B) u :=
      (contDiffAt_iteratedDeriv_1d k hB).differentiableAt (by simp)
    have hB_km1 : DifferentiableAt ℝ (iteratedDeriv (k - 1) B) u :=
      (contDiffAt_iteratedDeriv_1d (k - 1) hB).differentiableAt (by simp)
    have hd : HasDerivAt (fun v => v * iteratedDeriv k B v + (k : ℝ) * iteratedDeriv (k - 1) B v)
        (u * iteratedDeriv (k + 1) B u + ((k + 1 : ℕ) : ℝ) * iteratedDeriv k B u) u := by
      have h1 : HasDerivAt (fun v => v * iteratedDeriv k B v)
          (1 * iteratedDeriv k B u + u * deriv (iteratedDeriv k B) u) u :=
        (hasDerivAt_id u).mul hB_k.hasDerivAt
      have h2 : HasDerivAt (fun v => (k : ℝ) * iteratedDeriv (k - 1) B v)
          ((k : ℝ) * deriv (iteratedDeriv (k - 1) B) u) u :=
        hB_km1.hasDerivAt.const_mul (k : ℝ)
      cases k with
      | zero =>
        refine (h1.fun_add h2).congr_deriv ?_
        have hdm : deriv (iteratedDeriv 0 B) u = iteratedDeriv 1 B u :=
          (congr_fun iteratedDeriv_succ u).symm
        rw [hdm]
        simp [zero_mul, add_zero, one_mul, add_comm]
      | succ m =>
        refine (h1.fun_add h2).congr_deriv ?_
        have hdm : deriv (iteratedDeriv m B) u = iteratedDeriv (m + 1) B u :=
          (congr_fun iteratedDeriv_succ u).symm
        have hdmp1 : deriv (iteratedDeriv (m + 1) B) u = iteratedDeriv (m + 2) B u :=
          (congr_fun iteratedDeriv_succ u).symm
        simp only [Nat.add_sub_cancel]
        rw [hdm, hdmp1]
        push_cast
        ring
    have hd' := hd.congr_of_eventuallyEq hderiv_at
    simpa [Nat.add_sub_cancel] using hd'.deriv

private lemma iteratedDeriv_mul_id_zero (k : ℕ) {B : ℝ → ℝ} (hB : ContDiffAt ℝ ⊤ B 0) :
    iteratedDeriv (k + 1) (fun v => v * B v) 0 =
      ((k + 1 : ℕ) : ℝ) * iteratedDeriv k B 0 := by
  have := iteratedDeriv_mul_id_at (k + 1) B 0 hB
  simpa using this

private lemma iteratedDeriv_mul_sq_zero (k : ℕ) {B : ℝ → ℝ} (hB : ContDiffAt ℝ ⊤ B 0) :
    iteratedDeriv k (fun v => v ^ 2 * B v) 0 =
      match k with
      | 0 => 0
      | 1 => 0
      | m + 2 => ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * iteratedDeriv m B 0 := by
  have hB1 : ContDiffAt ℝ ⊤ (fun v => v * B v) 0 := contDiffAt_id.mul hB
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero =>
      have h0 : (fun v => v ^ 2 * B v) = (fun v => v * (v * B v)) := by ext v; ring
      rw [h0, iteratedDeriv_mul_id_zero 0 hB1]
      simp
    | succ m =>
      have h0 : (fun v => v ^ 2 * B v) = (fun v => v * (v * B v)) := by ext v; ring
      rw [h0, iteratedDeriv_mul_id_zero (m + 1) hB1, iteratedDeriv_mul_id_zero m hB]
      push_cast
      ring

private lemma iteratedDeriv_quad_mul_zero (k : ℕ) (x : ℝ) {B : ℝ → ℝ} (hB : ContDiffAt ℝ ⊤ B 0) :
    iteratedDeriv k (fun v => (v - x) ^ 2 * B v) 0 =
      x ^ 2 * iteratedDeriv k B 0 +
      (match k with
        | 0 => 0
        | m + 1 => -2 * x * ((m + 1 : ℕ) : ℝ) * iteratedDeriv m B 0) +
      (match k with
        | 0 => 0
        | 1 => 0
        | m + 2 => ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * iteratedDeriv m B 0) := by
  have h1 : ContDiffAt ℝ ⊤ (fun v => x ^ 2 * B v) 0 := contDiffAt_const.mul hB
  have h2 : ContDiffAt ℝ ⊤ (fun v => (-2 * x) * (v * B v)) 0 :=
    contDiffAt_const.mul (contDiffAt_id.mul hB)
  have h3 : ContDiffAt ℝ ⊤ (fun v => v ^ 2 * B v) 0 :=
    (contDiffAt_id.pow 2).mul hB
  let f1 : ℝ → ℝ := fun v => x ^ 2 * B v
  let f2 : ℝ → ℝ := fun v => (-2 * x) * (v * B v)
  let f3 : ℝ → ℝ := fun v => v ^ 2 * B v
  have hf1_cd : ContDiffAt ℝ k f1 0 := h1.of_le (by simp)
  have hf2_cd : ContDiffAt ℝ k f2 0 := h2.of_le (by simp)
  have hf3_cd : ContDiffAt ℝ k f3 0 := h3.of_le (by simp)
  have hf23_cd : ContDiffAt ℝ k (f2 + f3) 0 := hf2_cd.add hf3_cd
  have h_step1 := iteratedDeriv_add hf1_cd hf23_cd
  have h_step2 := iteratedDeriv_add hf2_cd hf3_cd
  have heq : (fun v => (v - x) ^ 2 * B v) = f1 + (f2 + f3) := by
    ext v; dsimp [f1, f2, f3]; ring
  rw [heq, h_step1, h_step2]
  have hf1 : iteratedDeriv k f1 0 = x ^ 2 * iteratedDeriv k B 0 := by
    have : f1 = x ^ 2 • B := by ext v; simp [f1, smul_eq_mul]
    rw [this, iteratedDeriv_const_smul (hB.of_le (by simp)), smul_eq_mul]
  have hf2 : iteratedDeriv k f2 0 = (-2 * x) * iteratedDeriv k (fun v => v * B v) 0 := by
    have : f2 = (-2 * x) • (fun v => v * B v) := by ext v; simp [f2, smul_eq_mul]
    have hB1_cd : ContDiffAt ℝ k (fun v => v * B v) 0 := (contDiffAt_id.mul hB).of_le (by simp)
    rw [this, iteratedDeriv_const_smul hB1_cd, smul_eq_mul]
  rw [hf1, hf2]
  dsimp [f3]
  rw [iteratedDeriv_mul_sq_zero k hB]
  cases k with
  | zero => simp
  | succ m =>
    rw [iteratedDeriv_mul_id_zero m hB]
    ring

private lemma const_on_Ioo_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ x ∈ Set.Ioo a b, HasDerivAt g 0 x)
    {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) : g x = g y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hIcc : Set.Icc x y ⊆ Set.Ioo a b := fun z hz => ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
    have hcont : ContinuousOn g (Set.Icc x y) := fun z hz =>
      (hg z (hIcc hz)).continuousAt.continuousWithinAt
    have hd : ∀ z ∈ Set.Ioo x y, HasDerivAt g (0 : ℝ) z := fun z hz =>
      hg z ⟨lt_trans hx.1 hz.1, lt_trans hz.2 hy.2⟩
    rcases exists_hasDerivAt_eq_slope g (fun _ => (0 : ℝ)) hxy hcont hd with ⟨c, _, hc⟩
    have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
    have hzero : (g y - g x) / (y - x) = 0 := hc.symm
    have hdiff : g y - g x = 0 := (div_eq_zero_iff.mp hzero).resolve_right hsub
    exact (sub_eq_zero.mp hdiff).symm
  · rfl
  · have hIcc : Set.Icc y x ⊆ Set.Ioo a b := fun z hz => ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩
    have hcont : ContinuousOn g (Set.Icc y x) := fun z hz =>
      (hg z (hIcc hz)).continuousAt.continuousWithinAt
    have hd : ∀ z ∈ Set.Ioo y x, HasDerivAt g (0 : ℝ) z := fun z hz =>
      hg z ⟨lt_trans hy.1 hz.1, lt_trans hz.2 hx.2⟩
    rcases exists_hasDerivAt_eq_slope g (fun _ => (0 : ℝ)) hyx hcont hd with ⟨c, _, hc⟩
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hyx.ne'
    have hzero : (g x - g y) / (x - y) = 0 := hc.symm
    have hdiff : g x - g y = 0 := (div_eq_zero_iff.mp hzero).resolve_right hsub
    exact sub_eq_zero.mp hdiff

private lemma analyticAt_eq_const_of_iteratedDeriv_zero {φ : ℝ → ℝ} {c : ℝ}
    (hφ : AnalyticAt ℝ φ 0) (h0 : φ 0 = c)
    (hk : ∀ k ≥ 1, iteratedDeriv k φ 0 = 0) :
    ∀ᶠ u in 𝓝 (0 : ℝ), φ u = c := by
  rcases hφ with ⟨p, R, hp⟩
  have hp0 : p 0 (fun _ => 1) = c := by
    have h := hp.factorial_smul 1 0
    simpa [iteratedFDeriv_zero_apply, h0] using h
  have hpn : ∀ n ≥ 1, p n (fun _ => 1) = 0 := by
    intro n hn
    have h := hp.factorial_smul 1 n
    have hiter : iteratedFDeriv ℝ n φ 0 (fun _ => 1) = iteratedDeriv n φ 0 :=
      (iteratedDeriv_eq_iteratedFDeriv (n := n) (f := φ) (x := 0)).symm
    rw [hiter, hk n hn, nsmul_eq_mul] at h
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    exact (mul_eq_zero.mp h).resolve_left hfac
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ Metric.eball (0 : ℝ) R :=
    Metric.eball_mem_nhds 0 hp.r_pos
  filter_upwards [hev] with u hu
  have hsum := hp.hasSum hu
  have hterm : (fun n => p n (fun _ => u)) = (fun n => if n = 0 then c else 0) := by
    ext n
    have hsm : p n (fun _ => u) = (∏ _ : Fin n, u) • p n (fun _ => 1) := by
      have := p n |>.map_smul_univ (fun _ : Fin n => u) (fun _ : Fin n => (1 : ℝ))
      simpa using this
    rw [hsm]
    cases n with
    | zero =>
      simp [hp0]
    | succ m =>
      simp [hpn (m + 1) (Nat.succ_pos m)]
  rw [hterm] at hsum
  have hsingle : HasSum (fun n => if n = 0 then c else 0) c := hasSum_ite_eq 0 c
  simpa using hsum.unique hsingle

lemma disproof_proof : ¬ OMA.S_mo_511202.statement := by
  intro hstmt
  have hiff := hstmt 1 (-1) 1 one_ne_zero
  have hcond : (((-1 : ℝ) = 0 ∧ (1 : ℝ) = 0) ∨
      ((1 : ℝ) ≠ 0 ∧ (-1 : ℝ) = -((1 : ℝ) / (1 : ℝ)))) := by
    right; exact ⟨one_ne_zero, by norm_num⟩
  rcases hiff.mpr hcond with ⟨U, H, hU_open, hU_conn, h0U, hH_an, ⟨p₀, hp₀U, hp₀_ne⟩, hPDE⟩
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    { toFun := fun p => (p.1, p.2 - p.1)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring
      cont := continuous_fst.prodMk (continuous_snd.sub continuous_fst) }
  let G : ℝ × ℝ → ℝ := fun p => H (L p)
  let W₀ : Set (ℝ × ℝ) := L ⁻¹' U
  have hW₀_open : IsOpen W₀ := hU_open.preimage L.continuous
  have h0W₀ : (0, 0) ∈ W₀ := by simpa [W₀, L] using h0U
  rcases Metric.isOpen_iff.mp hW₀_open (0, 0) h0W₀ with ⟨ε, hε0, hball⟩
  let r : ℝ := ε / 2
  have hr0 : 0 < r := by positivity
  have hr_mem : ∀ t ∈ Set.Ioo (-r) r, ∀ s ∈ Set.Ioo (-r) r, (t, s) ∈ W₀ := by
    intro t ht s hs
    apply hball
    dsimp only [r] at ht hs
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have hG_an : AnalyticOnNhd ℝ G W₀ := by
    intro p hp
    exact (hH_an (L p) hp).comp (L.analyticAt p)
  have hG_cd : ContDiffOn ℝ ⊤ G W₀ := fun p hp =>
    (hG_an p hp).contDiffAt.contDiffWithinAt
  have hG_pde : ∀ x ∈ Set.Ioo (-r) r, ∀ u ∈ Set.Ioo (-r) r,
      (u - x) ^ 2 * dx G (x, u) + u * du G (x, u) = 0 := by
    intro x hx u hu
    have hxuw : (x, u) ∈ W₀ := hr_mem x hx u hu
    have hLmem : L (x, u) ∈ U := hxuw
    have hHdiff : DifferentiableAt ℝ H (L (x, u)) :=
      (hH_an (L (x, u)) hLmem).differentiableAt
    have hG_fderiv : fderiv ℝ G (x, u) = (fderiv ℝ H (L (x, u))).comp L :=
      (hHdiff.hasFDerivAt.comp (x, u) L.hasFDerivAt).fderiv
    have hdx_eq : dx G (x, u) = fderiv ℝ H (x, u - x) (1, 0) - fderiv ℝ H (x, u - x) (0, 1) := by
      dsimp [dx]
      rw [hG_fderiv, ContinuousLinearMap.comp_apply]
      have hL1 : L (1, 0) = (1, 0) - (0, 1) := by ext <;> simp [L]
      change fderiv ℝ H (x, u - x) (L (1, 0)) = _
      rw [hL1, map_sub]
    have hdu_eq : du G (x, u) = fderiv ℝ H (x, u - x) (0, 1) := by
      dsimp [du]
      rw [hG_fderiv, ContinuousLinearMap.comp_apply]
      have hL2 : L (0, 1) = (0, 1) := by ext <;> simp [L]
      change fderiv ℝ H (x, u - x) (L (0, 1)) = _
      rw [hL2]
    have hP := hPDE (x, u - x) (by simpa [L] using hLmem)
    dsimp at hP
    rw [hdx_eq, hdu_eq]
    linarith [hP]
  have hf0_deriv_zero : ∀ x ∈ Set.Ioo (-r) r,
      HasDerivAt (fun t => iteratedDeriv 0 (fun v => G (t, v)) 0) 0 x := by
    intro x hx
    have hd := hasDerivAt_iteratedDeriv_u 0 G hW₀_open hG_cd hr0 hr_mem x hx
    have hdx0 : iteratedDeriv 0 (fun v => dx G (x, v)) 0 = 0 := by
      simp only [iteratedDeriv_zero]
      by_cases hx0 : x = 0
      · subst hx0
        have hdx_cont : ContinuousAt (fun t => dx G (t, 0)) 0 := by
          have hc := (contDiffOn_dx hW₀_open hG_cd).continuousOn
          have hcomp : ContinuousAt (fun t : ℝ => (t, (0 : ℝ))) 0 :=
            (continuous_id.prodMk continuous_const).continuousAt
          have h00 : (0, (0 : ℝ)) ∈ W₀ := h0W₀
          exact ContinuousAt.comp (g := dx G) (f := fun t : ℝ => (t, (0 : ℝ)))
            (hc.continuousAt (hW₀_open.mem_nhds h00)) hcomp
        have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), dx G (t, 0) = 0 := by
          filter_upwards [Ioo_mem_nhdsGT hr0] with t ht
          have hp := hG_pde t ⟨by linarith [ht.1], ht.2⟩ 0 ⟨neg_lt_zero.mpr hr0, hr0⟩
          have htne : t ≠ 0 := ht.1.ne'
          nlinarith [sq_pos_of_ne_zero htne]
        have htend0 : Tendsto (fun t => dx G (t, 0)) (𝓝[>] 0) (𝓝 (dx G (0, 0))) :=
          hdx_cont.tendsto.mono_left nhdsWithin_le_nhds
        have htend0' : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 (dx G (0, 0))) :=
          htend0.congr' h_ev
        exact tendsto_nhds_unique htend0' tendsto_const_nhds
      · have hp := hG_pde x hx 0 ⟨neg_lt_zero.mpr hr0, hr0⟩
        have hsq : (0 - x) ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [hx0])
        have h1 : (0 - x) ^ 2 * dx G (x, 0) = 0 := by simpa using hp
        exact (mul_eq_zero.mp h1).resolve_left hsq
    simpa [hdx0] using hd
  have hf0_eq : ∀ x ∈ Set.Ioo (-r) r, iteratedDeriv 0 (fun v => G (x, v)) 0 = H (0, 0) := by
    intro x hx
    have heq := const_on_Ioo_of_hasDerivAt_zero hf0_deriv_zero hx ⟨neg_lt_zero.mpr hr0, hr0⟩
    simpa [iteratedDeriv_zero, G, L] using heq
  have hf_zero : ∀ k ≥ 1, ∀ x ∈ Set.Ioo 0 r,
      iteratedDeriv k (fun v => G (x, v)) 0 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk1 x hx
      let fk : ℝ → ℝ := fun t => iteratedDeriv k (fun v => G (t, v)) 0
      have hfk_deriv : ∀ t ∈ Set.Ioo (-r) r,
          HasDerivAt fk (iteratedDeriv k (fun v => dx G (t, v)) 0) t :=
        fun t ht => hasDerivAt_iteratedDeriv_u k G hW₀_open hG_cd hr0 hr_mem t ht
      have hode : ∀ t ∈ Set.Ioo 0 r,
          t ^ 2 * iteratedDeriv k (fun v => dx G (t, v)) 0 + (k : ℝ) * fk t = 0 := by
        intro t ht
        have ht_big : t ∈ Set.Ioo (-r) r := ⟨by linarith [ht.1], ht.2⟩
        have hA_cd : ContDiffAt ℝ ⊤ (fun v => dx G (t, v)) 0 :=
          contDiffAt_slice_u hW₀_open (contDiffOn_dx hW₀_open hG_cd)
            (hr_mem t ht_big 0 ⟨neg_lt_zero.mpr hr0, hr0⟩)
        have hB_cd : ContDiffAt ℝ ⊤ (fun v => du G (t, v)) 0 :=
          contDiffAt_slice_u hW₀_open (contDiffOn_du hW₀_open hG_cd)
            (hr_mem t ht_big 0 ⟨neg_lt_zero.mpr hr0, hr0⟩)
        have hzero_ev : (fun v => (v - t) ^ 2 * dx G (t, v) + v * du G (t, v)) =ᶠ[𝓝 (0 : ℝ)]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr0, hr0⟩] with v hv
          exact hG_pde t ht_big v hv
        have hk_lhs : iteratedDeriv k (fun v => (v - t) ^ 2 * dx G (t, v) + v * du G (t, v)) 0 = 0 := by
          rw [hzero_ev.iteratedDeriv_eq k]
          simp [iteratedDeriv_const]
        have h1 : ContDiffAt ℝ ⊤ (fun v => (v - t) ^ 2 * dx G (t, v)) 0 :=
          ((contDiffAt_id.sub contDiffAt_const).pow 2).mul hA_cd
        have h2 : ContDiffAt ℝ ⊤ (fun v => v * du G (t, v)) 0 :=
          contDiffAt_id.mul hB_cd
        let p1 : ℝ → ℝ := fun v => (v - t) ^ 2 * dx G (t, v)
        let p2 : ℝ → ℝ := fun v => v * du G (t, v)
        change iteratedDeriv k (fun v => p1 v + p2 v) 0 = 0 at hk_lhs
        have hp1_cd : ContDiffAt ℝ k p1 0 := h1.of_le (by simp)
        have hp2_cd : ContDiffAt ℝ k p2 0 := h2.of_le (by simp)
        have hp_eq : (fun v => p1 v + p2 v) = p1 + p2 := rfl
        rw [hp_eq, iteratedDeriv_add hp1_cd hp2_cd] at hk_lhs
        have hA_low : ∀ j < k, iteratedDeriv j (fun v => dx G (t, v)) 0 = 0 := by
          intro j hj
          have hj_big : Set.Ioo 0 r ⊆ Set.Ioo (-r) r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
          have hd_j := hasDerivAt_iteratedDeriv_u j G hW₀_open hG_cd hr0 hr_mem t ht_big
          have hconst_j : (fun s => iteratedDeriv j (fun v => G (s, v)) 0) =ᶠ[𝓝 t]
              (fun _ => if j = 0 then H (0, 0) else 0) := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
            by_cases hj0 : j = 0
            · subst hj0; simp [hf0_eq s (hj_big hs)]
            · simp [hj0, ih j hj (Nat.pos_of_ne_zero hj0) s hs]
          have hd_zero := (hasDerivAt_const t (if j = 0 then H (0, 0) else 0)).congr_of_eventuallyEq
            hconst_j
          exact hd_j.unique hd_zero
        have hp1_val : iteratedDeriv k p1 0 = t ^ 2 * iteratedDeriv k (fun v => dx G (t, v)) 0 := by
          dsimp [p1]
          rw [iteratedDeriv_quad_mul_zero k t hA_cd]
          cases k with
          | zero => omega
          | succ m =>
            cases m with
            | zero => simp [hA_low 0 (by omega)]
            | succ m' => simp [hA_low (m' + 1) (by omega), hA_low m' (by omega)]
        have hp2_val : iteratedDeriv k p2 0 = (k : ℝ) * fk t := by
          dsimp [p2, fk]
          cases k with
          | zero => omega
          | succ m =>
            rw [iteratedDeriv_mul_id_zero m hB_cd]
            rw [iteratedDeriv_u_succ_du m hW₀_open hG_cd hr_mem ht_big ⟨neg_lt_zero.mpr hr0, hr0⟩]
        rw [hp1_val, hp2_val] at hk_lhs
        exact hk_lhs
      let g : ℝ → ℝ := fun t => Real.exp (-(k : ℝ) / t) * fk t
      have hg_deriv : ∀ t ∈ Set.Ioo 0 r, HasDerivAt g 0 t := by
        intro t ht
        have htne : t ≠ 0 := ht.1.ne'
        have harg : HasDerivAt (fun s => -(k : ℝ) / s) ((k : ℝ) / t ^ 2) t := by
          refine ((hasDerivAt_const t (-(k : ℝ))).div (hasDerivAt_id t) htne).congr_deriv ?_
          dsimp
          ring
        have hexp : HasDerivAt (fun s => Real.exp (-(k : ℝ) / s))
            (Real.exp (-(k : ℝ) / t) * ((k : ℝ) / t ^ 2)) t := harg.exp
        have hfk_t := hfk_deriv t ⟨by linarith [ht.1], ht.2⟩
        refine (hexp.mul hfk_t).congr_deriv ?_
        have ho := hode t ht
        have hmul : (k : ℝ) / t ^ 2 * fk t + iteratedDeriv k (fun v => dx G (t, v)) 0 = 0 := by
          field_simp; linarith
        calc Real.exp (-(k : ℝ) / t) * ((k : ℝ) / t ^ 2) * fk t +
              Real.exp (-(k : ℝ) / t) * iteratedDeriv k (fun v => dx G (t, v)) 0
            = Real.exp (-(k : ℝ) / t) *
                ((k : ℝ) / t ^ 2 * fk t + iteratedDeriv k (fun v => dx G (t, v)) 0) := by ring
          _ = 0 := by rw [hmul, mul_zero]
      let C : ℝ := g (r / 2)
      have hr2_mem : r / 2 ∈ Set.Ioo 0 r := ⟨by positivity, by linarith⟩
      have hg_const : ∀ t ∈ Set.Ioo 0 r, g t = C :=
        fun t ht => const_on_Ioo_of_hasDerivAt_zero hg_deriv ht hr2_mem
      have hC0 : C = 0 := by
        by_contra hCne
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have h_lim_fk : Tendsto fk (𝓝[>] (0 : ℝ)) (𝓝 (fk 0)) :=
          (hfk_deriv 0 ⟨neg_lt_zero.mpr hr0, hr0⟩).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        have h_lim_abs : Tendsto (fun t => |fk t|) (𝓝[>] (0 : ℝ)) (𝓝 |fk 0|) :=
          continuous_abs.continuousAt.tendsto.comp h_lim_fk
        have h_exp_atTop : Tendsto (fun t => |C| * Real.exp ((k : ℝ) / t)) (𝓝[>] (0 : ℝ)) atTop := by
          have hdiv : Tendsto (fun t : ℝ => (k : ℝ) / t) (𝓝[>] (0 : ℝ)) atTop :=
            Tendsto.const_mul_atTop hk_pos tendsto_inv_nhdsGT_zero
          exact (Real.tendsto_exp_atTop.comp hdiv).const_mul_atTop (abs_pos.mpr hCne)
        have h_ev_eq : (fun t => |fk t|) =ᶠ[𝓝[>] (0 : ℝ)]
            (fun t => |C| * Real.exp ((k : ℝ) / t)) := by
          filter_upwards [Ioo_mem_nhdsGT hr0] with t ht
          have hgt := hg_const t ht
          have hft : fk t = C * Real.exp ((k : ℝ) / t) := by
            have := congr_arg (fun z => Real.exp ((k : ℝ) / t) * z) hgt
            dsimp [g] at this
            rw [← mul_assoc, ← Real.exp_add, show (k : ℝ) / t + -(k : ℝ) / t = 0 by ring,
              Real.exp_zero, one_mul] at this
            rw [this, mul_comm]
          rw [hft, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h_atTop' : Tendsto (fun t => |fk t|) (𝓝[>] (0 : ℝ)) atTop :=
          h_exp_atTop.congr' h_ev_eq.symm
        exact not_tendsto_nhds_of_tendsto_atTop h_atTop' (|fk 0|) h_lim_abs
      have hgt0 : g x = 0 := by rw [hg_const x hx, hC0]
      have hexp_ne : Real.exp (-(k : ℝ) / x) ≠ 0 := (Real.exp_pos _).ne'
      exact (mul_eq_zero.mp hgt0).resolve_left hexp_ne
  let r2 : ℝ := r / 2
  have hr2_pos : 0 < r2 := by positivity
  have hG_rect : ∀ x ∈ Set.Ioo (r2 - r2 / 2) (r2 + r2 / 2), ∀ u ∈ Set.Ioo (-r) r,
      G (x, u) = H (0, 0) := by
    intro x hx u hu
    have hx_big : x ∈ Set.Ioo 0 r := by
      dsimp only [r2] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_sym : x ∈ Set.Ioo (-r) r := ⟨by linarith [hx_big.1], hx_big.2⟩
    let φ : ℝ → ℝ := fun v => G (x, v)
    have hφ_an : AnalyticOnNhd ℝ φ (Set.Ioo (-r) r) := by
      intro v hv
      let i₂ : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
      have hline_eq : (fun w : ℝ => (x, w)) = fun w => (x, (0 : ℝ)) + i₂ w := by
        ext w <;> simp [i₂]
      have hline : AnalyticAt ℝ (fun w : ℝ => (x, w)) v := by
        rw [hline_eq]
        exact analyticAt_const.add (i₂.analyticAt v)
      exact (hG_an (x, v) (hr_mem x hx_sym v hv)).comp hline
    have hφ0 : φ 0 = H (0, 0) := by
      simpa [φ, iteratedDeriv_zero] using hf0_eq x hx_sym
    have hφ_ev : ∀ᶠ v in 𝓝 (0 : ℝ), φ v = H (0, 0) :=
      analyticAt_eq_const_of_iteratedDeriv_zero
        (hφ_an 0 ⟨neg_lt_zero.mpr hr0, hr0⟩) hφ0 (fun k hk => hf_zero k hk x hx_big)
    have heqOn := hφ_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_Ioo ⟨neg_lt_zero.mpr hr0, hr0⟩ hφ_ev
    exact heqOn hu
  have hH_ev : H =ᶠ[𝓝 (r2, -r2)] (fun _ => H (0, 0)) := by
    let S : Set (ℝ × ℝ) := Set.Ioo (r2 - r2 / 2) (r2 + r2 / 2) ×ˢ Set.Ioo (-r) r
    have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
    let Linv : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, q.1 + q.2)
    have hLinv_cont : Continuous Linv :=
      continuous_fst.prodMk (continuous_fst.add continuous_snd)
    have hmemS : Linv (r2, -r2) ∈ S := by
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      simp only [Linv, add_neg_cancel, Set.mem_Ioo]
      exact ⟨neg_lt_zero.mpr hr0, hr0⟩
    have h_nhds : ∀ᶠ q in 𝓝 (r2, -r2), Linv q ∈ S :=
      hLinv_cont.continuousAt.tendsto.eventually (hS_open.mem_nhds hmemS)
    filter_upwards [h_nhds] with q hq
    have hq_eq : H q = G (Linv q) := by
      dsimp [G, L, Linv]
      congr 1
      ext <;> simp <;> ring
    rw [hq_eq]
    exact hG_rect (Linv q).1 hq.1 (Linv q).2 hq.2
  have hz₀U : (r2, -r2) ∈ U := by
    have hr2_mem : (r2, (0 : ℝ)) ∈ W₀ := by
      dsimp only [r2]
      exact hr_mem (r / 2) ⟨by linarith, by linarith⟩ 0 ⟨neg_lt_zero.mpr hr0, hr0⟩
    simpa [W₀, L] using hr2_mem
  have hH_const := hH_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    hU_conn hz₀U hH_ev
  exact hp₀_ne (hH_const hp₀U)

end Helpers

end OMA.P_mo_511202

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511202.main) :=
  OMA.P_mo_511202.disproof_proof
