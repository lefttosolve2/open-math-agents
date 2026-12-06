import OMAStatements.S_mo_435603

namespace OMA.P_mo_435603

open OMA.S_mo_435603
open scoped Topology

private def Smooth2 (g : ℝ → ℝ) : Prop :=
  (∀ᶠ z in 𝓝 (1 : ℝ), DifferentiableAt ℝ g z) ∧ DifferentiableAt ℝ (deriv g) 1

private lemma smooth2_const (c : ℝ) : Smooth2 (fun _ => c) := by
  refine ⟨Filter.Eventually.of_forall fun _ => differentiableAt_const c, ?_⟩
  have h : deriv (fun _ : ℝ => c) = fun _ => 0 := by
    funext z
    exact deriv_const z c
  rw [h]
  exact differentiableAt_const 0

private lemma smooth2_id : Smooth2 (fun z : ℝ => z) := by
  refine ⟨Filter.Eventually.of_forall fun _ => differentiableAt_id, ?_⟩
  rw [deriv_id'']
  exact differentiableAt_const 1

private lemma smooth2_add {f g : ℝ → ℝ} (hf : Smooth2 f) (hg : Smooth2 g) :
    Smooth2 (fun z => f z + g z) := by
  have hev : ∀ᶠ z in 𝓝 (1 : ℝ), DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z := hf.1.and hg.1
  refine ⟨hev.mono fun z hz => hz.1.add hz.2, ?_⟩
  have hderiv : deriv (fun z => f z + g z) =ᶠ[𝓝 (1 : ℝ)] fun z => deriv f z + deriv g z :=
    hev.mono fun z hz => deriv_add hz.1 hz.2
  rw [hderiv.differentiableAt_iff]
  exact hf.2.add hg.2

private lemma smooth2_mul {f g : ℝ → ℝ} (hf : Smooth2 f) (hg : Smooth2 g) :
    Smooth2 (fun z => f z * g z) := by
  have hev : ∀ᶠ z in 𝓝 (1 : ℝ), DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z := hf.1.and hg.1
  refine ⟨hev.mono fun z hz => hz.1.mul hz.2, ?_⟩
  have hderiv : deriv (fun z => f z * g z) =ᶠ[𝓝 (1 : ℝ)]
      fun z => deriv f z * g z + f z * deriv g z :=
    hev.mono fun z hz => deriv_mul hz.1 hz.2
  rw [hderiv.differentiableAt_iff]
  exact (hf.2.mul hg.1.self_of_nhds).add (hf.1.self_of_nhds.mul hg.2)

private lemma smooth2_inv {f : ℝ → ℝ} (hf : Smooth2 f) (hf1 : f 1 ≠ 0) :
    Smooth2 (fun z => (f z)⁻¹) := by
  have hne : ∀ᶠ z in 𝓝 (1 : ℝ), f z ≠ 0 :=
    hf.1.self_of_nhds.continuousAt.eventually_ne hf1
  have hev : ∀ᶠ z in 𝓝 (1 : ℝ), DifferentiableAt ℝ f z ∧ f z ≠ 0 := hf.1.and hne
  refine ⟨hev.mono fun z hz => hz.1.inv hz.2, ?_⟩
  have hderiv : deriv (fun z => (f z)⁻¹) =ᶠ[𝓝 (1 : ℝ)]
      fun z => -deriv f z / f z ^ 2 :=
    hev.mono fun z hz => (hz.1.hasDerivAt.inv hz.2).deriv
  rw [hderiv.differentiableAt_iff]
  exact (hf.2.neg).div (hf.1.self_of_nhds.pow 2) (pow_ne_zero 2 hf1)

private lemma deriv_add_at1 {f g : ℝ → ℝ} (hf : Smooth2 f) (hg : Smooth2 g) :
    deriv (fun z => f z + g z) 1 = deriv f 1 + deriv g 1 :=
  deriv_add hf.1.self_of_nhds hg.1.self_of_nhds

private lemma deriv2_add_at1 {f g : ℝ → ℝ} (hf : Smooth2 f) (hg : Smooth2 g) :
    deriv (deriv (fun z => f z + g z)) 1 = deriv (deriv f) 1 + deriv (deriv g) 1 := by
  have hev : ∀ᶠ z in 𝓝 (1 : ℝ), DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z := hf.1.and hg.1
  have hderiv : deriv (fun z => f z + g z) =ᶠ[𝓝 (1 : ℝ)] fun z => deriv f z + deriv g z :=
    hev.mono fun z hz => deriv_add hz.1 hz.2
  rw [hderiv.deriv_eq]
  exact deriv_add hf.2 hg.2

private lemma deriv_mul_at1 {f g : ℝ → ℝ} (hf : Smooth2 f) (hg : Smooth2 g) :
    deriv (fun z => f z * g z) 1 = deriv f 1 * g 1 + f 1 * deriv g 1 :=
  deriv_mul hf.1.self_of_nhds hg.1.self_of_nhds

private lemma deriv2_mul_at1 {f g : ℝ → ℝ} (hf : Smooth2 f) (hg : Smooth2 g) :
    deriv (deriv (fun z => f z * g z)) 1 =
      deriv (deriv f) 1 * g 1 + 2 * deriv f 1 * deriv g 1 + f 1 * deriv (deriv g) 1 := by
  have hev : ∀ᶠ z in 𝓝 (1 : ℝ), DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ g z := hf.1.and hg.1
  have hderiv : deriv (fun z => f z * g z) =ᶠ[𝓝 (1 : ℝ)]
      fun z => deriv f z * g z + f z * deriv g z :=
    hev.mono fun z hz => deriv_mul hz.1 hz.2
  rw [hderiv.deriv_eq]
  have hd : deriv (fun z => deriv f z * g z + f z * deriv g z) 1 =
      deriv (deriv f) 1 * g 1 + deriv f 1 * deriv g 1 + (deriv f 1 * deriv g 1 + f 1 * deriv (deriv g) 1) :=
    ((hf.2.hasDerivAt.mul hg.1.self_of_nhds.hasDerivAt).add
      (hf.1.self_of_nhds.hasDerivAt.mul hg.2.hasDerivAt)).deriv
  rw [hd]
  ring

private lemma deriv_id_mul_at1 {g : ℝ → ℝ} (hg : Smooth2 g) :
    deriv (fun z => z * g z) 1 = g 1 + deriv g 1 := by
  have h := deriv_mul_at1 smooth2_id hg
  have hid1 : deriv (fun z : ℝ => z) 1 = 1 := congrFun deriv_id'' 1
  simpa [hid1] using h

private lemma deriv2_id_mul_at1 {g : ℝ → ℝ} (hg : Smooth2 g) :
    deriv (deriv (fun z => z * g z)) 1 = 2 * deriv g 1 + deriv (deriv g) 1 := by
  have h := deriv2_mul_at1 smooth2_id hg
  have hid1 : deriv (fun z : ℝ => z) 1 = 1 := congrFun deriv_id'' 1
  have hid2 : deriv (deriv (fun z : ℝ => z)) 1 = 0 := by
    rw [deriv_id'', deriv_const]
  simpa [hid1, hid2] using h

private noncomputable def denom (k : Forest) (z : ℝ) : ℝ :=
  (width k : ℝ) + 1 + (-1) * (z * branchSum k z)

private noncomputable def edgeGen (k : Forest) (z : ℝ) : ℝ :=
  z * (denom k z)⁻¹

private lemma branchSum_cons_eq (k s : Forest) :
    branchSum (.cons k s) = fun z => edgeGen k z + branchSum s z := by
  funext z
  rfl

private lemma denom_smooth2 {k : Forest} (hk : Smooth2 (branchSum k)) : Smooth2 (denom k) :=
  smooth2_add (smooth2_const _) (smooth2_mul (smooth2_const (-1)) (smooth2_mul smooth2_id hk))

private lemma forest_props (f : Forest) :
    Smooth2 (branchSum f) ∧
    branchSum f 1 = (width f : ℝ) ∧
    deriv (branchSum f) 1 = 2 * (count f : ℝ) - (width f : ℝ) := by
  induction f with
  | nil =>
    refine ⟨smooth2_const 0, ?_, ?_⟩
    · simp [branchSum, width]
    · simp [branchSum, count, width]
  | cons k s ihk ihs =>
    rcases ihk with ⟨hSk, hk1, hdk⟩
    rcases ihs with ⟨hSs, hs1, hds⟩
    have hD : Smooth2 (denom k) := denom_smooth2 hSk
    have hD1 : denom k 1 = 1 := by
      dsimp only [denom]
      rw [hk1]
      ring
    have hH : Smooth2 (edgeGen k) :=
      smooth2_mul smooth2_id (smooth2_inv hD (by rw [hD1]; norm_num))
    have hH1 : edgeGen k 1 = 1 := by
      dsimp only [edgeGen]
      rw [hD1]
      norm_num
    have hdD1 : deriv (denom k) 1 = -2 * (count k : ℝ) := by
      have hD_eq : denom k = fun z => (width k : ℝ) + 1 + (-1) * (z * branchSum k z) := rfl
      rw [hD_eq, deriv_add_at1 (smooth2_const _) (smooth2_mul (smooth2_const (-1)) (smooth2_mul smooth2_id hSk)),
        deriv_const, zero_add, deriv_mul_at1 (smooth2_const (-1)) (smooth2_mul smooth2_id hSk),
        deriv_const, zero_mul, zero_add, deriv_id_mul_at1 hSk, hk1, hdk]
      ring
    have hHD : (fun z => edgeGen k z * denom k z) =ᶠ[𝓝 (1 : ℝ)] (fun z : ℝ => z) := by
      have hne : ∀ᶠ z in 𝓝 (1 : ℝ), denom k z ≠ 0 :=
        hD.1.self_of_nhds.continuousAt.eventually_ne (by rw [hD1]; norm_num)
      exact hne.mono fun z hz => by
        dsimp only [edgeGen]
        rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
    have hdHD : deriv (fun z => edgeGen k z * denom k z) 1 = 1 := by
      rw [hHD.deriv_eq, congrFun deriv_id'' 1]
    have hdH1 : deriv (edgeGen k) 1 = 1 + 2 * (count k : ℝ) := by
      rw [deriv_mul_at1 hH hD, hD1, hH1, hdD1] at hdHD
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [branchSum_cons_eq]
      exact smooth2_add hH hSs
    · rw [branchSum_cons_eq]
      dsimp only
      rw [hH1, hs1]
      simp [width, Nat.cast_add]
    · rw [branchSum_cons_eq, deriv_add_at1 hH hSs, hdH1, hds]
      simp [count, width, Nat.cast_add]
      ring

private noncomputable def Sval (f : Forest) : ℝ :=
  branchSum f 1 + 3 * deriv (branchSum f) 1 + deriv (deriv (branchSum f)) 1

private lemma Sval_nil : Sval .nil = 0 := by
  have h0 : branchSum .nil = fun _ => 0 := rfl
  simp [Sval, h0]

private lemma Sval_cons (k s : Forest) :
    Sval (.cons k s) = Sval k + 8 * (count k : ℝ) ^ 2 + 8 * (count k : ℝ) + 4 + Sval s := by
  obtain ⟨hSk, hk1, hdk⟩ := forest_props k
  obtain ⟨hSs, hs1, hds⟩ := forest_props s
  have hD : Smooth2 (denom k) := denom_smooth2 hSk
  have hD1 : denom k 1 = 1 := by
    dsimp only [denom]
    rw [hk1]
    ring
  have hH : Smooth2 (edgeGen k) :=
    smooth2_mul smooth2_id (smooth2_inv hD (by rw [hD1]; norm_num))
  have hH1 : edgeGen k 1 = 1 := by
    dsimp only [edgeGen]
    rw [hD1]
    norm_num
  have hdD1 : deriv (denom k) 1 = -2 * (count k : ℝ) := by
    have hD_eq : denom k = fun z => (width k : ℝ) + 1 + (-1) * (z * branchSum k z) := rfl
    rw [hD_eq, deriv_add_at1 (smooth2_const _) (smooth2_mul (smooth2_const (-1)) (smooth2_mul smooth2_id hSk)),
      deriv_const, zero_add, deriv_mul_at1 (smooth2_const (-1)) (smooth2_mul smooth2_id hSk),
      deriv_const, zero_mul, zero_add, deriv_id_mul_at1 hSk, hk1, hdk]
    ring
  have hddD1 : deriv (deriv (denom k)) 1 = -(2 * deriv (branchSum k) 1 + deriv (deriv (branchSum k)) 1) := by
    have hD_eq : denom k = fun z => (width k : ℝ) + 1 + (-1) * (z * branchSum k z) := rfl
    rw [hD_eq, deriv2_add_at1 (smooth2_const _) (smooth2_mul (smooth2_const (-1)) (smooth2_mul smooth2_id hSk))]
    have hc0 : deriv (deriv (fun _ : ℝ => (width k : ℝ) + 1)) 1 = 0 := by
      have h : deriv (fun _ : ℝ => (width k : ℝ) + 1) = fun _ => 0 := by
        funext z; exact deriv_const z _
      rw [h, deriv_const]
    rw [hc0, zero_add, deriv2_mul_at1 (smooth2_const (-1)) (smooth2_mul smooth2_id hSk)]
    have hc1 : deriv (fun _ : ℝ => (-1 : ℝ)) 1 = 0 := deriv_const 1 (-1)
    have hc2 : deriv (deriv (fun _ : ℝ => (-1 : ℝ))) 1 = 0 := by
      have h : deriv (fun _ : ℝ => (-1 : ℝ)) = fun _ => 0 := by funext z; exact deriv_const z _
      rw [h, deriv_const]
    rw [hc1, hc2, deriv2_id_mul_at1 hSk]
    ring
  have hHD : (fun z => edgeGen k z * denom k z) =ᶠ[𝓝 (1 : ℝ)] (fun z : ℝ => z) := by
    have hne : ∀ᶠ z in 𝓝 (1 : ℝ), denom k z ≠ 0 :=
      hD.1.self_of_nhds.continuousAt.eventually_ne (by rw [hD1]; norm_num)
    exact hne.mono fun z hz => by
      dsimp only [edgeGen]
      rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
  have hdHD : deriv (fun z => edgeGen k z * denom k z) 1 = 1 := by
    rw [hHD.deriv_eq, congrFun deriv_id'' 1]
  have hdH1 : deriv (edgeGen k) 1 = 1 + 2 * (count k : ℝ) := by
    rw [deriv_mul_at1 hH hD, hD1, hH1, hdD1] at hdHD
    linarith
  have hdHD_ev : deriv (fun z => edgeGen k z * denom k z) =ᶠ[𝓝 (1 : ℝ)] fun _ => 1 :=
    (hHD.eventually_nhds).mono fun z hz => by
      rw [Filter.EventuallyEq.deriv_eq hz, congrFun deriv_id'' z]
  have hddHD : deriv (deriv (fun z => edgeGen k z * denom k z)) 1 = 0 := by
    rw [hdHD_ev.deriv_eq, deriv_const]
  have hddH1 : deriv (deriv (edgeGen k)) 1 =
      -2 * deriv (edgeGen k) 1 * deriv (denom k) 1 - deriv (deriv (denom k)) 1 := by
    rw [deriv2_mul_at1 hH hD, hD1, hH1] at hddHD
    linarith
  dsimp only [Sval]
  rw [branchSum_cons_eq, deriv_add_at1 hH hSs, deriv2_add_at1 hH hSs]
  dsimp only
  rw [hH1, hdH1, hddH1, hdH1, hdD1, hddD1, hk1, hdk]
  ring

private lemma Sval_bound (f : Forest) :
    Sval f ≤ (8 * (count f : ℝ) ^ 3 + 4 * (count f : ℝ)) / 3 := by
  induction f with
  | nil =>
    rw [Sval_nil]
    simp [count]
  | cons k s ihk ihs =>
    rw [Sval_cons]
    have hck : (0 : ℝ) ≤ count k := Nat.cast_nonneg _
    have hcs : (0 : ℝ) ≤ count s := Nat.cast_nonneg _
    have hcr1 : (0 : ℝ) ≤ (count k : ℝ) ^ 2 * (count s : ℝ) := by positivity
    have hcr2 : (0 : ℝ) ≤ (count k : ℝ) * (count s : ℝ) ^ 2 := by positivity
    have hcr3 : (0 : ℝ) ≤ (count k : ℝ) * (count s : ℝ) := by positivity
    have hcnt : (count (.cons k s) : ℝ) = count k + 1 + count s := by
      simp [count, Nat.cast_add]
    rw [hcnt]
    nlinarith

private lemma count_path (m : ℕ) : count (path m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [path, count, ih]

private lemma width_path (m : ℕ) (hm : 0 < m) : width (path m) = 1 := by
  cases m with
  | zero => omega
  | succ m => rfl

private lemma Sval_path (m : ℕ) :
    Sval (path m) = (8 * (m : ℝ) ^ 3 + 4 * (m : ℝ)) / 3 := by
  induction m with
  | zero =>
    simp [path, Sval_nil]
  | succ m ih =>
    rw [path, Sval_cons, Sval_nil, ih, count_path]
    push_cast
    ring

private lemma width_mul_secondMoment (f : Forest) (hw : 0 < width f) :
    (width f : ℝ) * secondMoment f = Sval f := by
  obtain ⟨hS, h1, hd1⟩ := forest_props f
  have hw0 : (width f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  have hret : returnGen f = fun z => (1 / (width f : ℝ)) * (z * branchSum f z) := rfl
  have hsmul : Smooth2 (fun z => z * branchSum f z) := smooth2_mul smooth2_id hS
  have hd_ret : deriv (returnGen f) = fun z => (1 / (width f : ℝ)) * deriv (fun t => t * branchSum f t) z := by
    funext z
    rw [hret, deriv_const_mul_field]
  have hd1_ret : deriv (returnGen f) 1 = (1 / (width f : ℝ)) * (branchSum f 1 + deriv (branchSum f) 1) := by
    rw [hd_ret]
    dsimp only
    rw [deriv_id_mul_at1 hS]
  have hd2_ret : deriv (deriv (returnGen f)) 1 =
      (1 / (width f : ℝ)) * (2 * deriv (branchSum f) 1 + deriv (deriv (branchSum f)) 1) := by
    rw [hd_ret, deriv_const_mul_field, deriv2_id_mul_at1 hS]
  dsimp only [secondMoment, Sval]
  rw [hd1_ret, hd2_ret]
  field_simp [hw0]
  ring

end OMA.P_mo_435603

/-- Proves the sharp second-moment bound `(width f) * secondMoment f ≤ (8 * |E|^3 + 4 * |E|) / 3`
for every finite rooted tree and verifies equality on paths `path m` (`m ≥ 1`). -/
theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
  refine ⟨fun f hw => ?_, fun m hm => ?_⟩
  · rw [OMA.P_mo_435603.width_mul_secondMoment f hw]
    exact OMA.P_mo_435603.Sval_bound f
  · have hw : 0 < OMA.S_mo_435603.width (OMA.S_mo_435603.path m) := by
      rw [OMA.P_mo_435603.width_path m hm]
      norm_num
    have hmul := OMA.P_mo_435603.width_mul_secondMoment (OMA.S_mo_435603.path m) hw
    rw [OMA.P_mo_435603.width_path m hm, Nat.cast_one, one_mul] at hmul
    rw [hmul, OMA.P_mo_435603.Sval_path m]
