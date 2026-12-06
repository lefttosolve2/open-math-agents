import OMAStatements.S_mo_462304

/-!
# A standard Wick rotation of the periodic-time Minkowski cylinder

The ambient space is ℂˣ × ℂ³ with metric (dz₀/z₀)² + dz₁² + dz₂² + dz₃².
The slices are S¹ × ℝ³ and ℝ₊ × ℝ³, meeting at (1,0,0,0). We give the
cylinder a single real open chart: write u = x₀ + i x₁ ≠ 0; the circle
coordinate is u/|u| and the first spatial coordinate is ρ = log |u|.
The real and imaginary parts of du/u are dρ and the angular time form.
This avoids choosing a global angle on the circle.

Every pair of events is joined by a future-directed timelike helix, so no
chronological diamond fits inside a proper open neighborhood. The two slice
metrics and their tangent conjugations are computed from the manifold
derivatives of the embeddings.

MathOverflow 462304 (Bastam Tajik). Credit: @aishiker. Lean formalization: Codex.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open OMA.S_mo_462304 Set Filter TopologicalSpace
noncomputable section
namespace WickCylinder


/-! ### Open charts and their differentials -/

abbrev R := E ℝ 4
abbrev C := E ℂ 4

section Charts
variable {K : Type} [NontriviallyNormedField K] {V : Type} [NormedAddCommGroup V]
  [NormedSpace K V] (U : Opens V)

theorem dval (x : U) : mfderiv 𝓘(K,V) 𝓘(K,V) (Subtype.val : U → V) x =
    ContinuousLinearMap.id K V :=
  mfderiv_extChartAt_self (I := 𝓘(K,V)) (x := x)

theorem invD (p : U) {a : V} (ha : a ∈ (chartAt V p).target) :
    mfderiv 𝓘(K,V) 𝓘(K,V) (chartAt V p).symm a = ContinuousLinearMap.id K V := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(K,V))
    (x := p) (y := a) (by simpa only [extChartAt, mfld_simps] using ha)
  change (mfderiv 𝓘(K,V) 𝓘(K,V) (Subtype.val : U → V) _) ∘L
    (mfderivWithin 𝓘(K,V) 𝓘(K,V) (chartAt V p).symm _ a) = _ at h
  rw [dval, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  ext v
  exact congrArg (fun l : V →L[K] V => l v) h

theorem regOpen {k : ℕ∞ω} (G : V → V → V → K)
    (h : ∀ v w, ContDiffOn K k (fun x => G x v w) U) (p : U) (v w : V) :
    let c := chartAt V p
    let D := mfderiv 𝓘(K,V) 𝓘(K,V) c.symm
    ContDiffOn K k (fun a => G (c.symm a).val (D a v) (D a w)) c.target := by
  dsimp only
  have he (a : V) (ha : a ∈ (chartAt V p).target) :
      ((chartAt V p).symm a).val = a := (chartAt V p).right_inv ha
  have sub : (chartAt V p).target ⊆ (U : Set V) := fun a ha => he a ha ▸ ((chartAt V p).symm a).prop
  apply ((h v w).mono sub).congr
  intro a ha
  rw [he a ha, invD U p ha]; rfl

theorem smoothVector (T : V → V) (hT : ContDiff K ∞ T) :
    ContMDiff 𝓘(K,V) (𝓘(K,V).prod 𝓘(K,V)) ∞ (fun x : U =>
      (⟨x, T x.val⟩ : TangentBundle 𝓘(K,V) U)) := by
  intro p
  apply (Bundle.contMDiffAt_section _).2
  have eq (y : U) : (trivializationAt V (TangentSpace 𝓘(K,V)) p
      (⟨y, T y.val⟩ : TangentBundle 𝓘(K,V) U)).2 = T y.val := by
    change tangentCoordChange 𝓘(K,V) y p y (T y.val) = _
    rw [← mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(K,V))
      (show y ∈ (chartAt V p).source from ⟨trivial, Set.mem_univ _⟩)]
    exact congrArg (fun l : V →L[K] V => l (T y.val)) (dval U y)
  simp_rw [eq]
  exact (hT.contMDiff.comp (contMDiff_subtype_val (U := U))).contMDiffAt

end Charts

abbrev openM {K : Type} [NontriviallyNormedField K] {k : ℕ∞ω} (U : Opens (E K 4))
    [ConnectedSpace U] [SecondCountableTopology K] : Mfd K 4 k where
  X := U

/-! ### The time-oriented Lorentzian cylinder -/

/-- In these global open coordinates the first two entries encode the punctured
plane. Its argument is periodic time and the logarithm of its modulus is space. -/
def u (x : R) : ℂ := ⟨x 0, x 1⟩
def pack (z : ℂ) (a b : ℝ) : R := ![z.re, z.im, a, b]

theorem u_pack (z : ℂ) (a b : ℝ) : u (pack z a b) = z := rfl
theorem pack_eta (x : R) : pack (u x) (x 2) (x 3) = x := by
  ext i; fin_cases i <;> rfl

def uCL : R →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({toFun := u, map_add' := fun _ _ => rfl, map_smul' := by intro r x; apply Complex.ext <;> simp [u, Pi.smul_apply, smul_eq_mul]} : R →ₗ[ℝ] ℂ)

def Pdom : Opens R := ⟨{x | u x ≠ 0}, isOpen_ne.preimage uCL.continuous⟩
def roll (x : R) : Pdom :=
  ⟨pack (Complex.exp (u x)) (x 2) (x 3), Complex.exp_ne_zero _⟩

theorem roll_surj : Function.Surjective roll := by
  intro p
  refine ⟨pack (Complex.log (u p.val)) (p.val 2) (p.val 3), Subtype.ext ?_⟩
  change pack (Complex.exp (Complex.log (u p.val))) (p.val 2) (p.val 3) = p.val
  rw [Complex.exp_log p.prop, pack_eta]

theorem pconn : ConnectedSpace Pdom := by
  apply roll_surj.connectedSpace
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [pack]
  · exact Complex.continuous_re.comp (Complex.continuous_exp.comp uCL.continuous)
  · exact Complex.continuous_im.comp (Complex.continuous_exp.comp uCL.continuous)
  · exact continuous_apply _
  · exact continuous_apply _

abbrev pM : R4 := @openM ℝ _ ∞ Pdom pconn _

def coord (K : Type) [NontriviallyNormedField K] (i : Fin 4) : E K 4 →L[K] K :=
  ContinuousLinearMap.proj i

def sqF {K : Type} [NontriviallyNormedField K] (l : E K 4 →L[K] K) :
    E K 4 →L[K] E K 4 →L[K] K := l.smulRight l

def logF (x : R) : R →L[ℝ] ℂ := (u x)⁻¹ • uCL
def rad (x : R) : R →L[ℝ] ℝ := Complex.reCLM.comp (logF x)
def ang (x : R) : R →L[ℝ] ℝ := Complex.imCLM.comp (logF x)
def pForm (x : R) : R →L[ℝ] R →L[ℝ] ℝ :=
  sqF (rad x) - sqF (ang x) + sqF (coord ℝ 2) + sqF (coord ℝ 3)

theorem rad_apply (x v : R) : rad x v = (u v / u x).re := by
  change ((u x)⁻¹ * u v).re = _; rw [div_eq_mul_inv, mul_comm]
theorem ang_apply (x v : R) : ang x v = (u v / u x).im := by
  change ((u x)⁻¹ * u v).im = _; rw [div_eq_mul_inv, mul_comm]
theorem pForm_apply (x v w : R) :
    pForm x v w = rad x v * rad x w - ang x v * ang x w + v 2 * w 2 + v 3 * w 3 := rfl

/-- Increasing polar angle at fixed spatial coordinates. -/
def timeV (x : R) := pack (Complex.I * u x) 0 0

theorem timeF {x : R} (hx : u x ≠ 0) (v : R) :
    pForm x (timeV x) v = -ang x v := by
  rw [pForm_apply]
  have ht : u (timeV x) / u x = Complex.I := by rw [timeV, u_pack, mul_div_cancel_right₀ _ hx]
  simp only [rad_apply, ang_apply, ht, Complex.I_re, Complex.I_im,
    show timeV x 2 = 0 from rfl, show timeV x 3 = 0 from rfl]
  ring

theorem pPositive {x v : R} (hx : u x ≠ 0) (hv : v ≠ 0) (h : ang x v = 0) :
    0 < pForm x v v := by
  rw [pForm_apply, h]
  by_contra! H
  have hr : rad x v = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (rad x v)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 3), sq_nonneg (rad x v)]
  have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (rad x v)]
  rw [rad_apply] at hr; rw [ang_apply] at h
  have hz : u v / u x = 0 := Complex.ext hr h
  have h0 : u v = 0 := (div_eq_zero_iff.mp hz).resolve_right hx
  apply hv
  rw [← pack_eta v, h0, h2, h3]; ext i; fin_cases i <;> rfl

theorem pSym (x v w : R) : pForm x v w = pForm x w v := by
  simp only [pForm_apply]; ring

theorem pND {x : R} (hx : u x ≠ 0) (v : R) (h : ∀ w, pForm x v w = 0) : v = 0 := by
  by_contra hv
  have ha := h (timeV x)
  rw [pSym, timeF hx] at ha
  exact (pPositive hx hv (neg_eq_zero.mp ha)).ne' (h v)

def pMetric : Metric pM where
  g x := pForm x.val
  symm x := pSym x.val
  nd x := pND x.prop
  regular := by
    apply regOpen (U := Pdom) (G := fun x v w => pForm x v w)
    intro v w x hx
    apply ContDiffAt.contDiffWithinAt
    simp only [pForm_apply, rad_apply, ang_apply, div_eq_mul_inv]
    change u x ≠ 0 at hx
    have hu : ContDiffAt ℝ ∞ u x := uCL.contDiff.contDiffAt
    have hp (z : ℂ) : ContDiffAt ℝ ∞ (fun y => z * (u y)⁻¹) x :=
      contDiffAt_const.mul (hu.inv hx)
    have hR (z : ℂ) : ContDiffAt ℝ ∞ (fun y => (z * (u y)⁻¹).re) x :=
      Complex.reCLM.contDiff.contDiffAt.comp x (hp z)
    have hI (z : ℂ) : ContDiffAt ℝ ∞ (fun y => (z * (u y)⁻¹).im) x :=
      Complex.imCLM.contDiff.contDiffAt.comp x (hp z)
    exact ((((hR (u v)).mul (hR (u w))).sub ((hI (u v)).mul (hI (u w)))).add
      contDiffAt_const).add contDiffAt_const

theorem smoothTime : ContDiff ℝ ∞ timeV := by
  apply contDiff_pi.mpr
  intro i; fin_cases i <;> dsimp [timeV, pack]
  all_goals first | exact contDiff_const | fun_prop (disch := exact uCL.contDiff)

def space : Space where
  P := pM
  m := pMetric
  T x := timeV x.val
  smoothT := smoothVector Pdom _ smoothTime
  timelike x := by
    change pForm x.val (timeV x.val) (timeV x.val) < 0
    rw [timeF x.prop, ang_apply, timeV, u_pack, mul_div_cancel_right₀ _ x.prop]
    norm_num
  spaceLike x v hv h := by
    change pForm x.val (timeV x.val) v = 0 at h
    exact pPositive x.prop hv (neg_eq_zero.mp ((timeF x.prop v).symm.trans h))

/-! ### All events are chronologically related -/

/-- A straight line in the logarithmic cover, projected to the time cylinder. -/
def phase (x : R) (d : ℂ) (s : ℝ) := Complex.exp (u x + (s : ℂ) * d)
def helix (x : R) (d : ℂ) (a b s : ℝ) : Pdom :=
  ⟨pack (phase x d s) (x 2 + s*a) (x 3 + s*b), Complex.exp_ne_zero _⟩

theorem phaseSmooth (x : R) (d : ℂ) : ContDiff ℝ ∞ (phase x d) :=
  Complex.contDiff_exp.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))

theorem phaseDeriv (x : R) (d : ℂ) (s : ℝ) :
    HasDerivAt (phase x d) (phase x d s * d) s := by
  have h : HasDerivAt (fun t : ℝ => u x + (t : ℂ)*d) d s := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const d).const_add (u x)
  exact h.cexp

theorem helixSmooth (x : R) (d : ℂ) (a b : ℝ) :
    ContMDiff 𝓘(ℝ,ℝ) (I ℝ 4) ∞ (helix x d a b) := by
  apply (ContMDiff.subtypeVal_comp_iff Pdom _).mp
  apply ContDiff.contMDiff
  apply contDiff_pi.mpr
  intro i; fin_cases i
  · exact Complex.reCLM.contDiff.comp (phaseSmooth x d)
  · exact Complex.imCLM.contDiff.comp (phaseSmooth x d)
  · exact contDiff_const.add (contDiff_id.mul contDiff_const)
  · exact contDiff_const.add (contDiff_id.mul contDiff_const)

theorem helixVelocity (x : R) (d : ℂ) (a b s : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) (I ℝ 4) (helix x d a b) s 1 = pack (phase x d s * d) a b := by
  let c := helix x d a b
  have H : HasDerivAt ((Subtype.val : Pdom → R) ∘ c) (pack (phase x d s*d) a b) s := by
    apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (phaseDeriv x d s)
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (phaseDeriv x d s)
    · change HasDerivAt (fun t => x 2+t*a) a s
      simpa only [id_eq, one_mul] using ((hasDerivAt_id s).mul_const a).const_add (x 2)
    · change HasDerivAt (fun t => x 3+t*b) b s
      simpa only [id_eq, one_mul] using ((hasDerivAt_id s).mul_const b).const_add (x 3)
  have h := mfderiv_comp (I := 𝓘(ℝ,ℝ)) (I' := I ℝ 4) (I'' := I ℝ 4) (f := c) s
    ((contMDiff_subtype_val (n := ∞) (U := Pdom)).mdifferentiableAt (by simp))
    ((helixSmooth x d a b).mdifferentiableAt (by simp))
  rw [dval, mfderiv_eq_fderiv] at h
  exact (congrArg (fun l : ℝ →L[ℝ] R => l 1) h).symm.trans H.deriv

/-- Extra whole turns leave the endpoint unchanged but make the curve future timelike. -/
theorem fastLift (x y : R) (a b : ℝ) :
    ∃ d : ℂ, Complex.exp (u x + d) = Complex.exp (u y) ∧
      0 < d.im ∧ d.re^2 + a^2 + b^2 < d.im^2 := by
  let z := u y - u x
  let len := Real.sqrt (z.re^2+a^2+b^2)
  obtain ⟨n, hn⟩ := exists_nat_gt ((len-z.im)/(2*Real.pi))
  have hlt := (div_lt_iff₀ Real.two_pi_pos).mp hn
  let d : ℂ := z + (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)
  have hr : d.re = z.re := by simp [d, Complex.mul_re, Complex.mul_im]
  have hi : d.im = z.im + (n:ℝ)*(2*Real.pi) := by simp [d, Complex.mul_re, Complex.mul_im]
  have hl : len < d.im := by rw [hi]; linarith
  have hnn : 0 ≤ len := Real.sqrt_nonneg _
  refine ⟨d, ?_, lt_of_le_of_lt hnn hl, ?_⟩
  · change Complex.exp (u x + (z + _)) = _
    rw [← add_assoc, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    simp [z]
  · rw [hr]
    have hsq : len^2 = z.re^2+a^2+b^2 := Real.sq_sqrt (by positivity)
    nlinarith [mul_self_lt_mul_self hnn hl]

theorem allBefore (p q : space.P.X) : chronoBefore space p q := by
  obtain ⟨x, rfl⟩ := roll_surj p
  obtain ⟨y, rfl⟩ := roll_surj q
  let a := y 2-x 2
  let b := y 3-x 3
  obtain ⟨d, hend, hf, ht⟩ := fastLift x y a b
  refine ⟨helix x d a b, helixSmooth x d a b, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · simp [helix, phase, roll]
  · simp [helix, phase, roll, hend, a, b]
  · intro s _
    let c := helix x d a b
    let v := pack (phase x d s * d) a b
    let vel : R := mfderiv 𝓘(ℝ,ℝ) (I ℝ 4) c s 1
    change pForm (c s).val vel vel < 0 ∧ pForm (c s).val (timeV (c s).val) vel < 0
    have he : vel = v := helixVelocity x d a b s
    rw [he]
    have hz : u v / u (c s).val = d := by
      change phase x d s * d / phase x d s = d
      exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
    have hR : rad (c s).val v = d.re := by rw [rad_apply, hz]
    have hI : ang (c s).val v = d.im := by rw [ang_apply, hz]
    change pForm (c s).val v v < 0 ∧ pForm (c s).val (timeV (c s).val) v < 0
    rw [pForm_apply, timeF (c s).prop, hR, hI]
    change d.re*d.re - d.im*d.im + a*a + b*b < 0 ∧ -d.im < 0
    constructor <;> nlinarith

/-- Every chronological diamond is the whole cylinder, but a point has proper open neighborhoods. -/
theorem notStrong : ¬ StronglyCausal space := by
  let p : Pdom := roll 0
  let q : Pdom := roll ![0,0,1,0]
  have hpq : p ≠ q := by
    intro eq
    have hh := congrArg (fun t : Pdom => t.val 2) eq
    exact zero_ne_one (α := ℝ) hh
  intro h
  obtain ⟨a,b,_,_,hsub⟩ := h p ({q}ᶜ) isClosed_singleton.isOpen_compl hpq
  exact (hsub (show chronoBefore space a q ∧ chronoBefore space q b from
    ⟨allBefore _ _, allBefore _ _⟩)) rfl

/-! ### The holomorphic ambient metric and the Riemannian slice -/

/-- The holomorphic ambient space and its positive real slice. -/
def Adom : Opens C := ⟨{z | z 0 ≠ 0}, isOpen_ne.preimage (continuous_apply _)⟩
def Qdom : Opens R := ⟨{x | 0 < x 0}, isOpen_lt continuous_const (continuous_apply _)⟩

theorem aconn : ConnectedSpace Adom := by
  let f (z : C) : Adom := ⟨![Complex.exp (z 0), z 1, z 2, z 3], Complex.exp_ne_zero _⟩
  have hs : Function.Surjective f := by
    intro z
    refine ⟨![Complex.log (z.val 0), z.val 1, z.val 2, z.val 3], Subtype.ext ?_⟩
    funext i; fin_cases i
    · exact Complex.exp_log z.prop
    all_goals rfl
  apply hs.connectedSpace
  apply Continuous.subtype_mk
  apply continuous_pi; intro i; fin_cases i
  · exact Complex.continuous_exp.comp (continuous_apply _)
  all_goals exact continuous_apply _

theorem qconn : ConnectedSpace Qdom := by
  let f (x : R) : Qdom := ⟨![Real.exp (x 0), x 1, x 2, x 3], Real.exp_pos _⟩
  have hs : Function.Surjective f := by
    intro x
    refine ⟨![Real.log (x.val 0), x.val 1, x.val 2, x.val 3], Subtype.ext ?_⟩
    funext i; fin_cases i
    · exact Real.exp_log x.prop
    all_goals rfl
  apply hs.connectedSpace
  apply Continuous.subtype_mk
  apply continuous_pi; intro i; fin_cases i
  · exact Real.continuous_exp.comp (continuous_apply _)
  all_goals exact continuous_apply _

abbrev aM : C4 := @openM ℂ _ ω Adom aconn _
abbrev qM : R4 := @openM ℝ _ ∞ Qdom qconn _

section Diagonal
variable {K : Type} [NontriviallyNormedField K]

def diagF (x : E K 4) : E K 4 →L[K] E K 4 →L[K] K :=
  sqF ((x 0)⁻¹ • coord K 0) + sqF (coord K 1) + sqF (coord K 2) + sqF (coord K 3)

theorem diag_apply (x v w : E K 4) : diagF x v w =
    (v 0 / x 0) * (w 0 / x 0) + v 1*w 1 + v 2*w 2 + v 3*w 3 := by
  change (x 0)⁻¹*v 0*((x 0)⁻¹*w 0) + v 1*w 1 + v 2*w 2 + v 3*w 3 = _
  simp only [div_eq_mul_inv]; ring

theorem diagSym (x v w : E K 4) : diagF x v w = diagF x w v := by
  simp only [diag_apply]; ring

theorem diagND {x : E K 4} (hx : x 0 ≠ 0) (v : E K 4) (h : ∀ w, diagF x v w = 0) :
    v = 0 := by
  have h0 := h ![x 0,0,0,0]
  have h1 := h ![0,1,0,0]
  have h2 := h ![0,0,1,0]
  have h3 := h ![0,0,0,1]
  simp [diag_apply, hx] at h0 h1 h2 h3
  funext i; fin_cases i <;> assumption

def diagonalMetric {k : ℕ∞ω} (U : Opens (E K 4)) [ConnectedSpace U] [SecondCountableTopology K]
    (hU : ∀ x : U, x.val 0 ≠ 0) : Metric (openM (k := k) U) where
  g x := diagF x.val
  symm x := diagSym x.val
  nd x := diagND (hU x)
  regular := by
    apply regOpen (U := U) (G := fun x v w => diagF x v w)
    intro v w x hx
    apply ContDiffAt.contDiffWithinAt
    simp only [diag_apply]
    have hn : x 0 ≠ 0 := hU ⟨x,hx⟩
    fun_prop (disch := assumption)
end Diagonal

def aMetric : Metric aM := @diagonalMetric ℂ _ ω Adom aconn _ (fun x => x.prop)
def qMetric : Metric qM := @diagonalMetric ℝ _ ∞ Qdom qconn _ (fun x => ne_of_gt x.prop)

theorem qPositive (x : Qdom) (v : R) (hv : v ≠ 0) : 0 < diagF x.val v v := by
  rw [diag_apply]
  by_contra! H
  have h (a b c d : ℝ) (hh : a*a+b*b+c*c+d*d ≤ 0) :
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    have ha := sq_nonneg a
    have hb := sq_nonneg b
    have hc := sq_nonneg c
    have hd := sq_nonneg d
    constructor
    · nlinarith
    constructor
    · nlinarith
    constructor <;> nlinarith
  obtain ⟨h0,h1,h2,h3⟩ := h _ _ _ _ H
  have : v 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt x.prop)
  apply hv; funext i; fin_cases i <;> assumption

/-! ### The two slice maps and their manifold differentials -/

section OpenMaps
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (U : Opens V) (D : Opens W) (F : V → W) (hF : ∀ x : U, F x.val ∈ D)

def openMap (x : U) : D := ⟨F x.val, hF x⟩

theorem openMapSmooth (h : ∀ x : U, ContDiffAt ℝ ∞ F x.val) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,W) ∞ (openMap U D F hF) := by
  apply (ContMDiff.subtypeVal_comp_iff D _).mp
  intro x
  exact (h x).contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt

theorem openMapD (h : ∀ x : U, ContDiffAt ℝ ∞ F x.val) (x : U)
    (L : V →L[ℝ] W) (hd : HasFDerivAt F L x.val) (v : V) :
    mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W) (openMap U D F hF) x v = L v := by
  let f := openMap U D F hF
  have hvU := (contMDiff_subtype_val (I := 𝓘(ℝ,V)) (U := U) (n := ∞)).mdifferentiableAt
    (x := x) (by simp)
  have hvD := (contMDiff_subtype_val (I := 𝓘(ℝ,W)) (U := D) (n := ∞)).mdifferentiableAt
    (x := f x) (by simp)
  have hf := (openMapSmooth U D F hF h).mdifferentiableAt (x := x) (by simp)
  have h1 := mfderiv_comp_apply x hvD hf v
  have h2 := mfderiv_comp_apply x ((h x).contMDiffAt.mdifferentiableAt (by simp)) hvU v
  rw [dval] at h1 h2
  rw [mfderiv_eq_fderiv, hd.fderiv] at h2
  exact h1.symm.trans h2

end OpenMaps

/-- Logarithmic radius and normalized first coordinate of the Lorentzian slice. -/
def radiusSq (x : R) : ℝ := x 0*x 0 + x 1*x 1
def rho (x : R) : ℝ := (2:ℝ)⁻¹ * Real.log (radiusSq x)
def scaleC (x : R) : ℂ := (Real.exp (-rho x) : ℝ)
def unitU (x : R) : ℂ := scaleC x * u x

theorem radius_ne {x : R} (hx : u x ≠ 0) : radiusSq x ≠ 0 :=
  Complex.normSq_eq_zero.not.mpr hx

theorem rhoSmooth {x : R} (hx : u x ≠ 0) : ContDiffAt ℝ ∞ rho x := by
  have hr : ContDiff ℝ ∞ radiusSq := by unfold radiusSq; fun_prop
  exact contDiffAt_const.mul (hr.contDiffAt.log (radius_ne hx))

theorem rhoD {x : R} (hx : u x ≠ 0) : HasFDerivAt rho (rad x) x := by
  have h0 := (coord ℝ 0).hasFDerivAt (x := x)
  have h1 := (coord ℝ 1).hasFDerivAt (x := x)
  have hsq := (h0.mul h0).add (h1.mul h1)
  have H := (hsq.log (radius_ne hx)).const_mul (2:ℝ)⁻¹
  apply H.congr_fderiv
  symm; ext1 v
  rw [rad_apply, Complex.div_re]
  change v 0*x 0/radiusSq x + v 1*x 1/radiusSq x =
    (2:ℝ)⁻¹*((radiusSq x)⁻¹*(x 0*v 0 + x 0*v 0 + (x 1*v 1 + x 1*v 1)))
  ring

theorem scale_ne (x : R) : scaleC x ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
theorem unit_ne {x : R} (hx : u x ≠ 0) : unitU x ≠ 0 := mul_ne_zero (scale_ne x) hx

theorem unitSmooth {x : R} (hx : u x ≠ 0) : ContDiffAt ℝ ∞ unitU x :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp x (rhoSmooth hx).neg.exp).mul uCL.contDiff.contDiffAt

def castL (l : R →L[ℝ] ℝ) : R →L[ℝ] ℂ := Complex.ofRealCLM.comp l
def unitL (x : R) : R →L[ℝ] ℂ := (unitU x * Complex.I) • castL (ang x)

theorem unitD {x : R} (hx : u x ≠ 0) : HasFDerivAt unitU (unitL x) x := by
  have hs := Complex.ofRealCLM.hasFDerivAt.comp x (rhoD hx).neg.exp
  have H := hs.mul (uCL.hasFDerivAt (x := x))
  apply H.congr_fderiv
  symm; ext1 v
  change unitU x * Complex.I * (ang x v : ℂ) =
    scaleC x * u v + u x * ((Real.exp (-rho x) * -(rad x v) : ℝ) : ℂ)
  rw [ang_apply, rad_apply, Complex.ofReal_mul, Complex.ofReal_neg]
  let z := u v / u x
  have hz : z * u x = u v := div_mul_cancel₀ _ hx
  change scaleC x * u x * Complex.I * (z.im : ℂ) =
    scaleC x * u v + u x * (scaleC x * -(z.re : ℂ))
  rw [← hz]
  linear_combination (scaleC x*u x) * (Complex.re_add_im z)

def leftRaw (x : R) : C := ![unitU x, (rho x:ℂ), (x 2:ℂ), (x 3:ℂ)]
def rightRaw (x : R) : C := fun i => (x i : ℂ)

theorem left_mem (x : Pdom) : leftRaw x.val ∈ Adom := unit_ne x.prop
theorem right_mem (x : Qdom) : rightRaw x.val ∈ Adom := Complex.ofReal_ne_zero.mpr (ne_of_gt x.prop)

abbrev leftMap := openMap Pdom Adom leftRaw left_mem
abbrev rightMap := openMap Qdom Adom rightRaw right_mem

theorem leftSmoothAt (x : Pdom) : ContDiffAt ℝ ∞ leftRaw x.val := by
  apply contDiffAt_pi.mpr
  intro i; fin_cases i
  · exact unitSmooth x.prop
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (rhoSmooth x.prop)
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (coord ℝ 2).contDiff.contDiffAt
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (coord ℝ 3).contDiff.contDiffAt

theorem rightSmoothAt (x : Qdom) : ContDiffAt ℝ ∞ rightRaw x.val := by
  apply contDiffAt_pi.mpr
  intro i
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (coord ℝ i).contDiff.contDiffAt

theorem leftSmooth : ContMDiff (I ℝ 4) IR ∞ leftMap := openMapSmooth _ _ _ _ leftSmoothAt
theorem rightSmooth : ContMDiff (I ℝ 4) IR ∞ rightMap := openMapSmooth _ _ _ _ rightSmoothAt

/-- The first component of the differential is purely angular after division by the base point. -/
def leftL (x : R) : R →L[ℝ] C :=
  ContinuousLinearMap.pi ![unitL x, castL (rad x), castL (coord ℝ 2), castL (coord ℝ 3)]
def rightL : R →L[ℝ] C := ContinuousLinearMap.pi (fun i => castL (coord ℝ i))

theorem leftD (x : Pdom) (v : R) :
    mfderiv (I ℝ 4) IR leftMap x v = leftL x.val v := by
  apply openMapD _ _ _ _ leftSmoothAt
  apply hasFDerivAt_pi''
  intro i; fin_cases i
  · exact unitD x.prop
  · exact Complex.ofRealCLM.hasFDerivAt.comp _ (rhoD x.prop)
  · exact (castL (coord ℝ 2)).hasFDerivAt
  · exact (castL (coord ℝ 3)).hasFDerivAt

theorem rightD (x : Qdom) (v : R) :
    mfderiv (I ℝ 4) IR rightMap x v = rightL v := by
  apply openMapD _ _ _ _ rightSmoothAt
  apply hasFDerivAt_pi''
  intro i
  exact (castL (coord ℝ i)).hasFDerivAt

/-! ### Topological embeddings and pullbacks of the ambient metric -/

/-- The inverse on the image reconstructs the punctured-plane coordinate from
the angular factor and logarithmic radius. It extends continuously to all of the ambient space. -/
def leftBack (z : Adom) : Pdom :=
  ⟨pack (z.val 0 * (Real.exp (z.val 1).re : ℂ)) (z.val 2).re (z.val 3).re,
   mul_ne_zero z.prop (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))⟩

theorem leftEmb : Topology.IsEmbedding leftMap := by
  have hi : Function.LeftInverse leftBack leftMap := by
    intro x; apply Subtype.ext
    change pack (unitU x.val * (Real.exp (rho x.val) : ℂ)) (x.val 2) (x.val 3) = x.val
    have hc : unitU x.val * (Real.exp (rho x.val) : ℂ) = u x.val := by
      rw [unitU, scaleC, Real.exp_neg, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (rho x.val))]
    rw [hc, pack_eta]
  apply hi.isEmbedding _ leftSmooth.continuous
  apply Continuous.subtype_mk
  have hc (i : Fin 4) : Continuous (fun x : Adom => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hp : Continuous (fun x : Adom => x.val 0 * (Real.exp (x.val 1).re : ℂ)) :=
    (hc 0).mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (Complex.continuous_re.comp (hc 1))))
  apply continuous_pi; intro i; fin_cases i
  · exact Complex.continuous_re.comp hp
  · exact Complex.continuous_im.comp hp
  · exact Complex.continuous_re.comp (hc 2)
  · exact Complex.continuous_re.comp (hc 3)

def rightBack (z : Adom) : Qdom :=
  ⟨![‖z.val 0‖, (z.val 1).re, (z.val 2).re, (z.val 3).re], norm_pos_iff.mpr z.prop⟩

theorem rightEmb : Topology.IsEmbedding rightMap := by
  have hi : Function.LeftInverse rightBack rightMap := by
    intro x; apply Subtype.ext
    funext i; fin_cases i
    · change ‖(x.val 0 : ℂ)‖ = x.val 0
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos x.prop]
    all_goals rfl
  apply hi.isEmbedding _ rightSmooth.continuous
  apply Continuous.subtype_mk
  have hc (i : Fin 4) : Continuous (fun x : Adom => x.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  apply continuous_pi; intro i; fin_cases i
  · exact (hc 0).norm
  all_goals exact Complex.continuous_re.comp (hc _)

theorem leftInduced (x : Pdom) (v w : R) :
    diagF (leftMap x).val (mfderiv (I ℝ 4) IR leftMap x v) (mfderiv (I ℝ 4) IR leftMap x w) =
      (pForm x.val v w : ℂ) := by
  rw [leftD, leftD, diag_apply, pForm_apply]
  have h (a : R) : (leftL x.val a) 0 / (leftMap x).val 0 = Complex.I * (ang x.val a : ℂ) := by
    change unitU x.val * Complex.I * (ang x.val a : ℂ) / unitU x.val = _
    rw [mul_assoc, mul_div_cancel_left₀ _ (unit_ne x.prop)]
  rw [h,h]
  change Complex.I * (ang x.val v:ℂ) * (Complex.I * (ang x.val w:ℂ)) +
    (rad x.val v:ℂ)*(rad x.val w:ℂ) + (v 2:ℂ)*(w 2:ℂ) + (v 3:ℂ)*(w 3:ℂ) = _
  push_cast
  linear_combination (ang x.val v:ℂ)*(ang x.val w:ℂ)*Complex.I_mul_I

theorem rightInduced (x : Qdom) (v w : R) :
    diagF (rightMap x).val (mfderiv (I ℝ 4) IR rightMap x v) (mfderiv (I ℝ 4) IR rightMap x w) =
      (diagF x.val v w : ℂ) := by
  rw [rightD, rightD, diag_apply, diag_apply]
  push_cast
  rfl

def leftSlice : Slice space.P space.m aM aMetric where
  f := leftMap
  emb := leftEmb
  smooth := leftSmooth
  induced := leftInduced

def rightSlice : Slice qM qMetric aM aMetric where
  f := rightMap
  emb := rightEmb
  smooth := rightSmooth
  induced := rightInduced

def pair : WickPair space where
  A := aM
  realSmoothA := inferInstanceAs (IsManifold IR ∞ Adom)
  h := aMetric
  Q := qM
  mQ := qMetric
  pos := qPositive
  l := leftSlice
  r := rightSlice

/-! ### Commuting conjugations on the actual tangent images -/

/-- The two slices meet at (1,0,0,0). -/
def base : R := pack 1 0 0
def pStar : Pdom := ⟨base, one_ne_zero⟩
def qStar : Qdom := ⟨base, by change (0:ℝ) < 1; exact zero_lt_one⟩

theorem rhoBase : rho base = 0 := by
  norm_num [rho, radiusSq, base, pack]

theorem unitBase : unitU base = 1 := by
  rw [unitU, scaleC, rhoBase]; simp [base, u_pack]

theorem meet : leftMap pStar = rightMap qStar := by
  apply Subtype.ext; funext i; fin_cases i
  · change unitU base = ((1 : ℝ) : ℂ)
    simp [unitBase]
  · change (rho base : ℂ) = ((0 : ℝ) : ℂ)
    rw [rhoBase]
  all_goals rfl

def pFrame (v : R) : C := ![Complex.I*(v 1:ℂ), (v 0:ℂ), (v 2:ℂ), (v 3:ℂ)]

theorem pStarD (v : R) : mfderiv (I ℝ 4) IR leftMap pStar v = pFrame v := by
  rw [leftD]
  have hr : rad base v = v 0 := by rw [rad_apply, show u base = 1 from rfl, div_one]; rfl
  have ha : ang base v = v 1 := by rw [ang_apply, show u base = 1 from rfl, div_one]; rfl
  funext i; fin_cases i
  · change unitU base * Complex.I * (ang base v:ℂ) = _
    rw [unitBase, one_mul, ha]; rfl
  · change (rad base v:ℂ) = (v 0:ℂ)
    rw [hr]
  all_goals rfl

theorem qStarD (v : R) : mfderiv (I ℝ 4) IR rightMap qStar v = rightRaw v := rightD qStar v

/-- Conjugation fixing the Lorentzian tangent image: minus conjugation in the first slot. -/
def sigma : C →ₗ[ℝ] C where
  toFun z := ![-conj (z 0), conj (z 1), conj (z 2), conj (z 3)]
  map_add' a b := by funext i; fin_cases i <;> simp [Pi.add_apply, add_comm]
  map_smul' r a := by funext i; fin_cases i <;> simp [Complex.real_smul]

def tau : C →ₗ[ℝ] C where
  toFun z i := conj (z i)
  map_add' a b := by funext i; simp
  map_smul' r a := by funext i; simp [Complex.real_smul]

theorem sigmaFor : ConjFor (range (mfderiv (I ℝ 4) IR leftMap pStar)) sigma := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; funext i; fin_cases i <;> simp [sigma]
  · intro z; funext i; fin_cases i <;> simp [sigma]
  · intro z; constructor
    · intro hz
      have h0 : -conj (z 0) = z 0 := congrFun hz 0
      have h1 : conj (z 1) = z 1 := congrFun hz 1
      have h2 : conj (z 2) = z 2 := congrFun hz 2
      have h3 : conj (z 3) = z 3 := congrFun hz 3
      have hRe : (z 0).re = 0 := by
        have hh := congrArg Complex.re h0
        simp at hh; linarith
      refine ⟨![(z 1).re,(z 0).im,(z 2).re,(z 3).re], ?_⟩
      rw [pStarD]
      funext i; fin_cases i
      · change Complex.I * ((z 0).im:ℂ) = z 0
        apply Complex.ext <;> simp [hRe]
      · exact Complex.conj_eq_iff_re.mp h1
      · exact Complex.conj_eq_iff_re.mp h2
      · exact Complex.conj_eq_iff_re.mp h3
    · rintro ⟨v,rfl⟩
      have hf : sigma (pFrame v) = pFrame v := by
        funext i; fin_cases i <;> simp [sigma, pFrame]
      exact (congrArg (fun z : C => sigma z) (pStarD v)).trans (hf.trans (pStarD v).symm)

theorem tauFor : ConjFor (range (mfderiv (I ℝ 4) IR rightMap qStar)) tau := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; funext i; simp [tau]
  · intro z; funext i; simp [tau]
  · intro z; constructor
    · intro hz
      refine ⟨fun i => (z i).re, ?_⟩
      rw [qStarD]; funext i
      exact Complex.conj_eq_iff_re.mp (congrFun hz i)
    · rintro ⟨v,rfl⟩
      have hf : tau (rightRaw v) = rightRaw v := by funext i; simp [tau, rightRaw]
      exact (congrArg (fun z : C => tau z) (qStarD v)).trans (hf.trans (qStarD v).symm)

theorem compatible : StandardWickRotation pair := by
  refine ⟨pStar, qStar, meet, sigma, tau, sigmaFor, tauFor, ?_⟩
  intro z; funext i; fin_cases i <;> simp [sigma, tau]

end WickCylinder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462304.main) := by
  intro h
  exact WickCylinder.notStrong (h WickCylinder.space ⟨WickCylinder.pair, WickCylinder.compatible⟩)
