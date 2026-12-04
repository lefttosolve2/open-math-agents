import OMAStatements.S_mo_82809

open OMA.S_mo_82809 WeierstrassCurve NumberField Filter Set

lemma oma_germ {f g : ℂ → ℂ} {z : ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[nhds z] g) (w : ℂ) : f =ᶠ[nhdsWithin w {w}ᶜ] g := by
  have hmer : MeromorphicOn (fun x => f x - g x) univ := fun x _ => (hf x).sub (hg x)
  have ht : meromorphicOrderAt (fun x => f x - g x) z = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with x hx
    exact sub_eq_zero.mpr hx
  have hh : meromorphicOrderAt (fun x => f x - g x) w = ⊤ := by
    by_contra hw
    exact (hmer.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ w) (mem_univ z) hw) ht
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hh] with x hx
  exact sub_eq_zero.mp hx

lemma oma_wp_nconst (P : PeriodPair) (z c : ℂ) : ¬ P.weierstrassP =ᶠ[nhds z] fun _ => c := by
  intro h
  have hg := oma_germ P.meromorphic_weierstrassP (fun _ => analyticAt_const.meromorphicAt) h 0
  have h1 := meromorphicOrderAt_congr hg
  rw [P.order_weierstrassP 0 P.lattice.zero_mem] at h1
  have h2 : 0 ≤ meromorphicOrderAt (fun _ : ℂ => c) 0 := analyticAt_const.meromorphicOrderAt_nonneg
  rw [← h1] at h2
  exact (not_le_of_gt (show (-2 : WithTop ℤ) < 0 by decide)) h2

lemma oma_ode_germ {h a : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) (ha : AnalyticAt ℂ a z)
    (h0 : h z = 0) (h1 : deriv h z = 0)
    (h2 : deriv (deriv h) =ᶠ[nhds z] fun x => a x * h x) : h =ᶠ[nhds z] 0 := by
  apply analyticOrderAt_eq_top.mp
  have hle : analyticOrderAt h z ≤ analyticOrderAt (deriv (deriv h)) z := by
    rw [analyticOrderAt_congr h2]
    change analyticOrderAt h z ≤ analyticOrderAt (a * h) z
    rw [analyticOrderAt_mul ha hh]
    exact le_add_self
  by_contra hn
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hn
  have ht := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 2) hh).mpr (by
    intro i hi
    interval_cases i
    · simpa using h0
    · simpa using h1)
  rw [← hn] at ht
  norm_cast at ht
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have d1 : analyticOrderAt (deriv h) z = (m + 1 : ℕ) := by
    apply analyticOrderAt_deriv_of_pos hh
    rw [← hn]
    push_cast
    ring
  have d2 : analyticOrderAt (deriv (deriv h)) z = (m : ℕ) := by
    apply analyticOrderAt_deriv_of_pos hh.deriv
    exact_mod_cast d1
  rw [← hn, d2] at hle
  norm_cast at hle
  omega

lemma oma_wp_ode (P : PeriodPair) {z : ℂ} (hz : z ∉ P.lattice) :
    deriv (deriv P.weierstrassP) z = 6 * P.weierstrassP z ^ 2 - P.g₂ / 2 := by
  let p := P.weierstrassP
  have hp : AnalyticAt ℂ p z := P.analyticOnNhd_weierstrassP z hz
  have hd : analyticOrderAt (deriv p) z ≠ ⊤ := by
    intro h
    have hh : deriv (fun w => p w - p z) =ᶠ[nhds z] deriv p := by
      filter_upwards [hp.eventually_analyticAt] with w hw
      exact hw.differentiableAt.hasDerivAt.sub_const _ |>.deriv
    have hc : analyticOrderAt (fun w => p w - p z) z = ⊤ := by
      apply (analyticOrderAt_deriv_eq_top_iff_of_eq_zero (hp.sub analyticAt_const) (sub_self _)).mp
      exact (analyticOrderAt_congr hh).trans h
    exact oma_wp_nconst P z (p z) (Filter.Eventually.mono (analyticOrderAt_eq_top.mp hc)
      fun w hw => sub_eq_zero.mp hw)
  have hprod : (fun w => deriv p w * (2 * deriv (deriv p) w - (12 * p w ^ 2 - P.g₂))) =ᶠ[nhds z] 0 := by
    filter_upwards [P.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    have hEq : (fun t => deriv p t ^ 2) =ᶠ[nhds w] fun t => 4 * p t ^ 3 - P.g₂ * p t - P.g₃ := by
      filter_upwards [P.isClosed_lattice.isOpen_compl.mem_nhds hw] with t ht
      simpa only [p, P.deriv_weierstrassP] using P.derivWeierstrassP_sq t ht
    have ha : AnalyticAt ℂ p w := P.analyticOnNhd_weierstrassP w hw
    have hL := (ha.deriv.differentiableAt.hasDerivAt.pow 2).deriv
    have hR := (((ha.differentiableAt.hasDerivAt.pow 3).const_mul 4).sub
      (ha.differentiableAt.hasDerivAt.const_mul P.g₂)).sub_const P.g₃ |>.deriv
    have h := hEq.deriv_eq
    change deriv (deriv p ^ 2) w = deriv (fun x => ((fun y => 4 * (p ^ 3) y) - fun y => P.g₂ * p y) x - P.g₃) w at h
    rw [hL, hR] at h
    change _ = (0 : ℂ)
    norm_num at h
    linear_combination h
  let q : ℂ → ℂ := fun w => 2 * deriv (deriv p) w - (12 * p w ^ 2 - P.g₂)
  have hq : AnalyticAt ℂ q z := by
    dsimp [q]
    have h := hp.deriv.deriv
    fun_prop (disch := assumption)
  have ht := analyticOrderAt_eq_top.mpr hprod
  change analyticOrderAt (deriv p * q) z = ⊤ at ht
  rw [analyticOrderAt_mul hp.deriv hq, ENat.add_eq_top] at ht
  have hh : q =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp (ht.resolve_left hd)
  have he := hh.eq_of_nhds
  change 2 * deriv (deriv p) z - (12 * p z ^ 2 - P.g₂) = 0 at he
  linear_combination he / 2

lemma oma_coeff (P : PeriodPair) (h1 : (1 : ℂ) ∉ P.lattice) (A : WeierstrassCurve ℂ)
    [A.IsShortNF] (hEq : ∀ z : ℂ, z ∉ P.lattice →
      A.toAffine.Equation (P.weierstrassP z) (P.derivWeierstrassP z / 2)) :
    A.a₄ = -P.g₂ / 4 ∧ A.a₆ = -P.g₃ / 4 := by
  have h (z : ℂ) (hz : z ∉ P.lattice) : (4 * A.a₄ + P.g₂) * P.weierstrassP z + (4 * A.a₆ + P.g₃) = 0 := by
    have he := (Affine.equation_iff _ _).mp (hEq z hz)
    change (P.derivWeierstrassP z / 2)^2 + A.a₁ * P.weierstrassP z * (P.derivWeierstrassP z / 2) + _ = _ at he
    simp only [toAffine, IsShortNF.a₁, IsShortNF.a₂, IsShortNF.a₃, zero_mul, add_zero] at he
    linear_combination P.derivWeierstrassP_sq z hz - 4 * he
  have h4 : 4 * A.a₄ + P.g₂ = 0 := by
    by_contra hn
    apply oma_wp_nconst P 1 (-(4 * A.a₆ + P.g₃) / (4 * A.a₄ + P.g₂))
    filter_upwards [P.isClosed_lattice.isOpen_compl.mem_nhds h1] with z hz
    apply (eq_div_iff hn).mpr
    linear_combination h z hz
  have h6 := h 1 h1
  rw [h4, zero_mul, zero_add] at h6
  exact ⟨by linear_combination h4 / 4, by linear_combination h6 / 4⟩

lemma oma_wp_symm (P : PeriodPair) (h1 : (1 : ℂ) ∉ P.lattice)
    (c : ℂ) (h4 : c^4 * P.g₂ = P.g₂)
    (hx : c^2 * P.weierstrassP 1 = P.weierstrassP 1)
    (hy : c^3 * P.derivWeierstrassP 1 = P.derivWeierstrassP 1) : c - 1 ∈ P.lattice := by
  let p := P.weierstrassP
  let T : ℂ → ℂ := fun z => c * (z - 1) + 1
  let G : ℂ → ℂ := fun z => c^2 * p (T z)
  have ht1 : T 1 = 1 := by simp [T]
  have hT (z : ℂ) : AnalyticAt ℂ T z := by dsimp [T]; fun_prop
  have dT (z : ℂ) : HasDerivAt T c z := by
    simpa only [T, id_eq, mul_one] using (((hasDerivAt_id z).sub_const 1).const_mul c).add_const 1
  have compD (f : ℂ → ℂ) (a z : ℂ) (hf : DifferentiableAt ℂ f (T z)) :
      deriv (fun w => a * f (T w)) z = a * (deriv f (T z) * c) :=
    ((hf.hasDerivAt.comp z (dT z)).const_mul a).deriv
  have ap {z : ℂ} (hz : z ∉ P.lattice) : AnalyticAt ℂ p z := P.analyticOnNhd_weierstrassP z hz
  have aG {z : ℂ} (hz : T z ∉ P.lattice) : AnalyticAt ℂ G z :=
    analyticAt_const.mul ((ap hz).comp (hT z))
  have dG {z : ℂ} (hz : T z ∉ P.lattice) : deriv G z = c^3 * deriv p (T z) := by
    rw [show deriv G z = _ from compD p (c^2) z (ap hz).differentiableAt]
    ring
  have ddG {z : ℂ} (hz : T z ∉ P.lattice) : deriv (deriv G) z = 6 * G z ^ 2 - P.g₂ / 2 := by
    have hh : deriv G =ᶠ[nhds z] fun w => c^3 * deriv p (T w) := by
      filter_upwards [(hT z).continuousAt (P.isClosed_lattice.isOpen_compl.mem_nhds hz)] with w hw
      exact dG hw
    rw [hh.deriv_eq, compD _ _ _ (ap hz).deriv.differentiableAt]
    have hO := oma_wp_ode P hz
    change deriv (deriv p) (T z) = _ at hO
    rw [hO]
    dsimp only [G]
    linear_combination -h4 / 2
  have hT1 : T 1 ∉ P.lattice := by rwa [ht1]
  have ap1 := ap h1
  have aG1 := aG hT1
  let d : ℂ → ℂ := fun z => p z - G z
  have dl : deriv d 1 = 0 := by
    rw [show deriv d 1 = deriv p 1 - deriv G 1 from
      (ap1.differentiableAt.hasDerivAt.sub aG1.differentiableAt.hasDerivAt).deriv,
      dG hT1, ht1]
    simp only [p, P.deriv_weierstrassP, hy, sub_self]
  have dEq : deriv (deriv d) =ᶠ[nhds (1 : ℂ)] fun z => (6 * (p z + G z)) * d z := by
    filter_upwards [P.isClosed_lattice.isOpen_compl.mem_nhds h1,
      (hT 1).continuousAt (P.isClosed_lattice.isOpen_compl.mem_nhds hT1)] with z hz htz
    have hd : deriv d =ᶠ[nhds z] fun w => deriv p w - deriv G w := by
      filter_upwards [(ap hz).eventually_analyticAt, (aG htz).eventually_analyticAt] with w hw hw'
      exact (hw.differentiableAt.hasDerivAt.sub hw'.differentiableAt.hasDerivAt).deriv
    rw [hd.deriv_eq, show deriv (fun w => deriv p w - deriv G w) z = _ from
      ((ap hz).deriv.differentiableAt.hasDerivAt.sub (aG htz).deriv.differentiableAt.hasDerivAt).deriv,
      show deriv (deriv p) z = _ from oma_wp_ode P hz, ddG htz]
    dsimp only [d]
    ring
  have h : d =ᶠ[nhds (1 : ℂ)] 0 := oma_ode_germ (ap1.sub aG1)
    (analyticAt_const.mul (ap1.add aG1)) (by simp [d, G, ht1, p, hx]) dl dEq
  have hg : Meromorphic G := fun z => analyticAt_const.meromorphicAt.mul
    ((P.meromorphic_weierstrassP (T z)).comp_analyticAt (hT z))
  have heq : p =ᶠ[nhds (1 : ℂ)] G := by
    filter_upwards [h] with w hw
    exact sub_eq_zero.mp hw
  have horder := meromorphicOrderAt_congr (oma_germ P.meromorphic_weierstrassP hg heq 0)
  rw [show meromorphicOrderAt p 0 = _ from P.order_weierstrassP 0 P.lattice.zero_mem] at horder
  by_contra hc'
  have hT0 : T 0 ∉ P.lattice := by
    have hzero : T 0 = -(c - 1) := by dsimp [T]; ring
    rw [hzero]
    intro hmem
    exact hc' (by simpa only [neg_neg] using P.lattice.neg_mem hmem)
  have hnon := (aG hT0).meromorphicOrderAt_nonneg
  rw [← horder] at hnon
  exact (not_le_of_gt (show (-2 : WithTop ℤ) < 0 by decide)) hnon

lemma oma_lattice_unit {K : Subfield ℂ} [NumberField K] (f : Ideal (RingOfIntegers K))
    (hu : ∀ u : (RingOfIntegers K)ˣ, (u : RingOfIntegers K) - 1 ∈ f → u = 1)
    {c : ℂ} {n : ℕ} (hn : c ^ (n + 1) = 1) (hc : c - 1 ∈ idealLattice f) : c = 1 := by
  obtain ⟨a, ha, he⟩ := hc
  let m := K.subtype.comp (algebraMap (RingOfIntegers K) K)
  change m a = c - 1 at he
  have hmap : m (a + 1) = c := by rw [map_add, map_one, he, sub_add_cancel]
  have hm : Function.Injective m := K.subtype.injective.comp (IsFractionRing.injective (RingOfIntegers K) K)
  have hp : (a + 1) ^ (n + 1) = 1 := hm (by rw [map_pow, hmap, hn, map_one])
  let u : (RingOfIntegers K)ˣ := ⟨a + 1, (a + 1)^n,
    by rw [← pow_succ', hp], by rw [← pow_succ, hp]⟩
  have hu' : (u : RingOfIntegers K) - 1 ∈ f := by simpa [u] using ha
  have e : (u : RingOfIntegers K) = 1 := by rw [hu u hu', Units.val_one]
  rw [← hmap, show a + 1 = (u : RingOfIntegers K) from rfl, e, map_one]

lemma oma_no_one {K : Subfield ℂ} [NumberField K] (f : Ideal (RingOfIntegers K))
    (hu : ∀ u : (RingOfIntegers K)ˣ, (u : RingOfIntegers K) - 1 ∈ f → u = 1) :
    (1 : ℂ) ∉ idealLattice f := by
  intro h
  obtain ⟨a, ha, he⟩ := h
  have h' : ((-1 : ℂ) - 1) ∈ idealLattice f := by
    refine ⟨-a - a, f.sub_mem (f.neg_mem ha) ha, ?_⟩
    rw [map_sub, map_neg, he]
  have he := oma_lattice_unit f hu (n := 1) (c := -1) (by norm_num) h'
  norm_num at he

lemma oma_cube : ∃ c : ℂ, c ^ 3 = 1 ∧ c ≠ 1 := by
  let a : ℂ := (Real.sqrt 3 : ℝ)
  have ha : a ^ 2 = 3 := by
    dsimp [a]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have ht : (a * Complex.I)^2 = -3 := by rw [mul_pow, ha, Complex.I_sq]; norm_num
  let c : ℂ := (-1 + a * Complex.I) / 2
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]
    linear_combination (a * Complex.I - 3) / 8 * ht
  · intro e
    have h := congrArg Complex.re e
    norm_num [c, a, Complex.div_re, Complex.mul_re] at h

lemma oma_conjSum {P : PeriodPair} (h : ∀ z ∈ P.lattice, star z ∈ P.lattice)
    (f : ℂ → ℂ) (hf : ∀ z, star (f z) = f (star z)) :
    star (∑' l : P.lattice, f l) = ∑' l : P.lattice, f l := by
  let e : P.lattice ≃ P.lattice := ⟨fun l => ⟨star (l : ℂ), h l l.2⟩,
    fun l => ⟨star (l : ℂ), h l l.2⟩, fun l => Subtype.ext (star_star _),
    fun l => Subtype.ext (star_star _)⟩
  change Complex.conjCLE (∑' l : P.lattice, f l) = _
  rw [ContinuousLinearEquiv.map_tsum]
  simp only [Complex.conjCLE_apply, ← Complex.star_def, hf]
  exact e.tsum_eq (fun l => f l)

lemma oma_real_values {P : PeriodPair} (h : ∀ z ∈ P.lattice, star z ∈ P.lattice) :
    P.weierstrassP 1 ∈ realSubfield ∧ P.derivWeierstrassP 1 / 2 ∈ realSubfield ∧
      P.g₂ ∈ realSubfield ∧ P.g₃ ∈ realSubfield := by
  have fix (z : ℂ) (hz : star z = z) : z ∈ realSubfield := by
    exact ⟨z.re, Complex.conj_eq_iff_re.mp hz⟩
  have hG (n : ℕ) : P.G n ∈ realSubfield := by
    apply fix
    exact oma_conjSum h (fun z => (z ^ n)⁻¹) (by simp)
  refine ⟨fix _ ?_, div_mem (fix _ ?_) (by norm_num) , ?_, ?_⟩
  · exact oma_conjSum h (fun z => 1 / (1 - z) ^ 2 - 1 / z ^ 2) (by simp)
  · unfold PeriodPair.derivWeierstrassP
    rw [star_neg, oma_conjSum h (fun z => 2 / (1 - z) ^ 3) (by simp)]
  · exact mul_mem (by norm_num) (hG 4)
  · exact mul_mem (by norm_num) (hG 6)

lemma oma_marked_trans {F : Type*} [Field F] {A B D : WeierstrassCurve F}
    {x y X Y U V : F} (h : MarkedIsomorphic A x y B X Y)
    (k : MarkedIsomorphic B X Y D U V) : MarkedIsomorphic A x y D U V := by
  obtain ⟨C, hC, hx, hy⟩ := h
  obtain ⟨T, hT, hX, hY⟩ := k
  refine ⟨T * C, by rw [mul_smul, hC, hT], ?_, ?_⟩
  · rw [hx, hX, VariableChange.mul_def]
    dsimp only
    simp only [Units.val_mul]
    ring
  · rw [hy, hX, hY, VariableChange.mul_def]
    dsimp only
    simp only [Units.val_mul]
    ring

lemma oma_forward {F : Type*} [Field F] (D : VariableChange F) (E : WeierstrassCurve F) (x y : F) :
    let X := (x - D.r) / (D.u : F)^2
    let Y := (y - (D.u : F)^2 * D.s * X - D.t) / (D.u : F)^3
    MarkedIsomorphic E x y (D • E) X Y ∧ MarkedIsomorphic (D • E) X Y E x y := by
  dsimp only
  refine ⟨⟨D, rfl, ?_, ?_⟩, ⟨D⁻¹, inv_smul_smul _ _, ?_, ?_⟩⟩
  · field_simp [D.u.ne_zero]
    ring
  · field_simp [D.u.ne_zero]
    ring
  · rw [VariableChange.inv_def]
    dsimp only
    simp only [Units.val_inv_eq_inv_val]
    field_simp [D.u.ne_zero]
    ring
  · rw [VariableChange.inv_def]
    dsimp only
    simp only [Units.val_inv_eq_inv_val]
    field_simp [D.u.ne_zero]
    ring

lemma oma_map {F G : Type*} [Field F] [Field G] (i : F →+* G)
    {A B : WeierstrassCurve F} {x y X Y : F}
    (h : MarkedIsomorphic A x y B X Y) : MarkedIsomorphic (A.map i) (i x) (i y) (B.map i) (i X) (i Y) := by
  obtain ⟨C,hC,hx,hy⟩ := h
  refine ⟨C.map i, by rw [map_variableChange, hC], ?_, ?_⟩
  · simpa using congrArg i hx
  · simpa using congrArg i hy

lemma oma_short_scale {F : Type*} [Field F] [CharZero F] {A B : WeierstrassCurve F}
    [A.IsShortNF] [B.IsShortNF] (C : VariableChange F) (h : C • A = B) :
    C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧
      A.a₄ = (C.u : F)^4 * B.a₄ ∧ A.a₆ = (C.u : F)^6 * B.a₆ := by
  have h1 := congrArg WeierstrassCurve.a₁ h
  have h2 := congrArg WeierstrassCurve.a₂ h
  have h3 := congrArg WeierstrassCurve.a₃ h
  have h4 := congrArg WeierstrassCurve.a₄ h
  have h6 := congrArg WeierstrassCurve.a₆ h
  have hs : C.s = 0 := by
    simpa [variableChange_a₁, IsShortNF.a₁, Units.ne_zero] using h1
  have hr : C.r = 0 := by
    simpa [variableChange_a₂, IsShortNF.a₁, IsShortNF.a₂, hs, Units.ne_zero] using h2
  have ht : C.t = 0 := by
    simpa [variableChange_a₃, IsShortNF.a₁, IsShortNF.a₃, hr, Units.ne_zero] using h3
  refine ⟨hr,hs,ht,?_,?_⟩
  · simp [variableChange_a₄, hr, hs, ht, Units.val_inv_eq_inv_val] at h4
    field_simp [C.u.ne_zero] at h4
    linear_combination h4
  · simp [variableChange_a₆, hr, ht, Units.val_inv_eq_inv_val] at h6
    field_simp [C.u.ne_zero] at h6
    linear_combination h6

lemma oma_marked_eq {F : Type*} [Field F] {A B : WeierstrassCurve F}
    {x y X Y : F} (h : MarkedIsomorphic A x y B X Y) (hxy : A.toAffine.Equation x y) :
    B.toAffine.Equation X Y := by
  obtain ⟨C,hC,hx,hy⟩ := h
  rw [← hC, Affine.equation_iff']
  rw [Affine.equation_iff', hx, hy] at hxy
  simp only [toAffine, variableChange_def, Units.val_inv_eq_inv_val]
  convert congrArg (fun z : F => z / (C.u : F)^6) hxy using 1
  · dsimp only [toAffine]
    field_simp [C.u.ne_zero]
    ring
  · simp

lemma oma_real_scale (L : Subfield ℂ) (u : ℂ) (hu : u ≠ 0)
    (A : WeierstrassCurve ℂ) (B : WeierstrassCurve L) (X Y : L) (a b : ℂ)
    (ha4 : A.a₄ = u^4 * (B.a₄ : ℂ)) (ha6 : A.a₆ = u^6 * (B.a₆ : ℂ))
    (ha : a = u^2 * (X : ℂ)) (hb : b = u^3 * (Y : ℂ))
    (h4 : A.a₄ ∈ realSubfield) (h6 : A.a₆ ∈ realSubfield)
    (hra : a ∈ realSubfield) (hrb : b ∈ realSubfield) (hbn : b ≠ 0)
    (han : A.a₄ ≠ 0 ∨ a ≠ 0) [B.IsShortNF] [B.IsElliptic]
    (he : B.toAffine.Equation X Y) :
    let i : ↥(L ⊓ realSubfield) →+* L := Subfield.inclusion inf_le_left
    ∃ (E₀ : WeierstrassCurve ↥(L ⊓ realSubfield)) (x₀ y₀ : ↥(L ⊓ realSubfield)),
      E₀.IsElliptic ∧ E₀.toAffine.Nonsingular x₀ y₀ ∧
      MarkedIsomorphic (E₀.map i) (i x₀) (i y₀) B X Y := by
  intro i
  have hY : (Y : ℂ) ≠ 0 := by intro e; apply hbn; rw [hb,e,mul_zero]
  obtain ⟨v, hv, hvr⟩ : ∃ v : L, (v : ℂ) ≠ 0 ∧ u * (v : ℂ) ∈ realSubfield := by
    rcases han with h4n | hxn
    · have hB : (B.a₄ : ℂ) ≠ 0 := by intro e; apply h4n; rw [ha4,e,mul_zero]
      refine ⟨B.a₄ / Y, ?_, ?_⟩
      · change (B.a₄ : ℂ) / (Y : ℂ) ≠ 0
        exact div_ne_zero hB hY
      · have e : u * ((B.a₄ : ℂ) / (Y : ℂ)) = A.a₄ / b := by rw [ha4,hb]; field_simp
        change u * ((B.a₄ : ℂ) / (Y : ℂ)) ∈ realSubfield
        rw [e]
        exact div_mem h4 hrb
    · have hX : (X : ℂ) ≠ 0 := by intro e; apply hxn; rw [ha,e,mul_zero]
      refine ⟨Y / X, ?_, ?_⟩
      · change (Y : ℂ) / (X : ℂ) ≠ 0
        exact div_ne_zero hY hX
      · have e : u * ((Y : ℂ) / (X : ℂ)) = b / a := by rw [ha,hb]; field_simp
        change u * ((Y : ℂ) / (X : ℂ)) ∈ realSubfield
        rw [e]
        exact div_mem hrb hra
  have hv' : v ≠ 0 := by intro e; apply hv; rw [e]; rfl
  let S : VariableChange L := ⟨Units.mk0 v hv', 0, 0, 0⟩
  let M := S • B
  let X' : L := X / v^2
  let Y' : L := Y / v^3
  have hquot (n : ℕ) (z : L) (h : u^n * (z : ℂ) ∈ realSubfield) :
      (z : ℂ) / (v : ℂ)^n ∈ realSubfield := by
    have ee : (z : ℂ) / (v : ℂ)^n = (u^n * (z : ℂ)) / (u * (v : ℂ))^n := by
      rw [mul_pow]; field_simp
    rw [ee]
    exact div_mem h (pow_mem hvr _)
  have hM4 : (M.a₄ : ℂ) ∈ realSubfield := by
    have hh : M.a₄ = B.a₄ / v^4 := by
      simp [M,S,variableChange_a₄,Units.val_inv_eq_inv_val,div_eq_mul_inv,mul_comm,inv_pow]
    rw [hh]
    exact hquot 4 _ (ha4 ▸ h4)
  have hM6 : (M.a₆ : ℂ) ∈ realSubfield := by
    have hh : M.a₆ = B.a₆ / v^6 := by
      simp [M,S,variableChange_a₆,Units.val_inv_eq_inv_val,div_eq_mul_inv,mul_comm,inv_pow]
    rw [hh]
    exact hquot 6 _ (ha6 ▸ h6)
  have hMX : (X' : ℂ) ∈ realSubfield := hquot 2 _ (ha ▸ hra)
  have hMY : (Y' : ℂ) ∈ realSubfield := hquot 3 _ (hb ▸ hrb)
  let W : WeierstrassCurve ↥(L ⊓ realSubfield) := ⟨0,0,0,⟨M.a₄, M.a₄.2, hM4⟩,⟨M.a₆, M.a₆.2,hM6⟩⟩
  let X₀ : ↥(L ⊓ realSubfield) := ⟨X',X'.2,hMX⟩
  let Y₀ : ↥(L ⊓ realSubfield) := ⟨Y',Y'.2,hMY⟩
  have hW : W.map i = M := by
    apply WeierstrassCurve.ext
    · simp [W,M,S,variableChange_a₁]
    · simp [W,M,S,variableChange_a₂]
    · simp [W,M,S,variableChange_a₃]
    · rfl
    · rfl
  have hΔ : W.Δ ≠ 0 := by
    intro hn
    have hD : (W.map i).Δ = 0 := by rw [map_Δ, hn, map_zero]
    rw [hW] at hD
    exact M.isUnit_Δ.ne_zero hD
  have hxy : MarkedIsomorphic B X Y M X' Y' ∧ MarkedIsomorphic M X' Y' B X Y := by
    simpa [S,X',Y'] using oma_forward S B X Y
  refine ⟨W,X₀,Y₀,(isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hΔ), ?_, ?_⟩
  · apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    apply (Affine.map_equation W.toAffine i.injective X₀ Y₀).mp
    change (W.map i).toAffine.Equation X' Y'
    rw [hW]
    exact oma_marked_eq hxy.1 he
  · change MarkedIsomorphic (W.map i) X' Y' B X Y
    rw [hW]
    exact hxy.2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_82809.main := by
  intro K L _ _ hKL hdim hreal f hf hcon hu hr E x y hE hxy htor
  rcases htor with ⟨P,A,hP,hA,hshort,heq,hm⟩
  have h1 : (1 : ℂ) ∉ P.lattice := by
    change (1 : ℂ) ∉ (P.lattice : Set ℂ)
    rw [hP]
    exact oma_no_one f hu
  have hcj : ∀ z ∈ P.lattice, star z ∈ P.lattice := by
    change ∀ z ∈ (P.lattice : Set ℂ), star z ∈ (P.lattice : Set ℂ)
    rwa [hP]
  obtain ⟨hpr,hdr,hg₂,hg₃⟩ := oma_real_values hcj
  obtain ⟨hA4,hA6⟩ := oma_coeff P h1 A heq
  have hA4r : A.a₄ ∈ realSubfield := hA4 ▸ div_mem (neg_mem hg₂) (by norm_num)
  have hA6r : A.a₆ ∈ realSubfield := hA6 ▸ div_mem (neg_mem hg₃) (by norm_num)
  have rigid (c : ℂ) (n : ℕ) (hn : c^(n+1) = 1) (h4 : c^4 * P.g₂ = P.g₂)
      (hx : c^2 * P.weierstrassP 1 = P.weierstrassP 1)
      (hy : c^3 * P.derivWeierstrassP 1 = P.derivWeierstrassP 1) : c = 1 := by
    apply oma_lattice_unit f hu hn
    rw [← hP]
    exact oma_wp_symm P h1 c h4 hx hy
  have hdy : P.derivWeierstrassP 1 / 2 ≠ 0 := by
    intro hb
    have hzero : P.derivWeierstrassP 1 = 0 := by linear_combination 2 * hb
    have h := rigid (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by rw [hzero, mul_zero])
    norm_num at h
  have hax : A.a₄ ≠ 0 ∨ P.weierstrassP 1 ≠ 0 := by
    by_contra hh
    obtain ⟨h4,hx⟩ := not_or.mp hh
    have h4' : A.a₄ = 0 := Classical.not_not.mp h4
    have hx' : P.weierstrassP 1 = 0 := Classical.not_not.mp hx
    have hg : P.g₂ = 0 := by linear_combination 4 * hA4 - 4 * h4'
    obtain ⟨c,hc,hne⟩ := oma_cube
    exact hne (rigid c 2 hc (by rw [hg,mul_zero]) (by rw [hx',mul_zero]) (by rw [hc,one_mul]))
  obtain ⟨D,hD⟩ := E.exists_variableChange_isShortNF
  let B := D • E
  have hB : B.IsShortNF := hD
  have hBm : (B.map L.subtype).IsShortNF := by
    rw [isShortNF_iff] at hB ⊢
    simpa only [map_a₁, map_a₂, map_a₃, map_eq_zero] using hB
  let X := (x - D.r) / (D.u : L)^2
  let Y := (y - (D.u : L)^2 * D.s * X - D.t) / (D.u : L)^3
  have hh : MarkedIsomorphic E x y B X Y ∧ MarkedIsomorphic B X Y E x y := oma_forward D E x y
  have heB : B.toAffine.Equation X Y := oma_marked_eq hh.1 ((Affine.nonsingular_iff x y).mp hxy).1
  obtain ⟨C,hC,hX,hY⟩ := oma_marked_trans hm (oma_map L.subtype hh.1)
  obtain ⟨hr,hs,ht,h4,h6⟩ := oma_short_scale C hC
  simp only [hr,hs,ht,mul_zero,zero_mul,add_zero] at hX hY
  obtain ⟨W,x₀,y₀,hW,hxy₀,hIso⟩ := oma_real_scale L (C.u : ℂ) C.u.ne_zero A B X Y
    _ _ h4 h6 hX hY hA4r hA6r hpr hdr hdy hax heB
  exact ⟨W,x₀,y₀,hW,hxy₀,oma_marked_trans hIso hh.2⟩
