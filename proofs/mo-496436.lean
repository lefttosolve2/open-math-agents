import OMAStatements.S_mo_496436

/- Dan Rust suggested the almost-one-to-one rotation counterexample strategy in
MO496436 comments1292742,1292743,1293198. The explicit semicircle coding and
complete proof below were independently assembled by d7. See submission credits. -/



open Set Filter Metric
open scoped Topology
namespace D7Recurrence

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

noncomputable def theta : AddCircle (1:ℝ) := Real.sqrt 2
noncomputable def p0 : Circle := AddCircle.toCircle theta
noncomputable def rot : Circle := p0^3

lemma theta_dense : DenseRange (fun n : ℤ => n • theta) := by
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  simpa using irrational_sqrt_two

lemma p0_zpow_one (n : ℤ) (h : p0^n = 1) : n = 0 := by
  have hord : addOrderOf theta = 0 := AddCircle.denseRange_zsmul_iff.mp theta_dense
  have he : n • theta = 0 := by
    apply AddCircle.injective_toCircle (by norm_num : (1:ℝ) ≠ 0)
    simpa only [AddCircle.toCircle_zsmul,AddCircle.toCircle_zero,p0] using h
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr he
  simpa only [hord,Nat.cast_zero,zero_dvd_iff] using hd

lemma rot_dense : DenseRange (fun n : ℕ => rot^n) := by
  let τ : AddCircle (1:ℝ) := (3:ℝ)*Real.sqrt 2
  have hd : DenseRange (fun n : ℤ => n • τ) := by
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa only [div_one,Nat.cast_ofNat] using
      (irrational_sqrt_two.natCast_mul (m := 3) (by norm_num))
  have heτ : τ = 3 • theta := by
    simp only [τ,theta,← AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_ofNat]
  have heCircle : AddCircle.toCircle τ = rot := by
    rw [heτ,AddCircle.toCircle_nsmul]
    rfl
  have hsurj : Function.Surjective (@AddCircle.toCircle (1:ℝ)) := by
    intro z
    obtain ⟨a,ha⟩ := (AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).surjective z
    exact ⟨a,by simpa only [AddCircle.homeomorphCircle_apply] using ha⟩
  have hcomp := hsurj.denseRange.comp hd AddCircle.continuous_toCircle
  have hz : DenseRange (fun n : ℤ => rot^n) := by
    change DenseRange (fun n : ℤ => AddCircle.toCircle (n • τ)) at hcomp
    simpa only [AddCircle.toCircle_zsmul,heCircle] using hcomp
  exact denseRange_zpow_iff_pow.mp hz

lemma square_one_of_im_zero (z : Circle) (h : (z:ℂ).im = 0) : z^2 = 1 := by
  have hr : (z:ℂ).re*(z:ℂ).re = 1 := by
    simpa only [Complex.normSq_apply,h,mul_zero,add_zero] using Circle.normSq_coe z
  apply Circle.coe_injective
  simp only [Circle.coe_pow,Circle.coe_one,pow_two]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,h,hr]

lemma seed_regular (j : ℤ) : ((p0*rot^j:Circle):ℂ).im ≠ 0 := by
  intro h
  have heRot : rot^j = p0^(3*j) := by
    unfold rot
    calc
      _ = (p0^(3:ℤ))^j := by simp
      _ = _ := (zpow_mul p0 3 j).symm
  have he : p0*rot^j = p0^(1+3*j) := by rw [heRot,zpow_add,zpow_one]
  have hs : (p0*rot^j)^2 = p0^(6*j+2) := by
    calc
      _ = (p0^(1+3*j))^(2:ℤ) := by rw [he]; simp
      _ = p0^((1+3*j)*2) := (zpow_mul p0 _ _).symm
      _ = _ := by congr 1; ring
  have hh := square_one_of_im_zero (p0*rot^j) h
  rw [hs] at hh
  have hzero := p0_zpow_one _ hh
  omega

lemma semicircle_separates (p q : Circle) (hpq : p ≠ q) :
    ∃ u : Circle, 0 < ((u*p:Circle):ℂ).im ∧ ((u*q:Circle):ℂ).im < 0 := by
  let z : ℂ := ⟨(p:ℂ).im-(q:ℂ).im,(p:ℂ).re-(q:ℂ).re⟩
  have hz : z ≠ 0 := by
    intro he
    apply hpq
    apply Circle.coe_injective
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    apply Complex.ext <;> simp only [z,Complex.zero_re,Complex.zero_im] at hr hi ⊢ <;> linarith
  let L : ℝ := ‖z‖⁻¹
  have hL : 0 < L := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hnorm : ‖L • z‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hL]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
  let u : Circle := ⟨L • z,mem_sphere_zero_iff_norm.mpr hnorm⟩
  let D : ℝ := (p:ℂ).re*(q:ℂ).re+(p:ℂ).im*(q:ℂ).im
  have hp := Circle.normSq_coe p
  have hq := Circle.normSq_coe q
  have hdiff := Complex.normSq_pos.mpr (sub_ne_zero.mpr (Circle.coe_inj.not.mpr hpq))
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hp hq hdiff
  have hD : D < 1 := by dsimp only [D]; nlinarith
  have hpim : (z*(p:ℂ)).im = 1-D := by
    dsimp only [z,D]
    simp only [Complex.mul_im]
    nlinarith [hp]
  have hqim : (z*(q:ℂ)).im = D-1 := by
    dsimp only [z,D]
    simp only [Complex.mul_im]
    nlinarith [hq]
  refine ⟨u,?_,?_⟩
  · change 0 < ((L • z)*(p:ℂ)).im
    rw [smul_mul_assoc,Complex.smul_im,hpim]
    exact mul_pos hL (sub_pos.mpr hD)
  · change ((L • z)*(q:ℂ)).im < 0
    rw [smul_mul_assoc,Complex.smul_im,hqim]
    exact mul_neg_of_pos_of_neg hL (sub_neg.mpr hD)


abbrev Ambient := Circle × (ℤ → Bool)

noncomputable def label (z : Circle) : Bool := if 0 < (z:ℂ).im then true else false
noncomputable def orbit (j : ℤ) : Ambient :=
  (p0*rot^j,fun k => label (p0*rot^(j+k)))

noncomputable def spin (j : ℤ) : Ambient ≃ₜ Ambient where
  toFun x := (x.1*rot^j,fun k => x.2 (k+j))
  invFun x := (x.1*rot^(-j),fun k => x.2 (k-j))
  left_inv x := by
    apply Prod.ext
    · simp [mul_assoc,← zpow_add]
    · funext k
      change x.2 ((k-j)+j) = x.2 k
      rw [sub_add_cancel]
  right_inv x := by
    apply Prod.ext
    · simp [mul_assoc,← zpow_add]
    · funext k
      change x.2 ((k+j)-j) = x.2 k
      rw [add_sub_cancel_right]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma spin_zero (x : Ambient) : spin 0 x = x := by
  apply Prod.ext <;> simp [spin]

lemma spin_add (j k : ℤ) (x : Ambient) : spin j (spin k x) = spin (j+k) x := by
  apply Prod.ext
  · simp [spin,zpow_add,mul_assoc,mul_comm,mul_left_comm]
  · funext l
    simp [spin,add_assoc,add_comm,add_left_comm]

lemma spin_orbit (j k : ℤ) : spin j (orbit k) = orbit (j+k) := by
  apply Prod.ext
  · simp [spin,orbit,zpow_add,mul_assoc,mul_comm,mul_left_comm]
  · funext l
    simp [spin,orbit,add_assoc,add_comm,add_left_comm]

noncomputable def carrier : Set Ambient := closure (range orbit)
abbrev X := ↥carrier

lemma spin_carrier (j : ℤ) : MapsTo (spin j) carrier carrier := by
  have h : MapsTo (spin j) (range orbit) (range orbit) := by
    rintro x ⟨k,rfl⟩
    exact ⟨j+k,(spin_orbit j k).symm⟩
  exact h.closure (spin j).continuous

instance : CompactSpace X := isCompact_iff_compactSpace.mp (isClosed_closure.isCompact : IsCompact carrier)
noncomputable instance : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X

noncomputable def act (j : ℤ) (x : X) : X := ⟨spin j x.val,spin_carrier j x.property⟩
lemma continuous_act (j : ℤ) : Continuous (act j) :=
  ((spin j).continuous.comp continuous_subtype_val).subtype_mk _

lemma act_zero (x : X) : act 0 x = x := by
  apply Subtype.ext
  exact spin_zero x.val

lemma act_add (j k : ℤ) (x : X) : act j (act k x) = act (j+k) x := by
  apply Subtype.ext
  exact spin_add j k x.val

noncomputable def system : X ≃ₜ X where
  toFun := act 1
  invFun := act (-1)
  left_inv x := by rw [act_add,neg_add_cancel,act_zero]
  right_inv x := by rw [act_add,add_neg_cancel,act_zero]
  continuous_toFun := continuous_act 1
  continuous_invFun := continuous_act (-1)

noncomputable def seed : X := ⟨orbit 0,subset_closure (mem_range_self 0)⟩
noncomputable def phase (x : X) : Circle := x.val.1
noncomputable def bits (x : X) : ℤ → Bool := x.val.2
lemma continuous_phase : Continuous phase := continuous_fst.comp continuous_subtype_val
lemma continuous_bits (j : ℤ) : Continuous (fun x : X => bits x j) :=
  (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)

lemma phase_act (j : ℤ) (x : X) : phase (act j x) = phase x*rot^j := rfl
lemma bits_act (j k : ℤ) (x : X) : bits (act j x) k = bits x (k+j) := rfl

def sgnBit (b : Bool) : ℝ := if b then 1 else -1
lemma continuous_sgnBit : Continuous sgnBit := continuous_of_discreteTopology
noncomputable def constraint (j : ℤ) (x : Ambient) : ℝ :=
  sgnBit (x.2 j)*(((x.1*rot^j : Circle):ℂ).im)

lemma continuous_constraint (j : ℤ) : Continuous (constraint j) := by
  have hc : Continuous (fun x : Ambient => (((x.1*rot^j:Circle):ℂ).im)) := by fun_prop
  exact (continuous_sgnBit.comp ((continuous_apply j).comp continuous_snd)).mul hc

lemma label_nonneg (z : Circle) : 0 ≤ sgnBit (label z)*(z:ℂ).im := by
  by_cases h : 0 < (z:ℂ).im
  · simp [label,sgnBit,h,h.le]
  · simp only [label,if_neg h,sgnBit,Bool.false_eq_true,if_false,neg_one_mul]
    linarith

lemma constraint_nonneg (x : X) (j : ℤ) :
    0 ≤ sgnBit (bits x j)*(((phase x*rot^j:Circle):ℂ).im) := by
  have hc : IsClosed {x : Ambient | 0 ≤ constraint j x} :=
    isClosed_le continuous_const (continuous_constraint j)
  have hs : range orbit ⊆ {x : Ambient | 0 ≤ constraint j x} := by
    rintro x ⟨k,rfl⟩
    change 0 ≤ sgnBit (label (p0*rot^(k+j)))*(((p0*rot^k)*rot^j:Circle):ℂ).im
    simpa only [zpow_add,mul_assoc] using label_nonneg (p0*rot^(k+j))
  exact closure_minimal hs hc x.property

lemma bit_true (x : X) (j : ℤ) (hp : 0 < ((phase x*rot^j:Circle):ℂ).im) : bits x j = true := by
  have h := constraint_nonneg x j
  cases he : bits x j
  · simp only [he,sgnBit,Bool.false_eq_true,if_false,neg_one_mul] at h
    linarith
  · rfl

lemma bit_false (x : X) (j : ℤ) (hp : ((phase x*rot^j:Circle):ℂ).im < 0) : bits x j = false := by
  have h := constraint_nonneg x j
  cases he : bits x j
  · rfl
  · rw [he] at h
    change 0 ≤ (1:ℝ)*(((phase x*rot^j:Circle):ℂ).im) at h
    linarith

lemma phase_seed : phase seed = p0 := by simp [phase,seed,orbit]
lemma bits_seed (j : ℤ) : bits seed j = label (p0*rot^j) := by simp [bits,seed,orbit]

lemma eq_seed_of_phase (x : X) (h : phase x = p0) : x = seed := by
  apply Subtype.ext
  apply Prod.ext
  · change phase x = phase seed
    rw [h,phase_seed]
  · funext j
    change bits x j = bits seed j
    rw [bits_seed]
    rcases lt_or_gt_of_ne (seed_regular j) with hn | hp
    · rw [bit_false x j (by rw [h]; exact hn)]
      rw [label,if_neg (not_lt_of_ge hn.le)]
    · rw [bit_true x j (by rw [h]; exact hp)]
      rw [label,if_pos hp]

noncomputable def core (j : ℤ) : X := ⟨orbit j,subset_closure (mem_range_self j)⟩

lemma act_seed (j : ℤ) : act j seed = core j := by
  apply Subtype.ext
  change spin j (orbit 0) = orbit j
  rw [spin_orbit,add_zero]

lemma phase_core (j : ℤ) : phase (core j) = p0*rot^j := rfl

lemma eq_core_of_phase (j : ℤ) (x : X) (h : phase x = phase (core j)) : x = core j := by
  have hback : act (-j) x = seed := by
    apply eq_seed_of_phase
    rw [phase_act,h,phase_core]
    simp [mul_assoc,zpow_neg]
  have hh := congrArg (act j) hback
  simpa only [act_add,add_neg_cancel,act_zero,act_seed] using hh

lemma core_dense : DenseRange core := by
  intro x
  rw [_root_.mem_closure_iff]
  intro U hU hx
  obtain ⟨V,hV,heV⟩ := isOpen_induced_iff.mp hU
  have hxV : x.val ∈ V := by
    change x ∈ Subtype.val ⁻¹' V
    rw [heV]
    exact hx
  have hxcl : x.val ∈ closure (range orbit) := x.property
  obtain ⟨y,hyV,⟨j,rfl⟩⟩ := _root_.mem_closure_iff.mp hxcl V hV hxV
  refine ⟨core j,?_,⟨j,rfl⟩⟩
  rw [← heV]
  exact hyV

lemma iterate_system (n : ℕ) (x : X) : (system : X → X)^[n] x = act (n:ℤ) x := by
  induction n with
  | zero => simp [act_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change act 1 (act (n:ℤ) x) = act ((n+1:ℕ):ℤ) x
    rw [act_add,Nat.cast_add,Nat.cast_one,add_comm (1:ℤ)]

lemma iterate_inverse (n : ℕ) (x : X) : (system.symm : X → X)^[n] x = act (-(n:ℤ)) x := by
  induction n with
  | zero => simp [act_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change act (-1) (act (-(n:ℤ)) x) = act (-((n+1:ℕ):ℤ)) x
    rw [act_add]
    congr 1
    norm_num <;> ring

lemma phase_iterate (n : ℕ) (x : X) : phase ((system : X → X)^[n] x) = phase x*rot^n := by
  rw [iterate_system,phase_act]
  simp

lemma aperiodic (x : X) (n : ℕ) (hn : 0 < n) : (system : X → X)^[n] x ≠ x := by
  intro he
  have hh := congrArg phase he
  rw [phase_iterate] at hh
  have hr : rot^n = 1 := mul_left_cancel (by simpa only [mul_one] using hh : phase x*rot^n = phase x*1)
  have hp : p0^((3*n:ℕ):ℤ) = 1 := by simpa only [rot,pow_mul,zpow_natCast] using hr
  have hz := p0_zpow_one _ hp
  have hzero : 3*n = 0 := by exact_mod_cast hz
  omega

lemma orbit_dense (x : X) : DenseRange (fun n : ℕ => (system : X → X)^[n] x) := by
  apply dense_iff_inter_open.mpr
  intro U hU hUn
  obtain ⟨j,hj⟩ := core_dense.exists_mem_open hU hUn
  let F : Set Circle := phase '' Uᶜ
  have hF : IsClosed F := (hU.isClosed_compl.isCompact.image continuous_phase).isClosed
  have hnot : phase (core j) ∉ F := by
    rintro ⟨y,hy,hphase⟩
    have he := eq_core_of_phase j y hphase
    subst y
    exact hy hj
  have hsurj : Function.Surjective (fun z : Circle => phase x*z) := by
    intro z
    exact ⟨(phase x)⁻¹*z,by simp [mul_assoc]⟩
  have hd := hsurj.denseRange.comp rot_dense (continuous_const.mul continuous_id)
  change DenseRange (fun n : ℕ => phase x*rot^n) at hd
  obtain ⟨n,hn⟩ := hd.exists_mem_open hF.isOpen_compl ⟨phase (core j),hnot⟩
  have hnU : (system : X → X)^[n] x ∈ U := by
    by_contra hno
    apply hn
    exact ⟨(system : X → X)^[n] x,hno,phase_iterate n x⟩
  exact ⟨(system : X → X)^[n] x,hnU,⟨n,rfl⟩⟩

lemma bits_injective : Function.Injective bits := by
  intro x y heq
  have hphase : phase x = phase y := by
    by_contra hne
    obtain ⟨u,hup,huq⟩ := semicircle_separates (phase x) (phase y) hne
    let U : Set Circle := {a | 0 < ((a*phase x:Circle):ℂ).im ∧ ((a*phase y:Circle):ℂ).im < 0}
    have hU : IsOpen U := by
      have hx : Continuous (fun a : Circle => ((a*phase x:Circle):ℂ).im) := by fun_prop
      have hy : Continuous (fun a : Circle => ((a*phase y:Circle):ℂ).im) := by fun_prop
      exact (isOpen_lt continuous_const hx).inter (isOpen_lt hy continuous_const)
    obtain ⟨n,hn⟩ := rot_dense.exists_mem_open hU ⟨u,hup,huq⟩
    have hx : bits x (n:ℤ) = true := bit_true x (n:ℤ) (by
      simpa only [zpow_natCast,mul_comm] using hn.1)
    have hy : bits y (n:ℤ) = false := bit_false y (n:ℤ) (by
      simpa only [zpow_natCast,mul_comm] using hn.2)
    have hb := congrFun heq (n:ℤ)
    rw [hx,hy] at hb
    contradiction
  apply Subtype.ext
  exact Prod.ext hphase heq

lemma exists_bit_ne (x y : X) (hne : x ≠ y) : ∃ j : ℤ, bits x j ≠ bits y j := by
  by_contra! h
  exact hne (bits_injective (funext h))

def bitVal (b : Bool) : ℝ := if b then 1 else 0
lemma continuous_bitVal : Continuous bitVal := continuous_of_discreteTopology

lemma expansive_system : ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → ∃ n : ℕ,
    δ < dist ((system : X → X)^[n] x) ((system : X → X)^[n] y) ∨
    δ < dist ((system.symm : X → X)^[n] x) ((system.symm : X → X)^[n] y) := by
  letI : UniformSpace X := (inferInstance : MetricSpace X).toUniformSpace
  have hc : Continuous (fun x : X => bitVal (bits x 0)) := continuous_bitVal.comp (continuous_bits 0)
  obtain ⟨δ,hδ,hbound⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc) (1:ℝ) (by norm_num)
  have hsep (x y : X) (hne : bits x 0 ≠ bits y 0) : δ ≤ dist x y := by
    by_contra hd
    have hb := hbound (by linarith : dist x y < δ)
    have hdist : dist (bitVal (bits x 0)) (bitVal (bits y 0)) = 1 := by
      cases hx : bits x 0 <;> cases hy : bits y 0 <;> simp_all [bitVal,Real.dist_eq]
    rw [hdist] at hb
    linarith
  refine ⟨δ/2,by linarith,?_⟩
  intro x y hne
  obtain ⟨j,hj⟩ := exists_bit_ne x y hne
  have hne0 : bits (act j x) 0 ≠ bits (act j y) 0 := by simpa only [bits_act,zero_add] using hj
  have hd := hsep (act j x) (act j y) hne0
  by_cases hj0 : 0 ≤ j
  · have hcast : (j.toNat:ℤ) = j := Int.toNat_of_nonneg hj0
    refine ⟨j.toNat,Or.inl ?_⟩
    rw [iterate_system,iterate_system,hcast]
    linarith
  · have hcast : ((-j).toNat:ℤ) = -j := Int.toNat_of_nonneg (by omega)
    refine ⟨(-j).toNat,Or.inr ?_⟩
    rw [iterate_inverse,iterate_inverse,hcast,neg_neg]
    linarith

lemma doubling_identity (n : ℕ) :
    phase ((system : X → X)^[2*n] seed) = (phase ((system : X → X)^[n] seed))^2/p0 := by
  rw [phase_iterate,phase_iterate,phase_seed]
  rw [show rot^(2*n) = (rot^n)^2 by rw [Nat.mul_comm 2 n,pow_mul]]
  rw [mul_pow,mul_div_right_comm]
  simp only [pow_two,mul_div_cancel_right]

lemma return_unique (n : ℕ → ℕ) (y : X)
    (h1 : Tendsto (fun k => (system : X → X)^[n k] seed) atTop (𝓝 seed))
    (h2 : Tendsto (fun k => (system : X → X)^[2*n k] seed) atTop (𝓝 y)) : y = seed := by
  have hr : Tendsto (fun k => phase ((system : X → X)^[n k] seed)) atTop (𝓝 p0) := by
    simpa only [Function.comp_def,phase_seed] using continuous_phase.continuousAt.tendsto.comp h1
  have hd : Tendsto (fun k => phase ((system : X → X)^[2*n k] seed)) atTop (𝓝 p0) := by
    have hh := (hr.pow 2).div_const p0
    convert! hh using 1
    · funext k
      exact doubling_identity (n k)
    · simp only [pow_two,mul_div_cancel_right]
  have hyT : Tendsto (fun k => phase ((system : X → X)^[2*n k] seed)) atTop (𝓝 (phase y)) := by
    simpa only [Function.comp_def] using continuous_phase.continuousAt.tendsto.comp h2
  have hy : phase y = p0 := tendsto_nhds_unique hyT hd
  exact eq_seed_of_phase y hy

lemma whole : ¬ (type_of% @OMA.S_mo_496436.main) := by
  intro hmain
  have hex : OMA.S_mo_496436.expansive (system : X → X) := by
    obtain ⟨δ,hδ,hs⟩ := expansive_system
    exact Or.inr ⟨system,rfl,δ,hδ,hs⟩
  obtain ⟨y,hy,n,hn,h1,h2⟩ := hmain X (system : X → X) system.continuous orbit_dense aperiodic hex seed
  exact hy (return_unique n y h1 h2)

end D7Recurrence


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496436.main) := D7Recurrence.whole
