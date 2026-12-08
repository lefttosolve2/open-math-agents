import OMAStatements.S_mo_397410

namespace Alt
open Set Metric Topology Complex
abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev S := {q : ℂ × ℝ // Complex.normSq q.1 + q.2 ^ 2 = 1}
abbrev X := S × ℂ
abbrev P := ℝ × ℝ
abbrev D := {x : P × ℂ // x.1.2 ≠ 0 ∨ x.2 ≠ 0}
def pole : S := ⟨(1,0),by simp⟩
abbrev Good := {x : X | x.1.val.2 ≠ 0 ∨ x.2 ≠ 0}
abbrev Trim := {x : Good // x.val.1 ≠ pole}
instance : Nontrivial S := ⟨⟨pole,⟨(0,1),by simp⟩, fun he => by have h := congrArg (fun q : S => q.val.2) he; norm_num [pole] at h⟩⟩

lemma plane_obstruction {g : ℂ → ℂ} (hg : Continuous g) (h0 : ∀ z, g z ≠ 0)
    {R : ℝ} (hR : 0 < R) (hid : ∀ z, ‖z‖ = R → g z = z) : False := by
  obtain ⟨l, hl, hE⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := (univ : Set ℂ))
    (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace isOpen_univ hg.continuousOn (by simpa using h0)
  replace hl := continuousOn_univ.mp hl
  let c (t : ℝ) : ℂ := R * exp (t * I)
  have hn (t : ℝ) : ‖c t‖ = R := by simp [c, abs_of_pos hR]
  let d (t : ℝ) : ℂ := l (c t) - t * I
  have he (t : ℝ) : exp (d t) = (R : ℂ) := by
    change exp (l (c t) - t * I) = _
    rw [exp_sub, show exp (l (c t)) = g (c t) from hE trivial, hid _ (hn _)]
    simp [c]
  have hd : Continuous d := by dsimp [d,c]; fun_prop
  have heq := Complex.isCoveringMap_exp.const_of_comp hd (fun a b => Subtype.ext ((he a).trans (he b).symm)) (2 * Real.pi) 0
  simp [d,c] at heq

lemma push_chart {S : Type*} [TopologicalSpace S] [T2Space S] [Nontrivial S] [CompactSpace S]
    (U : Set (S × ℂ)) (ho : IsOpen U) (e : U ≃ₜ V) (z : ℂ) (h : ∀ s : S, (s,z) ∈ U) : False := by
  classical
  let c (s : S) : U := ⟨(s,z),h s⟩
  have hbc : Bornology.IsBounded (Set.range (fun s => e (c s))) := (isCompact_range (e.continuous.comp (Continuous.subtype_mk (by fun_prop) _))).isBounded
  obtain ⟨R,hR⟩ := hbc.subset_closedBall 0
  have hsmall (s : S) : ‖e (c s)‖ < max 0 R + 1 := by
    have hh := hR (Set.mem_range_self (f := fun s => e (c s)) s); rw [mem_closedBall, dist_zero_right] at hh; linarith [le_max_right 0 R]
  let r := max 0 R + 1
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨s, hs⟩ := exists_ne ((e.symm 0 : U) : S × ℂ).1
  let a (w : ℂ) : S × ℂ := (s,w+z)
  let W := a ⁻¹' U
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hW : IsOpen W := ho.preimage ha
  let m (w : W) : V := e ⟨a w, w.property⟩
  have cm : Continuous m := e.continuous.comp (Continuous.subtype_mk (ha.comp continuous_subtype_val) _)
  have hm (w : W) : m w ≠ 0 := by
    intro he; apply hs; exact congrArg (fun v : U => v.val.1) (e.injective (he.trans (e.apply_symm_apply 0).symm))
  let up (x : V) : V := (max 1 (r / ‖x‖)) • x
  have hup (x : V) (hx : x ≠ 0) : r ≤ ‖up x‖ := by
    rw [show up x = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp (le_max_right _ _)
  let b (w : W) := ((e.symm (up (m w))).val).2 - z
  have cb : Continuous b := by
    have cup : Continuous (fun w => up (m w)) := ((continuous_const.max (continuous_const.div cm.norm (fun w => norm_ne_zero_iff.mpr (hm w)))).smul cm)
    exact (((continuous_snd.comp continuous_subtype_val).comp (e.symm.continuous.comp cup)).sub continuous_const)
  have bn (w : W) : b w ≠ 0 := by
    intro hh; have hy := sub_eq_zero.mp hh; let y := e.symm (up (m w))
    have he : y = c y.val.1 := Subtype.ext (Prod.ext rfl hy)
    have hh' := hsmall y.val.1; rw [← he, e.apply_symm_apply] at hh'; exact (not_lt_of_ge (hup _ (hm w))) hh'
  let T : Set (S × ℂ) := (Subtype.val ∘ e.symm) '' closedBall 0 r
  have hT : IsCompact T := (isCompact_closedBall _ _).image (continuous_subtype_val.comp e.symm.continuous)
  have spec (w : W) (hw : a w ∉ T) : b w = (w : ℂ) := by
    have ht : m w ∉ closedBall 0 r := fun hin => hw ⟨m w,hin, by simp [m]⟩
    simp only [mem_closedBall, dist_zero_right, not_le] at ht
    have eq : up (m w) = m w := by simp [up, max_eq_left ((div_le_one (norm_pos_iff.mpr (hm w))).mpr ht.le)]
    simp [b,eq,m,a]
  let g (w : ℂ) := if hw : w ∈ W then b ⟨w,hw⟩ else w
  have gid {w : ℂ} (hw : a w ∉ T) : g w = w := by by_cases H : w ∈ W <;> simp [g,H,spec,hw]
  have cg : Continuous g := by
    rw [continuous_iff_continuousAt]; intro w
    by_cases hw : w ∈ W
    · have cw : ContinuousOn g W := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        convert cb using 1; ext t; simp [g,t.property]
      exact cw.continuousAt (hW.mem_nhds hw)
    · have hout : a w ∉ T := by rintro ⟨x,_,hx⟩; apply hw; change a w ∈ U; rw [← hx]; exact (e.symm x).property
      apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [(hT.isClosed.isOpen_compl.preimage ha).mem_nhds hout] with v hv using gid hv
  have gn (w : ℂ) : g w ≠ 0 := by
    by_cases hw : w ∈ W
    · simpa [g,hw] using bn ⟨w,hw⟩
    · simp only [g,hw,↓reduceDIte]; rintro rfl; apply hw; simpa [W,a] using h s
  obtain ⟨B,hB⟩ := (hT.image (f := fun y => y.2-z) (continuous_snd.sub continuous_const)).isBounded.subset_closedBall 0
  apply plane_obstruction cg gn (R := max 0 B + 1) (by positivity)
  intro w hw; apply gid; intro hin; have hh := hB ⟨a w,hin,rfl⟩; simp [a,mem_closedBall] at hh; linarith [le_max_right 0 B]

lemma ambient_model : CompactSpace S ∧ Nonempty (OMA.S_mo_397410.Ambient ≃ₜ X) := by
  let pack (v : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ := (⟨v 0,v 1⟩,v 2)
  let unpack (v : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![v.1.re,v.1.im,v.2]
  have nrm (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖^2 = (pack v).1.normSq + (pack v).2^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [pack,Fin.sum_univ_succ,Complex.normSq_apply, sq, add_assoc]
  let s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S := {
    toFun := fun v => ⟨pack v.val,by rw [← nrm]; simp⟩
    invFun := fun q => ⟨unpack q.val,by
      have := nrm (unpack q.val); change ‖unpack q.val‖^2 = q.val.1.normSq + q.val.2^2 at this; rw [mem_sphere_zero_iff_norm]; nlinarith [q.property,norm_nonneg (unpack q.val)]⟩
    left_inv := by intro v; apply Subtype.ext; ext i; fin_cases i <;> rfl
    right_inv := by intro v; rfl
    continuous_toFun := by apply Continuous.subtype_mk; dsimp [pack]; simp_rw [Complex.mk_eq_add_mul_I]; fun_prop
    continuous_invFun := by apply Continuous.subtype_mk; apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi; intro i; fin_cases i <;> dsimp [unpack] <;> fun_prop }
  let c : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := {
    toFun := fun v => ⟨v 0,v 1⟩
    invFun := fun z => WithLp.toLp 2 ![z.re,z.im]
    left_inv := by intro v; ext i; fin_cases i <;> rfl
    right_inv := by intro z; rfl
    continuous_toFun := by simp_rw [Complex.mk_eq_add_mul_I]; fun_prop
    continuous_invFun := by apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi; intro i; fin_cases i <;> dsimp <;> fun_prop }
  exact ⟨s.compactSpace,⟨s.prodCongr c⟩⟩

noncomputable def rad (y : D) := Real.sqrt (y.val.2.normSq+y.val.1.2^2)
lemma rpos (y : D) : 0 < rad y := by
  apply Real.sqrt_pos.mpr
  rcases y.property with h|h
  · nlinarith [sq_pos_of_ne_zero h,Complex.normSq_nonneg y.val.2]
  · nlinarith [Complex.normSq_pos.mpr h,sq_nonneg y.val.1.2]
lemma domain_model : Nonempty (X ≃ₜ D) := by
  let F (x : X) : D := ⟨((x.2.re,Real.exp x.2.im * x.1.val.2), (Real.exp x.2.im : ℂ) * x.1.val.1), by
    simp only [ne_eq, mul_eq_zero, Real.exp_ne_zero, Complex.ofReal_eq_zero, false_or]; by_contra! h; have := x.1.property; simp [h.1,h.2] at this⟩
  let G (y : D) : X := (⟨(y.val.2 / rad y, y.val.1.2 / rad y), by
    have h := rpos y
    have he : rad y ^ 2 = y.val.2.normSq + y.val.1.2^2 := Real.sq_sqrt (add_nonneg (normSq_nonneg _) (sq_nonneg _))
    rw [Complex.normSq_div, Complex.normSq_ofReal]; field_simp; nlinarith⟩, ⟨y.val.1.1,Real.log (rad y)⟩)
  have hrad (x : X) : rad (F x) = Real.exp x.2.im := by
    apply (Real.sqrt_eq_iff_eq_sq (add_nonneg (normSq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le).mpr
    dsimp [F]; rw [Complex.normSq_mul,Complex.normSq_ofReal]; linear_combination Real.exp x.2.im ^2 * x.1.property
  refine ⟨{toFun := F,invFun := G,left_inv := ?_,right_inv := ?_,continuous_toFun := ?_,continuous_invFun := ?_}⟩
  · intro x; apply Prod.ext; apply Subtype.ext; apply Prod.ext
    all_goals dsimp only [G]; rw [hrad]; dsimp [F]; simp
  · intro y; apply Subtype.ext; dsimp only [F,G]; rw [Real.exp_log (rpos y)]; have h := (rpos y).ne'; have h' : (rad y : ℂ) ≠ 0 := by exact_mod_cast h
    simp [mul_div_cancel₀,h,h']
  · dsimp [F]; fun_prop
  · have cr : Continuous rad := by unfold rad; fun_prop
    dsimp [G]; simp_rw [Complex.mk_eq_add_mul_I]; fun_prop (disch := intro x; first | exact (rpos _).ne' | exact_mod_cast (rpos _).ne')

noncomputable def chart (v : P) : S := by
  let n := v.1^2 + v.2^2
  have hn : 0 < n+1 := by dsimp [n]; positivity
  refine ⟨(⟨(n-1)/(n+1),2*v.1/(n+1)⟩,2*v.2/(n+1)),?_⟩
  simp only [Complex.normSq_apply]; field_simp; dsimp [n]; ring
noncomputable def unchart (q : S) : P := (q.val.1.im/(1-q.val.1.re),q.val.2/(1-q.val.1.re))
lemma pole_test (q : S) : 1 - q.val.1.re = 0 → q = pole := by
  intro hh; have h := q.property; rw [Complex.normSq_apply] at h
  have hi : q.val.1.im = 0 := by nlinarith [sq_nonneg q.val.2, sq_nonneg q.val.1.im]
  have ht : q.val.2 = 0 := by nlinarith
  apply Subtype.ext; apply Prod.ext _ ht; apply Complex.ext <;> simp [pole] <;> linarith
lemma chart_unchart (q : S) (h : q ≠ pole) : chart (unchart q) = q := by
  have hh := mt (pole_test q) h; have hm := q.property; rw [Complex.normSq_apply] at hm
  have hn : 0 < (unchart q).1^2 + (unchart q).2^2 + 1 := by positivity
  apply Subtype.ext; apply Prod.ext; apply Complex.ext
  all_goals dsimp [chart] at *; field_simp; dsimp [unchart] at *; field_simp
  · linear_combination (1-q.val.1.re) * hm
  · linear_combination -q.val.1.im * hm
  · linear_combination -q.val.2 * hm
lemma unchart_chart (v : P) : unchart (chart v) = v := by
  have hn : 0 < v.1^2+v.2^2+1 := by positivity
  apply Prod.ext <;> dsimp [unchart,chart] <;> field_simp <;> ring
lemma chart_ne (v : P) : chart v ≠ pole := by
  have hn : 0 < v.1^2+v.2^2+1 := by positivity
  intro h; have := congrArg (fun q : S => q.val.1.re) h
  dsimp [chart,pole] at this; field_simp at this; linarith
lemma ch_height (v : P) : (chart v).val.2 ≠ 0 ↔ v.2 ≠ 0 := by
  have hn : 0 < v.1^2+v.2^2+1 := by positivity
  simp [chart, hn.ne']
lemma chart_cts : Continuous chart := by
  unfold chart; simp_rw [Complex.mk_eq_add_mul_I]; fun_prop (disch := intro x; positivity)
lemma unchart_cts : ContinuousOn unchart {pole}ᶜ := by
  intro q h; apply ContinuousAt.continuousWithinAt
  have hn := mt (pole_test q) h
  unfold unchart; fun_prop (disch := assumption)
noncomputable def base : D ≃ₜ Trim where
  toFun y := ⟨⟨(chart y.val.1,y.val.2),y.property.imp (ch_height _).mpr id⟩,chart_ne _⟩
  invFun x := ⟨(unchart x.val.val.1,x.val.val.2),x.val.property.imp (fun h => by dsimp [unchart]; exact div_ne_zero h (mt (pole_test _) x.property)) id⟩
  left_inv y := Subtype.ext (Prod.ext (unchart_chart _) rfl)
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext (chart_unchart _ x.property) rfl))
  continuous_toFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact (chart_cts.comp (by fun_prop)).prodMk (by fun_prop)
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.prodMk _ (by fun_prop); apply ContinuousOn.comp_continuous unchart_cts (by fun_prop); exact fun x => x.property

lemma openGood : IsOpen Good := (isOpen_ne_fun (by fun_prop) continuous_const).union (isOpen_ne_fun continuous_snd continuous_const)
noncomputable def angle (h : ℝ) (z : ℂ) : ℝ := Real.pi * z.re / (|h| + ‖z‖)
noncomputable def rot (t : ℝ) (q : S) : S := ⟨(cexp (t*I)*q.val.1, q.val.2),by rw [normSq_mul, ← Complex.sq_norm]; simpa using q.property⟩
lemma rot_cts : Continuous (fun x : ℝ × S => rot x.1 x.2) := by unfold rot; fun_prop
lemma rot_inv (t : ℝ) (q : S) : rot (-t) (rot t q) = q := by
  apply Subtype.ext; apply Prod.ext
  · dsimp [rot]; rw [← mul_assoc,← Complex.exp_add]; simp
  · rfl
lemma rot_zero (q : S) : rot 0 q = q := by apply Subtype.ext; simp [rot]
lemma angle_cts : Continuous (fun x : Good => angle x.val.1.val.2 x.val.2) := by
  unfold angle; apply Continuous.div (by fun_prop) (by fun_prop); intro x
  rcases x.property with h|h
  · linarith [abs_pos.mpr h, norm_nonneg x.val.2]
  · linarith [norm_pos_iff.mpr h, abs_nonneg x.val.1.val.2]
noncomputable def twist : Good ≃ₜ Good where
  toFun x := ⟨(rot (angle x.val.1.val.2 x.val.2) x.val.1,x.val.2),x.property⟩
  invFun x := ⟨(rot (-angle x.val.1.val.2 x.val.2) x.val.1,x.val.2),x.property⟩
  left_inv x := by apply Subtype.ext; exact Prod.ext (rot_inv _ _) rfl
  right_inv x := by
    apply Subtype.ext; apply Prod.ext
    · exact (by simpa only [neg_neg] using rot_inv (-angle x.val.1.val.2 x.val.2) x.val.1 : rot (angle x.val.1.val.2 x.val.2) (rot (-angle x.val.1.val.2 x.val.2) x.val.1) = x.val.1)
    · rfl
  continuous_toFun := by apply Continuous.subtype_mk; apply Continuous.prodMk _ (by fun_prop); exact rot_cts.comp (angle_cts.prodMk (by fun_prop))
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.prodMk _ (by fun_prop); exact rot_cts.comp (angle_cts.neg.prodMk (by fun_prop))
lemma direction (q : S) (h : q.val.2 = 0) : ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ t : ℝ, 0 < t → rot (angle 0 (t*w)) pole = q := by
  have hq : ‖q.val.1‖ = 1 := by have ht := q.property; rw [← Complex.sq_norm,h] at ht; nlinarith [norm_nonneg q.val.1]
  let a := q.val.1.arg / Real.pi
  have ha1 : -1 ≤ a := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Complex.neg_pi_lt_arg q.val.1])
  have ha2 : a ≤ 1 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Complex.arg_le_pi q.val.1])
  let w := cexp (Real.arccos a * I)
  have hw : ‖w‖ = 1 := by simp [w]
  have hre : w.re = a := by simp [w,Complex.exp_re,Real.cos_arccos ha1 ha2]
  refine ⟨w,hw, fun t ht => ?_⟩
  have he : angle 0 (t*w) = q.val.1.arg := by simp [angle, abs_of_pos ht, hw,hre,a]; field_simp
  apply Subtype.ext; apply Prod.ext _ h.symm
  simpa [rot,pole,he,hq] using Complex.norm_mul_exp_arg_mul_I q.val.1
lemma trim_open : IsOpen {x : Good | x.val.1 ≠ pole} := isOpen_ne_fun (by fun_prop) continuous_const
noncomputable def incl (x : Trim) : X := (twist x.val).val
lemma incl_open : IsOpenEmbedding incl := openGood.isOpenEmbedding_subtypeVal.comp (twist.isOpenEmbedding.comp trim_open.isOpenEmbedding_subtypeVal)
lemma maximal {U : Set X} (hu : IsOpen U) (hr : range incl ⊆ U) (hn : ∀ z, ∃ q : S, (q,z) ∉ U) : U = range incl := by
  have iffmem (x : Good) : x.val ∈ range incl ↔ (twist.symm x).val.1 ≠ pole := by
    constructor
    · rintro ⟨y,hy⟩; have eq : twist y.val = x := Subtype.ext hy
      rw [← eq, twist.symm_apply_apply]; exact y.property
    · intro h; exact ⟨⟨twist.symm x,h⟩, congrArg Subtype.val (twist.apply_symm_apply x)⟩
  have full (q : S) (z : ℂ) (hg : (q,z) ∈ Good) (hm : (q,z) ∉ range incl) : q = rot (angle 0 z) pole := by
    let x : Good := ⟨(q,z),hg⟩
    have h : (twist.symm x).val.1 = pole := not_not.mp (mt (iffmem x).mpr hm)
    have hv : twist.symm x = ⟨(pole,z),by have := congrArg (fun p : S => p.val.2) h; change q.val.2 = 0 at this; simpa [Good,pole,← this] using hg⟩ := Subtype.ext (Prod.ext h rfl)
    calc q = (twist (twist.symm x)).val.1 := by rw [twist.apply_symm_apply]
         _ = rot (angle 0 z) pole := congrArg (fun y : Good => (twist y).val.1) hv
  have hole (z : ℂ) (hz : z ≠ 0) : (rot (angle 0 z) pole,z) ∉ U := by
    obtain ⟨q,hq⟩ := hn z
    simpa only [← full q z (Or.inr hz) (mt (@hr _) hq)] using hq
  apply le_antisymm _ hr
  rintro ⟨q,z⟩ hU
  by_contra hm
  by_cases hz : z = 0
  · subst z
    by_cases hh : q.val.2 = 0
    · obtain ⟨w,hw,hray⟩ := direction q hh
      have hw0 : w ≠ 0 := fun h => by simp [h] at hw
      let l (t : ℝ) : X := (q,t*w)
      have hl : Continuous l := by dsimp [l]; fun_prop
      have hn0 : l ⁻¹' U ∈ 𝓝 (0 : ℝ) := (hu.preimage hl).mem_nhds (by simpa [l] using hU)
      obtain ⟨r,hR,hsub⟩ := Metric.mem_nhds_iff.mp hn0
      have hr2 : 0 < r/2 := by positivity
      have ht := hsub (show r/2 ∈ Metric.ball (0:ℝ) r by simp [abs_of_pos hR]; linarith)
      exact hole _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr2.ne') hw0) (by rw [hray _ hr2]; exact ht)
    · have eq := congrArg (fun p : S => p.val.2) (full q 0 (Or.inl hh) hm); exact hh eq
  · exact hole _ hz (by rw [← full q z (Or.inr hz) hm]; exact hU)

lemma based : ∃ (f : C(D,X)) (d : D), (∀ y, f y = incl (base y)) ∧
    f.HomotopicRel (ContinuousMap.const D (f d)) {d} := by
  let q (y : D) := chart y.val.1
  let z (y : D) := y.val.2
  let p (y : D) : Good := ⟨(q y,z y), y.property.imp (ch_height _).mpr id⟩
  let a (y : D) := angle (q y).val.2 (z y)
  have cq : Continuous q := chart_cts.comp (by fun_prop)
  have cz : Continuous z := by unfold z; fun_prop
  have ca : Continuous a := angle_cts.comp (show Continuous p from (cq.prodMk cz).subtype_mk _)
  let f : C(D,X) := ⟨fun y => (rot (a y) (q y), z y),(rot_cts.comp (ca.prodMk cq)).prodMk cz⟩
  let g : C(D,X) := ⟨fun y => (q y,z y),cq.prodMk cz⟩
  let d : D := ⟨((0,1),0),Or.inl one_ne_zero⟩
  have ad : a d = 0 := by simp [a,z,d,angle]
  have fd : f d = g d := by change (rot (a d) (q d),z d) = _; rw [ad,rot_zero]; rfl
  refine ⟨f,d,fun _ => rfl,?_⟩
  have H : f.HomotopicRel g {d} := by
    refine ⟨{ toFun := fun p => (rot ((1-(p.1:ℝ))*a p.2) (q p.2),z p.2),continuous_toFun := ?_,map_zero_left := ?_,map_one_left := ?_,prop' := ?_ }⟩
    · have cc : Continuous (fun x : unitInterval × D => (1-(x.1:ℝ))*a x.2) := by fun_prop
      exact (rot_cts.comp (cc.prodMk (cq.comp continuous_snd))).prodMk (cz.comp continuous_snd)
    · intro y; simp [f]
    · intro y; simp [rot_zero,g]
    · rintro t y ⟨rfl⟩; simp [ad,rot_zero,f]
  apply H.trans
  refine ⟨{ toFun := fun p => (chart ((1-(p.1:ℝ)) • p.2.val.1 + (p.1:ℝ) • d.val.1),(1-(p.1:ℝ)) • z p.2),continuous_toFun := ?_,map_zero_left := ?_,map_one_left := ?_,prop' := ?_ }⟩
  · apply Continuous.prodMk (chart_cts.comp _) _ <;> fun_prop
  · intro y; simp [g,q]
  · intro y; rw [fd]; simp [g,q,z,d]
  · rintro t y ⟨rfl⟩; simp [g,q,z,d]

end Alt
open Alt Set Topology OMA.S_mo_397410

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397410.main) := by
  intro hmain
  obtain ⟨hs,⟨e⟩⟩ := ambient_model
  letI : CompactSpace S := hs
  obtain ⟨b⟩ := domain_model
  obtain ⟨f0,x0,he,⟨H⟩⟩ := based
  let m := e.trans b
  let f : C(Ambient,Ambient) := ⟨fun a => e.symm (f0 (m a)),e.symm.continuous.comp (f0.continuous.comp m.continuous)⟩
  let x := m.symm x0
  have hf : IsOpenEmbedding f := by
    have eq : (f : Ambient → Ambient) = e.symm ∘ incl ∘ base ∘ m := by funext t; exact congrArg e.symm (he _)
    rw [eq]; exact e.symm.isOpenEmbedding.comp (incl_open.comp (base.isOpenEmbedding.comp m.isOpenEmbedding))
  have hmx : m x = x0 := m.apply_symm_apply _
  have hnull (k : ℕ) (a : HomotopyGroup (Fin k) Ambient x) : inducedHomotopyMap f k x a = Quotient.mk'' (GenLoop.const : GenLoop (Fin k) Ambient (f x)) := by
    induction a using Quotient.inductionOn with
    | h g =>
      apply Quotient.sound; change GenLoop.Homotopic (mapCubeLoop f k x g) GenLoop.const
      refine ⟨{ toFun := fun p => e.symm (H (p.1, m (g p.2))), continuous_toFun := ?_,map_zero_left := ?_,map_one_left := ?_,prop' := ?_ }⟩
      · apply e.symm.continuous.comp; exact H.continuous.comp (continuous_fst.prodMk (m.continuous.comp (g.val.continuous.comp continuous_snd)))
      · intro y; exact congrArg e.symm (H.map_zero_left (m (g y)))
      · intro y; change e.symm (H (1,m (g y))) = e.symm (f0 (m x)); rw [hmx]; exact congrArg e.symm (H.map_one_left (m (g y)))
      · intro t y hy; change e.symm (H (t,m (g y))) = e.symm (f0 (m (g y))); rw [GenLoop.boundary g y hy,hmx]; exact congrArg e.symm (H.prop t x0 rfl)
  obtain ⟨U,ho,_,hU,⟨j⟩⟩ := hmain f x hf (fun k _ => hnull k)
  let W := e '' U
  have hW : IsOpen W := e.isOpenMap U ho
  let j' : W ≃ₜ V := (e.image U).symm.trans j
  have hr : range incl ⊆ W := by
    rintro _ ⟨t,rfl⟩; let a := m.symm (base.symm t)
    exact ⟨f a,hU (mem_range_self a),by simp [a,f,he]⟩
  have hnsl (z : ℂ) : ∃ s : S, (s,z) ∉ W := by by_contra! hh; exact push_chart W hW j' z hh
  have eq := maximal hW hr hnsl
  let jj := b.trans (base.trans (incl_open.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr eq.symm).trans j')))
  exact push_chart univ isOpen_univ ((Homeomorph.Set.univ X).trans jj) 0 (by simp)