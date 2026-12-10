import OMAStatements.S_mo_309309

open OMA.S_mo_309309
open Set Topology Complex
open scoped Manifold ContDiff

namespace OMA.P_mo_309309

lemma extend_cont {X Y D P : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [TopologicalSpace D] [TopologicalSpace P] [CompactSpace P]
    (F : X → OnePoint Y) (j : D → X) (hj : IsOpenEmbedding j)
    (q : D → Y) (hq : Continuous q)
    (hf : ∀ d, F (j d) = OnePoint.some (q d))
    (hi : ∀ x, x ∉ range j → F x = OnePoint.infty)
    (r : P × Y → X) (hr : Continuous r)
    (he : ∀ x y, F x = OnePoint.some y ↔ ∃ p, r (p,y) = x) : Continuous F := by
  apply continuous_def.mpr
  intro U hU
  by_cases h : OnePoint.infty ∈ U
  · have hK := (OnePoint.isOpen_iff_of_mem h).mp hU
    let K : Set Y := ((OnePoint.some : Y → OnePoint Y) ⁻¹' U)ᶜ
    have eq : (F ⁻¹' U)ᶜ = r '' (univ ×ˢ K) := by
      ext x
      constructor
      · intro hx
        have hne : F x ≠ OnePoint.infty := fun e => hx (show F x ∈ U from e.symm ▸ h)
        obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hne
        obtain ⟨p, hp⟩ := (he x y).mp hy.symm
        exact ⟨(p,y), ⟨mem_univ _, fun hk => hx (show F x ∈ U by rw [← hy]; exact hk)⟩, hp⟩
      · rintro ⟨⟨p,y⟩, ⟨_, hk⟩, rfl⟩
        have e := (he (r (p,y)) y).mpr ⟨p,rfl⟩
        exact fun hx => hk (show OnePoint.some y ∈ U by rw [← e]; exact hx)
    rw [← isClosed_compl_iff, eq]
    exact ((isCompact_univ.prod hK.2).image hr).isClosed
  · apply (hj.isOpen_iff_preimage_isOpen (fun x hx => by
      by_contra hn
      exact h (hi x hn ▸ hx))).mpr
    have eq : j ⁻¹' (F ⁻¹' U) = q ⁻¹' (OnePoint.some ⁻¹' U) := by
      ext d
      simp only [mem_preimage, hf]
    rw [eq]
    exact (hU.preimage OnePoint.continuous_coe).preimage hq

def frame (a : ℝ) (ha : a ≠ 0) : TangentFraming :=
  ⟨fun _ => a, contMDiff_const, fun _ => ha⟩

noncomputable def posFrame : TangentFraming := frame 1 one_ne_zero
noncomputable def negFrame : TangentFraming := frame (-1) (by norm_num)

lemma unit_mul_conj (p : Circle) : (p : ℂ) * (starRingEnd ℂ) (p : ℂ) = 1 := by
  rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

lemma rad_eq (z : ℂ) (hz : z ≠ 0) :
    (‖z‖ : ℂ) * (radialProjection z hz : ℂ) = z := by
  change (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]

lemma rad_exp (p : Circle) (a : ℝ) (h : (Real.exp a : ℂ) * (p : ℂ) ≠ 0) :
    (radialProjection ((Real.exp a : ℂ) * (p : ℂ)) h : ℂ) = p := by
  change ((Real.exp a : ℂ) * (p : ℂ)) / (‖(Real.exp a : ℂ) * (p : ℂ)‖ : ℂ) = p
  rw [norm_mul, Circle.norm_coe, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos a).le, mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero a)]

abbrev A := Ambient 1
abbrev N := NormalCoordinates 1
abbrev D := {x : A // x.1 ≠ 0}

noncomputable def quotient (x : D) : N :=
  let p := (x.1.1 / (‖x.1.1‖ : ℂ))
  (((Real.log ‖x.1.1‖ : ℝ) : ℂ) * p + (x.1.2.1 : ℂ) * (I * p), x.1.2.2)

noncomputable def reconstruct (u : Circle × N) : A :=
  let w := u.2.1 * (starRingEnd ℂ) (u.1 : ℂ)
  ((Real.exp w.re : ℂ) * (u.1 : ℂ), w.im, u.2.2)

lemma continuous_quotient : Continuous quotient := by
  have hz : Continuous (fun x : D => x.1.1) := continuous_fst.comp continuous_subtype_val
  have hn : Continuous (fun x : D => ‖x.1.1‖) := hz.norm
  have hp : Continuous (fun x : D => x.1.1 / (‖x.1.1‖ : ℂ)) :=
    hz.div (Complex.continuous_ofReal.comp hn) (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.2))
  have hl : Continuous (fun x : D => Real.log ‖x.1.1‖) :=
    hn.log (fun x => norm_ne_zero_iff.mpr x.2)
  unfold quotient
  exact (((Complex.continuous_ofReal.comp hl).mul hp).add
    ((Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).mul
      (continuous_const.mul hp))).prodMk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

lemma reconstruct_nonzero (u : Circle × N) : (reconstruct u).1 ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    (norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero))

lemma reconstruct_quotient (x : D) :
    reconstruct (radialProjection x.1.1 x.2, quotient x) = x.1 := by
  let p := radialProjection x.1.1 x.2
  have h : (p : ℂ) * (starRingEnd ℂ) (p : ℂ) = 1 := unit_mul_conj p
  have hw : (quotient x).1 * (starRingEnd ℂ) (p : ℂ) = (Real.log ‖x.1.1‖ : ℂ) + (x.1.2.1 : ℂ) * I := by
    change ((Real.log ‖x.1.1‖ : ℂ) * (p : ℂ) + (x.1.2.1 : ℂ) * (I * (p : ℂ))) * (starRingEnd ℂ) (p : ℂ) = _
    rw [add_mul, mul_assoc, h, mul_one, mul_assoc, mul_assoc, h, mul_one]
  change ((Real.exp ((quotient x).1 * (starRingEnd ℂ) (p : ℂ)).re : ℂ) * (p : ℂ),
    ((quotient x).1 * (starRingEnd ℂ) (p : ℂ)).im, x.1.2.2) = x.1
  rw [hw]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Real.exp_log (norm_pos_iff.mpr x.2), rad_eq x.1.1 x.2]
  exact Prod.ext (rad_eq x.1.1 x.2) rfl

lemma quotient_reconstruct (u : Circle × N) :
    quotient ⟨reconstruct u, reconstruct_nonzero u⟩ = u.2 := by
  let w := u.2.1 * (starRingEnd ℂ) (u.1 : ℂ)
  have hn : ‖(Real.exp w.re : ℂ) * (u.1 : ℂ)‖ = Real.exp w.re := by
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_one]
  have hp := rad_exp u.1 w.re (reconstruct_nonzero u)
  change (((Real.log ‖(Real.exp w.re : ℂ) * (u.1 : ℂ)‖ : ℝ) : ℂ) *
      ((Real.exp w.re : ℂ) * (u.1 : ℂ) / (‖(Real.exp w.re : ℂ) * (u.1 : ℂ)‖ : ℂ)) +
      (w.im : ℂ) * (I * ((Real.exp w.re : ℂ) * (u.1 : ℂ) / (‖(Real.exp w.re : ℂ) * (u.1 : ℂ)‖ : ℂ))), u.2.2) = u.2
  change ((Real.exp w.re : ℂ) * (u.1 : ℂ)) / (‖(Real.exp w.re : ℂ) * (u.1 : ℂ)‖ : ℂ) = u.1 at hp
  rw [hp, hn, Real.log_exp]
  have h : w * (u.1 : ℂ) = u.2.1 := by
    dsimp [w]
    rw [mul_assoc, mul_comm ((starRingEnd ℂ) (u.1 : ℂ)), unit_mul_conj, mul_one]
  have h' := Complex.re_add_im w
  apply Prod.ext
  · change _ = u.2.1
    calc
      (w.re : ℂ) * (u.1 : ℂ) + (w.im : ℂ) * (I * (u.1 : ℂ)) =
          ((w.re : ℂ) + (w.im : ℂ) * I) * (u.1 : ℂ) := by ring
      _ = u.2.1 := by rw [h', h]
  · rfl

lemma collapse_pos_cont : Continuous (collapse 1 posFrame) := by
  refine extend_cont (collapse 1 posFrame) (fun x : D => OnePoint.some x.1)
    (OnePoint.isOpenEmbedding_coe.comp ((isOpen_ne_fun (continuous_fst : Continuous (fun x : A => x.1)) continuous_const).isOpenEmbedding_subtypeVal))
    quotient continuous_quotient ?_ ?_ (fun u : Circle × N => OnePoint.some (reconstruct u)) ?_ ?_
  · intro x
    simp [collapse, posFrame, frame, x.2, quotient, radialProjection]
  · intro x hx
    cases x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      have h : a.1 = 0 := by
        by_contra hn
        exact hx ⟨⟨a,hn⟩,rfl⟩
      simp [collapse, h]
  · apply OnePoint.continuous_coe.comp
    unfold reconstruct
    fun_prop
  · intro x y
    constructor
    · intro h
      cases x using OnePoint.rec with
      | infty => simp [collapse] at h
      | coe a =>
        by_cases hz : a.1 = 0
        · simp [collapse, hz] at h
        · have hy : quotient ⟨a,hz⟩ = y := by
            simpa [collapse, posFrame, frame, hz, quotient, radialProjection] using h
          exact ⟨radialProjection a.1 hz, by rw [← hy]; exact congrArg OnePoint.some (reconstruct_quotient ⟨a,hz⟩)⟩
    · rintro ⟨p,rfl⟩
      have hz := reconstruct_nonzero (p,y)
      have h := quotient_reconstruct (p,y)
      simpa [collapse, posFrame, frame, hz, quotient, radialProjection] using congrArg OnePoint.some h

lemma lift_cont {S X : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [TopologicalSpace X] [T2Space X] [WeaklyLocallyCompactSpace X]
    (f g : S → X → X) (hf : Continuous (fun u : S × X => f u.1 u.2))
    (hg : Continuous (fun u : S × X => g u.1 u.2))
    (hfg : ∀ s x, f s (g s x) = x) (hgf : ∀ s x, g s (f s x) = x) :
    Continuous (fun u : S × OnePoint X => OnePoint.map (f u.1) u.2) := by
  refine extend_cont _ (Prod.map id OnePoint.some)
    (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe)
    _ hf ?_ ?_ (fun u : S × X => (u.1, OnePoint.some (g u.1 u.2))) ?_ ?_
  · intro d
    rfl
  · rintro ⟨s,x⟩ hx
    cases x using OnePoint.rec with
    | infty => rfl
    | coe a => exact (hx ⟨(s,a),rfl⟩).elim
  · exact continuous_fst.prodMk (OnePoint.continuous_coe.comp hg)
  · rintro ⟨s,x⟩ y
    cases x using OnePoint.rec with
    | infty =>
      simp
    | coe a =>
      constructor
      · intro h
        have h' : f s a = y := OnePoint.coe_injective h
        exact ⟨s, by rw [← h', hgf]⟩
      · rintro ⟨p,h⟩
        have e : p = s := congrArg Prod.fst h
        have h' : g s y = a := OnePoint.coe_injective (by simpa [e] using congrArg Prod.snd h)
        change OnePoint.some (f s a) = OnePoint.some y
        rw [← h', hfg]

noncomputable def rotN (a : ℝ) (y : N) : N :=
  (⟨y.1.re, Real.cos a * y.1.im - Real.sin a * y.2 0⟩,
    fun _ => Real.sin a * y.1.im + Real.cos a * y.2 0)

lemma rotN_zero (y : N) : rotN 0 y = y := by
  apply Prod.ext
  · apply Complex.ext <;> simp [rotN]
  · funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    simp [rotN, hi]

lemma rotN_pi (y : N) : rotN Real.pi y = ((starRingEnd ℂ) y.1, fun i => -y.2 i) := by
  apply Prod.ext
  · apply Complex.ext <;> simp [rotN]
  · funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    simp [rotN, hi]

lemma rotN_inv (a : ℝ) (y : N) : rotN (-a) (rotN a y) = y := by
  have h := Real.sin_sq_add_cos_sq a
  apply Prod.ext
  · apply Complex.ext
    · rfl
    · simp [rotN, Real.cos_neg, Real.sin_neg]
      linear_combination y.1.im * h
  · funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    simp [rotN, hi, Real.cos_neg, Real.sin_neg]
    linear_combination y.2 0 * h

lemma continuous_rotN (a : unitInterval → ℝ) (ha : Continuous a) :
    Continuous (fun u : unitInterval × N => rotN (a u.1) u.2) := by
  unfold rotN
  apply Continuous.prodMk
  · change Continuous (fun u : unitInterval × N => Complex.equivRealProdCLM.symm
      (u.2.1.re, Real.cos (a u.1) * u.2.1.im - Real.sin (a u.1) * u.2.2 0))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    fun_prop
  · fun_prop

noncomputable def rotA (a : ℝ) (x : A) : A :=
  let y := rotN a (x.1,x.2.2)
  (y.1,x.2.1,y.2)

lemma rotA_zero (x : A) : rotA 0 x = x := by
  simp [rotA, rotN_zero]

lemma rotA_pi (x : A) : rotA Real.pi x = ((starRingEnd ℂ) x.1,x.2.1,fun i => -x.2.2 i) := by
  simp [rotA, rotN_pi]

lemma rotA_inv (a : ℝ) (x : A) : rotA (-a) (rotA a x) = x := by
  change ((rotN (-a) (rotN a (x.1,x.2.2))).1, x.2.1,
    (rotN (-a) (rotN a (x.1,x.2.2))).2) = x
  rw [rotN_inv]

lemma continuous_rotA (a : unitInterval → ℝ) (ha : Continuous a) :
    Continuous (fun u : unitInterval × A => rotA (a u.1) u.2) := by
  have h : Continuous (fun u : unitInterval × A => rotN (a u.1) (u.2.1,u.2.2.2)) :=
    (continuous_rotN a ha).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd |>.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact (continuous_fst.comp h).prodMk ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk (continuous_snd.comp h))

noncomputable def ang (s : unitInterval) : ℝ := Real.pi * (s : ℝ)

lemma continuous_ang : Continuous ang := continuous_const.mul continuous_subtype_val

set_option maxHeartbeats 2000000 in
lemma liftA : Continuous (fun u : unitInterval × OnePoint A => OnePoint.map (rotA (ang u.1)) u.2) :=
  lift_cont (S := unitInterval) (X := A) (fun s => rotA (ang s)) (fun s => rotA (-ang s))
    (continuous_rotA ang continuous_ang) (continuous_rotA _ continuous_ang.neg)
    (fun s x => by simpa using rotA_inv (-ang s) x) (fun s => rotA_inv (ang s))

set_option maxHeartbeats 2000000 in
lemma liftN : Continuous (fun u : unitInterval × OnePoint N => OnePoint.map (rotN (ang u.1)) u.2) :=
  lift_cont (S := unitInterval) (X := N) (fun s => rotN (ang s)) (fun s => rotN (-ang s))
    (continuous_rotN ang continuous_ang) (continuous_rotN _ continuous_ang.neg)
    (fun s x => by simpa using rotN_inv (-ang s) x) (fun s => rotN_inv (ang s))

set_option maxHeartbeats 2000000 in
noncomputable def homotopy : C(unitInterval × OnePoint A, OnePoint N) where
  toFun u := OnePoint.map (rotN (ang u.1))
    (collapse 1 posFrame (OnePoint.map (rotA (ang u.1)) u.2))
  continuous_toFun := liftN.comp (continuous_fst.prodMk (collapse_pos_cont.comp liftA))

lemma rad_conj (z : ℂ) (hz : z ≠ 0) (hc : (starRingEnd ℂ) z ≠ 0) :
    (radialProjection ((starRingEnd ℂ) z) hc : ℂ) = (starRingEnd ℂ) (radialProjection z hz : ℂ) := by
  change (starRingEnd ℂ) z / (‖(starRingEnd ℂ) z‖ : ℂ) = (starRingEnd ℂ) (z / (‖z‖ : ℂ))
  simp [Complex.norm_conj]

lemma homotopy_zero (x : OnePoint A) : homotopy (0,x) = collapse 1 posFrame x := by
  have h : ang 0 = 0 := by simp [ang]
  change OnePoint.map (rotN (ang 0)) (collapse 1 posFrame (OnePoint.map (rotA (ang 0)) x)) = _
  rw [h]
  have ha : rotA 0 = id := funext rotA_zero
  have hn : rotN 0 = id := funext rotN_zero
  rw [ha, hn, OnePoint.map_id, OnePoint.map_id]
  rfl

lemma homotopy_one (x : OnePoint A) : homotopy (1,x) = collapse 1 negFrame x := by
  have h : ang 1 = Real.pi := by simp [ang]
  change OnePoint.map (rotN (ang 1)) (collapse 1 posFrame (OnePoint.map (rotA (ang 1)) x)) = _
  rw [h]
  cases x using OnePoint.rec with
  | infty => rfl
  | coe a =>
    rw [OnePoint.map_some, rotA_pi]
    by_cases hz : a.1 = 0
    · simp [collapse, hz]
    · have hc : (starRingEnd ℂ) a.1 ≠ 0 := by simpa using hz
      simp only [collapse, OnePoint.elim_some, Prod.fst, Prod.snd]
      rw [dif_pos hc, dif_pos hz, OnePoint.map_some, rotN_pi]
      apply congrArg OnePoint.some
      apply Prod.ext
      · simp only [Prod.fst, posFrame, negFrame, frame, one_mul, neg_one_mul]
        rw [rad_conj a.1 hz hc]
        simp [Complex.norm_conj, map_add, map_mul]
      · simp

end OMA.P_mo_309309

open OMA.P_mo_309309

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309309.main) := by
  intro h
  have hn := h posFrame negFrame (by intro p; norm_num [posFrame,negFrame,frame])
  apply hn
  exact ⟨1,homotopy,homotopy_zero,homotopy_one,fun _ => rfl⟩
