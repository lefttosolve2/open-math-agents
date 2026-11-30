import OMAStatements.S_mo_297137

-- Problem: mo-297137 (statement written in this run, statements/mo-297137.lean)
-- Credit: @julianibarz

open scoped EuclideanGeometry BigOperators
open Complex

namespace MO297137

/-- The standard isometry allows all angle calculations to use complex arguments. -/
noncomputable def plane : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

lemma plane_angle (a b c : EuclideanSpace ℝ (Fin 2)) :
    ∠ (plane a) (plane b) (plane c) = ∠ a b c := by
  change InnerProductGeometry.angle (plane a - plane b) (plane c - plane b) = _
  rw [← map_sub, ← map_sub]
  exact plane.toLinearIsometry.angle_map (a-b) (c-b)

noncomputable def cis (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * I)

lemma cis_ne (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _

lemma cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, ofReal_add, add_mul, Complex.exp_add]

lemma arg_cis_coe (s : ℝ) : (Complex.arg (cis s) : Real.Angle) = s := by
  rw [cis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simpa only [Real.Angle.cos_coe, Real.Angle.sin_coe] using
    (Complex.arg_cos_add_sin_mul_I_coe_angle (s : Real.Angle))

lemma vector_angle_arg (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    InnerProductGeometry.angle u v =
      |((v.arg : Real.Angle) - (u.arg : Real.Angle)).toReal| := by
  let := Complex.finrank_real_complex_fact
  rw [Complex.orientation.angle_eq_abs_oangle_toReal hu hv, Complex.oangle,
    Complex.arg_mul_coe_angle (by simpa using hu) hv, Complex.arg_conj_coe_angle]
  congr 2
  abel_nf

lemma abs_toReal_eq_abs {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    |(t : Real.Angle).toReal| = |t| := by
  rcases le_total 0 t with h₀ | h₀
  · rw [abs_of_nonneg h₀, Real.Angle.abs_toReal_coe_eq_self_iff.mpr ⟨h₀, ht.2⟩]
  · rw [abs_of_nonpos h₀]
    convert Real.Angle.abs_toReal_neg_coe_eq_self_iff.mpr
      (show 0 ≤ -t ∧ -t ≤ Real.pi from ⟨neg_nonneg.mpr h₀, neg_le.mpr ht.1⟩) using 2
    simp

lemma vector_angle_arg_diff (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : v.arg - u.arg ∈ Set.Icc (-Real.pi) Real.pi) :
    InnerProductGeometry.angle u v = |v.arg - u.arg| := by
  rw [vector_angle_arg u v hu hv, ← Real.Angle.coe_sub]
  exact abs_toReal_eq_abs h

lemma upper_angle {a x y : ℂ} (hx : x ≠ a) (hy : y ≠ a)
    (h₁ : a.im ≤ x.im) (h₂ : a.im ≤ y.im) :
    ∠ x a y = |(y-a).arg - (x-a).arg| := by
  change InnerProductGeometry.angle (x-a) (y-a) = _
  have h₁' : 0 ≤ (x-a).arg := arg_nonneg_iff.mpr (by simpa using sub_nonneg.mpr h₁)
  have h₂' : 0 ≤ (y-a).arg := arg_nonneg_iff.mpr (by simpa using sub_nonneg.mpr h₂)
  exact vector_angle_arg_diff _ _ (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
    ⟨by linarith [arg_le_pi (x-a)], by linarith [arg_le_pi (y-a)]⟩

lemma similarity_angle (a x y z w : ℂ) (hw : w ≠ 0) :
    ∠ (a + w*x) (a+w*y) (a+w*z) = ∠ x y z := by
  change InnerProductGeometry.angle (a+w*x-(a+w*y)) (a+w*z-(a+w*y)) =
    InnerProductGeometry.angle (x-y) (z-y)
  rw [show a+w*x-(a+w*y) = w*(x-y) by ring,
    show a+w*z-(a+w*y) = w*(z-y) by ring]
  by_cases hx : x-y = 0
  · simp [hx]
  by_cases hz : z-y = 0
  · simp [hz]
  rw [vector_angle_arg _ _ (mul_ne_zero hw hx) (mul_ne_zero hw hz),
    vector_angle_arg _ _ hx hz, arg_mul_coe_angle hw hx, arg_mul_coe_angle hw hz]
  abel_nf

lemma phase_angle {r q s t : ℝ} (hr : 0 < r) (hq : 0 < q)
    (h : t-s ∈ Set.Icc (-Real.pi) Real.pi) :
    InnerProductGeometry.angle (↑r * cis s : ℂ) (↑q * cis t : ℂ) = |t-s| := by
  rw [vector_angle_arg _ _ (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (cis_ne _))
      (mul_ne_zero (ofReal_ne_zero.mpr hq.ne') (cis_ne _)),
    arg_real_mul _ hr, arg_real_mul _ hq, arg_cis_coe, arg_cis_coe, ← Real.Angle.coe_sub]
  exact abs_toReal_eq_abs h

def Separated (T : Finset ℂ) (d : ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → y ≠ z → x ≠ z → d ≤ ∠ x y z

lemma gap_chain {m : ℕ} (f : Fin (m+1) → ℝ) (d : ℝ)
    (h : ∀ i : Fin m, d ≤ f i.succ - f i.castSucc) :
    Monotone (fun i => f i - (i.val : ℝ) * d) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have hi := h i
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  linarith

/-- Order the rays at a lowest point. The two other angles of the triangle formed by the extreme
rays leave at most π - 2d for the span. -/
lemma fan {m : ℕ} {T : Finset ℂ} (hT : T.card = m+3) {d : ℝ} (hd : 0 < d)
    (hsep : Separated T d) {a : ℂ} (ha : a ∈ T)
    (hupper : ∀ z ∈ T, a.im ≤ z.im) :
    (m+3 : ℝ) * d ≤ Real.pi ∧
    ∃ e : Fin (m+2) ≃ ↥(T.erase a),
      StrictMono (fun i => ((e i : ℂ)-a).arg) ∧
      ((m+3 : ℝ) * d = Real.pi →
      ∀ i, ((e i : ℂ)-a).arg = ((e 0 : ℂ)-a).arg + (i.val : ℝ) * d) := by
  classical
  let U := T.erase a
  have hU : U.card = m+2 := by simp [U, Finset.card_erase_of_mem ha, hT]
  let f : ℂ → ℝ := fun x => (x-a).arg
  have hf : Set.InjOn f (↑U : Set ℂ) := by
    intro x hx y hy heq
    have hx' := Finset.mem_erase.mp hx
    have hy' := Finset.mem_erase.mp hy
    by_contra hxy
    have hs := hsep x hx'.2 a ha y hy'.2 hx'.1 hy'.1.symm hxy
    rw [upper_angle hx'.1 hy'.1 (hupper x hx'.2) (hupper y hy'.2)] at hs
    change (x-a).arg = (y-a).arg at heq
    rw [heq, sub_self, abs_zero] at hs
    exact hd.not_ge hs
  have hF : (U.image f).card = m+2 := (Finset.card_image_iff.mpr hf).trans hU
  let g : U → ↥(U.image f) := fun x => ⟨f x, Finset.mem_image_of_mem f x.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y he
      exact Subtype.ext (hf x.2 y.2 (congrArg Subtype.val he))
    · intro y
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  let e := ((U.image f).orderIsoOfFin hF).toEquiv.trans (Equiv.ofBijective g hg).symm
  have he (i : Fin (m+2)) : f (e i) = (U.image f).orderEmbOfFin hF i := by
    exact congrArg Subtype.val ((Equiv.ofBijective g hg).apply_symm_apply _)
  have hm : StrictMono (fun i => f (e i)) := by
    intro i j hij
    change f (e i) < f (e j)
    rw [he, he]
    exact ((U.image f).orderEmbOfFin hF).strictMono hij
  have hem (i : Fin (m+2)) := Finset.mem_erase.mp (e i).2
  have hne {i j : Fin (m+2)} (h : i ≠ j) : (e i : ℂ) ≠ (e j : ℂ) :=
    fun H => h (e.injective (Subtype.ext H))
  have hangle {i j : Fin (m+2)} (h : i < j) :
      ∠ (e i : ℂ) a (e j : ℂ) = f (e j) - f (e i) := by
    rw [upper_angle (hem i).1 (hem j).1 (hupper _ (hem i).2) (hupper _ (hem j).2)]
    exact abs_of_pos (sub_pos.mpr (hm h))
  have hstep (i : Fin (m+1)) : d ≤ f (e i.succ) - f (e i.castSucc) := by
    have hi : i.castSucc < i.succ := by simp [Fin.lt_def]
    rw [← hangle hi]
    exact hsep _ (hem _).2 _ ha _ (hem _).2 (hem _).1 (hem _).1.symm (hne hi.ne)
  let last : Fin (m+2) := Fin.last (m+1)
  have hl : (0 : Fin (m+2)) < last := by simp [last, Fin.lt_def]
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (e last : ℂ) (hem 0).1.symm
  have hleft := hsep a ha _ (hem last).2 _ (hem 0).2 (hem last).1.symm (hne hl.ne.symm) (hem 0).1.symm
  have hright := hsep _ (hem last).2 _ (hem 0).2 a ha (hne hl.ne.symm) (hem 0).1 (hem last).1
  rw [hangle hl] at hsum
  have hspan : f (e last) - f (e 0) ≤ Real.pi - 2*d := by linarith
  have hmono := gap_chain (fun i => f (e i)) d hstep
  have hlast : f (e 0) ≤ f (e last) - (m+1 : ℝ) * d := by
    simpa [last] using hmono hl.le
  refine ⟨by linarith, e, hm, ?_⟩
  intro heq i
  have hi := hmono (Fin.zero_le i)
  have hi' := hmono (Fin.le_last i)
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero] at hi
  have hi'' : f (e i) - (i.val : ℝ) * d ≤ f (e last) - (m+1 : ℝ) * d := by
    simpa [last] using hi'
  change f (e i) = f (e 0) + (i.val : ℝ) * d
  linarith

lemma separated_image {T : Finset ℂ} {d : ℝ} (h : Separated T d)
    {a w : ℂ} (hw : w ≠ 0) :
    Separated (T.image (fun z => a+w*z)) d := by
  classical
  intro x hx y hy z hz hxy hyz hxz
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
  rw [similarity_angle _ _ _ _ _ hw]
  exact h _ hx' _ hy' _ hz' (fun h => hxy (congrArg (fun z : ℂ => a+w*z) h))
    (fun h => hyz (congrArg (fun z : ℂ => a+w*z) h)) (fun h => hxz (congrArg (fun z : ℂ => a+w*z) h))

lemma affine_injective (a w : ℂ) (hw : w ≠ 0) : Function.Injective (fun x : ℂ => a+w*x) := by
  intro x y h
  exact (mul_left_cancel₀ hw) (add_left_cancel h)

lemma arg_div_of_bounds {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (harg : x.arg-y.arg ∈ Set.Ioc (-Real.pi) Real.pi) :
    (x/y).arg = x.arg-y.arg := by
  rw [Complex.arg_coe_angle_eq_iff_eq_toReal.mp (arg_div_coe_angle hx hy), ← Real.Angle.coe_sub]
  exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr harg

/-- A lowest point and its first ray determine a supporting side. Move this side to the interval from 0 to 1. -/
lemma normalize {m : ℕ} {T : Finset ℂ} (hT : T.card=m+3) {d : ℝ} (hd : 0 < d)
    (hsep : Separated T d) :
    ∃ (U : Finset ℂ) (a w : ℂ), w ≠ 0 ∧ U.card=m+3 ∧ Separated U d ∧
      (0 : ℂ) ∈ U ∧ (1 : ℂ) ∈ U ∧ (∀ z ∈ U, 0 ≤ z.im) ∧
      T = U.image (fun z => a+w*z) := by
  classical
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image T Complex.im hne
  obtain ⟨_, e, hmono, _⟩ := fan hT hd hsep ha hmin
  let b : ℂ := e 0
  have hb := Finset.mem_erase.mp (e 0).2
  let w := b-a
  have hw : w ≠ 0 := sub_ne_zero.mpr hb.1
  let g : ℂ → ℂ := fun z => (-a/w) + w⁻¹*z
  let U := T.image g
  have hginj : Function.Injective g := affine_injective _ _ (inv_ne_zero hw)
  have hg (z : ℂ) : g z = (z-a)/w := by dsimp [g]; ring
  have hga : g a = 0 := by rw [hg, sub_self, zero_div]
  have hgb : g b = 1 := by rw [hg, div_self hw]
  refine ⟨U, a, w, hw, ?_, separated_image hsep (inv_ne_zero hw), ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_image_of_injective _ hginj).trans hT
  · exact Finset.mem_image.mpr ⟨a,ha,hga⟩
  · exact Finset.mem_image.mpr ⟨b,hb.2,hgb⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    by_cases hxa : x = a
    · simp [hxa,hga]
    let i : Fin (m+2) := e.symm ⟨x,Finset.mem_erase.mpr ⟨hxa,hx⟩⟩
    have hei : (e i : ℂ) = x := congrArg Subtype.val (e.apply_symm_apply _)
    have harg : w.arg ≤ (x-a).arg := by simpa only [hei] using hmono.monotone (Fin.zero_le i)
    rw [hg, ← arg_nonneg_iff, arg_div_of_bounds (sub_ne_zero.mpr hxa) hw]
    · linarith
    · have hw₀ : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr (by simpa [w] using hmin b hb.2)
      exact ⟨by linarith [Real.pi_pos], by linarith [arg_le_pi (x-a)]⟩
  · ext x
    simp only [U, Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · intro hx
      refine ⟨x,hx,?_⟩
      rw [hg]
      field_simp
      ring
    · rintro ⟨y,hy,rfl⟩
      have he : a+w*g y = y := by rw [hg]; field_simp; ring
      rwa [he]

lemma cis_pi_two : cis (Real.pi / 2) = I := by
  rw [cis, Complex.exp_mul_I]
  simp

lemma chord {s t : ℝ} :
    cis (2*t) - cis (2*s) =
      ((2 * Real.sin (t-s) : ℝ) : ℂ) * cis (t+s+Real.pi/2) := by
  have h : cis (t-s) - cis (-(t-s)) = ((2 * Real.sin (t-s) : ℝ) : ℂ) * I := by
    simp only [cis, ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin, ofReal_mul, ofReal_ofNat]
    ring
  calc
    _ = cis (t+s) * (cis (t-s) - cis (-(t-s))) := by
      rw [mul_sub, ← cis_add, ← cis_add]
      congr 2 <;> ring
    _ = _ := by rw [h, cis_add (t+s) (Real.pi/2), cis_pi_two]; ring

noncomputable def vertex {n : ℕ} (d : ℝ) (i : Fin n) : ℂ :=
  cis (2 * (i.val : ℝ) * d)

lemma vertex_injective {n : ℕ} {d : ℝ} (hd : 0 < d) (hn : (n : ℝ)*d = Real.pi) :
    Function.Injective (vertex (n := n) d) := by
  intro i j h
  by_contra hne
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hdiff : |2 * (i.val : ℝ) * d - 2 * (j.val : ℝ) * d| < 2 * Real.pi := by
    rw [abs_lt]
    have hi' : 0 ≤ (i.val : ℝ) * d := by positivity
    have hj' : 0 ≤ (j.val : ℝ) * d := by positivity
    have hi'' := mul_lt_mul_of_pos_right hi hd
    have hj'' := mul_lt_mul_of_pos_right hj hd
    constructor <;> linarith
  have heq := eq_of_circleMap_eq (show (1 : ℝ) ≠ 0 by norm_num) hdiff
    (show circleMap 0 1 (2*(i.val : ℝ)*d) = circleMap 0 1 (2*(j.val : ℝ)*d) by
      simpa [circleMap_zero, vertex, cis] using h)
  exact hne (Fin.ext (by exact_mod_cast (show (i.val : ℝ) = j.val by nlinarith)))

lemma vertex_chord_up {n : ℕ} {d : ℝ} (hd : 0 < d) (hn : (n : ℝ)*d = Real.pi)
    {i j : Fin n} (hij : j < i) :
    ∃ r : ℝ, 0 < r ∧ vertex d i - vertex d j =
      (r : ℂ) * cis ((i.val : ℝ)*d + (j.val : ℝ)*d + Real.pi/2) := by
  have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  have hij' : (j.val : ℝ) < i.val := by exact_mod_cast hij
  let s := (j.val : ℝ)*d
  let t := (i.val : ℝ)*d
  have hst : 0 < t-s := sub_pos.mpr (mul_lt_mul_of_pos_right hij' hd)
  have hpi : t-s < Real.pi := by
    have hi' := mul_lt_mul_of_pos_right hi hd
    have hs : 0 ≤ s := by dsimp [s]; positivity
    linarith
  refine ⟨2 * Real.sin (t-s), mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hst hpi), ?_⟩
  simpa only [vertex, mul_assoc, s, t] using (chord (s := s) (t := t))

lemma vertex_chord_down {n : ℕ} {d : ℝ} (hd : 0 < d) (hn : (n : ℝ)*d = Real.pi)
    {i j : Fin n} (hij : i < j) :
    ∃ r : ℝ, 0 < r ∧ vertex d i - vertex d j =
      (r : ℂ) * cis ((i.val : ℝ)*d + (j.val : ℝ)*d + Real.pi/2 + Real.pi) := by
  obtain ⟨r, hr, he⟩ := vertex_chord_up hd hn hij
  refine ⟨r,hr,?_⟩
  rw [cis_add, show cis Real.pi = -1 by exact Complex.exp_pi_mul_I]
  rw [← neg_sub (vertex d j) (vertex d i), he]
  ring

/-- Chord phases give the inscribed angle, with a supplement when the middle vertex lies between the endpoints in the indexing. -/
lemma vertex_angle {n : ℕ} {d : ℝ} (hd : 0 < d) (hn : (n : ℝ)*d = Real.pi)
    {i j k : Fin n} (hik : i < k) (hij : i ≠ j) (hkj : k ≠ j) :
    ∠ (vertex d i) (vertex d j) (vertex d k) =
      if i < j ∧ j < k then Real.pi - ((k.val : ℝ)-(i.val : ℝ))*d
      else ((k.val : ℝ)-(i.val : ℝ))*d := by
  have hki : (i.val : ℝ) < k.val := by exact_mod_cast hik
  have hkn : (k.val : ℝ) < n := by exact_mod_cast k.isLt
  have hp : 0 < ((k.val : ℝ)-(i.val : ℝ))*d := mul_pos (sub_pos.mpr hki) hd
  have hl : ((k.val : ℝ)-(i.val : ℝ))*d < Real.pi := by
    rw [← hn]
    apply mul_lt_mul_of_pos_right _ hd
    have hi : 0 ≤ (i.val : ℝ) := by positivity
    linarith
  change InnerProductGeometry.angle (vertex d i - vertex d j) (vertex d k - vertex d j) = _
  rcases lt_or_gt_of_ne hij with hij' | hji
  · rcases lt_or_gt_of_ne hkj with hkj' | hjk
    · obtain ⟨ri, hri, ei⟩ := vertex_chord_down hd hn hij'
      obtain ⟨rk, hrk, ek⟩ := vertex_chord_down hd hn hkj'
      rw [if_neg (fun h => hkj'.not_gt h.2), ei, ek, phase_angle hri hrk]
      · rw [show (k.val : ℝ)*d + (j.val : ℝ)*d + Real.pi/2 + Real.pi -
            ((i.val : ℝ)*d + (j.val : ℝ)*d + Real.pi/2 + Real.pi) =
            ((k.val : ℝ)-(i.val : ℝ))*d by ring, abs_of_pos hp]
      · constructor <;> linarith [Real.pi_pos]
    · obtain ⟨ri, hri, ei⟩ := vertex_chord_down hd hn hij'
      obtain ⟨rk, hrk, ek⟩ := vertex_chord_up hd hn hjk
      rw [if_pos ⟨hij',hjk⟩, ei, ek, phase_angle hri hrk]
      · rw [show (k.val : ℝ)*d + (j.val : ℝ)*d + Real.pi/2 -
            ((i.val : ℝ)*d + (j.val : ℝ)*d + Real.pi/2 + Real.pi) =
            ((k.val : ℝ)-(i.val : ℝ))*d - Real.pi by ring, abs_of_neg (sub_neg.mpr hl)]
        ring
      · constructor <;> linarith [Real.pi_pos]
  · obtain ⟨ri, hri, ei⟩ := vertex_chord_up hd hn hji
    obtain ⟨rk, hrk, ek⟩ := vertex_chord_up hd hn (hji.trans hik)
    rw [if_neg (fun h => hji.not_gt h.1), ei, ek, phase_angle hri hrk]
    · rw [show (k.val : ℝ)*d + (j.val : ℝ)*d + Real.pi/2 -
          ((i.val : ℝ)*d + (j.val : ℝ)*d + Real.pi/2) =
          ((k.val : ℝ)-(i.val : ℝ))*d by ring, abs_of_pos hp]
    · constructor <;> linarith [Real.pi_pos]

lemma vertex_lower {n : ℕ} {d : ℝ} (hd : 0 < d) (hn : (n : ℝ)*d = Real.pi)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    d ≤ ∠ (vertex d i) (vertex d j) (vertex d k) := by
  suffices h : ∀ (i j k : Fin n), i < k → i ≠ j → k ≠ j →
      d ≤ ∠ (vertex d i) (vertex d j) (vertex d k) by
    rcases lt_or_gt_of_ne hik with hik' | hki
    · exact h i j k hik' hij hjk.symm
    · rw [EuclideanGeometry.angle_comm]
      exact h k j i hki hjk.symm hij
  intro i j k hik hij hkj
  rw [vertex_angle hd hn hik hij hkj]
  have h₁ : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show i.val+1 ≤ k.val from hik)
  have h₂ : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast (show k.val+1 ≤ n from k.isLt)
  have h₃ : 0 ≤ (i.val : ℝ) := by positivity
  have hl := mul_le_mul_of_nonneg_right h₁ hd.le
  have hu := mul_le_mul_of_nonneg_right h₂ hd.le
  have hz := mul_nonneg h₃ hd.le
  split <;> nlinarith

/-- At equality, the two fans are equally spaced. The triangle angle sum bounds the index in the
first fan by the index in the second after shifting by one. The resulting permutation preserves
the sum of indices, so each bound is an equality. -/
lemma normalized_angles {m : ℕ} {U : Finset ℂ} (hU : U.card=m+3) {d : ℝ} (hd : 0 < d)
    (heq : (m+3 : ℝ)*d=Real.pi) (hsep : Separated U d)
    (h0 : (0 : ℂ) ∈ U) (h1 : (1 : ℂ) ∈ U) (hup : ∀ z ∈ U, 0 ≤ z.im) :
    ∃ e : Fin (m+2) ≃ ↥(U.erase 0), (e 0 : ℂ) = 1 ∧
      (∀ i, (e i : ℂ).arg = (i.val : ℝ)*d) ∧
      ∀ i : Fin (m+1), ∠ (0 : ℂ) (e i.succ : ℂ) 1 = d := by
  classical
  have h01 : (0 : ℂ) ≠ 1 := zero_ne_one
  obtain ⟨_, a, ha, ha'⟩ := fan hU hd hsep h0 (by simpa using hup)
  obtain ⟨_, b, hb, hb'⟩ := fan hU hd hsep h1 (by simpa using hup)
  simp only [sub_zero] at ha ha'
  let a1 : Fin (m+2) := a.symm ⟨1,Finset.mem_erase.mpr ⟨h01.symm,h1⟩⟩
  let b0 : Fin (m+2) := b.symm ⟨0,Finset.mem_erase.mpr ⟨h01,h0⟩⟩
  let last : Fin (m+2) := Fin.last (m+1)
  have ha1 : (a a1 : ℂ) = 1 := congrArg Subtype.val (a.apply_symm_apply _)
  have hb0 : (b b0 : ℂ) = 0 := congrArg Subtype.val (b.apply_symm_apply _)
  have h_a1 : a1 = 0 := by
    by_contra H
    have hz := ha (lt_of_le_of_ne (Fin.zero_le a1) (Ne.symm H))
    change (a 0 : ℂ).arg < (a a1 : ℂ).arg at hz
    rw [ha1, arg_one] at hz
    exact (Complex.arg_nonneg_iff.mpr (hup _ (Finset.mem_of_mem_erase (a 0).2))).not_gt hz
  have h_b0 : b0 = last := by
    by_contra H
    have hz := hb (lt_of_le_of_ne (Fin.le_last b0) H)
    change ((b b0 : ℂ)-1).arg < ((b last : ℂ)-1).arg at hz
    rw [hb0, zero_sub, arg_neg_one] at hz
    exact (arg_le_pi _).not_gt hz
  rw [h_a1] at ha1
  rw [h_b0] at hb0
  have haθ (i : Fin (m+2)) : (a i : ℂ).arg = (i.val : ℝ)*d := by
    simpa [ha1] using ha' heq i
  have hbθ (j : Fin (m+2)) : ((b j : ℂ) - 1).arg =
      Real.pi - ((m+1 : ℝ)-(j.val : ℝ))*d := by
    have H := hb' heq last
    rw [hb0, zero_sub, arg_neg_one] at H
    simp [last] at H
    linarith [hb' heq j]
  have hAm (i : Fin (m+2)) := Finset.mem_erase.mp (a i).2
  have hA1 (i : Fin (m+1)) : (a i.succ : ℂ) ≠ 1 := by
    intro H
    have He : i.succ = 0 := a.injective (Subtype.ext (H.trans ha1.symm))
    exact Fin.succ_ne_zero i He
  let f (i : Fin (m+1)) : Fin (m+2) :=
    b.symm ⟨a i.succ,Finset.mem_erase.mpr ⟨hA1 i,(hAm _).2⟩⟩
  have hf (i : Fin (m+1)) : (b (f i) : ℂ) = (a i.succ : ℂ) :=
    congrArg Subtype.val (b.apply_symm_apply _)
  have hfl (i : Fin (m+1)) : (f i).val < m+1 := by
    have hn : f i ≠ last := by
      intro he
      apply (hAm i.succ).1
      rw [← hf, he, hb0]
    have hl : f i < last := lt_of_le_of_ne (Fin.le_last (f i)) hn
    exact hl
  let p (i : Fin (m+1)) : Fin (m+1) := ⟨(f i).val, hfl i⟩
  have hp_inj : Function.Injective p := by
    intro i j h
    have hh : f i = f j := Fin.ext (congrArg (fun k : Fin (m+1) => k.val) h)
    have hh' : (a i.succ : ℂ) = a j.succ := by rw [← hf, ← hf, hh]
    exact Fin.succ_injective _ (a.injective (Subtype.ext hh'))
  have h_angles (i : Fin (m+1)) :
      ∠ (0 : ℂ) (a i.succ : ℂ) 1 + ((i.val : ℝ)+1)*d +
        ((m+1 : ℝ)-((p i).val : ℝ))*d = Real.pi := by
    have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (1 : ℂ) (hAm i.succ).1
    have hu := hup _ (hAm i.succ).2
    rw [upper_angle (hA1 i) h01 (by simpa using hu) (by simp)] at hsum
    rw [upper_angle h01.symm (hAm i.succ).1 (by simp) (by simpa using hu)] at hsum
    simp only [zero_sub, arg_neg_one, sub_zero, arg_one] at hsum
    rw [← hf i, hbθ, hf i, haθ] at hsum
    have hpi : 0 ≤ ((m+1 : ℝ)-((p i).val : ℝ))*d := by
      apply mul_nonneg _ hd.le
      exact sub_nonneg.mpr (by exact_mod_cast (hfl i).le)
    change 0 ≤ ((m+1 : ℝ)-((f i).val : ℝ))*d at hpi
    rw [abs_of_nonneg (by linarith [hpi]), abs_of_nonneg (by positivity)] at hsum
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hsum
    change ∠ (0 : ℂ) (a i.succ : ℂ) 1 + ((i.val : ℝ)+1)*d +
      ((m+1 : ℝ)-((f i).val : ℝ))*d = Real.pi
    linarith
  have h_low (i : Fin (m+1)) : d ≤ ∠ (0 : ℂ) (a i.succ : ℂ) 1 :=
    hsep _ h0 _ (hAm _).2 _ h1 (hAm _).1.symm (hA1 i) h01
  have h_le (i : Fin (m+1)) : i ≤ p i := by
    change i.val ≤ (p i).val
    by_contra! hh
    have hc : ((p i).val : ℝ) < i.val := by exact_mod_cast hh
    have H := mul_lt_mul_of_pos_right hc hd
    linarith [h_angles i, h_low i]
  have h_eq (i : Fin (m+1)) : p i = i := by
    by_contra hh
    have hlt : i.val < (p i).val := lt_of_le_of_ne (h_le i) (fun h => hh (Fin.ext h).symm)
    have hsum : (∑ j : Fin (m+1), j.val) < ∑ j : Fin (m+1), (p j).val :=
      Finset.sum_lt_sum (fun j _ => h_le j) ⟨i, Finset.mem_univ _, hlt⟩
    let e := Equiv.ofBijective p hp_inj.bijective_of_finite
    have he := e.sum_comp (fun j => j.val)
    exact (not_lt_of_ge he.le) hsum
  refine ⟨a,ha1,haθ,?_⟩
  intro i
  have H := h_angles i
  rw [h_eq] at H
  linarith

lemma point_of_angles {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (harg : x.arg = y.arg) (hxu : 0 ≤ x.im) (hyu : 0 ≤ y.im)
    {d : ℝ} (hd : Real.sin d ≠ 0)
    (hx₂ : ∠ (0 : ℂ) x 1 = d) (hy₂ : ∠ (0 : ℂ) y 1 = d) : x = y := by
  have hA : ∠ (1 : ℂ) 0 x = ∠ (1 : ℂ) 0 y := by
    rw [upper_angle one_ne_zero hx (by simp) (by simpa using hxu),
      upper_angle one_ne_zero hy (by simp) (by simpa using hyu)]
    simp only [sub_zero, harg]
  have hB : ∠ x (1 : ℂ) 0 = ∠ y (1 : ℂ) 0 := by
    have h₁ := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (1 : ℂ) hx
    have h₂ := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (1 : ℂ) hy
    rw [hx₂, hA] at h₁
    rw [hy₂] at h₂
    linarith
  have h₁ := EuclideanGeometry.law_sin x (1 : ℂ) 0
  have h₂ := EuclideanGeometry.law_sin y (1 : ℂ) 0
  rw [hx₂, hB] at h₁
  rw [hy₂] at h₂
  have he := h₁.symm.trans h₂
  have h_dist := mul_left_cancel₀ hd he
  exact Complex.ext_norm_arg (by simpa [dist_comm (0 : ℂ)] using h_dist) harg

/-- Match the normalized set to a regular polygon with the same supporting side. One ray and the sine rule determine each point. -/
lemma regular_normalized {m : ℕ} {U : Finset ℂ} (hU : U.card=m+3) {d : ℝ} (hd : 0 < d)
    (heq : (m+3 : ℝ)*d=Real.pi) (hsep : Separated U d)
    (h0 : (0 : ℂ) ∈ U) (h1 : (1 : ℂ) ∈ U) (hup : ∀ z ∈ U, 0 ≤ z.im) :
    ∃ a w : ℂ, w ≠ 0 ∧ U = Finset.univ.image (fun i : Fin (m+3) => a+w*vertex d i) := by
  classical
  have hn : ((m+3 : ℕ) : ℝ) * d = Real.pi := by simpa using heq
  have h01 : (0 : Fin (m+3)) < 1 := by simp
  obtain ⟨e,he₀,heArg,heMid⟩ := normalized_angles hU hd heq hsep h0 h1 hup
  let p : Fin (m+3) → ℂ := vertex d
  let w := p 1 - p 0
  have hw : w ≠ 0 := sub_ne_zero.mpr ((vertex_injective hd hn).ne h01.ne.symm)
  let q : Fin (m+3) → ℂ := fun i => (-p 0/w) + w⁻¹ * p i
  have hq (i : Fin (m+3)) : q i = (p i-p 0)/w := by dsimp [q]; ring
  have hq₀ : q 0 = 0 := by rw [hq,sub_self,zero_div]
  have hq₁ : q 1 = 1 := by rw [hq,div_self hw]
  have hdpi : d < Real.pi := by
    have hm : 0 ≤ (m : ℝ) * d := by positivity
    nlinarith
  have hqArg (i : Fin (m+2)) : (q i.succ).arg = (i.val : ℝ)*d := by
    obtain ⟨r,hr,er⟩ := vertex_chord_up hd hn (Fin.succ_pos i)
    obtain ⟨s,hs,es⟩ := vertex_chord_up hd hn h01
    have hw' : w = (s : ℂ)*cis (d + Real.pi/2) := by simpa [w,p] using es
    have hu' : p i.succ-p 0 ≠ 0 :=
      sub_ne_zero.mpr ((vertex_injective hd hn).ne (Fin.succ_ne_zero i))
    rw [hq, Complex.arg_coe_angle_eq_iff_eq_toReal.mp (arg_div_coe_angle hu' hw)]
    change ((↑(p i.succ-p 0).arg : Real.Angle) - ↑w.arg).toReal = _
    rw [show p i.succ-p 0 = (r : ℂ)*cis
        ((i.succ.val : ℝ)*d + Real.pi/2) by simpa [p] using er,
      hw', arg_real_mul _ hr, arg_real_mul _ hs, arg_cis_coe, arg_cis_coe, ← Real.Angle.coe_sub]
    have hi : (i.val : ℝ) < (m+3 : ℝ) := by
      exact_mod_cast (show i.val < m+3 by omega)
    have hit : (i.val : ℝ)*d < Real.pi := heq ▸ mul_lt_mul_of_pos_right hi hd
    have hiz : 0 ≤ (i.val : ℝ)*d := by positivity
    rw [show (i.succ.val : ℝ)*d + Real.pi/2 - (d + Real.pi/2) = (i.val : ℝ)*d by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring]
    exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], hit.le⟩
  have hqMatch (i : Fin (m+2)) : q i.succ = (e i : ℂ) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [he₀] using hq₁
    · have hqne : q j.succ.succ ≠ 0 := by
        rw [hq]
        exact div_ne_zero (sub_ne_zero.mpr ((vertex_injective hd hn).ne (Fin.succ_ne_zero _))) hw
      have hqMid : ∠ (0 : ℂ) (q j.succ.succ) 1 = d := by
        rw [← hq₀, ← hq₁]
        change ∠ ((-p 0/w) + w⁻¹ * p 0) ((-p 0/w) + w⁻¹ * p j.succ.succ)
          ((-p 0/w) + w⁻¹ * p 1) = d
        rw [similarity_angle _ _ _ _ _ (inv_ne_zero hw)]
        have h1j : (1 : Fin (m+3)) < j.succ.succ := by simp [Fin.lt_def]
        rw [vertex_angle hd hn h01 (Fin.succ_ne_zero _).symm h1j.ne, if_neg (fun h => h1j.not_gt h.2)]
        simp
      have he_mem := Finset.mem_erase.mp (e j.succ).2
      exact point_of_angles hqne he_mem.1 ((hqArg _).trans (heArg _).symm)
        (Complex.arg_nonneg_iff.mp (by rw [hqArg]; positivity)) (hup _ he_mem.2)
        (Real.sin_pos_of_pos_of_lt_pi hd hdpi).ne' hqMid (heMid j)
  refine ⟨-p 0/w,w⁻¹,inv_ne_zero hw,?_⟩
  change U = Finset.univ.image q
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hx
    by_cases hx₀ : x = 0
    · exact ⟨0,hq₀.trans hx₀.symm⟩
    · let i := e.symm ⟨x,Finset.mem_erase.mpr ⟨hx₀,hx⟩⟩
      exact ⟨i.succ,(hqMatch i).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [hq₀] using h0
    · rw [hqMatch]
      exact Finset.mem_of_mem_erase (e j).2

lemma regular_complex {m : ℕ} {T : Finset ℂ} (hT : T.card=m+3) {d : ℝ} (hd : 0 < d)
    (heq : (m+3 : ℝ)*d=Real.pi) (hsep : Separated T d) :
    ∃ c w : ℂ, w ≠ 0 ∧ T = Finset.univ.image (fun i : Fin (m+3) => c+w*vertex d i) := by
  classical
  obtain ⟨U,a,w,hw,hU,hs,h0,h1,hup,h⟩ := normalize hT hd hsep
  obtain ⟨b,v,hv,hh⟩ := regular_normalized hU hd heq hs h0 h1 hup
  refine ⟨a+w*b,w*v,mul_ne_zero hw hv,?_⟩
  rw [h,hh,Finset.image_image]
  congr 1
  funext i
  dsimp only [Function.comp_apply]
  ring

open OMA.S_mo_297137

def angleValues (S : Finset (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
  {θ | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ θ = ∠ a b c}

lemma angleValues_bdd (S : Finset (EuclideanSpace ℝ (Fin 2))) : BddBelow (angleValues S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a,_,b,_,c,_,_,_,_,rfl⟩
  exact EuclideanGeometry.angle_nonneg _ _ _

lemma angleValues_nonempty {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : 3 ≤ S.card) :
    (angleValues S).Nonempty := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hSa := Finset.card_erase_of_mem ha
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (S.erase a).card by omega)
  have hSb := Finset.card_erase_of_mem hb
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < ((S.erase a).erase b).card by omega)
  obtain ⟨hba,hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨hcb,hc⟩ := Finset.mem_erase.mp hc
  obtain ⟨hca,hc⟩ := Finset.mem_erase.mp hc
  exact ⟨_, a,ha,b,hb,c,hc,hba.symm,hcb.symm,hca.symm,rfl⟩

lemma sep_of_smallest (S : Finset (EuclideanSpace ℝ (Fin 2))) {T : Finset ℂ}
    (hT : ∀ z : ℂ, z ∈ T ↔ ∃ x ∈ S, plane x = z) :
    Separated T (smallestAngle S) := by
  intro x hx y hy z hz hxy hyz hxz
  obtain ⟨x,hxS,rfl⟩ := (hT x).mp hx
  obtain ⟨y,hyS,rfl⟩ := (hT y).mp hy
  obtain ⟨z,hzS,rfl⟩ := (hT z).mp hz
  rw [plane_angle]
  exact csInf_le (angleValues_bdd S)
    ⟨x,hxS,y,hyS,z,hzS,(fun h => hxy (congrArg plane h)),(fun h => hyz (congrArg plane h)),
      (fun h => hxz (congrArg plane h)),rfl⟩

lemma plane_cis (t : ℝ) : plane.symm (cis t) = !₂[Real.cos t, Real.sin t] := by
  apply WithLp.ofLp_injective
  change (Complex.orthonormalBasisOneI.repr (cis t)).ofLp = ![Real.cos t, Real.sin t]
  rw [Complex.orthonormalBasisOneI_repr_apply]
  simp [cis, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma regular_plane {n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : Finset ℂ} (hT : ∀ z : ℂ, z ∈ T ↔ ∃ x ∈ S, plane x = z)
    {c w : ℂ} (hw : w ≠ 0) (hc : T = Finset.univ.image
      (fun i : Fin n => c+w*vertex (Real.pi/n) i)) : IsRegularPolygon n S := by
  let r := ‖w‖
  let φ := w.arg
  refine ⟨plane.symm c,r,φ,norm_pos_iff.mpr hw,?_⟩
  have hparam (i : Fin n) :
      plane.symm (c+w*vertex (Real.pi/n) i) =
        plane.symm c + r • !₂[Real.cos (φ+2*Real.pi*(i : ℝ)/n),
          Real.sin (φ+2*Real.pi*(i : ℝ)/n)] := by
    have hw' : w = (r : ℂ) * cis φ := (Complex.norm_mul_exp_arg_mul_I w).symm
    rw [hw', vertex, mul_assoc, ← cis_add, ← Complex.real_smul, map_add, map_smul,
      plane_cis]
    congr 3
    ring
  ext x
  change x ∈ S ↔ _
  rw [← show plane x ∈ T ↔ x ∈ S from by
    rw [hT]
    constructor
    · rintro ⟨y,hy,hey⟩
      simpa only [plane.injective hey] using hy
    · exact fun hx => ⟨x,hx,rfl⟩]
  rw [hc]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  exact ⟨fun ⟨i,hi⟩ => ⟨i,(hparam i).symm.trans (by simpa using congrArg plane.symm hi)⟩,
    fun ⟨i,hi⟩ => ⟨i,plane.symm.injective (by simpa using (hparam i).trans hi)⟩⟩

end MO297137

open MO297137 OMA.S_mo_297137

theorem OMA.solution : type_of% @OMA.S_mo_297137.main := by
  classical
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+3 := ⟨n-3, by omega⟩
  let d := Real.pi / ((m+3 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hnd : ((m+3 : ℕ) : ℝ) * d = Real.pi := by
    dsimp [d]
    field_simp
  have hmd : (m+3 : ℝ) * d = Real.pi := by simpa using hnd
  have h_upper (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : S.card=m+3) :
      smallestAngle S ≤ d := by
    by_contra! h
    let T := S.image plane
    have hT : T.card = m+3 :=
      (Finset.card_image_of_injective _ plane.injective).trans hS
    have hpos : 0 < smallestAngle S := hd.trans h
    have hs := sep_of_smallest S (T := T) (fun _ => Finset.mem_image)
    obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image T Complex.im
      (Finset.card_pos.mp (show 0 < T.card by omega))
    have hl := (fan hT hpos hs ha hmin).1
    have hh := mul_lt_mul_of_pos_left h (show 0 < (m+3 : ℝ) by positivity)
    linarith
  refine ⟨⟨?_,?_⟩,?_⟩
  · let f : Fin (m+3) → EuclideanSpace ℝ (Fin 2) := fun i => plane.symm (vertex d i)
    let S := Finset.univ.image f
    have hS : S.card = m+3 := by
      dsimp [S]
      have hf : Function.Injective f := plane.symm.injective.comp (vertex_injective hd hnd)
      rw [Finset.card_image_of_injective _ hf]
      simp
    refine ⟨S,hS,le_antisymm ?_ (h_upper S hS)⟩
    apply le_csInf (angleValues_nonempty (by omega))
    rintro _ ⟨a,ha,b,hb,c,hc,hab,hbc,hac,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
    rw [← plane_angle]
    simpa [f,d] using vertex_lower hd hnd
      (fun h => hab (congrArg f h)) (fun h => hbc (congrArg f h)) (fun h => hac (congrArg f h))
  · rintro θ ⟨S,hS,rfl⟩
    exact h_upper S hS
  · intro S hS hSopt
    let T := S.image plane
    have hT : T.card = m+3 :=
      (Finset.card_image_of_injective _ plane.injective).trans hS
    have hs := sep_of_smallest S (T := T) (fun _ => Finset.mem_image)
    change smallestAngle S = d at hSopt
    rw [hSopt] at hs
    obtain ⟨c,w,hw,hreg⟩ := regular_complex hT hd hmd hs
    exact regular_plane (fun _ => Finset.mem_image) hw hreg
