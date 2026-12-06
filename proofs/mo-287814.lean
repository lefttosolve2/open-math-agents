import OMAStatements.S_mo_287814

-- Can Davenport's estimate be extended to cubic polynomials with non-zero discriminant?
-- Credit: @apullin.
--
-- The orbit method is motivated by Davenport, A note on binary cubic forms (1961),
-- https://doi.org/10.1112/S0025579300002138, and by Lemma 11 of Kaliada, Götze and Kukso,
-- https://arxiv.org/abs/1307.3983. We prove both counting estimates here, including
-- the case where the reduced form has leading coefficient zero.

namespace Davenport287814

open scoped BigOperators

abbrev V (R : Type) := R × R
abbrev F (R : Type) := R × R × R × R

def addV {R : Type} [Add R] (u v : V R) : V R := (u.1 + v.1, u.2 + v.2)
def sm {R : Type} [Mul R] (t : R) (u : V R) : V R := (t * u.1, t * u.2)
def sf {R : Type} [Mul R] (t : R) (f : F R) : F R :=
  (t * f.1, t * f.2.1, t * f.2.2.1, t * f.2.2.2)
def det {R : Type} [Mul R] [Sub R] (u v : V R) : R := u.1 * v.2 - u.2 * v.1
def lin {R : Type} [Add R] [Mul R] (u v w : V R) : V R :=
  addV (sm w.1 u) (sm w.2 v)
def ev {R : Type} [CommRing R] (f : F R) (w : V R) : R :=
  f.1 * w.1 ^ 3 + f.2.1 * w.1 ^ 2 * w.2 + f.2.2.1 * w.1 * w.2 ^ 2 + f.2.2.2 * w.2 ^ 3

def act {R : Type} [CommRing R] (f : F R) (u v : V R) : F R :=
  (ev f u,
    3 * f.1 * u.1 ^ 2 * v.1 + f.2.1 * (u.1 ^ 2 * v.2 + 2 * u.1 * u.2 * v.1) +
      f.2.2.1 * (u.2 ^ 2 * v.1 + 2 * u.1 * u.2 * v.2) + 3 * f.2.2.2 * u.2 ^ 2 * v.2,
    3 * f.1 * v.1 ^ 2 * u.1 + f.2.1 * (v.1 ^ 2 * u.2 + 2 * v.1 * v.2 * u.1) +
      f.2.2.1 * (v.2 ^ 2 * u.1 + 2 * v.1 * v.2 * u.2) + 3 * f.2.2.2 * v.2 ^ 2 * u.2,
    ev f v)

def discr {R : Type} [CommRing R] (f : F R) : R :=
  f.2.1 ^ 2 * f.2.2.1 ^ 2 - 4 * f.1 * f.2.2.1 ^ 3 - 4 * f.2.1 ^ 3 * f.2.2.2 -
    27 * f.1 ^ 2 * f.2.2.2 ^ 2 + 18 * f.1 * f.2.1 * f.2.2.1 * f.2.2.2

def iv (u : V ℤ) : V ℝ := ((u.1 : ℝ), (u.2 : ℝ))
def iF (f : F ℤ) : F ℝ := ((f.1 : ℝ), (f.2.1 : ℝ), (f.2.2.1 : ℝ), (f.2.2.2 : ℝ))

theorem ev_act {R : Type} [CommRing R] (f : F R) (u v w : V R) :
    ev (act f u v) w = ev f (lin u v w) := by
  simp only [act, ev, lin, addV, sm]
  ring

theorem ev_sf {R : Type} [CommRing R] (f : F R) (t : R) (u : V R) :
    ev (sf t f) u = t * ev f u := by
  simp only [ev, sf]
  ring

theorem form_ext (f g : F ℝ) (h : ∀ v, ev f v = ev g v) : f = g := by
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  have h3 := h (1, 1)
  have h4 := h (1, -1)
  norm_num [ev] at h1 h2 h3 h4
  exact Prod.ext h1 (Prod.ext (by linarith) (Prod.ext (by linarith) h2))

theorem act_comp (f : F ℝ) (u v w z : V ℝ) :
    act (act f u v) w z = act f (lin u v w) (lin u v z) := by
  apply form_ext
  intro i
  simp only [ev_act]
  congr 1
  apply Prod.ext <;> simp only [lin, addV, sm] <;> ring

theorem act_sf (f : F ℝ) (u v : V ℝ) (l : ℝ) : act (sf l f) u v = sf l (act f u v) := by
  apply form_ext
  simp only [ev_act, ev_sf, implies_true]

set_option maxHeartbeats 2000000 in
theorem discr_act {R : Type} [CommRing R] (f : F R) (u v : V R) :
    discr (act f u v) = det u v ^ 6 * discr f := by
  simp only [discr, det, act, ev]
  ring

theorem discr_sf {R : Type} [CommRing R] (f : F R) (l : R) :
    discr (sf l f) = l ^ 4 * discr f := by
  simp only [discr, sf]
  ring

theorem det_lin {R : Type} [CommRing R] (u v w z : V R) :
    det (lin u v w) (lin u v z) = det u v * det w z := by
  simp only [det, lin, addV, sm]
  ring

theorem lin_det {R : Type} [CommRing R] (u v w : V R) :
    lin u v (det w v, det u w) = sm (det u v) w := by
  apply Prod.ext <;> simp only [lin, det, addV, sm] <;> ring

theorem lin_dets {R : Type} [CommRing R] (u v w : V R) :
    (det (lin u v w) v, det u (lin u v w)) = sm (det u v) w := by
  apply Prod.ext <;> simp only [lin, det, addV, sm] <;> ring

theorem sm_one {R : Type} [Monoid R] (u : V R) : sm 1 u = u := by
  rcases u with ⟨x, y⟩
  simp [sm]

@[simp] theorem iv_det (u v : V ℤ) : det (iv u) (iv v) = ((det u v : ℤ) : ℝ) := by
  simp [iv, det]

@[simp] theorem iF_act (f : F ℤ) (u v : V ℤ) : iF (act f u v) = act (iF f) (iv u) (iv v) := by
  simp [iF, iv, act, ev]

@[simp] theorem iF_discr (f : F ℤ) : discr (iF f) = ((discr f : ℤ) : ℝ) := by
  simp [iF, discr]

theorem iF_inj : Function.Injective iF := by
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
  simpa [iF, Prod.mk.injEq] using h

def proto (k : ℝ) : F ℝ := (1, 0, k, 0)

theorem ev_proto (k : ℝ) (u : V ℝ) : ev (proto k) u = u.1 * (u.1 ^ 2 + k * u.2 ^ 2) := by
  simp [ev, proto]
  ring

theorem discr_proto (k : ℝ) : discr (proto k) = -4 * k ^ 3 := by
  simp [discr, proto]


theorem real_root_cubic {a b c d : ℝ} (ha : a ≠ 0) :
    ∃ r : ℝ, a * r ^ 3 + b * r ^ 2 + c * r + d = 0 := by
  let B := b / a
  let C := c / a
  let D := d / a
  let R := |B| + |C| + |D| + 1
  let P := fun x : ℝ => x ^ 3 + B * x ^ 2 + C * x + D
  have hR : 1 ≤ R := by dsimp only [R]; linarith [abs_nonneg B, abs_nonneg C, abs_nonneg D]
  have hR2 : R ≤ R ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ R by linarith)]
  have hlow (x : ℝ) (hx : |x| = R) : |B * x ^ 2 + C * x + D| < R ^ 3 := by
    calc
      _ ≤ |B * x ^ 2 + C * x| + |D| := abs_add_le _ _
      _ ≤ (|B * x ^ 2| + |C * x|) + |D| := add_le_add (abs_add_le _ _) le_rfl
      _ = |B| * R ^ 2 + |C| * R + |D| := by rw [abs_mul, abs_mul, abs_pow, hx]
      _ ≤ (|B| + |C| + |D|) * R ^ 2 := by
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR2 (abs_nonneg _)))
          (by simpa using mul_le_mul_of_nonneg_left (hR.trans hR2) (abs_nonneg D))
      _ < R ^ 3 := by
        rw [show R ^ 3 = R * R ^ 2 by ring]
        apply mul_lt_mul_of_pos_right _ (by positivity)
        dsimp [R]; linarith
  have hneg := abs_lt.mp (hlow (-R) (by rw [abs_neg, abs_of_nonneg (by linarith)]))
  have hpos := abs_lt.mp (hlow R (abs_of_nonneg (by linarith)))
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (P (-R)) (P R) := by
    constructor <;> dsimp only [P] <;> nlinarith [hneg.2, hpos.1]
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hP.continuousOn hz
  refine ⟨r, ?_⟩
  dsimp [P, B, C, D] at hr
  field_simp at hr
  linear_combination hr

/-- A real root, a shear and a dilation give a normal form by a substitution of determinant one. -/
theorem real_normal (f : F ℝ) (ha : f.1 ≠ 0) (hd : discr f ≠ 0) :
    ∃ k l : ℝ, ∃ u v : V ℝ,
      (k = 1 ∨ k = -3) ∧ l ≠ 0 ∧ det u v = 1 ∧ f = sf l (act (proto k) u v) := by
  rcases f with ⟨a,b,c,d⟩
  obtain ⟨r, hr⟩ := real_root_cubic (b := b) (c := c) (d := d) ha
  let B := 3 * a * r + b
  let C := 3 * a * r ^ 2 + 2 * b * r + c
  have hshift : act (a,b,c,d) (1,0) (r,1) = (a,B,C,0) := by
    apply Prod.ext <;> simp only [act, ev, B, C, Prod.mk.injEq] <;> ring_nf at hr ⊢ <;> simp [hr]
  have hd' : C ^ 2 * (B ^ 2 - 4 * a * C) ≠ 0 := by
    have hh := discr_act (a,b,c,d) (1,0) (r,1)
    rw [hshift] at hh
    norm_num [det, discr] at hh
    convert hd using 1
    simp only [discr]
    rw [← hh]
    ring
  have hC : C ≠ 0 := by intro h; simp [h] at hd'
  let K := a - B ^ 2 / (4 * C)
  have hK : K ≠ 0 := by
    intro h
    apply hd'
    have he : K * (4 * C) = 4 * a * C - B ^ 2 := by
      dsimp [K]; field_simp <;> ring
    rw [h, zero_mul] at he
    rw [show B ^ 2 - 4 * a * C = 0 by linarith, mul_zero]
  have hk' : ∃ k : ℝ, (k = 1 ∨ k = -3) ∧ 0 < k * K / C := by
    have hn : K / C ≠ 0 := div_ne_zero hK hC
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨-3, Or.inr rfl, by rw [mul_div_assoc]; linarith⟩
    · exact ⟨1, Or.inl rfl, by simpa⟩
  obtain ⟨k, hk, hp⟩ := hk'
  let beta := Real.sqrt (k * K / C)⁻¹
  let t := Real.sqrt beta
  have hb : 0 < beta := Real.sqrt_pos.2 (inv_pos.2 hp)
  have ht : 0 < t := Real.sqrt_pos.2 hb
  have hb2 : beta ^ 2 = (k * K / C)⁻¹ := Real.sq_sqrt (inv_nonneg.2 hp.le)
  have ht2 : t ^ 2 = beta := Real.sq_sqrt hb.le
  let u : V ℝ := (1 / t, (beta * (B / (2*C))) / t)
  let v : V ℝ := (-r / t, (beta * (1 - r * (B / (2*C)))) / t)
  have hdet : det u v = 1 := by
    simp only [det, u, v]
    calc
      _ = beta / t^2 := by field_simp <;> ring
      _ = 1 := by rw [ht2, div_self hb.ne']
  refine ⟨k, K * t ^ 3, u, v, hk, mul_ne_zero hK (pow_ne_zero _ ht.ne'), hdet, ?_⟩
  apply form_ext
  rintro ⟨x,y⟩
  have hfirst : (lin u v (x,y)).1 = (x-r*y)/t := by
    simp only [lin, addV, sm, u, v]
    ring
  have hsecond : (lin u v (x,y)).2 = beta * (y + B / (2 * C) * (x-r*y)) / t := by
    simp only [lin, addV, sm, u, v]
    ring
  have hk0 : k ≠ 0 := by rcases hk with h | h <;> norm_num [h]
  have he : K * k * beta ^ 2 = C := by
    rw [hb2, inv_div]
    field_simp
  simp only [ev_sf, ev_act, ev_proto, hfirst, hsecond]
  have horig : ev (a,b,c,d) (x,y) = a * (x-r*y)^3 + B * (x-r*y)^2 * y + C * (x-r*y) * y^2 := by
    dsimp [ev, B, C]
    linear_combination y^3 * hr
  rw [horig]
  symm
  calc
    _ = K * (x-r*y)^3 + (K*k*beta^2) * (x-r*y) * (y + B / (2*C) * (x-r*y))^2 := by
      field_simp <;> ring
    _ = _ := by
      rw [he]
      dsimp [K]
      field_simp <;> ring


def qs (u : V ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2
def dot (u v : V ℝ) : ℝ := u.1 * v.1 + u.2 * v.2
def perp (u : V ℝ) : V ℝ := (-u.2, u.1)

theorem qs_nn (u : V ℝ) : 0 ≤ qs u := by unfold qs; positivity

theorem qs_pos {u : V ℝ} (h : u ≠ (0,0)) : 0 < qs u := by
  rcases u with ⟨x,y⟩
  change 0 < x ^ 2 + y ^ 2
  by_contra! hn
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact h (by simp [hx, hy])

theorem qs_sm (u : V ℝ) (t : ℝ) : qs (sm t u) = t ^ 2 * qs u := by
  simp only [qs, sm]; ring

theorem lagrange (u v : V ℝ) : dot u v ^ 2 + det u v ^ 2 = qs u * qs v := by
  simp only [dot, det, qs]; ring

theorem abs_dot_le {u v : V ℝ} (h : qs v ≤ qs u) : |dot u v| ≤ qs u := by
  apply (sq_le_sq₀ (abs_nonneg _) (qs_nn _)).1
  rw [sq_abs]
  calc
    dot u v ^ 2 ≤ qs u * qs v := by nlinarith only [lagrange u v, sq_nonneg (det u v)]
    _ ≤ qs u ^ 2 := by simpa [pow_two] using mul_le_mul_of_nonneg_left h (qs_nn _)

theorem vec_decomp (u v : V ℝ) (h : 0 < qs u) :
    v = lin u (perp u) (dot u v / qs u, det u v / qs u) := by
  apply Prod.ext <;> simp only [lin, sm, addV, perp, dot, det, qs] <;>
    field_simp [show u.1 ^ 2 + u.2 ^ 2 ≠ 0 from h.ne'] <;> ring

theorem lin_inj {R : Type} [CommRing R] {u v : V R} (h : det u v = 1) :
    Function.Injective (lin u v) := by
  intro i j hij
  rw [← sm_one i, ← sm_one j, ← h, ← lin_dets, ← lin_dets, hij]

theorem iv_inj : Function.Injective iv := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [iv, Prod.mk.injEq] using h

theorem lin_zero {R : Type} [CommRing R] (u v : V R) : lin u v (0,0) = (0,0) := by
  simp [lin, addV, sm]

theorem lin_iv_zero (u v : V ℝ) : lin u v (iv (0,0)) = (0,0) := by
  simpa [iv] using lin_zero u v

theorem abs_sub_bound (a b : ℝ) : |a-b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

/-- Choose a shortest lattice vector and shear its companion to reduce their scalar product. -/
theorem reduced_basis (u v : V ℝ) (hd : det u v = 1) :
    ∃ i j : V ℤ, det i j = 1 ∧
      let x := lin u v (iv i)
      let y := lin u v (iv j)
      0 < qs x ∧ qs x ≤ 2 ∧ |dot x y| ≤ qs x / 2 := by
  classical
  let w := fun i : V ℤ => lin u v (iv i)
  have hw0 : w (0,0) = (0,0) := lin_iv_zero u v
  have hwI : Function.Injective w := (lin_inj hd).comp iv_inj
  have hwp (i : V ℤ) (hi : i ≠ (0,0)) : 0 < qs (w i) :=
    qs_pos (fun e => hi (hwI (e.trans hw0.symm)))
  let B : ℝ := (1 + |u.1| + |u.2| + |v.1| + |v.2|) * (1 + qs u)
  let box : Finset (V ℤ) := Finset.Icc (-⌈B⌉) ⌈B⌉ ×ˢ Finset.Icc (-⌈B⌉) ⌈B⌉
  have hb (i : V ℤ) (h : qs (w i) ≤ qs u) : i ∈ box := by
    have xB : |(w i).1| ≤ 1 + qs u := by
      nlinarith only [h, sq_abs (w i).1, sq_nonneg (|(w i).1| - 1), sq_nonneg (w i).2,
        show qs (w i) = (w i).1 ^ 2 + (w i).2 ^ 2 from rfl]
    have yB : |(w i).2| ≤ 1 + qs u := by
      nlinarith only [h, sq_abs (w i).2, sq_nonneg (|(w i).2| - 1), sq_nonneg (w i).1,
        show qs (w i) = (w i).1 ^ 2 + (w i).2 ^ 2 from rfl]
    have he : (det (w i) v, det u (w i)) = iv i := by
      change _ = _
      rw [show w i = lin u v (iv i) from rfl, lin_dets, hd, sm_one]
    have h1 : |(i.1 : ℝ)| ≤ B := by
      rw [← show (det (w i) v, det u (w i)).1 = (i.1 : ℝ) from congrArg Prod.fst he]
      change |(w i).1 * v.2 - (w i).2 * v.1| ≤ B
      calc
        _ ≤ |(w i).1 * v.2| + |(w i).2 * v.1| := abs_sub_bound _ _
        _ ≤ (1 + qs u) * |v.2| + (1 + qs u) * |v.1| := by rw [abs_mul, abs_mul]; gcongr
        _ ≤ B := by
          unfold B
          rw [← mul_add, mul_comm (1 + qs u)]
          exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg u.1, abs_nonneg u.2])
            (by linarith [qs_nn u])
    have h2 : |(i.2 : ℝ)| ≤ B := by
      rw [← show (det (w i) v, det u (w i)).2 = (i.2 : ℝ) from congrArg Prod.snd he]
      change |u.1 * (w i).2 - u.2 * (w i).1| ≤ B
      calc
        _ ≤ |u.1 * (w i).2| + |u.2 * (w i).1| := abs_sub_bound _ _
        _ ≤ |u.1| * (1 + qs u) + |u.2| * (1 + qs u) := by rw [abs_mul, abs_mul]; gcongr
        _ ≤ B := by
          unfold B
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg v.1, abs_nonneg v.2])
            (by linarith [qs_nn u])
    change i ∈ _ ×ˢ _
    simp only [Finset.mem_product, Finset.mem_Icc]
    have hceil := Int.le_ceil B
    constructor
    · exact_mod_cast abs_le.mp (h1.trans hceil)
    · exact_mod_cast abs_le.mp (h2.trans hceil)
  let s := box.filter (fun i => i ≠ (0,0))
  have w10 : w (1,0) = u := by rcases u with ⟨a,b⟩; simp [w, iv, lin, sm, addV]
  have s0 : (1,0) ∈ s := Finset.mem_filter.mpr ⟨hb _ (by rw [w10]), by decide⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun i => qs (w i)) ⟨_,s0⟩
  have hi0 : i ≠ (0,0) := (Finset.mem_filter.mp hi).2
  have hmin' (j : V ℤ) (hj : j ≠ (0,0)) : qs (w i) ≤ qs (w j) := by
    by_cases hj' : qs (w j) ≤ qs u
    · exact hmin j (Finset.mem_filter.mpr ⟨hb _ hj', hj⟩)
    · exact (hmin _ s0).trans (by rw [w10]; exact le_of_not_ge hj')
  have hiG : i.1.gcd i.2 = 1 := by
    let g := i.1.gcd i.2
    have hg : g ≠ 0 := fun h => hi0 (Prod.ext (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2)
    by_contra he
    have h₂ : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
    obtain ⟨a, ha⟩ := Int.gcd_dvd_left i.1 i.2
    obtain ⟨b, hb'⟩ := Int.gcd_dvd_right i.1 i.2
    let j : V ℤ := (a,b)
    have hij : i = sm (g : ℤ) j := Prod.ext ha hb'
    have hj0 : j ≠ (0,0) := by intro h; apply hi0; rw [hij,h]; simp [sm]
    have hwij : w i = sm (g : ℝ) (w j) := by
      rw [hij]
      apply Prod.ext <;> simp [w, iv, lin, addV, sm, j] <;> ring
    have hp : 1 < (g : ℝ) ^ 2 := by nlinarith [sq_nonneg ((g : ℝ) - 1)]
    have hm := hmin' _ hj0
    rw [hwij, qs_sm] at hm
    nlinarith only [hm, mul_pos (sub_pos.mpr hp) (hwp _ hj0)]
  let j0 : V ℤ := (-Int.gcdB i.1 i.2, Int.gcdA i.1 i.2)
  have hd0 : det i j0 = 1 := by
    have hh := Int.gcd_eq_gcd_ab i.1 i.2
    rw [hiG] at hh
    dsimp [det, j0]
    linear_combination -hh
  let x := w i
  let y0 := w j0
  have hx : 0 < qs x := hwp _ hi0
  let n : ℤ := ⌊dot x y0 / qs x + 1 / 2⌋
  let j := addV j0 (sm (-n) i)
  have hdj : det i j = 1 := by
    calc
      _ = det i j0 := by simp only [det, addV, sm, j]; ring
      _ = _ := hd0
  let y := w j
  have hy0 : y = addV y0 (sm (-(n : ℝ)) x) := by
    apply Prod.ext <;> simp [y, x, y0, w, iv, lin, addV, sm, j] <;> ring
  have hdot0 : dot x y / qs x = dot x y0 / qs x - (n : ℝ) := by
    rw [hy0]
    simp only [dot, addV, sm, qs]
    field_simp [show x.1 ^ 2 + x.2 ^ 2 ≠ 0 from hx.ne'] <;> ring
  have hdot : |dot x y| ≤ qs x / 2 := by
    have hh := Int.floor_eq_iff.mp (show ⌊dot x y0 / qs x + 1 / 2⌋ = n from rfl)
    have hsmall : |dot x y / qs x| ≤ 1/2 := by
      rw [hdot0, abs_le]
      constructor <;> linarith only [hh.1,hh.2]
    exact (div_le_iff₀ hx).mp (by simpa [abs_div, abs_of_pos hx] using hsmall) |>.trans_eq (by ring)
  have hdet : det x y = 1 := by
    change det (lin u v (iv i)) (lin u v (iv j)) = 1
    simp [det_lin, hd, hdj]
  have hq : qs x ≤ 2 := by
    have hj : j ≠ (0,0) := by intro h; simp [h, det] at hdj
    have hxy := hmin' _ hj
    change qs x ≤ qs y at hxy
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ qs x / 2)).2 hdot
    rw [sq_abs] at hsq
    have he := lagrange x y
    rw [hdet] at he
    nlinarith only [mul_le_mul_of_nonneg_left hxy hx.le, hsq, he, sq_nonneg (qs x - 1)]
  exact ⟨i,j,hdj,hx,hq,hdot⟩


def ht (A : ℝ) (f : F ℝ) : Prop := |f.1| ≤ A ∧ |f.2.1| ≤ A ∧ |f.2.2.1| ≤ A ∧ |f.2.2.2| ≤ A

theorem absmul {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem absadd {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x+y| ≤ A+B :=
  (abs_add_le _ _).trans (add_le_add hx hy)

theorem abspow {x A : ℝ} (h : |x| ≤ A) (n : ℕ) : |x^n| ≤ A^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h n

theorem abssq {x A : ℝ} (h : |x| ≤ A) : x^2 ≤ A^2 := by simpa [abs_pow, sq_abs] using abspow h 2

theorem proto_rot (k : ℝ) (u : V ℝ) (hk : k = 1 ∨ k = -3) :
    let z := act (proto k) u (perp u)
    z.1^2 + z.2.2.2^2 = (qs u)^3 ∧ z.2.1 = k*z.2.2.2 ∧ z.2.2.1 = k*z.1 := by
  rcases hk with rfl | rfl <;>
    simp only [act, proto, ev, qs, perp] <;> refine ⟨?_,?_,?_⟩ <;> ring

theorem dilate_shear (z : F ℝ) (l r e : ℝ) (hr : r ≠ 0) :
    sf l (act z (r,0) (e/r,1/r)) =
      (l*r^3*z.1, l*r*(z.2.1+3*z.1*e), l/r*(z.2.2.1+2*z.2.1*e+3*z.1*e^2),
        l/r^3*(z.2.2.2+z.2.2.1*e+z.2.1*e^2+z.1*e^3)) := by
  simp only [sf, act, ev, Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-- The reduced coefficient box has one extra constraint: the product of the outer
coefficients is close to the product of the inner coefficients divided by k squared. -/
theorem reduced_real (k l : ℝ) (u v : V ℝ) (hk : k = 1 ∨ k = -3) (hd : det u v = 1)
    (hq : 0 < qs u) (hQ : qs u ≤ 2) (he : |dot u v| ≤ qs u / 2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 2 ∧
      let f := sf l (act (proto k) u v)
      |f.1| ≤ |l| * r^3 ∧ |f.2.1| ≤ 6*|l| * r ∧ |f.2.2.1| ≤ 12*|l| / r ∧
        |f.2.2.2| ≤ 8*|l| / r^3 ∧ |f.1*f.2.2.2 - (k^2)⁻¹*f.2.1*f.2.2.1| ≤ 56*|l| ^ 2*r^2 := by
  let r := Real.sqrt (qs u)
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hrq : r ^ 2 = qs u := Real.sq_sqrt hq.le
  have hr2 : r ≤ 2 := by nlinarith only [hrq, hQ, sq_nonneg (r-1)]
  refine ⟨r,hr,hr2,?_⟩
  let p := sm r⁻¹ u
  have hp : qs p = 1 := by
    rw [qs_sm, ← hrq]; field_simp
  let e := dot u v
  have he2 : |e| ≤ r^2/2 := by rw [hrq]; exact he
  have he1 : |e| ≤ 1 := he.trans (by linarith)
  have hu : lin p (perp p) (r,0) = u := by
    apply Prod.ext <;> simp [lin, addV, sm, p, hr.ne']
  have hv : lin p (perp p) (e/r,1/r) = v := by
    calc
      _ = lin u (perp u) (dot u v / qs u, det u v / qs u) := by
        rw [← hrq, hd]
        apply Prod.ext <;> simp only [lin, addV, sm, perp, p, e] <;> field_simp <;> ring
      _ = v := (vec_decomp u v hq).symm
  let z := act (proto k) p (perp p)
  let A := z.1
  let B := z.2.1
  let C := z.2.2.1
  let D := z.2.2.2
  let K := (k^2)⁻¹
  have hz := proto_rot k p hk
  change A^2 + D^2 = (qs p)^3 ∧ B=k*D ∧ C=k*A at hz
  rw [hp, one_pow] at hz
  have ha : |A| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).1
    rw [sq_abs]
    nlinarith only [hz.1, sq_nonneg D]
  have hd' : |D| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).1
    rw [sq_abs]
    nlinarith only [hz.1, sq_nonneg A]
  have hk3 : |k| ≤ 3 := by rcases hk with rfl | rfl <;> norm_num
  have hb : |B| ≤ 3 := by rw [hz.2.1]; simpa using absmul hk3 hd'
  have hc : |C| ≤ 3 := by rw [hz.2.2]; simpa using absmul hk3 ha
  have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
  have hK : |K| ≤ 1 := by rcases hk with rfl | rfl <;> norm_num [K]
  have hK3 : |1-3*K| ≤ 2 := by rcases hk with rfl | rfl <;> norm_num [K]
  have hK9 : |1-9*K| ≤ 8 := by rcases hk with rfl | rfl <;> norm_num [K]
  have heSq : |e^2| ≤ 1 := by simpa using abspow he1 2
  have heCu : |e^3| ≤ 1 := by simpa using abspow he1 3
  have hres : sf l (act (proto k) u v) =
      (l*r^3*A, l*r*(B+3*A*e), l/r*(C+2*B*e+3*A*e^2), l/r^3*(D+C*e+B*e^2+A*e^3)) := by
    rw [← hu, ← hv, ← act_comp]
    exact dilate_shear z l r e hr.ne'
  dsimp only
  rw [hres]
  change |l*r^3*A| ≤ |l| * r^3 ∧ |l*r*(B+3*A*e)| ≤ 6*|l| * r ∧
    |l/r*(C+2*B*e+3*A*e^2)| ≤ 12*|l| / r ∧
    |l/r^3*(D+C*e+B*e^2+A*e^3)| ≤ 8*|l| / r^3 ∧ _
  have hrabs : |r| = r := abs_of_pos hr
  have ha0 : |l*r^3*A| ≤ |l| * r^3 := by
    calc
      _ ≤ |l*r^3| * 1 := absmul le_rfl ha
      _ = _ := by rw [abs_mul, abs_pow, hrabs, mul_one]
  have hb0 : |B+3*A*e| ≤ 6 := by
    have h3 : |(3:ℝ)| ≤ 3 := by norm_num
    convert absadd hb (absmul (absmul h3 ha) he1) using 1 <;> norm_num
  have hc0 : |C+2*B*e+3*A*e^2| ≤ 12 := by
    have h2 : |(2:ℝ)| ≤ 2 := by norm_num
    have h3 : |(3:ℝ)| ≤ 3 := by norm_num
    convert absadd (absadd hc (absmul (absmul h2 hb) he1)) (absmul (absmul h3 ha) heSq) using 1 <;> norm_num
  have hd0 : |D+C*e+B*e^2+A*e^3| ≤ 8 := by
    convert absadd (absadd (absadd hd' (absmul hc he1)) (absmul hb heSq)) (absmul ha heCu) using 1 <;> norm_num
  refine ⟨ha0,?_,?_,?_,?_⟩
  · simpa [abs_mul, hrabs, mul_assoc, mul_comm, mul_left_comm] using absmul (le_refl |l*r|) hb0
  · calc
      _ ≤ |l/r| * 12 := absmul le_rfl hc0
      _ = _ := by rw [abs_div, hrabs]; ring
  · calc
      _ ≤ |l/r^3| * 8 := absmul le_rfl hd0
      _ = _ := by rw [abs_div, abs_pow, hrabs]; ring
  have hzero : A*D - K*B*C = 0 := by
    rw [hz.2.1, hz.2.2]
    dsimp only [K]
    field_simp <;> ring
  have hpoly : (l*r^3*A)*(l/r^3*(D+C*e+B*e^2+A*e^3)) -
      K*(l*r*(B+3*A*e))*(l/r*(C+2*B*e+3*A*e^2)) =
      l^2*e*((1-3*K)*A*C - 2*K*B^2 + (1-9*K)*A*B*e + (1-9*K)*A^2*e^2) := by
    field_simp
    linear_combination l^2*hzero
  change |(l*r^3*A)*(l/r^3*(D+C*e+B*e^2+A*e^3))-K*(l*r*(B+3*A*e))*(l/r*(C+2*B*e+3*A*e^2))| ≤ _
  rw [hpoly]
  have H₁ := absmul (absmul hK3 ha) hc
  have H₂ := absmul (absmul (show |(2:ℝ)| ≤ 2 by norm_num) hK) (abspow hb 2)
  have H₃ := absmul (absmul (absmul hK9 ha) hb) he1
  have H₄ := absmul (absmul hK9 (abspow ha 2)) heSq
  have H : |(1-3*K)*A*C - 2*K*B^2 + (1-9*K)*A*B*e + (1-9*K)*A^2*e^2| ≤ 56 := by
    exact (absadd (absadd ((abs_sub_bound _ _).trans (add_le_add H₁ H₂)) H₃) H₄).trans (by norm_num)
  calc
    _ ≤ |l^2| * (r^2/2) * 56 := absmul (absmul le_rfl he2) H
    _ ≤ _ := by rw [abs_pow]; nlinarith only [mul_nonneg (sq_nonneg |l|) (sq_nonneg r)]


theorem card_by_fibers {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β) (f : α → β)
    (ht : ∀ a ∈ s, f a ∈ t) (R : ℝ)
    (h : ∀ b ∈ t, ((s.filter (fun a => f a = b)).card : ℝ) ≤ R) :
    (s.card : ℝ) ≤ (t.card : ℝ) * R := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (by simpa [Set.MapsTo] using ht), Nat.cast_sum]
  exact (Finset.sum_le_sum h).trans_eq (by simp [nsmul_eq_mul])

theorem card_interval_diameter {s : Finset ℤ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ s, ∀ b ∈ s, |(a : ℝ) - (b : ℝ)| ≤ D) : (s.card : ℝ) ≤ D+1 := by
  classical
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have hab : a ≤ b := s.min'_le _ (s.max'_mem hs)
    have hcard : s.card ≤ (Finset.Icc a b).card := Finset.card_le_card (fun x hx =>
      Finset.mem_Icc.mpr ⟨s.min'_le _ hx, s.le_max' _ hx⟩)
    have hcast : ((Finset.Icc a b).card : ℝ) = (b : ℝ)+1-(a : ℝ) := by
      rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ b+1-a)]
      push_cast
      rfl
    have hd := h b (s.max'_mem hs) a (s.min'_mem hs)
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))] at hd
    exact (Nat.cast_le.mpr hcard).trans (by rw [hcast]; linarith)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, show 0 ≤ D+1 by linarith]

theorem card_int_image_box {α : Type} (s : Finset α) (f : α → ℤ) {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ a ∈ s, |(f a : ℝ)| ≤ A) :
    ((s.image f).card : ℝ) ≤ 2*A+1 := by
  apply card_interval_diameter (by positivity)
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  exact (abs_sub_bound _ _).trans (by linarith [h i hi, h j hj])

theorem floor_same {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a-b| < 1 := by
  have h1 := Int.floor_le a
  have h2 := Int.floor_le b
  have h3 := Int.lt_floor_add_one a
  have h4 := Int.lt_floor_add_one b
  rw [h] at h1 h3
  exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

theorem card_rectangle_half {α : Type} (s : Finset α) (p : α → V ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hnz : ∀ i ∈ s, p i ≠ (0,0))
    (hc : ∀ i ∈ s, |(p i).1| ≤ A ∧ A * |(p i).2| ≤ B * |(p i).1|)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((0 ≤ (p i).1) ↔ (0 ≤ (p j).1)) →
      1 ≤ |det (p i) (p j)|) : (s.card : ℝ) ≤ 4*A*B+4 := by
  classical
  let f := fun i => A^2 * (p i).2 / (p i).1
  let g := fun i => (decide (0 ≤ (p i).1), ⌊f i⌋)
  have hx (i) (hi : i ∈ s) : (p i).1 ≠ 0 := by
    intro he
    have hh := (hc i hi).2
    rw [he, abs_zero, mul_zero] at hh
    have hy : (p i).2 = 0 := by
      have h := nonpos_of_mul_nonpos_right hh hA
      exact abs_eq_zero.mp ((abs_nonneg _).antisymm' h)
    exact hnz i hi (Prod.ext he hy)
  have hgf (i) (hi : i ∈ s) : |f i| ≤ A*B := by
    rw [show f i = A * (A * (p i).2) / (p i).1 by dsimp [f]; ring,
      abs_div, abs_mul, abs_mul, abs_of_pos hA]
    apply (div_le_iff₀ (abs_pos.mpr (hx i hi))).2
    nlinarith only [mul_le_mul_of_nonneg_left (hc i hi).2 hA.le]
  let t : Finset (Bool × ℤ) := Finset.univ ×ˢ Finset.Icc ⌊-(A*B)⌋ ⌊A*B⌋
  have hmaps : ∀ i ∈ s, g i ∈ t := by
    intro i hi
    have hh := abs_le.mp (hgf i hi)
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr
      ⟨Int.floor_mono hh.1, Int.floor_mono hh.2⟩⟩
  have hinj : Set.InjOn g ↑s := by
    intro i hi j hj he
    by_contra hne
    have hsign : (0 ≤ (p i).1) ↔ (0 ≤ (p j).1) := by
      have h := congrArg Prod.fst he
      change decide (0 ≤ (p i).1) = decide (0 ≤ (p j).1) at h
      simpa [Bool.decide_iff] using h
    have ht := floor_same (congrArg Prod.snd he)
    have hdet : (p i).1 * (p j).1 * (f j-f i) = A^2 * det (p i) (p j) := by
      dsimp [f, det]
      field_simp [hx i hi, hx j hj] <;> ring
    have hh := calc
      A^2 * |det (p i) (p j)| = |A^2 * det (p i) (p j)| := by rw [abs_mul, abs_of_nonneg (sq_nonneg A)]
      _ = |(p i).1 * (p j).1 * (f j-f i)| := by rw [hdet]
      _ ≤ A*A * |f j-f i| := absmul (absmul (hc i hi).1 (hc j hj).1) le_rfl
      _ < A^2 := by
        rw [abs_sub_comm _ _, pow_two]
        simpa using mul_lt_mul_of_pos_left ht (mul_pos hA hA)
    have h := hs i hi j hj hne hsign
    nlinarith only [hh, mul_le_mul_of_nonneg_left h (sq_nonneg A)]
  have hI : ((Finset.Icc ⌊-(A*B)⌋ ⌊A*B⌋).card : ℝ) ≤ 2*A*B+2 := by
    apply (card_interval_diameter (D := 2*A*B+1) (by positivity) ?_).trans_eq (by ring)
    intro a ha b hb
    have h1 := Int.lt_floor_add_one (-(A*B))
    have h2 := Int.floor_le (A*B)
    have hA1 := Finset.mem_Icc.mp ha
    have hB1 := Finset.mem_Icc.mp hb
    have h₁ : (⌊-(A*B)⌋ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hA1.1
    have h₂ : (a : ℝ) ≤ (⌊A*B⌋ : ℝ) := by exact_mod_cast hA1.2
    have h₃ : (⌊-(A*B)⌋ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hB1.1
    have h₄ : (b : ℝ) ≤ (⌊A*B⌋ : ℝ) := by exact_mod_cast hB1.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hC := Finset.card_le_card_of_injOn g hmaps hinj
  have hCt : (s.card : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast hC
  unfold t at hCt
  rw [Finset.card_product, Nat.cast_mul, Finset.card_univ, Fintype.card_bool] at hCt
  norm_num only [Nat.cast_ofNat] at hCt
  linarith

/-- The determinant condition separates projective slopes, so primitive vectors in a
rectangle can be counted in terms of its area, uniformly in the shape of the lattice. -/
theorem card_rectangle {α : Type} (s : Finset α) (p : α → V ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hnz : ∀ i ∈ s, p i ≠ (0,0))
    (hc : ∀ i ∈ s, |(p i).1| ≤ A ∧ |(p i).2| ≤ B)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |det (p i) (p j)| ∨ p i = sm (-1) (p j)) :
    (s.card : ℝ) ≤ 8*A*B+8 := by
  classical
  let Q := fun i => A*|(p i).2| ≤ B*|(p i).1|
  let s₁ := s.filter Q
  let s₂ := s.filter (fun i => ¬ Q i)
  have exclude {x : ℝ} (hx : x ≠ 0) (hsg : (0 ≤ -x) ↔ 0 ≤ x) : False := by
    rcases lt_or_gt_of_ne hx with hh | hh
    · exact hh.not_ge (hsg.mp (by linarith))
    · linarith only [hh, hsg.mpr hh.le]
  have ha := card_rectangle_half s₁ p hA hB
    (fun i hi => hnz i (Finset.mem_filter.mp hi).1)
    (fun i hi => ⟨(hc i (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2⟩) ?_
  have hb := card_rectangle_half s₂ (fun i => ((p i).2, (p i).1)) hB hA ?_ ?_ ?_
  · have hcard := Finset.card_filter_add_card_filter_not (s := s) Q
    rw [← hcard, Nat.cast_add]
    linarith
  · intro i hi h
    apply hnz i (Finset.mem_filter.mp hi).1
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro i hi
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    exact ⟨(hc i hi).2, le_of_not_ge hi'⟩
  · intro i hi j hj hij hsg
    rcases hs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij with h | h
    · change 1 ≤ |(p i).2 * (p j).1 - (p i).1 * (p j).2|
      simpa [det, abs_sub_comm] using h
    · exfalso
      have hn := (Finset.mem_filter.mp hj).2
      have hy : (p j).2 ≠ 0 := by
        intro he
        apply hn
        simp only [Q, he, abs_zero, mul_zero]
        positivity
      have he := congrArg Prod.snd h
      simp only [sm, neg_mul, one_mul] at he
      exact exclude hy (by simpa [he] using hsg)
  · intro i hi j hj hij hsg
    rcases hs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij with h | h
    · exact h
    · exfalso
      have hn := (Finset.mem_filter.mp hj).2
      have hx : (p j).1 ≠ 0 := by
        intro hz
        have hh : A * |(p j).2| ≤ 0 := by simpa [Q,hz] using hn
        have hzero : (p j).2 = 0 := abs_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh hA) (abs_nonneg _))
        exact hnz j (Finset.mem_filter.mp hj).1 (Prod.ext hz hzero)
      have he : (p i).1 = -(p j).1 := by simpa [sm] using congrArg Prod.fst h
      exact exclude hx (by simpa [he] using hsg)


theorem det_swap {R : Type} [CommRing R] (i j : V R) : det j i = -det i j := by
  unfold det; ring

theorem iv_sm (a : ℤ) (i : V ℤ) : iv (sm a i) = sm (a : ℝ) (iv i) := by
  apply Prod.ext <;> simp [iv, sm]

theorem iv_add (i j : V ℤ) : iv (addV i j) = addV (iv i) (iv j) := by
  apply Prod.ext <;> simp [iv, addV]

theorem lin_sm {R : Type} [CommRing R] (u v i : V R) (a : R) :
    lin u v (sm a i) = sm a (lin u v i) := by
  apply Prod.ext <;> simp only [lin, sm, addV] <;> ring

theorem lin_add {R : Type} [CommRing R] (u v i j : V R) :
    lin u v (addV i j) = addV (lin u v i) (lin u v j) := by
  apply Prod.ext <;> simp only [lin, sm, addV] <;> ring

theorem det_sm_left {R : Type} [CommRing R] (i j : V R) (a : R) :
    det (sm a i) j = a * det i j := by simp only [det, sm]; ring

theorem det_self {R : Type} [CommRing R] (i : V R) : det i i = 0 := by simp [det, mul_comm]

def primitive (i : V ℤ) : Prop := ∃ j : V ℤ, det i j = 1

theorem prim_sign {i j : V ℤ} {e : ℤ} (he : e=1 ∨ e= -1) (h : det i j = e) : primitive i := by
  rcases he with rfl | rfl
  · exact ⟨j,h⟩
  · refine ⟨sm (-1) j,?_⟩
    rw [det_swap (sm (-1) j) i, det_sm_left, det_swap i j, h]
    norm_num

theorem primitive_ne_zero {i : V ℤ} (h : primitive i) : i ≠ (0,0) := by
  rintro rfl
  obtain ⟨j,hj⟩ := h
  simp [det] at hj

theorem primitive_parallel {i j : V ℤ} (hi : primitive i) (hj : primitive j)
    (hne : i ≠ j) (h : det i j = 0) : j = sm (-1) i := by
  obtain ⟨v,hv⟩ := hi
  obtain ⟨w,hw⟩ := hj
  have hh := lin_det i v j
  rw [h,hv,sm_one] at hh
  have hji : j = sm (det j v) i := by
    exact hh.symm.trans (by simp [lin, addV, sm])
  rw [hji, det_sm_left] at hw
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hw with hh | hh
  · exact False.elim (hne (by simpa [hh.1, sm_one] using hji.symm))
  · rwa [hh.1] at hji

theorem companion_delta {i j j' : V ℤ} {e : ℤ} (he : e=1 ∨ e= -1)
    (h : det i j = e) (h' : det i j' = e) : ∃ n : ℤ, j' = addV j (sm n i) := by
  have hh := lin_det i j j'
  rw [h,h'] at hh
  refine ⟨e * det j' j, ?_⟩
  rcases he with rfl | rfl <;> apply Prod.ext
  all_goals first
    | have h₁ := congrArg Prod.fst hh
      simp only [lin, sm, addV, one_mul, neg_mul] at h₁ ⊢
      linarith only [h₁]
    | have h₁ := congrArg Prod.snd hh
      simp only [lin, sm, addV, one_mul, neg_mul] at h₁ ⊢
      linarith only [h₁]

theorem orbit_radius (k T : ℝ) (u v : V ℝ) (hk : k=1 ∨ k= -3) (hT : 1 ≤ T)
    (hd : |det u v| = 1) (hdom : qs v ≤ qs u) (hh : ht T (act (proto k) u v)) :
    |u.1| ≤ 5*T ∧ |u.2| ≤ 5*T := by
  let z := act (proto k) u (perp u)
  let A := z.1
  let B := z.2.1
  let D := z.2.2.2
  let b := (act (proto k) u v).2.1
  have hz := proto_rot k u hk
  change A^2+D^2=(qs u)^3 ∧ B=k*D ∧ _ at hz
  have hA : |A| ≤ T := hh.1
  have hb : |b| ≤ T := hh.2.1
  have hB : |B| ≤ 4*T*qs u := by
    have he : qs u * b - 3*dot u v*A = det u v*B := by
      simp only [A,b,B,z,act,ev,proto,perp,qs,dot,det]
      ring
    have h1 := absmul (show |qs u| ≤ qs u by rw [abs_of_nonneg (qs_nn _)]) hb
    have h2 := absmul (absmul (show |(3:ℝ)|≤3 by norm_num) (abs_dot_le hdom)) hA
    have h3 : |det u v * B| ≤ qs u * T + 3 * qs u * T := by
      rw [← he]
      exact (abs_sub_bound _ _).trans (add_le_add h1 h2)
    rw [abs_mul,hd,one_mul] at h3
    linarith only [h3]
  have hD : |D| ≤ 4*T*qs u := by
    have hk' : 1 ≤ |k| := by rcases hk with rfl | rfl <;> norm_num
    have he := mul_le_mul_of_nonneg_right hk' (abs_nonneg D)
    rw [hz.2.1,abs_mul] at hB
    simp only [one_mul] at he
    exact he.trans hB
  have hq : qs u ≤ 17*T^2 := by
    by_cases h : 1 ≤ qs u
    · have hsq : 1 ≤ (qs u)^2 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2
      have hprod : (qs u)^3 ≤ 17*T^2*(qs u)^2 := by
        nlinarith only [hz.1,abssq hA,abssq hD,mul_le_mul_of_nonneg_left hsq (sq_nonneg T)]
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (qs u)^2)
      exact (show qs u*(qs u)^2 ≤ _ by convert hprod using 1 <;> ring)
    · nlinarith only [h,hT,sq_nonneg (T-1)]
  have htp : 0 ≤ 5*T := by positivity
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) htp).1
    rw [sq_abs]
    nlinarith only [hq, show qs u = u.1^2+u.2^2 from rfl,sq_nonneg u.2,sq_nonneg T]
  · apply (sq_le_sq₀ (abs_nonneg _) htp).1
    rw [sq_abs]
    nlinarith only [hq, show qs u = u.1^2+u.2^2 from rfl,sq_nonneg u.1,sq_nonneg T]

theorem orbit_strips (k T : ℝ) (u : V ℝ) (hk : k = 1 ∨ k = -3) (hT : 0 < T)
    (hu : T ≤ qs u) (hh : |ev (proto k) u| ≤ T) :
    |u.1| ≤ 2 ∨ |u.1 + Real.sqrt 3 * u.2| ≤ 2 ∨ |u.1 - Real.sqrt 3 * u.2| ≤ 2 := by
  rcases hk with rfl | rfl
  · left
    rw [ev_proto,one_mul,abs_mul,← qs,abs_of_nonneg (qs_nn _)] at hh
    by_contra! h
    have h' := mul_lt_mul_of_pos_right h (hT.trans_le hu)
    nlinarith only [h',hh,hu,hT]
  · rcases u with ⟨x,y⟩
    change T ≤ x^2+y^2 at hu
    rw [ev_proto] at hh
    change |x*(x^2+(-3:ℝ)*y^2)| ≤ T at hh
    by_cases h : |x| ≤ |y|
    · left
      have hx : x^2 ≤ y^2 := by simpa [sq_abs] using abssq h
      have hg : x^2+y^2 ≤ |x^2+(-3:ℝ)*y^2| := by linarith only [neg_le_abs (x^2+(-3:ℝ)*y^2),hx]
      rw [abs_mul] at hh
      have h₁ := mul_le_mul_of_nonneg_left hg (abs_nonneg x)
      by_contra! h₂
      have h₃ := mul_lt_mul_of_pos_right h₂ (hT.trans_le hu)
      nlinarith only [h₁,h₃,hu,hh,hT]
    · let s := Real.sqrt 3
      have hS : s^2=3 := Real.sq_sqrt (by norm_num)
      have he : x^2+(-3:ℝ)*y^2 = (x+s*y)*(x-s*y) := by linear_combination y^2*hS
      rw [he,abs_mul,abs_mul] at hh
      have hx : y^2 ≤ x^2 := by simpa [sq_abs] using abssq (le_of_not_ge h)
      have hx0 : 0 < x^2 := by linarith only [hx,hu,hT]
      have hd : |x| ≤ |x+s*y| ∨ |x| ≤ |x-s*y| := by
        have hg := abs_add_le (x+s*y) (x-s*y)
        rw [show x+s*y+(x-s*y)=2*x by ring,abs_mul] at hg
        norm_num at hg
        by_contra! hn
        linarith only [hg,hn.1,hn.2]
      right
      rcases hd with hd | hd
      · right
        change |x-s*y|≤2
        by_contra! h0
        have h₁ := mul_lt_mul_of_pos_left h0 hx0
        have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (abs_nonneg x)) (abs_nonneg (x-s*y))
        rw [← pow_two,sq_abs] at h₂
        nlinarith only [h₁,h₂,hh,hu,hx]
      · left
        change |x+s*y|≤2
        by_contra! h0
        have h₁ := mul_lt_mul_of_pos_left h0 hx0
        have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (abs_nonneg x)) (abs_nonneg (x+s*y))
        rw [← pow_two,sq_abs] at h₂
        nlinarith only [h₁,h₂,hh,hu,hx]

def sh (e : ℝ) (u : V ℝ) : V ℝ := (u.1+e*u.2,u.2)

theorem sh_det (e : ℝ) (u v : V ℝ) : det (sh e u) (sh e v) = det u v := by
  simp only [sh, det]; ring

theorem sh_sm (e a : ℝ) (u : V ℝ) : sh e (sm a u) = sm a (sh e u) := by
  apply Prod.ext <;> simp only [sh, sm] <;> ring

theorem card_columns (s : Finset (V ℤ)) (u v : V ℝ) (T k : ℝ) (hd : det u v = 1)
    (hT : 1≤T) (hk : k=1 ∨ k= -3)
    (hs : ∀ i ∈ s, primitive i ∧
      let x := lin u v (iv i)
      |x.1|≤5*T ∧ |x.2|≤5*T ∧ |ev (proto k) x|≤T) : (s.card : ℝ) ≤ 280*T := by
  classical
  let w := fun i : V ℤ => lin u v (iv i)
  let S := Real.sqrt 3
  let a := s.filter (fun i => qs (w i) ≤ T)
  let b := s.filter (fun i => |(sh 0 (w i)).1| ≤ 2)
  let c := s.filter (fun i => |(sh S (w i)).1| ≤ 2)
  let d := s.filter (fun i => |(sh (-S) (w i)).1| ≤ 2)
  have hsep (e : ℝ) (i) (hi : i∈s) (j) (hj : j∈s) (hij : i≠j) :
      1≤|det (sh e (w i)) (sh e (w j))| ∨ sh e (w i) = sm (-1) (sh e (w j)) := by
    by_cases h : det j i = 0
    · right
      rw [primitive_parallel (hs j hj).1 (hs i hi).1 (Ne.symm hij) h]
      simp [w,iv_sm,lin_sm,sh_sm]
    · left
      rw [sh_det]
      simp only [w,det_lin,hd,one_mul,iv_det,← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (show det i j ≠ 0 by simpa [det_swap i] using h)
  have hsep0 (i) (hi:i∈s) (j) (hj:j∈s) (hij:i≠j) :
      1≤|det (w i) (w j)| ∨ w i = sm (-1) (w j) := by simpa [sh] using hsep 0 i hi j hj hij
  have hnz (e : ℝ) (i) (hi:i∈s) : sh e (w i) ≠ (0,0) := by
    intro h
    have hy : (w i).2 = 0 := congrArg Prod.snd h
    have hx : (w i).1 = 0 := by simpa [sh,hy] using congrArg Prod.fst h
    have he : w i = w (0,0) := (Prod.ext hx hy).trans (lin_iv_zero u v).symm
    exact primitive_ne_zero (hs i hi).1 (((lin_inj hd).comp iv_inj) he)
  have hnz0 (i) (hi:i∈s) : w i ≠ (0,0) := by simpa [sh] using hnz 0 i hi
  have hAt : 0 < Real.sqrt T := Real.sqrt_pos.2 (by linarith)
  have hA : (a.card : ℝ) ≤ 16*T := by
    have h := card_rectangle a w hAt hAt (fun i hi => hnz0 i (Finset.mem_filter.mp hi).1) ?_
      (fun i hi j hj hh => hsep0 i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hh)
    · nlinarith only [h,hT,Real.sq_sqrt (show 0≤T by linarith)]
    · intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      change (w i).1^2+(w i).2^2≤T at hh
      constructor <;> apply (sq_le_sq₀ (abs_nonneg _) hAt.le).1 <;> rw [sq_abs,Real.sq_sqrt (show 0≤T by linarith)]
      all_goals nlinarith only [hh,sq_nonneg (w i).1,sq_nonneg (w i).2]
  have hstrip (e : ℝ) : (((s.filter fun i => |(sh e (w i)).1|≤2).card : ℕ) : ℝ) ≤ 88*T := by
    have h := card_rectangle (s.filter fun i => |(sh e (w i)).1|≤2) (fun i => sh e (w i))
      (by norm_num : (0:ℝ)<2) (by positivity : 0<5*T)
      (fun i hi => hnz e i (Finset.mem_filter.mp hi).1)
      (fun i hi => ⟨(Finset.mem_filter.mp hi).2, (hs i (Finset.mem_filter.mp hi).1).2.2.1⟩)
      (fun i hi j hj hh => hsep e i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hh)
    linarith only [h,hT]
  have hsub : s ⊆ a∪b∪c∪d := by
    intro i hi
    by_cases ha : qs (w i)≤T
    · simp [a,hi,ha]
    have hh := orbit_strips k T (w i) hk (by linarith) (le_of_not_ge ha) (hs i hi).2.2.2
    rcases hh with hb | hc | hd'
    · simp [b,sh,hi,hb]
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,hc⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, by simpa [sh,S,sub_eq_add_neg] using hd'⟩))
  have hC : s.card ≤ a.card+b.card+c.card+d.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hC' : (s.card : ℝ) ≤ (a.card : ℝ)+b.card+c.card+d.card := by exact_mod_cast hC
  linarith only [hC',hA,hstrip 0,hstrip S,hstrip (-S)]


/-- The longer column lies in a small square or near a root line.
For each such column there are at most three choices of the shorter one. -/
theorem card_bases_dom (s : Finset (V ℤ × V ℤ)) (u v : V ℝ) (T k : ℝ) (e : ℤ)
    (hU : det u v=1) (hT : 1≤T) (hk : k=1 ∨ k= -3) (he : e=1 ∨ e= -1)
    (hs : ∀ p ∈ s, det p.1 p.2=e ∧
      let x:=lin u v (iv p.1); let y:=lin u v (iv p.2)
      qs y≤qs x ∧ ht T (act (proto k) x y)) : (s.card : ℝ) ≤ 840*T := by
  classical
  let w := fun i : V ℤ => lin u v (iv i)
  have hprim (p) (hp : p∈s) := prim_sign he (hs p hp).1
  have hdet (p) (hp:p∈s) : |det (w p.1) (w p.2)|=1 := by
    simp only [w,det_lin,hU,one_mul,iv_det,(hs p hp).1]
    rcases he with rfl | rfl <;> norm_num
  let t := s.image Prod.fst
  have ht' : (t.card : ℝ) ≤ 280*T := by
    apply card_columns t u v T k hU hT hk
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    have hh := orbit_radius k T (w p.1) (w p.2) hk hT (hdet p hp) (hs p hp).2.1 (hs p hp).2.2
    exact ⟨hprim p hp, hh.1, hh.2, (hs p hp).2.2.1⟩
  have hbound : (s.card : ℝ) ≤ (t.card : ℝ)*3 := by
    apply card_by_fibers s t Prod.fst (fun p hp => Finset.mem_image_of_mem _ hp)
    intro i hi
    let si := s.filter (fun p => p.1=i)
    have hi0 : i≠(0,0) := by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
      exact primitive_ne_zero (hprim p hp)
    have hx : 0<qs (w i) := qs_pos (fun h => hi0 (((lin_inj hU).comp iv_inj) (h.trans (lin_iv_zero u v).symm)))
    let g := fun p : V ℤ × V ℤ => dot (w i) (w p.2)/qs (w i)
    let z := fun p => ⌊g p⌋
    have hmaps : ∀ p ∈ si, z p ∈ Finset.Icc (-1 : ℤ) 1 := by
      intro p hp
      obtain ⟨hp,hpi⟩ := Finset.mem_filter.mp hp
      have hdom : qs (w p.2)≤qs (w i) := by rw [← hpi]; exact (hs p hp).2.1
      have h1 : |g p|≤1 := by
        simp only [g,abs_div,abs_of_pos hx]
        exact (div_le_one hx).mpr (abs_dot_le hdom)
      have hh := abs_le.mp h1
      have h1 := Int.floor_mono hh.2
      norm_num at h1
      exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by simpa using hh.1), h1⟩
    have hinj : Set.InjOn z ↑si := by
      intro p hp q hq h
      obtain ⟨hp,hpi⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq,hqi⟩ := Finset.mem_filter.mp hq
      have h₁ := (hs p hp).1
      have h₂ := (hs q hq).1
      rw [hpi] at h₁
      rw [hqi] at h₂
      obtain ⟨n,hn⟩ := companion_delta he h₁ h₂
      have hw : w q.2 = addV (w p.2) (sm (n:ℝ) (w i)) := by rw [hn]; simp [w,iv_add,iv_sm,lin_add,lin_sm]
      have hdiff : g q-g p=(n:ℝ) := by
        simp only [g,hw,dot,addV,sm,qs]
        field_simp [show (w i).1^2+(w i).2^2 ≠ 0 from hx.ne'] <;> ring
      have hh := floor_same h.symm
      change |g q-g p|<1 at hh
      rw [hdiff] at hh
      have hn0 : n=0 := by
        by_contra hn0
        have he : (1:ℝ)≤|(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        exact (not_le_of_gt hh) he
      exact Prod.ext (hpi.trans hqi.symm) (by simpa [hn0,addV,sm] using hn.symm)
    have hh := Finset.card_le_card_of_injOn z hmaps hinj
    norm_num [Int.card_Icc] at hh
    exact_mod_cast hh
  linarith only [hbound,ht']

theorem ht_act_swap (f : F ℝ) (u v : V ℝ) (T : ℝ) (h : ht T (act f u v)) : ht T (act f v u) :=
  ⟨h.2.2.2,h.2.2.1,h.2.1,h.1⟩

theorem card_bases (s : Finset (V ℤ × V ℤ)) (u v : V ℝ) (T k : ℝ)
    (hU : det u v=1) (hT : 1≤T) (hk : k=1 ∨ k= -3)
    (hs : ∀ p ∈ s, det p.1 p.2=1 ∧ ht T (act (proto k) (lin u v (iv p.1)) (lin u v (iv p.2)))) :
    (s.card : ℝ) ≤ 1680*T := by
  classical
  let w := fun i : V ℤ => lin u v (iv i)
  let dom := fun p : V ℤ × V ℤ => qs (w p.2) ≤ qs (w p.1)
  let a := s.filter dom
  let b := s.filter (fun p => ¬ dom p)
  let c := b.image Prod.swap
  have ha := card_bases_dom a u v T k 1 hU hT hk (Or.inl rfl) (by
    intro p hp
    obtain ⟨hp,hdom⟩ := Finset.mem_filter.mp hp
    exact ⟨(hs p hp).1,hdom,(hs p hp).2⟩)
  have hc := card_bases_dom c u v T k (-1) hU hT hk (Or.inr rfl) (by
    intro p hp
    change p ∈ b.image Prod.swap at hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hp,hdom⟩ := Finset.mem_filter.mp hq
    refine ⟨?_, le_of_not_ge hdom, ht_act_swap _ _ _ _ (hs q hp).2⟩
    change det q.2 q.1 = -1
    rw [det_swap q.1 q.2, (hs q hp).1])
  have hcard : c.card=b.card := Finset.card_image_of_injOn (fun a _ b _ h =>
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  rw [hcard] at hc
  have hsum := Finset.card_filter_add_card_filter_not (s:=s) dom
  rw [← hsum,Nat.cast_add]
  linarith only [ha,hc]

theorem act_comp_int (f : F ℤ) (u v i j : V ℤ) :
    act (act f u v) i j=act f (lin u v i) (lin u v j) := by
  have hl (i : V ℤ) : iv (lin u v i) = lin (iv u) (iv v) (iv i) := by
    simp only [lin,iv_add,iv_sm]
    rfl
  apply iF_inj
  simp only [iF_act,hl]
  exact act_comp _ _ _ _ _

theorem act_id_int (f : F ℤ) : act f (1,0) (0,1)=f := by
  rcases f with ⟨a,b,c,d⟩
  simp [act,ev]

def orbit (f g : F ℤ) : Prop := ∃ i j : V ℤ, det i j=1 ∧ f=act g i j

theorem in_orbit (f : F ℤ) (i j : V ℤ) (hd : det i j=1) : orbit f (act f i j) := by
  let ia : V ℤ := (j.2,-i.2)
  let ja : V ℤ := (-j.1,i.1)
  refine ⟨ia,ja,?_,?_⟩
  · calc
      det ia ja = det i j := by simp [ia,ja,det]; ring
      _ = 1 := hd
  · rw [act_comp_int]
    have ha : lin i j ia = (1,0) := by
      have h := lin_det i j (1,0)
      rw [hd,sm_one] at h
      simpa [ia,det] using h
    have hb : lin i j ja = (0,1) := by
      have h := lin_det i j (0,1)
      rw [hd,sm_one] at h
      simpa [ja,det] using h
    rw [ha,hb,act_id_int]

theorem orbit_trans {f g h : F ℤ} (hf : orbit f g) (hg : orbit g h) : orbit f h := by
  obtain ⟨i,j,hij,rfl⟩ := hf
  obtain ⟨u,v,huv,rfl⟩ := hg
  exact ⟨lin u v i, lin u v j, by simp [det_lin,hij,huv], act_comp_int _ _ _ _ _⟩

theorem orbit_disc {f g : F ℤ} (hf : orbit f g) : discr f = discr g := by
  obtain ⟨i,j,hij,rfl⟩ := hf
  simp [discr_act,hij]

def normal (g : F ℤ) (k l : ℝ) : Prop := ∃ u v : V ℝ, det u v=1 ∧ iF g=sf l (act (proto k) u v)

theorem normal_act {g : F ℤ} {k l : ℝ} (hg : normal g k l) (i j : V ℤ) (hd : det i j=1) :
    normal (act g i j) k l := by
  obtain ⟨u,v,huv,hg⟩ := hg
  exact ⟨lin u v (iv i),lin u v (iv j),by simp [det_lin,huv,hd],
    by rw [iF_act,hg,act_sf,act_comp]⟩

theorem normal_disc {g : F ℤ} {k l : ℝ} (h : normal g k l) :
    |((discr g : ℤ) : ℝ)| = 4*|k| ^ 3*|l| ^ 4 := by
  obtain ⟨u,v,hdet,hg⟩ := h
  rw [← iF_discr,hg,discr_sf,discr_act,hdet,one_pow,one_mul,discr_proto]
  simp [abs_mul,abs_pow,mul_comm,mul_assoc,mul_left_comm]

theorem card_orbit (s : Finset (F ℤ)) (g : F ℤ) (k l T : ℝ)
    (hk : k=1 ∨ k= -3) (hl : l≠0) (hT : 1≤T) (hg : normal g k l)
    (hs : ∀ f∈s, orbit f g ∧ ht (|l| * T) (iF f)) : (s.card : ℝ) ≤ 1680*T := by
  classical
  obtain ⟨u,v,huv,hg⟩ := hg
  have hh (f) (hf : f∈s) := (hs f hf).1
  let get := fun f => if hf : f∈s then ((hh f hf).choose, (hh f hf).choose_spec.choose) else ((0,0),(0,0))
  have hget (f) (hf : f∈s) : det (get f).1 (get f).2=1 ∧ f=act g (get f).1 (get f).2 := by
    simpa only [get,dif_pos hf] using (hh f hf).choose_spec.choose_spec
  have hcard := Finset.card_image_of_injOn (s:=s) (f:=get) (fun f hf q hq h => by
    rw [(hget f hf).2,(hget q hq).2,h])
  rw [← hcard]
  apply card_bases (s.image get) u v T k huv hT hk
  intro p hp
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hp
  refine ⟨(hget f hf).1, ?_⟩
  have hb := (hs f hf).2
  rw [(hget f hf).2,iF_act,hg,act_sf,act_comp] at hb
  have hla : 0 < |l| := abs_pos.mpr hl
  simp only [ht,sf,abs_mul] at hb
  exact ⟨le_of_mul_le_mul_left hb.1 hla, le_of_mul_le_mul_left hb.2.1 hla,
    le_of_mul_le_mul_left hb.2.2.1 hla, le_of_mul_le_mul_left hb.2.2.2 hla⟩


def abc (f : F ℤ) : ℤ × ℤ × ℤ := (f.1,f.2.1,f.2.2.1)

theorem card_four (s : Finset (F ℤ)) (A B C W : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hW : 0≤W)
    (hb : ∀ f∈s, |(f.1:ℝ)|≤A ∧ |(f.2.1:ℝ)|≤B ∧ |(f.2.2.1:ℝ)|≤C)
    (hd : ∀ f∈s, ∀ g∈s, abc f=abc g → |(f.2.2.2:ℝ)-(g.2.2.2:ℝ)|≤W) :
    (s.card : ℝ) ≤ (2*A+1)*(2*B+1)*(2*C+1)*(W+1) := by
  classical
  let a := s.image (fun f => f.1)
  let b := s.image (fun f => f.2.1)
  let c := s.image (fun f => f.2.2.1)
  let t := a ×ˢ (b ×ˢ c)
  have ht : ∀ f∈s, abc f∈t := fun f hf => Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hf, Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hf,Finset.mem_image_of_mem _ hf⟩⟩
  have hcard : (s.card : ℝ) ≤ (t.card : ℝ)*(W+1) := by
    apply card_by_fibers s t abc ht
    intro z hz
    let si := s.filter (fun f => abc f=z)
    let proj := fun f : F ℤ => f.2.2.2
    have hinj : Set.InjOn proj ↑si := by
      intro f hf g hg h
      have he := (Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hg).2.symm
      have e1 : (abc f).1 = (abc g).1 := congrArg Prod.fst he
      have e2 : (abc f).2.1 = (abc g).2.1 := congrArg (fun p => p.2.1) he
      have e3 : (abc f).2.2 = (abc g).2.2 := congrArg (fun p => p.2.2) he
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 h))
    rw [← Finset.card_image_of_injOn hinj]
    apply card_interval_diameter hW
    intro d hd' e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hd'
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hf,hq⟩ := Finset.mem_filter.mp hf
    obtain ⟨hg,hp⟩ := Finset.mem_filter.mp hg
    exact hd f hf g hg (hq.trans hp.symm)
  have ha := card_int_image_box s (fun f => f.1) hA (fun f hf => (hb f hf).1)
  have hb' := card_int_image_box s (fun f => f.2.1) hB (fun f hf => (hb f hf).2.1)
  have hc := card_int_image_box s (fun f => f.2.2.1) hC (fun f hf => (hb f hf).2.2)
  refine hcard.trans ?_
  simp only [t,Finset.card_product,Nat.cast_mul]
  change (a.card : ℝ)*(b.card*c.card)*(W+1) ≤ _
  rw [← mul_assoc (a.card : ℝ)]
  gcongr

theorem int_abs_ge_one {a : ℤ} (h : a≠0) : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs h

def thin (L t K : ℝ) (f : F ℤ) : Prop :=
  f.1≠0 ∧ |(f.1:ℝ)|≤8*L*t^3 ∧ |(f.2.1:ℝ)|≤12*L*t ∧ |(f.2.2.1:ℝ)|≤12*L/t ∧
    |(f.2.2.2:ℝ)|≤8*L/t^3 ∧
    |(f.1:ℝ)*(f.2.2.2:ℝ)-K*(f.2.1:ℝ)*(f.2.2.1:ℝ)|≤224*L^2*t^2

/-- Split at the leading coefficient of size L times t to the fourth power:
either its own range is small, or the range of the last coefficient in each fibre is small. -/
theorem card_thin (s : Finset (F ℤ)) (L t K : ℝ) (hL : 1≤L) (ht0 : 0<t) (ht1 : t≤1)
    (hs : ∀ f∈s, thin L t K f) : (s.card : ℝ) ≤ 40000000*L^4*t := by
  classical
  let P := fun f : F ℤ => |(f.1:ℝ)|≤L*t^4
  let s₁ := s.filter P
  let s₂ := s.filter fun f => ¬P f
  have ht2 : t^2≤1 := by simpa using pow_le_pow_left₀ ht0.le ht1 2
  have ht3 : t^3≤1 := by simpa using pow_le_pow_left₀ ht0.le ht1 3
  have hts : t^3≤t := by nlinarith only [mul_le_mul_of_nonneg_right ht2 ht0.le]
  have htp : t^4≤t := by
    have h := pow_le_pow_left₀ ht0.le ht1 3
    nlinarith only [mul_le_mul_of_nonneg_right (show t^3≤1 by simpa using h) ht0.le]
  have hL0 : 0<L := by linarith
  have hdiv (i : ℕ) (h : t^i≤1) : 1≤L/t^i := (le_div_iff₀ (pow_pos ht0 _)).mpr (by linarith)
  have hc : 1≤12*L/t := by
    rw [mul_div_assoc]
    linarith only [show 1≤L/t from by simpa using hdiv 1 (by simpa using ht1)]
  have hW1 : 1≤L/t^3 := hdiv 3 ht3
  have hW2 : 1≤L/t^2 := hdiv 2 ht2
  simp only [div_eq_mul_inv] at hc hW1 hW2
  have hA (f) (hf : f∈s) : 1≤8*L*t^3 := (int_abs_ge_one (hs f hf).1).trans (hs f hf).2.1
  have hB (f) (hf : f∈s) : 1≤12*L*t := (hA f hf).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hts (show 0≤12*L by positivity),mul_nonneg hL0.le (pow_nonneg ht0.le 3)])
  have h1 : (s₁.card : ℝ) ≤ 20000000*L^4*t := by
    by_cases hN : s₁.Nonempty
    · obtain ⟨f,hf⟩ := hN
      have hf' := Finset.mem_filter.mp hf
      have ha : 1≤L*t^4 := (int_abs_ge_one (hs f hf'.1).1).trans hf'.2
      have hb := hB f hf'.1
      calc
        _ ≤ (2*(L*t^4)+1)*(2*(12*L*t)+1)*(2*(12*L/t)+1)*(16*L/t^3+1) := by
          apply card_four s₁ (L*t^4) (12*L*t) (12*L/t) (16*L/t^3) <;> try positivity
          · intro g hg
            obtain ⟨hg,hg'⟩ := Finset.mem_filter.mp hg
            exact ⟨hg',(hs g hg).2.2.1,(hs g hg).2.2.2.1⟩
          · intro g hg g' hg' _
            have h := add_le_add (hs g (Finset.mem_filter.mp hg).1).2.2.2.2.1
              (hs g' (Finset.mem_filter.mp hg').1).2.2.2.2.1
            exact (abs_sub_bound _ _).trans (by linarith only [h,show 16*L/t^3=8*L/t^3+8*L/t^3 by ring])
        _ ≤ (3*(L*t^4))*(36*L*t)*(36*L/t)*(17*L/t^3) := by
          gcongr <;> (first | positivity | linarith only [ha,hb] |
            (simp only [div_eq_mul_inv]; linarith only [hc,hW1]))
        _ = 66096*L^4*t := by field_simp <;> ring
        _ ≤ _ := by gcongr <;> norm_num
    · simp [Finset.not_nonempty_iff_eq_empty.mp hN]; positivity
  have h2 : (s₂.card : ℝ) ≤ 20000000*L^4*t := by
    by_cases hN : s₂.Nonempty
    · obtain ⟨f,hf⟩ := hN
      have ha := hA f (Finset.mem_filter.mp hf).1
      have hb := hB f (Finset.mem_filter.mp hf).1
      calc
        _ ≤ (2*(8*L*t^3)+1)*(2*(12*L*t)+1)*(2*(12*L/t)+1)*(448*L/t^2+1) := by
          apply card_four s₂ (8*L*t^3) (12*L*t) (12*L/t) (448*L/t^2) <;> try positivity
          · intro g hg
            have h := hs g (Finset.mem_filter.mp hg).1
            exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
          · intro g hg g' hg' hgg
            obtain ⟨hg,hng⟩ := Finset.mem_filter.mp hg
            have hh := (hs g hg).2.2.2.2.2
            have hh' := (hs g' (Finset.mem_filter.mp hg').1).2.2.2.2.2
            have e₁ := congrArg (fun p : ℤ × ℤ × ℤ => p.1) hgg
            have e₂ := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) hgg
            have e₃ := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) hgg
            simp only [abc] at e₁ e₂ e₃
            rw [←e₁,←e₂,←e₃] at hh'
            let x := (g.1:ℝ)
            let m := K*(g.2.1:ℝ)*(g.2.2.1:ℝ)
            have he : |x| * |(g.2.2.2:ℝ)-(g'.2.2.2:ℝ)|≤448*L^2*t^2 := by
              rw [←abs_mul,show x*((g.2.2.2:ℝ)-(g'.2.2.2:ℝ)) =
                (x*(g.2.2.2:ℝ)-m)-(x*(g'.2.2.2:ℝ)-m) by ring]
              exact (abs_sub_bound _ _).trans (by linarith only [hh,hh'])
            apply le_of_mul_le_mul_left _ (show 0<L*t^4 by positivity)
            calc
              _ ≤ |x| * |(g.2.2.2:ℝ)-(g'.2.2.2:ℝ)| := mul_le_mul_of_nonneg_right (le_of_not_ge hng) (abs_nonneg _)
              _ ≤ _ := he
              _ = L*t^4*(448*L/t^2) := by field_simp <;> ring
        _ ≤ (24*L*t^3)*(36*L*t)*(36*L/t)*(449*L/t^2) := by
          gcongr <;> (first | positivity | linarith only [ha,hb] |
            (simp only [div_eq_mul_inv]; linarith only [hc,hW2]))
        _ = 13965696*L^4*t := by field_simp <;> ring
        _ ≤ _ := by gcongr <;> norm_num
    · simp [Finset.not_nonempty_iff_eq_empty.mp hN]; positivity
  have hcard := Finset.card_filter_add_card_filter_not (s:=s) P
  rw [←hcard,Nat.cast_add]
  linarith only [h1,h2]

theorem pow_bin (x : ℝ) (hx : 1≤x) : ∃ n : ℕ, (2:ℝ)^n≤x ∧ x<2*(2:ℝ)^n := by
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
  exact ⟨n,h1,by simpa [pow_succ,mul_comm] using h2⟩

theorem halving (r : ℝ) (hr : 0<r) (hr2 : r≤2) : ∃ n : ℕ, (1/2:ℝ)^n < r ∧ r ≤ 2*(1/2:ℝ)^n := by
  obtain ⟨n,h1,h2⟩ := pow_bin (2/r) ((le_div_iff₀ hr).mpr (by simpa using hr2))
  have H : (2:ℝ)^n*(1/2:ℝ)^n=1 := by rw [←mul_pow];norm_num
  have h := (le_div_iff₀ hr).mp h1
  have h' := (div_lt_iff₀ hr).mp h2
  have hp : 0<(2:ℝ)^n := by positivity
  exact ⟨n,lt_of_mul_lt_mul_left (by nlinarith only [H,h']) hp.le,
    le_of_mul_le_mul_left (by nlinarith only [H,h]) hp⟩

theorem card_dyadic {α : Type} (s : Finset α) (P : ℕ → α → Prop) [∀ n, DecidablePred (P n)]
    (M : ℝ) (hM : 0≤M) (hc : ∀ f∈s, ∃ n, P n f)
    (hb : ∀ n, ((s.filter (P n)).card : ℝ) ≤ M*(1/2:ℝ)^n) : (s.card : ℝ) ≤ 2*M := by
  classical
  let g := fun f => if hf : f∈s then (hc f hf).choose else 0
  let t := s.image g
  have hP (f) (hf:f∈s) : P (g f) f := by simpa [g,hf] using (hc f hf).choose_spec
  rw [Finset.card_eq_sum_card_fiberwise (t:=t) (by intro f hf; exact Finset.mem_image_of_mem _ hf),Nat.cast_sum]
  calc
    _ ≤ ∑ n∈t, M*(1/2:ℝ)^n := Finset.sum_le_sum (fun n _ =>
      (Nat.cast_le.mpr (Finset.card_le_card (fun f hf => by
        obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨hf, hn ▸ hP _ hf⟩))).trans (hb n))
    _ = M*(∑ n∈t,(1/2:ℝ)^n) := by rw [Finset.mul_sum]
    _ ≤ 2*M := by
      have h := (summable_geometric_of_abs_lt_one (r:=(1/2:ℝ)) (by norm_num)).sum_le_tsum t (fun i _ => by positivity)
      rw [tsum_geometric_of_abs_lt_one (by norm_num)] at h
      norm_num at h
      linarith only [mul_le_mul_of_nonneg_left h hM]

def flat (L : ℝ) (f : F ℤ) : Prop :=
  f.1=0 ∧ f.2.1≠0 ∧ |(f.2.1:ℝ)|≤12*L ∧ |(f.2.2.1:ℝ)|≤|(f.2.1:ℝ)| ∧
    |(f.2.2.2:ℝ)|≤10000*L^4/|(f.2.1:ℝ)| ^3

theorem card_flat (s : Finset (F ℤ)) (L : ℝ) (hL : 1≤L) (hs : ∀ f∈s, flat L f) :
    (s.card : ℝ) ≤ 1500000*L^4 := by
  classical
  let P := fun n (f : F ℤ) => (2:ℝ)^n≤|(f.2.1:ℝ)| ∧ |(f.2.1:ℝ)|<2*(2:ℝ)^n
  suffices h : (s.card : ℝ) ≤ 2*(750000*L^4) by linarith only [h]
  apply card_dyadic s P (750000*L^4) (by positivity)
  · intro f hf
    exact pow_bin _ (int_abs_ge_one (hs f hf).2.1)
  intro n
  let t := (2:ℝ)^n
  have ht : 1≤t := one_le_pow₀ (by norm_num)
  have ht0 : 0<t := by linarith
  let w := s.filter (P n)
  by_cases hN : w.Nonempty
  · obtain ⟨f,hf⟩ := hN
    have htL : t ≤ 12*L := (Finset.mem_filter.mp hf).2.1.trans (hs f (Finset.mem_filter.mp hf).1).2.2.1
    let D := 10000*L^4/t^3
    have hD : 1≤D := by
      apply (le_div_iff₀ (pow_pos ht0 3)).mpr
      have h := pow_le_pow_left₀ ht0.le htL 3
      have h' := mul_le_mul_of_nonneg_left hL (pow_nonneg (show 0≤L by linarith) 3)
      nlinarith only [h,h',pow_nonneg (show 0≤L by linarith) 4]
    have hd (g) (hg:g∈w) : |(g.2.2.2:ℝ)|≤D := by
      have hf := Finset.mem_filter.mp hg
      exact ((hs g hf.1).2.2.2.2).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos ht0 _) (pow_le_pow_left₀ ht0.le hf.2.1 3))
    calc
      _ ≤ (2*0+1)*(2*(2*t)+1)*(2*(2*t)+1)*(2*D+1) := by
        apply card_four w 0 (2*t) (2*t) (2*D) <;> try positivity
        · intro g hg
          have hf := Finset.mem_filter.mp hg
          have h := hs g hf.1
          exact ⟨by simp [h.1],hf.2.2.le,h.2.2.2.1.trans hf.2.2.le⟩
        · intro g hg g' hg' _
          exact (abs_sub_bound _ _).trans (by linarith only [hd g hg,hd g' hg'])
      _ ≤ (5*t)*(5*t)*(3*D) := by
        simp only [mul_zero,zero_add,one_mul]
        gcongr <;> (first | positivity | linarith only [ht,hD])
      _ = 750000*L^4*(1/2:ℝ)^n := by
        have he : (1/2:ℝ)^n=t⁻¹ := by rw [←inv_pow];norm_num [t]
        rw [he]
        dsimp only [D]
        field_simp <;> ring
  · simp [show s.filter (P n)=∅ from Finset.not_nonempty_iff_eq_empty.mp hN]
    positivity

def reduced (L : ℝ) (f : F ℤ) : Prop :=
  (∃ n : ℕ, thin L ((1/2:ℝ)^n) 1 f) ∨ (∃ n : ℕ, thin L ((1/2:ℝ)^n) (1/9) f) ∨ flat L f

set_option maxHeartbeats 800000 in
theorem card_reduced (s : Finset (F ℤ)) (L : ℝ) (hL : 1≤L) (hs : ∀ f∈s, reduced L f) :
    (s.card : ℝ) ≤ 162000000*L^4 := by
  classical
  let t := fun K : ℝ => s.filter (fun f => ∃ n : ℕ, thin L ((1/2:ℝ)^n) K f)
  let u := s.filter (flat L)
  have h₁ (K : ℝ) : ((t K).card : ℝ) ≤ 80000000*L^4 := by
    suffices h : ((t K).card : ℝ) ≤ 2*(40000000*L^4) by linarith only [h]
    apply card_dyadic (t K) (fun n f => thin L ((1/2:ℝ)^n) K f) _ (by positivity)
    · exact fun f hf => (Finset.mem_filter.mp hf).2
    · intro n
      exact card_thin _ L _ K hL (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) (fun f hf => (Finset.mem_filter.mp hf).2)
  have h₂ := card_flat u L hL (fun f hf => (Finset.mem_filter.mp hf).2)
  have hsub : s ⊆ t 1∪(t (1/9)∪u) := by
    intro f hf
    rcases hs f hf with h | h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hf,h⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hf,h⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hf,h⟩))))
  have hC : s.card≤(t 1).card+((t (1/9)).card+u.card) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hCC : (s.card : ℝ)≤(t 1).card+((t (1/9)).card+u.card) := by exact_mod_cast hC
  linarith only [hCC,h₁ 1,h₁ (1/9),h₂,pow_nonneg (show 0≤L by linarith) 4]


theorem nearest_shear (b c : ℤ) (hb : b≠0) : ∃ n : ℤ,
    |(c:ℝ)-2*(b:ℝ)*(n:ℝ)|≤|(b:ℝ)| := by
  let x : ℝ := (c:ℝ)/(2*(b:ℝ))
  let n := ⌊x+1/2⌋
  have hbR : (b:ℝ)≠0 := by exact_mod_cast hb
  have h := Int.floor_eq_iff.mp (show ⌊x+1/2⌋=n from rfl)
  have hx : |x-(n:ℝ)|≤1/2 := abs_le.mpr ⟨by linarith only [h.1,h.2],by linarith only [h.1,h.2]⟩
  refine ⟨n,?_⟩
  rw [show (c:ℝ)-2*(b:ℝ)*(n:ℝ)= (2*(b:ℝ))*(x-(n:ℝ)) by dsimp [x]; field_simp <;> ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_eq (by rw [abs_mul]; norm_num; ring)

theorem abs_disc_normal_bound {f : F ℤ} {k l L : ℝ} (hk : k=1 ∨ k= -3)
    (hL : |l|≤L) (hf : normal f k l) : |((discr f : ℤ):ℝ)|≤108*L^4 := by
  rw [normal_disc hf]
  have hK : 4*|k| ^3≤108 := by rcases hk with rfl | rfl <;> norm_num
  exact (mul_le_mul hK (pow_le_pow_left₀ (abs_nonneg _) hL 4) (by positivity) (by norm_num))

/-- When the leading coefficient vanishes, shear to bound the third coefficient by the
second. The nonzero discriminant then bounds the last coefficient. -/
theorem flat_rep (f : F ℤ) (k l L : ℝ) (hk : k=1 ∨ k= -3) (hl : |l|≤L)
    (hd : discr f≠0) (hn : normal f k l) (ha : f.1=0) (hb : |(f.2.1:ℝ)|≤12*L) :
    ∃ g : F ℤ, orbit f g ∧ normal g k l ∧ flat L g := by
  have hb0 : f.2.1≠0 := by intro h; apply hd; simp [discr,ha,h]
  obtain ⟨n,hc⟩ := nearest_shear f.2.1 f.2.2.1 hb0
  let i : V ℤ := (1,0)
  let j : V ℤ := (-n,1)
  have hj : det i j=1 := by simp [det,i,j]
  let g := act f i j
  have hg : normal g k l := normal_act hn i j hj
  have hga : g.1=0 := by simp [g,act,ev,i,ha]
  have hgb : g.2.1=f.2.1 := by simp [g,act,i,j,ha]
  have hgc : g.2.2.1=f.2.2.1-2*f.2.1*n := by simp [g,act,i,j,ha]; ring
  have hgc' : |(g.2.2.1:ℝ)|≤|(g.2.1:ℝ)| := by rw [hgb,hgc]; push_cast; exact hc
  have hgb' : |(g.2.1:ℝ)|≤12*L := by simpa [hgb] using hb
  refine ⟨g,in_orbit _ _ _ hj,hg,hga,hgb ▸ hb0,hgb',hgc',?_⟩
  let b : ℝ := (g.2.1:ℝ)
  let c : ℝ := (g.2.2.1:ℝ)
  let d : ℝ := (g.2.2.2:ℝ)
  have hdis : 4*b^3*d=b^2*c^2-((discr g : ℤ):ℝ) := by
    rw [←iF_discr]
    simp only [discr,iF,hga,Int.cast_zero,b,c,d]
    ring
  have h₁ : |b^2*c^2|≤(12*L)^4 := by
    exact (absmul (abspow hgb' 2) (abspow (hgc'.trans hgb') 2)).trans_eq (by ring)
  have h₂ := abs_disc_normal_bound hk hl hg
  have he : |4*b^3*d|≤20844*L^4 := by
    rw [hdis]
    exact (abs_sub_bound _ _).trans (by nlinarith only [h₁,h₂])
  rw [abs_mul,abs_mul,abs_pow] at he
  rw [abs_of_nonneg (by norm_num : (0:ℝ)≤4)] at he
  have hbPos : 0 < |b| := abs_pos.mpr (by dsimp [b]; exact_mod_cast (hgb ▸ hb0))
  apply (le_div_iff₀ (pow_pos hbPos 3)).mpr
  change |d| * |b| ^ 3 ≤ _
  nlinarith only [he,pow_nonneg (show 0≤L from (abs_nonneg _).trans hl) 4]

set_option maxHeartbeats 800000 in
theorem choose_reduced (f : F ℤ) (k l L : ℝ) (hk : k=1 ∨ k= -3) (hL : |l|≤L)
    (hd : discr f≠0) (hn : normal f k l) :
    ∃ g : F ℤ, orbit f g ∧ normal g k l ∧ reduced L g := by
  have hL0 : 0 ≤ L := (abs_nonneg l).trans hL
  obtain ⟨u,v,huv,hf⟩ := hn
  obtain ⟨i,j,hij,hpos,hsmall,horth⟩ := reduced_basis u v huv
  let x := lin u v (iv i)
  let y := lin u v (iv j)
  have hxy : det x y=1 := by simp [x,y,det_lin,huv,hij]
  let A := act f i j
  have hA : iF A = sf l (act (proto k) x y) := by simp [A,x,y,iF_act,hf,act_sf,act_comp]
  have hOrb : orbit f A := in_orbit f i j hij
  have hNorm : normal A k l := ⟨x,y,hxy,hA⟩
  obtain ⟨r,hr,hr2,ha,hb,hc,hd',ht⟩ := reduced_real k l x y hk hxy hpos hsmall horth
  rw [←hA] at ha hb hc hd' ht
  by_cases ha0 : A.1=0
  · have Hb : |(A.2.1:ℝ)|≤12*L := hb.trans (by
      calc
        6*|l| * r ≤ 6*L*2 := by gcongr <;> positivity
        _ = _ := by ring)
    have hD : discr A≠0 := by rwa [←orbit_disc hOrb]
    obtain ⟨g,hg,hn',hflat⟩ := flat_rep A k l L hk hL hD hNorm ha0 Hb
    exact ⟨g,orbit_trans hOrb hg,hn',Or.inr (Or.inr hflat)⟩
  obtain ⟨n,hn1,hn2⟩ := halving r hr hr2
  let t : ℝ := (1/2:ℝ)^n
  have ht0 : 0<t := by positivity
  have H : thin L t (k^2)⁻¹ A := by
    refine ⟨ha0,ha.trans ?_,hb.trans ?_,hc.trans ?_,hd'.trans ?_,ht.trans ?_⟩
    · calc
        |l| * r^3 ≤ L*(2*t)^3 := by gcongr <;> positivity
        _ = _ := by ring
    · calc
        6*|l| *r ≤ 6*L*(2*t) := by gcongr <;> positivity
        _ = _ := by ring
    · gcongr <;> first | positivity | exact hn1.le | exact mul_nonneg (by norm_num) hL0
    · gcongr <;> first | positivity | exact hn1.le | exact mul_nonneg (by norm_num) hL0
    · calc
        56*|l| ^2*r^2 ≤ 56*L^2*(2*t)^2 := by gcongr <;> positivity
        _ = _ := by ring
  refine ⟨A,hOrb,hNorm,?_⟩
  rcases hk with rfl | rfl
  · exact Or.inl ⟨n,by simpa only [t, one_pow, inv_one] using H⟩
  · exact Or.inr (Or.inl ⟨n,by simpa only [t, one_div, show (-3:ℝ)^2 = 9 by norm_num] using H⟩)

theorem discr_height {f : F ℝ} {H : ℝ} (hf : ht H f) : |discr f| ≤ 54 * H^4 := by
  rcases f with ⟨a,b,c,d⟩
  obtain ⟨ha,hb,hc,hd⟩ : |a|≤H ∧ |b|≤H ∧ |c|≤H ∧ |d|≤H := hf
  let A := b^2*c^2
  let B := 4*a*c^3
  let C := 4*b^3*d
  let D := 27*a^2*d^2
  let E := 18*a*b*c*d
  have hA : |A| ≤ H^2*H^2 := absmul (abspow hb 2) (abspow hc 2)
  have hB : |B| ≤ 4*H*H^3 :=
    absmul (absmul (by norm_num : |(4:ℝ)| ≤ 4) ha) (abspow hc 3)
  have hC : |C| ≤ 4*H^3*H :=
    absmul (absmul (by norm_num : |(4:ℝ)| ≤ 4) (abspow hb 3)) hd
  have hD : |D| ≤ 27*H^2*H^2 :=
    absmul (absmul (by norm_num : |(27:ℝ)| ≤ 27) (abspow ha 2)) (abspow hd 2)
  have hE : |E| ≤ 18*H*H*H*H :=
    absmul (absmul (absmul (absmul (by norm_num : |(18:ℝ)| ≤ 18) ha) hb) hc) hd
  change |A-B-C-D+E| ≤ _
  exact (absadd ((abs_sub_bound _ _).trans (add_le_add
    ((abs_sub_bound _ _).trans (add_le_add (abs_sub_bound _ _) le_rfl)) le_rfl)) le_rfl).trans
    (by linarith only [hA,hB,hC,hD,hE])

theorem normal_disc_ge {f : F ℤ} {k l : ℝ} (hk : k=1 ∨ k= -3) (hn : normal f k l) :
    4*|l|^4 ≤ |((discr f : ℤ) : ℝ)| := by
  rw [normal_disc hn]
  have h : 4 ≤ 4*|k|^3 := by rcases hk with rfl | rfl <;> norm_num
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem normal_abs_ge {f : F ℤ} {k l : ℝ} (hd : discr f≠0)
    (hk : k=1 ∨ k= -3) (hn : normal f k l) : (1/4:ℝ) ≤ |l| := by
  by_contra! h
  have h₁ := int_abs_ge_one hd
  have h₂ := abs_disc_normal_bound hk h.le hn
  norm_num at h₂
  linarith only [h₁,h₂]

theorem normal_abs_le {f : F ℤ} {k l H : ℝ} (hH : 0 ≤ H) (hh : ht H (iF f))
    (hk : k=1 ∨ k= -3) (hn : normal f k l) : |l| ≤ 2*H := by
  have hD := discr_height hh
  rw [iF_discr] at hD
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  nlinarith only [hD, normal_disc_ge hk hn, pow_nonneg hH 4]

/-- Height shells for the scale of a real normal form. -/
def inShell (H t : ℝ) (f : F ℤ) : Prop :=
  ∃ k l, (k=1 ∨ k= -3) ∧ H*t < |l| ∧ |l| ≤ 2*H*t ∧ normal f k l

theorem in_some_shell {H : ℝ} {f : F ℤ} (hH : 0<H) (ha : f.1≠0) (hd : discr f≠0)
    (hh : ht H (iF f)) : ∃ n : ℕ, inShell H ((1/2:ℝ)^n) f := by
  have hfa : (iF f).1 ≠ 0 := by simpa [iF] using ha
  have hfd : discr (iF f) ≠ 0 := by simpa [iF_discr] using hd
  obtain ⟨k,l,u,v,hk,hl,huv,hf⟩ := real_normal (iF f) hfa hfd
  have hn : normal f k l := ⟨u,v,huv,hf⟩
  obtain ⟨n,hnl,hnu⟩ := halving (|l|/H) (by positivity)
    ((div_le_iff₀ hH).mpr (normal_abs_le hH.le hh hk hn))
  exact ⟨n,k,l,hk,by simpa only [mul_comm H] using (lt_div_iff₀ hH).mp hnl,
    by simpa only [mul_comm, mul_assoc, mul_left_comm] using (div_le_iff₀ hH).mp hnu,hn⟩

/-- Each shell is covered by reduced representatives and then counted by their orbit fibres. -/
theorem card_normal_shell (s : Finset (F ℤ)) (H t : ℝ) (hH : 0<H) (ht₀ : 0<t) (ht₁ : t≤1)
    (hs : ∀ f∈s, discr f≠0 ∧ ht H (iF f) ∧ inShell H t f) :
    (s.card : ℝ) ≤ (162000000*(8*H*t)^4)*(1680/t) := by
  classical
  by_cases he : s.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]; positivity
  obtain ⟨f₀,hf₀⟩ := he
  obtain ⟨k₀,l₀,hk₀,-,hlu,hfn⟩ := (hs f₀ hf₀).2.2
  have hL : 1 ≤ 8*H*t := by linarith only [hlu,normal_abs_ge (hs f₀ hf₀).1 hk₀ hfn]
  have hrep (f) (hf : f∈s) :
      ∃ g, orbit f g ∧ reduced (8*H*t) g ∧ ∃ k l, (k=1 ∨ k= -3) ∧
        H*t < |l| ∧ normal g k l := by
    obtain ⟨k,l,hk,hlo,hhi,hn⟩ := (hs f hf).2.2
    obtain ⟨g,hfg,hng,hrg⟩ := choose_reduced f k l (8*H*t) hk
      (hhi.trans (by nlinarith only [mul_nonneg hH.le ht₀.le])) (hs f hf).1 hn
    exact ⟨g,hfg,hrg,k,l,hk,hlo,hng⟩
  let g (f : F ℤ) := if hf : f∈s then (hrep f hf).choose else f
  have hg (f) (hf : f∈s) : orbit f (g f) ∧ reduced (8*H*t) (g f) ∧
      ∃ k l, (k=1 ∨ k= -3) ∧ H*t < |l| ∧ normal (g f) k l := by
    simp only [g,dif_pos hf]
    exact (hrep f hf).choose_spec
  let r := s.image g
  have hr := card_reduced r (8*H*t) hL (by
    intro q hq
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
    exact (hg f hf).2.1)
  calc
    (s.card : ℝ) ≤ (r.card : ℝ)*(1680/t) := by
      apply card_by_fibers s r g (fun f hf => Finset.mem_image_of_mem _ hf)
      intro q hq
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨k,l,hk,hlo,hn⟩ := (hg f hf).2.2
      have hl : l≠0 := abs_pos.mp ((mul_pos hH ht₀).trans hlo)
      have hHT : H ≤ |l| * (1/t) := by
        rw [mul_one_div]
        exact (le_div_iff₀ ht₀).mpr hlo.le
      rw [show 1680/t = 1680*(1/t) by ring]
      apply card_orbit _ (g f) k l (1/t) hk hl ((le_div_iff₀ ht₀).mpr (by simpa using ht₁)) hn
      intro p hp
      obtain ⟨hp,hpg⟩ := Finset.mem_filter.mp hp
      have hh := (hs p hp).2.1
      exact ⟨hpg ▸ (hg p hp).1,⟨hh.1.trans hHT,hh.2.1.trans hHT,hh.2.2.1.trans hHT,hh.2.2.2.trans hHT⟩⟩
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)

noncomputable def weight (f : F ℤ) : ℝ := |((discr f : ℤ) : ℝ)| ^ (-(1:ℝ)/2)

def sumConst : ℝ := 162000000 * 8^4 * 1680

theorem weight_shell (s : Finset (F ℤ)) (H t : ℝ) (hH : 0<H) (ht₀ : 0<t) (ht₁ : t≤1)
    (hs : ∀ f∈s, discr f≠0 ∧ ht H (iF f) ∧ inShell H t f) :
    (∑ f∈s, weight f) ≤ sumConst * H^2 * t := by
  have hX : 0 < H*t := mul_pos hH ht₀
  have hb (f) (hf : f∈s) : weight f ≤ ((H*t)^2)⁻¹ := by
    obtain ⟨k,l,hk,hl,-,hn⟩ := (hs f hf).2.2
    have hd : (H*t)^4 ≤ |((discr f : ℤ) : ℝ)| := by
      calc
        _ ≤ |l|^4 := pow_le_pow_left₀ hX.le hl.le 4
        _ ≤ 4*|l|^4 := by nlinarith only [pow_nonneg (abs_nonneg l) 4]
        _ ≤ _ := normal_disc_ge hk hn
    unfold weight
    calc
      _ ≤ ((H*t)^4) ^ (-(1:ℝ)/2) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hX _) hd (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast (H*t) 4, ← Real.rpow_mul hX.le]
        rw [show ((4:ℕ):ℝ) * (-(1:ℝ)/2) = -(2:ℝ) by norm_num,
          Real.rpow_neg hX.le, Real.rpow_two]
  calc
    _ ≤ (s.card : ℝ)*((H*t)^2)⁻¹ := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum hb
    _ ≤ ((162000000*(8*H*t)^4)*(1680/t))*((H*t)^2)⁻¹ :=
      mul_le_mul_of_nonneg_right (card_normal_shell s H t hH ht₀ ht₁ hs) (by positivity)
    _ = _ := by
      unfold sumConst
      field_simp [hH.ne',ht₀.ne'] <;> ring

/-- A finite cover by dyadic shells with geometrically decaying weight. -/
theorem sum_dyadic {α : Type} (s : Finset α) (w : α→ℝ) (P : ℕ→α→Prop)
    [∀ n, DecidablePred (P n)] (hw : ∀ a∈s, 0≤w a)
    (M : ℝ) (hM : 0≤M) (hc : ∀ f∈s, ∃ n, P n f)
    (hb : ∀ n, (∑ f∈s.filter (P n), w f) ≤ M*(1/2:ℝ)^n) : (∑ f∈s,w f) ≤ 2*M := by
  classical
  let g (f : α) := if hf : f∈s then (hc f hf).choose else 0
  let t := s.image g
  have hP (f) (hf : f∈s) : P (g f) f := by simpa only [g,dif_pos hf] using (hc f hf).choose_spec
  rw [← Finset.sum_fiberwise_of_maps_to (t:=t) (fun f hf => Finset.mem_image_of_mem _ hf) w]
  calc
    _ ≤ ∑ n∈t, M*(1/2:ℝ)^n := by
      apply Finset.sum_le_sum
      intro n _
      have hsub : s.filter (fun f => g f=n) ⊆ s.filter (P n) := by
        intro f hf
        obtain ⟨hf,hn⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_filter.mpr ⟨hf,hn ▸ hP f hf⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f hf _ => hw f (Finset.mem_filter.mp hf).1)).trans (hb n)
    _ = M*(∑ n∈t,(1/2:ℝ)^n) := by rw [Finset.mul_sum]
    _ ≤ 2*M := by
      have h := (summable_geometric_of_abs_lt_one (r:=(1/2:ℝ)) (by norm_num)).sum_le_tsum t
        (fun i _ => by positivity)
      rw [tsum_geometric_of_abs_lt_one (by norm_num)] at h
      norm_num at h
      linarith only [mul_le_mul_of_nonneg_left h hM]

theorem sum_height (s : Finset (F ℤ)) (H : ℝ) (hH : 0<H)
    (hs : ∀ f∈s, f.1≠0 ∧ discr f≠0 ∧ ht H (iF f)) :
    (∑ f∈s,weight f) ≤ 2*(sumConst*H^2) := by
  classical
  apply sum_dyadic s weight (fun n => inShell H ((1/2:ℝ)^n)) (fun f hf => by unfold weight; positivity)
    (sumConst*H^2) (by unfold sumConst; positivity)
  · intro f hf
    exact in_some_shell hH (hs f hf).1 (hs f hf).2.1 (hs f hf).2.2
  · intro n
    refine weight_shell _ H _ hH (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) ?_
    intro f hf
    obtain ⟨hf,hp⟩ := Finset.mem_filter.mp hf
    exact ⟨(hs f hf).2.1,(hs f hf).2.2,hp⟩

theorem cubics_height (H : ℕ) (f : F ℤ) (hf : f ∈ OMA.S_mo_287814.cubics H) :
    f.1≠0 ∧ discr f≠0 ∧ ht (H:ℝ) (iF f) := by
  have h := Finset.mem_filter.mp hf
  obtain ⟨ha,hr⟩ := Finset.mem_product.mp h.1
  obtain ⟨hb,hr⟩ := Finset.mem_product.mp hr
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hr
  have hcoord {z : ℤ} (hz : z ∈ Finset.Icc (-(H:ℤ)) (H:ℤ)) : |(z:ℝ)| ≤ H := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hz
    exact abs_le.mpr ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩
  exact ⟨h.2.1,h.2.2,hcoord ha,hcoord hb,hcoord hc,hcoord hd⟩

end Davenport287814

theorem OMA.solution : type_of% @OMA.S_mo_287814.main := by
  refine ⟨2 * Davenport287814.sumConst + 1, by unfold Davenport287814.sumConst; positivity, 1, ?_⟩
  intro H hH
  have hpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have h := Davenport287814.sum_height (OMA.S_mo_287814.cubics H) (H : ℝ) hpos
    (Davenport287814.cubics_height H)
  change (∑ f ∈ OMA.S_mo_287814.cubics H, Davenport287814.weight f) < _
  exact h.trans_lt (by nlinarith only [pow_pos hpos 2])
