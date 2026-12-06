import OMAStatements.S_mo_287814

/-!
A discriminant interval is L⁴ ≤ |D| ≤ 256 L⁴. On each height shell
B/16 ≤ height ≤ B, use integral changes of basis for L² ≤ B and
direct coefficient counts for B ≤ L². Both estimates allow reducible forms.
-/

open Finset
open scoped BigOperators

namespace Davenport

-- A binary cubic and a change of basis, written by their coefficients.
abbrev Vec (R : Type) := R × R

structure Form (R : Type) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

structure Frame (R : Type) where
  u : Vec R
  v : Vec R
  deriving DecidableEq

variable {R : Type}

def cross [Ring R] (u v : Vec R) : R := u.1 * v.2 - u.2 * v.1

def Frame.det [Ring R] (m : Frame R) : R := cross m.u m.v

def Frame.atv [Ring R] (m : Frame R) (z : Vec R) : Vec R :=
  (m.u.1*z.1 + m.v.1*z.2, m.u.2*z.1 + m.v.2*z.2)

def Frame.comp [Ring R] (m n : Frame R) : Frame R := ⟨m.atv n.u, m.atv n.v⟩

def Frame.adj [Ring R] (m : Frame R) : Frame R :=
  ⟨(m.v.2, -m.u.2), (-m.v.1, m.u.1)⟩

def Form.val [Ring R] (f : Form R) (z : Vec R) : R :=
  f.a*z.1^3 + f.b*z.1^2*z.2 + f.c*z.1*z.2^2 + f.d*z.2^3

def Form.disc [Ring R] (f : Form R) : R :=
  f.b^2*f.c^2 - 4*f.a*f.c^3 - 4*f.b^3*f.d - 27*f.a^2*f.d^2 + 18*f.a*f.b*f.c*f.d

def Form.scale [Ring R] (f : Form R) (k : R) : Form R := ⟨k*f.a,k*f.b,k*f.c,k*f.d⟩

def Form.sub [Ring R] (f : Form R) (m : Frame R) : Form R :=
  let (p,r) := m.u
  let (q,s) := m.v
  ⟨f.val (p,r),
   3*f.a*p^2*q + f.b*(p^2*s+2*p*q*r) + f.c*(2*p*r*s+q*r^2) + 3*f.d*r^2*s,
   3*f.a*p*q^2 + f.b*(2*p*q*s+q^2*r) + f.c*(p*s^2+2*q*r*s) + 3*f.d*r*s^2,
   f.val (q,s)⟩

theorem Form.ext {f g : Form R} (ha : f.a = g.a) (hb : f.b = g.b)
    (hc : f.c = g.c) (hd : f.d = g.d) : f = g := by
  cases f; cases g; congr

theorem Frame.ext {m n : Frame R} (hu : m.u = n.u) (hv : m.v = n.v) : m = n := by
  cases m; cases n; congr

theorem Form.eq_of_val [CommRing R] [IsDomain R] [CharZero R] {f g : Form R}
    (h : ∀ z, f.val z = g.val z) : f = g := by
  have ha : f.a = g.a := by simpa [Form.val] using h (1,0)
  have hd : f.d = g.d := by simpa [Form.val] using h (0,1)
  have hp : f.b + f.c = g.b + g.c := by
    have hh := h (1,1)
    simp [Form.val] at hh
    linear_combination hh - ha - hd
  have hm : -f.b + f.c = -g.b + g.c := by
    have hh := h (1,-1)
    simp [Form.val] at hh
    linear_combination hh - ha + hd
  have hb : (2:R) * (f.b-g.b) = 0 := by linear_combination hp - hm
  have hc : (2:R) * (f.c-g.c) = 0 := by linear_combination hp + hm
  have h2 : (2:R) ≠ 0 := by norm_cast
  exact Form.ext ha (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left h2))
    (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left h2)) hd

@[simp] theorem Form.sub_val [CommRing R] (f : Form R) (m : Frame R) (z : Vec R) :
    (f.sub m).val z = f.val (m.atv z) := by
  rcases m with ⟨⟨p,r⟩,⟨q,s⟩⟩
  simp [Form.sub, Form.val, Frame.atv]
  ring

@[simp] theorem Form.scale_val [CommRing R] (f : Form R) (k : R) (z : Vec R) :
    (f.scale k).val z = k * f.val z := by simp [Form.scale, Form.val]; ring

@[simp] theorem Frame.comp_atv [CommRing R] (m n : Frame R) (z : Vec R) :
    (m.comp n).atv z = m.atv (n.atv z) := by
  apply Prod.ext <;> simp [Frame.comp, Frame.atv] <;> ring

@[simp] theorem Frame.cross_atv [CommRing R] (m : Frame R) (u v : Vec R) :
    cross (m.atv u) (m.atv v) = m.det * cross u v := by
  simp [Frame.atv, Frame.det, cross]; ring

@[simp] theorem Frame.comp_det [CommRing R] (m n : Frame R) :
    (m.comp n).det = m.det * n.det := Frame.cross_atv ..

@[simp] theorem Frame.adj_det [CommRing R] (m : Frame R) : m.adj.det = m.det := by
  simp [Frame.adj, Frame.det, cross]; ring

@[simp] theorem Frame.atv_adj [CommRing R] (m : Frame R) (z : Vec R) :
    m.atv (m.adj.atv z) = (m.det*z.1,m.det*z.2) := by
  apply Prod.ext <;> simp [Frame.adj, Frame.atv, Frame.det, cross] <;> ring

theorem Form.sub_comp [CommRing R] [IsDomain R] [CharZero R]
    (f : Form R) (m n : Frame R) : (f.sub m).sub n = f.sub (m.comp n) := by
  apply Form.eq_of_val; intro z; simp

theorem Form.scale_sub [CommRing R] [IsDomain R] [CharZero R]
    (f : Form R) (m : Frame R) (k : R) : (f.scale k).sub m = (f.sub m).scale k := by
  apply Form.eq_of_val; intro z; simp

@[simp] theorem Form.disc_scale [CommRing R] (f : Form R) (k : R) :
    (f.scale k).disc = k^4*f.disc := by simp [Form.scale, Form.disc]; ring

def Form.hp [Ring R] (f : Form R) : R := f.b^2 - 3*f.a*f.c
def Form.hq [Ring R] (f : Form R) : R := f.b*f.c - 9*f.a*f.d
def Form.hr [Ring R] (f : Form R) : R := f.c^2 - 3*f.b*f.d

theorem Form.disc_hessian [CommRing R] (f : Form R) :
    3*f.disc = 4*f.hp*f.hr - f.hq^2 := by
  simp [Form.disc, Form.hp, Form.hq, Form.hr]; ring

set_option maxHeartbeats 2000000 in
@[simp] theorem Form.disc_sub [CommRing R] [IsDomain R] [CharZero R]
    (f : Form R) (m : Frame R) : (f.sub m).disc = m.det^6*f.disc := by
  rcases m with ⟨⟨p,r⟩,⟨q,s⟩⟩
  let m : Frame R := ⟨(p,r),(q,s)⟩
  change (f.sub m).disc = m.det^6*f.disc
  have hP : (f.sub m).hp = m.det^2*(f.hp*p^2+f.hq*p*r+f.hr*r^2) := by
    simp [m, Form.hp, Form.hq, Form.hr, Form.sub, Form.val, Frame.det, cross]; ring
  have hQ : (f.sub m).hq = m.det^2*(2*f.hp*p*q+f.hq*(p*s+q*r)+2*f.hr*r*s) := by
    simp [m, Form.hp, Form.hq, Form.hr, Form.sub, Form.val, Frame.det, cross]; ring
  have hR : (f.sub m).hr = m.det^2*(f.hp*q^2+f.hq*q*s+f.hr*s^2) := by
    simp [m, Form.hp, Form.hq, Form.hr, Form.sub, Form.val, Frame.det, cross]; ring
  apply mul_left_cancel₀ (show (3:R) ≠ 0 by norm_num)
  rw [Form.disc_hessian, hP, hQ, hR, show (3:R)* (m.det^6*f.disc) =
    m.det^6*(3*f.disc) by ring, Form.disc_hessian]
  simp [m, Frame.det, cross]
  generalize f.hp = P, f.hq = Q, f.hr = T
  ring

def Form.real (f : Form ℤ) : Form ℝ := ⟨f.a,f.b,f.c,f.d⟩

def Vec.real (z : Vec ℤ) : Vec ℝ := ((z.1:ℝ),(z.2:ℝ))

def Frame.real (m : Frame ℤ) : Frame ℝ := ⟨Vec.real m.u, Vec.real m.v⟩

@[simp] theorem Frame.real_det (m : Frame ℤ) : m.real.det = (m.det : ℝ) := by
  simp [Frame.real, Frame.det, Vec.real, cross]

@[simp] theorem Form.real_disc (f : Form ℤ) : f.real.disc = (f.disc : ℝ) := by
  simp [Form.real, Form.disc]

@[simp] theorem Form.real_sub (f : Form ℤ) (m : Frame ℤ) : (f.sub m).real = f.real.sub m.real := by
  rcases f with ⟨a,b,c,d⟩
  rcases m with ⟨⟨p,r⟩,⟨q,s⟩⟩
  simp [Form.real, Form.sub, Form.val, Frame.real, Vec.real]

end Davenport

namespace Davenport

open Polynomial Filter in
-- Normal forms over the reals, according to the sign of the discriminant.
private theorem monic_cubic_pos (b c d : ℝ) : ∃ x : ℝ, 0 ≤ x^3+b*x^2+c*x+d := by
  let p := C (1:ℝ) * X^3 + C b * X^2 + C c * X + C d
  have hp : 0 < p.degree := by rw [show p.degree = 3 from degree_cubic one_ne_zero]; decide
  have hl : 0 ≤ p.leadingCoeff := by rw [show p.leadingCoeff = 1 from leadingCoeff_cubic one_ne_zero]; norm_num
  obtain ⟨x,hx⟩ := ((p.tendsto_atTop_of_leadingCoeff_nonneg hp hl).eventually_ge_atTop 0).exists
  exact ⟨x, by simpa [p] using hx⟩

private theorem real_cubic_root (f : Form ℝ) (ha : f.a ≠ 0) :
    ∃ r : ℝ, f.val (r,1) = 0 := by
  let b := f.b / f.a
  let c := f.c / f.a
  let d := f.d / f.a
  let g (x : ℝ) := x^3+b*x^2+c*x+d
  have hg : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨x,hx⟩ := monic_cubic_pos (-b) c (-d)
  obtain ⟨y,hy⟩ := monic_cubic_pos b c d
  have hn : g (-x) ≤ 0 := by dsimp [g]; linarith
  obtain ⟨r,hr⟩ := intermediate_value_univ (-x) y hg (show 0 ∈ Set.Icc (g (-x)) (g y) from ⟨hn,hy⟩)
  use r
  dsimp [g,b,c,d] at hr
  field_simp at hr
  simp [Form.val]
  linear_combination hr

def model (s : Bool) : Form ℝ := if s then ⟨0,1,1,0⟩ else ⟨1,0,1,0⟩

theorem model_val (s : Bool) (x y : ℝ) : (model s).val (x,y) =
    if s then x*y*(x+y) else x*(x^2+y^2) := by
  cases s <;> simp [model, Form.val] <;> ring

theorem model_disc (s : Bool) : (model s).disc = if s then 1 else -4 := by
  cases s <;> norm_num [model, Form.disc]

def Frame.dilate (g : Frame ℝ) (k : ℝ) : Frame ℝ :=
  ⟨(k*g.u.1,k*g.u.2),(k*g.v.1,k*g.v.2)⟩

theorem Frame.det_dilate (g : Frame ℝ) (k : ℝ) : (g.dilate k).det = k^2*g.det := by
  simp [Frame.dilate, Frame.det, cross]; ring

theorem Form.sub_dilate (f : Form ℝ) (g : Frame ℝ) (k : ℝ) :
    f.sub (g.dilate k) = (f.sub g).scale (k^3) := by
  apply Form.eq_of_val
  intro z
  simp only [Form.scale_val, Form.sub_val]
  simp [Form.val, Frame.dilate, Frame.atv]
  ring

private theorem choose_normalization (f : Form ℝ) (hf : f.disc ≠ 0)
    (h : ∃ s g k, f = ((model s).sub g).scale k) :
    ∃ (s : Bool) (g : Frame ℝ) (k : ℝ), |g.det| = 1 ∧ f = ((model s).sub g).scale k := by
  obtain ⟨s,g,k,rfl⟩ := h
  have hg : g.det ≠ 0 := by rintro h; simp [h] at hf
  let w := Real.sqrt |g.det|
  have hw : 0 < w := Real.sqrt_pos.2 (abs_pos.2 hg)
  have hw2 : w^2 = |g.det| := Real.sq_sqrt (abs_nonneg _)
  refine ⟨s, g.dilate w⁻¹, k*w^3, ?_, ?_⟩
  · rw [Frame.det_dilate, abs_mul, abs_of_nonneg (sq_nonneg _), ← hw2]
    field_simp
  · rw [Form.sub_dilate]
    apply Form.eq_of_val
    intro z
    simp only [Form.scale_val]
    field_simp

private theorem rough_normal_of_a_ne (f : Form ℝ) (ha : f.a ≠ 0) (hf : f.disc ≠ 0) :
    ∃ s g k, f = ((model s).sub g).scale k := by
  obtain ⟨r,hr⟩ := real_cubic_root f ha
  let A := f.a
  let B := f.b + 3*f.a*r
  let C := f.c + 2*f.b*r + 3*f.a*r^2
  have hfac (x y : ℝ) : f.val (x,y) =
      (x-r*y)*(A*(x-r*y)^2+B*(x-r*y)*y+C*y^2) := by
    simp only [Form.val, Prod.fst, Prod.snd, one_pow, mul_one] at hr
    simp [Form.val, A, B, C]
    linear_combination y^3 * hr
  let T : Frame ℝ := ⟨(1,0),(r,1)⟩
  have hT : (f.sub T) = ⟨A,B,C,0⟩ := by
    apply Form.eq_of_val
    rintro ⟨x,y⟩
    simp only [Form.sub_val]
    change f.val (1*x+r*y,0*x+1*y) = _
    rw [hfac]
    simp [Form.val]; ring
  have hdet : T.det = 1 := by norm_num [T, Frame.det, cross]
  have hD : f.disc = C^2*(B^2-4*A*C) := by
    rw [← show (f.sub T).disc = f.disc by simp [hdet], hT]
    simp [Form.disc]; ring
  have hC : C ≠ 0 := by rintro h; simp [hD, h] at hf
  have hE : (4*A*C-B^2) / (4*C^2) ≠ 0 := by
    apply div_ne_zero _ (by positivity)
    intro h
    have hh : B^2-4*A*C = 0 := by linarith
    simp [hD, hh] at hf
  let E := (4*A*C-B^2) / (4*C^2)
  let t := B / (2*C)
  let k := Real.sqrt |E|
  have hk : 0 < k := Real.sqrt_pos.2 (abs_pos.2 hE)
  have hk2 : k^2 = |E| := Real.sq_sqrt (abs_nonneg _)
  have hsq (x y : ℝ) : A*x^2+B*x*y+C*y^2 = C*((y+t*x)^2+E*x^2) := by
    dsimp [t,E]; field_simp; ring
  by_cases h : 0 ≤ E
  · have hK : k^2 = E := hk2.trans (abs_of_nonneg h)
    let g : Frame ℝ := ⟨(k,t),(-k*r,1-t*r)⟩
    refine ⟨false,g,C/k, Form.eq_of_val ?_⟩
    rintro ⟨x,y⟩
    rw [hfac, hsq, Form.scale_val, Form.sub_val]
    simp [g, Frame.atv, model_val]
    rw [← hK]
    field_simp
    ring
  · have hK : k^2 = -E := hk2.trans (abs_of_neg (lt_of_not_ge h))
    let g : Frame ℝ := ⟨(2*k,t-k),(-2*k*r,1-(t-k)*r)⟩
    refine ⟨true,g,C/(2*k), Form.eq_of_val ?_⟩
    rintro ⟨x,y⟩
    rw [hfac, hsq, Form.scale_val, Form.sub_val]
    simp [g, Frame.atv, model_val]
    rw [show E = -k^2 by linarith]
    field_simp
    ring

def probes (i : Fin 4) : Frame ℤ :=
  if i = 0 then ⟨(1,0),(0,1)⟩ else if i = 1 then ⟨(0,1),(-1,0)⟩
  else if i = 2 then ⟨(1,1),(0,1)⟩ else ⟨(1,-1),(0,1)⟩

@[simp] theorem probes_det (i : Fin 4) : (probes i).det = 1 := by
  fin_cases i <;> decide

def Form.height (f : Form ℝ) : ℝ := max |f.a| (max |f.b| (max |f.c| |f.d|))

theorem Form.height_le {f : Form ℝ} {B : ℝ} :
    f.height ≤ B ↔ |f.a| ≤ B ∧ |f.b| ≤ B ∧ |f.c| ≤ B ∧ |f.d| ≤ B := by
  simp only [Form.height, max_le_iff]

theorem Form.probe (f : Form ℝ) (B : ℝ) (h : B / 2 ≤ f.height) :
    ∃ i : Fin 4, B / 8 ≤ |(f.sub (probes i).real).a| := by
  by_contra! hn
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  have hm0 : probes 0 = ⟨(1,0),(0,1)⟩ := by decide
  have hm1 : probes 1 = ⟨(0,1),(-1,0)⟩ := by decide
  have hm2 : probes 2 = ⟨(1,1),(0,1)⟩ := by decide
  have hm3 : probes 3 = ⟨(1,-1),(0,1)⟩ := by decide
  rw [hm0] at h0
  rw [hm1] at h1
  rw [hm2] at h2
  rw [hm3] at h3
  norm_num [Form.sub, Form.val, Frame.real, Vec.real] at h0 h1 h2 h3
  simp only [abs_lt] at h0 h1 h2 h3
  simp only [Form.height, le_max_iff] at h
  have ha : |f.a| < B / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hb : |f.b| < B / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hc : |f.c| < B / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hd : |f.d| < B / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rcases h with h | h | h | h <;> linarith

private theorem exists_nonzero_probe (f : Form ℝ) (hf : f.disc ≠ 0) :
    ∃ i : Fin 4, (f.sub (probes i).real).a ≠ 0 := by
  have hp : 0 < f.height := by
    by_contra! hh
    obtain ⟨ha,hb,hc,hd⟩ := Form.height_le.1 hh
    rw [abs_nonpos_iff] at ha hb hc hd
    simp [Form.disc, ha,hb,hc,hd] at hf
  obtain ⟨i,hi⟩ := f.probe f.height (by linarith)
  exact ⟨i, abs_pos.1 (by linarith)⟩

theorem Form.sub_adj [CommRing R] [IsDomain R] [CharZero R]
    (f : Form R) (m : Frame R) (h : m.det = 1) : (f.sub m).sub m.adj = f := by
  apply Form.eq_of_val; intro z; simp [h]

theorem Form.normal (f : Form ℝ) (hf : f.disc ≠ 0) :
    ∃ (s : Bool) (g : Frame ℝ) (k : ℝ), |g.det| = 1 ∧ f = ((model s).sub g).scale k := by
  apply choose_normalization f hf
  obtain ⟨i,hi⟩ := exists_nonzero_probe f hf
  let m := (probes i).real
  have hm : m.det = 1 := by simp [m]
  obtain ⟨s,g,k,hg⟩ := rough_normal_of_a_ne (f.sub m) hi (by simpa [hm])
  refine ⟨s,g.comp m.adj,k,?_⟩
  simpa only [Form.sub_adj f m hm, Form.scale_sub, Form.sub_comp] using congrArg (·.sub m.adj) hg

end Davenport

namespace Davenport

-- Finite interval and fiber counts.
noncomputable def intBox (x : ℝ) : Finset ℤ := Finset.Icc (-⌊x⌋) ⌊x⌋

theorem mem_intBox {x : ℝ} {n : ℤ} : n ∈ intBox x ↔ |(n : ℝ)| ≤ x := by
  simp only [intBox, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1,h2⟩
    have h1' : -n ≤ ⌊x⌋ := by omega
    have h1'' := Int.le_floor.1 h1'
    push_cast at h1''
    exact ⟨by linarith, Int.le_floor.1 h2⟩
  · rintro ⟨h1,h2⟩
    have h1' : -(n:ℝ) ≤ x := by linarith
    have h1'' : -n ≤ ⌊x⌋ := Int.le_floor.2 (by simpa using h1')
    exact ⟨by omega, Int.le_floor.2 h2⟩

theorem card_int_diam (s : Finset ℤ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ∈ s, ∀ y ∈ s, |(x:ℝ)-y| ≤ D) : (s.card : ℝ) ≤ D+1 := by
  by_cases hs : s.Nonempty
  · let a := s.min' hs
    let b := s.max' hs
    have ha : a ∈ s := s.min'_mem hs
    have hb : b ∈ s := s.max'_mem hs
    have hab : a ≤ b := s.min'_le _ hb
    have hcard := card_le_card (t := Icc a b) (fun x hx ↦
      mem_Icc.2 ⟨s.min'_le _ hx, s.le_max' _ hx⟩ : s ⊆ Icc a b)
    have hc : (s.card : ℤ) ≤ b + 1 - a := by
      exact_mod_cast (show (s.card : ℤ) ≤ ((Icc a b).card : ℤ) from by exact_mod_cast hcard).trans_eq
        (Int.card_Icc_of_le a b (by omega))
    have hbc := (abs_le.1 (h b hb a ha)).2
    have hc' : (s.card : ℝ) ≤ (b:ℝ)+1-(a:ℝ) := by exact_mod_cast hc
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.1 hs]
    linarith

theorem intBox_card {D : ℝ} (hD : 0 ≤ D) : ((intBox D).card : ℝ) ≤ 2*D+1 := by
  apply card_int_diam _ (by linarith)
  intro x hx y hy
  have hx' := abs_le.1 (mem_intBox.1 hx)
  have hy' := abs_le.1 (mem_intBox.1 hy)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem card_spaced {α : Type*} (s : Finset α) (f : α → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ∈ s, |f x| ≤ D)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ |f x - f y|) : (s.card : ℝ) ≤ 2*D+2 := by
  let k (a : α) := ⌊f a⌋
  have hlo (a : α) : (k a : ℝ) ≤ f a := Int.floor_le _
  have hhi (a : α) : f a < (k a : ℝ) + 1 := Int.lt_floor_add_one _
  have hi : Set.InjOn k (s : Set α) := by
    intro x hx y hy he
    by_contra hne
    have hh : (k x : ℝ) = k y := by exact_mod_cast he
    have hh' : |f x - f y| < 1 := abs_lt.2 ⟨by linarith [hlo x, hhi y], by linarith [hlo y, hhi x]⟩
    exact (not_le_of_gt hh') (hsep x hx y hy hne)
  rw [← Finset.card_image_of_injOn hi, show 2*D+2 = (2*D+1)+1 by ring]
  apply card_int_diam _ (by linarith)
  simp only [Finset.mem_image]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hx' := abs_le.1 (h x hx)
  have hy' := abs_le.1 (h y hy)
  exact abs_le.2 ⟨by linarith [hlo y, hhi x], by linarith [hlo x, hhi y]⟩

noncomputable def Form.box (A B C D : ℝ) : Finset (Form ℤ) :=
  (intBox A ×ˢ intBox B ×ˢ intBox C ×ˢ intBox D).map
    ⟨fun p ↦ ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩, by
      rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
      cases h; rfl⟩

theorem Form.mem_box {f : Form ℤ} {A B C D : ℝ} :
    f ∈ Form.box A B C D ↔ |f.real.a| ≤ A ∧ |f.real.b| ≤ B ∧ |f.real.c| ≤ C ∧ |f.real.d| ≤ D := by
  constructor
  · intro h
    obtain ⟨p,hp,hf⟩ := Finset.mem_map.1 h
    change (⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩ : Form ℤ) = f at hf
    subst f
    simpa [Form.real, mem_intBox] using hp
  · intro h
    refine Finset.mem_map.2 ⟨(f.a,f.b,f.c,f.d), ?_, ?_⟩
    · simpa [Form.real, mem_intBox] using h
    · cases f; rfl

theorem Form.card_box {A B C D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    ((Form.box A B C D).card : ℝ) ≤ (2*A+1)*(2*B+1)*(2*C+1)*(2*D+1) := by
  simp only [Form.box, Finset.card_map, Finset.card_product, Nat.cast_mul]
  calc
    _ ≤ (2*A+1)*((2*B+1)*((2*C+1)*(2*D+1))) := by
      gcongr <;> exact intBox_card (by assumption)
    _ = _ := by ring

theorem card_by_fibers {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (C : β → ℝ)
    (h : ∀ b ∈ s.image f, ((s.filter fun a ↦ f a = b).card : ℝ) ≤ C b) :
    (s.card : ℝ) ≤ ∑ b ∈ s.image f, C b := by
  rw [Finset.card_eq_sum_card_image f s, Nat.cast_sum]
  exact Finset.sum_le_sum h

theorem card_uniform_fibers {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) {C : ℝ}
    (h : ∀ b ∈ s.image f, ((s.filter fun a ↦ f a = b).card : ℝ) ≤ C) :
    (s.card : ℝ) ≤ (s.image f).card * C := by
  simpa [nsmul_eq_mul] using card_by_fibers s f (fun _ ↦ C) h

theorem card_cover {α β : Type*} [DecidableEq α] (s : Finset α) (t : Finset β) (f : β → Finset α)
    (h : ∀ a ∈ s, ∃ i ∈ t, a ∈ f i) :
    (s.card : ℝ) ≤ ∑ i ∈ t, ((f i).card : ℝ) := by
  have h1 : s ⊆ t.biUnion f := fun a ha ↦ Finset.mem_biUnion.2 (h a ha)
  exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_biUnion_le)

theorem card_partition {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p]
    {A B : ℝ} (ha : ((s.filter p).card : ℝ) ≤ A) (hb : ((s.filter fun a ↦ ¬ p a).card : ℝ) ≤ B) :
    (s.card : ℝ) ≤ A+B := by
  have hc := congrArg (fun n : ℕ ↦ (n : ℝ)) (s.card_filter_add_card_filter_not p)
  push_cast at hc
  linarith

def vsize (u : Vec ℝ) : ℝ := max |u.1| |u.2|

theorem vsize_le {u : Vec ℝ} {a : ℝ} : vsize u ≤ a ↔ |u.1| ≤ a ∧ |u.2| ≤ a := max_le_iff

theorem vsize_nonneg (u : Vec ℝ) : 0 ≤ vsize u := (abs_nonneg _).trans (le_max_left ..)

theorem vsize_pos {u : Vec ℝ} (h : u ≠ (0,0)) : 0 < vsize u := by
  by_contra! hn
  have hh := vsize_le.1 hn
  simp only [abs_nonpos_iff] at hh
  exact h (Prod.ext hh.1 hh.2)

private theorem abs_add4_le (a b c d : ℝ) : |a+b+c+d| ≤ |a|+|b|+|c|+|d| := by
  linarith [abs_add_le (a+b+c) d, abs_add_le (a+b) c, abs_add_le a b]

theorem Form.val_bound (f : Form ℝ) (u : Vec ℝ) {B X : ℝ}
    (hB : 0 ≤ B) (hf : f.height ≤ B) (hu : vsize u ≤ X) : |f.val u| ≤ 4*B*X^3 := by
  obtain ⟨ha,hb,hc,hd⟩ := Form.height_le.1 hf
  obtain ⟨hx,hy⟩ := vsize_le.1 hu
  have hX := (abs_nonneg u.1).trans hx
  unfold Form.val
  refine (abs_add4_le ..).trans ?_
  simp only [abs_mul, abs_pow]
  calc
    _ ≤ B*X^3 + B*X^2*X + B*X*X^2 + B*X^3 := by gcongr
    _ = _ := by ring

private theorem cross_term_bound {p r q s U V : ℝ}
    (hp : |p| ≤ U) (hr : |r| ≤ U) (hq : |q| ≤ V) (hs : |s| ≤ V) :
    |p^2*s+2*p*q*r| ≤ 3*U^2*V := by
  have hU := (abs_nonneg p).trans hp
  have hV := (abs_nonneg q).trans hq
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  calc
    _ ≤ U^2*V + 2*U*V*U := by gcongr
    _ = _ := by ring

theorem Form.b_bound (f : Form ℝ) (m : Frame ℝ) {B U V : ℝ}
    (hB : 0 ≤ B) (hf : f.height ≤ B) (hu : vsize m.u ≤ U) (hv : vsize m.v ≤ V) :
    |(f.sub m).b| ≤ 12*B*U^2*V := by
  rcases m with ⟨⟨p,r⟩,⟨q,s⟩⟩
  obtain ⟨ha,hb,hc,hd⟩ := Form.height_le.1 hf
  obtain ⟨hp,hr⟩ := vsize_le.1 hu
  obtain ⟨hq,hs⟩ := vsize_le.1 hv
  have hU : 0 ≤ U := (abs_nonneg _).trans hp
  have hV : 0 ≤ V := (abs_nonneg _).trans hq
  have h1 : |p^2*s+2*p*q*r| ≤ 3*U^2*V := cross_term_bound hp hr hq hs
  have h2 : |2*p*r*s+q*r^2| ≤ 3*U^2*V := by
    convert cross_term_bound hr hp hs hq using 2 <;> ring
  change |3*f.a*p^2*q + f.b*(p^2*s+2*p*q*r) + f.c*(2*p*r*s+q*r^2) + 3*f.d*r^2*s| ≤ _
  refine (abs_add4_le ..).trans ?_
  simp only [abs_mul, abs_pow, abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)]
  calc
    _ ≤ 3*B*U^2*V+B*(3*U^2*V)+B*(3*U^2*V)+3*B*U^2*V := by gcongr
    _ = _ := by ring

theorem Form.sub_bounds (f : Form ℝ) (m : Frame ℝ) {B U V : ℝ}
    (hB : 0 ≤ B) (hf : f.height ≤ B) (hu : vsize m.u ≤ U) (hv : vsize m.v ≤ V) :
    |(f.sub m).a| ≤ 4*B*U^3 ∧ |(f.sub m).b| ≤ 12*B*U^2*V ∧
    |(f.sub m).c| ≤ 12*B*U*V^2 ∧ |(f.sub m).d| ≤ 4*B*V^3 := by
  refine ⟨f.val_bound m.u hB hf hu, f.b_bound m hB hf hu hv, ?_, f.val_bound m.v hB hf hv⟩
  have hC : (f.sub m).c = (f.sub ⟨m.v,m.u⟩).b := by
    rcases m with ⟨⟨p,r⟩,⟨q,s⟩⟩
    simp [Form.sub]; ring
  rw [hC, show 12*B*U*V^2 = 12*B*V^2*U by ring]
  exact f.b_bound ⟨m.v,m.u⟩ hB hf hv hu

end Davenport

namespace Davenport

variable {R : Type}

-- Reducing a unimodular lattice basis using a shortest vector.
def vscale [Ring R] (k : R) (u : Vec R) : Vec R := (k*u.1,k*u.2)

def vdiff [Ring R] (u v : Vec R) : Vec R := (u.1-v.1,u.2-v.2)

@[simp] theorem Frame.atv_scale [CommRing R] (m : Frame R) (x : Vec R) (k : R) :
    m.atv (vscale k x) = vscale k (m.atv x) := by
  apply Prod.ext <;> simp [Frame.atv,vscale] <;> ring

@[simp] theorem Frame.atv_diff [CommRing R] (m : Frame R) (x y : Vec R) :
    m.atv (vdiff x y) = vdiff (m.atv x) (m.atv y) := by
  apply Prod.ext <;> simp [Frame.atv,vdiff] <;> ring

@[simp] theorem Frame.adj_atv [CommRing R] (m : Frame R) (z : Vec R) :
    m.adj.atv (m.atv z) = vscale m.det z := by
  apply Prod.ext <;> simp [Frame.adj, Frame.atv, Frame.det, cross, vscale] <;> ring

@[simp] theorem Vec.real_scale (z : Vec ℤ) (k : ℤ) :
    (vscale k z).real = vscale (k:ℝ) (Vec.real z) := by simp [Vec.real, vscale]

@[simp] theorem Vec.real_diff (z w : Vec ℤ) :
    (vdiff z w).real = vdiff (Vec.real z) (Vec.real w) := by simp [Vec.real, vdiff]

@[simp] theorem Vec.real_cross (z w : Vec ℤ) :
    cross (Vec.real z) (Vec.real w) = ((cross z w : ℤ) : ℝ) := by simp [cross, Vec.real]

@[simp] theorem Frame.real_atv (m : Frame ℤ) (z : Vec ℤ) :
    (m.atv z).real = m.real.atv (Vec.real z) := by simp [Vec.real, Frame.real, Frame.atv]

theorem vsize_scale (k : ℝ) (z : Vec ℝ) : vsize (vscale k z) = |k| * vsize z := by
  simp [vsize, vscale, abs_mul, mul_max_of_nonneg, abs_nonneg]

theorem Frame.atv_bound (g : Frame ℝ) (z : Vec ℝ) :
    vsize (g.atv z) ≤ (vsize g.u + vsize g.v)*vsize z := by
  rw [add_mul]
  have hz1 : |z.1| ≤ vsize z := le_max_left ..
  have hz2 : |z.2| ≤ vsize z := le_max_right ..
  have hu1 : |g.u.1| ≤ vsize g.u := le_max_left ..
  have hu2 : |g.u.2| ≤ vsize g.u := le_max_right ..
  have hv1 : |g.v.1| ≤ vsize g.v := le_max_left ..
  have hv2 : |g.v.2| ≤ vsize g.v := le_max_right ..
  apply vsize_le.2
  constructor
  · refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_mul hu1 hz1 (abs_nonneg _) (vsize_nonneg _))
      (mul_le_mul hv1 hz2 (abs_nonneg _) (vsize_nonneg _))
  · refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_mul hu2 hz1 (abs_nonneg _) (vsize_nonneg _))
      (mul_le_mul hv2 hz2 (abs_nonneg _) (vsize_nonneg _))

theorem Frame.atv_inj (g : Frame ℝ) (hg : g.det ≠ 0) : Function.Injective g.atv := by
  intro x y h
  have h' := congrArg g.adj.atv h
  simp only [Frame.adj_atv] at h'
  exact Prod.ext (mul_left_cancel₀ hg (congrArg Prod.fst h')) (mul_left_cancel₀ hg (congrArg Prod.snd h'))

theorem Vec.real_inj : Function.Injective Vec.real := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [Vec.real] at h1 h2
  simp [h1,h2]

private theorem short_vec (g : Frame ℝ) (hg : |g.det| = 1) :
    ∃ u : Vec ℤ, u ≠ (0,0) ∧ ∀ z : Vec ℤ, z ≠ (0,0) →
      vsize (g.atv (Vec.real u)) ≤ vsize (g.atv (Vec.real z)) := by
  classical
  let N := vsize g.u
  let A := vsize g.adj.u + vsize g.adj.v
  let S := (intBox (A*N) ×ˢ intBox (A*N)).filter (· ≠ ((0,0) : Vec ℤ))
  have hbound (z : Vec ℤ) (hz : z ≠ (0,0)) (h : vsize (g.atv (Vec.real z)) ≤ N) : z ∈ S := by
    have h' := g.adj.atv_bound (g.atv (Vec.real z))
    rw [Frame.adj_atv, vsize_scale, hg, one_mul] at h'
    have hA : 0 ≤ A := add_nonneg (vsize_nonneg _) (vsize_nonneg _)
    obtain ⟨h1,h2⟩ := vsize_le.1 (h'.trans (mul_le_mul_of_nonneg_left h hA))
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨mem_intBox.2 h1, mem_intBox.2 h2⟩,hz⟩
  have he : ((1,0) : Vec ℤ) ∈ S := by
    apply hbound _ (by decide)
    have he' : g.atv (Vec.real (1,0)) = g.u := by
      apply Prod.ext <;> simp [Frame.atv,Vec.real]
    simp [he', N]
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image S (fun z ↦ vsize (g.atv (Vec.real z))) ⟨_, he⟩
  refine ⟨u,(Finset.mem_filter.1 hu).2,?_⟩
  intro z hz
  by_cases h : vsize (g.atv (Vec.real z)) ≤ N
  · exact hm z (hbound z hz h)
  · have he' : g.atv (Vec.real (1,0)) = g.u := by
      apply Prod.ext <;> simp [Frame.atv,Vec.real]
    have hN : vsize (g.atv (Vec.real u)) ≤ N := by simpa [he', N] using hm _ he
    exact hN.trans (le_of_not_ge h)

private theorem short_primitive (g : Frame ℝ) (hg : g.det ≠ 0) {u : Vec ℤ}
    (hu : u ≠ (0,0)) (hmin : ∀ z : Vec ℤ, z ≠ (0,0) → vsize (g.atv (Vec.real u)) ≤ vsize (g.atv (Vec.real z))) :
    Int.gcd u.1 u.2 = 1 := by
  have hpos : 0 < Int.gcd u.1 u.2 := by
    by_contra! hs
    have he : Int.gcd u.1 u.2 = 0 := by omega
    rw [Int.gcd_eq_zero_iff] at he
    exact hu (Prod.ext he.1 he.2)
  obtain ⟨x,y,hxy,hx,hy⟩ := Int.exists_gcd_one hpos
  let z : Vec ℤ := (x,y)
  have hk : u = vscale (Int.gcd u.1 u.2 : ℤ) z := Prod.ext (by simpa [z, vscale,mul_comm] using hx) (by simpa [z,vscale,mul_comm] using hy)
  have hz : z ≠ (0,0) := by
    intro hh
    apply hu
    simpa [hh,vscale] using hk
  have hR : 0 < vsize (g.atv (Vec.real z)) := by
    apply vsize_pos
    intro hh
    have hzero : g.atv (Vec.real (0,0)) = (0,0) := by
      apply Prod.ext <;> simp [Frame.atv,Vec.real]
    exact hz (Vec.real_inj (g.atv_inj hg (hh.trans hzero.symm)))
  have hmul : vsize (g.atv (Vec.real u)) = (Int.gcd u.1 u.2 : ℝ)*vsize (g.atv (Vec.real z)) := by
    conv_lhs => rw [hk, Vec.real_scale, g.atv_scale, vsize_scale]
    simp
  have hle := (mul_le_mul_iff_left₀ hR).1 (show (Int.gcd u.1 u.2 : ℝ) * vsize (g.atv (Vec.real z)) ≤
      1*vsize (g.atv (Vec.real z)) by simpa [← hmul] using hmin z hz)
  have hle' : Int.gcd u.1 u.2 ≤ 1 := by exact_mod_cast hle
  omega

private theorem reduce_left (u v : Vec ℝ) (hu : 0 < |u.1|) (hxy : |u.2| ≤ |u.1|)
    (hd : |cross u v| = 1) :
    ∃ k : ℤ, vsize (vdiff v (vscale (k:ℝ) u)) ≤ 1/|u.1|+|u.1|/2 := by
  let k := round (v.1/u.1)
  let w := vdiff v (vscale (k:ℝ) u)
  have hw : |w.1| ≤ |u.1|/2 := by
    have he : w.1 = (v.1/u.1 - (k:ℝ))*u.1 := by
      change v.1 - (k:ℝ)*u.1 = _
      field_simp [abs_pos.1 hu]
    rw [he,abs_mul]
    have h := mul_le_mul_of_nonneg_right (abs_sub_round (v.1/u.1)) (abs_nonneg u.1)
    linarith
  have hd' : |cross u w| = 1 := by
    rw [show cross u w = cross u v by simp [w,vdiff,vscale,cross]; ring, hd]
  have hb : |u.1| * |w.2| ≤ 1+|u.1| * (|u.1|/2) := by
    rw [← abs_mul, show u.1*w.2 = cross u w + u.2*w.1 by simp [cross]]
    refine (abs_add_le ..).trans ?_
    rw [hd', abs_mul]
    gcongr
  refine ⟨k, vsize_le.2 ⟨?_,?_⟩⟩
  · exact hw.trans (le_add_of_nonneg_left (by positivity))
  · apply (mul_le_mul_iff_left₀ hu).1
    calc
      |w.2| * |u.1| = |u.1| * |w.2| := mul_comm ..
      _ ≤ 1+|u.1| * (|u.1|/2) := hb
      _ = (1/|u.1|+|u.1|/2)*|u.1| := by field_simp [abs_pos.1 hu]

private theorem reduce_v (u v : Vec ℝ) (hd : |cross u v| = 1) :
    ∃ k : ℤ, vsize (vdiff v (vscale (k:ℝ) u)) ≤ 1/vsize u+vsize u/2 := by
  have hu : 0 < vsize u := vsize_pos (by rintro rfl; simp [cross] at hd)
  by_cases h : |u.2| ≤ |u.1|
  · rw [vsize, max_eq_left h] at hu ⊢
    exact reduce_left u v hu h hd
  · have h' := (lt_of_not_ge h).le
    rw [vsize, max_eq_right h'] at hu ⊢
    have hd' : |cross (u.2,u.1) (v.2,v.1)| = 1 := by
      rw [show cross (u.2,u.1) (v.2,v.1) = -cross u v by simp [cross] <;> ring, abs_neg, hd]
    obtain ⟨k,hk⟩ := reduce_left (u.2,u.1) (v.2,v.1) hu h' hd'
    exact ⟨k, by simpa [vsize, vdiff, vscale, max_comm] using hk⟩

theorem Frame.reduced (g : Frame ℝ) (hg : |g.det| = 1) :
    ∃ (m : Frame ℤ) (t : ℝ), m.det = 1 ∧ 1 ≤ t ∧
      vsize (g.comp m.real).u ≤ 2/t ∧ vsize (g.comp m.real).v ≤ 2*t := by
  have hg' : g.det ≠ 0 := by intro h; simp [h] at hg
  obtain ⟨u,hu,hmin⟩ := short_vec g hg
  have hprim := short_primitive g hg' hu hmin
  let v : Vec ℤ := (-Int.gcdB u.1 u.2, Int.gcdA u.1 u.2)
  have huv : cross u v = 1 := by
    have h := Int.gcd_eq_gcd_ab u.1 u.2
    rw [hprim] at h
    simp [v,cross]
    exact_mod_cast h.symm
  let p := g.atv (Vec.real u)
  let q := g.atv (Vec.real v)
  have hd : |cross p q| = 1 := by simp [p,q,huv,hg]
  obtain ⟨k,hk⟩ := reduce_v p q hd
  let w := vdiff v (vscale k u)
  let m : Frame ℤ := ⟨u,w⟩
  have hm : m.det = 1 := by
    rw [show m.det = cross u v by simp [m,w,Frame.det,cross,vdiff,vscale]; ring, huv]
  have hw : w ≠ (0,0) := by intro h; simp [m,h,Frame.det,cross] at hm
  have hR : 0 < vsize p := vsize_pos (by intro h; simp [h,cross] at hd)
  have hq' : g.atv (Vec.real w) = vdiff q (vscale (k:ℝ) p) := by simp [w,p,q]
  have hk' : vsize (g.atv (Vec.real w)) ≤ 1/vsize p+vsize p/2 := by rwa [hq']
  have hsq : (vsize p)^2 ≤ 2 := by
    have h := (hmin w hw).trans hk'
    have h' : vsize p / 2 ≤ 1 / vsize p := by linarith
    have h'' := (le_div_iff₀ hR).1 h'
    nlinarith
  let t := max 1 (1/vsize p)
  refine ⟨m,t,hm,le_max_left ..,?_,?_⟩
  · change vsize p ≤ 2/t
    apply (le_div_iff₀ (show 0 < t from zero_lt_one.trans_le (le_max_left ..))).2
    dsimp only [t]
    rw [mul_max_of_nonneg _ _ hR.le, max_le_iff, mul_one]
    refine ⟨by nlinarith, ?_⟩
    field_simp
    norm_num
  · change vsize (g.atv (Vec.real w)) ≤ 2*t
    have h' : vsize p / 2 ≤ 1 / vsize p := (le_div_iff₀ hR).2 (by nlinarith)
    have ht : 1 / vsize p ≤ t := le_max_right ..
    linarith

end Davenport

namespace Davenport

-- Bounded representatives for forms in one discriminant interval.
def Form.absD (f : Form ℤ) : ℝ := |f.real.disc|

def Form.bin (L : ℝ) (f : Form ℤ) : Prop := L^4 ≤ f.absD ∧ f.absD ≤ 256*L^4

theorem int_abs_one {n : ℤ} (h : n ≠ 0) : (1:ℝ) ≤ |(n:ℝ)| := by
  have h' : (1:ℤ) ≤ |n| := Int.one_le_abs h
  rw [← Int.cast_abs]
  exact_mod_cast h'

theorem Form.absD_sub (f : Form ℤ) (m : Frame ℤ) (h : m.det = 1) :
    (f.sub m).absD = f.absD := by simp [Form.absD,h]

theorem Form.normal_bin (f : Form ℤ) {L : ℝ} (hL : 1 ≤ L) (hf : f.bin L) :
    ∃ (s : Bool) (g : Frame ℝ) (k : ℝ), |g.det| = 1 ∧
      f.real = ((model s).sub g).scale k ∧ L/2 ≤ |k| ∧ |k| ≤ 4*L := by
  have hf' : f.real.disc ≠ 0 := by
    intro h
    have hh := hf.1
    rw [Form.absD,h,abs_zero] at hh
    have hLp : 0 < L := by linarith
    exact (not_le_of_gt (pow_pos hLp 4)) hh
  obtain ⟨s,g,k,hg,h⟩ := f.real.normal hf'
  have he : f.absD = |k|^4 * |(model s).disc| := by
    unfold Form.absD
    rw [h, Form.disc_scale, Form.disc_sub]
    simp [abs_mul, abs_pow,hg]
  have h1 : 1 ≤ |(model s).disc| := by cases s <;> norm_num [model_disc]
  have h4 : |(model s).disc| ≤ 4 := by cases s <;> norm_num [model_disc]
  refine ⟨s,g,k,hg,h,?_,?_⟩
  · by_contra! hh
    have hlt := pow_lt_pow_left₀ hh (abs_nonneg k) (by decide : 4 ≠ 0)
    have hb := mul_le_mul_of_nonneg_left h4 (pow_nonneg (abs_nonneg k) 4)
    rw [← he] at hb
    nlinarith only [hf.1,hb,hlt,pow_nonneg (show 0 ≤ L by linarith) 4]
  · by_contra! hh
    have hlt := pow_lt_pow_left₀ hh (show 0 ≤ 4*L by linarith) (by decide : 4 ≠ 0)
    have hb := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg k) 4)
    rw [← he,mul_one] at hb
    nlinarith only [hf.2,hb,hlt]

private theorem Form.reduce_zero (f : Form ℤ) (ha : f.a = 0) (hf : f.disc ≠ 0) :
    ∃ m : Frame ℤ, m.det = 1 ∧ (f.sub m).a = 0 ∧
      (f.sub m).b ≠ 0 ∧ |(f.sub m).real.c| ≤ 2*|(f.sub m).real.b| := by
  have hb : f.b ≠ 0 := by intro hh; simp [Form.disc,ha,hh] at hf
  let k : ℤ := -(f.c/(2*f.b))
  let m : Frame ℤ := ⟨(1,0),(k,1)⟩
  have hm : m.det = 1 := by simp [m, Frame.det,cross]
  have hma : (f.sub m).a = 0 := by simp [m, Form.sub, Form.val,ha]
  have hmb : (f.sub m).b = f.b := by simp [m,Form.sub,ha]
  have hmc : (f.sub m).c = f.c % (2*f.b) := by
    simp [m,Form.sub,ha,k,Int.emod_def]
    ring
  refine ⟨m,hm,hma,ne_of_eq_of_ne hmb hb,?_⟩
  have hk : 2*f.b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hx := Int.emod_lt_abs f.c hk
  rw [abs_mul, abs_of_nonneg (show (0:ℤ) ≤ 2 by decide)] at hx
  have hy := Int.emod_nonneg f.c hk
  have hz : (|(f.c % (2*f.b))| : ℤ) ≤ 2*|f.b| := (abs_of_nonneg hy).trans_le hx.le
  have hz' : (↑(|(f.c % (2*f.b))| : ℤ):ℝ) ≤ 2*(↑(|f.b| : ℤ):ℝ) := by exact_mod_cast hz
  simpa [Form.real,hmb,hmc,Int.cast_abs] using hz'

def Form.goodRep (L : ℝ) (f : Form ℤ) : Prop :=
  (f.a = 0 ∧ f.b ≠ 0 ∧ |f.real.c| ≤ 2*|f.real.b|) ∨
    (∃ j : ℤ, 1 ≤ (j:ℝ) ∧ (j:ℝ) ≤ 1024*L ∧ 1 ≤ 1024*L/(j:ℝ)^3 ∧
      f ∈ Form.box (1024*L/(j:ℝ)^3) (1024*L/(j:ℝ)) (1024*L*(j:ℝ)) (1024*L*(j:ℝ)^3))

theorem Form.has_rep (f : Form ℤ) {L : ℝ} (hL : 1 ≤ L) (hf : f.bin L) :
    ∃ (w : Form ℤ) (m : Frame ℤ), w.goodRep L ∧ w.bin L ∧ m.det = 1 ∧ f = w.sub m := by
  obtain ⟨s,g,k,hg,hg',-,hk⟩ := f.normal_bin hL hf
  obtain ⟨m,t,hm,ht,hu,hv⟩ := g.reduced hg
  let w := f.sub m
  have hbin : w.bin L := by simpa [Form.bin,w,Form.absD_sub _ _ hm] using hf
  by_cases ha : w.a = 0
  · have hw : w.disc ≠ 0 := by
      intro h
      have hh := hbin.1
      rw [Form.absD, Form.real_disc, h, Int.cast_zero,abs_zero] at hh
      exact (not_le_of_gt (pow_pos (show 0 < L by linarith) 4)) hh
    obtain ⟨n,hn,hn'⟩ := w.reduce_zero ha hw
    have hm' : (m.comp n).det = 1 := by simp [hm,hn]
    have hsub : w.sub n = f.sub (m.comp n) := Form.sub_comp _ _ _
    refine ⟨w.sub n,(m.comp n).adj,Or.inl hn',?_,by simpa using hm',?_⟩
    · simpa [Form.bin,Form.absD_sub _ _ hn] using hbin
    · rw [hsub, Form.sub_adj _ _ hm']
  · have ht' : 0 < t := by linarith
    have hw : w.real = ((model s).sub (g.comp m.real)).scale k := by
      simp only [w, Form.real_sub, hg', Form.scale_sub, Form.sub_comp]
    have hmod : (model s).height ≤ 1 := by cases s <;> norm_num [Form.height,model]
    obtain ⟨h1,h2,h3,h4⟩ := (model s).sub_bounds (g.comp m.real) zero_le_one hmod hu hv
    have h1w : |w.real.a| ≤ 128*L/t^3 := by
      rw [hw]; change |k*((model s).sub (g.comp m.real)).a| ≤ _
      rw [abs_mul]
      calc
        _ ≤ (4*L)*(4*1*(2/t)^3) := by gcongr
        _ = _ := by ring
    have h2w : |w.real.b| ≤ 384*L/t := by
      rw [hw]; change |k*((model s).sub (g.comp m.real)).b| ≤ _
      rw [abs_mul]
      calc
        _ ≤ (4*L)*(12*1*(2/t)^2*(2*t)) := by gcongr
        _ = _ := by field_simp; ring
    have h3w : |w.real.c| ≤ 384*L*t := by
      rw [hw]; change |k*((model s).sub (g.comp m.real)).c| ≤ _
      rw [abs_mul]
      calc
        _ ≤ (4*L)*(12*1*(2/t)*(2*t)^2) := by gcongr
        _ = _ := by field_simp; ring
    have h4w : |w.real.d| ≤ 128*L*t^3 := by
      rw [hw]; change |k*((model s).sub (g.comp m.real)).d| ≤ _
      rw [abs_mul]
      calc
        _ ≤ (4*L)*(4*1*(2*t)^3) := by gcongr
        _ = _ := by ring
    let j := ⌊t⌋
    have hj : 1 ≤ (j:ℝ) := by
      have hh : (1:ℤ) ≤ j := Int.le_floor.2 (by simpa using ht)
      exact_mod_cast hh
    have hjt : (j:ℝ) ≤ t := Int.floor_le _
    have htj : t ≤ 2*(j:ℝ) := by linarith [Int.lt_floor_add_one t]
    have hL0 : 0 ≤ L := by linarith
    have hj0 : 0 < (j:ℝ) := by linarith
    have hwa : |w.real.a| ≤ 1024*L/(j:ℝ)^3 := h1w.trans (by gcongr <;> linarith)
    have hwb : |w.real.b| ≤ 1024*L/(j:ℝ) := h2w.trans (by gcongr <;> linarith)
    have hwc : |w.real.c| ≤ 1024*L*(j:ℝ) := h3w.trans (by
      calc _ ≤ 384*L*(2*(j:ℝ)) := by gcongr
           _ ≤ _ := by nlinarith only [mul_nonneg hL0 hj0.le])
    have hwd : |w.real.d| ≤ 1024*L*(j:ℝ)^3 := h4w.trans (by
      calc _ ≤ 128*L*(2*(j:ℝ))^3 := by gcongr
           _ = _ := by ring)
    have hJ : 1 ≤ 1024*L/(j:ℝ)^3 := (int_abs_one ha).trans hwa
    have hj3 : (j:ℝ) ≤ (j:ℝ)^3 := by
      calc _ = (j:ℝ)*1^2 := by ring
           _ ≤ (j:ℝ)*(j:ℝ)^2 := by gcongr
           _ = _ := by ring
    refine ⟨w,m.adj,Or.inr ⟨j,hj,?_,hJ,Form.mem_box.2 ⟨hwa,hwb,hwc,hwd⟩⟩,
      hbin,by simpa using hm, (Form.sub_adj f m hm).symm⟩
    exact hj3.trans (by simpa using (le_div_iff₀ (pow_pos hj0 3)).1 hJ)

theorem Form.d_inj {S : Finset (Form ℤ)} (a b c : ℤ)
    (h : ∀ f ∈ S, f.a = a ∧ f.b = b ∧ f.c = c) : Set.InjOn Form.d (S : Set (Form ℤ)) := by
  intro f hf g hg hD
  have hf' := h f hf
  have hg' := h g hg
  exact Form.ext (hf'.1.trans hg'.1.symm) (hf'.2.1.trans hg'.2.1.symm)
    (hf'.2.2.trans hg'.2.2.symm) hD

private theorem count_zero_d (s : Finset ℤ) (b c : ℤ) (hb : b ≠ 0) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ d ∈ s, (Form.mk 0 b c d).absD ≤ X) : (s.card : ℝ) ≤ 1+X/|(b:ℝ)|^3 := by
  rw [add_comm]
  apply card_int_diam _ (by positivity)
  intro d hd e he
  have hD (z : ℤ) (hz : z ∈ s) : |(b:ℝ)^2*(c:ℝ)^2-4*(b:ℝ)^3*(z:ℝ)| ≤ X := by
    simpa [Form.absD,Form.real,Form.disc] using h z hz
  have hdif : |4*(b:ℝ)^3*((d:ℝ)-e)| ≤ 2*X := by
    rw [show 4*(b:ℝ)^3*((d:ℝ)-e) = ((b:ℝ)^2*(c:ℝ)^2-4*(b:ℝ)^3*(e:ℝ))-
      ((b:ℝ)^2*(c:ℝ)^2-4*(b:ℝ)^3*(d:ℝ)) by ring]
    rw [sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    linarith only [hD d hd,hD e he]
  simp only [abs_mul,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ 4 by norm_num)] at hdif
  have hp := (int_abs_one hb)
  apply (le_div_iff₀ (pow_pos (show 0 < |(b:ℝ)| by linarith) 3)).2
  nlinarith only [hdif,hX]

private theorem count_zero_b (S : Finset (Form ℤ)) (b : ℤ) (hb : b ≠ 0) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ f ∈ S, f.a = 0 ∧ f.b = b ∧ |f.real.c| ≤ 2*|(b:ℝ)| ∧ f.absD ≤ X) :
    (S.card : ℝ) ≤ 5*|(b:ℝ)|+5*X/|(b:ℝ)|^2 := by
  classical
  have hb1 := int_abs_one hb
  have hp : 0 < |(b:ℝ)| := by linarith
  have him : S.image Form.c ⊆ intBox (2*|(b:ℝ)|) := by
    intro c hc
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 hc
    exact mem_intBox.2 (h f hf).2.2.1
  have hic : ((S.image Form.c).card : ℝ) ≤ 5*|(b:ℝ)| := by
    have hh : ((S.image Form.c).card : ℝ) ≤ (intBox (2*|(b:ℝ)|)).card := by exact_mod_cast card_le_card him
    linarith [hh.trans (intBox_card (D := 2*|(b:ℝ)|) (by positivity))]
  have hF : (S.card : ℝ) ≤ (S.image Form.c).card * (1+X/|(b:ℝ)|^3) := by
    apply card_uniform_fibers S Form.c
    intro c hc
    let U := S.filter (fun f ↦ f.c = c)
    have hu (f : Form ℤ) (hf : f ∈ U) : f.a = 0 ∧ f.b = b ∧ f.c = c := by
      have hh := Finset.mem_filter.1 hf
      exact ⟨(h f hh.1).1, (h f hh.1).2.1, hh.2⟩
    rw [← Finset.card_image_of_injOn (Form.d_inj 0 b c hu)]
    apply count_zero_d _ b c hb X hX
    intro d hd
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 hd
    have hEq : (⟨0,b,c,f.d⟩ : Form ℤ) = f := Form.ext (hu f hf).1.symm (hu f hf).2.1.symm
      (hu f hf).2.2.symm rfl
    rw [hEq]
    exact (h f (Finset.mem_filter.1 hf).1).2.2.2
  calc
    _ ≤ (5*|(b:ℝ)|)*(1+X/|(b:ℝ)|^3) := hF.trans (by gcongr)
    _ = _ := by field_simp [hp.ne'] <;> ring

private theorem count_zero_reps : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Finset (Form ℤ)) (L : ℝ), 1 ≤ L →
      (∀ f ∈ S, f.a = 0 ∧ f.b ≠ 0 ∧ |f.real.c| ≤ 2*|f.real.b| ∧ f.bin L) →
      (S.card : ℝ) ≤ C*L^4 := by
  classical
  let T := ∑' b : ℤ, 1 / (b:ℝ)^2
  have hs : Summable (fun b : ℤ ↦ 1/(b:ℝ)^2) := Real.summable_one_div_int_pow.2 (by decide)
  have hT : 0 ≤ T := tsum_nonneg (by intro b; positivity)
  refine ⟨2640+1280*T, by linarith, ?_⟩
  intro S L hL h
  have hL0 : 0 ≤ L := by linarith
  have hbnd {f : Form ℤ} (hf : f ∈ S) : |f.real.b| ≤ 16*L^2 := by
    have hfa := (h f hf).1
    have hDisc : f.disc = f.b^2*(f.c^2-4*f.b*f.d) := by simp [Form.disc,hfa]; ring
    have hQ : f.c^2-4*f.b*f.d ≠ 0 := by
      intro he
      have hh := (h f hf).2.2.2.1
      rw [Form.absD, Form.real_disc, hDisc, he, mul_zero, Int.cast_zero, abs_zero] at hh
      exact (not_le_of_gt (pow_pos (show 0 < L by linarith) 4)) hh
    have hD : |f.real.b|^2 ≤ f.absD := by
      rw [Form.absD,Form.real_disc,hDisc]
      push_cast
      rw [abs_mul,abs_pow]
      exact le_mul_of_one_le_right (sq_nonneg _) (by simpa using int_abs_one hQ)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hD,(h f hf).2.2.2.2]
  have hS : (S.card : ℝ) ≤ ∑ b ∈ S.image Form.b, (5*|(b:ℝ)|+1280*L^4/|(b:ℝ)|^2) := by
    apply card_by_fibers S Form.b
    intro b hb
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 hb
    have hh := count_zero_b (S.filter (fun g ↦ g.b = f.b)) f.b (h f hf).2.1 (256*L^4) (by positivity)
      (by intro g hg; obtain ⟨hg',hg''⟩ := Finset.mem_filter.1 hg; have hh := h g hg'
          exact ⟨hh.1,hg'',by simpa [Form.real,hg''] using hh.2.2.1,hh.2.2.2.2⟩)
    convert hh using 1 <;> ring
  have him : S.image Form.b ⊆ intBox (16*L^2) := by
    intro b hb
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 hb
    exact mem_intBox.2 (hbnd hf)
  have hcard : ((S.image Form.b).card : ℝ) ≤ 33*L^2 := by
    have hb : ((S.image Form.b).card : ℝ) ≤ (intBox (16*L^2)).card := by exact_mod_cast card_le_card him
    have hh : (1:ℝ) ≤ L^2 := by nlinarith
    linarith [hb.trans (intBox_card (D := 16*L^2) (by positivity))]
  have hsum : ∑ b ∈ S.image Form.b, 5*|(b:ℝ)| ≤ 2640*L^4 := by
    calc
      _ ≤ ∑ _ ∈ S.image Form.b, 80*L^2 := by
        apply Finset.sum_le_sum
        intro b hb
        obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 hb
        have hh : |(f.b:ℝ)| ≤ 16*L^2 := hbnd hf
        linarith only [hh]
      _ = (S.image Form.b).card * (80*L^2) := by simp [nsmul_eq_mul]
      _ ≤ (33*L^2)*(80*L^2) := by gcongr
      _ = _ := by ring
  have htsum : ∑ b ∈ S.image Form.b, 1280*L^4/|(b:ℝ)|^2 ≤ (1280*L^4)*T := by
    simp only [sq_abs, div_eq_mul_inv, ← Finset.mul_sum]
    gcongr
    simpa [T,one_div] using hs.sum_le_tsum (S.image Form.b) (fun b _ ↦ by positivity)
  rw [Finset.sum_add_distrib] at hS
  nlinarith only [hS,hsum,htsum]

theorem Form.count_reps : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Finset (Form ℤ)) (L : ℝ), 1 ≤ L →
      (∀ f ∈ S, f.goodRep L ∧ f.bin L) → (S.card : ℝ) ≤ C*L^5 := by
  classical
  obtain ⟨C,hC,hC'⟩ := count_zero_reps
  let K : ℝ := 3072^4
  refine ⟨C+2049*K,by dsimp [K]; positivity,?_⟩
  intro S L hL h
  let p (f : Form ℤ) := f.a = 0 ∧ f.b ≠ 0 ∧ |f.real.c| ≤ 2*|f.real.b|
  have hA : ((S.filter p).card : ℝ) ≤ C*L^4 := by
    apply hC' _ _ hL
    intro f hf
    obtain ⟨hf1,hf2⟩ := Finset.mem_filter.1 hf
    exact ⟨hf2.1,hf2.2.1,hf2.2.2,(h f hf1).2⟩
  let J := (intBox (1024*L)).filter fun j : ℤ ↦ 1 ≤ (j:ℝ) ∧ 1 ≤ 1024*L/(j:ℝ)^3
  let U (j : ℤ) := Form.box (1024*L/(j:ℝ)^3) (1024*L/(j:ℝ)) (1024*L*(j:ℝ)) (1024*L*(j:ℝ)^3)
  have hB : ((S.filter fun f ↦ ¬p f).card : ℝ) ≤ 2049*K*L^5 := by
    have hb := card_cover (S.filter fun f ↦ ¬p f) J U (by
      intro f hf
      obtain ⟨hf1,hf2⟩ := Finset.mem_filter.1 hf
      obtain ⟨j,hj,hj',hj'',hm⟩ := ((h f hf1).1.resolve_left hf2)
      exact ⟨j,Finset.mem_filter.2 ⟨mem_intBox.2 (by rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ (j:ℝ))]),hj,hj''⟩,hm⟩)
    have hJc : (J.card : ℝ) ≤ 2049*L := by
      have hh : (J.card : ℝ) ≤ (intBox (1024*L)).card := by exact_mod_cast Finset.card_filter_le ..
      linarith [hh.trans (intBox_card (D := 1024*L) (by positivity))]
    calc
      _ ≤ ∑ _ ∈ J, K*L^4 := hb.trans (Finset.sum_le_sum (by
        intro j hj
        have hj' := (Finset.mem_filter.1 hj).2
        let x : ℝ := (j:ℝ)
        have hx : 0 < x := by dsimp [x]; linarith [hj'.1]
        have hx1 : 1 ≤ x := hj'.1
        have hL' : 0 < L := by linarith
        have hx3 : x ≤ x^3 := by nlinarith only [mul_nonneg hx.le (show 0 ≤ x^2-1 by nlinarith)]
        have hA : 1 ≤ 1024*L/x^3 := hj'.2
        have hB : 1 ≤ 1024*L/x := hA.trans (by gcongr)
        have hC : 1 ≤ 1024*L*x := by nlinarith only [mul_le_mul hL hx1 zero_le_one hL'.le]
        have hD : 1 ≤ 1024*L*x^3 := by
          exact hC.trans (by gcongr)
        have hh := Form.card_box (ha := (zero_le_one.trans hA)) (hb := zero_le_one.trans hB)
          (hc := zero_le_one.trans hC) (hd := zero_le_one.trans hD)
        change ((U j).card : ℝ) ≤ _
        refine hh.trans ?_
        calc
          _ ≤ (3*(1024*L/x^3))*(3*(1024*L/x))*(3*(1024*L*x))*(3*(1024*L*x^3)) := by
            gcongr <;> linarith
          _ = _ := by dsimp [K]; field_simp [hx.ne']; ring))
      _ = J.card * (K*L^4) := by simp [nsmul_eq_mul]
      _ ≤ (2049*L)*(K*L^4) := by gcongr
      _ = _ := by ring
  have hL4 : L^4 ≤ L^5 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (by positivity) hL
  have hh := card_partition S p hA hB
  nlinarith only [hh,mul_le_mul_of_nonneg_left hL4 hC.le]

end Davenport

namespace Davenport

-- Counting primitive points by the gaps between their slopes.
def primitive (u : Vec ℤ) : Prop := ∃ v : Vec ℤ, cross u v = 1

theorem primitive_ne {u : Vec ℤ} (hu : primitive u) : u ≠ (0,0) := by
  rintro rfl
  obtain ⟨v,hv⟩ := hu
  simp [cross] at hv

private theorem parallel_int {u v z : Vec ℤ} (huv : cross u v = 1) (huz : cross u z = 0) :
    z = vscale (cross z v) u := by
  apply Prod.ext
  · change z.1 = cross z v * u.1
    unfold cross at huv huz ⊢
    linear_combination v.1*huz - z.1*huv
  · change z.2 = cross z v * u.2
    unfold cross at huv huz ⊢
    linear_combination v.2*huz - z.2*huv

-- Parallel primitive integral vectors differ only by sign.
private theorem primitive_parallel {u z : Vec ℤ} (hu : primitive u) (hz : primitive z)
    (h : cross u z = 0) : z = u ∨ z = vscale (-1) u := by
  obtain ⟨v,hv⟩ := hu
  obtain ⟨w,hw⟩ := hz
  have hz' := parallel_int hv h
  let k := cross z v
  have hk : k * cross u w = 1 := by
    rw [hz'] at hw
    simpa only [k,vscale,cross,Prod.fst,Prod.snd, mul_assoc, ← mul_sub] using hw
  have hk' : |k| = 1 := by
    have hh := congrArg Int.natAbs hk
    rw [Int.natAbs_mul] at hh
    have h1 : k.natAbs = 1 := Nat.eq_one_of_dvd_one ⟨(cross u w).natAbs,hh.symm⟩
    rw [Int.abs_eq_natAbs,h1]
    rfl
  rcases (abs_eq (zero_le_one' ℤ)).1 hk' with h1 | h1
  · left; simpa [show cross z v = 1 from h1,vscale] using hz'
  · right; simpa only [show cross z v = -1 from h1] using hz'

private theorem cross_slope {x y : Vec ℝ} (hx : x.1 ≠ 0) (hy : y.1 ≠ 0) :
    cross x y = x.1*y.1*(y.2/y.1-x.2/x.1) := by
  unfold cross
  field_simp <;> ring

private theorem count_slopes (S : Finset (Vec ℤ)) (g : Frame ℝ) {A B : ℝ}
    (hg : |g.det| = 1) (hA : 0 < A) (hB : 0 < B) (hp : ∀ z ∈ S, primitive z)
    (h : ∀ z ∈ S, |(g.atv (Vec.real z)).1| ≤ A ∧
      |(g.atv (Vec.real z)).2| * A ≤ |(g.atv (Vec.real z)).1| * B) :
    (S.card : ℝ) ≤ 4*A*B+4 := by
  classical
  let v (z : Vec ℤ) := g.atv (Vec.real z)
  let k (z : Vec ℤ) := A^2*((v z).2/(v z).1)
  have hg' : g.det ≠ 0 := by rintro h; simp [h] at hg
  have hx (z : Vec ℤ) (hz : z ∈ S) : (v z).1 ≠ 0 := by
    intro hz'
    have hp' := (h z hz).2
    rw [← show (v z).1 = (g.atv (Vec.real z)).1 from rfl, hz', abs_zero,zero_mul] at hp'
    have hz2 : (v z).2 = 0 := by
      have hh := (mul_le_mul_iff_left₀ hA).1 (hp'.trans_eq (zero_mul A).symm)
      exact abs_nonpos_iff.1 hh
    have hv0 : v z = (0,0) := Prod.ext hz' hz2
    have hzero : v (0,0) = (0,0) := by apply Prod.ext <;> simp [v,Frame.atv,Vec.real]
    exact primitive_ne (hp z hz) (Vec.real_inj (g.atv_inj hg' (hv0.trans hzero.symm)))
  have hk (z : Vec ℤ) (hz : z ∈ S) : |k z| ≤ A*B := by
    simp only [k,abs_mul,abs_of_nonneg (sq_nonneg A),abs_div]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (abs_pos.2 (hx z hz))).2
    have hh := mul_le_mul_of_nonneg_left (h z hz).2 hA.le
    nlinarith only [hh]
  have hrel (z w : Vec ℤ) (hz : z ∈ S) (hw : w ∈ S) :
      cross (v z) (v w) = (v z).1*(v w).1*((k w - k z)/A^2) := by
    rw [cross_slope (hx z hz) (hx w hw)]
    simp only [k]
    field_simp [hA.ne']
  have hzrel (z w : Vec ℤ) : cross (v z) (v w) = g.det * ((cross z w : ℤ):ℝ) := by
    simp [v]
  have hsep : ∀ x ∈ S.image k, ∀ y ∈ S.image k, x ≠ y → 1 ≤ |x-y| := by
    intro x hx' y hy' hne
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.1 hy'
    have hn : cross z w ≠ 0 := by
      intro hh
      have hh' := hrel z w hz hw
      rw [hzrel z w, hh, Int.cast_zero,mul_zero] at hh'
      have hm : (v z).1*(v w).1 ≠ 0 := mul_ne_zero (hx z hz) (hx w hw)
      have hh'' : k w - k z = 0 := (div_eq_zero_iff.mp ((mul_eq_zero.mp hh'.symm).resolve_left hm)).resolve_right (pow_ne_zero _ hA.ne')
      exact hne (sub_eq_zero.mp hh'').symm
    have hc : 1 ≤ |cross (v z) (v w)| := by rw [hzrel,abs_mul,hg,one_mul]; exact int_abs_one hn
    have ha' : |(v z).1| * |(v w).1| ≤ A^2 := by rw [sq]; gcongr <;> exact (h _ (by assumption)).1
    have hr := calc
      |cross (v z) (v w)| = (|(v z).1| * |(v w).1|)*(|k w-k z|/A^2) := by
        rw [hrel z w hz hw]; simp [abs_mul,abs_div]
      _ ≤ A^2*(|k w-k z|/A^2) := by gcongr
      _ = |k z-k w| := by rw [abs_sub_comm (k z) (k w)]; field_simp
    exact hc.trans hr
  have hnum : ((S.image k).card : ℝ) ≤ 2*(A*B)+2 := by
    apply card_spaced _ id (by positivity) _ hsep
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 ha
    exact hk z hz
  have hc : (S.card : ℝ) ≤ (S.image k).card * 2 := by
    apply card_uniform_fibers S k
    intro x hx'
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hx'
    let T : Finset (Vec ℤ) := {z,vscale (-1) z}
    have hsub : (S.filter fun w ↦ k w = k z) ⊆ T := by
      intro w hw
      obtain ⟨hw',hw''⟩ := Finset.mem_filter.1 hw
      have hz0 : cross z w = 0 := by
        have hh := hrel z w hz hw'
        rw [hw'',sub_self,zero_div,mul_zero,hzrel] at hh
        have h0 := (mul_eq_zero.mp hh).resolve_left hg'
        exact_mod_cast h0
      rcases primitive_parallel (hp z hz) (hp w hw') hz0 with h | h <;> simp [T,h]
    have hT : T.card ≤ 2 := by
      dsimp only [T]
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast (Finset.card_le_card hsub).trans hT
  nlinarith only [hc,hnum]

private def flipRows (g : Frame ℝ) : Frame ℝ := ⟨(g.u.2,g.u.1),(g.v.2,g.v.1)⟩

private theorem flipRows_det (g : Frame ℝ) : (flipRows g).det = -g.det := by
  simp [flipRows,Frame.det,cross] <;> ring

theorem count_rectangle (S : Finset (Vec ℤ)) (g : Frame ℝ) {A B : ℝ}
    (hg : |g.det| = 1) (hA : 0 < A) (hB : 0 < B) (hp : ∀ z ∈ S, primitive z)
    (h : ∀ z ∈ S, |(g.atv (Vec.real z)).1| ≤ A ∧ |(g.atv (Vec.real z)).2| ≤ B) :
    (S.card : ℝ) ≤ 8*A*B+8 := by
  classical
  let p (z : Vec ℤ) := |(g.atv (Vec.real z)).2| * A ≤ |(g.atv (Vec.real z)).1| * B
  have h1 : ((S.filter p).card : ℝ) ≤ 4*A*B+4 := by
    apply count_slopes _ g hg hA hB (fun z hz ↦ hp z (Finset.mem_filter.1 hz).1)
    intro z hz
    exact ⟨(h z (Finset.mem_filter.1 hz).1).1, (Finset.mem_filter.1 hz).2⟩
  have h2 : ((S.filter fun z ↦ ¬p z).card : ℝ) ≤ 4*B*A+4 := by
    apply count_slopes _ (flipRows g) (by simp [flipRows_det,hg]) hB hA
      (fun z hz ↦ hp z (Finset.mem_filter.1 hz).1)
    intro z hz
    exact ⟨(h z (Finset.mem_filter.1 hz).1).2, le_of_not_ge (Finset.mem_filter.1 hz).2⟩
  nlinarith only [card_partition S p h1 h2]

-- The longer column is bounded using the gradient of the model cubic.
private def gx (s : Bool) (u : Vec ℝ) : ℝ := if s then 2*u.1*u.2+u.2^2 else 3*u.1^2+u.2^2
private def gy (s : Bool) (u : Vec ℝ) : ℝ := if s then u.1^2+2*u.1*u.2 else 2*u.1*u.2

private theorem model_b (s : Bool) (g : Frame ℝ) :
    ((model s).sub g).b = gx s g.u*g.v.1+gy s g.u*g.v.2 := by
  rcases g with ⟨⟨x,y⟩,⟨u,v⟩⟩
  cases s <;> simp [model,Form.sub,gx,gy] <;> ring

private theorem model_euler (s : Bool) (u : Vec ℝ) :
    gx s u*u.1+gy s u*u.2 = 3*(model s).val u := by
  rcases u with ⟨x,y⟩
  cases s <;> simp [gx,gy,model_val] <;> ring

private theorem grad_one (x y : ℝ) (h : |y| ≤ |x|) :
    |x|^2 ≤ 4*max |2*x*y+y^2| |x^2+2*x*y| := by
  by_cases hs : 4*|y| ≤ |x|
  · have ht : |x|^2 ≤ |x^2+2*x*y|+2*|x| * |y| := by
      have hh := abs_add_le (x^2+2*x*y) (-(2*x*y))
      rw [show x^2+2*x*y+ -(2*x*y) = x^2 by ring,abs_pow,abs_neg,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at hh
      exact hh
    have hxy := mul_le_mul_of_nonneg_left hs (abs_nonneg x)
    nlinarith only [ht,hxy,le_max_right |2*x*y+y^2| |x^2+2*x*y|,abs_nonneg (x^2+2*x*y)]
  · have hh := abs_add_le (2*x+y) (-y)
    rw [show 2*x+y+ -y = 2*x by ring,abs_neg,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at hh
    have hab : |x| ≤ |2*x+y| := by linarith only [hh,h]
    have h1 := mul_le_mul_of_nonneg_left hab (abs_nonneg y)
    have h2 := mul_le_mul_of_nonneg_right (le_of_not_ge hs) (abs_nonneg x)
    have h3 : |2*x*y+y^2| = |y| * |2*x+y| := by rw [← abs_mul]; congr 1; ring
    nlinarith only [h1,h2,h3,le_max_left |2*x*y+y^2| |x^2+2*x*y|]

private theorem model_gradient (s : Bool) (u : Vec ℝ) :
    (vsize u)^2 ≤ 4*max |gx s u| |gy s u| := by
  rcases u with ⟨x,y⟩
  cases s
  · simp only [gx,gy,Bool.false_eq_true,if_false,Prod.fst,Prod.snd]
    have h : 0 ≤ 3*x^2+y^2 := by positivity
    rw [abs_of_nonneg h, vsize]
    rcases le_total |x| |y| with hxy | hyx
    · rw [max_eq_right hxy,sq_abs]
      nlinarith only [le_max_left (3*x^2+y^2) |2*x*y|, sq_nonneg x, sq_nonneg y]
    · rw [max_eq_left hyx,sq_abs]
      nlinarith only [le_max_left (3*x^2+y^2) |2*x*y|, sq_nonneg x, sq_nonneg y]
  · simp only [gx,gy,if_true,Prod.fst,Prod.snd]
    rw [vsize]
    rcases le_total |x| |y| with hxy | hyx
    · rw [max_eq_right hxy]
      have h := grad_one y x hxy
      rw [show 2*y*x+x^2=x^2+2*x*y by ring, show y^2+2*y*x=2*x*y+y^2 by ring, max_comm] at h
      exact h
    · rw [max_eq_left hyx]
      exact grad_one x y hyx

private theorem long_col (s : Bool) (g : Frame ℝ) {Z : ℝ}
    (hg : |g.det| = 1) (hv : vsize g.v ≤ vsize g.u) (h : ((model s).sub g).height ≤ Z) :
    |(model s).val g.u| ≤ Z ∧ vsize g.u ≤ 16*Z := by
  let R := vsize g.u
  have hp : 0 < R := vsize_pos (by intro h; simp [Frame.det,cross,h] at hg)
  obtain ⟨ha,hb,-,-⟩ := Form.height_le.1 h
  change |(model s).val g.u| ≤ Z at ha
  refine ⟨ha,?_⟩
  have hZ : 0 ≤ Z := (abs_nonneg _).trans ha
  have h1 : gx s g.u*g.det = 3*(model s).val g.u*g.v.2-((model s).sub g).b*g.u.2 := by
    rw [model_b, ← model_euler]
    simp [Frame.det,cross]
    ring
  have h2 : gy s g.u*g.det = ((model s).sub g).b*g.u.1-3*(model s).val g.u*g.v.1 := by
    rw [model_b, ← model_euler]
    simp [Frame.det,cross]
    ring
  obtain ⟨hu1,hu2⟩ := vsize_le.1 (show vsize g.u ≤ R from le_rfl)
  obtain ⟨hv1,hv2⟩ := vsize_le.1 hv
  have hX : |gx s g.u| ≤ 4*Z*R := by
    have h := congrArg abs h1
    rw [abs_mul,hg,mul_one] at h
    rw [h, sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    simp only [abs_neg, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)]
    calc _ ≤ 3*Z*R+Z*R := by gcongr
         _ = _ := by ring
  have hY : |gy s g.u| ≤ 4*Z*R := by
    have h := congrArg abs h2
    rw [abs_mul,hg,mul_one] at h
    rw [h, sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    simp only [abs_neg, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)]
    calc _ ≤ Z*R+3*Z*R := by gcongr
         _ = _ := by ring
  apply (mul_le_mul_iff_left₀ hp).1
  have hg' := (model_gradient s g.u).trans (mul_le_mul_of_nonneg_left (max_le hX hY) (by norm_num : (0:ℝ) ≤ 4))
  change R^2 ≤ _ at hg'
  nlinarith only [hg']

private theorem small_factor (x y Z : ℝ) (hZ : 0 ≤ Z) (h : |x*y*(x+y)| ≤ Z)
    (hlarge : 2*Real.sqrt Z < max |x| |y|) : |x| ≤ 1 ∨ |y| ≤ 1 ∨ |x+y| ≤ 1 := by
  have h2 (a b : ℝ) (hab : |b| ≤ |a|) (hR : 2*Real.sqrt Z < |a|)
      (hh : |a*b*(a+b)| ≤ Z) : |a| ≤ 1 ∨ |b| ≤ 1 ∨ |a+b| ≤ 1 := by
    by_contra! hn
    have hsum := abs_add_le (a+b) (-b)
    rw [show a+b+ -b = a by ring, abs_neg] at hsum
    have hsq : 4*Z < |a|^2 := by
      have hh' := pow_lt_pow_left₀ hR (by positivity) (by decide : 2 ≠ 0)
      rw [mul_pow, Real.sq_sqrt hZ] at hh'
      norm_num at hh'
      simpa [sq_abs] using hh'
    rw [abs_mul,abs_mul] at hh
    rcases le_total (|a|/2) |b| with hcase | hcase
    · have h1 := mul_le_mul_of_nonneg_left hcase (abs_nonneg a)
      have h3 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg a) (abs_nonneg b)) hn.2.2.le
      nlinarith only [hh,h1,h3,hsq,hZ]
    · have hf : |a|/2 ≤ |a+b| := by linarith only [hsum,hcase]
      have h1 := mul_le_mul_of_nonneg_left hf (abs_nonneg a)
      have h3 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg a) (abs_nonneg (a+b))) hn.2.1.le
      nlinarith only [hh,h1,h3,hsq,hZ]
  rcases le_total |y| |x| with hl | hl
  · exact h2 x y hl (by simpa [max_eq_left hl] using hlarge) h
  · obtain h | h | h := h2 y x hl (by simpa [max_eq_right hl] using hlarge) (by simpa [mul_comm,add_comm] using h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (by simpa [add_comm] using h))

private def shearRows (g : Frame ℝ) : Frame ℝ := ⟨(g.u.1,g.u.1+g.u.2),(g.v.1,g.v.1+g.v.2)⟩

private theorem shearRows_det (g : Frame ℝ) : (shearRows g).det = g.det := by
  simp [shearRows,Frame.det,cross]
  ring

private theorem shearRows_atv (g : Frame ℝ) (z : Vec ℝ) :
    (shearRows g).atv z = ((g.atv z).1,(g.atv z).1+(g.atv z).2) := by
  apply Prod.ext <;> simp [shearRows,Frame.atv] <;> ring

-- The longer column lies in a square or a strip along a root line.
theorem count_model_points (S : Finset (Vec ℤ)) (s : Bool) (g : Frame ℝ) {Z : ℝ}
    (hg : |g.det| = 1) (hZ : 1 ≤ Z) (hp : ∀ z ∈ S, primitive z)
    (h : ∀ z ∈ S, |(model s).val (g.atv (Vec.real z))| ≤ Z ∧ vsize (g.atv (Vec.real z)) ≤ 16*Z) :
    (S.card : ℝ) ≤ 600*Z := by
  classical
  let v (z : Vec ℤ) := g.atv (Vec.real z)
  let U : Fin 4 → Finset (Vec ℤ) := ![
    S.filter (fun z ↦ vsize (v z) ≤ 2*Real.sqrt Z),
    S.filter (fun z ↦ |(v z).1| ≤ 1),
    S.filter (fun z ↦ |(v z).2| ≤ 1),
    S.filter (fun z ↦ |(v z).1+(v z).2| ≤ 1)]
  have hcover (z : Vec ℤ) (hz : z ∈ S) : ∃ i ∈ (Finset.univ : Finset (Fin 4)), z ∈ U i := by
    by_cases hh : vsize (v z) ≤ 2*Real.sqrt Z
    · exact ⟨0,Finset.mem_univ _, Finset.mem_filter.2 ⟨hz,hh⟩⟩
    have hh' := lt_of_not_ge hh
    have hval := (h z hz).1
    have hc : |(v z).1| ≤ 1 ∨ |(v z).2| ≤ 1 ∨ |(v z).1+(v z).2| ≤ 1 := by
      cases s
      · left
        change |(model false).val ((v z).1,(v z).2)| ≤ Z at hval
        simp only [model_val, Bool.false_eq_true, if_false, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (v z).1^2+(v z).2^2)] at hval
        have hs : 4*Z < (vsize (v z))^2 := by
          have hh := pow_lt_pow_left₀ hh' (by positivity) (by decide : 2 ≠ 0)
          rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ Z)] at hh
          norm_num at hh
          exact hh
        have hb : (vsize (v z))^2 ≤ (v z).1^2+(v z).2^2 := by
          unfold vsize
          rcases le_total |(v z).1| |(v z).2| with H | H
          · rw [max_eq_right H,sq_abs]; nlinarith [sq_nonneg (v z).1]
          · rw [max_eq_left H,sq_abs]; nlinarith [sq_nonneg (v z).2]
        by_contra! hn
        have ht := le_mul_of_one_le_left (by positivity : 0 ≤ (v z).1^2+(v z).2^2) hn.le
        linarith only [hs,hb,hZ,ht,hval]
      · change |(model true).val ((v z).1,(v z).2)| ≤ Z at hval
        have hh := model_val true (v z).1 (v z).2
        change (model true).val (v z) = _ at hh
        simp at hh
        rw [hh] at hval
        exact small_factor (v z).1 (v z).2 Z (by linarith) hval hh'
    rcases hc with hc | hc | hc
    · exact ⟨1,Finset.mem_univ _,Finset.mem_filter.2 ⟨hz,hc⟩⟩
    · exact ⟨2,Finset.mem_univ _,Finset.mem_filter.2 ⟨hz,hc⟩⟩
    · exact ⟨3,Finset.mem_univ _,Finset.mem_filter.2 ⟨hz,hc⟩⟩
  have h0 : ((U 0).card : ℝ) ≤ 150*Z := by
    have hh := count_rectangle (U 0) g hg
      (show 0 < 2*Real.sqrt Z by positivity) (show 0 < 2*Real.sqrt Z by positivity)
      (fun z hz ↦ hp z (Finset.mem_filter.1 hz).1)
      (fun z hz ↦ vsize_le.1 (Finset.mem_filter.1 hz).2)
    have hs := Real.sq_sqrt (show 0 ≤ Z by linarith)
    nlinarith only [hh,hs,hZ]
  have h1 : ((U 1).card : ℝ) ≤ 150*Z := by
    have hh := count_rectangle (U 1) g hg zero_lt_one (show 0 < 16*Z by positivity)
      (fun z hz ↦ hp z (Finset.mem_filter.1 hz).1)
      (fun z hz ↦ ⟨(Finset.mem_filter.1 hz).2, (vsize_le.1 (h z (Finset.mem_filter.1 hz).1).2).2⟩)
    linarith only [hh,hZ]
  have h2 : ((U 2).card : ℝ) ≤ 150*Z := by
    have hh := count_rectangle (U 2) g hg (show 0 < 16*Z by positivity) zero_lt_one
      (fun z hz ↦ hp z (Finset.mem_filter.1 hz).1)
      (fun z hz ↦ ⟨(vsize_le.1 (h z (Finset.mem_filter.1 hz).1).2).1,(Finset.mem_filter.1 hz).2⟩)
    linarith only [hh,hZ]
  have h3 : ((U 3).card : ℝ) ≤ 150*Z := by
    have hh := count_rectangle (U 3) (shearRows g) (by simpa [shearRows_det])
      (show 0 < 16*Z by positivity) zero_lt_one
      (fun z hz ↦ hp z (Finset.mem_filter.1 hz).1)
      (fun z hz ↦ by rw [shearRows_atv]; exact ⟨(vsize_le.1 (h z (Finset.mem_filter.1 hz).1).2).1,(Finset.mem_filter.1 hz).2⟩)
    linarith only [hh,hZ]
  have hh := card_cover S Finset.univ U hcover
  rw [Fin.sum_univ_four] at hh
  linarith only [hh,h0,h1,h2,h3]

end Davenport

namespace Davenport

theorem vsize_diff_le (u v : Vec ℝ) : vsize (vdiff u v) ≤ vsize u+vsize v := by
  have hb (x y : ℝ) : |x-y| ≤ |x|+|y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
  apply vsize_le.2
  exact ⟨(hb ..).trans (add_le_add (le_max_left ..) (le_max_left ..)),
    (hb ..).trans (add_le_add (le_max_right ..) (le_max_right ..))⟩

private theorem transformed_nonzero (g : Frame ℝ) (hg : |g.det| = 1) {u : Vec ℤ} (hu : primitive u) :
    0 < vsize (g.atv (Vec.real u)) := by
  apply vsize_pos
  intro h
  have hg' : g.det ≠ 0 := by intro he; simp [he] at hg
  have hzero : g.atv (Vec.real (0,0)) = (0,0) := by apply Prod.ext <;> simp [Frame.atv,Vec.real]
  exact primitive_ne hu (Vec.real_inj (g.atv_inj hg' (h.trans hzero.symm)))

set_option maxHeartbeats 1800000 in
private theorem count_first (S : Finset (Frame ℤ)) (s : Bool) (g : Frame ℝ) {Z : ℝ}
    (hg : |g.det| = 1) (hZ : 1 ≤ Z)
    (h : ∀ m ∈ S, m.det = 1 ∧ ((model s).sub (g.comp m.real)).height ≤ Z ∧
      vsize (g.comp m.real).v ≤ vsize (g.comp m.real).u) :
    (S.card : ℝ) ≤ 3000*Z := by
  classical
  have hU : ((S.image Frame.u).card : ℝ) ≤ 600*Z := by
    apply count_model_points _ s g hg hZ
    · intro u hu
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.1 hu
      exact ⟨m.v,(h m hm).1⟩
    · intro u hu
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨h1,h2,h3⟩ := h m hm
      have hd : |(g.comp m.real).det| = 1 := by simp [h1,hg]
      exact long_col s _ hd h3 h2
  have hF : (S.card : ℝ) ≤ (S.image Frame.u).card * 5 := by
    apply card_uniform_fibers S Frame.u
    intro u hu
    obtain ⟨m₀,hm₀,rfl⟩ := Finset.mem_image.1 hu
    let U := S.filter (fun m ↦ m.u = m₀.u)
    let k (m : Frame ℤ) := cross m.v m₀.v
    let p := g.atv (Vec.real m₀.u)
    have h₀ : cross m₀.u m₀.v = 1 := (h m₀ hm₀).1
    have hp : 0 < vsize p := transformed_nonzero g hg ⟨m₀.v,h₀⟩
    have he (m : Frame ℤ) (hm : m ∈ U) : vdiff m.v m₀.v = vscale (k m) m₀.u := by
      obtain ⟨hmS,hmu⟩ := Finset.mem_filter.1 hm
      have hm' : cross m₀.u m.v = 1 := by rw [← hmu]; exact (h m hmS).1
      have hpar : cross m₀.u (vdiff m.v m₀.v) = 0 := by
        rw [show cross m₀.u (vdiff m.v m₀.v) = cross m₀.u m.v - cross m₀.u m₀.v by
          simp [cross,vdiff]; ring,hm',h₀,sub_self]
      have hk : cross (vdiff m.v m₀.v) m₀.v = k m := by simp [k, cross,vdiff]; ring
      simpa only [hk] using parallel_int h₀ hpar
    have hUin : U.image k ⊆ intBox 2 := by
      intro j hj
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨hmS,hmu⟩ := Finset.mem_filter.1 hm
      have hh := congrArg (fun z : Vec ℤ ↦ g.atv (Vec.real z)) (he m hm)
      simp only [Vec.real_diff,Frame.atv_diff,Vec.real_scale,Frame.atv_scale] at hh
      have hlen := vsize_diff_le (g.atv (Vec.real m.v)) (g.atv (Vec.real m₀.v))
      rw [hh, vsize_scale] at hlen
      have hmV : vsize (g.atv (Vec.real m.v)) ≤ vsize p := by
        have hh : vsize (g.atv (Vec.real m.v)) ≤ vsize (g.atv (Vec.real m.u)) := (h m hmS).2.2
        simpa only [hmu] using hh
      have hm₀V : vsize (g.atv (Vec.real m₀.v)) ≤ vsize p := (h m₀ hm₀).2.2
      apply mem_intBox.2
      apply (mul_le_mul_iff_left₀ hp).1
      linarith only [hlen,hmV,hm₀V]
    have hi : Set.InjOn k (U : Set (Frame ℤ)) := by
      intro m hm n hn hmn
      apply Frame.ext ((Finset.mem_filter.1 hm).2.trans (Finset.mem_filter.1 hn).2.symm)
      have hh := (he m hm).trans (hmn ▸ (he n hn).symm)
      apply Prod.ext
      · have h1 := congrArg Prod.fst hh
        simp [vdiff] at h1
        exact h1
      · have h2 := congrArg Prod.snd hh
        simp [vdiff] at h2
        exact h2
    rw [← Finset.card_image_of_injOn hi]
    have hcard : (↑(U.image k).card : ℝ) ≤ (intBox 2).card := by exact_mod_cast card_le_card hUin
    exact hcard.trans ((intBox_card (D := 2) (by norm_num)).trans_eq (by norm_num))
  nlinarith only [hU,hF]

private def Frame.turn [Ring R] (m : Frame R) : Frame R := ⟨m.v,vscale (-1) m.u⟩

private theorem Frame.turn_det (m : Frame ℤ) : m.turn.det = m.det := by
  simp [Frame.turn, Frame.det,cross,vscale]
  ring

private theorem Frame.turn_inj : Function.Injective (Frame.turn : Frame ℤ → Frame ℤ) := by
  intro m n h
  have hh : vscale (-1:ℤ) m.u = vscale (-1:ℤ) n.u := congrArg Frame.v h
  apply Frame.ext _ (congrArg Frame.u h)
  exact Prod.ext (by simpa [vscale] using congrArg Prod.fst hh) (by simpa [vscale] using congrArg Prod.snd hh)

private theorem Frame.comp_turn (g : Frame ℝ) (m : Frame ℤ) :
    g.comp m.turn.real = (g.comp m.real).turn := by
  apply Frame.ext
  · rfl
  change g.atv (Vec.real (vscale (-1) m.u)) = vscale (-1) (g.atv (Vec.real m.u))
  simp

private theorem Form.sub_turn_height (f : Form ℝ) (m : Frame ℝ) :
    (f.sub m.turn).height = (f.sub m).height := by
  have he : f.sub m.turn = ⟨(f.sub m).d,-(f.sub m).c,(f.sub m).b,-(f.sub m).a⟩ := by
    apply Form.eq_of_val
    rintro ⟨x,y⟩
    have hr : m.turn.atv (x,y) = m.atv (-y,x) := by
      apply Prod.ext <;> simp [Frame.turn,Frame.atv,vscale] <;> ring
    rw [Form.sub_val,hr,← Form.sub_val]
    simp [Form.val]
    ring
  rw [he]
  simp [Form.height,max_comm,max_left_comm,max_assoc]

theorem count_model_frames (S : Finset (Frame ℤ)) (s : Bool) (g : Frame ℝ) {Z : ℝ}
    (hg : |g.det| = 1) (hZ : 1 ≤ Z)
    (h : ∀ m ∈ S, m.det = 1 ∧ ((model s).sub (g.comp m.real)).height ≤ Z) :
    (S.card : ℝ) ≤ 6000*Z := by
  classical
  let p (m : Frame ℤ) := vsize (g.comp m.real).v ≤ vsize (g.comp m.real).u
  have hA : ((S.filter p).card : ℝ) ≤ 3000*Z := by
    apply count_first _ s g hg hZ
    intro m hm
    exact ⟨(h m (Finset.mem_filter.1 hm).1).1,(h m (Finset.mem_filter.1 hm).1).2,(Finset.mem_filter.1 hm).2⟩
  have hB : ((S.filter fun m ↦ ¬p m).card : ℝ) ≤ 3000*Z := by
    rw [← Finset.card_image_of_injOn Frame.turn_inj.injOn]
    apply count_first _ s g hg hZ
    intro m hm
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hnS,hnp⟩ := Finset.mem_filter.1 hn
    refine ⟨by simpa only [Frame.turn_det] using (h n hnS).1,?_,?_⟩
    · rw [Frame.comp_turn, Form.sub_turn_height]
      exact (h n hnS).2
    · rw [Frame.comp_turn]
      change vsize (vscale (-1:ℝ) (g.comp n.real).u) ≤ vsize (g.comp n.real).v
      simpa [vsize_scale] using le_of_not_ge hnp
  nlinarith only [card_partition S p hA hB]

theorem Form.height_nonneg (f : Form ℝ) : 0 ≤ f.height := (abs_nonneg _).trans (le_max_left ..)

theorem Form.height_scale (f : Form ℝ) (k : ℝ) : (f.scale k).height = |k| * f.height := by
  simp only [Form.height,Form.scale,abs_mul,mul_max_of_nonneg _ _ (abs_nonneg k)]

-- For small discriminants, combine the representative and basis counts.
theorem count_small_bins : ∃ C : ℝ, 0 < C ∧
    ∀ (S : Finset (Form ℤ)) (B L : ℝ), 1 ≤ L → L^2 ≤ B →
      (∀ f ∈ S, f.real.height ≤ B ∧ f.bin L) → (S.card : ℝ) ≤ C*B*L^4 := by
  classical
  obtain ⟨C,hC,hC'⟩ := Form.count_reps
  refine ⟨12000*C,by positivity,?_⟩
  intro S B L hL hBL H
  have hLp : 0 < L := by linarith
  have hB : 0 ≤ B := (sq_nonneg L).trans hBL
  have hz : 1 ≤ 2*B/L := (le_div_iff₀ hLp).2 (by nlinarith only [hBL,hL,mul_nonneg hLp.le (show 0 ≤ L-1 by linarith)])
  have hex (f : Form ℤ) : ∃ (w : Form ℤ) (m : Frame ℤ), f ∈ S →
      w.goodRep L ∧ w.bin L ∧ m.det = 1 ∧ f = w.sub m := by
    by_cases hf : f ∈ S
    · obtain ⟨w,m,hw⟩ := Form.has_rep f hL (H f hf).2
      exact ⟨w,m,fun _ ↦ hw⟩
    · exact ⟨f,⟨(0,0),(0,0)⟩,fun h ↦ (hf h).elim⟩
  choose rep mat h using hex
  have hR : ((S.image rep).card : ℝ) ≤ C*L^5 := by
    apply hC' _ _ hL
    intro w hw
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 hw
    exact ⟨(h f hf).1,(h f hf).2.1⟩
  have hF : (S.card : ℝ) ≤ (S.image rep).card * (6000*(2*B/L)) := by
    apply card_uniform_fibers S rep
    intro w hw
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 hw
    let U := S.filter fun v ↦ rep v = rep f
    have hi : Set.InjOn mat (U : Set (Form ℤ)) := by
      intro a ha b hb hab
      obtain ⟨haS,haw⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbS,hbw⟩ := Finset.mem_filter.1 hb
      exact ((h a haS).2.2.2.trans (by rw [haw, hab])).trans (by rw [← hbw, ← (h b hbS).2.2.2])
    rw [← Finset.card_image_of_injOn hi]
    obtain ⟨s,g,k,hg,hg',hk,-⟩ := Form.normal_bin (rep f) hL (h f hf).2.1
    apply count_model_frames _ s g hg hz
    intro m hm
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hvS,hvw⟩ := Finset.mem_filter.1 hv
    refine ⟨(h v hvS).2.2.1,?_⟩
    have hval : v.real = ((model s).sub (g.comp (mat v).real)).scale k := by
      calc
        v.real = ((rep v).sub (mat v)).real := congrArg Form.real (h v hvS).2.2.2
        _ = _ := by rw [hvw,Form.real_sub,hg',Form.scale_sub,Form.sub_comp]
    have hht := (H v hvS).1
    rw [hval, Form.height_scale] at hht
    apply (le_div_iff₀ hLp).2
    have hmul := mul_le_mul_of_nonneg_right hk (((model s).sub (g.comp (mat v).real)).height_nonneg)
    linarith only [hmul,hht]
  calc
    _ ≤ (C*L^5)*(6000*(2*B/L)) := hF.trans (by gcongr)
    _ = _ := by field_simp [hLp.ne']; ring

end Davenport

namespace Davenport

-- For large discriminants, count constant coefficients using the depressed cubic identity.
def Form.cq (f : Form ℝ) : ℝ := 2*f.b^3 - 9*f.a*f.b*f.c + 27*f.a^2*f.d

theorem Form.disc_depressed (f : Form ℝ) : 27*f.a^2*f.disc = 4*f.hp^3-f.cq^2 := by
  simp [Form.disc, Form.hp, Form.cq]
  ring

theorem card_sameSign (s : Finset ℤ) (q : ℤ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (h : ∀ x ∈ s, ∀ y ∈ s, (0 ≤ q x ↔ 0 ≤ q y) → |(x:ℝ)-y| ≤ W) :
    (s.card : ℝ) ≤ 2*(W+1) := by
  classical
  rw [show 2*(W+1) = (W+1)+(W+1) by ring]
  apply card_partition s (fun x ↦ 0 ≤ q x) <;> apply card_int_diam _ hW
  · intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    exact h x hx.1 y hy.1 ⟨fun _ ↦ hy.2, fun _ ↦ hx.2⟩
  · intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    exact h x hx.1 y hy.1 ⟨fun e ↦ (hx.2 e).elim, fun e ↦ (hy.2 e).elim⟩

theorem abs_sub_le_abs_add_of_sign {x y : ℝ} (h : 0 ≤ x ↔ 0 ≤ y) : |x-y| ≤ |x+y| := by
  by_cases hx : 0 ≤ x
  · have hy := h.1 hx
    rw [abs_of_nonneg (add_nonneg hx hy)]
    exact abs_le.2 ⟨by linarith,by linarith⟩
  · have hy : y ≤ 0 := le_of_lt (lt_of_not_ge (mt h.2 hx))
    rw [abs_of_nonpos (add_nonpos (le_of_lt (lt_of_not_ge hx)) hy)]
    exact abs_le.2 ⟨by linarith [le_of_lt (lt_of_not_ge hx)], by linarith [le_of_lt (lt_of_not_ge hx)]⟩

theorem abs_le_abs_add_of_sign {x y : ℝ} (h : 0 ≤ x ↔ 0 ≤ y) : |x| ≤ |x+y| := by
  by_cases hx : 0 ≤ x
  · have hy := h.1 hx
    rw [abs_of_nonneg hx, abs_of_nonneg (add_nonneg hx hy)]
    linarith
  · have hx' := le_of_lt (lt_of_not_ge hx)
    have hy := le_of_lt (lt_of_not_ge (mt h.2 hx))
    rw [abs_of_nonpos hx', abs_of_nonpos (add_nonpos hx' hy)]
    linarith

set_option maxHeartbeats 800000 in
private theorem slice_card (s : Finset ℤ) (a b c B L : ℝ)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (ha : B/64 ≤ |a|) (hAu : |a| ≤ 12*B)
    (hD : ∀ d ∈ s, |(Form.mk a b c (d:ℝ)).disc| ≤ 256*L^4) :
    (s.card : ℝ) ≤ 2*(1024*L^2/B+1) ∧
      (256*B*L < |b^2-3*a*c| → L ≤ 4*B →
       (s.card : ℝ) ≤ 2*(512*L^4/(B*L*Real.sqrt (B*L))+1)) := by
  let p := b^2-3*a*c
  let q (d : ℤ) := (Form.mk a b c (d:ℝ)).cq
  let k := 27*a^2
  have hbp : 0 < B := by linarith
  have hlp : 0 < L := by linarith
  have hak : (B/64)^2 ≤ a^2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (by positivity) ha 2
  have hk : 0 < k := by dsimp [k]; nlinarith
  have he (d : ℤ) (hd : d ∈ s) : |4*p^3-(q d)^2| ≤ k*(256*L^4) := by
    rw [← show k*(Form.mk a b c (d:ℝ)).disc = 4*p^3-(q d)^2 by
      simpa only [k,p,q,Form.hp] using Form.disc_depressed (Form.mk a b c (d:ℝ))]
    rw [abs_mul, abs_of_nonneg hk.le]
    gcongr
    exact hD d hd
  have hdiff (d e : ℤ) (hd : d ∈ s) (he' : e ∈ s) :
      k*|(d:ℝ)-e| * |q d+q e| ≤ k*(512*L^4) := by
    have hq : q d-q e = k*((d:ℝ)-e) := by simp [q,Form.cq,k]; ring
    calc
      _ = |(q d-q e)*(q d+q e)| := by rw [abs_mul,hq,abs_mul,abs_of_nonneg hk.le]
      _ = |(4*p^3-(q e)^2)-(4*p^3-(q d)^2)| := congrArg abs (by ring)
      _ ≤ _ := by
        rw [sub_eq_add_neg]
        refine (abs_add_le ..).trans ?_
        rw [abs_neg]
        linarith only [he d hd, he e he']
  constructor
  · apply card_sameSign s q (by positivity)
    intro d hd e he' hsgn
    have h := abs_sub_le_abs_add_of_sign hsgn
    have hq : q d-q e = k*((d:ℝ)-e) := by simp [q,Form.cq,k]; ring
    rw [hq,abs_mul,abs_of_nonneg hk.le] at h
    have hsq : k*|(d:ℝ)-e|^2 ≤ 512*L^4 := by
      apply (mul_le_mul_iff_right₀ hk).1
      calc
        k*(k*|(d:ℝ)-e|^2) = (k*|(d:ℝ)-e|)*(k*|(d:ℝ)-e|) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans (hdiff d e hd he')
    have hkB : (27/4096)*B^2 ≤ k := by dsimp [k]; nlinarith
    have hh := mul_le_mul_of_nonneg_right hkB (sq_nonneg |(d:ℝ)-e|)
    apply (le_div_iff₀ hbp).2
    have hsq' : (|(d:ℝ)-e| * B)^2 ≤ (1024*L^2)^2 := by
      nlinarith only [hsq,hh,sq_nonneg (L^2)]
    exact le_of_sq_le_sq hsq' (by positivity)
  · intro hp hLB
    let R := B*L
    let Q := R*Real.sqrt R
    have hR : 0 < R := by dsimp [R]; positivity
    have hQ : 0 < Q := mul_pos hR (Real.sqrt_pos.2 hR)
    have hE : k*(256*L^4) ≤ 4000000*R^3 := by
      have hk' : k ≤ 27*(12*B)^2 := by
        dsimp [k]
        rw [← sq_abs a]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hAu 2) (by norm_num)
      calc
        _ ≤ (27*(12*B)^2)*(256*L^4) := by gcongr
        _ = 995328 * B^2 * L^3 * L := by ring
        _ ≤ 995328 * B^2 * L^3 * (4*B) := by gcongr
        _ ≤ _ := by dsimp [R]; nlinarith only [mul_nonneg (pow_nonneg hbp.le 3) (pow_nonneg hlp.le 3)]
    have hq (d : ℤ) (hd : d ∈ s) : Q ≤ |q d| := by
      have he' := abs_le.1 ((he d hd).trans hE)
      have hp' : 256*R < |p| := by dsimp [R,p]; linarith only [hp]
      have hpos : 256*R ≤ p := by
        by_cases hn : 0 ≤ p
        · exact hp'.le.trans_eq (abs_of_nonneg hn)
        · have hn' := lt_of_not_ge hn
          have hpn : 256*R ≤ -p := by
            have h : 256*R < |p| := hp'
            rw [abs_of_neg hn'] at h
            exact h.le
          have hcube := pow_le_pow_left₀ (show 0 ≤ 256*R by positivity) hpn 3
          exfalso
          nlinarith only [he'.1, hcube, sq_nonneg (q d), pow_pos hR 3]
      have hp3 := pow_le_pow_left₀ (show 0 ≤ 256*R by positivity) hpos 3
      have hQ2 : Q^2 = R^3 := by dsimp [Q]; rw [mul_pow, Real.sq_sqrt hR.le]; ring
      have hx : Q^2 ≤ |q d|^2 := by rw [hQ2, sq_abs]; nlinarith only [he'.2,hp3,pow_nonneg hR.le 3]
      exact le_of_sq_le_sq hx (abs_nonneg _)
    apply card_sameSign s q (by positivity)
    intro d hd e he' hsgn
    have hh := (hq d hd).trans (abs_le_abs_add_of_sign hsgn)
    apply (le_div_iff₀ hQ).2
    apply (mul_le_mul_iff_right₀ hk).1
    calc
      k*(|(d:ℝ)-e| * Q) = (k*|(d:ℝ)-e|)*Q := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity)).trans (hdiff d e hd he')

end Davenport

namespace Davenport

private theorem Form.probe_height (f : Form ℝ) (B : ℝ) (hB : 0 ≤ B) (h : f.height ≤ B) (i : Fin 4) :
    (f.sub (probes i).real).height ≤ 12*B := by
  have hi : ∀ j : Fin 4, |(probes j).u.1| ≤ (1:ℤ) ∧ |(probes j).u.2| ≤ 1 ∧
      |(probes j).v.1| ≤ 1 ∧ |(probes j).v.2| ≤ 1 := by decide
  obtain ⟨hu1,hu2,hv1,hv2⟩ := hi i
  have hu : vsize (probes i).real.u ≤ 1 := by
    apply vsize_le.2
    change |((probes i).u.1 : ℝ)| ≤ 1 ∧ |((probes i).u.2 : ℝ)| ≤ 1
    exact ⟨by exact_mod_cast hu1,by exact_mod_cast hu2⟩
  have hv : vsize (probes i).real.v ≤ 1 := by
    apply vsize_le.2
    change |((probes i).v.1 : ℝ)| ≤ 1 ∧ |((probes i).v.2 : ℝ)| ≤ 1
    exact ⟨by exact_mod_cast hv1,by exact_mod_cast hv2⟩
  obtain ⟨ha,hb,hc,hd⟩ := f.sub_bounds _ hB h hu hv
  apply Form.height_le.2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Form.disc_bound (f : Form ℝ) {B : ℝ} (hB : 0 ≤ B) (h : f.height ≤ B) : |f.disc| ≤ 54*B^4 := by
  obtain ⟨ha,hb,hc,hd⟩ := Form.height_le.1 h
  have hh := abs_add_le (f.b^2*f.c^2 - 4*f.a*f.c^3 - 4*f.b^3*f.d - 27*f.a^2*f.d^2)
    (18*f.a*f.b*f.c*f.d)
  refine hh.trans ?_
  rw [sub_eq_add_neg (a := f.b^2*f.c^2), sub_eq_add_neg (a := f.b^2*f.c^2 + -(4*f.a*f.c^3)),
      sub_eq_add_neg]
  calc
    _ ≤ |f.b^2*f.c^2|+|-(4*f.a*f.c^3)|+|-(4*f.b^3*f.d)|+|-(27*f.a^2*f.d^2)|+|18*f.a*f.b*f.c*f.d| :=
      add_le_add (abs_add4_le ..) le_rfl
    _ = |f.b|^2*|f.c|^2+4*|f.a| * |f.c|^3+4*|f.b|^3*|f.d|+27*|f.a|^2*|f.d|^2+18*|f.a| * |f.b| * |f.c| * |f.d| := by
      simp [abs_mul,abs_pow]
    _ ≤ B^2*B^2+4*B*B^3+4*B^3*B+27*B^2*B^2+18*B*B*B*B := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
private theorem count_large_leading (S : Finset (Form ℤ)) (B L : ℝ)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hBL : B ≤ L^2) (hLB : L ≤ 4*B)
    (hS : ∀ f ∈ S, f.real.height ≤ 12*B ∧ B/64 ≤ |f.real.a| ∧ f.absD ≤ 256*L^4) :
    (S.card : ℝ) ≤ 10^11*(B*L^3+B^3*(1+L^4/(B*L*Real.sqrt (B*L)))) := by
  classical
  have hBp : 0 < B := by linarith
  have hLp : 0 < L := by linarith
  let Q := B*L*Real.sqrt (B*L)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let ab (f : Form ℤ) := (f.a,f.b)
  have hab : S.image ab ⊆ intBox (12*B) ×ˢ intBox (12*B) := by
    intro p hp
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨ha,hb,-,-⟩ := Form.height_le.1 (hS f hf).1
    exact Finset.mem_product.2 ⟨mem_intBox.2 ha,mem_intBox.2 hb⟩
  have hAB : ((S.image ab).card : ℝ) ≤ (25*B)^2 := by
    have h := intBox_card (D := 12*B) (by positivity)
    have h1 : ((intBox (12*B)).card : ℝ) ≤ 25*B := by linarith
    have h2 : ((S.image ab).card : ℝ) ≤ ((intBox (12*B) ×ˢ intBox (12*B)).card : ℝ) := by
      exact_mod_cast card_le_card hab
    rw [Finset.card_product,Nat.cast_mul,← sq] at h2
    exact h2.trans (pow_le_pow_left₀ (by positivity) h1 2)
  have hF : (S.card : ℝ) ≤ (S.image ab).card*(10^8*(L^3/B+B*(1+L^4/Q))) := by
    apply card_uniform_fibers S ab
    intro w hw
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.1 hw
    let a := f.a
    let b := f.b
    let U := S.filter fun g ↦ ab g = ab f
    have ha : B/64 ≤ |(a:ℝ)| := (hS f hf).2.1
    have hAu : |(a:ℝ)| ≤ 12*B := (Form.height_le.1 (hS f hf).1).1
    let p (c : ℤ) := (b:ℝ)^2-3*(a:ℝ)*(c:ℝ)
    let P (g : Form ℤ) := |p g.c| ≤ 256*B*L
    have hU {g : Form ℤ} (hg : g ∈ U) : g ∈ S ∧ g.a = a ∧ g.b = b := by
      obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hg
      exact ⟨h1,congrArg Prod.fst h2,congrArg Prod.snd h2⟩
    have hslice (V : Finset (Form ℤ)) (hv : V ⊆ U) (c : ℤ) :
        (((V.filter fun g ↦ g.c = c).card : ℝ) ≤ 2*(1024*L^2/B+1)) ∧
        (256*B*L < |p c| → ((V.filter fun g ↦ g.c = c).card : ℝ) ≤ 2*(512*L^4/Q+1)) := by
      let T := V.filter fun g ↦ g.c = c
      have ht (g : Form ℤ) (hg : g ∈ T) : g.a = a ∧ g.b = b ∧ g.c = c := by
        obtain ⟨h1,h2⟩ := Finset.mem_filter.1 hg
        exact ⟨(hU (hv h1)).2.1,(hU (hv h1)).2.2,h2⟩
      rw [← Finset.card_image_of_injOn (Form.d_inj a b c ht)]
      have hD (d : ℤ) (hd : d ∈ T.image Form.d) : |(Form.mk (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ)).disc| ≤ 256*L^4 := by
        obtain ⟨g,hg,rfl⟩ := Finset.mem_image.1 hd
        obtain ⟨ga,gb,gc⟩ := ht g hg
        have he : (⟨a,b,c,g.d⟩ : Form ℤ) = g := Form.ext ga.symm gb.symm gc.symm rfl
        change (⟨a,b,c,g.d⟩ : Form ℤ).absD ≤ _
        rw [he]
        exact (hS g (hU (hv (Finset.mem_filter.1 hg).1)).1).2.2
      obtain ⟨H₁,H₂⟩ := slice_card (T.image Form.d) (a:ℝ) (b:ℝ) (c:ℝ) B L hB hL ha hAu hD
      exact ⟨H₁,fun h ↦ H₂ h hLB⟩
    let V := U.filter P
    have hv : V ⊆ U := Finset.filter_subset ..
    have hVC : ((V.image Form.c).card : ℝ) ≤ 16385*L := by
      suffices hh : ((V.image Form.c).card : ℝ) ≤ 16384*L+1 by linarith
      apply card_int_diam _ (by positivity)
      intro c hc d hd
      obtain ⟨v,hv',rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨w,hw',rfl⟩ := Finset.mem_image.1 hd
      have hpv : |p v.c| ≤ 256*B*L := (Finset.mem_filter.1 hv').2
      have hpw : |p w.c| ≤ 256*B*L := (Finset.mem_filter.1 hw').2
      have hdif : 3*|(a:ℝ)| * |(v.c:ℝ)-w.c| ≤ 512*B*L := by
        calc
          _ = |p w.c-p v.c| := by
            rw [show p w.c-p v.c = 3*(a:ℝ)*((v.c:ℝ)-w.c) by simp [p]; ring]
            simp [abs_mul]
          _ ≤ _ := by
            rw [sub_eq_add_neg]
            refine (abs_add_le ..).trans ?_
            rw [abs_neg]
            linarith only [hpv,hpw]
      apply (mul_le_mul_iff_right₀ hBp).1
      nlinarith only [hdif, mul_le_mul_of_nonneg_right ha (abs_nonneg ((v.c:ℝ)-w.c)),
        mul_nonneg hBp.le hLp.le]
    have hV : (V.card : ℝ) ≤ 40000000*L^3/B := by
      have h := card_uniform_fibers V Form.c (fun c _ ↦ (hslice V hv c).1)
      have hs : 1 ≤ L^2/B := (le_div_iff₀ hBp).2 (by simpa using hBL)
      have hsmall : 2*(1024*L^2/B+1) ≤ 2050*(L^2/B) := by
        rw [show 1024*L^2/B = 1024*(L^2/B) by ring]
        generalize L^2/B = x at hs ⊢
        linarith only [hs]
      calc
        _ ≤ (16385*L)*(2050*(L^2/B)) := h.trans (by gcongr)
        _ = (16385*2050)*(L^3/B) := by ring
        _ ≤ (40000000:ℝ)*(L^3/B) := by gcongr <;> norm_num
        _ = _ := by ring
    let W := U.filter fun f ↦ ¬P f
    have hw' : W ⊆ U := Finset.filter_subset ..
    have hWC : (↑(W.image Form.c).card : ℝ) ≤ 25*B := by
      have hh : W.image Form.c ⊆ intBox (12*B) := by
        intro c hc
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.1 hc
        exact mem_intBox.2 (Form.height_le.1 (hS w (hU (hw' hw)).1).1).2.2.1
      have hc : (↑(W.image Form.c).card : ℝ) ≤ (intBox (12*B)).card := by exact_mod_cast card_le_card hh
      linarith [hc.trans (intBox_card (D := 12*B) (by positivity))]
    have hW : (W.card : ℝ) ≤ 26000*B*(1+L^4/Q) := by
      have hh : (W.card : ℝ) ≤ (W.image Form.c).card*(2*(512*L^4/Q+1)) := by
        apply card_uniform_fibers W Form.c
        intro c hc
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.1 hc
        exact (hslice W hw' w.c).2 (lt_of_not_ge (Finset.mem_filter.1 hw).2)
      have hq : 0 ≤ L^4/Q := by positivity
      have hcount : 2*(512*L^4/Q+1) ≤ 1040*(1+L^4/Q) := by
        rw [show 512*L^4/Q = 512*(L^4/Q) by ring]
        generalize L^4/Q = x at hq ⊢
        linarith only [hq]
      calc
        _ ≤ (25*B)*(1040*(1+L^4/Q)) := hh.trans (by gcongr)
        _ = _ := by ring
    have hc := card_partition U P hV hW
    change (U.card : ℝ) ≤ _
    calc
      _ ≤ (40000000:ℝ)*(L^3/B)+26000*B*(1+L^4/Q) := hc.trans_eq (by ring)
      _ ≤ _ := by
        have h1 : 0 ≤ L^3/B := by positivity
        have h2 : 0 ≤ B*(1+L^4/Q) := by positivity
        nlinarith only [h1,h2]
  calc
    _ ≤ (25*B)^2*(10^8*(L^3/B+B*(1+L^4/Q))) := hF.trans (by gcongr)
    _ = (625*10^8)*(B*L^3+B^3*(1+L^4/Q)) := by field_simp [hBp.ne']; ring
    _ ≤ _ := by dsimp [Q]; gcongr <;> norm_num

theorem count_large_bins (S : Finset (Form ℤ)) (B L : ℝ)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hBL : B ≤ L^2) (hLB : L ≤ 4*B)
    (hS : ∀ f ∈ S, B/16 ≤ f.real.height ∧ f.real.height ≤ B ∧ f.bin L) :
    (S.card : ℝ) ≤ (4*10^11)*(B*L^3+B^3*(1+L^4/(B*L*Real.sqrt (B*L)))) := by
  classical
  let U (i : Fin 4) := S.filter (fun f ↦ B/64 ≤ |(f.real.sub (probes i).real).a|)
  have hc := card_cover S (Finset.univ : Finset (Fin 4)) U (by
    intro f hf
    obtain ⟨i,hi⟩ := f.real.probe (B/8) (by linarith only [(hS f hf).1])
    exact ⟨i,Finset.mem_univ _,Finset.mem_filter.2 ⟨hf,by linarith only [hi]⟩⟩)
  have hmm (i : Fin 4) : ((U i).card : ℝ) ≤ 10^11*(B*L^3+B^3*(1+L^4/(B*L*Real.sqrt (B*L)))) := by
    let s (f : Form ℤ) := f.sub (probes i)
    have hi : Function.Injective s := by
      intro f g h
      have h' := congrArg (fun w ↦ w.sub (probes i).adj) h
      simpa only [s,Form.sub_adj _ _ (probes_det i)] using h'
    rw [← Finset.card_image_of_injOn hi.injOn]
    apply count_large_leading _ B L hB hL hBL hLB
    intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨hgS,hga⟩ := Finset.mem_filter.1 hg
    obtain ⟨hg1,hg2,hg3⟩ := hS g hgS
    refine ⟨?_,?_,?_⟩
    · simpa only [s,Form.real_sub] using g.real.probe_height B (by linarith) hg2 i
    · simpa only [s,Form.real_sub] using hga
    · simpa only [s,Form.absD_sub _ _ (probes_det i)] using hg3.2
  calc
    _ ≤ ∑ i : Fin 4, (↑(U i).card : ℝ) := hc
    _ ≤ ∑ _ : Fin 4, (10^11*(B*L^3+B^3*(1+L^4/(B*L*Real.sqrt (B*L))))) := by
      exact Finset.sum_le_sum (fun i _ ↦ hmm i)
    _ = _ := by simp [nsmul_eq_mul]; ring

end Davenport

namespace Davenport

-- Geometric summation over height shells and discriminant intervals.
private def heightScale (n : ℕ) : ℝ := 16^n
private def discScale (j : ℕ) : ℝ := 4^j

private theorem heightScale_pos (n : ℕ) : 0 < heightScale n := by
  unfold heightScale
  positivity

private theorem discScale_pos (j : ℕ) : 0 < discScale j := by
  unfold discScale
  positivity

private theorem heightScale_one (n : ℕ) : 1 ≤ heightScale n := by
  unfold heightScale
  exact one_le_pow₀ (by norm_num)

private theorem discScale_one (j : ℕ) : 1 ≤ discScale j := by
  unfold discScale
  exact one_le_pow₀ (by norm_num)

private theorem discScale_sq (j : ℕ) : discScale j ^ 2 = heightScale j := by
  unfold discScale heightScale
  rw [← pow_mul, mul_comm j, pow_mul]
  norm_num

private theorem heightScale_dbl (n : ℕ) : heightScale n = discScale (2*n) := by
  rw [← discScale_sq]
  simp only [discScale, ← pow_mul, mul_comm n]

private theorem discScale_four (j : ℕ) : discScale j ^ 4 = (256:ℝ)^j := by
  unfold discScale
  rw [← pow_mul, mul_comm j, pow_mul]
  norm_num

private theorem heightScale_mono : Monotone heightScale :=
  pow_right_mono₀ (by norm_num)

private theorem discScale_mono : Monotone discScale :=
  pow_right_mono₀ (by norm_num)

private theorem cover_power_above {r x : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x) (n : ℕ)
    (hn : x ≤ r^n) : ∃ i ≤ n, r^i / r ≤ x ∧ x ≤ r^i := by
  induction n with
  | zero =>
    exact ⟨0,le_rfl,by have hh := one_div_le_one_div_of_le (by norm_num) hr; simp at hh; simpa using hh.trans hx, hn⟩
  | succ n ih =>
    by_cases h : x ≤ r^n
    · obtain ⟨i,hin, hi⟩ := ih h
      exact ⟨i,hin.trans (Nat.le_succ _),hi⟩
    · refine ⟨n+1,le_rfl,?_,hn⟩
      simpa [pow_succ, show r ≠ 0 by linarith] using le_of_not_ge h

private theorem cover_power_below {r x : ℝ} (hx : 1 ≤ x) (n : ℕ)
    (hn : x ≤ r^(n+1)) : ∃ i ≤ n, r^i ≤ x ∧ x ≤ r^(i+1) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simpa using hx, hn⟩
  | succ n ih =>
    by_cases h : x ≤ r^(n+1)
    · obtain ⟨i,hin, hi⟩ := ih h
      exact ⟨i,hin.trans (Nat.le_succ _),hi⟩
    · exact ⟨n+1,le_rfl,le_of_not_ge h, hn⟩

private theorem sum_powers_end (r : ℝ) (hr : 2 ≤ r) (n : ℕ) :
    (∑ j ∈ range (n+1), r^j) ≤ 2*r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ r n]
    have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ r^n by positivity)
    linarith only [ih, hm]

private theorem sum_decay (n : ℕ) : (∑ j ∈ range n, (1/16:ℝ)^j) ≤ 2 := by
  have h₁ : (0:ℝ) ≤ 1/16 := by norm_num
  have h₂ : (1/16:ℝ) < 1 := by norm_num
  have hh := (summable_geometric_of_lt_one h₁ h₂).sum_le_tsum (range n) (fun k _ ↦ pow_nonneg h₁ k)
  exact hh.trans (by rw [tsum_geometric_of_lt_one h₁ h₂]; norm_num)

private theorem large_expr (n j : ℕ) :
    let B := heightScale n
    let L := discScale j
    (B*L^3+B^3*(1+L^4/(B*L*Real.sqrt (B*L)))) * (L^2)⁻¹ =
      B*L+B^3/L^2+((4:ℝ)^n)^3*(2:ℝ)^j := by
  dsimp only
  have hB : ((4:ℝ)^n)^2 = heightScale n := discScale_sq n
  have hL : ((2:ℝ)^j)^2 = discScale j := by
    rw [← pow_mul, mul_comm j, pow_mul]
    norm_num [discScale]
  rw [← hB, ← hL, ← mul_pow, Real.sqrt_sq (by positivity)]
  field_simp
  <;> ring

private theorem sum_large_expr (n : ℕ) :
    (∑ k ∈ range (n+1),
      (heightScale n * discScale (n+1+k) + heightScale n ^ 3 / discScale (n+1+k) ^ 2 +
        ((4:ℝ)^n)^3*(2:ℝ)^(n+1+k))) ≤ 13 * heightScale n ^ 2 := by
  have h1 : (∑ k ∈ range (n+1), discScale (n+1+k)) ≤ 8 * heightScale n := by
    calc
      _ = (4:ℝ)^(n+1) * ∑ k ∈ range (n+1), (4:ℝ)^k := by simp only [discScale,pow_add,Finset.mul_sum]
      _ ≤ (4:ℝ)^(n+1) * (2*(4:ℝ)^n) :=
        mul_le_mul_of_nonneg_left (sum_powers_end 4 (by norm_num) n) (by positivity)
      _ = _ := by rw [pow_succ, ← discScale_sq]; unfold discScale; ring
  have h2 : (∑ k ∈ range (n+1), heightScale n ^ 3 / discScale (n+1+k) ^ 2) ≤ heightScale n ^ 2 := by
    calc
      _ = (heightScale n ^ 2 / 16) * ∑ k ∈ range (n+1), (1/16:ℝ)^k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [discScale_sq, div_pow, one_pow]
        simp only [heightScale, pow_add, pow_one]
        field_simp
      _ ≤ (heightScale n ^ 2 / 16)*2 :=
        mul_le_mul_of_nonneg_left (sum_decay (n+1)) (by positivity)
      _ ≤ _ := by linarith only [sq_nonneg (heightScale n)]
  have h3 : (∑ k ∈ range (n+1), (2:ℝ)^(n+1+k)) ≤ 4*((4:ℝ)^n) := by
    have he : ((2:ℝ)^n)^2 = (4:ℝ)^n := by
      rw [← pow_mul, mul_comm n, pow_mul]
      norm_num
    calc
      _ = (2:ℝ)^(n+1) * ∑ k ∈ range (n+1), (2:ℝ)^k := by simp only [pow_add, Finset.mul_sum]
      _ ≤ (2:ℝ)^(n+1) * (2*(2:ℝ)^n) :=
        mul_le_mul_of_nonneg_left (sum_powers_end 2 le_rfl n) (by positivity)
      _ = _ := by rw [pow_succ, ← he]; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hm₁ := mul_le_mul_of_nonneg_left h1 (heightScale_pos n).le
  have hm₃ := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ((4:ℝ)^n)^3 by positivity)
  have he : ((4:ℝ)^n)^3 * (4 * (4:ℝ)^n) = 4 * heightScale n ^ 2 := by
    rw [← discScale_sq]
    unfold discScale
    ring
  rw [he] at hm₃
  linarith only [hm₁,h2,hm₃]

end Davenport

namespace Davenport

private noncomputable def Form.weight (f : Form ℤ) : ℝ := (Real.sqrt f.absD)⁻¹

private theorem Form.weight_nonneg (f : Form ℤ) : 0 ≤ f.weight := by unfold Form.weight; positivity

private theorem sum_covered {α : Type*} (S : Finset α) (I : Finset ℕ)
    (U : ℕ → Finset α) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hC : ∀ a ∈ S, ∃ i ∈ I, a ∈ U i) :
    (∑ a ∈ S, w a) ≤ ∑ i ∈ I, ∑ a ∈ U i, w a := by
  classical
  have hchoose (a : α) : ∃ i, a ∈ S → i ∈ I ∧ a ∈ U i := by
    by_cases ha : a ∈ S
    · obtain ⟨i,hi,hu⟩ := hC a ha
      exact ⟨i,fun _ ↦ ⟨hi,hu⟩⟩
    · exact ⟨0,fun h ↦ (ha h).elim⟩
  choose ind hi using hchoose
  rw [← Finset.sum_fiberwise_of_maps_to (fun a ha ↦ (hi a ha).1) w]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun a _ _ ↦ hw a)
  intro a ha
  obtain ⟨has,he⟩ := Finset.mem_filter.1 ha
  simpa only [he] using (hi a has).2

private theorem sum_weight_bin (S : Finset (Form ℤ)) {L : ℝ} (hL : 0 < L)
    (hS : ∀ f ∈ S, f.bin L) :
    (∑ f ∈ S, f.weight) ≤ (S.card : ℝ)*(L^2)⁻¹ := by
  calc
    _ ≤ ∑ _ ∈ S, (L^2)⁻¹ := by
      apply Finset.sum_le_sum
      intro f hf
      have h := (hS f hf).1
      have hp := Real.sqrt_pos.2 ((pow_pos hL 4).trans_le h)
      apply (inv_le_inv₀ hp (sq_pos_of_pos hL)).2
      rw [← Real.sqrt_sq (sq_nonneg L)]
      apply Real.sqrt_le_sqrt
      rwa [← pow_mul]
    _ = _ := by simp [nsmul_eq_mul]

private theorem bin_cover (n : ℕ) (f : Form ℤ) (hD : 1 ≤ f.absD)
    (h : f.real.height ≤ heightScale n) :
    ∃ j ∈ range (2*n+2), f.bin (discScale j) := by
  have hu : f.absD ≤ (256:ℝ)^((2*n+1)+1) := by
    calc
      _ ≤ 54 * heightScale n ^ 4 := f.real.disc_bound (heightScale_pos n).le h
      _ ≤ _ := by
        rw [heightScale_dbl, discScale_four, show 2*n+1+1 = 2*n+2 by omega, pow_add, mul_comm (54:ℝ)]
        exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  obtain ⟨j,hj,hj₁,hj₂⟩ := cover_power_below hD (2*n+1) hu
  refine ⟨j,mem_range.2 (by omega),?_⟩
  unfold Form.bin
  rw [discScale_four]
  exact ⟨hj₁,by simpa [pow_succ,mul_comm] using hj₂⟩

private theorem sum_shell (C : ℝ) (hC : 0 < C)
    (hc : ∀ (S : Finset (Form ℤ)) (B L : ℝ), 1 ≤ L → L^2 ≤ B →
      (∀ f ∈ S, f.real.height ≤ B ∧ f.bin L) → (S.card : ℝ) ≤ C*B*L^4)
    (S : Finset (Form ℤ)) (n : ℕ)
    (h : ∀ f ∈ S, heightScale n / 16 ≤ f.real.height ∧ f.real.height ≤ heightScale n ∧ 1 ≤ f.absD) :
    (∑ f ∈ S, f.weight) ≤ (2*C+13*(4*10^11)) * heightScale n ^ 2 := by
  classical
  let B := heightScale n
  let K : ℝ := 4*10^11
  let U (j : ℕ) := S.filter (fun f ↦ f.bin (discScale j))
  let W (j : ℕ) := ∑ f ∈ U j, f.weight
  have hU (j : ℕ) {f : Form ℤ} (hf : f ∈ U j) : f ∈ S ∧ f.bin (discScale j) := Finset.mem_filter.1 hf
  have hW (j : ℕ) : W j ≤ ((U j).card : ℝ)*(discScale j ^ 2)⁻¹ :=
    sum_weight_bin _ (discScale_pos j) (fun f hf ↦ (hU j hf).2)
  have hsum : (∑ f ∈ S, f.weight) ≤ ∑ j ∈ range (2*n+2), W j := by
    apply sum_covered S _ U Form.weight Form.weight_nonneg
    intro f hf
    obtain ⟨j,hj,hj'⟩ := bin_cover n f (h f hf).2.2 (h f hf).2.1
    exact ⟨j,hj,Finset.mem_filter.2 ⟨hf,hj'⟩⟩
  have hs : (∑ j ∈ range (n+1), W j) ≤ 2*C*B^2 := by
    calc
      _ ≤ ∑ j ∈ range (n+1), (C*B)*heightScale j := by
        apply Finset.sum_le_sum
        intro j hj
        have hcj := hc (U j) B (discScale j) (discScale_one j)
          (by rw [discScale_sq]; exact heightScale_mono (by have := mem_range.1 hj; omega))
          (fun f hf ↦ ⟨(h f (hU j hf).1).2.1,(hU j hf).2⟩)
        refine (hW j).trans ((mul_le_mul_of_nonneg_right hcj (by positivity)).trans_eq ?_)
        rw [← discScale_sq j]
        field_simp [(discScale_pos j).ne']
        <;> ring
      _ = (C*B)*∑ j ∈ range (n+1), (16:ℝ)^j := by rw [Finset.mul_sum]; rfl
      _ ≤ (C*B)*(2*B) := mul_le_mul_of_nonneg_left (sum_powers_end 16 (by norm_num) n)
        (mul_nonneg hC.le (heightScale_pos n).le)
      _ = _ := by ring
  have hL : (∑ k ∈ range (n+1), W (n+1+k)) ≤ 13*K*B^2 := by
    calc
      _ ≤ ∑ k ∈ range (n+1), K*(B*discScale (n+1+k) + B^3/discScale (n+1+k)^2
        + ((4:ℝ)^n)^3*(2:ℝ)^(n+1+k)) := by
        apply Finset.sum_le_sum
        intro k hk
        let j := n+1+k
        have hj : j ≤ 2*n+1 := by dsimp [j]; have := mem_range.1 hk; omega
        have hb : B ≤ discScale j ^ 2 := by rw [discScale_sq]; exact heightScale_mono (by dsimp [j]; omega)
        have hl : discScale j ≤ 4*B := by
          refine (discScale_mono hj).trans_eq ?_
          dsimp [B]
          rw [heightScale_dbl]
          unfold discScale
          rw [pow_succ, mul_comm]
        have hcount := count_large_bins (U j) B (discScale j) (heightScale_one n) (discScale_one j) hb hl
          (fun f hf ↦ ⟨(h f (hU j hf).1).1,(h f (hU j hf).1).2.1,(hU j hf).2⟩)
        refine (hW j).trans ((mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq ?_)
        change K * _ * _ = K * (B*discScale j+B^3/discScale j^2+((4:ℝ)^n)^3*(2:ℝ)^j)
        rw [mul_assoc, large_expr n j]
      _ ≤ K*(13*B^2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_large_expr n) (by norm_num [K])
      _ = _ := by ring
  rw [show 2*n+2 = (n+1)+(n+1) by omega, Finset.sum_range_add] at hsum
  change (∑ f ∈ S, f.weight) ≤ (2*C+13*K)*B^2
  linarith only [hsum,hs,hL]

private theorem sum_height (C : ℝ) (hC : 0 < C)
    (hc : ∀ (S : Finset (Form ℤ)) (B L : ℝ), 1 ≤ L → L^2 ≤ B →
      (∀ f ∈ S, f.real.height ≤ B ∧ f.bin L) → (S.card : ℝ) ≤ C*B*L^4)
    (S : Finset (Form ℤ)) (H : ℝ) (hH : 1 ≤ H)
    (h : ∀ f ∈ S, 1 ≤ f.real.height ∧ f.real.height ≤ H ∧ 1 ≤ f.absD) :
    (∑ f ∈ S, f.weight) ≤ (512*(2*C+13*(4*10^11)))*H^2 := by
  classical
  let K : ℝ := 2*C+13*(4*10^11)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt H (by norm_num : (1:ℝ) < 16)
  obtain ⟨N,-,hN, hN'⟩ := cover_power_above (by norm_num) hH M hM.le
  have hNH : heightScale N ≤ 16*H := by
    have hh : heightScale N / 16 ≤ H := hN
    linarith only [hh]
  let U (n : ℕ) := S.filter fun f ↦ heightScale n / 16 ≤ f.real.height ∧ f.real.height ≤ heightScale n
  have hsum : (∑ f ∈ S, f.weight) ≤ ∑ n ∈ range (N+1), ∑ f ∈ U n, f.weight := by
    apply sum_covered S _ U Form.weight Form.weight_nonneg
    intro f hf
    obtain ⟨n,hn,hn'⟩ := cover_power_above (by norm_num) (h f hf).1 N ((h f hf).2.1.trans hN')
    exact ⟨n,mem_range.2 (by omega),Finset.mem_filter.2 ⟨hf,hn'⟩⟩
  calc
    _ ≤ ∑ n ∈ range (N+1), K * heightScale n ^ 2 := hsum.trans (Finset.sum_le_sum (by
      intro n _
      apply sum_shell C hC hc (U n) n
      intro f hf
      obtain ⟨hf,ha,hb⟩ := Finset.mem_filter.1 hf
      exact ⟨ha,hb,(h f hf).2.2⟩))
    _ = K * ∑ n ∈ range (N+1), (256:ℝ)^n := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      unfold heightScale
      rw [← pow_mul, mul_comm n, pow_mul]
      norm_num
    _ ≤ K*(2*heightScale N^2) := by
      apply mul_le_mul_of_nonneg_left _ hK
      have he : heightScale N ^ 2 = (256:ℝ)^N := by
        unfold heightScale
        rw [← pow_mul, mul_comm N, pow_mul]
        norm_num
      rw [he]
      exact sum_powers_end 256 (by norm_num) N
    _ ≤ (512*K)*H^2 := by
      calc
        _ ≤ K*(2*(16*H)^2) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (heightScale_pos N).le hNH 2) (by norm_num)) hK
        _ = _ := by ring

private def ofTuple (v : ℤ × ℤ × ℤ × ℤ) : Form ℤ := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩

private theorem ofTuple_injective : Function.Injective ofTuple := by
  intro v w h
  exact Prod.ext (congrArg Form.a h) (Prod.ext (congrArg Form.b h) (Prod.ext (congrArg Form.c h) (congrArg Form.d h)))

private theorem height_mem (H : ℕ) {v : ℤ × ℤ × ℤ × ℤ} (hv : v ∈ OMA.S_mo_287814.cubics H) :
    1 ≤ (ofTuple v).real.height ∧ (ofTuple v).real.height ≤ (H:ℝ) ∧ 1 ≤ (ofTuple v).absD := by
  have hm := Finset.mem_filter.1 hv
  have hl (z : ℤ) (hz : z ∈ Finset.Icc (-(H:ℤ)) (H:ℤ)) : |(z:ℝ)| ≤ H := by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.1 hz
    exact abs_le.2 ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  obtain ⟨ha,hx⟩ := Finset.mem_product.1 hm.1
  obtain ⟨hb,hy⟩ := Finset.mem_product.1 hx
  obtain ⟨hc,hd⟩ := Finset.mem_product.1 hy
  have h₁ : (1:ℝ) ≤ |(v.1:ℝ)| := int_abs_one hm.2.1
  refine ⟨h₁.trans (le_max_left ..), Form.height_le.2 ⟨hl _ ha,hl _ hb,hl _ hc,hl _ hd⟩,?_⟩
  change 1 ≤ |(ofTuple v).real.disc|
  rw [Form.real_disc]
  exact int_abs_one hm.2.2

private theorem sum_as_forms (H : ℕ) :
    OMA.S_mo_287814.davSum H =
      ∑ f ∈ (OMA.S_mo_287814.cubics H).image ofTuple, f.weight := by
  rw [Finset.sum_image ofTuple_injective.injOn, OMA.S_mo_287814.davSum]
  apply Finset.sum_congr rfl
  intro v _
  change (|(OMA.S_mo_287814.disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℝ)|) ^ (-(1:ℝ)/2) =
    (Real.sqrt |(ofTuple v).real.disc|)⁻¹
  rw [Form.real_disc, Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (abs_nonneg _)]
  rfl

end Davenport

-- Problem: Can Davenport's estimate be extended to cubic polynomials with non-zero discriminant?
-- Upstream: formal-conjectures statements/mo-287814.lean:0 (declaration OMA.S_mo_287814.main)
-- Credit: @apullin

open Davenport in
theorem OMA.solution : type_of% @OMA.S_mo_287814.main := by
  obtain ⟨C,hC,hcount⟩ := count_small_bins
  let K : ℝ := 512*(2*C+13*(4*10^11))
  refine ⟨K+1,by dsimp [K]; positivity,1,?_⟩
  intro H hH
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  rw [sum_as_forms]
  calc
    _ ≤ K*(H:ℝ)^2 := sum_height C hC hcount _ _ hHr (by
      intro f hf
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hf
      exact height_mem H hv)
    _ < (K+1)*(H:ℝ)^2 := by
      nlinarith only [sq_pos_of_pos (show (0:ℝ) < H by linarith)]
