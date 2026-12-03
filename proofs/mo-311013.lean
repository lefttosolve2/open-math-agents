import OMAStatements.S_mo_311013

/-! A barycentric coordinate formula for arbitrary prescribed inradius ratios,
using successive normalized homogeneous perimeters. -/

namespace ElkiesCoordinates
open OMA.S_mo_311013
noncomputable section

private theorem diag_symm (k s t : ℝ) : diagonal k s t = diagonal k t s := by
  unfold diagonal
  congr 1
  ring

private theorem diag_sq {k s t : ℝ} (hk : -1 ≤ k) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    diagonal k s t ^ 2 = s ^ 2 + t ^ 2 + 2 * k * s * t := by
  apply Real.sq_sqrt
  nlinarith [sq_nonneg (s-t), mul_nonneg (mul_nonneg (by linarith : 0 ≤ k+1) hs) ht]

private theorem diag_nn (k s t : ℝ) : 0 ≤ diagonal k s t := Real.sqrt_nonneg _

/-- Adding length to one summand changes the resultant length by an amount
between the projected increment and the full increment. -/
private theorem diag_add {k s t d : ℝ} (hl : -1 ≤ k) (hh : k ≤ 1) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hd : 0 ≤ d) :
    diagonal k s t + k*d ≤ diagonal k s (t+d) ∧
    diagonal k s (t+d) ≤ diagonal k s t + d := by
  have H := diag_sq hl hs ht
  have H' := diag_sq hl hs (add_nonneg ht hd)
  have hn := diag_nn k s t
  have hn' := diag_nn k s (t+d)
  have hkk : 0 ≤ 1-k^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+k) (by linarith : 0 ≤ 1-k)]
  have sum : diagonal k s t ≤ s+t := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1-k) hs) ht,
      sq_nonneg (diagonal k s t - (s+t))]
  have proj1 : s+k*t ≤ diagonal k s t := by
    by_contra! h
    nlinarith [sq_lt_sq' (by linarith : -(s+k*t) < diagonal k s t) h,
      mul_nonneg hkk (sq_nonneg t)]
  have proj2 : t+k*s ≤ diagonal k s t := by
    by_contra! h
    nlinarith [sq_lt_sq' (by linarith : -(t+k*s) < diagonal k s t) h,
      mul_nonneg hkk (sq_nonneg s)]
  have low : k*diagonal k s t ≤ t+k*s := by
    rcases le_total 0 k with hk | hk
    · nlinarith [mul_le_mul_of_nonneg_left sum hk,
        mul_nonneg (by linarith : 0 ≤ 1-k) ht]
    · nlinarith [mul_le_mul_of_nonpos_left proj1 hk, mul_nonneg hkk ht]
  constructor
  · by_contra! h
    have hh' : diagonal k s (t+d)^2 < (diagonal k s t+k*d)^2 :=
      sq_lt_sq' (by linarith) h
    nlinarith [mul_nonneg (sub_nonneg.mpr low) hd, mul_nonneg hkk (sq_nonneg d)]
  · by_contra! h
    have hh' : (diagonal k s t+d)^2 < diagonal k s (t+d)^2 :=
      sq_lt_sq' (by linarith) h
    nlinarith [mul_nonneg (sub_nonneg.mpr proj2) hd]

private theorem diag_growth {k s t S T : ℝ} (hl : -1 ≤ k) (hh : k ≤ 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hS : s ≤ S) (hT : t ≤ T) :
    k*((S-s)+(T-t)) ≤ diagonal k S T - diagonal k s t ∧
    diagonal k S T - diagonal k s t ≤ (S-s)+(T-t) := by
  have A := diag_add hl hh ht hs (sub_nonneg.mpr hS)
  rw [show s + (S-s) = S by ring, diag_symm k t s, diag_symm k t S] at A
  have B := diag_add hl hh (hs.trans hS) ht (sub_nonneg.mpr hT)
  rw [show t + (T-t) = T by ring] at B
  constructor <;> nlinarith [A.1,A.2,B.1,B.2]

private theorem cos_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : a < b+c) (hB : b < a+c) (hC : c < a+b) :
    -1 < cosine a b c ∧ cosine a b c < 1 := by
  have den : 0 < 2*b*c := by positivity
  unfold cosine
  constructor
  · apply (lt_div_iff₀ den).2
    nlinarith [mul_pos (by linarith : 0 < b+c-a) (by linarith : 0 < b+c+a)]
  · apply (div_lt_iff₀ den).2
    nlinarith [mul_pos (by linarith : 0 < a-b+c) (by linarith : 0 < a+b-c)]

/-- Explicit lower slope of the homogeneous subtriangle perimeter. -/
def faceMinimum (a b c : ℝ) : ℝ :=
  min (2*a) (min (a*(1+cosine c a b)) (a*(1+cosine b a c)))

/-- In a nondegenerate triangle every coordinate strictly increases the
homogeneous perimeter. The identity `c * cos B + b * cos C = a` gives the
coefficient of the barycentric coordinate at the opposite vertex. -/
theorem face_growth {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hA : a<b+c) (hB : b<a+c) (hC : c<a+b) :
    0 < faceMinimum a b c ∧ ∀ u v w U V W : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → u ≤ U → v ≤ V → w ≤ W →
      faceMinimum a b c*((U-u)+(V-v)+(W-w)) ≤ face a b c U V W - face a b c u v w ∧
      face a b c U V W - face a b c u v w ≤ (a+b+c)*((U-u)+(V-v)+(W-w)) := by
  have B := cos_bounds hb ha hc hB hA (by linarith)
  have C := cos_bounds hc ha hb hC (by linarith) (by linarith)
  have proj : c*cosine b a c + b*cosine c a b = a := by
    unfold cosine
    field_simp
    ring
  let m := faceMinimum a b c
  refine ⟨lt_min (by positivity) (lt_min (mul_pos ha (by linarith [C.1])) (mul_pos ha (by linarith [B.1]))), ?_⟩
  intro u v w U V W hu hv hw hU hV hW
  have qb := diag_growth B.1.le B.2.le (mul_nonneg hc.le hu) (mul_nonneg ha.le hw)
    (mul_le_mul_of_nonneg_left hU hc.le) (mul_le_mul_of_nonneg_left hW ha.le)
  have qc := diag_growth C.1.le C.2.le (mul_nonneg hb.le hu) (mul_nonneg ha.le hv)
    (mul_le_mul_of_nonneg_left hU hb.le) (mul_le_mul_of_nonneg_left hV ha.le)
  have mA : m≤2*a := min_le_left _ _
  have mB : m≤a*(1+cosine c a b) := (min_le_right _ _).trans (min_le_left _ _)
  have mC : m≤a*(1+cosine b a c) := (min_le_right _ _).trans (min_le_right _ _)
  change _ ≤ (a*(U+V+W)+_+_)-(a*(u+v+w)+_+_) ∧ _ ≤ _
  constructor
  · nlinarith [qb.1,qc.1, congrArg (fun z : ℝ => z*(U-u)) proj,
      mul_nonneg (sub_nonneg.mpr mA) (sub_nonneg.mpr hU),
      mul_nonneg (sub_nonneg.mpr mB) (sub_nonneg.mpr hV),
      mul_nonneg (sub_nonneg.mpr mC) (sub_nonneg.mpr hW)]
  · unfold face
    nlinarith [qb.2,qc.2,mul_nonneg (by linarith : 0≤b+c-a) (sub_nonneg.mpr hV),
      mul_nonneg (by linarith : 0≤b+c-a) (sub_nonneg.mpr hW)]

end
end ElkiesCoordinates

namespace ElkiesCoordinates
open OMA.S_mo_311013
noncomputable section

def scale (c : ℝ) (v : Triple) : Triple := fun i => c * v i
def positive (v : Triple) : Prop := ∀ i, 0 < v i

theorem mass_scale (c : ℝ) (v : Triple) : mass (scale c v) = c * mass v := by
  simp only [mass, scale]
  ring

theorem mass_pos {v : Triple} (hv : positive v) : 0 < mass v := by
  unfold mass
  linarith [hv 0, hv 1, hv 2]

theorem mass_le {u v : Triple} (hu : ∀ i, u i ≤ v i) : mass u ≤ mass v := by
  unfold mass
  linarith [hu 0, hu 1, hu 2]

theorem coord_le_mass {u : Triple} (hu : positive u) (i : Fin 3) : u i ≤ mass u := by
  unfold mass
  fin_cases i <;> dsimp <;> linarith [hu 0, hu 1, hu 2]

theorem normal_mass {u : Triple} (hu : positive u) : mass (normal u) = 1 := by
  have H := (mass_pos hu).ne'
  simp only [mass, normal] at *
  field_simp

theorem normal_pos {u : Triple} (hu : positive u) : positive (normal u) :=
  fun i => div_pos (hu i) (mass_pos hu)

theorem normal_scale {u : Triple} {c : ℝ} (hc : 0 < c) : normal (scale c u) = normal u := by
  funext i
  simp only [normal, scale, mass_scale]
  rw [mul_div_mul_left _ _ hc.ne']

structure ConeMap (F : Triple → Triple) where
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  ordered : lo ≤ hi
  hom : ∀ c v, 0 ≤ c → F (scale c v) = scale c (F v)
  inc : ∀ {u v : Triple}, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → ∀ i,
    lo * (mass v - mass u) ≤ F v i - F u i ∧
    F v i - F u i ≤ hi * (mass v - mass u)

namespace ConeMap
variable {F : Triple → Triple} (K : ConeMap F)
include K

theorem hi_pos : 0 < K.hi := K.lo_pos.trans_le K.ordered

theorem base_bounds {u : Triple} (hu : ∀ i, 0 ≤ u i) (i : Fin 3) :
    K.lo * mass u ≤ F u i ∧ F u i ≤ K.hi * mass u := by
  have zero : F (fun _ => 0) i = 0 := by
    have h : scale 0 u = (fun _ => 0) := by funext j; exact zero_mul _
    have z := congrFun (K.hom 0 u le_rfl) i
    rw [h] at z
    exact z.trans (zero_mul _)
  have b := K.inc (u := fun _ => 0) (v := u) (fun _ => le_rfl) hu i
  rw [zero] at b
  simpa only [mass, add_zero, sub_zero] using b

theorem preserves {u : Triple} (hu : positive u) : positive (F u) :=
  fun i => (mul_pos K.lo_pos (mass_pos hu)).trans_le (K.base_bounds (fun j => (hu j).le) i).1

def rate := 1 - K.lo / K.hi

theorem rate_nonneg : 0 ≤ K.rate :=
  sub_nonneg.mpr ((div_le_one K.hi_pos).2 K.ordered)

theorem rate_lt : K.rate < 1 := by
  unfold rate
  linarith [div_pos K.lo_pos K.hi_pos]

theorem positive_iter {v : Triple} (hv : positive v) (n : ℕ) : positive (F^[n] v) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact K.preserves ih

/-- An interval enclosing all component ratios loses a fixed fraction of its
length under one homogeneous update. -/
theorem step {a b : Triple} (ha : positive a) (hb : positive b) {l u : ℝ} (hl : 0 ≤ l)
    (low : ∀ i, l*b i ≤ a i) (high : ∀ i, a i ≤ u*b i) :
    ∃ L U : ℝ, l ≤ L ∧ U ≤ u ∧ U-L = K.rate*(u-l) ∧
      (∀ i, L*F b i ≤ F a i) ∧ (∀ i, F a i ≤ U*F b i) := by
  let t := mass a / mass b
  let c := K.lo / K.hi
  have cpos : 0 ≤ c := (div_pos K.lo_pos K.hi_pos).le
  have bm := mass_pos hb
  have lt0 := mass_le (u := scale l b) (v := a) low
  have ut0 := mass_le (u := a) (v := scale u b) high
  rw [mass_scale] at lt0 ut0
  have lt' : l ≤ t := (le_div_iff₀ bm).2 lt0
  have ut' : t ≤ u := (div_le_iff₀ bm).2 ut0
  have tmb : t * mass b = mass a := div_mul_cancel₀ _ bm.ne'
  have chi : c*K.hi = K.lo := div_mul_cancel₀ _ K.hi_pos.ne'
  have hu : 0 ≤ u := hl.trans (lt'.trans ut')
  refine ⟨l + c*(t-l), u - c*(u-t), ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg cpos (sub_nonneg.mpr lt')]
  · linarith [mul_nonneg cpos (sub_nonneg.mpr ut')]
  · dsimp [rate, c]
    ring
  · intro i
    have e := (K.inc (u := scale l b) (v := a) (fun j => mul_nonneg hl (hb j).le) low i).1
    rw [K.hom l b hl, mass_scale] at e
    change _ ≤ F a i - l * F b i at e
    have z := (K.base_bounds (fun j => (hb j).le) i).2
    have tbound : c*(t-l)*F b i ≤ K.lo * (mass a-l*mass b) := calc
      _ ≤ c*(t-l)*(K.hi*mass b) := mul_le_mul_of_nonneg_left z (mul_nonneg cpos (sub_nonneg.mpr lt'))
      _ = (c*K.hi)*(t*mass b-l*mass b) := by ring
      _ = _ := by rw [chi,tmb]
    linarith only [e,tbound]
  · intro i
    have e := (K.inc (u := a) (v := scale u b) (fun j => (ha j).le) high i).1
    rw [K.hom u b hu, mass_scale] at e
    change _ ≤ u * F b i - F a i at e
    have z := (K.base_bounds (fun j => (hb j).le) i).2
    have tbound : c*(u-t)*F b i ≤ K.lo * (u*mass b-mass a) := calc
      _ ≤ c*(u-t)*(K.hi*mass b) := mul_le_mul_of_nonneg_left z (mul_nonneg cpos (sub_nonneg.mpr ut'))
      _ = (c*K.hi)*(u*mass b-t*mass b) := by ring
      _ = _ := by rw [chi,tmb]
    linarith only [e,tbound]

theorem orbit_bounds {a b : Triple} (ha : positive a) (hb : positive b) {l u : ℝ} (hl : 0 ≤ l)
    (low : ∀ i, l*b i ≤ a i) (high : ∀ i, a i ≤ u*b i) (n : ℕ) :
    ∃ L U : ℝ, l ≤ L ∧ U-L = K.rate^n*(u-l) ∧
      (∀ i, L*F^[n] b i ≤ F^[n] a i) ∧ (∀ i, F^[n] a i ≤ U*F^[n] b i) := by
  induction n with
  | zero => exact ⟨l,u,le_rfl,by simp,low,high⟩
  | succ n ih =>
    obtain ⟨L,U,hL,gap,le,ge⟩ := ih
    obtain ⟨L',U',hL',_,gap',le',ge'⟩ := K.step (K.positive_iter ha n) (K.positive_iter hb n)
      (hl.trans hL) le ge
    refine ⟨L',U',hL.trans hL', ?_, ?_, ?_⟩
    · rw [gap',gap,pow_succ]
      ring
    · simpa only [Function.iterate_succ_apply'] using le'
    · simpa only [Function.iterate_succ_apply'] using ge'

end ConeMap
end
end ElkiesCoordinates

namespace ElkiesCoordinates
open OMA.S_mo_311013 Filter
noncomputable section

private theorem bracket {a b : Triple} (ha : positive a) (hb : positive b) :
    ∃ l u : ℝ, 0 < l ∧ (∀ i, l*b i ≤ a i) ∧ (∀ i, a i ≤ u*b i) := by
  let t (i : Fin 3) := a i / b i
  let l := min (t 0) (min (t 1) (t 2))
  let u := max (t 0) (max (t 1) (t 2))
  have pos (i : Fin 3) : 0 < t i := div_pos (ha i) (hb i)
  refine ⟨l,u,lt_min (pos 0) (lt_min (pos 1) (pos 2)),?_,?_⟩
  · intro i
    apply (le_div_iff₀ (hb i)).1
    change l ≤ t i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  · intro i
    apply (div_le_iff₀ (hb i)).1
    change t i ≤ u
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem normalize_bracket {a b : Triple} (ha : positive a) (hb : positive b)
    {l u : ℝ} (hl : 0 < l) (low : ∀ i, l*b i ≤ a i) (high : ∀ i, a i ≤ u*b i)
    (i : Fin 3) : dist (normal a i) (normal b i) ≤ (u-l)/l := by
  have am := mass_pos ha
  have bm := mass_pos hb
  let t := mass a / mass b
  have lo := mass_le (u := scale l b) (v := a) low
  have hi := mass_le (u := a) (v := scale u b) high
  rw [mass_scale] at lo hi
  have lt0 : l ≤ t := (le_div_iff₀ bm).2 lo
  have ut0 : t ≤ u := (div_le_iff₀ bm).2 hi
  have gap := sub_nonneg.mpr (lt0.trans ut0)
  have coord : |a i-t*b i| ≤ (u-l)*b i := by
    apply abs_le.mpr
    constructor
    · nlinarith only [low i, mul_nonneg (sub_nonneg.mpr ut0) (hb i).le]
    · nlinarith only [high i, mul_nonneg (sub_nonneg.mpr lt0) (hb i).le]
  have eqn : normal a i - normal b i = (a i-t*b i)/mass a := by
    dsimp [t,normal]
    field_simp [am.ne',bm.ne']
  rw [Real.dist_eq,eqn,abs_div,abs_of_pos am]
  apply (div_le_div_iff₀ am hl).2
  calc
    _ ≤ ((u-l)*b i)*l := mul_le_mul_of_nonneg_right coord hl.le
    _ ≤ ((u-l)*mass b)*l := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (coord_le_mass hb i) gap) hl.le
    _ = (u-l)*(l*mass b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lo gap

namespace ConeMap
variable {F : Triple → Triple} (K : ConeMap F)
include K

/-- The normalized iterates from any two positive starting triples approach
each other at a geometric rate. -/
theorem compare {a b : Triple} (ha : positive a) (hb : positive b) :
    ∃ C : ℝ, ∀ n i, dist (normal (F^[n] a) i) (normal (F^[n] b) i) ≤ C*K.rate^n := by
  obtain ⟨l,u,hl,lo,hi⟩ := bracket ha hb
  refine ⟨(u-l)/l, ?_⟩
  intro n i
  obtain ⟨L,U,hL,gap,le,ge⟩ := K.orbit_bounds ha hb hl.le lo hi n
  have hLpos := hl.trans_le hL
  have dg : 0 ≤ U-L := by
    have H := (le 0).trans (ge 0)
    have pos := K.positive_iter hb n 0
    exact sub_nonneg.mpr ((le_of_mul_le_mul_right H pos))
  calc
    _ ≤ (U-L)/L := normalize_bracket (K.positive_iter ha n) (K.positive_iter hb n) hLpos le ge i
    _ ≤ (U-L)/l := div_le_div_of_nonneg_left dg hl hL
    _ = _ := by rw [gap]; ring

theorem normal_update {u : Triple} (hu : positive u) :
    normal (F (normal u)) = normal (F u) := by
  have p := one_div_pos.mpr (mass_pos hu)
  have e : normal u = scale (1/mass u) u := by
    funext i
    simp [normal,scale,div_eq_mul_inv,mul_comm]
  rw [e,K.hom _ _ p.le,normal_scale p]

/-- Starting the second orbit one update later bounds successive differences
by a summable geometric series. -/
theorem orbit_limit {a : Triple} (ha : positive a) :
    ∃ p : Triple, ∀ i, Tendsto (fun n => normal (F^[n] a) i) atTop (nhds (p i)) := by
  obtain ⟨C,h⟩ := K.compare ha (K.preserves ha)
  have cv (i : Fin 3) : CauchySeq (fun n => normal (F^[n] a) i) := by
    apply cauchySeq_of_le_geometric K.rate C K.rate_lt
    intro n
    simpa only [Function.iterate_succ_apply] using h n i
  choose p hp using fun i => cauchySeq_tendsto_of_complete (cv i)
  exact ⟨p,hp⟩

theorem floor {a : Triple} (ha : positive a) (i : Fin 3) :
    K.lo/(3*K.hi) ≤ normal (F a) i := by
  have am := mass_pos ha
  have fm := mass_pos (K.preserves ha)
  have h0 := K.base_bounds (fun j => (ha j).le) 0
  have h1 := K.base_bounds (fun j => (ha j).le) 1
  have h2 := K.base_bounds (fun j => (ha j).le) 2
  have hsum : mass (F a) ≤ 3*K.hi*mass a := by
    change F a 0 + F a 1 + F a 2 ≤ 3 * K.hi * mass a
    linarith only [h0.2,h1.2,h2.2]
  have hp := K.hi_pos
  apply (div_le_div_iff₀ (by positivity : 0 < 3*K.hi) fm).2
  calc
    _ ≤ K.lo * (3*K.hi*mass a) := mul_le_mul_of_nonneg_left hsum K.lo_pos.le
    _ = (K.lo*mass a) * (3*K.hi) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (K.base_bounds (fun j => (ha j).le) i).1 (by positivity)

theorem orbit_fixed {w : Triple} (hw : positive w) (hm : mass w = 1)
    (hf : normal (F w) = w) (n : ℕ) : normal (F^[n] w) = w := by
  induction n with
  | zero =>
    funext i
    change w i / mass w = w i
    rw [hm,div_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply',← K.normal_update (K.positive_iter hw n),ih,hf]

theorem fixed_limit {a w : Triple} (ha : positive a) (hw : positive w) (hm : mass w = 1)
    (hf : normal (F w) = w) (i : Fin 3) :
    Tendsto (fun n => normal (F^[n] a) i) atTop (nhds (w i)) := by
  obtain ⟨C,h⟩ := K.compare ha hw
  apply tendsto_iff_dist_tendsto_zero.mpr
  have z : Tendsto (fun n : ℕ => C * K.rate^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.rate_nonneg K.rate_lt).const_mul C
  apply squeeze_zero (fun n => dist_nonneg) _ z
  intro n
  simpa only [K.orbit_fixed hw hm hf n] using h n i

end ConeMap
end
end ElkiesCoordinates

namespace ElkiesCoordinates
open OMA.S_mo_311013
noncomputable section

private theorem cyclic_mass (s : Triple) (i : Fin 3) :
    s i + s (i+1) + s (i+2) = mass s := by
  fin_cases i
  · rfl
  · change s 1 + s 2 + s 0 = s 0 + s 1 + s 2
    ring
  · change s 2 + s 0 + s 1 = s 0 + s 1 + s 2
    ring

private theorem diag_scale {t : ℝ} (ht : 0 ≤ t) (k x y : ℝ) :
    diagonal k (t*x) (t*y) = t * diagonal k x y := by
  unfold diagonal
  rw [show (t*x)^2 + (t*y)^2 + 2*k*(t*x)*(t*y) = t^2*(x^2+y^2+2*k*x*y) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

private theorem face_scale {t : ℝ} (ht : 0 ≤ t) (a b c u v w : ℝ) :
    face a b c (t*u) (t*v) (t*w) = t * face a b c u v w := by
  unfold face
  rw [show c*(t*u) = t*(c*u) by ring, show b*(t*u) = t*(b*u) by ring,
    show a*(t*v) = t*(a*v) by ring, show a*(t*w) = t*(a*w) by ring,
    diag_scale ht, diag_scale ht]
  ring

private theorem minimum_le (t : Triple) (i : Fin 3) : min (t 0) (min (t 1) (t 2)) ≤ t i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- A common positive lower bound and finite upper bound apply to all three
weighted perimeters, including those of an obtuse reference triangle. -/
noncomputable def perimeterCone (s r : Triple) (hs : isTriangle s) (hr : positive r) :
    ConeMap (update s r) := by
  have hrow (i : Fin 3) := face_growth (hs.1 i) (hs.1 (i+1)) (hs.1 (i+2)) (hs.2 i)
    (by have b := hs.2 (i+1)
        rw [show i+1+1 = i+2 by fin_cases i <;> decide,
          show i+1+2 = i by fin_cases i <;> decide] at b
        linarith)
    (by have c := hs.2 (i+2)
        rw [show i+2+1 = i by fin_cases i <;> decide,
          show i+2+2 = i+1 by fin_cases i <;> decide] at c
        linarith)
  let m : Triple := fun i => faceMinimum (s i) (s (i+1)) (s (i+2))
  have hm (i : Fin 3) : 0 < m i := (hrow i).1
  have row (i : Fin 3) := (hrow i).2
  let t : Triple := fun i => r i * m i
  let low := min (t 0) (min (t 1) (t 2))
  let high := mass r * mass s
  have lt0 (i : Fin 3) : 0 < t i := mul_pos (hr i) (hm i)
  refine { lo := low, hi := max low high, lo_pos := lt_min (lt0 0) (lt_min (lt0 1) (lt0 2)),
           ordered := le_max_left _ _, hom := ?_, inc := ?_ }
  · intro c v hc
    funext i
    change r i * face _ _ _ (c*v i) (c*v (i+1)) (c*v (i+2)) = c*(r i*face _ _ _ _ _ _)
    rw [face_scale hc]
    ring
  · intro u v hu huv i
    have d := sub_nonneg.mpr (mass_le huv)
    have E := row i (u i) (u (i+1)) (u (i+2)) (v i) (v (i+1)) (v (i+2))
      (hu i) (hu _) (hu _) (huv i) (huv _) (huv _)
    have z : (v i-u i)+(v (i+1)-u (i+1))+(v (i+2)-u (i+2)) = mass v-mass u := by
      rw [← cyclic_mass v i, ← cyclic_mass u i]
      ring
    rw [z,cyclic_mass s i] at E
    change _ ≤ r i * _ - r i * _ ∧ r i * _ - r i * _ ≤ _
    rw [← mul_sub]
    constructor
    · calc
        _ ≤ t i*(mass v-mass u) := mul_le_mul_of_nonneg_right (minimum_le t i) d
        _ = r i*(m i*(mass v-mass u)) := by dsimp [t]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left E.1 (hr i).le
    · calc
        _ ≤ r i*(mass s*(mass v-mass u)) := mul_le_mul_of_nonneg_left E.2 (hr i).le
        _ = (r i*mass s)*(mass v-mass u) := by ring
        _ ≤ high*(mass v-mass u) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (coord_le_mass hr i) (mass_pos hs.1).le) d
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) d

theorem area_pos {s : Triple} (hs : isTriangle s) : 0 < twiceArea s := by
  have t0 := hs.2 0
  have t1 := hs.2 1
  have t2 := hs.2 2
  change s 0 < s 1 + s 2 at t0
  change s 1 < s 2 + s 0 at t1
  change s 2 < s 0 + s 1 at t2
  have h0 := hs.1 0
  have h1 := hs.1 1
  have h2 := hs.1 2
  unfold twiceArea
  apply div_pos _ (by norm_num)
  apply Real.sqrt_pos.mpr
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

theorem update_cont (s r : Triple) : Continuous (update s r) := by
  apply continuous_pi
  intro i
  dsimp [update,perimeter,face,diagonal]
  fun_prop

end
end ElkiesCoordinates

open OMA.S_mo_311013 ElkiesCoordinates Filter

namespace ElkiesCoordinates
noncomputable section

private def centroid : Triple := fun _ => 1/3
private theorem centroid_pos : positive centroid := by intro i; norm_num [centroid]
private theorem centroid_mass : mass centroid = 1 := by norm_num [mass,centroid]

private theorem bary_orbit {s r : Triple} (K : ConeMap (update s r)) (n : ℕ) :
    bary s r n = normal ((update s r)^[n] centroid) := by
  induction n with
  | zero =>
    funext i
    change 1/3 = centroid i / mass centroid
    rw [centroid_mass,div_one]
    rfl
  | succ n ih =>
    rw [bary,ih,Function.iterate_succ_apply', K.normal_update (K.positive_iter centroid_pos n)]

private theorem perimeter_pos {s r w : Triple} (K : ConeMap (update s r))
    (hr : positive r) (hw : positive w) (i : Fin 3) : 0 < perimeter s w i := by
  have p := K.preserves hw i
  change 0 < r i * perimeter s w i at p
  exact pos_of_mul_pos_right p (hr i).le

/-- At a normalized fixed point, twice the area divided by the sum of the
weighted perimeters is the common factor between actual and target radii. -/
private theorem fixed_represents {s r w : Triple} (hs : isTriangle s) (hr : positive r)
    (K : ConeMap (update s r)) (hw : positive w) (hm : mass w = 1)
    (fixed : normal (update s r w) = w) : represents s r w := by
  let T := mass (update s r w)
  have hp : 0 < T := mass_pos (K.preserves hw)
  refine ⟨hw,hm,twiceArea s/T,div_pos (area_pos hs) hp,?_⟩
  intro i
  have h := congrFun fixed i
  change r i * perimeter s w i / T = w i at h
  have key := (div_eq_iff hp.ne').mp h
  have p := perimeter_pos K hr hw i
  unfold inradii
  field_simp [hp.ne',p.ne']
  nlinarith only [congrArg (fun z : ℝ => twiceArea s*z) key]

private theorem represents_fixed {s r w : Triple} (hs : isTriangle s) (hr : positive r)
    (K : ConeMap (update s r)) (hw : represents s r w) : normal (update s r w) = w := by
  obtain ⟨pos,hm,c,hc,val⟩ := hw
  have raw : update s r w = scale (twiceArea s/c) w := by
    funext i
    have h := val i
    change twiceArea s*w i/perimeter s w i = c*r i at h
    have key := (div_eq_iff (perimeter_pos K hr pos i).ne').1 h
    change r i*perimeter s w i = (twiceArea s/c)*w i
    field_simp [hc.ne']
    linarith only [key]
  rw [raw,normal_scale (div_pos (area_pos hs) hc)]
  funext i
  simp [normal,hm]

theorem coordinates (s r : Triple) (hs : isTriangle s) (hr : positive r) :
    ∃ p : Triple, (∀ i, Tendsto (fun n => bary s r n i) atTop (nhds (p i))) ∧
      represents s r p ∧ ∀ w, represents s r w → w = p := by
  let K := perimeterCone s r hs hr
  obtain ⟨p,ho⟩ := K.orbit_limit centroid_pos
  have hp (i : Fin 3) : Tendsto (fun n => bary s r n i) atTop (nhds (p i)) := by
    simpa only [bary_orbit K] using ho i
  have bp (n : ℕ) : positive (bary s r n) := by
    rw [bary_orbit K]
    exact normal_pos (K.positive_iter centroid_pos n)
  have bm (n : ℕ) : mass (bary s r n) = 1 := by
    rw [bary_orbit K]
    exact normal_mass (K.positive_iter centroid_pos n)
  have hmass : mass p = 1 := by
    have z : Tendsto (fun n => mass (bary s r n)) atTop (nhds (mass p)) :=
      ((hp 0).add (hp 1)).add (hp 2)
    simp only [bm] at z
    exact tendsto_nhds_unique z tendsto_const_nhds
  have ps (i : Fin 3) : Tendsto (fun n => bary s r (n+1) i) atTop (nhds (p i)) :=
    (hp i).comp (tendsto_add_atTop_nat 1)
  have pp : positive p := by
    intro i
    have bound : K.lo/(3*K.hi) ≤ p i := le_of_tendsto_of_tendsto
      (tendsto_const_nhds (x := K.lo/(3*K.hi))) (ps i) (Eventually.of_forall fun n => K.floor (bp n) i)
    exact (div_pos K.lo_pos (mul_pos (by norm_num) K.hi_pos)).trans_le bound
  have yseq : Tendsto (fun n => update s r (bary s r n)) atTop (nhds (update s r p)) :=
    (update_cont s r).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hp)
  have yc := tendsto_pi_nhds.mp yseq
  have ym : Tendsto (fun n => mass (update s r (bary s r n))) atTop (nhds (mass (update s r p))) :=
    ((yc 0).add (yc 1)).add (yc 2)
  have fixed : normal (update s r p) = p := by
    funext i
    have out : Tendsto (fun n => bary s r (n+1) i) atTop (nhds (normal (update s r p) i)) :=
      (yc i).div ym (mass_pos (K.preserves pp)).ne'
    exact tendsto_nhds_unique out (ps i)
  refine ⟨p,hp,fixed_represents hs hr K pp hmass fixed,?_⟩
  intro w hw
  funext i
  exact tendsto_nhds_unique
    (K.fixed_limit centroid_pos hw.1 hw.2.1 (represents_fixed hs hr K hw) i) (ho i)

end
end ElkiesCoordinates

namespace ElkiesCoordinates
open OMA.S_mo_311013 Filter
noncomputable section

private theorem normalize_bracket_aux {a b : Triple} (ha : positive a) (hb : positive b)
    {l u : ℝ} (hl : 0 < l) (low : ∀ i, l*b i ≤ a i) (high : ∀ i, a i ≤ u*b i)
    (i : Fin 3) : dist (normal a i) (normal b i) ≤ (u-l)/l := by
  have am := mass_pos ha
  have bm := mass_pos hb
  let t := mass a / mass b
  have lo := mass_le (u := scale l b) (v := a) low
  have hi := mass_le (u := a) (v := scale u b) high
  rw [mass_scale] at lo hi
  have lt0 : l ≤ t := (le_div_iff₀ bm).2 lo
  have ut0 : t ≤ u := (div_le_iff₀ bm).2 hi
  have gap := sub_nonneg.mpr (lt0.trans ut0)
  have coord : |a i-t*b i| ≤ (u-l)*b i := by
    apply abs_le.mpr
    constructor
    · nlinarith only [low i, mul_nonneg (sub_nonneg.mpr ut0) (hb i).le]
    · nlinarith only [high i, mul_nonneg (sub_nonneg.mpr lt0) (hb i).le]
  have eqn : normal a i - normal b i = (a i-t*b i)/mass a := by
    dsimp [t,normal]
    field_simp [am.ne',bm.ne']
  rw [Real.dist_eq,eqn,abs_div,abs_of_pos am]
  apply (div_le_div_iff₀ am hl).2
  calc
    _ ≤ ((u-l)*b i)*l := mul_le_mul_of_nonneg_right coord hl.le
    _ ≤ ((u-l)*mass b)*l := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (coord_le_mass hb i) gap) hl.le
    _ = (u-l)*(l*mass b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lo gap


namespace ConeMap

/-- A computable enclosure of the coordinate error from one perimeter update. -/
theorem residual_error {F : Triple → Triple} (K : ConeMap F)
    {a p : Triple} (ha : positive a) (hp : positive p) (hm : mass p = 1)
    (fixed : normal (F p) = p) {l u : ℝ} (hl : 0 < l)
    (low : ∀ i, l * F a i ≤ a i) (high : ∀ i, a i ≤ u * F a i) (i : Fin 3) :
    dist (normal a i) (p i) ≤ ((u-l)/l) / (1 - K.rate) := by
  have hb := K.preserves ha
  have succ_bound (n : ℕ) :
      dist (normal (F^[n] a) i) (normal (F^[n+1] a) i) ≤ ((u-l)/l)*K.rate^n := by
    obtain ⟨L,U,hL,gap,le,ge⟩ := K.orbit_bounds ha hb hl.le low high n
    have pos := K.positive_iter hb n
    have hLpos := hl.trans_le hL
    have hgap : 0 ≤ U-L := sub_nonneg.mpr (le_of_mul_le_mul_right ((le i).trans (ge i)) (pos i))
    rw [Function.iterate_succ_apply]
    calc
      _ ≤ (U-L)/L := normalize_bracket_aux (K.positive_iter ha n) pos hLpos le ge i
      _ ≤ (U-L)/l := div_le_div_of_nonneg_left hgap hl hL
      _ = ((u-l)/l)*K.rate^n := by rw [gap]; ring
  simpa using dist_le_of_le_geometric_of_tendsto₀ (f := fun n => normal (F^[n] a) i)
    K.rate ((u-l)/l) K.rate_lt succ_bound (K.fixed_limit ha hp hm fixed i)

end ConeMap
end
end ElkiesCoordinates

/-- Error in one Elkies coordinate from a single update of a trial point.
The hypotheses can be checked with interval bounds on three perimeters. -/
theorem ElkiesCoordinates.coordinate_error {s r a p : Triple}
    (hs : isTriangle s) (hr : positive r) (ha : positive a) (hp : represents s r p)
    (K : ConeMap (update s r)) {l u : ℝ} (hl : 0 < l)
    (low : ∀ i, l * update s r a i ≤ a i) (high : ∀ i, a i ≤ u * update s r a i)
    (i : Fin 3) : dist (normal a i) (p i) ≤ ((u-l)/l) / (1 - K.rate) :=
  K.residual_error ha hp.1 hp.2.1 (represents_fixed hs hr K hp) hl low high i

namespace ElkiesCoordinates.IncenterExample
open OMA.S_mo_311013
noncomputable section

def sides : Triple := ![5, 3, 4]
def trial : Triple := ![(496555118469378928 / 1000000000000000000 : ℝ), (179143014541669035 / 1000000000000000000 : ℝ), (324301866988952037 / 1000000000000000000 : ℝ)]

private theorem triangle : isTriangle sides := by
  constructor
  · intro i
    fin_cases i
    · change (0 : ℝ) < 5
      norm_num
    · change (0 : ℝ) < 3
      norm_num
    · change (0 : ℝ) < 4
      norm_num
  · intro i
    fin_cases i
    · change (5 : ℝ) < 3 + 4
      norm_num
    · change (3 : ℝ) < 4 + 5
      norm_num
    · change (4 : ℝ) < 5 + 3
      norm_num

private theorem trial_pos : positive trial := by
  intro i
  fin_cases i <;> norm_num [trial, Fin.isValue]

private def d0 : ℝ := Real.sqrt (1460020822937905743853427115023343921 / 1000000000000000000000000000000000000 : ℝ)
private def d1 : ℝ := Real.sqrt (11727444357604496623853427115023343921 / 1000000000000000000000000000000000000 : ℝ)
private def d2 : ℝ := Real.sqrt (4622587217136769077853427115023343921 / 1000000000000000000000000000000000000 : ℝ)

/-- Kimberling's incenter-ratio example in the 3-4-5 triangle.
Each coordinate of the solution is within 3 × 10⁻¹⁷ of the given trial.
The three square-root intervals and the final error bound are rational certificates. -/
theorem incenter_coordinates {p : Triple} (hp : represents sides sides p) (i : Fin 3) :
    dist (trial i) (p i) ≤ 3 / 10^17 := by
  have lo0 : (120831321392174874446391010 / 100000000000000000000000000 : ℝ) ≤ d0 := Real.le_sqrt_of_sq_le (by norm_num)
  have hi0 : d0 ≤ (120831321392174874446391011 / 100000000000000000000000000 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have lo1 : (342453564116428734590390510 / 100000000000000000000000000 : ℝ) ≤ d1 := Real.le_sqrt_of_sq_le (by norm_num)
  have hi1 : d1 ≤ (342453564116428734590390511 / 100000000000000000000000000 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have lo2 : (215002028295938852006908667 / 100000000000000000000000000 : ℝ) ≤ d2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hi2 : d2 ≤ (215002028295938852006908668 / 100000000000000000000000000 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have eq0 : update sides sides trial 0 = 5 * (5 + d1 + d2) := by
    change 5 * face 5 3 4 (496555118469378928 / 1000000000000000000 : ℝ) (179143014541669035 / 1000000000000000000 : ℝ) (324301866988952037 / 1000000000000000000 : ℝ) = _
    norm_num [face, diagonal, cosine, d1, d2]
  have eq1 : update sides sides trial 1 = 3 * (3 + d2 + d0) := by
    change 3 * face 3 4 5 (179143014541669035 / 1000000000000000000 : ℝ) (324301866988952037 / 1000000000000000000 : ℝ) (496555118469378928 / 1000000000000000000 : ℝ) = _
    norm_num [face, diagonal, cosine, d2, d0]
  have eq2 : update sides sides trial 2 = 4 * (4 + d0 + d1) := by
    change 4 * face 4 5 3 (324301866988952037 / 1000000000000000000 : ℝ) (496555118469378928 / 1000000000000000000 : ℝ) (179143014541669035 / 1000000000000000000 : ℝ) = _
    norm_num [face, diagonal, cosine, d0, d1]
  have low (j : Fin 3) : (939150772916317906540996 / 100000000000000000000000000 : ℝ) * update sides sides trial j ≤ trial j := by
    fin_cases j
    · change _ * update sides sides trial 0 ≤ (496555118469378928 / 1000000000000000000 : ℝ)
      rw [eq0]
      linarith only [hi1, hi2]
    · change _ * update sides sides trial 1 ≤ (179143014541669035 / 1000000000000000000 : ℝ)
      rw [eq1]
      linarith only [hi2, hi0]
    · change _ * update sides sides trial 2 ≤ (324301866988952037 / 1000000000000000000 : ℝ)
      rw [eq2]
      linarith only [hi0, hi1]
  have high (j : Fin 3) : (939150772916317908155056 / 100000000000000000000000000 : ℝ) * update sides sides trial j ≥ trial j := by
    fin_cases j
    · change _ * update sides sides trial 0 ≥ (496555118469378928 / 1000000000000000000 : ℝ)
      rw [eq0]
      linarith only [lo1, lo2]
    · change _ * update sides sides trial 1 ≥ (179143014541669035 / 1000000000000000000 : ℝ)
      rw [eq1]
      linarith only [lo2, lo0]
    · change _ * update sides sides trial 2 ≥ (324301866988952037 / 1000000000000000000 : ℝ)
      rw [eq2]
      linarith only [lo0, lo1]
  let K := perimeterCone sides sides triangle triangle.1
  have rate : K.rate = 15/16 := by
    have hL : K.lo = 9 := by
      change min (5 * faceMinimum 5 3 4) (min (3 * faceMinimum 3 4 5) (4 * faceMinimum 4 5 3)) = 9
      norm_num [faceMinimum,cosine]
    have hH : K.hi = 144 := by
      change max (min (5 * faceMinimum 5 3 4) (min (3 * faceMinimum 3 4 5) (4 * faceMinimum 4 5 3)))
        ((5+3+4)*(5+3+4)) = 144
      norm_num [faceMinimum,cosine]
    rw [ConeMap.rate,hL,hH]
    norm_num
  have m : mass trial = 1 := by
    change (496555118469378928 / 1000000000000000000 : ℝ) + (179143014541669035 / 1000000000000000000 : ℝ) + (324301866988952037 / 1000000000000000000 : ℝ) = 1
    norm_num
  have bound := coordinate_error triangle triangle.1 trial_pos hp K (by norm_num) low high i
  rw [rate] at bound
  simpa only [normal, m, div_one] using (bound.trans (show _ ≤ (3 / 10^17 : ℝ) from by norm_num))

end
end ElkiesCoordinates.IncenterExample

namespace ElkiesCoordinates.Isosceles
noncomputable section

/-- The positive root that selects the point on the axis of symmetry. -/
def axisRoot (q t : ℝ) : ℝ :=
  let B := 2-t*(1-q)
  (B + Real.sqrt (B^2+4*(t+2)*t*q)) / (2*(t+2))

theorem root_equation {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    q < axisRoot q t ∧ axisRoot q t < 1 ∧
    t*(1+axisRoot q t)*(axisRoot q t-q) = 2*axisRoot q t*(1-axisRoot q t) := by
  let A := t+2
  let B := 2-t*(1-q)
  let D := Real.sqrt (B^2+4*A*t*q)
  let k := axisRoot q t
  have ha : 0 < A := by dsimp [A]; linarith
  have hp : 0 < 4*A*t*q := by positivity
  have dd : D^2 = B^2+4*A*t*q := Real.sq_sqrt (by nlinarith only [sq_nonneg B,hp])
  have dn : 0 ≤ D := Real.sqrt_nonneg _
  have bd : -B < D := by
    by_contra! h
    have zz : D^2 ≤ (-B)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ -B+D)]
    nlinarith only [zz,dd,hp]
  have hk : 0 < k := div_pos (by linarith only [bd] : 0 < B+D) (by positivity : 0 < 2*A)
  have kv : 2*A*k=B+D := by change 2*A*((B+D)/(2*A))=B+D; field_simp
  have poly : A*k^2-B*k=t*q := by
    have zz : (2*A*k-B)^2=D^2 := by rw [kv]; ring
    apply (mul_left_cancel₀ (a:=4*A) (by positivity : 4*A≠0))
    nlinarith only [zz,dd]
  have slope : 0 < A*k-B := by
    have z : 0 < (A*k-B)*k := by nlinarith only [poly, mul_pos ht hq]
    exact pos_of_mul_pos_left z hk.le
  have factor (z : ℝ) :
      A*z^2-B*z-t*q = (z-k)*(A*z+(A*k-B)) := by linear_combination poly
  have below : A*q^2-B*q-t*q < 0 := by
    dsimp [A,B]
    nlinarith only [mul_neg_of_pos_of_neg hq (sub_neg.mpr hq1)]
  have above : 0 < A*1^2-B*1-t*q := by
    dsimp [A,B]
    nlinarith only [mul_pos ht (sub_pos.mpr hq1)]
  rw [factor] at below above
  have kq : q < k := sub_neg.mp (neg_of_mul_neg_left below (by positivity))
  have k1 : k < 1 := sub_pos.mp (pos_of_mul_pos_left above (by positivity))
  refine ⟨kq,k1,?_⟩
  change t*(1+k)*(k-q)=2*k*(1-k)
  dsimp [A,B] at poly
  linarith only [poly]

end
end ElkiesCoordinates.Isosceles

namespace ElkiesCoordinates.Isosceles
open OMA.S_mo_311013
noncomputable section

def sides (b : ℝ) : Triple := ![2,b,b]
def weights (y : ℝ) : Triple := ![y,(1-y)/2,(1-y)/2]
def ratios (t : ℝ) : Triple := ![t,1,1]

private theorem square_root {x z : ℝ} (hz : 0 ≤ z) (eq : x = z^2) :
    Real.sqrt x = z := by rw [eq, Real.sqrt_sq hz]

private theorem axis_geometry {b h y L : ℝ} (hb : 0 < b) (hh : 0 < h) (hy : y < 1)
    (hL : 0 ≤ L) (leg : b^2 = 1+h^2) (sqL : L^2 = 1+(h*y)^2) :
    twiceArea (sides b) = 2*h ∧
    perimeter (sides b) (weights y) 0 = 2+2*L ∧
    perimeter (sides b) (weights y) 1 = b+L+h*(1-y) ∧
    perimeter (sides b) (weights y) 2 = b+L+h*(1-y) := by
  let v := (1-y)/2
  have ds : diagonal (cosine b 2 b) (b*y) (2*v) = L := by
    apply square_root hL
    dsimp [cosine,v]
    rw [sqL]
    field_simp [hb.ne']
    linear_combination (2*y^2) * leg
  have ds' : diagonal (cosine b b 2) (2*v) (b*y) = L := by
    calc
      _ = diagonal (cosine b 2 b) (b*y) (2*v) := by
        unfold diagonal cosine
        congr 1
        ring
      _ = L := ds
  have dt : diagonal (cosine 2 b b) (b*v) (b*v) = h*(1-y) := by
    apply square_root (mul_nonneg hh.le (sub_nonneg.mpr hy.le))
    dsimp [cosine,v]
    field_simp [hb.ne']
    linear_combination (4*(1-y)^2) * leg
  have mass' : y+v+v=1 := by dsimp [v]; ring
  have mass'' : v+v+y=1 := by linarith
  have mass''' : v+y+v=1 := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · change Real.sqrt ((2+b+b)*(b+b-2)*(b+2-b)*(2+b-b))/2 = 2*h
    rw [square_root (z:=4*h) (by positivity)]
    · ring
    · linear_combination 16*leg
  · change face 2 b b y v v = _
    unfold face
    rw [mass',ds]
    ring
  · change face b b 2 v v y = _
    unfold face
    rw [mass'',ds',dt]
    ring
  · change face b 2 b v y v = _
    unfold face
    rw [mass''',ds',dt]
    ring

def legLength (q : ℝ) : ℝ := (1+q^2)/(2*q)
def height (q : ℝ) : ℝ := (1-q^2)/(2*q)
def apexWeight (q k : ℝ) : ℝ := q*(1-k^2)/(k*(1-q^2))

private theorem leg_circle {q : ℝ} (hq : 0 < q) :
    (legLength q)^2 = 1+(height q)^2 := by
  dsimp [legLength,height]
  field_simp [hq.ne']
  ring

/-- In units in which the equal half-base has length one, the leg is
`(1+q²)/(2q)`. This gives the barycentric coordinates in radicals for every
positive reflection-symmetric triple of prescribed inradii. -/
theorem radical_coordinates {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 0 < t) :
    represents (sides (legLength q)) (ratios t) (weights (apexWeight q (axisRoot q t))) := by
  let k := axisRoot q t
  obtain ⟨kq,k1,eq⟩ := root_equation hq hq1 ht
  change q < k at kq
  change k < 1 at k1
  change t*(1+k)*(k-q) = 2*k*(1-k) at eq
  have hk := hq.trans kq
  let b := legLength q
  let h := height q
  let L := legLength k
  let y := apexWeight q k
  have Q : 0 < 1-q^2 := by nlinarith only [mul_pos (sub_pos.mpr hq1) (by linarith : 0 < 1+q)]
  have K : 0 < 1-k^2 := by nlinarith only [mul_pos (sub_pos.mpr k1) (by linarith : 0 < 1+k)]
  have hb : 0 < b := div_pos (by positivity) (by positivity)
  have hh : 0 < h := div_pos Q (by positivity)
  have hL : 0 < L := div_pos (by positivity) (by positivity)
  have hy : 0 < y := div_pos (mul_pos hq K) (mul_pos hk Q)
  have hy1 : y < 1 := by
    apply (div_lt_one (mul_pos hk Q)).2
    nlinarith only [mul_pos (sub_pos.mpr kq) (by positivity : 0 < 1+k*q)]
  have ys : h*y=height k := by
    dsimp [h,y,height,apexWeight]
    field_simp [hq.ne',hk.ne',Q.ne']
  have circle : L^2=1+(h*y)^2 := by rw [ys]; exact leg_circle hk
  obtain ⟨area,A,B,C⟩ := axis_geometry hb hh hy1 hL.le (leg_circle hq) circle
  have hK : 0 < 1+k := by positivity
  have pK : 0 < 1+k*q := by positivity
  have eqA : 2*h*y/(2+2*L) = (1-k)/(1+k) := by
    rw [mul_assoc,ys]
    dsimp [height,L,legLength]
    field_simp [hk.ne',hK.ne']
    ring
  have perB : b+L+h*(1-y)=(1+k*q)/q := by
    have a1 : b+h=1/q := by dsimp [b,h,height,legLength]; field_simp; ring
    have a2 : L-height k=k := by dsimp [L,legLength,height]; field_simp [hk.ne']; ring
    rw [show (1+k*q)/q=1/q+k by field_simp [hq.ne']]
    linarith only [a1,a2,ys]
  have eqB : 2*h*((1-y)/2)/(b+L+h*(1-y))=(k-q)/(2*k) := by
    rw [perB]
    dsimp [h,y,height,apexWeight]
    field_simp [hq.ne',hk.ne',Q.ne',pK.ne']
    ring
  have aRatio : (1-k)/(1+k) = (k-q)/(2*k)*t := by
    field_simp [hK.ne',hk.ne']
    linarith only [eq]
  refine ⟨?_,?_,(k-q)/(2*k),div_pos (sub_pos.mpr kq) (by positivity),?_⟩
  · intro j
    fin_cases j
    · exact hy
    · exact div_pos (sub_pos.mpr hy1) (by norm_num)
    · exact div_pos (sub_pos.mpr hy1) (by norm_num)
  · change y+(1-y)/2+(1-y)/2=1
    ring
  · intro j
    fin_cases j
    · change twiceArea (sides b)*y/perimeter (sides b) (weights y) 0=(k-q)/(2*k)*t
      rw [area,A,eqA,aRatio]
    · change twiceArea (sides b)*((1-y)/2)/perimeter (sides b) (weights y) 1=(k-q)/(2*k)*1
      rw [area,B,eqB,mul_one]
    · change twiceArea (sides b)*((1-y)/2)/perimeter (sides b) (weights y) 2=(k-q)/(2*k)*1
      rw [area,C,eqB,mul_one]

/-- Shape parameter computed directly from the leg length after normalizing the base to two. -/
def shape (b : ℝ) : ℝ := 1/(b+Real.sqrt (b^2-1))

private theorem shape_data {b : ℝ} (hb : 1 < b) :
    0 < shape b ∧ shape b < 1 ∧ legLength (shape b) = b := by
  let h := Real.sqrt (b^2-1)
  have sq : 0 < b^2-1 := by nlinarith only [mul_pos (sub_pos.mpr hb) (by linarith : 0 < b+1)]
  have hh : 0 < h := Real.sqrt_pos.mpr sq
  have den : 1 < b+h := by linarith
  have hd : 0 < b+h := by linarith
  have hq : 0 < shape b := one_div_pos.mpr hd
  have s : h^2=b^2-1 := Real.sq_sqrt sq.le
  have qeq : shape b=b-h := (div_eq_iff hd.ne').2 (by nlinarith only [s])
  have inv : 1/shape b=b+h := by dsimp [shape,h]; simp
  refine ⟨hq, (div_lt_one hd).2 den, ?_⟩
  calc
    legLength (shape b) = (shape b+1/shape b)/2 := by dsimp [legLength]; field_simp [hq.ne']; ring
    _ = b := by rw [inv,qeq]; ring

/-- In a triangle with sides `2,b,b` and target inradii `t:1:1`, this explicit
square-root formula gives the three normalized barycentric coordinates. -/
theorem radical_coordinates_from_sides (b t : ℝ) (hb : 1 < b) (ht : 0 < t) :
    represents (sides b) (ratios t)
      (weights (apexWeight (shape b) (axisRoot (shape b) t))) := by
  obtain ⟨hq,hq1,leg⟩ := shape_data hb
  simpa only [leg] using radical_coordinates hq hq1 ht

/-- For a triangle with sides proportional to 6, 5, 5, prescribing its incenter
ratio gives apex coordinate `(21√41-81)/128`. The two base coordinates are
equal and each is half the remainder. -/
theorem incenter_655 :
    represents (sides (5/3)) (ratios (6/5)) (weights ((21*Real.sqrt 41-81)/128)) := by
  have ds : (Real.sqrt 41)^2=41 := Real.sq_sqrt (by norm_num)
  have rt : axisRoot (1/3) (6/5) = (3+Real.sqrt 41)/16 := by
    have eval : Real.sqrt ((2-(6/5)*(1-1/3))^2+4*(6/5+2)*(6/5)*(1/3)) = 2*Real.sqrt 41/5 := by
      apply square_root (by positivity)
      nlinarith only [ds]
    dsimp only [axisRoot]
    rw [eval]
    ring
  have yy : apexWeight (1/3) ((3+Real.sqrt 41)/16) = (21*Real.sqrt 41-81)/128 := by
    dsimp [apexWeight]
    have pos : 0 < 3+Real.sqrt 41 := by positivity
    field_simp [pos.ne']
    nlinarith only [ds]
  have coord := radical_coordinates (q:=1/3) (t:=6/5) (by norm_num) (by norm_num) (by norm_num)
  rw [rt,yy,show legLength (1/3) = 5/3 by norm_num [legLength]] at coord
  exact coord

end
end ElkiesCoordinates.Isosceles

theorem OMA.solution : type_of% @OMA.S_mo_311013.main := ElkiesCoordinates.coordinates
