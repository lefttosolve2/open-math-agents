import OMAStatements.S_oeis_a124254

namespace OMA.S_oeis_a124254

private def normSq (q : ℤ × ℤ) : ℤ := q.1 ^ 2 + q.2 ^ 2

private theorem nonzero_norm (q : ℤ × ℤ) (hq : q ≠ 0) : 1 ≤ normSq q := by
  rcases q with ⟨x,y⟩
  change (x,y) ≠ (0,0) at hq
  change 1 ≤ x^2+y^2
  have : x ≠ 0 ∨ y ≠ 0 := by contrapose! hq; simp [hq.1, hq.2]
  rcases this with hx | hy
  · have : x ≤ -1 ∨ 1 ≤ x := by omega
    rcases this with h | h <;> nlinarith
  · have : y ≤ -1 ∨ 1 ≤ y := by omega
    rcases this with h | h <;> nlinarith

private theorem radius_bounds (n : ℕ) (hn : 2 ≤ n) :
    0 < (1 / (n : ℝ)) ∧ 1 / (n : ℝ) ≤ 1 / 2 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).2
    linarith

-- A nonzero lattice determinant separates the center ray from every noncollinear trunk.
private theorem visible_short (n : ℕ) (hn : 2 ≤ n) (q : ℤ × ℤ) (hq : q ≠ 0)
    (hg : Int.gcd q.1 q.2 = 1) (hs : normSq q < (n : ℤ)^2) :
    IsVisible n q := by
  obtain ⟨hR, hR2⟩ := radius_bounds n hn
  refine ⟨hq, ((q.1 : ℝ), (q.2 : ℝ)), ?_, ?_⟩
  · simp [trunk]
  intro p hp hpq t ht ht' h
  change (t * (q.1 : ℝ) - p.1)^2 + (t * (q.2 : ℝ) - p.2)^2 ≤ _ at h
  let d : ℤ := q.1*p.2-q.2*p.1
  have hs' : (q.1 : ℝ)^2 + (q.2 : ℝ)^2 < (n : ℝ)^2 := by
    exact_mod_cast hs
  have hn' : 0 < (n : ℝ) := by positivity
  have hRmul : (1 / (n : ℝ))^2 * (n : ℝ)^2 = 1 := by field_simp
  have hid : (d : ℝ)^2 + ((q.1 : ℝ)*(t*q.1-p.1)+(q.2 : ℝ)*(t*q.2-p.2))^2 =
      ((q.1 : ℝ)^2+(q.2 : ℝ)^2)*((t*q.1-p.1)^2+(t*q.2-p.2)^2) := by
    push_cast [d]
    ring
  have hd : d = 0 := by
    by_contra hne
    have hds : (1 : ℤ) ≤ d^2 := by
      have : d ≤ -1 ∨ 1 ≤ d := by omega
      rcases this with hneg | hpos <;> nlinarith
    have hds' : (1 : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast hds
    have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q.1 : ℝ)^2+(q.2 : ℝ)^2)
    have hm' := mul_lt_mul_of_pos_right hs' (sq_pos_of_pos hR)
    nlinarith only [hid, hds', hm, hm', hRmul,
      sq_nonneg ((q.1 : ℝ)*(t*q.1-p.1)+(q.2 : ℝ)*(t*q.2-p.2))]
  have hb := Int.gcd_eq_gcd_ab q.1 q.2
  rw [hg] at hb
  let k : ℤ := p.1 * Int.gcdA q.1 q.2 + p.2 * Int.gcdB q.1 q.2
  have hx : p.1 = k*q.1 := by
    dsimp [d] at hd
    dsimp [k]
    linear_combination p.1 * hb - Int.gcdB q.1 q.2 * hd
  have hy : p.2 = k*q.2 := by
    dsimp [d] at hd
    dsimp [k]
    linear_combination p.2 * hb + Int.gcdA q.1 q.2 * hd
  have hk0 : k ≠ 0 := by
    intro he
    apply hp
    exact Prod.ext (by simp [hx, he]) (by simp [hy, he])
  have hk1 : k ≠ 1 := by
    intro he
    apply hpq
    exact Prod.ext (by simp [hx, he]) (by simp [hy, he])
  have hk : (1 : ℝ) ≤ (t-k)^2 := by
    have : k ≤ -1 ∨ 2 ≤ k := by omega
    rcases this with hl | hr
    · have hl' : (k : ℝ) ≤ -1 := by exact_mod_cast hl
      nlinarith
    · have hr' : (2 : ℝ) ≤ k := by exact_mod_cast hr
      nlinarith
  have hq' : (1 : ℝ) ≤ (q.1 : ℝ)^2+(q.2 : ℝ)^2 := by
    exact_mod_cast nonzero_norm q hq
  have he : (t * (q.1 : ℝ) - p.1)^2 + (t * (q.2 : ℝ) - p.2)^2 =
      (t-k)^2 * ((q.1 : ℝ)^2+(q.2 : ℝ)^2) := by
    push_cast [hx, hy]
    ring
  have hm := mul_le_mul hk hq' (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  nlinarith [sq_nonneg (1 / 2 - 1 / (n : ℝ))]

private theorem visible_primitive (n : ℕ) (q : ℤ × ℤ)
    (hv : IsVisible n q) : Int.gcd q.1 q.2 = 1 := by
  obtain ⟨hq,z,hz,hclear⟩ := hv
  let g := Int.gcd q.1 q.2
  have hg : 0 < g := by
    by_contra! hg
    have hb : Int.gcd q.1 q.2 = 0 := by omega
    have he := Int.gcd_eq_zero_iff.mp hb
    exact hq (Prod.ext he.1 he.2)
  by_contra hg1
  have hg2 : (2 : ℝ) ≤ (g : ℝ) := by
    exact_mod_cast (show 2 ≤ g by omega)
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left q.1 q.2
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right q.1 q.2
  change q.1 = (g : ℤ)*x at hx
  change q.2 = (g : ℤ)*y at hy
  have hp : (x,y) ≠ 0 := by
    intro h
    have h' : x = 0 ∧ y = 0 := Prod.mk.inj h
    apply hq
    exact Prod.ext (by simp [hx, h'.1]) (by simp [hy, h'.2])
  have hpq : (x,y) ≠ q := by
    intro he
    have hxe := congrArg Prod.fst he
    have hye := congrArg Prod.snd he
    change x = q.1 at hxe
    change y = q.2 at hye
    have hg' : (g : ℤ) ≠ 1 := by exact_mod_cast hg1
    have hx0 : x = 0 := by
      have hh : ((g : ℤ)-1)*x = 0 := by linear_combination -hx-hxe
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hg')
    have hy0 : y = 0 := by
      have hh : ((g : ℤ)-1)*y = 0 := by linear_combination -hy-hye
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hg')
    exact hp (Prod.ext hx0 hy0)
  let t : ℝ := 1 / g
  have ht : 0 ≤ t := by positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  apply hclear (x,y) hp hpq t ht ht'
  change (t*z.1-x)^2 + (t*z.2-y)^2 ≤ _
  change (z.1-q.1)^2 + (z.2-q.2)^2 ≤ _ at hz
  have hx' : (q.1 : ℝ) = (g : ℝ)*x := by exact_mod_cast hx
  have hy' : (q.2 : ℝ) = (g : ℝ)*y := by exact_mod_cast hy
  have htg : t * (g : ℝ) = 1 := by
    dsimp [t]
    field_simp
  have he : (t*z.1-x)^2 + (t*z.2-y)^2 =
      t^2 * ((z.1-q.1)^2 + (z.2-q.2)^2) := by
    have hx'' : t*(q.1 : ℝ) = x := by rw [hx', ← mul_assoc, htg, one_mul]
    have hy'' : t*(q.2 : ℝ) = y := by rw [hy', ← mul_assoc, htg, one_mul]
    rw [← hx'', ← hy'']
    ring
  rw [he]
  exact mul_le_of_le_one_left (by positivity) (by nlinarith) |>.trans hz

-- Translate a Bézout solution by multiples of q to put its projection inside the segment.
private theorem split_center (q : ℤ × ℤ) (hg : Int.gcd q.1 q.2 = 1)
    (hD : 4 ≤ normSq q) :
    ∃ p : ℤ × ℤ, q.1*p.2-q.2*p.1 = 1 ∧ 0 < q.1*p.1+q.2*p.2 ∧
      q.1*p.1+q.2*p.2 < normSq q := by
  let x := -Int.gcdB q.1 q.2
  let y := Int.gcdA q.1 q.2
  let d := q.1*x+q.2*y
  let D := normSq q
  let k := d / D
  let p := (x-k*q.1,y-k*q.2)
  have hb := Int.gcd_eq_gcd_ab q.1 q.2
  rw [hg] at hb
  have hd : q.1*p.2-q.2*p.1 = 1 := by
    dsimp [p,x,y]
    linear_combination -hb
  have he : q.1*p.1+q.2*p.2 = d % D := by
    have h := Int.emod_add_mul_ediv d D
    change q.1*(x-k*q.1)+q.2*(y-k*q.2) = d%D
    change d % D + (q.1^2+q.2^2)*k = q.1*x+q.2*y at h
    linear_combination -h
  have hD' : 0 < D := by omega
  have hlo := Int.emod_nonneg d hD'.ne'
  have hhi := Int.emod_lt_of_pos d hD'
  refine ⟨p,hd, ?_, he.trans_lt hhi⟩
  by_contra! h
  have hz : q.1*p.1+q.2*p.2 = 0 := by omega
  have hp : p ≠ 0 := by
    intro hh
    simp [hh] at hd
  have hi : normSq q * normSq p = 1 := by
    dsimp [normSq]
    linear_combination (q.1*p.2-q.2*p.1+1)*hd + (q.1*p.1+q.2*p.2)*hz
  have hp' := nonzero_norm p hp
  nlinarith [mul_nonneg (show 0 ≤ normSq q-4 by omega) (show 0 ≤ normSq p-1 by omega)]

-- Intersect the sight segment with the perpendicular through the candidate blocker.
private theorem blocks {x y u v z w R : ℝ}
    (hR : 0 < R) (hR2 : R ≤ 1/2)
    (hD : 4 ≤ x^2+y^2)
    (hfar : 1 ≤ R^2*(x^2+y^2))
    (hz : (z-x)^2+(w-y)^2 ≤ R^2)
    (hd : 0 < x*u+y*v)
    (hgap : 0 < x*(x-u)+y*(y-v))
    (hr : 1 ≤ (x-u)^2+(y-v)^2)
    (hdet : (x*v-y*u)^2 = 1)
    (hside : 0 ≤ (x*v-y*u)*(x*w-y*z)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (t*z-u)^2+(t*w-v)^2 ≤ R^2 := by
  let D := x^2+y^2
  let d := x*u+y*v
  let e := x*z+y*w
  let c := x*v-y*u
  let f := x*w-y*z
  have hid : (e-D)^2+f^2 = D*((z-x)^2+(w-y)^2) := by dsimp [e,D,f]; ring
  have herror : (e-D)^2+f^2 ≤ D*R^2 := by
    rw [hid]
    exact mul_le_mul_of_nonneg_left hz (by dsimp [D]; positivity)
  have hgid : (D-d)^2+c^2 = D*((x-u)^2+(y-v)^2) := by dsimp [D,d,c]; ring
  have hgg : D ≤ (D-d)^2+1 := by
    change c^2 = 1 at hdet
    rw [← hdet, hgid]
    exact le_mul_of_one_le_right (by dsimp [D]; positivity) hr
  have hR' : R^2 ≤ 1/4 := by nlinarith
  have hgap' : 0 < D-d := by dsimp [D,d]; linarith only [hgap]
  -- The lattice spacing and determinant bound put the blocker before the target plane.
  have hde : d ≤ e := by
    by_contra! hh
    have hm := mul_pos (show 0 < d-e by linarith) (show 0 < (D-e)+(D-d) by linarith)
    have hm' := mul_nonneg (show 0 ≤ D by dsimp [D]; positivity)
      (show 0 ≤ 1/4-R^2 by linarith)
    change 4 ≤ D at hD
    nlinarith only [hm,hm',hD,hgg,herror,sq_nonneg f]
  have he : 0 < e := lt_of_lt_of_le hd hde
  let t := d/e
  have ht : 0 ≤ t := div_nonneg hd.le he.le
  have ht' : t ≤ 1 := (div_le_one he).2 hde
  have hte : t*e = d := div_mul_cancel₀ _ he.ne'
  have htf : (t*f)^2 ≤ D*R^2 := by
    have hf : f^2 ≤ D*R^2 := by nlinarith only [herror,sq_nonneg (e-D)]
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg f) (by nlinarith)).trans hf
  have hc : c^2 ≤ D*R^2 := by
    rw [hdet, mul_comm]
    exact hfar
  -- The transverse coordinates have the same sign, so their difference fits in the radius.
  have hcf : (t*f-c)^2 ≤ D*R^2 := by
    change 0 ≤ c*f at hside
    have hh : 0 ≤ c*(t*f) := by
      rw [show c*(t*f) = t*(c*f) by ring]
      exact mul_nonneg ht hside
    by_cases h : (t*f)^2 ≤ c^2
    · have hh' : 0 ≤ (t*f)*(c-t*f) := by
        by_contra! hneg
        have hneg' := mul_pos (show 0 < (t*f)^2-c*(t*f) by nlinarith only [hneg])
          (show 0 < (t*f)^2+c*(t*f) by nlinarith only [hneg,hh])
        nlinarith only [hneg', mul_nonneg (show 0 ≤ c^2-(t*f)^2 by linarith) (sq_nonneg (t*f))]
      nlinarith only [hc,hh']
    · have hh' : 0 ≤ c*(t*f-c) := by
        by_contra! hneg
        have hneg' := mul_pos (show 0 < c^2-c*(t*f) by nlinarith only [hneg])
          (show 0 < c^2+c*(t*f) by nlinarith only [hneg,hh])
        nlinarith only [hneg', mul_nonneg (show 0 ≤ (t*f)^2-c^2 by linarith) (sq_nonneg c)]
      nlinarith only [htf,hh']
  refine ⟨t,ht,ht',?_⟩
  have hdist : D*((t*z-u)^2+(t*w-v)^2) = (t*e-d)^2+(t*f-c)^2 := by
    dsimp [D,e,d,f,c]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < D by dsimp [D]; linarith)
  rwa [hdist, hte, sub_self, zero_pow (by decide), zero_add]

private theorem visible_bound (n : ℕ) (hn : 2 ≤ n) (q : ℤ × ℤ)
    (hv : IsVisible n q) : normSq q < (n : ℤ)^2 := by
  have hg := visible_primitive n q hv
  obtain ⟨hq,z,hz,hclear⟩ := hv
  obtain ⟨hR,hR2⟩ := radius_bounds n hn
  by_contra! hlong
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hD : 4 ≤ normSq q := by nlinarith
  obtain ⟨p,hp,hp0,hpD⟩ := split_center q hg hD
  let r := (q.1-p.1,q.2-p.2)
  have hr : q.1*r.2-q.2*r.1 = -1 := by dsimp [r]; linear_combination -hp
  have hr0 : 0 < q.1*r.1+q.2*r.2 := by dsimp [r, normSq] at *; nlinarith only [hpD]
  have hrD : q.1*r.1+q.2*r.2 < normSq q := by dsimp [r, normSq]; nlinarith only [hp0]
  have hblock (s : ℤ × ℤ) (hs : (q.1*s.2-q.2*s.1)^2 = 1)
      (hs0 : 0 < q.1*s.1+q.2*s.2) (hsD : q.1*s.1+q.2*s.2 < normSq q)
      (hside : 0 ≤ ((q.1 : ℝ)*s.2-q.2*s.1)*((q.1 : ℝ)*z.2-q.2*z.1)) : False := by
    have hsne : s ≠ 0 := by intro h; simp [h] at hs
    have hsneq : s ≠ q := by
      intro h
      subst s
      rw [mul_comm q.2 q.1, sub_self] at hs
      norm_num at hs
    have hgap := nonzero_norm (q.1-s.1,q.2-s.2) (by
      intro h
      obtain ⟨h1,h2⟩ := Prod.mk.inj h
      exact hsneq (Prod.ext (by omega) (by omega)))
    have hlong' : (n : ℝ)^2 ≤ (q.1 : ℝ)^2+(q.2 : ℝ)^2 := by exact_mod_cast hlong
    have hfar : 1 ≤ (1/(n : ℝ))^2*((q.1 : ℝ)^2+(q.2 : ℝ)^2) := by
      calc
        1 = (1/(n : ℝ))^2*(n : ℝ)^2 := by
          have : (n : ℝ) ≠ 0 := by positivity
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlong' (sq_nonneg _)
    obtain ⟨t,ht,ht',hh⟩ := blocks hR hR2 (by exact_mod_cast hD) hfar hz
      (by exact_mod_cast hs0)
      (by
        have hi : 0 < q.1*(q.1-s.1)+q.2*(q.2-s.2) := by
          dsimp [normSq] at hsD
          linarith
        exact_mod_cast hi)
      (by exact_mod_cast hgap) (by exact_mod_cast hs) hside
    exact hclear s hsne hsneq t ht ht' hh
  by_cases h : 0 ≤ (q.1 : ℝ)*z.2-q.2*z.1
  · apply hblock p (by rw [hp]; norm_num) hp0 hpD
    have hp' : (q.1 : ℝ)*p.2-q.2*p.1 = 1 := by exact_mod_cast hp
    simpa [hp'] using h
  · apply hblock r (by rw [hr]; norm_num) hr0 hrD
    have hr' : (q.1 : ℝ)*r.2-q.2*r.1 = -1 := by exact_mod_cast hr
    simpa [hr'] using (le_of_not_ge h)

private def ordered (n : ℕ) : Set (ℕ × ℕ) :=
  {xy | 0 < xy.1 ∧ xy.1 < xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧ xy.1^2+xy.2^2 < n^2}

private def signed (b : Bool) (x : ℕ) : ℤ := if b then -(x : ℤ) else x

private theorem signed_abs (b : Bool) (x : ℕ) : (signed b x).natAbs = x := by
  cases b <;> simp [signed]

private theorem signed_sq (b : Bool) (x : ℕ) : signed b x ^ 2 = (x : ℤ)^2 := by
  cases b <;> simp [signed]

private theorem signed_repr (x : ℤ) : ∃ b, signed b x.natAbs = x := by
  cases x with
  | ofNat x => exact ⟨false,rfl⟩
  | negSucc x => exact ⟨true,rfl⟩

private theorem signed_inj {b c : Bool} {x : ℕ} (hx : 0 < x)
    (h : signed b x = signed c x) : b = c := by
  cases b <;> cases c <;> simp [signed] at h ⊢ <;> omega

private def orient (a : (Bool × Bool × Bool) × (ℕ × ℕ)) : ℤ × ℤ :=
  let (s,b,c) := a.1
  let (x,y) := a.2
  if s then (signed b y,signed c x) else (signed b x,signed c y)

private def eight (n : ℕ) : Set ((Bool × Bool × Bool) × (ℕ × ℕ)) :=
  (Set.univ : Set (Bool × Bool × Bool)) ×ˢ ordered n

-- The primitive axis and diagonal points together contribute eight trunks.
private def special : Finset (ℤ × ℤ) :=
  {(0,1),(0,-1),(1,0),(-1,0),(1,1),(1,-1),(-1,1),(-1,-1)}

private theorem orient_inj (n : ℕ) : Set.InjOn orient (eight n) := by
  rintro ⟨⟨s,b,c⟩,x,y⟩ ha ⟨⟨s',b',c'⟩,x',y'⟩ hb h
  obtain ⟨hx,hxy,-,-⟩ : (x,y) ∈ ordered n := ha.2
  obtain ⟨hx',hxy',-,-⟩ : (x',y') ∈ ordered n := hb.2
  change 0 < x at hx
  change 0 < x' at hx'
  change x < y at hxy
  change x' < y' at hxy'
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have ha1 := congrArg Int.natAbs h1
  have ha2 := congrArg Int.natAbs h2
  cases s <;> cases s' <;> simp [orient, signed_abs] at ha1 ha2 h1 h2
  · subst x'; subst y'
    rw [signed_inj hx h1, signed_inj (by omega) h2]
  · omega
  · omega
  · subst x'; subst y'
    rw [signed_inj (by omega) h1, signed_inj hx h2]

private theorem ordered_finite (n : ℕ) : (ordered n).Finite := by
  apply ((Set.finite_Iio n).prod (Set.finite_Iio n)).subset
  rintro ⟨x,y⟩ (h : 0 < x ∧ x < y ∧ Nat.Coprime x y ∧ x^2+y^2 < n^2)
  have hy : y < n := by
    by_contra! hny
    have := Nat.pow_le_pow_left hny 2
    omega
  exact ⟨lt_trans h.2.1 hy,hy⟩

private theorem orient_valid (n : ℕ) {a : (Bool × Bool × Bool) × (ℕ × ℕ)}
    (ha : a ∈ eight n) :
    orient a ≠ 0 ∧ Int.gcd (orient a).1 (orient a).2 = 1 ∧
      normSq (orient a) < (n : ℤ)^2 ∧
      0 < (orient a).1.natAbs ∧ 0 < (orient a).2.natAbs ∧
      (orient a).1.natAbs ≠ (orient a).2.natAbs := by
  rcases a with ⟨⟨s,b,c⟩,x,y⟩
  obtain ⟨hx,hxy,hg,hn⟩ : 0 < x ∧ x < y ∧ Nat.Coprime x y ∧ x^2+y^2 < n^2 := ha.2
  have hy := hx.trans hxy
  have hz : (x : ℤ)^2+(y : ℤ)^2 < (n : ℤ)^2 := by exact_mod_cast hn
  have hg' : x.gcd y = 1 := hg
  have hne (a b : ℤ) (h : 0 < a.natAbs) : (a,b) ≠ 0 := by
    intro he
    have he' : a = 0 := congrArg Prod.fst he
    simp [he'] at h
  cases s
  · refine ⟨hne _ _ (by simpa [orient,signed_abs] using hx), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [orient,Int.gcd_def,signed_abs] using hg'
    · simpa [orient,normSq,signed_sq] using hz
    · simpa [orient,signed_abs] using hx
    · simpa [orient,signed_abs] using hy
    · simpa [orient,signed_abs] using hxy.ne
  · refine ⟨hne _ _ (by simpa [orient,signed_abs] using hy), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [orient,Int.gcd_def,signed_abs,Nat.gcd_comm y x] using hg'
    · simpa [orient,normSq,signed_sq,add_comm] using hz
    · simpa [orient,signed_abs] using hy
    · simpa [orient,signed_abs] using hx
    · simpa [orient,signed_abs] using hxy.ne.symm

private theorem sq_abs (x : ℤ) : x^2 = (x.natAbs : ℤ)^2 := by
  obtain ⟨b,hb⟩ := signed_repr x
  calc
    x^2 = signed b x.natAbs ^ 2 := by rw [hb]
    _ = _ := signed_sq _ _

private theorem visible_set (n : ℕ) (hn : 2 ≤ n) :
    {q | IsVisible n q} = orient '' eight n ∪ (special : Set (ℤ × ℤ)) := by
  ext q
  constructor
  · intro (hv : IsVisible n q)
    have hg : q.1.natAbs.gcd q.2.natAbs = 1 := visible_primitive n q hv
    have hb := visible_bound n hn q hv
    have hnq : q.1.natAbs^2+q.2.natAbs^2 < n^2 := by
      dsimp [normSq] at hb
      rw [sq_abs q.1, sq_abs q.2] at hb
      exact_mod_cast hb
    obtain ⟨b,hb⟩ := signed_repr q.1
    obtain ⟨c,hc⟩ := signed_repr q.2
    by_cases hx : q.1.natAbs = 0
    · have hy : q.2.natAbs = 1 := by simpa [hx] using hg
      right
      rcases q with ⟨u,v⟩
      rw [hx] at hb
      rw [hy] at hc
      dsimp only at hb hc
      rw [← hb, ← hc]
      cases b <;> cases c <;> decide
    by_cases hy : q.2.natAbs = 0
    · have hx' : q.1.natAbs = 1 := by simpa [hy] using hg
      right
      rcases q with ⟨u,v⟩
      rw [hx'] at hb
      rw [hy] at hc
      dsimp only at hb hc
      rw [← hb, ← hc]
      cases b <;> cases c <;> decide
    rcases lt_trichotomy q.1.natAbs q.2.natAbs with hl | he | hr
    · left
      exact ⟨((false,b,c),q.1.natAbs,q.2.natAbs),
        ⟨Set.mem_univ _, Nat.pos_of_ne_zero hx, hl, hg, hnq⟩, Prod.ext hb hc⟩
    · have hy' : q.2.natAbs = 1 := by simpa [he] using hg
      have hx' := he.trans hy'
      right
      rcases q with ⟨u,v⟩
      rw [hx'] at hb
      rw [hy'] at hc
      dsimp only at hb hc
      rw [← hb, ← hc]
      cases b <;> cases c <;> decide
    · left
      exact ⟨((true,b,c),q.2.natAbs,q.1.natAbs),
        ⟨Set.mem_univ _, Nat.pos_of_ne_zero hy, hr,
          by rwa [Nat.gcd_comm] at hg, by rwa [add_comm]⟩, Prod.ext hb hc⟩
  · rintro (⟨a,ha,rfl⟩ | h)
    · obtain ⟨h0,hg,hs,-⟩ := orient_valid n ha
      exact visible_short n hn _ h0 hg hs
    · have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
      have hn2 : (2 : ℤ) < (n : ℤ)^2 := by nlinarith
      change q ∈ special at h
      simp only [special, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        apply visible_short n hn <;>
        first | decide | (norm_num [normSq]; omega)

private theorem special_disjoint (n : ℕ) :
    Disjoint (orient '' eight n) (special : Set (ℤ × ℤ)) := by
  rw [Set.disjoint_left]
  rintro q ⟨a,ha,rfl⟩ h
  obtain ⟨-, -, -, hx, hy, he⟩ := orient_valid n ha
  generalize hq : orient a = q at *
  change q ∈ special at h
  simp only [special, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | (exact (by decide : ¬ 0 < Int.natAbs 0) hx) |
      (exact (by decide : ¬ 0 < Int.natAbs 0) hy) | exact he (by decide)

private theorem pairs_set (n : ℕ) (hn : 2 ≤ n) :
    {xy : ℕ × ℕ | 0 < xy.1 ∧ xy.1 ≤ xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧
      xy.1^2+xy.2^2 < n^2} = insert (1,1) (ordered n) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hx,hxy,hg,hs⟩
    rcases lt_or_eq_of_le hxy with hlt | he
    · exact Or.inr ⟨hx,hlt,hg,hs⟩
    · change x = y at he
      subst y
      have hx' : x = 1 := by simpa [Nat.Coprime] using hg
      exact Or.inl (by simp [hx'])
  · rintro (h | ⟨hx,hxy,hg,hs⟩)
    · have h' : (x,y) = (1,1) := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
      have hn' : 2 < n^2 := by nlinarith
      exact ⟨by decide,by decide,by decide,hn'⟩
    · exact ⟨hx,hxy.le,hg,hs⟩

private theorem result (n : ℕ) (hn : 2 ≤ n) :
    a n = Set.ncard {xy : ℕ × ℕ | 0 < xy.1 ∧ xy.1 ≤ xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧
      xy.1^2+xy.2^2 < n^2} := by
  classical
  have hf := (Set.finite_univ : (Set.univ : Set (Bool × Bool × Bool)).Finite).prod
    (ordered_finite n)
  have h8 : (Set.univ : Set (Bool × Bool × Bool)).ncard = 8 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    decide
  have hspecial : (special : Set (ℤ × ℤ)).ncard = 8 := by
    rw [Set.ncard_coe_finset]
    decide
  rw [a, visible_set n hn, Set.ncard_union_eq (special_disjoint n) (hf.image orient)
    special.finite_toSet, (orient_inj n).ncard_image, eight, Set.ncard_prod, h8, hspecial,
    pairs_set n hn, Set.ncard_insert_of_notMem (by simp [ordered] : (1,1) ∉ ordered n)
      (ordered_finite n)]
  omega

end OMA.S_oeis_a124254

theorem OMA.solution : type_of% @OMA.S_oeis_a124254.main :=
  OMA.S_oeis_a124254.result
