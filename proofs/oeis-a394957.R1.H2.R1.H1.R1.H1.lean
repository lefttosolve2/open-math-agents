import OMAReductions.R_oeis_a394957_R1_H2_R1_H1_R1

-- Credit: @para1lel
-- Type (2,1,1) in Huber’s notation, or (4,2,3) in @SubLebOw’s parent.
-- Uses the same method as our companion (3,0,1) proof in #264610.
-- Runge motivation for other shapes: @PythonProgrammer77, note #1196935.

namespace Shape211

open OMA.R_oeis_a394957_R1_H2_R1_H1_R1

/- Clear the four consecutive binomial ratios, using the parent's `eT`. -/
set_option maxHeartbeats 1200000 in
lemma quartic (n a : ℕ) (hn : 400 < n) (ha : a+4 ≤ n/2)
    (h : n.choose a + n.choose (a + 4) = n.choose (a + 2) + n.choose (a + 3)) :
    ∃ x y : ℤ, 130 ≤ x ∧ x+4 ≤ y ∧ y < 2*x+6 ∧
      x*(x+1)*(x+2)*(x+3)+((y-x-3)*(y+1)-(x+2)*(x+3))*(y+2)*(y+3)=0 := by
  let x : ℤ := a+1
  let y : ℤ := (n:ℤ)-a-3
  have hx : 1 ≤ x := by unfold x; omega
  have hy : x+4 ≤ y := by unfold x y; omega
  have e0 : (n.choose (a+1):ℤ)*x = (n.choose a:ℤ)*(y+3) := by
    unfold x y; linear_combination eT n a (by omega)
  have e1 : (n.choose (a+2):ℤ)*(x+1) = (n.choose (a+1):ℤ)*(y+2) := by
    have e := eT n (a+1) (by omega)
    push_cast at e
    unfold x y; linear_combination e
  have e2 : (n.choose (a+3):ℤ)*(x+2) = (n.choose (a+2):ℤ)*(y+1) := by
    have e := eT n (a+2) (by omega)
    push_cast at e
    unfold x y; linear_combination e
  have e3 : (n.choose (a+4):ℤ)*(x+3) = (n.choose (a+3):ℤ)*y := by
    have e := eT n (a+3) (by omega)
    push_cast at e
    unfold x y; linear_combination e
  have hz : (n.choose a:ℤ) + n.choose (a+4) = n.choose (a+2) + n.choose (a+3) := by
    exact_mod_cast h
  have hp : (0:ℤ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hf : x*(x+1)*(x+2)*(x+3)+((y-x-3)*(y+1)-(x+2)*(x+3))*(y+2)*(y+3)=0 := by
    refine (mul_eq_zero.mp (show (n.choose a:ℤ) * _ = 0 from ?_)).resolve_left hp.ne'
    linear_combination x*(x+1)*(x+2)*(x+3)*hz - x*(x+1)*(x+2)*e3 -
      x*(x+1)*(y-x-3)*e2 - x*((y-x-3)*(y+1)-(x+2)*(x+3))*e1 -
      ((y-x-3)*(y+1)-(x+2)*(x+3))*(y+2)*e0
  have hu : y < 2*x+6 := by
    by_contra! hle
    have h1 : 0 < x := by omega
    have h2 : 0 < y := by omega
    have h3 : 0 ≤ (y-x-3)*(y+1)-(x+2)*(x+3) := by
      exact sub_nonneg.mpr (mul_le_mul (by omega) (by omega) (by omega) (by omega))
    exact (show 0 < x*(x+1)*(x+2)*(x+3)+((y-x-3)*(y+1)-(x+2)*(x+3))*(y+2)*(y+3) by positivity).ne hf.symm
  exact ⟨x, y, by unfold x y at hu; unfold x; omega, hy, hu, hf⟩

end Shape211

namespace Shape211

/- In coordinates x = a+1, t = n−2a+3 the rational branch at infinity
   starts 180/x − 9060/x² + 555900/x³ − 38033100/x⁴ + 2784054660/x⁵ − 213365908260/x⁶.
   Take the polynomial part of A(x) F(x,t)/(t − branch), choosing the cubic
   A to cancel the t²/x, t²/x² and t/x coefficients. This gives the integer R.
   A [2/3] Padé approximant to the same branch gives the multiplier M.
   The exact identity M R − D A F = E reduces the proof to 0 < E < M. -/
set_option maxHeartbeats 3000000 in
lemma large (x t : ℤ) (hx : 10^13 ≤ x) (ht₀ : 11 ≤ t) (hu : t ≤ 2*x)
    (hf : x*(x+1)*(x+2)*(x+3)+((t-10)*(x+t-6)-(x+2)*(x+3))*(x+t-5)*(x+t-4)=0) : False := by
  have ht : 14 ≤ t := by
    by_contra! hlt
    suffices hneg : 0 < -(x*(x+1)*(x+2)*(x+3)+((t-10)*(x+t-6)-(x+2)*(x+3))*(x+t-5)*(x+t-4)) by
      rw [hf, neg_zero] at hneg
      exact lt_irrefl _ hneg
    obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hx
    interval_cases t <;> ring_nf <;> positivity
  let A := 201*x^3 + 27443*x^2 + 1011863*x + 8647601
  let D := 576891473*x^3 + 87088751498*x^2 + 3741996580439*x + 41282350793308
  let M := D*t - (103840465140*x^2 + 10449338524260*x + 205229265747840)
  let R := A*t^3 + (603*x^4 + 77304*x^3 + 2385694*x^2 + 3764908*x - 170952365)*t^2
    + (402*x^5 + 41821*x^4 + 392289*x^3 - 34041779*x^2 - 277249551*x + 987807118)*t
    - 201*x^6 - 36689*x^5 - 2120074*x^4 - 40300344*x^3 - 92894903*x^2 + 981341169*x - 1775214526
  let E := 92776145478110647440*t^3 + (308451716340487611120*x - 1961110656348978987600)*t^2
    + (285705896227806989280*x^2 - 5099368164747832592400*x + 11724639866726279293920)*t
    - 3567794937339839241600*x^2 + 15542775588246931965600*x - 21226788126886117312800
  have he : M*R = E := by
    dsimp only [M, D, R, E, A]
    linear_combination (576891473*x^3 + 87088751498*x^2 + 3741996580439*x + 41282350793308) *
      (201*x^3 + 27443*x^2 + 1011863*x + 8647601) * hf
  have hp : 0 < x := by omega
  have ht' : 0 < t := by omega
  have hxx : 10^13*x ≤ x^2 := by simpa [sq] using mul_le_mul_of_nonneg_right hx hp.le
  have hE : 0 < E := by
    dsimp only [E]
    have l : 0 ≤ 285705896227806989280*x^2 - 5099368164747832592400*x + 11724639866726279293920 := by omega
    have j : 0 ≤ 308451716340487611120*x - 1961110656348978987600 := by omega
    linarith only [mul_le_mul_of_nonneg_right ht l, mul_nonneg j (sq_nonneg t),
      pow_pos ht' 3, hx, hxx]
  have hM : E < M := by
    have htx : t^2 ≤ 4*x^2 := by nlinarith only [hu, hp, ht']
    have hc : 4*92776145478110647440*x^2 + 2*308451716340487611120*x^2 + 285705896227806989280*x^2 +
        11724639866726279293920 < 576891473*x^3 := by
      linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x), hxx, hx]
    dsimp only [E, M, D]
    linarith only [mul_lt_mul_of_pos_right hc ht', mul_le_mul_of_nonneg_right htx ht'.le,
      mul_le_mul_of_nonneg_right hu (mul_pos hp ht').le, sq_nonneg t, ht',
      mul_pos hp ht', mul_pos (sq_pos_of_pos hp) ht', hxx, hx]
  have hm : 0 < M := hE.trans hM
  have hr : 0 < R := pos_of_mul_pos_right (he.symm ▸ hE : 0 < M*R) hm.le
  have : M*1 ≤ M*R := mul_le_mul_of_nonneg_left (by omega) hm.le
  omega

end Shape211

namespace Shape211

private def stripPoly (x b t : ℤ) : ℤ :=
  b^4 * x * (x+1) * (x+2) * (x+3) +
    ((t-x*b-3*b)*(t+b)-(x+2)*(x+3)*b^2)*(t+2*b)*(t+3*b)

-- The secant slope from b*(x+4) increases strictly to its right.
private theorem strip_order {x b u v : ℤ} (hx : 0 ≤ x) (hb : 0 < b)
    (hu : b*(x+4) ≤ u) (hfu : 0 ≤ stripPoly x b u) (hfv : stripPoly x b v ≤ 0) :
    v ≤ u := by
  by_contra! huv
  obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hu
  obtain ⟨w, _, rfl⟩ := exists_nonneg_add_of_le huv.le
  have hw : 0 < w := by omega
  have h : 0 < stripPoly x b (b*(x+4)+z+w) * z - stripPoly x b (b*(x+4)+z) * (z+w) := by
    unfold stripPoly
    ring_nf
    positivity
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hfv hz))
    (lt_of_le_of_lt (mul_nonneg hfu (by positivity)) (sub_pos.mp h))

set_option maxHeartbeats 2000000 in
theorem strip (x y : ℤ) (hx : 130 ≤ x) (ht : x ≤ 10^14) (hy : x+4 ≤ y)
    (hf : x*(x+1)*(x+2)*(x+3)+((y-x-3)*(y+1)-(x+2)*(x+3))*(y+2)*(y+3)=0) :
    -180 * 10000000000000000000000000000000000000000 ≤
      x * (10000000000000000000000000000000000000000 * y -
        13247179572447460259609088544780973407344 * x -
        93537427571007739918502570658651975058931) ∧
      x * (10000000000000000000000000000000000000000 * y -
        13247179572447460259609088544780973407344 * x -
        93537427571007739918502570658651975058931) ≤
      -130 * 10000000000000000000000000000000000000000 := by
  let d : ℤ := 10000000000000000000000000000000000000000
  let p : ℤ := 13247179572447460259609088544780973407344
  let q : ℤ := 93537427571007739918502570658651975058931
  have hx' : 0 < x := by omega
  have hb : 0 < d*x := by unfold d; positivity
  have hy' : d*x*(x+4) ≤ d*x*y := mul_le_mul_of_nonneg_left hy hb.le
  have hf' : stripPoly x (d*x) (d*x*y) = 0 := by
    calc
      _ = (d*x)^4 * (x*(x+1)*(x+2)*(x+3)+((y-x-3)*(y+1)-(x+2)*(x+3))*(y+2)*(y+3)) := by
        unfold stripPoly
        ring
      _ = 0 := by rw [hf, mul_zero]
  have hu : d*x*(x+4) ≤ x*(p*x+q) - 130*d := by
    obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hx
    rw [← sub_nonneg]
    unfold p q d
    ring_nf
    positivity
  have hU : 0 ≤ stripPoly x (d*x) (x*(p*x+q) - 130*d) := by
    obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hx
    have htz : 0 ≤ 10^14 - z := by omega
    -- Absorb both leading rounding errors using the upper bound on z = x - 130.
    apply le_trans (show 0 ≤ d^3 * z^6 * (10^14-z) * (10^14+2000+z) by
      unfold d
      positivity)
    rw [← sub_nonneg]
    unfold stripPoly p q d
    ring_nf
    positivity
  have hL : stripPoly x (d*x) (x*(p*x+q) - 180*d) ≤ 0 := by
    obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hx
    rw [← sub_nonneg]
    unfold stripPoly p q d
    ring_nf
    positivity
  have h₁ := strip_order hx'.le hb hy' hf'.ge hL
  have h₂ := strip_order hx'.le hb hu hU hf'.le
  change -180*d ≤ x*(d*y-p*x-q) ∧ x*(d*y-p*x-q) ≤ -130*d
  rw [show x * (d*y - p*x - q) = d*x*y - x*(p*x+q) by ring]
  constructor <;> omega

end Shape211

namespace Shape211

private def countD : ℤ := 10000000000000000000000000000000000000000
private def countP : ℤ := 13247179572447460259609088544780973407344
private def countQ : ℤ := 93537427571007739918502570658651975058931

private def inRange (lo hi : ℤ) (f : ℤ → Bool) : Bool :=
  (List.range (hi - lo + 1).toNat).all fun i => f (lo + i)

private theorem inRange_sound {lo hi u : ℤ} {f : ℤ → Bool}
    (h : inRange lo hi f = true) (hl : lo ≤ u) (hr : u ≤ hi) : f u = true := by
  unfold inRange at h
  have h' := List.all_eq_true.mp h (u - lo).toNat (List.mem_range.mpr (by omega))
  rwa [show lo + ↑(u - lo).toNat = u by omega] at h'

-- Bound R below by the secant of -180D/x on [L,H] and above by the
-- tangent of -130D/x at the midpoint, clearing denominators.
private theorem affineStrip {L H x R : ℤ} (hL : 0 < L) (hl : L ≤ x) (hh : x ≤ H)
    (hb : -180 * countD ≤ x * R ∧ x * R ≤ -130 * countD) :
    180 * countD * (x - (L + H)) ≤ L * H * R ∧
    (L + H) * (L + H) * R ≤ 520 * countD * (x - (L + H)) := by
  have hx := hL.trans_le hl
  have hH := hx.trans_le hh
  have hd : 0 < countD := by decide
  constructor
  · apply le_of_mul_le_mul_left _ hx
    linear_combination L * H * hb.1 + 180 * countD *
      mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)
  · apply le_of_mul_le_mul_left _ hx
    linear_combination (L + H) * (L + H) * hb.2 + 130 * countD * sq_nonneg (2*x - (L+H))

private theorem lineBounds {L H x : ℤ} (hl : L ≤ x) (hh : x ≤ H) (e : ℤ) :
    min (e * L) (e * H) ≤ e * x ∧ e * x ≤ max (e * L) (e * H) := by
  rcases le_total 0 e with he | he
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hl he),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hh he)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hh he),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hl he)⟩

-- Project the strip onto the integer coordinate q*y - p*x.
private def projectStrip (L H p q : ℤ) (f : ℤ → Bool) : Bool :=
  let e := q * countP - p * countD
  let t := L + H
  let d := L * H
  let u := t * t
  let a := d * e + q * (180 * countD)
  let b := u * e + q * (520 * countD)
  let lo := -((-(min (a * L) (a * H) + q * (d * countQ - 180 * countD * t))) / (d * countD))
  let hi := (max (b * L) (b * H) + q * (u * countQ - 520 * countD * t)) / (u * countD)
  decide (0 ≤ q) && inRange lo hi f

private theorem projectStrip_sound {L H p q x y : ℤ} {f : ℤ → Bool}
    (hL : 0 < L) (hl : L ≤ x) (hh : x ≤ H)
    (hb : -180 * countD ≤ x * (countD * y - countP * x - countQ) ∧
      x * (countD * y - countP * x - countQ) ≤ -130 * countD)
    (h : projectStrip L H p q f = true) : f (q * y - p * x) = true := by
  rw [projectStrip, Bool.and_eq_true] at h
  have hq := of_decide_eq_true h.1
  have hd : 0 < countD := by decide
  have hH := (hL.trans_le hl).trans_le hh
  have hs := affineStrip hL hl hh hb
  let e := q * countP - p * countD
  apply inRange_sound h.2
  · rw [neg_le, Int.le_ediv_iff_mul_le (by positivity)]
    linear_combination q * hs.1 + (lineBounds hl hh (L * H * e + q * (180 * countD))).1
  · rw [Int.le_ediv_iff_mul_le (by positivity)]
    linear_combination q * hs.2 +
      (lineBounds hl hh ((L + H) * (L + H) * e + q * (520 * countD))).2

-- The determinant check suffices to justify the inverse change of coordinates.
private def rectangle (L H p q r s : ℤ) : Bool :=
  decide (q * r - p * s = 1) &&
    projectStrip L H p q fun u =>
      projectStrip L H r s fun v =>
        let x := s * u - q * v
        let y := r * u - p * v
        decide (x*(x+1)*(x+2)*(x+3)+((y-x-3)*(y+1)-(x+2)*(x+3))*(y+2)*(y+3) ≠ 0)

private theorem rectangle_sound {L H p q r s x y : ℤ}
    (hL : 0 < L) (hl : L ≤ x) (hh : x ≤ H)
    (hb : -180 * countD ≤ x * (countD * y - countP * x - countQ) ∧
      x * (countD * y - countP * x - countQ) ≤ -130 * countD)
    (hf : x*(x+1)*(x+2)*(x+3)+((y-x-3)*(y+1)-(x+2)*(x+3))*(y+2)*(y+3)=0)
    (h : rectangle L H p q r s = true) : False := by
  rw [rectangle, Bool.and_eq_true] at h
  have hd := of_decide_eq_true h.1
  have hr := projectStrip_sound hL hl hh hb h.2
  have hn := of_decide_eq_true (projectStrip_sound hL hl hh hb hr)
  have ex : s * (q * y - p * x) - q * (s * y - r * x) = x := by linear_combination x * hd
  have ey : r * (q * y - p * x) - p * (s * y - r * x) = y := by linear_combination y * hd
  simp only [ex, ey] at hn
  exact hn hf

private def cover (L top : ℤ) : List (ℤ × ℤ × ℤ × ℤ) → Bool
  | [] => decide (top < L)
  | (p, q, r, s) :: rest => rectangle L (2*L) p q r s && cover (2*L) top rest

private theorem cover_sound {L top x y : ℤ} {cert : List (ℤ × ℤ × ℤ × ℤ)}
    (hL : 0 < L) (hl : L ≤ x) (ht : x ≤ top)
    (hb : -180 * countD ≤ x * (countD * y - countP * x - countQ) ∧
      x * (countD * y - countP * x - countQ) ≤ -130 * countD)
    (hf : x*(x+1)*(x+2)*(x+3)+((y-x-3)*(y+1)-(x+2)*(x+3))*(y+2)*(y+3)=0)
    (h : cover L top cert = true) : False := by
  induction cert generalizing L with
  | nil => exact (not_lt_of_ge (hl.trans ht)) (of_decide_eq_true h)
  | cons a rest ih =>
    obtain ⟨p, q, r, s⟩ := a
    rw [cover, Bool.and_eq_true] at h
    by_cases hx : 2 * L ≤ x
    · exact ih (by omega) hx h.2
    · exact rectangle_sound hL hl (by omega) hb hf h.1

-- One pair of fractions per dyadic block starting at 130.
private def countCert : List (ℤ × ℤ × ℤ × ℤ) :=
  [(45, 34, 4, 3), (49, 37, 4, 3), (49, 37, 53, 40),
   (102, 77, 155, 117), (102, 77, 257, 194), (102, 77, 359, 271),
   (820, 619, 1179, 890), (820, 619, 1999, 1509), (820, 619, 2819, 2128),
   (6458, 4875, 9277, 7003), (6458, 4875, 22193, 16753), (6458, 4875, 28651, 21628),
   (63760, 48131, 92411, 69759), (63760, 48131, 347451, 262283),
   (63760, 48131, 1176331, 887986), (63760, 48131, 3471691, 2620702),
   (63760, 48131, 6404651, 4834728), (63760, 48131, 8189931, 6182396),
   (63760, 48131, 8827531, 6663706), (63760, 48131, 8955051, 6759968),
   (63760, 48131, 9018811, 6808099), (63760, 48131, 9018811, 6808099),
   (63760, 48131, 9018811, 6808099), (721568640, 544696051, 9018811, 6808099),
   (721568640, 544696051, 9018811, 6808099), (721568640, 544696051, 9018811, 6808099),
   (721568640, 544696051, 730587451, 551504150), (721568640, 544696051, 1452156091, 1096200201),
   (7982349095, 6025697056, 1452156091, 1096200201), (7982349095, 6025697056, 9434505186, 7121897257),
   (7982349095, 6025697056, 9434505186, 7121897257),
   (26851359467, 20269491570, 36285864653, 27391388827),
   (26851359467, 20269491570, 116839943054, 88199863537),
   (26851359467, 20269491570, 197394021455, 149008338247),
   (26851359467, 20269491570, 224245380922, 169277829817),
   (475342121311, 358825151204, 224245380922, 169277829817),
   (1174929623544, 886928132225, 699587502233, 528102981021)]

-- Separate the checks so the kernel can release each batch of candidate points.
set_option maxHeartbeats 2000000 in
private theorem countCert₁ : cover 130 (130*2^9-1) (countCert.take 9) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem countCert₂ :
    cover (130*2^9) (130*2^18-1) ((countCert.drop 9).take 9) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem countCert₃ :
    cover (130*2^18) (130*2^27-1) ((countCert.drop 18).take 9) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
private theorem countCert₄ :
    cover (130*2^27) (10^13) (countCert.drop 27) = true := by decide +kernel

theorem count (x y : ℤ) (hx : 130 ≤ x) (ht : x ≤ 10^13)
    (hb : -180 * 10000000000000000000000000000000000000000 ≤
      x * (10000000000000000000000000000000000000000 * y -
      13247179572447460259609088544780973407344 * x -
      93537427571007739918502570658651975058931) ∧
      x * (10000000000000000000000000000000000000000 * y -
      13247179572447460259609088544780973407344 * x -
      93537427571007739918502570658651975058931) ≤
      -130 * 10000000000000000000000000000000000000000)
    (hf : x*(x+1)*(x+2)*(x+3)+((y-x-3)*(y+1)-(x+2)*(x+3))*(y+2)*(y+3)=0) : False := by
  by_cases h₁ : x ≤ 130*2^9-1
  · exact cover_sound (by decide) hx h₁ hb hf countCert₁
  by_cases h₂ : x ≤ 130*2^18-1
  · exact cover_sound (by decide) (by omega) h₂ hb hf countCert₂
  by_cases h₃ : x ≤ 130*2^27-1
  · exact cover_sound (by decide) (by omega) h₃ hb hf countCert₃
  exact cover_sound (by decide) (by omega) ht hb hf countCert₄

end Shape211

theorem OMA.solution : OMA.R_oeis_a394957_R1_H2_R1_H1_R1.H1 := by
  intro n a hn ha h
  obtain ⟨x, y, hx, hy, hu, hf⟩ := Shape211.quartic n a hn ha h
  exfalso
  by_cases ht : x ≤ 10^13
  · exact Shape211.count x y hx ht (Shape211.strip x y hx (by omega) hy hf) hf
  · apply Shape211.large x (y-x+7) (by omega) (by omega) (by omega)
    linear_combination hf

