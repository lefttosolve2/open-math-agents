import OMAReductions.R_oeis_a394957_R1_H2_R1_H1_R1

-- Credit: @para1lel
-- The (3,0,1) collision in Huber’s notation, i.e. (4,3,3) in @SubLebOw’s parent.
-- Inspired by the Runge approach to other shapes in @PythonProgrammer77’s note #1196935.

namespace Shape301

open OMA.R_oeis_a394957_R1_H2_R1_H1_R1

/- Clear the four consecutive binomial ratios, using the parent's `eT`. -/
set_option maxHeartbeats 1200000 in
lemma quartic (n a : ℕ) (hn : 400 < n) (ha : a+4 ≤ n/2)
    (h : n.choose a + n.choose (a + 4) = n.choose (a + 3) + n.choose (a + 3)) :
    ∃ x y : ℤ, 130 ≤ x ∧ x+4 ≤ y ∧ y < 2*x+6 ∧
      x*(x+1)*(x+2)*(x+3)+(y-2*x-6)*(y+1)*(y+2)*(y+3)=0 := by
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
  have hz : (n.choose a:ℤ) + n.choose (a+4) = n.choose (a+3) + n.choose (a+3) := by
    exact_mod_cast h
  have hp : (0:ℤ) < n.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hf : x*(x+1)*(x+2)*(x+3)+(y-2*x-6)*(y+1)*(y+2)*(y+3)=0 := by
    refine (mul_eq_zero.mp (show (n.choose a:ℤ) * _ = 0 from ?_)).resolve_left hp.ne'
    linear_combination x*(x+1)*(x+2)*(x+3)*hz - x*(x+1)*(x+2)*e3 -
      x*(x+1)*(y-2*x-6)*e2 - x*(y-2*x-6)*(y+1)*e1 - (y-2*x-6)*(y+1)*(y+2)*e0
  have hu : y < 2*x+6 := by
    by_contra! hle
    have h1 : 0 < x := by omega
    have h2 : 0 < y := by omega
    have h3 : 0 ≤ y-2*x-6 := by omega
    exact (show 0 < x*(x+1)*(x+2)*(x+3)+(y-2*x-6)*(y+1)*(y+2)*(y+3) by positivity).ne hf.symm
  exact ⟨x, y, by unfold x y at hu; unfold x; omega, hy, hu, hf⟩

end Shape301

namespace Shape301

/- In the coordinates x = a+1, t = n−2a−1 the rational branch at infinity
   starts 18/x − 222/x² + 3150/x³ − 48816/x⁴ + 803250/x⁵ − 13792302/x⁶.
   Take the polynomial part of A(x) F(x,t)/(t − branch), choosing the cubic
   A to cancel the t²/x, t²/x² and t/x coefficients. This gives the integer R.
   A [2/3] Padé approximant to the same branch gives the multiplier M.
   The exact identity M R − D A F = E reduces the proof to 0 < E < M. -/
set_option maxHeartbeats 3000000 in
lemma large (x t : ℤ) (hx : 10^9 ≤ x) (ht : 7 ≤ t) (hu : t ≤ 2*x)
    (hf : x*(x+1)*(x+2)*(x+3)+(x+t-3-2*x-6)*(x+t-2)*(x+t-1)*(x+t)=0) : False := by
  let A := 885*x^3 + 25577*x^2 + 186531*x + 224694
  let D := 41693*x^3 + 1460881*x^2 + 14978379*x + 42150582
  let M := D*t - (750474*x^2 + 17040012*x + 76628190)
  let R := A*t^3 + (1770*x^4 + 40534*x^3 + 82068*x^2 - 1525068*x - 2229114)*t^2
    + (-26550*x^4 - 709785*x^3 - 4517525*x^2 - 3277245*x + 2123586)*t
    - 1770*x^6 - 72394*x^5 - 939120*x^4 - 4038804*x^3 - 2662398*x^2 + 1400238*x + 97698
  let E := 2475447494688*t^3 + (7036586814060*x - 14335146334620)*t^2
    + (5914308482136*x^2 - 33902491322232*x + 11869167765240)*t
    - 26138730495960*x^2 + 4689315861300*x - 7486420906620
  have he : M*R = E := by
    dsimp only [M, D, R, E, A]
    linear_combination (41693*x^3 + 1460881*x^2 + 14978379*x + 42150582) *
      (885*x^3 + 25577*x^2 + 186531*x + 224694) * hf
  have hp : 0 < x := by omega
  have ht' : 0 < t := by omega
  have hxx : 10^9*x ≤ x^2 := by simpa [sq] using mul_le_mul_of_nonneg_right hx hp.le
  have hE : 0 < E := by
    dsimp only [E]
    have l : 0 ≤ 5914308482136*x^2 - 33902491322232*x + 11869167765240 := by omega
    have j : 0 ≤ 7036586814060*x - 14335146334620 := by omega
    linarith only [mul_le_mul_of_nonneg_right ht l, mul_nonneg j (sq_nonneg t),
      pow_pos ht' 3, hx, hxx]
  have hM : E < M := by
    have htx : t^2 ≤ 4*x^2 := by nlinarith only [hu, hp, ht']
    have hc : 4*2475447494688*x^2 + 2*7036586814060*x^2 + 5914308482136*x^2 +
        11869167765240 < 41693*x^3 := by
      linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x), hxx, hx]
    dsimp only [E, M, D]
    linarith only [mul_lt_mul_of_pos_right hc ht', mul_le_mul_of_nonneg_right htx ht'.le,
      mul_le_mul_of_nonneg_right hu (mul_pos hp ht').le, sq_nonneg t, ht',
      mul_pos hp ht', mul_pos (sq_pos_of_pos hp) ht', hxx, hx]
  have hm : 0 < M := hE.trans hM
  have hr : 0 < R := pos_of_mul_pos_right (he.symm ▸ hE : 0 < M*R) hm.le
  have : M*1 ≤ M*R := mul_le_mul_of_nonneg_left (by omega) hm.le
  omega

end Shape301

namespace Shape301

private def stripPoly (x b t : ℤ) : ℤ :=
  b^4 * x * (x+1) * (x+2) * (x+3) + (t-(2*x+6)*b) * (t+b) * (t+2*b) * (t+3*b)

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
    (hf : x*(x+1)*(x+2)*(x+3)+(y-2*x-6)*(y+1)*(y+2)*(y+3)=0) :
    |x * (10000000000000000000000000000000000000000 * y -
      18392867552141611325518525646532866004242 * x -
      75352289676121299630077354180458542922201)| ≤
      18 * 10000000000000000000000000000000000000000 := by
  let d : ℤ := 10000000000000000000000000000000000000000
  let p : ℤ := 18392867552141611325518525646532866004242
  let q : ℤ := 75352289676121299630077354180458542922201
  have hx' : 0 < x := by omega
  have hb : 0 < d*x := by unfold d; positivity
  have hy' : d*x*(x+4) ≤ d*x*y := mul_le_mul_of_nonneg_left hy hb.le
  have hf' : stripPoly x (d*x) (d*x*y) = 0 := by
    calc
      _ = (d*x)^4 * (x*(x+1)*(x+2)*(x+3)+(y-2*x-6)*(y+1)*(y+2)*(y+3)) := by
        unfold stripPoly
        ring
      _ = 0 := by rw [hf, mul_zero]
  have hu : d*x*(x+4) ≤ x*(p*x+q) := by
    rw [← sub_nonneg]
    unfold p q d
    ring_nf
    positivity
  have hU : 0 ≤ stripPoly x (d*x) (x*(p*x+q)) := by
    unfold stripPoly p q d
    ring_nf
    positivity
  have hL : stripPoly x (d*x) (x*(p*x+q) - 18*d) ≤ 0 := by
    obtain ⟨z, hz, rfl⟩ := exists_nonneg_add_of_le hx
    have htz : 0 ≤ 10^14 - z := by omega
    -- Absorb both leading rounding errors using the upper bound on z = x - 130.
    apply le_trans _ (neg_nonpos.mpr (show 0 ≤ d^3 * z^6 * (10^14-z) * (10^14+2000+z) by
      unfold d
      positivity))
    rw [← sub_nonneg]
    unfold stripPoly p q d
    ring_nf
    positivity
  have h₁ := strip_order hx'.le hb hy' hf'.ge hL
  have h₂ := strip_order hx'.le hb hu hU hf'.le
  change |x * (d*y - p*x - q)| ≤ 18*d
  rw [show x * (d*y - p*x - q) = d*x*y - x*(p*x+q) by ring, abs_le]
  constructor <;> omega

end Shape301

namespace Shape301

private def countD : ℤ := 10000000000000000000000000000000000000000
private def countP : ℤ := 18392867552141611325518525646532866004242
private def countQ : ℤ := 75352289676121299630077354180458542922201

private def inRange (lo hi : ℤ) (f : ℤ → Bool) : Bool :=
  (List.range (hi - lo + 1).toNat).all fun i => f (lo + i)

private theorem inRange_sound {lo hi u : ℤ} {f : ℤ → Bool}
    (h : inRange lo hi f = true) (hl : lo ≤ u) (hr : u ≤ hi) : f u = true := by
  unfold inRange at h
  have h' := List.all_eq_true.mp h (u - lo).toNat (List.mem_range.mpr (by omega))
  rwa [show lo + ↑(u - lo).toNat = u by omega] at h'

-- Project the strip onto the integer coordinate u = q*y - p*x.
private def projectStrip (L H p q : ℤ) (f : ℤ → Bool) : Bool :=
  let e := q * countP - p * countD
  let lo := -((q * (18 * countD) - L * (min (e * L) (e * H) + q * countQ)) / (L * countD))
  let hi := (q * (18 * countD) + L * (max (e * L) (e * H) + q * countQ)) / (L * countD)
  decide (0 ≤ q) && inRange lo hi f

private theorem projectStrip_sound {L H p q x y : ℤ} {f : ℤ → Bool}
    (hL : 0 < L) (hl : L ≤ x) (hh : x ≤ H)
    (hb : |x * (countD * y - countP * x - countQ)| ≤ 18 * countD)
    (h : projectStrip L H p q f = true) : f (q * y - p * x) = true := by
  rw [projectStrip, Bool.and_eq_true] at h
  have hq := of_decide_eq_true h.1
  have hd := mul_pos hL (show 0 < countD by decide)
  have hb' : |L * (countD * y - countP * x - countQ)| ≤ 18 * countD := by
    rw [abs_mul, abs_of_pos hL]
    rw [abs_mul, abs_of_pos (hL.trans_le hl)] at hb
    exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hb
  let e := q * countP - p * countD
  have he : min (e * L) (e * H) ≤ e * x ∧ e * x ≤ max (e * L) (e * H) := by
    rcases le_total 0 e with he | he
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hl he),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hh he)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hh he),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hl he)⟩
  apply inRange_sound h.2
  · rw [neg_le, Int.le_ediv_iff_mul_le hd]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb').1 hq,
      mul_le_mul_of_nonneg_left he.1 hL.le]
  · rw [Int.le_ediv_iff_mul_le hd]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb').2 hq,
      mul_le_mul_of_nonneg_left he.2 hL.le]

-- Convergents and intermediate convergents of P/D give narrow projections.
-- The determinant check suffices to justify the inverse change of coordinates.
private def rectangle (L H p q r s : ℤ) : Bool :=
  decide (q * r - p * s = 1) &&
    projectStrip L H p q fun u =>
      projectStrip L H r s fun v =>
        let x := s * u - q * v
        let y := r * u - p * v
        decide (x * (x+1) * (x+2) * (x+3) + (y-2*x-6) * (y+1) * (y+2) * (y+3) ≠ 0)

private theorem rectangle_sound {L H p q r s x y : ℤ}
    (hL : 0 < L) (hl : L ≤ x) (hh : x ≤ H)
    (hb : |x * (countD * y - countP * x - countQ)| ≤ 18 * countD)
    (hf : x*(x+1)*(x+2)*(x+3)+(y-2*x-6)*(y+1)*(y+2)*(y+3)=0)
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
  | (p, q, r, s) :: rest => rectangle L (2*L-1) p q r s && cover (2*L) top rest

private theorem cover_sound {L top x y : ℤ} {cert : List (ℤ × ℤ × ℤ × ℤ)}
    (hL : 0 < L) (hl : L ≤ x) (ht : x ≤ top)
    (hb : |x * (countD * y - countP * x - countQ)| ≤ 18 * countD)
    (hf : x*(x+1)*(x+2)*(x+3)+(y-2*x-6)*(y+1)*(y+2)*(y+3)=0)
    (h : cover L top cert = true) : False := by
  induction cert generalizing L with
  | nil => exact (not_lt_of_ge (hl.trans ht)) (of_decide_eq_true h)
  | cons a rest ih =>
    obtain ⟨p, q, r, s⟩ := a
    rw [cover, Bool.and_eq_true] at h
    by_cases hx : 2 * L ≤ x
    · exact ih (by omega) hx h.2
    · exact rectangle_sound hL hl (by omega) hb hf h.1

-- One pair of fractions per block [130 * 2^i, 130 * 2^(i+1)).
private def countCert : List (ℤ × ℤ × ℤ × ℤ) :=
  [(11, 6, 46, 25),
   (103, 56, 46, 25), (103, 56, 46, 25), (103, 56, 46, 25), (103, 56, 46, 25),
   (103, 56, 149, 81), (103, 56, 31461, 17105), (103, 56, 31358, 17049),
   (103, 56, 31461, 17105), (103, 56, 31461, 17105),
   (31564, 17161, 31461, 17105), (31564, 17161, 31461, 17105),
   (31564, 17161, 283973, 154393), (31564, 17161, 283973, 154393),
   (599510, 325947, 283973, 154393), (599510, 325947, 883483, 480340),
   (4133442, 2247307, 883483, 480340), (4133442, 2247307, 883483, 480340),
   (4133442, 2247307, 25684135, 13964182), (4133442, 2247307, 25684135, 13964182),
   (4133442, 2247307, 25684135, 13964182), (4133442, 2247307, 25684135, 13964182),
   (363711332, 197745855, 25684135, 13964182)]

set_option maxHeartbeats 4000000 in
private theorem countCert_ok : cover 130 (10^9) countCert = true := by decide +kernel

theorem count (x y : ℤ) (hx : 130 ≤ x) (ht : x ≤ 10^9)
    (hb : |x * (10000000000000000000000000000000000000000 * y -
      18392867552141611325518525646532866004242 * x -
      75352289676121299630077354180458542922201)| ≤
      18 * 10000000000000000000000000000000000000000)
    (hf : x*(x+1)*(x+2)*(x+3)+(y-2*x-6)*(y+1)*(y+2)*(y+3)=0) : False :=
  cover_sound (by decide) hx ht hb hf countCert_ok

end Shape301

theorem OMA.solution : OMA.R_oeis_a394957_R1_H2_R1_H1_R1.H2 := by
  intro n a hn ha h
  obtain ⟨x, y, hx, hy, hu, hf⟩ := Shape301.quartic n a hn ha h
  exfalso
  by_cases ht : x ≤ 10^9
  · exact Shape301.count x y hx ht (Shape301.strip x y hx (by omega) hy hf) hf
  · apply Shape301.large x (y-x+3) (by omega) (by omega) (by omega)
    linear_combination hf

