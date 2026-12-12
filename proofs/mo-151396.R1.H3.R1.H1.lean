import OMAReductions.R_mo_151396_R1_H3_R1

/-!
# Three constant coefficients in Nomoto’s recurrence

Credit: @vincentkoc, with the earlier coefficient proof by @ksepehr.
The reduction by @pRizz lists the three values. The coefficient formula and the first
two checks below are from @ksepehr. For the last check, each 64-bit digit stores one
coefficient. Binary index masks compute the derivative and four 16-bit pieces reduce
each digit modulo 65537. The row checkpoints normalize both words and carry proofs of
equality with the specified recurrence.

Keiichiro Nomoto states the recurrence in Theorem 4.2 of his 2022 dissertation.
https://catalog.lib.kyushu-u.ac.jp/opac_download_md/6787428/math0277.pdf#page=39
The OMA reduction and the earlier coefficient proof are available at
https://github.com/lefttosolve2/open-math-agents/pull/251194 and
https://github.com/lefttosolve2/open-math-agents/pull/267177.
-/

/-! Packed modular coefficient rows for Nomoto's recurrence. Each coefficient occupies 64 bits. -/
namespace OMA.NomotoWords

def tile (word span : ℕ) : ℕ → ℕ
  | 0 => word
  | k+1 =>
    let w:=tile word span k
    w + (w <<< (64*span*2^k))

def indexMask (b : ℕ) : ℕ :=
  let s:=2^b
  tile (((1 <<< (64*s))-1) <<< (64*s)) (2*s) (14-b)

def masks : List (ℕ × ℕ) := (List.range 15).map (fun b => (b,indexMask b))

def weighted (ms : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  ms.foldl (fun v bm => v+((a &&& bm.2) <<< bm.1)) 0

def stepWord (ms : List (ℕ × ℕ)) (low bias N j a b : ℕ) : ℕ :=
  let width := min (j+2) (N-j)
  let cap := (1 <<< (64*width))-1
  let d := weighted ms b >>> 64
  let raw := (((4*j+1)%65537) * (3*b+((2*b) <<< 64)) +
    65525 * (2*d+((3*d) <<< 64)+(d <<< 128)) +
    (65537 - (2*j*(2*j-1))%65537) * (3*a+((3*a) <<< 64)+(a <<< 128))) &&& cap
  let pos := (raw &&& low) + ((raw >>> 32) &&& low) + (bias &&& cap)
  let neg := ((raw >>> 16) &&& low) + ((raw >>> 48) &&& low)
  pos-neg

end OMA.NomotoWords

namespace OMA.NomotoWords

def radix : ℕ := 2^64

def suffix (w i : ℕ) : ℕ := w / radix^i

def digit (w i : ℕ) : ℕ := suffix w i % radix

theorem radix_pos : 0 < radix := by decide

theorem suffix_zero (w : ℕ) : suffix w 0 = w := by simp [suffix]

theorem suffix_succ (w i : ℕ) : suffix w (i+1) = suffix w i / radix := by
  simp [suffix,pow_succ,Nat.div_div_eq_div_mul]

theorem suffix_split (w i : ℕ) : suffix w i = digit w i + radix * suffix w (i+1) := by
  rw [suffix_succ, digit, Nat.mod_add_div]

theorem digit_lt (w i : ℕ) : digit w i < radix := Nat.mod_lt _ radix_pos

theorem suffix_add (x y : ℕ) (h : ∀ i, digit x i + digit y i < radix) (i : ℕ) :
    suffix (x+y) i = suffix x i + suffix y i := by
  induction i with
  | zero => simp [suffix_zero]
  | succ i ih =>
    rw [suffix_succ, ih, suffix_split x i, suffix_split y i]
    rw [show digit x i + radix * suffix x (i+1) + (digit y i + radix * suffix y (i+1)) =
      (digit x i + digit y i) + radix * (suffix x (i+1) + suffix y (i+1)) by ring,
      Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt (h i), Nat.zero_add]

theorem digit_add (x y : ℕ) (h : ∀ i, digit x i + digit y i < radix) (i : ℕ) :
    digit (x+y) i = digit x i + digit y i := by
  rw [digit,suffix_add x y h, Nat.add_mod, ←digit, ←digit, Nat.mod_eq_of_lt (h i)]

theorem suffix_scale (c x : ℕ) (h : ∀ i, c * digit x i < radix) (i : ℕ) :
    suffix (c*x) i = c * suffix x i := by
  induction i with
  | zero => simp [suffix_zero]
  | succ i ih =>
    rw [suffix_succ, ih, suffix_split x i, Nat.mul_add,
      show c * (radix * suffix x (i+1)) = radix * (c * suffix x (i+1)) by ring,
      Nat.add_mul_div_left _ _ radix_pos,Nat.div_eq_of_lt (h i), Nat.zero_add]

theorem digit_scale (c x : ℕ) (h : ∀ i, c * digit x i < radix) (i : ℕ) :
    digit (c*x) i = c * digit x i := by
  rw [digit,suffix_scale c x h,suffix_split x i, Nat.mul_add,
    show c * (radix * suffix x (i+1)) = radix * (c * suffix x (i+1)) by ring,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i)]

theorem digit_shifted (x i : ℕ) : digit x i = (x >>> (64*i)) % 2^64 := by
  rw [digit,suffix,radix,Nat.shiftRight_eq_div_pow,pow_mul]

theorem digit_mask (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit_shifted,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem digit_testBit (x i k : ℕ) : (digit x i).testBit k =
    (decide (k < 64) && x.testBit (64*i+k)) := by
  rw [digit_shifted,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem digit_zero (i : ℕ) : digit 0 i = 0 := by simp [digit,suffix]

end OMA.NomotoWords

namespace OMA.NomotoWords

theorem digit_past {x w i : ℕ} (hx : x < radix^w) (hwi : w ≤ i) : digit x i = 0 := by
  have h := hx.trans_le (Nat.pow_le_pow_right radix_pos hwi)
  simp [digit,suffix,Nat.div_eq_of_lt h]

theorem digit_at_zero (x : ℕ) (hx : x < radix) : digit x 0 = x := by
  rw [digit,suffix_zero,Nat.mod_eq_of_lt hx]

theorem digit_shiftL (x s i : ℕ) : digit (x <<< (64*s)) i =
    if s ≤ i then digit x (i-s) else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [digit_testBit,Nat.testBit_shiftLeft]
  by_cases h : s ≤ i
  · rw [if_pos h,digit_testBit]
    simp [show 64*i+k ≥ 64*s by omega,show 64*i+k-64*s=64*(i-s)+k by omega]
  · rw [if_neg h]
    by_cases hk : k < 64
    · simp [hk,show ¬ 64*i+k ≥ 64*s by omega]
    · simp [hk]

theorem digit_shiftR (x s i : ℕ) : digit (x >>> (64*s)) i = digit x (i+s) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [digit_testBit,Nat.testBit_shiftRight]
  rw [show 64*s+(64*i+k) = 64*(i+s)+k by omega]

theorem radix_pow (n : ℕ) : radix^n = 2^(64*n) := by simp only [radix,pow_mul]

theorem digit_cap (s i : ℕ) : digit ((1 <<< (64*s))-1) i = if i<s then radix-1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [digit_testBit,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  by_cases h : i<s
  · rw [if_pos h]; simp only [radix,Nat.testBit_two_pow_sub_one]
    by_cases hk : k<64 <;> simp [hk]
    omega
  · simp [h,show ¬64*i+k < 64*s by omega]

theorem digit_concat {lo : ℕ} (hi w i : ℕ) (hb : lo < radix^w) :
    digit (lo + (hi <<< (64*w))) i = if i < w then digit lo i else digit hi (i-w) := by
  have h (a : ℕ) : digit lo a + digit (hi <<< (64*w)) a < radix := by
    rw [digit_shiftL]
    split_ifs with ha
    · rw [digit_past hb ha,Nat.zero_add]; exact digit_lt _ _
    · simpa using digit_lt lo a
  rw [digit_add _ _ h,digit_shiftL]
  by_cases hiw : i < w
  · simp [hiw,show ¬ (w ≤ i) by omega]
  · simp [hiw,show w ≤ i by omega,digit_past hb (by omega : w ≤ i)]

theorem tile_lt {x s : ℕ} (hx : x < radix^s) (k : ℕ) :
    tile x s k < radix^(s*2^k) := by
  induction k with
  | zero => simpa [tile] using hx
  | succ k ih =>
    have e : s*2^(k+1) = s*2^k+s*2^k := by rw [pow_succ]; ring
    rw [e,pow_add,tile,Nat.shiftLeft_eq,Nat.mul_assoc 64,←radix_pow]
    have h := Nat.mul_le_mul_right (radix^(s*2^k)) (Nat.succ_le_of_lt ih)
    rw [Nat.succ_mul] at h
    omega

theorem digit_tile {x s : ℕ} (_hs : 0<s) (hx : x < radix^s) (k i : ℕ) :
    digit (tile x s k) i = if i < s*2^k then digit x (i%s) else 0 := by
  induction k generalizing i with
  | zero =>
    simp only [tile,pow_zero,Nat.mul_one]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · exact digit_past hx (by omega)
  | succ k ih =>
    let m := s*2^k
    have e : s*2^(k+1) = m+m := by dsimp [m]; rw [pow_succ]; ring
    rw [e,tile,Nat.mul_assoc 64,digit_concat _ _ _ (tile_lt hx k)]
    change (if i<m then digit (tile x s k) i else digit (tile x s k) (i-m)) = _
    by_cases h : i < m
    · rw [if_pos h,ih,if_pos h,if_pos (by omega)]
    · rw [if_neg h,ih]
      have hmod : (i-m)%s = i%s := by
        have eqn : i = (i-m) + (2^k)*s := by dsimp [m] at *; rw [Nat.mul_comm (2^k) s]; omega
        simpa only [Nat.add_mul_mod_self_right] using (congrArg (fun a => a%s) eqn).symm
      rw [hmod]
      by_cases hh : i<m+m
      · rw [if_pos hh,if_pos (show i-m<m by omega)]
      · rw [if_neg hh,if_neg (show ¬i-m<m by omega)]

end OMA.NomotoWords

namespace OMA.NomotoWords

theorem digit_repeat {v : ℕ} (hv : v < radix) (i : ℕ) : digit (tile v 1 15) i =
    if i < 32768 then v else 0 := by
  rw [digit_tile (by decide) (by simpa using hv)]
  simp only [Nat.mod_one,digit_at_zero _ hv,Nat.one_mul]; rfl

theorem digit_period {s : ℕ} (hs : 0 < s) (i : ℕ) :
    digit (((1 <<< (64*s))-1) <<< (64*s)) (i%(2*s)) =
    if s ≤ i%(2*s) then radix-1 else 0 := by
  rw [digit_shiftL]; by_cases h : s ≤ i%(2*s)
  · rw [if_pos h,if_pos h,digit_cap,if_pos (by have := Nat.mod_lt i (by omega : 0 < 2*s); omega)]
  · rw [if_neg h,if_neg h]

theorem mask_lt {s : ℕ} (_hs : 0 < s) :
    ((1 <<< (64*s))-1) <<< (64*s) < radix^(2*s) := by
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,←radix_pow,
    show 2*s=s+s by omega,pow_add]
  have hz := Nat.pow_pos radix_pos (n:=s)
  exact (Nat.mul_lt_mul_right hz).mpr (by omega)

theorem digit_indexMask {b : ℕ} (hb : b < 15) (i : ℕ) : digit (indexMask b) i =
    if i < 32768 ∧ i.testBit b then radix-1 else 0 := by
  let s := 2^b
  have hs : 0 < s := Nat.two_pow_pos _
  have length : (2*s)*2^(14-b) = 32768 := by
    dsimp [s]; rw [Nat.mul_assoc, ←pow_add, show b+(14-b)=14 by omega]; decide
  have equiv : s ≤ i%(2*s) ↔ i.testBit b = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    change s ≤ i%(2*s) ↔ i/s%2=1
    rw [←Nat.mod_mul_left_div_self i s 2]
    have lt := Nat.mod_lt i (by omega : 0 < 2*s)
    constructor
    · intro h; exact Nat.div_eq_of_lt_le (by simpa using h) (by omega)
    · intro h; by_contra hn
      rw [Nat.div_eq_of_lt (by omega)] at h; contradiction
  change digit (tile _ (2*s) (14-b)) i = _
  rw [digit_tile (by omega) (mask_lt hs),length,digit_period hs]
  by_cases h : i < 32768
  · simp [h,equiv]
  · simp [h]

theorem masked_digit {b : ℕ} (hb : b < 15) (x i : ℕ) :
    digit (x &&& indexMask b) i =
    if i < 32768 ∧ i.testBit b then digit x i else 0 := by
  rw [digit_mask,digit_indexMask hb]; split_ifs
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt x i)
  · simp

def partialWeight (b w : ℕ) : ℕ :=
    ((List.range b).map (fun j => (j,indexMask j))).foldl
      (fun acc bm => acc+((w &&& bm.2) <<< bm.1)) 0

theorem partialWeight_succ (b w : ℕ) : partialWeight (b+1) w =
    partialWeight b w + (w &&& indexMask b) <<< b := by
  simp [partialWeight,List.range_succ]

theorem digit_partialWeight (w : ℕ) (hw : ∀ i, digit w i ≤ 262144)
    (b : ℕ) (hb : b ≤ 15) (i : ℕ) :
    digit (partialWeight b w) i = (if i<32768 then i%2^b else 0)*digit w i := by
  induction b generalizing i with
  | zero => simp [partialWeight,digit_zero,Nat.mod_one]
  | succ b ih =>
    have hb' : b < 15 := by omega
    have hbpow : 2^b ≤ 32768 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b ≤ 15)
    have ma := masked_digit hb' w
    have mb (a : ℕ) : digit (w &&& indexMask b) a ≤ 262144 := by rw [ma]; split_ifs <;> simp [hw]
    have scaled (a : ℕ) : digit ((w &&& indexMask b) <<< b) a =
        2^b*digit (w &&& indexMask b) a := by
      rw [Nat.shiftLeft_eq,Nat.mul_comm,digit_scale]
      intro k; exact lt_of_le_of_lt (Nat.mul_le_mul hbpow (mb k)) (by decide)
    have hih := ih (by omega : b ≤ 15)
    have addBound (a : ℕ) :
        digit (partialWeight b w) a + digit ((w &&& indexMask b) <<< b) a < radix := by
      rw [hih,scaled]
      have ub : (if a<32768 then a%2^b else 0) ≤ 32768 := by
        split_ifs <;> first | exact (Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))).trans hbpow | omega
      exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul ub (hw a)) (Nat.mul_le_mul hbpow (mb a))) (by decide)
    rw [partialWeight_succ,digit_add _ _ addBound,hih,scaled,ma,Nat.mod_pow_succ]
    by_cases h : i<32768
    · simp only [h,true_and,if_true,Nat.add_mul]
      simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
      by_cases t : i / 2^b % 2 = 1
      · simp [t]
      · have z : i / 2^b % 2 = 0 := by omega
        simp [z]
    · simp [h]

theorem digit_weighted (w : ℕ) (hw : ∀ i, digit w i ≤ 262144) (i : ℕ) :
    digit (weighted masks w) i = (if i < 32768 then i else 0)*digit w i := by
  change digit (partialWeight 15 w) i = _
  rw [digit_partialWeight _ hw _ (by decide)]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (show i < 2^15 from h)]
  · rfl
end OMA.NomotoWords

namespace OMA.NomotoWords

def delay (s : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := if s ≤ i then f (i-s) else 0

structure Reads (w bound : ℕ) (f : ℕ → ℕ) : Prop where
  read : ∀ i, digit w i = f i
  bounded : ∀ i, f i ≤ bound

theorem Reads.self (w v : ℕ) (h : ∀ i, digit w i ≤ v) : Reads w v (digit w) := ⟨fun _ => rfl,h⟩

theorem Reads.plus {x y A B f g} (hx : Reads x A f) (hy : Reads y B g)
    (h : A+B < radix) : Reads (x+y) (A+B) (fun i => f i + g i) := by
  constructor
  · intro i
    rw [digit_add, hx.read, hy.read]
    intro a
    rw [hx.read,hy.read]
    exact lt_of_le_of_lt (Nat.add_le_add (hx.bounded a) (hy.bounded a)) h
  · intro a; exact Nat.add_le_add (hx.bounded a) (hy.bounded a)

theorem Reads.times {x A f} (hx : Reads x A f) (c C : ℕ) (hc : c ≤ C)
    (h : C*A < radix) : Reads (c*x) (C*A) (fun i => c*f i) := by
  constructor
  · intro i
    rw [digit_scale,hx.read]
    intro a
    rw [hx.read]
    exact lt_of_le_of_lt (Nat.mul_le_mul hc (hx.bounded a)) h
  · intro a; exact Nat.mul_le_mul hc (hx.bounded a)

theorem Reads.raised {x A f} (hx : Reads x A f) (s : ℕ) :
    Reads (x <<< (64*s)) A (delay s f) := by
  constructor
  · intro i; rw [digit_shiftL]; simp only [delay,hx.read]
  · intro i; unfold delay; split_ifs <;> first | apply hx.bounded | omega

def derivDigit (b i : ℕ) : ℕ :=
  (if i+1 < 32768 then i+1 else 0) * digit b (i+1)

theorem read_deriv (b : ℕ) (hb : ∀ i, digit b i ≤ 262144) :
    Reads (weighted masks b >>> 64) (32768*262144) (derivDigit b) := by
  constructor
  · intro i
    change digit (weighted masks b >>> (64*1)) i = _
    rw [digit_shiftR,digit_weighted _ hb]; rfl
  · intro i; unfold derivDigit
    apply Nat.mul_le_mul _ (hb _)
    split_ifs <;> omega

def rawWord (j a b : ℕ) : ℕ :=
  let d := weighted masks b >>> 64
  ((4*j+1)%65537) * (3*b+((2*b) <<< 64)) +
    65525*(2*d+((3*d) <<< 64)+(d <<< 128)) +
    (65537-(2*j*(2*j-1))%65537) * (3*a+((3*a) <<< 64)+(a <<< 128))

def rawDigit (j a b i : ℕ) : ℕ :=
  ((4*j+1)%65537)*(3*digit b i + delay 1 (fun q => 2*digit b q) i) +
  65525*(2*derivDigit b i + delay 1 (fun q => 3*derivDigit b q) i + delay 2 (derivDigit b) i) +
  (65537-(2*j*(2*j-1))%65537)*
    (3*digit a i + delay 1 (fun q => 3*digit a q) i + delay 2 (digit a) i)

theorem read_raw (j a b : ℕ) (ha : ∀ i, digit a i ≤ 262144) (hb : ∀ i, digit b i ≤ 262144) (i : ℕ) :
    digit (rawWord j a b) i = rawDigit j a b i := by
  let A := Reads.self _ _ ha
  let B := Reads.self _ _ hb
  let D := read_deriv b hb
  have t1 := ((B.times 3 3 (by decide) (by decide)).plus
    ((B.times 2 2 (by decide) (by decide)).raised 1) (by decide)).times ((4*j+1)%65537) 65537
    (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (by decide)
  have t2 := (((D.times 2 2 (by decide) (by decide)).plus
    ((D.times 3 3 (by decide) (by decide)).raised 1) (by decide)).plus (D.raised 2) (by decide)).times 65525 65525
    (by decide) (by decide)
  have t3 := (((A.times 3 3 (by decide) (by decide)).plus
    ((A.times 3 3 (by decide) (by decide)).raised 1) (by decide)).plus (A.raised 2) (by decide)).times
    (65537-(2*j*(2*j-1))%65537) 65537 (by omega) (by decide)
  exact (((t1.plus t2 (by decide)).plus t3 (by decide)).read i)

theorem digit_clip (w s i : ℕ) : digit (w &&& ((1 <<< (64*s))-1)) i = if i<s then digit w i else 0 := by
  rw [digit_mask,digit_cap]
  split_ifs
  · exact Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt w i)
  · simp

end OMA.NomotoWords

namespace OMA.NomotoWords

theorem digit_quotient (w i : ℕ) : digit (w/radix) i = digit w (i+1) := by
  simpa only [Nat.mul_one,Nat.shiftRight_eq_div_pow,radix] using digit_shiftR w 1 i

theorem le_of_digit_le (x : ℕ) (y : ℕ) (h : ∀ i, digit x i ≤ digit y i) : x ≤ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hq := ih (x/radix) (Nat.div_lt_self (by omega) (by decide : 1 < radix)) (y/radix)
      (fun i => by simpa only [digit_quotient] using h (i+1))
    have h0 := h 0
    simp only [digit,suffix_zero] at h0
    have hx' := Nat.mod_add_div x radix
    have hy' := Nat.mod_add_div y radix
    exact hx'.symm.trans_le ((Nat.add_le_add h0 (Nat.mul_le_mul_left radix hq)).trans_eq hy')

theorem suffix_sub (x y : ℕ) (h : ∀ i, digit y i ≤ digit x i) (i : ℕ) :
    suffix (x-y) i = suffix x i - suffix y i := by
  induction i with
  | zero => simp [suffix_zero]
  | succ i ih =>
    rw [suffix_succ,ih,suffix_succ,suffix_succ]
    have hl := h i
    simp only [digit,radix] at hl ⊢
    omega

theorem digit_sub (x y : ℕ) (h : ∀ i, digit y i ≤ digit x i) (i : ℕ) :
    digit (x-y) i = digit x i - digit y i := by
  have hxy : suffix y i ≤ suffix x i := Nat.div_le_div_right (le_of_digit_le y x h)
  have hi := h i
  rw [digit,suffix_sub _ _ h]
  simp only [digit,radix] at hi ⊢
  omega

def chunk (w t : ℕ) : ℕ := (w >>> (16*t)) % 65536

theorem chunk_lt (w t : ℕ) : chunk w t < 65536 := Nat.mod_lt _ (by decide)

theorem chunk_zero (t : ℕ) : chunk 0 t = 0 := by simp [chunk]

theorem digit_slice (raw low i t : ℕ)
    (ht : t ≤ 3) (hl : digit low i = 65535) :
    digit ((raw >>> (16*t)) &&& low) i = chunk (digit raw i) t := by
  rw [digit_mask,hl,show 65535=2^16-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  change _ = ((digit raw i >>> (16*t)) % 2^16)
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,digit_testBit]
  by_cases hk : k < 16
  · simp [hk,show k<64 by omega,show 16*t+k<64 by omega,show 16*t+(64*i+k)=64*i+(16*t+k) by omega]
  · simp [hk]

theorem chunk_residue (w : ℕ) (hw : w < radix) :
    ((chunk w 0 + chunk w 2 + 131074 - (chunk w 1 + chunk w 3) : ℕ) : ZMod 65537) = (w : ZMod 65537) := by
  have h1 := chunk_lt w 1
  have h3 := chunk_lt w 3
  have dec : w = chunk w 0 + 65536 * chunk w 1 + 4294967296 * chunk w 2 + 281474976710656 * chunk w 3 := by
    norm_num [chunk,Nat.shiftRight_eq_div_pow,radix] at hw ⊢
    omega
  rw [Nat.cast_sub (by omega)]
  conv_rhs => rw [dec]
  push_cast
  rw [show (131074 : ZMod 65537)=0 by decide,show (65536 : ZMod 65537) = -1 by decide,
    show (4294967296 : ZMod 65537)=1 by decide,show (281474976710656 : ZMod 65537) = -1 by decide]
  ring
end OMA.NomotoWords

namespace OMA.NomotoWords

def sliceWord (v t : ℕ) : ℕ := (v >>> (16*t)) &&& tile 65535 1 15

def biasWord (width : ℕ) : ℕ := tile 131074 1 15 &&& ((1 <<< (64*width))-1)

def plusWord (v width : ℕ) : ℕ := sliceWord v 0 + sliceWord v 2 + biasWord width
def minusWord (v : ℕ) : ℕ := sliceWord v 1 + sliceWord v 3

theorem slice_read {v width : ℕ} (hw : width ≤ 32768) (hv : ∀ i, width ≤ i → digit v i = 0)
    (t : ℕ) (ht : t ≤ 3) : Reads (sliceWord v t) 65535 (fun i => chunk (digit v i) t) := by
  constructor
  · intro i
    by_cases h : i < 32768
    · exact digit_slice v _ i t ht (by rw [digit_repeat (by decide),if_pos h])
    · rw [sliceWord,digit_mask,digit_repeat (by decide),if_neg h,hv i (by omega),chunk_zero,Nat.and_zero]
  · intro i; have := chunk_lt (digit v i) t; omega

theorem bias_read {width : ℕ} (hw : width ≤ 32768) :
    Reads (biasWord width) 131074 (fun i => if i<width then 131074 else 0) := by
  constructor
  · intro i
    rw [biasWord,digit_clip,digit_repeat (by decide)]
    by_cases h : i < width
    · simp [h,show i<32768 by omega]
    · simp [h]
  · intro i; split_ifs <;> omega

def foldedDigit (v width i : ℕ) : ℕ :=
    (chunk (digit v i) 0 + chunk (digit v i) 2 + (if i<width then 131074 else 0)) -
    (chunk (digit v i) 1 + chunk (digit v i) 3)

theorem folded_read {v width : ℕ} (hw : width ≤ 32768) (hv : ∀ i, width ≤ i → digit v i = 0) :
    Reads (plusWord v width - minusWord v) 262144 (foldedDigit v width) := by
  have s := slice_read hw hv
  have p := ((s 0 (by decide)).plus (s 2 (by decide)) (by decide)).plus (bias_read hw) (by decide)
  have m := (s 1 (by decide)).plus (s 3 (by decide)) (by decide)
  constructor
  · intro i
    rw [digit_sub]
    · exact congrArg₂ Nat.sub (p.read i) (m.read i)
    intro q
    rw [plusWord,minusWord,p.read,m.read]
    by_cases h : q<width
    · rw [if_pos h]; have := chunk_lt (digit v q) 1; have := chunk_lt (digit v q) 3; omega
    · simp only [if_neg h,hv q (by omega),chunk_zero,Nat.zero_add]
      exact Nat.le_refl _
  · intro i; exact (Nat.sub_le _ _).trans (p.bounded i)

def widthAt (N j : ℕ) := min (j+2) (N-j)

def clippedRaw (N j a b : ℕ) : ℕ := rawWord j a b &&& ((1 <<< (64*widthAt N j))-1)

def nextRow (N j a b : ℕ) := stepWord masks (tile 65535 1 15) (tile 131074 1 15) N j a b

set_option maxRecDepth 8000 in
theorem next_formula (N j a b : ℕ) :
    nextRow N j a b = plusWord (clippedRaw N j a b) (widthAt N j) - minusWord (clippedRaw N j a b) := by
  rfl

theorem next_digit (N j a b i : ℕ) (hn : N ≤ 32768) :
    digit (nextRow N j a b) i = foldedDigit (clippedRaw N j a b) (widthAt N j) i ∧
    digit (nextRow N j a b) i ≤ 262144 := by
  have hw : widthAt N j ≤ 32768 := by dsimp [widthAt]; omega
  have hv (k : ℕ) (hk : widthAt N j ≤ k) : digit (clippedRaw N j a b) k = 0 := by
    rw [clippedRaw,digit_clip,if_neg (by omega)]
  have h := folded_read hw hv
  rw [next_formula,h.read]
  exact ⟨rfl,h.bounded _⟩

theorem next_residue (N j a b i : ℕ) (hn : N ≤ 32768) (ha : ∀ i, digit a i ≤ 262144)
    (hb : ∀ i, digit b i ≤ 262144) :
    (digit (nextRow N j a b) i : ZMod 65537) =
      if i < widthAt N j then (rawDigit j a b i : ZMod 65537) else 0 := by
  rw [(next_digit N j a b i hn).1,foldedDigit]
  by_cases h : i < widthAt N j
  · rw [if_pos h,if_pos h,chunk_residue _ (digit_lt _ _),clippedRaw,digit_clip,if_pos h,read_raw _ _ _ ha hb]
  · simp [h,clippedRaw,digit_clip,chunk_zero]

end OMA.NomotoWords

namespace OMA.NomotoWords

abbrev Residue := ZMod 65537

def recurrenceCell (n : ℕ) (x y : ℕ → Residue) (d : ℕ) : Residue :=
  let j := (n : Residue) + 1
  (4*j+1)*(3*y d+2*(if d=0 then 0 else y (d-1))) -
  12*(2*((d:Residue)+1)*y (d+1)+3*d*y d+((d:Residue)-1)*(if d=0 then 0 else y (d-1))) -
  2*j*(2*j-1)*(3*x d+3*(if d=0 then 0 else x (d-1))+(if d<2 then 0 else x (d-2)))

def rowValue (w i : ℕ) : Residue := digit w i

theorem neg_factor (a : ℕ) : ((65537 - a%65537 : ℕ) : Residue) = -(a : Residue) := by
  have h := Nat.mod_lt a (by decide : 0<65537)
  rw [Nat.cast_sub (by omega),ZMod.natCast_mod,show ((65537 : ℕ) : Residue) = 0 by decide,zero_sub]

theorem raw_cell (n a b d : ℕ) (hd : d+1 < 32768) :
    (rawDigit (n+1) a b d : Residue) = recurrenceCell n (rowValue a) (rowValue b) d := by
  have hj : 1 ≤ 2*(n+1) := by omega
  match d with
  | 0 | 1 | d+2 =>
    simp (disch := omega) only [rawDigit,recurrenceCell,delay,derivDigit,rowValue,if_pos,if_neg,
      neg_factor,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,
      Nat.cast_sub hj,ZMod.natCast_mod,Nat.reduceSub,Nat.succ_sub_one,Nat.add_sub_cancel]
    push_cast
    rw [show (65525 : Residue) = -12 by decide]
    ring

theorem recurrence_degree (c : ℕ → ℕ → Residue)
    (h0 : ∀ d, c 0 d = if d=0 then 1 else 0)
    (h1 : ∀ d, c 1 d = if d=0 then 3 else if d=1 then 2 else 0)
    (hs : ∀ n d, c (n+2) d = recurrenceCell n (c n) (c (n+1)) d)
    (n d : ℕ) (hd : n<d) : c n d = 0 := by
  induction n using Nat.twoStepInduction generalizing d with
  | zero => rw [h0,if_neg (by omega)]
  | one => rw [h1,if_neg (by omega),if_neg (by omega)]
  | more n ha hb =>
    rw [hs]
    simp (disch := omega) [recurrenceCell,ha,hb]

end OMA.NomotoWords

namespace OMA.NomotoWords

def advancePair (N : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, ab => ab
  | k+1, j, (a,b) => advancePair N k (j+1) (b,stepWord masks (tile 65535 1 15) (tile 131074 1 15) N j a b)

theorem advancePair_add (N k l j : ℕ) (v : ℕ × ℕ) :
    advancePair N (k+l) j v = advancePair N l (j+k) (advancePair N k j v) := by
  induction k generalizing j v with
  | zero => simp [advancePair]
  | succ k ih =>
    rcases v with ⟨a,b⟩
    rw [Nat.succ_add, advancePair, advancePair, ih]
    congr 1; omega

def Starting (N t : ℕ) := advancePair N t 1 (1,3+(2 <<< 64))

def Checkpoint (N t : ℕ) := {v : ℕ × ℕ // v = Starting N t}

def firstCheckpoint (N : ℕ) : Checkpoint N 0 := ⟨_,rfl⟩

def extend {N t : ℕ} (c : Checkpoint N t) (k : ℕ) {v : ℕ × ℕ}
    (h : v = advancePair N k (1+t) c.val) : Checkpoint N (t+k) :=
  ⟨v,by rw [h,c.property]; exact (advancePair_add N t k 1 _).symm⟩

end OMA.NomotoWords

namespace OMA.NomotoWords

def Represents (N j w : ℕ) (row : ℕ → Residue) : Prop :=
  (∀ i, digit w i ≤ 262144) ∧ ∀ i, j+i ≤ N → rowValue w i = row i

theorem digit_small {w : ℕ} (hw : w < radix) (i : ℕ) : digit w i = if i=0 then w else 0 := by
  cases i with
  | zero => simp [digit_at_zero w hw]
  | succ i =>
    rw [if_neg (by omega)]
    exact digit_past (w:=1) (by simpa using hw) (by omega)

theorem digit_first (i : ℕ) : digit (3+(2 <<< 64)) i =
    if i=0 then 3 else if i=1 then 2 else 0 := by
  change digit (3+(2 <<< (64*1))) i = _
  rw [digit_concat (lo:=3) _ _ _ (by decide)]
  simp only [digit_small (by decide : 3<radix), digit_small (by decide : 2<radix)]
  split_ifs <;> omega

theorem cell_local (n i : ℕ) (x y x' y' : ℕ → Residue)
    (hx : ∀ k, k ≤ i → x k = x' k) (hy : ∀ k, k ≤ i+1 → y k = y' k) :
    recurrenceCell n x y i = recurrenceCell n x' y' i := by
  simp (disch := omega) only [recurrenceCell,hx,hy]

theorem step_represents {N n a b : ℕ} {c : ℕ → ℕ → Residue}
    (hn : N ≤ 24576) (ha : Represents N n a (c n)) (hb : Represents N (n+1) b (c (n+1)))
    (hs : ∀ j d, c (j+2) d = recurrenceCell j (c j) (c (j+1)) d)
    (deg : ∀ m i, m < i → c m i = 0) :
    Represents N (n+2) (nextRow N (n+1) a b) (c (n+2)) := by
  constructor
  · intro i; exact (next_digit N _ _ _ i (by omega)).2
  intro i hi
  rw [rowValue,next_residue N _ _ _ i (by omega) ha.1 hb.1]
  by_cases hw : i < widthAt N (n+1)
  · rw [if_pos hw,raw_cell n a b i (by omega),hs]
    apply cell_local
    · intro k hk; exact ha.2 k (by omega)
    · intro k hk; exact hb.2 k (by omega)
  · rw [if_neg hw,deg (n+2) i (by dsimp [widthAt] at hw; omega)]

theorem starting_succ (N t : ℕ) :
    Starting N (t+1) = ((Starting N t).2,nextRow N (1+t) (Starting N t).1 (Starting N t).2) := by
  change advancePair N (t+1) 1 _ = _
  rw [advancePair_add]
  change advancePair N 1 (1+t) (Starting N t) = _
  cases Starting N t
  rfl

theorem starting_represents (N t : ℕ) (hn : N ≤ 24576) (c : ℕ → ℕ → Residue)
    (h0 : ∀ d, c 0 d = if d=0 then 1 else 0)
    (h1 : ∀ d, c 1 d = if d=0 then 3 else if d=1 then 2 else 0)
    (hs : ∀ n d, c (n+2) d = recurrenceCell n (c n) (c (n+1)) d) :
    Represents N t (Starting N t).1 (c t) ∧ Represents N (t+1) (Starting N t).2 (c (t+1)) := by
  induction t with
  | zero =>
    change Represents N 0 1 _ ∧ Represents N 1 (3+(2 <<< 64)) _
    constructor
    · constructor
      · intro i; rw [digit_small (by decide : 1<radix)]; split_ifs <;> decide
      · intro i hi; rw [rowValue,digit_small (by decide : 1<radix),h0]; split_ifs <;> rfl
    · constructor
      · intro i; rw [digit_first]; split_ifs <;> decide
      · intro i hi; rw [rowValue,digit_first,h1]; split_ifs <;> rfl
  | succ t ih =>
    rw [starting_succ,Nat.add_comm 1 t]
    exact ⟨ih.2,step_represents hn ih.1 ih.2 hs (recurrence_degree c h0 h1 hs)⟩

end OMA.NomotoWords

/-! The coefficient recurrence and the checks at 17 and 257 are due to @ksepehr.
Source: https://github.com/lefttosolve2/open-math-agents/pull/267177
-/
namespace OMA.NomotoWords
open Polynomial OMA.S_mo_151396
lemma coeff_step (n : ℕ) (P Q : ℤ[X]) (d : ℕ) :
    let j : ℤ[X] := (n+1 : ℕ)
    let t := (n : ℤ) + 1
    ((4*j+1)*(2*X+3)*Q - 12*(X+1)*(X+2)*derivative Q -
       2*j*(2*j-1)*(X^2+3*X+3)*P).coeff d =
      (4*t + 1) * (3*Q.coeff d + 2*(if d = 0 then 0 else Q.coeff (d-1))) -
      12 * (2*((d : ℤ)+1)*Q.coeff (d+1) + 3*d*Q.coeff d +
        ((d : ℤ)-1)*(if d = 0 then 0 else Q.coeff (d-1))) -
      2*t*(2*t-1)*(3*P.coeff d + 3*(if d = 0 then 0 else P.coeff (d-1)) +
        (if d < 2 then 0 else P.coeff (d-2))) := by
  cases d with
  | zero =>
    simp only [pow_two, mul_assoc, add_mul, sub_mul, one_mul, coeff_sub, coeff_add,
      coeff_natCast_mul, coeff_ofNat_mul, coeff_X_mul_zero, coeff_derivative]
    norm_num
    ring
  | succ d =>
    cases d <;>
      simp only [pow_two, mul_assoc, add_mul, sub_mul, one_mul, coeff_sub, coeff_add,
        coeff_natCast_mul, coeff_ofNat_mul, coeff_X_mul_zero, coeff_X_mul, coeff_derivative] <;>
      simp <;> ring

lemma first_row (d : ℕ) :
    (2*X+3 : ℤ[X]).coeff d = if d = 0 then 3 else if d = 1 then 2 else 0 := by
  rw [show (3 : ℤ[X]) = C 3 by norm_num, coeff_add, coeff_ofNat_mul, coeff_X, coeff_C]
  cases d <;> simp [eq_comm]

/- Normalize the column by cases before accessing earlier rows. This lets the
kernel share equal cells reached by different sequences of index shifts. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_values (f : ℕ → ℤ[X]) (h0 : f 0 = 1) (h1 : f 1 = 2*X+3)
    (hs : ∀ n : ℕ,
      let j : ℤ[X] := (n+1 : ℕ)
      f (n+2) = (4*j+1)*(2*X+3)*f (n+1)
        - 12*(X+1)*(X+2)*derivative (f (n+1))
        - 2*j*(2*j-1)*(X^2+3*X+3)*f n) :
    ((eval 0 (f 6) : ℤ) : ZMod 17)^4 = ((2 : ZMod 17)^2)^4 ∧
    ((eval 0 (f 96) : ℤ) : ZMod 257)^4 = ((2 : ZMod 257)^3)^4 := by
  let step := fun (n : ℕ) (r : (ℕ → ℤ) × (ℕ → ℤ)) => (r.2, fun col =>
      let cell := fun (d : ℕ) =>
        let j := (n : ℤ) + 1
        let x := r.1
        let y := r.2
        (4*j + 1) * (3*y d + 2*(if d = 0 then 0 else y (d-1))) -
        12 * (2*((d : ℤ)+1)*y (d+1) + 3*d*y d + ((d : ℤ)-1)*(if d = 0 then 0 else y (d-1))) -
        2*j*(2*j-1)*(3*x d + 3*(if d = 0 then 0 else x (d-1)) + (if d < 2 then 0 else x (d-2)))
      Nat.casesOn (motive := fun _ => ℤ) col (cell 0) (fun d => cell (d+1)))
  let c := Nat.rec (motive := fun _ => (ℕ → ℤ) × (ℕ → ℤ))
    ((fun d => if d = 0 then 1 else 0), fun d => if d = 0 then 3 else if d = 1 then 2 else 0)
    step
  have correct (n : ℕ) : c n = ((f n).coeff, (f (n+1)).coeff) := by
    induction n with
    | zero =>
      rw [h0, h1]
      exact Prod.ext (funext fun d => (coeff_one (n := d)).symm)
        (funext fun d => (first_row d).symm)
    | succ n ih =>
      change step n (c n) = ((f (n+1)).coeff, (f (n+2)).coeff)
      rw [ih, hs n]
      refine Prod.ext rfl ?_
      funext d
      cases d with
      | zero => exact (coeff_step n (f n) (f (n+1)) 0).symm
      | succ d => exact (coeff_step n (f n) (f (n+1)) (d+1)).symm
  have checks : (c 6).1 0 % 17 = 16 ∧ (c 96).1 0 % 257 = 129 := by
    dsimp only [c, step]
    decide +kernel
  rw [correct 6, correct 96] at checks
  rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero,
    ← ZMod.intCast_mod _ 17, ← ZMod.intCast_mod _ 257]
  rw [show (f 6).coeff 0 % (↑(17 : ℕ) : ℤ) = 16 from checks.1,
      show (f 96).coeff 0 % (↑(257 : ℕ) : ℤ) = 129 from checks.2]
  decide

/-- The coefficient calculation descends to every residue ring. -/
lemma rows_mod (p : ℕ) (f : ℕ → ℤ[X]) (h0 : f 0 = 1) (h1 : f 1 = 2*X+3)
    (hs : ∀ n : ℕ,
      let j : ℤ[X] := (n+1 : ℕ)
      f (n+2) = (4*j+1)*(2*X+3)*f (n+1)
        - 12*(X+1)*(X+2)*derivative (f (n+1))
        - 2*j*(2*j-1)*(X^2+3*X+3)*f n) :
    let c := fun n d => ((f n).coeff d : ZMod p)
    (∀ d, c 0 d = if d = 0 then 1 else 0) ∧
    (∀ d, c 1 d = if d = 0 then 3 else if d = 1 then 2 else 0) ∧
    (∀ n d : ℕ,
      let j := (n : ZMod p) + 1
      let x := c n
      let y := c (n+1)
      c (n+2) d =
        (4*j + 1) * (3*y d + 2*(if d = 0 then 0 else y (d-1))) -
        12 * (2*((d : ZMod p)+1)*y (d+1) + 3*d*y d + ((d : ZMod p)-1)*(if d = 0 then 0 else y (d-1))) -
        2*j*(2*j-1)*(3*x d + 3*(if d = 0 then 0 else x (d-1)) + (if d < 2 then 0 else x (d-2)))) := by
  dsimp only
  refine ⟨fun d => ?_, fun d => ?_, fun n d => ?_⟩
  · rw [h0, coeff_one]
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]
  · rw [h1, first_row]
    simp only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero]
  · rw [hs n, coeff_step]
    simp only [Int.cast_ite, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_natCast,
      Int.cast_add, Int.cast_sub, Int.cast_mul]


end OMA.NomotoWords

namespace OMA.NomotoWords
def s0 : Checkpoint 24576 0 := firstCheckpoint _
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s128 : Checkpoint 24576 128 := by
  have h := Eq.refl (advancePair 24576 128 1 s0.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s0 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s256 : Checkpoint 24576 256 := by
  have h := Eq.refl (advancePair 24576 128 129 s128.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s128 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s384 : Checkpoint 24576 384 := by
  have h := Eq.refl (advancePair 24576 128 257 s256.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s256 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s512 : Checkpoint 24576 512 := by
  have h := Eq.refl (advancePair 24576 128 385 s384.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s384 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s640 : Checkpoint 24576 640 := by
  have h := Eq.refl (advancePair 24576 128 513 s512.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s512 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s768 : Checkpoint 24576 768 := by
  have h := Eq.refl (advancePair 24576 128 641 s640.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s640 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s896 : Checkpoint 24576 896 := by
  have h := Eq.refl (advancePair 24576 128 769 s768.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s768 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s1024 : Checkpoint 24576 1024 := by
  have h := Eq.refl (advancePair 24576 128 897 s896.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s896 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s1152 : Checkpoint 24576 1152 := by
  have h := Eq.refl (advancePair 24576 128 1025 s1024.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s1024 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s1280 : Checkpoint 24576 1280 := by
  have h := Eq.refl (advancePair 24576 128 1153 s1152.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s1152 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s1408 : Checkpoint 24576 1408 := by
  have h := Eq.refl (advancePair 24576 128 1281 s1280.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s1280 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s1536 : Checkpoint 24576 1536 := by
  have h := Eq.refl (advancePair 24576 128 1409 s1408.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s1408 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s1664 : Checkpoint 24576 1664 := by
  have h := Eq.refl (advancePair 24576 128 1537 s1536.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s1536 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s1792 : Checkpoint 24576 1792 := by
  have h := Eq.refl (advancePair 24576 128 1665 s1664.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s1664 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s1920 : Checkpoint 24576 1920 := by
  have h := Eq.refl (advancePair 24576 128 1793 s1792.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s1792 128 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s2048 : Checkpoint 24576 2048 := by
  have h := Eq.refl (advancePair 24576 128 1921 s1920.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s1920 128 h
end OMA.NomotoWords

namespace OMA.NomotoWords
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s2144 : Checkpoint 24576 2144 := by
  have h := Eq.refl (advancePair 24576 96 2049 s2048.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s2048 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s2240 : Checkpoint 24576 2240 := by
  have h := Eq.refl (advancePair 24576 96 2145 s2144.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s2144 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s2336 : Checkpoint 24576 2336 := by
  have h := Eq.refl (advancePair 24576 96 2241 s2240.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s2240 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s2432 : Checkpoint 24576 2432 := by
  have h := Eq.refl (advancePair 24576 96 2337 s2336.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s2336 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s2528 : Checkpoint 24576 2528 := by
  have h := Eq.refl (advancePair 24576 96 2433 s2432.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s2432 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s2624 : Checkpoint 24576 2624 := by
  have h := Eq.refl (advancePair 24576 96 2529 s2528.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s2528 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s2720 : Checkpoint 24576 2720 := by
  have h := Eq.refl (advancePair 24576 96 2625 s2624.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s2624 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s2816 : Checkpoint 24576 2816 := by
  have h := Eq.refl (advancePair 24576 96 2721 s2720.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s2720 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s2912 : Checkpoint 24576 2912 := by
  have h := Eq.refl (advancePair 24576 96 2817 s2816.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s2816 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3008 : Checkpoint 24576 3008 := by
  have h := Eq.refl (advancePair 24576 96 2913 s2912.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s2912 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3104 : Checkpoint 24576 3104 := by
  have h := Eq.refl (advancePair 24576 96 3009 s3008.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3008 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3200 : Checkpoint 24576 3200 := by
  have h := Eq.refl (advancePair 24576 96 3105 s3104.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3104 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3296 : Checkpoint 24576 3296 := by
  have h := Eq.refl (advancePair 24576 96 3201 s3200.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3200 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3392 : Checkpoint 24576 3392 := by
  have h := Eq.refl (advancePair 24576 96 3297 s3296.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3296 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3488 : Checkpoint 24576 3488 := by
  have h := Eq.refl (advancePair 24576 96 3393 s3392.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3392 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3584 : Checkpoint 24576 3584 := by
  have h := Eq.refl (advancePair 24576 96 3489 s3488.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3488 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3680 : Checkpoint 24576 3680 := by
  have h := Eq.refl (advancePair 24576 96 3585 s3584.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3584 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3776 : Checkpoint 24576 3776 := by
  have h := Eq.refl (advancePair 24576 96 3681 s3680.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3680 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3872 : Checkpoint 24576 3872 := by
  have h := Eq.refl (advancePair 24576 96 3777 s3776.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3776 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s3968 : Checkpoint 24576 3968 := by
  have h := Eq.refl (advancePair 24576 96 3873 s3872.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3872 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s4064 : Checkpoint 24576 4064 := by
  have h := Eq.refl (advancePair 24576 96 3969 s3968.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s3968 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s4160 : Checkpoint 24576 4160 := by
  have h := Eq.refl (advancePair 24576 96 4065 s4064.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s4064 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s4256 : Checkpoint 24576 4256 := by
  have h := Eq.refl (advancePair 24576 96 4161 s4160.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s4160 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s4352 : Checkpoint 24576 4352 := by
  have h := Eq.refl (advancePair 24576 96 4257 s4256.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s4256 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s4448 : Checkpoint 24576 4448 := by
  have h := Eq.refl (advancePair 24576 96 4353 s4352.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s4352 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s4544 : Checkpoint 24576 4544 := by
  have h := Eq.refl (advancePair 24576 96 4449 s4448.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s4448 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s4640 : Checkpoint 24576 4640 := by
  have h := Eq.refl (advancePair 24576 96 4545 s4544.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s4544 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s4736 : Checkpoint 24576 4736 := by
  have h := Eq.refl (advancePair 24576 96 4641 s4640.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s4640 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s4832 : Checkpoint 24576 4832 := by
  have h := Eq.refl (advancePair 24576 96 4737 s4736.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s4736 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s4928 : Checkpoint 24576 4928 := by
  have h := Eq.refl (advancePair 24576 96 4833 s4832.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s4832 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5024 : Checkpoint 24576 5024 := by
  have h := Eq.refl (advancePair 24576 96 4929 s4928.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s4928 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5120 : Checkpoint 24576 5120 := by
  have h := Eq.refl (advancePair 24576 96 5025 s5024.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5024 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5216 : Checkpoint 24576 5216 := by
  have h := Eq.refl (advancePair 24576 96 5121 s5120.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5120 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5312 : Checkpoint 24576 5312 := by
  have h := Eq.refl (advancePair 24576 96 5217 s5216.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5216 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5408 : Checkpoint 24576 5408 := by
  have h := Eq.refl (advancePair 24576 96 5313 s5312.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5312 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5504 : Checkpoint 24576 5504 := by
  have h := Eq.refl (advancePair 24576 96 5409 s5408.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5408 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5600 : Checkpoint 24576 5600 := by
  have h := Eq.refl (advancePair 24576 96 5505 s5504.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5504 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5696 : Checkpoint 24576 5696 := by
  have h := Eq.refl (advancePair 24576 96 5601 s5600.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5600 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5792 : Checkpoint 24576 5792 := by
  have h := Eq.refl (advancePair 24576 96 5697 s5696.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5696 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5888 : Checkpoint 24576 5888 := by
  have h := Eq.refl (advancePair 24576 96 5793 s5792.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5792 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s5984 : Checkpoint 24576 5984 := by
  have h := Eq.refl (advancePair 24576 96 5889 s5888.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5888 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s6080 : Checkpoint 24576 6080 := by
  have h := Eq.refl (advancePair 24576 96 5985 s5984.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s5984 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s6176 : Checkpoint 24576 6176 := by
  have h := Eq.refl (advancePair 24576 96 6081 s6080.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s6080 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s6272 : Checkpoint 24576 6272 := by
  have h := Eq.refl (advancePair 24576 96 6177 s6176.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s6176 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s6368 : Checkpoint 24576 6368 := by
  have h := Eq.refl (advancePair 24576 96 6273 s6272.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s6272 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s6464 : Checkpoint 24576 6464 := by
  have h := Eq.refl (advancePair 24576 96 6369 s6368.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s6368 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s6560 : Checkpoint 24576 6560 := by
  have h := Eq.refl (advancePair 24576 96 6465 s6464.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s6464 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s6656 : Checkpoint 24576 6656 := by
  have h := Eq.refl (advancePair 24576 96 6561 s6560.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s6560 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s6752 : Checkpoint 24576 6752 := by
  have h := Eq.refl (advancePair 24576 96 6657 s6656.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s6656 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s6848 : Checkpoint 24576 6848 := by
  have h := Eq.refl (advancePair 24576 96 6753 s6752.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s6752 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s6944 : Checkpoint 24576 6944 := by
  have h := Eq.refl (advancePair 24576 96 6849 s6848.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s6848 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s7040 : Checkpoint 24576 7040 := by
  have h := Eq.refl (advancePair 24576 96 6945 s6944.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s6944 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s7136 : Checkpoint 24576 7136 := by
  have h := Eq.refl (advancePair 24576 96 7041 s7040.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s7040 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s7232 : Checkpoint 24576 7232 := by
  have h := Eq.refl (advancePair 24576 96 7137 s7136.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s7136 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s7328 : Checkpoint 24576 7328 := by
  have h := Eq.refl (advancePair 24576 96 7233 s7232.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s7232 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s7424 : Checkpoint 24576 7424 := by
  have h := Eq.refl (advancePair 24576 96 7329 s7328.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s7328 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s7520 : Checkpoint 24576 7520 := by
  have h := Eq.refl (advancePair 24576 96 7425 s7424.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s7424 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s7616 : Checkpoint 24576 7616 := by
  have h := Eq.refl (advancePair 24576 96 7521 s7520.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s7520 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s7712 : Checkpoint 24576 7712 := by
  have h := Eq.refl (advancePair 24576 96 7617 s7616.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s7616 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s7808 : Checkpoint 24576 7808 := by
  have h := Eq.refl (advancePair 24576 96 7713 s7712.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s7712 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s7904 : Checkpoint 24576 7904 := by
  have h := Eq.refl (advancePair 24576 96 7809 s7808.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s7808 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8000 : Checkpoint 24576 8000 := by
  have h := Eq.refl (advancePair 24576 96 7905 s7904.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s7904 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8096 : Checkpoint 24576 8096 := by
  have h := Eq.refl (advancePair 24576 96 8001 s8000.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8000 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8192 : Checkpoint 24576 8192 := by
  have h := Eq.refl (advancePair 24576 96 8097 s8096.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8096 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8288 : Checkpoint 24576 8288 := by
  have h := Eq.refl (advancePair 24576 96 8193 s8192.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8192 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8384 : Checkpoint 24576 8384 := by
  have h := Eq.refl (advancePair 24576 96 8289 s8288.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8288 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8480 : Checkpoint 24576 8480 := by
  have h := Eq.refl (advancePair 24576 96 8385 s8384.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8384 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8576 : Checkpoint 24576 8576 := by
  have h := Eq.refl (advancePair 24576 96 8481 s8480.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8480 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8672 : Checkpoint 24576 8672 := by
  have h := Eq.refl (advancePair 24576 96 8577 s8576.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8576 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8768 : Checkpoint 24576 8768 := by
  have h := Eq.refl (advancePair 24576 96 8673 s8672.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8672 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8864 : Checkpoint 24576 8864 := by
  have h := Eq.refl (advancePair 24576 96 8769 s8768.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8768 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s8960 : Checkpoint 24576 8960 := by
  have h := Eq.refl (advancePair 24576 96 8865 s8864.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8864 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s9056 : Checkpoint 24576 9056 := by
  have h := Eq.refl (advancePair 24576 96 8961 s8960.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s8960 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s9152 : Checkpoint 24576 9152 := by
  have h := Eq.refl (advancePair 24576 96 9057 s9056.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s9056 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s9248 : Checkpoint 24576 9248 := by
  have h := Eq.refl (advancePair 24576 96 9153 s9152.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s9152 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s9344 : Checkpoint 24576 9344 := by
  have h := Eq.refl (advancePair 24576 96 9249 s9248.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s9248 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s9440 : Checkpoint 24576 9440 := by
  have h := Eq.refl (advancePair 24576 96 9345 s9344.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s9344 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s9536 : Checkpoint 24576 9536 := by
  have h := Eq.refl (advancePair 24576 96 9441 s9440.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s9440 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s9632 : Checkpoint 24576 9632 := by
  have h := Eq.refl (advancePair 24576 96 9537 s9536.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s9536 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s9728 : Checkpoint 24576 9728 := by
  have h := Eq.refl (advancePair 24576 96 9633 s9632.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s9632 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s9824 : Checkpoint 24576 9824 := by
  have h := Eq.refl (advancePair 24576 96 9729 s9728.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s9728 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s9920 : Checkpoint 24576 9920 := by
  have h := Eq.refl (advancePair 24576 96 9825 s9824.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s9824 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10016 : Checkpoint 24576 10016 := by
  have h := Eq.refl (advancePair 24576 96 9921 s9920.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s9920 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10112 : Checkpoint 24576 10112 := by
  have h := Eq.refl (advancePair 24576 96 10017 s10016.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10016 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10208 : Checkpoint 24576 10208 := by
  have h := Eq.refl (advancePair 24576 96 10113 s10112.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10112 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10304 : Checkpoint 24576 10304 := by
  have h := Eq.refl (advancePair 24576 96 10209 s10208.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10208 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10400 : Checkpoint 24576 10400 := by
  have h := Eq.refl (advancePair 24576 96 10305 s10304.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10304 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10496 : Checkpoint 24576 10496 := by
  have h := Eq.refl (advancePair 24576 96 10401 s10400.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10400 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10592 : Checkpoint 24576 10592 := by
  have h := Eq.refl (advancePair 24576 96 10497 s10496.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10496 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10688 : Checkpoint 24576 10688 := by
  have h := Eq.refl (advancePair 24576 96 10593 s10592.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10592 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10784 : Checkpoint 24576 10784 := by
  have h := Eq.refl (advancePair 24576 96 10689 s10688.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10688 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10880 : Checkpoint 24576 10880 := by
  have h := Eq.refl (advancePair 24576 96 10785 s10784.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10784 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s10976 : Checkpoint 24576 10976 := by
  have h := Eq.refl (advancePair 24576 96 10881 s10880.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10880 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s11072 : Checkpoint 24576 11072 := by
  have h := Eq.refl (advancePair 24576 96 10977 s10976.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s10976 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s11168 : Checkpoint 24576 11168 := by
  have h := Eq.refl (advancePair 24576 96 11073 s11072.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s11072 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s11264 : Checkpoint 24576 11264 := by
  have h := Eq.refl (advancePair 24576 96 11169 s11168.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s11168 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s11360 : Checkpoint 24576 11360 := by
  have h := Eq.refl (advancePair 24576 96 11265 s11264.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s11264 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s11456 : Checkpoint 24576 11456 := by
  have h := Eq.refl (advancePair 24576 96 11361 s11360.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s11360 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s11552 : Checkpoint 24576 11552 := by
  have h := Eq.refl (advancePair 24576 96 11457 s11456.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s11456 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s11648 : Checkpoint 24576 11648 := by
  have h := Eq.refl (advancePair 24576 96 11553 s11552.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s11552 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s11744 : Checkpoint 24576 11744 := by
  have h := Eq.refl (advancePair 24576 96 11649 s11648.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s11648 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s11840 : Checkpoint 24576 11840 := by
  have h := Eq.refl (advancePair 24576 96 11745 s11744.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s11744 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s11936 : Checkpoint 24576 11936 := by
  have h := Eq.refl (advancePair 24576 96 11841 s11840.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s11840 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12032 : Checkpoint 24576 12032 := by
  have h := Eq.refl (advancePair 24576 96 11937 s11936.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s11936 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12128 : Checkpoint 24576 12128 := by
  have h := Eq.refl (advancePair 24576 96 12033 s12032.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12032 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12224 : Checkpoint 24576 12224 := by
  have h := Eq.refl (advancePair 24576 96 12129 s12128.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12128 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12320 : Checkpoint 24576 12320 := by
  have h := Eq.refl (advancePair 24576 96 12225 s12224.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12224 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12416 : Checkpoint 24576 12416 := by
  have h := Eq.refl (advancePair 24576 96 12321 s12320.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12320 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12512 : Checkpoint 24576 12512 := by
  have h := Eq.refl (advancePair 24576 96 12417 s12416.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12416 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12608 : Checkpoint 24576 12608 := by
  have h := Eq.refl (advancePair 24576 96 12513 s12512.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12512 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12704 : Checkpoint 24576 12704 := by
  have h := Eq.refl (advancePair 24576 96 12609 s12608.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12608 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12800 : Checkpoint 24576 12800 := by
  have h := Eq.refl (advancePair 24576 96 12705 s12704.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12704 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12896 : Checkpoint 24576 12896 := by
  have h := Eq.refl (advancePair 24576 96 12801 s12800.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12800 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s12992 : Checkpoint 24576 12992 := by
  have h := Eq.refl (advancePair 24576 96 12897 s12896.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12896 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s13088 : Checkpoint 24576 13088 := by
  have h := Eq.refl (advancePair 24576 96 12993 s12992.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s12992 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s13184 : Checkpoint 24576 13184 := by
  have h := Eq.refl (advancePair 24576 96 13089 s13088.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s13088 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s13280 : Checkpoint 24576 13280 := by
  have h := Eq.refl (advancePair 24576 96 13185 s13184.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s13184 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s13376 : Checkpoint 24576 13376 := by
  have h := Eq.refl (advancePair 24576 96 13281 s13280.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s13280 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s13472 : Checkpoint 24576 13472 := by
  have h := Eq.refl (advancePair 24576 96 13377 s13376.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s13376 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s13568 : Checkpoint 24576 13568 := by
  have h := Eq.refl (advancePair 24576 96 13473 s13472.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s13472 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s13664 : Checkpoint 24576 13664 := by
  have h := Eq.refl (advancePair 24576 96 13569 s13568.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s13568 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s13760 : Checkpoint 24576 13760 := by
  have h := Eq.refl (advancePair 24576 96 13665 s13664.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s13664 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s13856 : Checkpoint 24576 13856 := by
  have h := Eq.refl (advancePair 24576 96 13761 s13760.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s13760 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s13952 : Checkpoint 24576 13952 := by
  have h := Eq.refl (advancePair 24576 96 13857 s13856.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s13856 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s14048 : Checkpoint 24576 14048 := by
  have h := Eq.refl (advancePair 24576 96 13953 s13952.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s13952 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s14144 : Checkpoint 24576 14144 := by
  have h := Eq.refl (advancePair 24576 96 14049 s14048.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s14048 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s14240 : Checkpoint 24576 14240 := by
  have h := Eq.refl (advancePair 24576 96 14145 s14144.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s14144 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s14336 : Checkpoint 24576 14336 := by
  have h := Eq.refl (advancePair 24576 96 14241 s14240.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s14240 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s14432 : Checkpoint 24576 14432 := by
  have h := Eq.refl (advancePair 24576 96 14337 s14336.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s14336 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s14528 : Checkpoint 24576 14528 := by
  have h := Eq.refl (advancePair 24576 96 14433 s14432.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s14432 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s14624 : Checkpoint 24576 14624 := by
  have h := Eq.refl (advancePair 24576 96 14529 s14528.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s14528 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s14720 : Checkpoint 24576 14720 := by
  have h := Eq.refl (advancePair 24576 96 14625 s14624.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s14624 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s14816 : Checkpoint 24576 14816 := by
  have h := Eq.refl (advancePair 24576 96 14721 s14720.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s14720 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s14912 : Checkpoint 24576 14912 := by
  have h := Eq.refl (advancePair 24576 96 14817 s14816.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s14816 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15008 : Checkpoint 24576 15008 := by
  have h := Eq.refl (advancePair 24576 96 14913 s14912.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s14912 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15104 : Checkpoint 24576 15104 := by
  have h := Eq.refl (advancePair 24576 96 15009 s15008.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15008 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15200 : Checkpoint 24576 15200 := by
  have h := Eq.refl (advancePair 24576 96 15105 s15104.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15104 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15296 : Checkpoint 24576 15296 := by
  have h := Eq.refl (advancePair 24576 96 15201 s15200.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15200 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15392 : Checkpoint 24576 15392 := by
  have h := Eq.refl (advancePair 24576 96 15297 s15296.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15296 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15488 : Checkpoint 24576 15488 := by
  have h := Eq.refl (advancePair 24576 96 15393 s15392.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15392 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15584 : Checkpoint 24576 15584 := by
  have h := Eq.refl (advancePair 24576 96 15489 s15488.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15488 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15680 : Checkpoint 24576 15680 := by
  have h := Eq.refl (advancePair 24576 96 15585 s15584.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15584 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15776 : Checkpoint 24576 15776 := by
  have h := Eq.refl (advancePair 24576 96 15681 s15680.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15680 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15872 : Checkpoint 24576 15872 := by
  have h := Eq.refl (advancePair 24576 96 15777 s15776.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15776 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s15968 : Checkpoint 24576 15968 := by
  have h := Eq.refl (advancePair 24576 96 15873 s15872.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15872 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s16064 : Checkpoint 24576 16064 := by
  have h := Eq.refl (advancePair 24576 96 15969 s15968.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s15968 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s16160 : Checkpoint 24576 16160 := by
  have h := Eq.refl (advancePair 24576 96 16065 s16064.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s16064 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s16256 : Checkpoint 24576 16256 := by
  have h := Eq.refl (advancePair 24576 96 16161 s16160.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s16160 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s16352 : Checkpoint 24576 16352 := by
  have h := Eq.refl (advancePair 24576 96 16257 s16256.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s16256 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s16448 : Checkpoint 24576 16448 := by
  have h := Eq.refl (advancePair 24576 96 16353 s16352.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s16352 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s16544 : Checkpoint 24576 16544 := by
  have h := Eq.refl (advancePair 24576 96 16449 s16448.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s16448 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s16640 : Checkpoint 24576 16640 := by
  have h := Eq.refl (advancePair 24576 96 16545 s16544.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s16544 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s16736 : Checkpoint 24576 16736 := by
  have h := Eq.refl (advancePair 24576 96 16641 s16640.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s16640 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s16832 : Checkpoint 24576 16832 := by
  have h := Eq.refl (advancePair 24576 96 16737 s16736.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s16736 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s16928 : Checkpoint 24576 16928 := by
  have h := Eq.refl (advancePair 24576 96 16833 s16832.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s16832 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17024 : Checkpoint 24576 17024 := by
  have h := Eq.refl (advancePair 24576 96 16929 s16928.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s16928 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17120 : Checkpoint 24576 17120 := by
  have h := Eq.refl (advancePair 24576 96 17025 s17024.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17024 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17216 : Checkpoint 24576 17216 := by
  have h := Eq.refl (advancePair 24576 96 17121 s17120.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17120 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17312 : Checkpoint 24576 17312 := by
  have h := Eq.refl (advancePair 24576 96 17217 s17216.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17216 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17408 : Checkpoint 24576 17408 := by
  have h := Eq.refl (advancePair 24576 96 17313 s17312.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17312 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17504 : Checkpoint 24576 17504 := by
  have h := Eq.refl (advancePair 24576 96 17409 s17408.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17408 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17600 : Checkpoint 24576 17600 := by
  have h := Eq.refl (advancePair 24576 96 17505 s17504.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17504 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17696 : Checkpoint 24576 17696 := by
  have h := Eq.refl (advancePair 24576 96 17601 s17600.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17600 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17792 : Checkpoint 24576 17792 := by
  have h := Eq.refl (advancePair 24576 96 17697 s17696.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17696 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17888 : Checkpoint 24576 17888 := by
  have h := Eq.refl (advancePair 24576 96 17793 s17792.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17792 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s17984 : Checkpoint 24576 17984 := by
  have h := Eq.refl (advancePair 24576 96 17889 s17888.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17888 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s18080 : Checkpoint 24576 18080 := by
  have h := Eq.refl (advancePair 24576 96 17985 s17984.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s17984 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s18176 : Checkpoint 24576 18176 := by
  have h := Eq.refl (advancePair 24576 96 18081 s18080.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s18080 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s18272 : Checkpoint 24576 18272 := by
  have h := Eq.refl (advancePair 24576 96 18177 s18176.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s18176 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s18368 : Checkpoint 24576 18368 := by
  have h := Eq.refl (advancePair 24576 96 18273 s18272.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s18272 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s18464 : Checkpoint 24576 18464 := by
  have h := Eq.refl (advancePair 24576 96 18369 s18368.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s18368 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s18560 : Checkpoint 24576 18560 := by
  have h := Eq.refl (advancePair 24576 96 18465 s18464.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s18464 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s18656 : Checkpoint 24576 18656 := by
  have h := Eq.refl (advancePair 24576 96 18561 s18560.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s18560 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s18752 : Checkpoint 24576 18752 := by
  have h := Eq.refl (advancePair 24576 96 18657 s18656.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s18656 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s18848 : Checkpoint 24576 18848 := by
  have h := Eq.refl (advancePair 24576 96 18753 s18752.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s18752 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s18944 : Checkpoint 24576 18944 := by
  have h := Eq.refl (advancePair 24576 96 18849 s18848.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s18848 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s19040 : Checkpoint 24576 19040 := by
  have h := Eq.refl (advancePair 24576 96 18945 s18944.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s18944 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s19136 : Checkpoint 24576 19136 := by
  have h := Eq.refl (advancePair 24576 96 19041 s19040.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s19040 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s19232 : Checkpoint 24576 19232 := by
  have h := Eq.refl (advancePair 24576 96 19137 s19136.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s19136 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s19328 : Checkpoint 24576 19328 := by
  have h := Eq.refl (advancePair 24576 96 19233 s19232.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s19232 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s19424 : Checkpoint 24576 19424 := by
  have h := Eq.refl (advancePair 24576 96 19329 s19328.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s19328 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s19520 : Checkpoint 24576 19520 := by
  have h := Eq.refl (advancePair 24576 96 19425 s19424.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s19424 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s19616 : Checkpoint 24576 19616 := by
  have h := Eq.refl (advancePair 24576 96 19521 s19520.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s19520 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s19712 : Checkpoint 24576 19712 := by
  have h := Eq.refl (advancePair 24576 96 19617 s19616.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s19616 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s19808 : Checkpoint 24576 19808 := by
  have h := Eq.refl (advancePair 24576 96 19713 s19712.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s19712 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s19904 : Checkpoint 24576 19904 := by
  have h := Eq.refl (advancePair 24576 96 19809 s19808.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s19808 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20000 : Checkpoint 24576 20000 := by
  have h := Eq.refl (advancePair 24576 96 19905 s19904.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s19904 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20096 : Checkpoint 24576 20096 := by
  have h := Eq.refl (advancePair 24576 96 20001 s20000.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20000 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20192 : Checkpoint 24576 20192 := by
  have h := Eq.refl (advancePair 24576 96 20097 s20096.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20096 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20288 : Checkpoint 24576 20288 := by
  have h := Eq.refl (advancePair 24576 96 20193 s20192.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20192 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20384 : Checkpoint 24576 20384 := by
  have h := Eq.refl (advancePair 24576 96 20289 s20288.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20288 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20480 : Checkpoint 24576 20480 := by
  have h := Eq.refl (advancePair 24576 96 20385 s20384.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20384 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20576 : Checkpoint 24576 20576 := by
  have h := Eq.refl (advancePair 24576 96 20481 s20480.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20480 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20672 : Checkpoint 24576 20672 := by
  have h := Eq.refl (advancePair 24576 96 20577 s20576.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20576 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20768 : Checkpoint 24576 20768 := by
  have h := Eq.refl (advancePair 24576 96 20673 s20672.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20672 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20864 : Checkpoint 24576 20864 := by
  have h := Eq.refl (advancePair 24576 96 20769 s20768.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20768 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s20960 : Checkpoint 24576 20960 := by
  have h := Eq.refl (advancePair 24576 96 20865 s20864.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20864 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s21056 : Checkpoint 24576 21056 := by
  have h := Eq.refl (advancePair 24576 96 20961 s20960.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s20960 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s21152 : Checkpoint 24576 21152 := by
  have h := Eq.refl (advancePair 24576 96 21057 s21056.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s21056 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s21248 : Checkpoint 24576 21248 := by
  have h := Eq.refl (advancePair 24576 96 21153 s21152.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s21152 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s21344 : Checkpoint 24576 21344 := by
  have h := Eq.refl (advancePair 24576 96 21249 s21248.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s21248 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s21440 : Checkpoint 24576 21440 := by
  have h := Eq.refl (advancePair 24576 96 21345 s21344.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s21344 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s21536 : Checkpoint 24576 21536 := by
  have h := Eq.refl (advancePair 24576 96 21441 s21440.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s21440 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s21632 : Checkpoint 24576 21632 := by
  have h := Eq.refl (advancePair 24576 96 21537 s21536.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s21536 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s21728 : Checkpoint 24576 21728 := by
  have h := Eq.refl (advancePair 24576 96 21633 s21632.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s21632 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s21824 : Checkpoint 24576 21824 := by
  have h := Eq.refl (advancePair 24576 96 21729 s21728.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s21728 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s21920 : Checkpoint 24576 21920 := by
  have h := Eq.refl (advancePair 24576 96 21825 s21824.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s21824 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22016 : Checkpoint 24576 22016 := by
  have h := Eq.refl (advancePair 24576 96 21921 s21920.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s21920 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22112 : Checkpoint 24576 22112 := by
  have h := Eq.refl (advancePair 24576 96 22017 s22016.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22016 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22208 : Checkpoint 24576 22208 := by
  have h := Eq.refl (advancePair 24576 96 22113 s22112.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22112 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22304 : Checkpoint 24576 22304 := by
  have h := Eq.refl (advancePair 24576 96 22209 s22208.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22208 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22400 : Checkpoint 24576 22400 := by
  have h := Eq.refl (advancePair 24576 96 22305 s22304.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22304 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22496 : Checkpoint 24576 22496 := by
  have h := Eq.refl (advancePair 24576 96 22401 s22400.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22400 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22592 : Checkpoint 24576 22592 := by
  have h := Eq.refl (advancePair 24576 96 22497 s22496.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22496 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22688 : Checkpoint 24576 22688 := by
  have h := Eq.refl (advancePair 24576 96 22593 s22592.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22592 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22784 : Checkpoint 24576 22784 := by
  have h := Eq.refl (advancePair 24576 96 22689 s22688.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22688 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22880 : Checkpoint 24576 22880 := by
  have h := Eq.refl (advancePair 24576 96 22785 s22784.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22784 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s22976 : Checkpoint 24576 22976 := by
  have h := Eq.refl (advancePair 24576 96 22881 s22880.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22880 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s23072 : Checkpoint 24576 23072 := by
  have h := Eq.refl (advancePair 24576 96 22977 s22976.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s22976 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s23168 : Checkpoint 24576 23168 := by
  have h := Eq.refl (advancePair 24576 96 23073 s23072.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s23072 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s23264 : Checkpoint 24576 23264 := by
  have h := Eq.refl (advancePair 24576 96 23169 s23168.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s23168 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s23360 : Checkpoint 24576 23360 := by
  have h := Eq.refl (advancePair 24576 96 23265 s23264.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s23264 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s23456 : Checkpoint 24576 23456 := by
  have h := Eq.refl (advancePair 24576 96 23361 s23360.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s23360 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s23552 : Checkpoint 24576 23552 := by
  have h := Eq.refl (advancePair 24576 96 23457 s23456.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s23456 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s23648 : Checkpoint 24576 23648 := by
  have h := Eq.refl (advancePair 24576 96 23553 s23552.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s23552 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s23744 : Checkpoint 24576 23744 := by
  have h := Eq.refl (advancePair 24576 96 23649 s23648.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s23648 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s23840 : Checkpoint 24576 23840 := by
  have h := Eq.refl (advancePair 24576 96 23745 s23744.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s23744 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s23936 : Checkpoint 24576 23936 := by
  have h := Eq.refl (advancePair 24576 96 23841 s23840.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s23840 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s24032 : Checkpoint 24576 24032 := by
  have h := Eq.refl (advancePair 24576 96 23937 s23936.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s23936 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s24128 : Checkpoint 24576 24128 := by
  have h := Eq.refl (advancePair 24576 96 24033 s24032.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s24032 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s24224 : Checkpoint 24576 24224 := by
  have h := Eq.refl (advancePair 24576 96 24129 s24128.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s24128 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s24320 : Checkpoint 24576 24320 := by
  have h := Eq.refl (advancePair 24576 96 24225 s24224.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s24224 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s24416 : Checkpoint 24576 24416 := by
  have h := Eq.refl (advancePair 24576 96 24321 s24320.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s24320 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s24512 : Checkpoint 24576 24512 := by
  have h := Eq.refl (advancePair 24576 96 24417 s24416.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s24416 96 h
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
def s24575 : Checkpoint 24576 24575 := by
  have h := Eq.refl (advancePair 24576 63 24513 s24512.val)
  conv at h => lhs; whnf; congr <;> whnf
  exact extend s24512 63 h
theorem checkedConstant : (s24575.val.2 % (2^64)) % 65537 = 16 := by decide +kernel
end OMA.NomotoWords

open Polynomial

theorem OMA.NomotoWords.large_value (f : ℕ → ℤ[X]) (h0 : f 0 = 1) (h1 : f 1 = 2*X+3)
    (hs : ∀ n : ℕ,
      let j : ℤ[X] := (n+1 : ℕ)
      f (n+2) = (4*j+1)*(2*X+3)*f (n+1)
        - 12*(X+1)*(X+2)*derivative (f (n+1))
        - 2*j*(2*j-1)*(X^2+3*X+3)*f n) :
    ((eval 0 (f 24576) : ℤ) : ZMod 65537) = 16 := by
  let c := fun n d => ((f n).coeff d : Residue)
  obtain ⟨r0,r1,rs⟩ := rows_mod 65537 f h0 h1 hs
  have h := (starting_represents 24576 24575 (by decide) c r0 r1 rs).2.2 0 (by decide)
  rw [←s24575.property] at h
  have q : (rowValue s24575.val.2 0 : Residue) = 16 := by
    rw [rowValue,digit,suffix_zero,←ZMod.natCast_mod _ 65537]
    change (((s24575.val.2 % (2^64)) % 65537 : ℕ) : Residue) = 16
    rw [checkedConstant]
    rfl
  rw [←coeff_zero_eq_eval_zero]
  exact h.symm.trans q

theorem OMA.solution : OMA.R_mo_151396_R1_H3_R1.H1 := by
  intro f h0 h1 hs
  obtain ⟨h17,h257⟩ := OMA.NomotoWords.small_values f h0 h1 hs
  refine ⟨h17,h257,?_⟩
  rw [OMA.NomotoWords.large_value f h0 h1 hs]
  decide
