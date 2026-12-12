import OMAReductions.R_oeis_a398603_R1_H1_R2_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/857317f8ff235edc167ac585df4013b58ff6970c/proofs/oeis-a398603.R1.H1.R2.H2.lean (via LTS Wiki)
-- Keep the 31-term exclusion test, with its hints and certificates restricted
-- to the range needed by the three short progressions.
namespace Axis398
open OMA.S_oeis_a398603
-- Adapted from the upstream reductions by their credited authors.
private theorem prime_not_square {p : ℕ} (hp : p.Prime) (b : ℕ) : b^2 ≠ p := by
  intro h
  have hd : b ∣ p := ⟨b, by simpa [pow_two] using h.symm⟩
  rcases (Nat.dvd_prime hp).1 hd with e | e
  · subst b
    have one : p = 1 := by simpa using h.symm
    exact hp.ne_one one
  · subst b
    nlinarith [hp.two_le, Nat.mul_self_le_mul_self hp.two_le]

theorem good_prime_square {p t : ℕ} (hp : p.Prime) (hr : p%4=1)
    (ht : t ≠ 0) (hd : p ∣ t) : P2 (t^2) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ordered (a b : ℕ) (hab : b ≤ a) (hs : a^2+b^2=p) : P2 (t^2) := by
    have hb : 0 < b := by
      by_contra! z
      have e : b=0 := by omega
      exact prime_not_square hp a (by simpa [e] using hs)
    have hne : b ≠ a := by
      rintro rfl
      omega
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨s,rfl⟩ := hd
    have hc : 0 < c := by omega
    have hpos : 0 < s := by contrapose! ht; simp [show s=0 by omega]
    refine ⟨s*((2*b+c)*c), s*(2*(b+c)*b), by positivity, by positivity, ?_⟩
    rw [← hs]
    ring
  rcases le_total y x with hle | hle
  · exact ordered x y hle h
  · exact ordered y x hle (by simpa [Nat.add_comm] using h)


theorem primeSquare {p v : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (hv : P1 v) (hd : p ∣ v) : p^2 ∣ v := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,e⟩ := hv
  subst v
  have e : (x : ZMod p)^2 = -(y : ZMod p)^2 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hx : (x : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq h e h3
  have hy : (y : ZMod p) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h e h3
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hx
  obtain ⟨w, hw⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hy
  exact ⟨u^2+w^2, by rw [hu,hw]; ring⟩

end Axis398

namespace Axis398

private def smallPrimorial : ℕ :=
  4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270

private def smoothModulus : ℕ := smallPrimorial^16
private def forbiddenModulus : ℕ := 11589122610236931717902429173797881169952625070
private def forbiddenPrimes : List ℕ :=
  [5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,229,233]

private theorem small_prime_divides (p : ℕ) (hp : p.Prime) (hle : p ≤ 236) :
    p ∣ smallPrimorial := by
  have h : ∀ i : Fin 237, i.val.Prime → i.val ∣ smallPrimorial := by decide +kernel
  exact h ⟨p, by omega⟩ hp

private theorem coprime_forbidden {t : ℕ} (ht : t.Coprime 462)
    (hh : ∀ p : ℕ, p.Prime → p%4=1 → ¬ p∣t) : t.Coprime forbiddenModulus := by
  have he : forbiddenModulus = 462 * forbiddenPrimes.prod := by decide +kernel
  have hn : forbiddenPrimes.all (fun p => decide (p.Prime ∧ p%4=1)) = true := by decide +kernel
  rw [he, Nat.coprime_mul_iff_right, Nat.coprime_list_prod_right_iff]
  refine ⟨ht, fun p h => ?_⟩
  have hc : p.Prime ∧ p%4=1 := of_decide_eq_true (List.all_eq_true.mp hn p h)
  exact (hc.1.coprime_iff_not_dvd.mpr (hh p hc.1 hc.2)).symm

private theorem residual_is_one_or_prime {t : ℕ} (hpos : 0 < t) (ht : t < 55960) :
    (t / t.gcd smoothModulus = 1) ∨ (t / t.gcd smoothModulus).Prime := by
  let g := t.gcd smoothModulus
  let r := t/g
  change r = 1 ∨ r.Prime
  by_contra! h
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
  have hgt : g ≤ t := Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)
  have hr : 0 < r := Nat.div_pos hgt hg
  have hrt : r ≤ t := Nat.div_le_self _ _
  let p := r.minFac
  have hp : p.Prime := Nat.minFac_prime h.1
  have hpr : p ∣ r := Nat.minFac_dvd _
  have hsq : p^2 ≤ r := Nat.minFac_sq_le_self hr h.2
  have hp236 : p ≤ 236 := by
    by_contra! hbig
    have hbig2 := Nat.pow_le_pow_left (show 237 ≤ p by omega) 2
    norm_num at hbig2
    omega
  have hm : p^16 ∣ smoothModulus := pow_dvd_pow_of_dvd (small_prime_divides p hp hp236) 16
  have hcop : r.Coprime (smoothModulus / g) := Nat.coprime_div_gcd_div_gcd hg
  have hpco : p.Coprime (smoothModulus / g) := hcop.coprime_dvd_left hpr
  have he : (smoothModulus/g)*g = smoothModulus :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  rw [← he] at hm
  have hpg : p^16 ∣ g := (hpco.pow_left 16).dvd_of_dvd_mul_left hm
  have hlow := Nat.pow_le_pow_left hp.two_le 16
  norm_num at hlow
  have := Nat.le_of_dvd hg hpg
  omega

def axisGateFast (t : ℕ) : Bool :=
  let r := t / t.gcd smoothModulus
  t.gcd forbiddenModulus == 1 && (r == 1 || r % 4 != 1)

theorem axisGateFast_of_normalized {t : ℕ} (hpos : 0<t) (ht : t<55960)
    (hc : t.Coprime 462) (hh : ∀ p : ℕ, p.Prime → p%4=1 → ¬ p∣t) :
    axisGateFast t = true := by
  have hcop := coprime_forbidden hc hh
  change t.gcd forbiddenModulus = 1 at hcop
  simp only [axisGateFast, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne]
  refine ⟨hcop,?_⟩
  rcases residual_is_one_or_prime hpos ht with h | h
  · exact Or.inl h
  · exact Or.inr (fun hr => hh _ h hr (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))

def axisIntervalFast (check : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len+1 => (!axisGateFast (lo+len) || check (lo+len)) && axisIntervalFast check lo len

theorem axisIntervalFast_sound {check : ℕ → Bool} {lo len t : ℕ}
    (hw : axisIntervalFast check lo len = true) (hlo : lo ≤ t) (hhi : t < lo+len)
    (ha : axisGateFast t = true) : check t = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [axisIntervalFast, Bool.and_eq_true] at hw
    by_cases h : t=lo+len
    · subst t
      simpa [ha] using hw.1
    · exact ih hw.2 (by omega)

end Axis398

namespace Axis398
def mark : List ℕ → ℕ
  | [] => 0
  | a :: xs => 2^a ||| mark xs

theorem mark_bit {j : ℕ} {xs : List ℕ} (hj : j ∈ xs) :
    (mark xs).testBit j = true := by
  induction xs with
  | nil => simp at hj
  | cons a xs ih =>
    rcases List.mem_cons.mp hj with rfl | h
    · simp [mark, Nat.testBit_or, Nat.testBit_two_pow]
    · simp [mark, Nat.testBit_or, ih h]

def tile (w b : ℕ) : ℕ → ℕ
  | 0 => b
  | s+1 =>
    let z := tile w b s
    z ||| (z <<< (w * 2^s))

theorem tile_bit {w b u q : ℕ} (s : ℕ) (hu : u < w)
    (hb : b.testBit u = true) (hq : q < 2^s) :
    (tile w b s).testBit (u+w*q) = true := by
  induction s generalizing q with
  | zero =>
    have : q=0 := by simpa using hq
    simp [this, tile, hb]
  | succ s ih =>
    by_cases h : q < 2^s
    · simp [tile, Nat.testBit_or, ih h]
    · have hlt : q - 2^s < 2^s := by rw [pow_succ] at hq; omega
      have ha := ih hlt
      have hsum : u + w*q = (u+w*(q-2^s)) + w*2^s := by
        rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (by omega : 2^s ≤ q)]
      rw [tile, Nat.testBit_or, Nat.testBit_shiftLeft, hsum]
      simp [ha]

def allSet (check : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, v => v == 0
  | fuel+1, v => if v = 0 then true else
    let j := v.log2
    check j && allSet check fuel (v ^^^ 2^j)

theorem allSet_sound {check : ℕ → Bool} {v j fuel : ℕ}
    (h : allSet check fuel v = true) (hb : v.testBit j = true) : check j = true := by
  induction fuel generalizing v with
  | zero =>
    have hz : v=0 := by simpa [allSet] using h
    simp [hz] at hb
  | succ fuel ih =>
    have hn : v ≠ 0 := by intro e; simp [e] at hb
    simp only [allSet, if_neg hn, Bool.and_eq_true] at h
    by_cases hj : v.log2=j
    · simpa [hj] using h.1
    · apply ih h.2
      simp [Nat.testBit_xor, Nat.testBit_two_pow, hj, hb]
end Axis398



namespace Axis398
structure FastWheel where
 p : Nat
 bad : Nat
 lefts : Nat
 rights : Nat
 depth : Nat

def FastWheel.coeff (w : FastWheel) (right : Bool) (j : Nat) : Nat :=
 ((if right then w.rights else w.lefts) >>> (j*12)) % 4096

def FastWheel.slot (w : FastWheel) (t : Nat) (right : Bool) (j : Nat) : Nat :=
 let m:=w.p*w.p
 let c:=w.coeff right j
 let full:=2^m-1
 if c=0 then full else
   let r:=t*t*c%m
   (full ^^^ (w.bad <<< (r%w.p))) ||| 2^r

def FastWheel.side (w : FastWheel) (t : Nat) (d : Bool) : Nat → Nat
 | 0 => 2^(w.p*w.p)-1
 | j+1 => w.side t d j &&& w.slot t d (j+1)

def FastWheel.mult (w : FastWheel) : Nat :=
 let m:=w.p*w.p
 (2^(m*2^w.depth)-1)/(2^m-1)

def FastWheel.window (w : FastWheel) (t l r : Nat) : Nat :=
 (w.side t false l &&& w.side t true r) * w.mult
end Axis398

namespace Axis398
def FastWheel.wideCoeff (w : FastWheel) (d : Bool) (j : Nat) : Nat :=
 ((if d then w.rights else w.lefts) >>> (j*16)) % 65536
def FastWheel.wideSkip (w : FastWheel) (a : Nat) : Nat :=
 (2^(w.p*w.p)-1) ^^^ (w.bad <<< a)
def FastWheel.wideSlot (w : FastWheel) (t : Nat) (d : Bool) (j : Nat) : Nat :=
 let m:=w.p*w.p
 let c:=w.wideCoeff d j
 if c=0 then 2^m-1 else
   let r:=t*t*c%m
   w.wideSkip (r%w.p) ||| 2^r
def FastWheel.wideSide (w : FastWheel) (t : Nat) (d : Bool) : Nat → Nat
 | 0 => 2^(w.p*w.p)-1
 | j+1 => w.wideSide t d j &&& w.wideSlot t d (j+1)
def FastWheel.wideWindow (w : FastWheel) (t l r : Nat) : Nat :=
 (w.wideSide t false l &&& w.wideSide t true r) * w.mult
def wide67 : FastWheel := ⟨67,0x40000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001000000000000000020000000000000000400000000000000008000000000000000100000000000000002000000000000000040000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001000000000000000020000000000000000400000000000000008000000000000000100000000000000002000000000000000040000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001000000000000000020000000000000000400000000000000008000000000000000100000000000000002000000000000000040000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001000000000000000020000000000000000400000000000000008000000000000000100000000000000002000000000000000040000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001000000000000000020000000000000000400000000000000008000000000000000100000000000000002000000000000000040000000000000000800000000000000010000000000000000200000000000000004000000000000000080000000000000001,0xb20c3d0a050f1b0def08ba0b5b0f600aea0c9e07b5031b010b07300de408b508440065016402810a55052d044b0f6a02160a3f108802c803210896042c0f87064208580c84077f0000,0x10d7054c0784026e039a08cf062e0229069f04eb09d40e6e107e0a5903a508d40945112410250f0807340c5c0d3e021f0f73074a01010ec10e6808f30d5d02020b47093105050a0a0000,5⟩
def wide71 : FastWheel := ⟨71,0x4000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001000000000000000002000000000000000004000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001000000000000000002000000000000000004000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001000000000000000002000000000000000004000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001000000000000000002000000000000000004000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001000000000000000002000000000000000004000000000000000008000000000000000010000000000000000020000000000000000040000000000000000080000000000000000100000000000000000200000000000000000400000000000000000800000000000000001,0xbef06a604870ecf0fe306df0e5204a11228095910860d3f080e0a1e0c5e11a501ca081a042d090e0c1508f3109f0d5b101c050b0394085a04790d8d0c87072808f2055d11e410170000,0x7c20d0b0f2a04e203ce0cd2055f0f1001890a58032b06720ba309930753020c11e70b970f840aa3079c0abe0312065603950ea6101d0b570f380624072a0c890abf0e5401cd039a0000,5⟩
def wide79 : FastWheel := ⟨79,0x40000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001000000000000000000020000000000000000000400000000000000000008000000000000000000100000000000000000002000000000000000000040000000000000000000800000000000000000010000000000000000000200000000000000000004000000000000000000080000000000000000001,0xd55082410fc12fa1824021d015f0d300a2d01860195152607cf0e82041605710e3f0c6e0249099717e702be145a032a0f9e082c041d0492176d105306db083a16790db6149110c10000,0xb0c103d07650567003d164417020b310e3416db16cc033b109209df144b12f00a220bf316180eca007a15a30407153708c31035144413cf00f4080e1186102701e80aab03d007a00000,5⟩
def wide83 : FastWheel := ⟨83,0x4000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001000000000000000000002000000000000000000004000000000000000000008000000000000000000010000000000000000000020000000000000000000040000000000000000000080000000000000000000100000000000000000000200000000000000000000400000000000000000000800000000000000000001,0x1ac61ac5146f136c09f0158b1abf19d01abc11c20e4d0ff30d400eff02391aad1aaa05681aa30df513e01a951a8f01b11a8004721a6b1a5d0cd71a351a1719ed19ae1945187315fd0000,0x230024067a077d10f9055e002a0119002d09270c9c0af60da90bea18b0003c003f158100460cf407090054005a193800691677007e008c0e1200b400d200fc013b01a4027604ec0000,5⟩
end Axis398

namespace Axis398
theorem liftSlot {p v k T c : ℕ} {a : ℤ}
    (hval : (T:ℤ)=(v:ℤ)+a*(k:ℤ))
    (hinv : a*(c:ℤ) ≡ 1 [ZMOD (p:ℤ)^2])
    (hlift : p ∣ v → p^2 ∣ v)
    (hk : k ≡ T*c [MOD p]) : k ≡ T*c [MOD p^2] := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_add_fac.mp hinv
  have hn := Int.modEq_iff_add_fac.mp (Int.natCast_modEq_iff.mpr hk)
  obtain ⟨w,hw⟩ := hn
  push_cast at hw
  have hdiv : (p:ℤ) ∣ v := by
    refine ⟨a*w + p*z*T, ?_⟩
    linear_combination a*hw - hval + T*hz
  have hdiv' : p ∣ v := by exact_mod_cast hdiv
  obtain ⟨b,hb⟩ := hlift hdiv'
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_iff_add_fac.mpr
  refine ⟨(b:ℤ)*c-z*k,?_⟩
  have hbi : (v:ℤ)=(p:ℤ)^2*b := by exact_mod_cast hb
  push_cast
  linear_combination c*hval - k*hz + c*hbi

structure Wheel where
  p : ℕ
  skip : Array ℕ
  leftInv : Array ℕ
  rightInv : Array ℕ

def Wheel.coef (w : Wheel) (right : Bool) (j : ℕ) : ℕ :=
  (if right then w.rightInv else w.leftInv).getD j 0

def signOffset (right : Bool) (j : ℕ) : ℤ :=
  if right then -(924*(j:ℤ)) else 924*(j:ℤ)

def Wheel.Valid (w : Wheel) : Prop :=
  (∀ a : Fin w.p, ∀ b : Fin (w.p^2), b.val % w.p ≠ a.val →
    (w.skip.getD a.val 0).testBit b.val = true) ∧
  ∀ d : Bool, ∀ j : Fin 37, w.coef d j=0 ∨
    signOffset d j * (w.coef d j : ℤ) ≡ 1 [ZMOD (w.p:ℤ)^2]

def Wheel.slot (w : Wheel) (t : ℕ) (right : Bool) (j : ℕ) : ℕ :=
  let c := w.coef right j
  if c=0 then 2^(w.p^2)-1 else
    let r := (t^2*c) % (w.p^2)
    w.skip.getD (r % w.p) 0 ||| 2^r

theorem Wheel.slot_bit {w : Wheel} (hw : w.Valid) (hp : 0<w.p)
    {t k j v : ℕ} {d : Bool} (hj : j<37)
    (hv : (t^2:ℕ) = (v:ℤ) + signOffset d j*k)
    (hlift : w.p ∣ v → w.p^2 ∣ v) :
    (w.slot t d j).testBit (k%(w.p^2))=true := by
  let c := w.coef d j
  let M := w.p^2
  have hm : 0<M := Nat.pow_pos hp
  have hu : k%M<M := Nat.mod_lt _ hm
  let U:=k%M
  let r:=t^2*c % M
  have hh : w.p ∣ M := ⟨w.p, by simp [M,pow_two]⟩
  by_cases hc : c=0
  · simpa [Wheel.slot,←show c=w.coef d j from rfl,hc,Nat.testBit_two_pow_sub_one,M] using hu
  · change ((if c=0 then 2^M-1 else w.skip.getD (r%w.p) 0 ||| 2^r).testBit U) = true
    rw [if_neg hc, Nat.testBit_or]
    by_cases he : U%w.p=r%w.p
    · have hsmall : k ≡ t^2*c [MOD w.p] := by
        simpa [U,r,Nat.mod_mod_of_dvd _ hh,Nat.ModEq] using he
      have hi := (hw.2 d ⟨j,hj⟩).resolve_left hc
      have hlarge := liftSlot hv hi hlift hsmall
      have hre : r=U := hlarge.symm
      simp [hre]
    · have hskip := hw.1 ⟨r%w.p,Nat.mod_lt _ hp⟩ ⟨U,hu⟩ he
      change (w.skip.getD (r%w.p) 0).testBit U = true at hskip
      rw [hskip, Bool.true_or]
end Axis398

namespace Axis398
def Wheel.side (w : Wheel) (t : ℕ) (d : Bool) : ℕ → ℕ
  | 0 => 2^(w.p^2)-1
  | j+1 => w.side t d j &&& w.slot t d (j+1)

def Wheel.window (w : Wheel) (t left right lim : ℕ) : ℕ :=
  let m:=w.p^2
  tile m (w.side t false left &&& w.side t true right) ((lim/m).log2+1)

end Axis398

namespace Axis398
def skipBase (p a : ℕ) : ℕ :=
  (tile p ((2^p-1) ^^^ 2^a) (p.log2+1)) % (2^(p^2))

theorem skipBase_bit {p u a : ℕ} (hp : 0 < p) (hu : u < p^2) (ha : u%p ≠ a) :
    (skipBase p a).testBit u=true := by
  have hb : ((2^p-1) ^^^ 2^a).testBit (u%p)=true := by
    simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow,
      Nat.mod_lt _ hp,Ne.symm ha]
  have hdiv : u/p < p := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_two] using hu)
  have ht := tile_bit (p.log2+1) (Nat.mod_lt u hp) hb
    (hdiv.trans (Nat.lt_log2_self (n:=p)))
  simpa [skipBase,Nat.testBit_mod_two_pow,hu,Nat.mod_add_div] using ht

theorem Wheel.valid_compact {w : Wheel} (hp : 0<w.p)
    (ht : ∀ a : Fin w.p, w.skip.getD a.val 0=skipBase w.p a.val)
    (hc : ∀ d : Bool, ∀ j : Fin 37, w.coef d j=0 ∨
      signOffset d j * (w.coef d j : ℤ) ≡ 1 [ZMOD (w.p:ℤ)^2]) : w.Valid := by
  refine ⟨?_,hc⟩
  intro a b h
  rw [ht]
  exact skipBase_bit hp b.isLt h
end Axis398

namespace Axis398
def wheel19 : Wheel := ⟨19,Array.ofFn (fun a : Fin 19 => ((2^(19*19)-1) ^^^ (((2^(19*19)-1)/(2^19-1)) <<< a.val))),#[0x0,0x54,0x2a,0x1c,0x15,0x59,0xe,0xc,0xbf,0xfa,0xe1,0x12f,0x7,0x3e,0x6,0x96,0x114,0x119,0x7d,0x0,0x125,0x4,0x14c,0xc0,0xb8,0x5a,0x1f,0x144,0x3,0x153,0x4b,0x1a,0x8a,0x65,0x141,0xdb,0xf3],#[0x0,0x115,0x13f,0x14d,0x154,0x110,0x15b,0x15d,0xaa,0x6f,0x88,0x3a,0x162,0x12b,0x163,0xd3,0x55,0x50,0xec,0x0,0x44,0x165,0x1d,0xa9,0xb1,0x10f,0x14a,0x25,0x166,0x16,0x11e,0x14f,0xdf,0x104,0x28,0x8e,0x76]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid19 : wheel19.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
def wheel23 : Wheel := ⟨23,Array.ofFn (fun a : Fin 23 => ((2^(23*23)-1) ^^^ (((2^(23*23)-1)/(2^23-1)) <<< a.val))),#[0x0,0x4b,0x12e,0x19,0x97,0xf,0x115,0x139,0x154,0x169,0x110,0x67,0x193,0x174,0x1a5,0x5,0xaa,0xa0,0x1bd,0xab,0x88,0x1c9,0x13c,0x0,0x1d2,0x3,0xba,0x1d9,0x1db,0xb9,0x10b,0x9c,0x55,0x183,0x50,0x17c,0x1e7],#[0x0,0x1c6,0xe3,0x1f8,0x17a,0x202,0xfc,0xd8,0xbd,0xa8,0x101,0x1aa,0x7e,0x9d,0x6c,0x20c,0x167,0x171,0x54,0x166,0x189,0x48,0xd5,0x0,0x3f,0x20e,0x157,0x38,0x36,0x158,0x106,0x175,0x1bc,0x8e,0x1c1,0x95,0x2a]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid23 : wheel23.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
def wheel31 : Wheel := ⟨31,Array.ofFn (fun a : Fin 31 => ((2^(31*31)-1) ^^^ (((2^(31*31)-1)/(2^31-1)) <<< a.val))),#[0x0,0x3a7,0x3b4,0x278,0x1da,0xbb,0x13c,0x334,0xed,0x213,0x23e,0x55,0x9e,0x3bf,0x19a,0x2bf,0x257,0x37,0x2ea,0x22b,0x11f,0x392,0x20b,0xa6,0x4f,0x266,0x3c0,0xb1,0xcd,0x2b7,0x340,0x0,0x30c,0x29d,0x1fc,0xa4,0x175],#[0x0,0x1a,0xd,0x149,0x1e7,0x306,0x285,0x8d,0x2d4,0x1ae,0x183,0x36c,0x323,0x2,0x227,0x102,0x16a,0x38a,0xd7,0x196,0x2a2,0x2f,0x1b6,0x31b,0x372,0x15b,0x1,0x310,0x2f4,0x10a,0x81,0x0,0xb5,0x124,0x1c5,0x31d,0x24c]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid31 : wheel31.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
def wheel43 : Wheel := ⟨43,Array.ofFn (fun a : Fin 43 => ((2^(43*43)-1) ^^^ (((2^(43*43)-1)/(2^43-1)) <<< a.val))),#[0x0,0x737,0x738,0x4d0,0x39c,0x455,0x268,0x210,0x1ce,0x403,0x5c7,0x150,0x134,0x2c7,0x108,0x3da,0xe7,0x366,0x59e,0x4f1,0x680,0xb0,0xa8,0x415,0x9a,0x6a5,0x500,0x627,0x84,0x1fe,0x1ed,0x686,0x410,0x70,0x1b3,0x4bf,0x2cf],#[0x0,0x2,0x1,0x269,0x39d,0x2e4,0x4d1,0x529,0x56b,0x336,0x172,0x5e9,0x605,0x472,0x631,0x35f,0x652,0x3d3,0x19b,0x248,0xb9,0x689,0x691,0x324,0x69f,0x94,0x239,0x112,0x6b5,0x53b,0x54c,0xb3,0x329,0x6c9,0x586,0x27a,0x46a]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid43 : wheel43.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
def wheel47 : Wheel := ⟨47,Array.ofFn (fun a : Fin 47 => ((2^(47*47)-1) ^^^ (((2^(47*47)-1)/(2^47-1)) <<< a.val))),#[0x0,0x202,0x101,0x66c,0x4d1,0x74e,0x336,0x185,0x6b9,0x224,0x3a7,0x352,0x19b,0x4cd,0x513,0x830,0x7ad,0x226,0x112,0x6eb,0x624,0x362,0x1a9,0x5b7,0x51e,0x176,0x6b7,0x397,0x6da,0x5b9,0x418,0x5e9,0x827,0x6dc,0x113,0x735,0x89],#[0x0,0x69f,0x7a0,0x235,0x3d0,0x153,0x56b,0x71c,0x1e8,0x67d,0x4fa,0x54f,0x706,0x3d4,0x38e,0x71,0xf4,0x67b,0x78f,0x1b6,0x27d,0x53f,0x6f8,0x2ea,0x383,0x72b,0x1ea,0x50a,0x1c7,0x2e8,0x489,0x2b8,0x7a,0x1c5,0x78e,0x16c,0x818]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid47 : wheel47.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
def wheel59 : Wheel := ⟨59,Array.ofFn (fun a : Fin 59 => ((2^(59*59)-1) ^^^ (((2^(59*59)-1)/(2^59-1)) <<< a.val))),#[0x0,0x849,0xaf1,0x2c3,0xc45,0xc89,0x82e,0x12f,0xcef,0x574,0xd11,0x968,0x417,0x5de,0x764,0x8b6,0xd44,0xd49,0x2ba,0xbe3,0xd55,0x65,0x4b4,0x517,0x8d8,0x53a,0x2ef,0xae2,0x3b2,0xc02,0x45b,0x125,0x6a2,0x7ab,0xd71,0x5ad,0x15d],#[0x0,0x550,0x2a8,0xad6,0x154,0x110,0x56b,0xc6a,0xaa,0x825,0x88,0x431,0x982,0x7bb,0x635,0x4e3,0x55,0x50,0xadf,0x1b6,0x44,0xd34,0x8e5,0x882,0x4c1,0x85f,0xaaa,0x2b7,0x9e7,0x197,0x93e,0xc74,0x6f7,0x5ee,0x28,0x7ec,0xc3c]⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem valid59 : wheel59.Valid := by
  apply Wheel.valid_compact (by decide) <;>
  decide +kernel
end Axis398

namespace Axis398
def axisLimit (t l r : Nat) : Nat :=
  let maxk:=112966
  let a:=t*t
  min (if l=0 then maxk else a/(924*l)) (if r=0 then maxk else (3131438992-a)/(924*r))

def maskGroup (t b : Nat) : Nat :=
  let l:=5*b
  let r:=30-(l+4)
  let lim:=axisLimit t l r
  let capmask:= ((2^(lim+1)-1) ^^^ 1)
  capmask &&& wheel19.window t l r lim &&& wheel23.window t l r lim &&&
    wheel31.window t l r lim &&& wheel43.window t l r lim &&&
    wheel47.window t l r lim &&& wheel59.window t l r lim

def axisMask (t : Nat) : Nat :=
  (List.range 7).foldl (fun acc b => acc ||| maskGroup t b) 0
end Axis398

namespace Axis398
def fast19 : FastWheel := ⟨19,0x40000800010000200004000080001000020000400008000100002000040000800010000200004000080001,0xf30db14106508a01a04b15300314401f05a0b80c014c00412500007d11911409600603e00712f0e10fa0bf00c00e05901501c02a054000,0x7608e0281040df14f11e01616602514a10f0b10a901d1650440000ec0500550d316312b16203a08806f0aa15d15b11015414d13f115000,9⟩
def fast23 : FastWheel := ⟨23,0x4000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001,0x1e717c05018305509c10b0b91db1d90ba0031d200013c1c90880ab1bd0a00aa0051a517419306711016915413911500f09701912e04b000,0x2a0951c108e1bc17510615803603815720e03f0000d504818916605417116720c06c09d07e1aa1010a80bd0d80fc20217a1f80e31c6000,8⟩
def fast31 : FastWheel := ⟨31,0x40000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001,0x1750a41fc29d30c0003402b70cd0b13c026604f0a620b39211f22b2ea0372572bf19a3bf09e05523e2130ed33413c0bb1da2783b43a7000,0x24c31d1c51240b500008110a2f431000115b37231b1b602f2a21960d738a16a10222700232336c1831ae2d408d2853061e714900d01a000,8⟩
def fast43 : FastWheel := ⟨43,0x40000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001000000000020000000000400000000008000000000100000000002000000000040000000000800000000010000000000200000000004000000000080000000001,0x2cf4bf1b30704106861ed1fe0846275006a509a4150a80b06804f159e3660e73da1082c71341505c74031ce21026845539c4d0738737000,0x46a27a5866c93290b354c53b6b511223909469f3246916890b924819b3d365235f6314726055e917233656b5294d12e439d269001002000,7⟩
def fast47 : FastWheel := ⟨47,0x4000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001000000000002000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001000000000002000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001000000000002000000000004000000000008000000000010000000000020000000000040000000000080000000000100000000000200000000000400000000000800000000001,0x897351136dc8275e94185b96da3976b717651e5b71a93626246eb1122267ad8305134cd19b3523a72246b918533674e4d166c101202000,0x81816c78e1c507a2b84892e81c750a1ea72b3832ea6f853f27d1b678f67b0f407138e3d470654f4fa67d1e871c56b1533d02357a069f000,6⟩
def fast59 : FastWheel := ⟨59,0x4000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001000000000000002000000000000004000000000000008000000000000010000000000000020000000000000040000000000000080000000000000100000000000000200000000000000400000000000000800000000000001,0x15d5add717ab6a212545bc023b2ae22ef53a8d85174b4065d55be32bad49d448b67645de417968d11574cef12f82ec89c452c3af1849000,0xc3c7ec0285ee6f7c7493e1979e72b7aaa85f4c18828e5d340441b6adf0500554e36357bb9824310888250aac6a56b110154ad62a8550000,6⟩
end Axis398

namespace Axis398
def fastGroup (t b : Nat) : Nat :=
  let l:=5*b
  let r:=30-(l+4)
  let lim:=axisLimit t l r
  let capmask:= ((2^(lim+1)-1) ^^^ 1)
  capmask &&& fast19.window t l r &&& fast23.window t l r &&&
    fast31.window t l r &&& fast43.window t l r &&&
    fast47.window t l r &&& fast59.window t l r

def fastMask (t : Nat) : Nat :=
  (List.range 7).foldl (fun acc b => acc ||| fastGroup t b) 0
end Axis398

namespace Axis398
abbrev Inert := {p : ℕ // p.Prime ∧ p % 4 = 3}
end Axis398





namespace Axis398
def strongGroup (t b : Nat) : Nat :=
  let l:=5*b
  let r:=30-(l+4)
  fastGroup t b &&& wide67.wideWindow t l r &&& wide71.wideWindow t l r &&&
    wide79.wideWindow t l r &&& wide83.wideWindow t l r
def strongMask (t : Nat) : Nat :=
  (List.range 7).foldl (fun acc b => acc ||| strongGroup t b) 0
end Axis398

namespace Axis398
def stripe (p : Nat) : Nat := (2^(p*8192)-1)/(2^p-1)
def axisGuard (p t l r bits : Nat) : Nat :=
 if t%p=0 ∧ p ≤ max l r then bits &&& stripe p else bits
def guardedGroup (t b : Nat) : Nat :=
 let l:=5*b
 let r:=30-(l+4)
 axisGuard 23 t l r (axisGuard 19 t l r (strongGroup t b))
def guardedMask (t : Nat) : Nat :=
 (List.range 7).foldl (fun acc b => acc ||| guardedGroup t b) 0
end Axis398

namespace Axis398.HintData
def hintRules : Array (Inert × Nat) := #[
  (⟨19,by decide +kernel⟩,0x1209060e0f03080702110c0b1004050d0a0100),
  (⟨23,by decide +kernel⟩,0x160b0f1109130d14051002150712030a040e06080c0100),
  (⟨31,by decide +kernel⟩,0x1e0f0a170605161b18030e12130b021d140c0d111c0704091a190815100100),
  (⟨43,by decide +kernel⟩,0x2a150e2011070610131e271921031408051f090f02291c220c262317280a12040d181b25241a0b1d160100),
  (⟨47,by decide +kernel⟩,0x2e171f231c2714291a0e112b120a192c0b0d2a072620022d0f09280522240316251d041e2115061b08130c10180100),
  (⟨59,by decide +kernel⟩,0x3a1d272c2f312a160d3510360915370b34241f380e08291b2122182802391323191a2012332d031c170730042632052b062e25110a0c0f141e0100),
  (⟨67,by decide +kernel⟩,0x42211632280b131934140627242b3a2e3f1a070a3303203508123e371e1d361702412c0d26250c05313b0e234010393c29041509181f1c3d2f0f2a30381b112d220100),
  (⟨71,by decide +kernel⟩,0x46232f350e3b0a3e3f073a413c05341f194338271b1d2544111e1526161a10332b300245171c14372d312132293603222a2c200f042e2813420b060d4008093d0c391218240100),
  (⟨79,by decide +kernel⟩,0x4e271a3b3f0d2d4523472b2e063e154a4139364b0f3d18173c03261f31321c2543480944201b024d342f0b46070c2a331d1e30294c13383712400419160e053a11492124082c0a2242101435280100),
  (⟨83,by decide +kernel⟩,0x5229373e2145471f2e3a0f4c334d0b392717301d4f31122649432b50142f0846053d40354a18113802511b423b091e13164e0d4b243f0328100a2d41220436233c2c1a48062007441925340c0e32151c2a0100),
  (⟨103,by decide +kernel⟩,0x6633224d29112c5a50481c3c5f16302d06284124310e5e1e46633d0b47185d4a4e03321440544212054c5b07102f2e0f15230265445258393857600c1b6255251327533564191d0a4f205c2a04214909593643263f613a3751082b4b1f170d3b563e1a45340100),
  (⟨107,by decide +kernel⟩,0x6a35475040593d285f2044624a5439142c652d1038225d314d25672a3b52450a5e1637681a4c60083c1c66111364424e185c5648026923150f531d2907585a054f2f630b1f510334550d612619304104461e3a0e49335b3e063f5732172109274b0c432e122b1b24360100),
  (⟨127,by decide +kernel⟩,0x7e3f2a5f4c15126f0e26174a27096e7770071413064b0b2542532f442337567b32381d43180a0d4960033e654f451b5239217a6973571e223151635b662b027d5419241c2e4e5d61280c16055e462d643a301a417c1f367275673c62474d0429485c3b502c3d5a7434796c6b780f0811765835685971106d6a332055400100),
  (⟨131,by decide +kernel⟩,0x824157621a6d38311d0d77780a1c605a4d503e486a7d4a3c6e05610e0930262d7f6874282e1f2f24733543802025271e083771442a7232076c466f1849134f5802812b34703a6b143d177c5111593f124c7b655c5e6303404e105f5464555b0f1b04565d537a75227e15473906193b453336292367790b0c7666524b1669212c420100),
  (⟨139,by decide +kernel⟩,0x8a452e686f1777346c7d65512081251a313675845678066e321024867358820d505e871b0f8039423d2b2a3c6903443711196d0876123043277f6a2c29414b4c3e28382f02895c53634d3f404a625f210c64485b7915831e727a544788224f61604e49520b7c70042d3b7e09331805677b591d8513350716555a71660a6b3a260e1f5714741c235d460100),
  (⟨151,by decide +kernel⟩,0x964b32711e192b84430f60583a610a42476d8f537330692c061d7b7c1a057021206f4582669378755185071868806a1672034a5a5e898c3e620d574e63388b5c48100983236e11415b330295643c56862974148e874f3b0c5f3449408a35590b0e393d4d9425812d172f7f901246221f0431155228777627927d1b1c7a916b2e672444082a50558d365d3f378854136c7e7926654c0100),
  (⟨163,by decide +kernel⟩,0xa251367a411b5d3d12724a5f19804c7073093c391f2555810d5e0640762615384f8b9556161e756e9f614864867c34929958932f7b035020143b3a13085c771c05795a97899c652b600b710f7f8c213702a16c82172494329843783e071a0c492a9e872c479b9069688f8353a02874104b0a116f271d3f5b4204352e858d4d0e18546b8e7d2d639d4596224e7e846a679a303357238a4459319166468862296d520100),
  (⟨167,by decide +kernel⟩,0xa6536f7d648b8f9225325b994d9b59496c667b199f811da0147a44a11780467856363e330991896039a342948d6287505c0a243d3f2255a4295f96403423353c952ba21b791f7f6d1058769c0d985d30867002a53721774a0f9a0b314f973a28882e8c057c126b7284736711487e035285686a839d4b5720451a1365046e471e169e746971512f61279006632d93078a26088e2c413b5e4e0c5a0e4c758215181c432a38540100),
  (⟨179,by decide +kernel⟩,0xb25977868f9533439fa141a43773a77b15a971aa117a46528875359325ad7f978d642eae1d924e5530629a3daf236329544407941b740da39d6c5bb02c997da50ba00832531779574c6869495627918489184531284d487802b13b6b668b826e9b2a2f228c5d6a4a4b675c3a9c6081ab13a80e361a870358471610a63f981fac6f5f8a509004761951835e65219605854f261c34068e207e3e2b616d39a209420a9e380c407c0f72121470801e242d3c5a0100),
  (⟨191,by decide +kernel⟩,0xbe5f7f8f269f6da76a1334af2c968cb392350a69641a53b75416634b4f469ab951493c7aa0058e94b132970dae8941bb982ab00b12917d8543877b23484d61bc2f8839849b1e4e3d22501c623e471d4a21b81719b6ab5a666757aaa4738002bd3f4c1b15685859651409a6a8079e75a278815da36f9d8271a1243b863790035e72779c44387c3a422eadb40f9527047e3611b2288d0e2b31ba1f4583766e06257970745ca96b086ca55b56b58a2d0c332993108bac55185220993040600100),
  (⟨199,by decide +kernel⟩,0xc66342959f218eae16b3127499473557750bb2bdb409ad3abfb08c87307e4d8f069e6c692b5933c2a55a256854ba7f1d86c327580f467ba7c018ac3f898a3cab9603624f7c360e98a97982901f7d446171b6bb2d67761034262aa45d5ca39b72504302c58477552c246b6a239da193b751609a0c115666834aa837454e1e2fb9914b7865c4311c8b3d3e881baf07204c81b86fa00441aa480d735fa26d2205946e9c5e5b29c1387a4997403b17088d1abe130a15bc527092802e53b514b11939a6283285640100),
  (⟨211,by decide +kernel⟩,0xd269469e2a231e4fa415737b920f0e913e526f740aa337a787497d71500722b2b31f062939a1773a24059dbb4b85cabd9bad5b8ecfa817a22528766d53119059c6c394799f03687e1a862dba89a5081d70123d6c8bb861c7408f33ac9865bfc857b782c05e977f4702d18c543c7513511c7c0b146e3b27a044930c721b486796c163b6cb2e4a19a64db9556bd0345a3f100d7a43c280665dabae31bc2b044578263816094e881836ceaf995c329aaacdb42021b1cc8362568a4c2c9c30c95f64819542c5c4415860be2f84b5b0a9358d6a0100)]
private def hintRow0 : List (Nat × Nat) := [(127,0x500001006008020),(2413,0x2),(2921,0x40),(3937,0x28341c00580602014028220183ff000802012028020000e0700a0),(5461,0x4200042703ff10040)]
private def hintRow1 : List (Nat × Nat) := [(1,0x140),(2033,0x0),(2287,0x81e010040)]
private def hintRow2 : List (Nat × Nat) := [(383,0x40),(1399,0x421804038040),(1907,0x405804010000),(4447,0x26)]
private def hintRow3 : List (Nat × Nat) := [(1019,0x1004000040),(1273,0x40),(2543,0x40),(3559,0x401004030160),(5591,0x4008000)]
private def hintRow4 : List (Nat × Nat) := [(131,0x40),(1909,0x20),(2671,0x10000100001004020000),(4703,0x1004108000)]
private def hintRow5 : List (Nat × Nat) := [(1783,0x1004010040),(3053,0x100401002020040000401004000000),(3307,0x0),(4577,0x421082008040),(4831,0xa0200001004010040)]
private def hintRow6 : List (Nat × Nat) := [(2927,0x804010040),(3943,0x3ff10020),(4451,0x10140)]
private def hintRow7 : List (Nat × Nat) := [(1531,0x585e010040),(2039,0x20),(5087,0x16000220600201004078160)]
private def hintRow8 : List (Nat × Nat) := [(643,0x80),(1151,0x260)]
private def hintRow9 : List (Nat × Nat) := [(263,0x100401002010060),(1279,0x2a0580c010140100a0),(1787,0x4000040),(2803,0x40),(4327,0x1006008080),(5851,0x5898010000)]
private def hintRow10 : List (Nat × Nat) := [(2423,0x100e0),(3947,0x140),(5471,0x5004010040)]
private def hintRow11 : List (Nat × Nat) := [(2551,0x18000),(4583,0x421004010040)]
private def hintRow12 : List (Nat × Nat) := [(139,0x10040),(647,0x4090040),(3187,0x1004010040)]
private def hintRow13 : List (Nat × Nat) := [(1283,0x4010040),(3569,0x2a3826010040101605804068040),(3823,0x40100400002010000),(5347,0x4258c40)]
private def hintRow14 : List (Nat × Nat) := [(4967,0x1008010040),(5221,0x4210020)]
private def hintRow15 : List (Nat × Nat) := [(523,0x20080),(1031,0x58020),(3317,0x181a400060200e050080700a0300a050140),(3571,0x4210060),(4079,0x3004008100),(4841,0xc338060)]
private def hintRow16 : List (Nat × Nat) := [(1667,0x20),(2683,0x10440280801004010040),(3191,0x2804010040),(3953,0x102001004058040081c008020)]
private def hintRow17 : List (Nat × Nat) := [(271,0x80),(1541,0x20),(3319,0x4000000),(5351,0x108422804048020)]
private def hintRow18 : List (Nat × Nat) := [(907,0x10000),(3193,0x20600e060060801602000048080001e0),(4463,0x1088010040)]
private def hintRow19 : List (Nat × Nat) := [(1543,0x2010000),(3067,0x80),(4591,0x5004008000),(5099,0x40)]
private def hintRow20 : List (Nat × Nat) := [(1163,0x2008140),(2179,0x40),(2687,0x100),(4211,0x0),(5227,0x421082008060)]
private def hintRow21 : List (Nat × Nat) := [(1291,0x40),(3323,0x402010010040),(4339,0x10000),(5609,0x2010840)]
private def hintRow22 : List (Nat × Nat) := [(911,0x20040),(3197,0x59c00),(5483,0x5004008000)]
private def hintRow23 : List (Nat × Nat) := []
private def hintRow24 : List (Nat × Nat) := [(151,0x4010040),(659,0x20101801008008040),(4723,0x40100c0),(5231,0x10840)]
private def hintRow25 : List (Nat × Nat) := [(787,0x22010060),(2311,0x40),(2819,0x40180401014010040),(5867,0x58464100c0)]
private def hintRow26 : List (Nat × Nat) := [(1423,0x40),(1931,0x10020000403002010100)]
private def hintRow27 : List (Nat × Nat) := [(3583,0x41108e1),(4091,0x50040),(5107,0x10820)]
private def hintRow28 : List (Nat × Nat) := [(1171,0x10040),(3203,0x10040),(4219,0x3804010040),(5743,0x2008020)]
private def hintRow29 : List (Nat × Nat) := [(283,0x10040),(3331,0x10040),(4601,0x100404804000040)]
private def hintRow30 : List (Nat × Nat) := [(919,0x8140100400804018040),(1427,0x14010040),(3713,0x10040580600002028000),(3967,0x2010040)]
private def hintRow31 : List (Nat × Nat) := [(31,0x200801800018060ffc80083ff503ff180e0180607006058080),(2063,0x20),(3079,0x4010000),(3841,0x8000),(4603,0x108401004000040)]
private def hintRow32 : List (Nat × Nat) := [(2699,0x100c0)]
private def hintRow33 : List (Nat × Nat) := [(1303,0x20),(1811,0x18020),(2573,0x22d81180200014018060081802806060080180c0580001800058000)]
private def hintRow34 : List (Nat × Nat) := [(2447,0x10020),(3463,0x401000000040),(4987,0x401004010040)]
private def hintRow35 : List (Nat × Nat) := [(1051,0x1004010040),(1559,0x804028040),(3083,0x10040),(3337,0x108401004000040680a000060),(4099,0x10000),(5623,0x421004010040)]
private def hintRow36 : List (Nat × Nat) := [(163,0x8220),(2449,0x18050240600c04818028080281c07014050060000c018060381a0),(3719,0x10080),(5497,0x2210426)]
private def hintRow37 : List (Nat × Nat) := [(1307,0x10040),(3847,0x422802010000),(5879,0x4210840100a0)]
private def hintRow38 : List (Nat × Nat) := [(419,0x4000040),(3467,0x1000008040),(4483,0x4228040)]
private def hintRow39 : List (Nat × Nat) := [(547,0x806000160),(2579,0x102a0),(5119,0x41)]
private def hintRow40 : List (Nat × Nat) := [(167,0x160),(2707,0x2804010040),(4231,0x28040)]
private def hintRow41 : List (Nat × Nat) := [(3343,0x10040),(3851,0x10800)]
private def hintRow42 : List (Nat × Nat) := [(1439,0x58040),(2201,0x18080281400008000060180a00014050180ffc80),(5503,0x4060060)]
private def hintRow43 : List (Nat × Nat) := [(43,0x10040),(1567,0x18000),(5377,0x20)]
private def hintRow44 : List (Nat × Nat) := [(1187,0x10040),(2203,0x10000781c0),(2711,0x100401008010000),(3473,0x10020),(3727,0x4010040),(4489,0xffc4010040),(4997,0x1084220c00)]
private def hintRow45 : List (Nat × Nat) := [(1823,0x16010040),(2077,0x24d7000008000400e0280608014018080400600800008080401602818008180),(3347,0x1000108040101a0),(4363,0x1084258040),(4871,0x181a0000e0),(5633,0x10bff08120)]
private def hintRow46 : List (Nat × Nat) := [(1951,0x4210040),(2459,0x2050020),(4237,0x800),(4999,0x4228c427044000060),(5507,0x40)]
private def hintRow47 : List (Nat × Nat) := [(47,0x40),(1063,0x8040),(1571,0x0)]
private def hintRow48 : List (Nat × Nat) := [(683,0x4010060),(1699,0x601802010040),(2207,0x10040),(2461,0x40)]
private def hintRow49 : List (Nat × Nat) := [(811,0x1004010040),(1319,0x20),(2843,0x100e0),(5129,0x601804209822)]
private def hintRow50 : List (Nat × Nat) := [(431,0x4000180),(1447,0x160),(2209,0x1004010240),(2971,0x40103ff),(5003,0x4010020)]
private def hintRow51 : List (Nat × Nat) := [(1829,0x3818058080580e0800809008000240380c070140503ff),(2083,0x6804018000),(2591,0x10840),(3607,0x1004008040),(5639,0x1084220040)]
private def hintRow52 : List (Nat × Nat) := [(179,0x10040),(2719,0x40),(3481,0x1002010040),(4243,0x10040)]
private def hintRow53 : List (Nat × Nat) := [(307,0x160100a010040),(1577,0x160),(1831,0xffc40),(2339,0x401008010020),(3863,0x4018140),(4117,0x10820),(5387,0x40)]
private def hintRow54 : List (Nat × Nat) := [(2467,0x40)]
private def hintRow55 : List (Nat × Nat) := [(563,0x2000100),(817,0x2),(1579,0x1006010000)]
private def hintRow56 : List (Nat × Nat) := [(691,0x40),(3739,0x1002010000)]
private def hintRow57 : List (Nat × Nat) := [(311,0x4000020),(1327,0x6000060),(2851,0x1004010040),(3359,0x40)]
private def hintRow58 : List (Nat × Nat) := [(439,0xa0),(947,0x40),(4757,0x4010080),(5011,0x60),(5519,0x144200020),(5773,0x6608020)]
private def hintRow59 : List (Nat × Nat) := [(59,0x7004010180),(1583,0x804010040),(5647,0x30040)]
private def hintRow60 : List (Nat × Nat) := [(1457,0x6840001e2060000080a0183ff380e018160303ff380009000000100181606014050160)]
private def hintRow61 : List (Nat × Nat) := [(823,0x100103ff),(2347,0x10080)]
private def hintRow62 : List (Nat × Nat) := [(443,0x4000020),(1459,0x1004000040),(3491,0x1002010040),(4507,0x4118040181601806010020)]
private def hintRow63 : List (Nat × Nat) := [(571,0x6010040),(1333,0x20480a00814088140ffde028080501405802068200203ff48020501004016028120000a04008080020),(4127,0x680e0),(5651,0x4000040)]
private def hintRow64 : List (Nat × Nat) := [(191,0x1004008080),(2731,0x421004010020),(5779,0x4210040)]
private def hintRow65 : List (Nat × Nat) := [(827,0x40),(2351,0x10040)]
private def hintRow66 : List (Nat × Nat) := [(4003,0x10040),(5527,0x1e0)]
private def hintRow67 : List (Nat × Nat) := [(67,0x180e010060),(2099,0x1004010040),(3623,0x10040),(4639,0x421004010040),(5147,0xc4010080100401018010160)]
private def hintRow68 : List (Nat × Nat) := [(4259,0x100a01004010040),(5783,0x194401004000040)]
private def hintRow69 : List (Nat × Nat) := [(1847,0x4010160),(3371,0x4008040),(5149,0x10820)]
private def hintRow70 : List (Nat × Nat) := [(3499,0x1004200040),(4007,0x41108401000008000),(4769,0x10842),(5531,0x2300000)]
private def hintRow71 : List (Nat × Nat) := [(71,0x1004000000),(1087,0x100200004010040),(1849,0x1601002010040),(3119,0x0),(4643,0x400804010000),(4897,0x401014058000701a010060),(5659,0x14020040)]
private def hintRow72 : List (Nat × Nat) := [(199,0x40),(961,0x280c04000018080501a0),(1723,0x2010020),(4009,0x40),(5279,0x40)]
private def hintRow73 : List (Nat × Nat) := [(4391,0xa0),(5407,0x120180c0)]
private def hintRow74 : List (Nat × Nat) := [(1471,0x1006000040),(1979,0x1004010180)]
private def hintRow75 : List (Nat × Nat) := [(1091,0x40),(2869,0x60),(3631,0x140),(4139,0x1e0080800804010140),(4393,0x2210020)]
private def hintRow76 : List (Nat × Nat) := [(3251,0x10080),(5029,0x40100009804000020),(5791,0x4210040)]
private def hintRow77 : List (Nat × Nat) := [(331,0x4068040),(839,0x401018010060),(4903,0x4110040)]
private def hintRow78 : List (Nat × Nat) := [(713,0x0),(967,0x18040100400004010000),(4523,0x28ca0)]
private def hintRow79 : List (Nat × Nat) := [(79,0x401002010040),(587,0x10040),(1349,0x40),(2111,0x1004010020),(4651,0x807000000260)]
private def hintRow80 : List (Nat × Nat) := [(1223,0x1a0),(2239,0x4050040),(4271,0x140)]
private def hintRow81 : List (Nat × Nat) := []
private def hintRow82 : List (Nat × Nat) := [(463,0x28000),(971,0x40),(1987,0x8040),(3511,0x40),(4019,0x10000)]
private def hintRow83 : List (Nat × Nat) := [(83,0x14008040),(1607,0x10040)]
private def hintRow84 : List (Nat × Nat) := [(211,0x4018040),(719,0x1806078040),(2243,0x40),(3259,0x40),(3767,0x583ff003ff10040),(4783,0x842)]
private def hintRow85 : List (Nat × Nat) := [(2371,0x18010040),(2879,0x10140),(5419,0x10820)]
private def hintRow86 : List (Nat × Nat) := [(467,0xa010000),(1483,0x22000040100c0),(5039,0x40),(5293,0x401002018040)]
private def hintRow87 : List (Nat × Nat) := [(1103,0x10040),(1357,0x40),(2881,0x208960202a01002040040001401010020160),(3643,0x200804010040),(5167,0x10020)]
private def hintRow88 : List (Nat × Nat) := [(1231,0x401802010080),(4787,0x40680005800020000),(5041,0x14010040),(5549,0x20d656006020280401c0180c058000)]
private def hintRow89 : List (Nat × Nat) := [(1867,0x28040),(3391,0x100),(4661,0x1096010040)]
private def hintRow90 : List (Nat × Nat) := [(1487,0x40),(2503,0x20000101a0),(4027,0x10140)]
private def hintRow91 : List (Nat × Nat) := [(599,0x10140),(3901,0x20806010020),(4663,0x2018040),(5171,0x1004010060)]
private def hintRow92 : List (Nat × Nat) := [(727,0x10040),(2251,0x0),(3013,0x22c83),(4283,0x4260020),(5807,0x5044050000)]
private def hintRow93 : List (Nat × Nat) := [(347,0x10000),(1871,0x60c4010040),(2887,0x40),(4919,0x40)]
private def hintRow94 : List (Nat × Nat) := [(983,0x1030004020040),(1999,0x40)]
private def hintRow95 : List (Nat × Nat) := [(1619,0x4010040),(3397,0x1004020020100401004010000),(4159,0x40),(5683,0x401088010020)]
private def hintRow96 : List (Nat × Nat) := [(223,0x401800010040),(1747,0x60),(3271,0x6010080),(3779,0x2000010040),(5303,0x10060)]
private def hintRow97 : List (Nat × Nat) := [(859,0x4018060),(1367,0x40),(2383,0x810040300a040040),(3907,0x80020),(5177,0xc32800008000000e06014000000080a050080),(5431,0x4210040)]
private def hintRow98 : List (Nat × Nat) := [(479,0x8060103ff),(2003,0x1002010040),(3019,0x281a0),(3527,0x980a010060),(5051,0x26100201804010020)]
private def hintRow99 : List (Nat × Nat) := [(607,0x2006010020),(2131,0x804010040),(3401,0x22),(5179,0x10040)]
private def hintRow100 : List (Nat × Nat) := [(227,0x1000010020),(2767,0x5804050000),(4799,0x40103ff),(5053,0x16102c6000103080a018180181a020020),(5561,0x10040100401004060040)]
private def hintRow101 : List (Nat × Nat) := [(863,0x4010040),(1879,0xffc4020040),(3149,0x604804010060000201000010240),(3911,0xa004000000)]
private def hintRow102 : List (Nat × Nat) := [(991,0x10080),(1499,0x1004010080),(3023,0x500e0),(4547,0x6004010040),(5563,0x108001000010040)]
private def hintRow103 : List (Nat × Nat) := [(103,0x401804058040),(1627,0x10040),(3659,0x8020)]
private def hintRow104 : List (Nat × Nat) := [(739,0x10020)]
private def hintRow105 : List (Nat × Nat) := [(359,0x8000),(1121,0x40),(3407,0x4150220),(4423,0x0),(4931,0x100400002010040)]
private def hintRow106 : List (Nat × Nat) := [(487,0x1804010080),(2011,0x0),(2773,0x405000060040081401804018040),(5059,0x40)]
private def hintRow107 : List (Nat × Nat) := [(107,0x2010040),(1123,0x4010040),(2647,0x40),(4679,0x40)]
private def hintRow108 : List (Nat × Nat) := [(743,0x40),(1759,0x20),(2267,0x40)]
private def hintRow109 : List (Nat × Nat) := [(2903,0x41100401004010020),(3919,0x401002010040),(4681,0x1805188070160200805806020060),(5443,0x304e008180)]
private def hintRow110 : List (Nat × Nat) := [(491,0x40),(3539,0x20001c0)]
private def hintRow111 : List (Nat × Nat) := [(619,0x806010060),(2143,0x1024010000),(4429,0x401004028000ffc00683ff)]
private def hintRow112 : List (Nat × Nat) := [(239,0x40180c0),(5827,0x511a700060)]
private def hintRow113 : List (Nat × Nat) := [(2399,0x10040),(3923,0x1086010040)]
private def hintRow114 : List (Nat × Nat) := [(1511,0x1031002058040),(4051,0x4000060)]
private def hintRow115 : List (Nat × Nat) := [(3163,0x8018040),(3671,0x40680c0)]
private def hintRow116 : List (Nat × Nat) := [(751,0x20040),(1259,0x40),(2021,0x100200802010040100401012010040102008004028040),(5323,0x4010040)]
private def hintRow117 : List (Nat × Nat) := [(4943,0x68040)]
private def hintRow118 : List (Nat × Nat) := [(499,0x14000040),(2531,0x40),(3547,0x10000),(4309,0x6068c005806018000080001806030160ffc0060020),(5833,0x822)]
private def hintRow119 : List (Nat × Nat) := [(2659,0x4010040),(3167,0x42088c0),(4691,0x8020)]
private def hintRow120 : List (Nat × Nat) := [(3803,0x2010040)]
private def hintRow121 : List (Nat × Nat) := [(883,0xa008020),(3931,0x10880)]
private def hintRow122 : List (Nat × Nat) := [(503,0x4018020),(2027,0x6000000),(4567,0x1004018040)]
private def hintRow123 : List (Nat × Nat) := [(631,0x20020),(2663,0x10900),(5711,0x821804010080)]
private def hintRow124 : List (Nat × Nat) := [(251,0x10040),(2537,0x1004010020101406000010000080401004010020),(2791,0x5004000080),(3299,0x2010020),(4061,0x1fff02ce06008050220203ff18140),(5839,0x40)]
private def hintRow125 : List (Nat × Nat) := [(379,0x4010000),(887,0x1602006010040),(2411,0x4010040),(3173,0x20),(4189,0x8401000000040100401004010040),(4951,0x1e0)]
private def hintRow126 : List (Nat × Nat) := [(1523,0x400004010020),(2539,0x1004010040)]
def hintedAxes : Array (List (Nat × Nat)) := #[hintRow0,hintRow1,hintRow2,hintRow3,hintRow4,hintRow5,hintRow6,hintRow7,hintRow8,hintRow9,hintRow10,hintRow11,hintRow12,hintRow13,hintRow14,hintRow15,hintRow16,hintRow17,hintRow18,hintRow19,hintRow20,hintRow21,hintRow22,hintRow23,hintRow24,hintRow25,hintRow26,hintRow27,hintRow28,hintRow29,hintRow30,hintRow31,hintRow32,hintRow33,hintRow34,hintRow35,hintRow36,hintRow37,hintRow38,hintRow39,hintRow40,hintRow41,hintRow42,hintRow43,hintRow44,hintRow45,hintRow46,hintRow47,hintRow48,hintRow49,hintRow50,hintRow51,hintRow52,hintRow53,hintRow54,hintRow55,hintRow56,hintRow57,hintRow58,hintRow59,hintRow60,hintRow61,hintRow62,hintRow63,hintRow64,hintRow65,hintRow66,hintRow67,hintRow68,hintRow69,hintRow70,hintRow71,hintRow72,hintRow73,hintRow74,hintRow75,hintRow76,hintRow77,hintRow78,hintRow79,hintRow80,hintRow81,hintRow82,hintRow83,hintRow84,hintRow85,hintRow86,hintRow87,hintRow88,hintRow89,hintRow90,hintRow91,hintRow92,hintRow93,hintRow94,hintRow95,hintRow96,hintRow97,hintRow98,hintRow99,hintRow100,hintRow101,hintRow102,hintRow103,hintRow104,hintRow105,hintRow106,hintRow107,hintRow108,hintRow109,hintRow110,hintRow111,hintRow112,hintRow113,hintRow114,hintRow115,hintRow116,hintRow117,hintRow118,hintRow119,hintRow120,hintRow121,hintRow122,hintRow123,hintRow124,hintRow125,hintRow126]
end Axis398.HintData

namespace Axis398
namespace Hint
open OMA.S_oeis_a398603

def row (t : Nat) : Nat := ((HintData.hintedAxes.getD (t%127) []).lookup t).getD 0
def rule (i : Nat) : Inert × Nat := HintData.hintRules.getD i (⟨19,by decide⟩,0)
def cut (p v high j : Nat) : Nat :=
 if j≤high ∧ v%p=0 ∧ v%(p*p)≠0 then j-1 else high

def side (rule : Inert × Nat) (right : Bool) (A D high : Nat) : Nat :=
 let p:=rule.1.val
 let s:=D%p
 let u:=((A%p)*((rule.2 >>> (8*s))%256))%p
 let j:=if s=0 then 1 else if u=0 then p else if right then p-u else u
 let value:=fun j => if right then A+D*j else A-D*j
 cut p (value (j+p)) (cut p (value j) high j) (j+p)

def reject (t k h : Nat) : Bool :=
 if h=1023 then false else
 let A:=t*t
 let D:=924*k
 let l:=min 30 (A/D)
 let r:=min 30 ((3131438992-A)/D)
 decide (side (rule (h%32)) false A D l + side (rule (h/32)) true A D r < 30)

end Hint
end Axis398



namespace Axis398
open OMA.S_oeis_a398603

theorem mod4_factor {a b : ℕ} (hc : a.Coprime b) (h : P1 (a*b)) : a%4≠3 := by
  intro ha
  have ab : b≠0 := by
    rintro rfl
    simp at hc
    omega
  have aa : a≠0 := by omega
  obtain ⟨x,y,hxy⟩:=h
  have H:=Nat.eq_sq_add_sq_iff.mp (⟨x,y,hxy.symm⟩ : ∃x y, a*b=x^2+y^2)
  have ex : ∃u v : ℕ, a=u^2+v^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp h3
    have pr:=Nat.prime_of_mem_primeFactors hp
    letI : Fact p.Prime:=⟨pr⟩
    have hm : p∈(a*b).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pr,dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) b,mul_ne_zero aa ab⟩
    have nb := (pr.coprime_iff_not_dvd).mp (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    simpa [padicValNat.mul aa ab,padicValNat.eq_zero_of_not_dvd nb] using H p hm h3
  obtain ⟨u,v,e⟩:=ex
  have test : ∀ i j : Fin 4, (i.val^2+j.val^2)%4≠3 := by decide
  apply test ⟨u%4,Nat.mod_lt _ (by decide)⟩ ⟨v%4,Nat.mod_lt _ (by decide)⟩
  simpa [e,Nat.add_mod,Nat.pow_mod] using ha

def isBadFactor (v p : ℕ) : Bool :=
  decide (p%4=3 ∧ v%p=0 ∧ Nat.gcd p (v/p)=1)

theorem isBadFactor_false {v : ℕ} (hv : P1 v) (p : ℕ) : isBadFactor v p=false := by
  unfold isBadFactor
  rw [decide_eq_false_iff_not]
  rintro ⟨hp,hd,hg⟩
  have he : p*(v/p)=v:=Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
  exact mod4_factor (show p.Coprime (v/p) from hg) (by rw [he]; exact hv) hp
end Axis398

namespace Axis398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def hintExceptions : Array (List (Nat × Nat)) := #[
  [(3219269274,0x1ac0000056dc7),(3506057858,0x25c000005fe27),(3506090990,0x4c0000041e61),(5283791211,0xbc000014be41)],
  [(3523539,0x122c0000000020),(3464482219,0x14c0000082dc8),(3464486988,0x5c000003bee1),(3760334915,0x1b26c0000046c45),(3983430241,0x11f0c000000aca3),(4156971641,0x11c00001a8ce1)],
  [(3219274296,0x316c0000004cc3),(3776632346,0x4c0000038e64),(3786792324,0xac0000241e04),(4553572224,0x317c0000004c85),(5219218200,0x4c000005bce3)],
  [(3552856560,0xac0000167d6a),(3786819684,0x31c0000077e82),(3856445829,0x13c000003bea2),(3895235369,0x14c00000ddce5),(5709581590,0xac000178ac66)],
  [(1853099370,0xbc000003eea3),(3401447086,0x9dc000096ade3),(3506071667,0xac0000052dc5),(5989382586,0x1e7c01)],
  [(4753579569,0x10c000004ce63),(5524236415,0xbc00150b5d45),(5545294311,0x4c000007cda3)],
  [(1801355471,0x4c0000073e67),(2339222367,0xac0000469e43),(2513266269,0x14c0000497e83)],
  [(3526865514,0x893c000000ac2f),(4459372682,0x4c0000f73e61),(4753574551,0x4c0000056ee5)],
  [(4644468366,0x14c000008cea9),(4725613905,0x4c0000172e64),(4852413332,0xec0002071d63),(5398155604,0xac00006b8e45),(5954140684,0x973c01)],
  [(2135648318,0x4c0000052f43),(2252462212,0x34c00005fce85),(3128180630,0x10c00016cae21),(4415734326,0x5c0000041ee4),(5164223354,0x4c00000b9ec1),(5258070748,0x61dc05)],
  [(500573577,0x50bc0000000020),(3366421548,0x4c000003bd22),(3569561370,0x11c00000ced42),(4098693215,0xac000006ee04),(4986820822,0x5c000004cc62),(5720440610,0xec00001f3d87)],
  [(3128183393,0xec0000340e01),(4725640012,0xbc00000a4da1),(5150685922,0x5c0001a05dc6),(5258012016,0x28c00001f6de4)],
  [(1530824916,0x29c00001d2e42),(2123412071,0x13c000003be46),(3353562318,0x236c000000bc67),(3987940722,0x5c00005ded21),(4010291770,0xbc00005abdc2),(4564428988,0x34c000003ed44),(4568313966,0x14c0000043c81),(5461201035,0x51ac0000ab8de1)],
  [(5720410493,0x5c000059bee1),(5839521539,0x29c000005fd86)],
  [(1530816384,0x4c00000cee66),(2305325578,0xbc0000a51ec1),(2320941543,0x4c0000037e64),(3128219540,0x4c000006be61),(3177254649,0xac0000236e63),(4575071641,0x19c000005bd81),(4753644587,0x10c0000059e01),(4805609368,0xbc0000113dea)],
  [(4096469360,0x5bc07),(4472269572,0xec000005edc8),(5668225085,0x1fc000009dd83)],
  [(1584002282,0x27dc0000000060),(2461288948,0x10fc000004cc2a),(2497653326,0x1ac0000728ec1),(2600267397,0x46c0000088c22),(2991473738,0x13c00000a0e28),(3308550994,0x4c000025de63),(3464477716,0x14c0000052e63),(3611617681,0x5c000004cd43),(3786750923,0x13c0000074d81),(4846955345,0x4c0000068f81),(4852336534,0x20c000124ae05)],
  [(1530815634,0x25c00007c3e21),(3464533941,0x4c000003ee0b),(3685118012,0xac0000068e04),(3901177306,0x4c00000cde65)],
  [(2197577557,0xcac0000005ce2),(3063808928,0x11c0000176e08),(3415294519,0x97c04),(3723764734,0x41c000000ec25),(4883094327,0x5c00010d5ec2),(5489229709,0xbc00000a1ca1)],
  [(1916144059,0xddc000000ac6b),(2168426920,0x10c000004cf41),(4748188354,0xec0000077d43),(5461187488,0x10c0000082d48),(5503236765,0xec0000043d08),(5994338094,0xac0000196caf)],
  [(2320937031,0x4c000003ee61),(2594927376,0x1b7c03),(2840951050,0x2fc000018bd65),(3872187813,0xbc0000077e45),(3878059958,0x43c0000010c61),(3969862706,0x31c0000593e41),(5143451609,0x5c0000769ee5),(5258050679,0x4c00006d1e63)],
  [(2164307259,0x20c0000532e83),(3786792343,0xac0001fc4d41),(5398148840,0x1fc0000704e02)],
  [(3760820621,0x22c000003ee05)],
  [(2123410827,0x4c0000142e67),(5524257266,0x4c0000385e61),(5891971513,0xbc0000cf4d66)],
  [(1530820661,0x22c0000097dc1),(2297009456,0x6fdc00000d1c82),(2392618368,0xac00000e5f41),(2446138094,0x8cc000000bcc1),(3448916477,0x4c0000188d21),(3821817137,0x1fc0000361ee3),(4564433518,0x4c0000263e43),(5720430584,0x4c00000cae26),(5951611122,0x28c0000056c23)],
  [(3316280046,0x10c000007cee8),(3464566579,0x2cc0000041ec1),(3786763482,0xec0000ab8e89),(4796073136,0xac0000187d61),(4852359133,0xac0001090e08)],
  [(2180574072,0xbc000098ed86),(4233344691,0x4c00005fcc62),(4280388617,0xec0000109e24),(5839519544,0xac00003fbc64)],
  [(3786817700,0x5c000016aee1),(4321115376,0x179c09),(5531310370,0x4c0000079cc9),(5720409754,0x1fc0000457e61),(5896765868,0x17cc01),(6181222913,0xec00029a4de2)],
  [(1530817653,0x4c0000077e64),(3401455895,0x14c000006dd89),(4107464177,0x7c0000220ca3),(4312226212,0xac00001d2ce6),(4428639259,0x5c0000074e23)],
  [(1853095881,0x19c00006b8d41),(1922266963,0xec0000068ec8),(2570418992,0x4c00000a0ea5),(3092473139,0x1861c000000ad07),(3386502320,0x38c00000f1cae),(3533704282,0x17cc0000013c47),(3573228499,0x7c000006df61),(3863860395,0x5c00000f7e81),(3926905320,0x4c00000b9e62),(4900727590,0x11c0000844f41),(5258079302,0x379c02),(5531264439,0x4c00000ddc64)],
  [(2392575704,0xac0000041e66),(2420610145,0x623c00001c9c63),(2647755858,0x109c000000acc1),(2733157102,0x2fc0000103e21),(2756877606,0x10c000100fe83)],
  [(164669083,0x1b4c0000000060),(1762096837,0x278c000004ccc1),(1904410574,0x1fc0000167e45),(3419330612,0xbc000040af24),(3786787333,0x4c0000037d61),(3913573206,0xbc000003bde5),(5222751807,0x106c0000565c63),(5736024217,0x2fc00003b0d83)],
  [(2723641945,0x20c00004eefc1),(3128217801,0x5bc00004f0cee),(3901152723,0x11c00000b9de4)],
  [(212359085,0x989c0000000080),(740267807,0x1c4c00000f2c61),(2133129557,0x11c0000092ee1),(2861959763,0x4c0000037e61),(3812548971,0xec0000038c6a),(4098657596,0xec0000f4de05),(4244252405,0xac00003a1e03),(5398133792,0x19c000005be01),(5618040665,0x6d3c000000bd07)],
  [(3537951960,0x34c000032cc82),(4174572547,0x1aec0000014ee2),(4644473914,0x2fc0000155d84),(4753586124,0xac0000124ec2),(4883543382,0x25c00004a5d82),(5252652687,0x4c0000e48d61),(5682525829,0x20c000063ac81)],
  [(2662661749,0x11c0000284fa1),(3411153287,0xec0000169e41),(4788637271,0xac000006bc26),(5363159203,0xac0000052cc4)],
  [(3506126919,0x4c0001735e65),(3632194681,0x43c0000469e88),(5285138364,0x22c000013fde4)],
  [(1530822682,0x28c0000095e41),(3506067182,0x4c00000ece61),(4459353385,0x1fc00002c8e05),(5592714016,0xec0000103de4)],
  [(3248930735,0x13c00000f5f03),(3366437891,0xbc000005ff63)],
  [(1621958023,0x4eec00000000a0),(3464572868,0x46c01),(3740025790,0x19c0000133dc3),(3786750695,0xac000123de62),(3786774540,0x5c0000d63ee6),(3969879291,0x4c00000b3e62),(4578503087,0x28c0000effda2),(4601060959,0x5c0002000de1),(5251024455,0x19c0000619f82)],
  [(2862003946,0xec0000043e42),(2897074670,0x185c01),(3464485772,0x5c000003bee3),(3605543003,0xec0000037e4b),(4690372282,0x34c0000041e22),(5110880363,0x5c0000cacf23),(5951642011,0xbc000071cc29)],
  [(4706187291,0x59c03),(4753637586,0x4c0000172ec5),(4793575451,0x10c000004cd43),(5483103826,0xbc000003ec63),(6117550502,0x5c00001aec62)],
  [(3320738074,0x1ac0000038c86),(5398132044,0xac00000f5e63),(6117492271,0x11c00002d5c23)],
  [(4910234229,0x5c00004b7e43),(5477020341,0xec000216de03),(5531237345,0x10c0000074e63)],
  [(2265323236,0x7c000004cf81),(3786781573,0x14c000008ee87)],
  [(1530814407,0xac0000095e48),(2446870282,0xbc000006bf43),(3649793555,0x7ac0000007c21),(3926913619,0x4c000003be61),(4459389035,0x4c000008ce61),(4776430649,0x5fc000000ecaa)],
  [(4098698020,0x4c0000adee68),(4883604638,0x13c00006dae01),(5411927259,0x5c0000037cc1)],
  [(3471483659,0x10c00001fdd24),(3552896764,0xbc000007ce42),(3786812198,0x1fc000008edea),(4005148564,0x74c01),(4870703239,0x10c0001517c6b)],
  [(3464513892,0x5c0000844ee4),(4725641806,0x48dc02),(5258052464,0xec0000886e27)],
  [(1530823196,0x1eec0000025c50),(1853091885,0x4c00000b8ec1),(2210399923,0x2cc0000043d43),(3219288901,0xec000018ad21),(3308577131,0x13c000005fdc2),(3940656626,0x4c0000856d61),(4725605663,0x5c000019fde8),(5524283396,0xbc0000188de8)],
  [(3538397,0x173c0000000040),(5086292162,0x4c000007ce61),(5508907137,0x11c0000113d42),(5720409526,0xac00001c7d67)],
  [(206787656,0x46c0000000100),(1257626013,0x8cc0000082c21),(3901107562,0xbc000009de25)],
  [(2126326472,0x9ac000000bc46),(3115346541,0x5c00000fee03),(3560792476,0x7ac0000005c22),(3786810697,0x28c0001b5ce81),(3926876478,0x14c0000122e07),(5537129077,0x10c00000f1ded),(5839587089,0x20c00003d9c88),(5940554098,0x4dc08)],
  [(2109877188,0xaac000000bca3),(4126928499,0x11c000007ace2)],
  [(3128203265,0x4c0000043e64)],
  [(1530815421,0x4c00007eee62),(1530823202,0x4c00000b3e66),(3026529692,0x5b3c000000bc47),(3464549792,0x5c000033aee4),(3581991939,0x5c000007cf21),(3610309257,0x5c00000d1e4a),(3895995449,0xac0000b9fe83),(3980705188,0xec00000f7e81),(4472301740,0xec00013eee02),(4725628259,0xbc00003b0de8),(4903198962,0x1c4c000000bc21),(5358373657,0x14c00000a1c24)],
  [(4169608793,0x59c00002c0cc7),(5829576209,0x22c000004cea5)],
  [(3464512144,0x34c0001393ec2)],
  [(4017078354,0x4c00000cde63),(4444192755,0x3b0c0000004c22),(4753622794,0x5c0002377ee1)],
  [(1467762719,0x1ac000024bc61),(2142609853,0xac000048af43),(2294920669,0x29c0000056e25),(3752892321,0x5c000008cce6),(3863851389,0xbc0000046ea1),(4146091602,0x11c0000187d26),(4322228844,0x4c000005ee02),(5258036411,0x1fc00002a4e02),(5363160482,0x1fc0000671da4),(5398192803,0xbc0000a9cd84)],
  [(2497679223,0xbc0000586ec2),(4932571740,0x28c00004c9d02),(5489239038,0x14c0000cacd82)],
  [(2282290853,0x4c000008ce62),(4098688999,0x13c0000155e02),(5400412900,0xbc000006bf05),(5699394813,0xbc00001a0e06),(6068000110,0x28c0000038e81),(6192391443,0x106c04)],
  [(507287628,0x118c00000000a0),(1710740511,0xacc0000004d01),(3043519136,0x5c000031cee1),(3443452496,0x11c00001f6c2a),(3464534488,0x13c0000038e21),(4937150735,0x19c0000092d61)],
  [(1897161475,0x2b3c0000046c22),(3464504620,0x22c0000539de2),(3708815470,0x4c000006dee4),(4290513492,0x5c0000043e64),(4396082586,0xbc00008cce03),(4725623498,0x4c00000d7e65)],
  [(2913503397,0xbc0000046e45),(4538460078,0xac0000149e89),(4771257558,0x79c02),(5195021611,0x14c00025c3dc5)],
  [(2123384263,0x13c000004ce41),(2497668184,0x20c000013ae42),(2863767246,0x5c0000059ce2),(3308535732,0x13c00000a0de6),(4741383790,0x4c000003eea5),(5398217658,0xec00000ecd28),(5825538381,0xbc000009aca4)],
  [(2320907961,0x4c00000e3e63),(3177232362,0x2fc00002dec83),(3401483794,0x11c000007ce66),(3926884524,0x2fc000006ee42),(3926901341,0x4c0000457e64)],
  [(2123392548,0x13c0000d9ae0c),(2621990243,0xbc0000a0fee1),(4753615524,0x20c000006bea1),(4777353598,0xec0000656de9)],
  [(2063281312,0x5c0000917dcb),(3175254735,0x7ac0000010d25),(3192596074,0x38c0000992c83)],
  [(1028413835,0x20c00000c4dc7),(2123389789,0x25c000004cde1),(2471219816,0xac00004f0de5),(2497649363,0xbc00000a0e83),(3128203782,0x4c00005e6e67),(3786794148,0x5c0000046ee3),(4620522274,0x4c00000b5e07),(4876123857,0x5c000017cd01),(5734659568,0xbc0000038e06)],
  [(1530819201,0x4c000098ee62),(2056598941,0x163c0000000060),(3287576735,0x278c00000a1c62)],
  [(1748042885,0xbc0000118fc1),(3464513413,0x23bc0000056cca),(3471548943,0x37fc000000ec89),(3821779785,0x11c0000095d69),(4459384292,0xbc00002c6e43)],
  [(425725188,0x3bc0000000040),(1530820960,0x10c00003c2db0),(1748027073,0x4cc0000004c21),(2861961810,0x4c000007ce62),(3901175353,0x25c00003d3de9),(4122373119,0xac000004cec3)],
  [(2051795055,0x3d4c0000019d22),(2497659407,0x4c0000fb6e0b)],
  [(1075476591,0x10fc0000028c21),(2012923188,0xfec000002fc61),(3443547135,0x4dc01),(4339150526,0x4c000004ce65),(4725568038,0x95c0000013c8e)],
  [(1748066483,0xd6c0000000080),(2546687992,0xbc0000056c22),(3464494341,0x5c000074fee2),(3786767548,0x20c000005fea5),(4262524243,0x25c0000131e22),(4339159312,0x1fc00000bbdc5),(4486495810,0x29c0000110cc2)],
  [(2913501903,0x4c00000b9e61),(5283779741,0x4c0000146e69),(5720424612,0x5c0002b3dee2)],
  [(1916157169,0xbc000025ae44),(4989343188,0x1ac0000268de5),(5456743089,0x1bec07)],
  [(2869436094,0xdcc000000ec65),(3089575895,0x14c000006de05),(3786792400,0x34c0000b74e87),(3858616301,0x46c0000013c81),(3926872739,0x10c000003ede2),(5446983206,0x4c0000395e61),(5933793439,0xbc0000935ce1)],
  [(2866744120,0x5c0000c08ee3),(3464484556,0x13c0000392d82),(3786829298,0x14c00000d6e81),(3901182388,0x4c0000041e65),(4247849030,0x5c0001be0f01),(5141852547,0x10c000016cfc1),(5398228716,0x1e7c06)],
  [(1530819462,0x13c000009ddc7),(3128206554,0x4c00000b5e63),(3933944164,0xbc0000c31de5),(4098627774,0x2fc00000aada3),(4133233395,0x368c0000226c62),(4790185484,0x13c00000b5d66),(5611965759,0xac0000232d41)],
  [(1853101706,0x5c000005eee3),(2466717641,0x5bc000000ad8b),(3708800930,0xac000087ee82),(3895955064,0xec000058ce01),(4753679794,0x4dc01)],
  [(150700231,0xf5c0000000040),(2241633141,0x4c00000ecf21),(3366401791,0x37c0000088c81),(3426553188,0xac0000041e01),(3698462994,0x5c000031dee4),(3776637446,0x7c000013ade2)],
  [(3315359687,0xac0000fa1ea3),(3471495241,0x2fc000003bea5),(4201788777,0x6bc03),(5080427078,0x10c0000f88ca2),(5655835542,0xac00001bec41)],
  [(3786808721,0x13c000013fe26)],
  [(150652544,0xb5c0000000120),(2913514713,0x4c0000146e66),(3464481801,0x22c00005efe02),(3786766303,0x4c00000b9e81),(4098655891,0xac0000545e01),(5157082982,0x1fc00000b3d43)],
  [(425698094,0x3bc0000000080),(3786774838,0x5c00002d5ee1),(3786791153,0x1fc000019fe61),(4291923633,0x4c00000fee68),(4575328737,0xac000003be44),(6035678614,0xac000016ff81)],
  [(2518746433,0x5c0000097f83),(3926891071,0x4c0000052e66)],
  [(2642984406,0x4c0000effe63),(4714269287,0x25c00000c4ee3),(4788646862,0x4c00017d8c69),(5238395188,0x10c0000302c47)],
  [(669084514,0x13fc000000bc43),(2320930323,0x232c000000ac6e),(4069347880,0x97c01),(4480390751,0xac00000f2e4c),(4753602996,0x22c000008cd84),(4998807657,0xac0000079ca1),(5283774232,0x31c0000043e04),(6100544547,0x1ac0002d9bd02)],
  [(2603447641,0xec0000f2ff22),(5086312533,0xec0000043da1),(5413796249,0xbc000004dd26)],
  [(921302870,0x56c000000ac41),(2607055767,0x4c00013acf23),(2703080084,0x10c0000041e22),(3639645671,0x5c0000068ea4),(5283821422,0x1fc0000122de1),(5503275491,0xbc000007ccef)],
  [(1509851938,0x1fc0000073fc1),(1706009944,0xac0000056fa1),(2138991470,0xec0000056e82),(4578423071,0xbc000027bd21),(4753675538,0x14c000019fda7)],
  [(2913499912,0x19c0000052e41),(3032594392,0x14c0000421ec4),(4038792901,0x4c000003ee41),(4444221655,0x20c0001202c87),(4753645670,0x7cc01),(5026636784,0x4c00007e5c21),(5258073844,0x3ec03)],
  [(1530813452,0xbc0000088e01),(1990730792,0xbc00006e0d85),(5489277475,0x20c000019fd03),(5710912734,0x4c0000142ea1)],
  [(542389258,0x41c00000000e0),(1853103226,0x1fc0000538de1),(3464502644,0xbc00004a5dc7),(4017109013,0xbc0000bd5e47),(4478128243,0xec00000f5dc3),(4703892452,0x340c0000004cb4)],
  [(2180583429,0x22c0000043ea2),(3699284782,0x4c000027ae62),(5157000665,0x2cc0000068f63),(5575372987,0x1ac00003b6c8b)],
  [(4374379403,0xbc0000073dc5)],
  [(2890440547,0x19c0000196f42),(3448960978,0x5c000005eee4),(3577986022,0x4c0000302ee2),(4753572634,0xbc0000077e05),(5446955616,0xbc00000ece23),(5465949790,0x88c0000005c29),(5524252321,0x4c0002be8e63)],
  [(1245375755,0xb3bc00008b6cc1),(1530826007,0x4c000003be66),(3128219123,0x13c00000e3e45),(3443506247,0xec0000097e87),(4339185440,0x42ec01),(4720172818,0x14c0000581e04),(4817095213,0xac0000043ce3),(5413751580,0x41ec000005bca2),(5887660413,0xac000009acc3)],
  [(3619822955,0x106c01),(3786755274,0x5c00002feee7),(4753598740,0x11c0000113d61)],
  [(2320911761,0x4c00020cce63),(2882975308,0x3b0c000001acc2),(3901115895,0x4c0000196e62),(4102017048,0x4c00012c4e81),(4327854298,0xac0000248e03),(4742818542,0x28c000011fde3),(5363148476,0x19c0000248e21)],
  [(2659950263,0xe3c0000011d21),(3464503404,0x5c00003c2ee4),(3681681405,0x10fc0000e7ac85),(4098690797,0x10c0000046e02),(4725552755,0x5c0000118e05),(5664807807,0x7c000017cec7)],
  [(1887066546,0x3bc0000000040),(3308528240,0x4c00007e5e61),(3464483074,0x5c00001c9ee1),(3681742148,0xbc00000d1f02),(3969845470,0x4c000006de68),(4459373280,0x31c000005ee08),(5398127085,0x28c00001a0ec1),(5753624409,0x37c000000acc3)],
  [(2308482244,0xbc0000043e41),(2861999743,0x4c000003ee66),(3464539048,0x1fc0000082ea5),(4725608479,0x4c000013fe62),(5720418114,0x2cc00000a0dc1)],
  [(2242948153,0x203c0000010c2e),(2913512474,0xac0000584e01),(4344565129,0x13c00002b3e41),(5487686146,0xbc0000149ca2),(6103268666,0x4c00002e4c22)],
  [(2252431185,0xcadc0000052d26),(2777703654,0x214c0000005c84),(2913521260,0xac00003a3e21),(4176620528,0xec00001b4dc4),(5070674245,0x5c000003eee7),(5086290461,0x29c000032eda4),(5405144295,0x10c000007dea1)],
  [(1530823003,0x10c00000e2e2b),(2266467106,0x5c00001c7e22),(2606150426,0x1a0c0000005ce4),(5299432383,0xac0002444da6)],
  [(1075423413,0xac0000140c2b),(4706863803,0x11c0000b50dc3),(5252628414,0xa6ac04),(5283790064,0x4c0000f6be65),(5377787807,0x10c00000cdd02)],
  [(5363109077,0x10c00000f1f23),(5736025550,0x4c0000079deb)],
  [(1198892072,0x146c0000000020),(2126368196,0x19c00006a4f82),(2152563560,0x5ec0000068c24),(2374249270,0x97c0000005c93),(3852558197,0xbc00000d1da3)],
  [(2821740856,0x41c000001ac44),(3926961877,0x4c0000059e62),(5837561829,0x13c0000163c41)],
  [(2513236255,0x13c0000052d92),(2831925935,0xec00000b9e47),(3668811641,0xb9c000001ac43),(3786816530,0x1ac0000187ea7),(4292613156,0xac00001f4de2),(5943939144,0x7c0000188d22)],
  [(2123383558,0x11c000003ede4),(2194844011,0xecc0000167ce2),(3523779073,0x7c000006eec4),(3901099341,0x22c000076dda1),(5103929995,0xec000005ed65)],
  [(2554849547,0x5c0000124ee8),(3926878548,0x4c00002b9e65)],
  [(1467768799,0x20c0000169fa2),(3274639236,0xbc0000185f83),(4753680079,0x77c07),(5825494757,0xbc000007ce63)],
  [(1916151184,0x38c000004dc45),(2489110892,0x4c0000629ee1),(2861975157,0x4c0000e99e61),(5156313447,0x10c0000043e25)],
  [(1257618800,0x1fac0000013ce1),(3366443743,0x13c0000575f44),(3639708447,0x41c00000b3c28),(3926878802,0x19c000006ddc4),(4828869641,0x13c0000037f41),(4847686107,0x4c0000043dc5),(4998863156,0xac0000074d64),(5051021960,0x29c00000d7e83),(5556392388,0x1154c02)],
  [(1593420657,0xac00003b6cc4),(3128194544,0x19c000018bda8),(3669988837,0xac0000278e64),(5068866555,0x142c0000f31c43),(6119842460,0x5c0000052c21)],
  [(1530818246,0xac0000a3de02),(2385795530,0x20c0000287ea2),(4312211745,0xac00020ffe82),(5103965392,0x5fc05),(5720451763,0x4c9c0b)],
  [(5398154963,0x4c0000253e24)],
  [(1530816993,0x25c0000041e25),(3464489116,0x5c000003eee6),(3786852934,0x3ec01),(4753586713,0xac0000046dc6)],
  [(3182464011,0xac00000ecf23),(3506055470,0x29c000005fe22),(4098686550,0xbc0000037dc1),(4967859641,0x17ec000000ac64),(5070673508,0x5c000008eee3)],
  [(2807765188,0xec00000ddea3),(3464519991,0xbc0000250e85),(3469470464,0x11c000008cc62),(4156095020,0x22c0000494f06),(4516764952,0x34c000083bc81),(5208969740,0xac00000e3d02)],
  [(1483589338,0x4dc000000bd2f),(5251022783,0xac000004df25),(5252628932,0x14c00000e3e41),(5720407341,0xac0000cacda1),(6121098219,0x4c0000664e61)],
  [(1757351274,0x457c000014bcc1),(2056268429,0xac0000179da4),(2602821682,0x5c00000f1fa1),(2708740670,0x11c00006c8d41),(2863777848,0xac00000a4d82),(3464488869,0x34c0000037e22),(4956348784,0xac000037fe81)],
  [(3926929764,0x5c0000f5cdc3),(4077409535,0x4c00007eeec9),(5016432161,0x11c00006d3ea8),(5720409351,0xec000009de01)],
  [(4482863641,0x2cc00001f6e82),(5258032463,0xac00001d5e22)],
  [(2541316394,0x271c000003ec41),(3926926503,0x4c00000ace62),(4753587473,0xac000003ee81),(5018740610,0xbc00004e4de4),(5282474593,0x25c000003bdc3)],
  [(458956641,0x8ec0000000180),(1821263408,0x5bc0000000080),(1972197740,0x10c00003f4f64),(2551227381,0xac00001dce06),(3055909065,0x1fc0000230e21),(3464493391,0x5c0000fb5ee2),(5398151709,0x5c0000167ee5)],
  [(3786845664,0x22c000015dea3),(4195618742,0x4c0000b2dde5),(5193427325,0x5c0000395c68),(5503231354,0xbc0000124e01)],
  [(2640950094,0xac0000103f62),(4074018279,0xac00000ceda4),(4725601478,0x4c0000056e61),(5489250404,0xbc00005f2c25)],
  [(2123392362,0x10c0000038dc8),(4098720696,0x4c00004f7e67),(5720406847,0x5c0000074ee4)],
  [(164687759,0x1d3c0000000080),(3506076816,0x4c0000088e63),(3611671261,0xec0000059e63),(4098666983,0x10c00000f1e47),(4753595510,0x19c0000109d22),(4753601534,0x4c0000052d63)],
  [(248809406,0xd1c00000000a0),(1706038349,0x50bc0000000080),(3786831863,0xec0000113e83),(3954702420,0x5c000025af03),(4074024055,0x1ac00001c7cc1),(4096365565,0x37c00000bbda1)],
  [(2123399895,0x13c00001b4e01),(2931160314,0xec0000052ee6),(3464504943,0x10c00000a4d42)],
  [(2242289058,0xbc000048aea2),(4098659456,0x4c000018ae61),(4332557320,0x7c00004abd81),(4480369965,0x5c0002210dc6),(5252656805,0x14c8c01)],
  [(2546724700,0x3bc000000ac43),(2904475753,0x403c0000004c42),(2913507737,0xbc0000082da1),(5398161757,0x4c000087ee08),(5811286673,0x25c00001face5)],
  [(445559023,0x4c00000f7f81),(1509865036,0xbbc0000010c21),(3093167012,0x5c0000046ca1),(5266871188,0x34c000003ed05)],
  [(1509831152,0x5fc0000029c22),(2916871139,0xf7c0000013c46),(3786782672,0x5c00001bdee1),(4459366288,0x4c00000b3e65),(5258010889,0xbc000041eda2),(5258039754,0xec00000d1da1),(5398153476,0x1fc0000b15e48)],
  [(2588726039,0x11c0000656e64),(3901154086,0xec000009add1),(4753620115,0x10c0000056e24)],
  [(1748017102,0x4cc000000bc41),(5839508866,0xbc0001171f63)],
  [(4753679604,0x379c03)],
  [(2825121607,0x28c0000052dc2),(3369551902,0x268c0000020e4b),(3401444464,0x13c000008cc62),(3464497923,0xbc000005ed42),(3926883597,0x11c000034fe04),(3926902422,0xac0000392da8),(4725615797,0xbc0001e6adc5),(5720431205,0x497c03)],
  [(3739994269,0xac0001d9ce21),(3926893889,0xac0000302e47),(4098641894,0x2cc0000052e21),(4459369807,0x4c0000c85e61)],
  [(3113530147,0x82c0000088c44),(3314207659,0x4c0000068e49),(3401441956,0xd22c000000ac4a),(3620704763,0xac0000368f23),(4318806294,0x11c000005fec3),(5671391580,0x22c000041ed42)],
  [(992135376,0x7cc0000000040),(1747997529,0x4c000007dca6),(2700400463,0x20c0000263ea5),(2797545495,0xac0000c40e42),(3464495918,0x19c0000095e43),(3927163214,0x14bc0000010c4a),(5110926151,0x4c0000037c23),(5504187680,0x25c0000637d23),(6271389511,0xac0000059e4b)],
  [(967001743,0x5ec0000000080),(2165467507,0x25c000005fee2),(3128194824,0x13c00009dada5),(3786758082,0x4c00001e7d83),(4984797899,0x14c00000f1ee3),(5951371038,0x1f0c000036dc82)],
  [(1530819530,0x13c0000880e02),(3786833383,0x34c000011fea9),(4089154851,0x4c00000fee01),(4669521820,0xec00001eeca3),(4914054805,0x4c00002a5f41)],
  [(1225939369,0x4c0000392e62),(1530822543,0xac00000bbdc3),(2562745791,0x11c0000142c46),(3105138970,0x2fc00001aeea3),(3480746163,0x7dc00010b2ca1),(3750814382,0x1ac0000088e41),(3961704582,0x1ac000010fe06),(4575346621,0x5bc02),(4725605512,0x4c000038ee61),(4866604511,0x25c000006df24)],
  [(1329002982,0xac000005ee46),(2123401918,0x2cc0000088de2),(2392569298,0x209c0000004c82),(3192622511,0x4c00000bbe62),(3323524282,0x10c0000041f61),(3464509476,0x4c0000046d61),(4390223078,0x5c0001163ea1),(4669551440,0xbc0000103ec4)],
  [(3926891888,0x4c00001a8e64),(5209233569,0xbc0000583ee2),(5258029726,0x4c000289ae63)],
  [(3089567937,0xec00006a1de1),(3979120471,0x1fc0000163dc9),(4725591459,0x4c000040fe64),(4788656966,0x217c02)],
  [(947834385,0x56c0000000180),(3926880093,0x1ac0000d70de5),(4158094516,0x14c00000b8d82),(4312250684,0x11c000003ef42),(5164287252,0xb9c01),(5194966480,0x31c000061dce2),(5270251671,0x4c000003bd03),(5363155054,0x14c00001cdd83)],
  [(1135768628,0x4c0000074e61),(2671478494,0x3fec00001fdd02),(3760348120,0x5c000013fe27),(4207803059,0x2fc0001ed7da6),(5537121649,0x4c0000451e64)],
  [(3926898167,0x11c000033de43),(4031987600,0xec0000361d26),(4169589565,0x5c0000037d47),(4753615612,0xac000007cd8e),(5018746159,0x3c2c04)],
  [(949319555,0x82c000000ec21),(2000281153,0x5c000018af81),(3128187303,0x22c0000037d85),(3200310145,0xac0000343e66),(4051864542,0x194c000003ecc9),(5040840937,0xbc000025dc26),(5343909381,0x1fc0000424da6)],
  [(1354639376,0x3bbc0000000060),(2354141958,0x145c000000bc64),(2861963903,0x4c000003be63),(2913503490,0x4c0000451e6c),(3786809045,0x5c0000c49ee4),(4753608335,0xbc000007cd22)],
  [(933721413,0xac0000140d61),(1705132012,0x5c000008cfc1),(3926959163,0xac00000a0e44),(4469290094,0xec000005ed63),(5335098279,0x11c0000082da1)],
  [(2497650457,0xec0000038dc2),(2588552617,0x92c0000019c24),(3003712892,0x4c0000629e65)],
  [(3308595314,0x4c0000041e61),(3415243206,0x101c0000004c25),(4284182616,0x4c0000046d0b),(5683152953,0x11dbc06)],
  [(5195013676,0x20c00003fbe01)],
  [(1121342662,0x7c00001e7fc1),(3191292223,0x22c0000188f03),(3786767133,0x4c0000331ec1),(4558793937,0x19c00000cada2)],
  [(1530824063,0x1ac0000371e01),(3760810722,0x5c000003bee2),(4303383617,0x7c000022fe86),(4388657353,0x4c00000b9e83),(5432759121,0x10c000006ed61)],
  [(2861974201,0xbc0000103da4),(2949216279,0xf2fc000000ad02),(4571677518,0x2408c0000014c49)],
  [(2583158884,0x1e7c0000010c86),(3054309729,0xac00006bfec2),(3317379064,0x5c000003bf43),(4494413695,0x34c00015f4f23),(5720417924,0x236c0000068c6b),(5725633955,0x6ec01)],
  [(1532467865,0x73c0000004c42),(3214552397,0xf5c0000020c21),(4098657227,0x25c000032ce01),(4339088119,0x19c0000092de1)],
  [(3786761867,0x11c0000038de7),(3901102658,0x4c00000ece61),(3914020875,0xbc0000052da3),(3927099230,0x20c000006ddc3),(5106866247,0x103c06)],
  [(3918968086,0x11c00006fbe01),(3926925790,0x4c0000a0fe64),(5398198183,0x56c01)],
  [(1083557380,0x5c000080cea3),(4098626106,0x4c00001c7e62),(4634025170,0x2fc0000046e82),(4725569137,0x4c000003be63),(6304253968,0x73c02)],
  [(3128206393,0xec000009ade5),(3219265930,0xec0000385f44),(3420673350,0x5c000004df83),(3728909382,0x20c0000056e61)],
  [(335822107,0x4cdc0000000020),(2570961294,0xa7cc0000a75c64),(2806173896,0x4c0000248e63),(4564443454,0x19c000003eea2),(5398162544,0x29c000007dda3)],
  [(206949170,0x953c0000000060),(2123383868,0x19c000034fda4),(3387425139,0x4c0001478c22),(3552840163,0x13c000007dd41),(3751575939,0x5c0000491f03),(3786777183,0x4c0000106dc7),(3926908977,0x11c0000704e21),(4295039382,0x1c7c0000dc6cc3),(4564428646,0x14c00004e7d67),(4761738993,0xac0001846c4a)],
  [(3395618282,0x14c000027bec8),(3881730735,0x10c0000298f03)],
  [(4805632871,0xa0c03),(5531312525,0x5c0000038ca1)],
  [(1157472870,0x7c0000056f81),(2330853945,0xbc0000082ca7),(3009178935,0x46c01),(3387413345,0x5c00000fee41),(4669534397,0xec0000052c41),(4725585709,0xbc0000379e44),(5720433998,0x22c0000880d41)],
  [(2327498076,0x10c000003eea2),(2360258094,0x4d5c000000ac84),(3023105169,0x31c00001facc3),(3506073847,0x19c0000fb6e22),(4459346496,0x31c000025ada2),(5795003087,0x4c0000106dc1),(5819880952,0xac0000092c21)],
  [(3750846789,0x4c0000871e61),(4788673808,0xac0000059d84),(5825494819,0x20c0002329ee3),(5887681826,0xac0000038c66),(5937372547,0x13c000007dce2)],
  [(1608340408,0x4c000006bde4),(3401486416,0xbc00006dff62)],
  [(2371160282,0x88c0000563c64),(3347214193,0xac0000068dc8),(3569635584,0x5c0000052e86),(4459340475,0x4c00003b6e6a),(4753620656,0xac000087ede1),(5106821581,0x1fac000060eec3),(5209046100,0xbc000005ed47)],
  [(500555926,0x937c0000000080),(2265778686,0x11c000045bd88),(2266499558,0x14c0000043f63),(3464472358,0x5c00001c9ee3),(4725606547,0x4c0000059e6a),(5283840085,0x3d0c02)],
  [(2731564407,0xbc00000cde61),(3620650081,0x13c00002dbee2),(3714731156,0xac000005ff01),(4459377374,0xac000013ae46),(5628289394,0x28c00002e4ca3)],
  [(1768133287,0xbc000006eeaa),(2289041619,0x4c00010b2d25),(2774271556,0xd6c0000038d86),(2986785726,0x41c0000316c61),(3639669858,0x31c0000109f04),(4753653289,0xac0000088e2b)],
  [(2320915859,0x4c00004c1e63),(3009124978,0xc4c0000208c62),(4363104318,0x4c00001bee01),(4883135154,0xbc0000038c24),(5103904212,0x10c0000082d42),(5953646640,0x7c0000037de2)],
  [(3177322840,0x13c000004df01),(3698392314,0xac00001bed81),(4196092433,0x2fc0000220d26),(4323098684,0xec000179cc82),(4335977996,0x4c0000041de2),(4900738538,0x14c0001a5ae82),(5398135700,0x2fc0000353d28),(5953638107,0x4c00000b8e62)],
  [(1530819065,0xbc000003be41),(2774549667,0x46ac0000005c28),(3821834617,0xec00000e2f83),(4364853790,0x14c00000ece41),(5398143482,0xac0002374e63),(6093333162,0x320c01)],
  [(3181076547,0xac0000dc6f04),(3464493448,0x11c0000767e27),(3824069271,0x25c0000079c64),(4010292948,0xbc00000f1e82),(4031961778,0xbc000007cea5),(5261268916,0x11c00000d6d22),(5503232665,0x538c0000014cc4),(5951666253,0x20c0000f4cc67)],
  [(1486156127,0x10fc0000000040),(2746024523,0xac000074fdc2)],
  [(1762076412,0x6ec0000000020),(2913511302,0x4c0000052e62),(3085071559,0x11c00000f1e6b),(3695923984,0x13c00003a6d62),(3786826144,0x14c0000052e85),(4158157301,0x95c01),(4753593306,0x2fc000032ce61),(4753621920,0xac0000041d41)],
  [(2797549303,0x5cb9c000000aca4)],
  [(3926917027,0x29c000008cdc5),(4603523169,0xac000049cc63),(5398160806,0x4c0000142d83)],
  [(458894957,0x5c0000038ec4),(2123392672,0x22c000005ee0d),(2734955929,0x5c0000043ca2),(3506103229,0xac0000232dc2),(3539087641,0x1ac00002cfea3),(4284228831,0x14c0000424d44),(5086324431,0x54ac01),(5435467188,0x14c0000187e01)],
  [(4063827740,0xec0000073fc1),(4063884968,0x1ba4c000064cc24),(4884962443,0x2578c02)],
  [(1551836809,0x1ac000007cdcb),(2834885055,0x3d4c0000019c68),(2866758541,0x5c000098eee2)],
  [(2289089070,0x10c0000037f63),(2392559051,0xbc0000041de1),(2523686722,0x5dec0000073da1),(4295059484,0x1ac0000167f42),(4635666735,0x10c00003a6ee1),(4805636405,0xe5c04),(4883548311,0xbc000005fd23)],
  [(1343269114,0xac00008d4fa1),(2731552875,0x4c000008ed45),(2861980256,0x4c000042ee67),(3085042450,0x5c0000abeee1),(4429265169,0x7c0000082e01)],
  [(1530815813,0x10c000027dde9),(2913510557,0xbc0000155da1),(3284138412,0xec00001c7e2a),(3305417188,0x3bc000000ac82),(3579106584,0x4c0000043e64),(3901113229,0x20c0000b77dc4),(4080107353,0xec0000037e41)],
  [(2913482195,0x20c00000e5e0a),(3535697641,0xb9c000001ac81),(4805580184,0x31c0001397e25)],
  [(1577853968,0x6ec0000005ce3),(2518726464,0x8fcc0000082c43),(3066074885,0x46c0000007c42),(5477007695,0xbc000007ada3),(6185508909,0x4c00001fde64)],
  [(1679981602,0x9dc0000214dc9),(4830904078,0x6a1c000000ecc3)],
  [(1213745338,0x4dc000000bdca),(1415571677,0x38c000000ac68),(1530816821,0xec000005be43),(2514142704,0xac000006be25),(3805808282,0x28c0000092e81),(3901099930,0xac0000220e21),(4685771361,0xec000037ff45),(4725643715,0xac000009adc1),(4899368094,0x20c0000e92e41)],
  [(2320943487,0x4c000005fe65),(2756959854,0x82c02),(3448902347,0x4c000005bd63),(5180770721,0xbc0002977de5),(5524291329,0x19c0000944da3)],
  [(2320922655,0x4c0000037e63),(2939054582,0x2cc0000146f82),(3448901595,0x10c0000172e42),(3926906999,0xbc000005fe47),(4104074094,0x117dc000000ac61),(4459341753,0x4c00000dde63),(4619335177,0xac0000043daa),(4725597784,0x14c0000637e24),(5252636540,0x4c0000208dc1)],
  [(1556803356,0x34c0000460dca),(3066049539,0x31c000022fca3),(4098710978,0x4c00002c6e64),(4900766920,0xcec06),(5254455789,0x4c000049ccc8)],
  [(3644436370,0x806c0000028d06),(3901156660,0x4c0000185e64),(3926889933,0xbc00000b3e05),(4648492845,0xbc000036ad21)],
  [(2861969975,0xbc0000187e23),(3089542890,0x10c000042eda2)],
  [(3464477906,0x5c000003bee1),(4753575503,0x19c00000aae6b),(5283769329,0xbc000004dde2)],
  [(1853091541,0xbc0000563da2),(3786745090,0x11c00000f7e04),(4951409939,0x5c0000074d82),(5858035242,0x6bc0000025c41),(6045841223,0xbc00004a3f22)],
  [(4457100078,0x179c000005fd06)],
  [(3544078,0x6dc0000000200),(3093159051,0x10c0000103f42),(4420492733,0x5c00019cfe81)],
  [(1677954537,0x3ec0000028ce8),(3464487699,0x5c000007aee1),(3647758612,0xac0000124e22),(4010315311,0x19c00000a4d81),(4753594332,0xbc0000cbcd42),(4998808531,0x13c0000179e61),(5068875181,0x2fc000005bc62)],
  [(3311269268,0x10c000004dce4),(3681721172,0x10c0000316f21),(4788877654,0x5c000006ee23),(5342540984,0x34c000006dce1)],
  [(2840939194,0x5c000006eda1),(3723693142,0x13c00000d1e05)],
  [(3926880655,0x5c0000046e41),(4678385197,0x2fc0000c50e43),(5086255679,0x20c0000b2cde2),(5720448343,0x22c0000074d71)],
  [(636546756,0x59c0000000020),(3366412716,0x13c00001bdd21),(4364934390,0x4c000007ae61),(5218686041,0xaac0000013ca1)],
  [(1943940748,0x19c000009dd61),(3317398190,0xb5c00001fac61),(4173935188,0x19c0000079e61),(4298511006,0xac00000cee01),(4725572948,0x13c0000037e23),(4738001966,0x10c0000385e84)],
  [(2776542136,0xac00004eec61),(2967722059,0x7c00001b4e41),(3569570110,0x1fc0001b76da7),(3942500890,0xd7c000000ac83),(4729855260,0x31c0000185e21),(4852585726,0x5f2c000000bc41),(5258030544,0x1ac0000491e21),(5455333612,0x25c0000169d64)],
  [(3443544266,0x4a3c04),(3464535647,0x5c000009aee4),(5760444193,0x248c08)],
  [(4601479555,0x7c0000cb2f43),(5283801720,0x13c0001db7da4)],
  [(674552428,0x320c0000000080),(3128227024,0x11c0000128e02),(3334528191,0xbc000007de85),(3501126680,0x79c000003bc2a),(4057976706,0xec0000268ec3),(4207848053,0x4c000089fea4),(4459330224,0x4c0001de9e61),(4571652222,0x11c000029ed61),(4876808735,0xac0001d41c42),(5398205764,0x14c0002b0dd23)],
  [(617136681,0x62cc0000000040),(3144077926,0xac00000aaf61)],
  [(2497672858,0x10c000102dec5),(2861983796,0x4c0000038e64),(3438347064,0x538c000019fca7),(3464507539,0x14c0000257d8a),(3505158997,0x28c000004cd02),(5103894712,0xac0000095c24),(5293093743,0x5bc02),(5459840573,0x4c00001a0e64)],
  [(3308545176,0x4c000003ee61),(3639629236,0xbc000003bf23),(3786783508,0x10c0000230e65),(4130972027,0x10c00000a4ea1),(4145953715,0x10c0000037e41),(5720417981,0xac000009de05)],
  [(2774497246,0x34c000004cd62),(3786797565,0x4c0000037e07)],
  [(54225762,0xe5c0000000080),(93086837,0x4dc0000000020),(4725584503,0x5c000034ade2)],
  [(938239982,0xec00001e7dc8),(3366422767,0x25c0000236eaa),(3901168729,0x14c000015ddc1),(4497323347,0x25c0000149c84),(5524236635,0x13c000004dde6)],
  [(444947424,0x41c0000000100),(1852867417,0x1ac00003ece42),(4098706483,0xac0000077dc7),(4098722045,0xbc00001f4e22),(6259873711,0x10c00000d6ca4)],
  [(487012013,0x3ec0000000020),(2744665649,0xac0000077d8b),(4535058187,0x7c000007de22),(5018677959,0x22c0000079d65)],
  [(859611976,0x30bc0000000020),(4322219726,0xbc0000041e27),(4737984409,0xec000030bd67),(5335072496,0x1fc0000983e01)],
  [(5324966735,0xbc00003adc81),(5720437817,0x58cc05),(6006303725,0xcf4c01)],
  [(3626563188,0x19c00000e5e22),(4648588502,0x41c05),(5524286338,0x95cc07)],
  [(1530818860,0x4c000016fe67),(1530824131,0x4c0000176e61),(3366458164,0x37c000006bc25),(4132590735,0x31c000046ae84),(4607136857,0x19c00001f4c64),(5280223979,0xac0000074cc2)],
  [(2289055725,0x11c00000b3c62),(2475995003,0x1ac0000155ee4),(3526877787,0x4c0000131d63),(3786841248,0x8c0c01),(3886456120,0x13c0000214e22),(5398126210,0x5c0000709ee2),(5537168413,0x61dc01),(5699394984,0x14c00026eddc6)],
  [(2900396346,0xac00007ebda1),(2913492020,0x13c00008c0de2),(3464496507,0x14c00008d4d42),(5398164363,0x11c00000e3e63)],
  [(1621899735,0xac0000392de1),(3878087280,0x20c0000073d04),(3901111510,0xbc0001079e21),(4459322709,0x4c00001c7e63)],
  [(3464555996,0x14c000017eea4),(3786853048,0x7dc01),(3969833303,0x11c0000343dc5),(4669559306,0x34c000172fce3),(5258086536,0x3fec09)],
  [(1048982197,0x4c000022fee5),(1530813343,0x4c0000052e63),(3647771941,0x51ac0000029cad),(3723696429,0xb5c000000ac22)],
  [(733523641,0xb9c0000000060),(4098634206,0x4c0000163e61),(4753584319,0x20c0000079e86),(4786613911,0x5c0000181f22),(4850308424,0xac0000079e25),(5070032318,0x10c000004ce43),(5258017513,0xac0000754dc7),(5465940391,0x2cc00001f6c61)],
  [(1605435896,0x248c00000000e0),(3143813641,0xb9c00004d3c2b),(4290305086,0x28c000009dc62),(4947973780,0xec0000097f23),(5398191476,0x106fc05)],
  [(3786743114,0xac0000056dc2),(4963113850,0x1ac0000088f21),(5086318455,0x29c0000037dc4),(5398161608,0xec0001db7d22)],
  [(3907229892,0xac000004cd21),(3926946444,0x4c0000407e61),(4158128488,0xb8c00005a5c86),(4725607611,0x10c000005bda2)],
  [(2034139381,0x38c0000029d01),(3128183623,0x14c00002bce21)],
  [(2173123102,0x5bc000000bc87),(2314606531,0x362c000009ad43),(5412430459,0x5c000010fda4)],
  [(701917727,0x43c0000000060),(3023793980,0xbc0000133d04),(4738465340,0xac000086be21),(4956374002,0x4c0000203d63)],
  [(3181340908,0x5c00000a4f25),(4575273675,0x7c0000146de1),(4634069421,0x11c000016ae65)],
  [(2357305901,0x5c000003bee5),(3464490997,0x10c000052dda5),(4773088282,0xec0000b80d62)],
  [(1467766671,0xac0000046e22),(1785752547,0x37c000002cc22),(2599373063,0x1366c0000004c84),(3740047583,0x5c000006eee1),(3958295848,0xac000003bd83)],
  [(2167013014,0x4c00000a0f83),(4564458841,0xa0c000000aca1),(4638348221,0xac0000208de6),(4899809399,0xac0000776e85),(5009691928,0x20c000005edc2),(5335129743,0xec0000043dc6),(5518160198,0xec0000109d82),(5951597038,0x5c00001f0e42)],
  [(5335123720,0x3c1c01)],
  [(3308552482,0x43c000007cc4f),(3464513089,0x5c0000043ee1),(5720412737,0x5c000003bee2)],
  [(3786748396,0x5c0000932ee5),(3901118554,0xac0000037da2),(4012345188,0x353c0000010ce1)]]
end Axis398

namespace Axis398
def tip (v j high p : Nat) : Nat :=
 if 0<j ∧ j≤high ∧ isBadFactor v p=true then j-1 else high

def exceptional (t k : Nat) : Bool :=
 let key:=t*113000+k
 let c:=((hintExceptions.getD (key%251) []).lookup key).getD 0
 let j:=c%32
 let i:=(c>>>5)%32
 let p:=(c>>>10)%4294967296
 let q:=c>>>42
 let a:=t*t
 let d:=924*k
 let l:=tip (a-d*j) j (min 30 (a/d)) p
 let r:=tip (a+d*i) i (min 30 ((3131438992-a)/d)) q
 decide (l+r<30)

def thinReject (t k h : Nat) : Bool :=
 if h=1023 then exceptional t k else Hint.reject t k h

def topIndex : Nat → Nat → Nat
 | 0,_ => 0
 | f+1,b =>
   let s:=2^f
   let x:=b >>> s
   if x=0 then topIndex f b else s + topIndex f x

def thinSet (t : Nat) : Nat → Nat → Nat → Bool
  | 0,b,_ => b==0
  | f+1,b,h => if b=0 then true else
    let j:=topIndex 17 b
    thinReject t j (h%1024) && thinSet t f (b ^^^ (2^j)) (h >>> 10)

end Axis398

namespace Axis398

private theorem double_tile {x i : ℕ} (h : x < 2^i) :
    x ||| (x <<< i) = x*2^i+x := by
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt h,Nat.shiftLeft_eq]

theorem tile_lt {w b : ℕ} (hb : b<2^w) (s : ℕ) :
    tile w b s < 2^(w*2^s) := by
  induction s with
  | zero => simpa [tile] using hb
  | succ s ih =>
    rw [tile,double_tile ih,show w*2^(s+1)=w*2^s+w*2^s by ring,pow_add]
    have h := Nat.mul_le_mul_right (2^(w*2^s)) (Nat.succ_le_of_lt ih)
    nlinarith

theorem tile_product {w b : ℕ} (hw : 0<w) (hb : b<2^w) (s : ℕ) :
    tile w b s = b * tile w 1 s := by
  have hone : 1<(2:ℕ)^w := Nat.one_lt_pow (by omega) (by decide)
  induction s with
  | zero => simp [tile]
  | succ s ih =>
    rw [tile,double_tile (tile_lt hb s),tile,double_tile (tile_lt hone s),ih]
    ring

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem Wheel.side_bit {w : Wheel} (hw : w.Valid) (hp : w.p.Prime) (hr : w.p%4=3)
    {t k h : ℕ} {d : Bool} (hlen : h<37)
    (reps : ∀j≤h, ∃ v, P1 v ∧ (t^2:ℕ) = (v:ℤ)+signOffset d j*k) :
    (w.side t d h).testBit (k%(w.p^2))=true := by
  induction h with
  | zero =>
    simp [side, Nat.testBit_two_pow_sub_one,Nat.mod_lt _ (Nat.pow_pos hp.pos)]
  | succ h ih =>
    obtain ⟨v,hrep,he⟩:=reps (h+1) le_rfl
    have hbit := w.slot_bit hw hp.pos hlen he (primeSquare hp hr hrep)
    have hprev:=ih (by omega) (fun j hj => reps j (by omega))
    simp [side,Nat.testBit_and,hprev,hbit]

theorem Wheel.window_bit {w : Wheel} (hw : w.Valid) (hp : w.p.Prime) (hr : w.p%4=3)
    {t k left right lim : ℕ} (hkl : k≤lim) (hl : left<37) (hr' : right<37)
    (hb : 924*k*left≤t^2)
    (hle : ∀j≤left, P1 (t^2-924*k*j))
    (hre : ∀j≤right, P1 (t^2+924*k*j)) :
    (w.window t left right lim).testBit k=true := by
  have a : (w.side t false left).testBit (k%(w.p^2))=true := by
    apply w.side_bit hw hp hr hl
    intro j hj
    refine ⟨_,hle j hj,?_⟩
    have hm := Nat.le_trans (Nat.mul_le_mul_left (924*k) hj) hb
    rw [Int.natCast_sub hm]
    push_cast
    simp [signOffset]
    ring
  have b : (w.side t true right).testBit (k%(w.p^2))=true := by
    apply w.side_bit hw hp hr hr'
    intro j hj
    refine ⟨_,hre j hj,?_⟩
    push_cast
    simp [signOffset]
    ring
  let m:=w.p^2
  have hm : 0 < m := Nat.pow_pos hp.pos
  have hd : k/m < 2^((lim/m).log2+1) :=
    (Nat.div_le_div_right hkl).trans_lt (Nat.lt_log2_self)
  have := tile_bit ((lim/m).log2+1) (Nat.mod_lt k hm)
    (b:=(w.side t false left &&& w.side t true right))
    (by dsimp only [m]; rw [Nat.testBit_and,a,b]; rfl) hd
  simpa only [Wheel.window, m, Nat.mod_add_div] using this
end Axis398

namespace Axis398
structure WheelRefines (f : FastWheel) (w : Wheel) : Prop where
  prime_eq : f.p=w.p
  coeff_eq : ∀ d : Bool, ∀ j : Fin 37, f.coeff d j = w.coef d j
  skip_eq : ∀ r : Fin w.p, (2^(w.p^2)-1) ^^^ (f.bad <<< r.val) = w.skip.getD r.val 0
  factor_eq : f.mult = tile (w.p^2) 1 f.depth
  depth_eq : (131071/(w.p^2)).log2+1=f.depth

theorem WheelRefines.slot_eq {f : FastWheel} {w : Wheel} (h : WheelRefines f w)
    (hp : 0<w.p) (t : ℕ) (d : Bool) {j : ℕ} (hj : j<37) :
    f.slot t d j = w.slot t d j := by
  have hc := h.coeff_eq d ⟨j,hj⟩
  change f.coeff d j=w.coef d j at hc
  by_cases z : w.coef d j=0
  · simp [FastWheel.slot,Wheel.slot,h.prime_eq,hc,z,pow_two]
  · have hs := h.skip_eq ⟨((t^2*w.coef d j)%(w.p^2))%w.p,Nat.mod_lt _ hp⟩
    simp only [Fin.val_mk] at hs
    simpa only [FastWheel.slot,Wheel.slot,h.prime_eq,hc,if_neg z,← pow_two] using
      congrArg (fun x => x ||| 2^((t^2*w.coef d j)%(w.p^2))) hs

theorem WheelRefines.side_eq {f : FastWheel} {w : Wheel} (h : WheelRefines f w)
    (hp : 0<w.p) (t : ℕ) (d : Bool) {j : ℕ} (hj : j<37) :
    f.side t d j = w.side t d j := by
  induction j with
  | zero => simp [FastWheel.side,Wheel.side,h.prime_eq,pow_two]
  | succ j ih => rw [FastWheel.side,Wheel.side,h.slot_eq hp t d hj,ih (by omega)]

theorem Wheel.side_lt (w : Wheel) (t : ℕ) (d : Bool) (j : ℕ) :
    w.side t d j < 2^(w.p^2) := by
  induction j with
  | zero =>
    simp only [side]
    have := Nat.two_pow_pos (w.p^2)
    omega
  | succ j ih => exact Nat.and_le_left.trans_lt ih

theorem WheelRefines.window_eq {f : FastWheel} {w : Wheel} (h : WheelRefines f w)
    (hp : 0<w.p) (t l r : ℕ) (hl : l<37) (hr : r<37) :
    f.window t l r = w.window t l r 131071 := by
  simp only [FastWheel.window, Wheel.window]
  rw [h.side_eq hp t false hl,h.side_eq hp t true hr,h.factor_eq,h.depth_eq]
  symm
  exact tile_product (Nat.pow_pos hp) (Nat.and_le_left.trans_lt (w.side_lt t false l)) _

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine19 : WheelRefines fast19 wheel19 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine23 : WheelRefines fast23 wheel23 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine31 : WheelRefines fast31 wheel31 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine43 : WheelRefines fast43 wheel43 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine47 : WheelRefines fast47 wheel47 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem refine59 : WheelRefines fast59 wheel59 := by constructor <;> decide +kernel
end Axis398

namespace Axis398
def FastWheel.spec (f : FastWheel) : Wheel where
  p:=f.p
  skip:=Array.ofFn fun a : Fin f.p => f.wideSkip a.val
  leftInv:=Array.ofFn fun j : Fin 37 => f.wideCoeff false j.val
  rightInv:=Array.ofFn fun j : Fin 37 => f.wideCoeff true j.val

theorem FastWheel.spec_coef (f : FastWheel) (d : Bool) {j : ℕ} (hj : j<37) :
    f.spec.coef d j=f.wideCoeff d j := by
  cases d <;> simp [Wheel.coef, spec, Array.getD, hj]
theorem FastWheel.spec_skip (f : FastWheel) {j : ℕ} (hj : j<f.p) :
    f.spec.skip.getD j 0=f.wideSkip j := by
  simp [spec,Array.getD,hj]

structure WideOk (f : FastWheel) : Prop where
  pp : f.p.Prime
  mod4 : f.p%4=3
  skips : ∀ a : Fin f.p, f.wideSkip a.val=skipBase f.p a.val
  coefs : ∀ d : Bool, ∀ j : Fin 37, f.wideCoeff d j=0 ∨
    signOffset d j * (f.wideCoeff d j : ℤ) ≡ 1 [ZMOD (f.p:ℤ)^2]
  factor_eq : f.mult = tile (f.p^2) 1 f.depth
  depth_eq : (131071/(f.p^2)).log2+1=f.depth

theorem WideOk.valid {f : FastWheel} (h : WideOk f) : f.spec.Valid := by
  apply Wheel.valid_compact h.pp.pos
  · intro a
    exact (f.spec_skip a.isLt).trans (h.skips a)
  · intro d j
    rw [f.spec_coef d j.isLt]
    exact h.coefs d j

theorem WideOk.slot_eq {f : FastWheel} (h : WideOk f) (t : ℕ) (d : Bool) {j : ℕ} (hj : j<37) :
    f.wideSlot t d j = f.spec.slot t d j := by
  simp only [FastWheel.wideSlot,Wheel.slot,f.spec_coef d hj]
  change (if _=0 then (2^(f.p*f.p)-1) else _) =
    (if _=0 then (2^(f.p^2)-1) else _)
  rw [←pow_two]
  by_cases z : f.wideCoeff d j=0
  · rw [if_pos z,if_pos z]
  · rw [if_neg z,if_neg z,pow_two t,show f.spec.p=f.p from rfl,f.spec_skip (Nat.mod_lt _ h.pp.pos)]

theorem WideOk.side_eq {f : FastWheel} (h : WideOk f) (t : ℕ) (d : Bool) {j : ℕ} (hj : j<37) :
    f.wideSide t d j = f.spec.side t d j := by
  induction j with
  | zero => simp [FastWheel.wideSide,Wheel.side,FastWheel.spec,pow_two]
  | succ j ih => rw [FastWheel.wideSide,Wheel.side,h.slot_eq t d hj,ih (by omega)]

theorem WideOk.window_eq {f : FastWheel} (h : WideOk f) (t l r : ℕ) (hl : l<37) (hr : r<37) :
    f.wideWindow t l r = f.spec.window t l r 131071 := by
  simp only [FastWheel.wideWindow,Wheel.window,h.side_eq t false hl,h.side_eq t true hr,h.factor_eq]
  change _=tile (f.p^2) _ ((131071/(f.p^2)).log2+1)
  rw [h.depth_eq]
  symm
  exact tile_product (Nat.pow_pos h.pp.pos) (Nat.and_le_left.trans_lt (f.spec.side_lt t false l)) _

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ok67 : WideOk wide67 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ok71 : WideOk wide71 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ok79 : WideOk wide79 := by constructor <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ok83 : WideOk wide83 := by constructor <;> decide +kernel
end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem maskGroup_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (maskGroup t (L/5)).testBit k=true := by
  let l:=5*(L/5)
  let r:=30-(l+4)
  have hl : l≤L := by dsimp [l]; omega
  have hr : r≤R := by dsimp [r,l]; omega
  have hll : l<37 := by omega
  have hrr : r<37 := by omega
  have hlb := (Nat.mul_le_mul_left (924*k) hl).trans hL
  have hrb := Nat.mul_le_mul_left (924*k) hr
  have hkbound : k≤112966 := by
    have split : 924*k*30=924*k*L+924*k*R := by rw [← Nat.mul_add,hlen]
    omega
  have hkl : k≤axisLimit t l r := by
    apply le_min
    · by_cases z : l=0
      · simpa [z] using hkbound
      · simp only [if_neg z]
        apply (Nat.le_div_iff_mul_le (by omega : 0<924*l)).mpr
        simpa [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hlb
    · by_cases z : r=0
      · simpa [z] using hkbound
      · simp only [if_neg z]
        apply (Nat.le_div_iff_mul_le (by omega : 0<924*r)).mpr
        have h : 924*k*r≤3131438992-t^2 := by omega
        simpa [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have base : (((2^(axisLimit t l r+1)-1) ^^^ 1).testBit k)=true := by
    have z : Nat.testBit 1 k = false := Nat.testBit_eq_false_of_lt
      (by simpa using Nat.one_lt_two_pow (Nat.ne_of_gt hk))
    simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,show k<axisLimit t l r+1 by omega,z]
  have hw (w : Wheel) (v : w.Valid) (pp : w.p.Prime) (h3 : w.p%4=3) :=
    w.window_bit v pp h3 hkl hll hrr hlb (fun j hj => hle j (hj.trans hl))
      (fun j hj => hre j (hj.trans hr))
  unfold maskGroup
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨base,hw _ valid19 (by decide) (by decide)⟩,
    hw _ valid23 (by decide) (by decide)⟩,hw _ valid31 (by decide) (by decide)⟩,
    hw _ valid43 (by decide) (by decide)⟩,hw _ valid47 (by decide) (by decide)⟩,
    hw _ valid59 (by decide) (by decide)⟩

theorem union_bit {f : ℕ→ℕ} {ls : List ℕ} {acc j : ℕ}
    (h : acc.testBit j=true ∨ ∃ b∈ls,(f b).testBit j=true) :
    (ls.foldl (fun x b => x ||| f b) acc).testBit j=true := by
  induction ls generalizing acc with
  | nil => simpa using h
  | cons b ls ih =>
    apply ih
    rcases h with ha | ⟨i,hi,he⟩
    · left; simp [Nat.testBit_or,ha]
    · rcases List.mem_cons.mp hi with rfl | hl
      · left; simp [Nat.testBit_or,he]
      · exact Or.inr ⟨_,hl,he⟩

theorem axisMask_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (axisMask t).testBit k=true := by
  apply union_bit
  exact Or.inr ⟨_,List.mem_range.mpr (by omega : L/5<7),
    maskGroup_bit hk hlen hL hR hle hre⟩

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem fastGroup_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (fastGroup t (L/5)).testBit k=true := by
  let l:=5*(L/5)
  let r:=30-(l+4)
  have hl : l≤L := by dsimp [l]; omega
  have hr : r≤R := by dsimp [r,l]; omega
  have hll : l<37 := by omega
  have hrr : r<37 := by omega
  have hlb := (Nat.mul_le_mul_left (924*k) hl).trans hL
  have hrb := Nat.mul_le_mul_left (924*k) hr
  have hkbound : k≤112966 := by
    have split : 924*k*30=924*k*L+924*k*R := by rw [← Nat.mul_add,hlen]
    omega
  have hkl : k≤axisLimit t l r := by
    apply le_min
    · by_cases z : l=0
      · simpa [z] using hkbound
      · simp only [if_neg z]
        apply (Nat.le_div_iff_mul_le (by omega : 0<924*l)).mpr
        simpa [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hlb
    · by_cases z : r=0
      · simpa [z] using hkbound
      · simp only [if_neg z]
        apply (Nat.le_div_iff_mul_le (by omega : 0<924*r)).mpr
        have h : 924*k*r≤3131438992-t^2 := by omega
        simpa [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have base : (((2^(axisLimit t l r+1)-1) ^^^ 1).testBit k)=true := by
    have z : Nat.testBit 1 k = false := Nat.testBit_eq_false_of_lt
      (by simpa using Nat.one_lt_two_pow (Nat.ne_of_gt hk))
    simp [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,show k<axisLimit t l r+1 by omega,z]
  have hw (f : FastWheel) (w : Wheel) (hf : WheelRefines f w) (v : w.Valid)
      (pp : w.p.Prime) (h3 : w.p%4=3) : (f.window t l r).testBit k=true := by
    rw [hf.window_eq pp.pos _ _ _ hll hrr]
    exact w.window_bit v pp h3 (by omega : k ≤ 131071) hll hrr hlb
      (fun j hj => hle j (hj.trans hl)) (fun j hj => hre j (hj.trans hr))
  unfold fastGroup
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨base,hw _ _ refine19 valid19 (by decide) (by decide)⟩,
    hw _ _ refine23 valid23 (by decide) (by decide)⟩,hw _ _ refine31 valid31 (by decide) (by decide)⟩,
    hw _ _ refine43 valid43 (by decide) (by decide)⟩,hw _ _ refine47 valid47 (by decide) (by decide)⟩,
    hw _ _ refine59 valid59 (by decide) (by decide)⟩

theorem fastMask_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (fastMask t).testBit k=true := by
  apply union_bit
  exact Or.inr ⟨_,List.mem_range.mpr (by omega : L/5<7),
    fastGroup_bit hk hlen hL hR hle hre⟩

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem strongGroup_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (strongGroup t (L/5)).testBit k=true := by
  let l:=5*(L/5)
  let r:=30-(l+4)
  have hl : l≤L := by dsimp [l]; omega
  have hr : r≤R := by dsimp [r,l]; omega
  have hll : l<37 := by omega
  have hrr : r<37 := by omega
  have split : 924*k*30=924*k*L+924*k*R := by rw [← Nat.mul_add,hlen]
  have hw (f : FastWheel) (h : WideOk f) : (f.wideWindow t l r).testBit k=true := by
    rw [h.window_eq _ _ _ hll hrr]
    exact f.spec.window_bit h.valid h.pp h.mod4 (by omega : k ≤ 131071) hll hrr
      ((Nat.mul_le_mul_left (924*k) hl).trans hL)
      (fun j hj => hle j (hj.trans hl)) (fun j hj => hre j (hj.trans hr))
  unfold strongGroup
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨⟨⟨⟨fastGroup_bit hk hlen hL hR hle hre,hw _ ok67⟩,
    hw _ ok71⟩,hw _ ok79⟩,hw _ ok83⟩

theorem strongMask_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (strongMask t).testBit k=true := by
  apply union_bit
  exact Or.inr ⟨_,List.mem_range.mpr (by omega : L/5<7),strongGroup_bit hk hlen hL hR hle hre⟩

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem at_prime {p t k L R : ℕ} (hp : p.Prime) (h3 : p%4=3) (h924 : ¬p∣924)
    (ht : p∣t) (hw : p ≤ max L R) (hL : 924*k*L≤t^2)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) : p∣k := by
  have ha : p^2∣t^2 := pow_dvd_pow_of_dvd ht 2
  have ha1 : p∣t^2 := ht.trans (by simp [pow_two])
  have hd : p∣924*k*p := dvd_mul_left _ _
  have both : p^2∣924*k*p := by
    rcases le_max_iff.mp hw with hh | hh
    · have hsmall := (Nat.mul_le_mul_left (924*k) hh).trans hL
      have b := primeSquare hp h3 (hle p hh) (Nat.dvd_sub ha1 hd)
      have bb := Nat.dvd_sub ha b
      rwa [show t^2-(t^2-924*k*p)=924*k*p by omega] at bb
    · have b := primeSquare hp h3 (hre p hh) (dvd_add ha1 hd)
      exact (Nat.dvd_add_right ha).mp b
  rw [pow_two] at both
  exact (hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_right hp.pos both)).resolve_left h924

theorem guard_bit {p t k L R l r bits : ℕ} (hp : p.Prime) (h3 : p%4=3)
    (h924 : ¬p∣924) (hp16 : 16≤p) (hs : stripe p=tile p 1 13)
    (hbase : bits.testBit k=true) (hlim : k<131072) (hl : l≤L) (hr : r≤R)
    (hL : 924*k*L≤t^2) (hle : ∀j≤L, P1 (t^2-924*k*j))
    (hre : ∀j≤R, P1 (t^2+924*k*j)) : (axisGuard p t l r bits).testBit k=true := by
  unfold axisGuard
  split_ifs with h
  · have hh:=at_prime hp h3 h924 (Nat.dvd_of_mod_eq_zero h.1)
        (h.2.trans (max_le_max hl hr)) hL hle hre
    obtain ⟨q,rfl⟩:=hh
    have hu : q<2^13 := by
      have h := Nat.mul_le_mul_right q hp16
      norm_num
      omega
    have hb := tile_bit (b:=1) (u:=0) 13 hp.pos (by decide : Nat.testBit 1 0=true) hu
    simpa [Nat.testBit_and,hbase,hs] using hb
  · exact hbase

theorem guardedGroup_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (guardedGroup t (L/5)).testBit k=true := by
  let l:=5*(L/5)
  let r:=30-(l+4)
  have hl : l≤L := by dsimp [l]; omega
  have hr : r≤R := by dsimp [r,l]; omega
  have split : 924*k*30=924*k*L+924*k*R := by rw [← Nat.mul_add,hlen]
  have hkbound : k<131072 := by omega
  have base := strongGroup_bit hk hlen hL hR hle hre
  have go (p : ℕ) {bits : ℕ} (pp : p.Prime) (r3 : p%4=3) (h924 : ¬p∣924)
      (hp16 : 16≤p) (s : stripe p=tile p 1 13) (hb : bits.testBit k=true) :=
    guard_bit pp r3 h924 hp16 s hb hkbound hl hr hL hle hre
  exact go 23 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (go 19 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) base)

theorem guardedMask_bit {t k L R : ℕ} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L ≤ t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    (guardedMask t).testBit k=true := by
  apply union_bit
  exact Or.inr ⟨_,List.mem_range.mpr (by omega : L/5<7),guardedGroup_bit hk hlen hL hR hle hre⟩

end Axis398

namespace Axis398
open OMA.S_oeis_a398603
namespace Hint

theorem cut_ge {p v high j n : ℕ} (hp : Inert) (he : p=hp.val) (hn : n≤high)
    (hr : j≤n → P1 v) : n≤cut p v high j := by
  subst p
  unfold cut
  split
  · rename_i h
    by_contra! hh
    have hj : j≤n := by omega
    obtain ⟨_,hd,hs⟩:=h
    have hx:=primeSquare hp.property.1 hp.property.2 (hr hj) (Nat.dvd_of_mod_eq_zero hd)
    exact hs (Nat.mod_eq_zero_of_dvd (by simpa [pow_two] using hx))
  · exact hn

theorem side_ge (rr : Inert × Nat) (right : Bool) {A D high n : Nat} (hn : n≤high)
    (reps : ∀ j≤n, P1 (if right then A+D*j else A-D*j)) :
    n≤ side rr right A D high := by
  unfold side
  apply cut_ge rr.1 rfl _ (fun hj => reps _ hj)
  exact cut_ge rr.1 rfl hn (fun hj => reps _ hj)

theorem reject_false {t k L R : Nat} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L≤t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) (h : Nat) :
    reject t k h=false := by
  unfold reject
  split
  · rfl
  · have hd : 0<924*k := by omega
    rw [pow_two] at hL hR hle hre
    have hl : L≤ min 30 (t*t/(924*k)) :=
      le_min (by omega) ((Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm] using hL))
    have hr : R≤ min 30 ((3131438992-t*t)/(924*k)) := by
      apply le_min (by omega)
      apply (Nat.le_div_iff_mul_le hd).2
      rw [Nat.mul_comm]; omega
    have a:=side_ge (rule (h%32)) false hl (by simpa using hle)
    have b:=side_ge (rule (h/32)) true hr (by simpa using hre)
    simp only [decide_eq_false_iff_not]
    omega

end Hint
end Axis398

namespace Axis398
open OMA.S_oeis_a398603

theorem tip_ge {v j high p n : Nat} (hn : n≤high) (hr : j≤n → P1 v) :
    n≤tip v j high p := by
  unfold tip
  split
  · rename_i h
    by_contra! hne
    have := isBadFactor_false (hr (by omega)) p
    simp [this] at h
  · exact hn

theorem exceptional_false {t k L R : Nat} (hk : 0<k) (hlen : L+R=30)
    (hL : 924*k*L≤t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) :
    exceptional t k=false := by
  unfold exceptional
  rw [pow_two] at hL hR hle hre
  have hd : 0<924*k := by omega
  have hl : L≤ min 30 (t*t/(924*k)) :=
    le_min (by omega) ((Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm] using hL))
  have hr : R≤ min 30 ((3131438992-t*t)/(924*k)) := by
    apply le_min (by omega)
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm]; omega
  dsimp only
  apply decide_eq_false_iff_not.mpr
  intro bad
  exact (by omega : ¬L+R<30)
    (Nat.lt_of_le_of_lt (Nat.add_le_add (tip_ge hl (hle _)) (tip_ge hr (hre _))) bad)

theorem thinSet_sound {t f b h k : Nat} (hh : thinSet t f b h=true) (hb : b.testBit k=true) :
    ∃ c, thinReject t k c=true := by
  induction f generalizing b h with
  | zero =>
    have hz : b=0 := by simpa [thinSet] using hh
    simp [hz] at hb
  | succ f ih =>
    have hn : b≠0 := by intro e; simp [e] at hb
    simp only [thinSet,if_neg hn,Bool.and_eq_true] at hh
    by_cases hj : topIndex 17 b=k
    · exact ⟨_,hj ▸ hh.1⟩
    · apply ih hh.2
      simp [Nat.testBit_xor,Nat.testBit_two_pow,hj,hb]

end Axis398

namespace Axis398
open OMA.S_oeis_a398603

def fullCheck (t : Nat) : Bool := thinSet t 1024 (guardedMask t%2^112967) (Hint.row t)

theorem fullCheck_excludes {t k L R : ℕ} (hc : fullCheck t=true) (hk : 0<k)
    (hlen : L+R=30) (hL : 924*k*L≤t^2) (hR : t^2+924*k*R<3131438993)
    (hle : ∀j≤L, P1 (t^2-924*k*j)) (hre : ∀j≤R, P1 (t^2+924*k*j)) : False := by
  have split : 924*k*30=924*k*L+924*k*R := by rw [← Nat.mul_add,hlen]
  have lim : k<112967 := by omega
  have bit:=guardedMask_bit hk hlen hL hR hle hre
  obtain ⟨a,ha⟩:=thinSet_sound hc (k:=k) (by simpa only [Nat.testBit_mod_two_pow,decide_eq_true lim,Bool.true_and] using bit)
  have r : thinReject t k a=false := by
    unfold thinReject
    split
    · exact exceptional_false hk hlen hL hR hle hre
    · exact Hint.reject_false hk hlen hL hR hle hre a
  exact Bool.noConfusion (r.symm.trans ha)
end Axis398

namespace Axis398

private def coveredRange (lo hi : ℕ) : Prop :=
  ∀ t, lo ≤ t → t < hi → axisGateFast t = true → fullCheck t = true

private theorem coverBlock (lo len : ℕ)
    (h : axisIntervalFast fullCheck lo len = true) : coveredRange lo (lo+len) :=
  fun _ hl hh hg => axisIntervalFast_sound h hl hh hg

private theorem coverJoin {a b c : ℕ} (h₁ : coveredRange a b) (h₂ : coveredRange b c) :
    coveredRange a c := by
  intro t ha hc hg
  by_cases hb : t < b
  · exact h₁ t ha hb hg
  · exact h₂ t (Nat.le_of_not_gt hb) hc hg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1_129 : coveredRange 1 129 :=
  coverBlock 1 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_129_257 : coveredRange 129 257 :=
  coverBlock 129 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_257_385 : coveredRange 257 385 :=
  coverBlock 257 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_385_513 : coveredRange 385 513 :=
  coverBlock 385 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_513_641 : coveredRange 513 641 :=
  coverBlock 513 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_641_769 : coveredRange 641 769 :=
  coverBlock 641 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_769_897 : coveredRange 769 897 :=
  coverBlock 769 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_897_1025 : coveredRange 897 1025 :=
  coverBlock 897 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1025_1153 : coveredRange 1025 1153 :=
  coverBlock 1025 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1153_1281 : coveredRange 1153 1281 :=
  coverBlock 1153 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1281_1409 : coveredRange 1281 1409 :=
  coverBlock 1281 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1409_1537 : coveredRange 1409 1537 :=
  coverBlock 1409 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1537_1665 : coveredRange 1537 1665 :=
  coverBlock 1537 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1665_1793 : coveredRange 1665 1793 :=
  coverBlock 1665 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1793_1921 : coveredRange 1793 1921 :=
  coverBlock 1793 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_1921_2049 : coveredRange 1921 2049 :=
  coverBlock 1921 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2049_2177 : coveredRange 2049 2177 :=
  coverBlock 2049 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2177_2305 : coveredRange 2177 2305 :=
  coverBlock 2177 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2305_2433 : coveredRange 2305 2433 :=
  coverBlock 2305 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2433_2561 : coveredRange 2433 2561 :=
  coverBlock 2433 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2561_2689 : coveredRange 2561 2689 :=
  coverBlock 2561 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2689_2817 : coveredRange 2689 2817 :=
  coverBlock 2689 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2817_2945 : coveredRange 2817 2945 :=
  coverBlock 2817 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_2945_3073 : coveredRange 2945 3073 :=
  coverBlock 2945 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3073_3201 : coveredRange 3073 3201 :=
  coverBlock 3073 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3201_3329 : coveredRange 3201 3329 :=
  coverBlock 3201 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3329_3457 : coveredRange 3329 3457 :=
  coverBlock 3329 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3457_3585 : coveredRange 3457 3585 :=
  coverBlock 3457 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3585_3713 : coveredRange 3585 3713 :=
  coverBlock 3585 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3713_3841 : coveredRange 3713 3841 :=
  coverBlock 3713 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3841_3969 : coveredRange 3841 3969 :=
  coverBlock 3841 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_3969_4097 : coveredRange 3969 4097 :=
  coverBlock 3969 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4097_4225 : coveredRange 4097 4225 :=
  coverBlock 4097 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4225_4353 : coveredRange 4225 4353 :=
  coverBlock 4225 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4353_4481 : coveredRange 4353 4481 :=
  coverBlock 4353 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4481_4609 : coveredRange 4481 4609 :=
  coverBlock 4481 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4609_4737 : coveredRange 4609 4737 :=
  coverBlock 4609 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4737_4865 : coveredRange 4737 4865 :=
  coverBlock 4737 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4865_4993 : coveredRange 4865 4993 :=
  coverBlock 4865 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_4993_5121 : coveredRange 4993 5121 :=
  coverBlock 4993 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5121_5249 : coveredRange 5121 5249 :=
  coverBlock 5121 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5249_5377 : coveredRange 5249 5377 :=
  coverBlock 5249 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5377_5505 : coveredRange 5377 5505 :=
  coverBlock 5377 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5505_5633 : coveredRange 5505 5633 :=
  coverBlock 5505 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5633_5761 : coveredRange 5633 5761 :=
  coverBlock 5633 128 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cover_5761_5889 : coveredRange 5761 5889 :=
  coverBlock 5761 128 (by decide +kernel)

private theorem shortRange : coveredRange 1 5889 :=
  (coverJoin (coverJoin (coverJoin (coverJoin (coverJoin cover_1_129 cover_129_257) (coverJoin cover_257_385 (coverJoin cover_385_513 cover_513_641))) (coverJoin (coverJoin cover_641_769 (coverJoin cover_769_897 cover_897_1025)) (coverJoin cover_1025_1153 (coverJoin cover_1153_1281 cover_1281_1409)))) (coverJoin (coverJoin (coverJoin cover_1409_1537 (coverJoin cover_1537_1665 cover_1665_1793)) (coverJoin cover_1793_1921 (coverJoin cover_1921_2049 cover_2049_2177))) (coverJoin (coverJoin cover_2177_2305 (coverJoin cover_2305_2433 cover_2433_2561)) (coverJoin cover_2561_2689 (coverJoin cover_2689_2817 cover_2817_2945))))) (coverJoin (coverJoin (coverJoin (coverJoin cover_2945_3073 cover_3073_3201) (coverJoin cover_3201_3329 (coverJoin cover_3329_3457 cover_3457_3585))) (coverJoin (coverJoin cover_3585_3713 (coverJoin cover_3713_3841 cover_3841_3969)) (coverJoin cover_3969_4097 (coverJoin cover_4097_4225 cover_4225_4353)))) (coverJoin (coverJoin (coverJoin cover_4353_4481 (coverJoin cover_4481_4609 cover_4609_4737)) (coverJoin cover_4737_4865 (coverJoin cover_4865_4993 cover_4993_5121))) (coverJoin (coverJoin cover_5121_5249 (coverJoin cover_5249_5377 cover_5377_5505)) (coverJoin cover_5505_5633 (coverJoin cover_5633_5761 cover_5761_5889))))))

end Axis398

open OMA.S_oeis_a398603 Axis398

-- Restrict to a window of exactly 31 terms containing the square. Left and
-- right distances avoid division by the common difference at the endpoints.
theorem OMA.solution : OMA.R_oeis_a398603_R1_H1_R2_H2_R1.H1 := by
  intro n B hB a k i t hk hi bound rep sq cop
  have hsize : 31 ≤ n ∧ B ≤ 33344305 := by omega
  let L := min i 30
  let R := 30-L
  have len : L+R = 30 := by dsimp [R,L]; omega
  have left : L ≤ i := min_le_left _ _
  have right : i+R ≤ n-1 := by dsimp [R,L]; omega
  have lower : 924*k*L ≤ t^2 := by
    rw [← sq, Nat.mul_comm (924*k)]
    exact (Nat.mul_le_mul_right _ left).trans (Nat.le_add_left _ _)
  have upper : t^2+924*k*R < B := by
    rw [← sq, Nat.mul_comm (924*k), Nat.add_assoc, ← Nat.add_mul]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ right) _) bound
  have tp : 0 < t := by omega
  have limit : t < 5889 := by
    by_contra! h
    have : 5889^2 ≤ t^2 := Nat.pow_le_pow_left h 2
    omega
  have aux (p : ℕ) (hp : p.Prime) (hn : t % p ≠ 0) : t.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hn (Nat.mod_eq_zero_of_dvd h))).symm
  have ct : t.Coprime 462 := by
    rw [show 462=2*3*7*11 by decide, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨aux 2 (by decide) cop.1, aux 3 (by decide) cop.2.1⟩,
      aux 7 (by decide) cop.2.2.1⟩,aux 11 (by decide) cop.2.2.2⟩
  by_contra bad
  have gate := axisGateFast_of_normalized tp (by omega) ct
    (fun p hp h1 hd => bad (good_prime_square hp h1 tp.ne' hd))
  apply fullCheck_excludes (shortRange t tp limit gate) hk len lower (by omega)
  · intro j hj
    have d : t^2-924*k*j = a+(i-j)*(924*k) := by
      rw [← sq, Nat.mul_comm (924*k), Nat.sub_mul]
      have := Nat.mul_le_mul_right (924*k) (hj.trans left)
      omega
    rw [d]
    exact rep _ (by omega)
  · intro j hj
    rw [← sq, Nat.mul_comm (924*k), Nat.add_assoc, ← Nat.add_mul]
    exact rep _ (by omega)
