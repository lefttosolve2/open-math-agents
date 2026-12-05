import OMAReductions.R_oeis_a295741_R1
/-!
The short-curve setup, group order bound and multiplicative-order argument adapt the merged
OeisA231577.conjecture.R1.H1.R1.H2.R1.H3 proof by @KoaOkano, licensed under Apache-2.0.
The curve setup derives from HexECPPTheory by Kim Morrison, copyright 2026 Lean FRO, LLC.
Here the elliptic scalar checks use homogeneous coordinates and a unit final denominator.
The witnesses, curve chains and multiplicative-order certificates were computed for this prefix.
-/

namespace Hex.ECPP
open WeierstrassCurve
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

end Hex.ECPP
namespace ProjectiveCert

structure Triple where
  x : ℕ
  y : ℕ
  z : ℕ

/-- Encode the three residues as one integer so each scalar step reduces to a numeral. -/
def pack (n : ℕ) (P : Triple) := P.x + n * (P.y + n * P.z)
def unpack (n s : ℕ) : Triple := ⟨s % n, s / n % n, s / n / n⟩
def red (n : ℕ) (v : ℤ) := (v % (n : ℤ)).toNat

/-- For affine coordinates X/Z, Y/Z and slope V/D, compute the next point with
common denominator Z times D cubed. -/
def update (n : ℕ) (P : Triple) (V D X₂ : ℤ) : Triple :=
  let d2 := D * D
  let s := V * V * P.z - d2 * (P.x + X₂)
  let d3 := D * d2
  ⟨red n (D * s), red n (V * (P.x * d2 - s) - P.y * d3), red n (P.z * d3)⟩

def dbl (n a : ℕ) (P : Triple) := update n P (3*(P.x : ℤ)*P.x + a*(P.z : ℤ)*P.z)
  (2*(P.y : ℤ)*P.z) P.x

def mixed (n x y : ℕ) (P : Triple) := update n P ((y : ℤ)*P.z-P.y)
  ((x : ℤ)*P.z-P.x) ((x : ℤ)*P.z)

/-- Read the bits below the leading one, doubling and optionally adding the base point. -/
def bits (n a x y k : ℕ) : ℕ → ℕ
  | 0 => pack n ⟨x,y,1⟩
  | t+1 =>
    let s := bits n a x y k t
    let P := dbl n a (unpack n s)
    bif k.testBit (k.log2 - (t+1)) then pack n (mixed n x y P) else pack n P

/-- A unit denominator and the coordinates of the negative base point certify
that multiplying the base point by q gives zero in every prime residue field. -/
def endpoint (n a x y q : ℕ) : Bool :=
  let k := q - 1
  let P := unpack n (bits n a x y k k.log2)
  (Nat.gcd P.z n == 1) && (P.x == x*P.z%n) && ((P.y+y*P.z)%n == 0)

end ProjectiveCert
namespace ProjectiveCert

open WeierstrassCurve
open Hex.ECPP (shortCurve)

private theorem red_lt {n : ℕ} (hn : 0 < n) (a : ℤ) : red n a < n := by
  unfold red
  exact_mod_cast (Int.toNat_lt (Int.emod_nonneg a (by omega : (n : ℤ) ≠ 0))).2
    (Int.emod_lt_of_pos a (by omega))

private theorem unpack_pack {n : ℕ} {P : Triple} (hn : 0 < n) (hx : P.x < n) (hy : P.y < n) :
    unpack n (pack n P) = P := by
  cases P with
  | mk X Y Z =>
    change X < n at hx
    change Y < n at hy
    simp [unpack, pack, Nat.add_mul_div_left _ _ hn, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
      Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]

private theorem castRed {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a : ℤ) :
    ((red n a : ℕ) : ZMod p) = (a : ZMod p) := by
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (Int.emod_add_mul_ediv a n)
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hp
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hn0, zero_mul, add_zero] at h
  simpa [red, ← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg
    (Int.emod_nonneg a (by omega : (n : ℤ) ≠ 0))] using h

private def Rep {p : ℕ} [Fact p.Prime] (a b : ℕ) (P : Triple)
    (A : (shortCurve p a b).toAffine.Point) : Prop :=
  ∃ (x y : ZMod p) (h : (shortCurve p a b).toAffine.Nonsingular x y),
    A = .some _ _ h ∧ (P.x : ZMod p) = x * P.z ∧ (P.y : ZMod p) = y * P.z

private theorem outputZ {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (P : Triple) (V D U : ℤ) :
    ((update n P V D U).z : ZMod p) = P.z * ((D : ZMod p) * (D * D)) := by
  simp [update, castRed hp hn]

private theorem updateRep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P : Triple} {V D U : ℤ} {x y u v : ZMod p}
    (hP : (shortCurve p a b).toAffine.Nonsingular x y)
    (hQ : (shortCurve p a b).toAffine.Nonsingular u v)
    (hx : (P.x : ZMod p) = x * P.z) (hy : (P.y : ZMod p) = y * P.z)
    (hu : (U : ZMod p) = u * P.z)
    (hxy : ¬(x = u ∧ y = (shortCurve p a b).toAffine.negY u v))
    (hs : (shortCurve p a b).toAffine.slope x u y v * D = (V : ZMod p)) :
    Rep a b (update n P V D U) (Affine.Point.some _ _ hP + Affine.Point.some _ _ hQ) := by
  let W := (shortCurve p a b).toAffine
  let s := W.slope x u y v
  change s * D = (V : ZMod p) at hs
  refine ⟨W.addX x u s, W.addY x u y s, W.nonsingular_add hP hQ hxy,
    WeierstrassCurve.Affine.Point.add_some hxy, ?_, ?_⟩ <;>
    simp only [update, castRed hp hn, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast,
      hx, hy, hu, ← hs, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, W, shortCurve] <;> ring

private theorem dblInput {p n a : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n) (P : Triple)
    (hz : ((dbl n a P).z : ZMod p) ≠ 0) :
    (P.z : ZMod p) ≠ 0 ∧ (2 : ZMod p) * P.y ≠ 0 := by
  rw [dbl, outputZ hp hn] at hz
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_ne_zero_iff] at hz
  simp only [mul_ne_zero_iff]
  tauto

private theorem dblRep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P : Triple} {A : (shortCurve p a b).toAffine.Point} (hA : Rep a b P A)
    (hz : ((dbl n a P).z : ZMod p) ≠ 0) : Rep a b (dbl n a P) (A+A) := by
  obtain ⟨x,y,h,rfl,hx,hy⟩ := hA
  obtain ⟨hZ, hY⟩ := dblInput hp hn P hz
  have h2y : (2:ZMod p)*y ≠ 0 := by
    rwa [hy, ← mul_assoc, mul_ne_zero_iff, and_iff_left hZ] at hY
  have hne : y ≠ (shortCurve p a b).toAffine.negY x y := by
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero]
    intro he
    exact h2y (by rw [two_mul]; linear_combination he)
  apply updateRep hp hn h h hx hy (by simpa using hx) (fun he => hne he.2)
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, hx, hy, sub_neg_eq_add, ← two_mul]
  obtain ⟨hTwo,hy0⟩ := mul_ne_zero_iff.mp h2y
  field_simp [hTwo, hy0]
  ring

private theorem mixInput {p n x y : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n) (P : Triple)
    (hz : ((mixed n x y P).z : ZMod p) ≠ 0) :
    (P.z : ZMod p) ≠ 0 ∧ (x : ZMod p)*P.z - P.x ≠ 0 := by
  rw [mixed, outputZ hp hn] at hz
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, mul_ne_zero_iff] at hz
  tauto

private theorem mixRep {p n a b x y : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P : Triple} {A : (shortCurve p a b).toAffine.Point} (hA : Rep a b P A)
    (hQ : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((mixed n x y P).z : ZMod p) ≠ 0) :
    Rep a b (mixed n x y P) (A + .some _ _ hQ) := by
  obtain ⟨u,v,h,rfl,hu,hv⟩ := hA
  obtain ⟨_,hd⟩ := mixInput hp hn P hz
  have hux : u ≠ (x : ZMod p) := by
    rintro rfl
    exact hd (by rw [hu, sub_self])
  apply updateRep hp hn h hQ hu hv (by simp) (fun he => hux he.1)
  rw [WeierstrassCurve.Affine.slope, if_neg hux]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hu, hv]
  field_simp [sub_ne_zero.mpr hux]
  ring

end ProjectiveCert
namespace ProjectiveCert
open Hex.ECPP WeierstrassCurve

private theorem unpackDbl {n : ℕ} (hn : n > 0) (a : ℕ) (P : Triple) :
    unpack n (pack n (dbl n a P)) = dbl n a P :=
  unpack_pack hn (red_lt hn _) (red_lt hn _)

private theorem unpackMixed {n : ℕ} (hn : n > 0) (x y : ℕ) (P : Triple) :
    unpack n (pack n (mixed n x y P)) = mixed n x y P :=
  unpack_pack hn (red_lt hn _) (red_lt hn _)

private theorem bitsRep {p n a b x y k : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : n > 0)
    (hx : x < n) (hy : y < n) (hk : k ≠ 0)
    (hQ : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p)) (t : ℕ)
    (ht : t ≤ k.log2)
    (hz : ((unpack n (bits n a x y k t)).z : ZMod p) ≠ 0) :
    Rep a b (unpack n (bits n a x y k t))
      ((k / 2^(k.log2-t)) • (Affine.Point.some _ _ hQ)) := by
  induction t with
  | zero =>
    rw [bits, unpack_pack hn hx hy] at *
    have hd : k / 2^k.log2 = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using Nat.log2_self_le hk
      · simpa [pow_succ, Nat.mul_comm] using (Nat.lt_log2_self (n := k))
    simp only [Nat.sub_zero, hd, one_smul]
    exact ⟨_, _, hQ, rfl, by simp, by simp⟩
  | succ t ih =>
    let j := k.log2 - (t+1)
    have hj : k.log2-t = j+1 := by dsimp [j]; omega
    let m := k / 2^j
    have he : k / 2^(k.log2-t) = m / 2 := by
      rw [hj, pow_succ, ← Nat.div_div_eq_div_mul]
    rw [bits] at hz ⊢
    by_cases hb : k.testBit j = true
    · simp only [show k.testBit (k.log2-(t+1)) = true from hb, cond_true, unpackMixed hn] at hz ⊢
      have hzD := (mixInput hp hn _ hz).1
      have hR := ih (by omega) (dblInput hp hn _ hzD).1
      have hS := mixRep hp hn (dblRep hp hn hR hzD) hQ hz
      rw [he] at hS
      have hbit : m % 2 = 1 := by simpa [m, Nat.testBit_eq_decide_div_mod_eq] using hb
      have hm : m = m/2 + m/2 + 1 := by omega
      change Rep _ _ _ (m • _) 
      rw [hm, add_smul, add_smul, one_smul]
      exact hS
    · have hb' : k.testBit (k.log2-(t+1)) = false := Bool.eq_false_iff.mpr hb
      simp only [hb', cond_false, unpackDbl hn] at hz ⊢
      have hR := ih (by omega) (dblInput hp hn _ hz).1
      have hS := dblRep hp hn hR hz
      rw [he] at hS
      have hbit : m % 2 ≠ 1 := by simpa [m, Nat.testBit_eq_decide_div_mod_eq] using hb
      have hm : m = m/2 + m/2 := by omega
      change Rep _ _ _ (m • _)
      rw [hm, add_smul]
      exact hS

private theorem ecPrime (n a b x y u q : ℕ) (hq : q.Prime)
    (hn : 3 < n) (hm : n%6 = 1 ∨ n%6 = 5) (hx : x < n) (hy : y < n)
    (hcurve : onCurve n a b x y = true) (hd : (4*a*a*a+27*b*b)*u%n = 1)
    (hsize : 2*n.sqrt+1 < q) (hc : endpoint n a x y q = true) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have hp : p ∣ n := Nat.minFac_dvd _
  letI : Fact p.Prime := ⟨prime⟩
  have hsmall : p ≤ n.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime (prime_divisor_gt_three prime hp hm) hp hd
  have hQ := WeierstrassCurve.Affine.equation_iff_nonsingular.mp (onCurve_reduced hp hcurve)
  let Q := Affine.Point.some _ _ hQ
  let k := q-1
  let P := unpack n (bits n a x y k k.log2)
  change ((Nat.gcd P.z n == 1) && (P.x == x*P.z%n) && ((P.y+y*P.z)%n == 0))=true at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hz : (P.z : ZMod p) ≠ 0 := by
    intro z
    have : p ∣ P.z := (ZMod.natCast_eq_zero_iff ..).mp z
    exact prime.not_dvd_one (hc.1.1 ▸ Nat.dvd_gcd this hp)
  have hR := bitsRep hp (by omega) hx hy (show k ≠ 0 by dsimp [k]; have := hq.two_le; omega)
    hQ k.log2 le_rfl hz
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at hR
  obtain ⟨X,Y,hXY,hs,hX,hY⟩ := hR
  have hX' := congrArg (fun z : ℕ => (z : ZMod p)) hc.1.2
  have hY' := congrArg (fun z : ℕ => (z : ZMod p)) hc.2
  change (P.x : ZMod p) = X * P.z at hX
  change (P.y : ZMod p) = Y * P.z at hY
  simp only [cast_mod hp, Nat.cast_mul, hX] at hX'
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, hY, ← add_mul] at hY'
  have ex : X = (x : ZMod p) := mul_right_cancel₀ hz hX'
  have ey : Y = -(y : ZMod p) := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hY').resolve_right hz)
  have hneg : k • Q = -Q := by
    rw [hs]
    subst X
    subst Y
    change _ = -Affine.Point.some _ _ hQ
    rw [Affine.Point.neg_some hQ, Affine.Point.some.injEq]
    simp [Affine.negY, shortCurve]
  have hzero : q • Q = 0 := by
    have he : q = k+1 := by dsimp [k]; have := hq.two_le; omega
    rw [he, succ_nsmul, hneg, neg_add_cancel]
  have hl := prime_order_le_card hq (Affine.Point.some_ne_zero hQ) hzero
  have hu := card_short_le p a b
  omega

end ProjectiveCert
namespace ProjectiveCert
open Hex.ECPP

private def validate (n a x y u q : ℕ) :=
  let b := red n ((y : ℤ)*y - (x : ℤ)*x*x - a*(x : ℤ))
  decide (3 < n ∧ (n % 6 = 1 ∨ n % 6 = 5) ∧ x < n ∧ y < n) &&
    onCurve n a b x y && ((4*a*a*a+27*b*b)*u%n == 1) &&
    decide (2*n.sqrt+1 < q) && endpoint n a x y q

theorem byCurve (n a x y u q : ℕ) (hq : q.Prime) (h : validate n a x y u q = true) :
    n.Prime := by
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn,hm,hx,hy⟩,hcurve⟩,hd⟩,hs⟩,hc⟩ := h
  exact ecPrime n a _ x y u q hq hn hm hx hy hcurve hd hs hc

end ProjectiveCert
namespace PartialOrderPrime


def powMod (b n : ℕ) : ℕ → ℕ → ℕ
  | 0, e => b ^ e % n
  | k+1, e =>
    if e = 0 then 1 % n else
      ((powMod b n k (e / 16)) ^ 16 * b ^ (e % 16)) % n

theorem powMod_eq (b n k e : ℕ) : powMod b n k e = b ^ e % n := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [powMod]
    split
    · rename_i h
      simp [h]
    · rw [ih, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
      congr 2
      omega

def test (N b : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) &&
  (powMod b N 200 F == 1) &&
  L.all (fun x => Nat.gcd (powMod b N 200 (F/x.1) + N - 1) N == 1)

theorem sound {N b : ℕ} {L : List (ℕ × ℕ)} (h : test N b L = true)
    (hL : ∀ x ∈ L, x.1.Prime) : N.Prime := by
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  change (decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) && (powMod b N 200 F == 1) &&
    L.all (fun x => Nat.gcd (powMod b N 200 (F/x.1) + N - 1) N == 1)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,powMod_eq] at h
  obtain ⟨⟨⟨hN,hF,hsize⟩,hpow⟩,hfac⟩ := h
  by_contra hcomp
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ N := Nat.minFac_dvd _
  have hn0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have reduce (v : ℕ) : ((v % N : ℕ) : ZMod r) = (v : ZMod r) := by
    have he := Nat.mod_add_div v N
    have he' := congrArg (fun x : ℕ => (x : ZMod r)) he
    simpa only [Nat.cast_add,Nat.cast_mul,hn0,zero_mul,add_zero] using he'
  have hpw : (b : ZMod r)^F = 1 := by
    rw [← Nat.cast_pow,← reduce,hpow,Nat.cast_one]
  have hne : (b : ZMod r) ≠ 0 := by
    intro he;rw [he,zero_pow hF.ne'] at hpw;exact zero_ne_one hpw
  have hor : orderOf (b : ZMod r) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hpw
    intro q hq hqd he
    obtain ⟨v,hv,hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have hqx : q=x.1 := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqv)
    subst q
    let z := b^(F/x.1)%N
    have hz : (z : ZMod r) = 1 := by dsimp [z];rw [reduce,Nat.cast_pow];exact he
    have hd' : r ∣ z+N-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,hz,hn0];ring
    have hh := Nat.dvd_gcd hd' hd
    change r ∣ Nat.gcd (b^(F/x.1)%N+N-1) N at hh
    rw [hfac x hx] at hh
    exact hr.not_dvd_one hh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hne
  rw [hor] at hdiv
  have hlt := Nat.le_of_dvd (by have := hr.two_le;omega : 0 < r-1) hdiv
  have hsq : r^2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have hh : F < r := by omega
  have hh' : F^2 < r^2 := Nat.pow_lt_pow_left hh (by decide)
  omega

end PartialOrderPrime

namespace PrimorialPrefix

def PrimeFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | x :: xs => x.1.Prime ∧ PrimeFactors xs

theorem everyFactor (fs : List (ℕ × ℕ)) (h : PrimeFactors fs) : ∀ j ∈ fs, j.1.Prime := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact ih h.2 _ hj

theorem byOrder (p g : ℕ) (fs : List (ℕ × ℕ))
    (h : PartialOrderPrime.test p g fs = true) (hfs : PrimeFactors fs) : p.Prime :=
  PartialOrderPrime.sound h (everyFactor fs hfs)

open OMA.S_oeis_a295741

private def HasWitness (i : ℕ) :=
  ∃ d, d ∣ primorial (pr i) ∧ (d + primorial (pr i) / d).Prime ∧ d < pr i ^ 2

private theorem certifyRow (i p P d q : ℕ)
    (hp : p.Prime) (hc : Nat.count Nat.Prime p = i - 1) (hP : primorial p = P)
    (hd : d ∣ P) (hs : d + P / d = q) (hq : q.Prime) (hlt : d < p ^ 2) : HasWitness i := by
  have he : pr i = p := by
    unfold pr
    rw [← hc]
    exact Nat.nth_count hp
  unfold HasWitness
  rw [he, hP]
  exact ⟨d, hd, hs ▸ hq, hlt⟩

private def prefixData : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n+1 =>
    let prev := prefixData n
    let test := @decide n.Prime (decidable_of_iff' _ Nat.prime_def_le_sqrt)
    bif test then (prev.1 + 1, prev.2 * n) else prev

private theorem prefixData_spec (m : ℕ) :
    prefixData m = (Nat.count Nat.Prime m, ∏ k ∈ (Finset.range m).filter Nat.Prime, k) := by
  induction m with
  | zero => simp [prefixData]
  | succ m ih =>
    rw [prefixData, ih, Nat.count_succ, Finset.range_add_one, Finset.filter_insert]
    by_cases hm : m.Prime
    · simp [hm, Finset.prod_insert, Nat.mul_comm]
    · simp [hm]

private theorem witnessOfData (i p P d q : ℕ) (hp : p.Prime)
    (hdata : prefixData (p+1) = (i,P))
    (hd : d ∣ P) (hs : d + P / d = q) (hq : q.Prime) (hlt : d < p^2) : HasWitness i := by
  rw [prefixData_spec] at hdata
  have hc := congrArg Prod.fst hdata
  change Nat.count Nat.Prime (p+1) = i at hc
  rw [Nat.count_succ_eq_succ_count hp] at hc
  exact certifyRow i p P d q hp (by omega) (congrArg Prod.snd hdata) hd hs hq hlt

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem cases36 (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 36) : HasWitness n := by
  interval_cases n
  · have cert0 : Nat.Prime 3 :=
      by norm_num1
    exact witnessOfData _ 2 2 1 3
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert0 (by decide +kernel)
  · have cert0 : Nat.Prime 7 :=
      by norm_num1
    exact witnessOfData _ 3 6 1 7
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert0 (by decide +kernel)
  · have cert0 : Nat.Prime 31 :=
      by norm_num1
    exact witnessOfData _ 5 30 1 31
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert0 (by decide +kernel)
  · have cert0 : Nat.Prime 211 :=
      by norm_num1
    exact witnessOfData _ 7 210 1 211
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert0 (by decide +kernel)
  · have cert0 : Nat.Prime 2311 :=
      by norm_num1
    exact witnessOfData _ 11 2310 1 2311
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert0 (by decide +kernel)
  · have cert0 : Nat.Prime 15017 :=
      by norm_num1
    exact witnessOfData _ 13 30030 2 15017
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert0 (by decide +kernel)
  · have cert0 : Nat.Prime 102107 :=
      by norm_num1
    exact witnessOfData _ 17 510510 5 102107
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert0 (by decide +kernel)
  · have cert0 : Nat.Prime 80831 :=
      by norm_num1
    have cert1 : Nat.Prime 1616621 :=
      byOrder _ 1048576 [(80831, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    exact witnessOfData _ 19 9699690 6 1616621
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert1 (by decide +kernel)
  · have cert0 : Nat.Prime 109 :=
      by norm_num1
    have cert1 : Nat.Prime 41 :=
      by norm_num1
    have cert2 : Nat.Prime 464777 :=
      byOrder _ 30009 [(109, 1), (41, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x15469b1 :=
      byOrder _ 4256664 [(464777, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    exact witnessOfData _ 23 0xd4c2086 10 0x15469b1
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert3 (by decide +kernel)
  · have cert0 : Nat.Prime 103231 :=
      by norm_num1
    have cert1 : Nat.Prime 0xc0cfd799 :=
      byOrder _ 0x14d34742 [(103231, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    exact witnessOfData _ 29 0x1819faf2e 2 0xc0cfd799
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert1 (by decide +kernel)
  · have cert0 : Nat.Prime 31 :=
      by norm_num1
    have cert1 : Nat.Prime 29 :=
      by norm_num1
    have cert2 : Nat.Prime 23 :=
      by norm_num1
    have cert3 : Nat.Prime 19 :=
      by norm_num1
    have cert4 : Nat.Prime 17 :=
      by norm_num1
    have cert5 : Nat.Prime 0x2eb2563693 :=
      byOrder _ 0x19ea6045c0 [(31, 1), (29, 1), (23, 1), (19, 1), (17, 1)] (by decide +kernel) ⟨cert0, cert1, cert2, cert3, cert4, trivial⟩
    exact witnessOfData _ 31 0x2eb2563692 1 0x2eb2563693
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert5 (by decide +kernel)
  · have cert0 : Nat.Prime 2377 :=
      by norm_num1
    have cert1 : Nat.Prime 1307 :=
      by norm_num1
    have cert2 : Nat.Prime 0x84e7e1af0f :=
      byOrder _ 0x611420df57 [(2377, 1), (1307, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    exact witnessOfData _ 37 0x6bfc675e31a 13 0x84e7e1af0f
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert2 (by decide +kernel)
  · have cert0 : Nat.Prime 238451 :=
      by norm_num1
    have cert1 : Nat.Prime 1430707 :=
      byOrder _ 64 [(238451, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x417e191 :=
      byOrder _ 0xbc61a4 [(1430707, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x1927e3b765c9 :=
      byOrder _ 0x11ebf2c22edc [(0x417e191, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    exact witnessOfData _ 41 0x114b6c8e15f2a 11 0x1927e3b765c9
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert3 (by decide +kernel)
  · have cert0 : Nat.Prime 2551 :=
      by norm_num1
    have cert1 : Nat.Prime 459181 :=
      byOrder _ 232709 [(2551, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 3389 :=
      by norm_num1
    have cert3 : Nat.Prime 0x46d35b08ec2b :=
      byOrder _ 0xba747480422 [(459181, 1), (3389, 1)] (by decide +kernel) ⟨cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 0x6a3d088d62409 :=
      byOrder _ 0x1000000 [(0x46d35b08ec2b, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    exact witnessOfData _ 43 0x2e7ab3bddafc0e 7 0x6a3d088d62409
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert4 (by decide +kernel)
  · have cert0 : Nat.Prime 41077 :=
      by norm_num1
    have cert1 : Nat.Prime 0xc75157 :=
      byOrder _ 0xc49171 [(41077, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0xadd33dc16f :=
      byOrder _ 0x856d3be0ce [(0xc75157, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0xb8b0719d85f1 :=
      byOrder _ 0x3dbe88c0301d [(0xadd33dc16f, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x444437fed9a234b :=
      byOrder _ 0x215597ae4fca92a [(0xb8b0719d85f1, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    exact witnessOfData _ 47 0x88886ffdb344692 2 0x444437fed9a234b
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert4 (by decide +kernel)
  · have cert0 : Nat.Prime 77509 :=
      by norm_num1
    have cert1 : Nat.Prime 0x576d4a9d :=
      byOrder _ 0x136a59ec [(77509, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x17885292f5b037 :=
      byOrder _ 0x84feb707ac7c [(0x576d4a9d, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x11a63dee3844295 :=
      byOrder _ 4096 [(0x17885292f5b037, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0xb07e6b4e32a99d3 :=
      byOrder _ 1024 [(0x11a63dee3844295, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    exact witnessOfData _ 53 0x1c443f2f861d29c3a 41 0xb07e6b4e32a99d3
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert4 (by decide +kernel)
  · have cert0 : Nat.Prime 30391 :=
      by norm_num1
    have cert1 : Nat.Prime 2999 :=
      by norm_num1
    have cert2 : Nat.Prime 1319 :=
      by norm_num1
    have cert3 : Nat.Prime 0x3aebab7d46c17d :=
      byOrder _ 0xd930db632c13 [(30391, 1), (2999, 1), (1319, 1)] (by decide +kernel) ⟨cert0, cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 0x341dd47f9f45c500b1 :=
      byOrder _ 0x2a722a66d9b7bcc002 [(0x3aebab7d46c17d, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    exact witnessOfData _ 59 0x683ba8ff3e8b8a015e 2 0x341dd47f9f45c500b1
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert4 (by decide +kernel)
  · have cert0 : Nat.Prime 102043 :=
      by norm_num1
    have cert1 : Nat.Prime 3061291 :=
      byOrder _ 2289974 [(102043, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 46831 :=
      by norm_num1
    have cert3 : Nat.Prime 0x27474f4d026ac033b :=
      byOrder _ 0x2509e7290df1ae035 [(3061291, 1), (46831, 1)] (by decide +kernel) ⟨cert1, cert2, trivial⟩
    exact witnessOfData _ 61 0x18d63744d1e73fe25366 2590 0x27474f4d026ac033b
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert3 (by decide +kernel)
  · have cert0 : Nat.Prime 33797 :=
      by norm_num1
    have cert1 : Nat.Prime 0x312f5cf :=
      byOrder _ 5383045 [(33797, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 113 :=
      by norm_num1
    have cert3 : Nat.Prime 19 :=
      by norm_num1
    have cert4 : Nat.Prime 11 :=
      by norm_num1
    have cert5 : Nat.Prime 0x105a057 :=
      byOrder _ 64 [(113, 1), (19, 1), (11, 3)] (by decide +kernel) ⟨cert2, cert3, cert4, trivial⟩
    have cert6 : Nat.Prime 0x50ebdf3fc47486721 :=
      byOrder _ 0x47dedae27971b8d9 [(0x312f5cf, 1), (0x105a057, 1)] (by decide +kernel) ⟨cert1, cert5, trivial⟩
    have cert7 : Nat.Prime 0x14cd017cd631abe725d8f :=
      byOrder _ 0xb21908b4d720a12ebff2 [(0x50ebdf3fc47486721, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    exact witnessOfData _ 67 0x680107702ef85b83bd3b2 5 0x14cd017cd631abe725d8f
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert7 (by decide +kernel)
  · have cert0 : Nat.Prime 1321 :=
      by norm_num1
    have cert1 : Nat.Prime 401 :=
      by norm_num1
    have cert2 : Nat.Prime 3178327 :=
      byOrder _ 64 [(1321, 1), (401, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x9935271d37 :=
      byOrder _ 0x460210059a [(3178327, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 104327 :=
      by norm_num1
    have cert5 : Nat.Prime 3129811 :=
      byOrder _ 216651 [(104327, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x16a3c662d5 :=
      byOrder _ 0xa0fb346c5 [(3129811, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x6c64a77563368222e619 :=
      byOrder _ 256 [(0x9935271d37, 1), (0x16a3c662d5, 1)] (by decide +kernel) ⟨cert3, cert6, trivial⟩
    have cert8 : Nat.Prime 0x5c4db699f67c6ad1b7f14b :=
      byOrder _ 0xa689d0d0d2479d0a50549 [(0x6c64a77563368222e619, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    exact witnessOfData _ 71 0x1cd849101d06e161897b65e 5 0x5c4db699f67c6ad1b7f14b
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert8 (by decide +kernel)
  · have cert0 : Nat.Prime 28057 :=
      by norm_num1
    have cert1 : Nat.Prime 9859 :=
      by norm_num1
    have cert2 : Nat.Prime 0x319bcf29faa07 :=
      byOrder _ 0x6bd8887dd763 [(28057, 1), (9859, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x2bde44732c25216f0116559d :=
      byOrder _ 0x1a8e4c8a5baa7fd9ed1d7c40 [(0x319bcf29faa07, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    exact witnessOfData _ 73 0x839acd59846f644d034300ce 3 0x2bde44732c25216f0116559d
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert3 (by decide +kernel)
  · have cert0 : Nat.Prime 30893 :=
      by norm_num1
    have cert1 : Nat.Prime 0x203b34f :=
      byOrder _ 0x16df6b4 [(30893, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x376dd1c9bd :=
      byOrder _ 0x1d48a48c8e [(0x203b34f, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x3a5843643187bff13 :=
      byOrder _ 0x33759fb5473d7afa0 [(0x376dd1c9bd, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0xcbdbb68faf06e6a97d85e859 :=
      byOrder _ 0x451ed408627d7a9242949c27 [(0x3a5843643187bff13, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    exact witnessOfData _ 79 0x289cc55e9fde5ff3c401ad3f92 51 0xcbdbb68faf06e6a97d85e859
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert4 (by decide +kernel)
  · have cert0 : Nat.Prime 1091 :=
      by norm_num1
    have cert1 : Nat.Prime 17 :=
      by norm_num1
    have cert2 : Nat.Prime 0x498bbdb :=
      byOrder _ 0x3ff6957 [(1091, 1), (17, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x62dcf85c37 :=
      byOrder _ 0x25b1b4517b [(0x498bbdb, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x33591579121b6eb :=
      byOrder _ 0x182570eb1ad0110 [(0x62dcf85c37, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x1511532f7c88282cda7a7845c79 :=
      byOrder _ 0x1153dde110787895c016f086ff4 [(0x33591579121b6eb, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    exact witnessOfData _ 83 0xd2ad3fdadd5191c088c8b2b9c56 10 0x1511532f7c88282cda7a7845c79
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert5 (by decide +kernel)
  · have cert0 : Nat.Prime 10321 :=
      by norm_num1
    have cert1 : Nat.Prime 0xc66ead :=
      byOrder _ 0xc04c48 [(10321, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 60761 :=
      by norm_num1
    have cert3 : Nat.Prime 0xb0c9b428c58f :=
      byOrder _ 0xc2aa71d3113 [(0xc66ead, 1), (60761, 1)] (by decide +kernel) ⟨cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 54167 :=
      by norm_num1
    have cert5 : Nat.Prime 0x38d7254eef8fc01be353edf2bb :=
      byOrder _ 0x1b7bc85967b04da1e0a5743d81 [(0xb0c9b428c58f, 1), (54167, 1)] (by decide +kernel) ⟨cert3, cert4, trivial⟩
    exact witnessOfData _ 89 0x493e3b3316f15babef8dc622959e6 5278 0x38d7254eef8fc01be353edf2bb
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert5 (by decide +kernel)
  · have cert0 : Nat.Prime 281 :=
      by norm_num1
    have cert1 : Nat.Prime 233 :=
      by norm_num1
    have cert2 : Nat.Prime 0x1d18d53 :=
      byOrder _ 4 [(281, 1), (233, 2)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x1818908bd :=
      byOrder _ 0x11c346fe9 [(0x1d18d53, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x1191302e2040a377 :=
      byOrder _ 0x8a9f27af0ac0bc2 [(0x1818908bd, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x11150c239230c323288698f7 :=
      byOrder _ 0xc45599ef96e72c77c1abb68 [(0x1191302e2040a377, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x1fb7851068cacd694fbc4015d55ca3 :=
      byOrder _ 0x924b68810ae148c31bcf5d91b6ec8 [(0x11150c239230c323288698f7, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    exact witnessOfData _ 97 0x1bc0946e5bb173bc25c4b8131ab1026 14 0x1fb7851068cacd694fbc4015d55ca3
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert6 (by decide +kernel)
  · have cert0 : Nat.Prime 28499 :=
      by norm_num1
    have cert1 : Nat.Prime 0x1391971 :=
      byOrder _ 9635351 [(28499, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x59a2c293ab :=
      byOrder _ 0x4f4203f472 [(0x1391971, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0xd1f496b91d25607d7 :=
      byOrder _ 0x943fe930795b921c5 [(0x59a2c293ab, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x4bc1952d3f7c9cca3d9587c5725fbcb :=
      byOrder _ 0x1367e89214372db94abe44435d63342 [(0xd1f496b91d25607d7, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    exact witnessOfData _ 101 0xaf2fa8f8a2d02a93ae69c9f8987d5efe 37 0x4bc1952d3f7c9cca3d9587c5725fbcb
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert4 (by decide +kernel)
  · have cert0 : Nat.Prime 33911 :=
      by norm_num1
    have cert1 : Nat.Prime 0x228a075 :=
      byOrder _ 1460136 [(33911, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x8a281d5 :=
      byOrder _ 16 [(0x228a075, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x2288cc287d219 :=
      byOrder _ 0x15dc39f27e97d [(0x8a281d5, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 23173 :=
      by norm_num1
    have cert5 : Nat.Prime 1879 :=
      by norm_num1
    have cert6 : Nat.Prime 0x2e23e6ee31d :=
      byOrder _ 0x2ccd7f0b39d [(23173, 1), (1879, 1)] (by decide +kernel) ⟨cert4, cert5, trivial⟩
    have cert7 : Nat.Prime 0x70c6ae600f3601cf11e0e6d1a22a4ec0f :=
      byOrder _ 0x2d9015ce9744b467c25a29ade0c0401e6 [(0x2288cc287d219, 1), (0x2e23e6ee31d, 1)] (by decide +kernel) ⟨cert3, cert6, trivial⟩
    exact witnessOfData _ 103 0x467c2cfc0981c1216b2c9043055a713832 10 0x70c6ae600f3601cf11e0e6d1a22a4ec0f
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert7 (by decide +kernel)
  · have cert0 : Nat.Prime 3517 :=
      by norm_num1
    have cert1 : Nat.Prime 1259087 :=
      byOrder _ 38307 [(3517, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 7554523 :=
      byOrder _ 64 [(1259087, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0xeb0c708f :=
      byOrder _ 0xd031891d [(7554523, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 9437 :=
      by norm_num1
    have cert5 : Nat.Prime 0x4a31ce5 :=
      byOrder _ 0xc1e153 [(9437, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x128c7395 :=
      byOrder _ 16 [(0x4a31ce5, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x472ebb9aa63551769b :=
      byOrder _ 0x306a0a67e1130c3a65 [(0xeb0c708f, 1), (0x128c7395, 1)] (by decide +kernel) ⟨cert3, cert6, trivial⟩
    have cert8 : Nat.Prime 0x13e571f3f3e0fb2b14c6fa1 :=
      byOrder _ 0x113a6748be3278fc340fa76 [(0x472ebb9aa63551769b, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0xabd9fb24dcd03a3cd78d41686fc13 :=
      byOrder _ 0x7cb075b14a844e34e9a72ca4e79c0 [(0x13e571f3f3e0fb2b14c6fa1, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0x60b0e8604eaeb6e25b39d997040fc2b323 :=
      byOrder _ 0xc6737ca3200958d2cee6b7812a8da2635 [(0xabd9fb24dcd03a3cd78d41686fc13, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    exact witnessOfData _ 107 0x1d75e6cd57f93bb8f7cba04c033ccd527ce6 78 0x60b0e8604eaeb6e25b39d997040fc2b323
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert10 (by decide +kernel)
  · have cert0 : Nat.Prime 307 :=
      by norm_num1
    have cert1 : Nat.Prime 59 :=
      by norm_num1
    have cert2 : Nat.Prime 0x3b48b69 :=
      byOrder _ 0x1254b6f [(307, 1), (59, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x18670e2587 :=
      byOrder _ 0x15871703c5 [(0x3b48b69, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 240089 :=
      by norm_num1
    have cert5 : Nat.Prime 0x179c2bc1425458ab1b6b91 :=
      byOrder _ 0x5248a07fa69d4e866934 [(0x18670e2587, 1), (240089, 1)] (by decide +kernel) ⟨cert3, cert4, trivial⟩
    have cert6 : Nat.Prime 0x10d7921fcf669c7c3b4c3cf272c599 :=
      byOrder _ 0x42ac6253a6b99eb9c476d2c51e213 [(0x179c2bc1425458ab1b6b91, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x7e8cbd6069809191158163a3d66b53b5907 :=
      byOrder _ 0x195a984261db963f20b3d6302981762db13 [(0x10d7921fcf669c7c3b4c3cf272c599, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x6ebb25b45c507f5ef2d1372f5b9de93ede63 :=
      byOrder _ 16384 [(0x7e8cbd6069809191158163a3d66b53b5907, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    exact witnessOfData _ 109 0xc8b33456e751e6dc181b3405d60e36c1f2dee 29 0x6ebb25b45c507f5ef2d1372f5b9de93ede63
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert8 (by decide +kernel)
  · have cert0 : Nat.Prime 4297 :=
      by norm_num1
    have cert1 : Nat.Prime 2081 :=
      by norm_num1
    have cert2 : Nat.Prime 0x2a629286f7 :=
      byOrder _ 0x19d66b154a [(4297, 1), (2081, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x269b0dc6b15eac72369 :=
      byOrder _ 0x9ccb1c87ba2997e973 [(0x2a629286f7, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 96337 :=
      by norm_num1
    have cert5 : Nat.Prime 0x64599a2b73a8f36e0c0d9a02eb071b60f97d9 :=
      byOrder _ 0x246e96a88a968974f2a45e80f9f94545f91fb [(0x269b0dc6b15eac72369, 1), (96337, 1)] (by decide +kernel) ⟨cert3, cert4, trivial⟩
    exact witnessOfData _ 113 0x58971a1a5c1b26e726a401f6937c462b9c3460e 226 0x64599a2b73a8f36e0c0d9a02eb071b60f97d9
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert5 (by decide +kernel)
  · have cert0 : Nat.Prime 21817 :=
      by norm_num1
    have cert1 : Nat.Prime 0x1e8b2dd :=
      byOrder _ 0x1a35981 [(21817, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x4d3d34f9df :=
      byOrder _ 0x395a9e8b2e [(0x1e8b2dd, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x7c51197bfdf6cb369 :=
      byOrder _ 0x13d98de4b4ce4edc8 [(0x4d3d34f9df, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x122e1c2a11f3c757caaf1 :=
      byOrder _ 0x117b3c030c5d1efc4f040 [(0x7c51197bfdf6cb369, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x16b9a3349670b92dbd5ad5 :=
      byOrder _ 1048576 [(0x122e1c2a11f3c757caaf1, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0xc954815b2cb3d8abeac4d1873041321 :=
      byOrder _ 0x2b5b12a9646539ec43951474fd14c68 [(0x16b9a3349670b92dbd5ad5, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x16c1cb0a1e06c920f8aea4be03a29288627d :=
      byOrder _ 0xe3afc704f584bc3887f0987ccdcaec6c19f [(0xc954815b2cb3d8abeac4d1873041321, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x19ec82eb66747ade2f49f26af4e4122c9d31a53 :=
      byOrder _ 0x14eb46f2b792551a390a05a7dc8eeabf078c19d [(0x16c1cb0a1e06c920f8aea4be03a29288627d, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    exact witnessOfData _ 127 0x2bf2f5f313b1784cac2b5cf9532aa6cfa27dfc0f2 434 0x19ec82eb66747ade2f49f26af4e4122c9d31a53
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert8 (by decide +kernel)
  · have cert0 : Nat.Prime 41759 :=
      by norm_num1
    have cert1 : Nat.Prime 5846261 :=
      byOrder _ 1451339 [(41759, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0xe0a10493beb :=
      byOrder _ 0xc75fa86498f [(5846261, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x93214c7f7261dcd7bb97f :=
      byOrder _ 0x2ff77f52848fbef1ca34e [(0xe0a10493beb, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x42acf86c17a98aaca5771f28d8206b1f :=
      byOrder _ 0x20ac9521552687d44137d7d9a4968eba [(0x93214c7f7261dcd7bb97f, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x8580d4daf84c12297697042a0db34725d8d28f95 :=
      byOrder _ 0x1c0d17120892d794070998f3ba49e593d9aa0ab9 [(0x42acf86c17a98aaca5771f28d8206b1f, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    exact witnessOfData _ 131 0x167d53db6313d08f3c1a3093958ed35c402677fbbd6 690 0x8580d4daf84c12297697042a0db34725d8d28f95
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert5 (by decide +kernel)
  · have cert0 : Nat.Prime 673 :=
      by norm_num1
    have cert1 : Nat.Prime 347 :=
      by norm_num1
    have cert2 : Nat.Prime 0xacd32d9 :=
      byOrder _ 0x48e9f11 [(673, 1), (347, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 2417 :=
      by norm_num1
    have cert4 : Nat.Prime 4292593 :=
      byOrder _ 2926112 [(2417, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x17a8d68c8c6c91e5aa5ab :=
      byOrder _ 0x10c3d76c5969330fcffc7 [(0xacd32d9, 1), (4292593, 1)] (by decide +kernel) ⟨cert2, cert4, trivial⟩
    have cert6 : Nat.Prime 0x14054586bd908ee39bc281bcbddf9d423 :=
      byOrder _ 0xbac14fd7d74ecc7ee1b53669608105f [(0x17a8d68c8c6c91e5aa5ab, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x92b7b55a4968e2e36386491825054a7e658d3f82b03 :=
      byOrder _ 0x61b854df7b03f388052dd8de7b8618d44f4aa11a5ee [(0x14054586bd908ee39bc281bcbddf9d423, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    exact witnessOfData _ 137 0xc0911e068059a9ca72a03fefb096f1c5e549635b8586 21 0x92b7b55a4968e2e36386491825054a7e658d3f82b03
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert7 (by decide +kernel)
  · have cert0 : Nat.Prime 29867 :=
      by norm_num1
    have cert1 : Nat.Prime 1097 :=
      by norm_num1
    have cert2 : Nat.Prime 0xc34a0c2d :=
      byOrder _ 0x7609d9de [(29867, 1), (1097, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x18694185b :=
      byOrder _ 4 [(0xc34a0c2d, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x1df11a5df9f :=
      byOrder _ 0x111b66c8ad7 [(0x18694185b, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x25ca7aa374a1265 :=
      byOrder _ 0x19ba18b830962d6 [(0x1df11a5df9f, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 131441 :=
      by norm_num1
    have cert7 : Nat.Prime 70229 :=
      by norm_num1
    have cert8 : Nat.Prime 0x21b319ab8d67 :=
      byOrder _ 0x15bd9234b9e9 [(131441, 1), (70229, 1)] (by decide +kernel) ⟨cert6, cert7, trivial⟩
    have cert9 : Nat.Prime 0xd98573fdc67a0f4a8ae87864f81838db :=
      byOrder _ 0x94e1393d2d1ad053564d77f70267225c [(0x25ca7aa374a1265, 1), (0x21b319ab8d67, 1)] (by decide +kernel) ⟨cert5, cert8, trivial⟩
    have cert10 : Nat.Prime 0xd3047b0071815c027fd639ff6f3f3b73cfb59 :=
      byOrder _ 0xbf71cd150ca723e2c88ba33ee8ebb456121ff [(0xd98573fdc67a0f4a8ae87864f81838db, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    have cert11 : Nat.Prime 0x8f9e318573205c4ac0f8a1b0dfbb4382f006a889aa1 :=
      byOrder _ 0x6ea445cbf40c8dfd9f2b8834333f8194d9f54afbd51 [(0xd3047b0071815c027fd639ff6f3f3b73cfb59, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    exact witnessOfData _ 139 0x688ecb4d87b0af30ec3d02b724e1f546737ed8f2b17fc2 2982 0x8f9e318573205c4ac0f8a1b0dfbb4382f006a889aa1
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert11 (by decide +kernel)
  · have cert0 : Nat.Prime 877 :=
      by norm_num1
    have cert1 : Nat.Prime 313 :=
      by norm_num1
    have cert2 : Nat.Prime 0x20fc1f7 :=
      byOrder _ 0x1f7f05e [(877, 1), (313, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x36a194119 :=
      byOrder _ 0x19afbd0b2 [(0x20fc1f7, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x1310f40501199 :=
      byOrder _ 0x52e8011b61fd [(0x36a194119, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x44a64c10a92a43c77044f :=
      byOrder _ 0x397cbb38fdbf935494737 [(0x1310f40501199, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x1fdce0563a23903b293384eaa3315860d :=
      byOrder _ 0x12dcecd1ebc6591121cf255258cdb9c4 [(0x44a64c10a92a43c77044f, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x24f4a49dd0165e7c3f00a6be353101f0bed0df07ca453 :=
      byOrder _ 0xebce95b4bb60205473eacc5b4895f79e0bd8a624a468 [(0x1fdce0563a23903b293384eaa3315860d, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    exact witnessOfData _ 149 0x3cdb1c541ff9d5f7797f8294987783c20138d445414f5bea 6745 0x24f4a49dd0165e7c3f00a6be353101f0bed0df07ca453
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert7 (by decide +kernel)
  · have cert0 : Nat.Prime 509 :=
      by norm_num1
    have cert1 : Nat.Prime 61 :=
      by norm_num1
    have cert2 : Nat.Prime 4098469 :=
      byOrder _ 1236407 [(509, 1), (61, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0xfa2695 :=
      byOrder _ 16 [(4098469, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 2237 :=
      by norm_num1
    have cert5 : Nat.Prime 0x7b5c8f9a146a8f :=
      byOrder _ 0x576f68e35e5936 [(0xfa2695, 1), (2237, 1)] (by decide +kernel) ⟨cert3, cert4, trivial⟩
    have cert6 : Nat.Prime 0xf64068d21550c344507c75283 :=
      byOrder _ 0x1c22f2085a300cc522e35900c [(0x7b5c8f9a146a8f, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x2e2c13a763ff249ccf1755f7891 :=
      byOrder _ 0x1000000000000 [(0xf64068d21550c344507c75283, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x1c792db0df27941568ba00eb36c2a5419 :=
      byOrder _ 0xab0a31982a52ede993d2e28cda584d65 [(0x2e2c13a763ff249ccf1755f7891, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0xd95286c5c24899474caaedd8447e32c7e4189e3c09 :=
      byOrder _ 0x1627d9278fdabc6d5df12f159645e803cf12c6a6e2 [(0x1c792db0df27941568ba00eb36c2a5419, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0x1c32dbee06c3b2c87f00114ccef226778d161c3f1ef474b :=
      byOrder _ 0xd61db30f062520bdfab8219ceb8e032106982694727a89 [(0xd95286c5c24899474caaedd8447e32c7e4189e3c09, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    exact witnessOfData _ 151 0x23e53db59edc5d34f8aa3605a5ee7eb76eb88534d985cf3706 5214 0x1c32dbee06c3b2c87f00114ccef226778d161c3f1ef474b
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert10 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem cases68 (n : ℕ) (lo : 37 ≤ n) (hi : n ≤ 68) : HasWitness n := by
  interval_cases n
  · have cert0 : Nat.Prime 101987 :=
      by norm_num1
    have cert1 : Nat.Prime 815897 :=
      byOrder _ 256 [(101987, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x14eca290a5 :=
      byOrder _ 0xfabf11705 [(815897, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x1946db613b525 :=
      byOrder _ 0x46cc7da5c9d7 [(0x14eca290a5, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0xacf372cf298514a3 :=
      byOrder _ 0x2131f6f0fb325b9d [(0x1946db613b525, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0xd6f2c88e2b901f77dcbf :=
      byOrder _ 0x74f0921d8f0b2040fa37 [(0xacf372cf298514a3, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x66ddb43eef48a835a54e41329253422d351 :=
      byOrder _ 0x32a1acdc758479130eb33b1837cb13381b1 [(0xd6f2c88e2b901f77dcbf, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x13d027408a0d33c96e1c13dd0cafba95222fd621e8b :=
      byOrder _ 0x12792ec9c6d02ccdb58481b3bc11c9a178542877e61 [(0x66ddb43eef48a835a54e41329253422d351, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0xa713bd7be814501723ad334d7d5abd84572300f5fdc763e5 :=
      byOrder _ 0x6c62a972526076c322baff9e09c21a42448b544080a2dd0f [(0x13d027408a0d33c96e1c13dd0cafba95222fd621e8b, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    exact witnessOfData _ 157 0x160396d8626d25297c80632176c343b67ee729b169671014beae 8635 0xa713bd7be814501723ad334d7d5abd84572300f5fdc763e5
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert8 (by decide +kernel)
  · have cert0 : Nat.Prime 103 :=
      by norm_num1
    have cert1 : Nat.Prime 83 :=
      by norm_num1
    have cert2 : Nat.Prime 3248621 :=
      byOrder _ 2539349 [(103, 1), (83, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 30839 :=
      by norm_num1
    have cert4 : Nat.Prime 0x3f5f3403d6529 :=
      byOrder _ 0x340bc21ab1361 [(3248621, 1), (30839, 1)] (by decide +kernel) ⟨cert2, cert3, trivial⟩
    have cert5 : Nat.Prime 0x8942a59aec7aca79599b93 :=
      byOrder _ 0x2fd9b9bc9613157e66d09c [(0x3f5f3403d6529, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x8b4c9c8bad1d0f6a4e11d41b809 :=
      byOrder _ 0x11005acd369cc9043dd51408a9c [(0x8942a59aec7aca79599b93, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x9a9131ce49ca72e5b53857f64706ecaa3194e7abf :=
      byOrder _ 0x1d64fe7e6ea3473cf4378f8c08d868374eebc337e [(0x8b4c9c8bad1d0f6a4e11d41b809, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x27527f7e7833fe8712f866d1942c9f945de4c30064e2a7d :=
      byOrder _ 0x13904137f479b908b6423651c59b24b4e8a3ab8a9d94615 [(0x9a9131ce49ca72e5b53857f64706ecaa3194e7abf, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x143add3f5c6f1fce15ae73458a2f0509205e14a24fe6eb3d6e5 :=
      byOrder _ 0xc25a4f63cbaa524ccd8a2b22f374863b4f792ba7b5ea31f492 [(0x27527f7e7833fe8712f866d1942c9f945de4c30064e2a7d, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    exact witnessOfData _ 163 0xe04490bc6ab7ea96a45bf1e4e9e541d32cd2f8bf61c9f3d3568ca 2838 0x143add3f5c6f1fce15ae73458a2f0509205e14a24fe6eb3d6e5
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert9 (by decide +kernel)
  · have cert0 : Nat.Prime 54629 :=
      by norm_num1
    have cert1 : Nat.Prime 437033 :=
      byOrder _ 256 [(54629, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x62db50cb1 :=
      byOrder _ 0x60b73d059 [(437033, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x39ec8156fb7 :=
      byOrder _ 0x1bd0fe022f7 [(0x62db50cb1, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x62a6cc48243ad :=
      byOrder _ 0x59e9711057a0b [(0x39ec8156fb7, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x93fa326c365839 :=
      byOrder _ 0x1000000 [(0x62a6cc48243ad, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x24fe8c9b0d960e5 :=
      byOrder _ 16 [(0x93fa326c365839, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x246adc59970fae6267634dd :=
      byOrder _ 0x6c3054b710ca6309a0019a [(0x24fe8c9b0d960e5, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x6468be22532a8a2b4dee4cd6e99c247 :=
      byOrder _ 0x474daccba0583497f21a02399c2cfd2 [(0x246adc59970fae6267634dd, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x34c6301e3ca92b191527160a300e4cbfdf18b :=
      byOrder _ 0x313ee86cde58ff10b690921b5774c84e3a167 [(0x6468be22532a8a2b4dee4cd6e99c247, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0x698c603c795256322a4e2c14601c997fbe317 :=
      byOrder _ 4 [(0x34c6301e3ca92b191527160a300e4cbfdf18b, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    have cert11 : Nat.Prime 0xd94f91b034f2d1f05ef35825be2669f55b4b3cc9d4c2f :=
      byOrder _ 0x85047a55a2091c0aa4113c4b469dd2b7c2733822eb9b [(0x698c603c795256322a4e2c14601c997fbe317, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    have cert12 : Nat.Prime 0x1876406177245f9ab830e76075796e402fdc52af84918cc95f57 :=
      byOrder _ 0x15260a24153fd605160edec32f9a9c79d47ce3b9e6de0024f4c9 [(0xd94f91b034f2d1f05ef35825be2669f55b4b3cc9d4c2f, 1)] (by decide +kernel) ⟨cert11, trivial⟩
    exact witnessOfData _ 167 0x924cba6ae99dfa084537facc54948df0c23da044d8cabe0edd75bc6 24497 0x1876406177245f9ab830e76075796e402fdc52af84918cc95f57
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert12 (by decide +kernel)
  · have cert0 : Nat.Prime 84191 :=
      by norm_num1
    have cert1 : Nat.Prime 509 :=
      by norm_num1
    have cert2 : Nat.Prime 0x24b7f66b8c7 :=
      byOrder _ 0x1471f029b4e [(84191, 1), (509, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x125bfb35c639 :=
      byOrder _ 256 [(0x24b7f66b8c7, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0xd1ccb0efba2e7235598d89 :=
      byOrder _ 0x1c9acd6df80e84ccac49ab [(0x125bfb35c639, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x89ab415dbaab80c4d67cd2153e5 :=
      byOrder _ 0x74682074bbe500908d6e425d1dc [(0xd1ccb0efba2e7235598d89, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x6036260fcf9e8eee35320a6ca515d01af8436b :=
      byOrder _ 0x2fedd5584637242ed57b9a5d389b34aa526bd7 [(0x89ab415dbaab80c4d67cd2153e5, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x9461578ae1c5ce63a8e5cd9c4e3effc680c8359f67e80edd :=
      byOrder _ 0x8fee028986a708109c636f693ea4909f9051d831b341023 [(0x6036260fcf9e8eee35320a6ca515d01af8436b, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0xedbacb396f84a290f4e09ac18eeef85c616184c59282301c3d199 :=
      byOrder _ 0xbfeb81de61a49a7fa62cc03c243985e93ba20b87cf0a3e79c9773 [(0x9461578ae1c5ce63a8e5cd9c4e3effc680c8359f67e80edd, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    exact witnessOfData _ 173 0x62ddd9fa3fdfc1f796c6d47c152863ebb343a54e868102700ba8904ce 27255 0xedbacb396f84a290f4e09ac18eeef85c616184c59282301c3d199
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert8 (by decide +kernel)
  · have cert0 : Nat.Prime 171539 :=
      by norm_num1
    have cert1 : Nat.Prime 0x2e75d15 :=
      byOrder _ 0x23d805e [(171539, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x3273f14cf :=
      byOrder _ 0x12c86ca49 [(0x2e75d15, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 2797 :=
      by norm_num1
    have cert4 : Nat.Prime 335641 :=
      byOrder _ 37688 [(2797, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0xaec5353 :=
      byOrder _ 0x4d3a30d [(335641, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x57b5103f629d46be414b46536d :=
      byOrder _ 0x55b51f733ba534bdf521362d04 [(0x3273f14cf, 1), (0xaec5353, 1)] (by decide +kernel) ⟨cert2, cert5, trivial⟩
    have cert7 : Nat.Prime 0x14c5f0632339441b5bb2f61e0e56fb :=
      byOrder _ 0x7a7ca54a0a939d5cb678713fe53a3 [(0x57b5103f629d46be414b46536d, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x4616911db4bd7c42e04550f58b78c730d19 :=
      byOrder _ 0x9b81db96a664fa305dc6c2ee3cc4f50f03 [(0x14c5f0632339441b5bb2f61e0e56fb, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0xa711520655ac7c280d12ff097dee0d1b33337cdbb :=
      byOrder _ 0x91b7910a9b965ced4d2d8eb882bc273ab5931a3cf [(0x4616911db4bd7c42e04550f58b78c730d19, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0x7dca4a8245019e7b27d80d866590fc5e3acd044268c5 :=
      byOrder _ 0x3cd720fa6f67846bbf598e60e9a25b4afca73bc18477 [(0xa711520655ac7c280d12ff097dee0d1b33337cdbb, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    have cert11 : Nat.Prime 0x1f7292a09140679ec9f6036199643f178eb341109a315 :=
      byOrder _ 16 [(0x7dca4a8245019e7b27d80d866590fc5e3acd044268c5, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    have cert12 : Nat.Prime 0xe5376a31d93d70b9747766940723c900a39dacb0b863d8372065c57 :=
      byOrder _ 0x43e5b64b2fc98249e16935890e76c51e9fa7e9ff32e286690de380c [(0x1f7292a09140679ec9f6036199643f178eb341109a315, 1)] (by decide +kernel) ⟨cert11, trivial⟩
    exact witnessOfData _ 179 0x45211f69faa974a01e6d0692c2cb3dddce584c95e80c34b45826dce5c0a 19765 0xe5376a31d93d70b9747766940723c900a39dacb0b863d8372065c57
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert12 (by decide +kernel)
  · have cert0 : Nat.Prime 92567 :=
      by norm_num1
    have cert1 : Nat.Prime 0x10c41d235 :=
      byOrder _ 0x69ef8a3b [(92567, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 101957 :=
      by norm_num1
    have cert3 : Nat.Prime 0x95e56b2cc1d374c431ba81 :=
      byOrder _ 0x5f41b1c84418ef57cb99a9 [(0x10c41d235, 1), (101957, 1)] (by decide +kernel) ⟨cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 0xe7cc22059c29af717e29b61c77a596560017 :=
      byOrder _ 0x23f8c5a9658e74a1cabc68e66987f26c475a [(0x95e56b2cc1d374c431ba81, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0xb3b255e35b5876ddbd8af9bb829f93eab3ec4ee4ea06c451af03 :=
      byOrder _ 0x6c63a65c7f48602aa5c4d0483413affa7a2f0af9700fc3438d7 [(0xe7cc22059c29af717e29b61c77a596560017, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0xecad2c7ccebdac30adc6d4cafe7b271d1221076a2296d11e58aa4ac65 :=
      byOrder _ 0x2e70710640da85d5d079f9595b94a45168ee81aae66096a48b14c7be4 [(0xb3b255e35b5876ddbd8af9bb829f93eab3ec4ee4ea06c451af03, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    exact witnessOfData _ 181 0x30e06b35ee39cf75358315a5c3b9b2bdd2e46e25fd10a14382537a2e71312 13534 0xecad2c7ccebdac30adc6d4cafe7b271d1221076a2296d11e58aa4ac65
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert6 (by decide +kernel)
  · have cert0 : Nat.Prime 222367 :=
      by norm_num1
    have cert1 : Nat.Prime 0xd8708677 :=
      byOrder _ 0x965cc847 [(222367, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 137941 :=
      by norm_num1
    have cert3 : Nat.Prime 0x977eb6acd012296495673 :=
      byOrder _ 0x5c5c74cecee2ad96b3580 [(0xd8708677, 1), (137941, 1)] (by decide +kernel) ⟨cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 0x1308a2187f8a35e309f547dd4250a7254f :=
      byOrder _ 0xbe510672f4cbaf5f93df72c60e9d7c678 [(0x977eb6acd012296495673, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x5cbaa1640cc000179c887ffa26742095899c540ee3d :=
      byOrder _ 0xe74012661b7f213cdebf6e45475d9a39891595a384 [(0x1308a2187f8a35e309f547dd4250a7254f, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x7119bc684911ee8bad72aff2b41d25d8a2135e0805aa6100a5f :=
      ProjectiveCert.byCurve _ 0x7119bc684911ee8bad72aff2b41d25d8a211549bdfec7100a5f 0x64c2e9855f0ede675b32d19af724227d8e869125c7b7372ca9c
        0x41c2b789368b8140f070baeedcf123db84f223a5bb0a2fc71b1 0x1afb2ef0aff58fcd945b21ca9bb5f3b83fd8792fce67583f1c5 _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x4607e440d977180db47324b3f4d58efe2fec6c121f5a2fcf7f107d6783f :=
      byOrder _ 0x2a1f2d03cd0a2a3aaf4e89c620b1376eff3496584856109c6340889e0fd [(0x7119bc684911ee8bad72aff2b41d25d8a2135e0805aa6100a5f, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    exact witnessOfData _ 191 0x24776ffd3cbd21c872eccd26ad078c5ba0586e2e57cf68515e3c4828a673a6e 34126 0x4607e440d977180db47324b3f4d58efe2fec6c121f5a2fcf7f107d6783f
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert7 (by decide +kernel)
  · have cert0 : Nat.Prime 109 :=
      by norm_num1
    have cert1 : Nat.Prime 1069291 :=
      byOrder _ 928907 [(109, 2)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x2ee8a3b :=
      byOrder _ 0x24dc3a5 [(1069291, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x1864ba1ee7 :=
      byOrder _ 0x140b84bab7 [(0x2ee8a3b, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x191c4a6766dfed653 :=
      byOrder _ 0x1f69d3523e1bc6da [(0x1864ba1ee7, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 883 :=
      by norm_num1
    have cert6 : Nat.Prime 263 :=
      by norm_num1
    have cert7 : Nat.Prime 0x8f989d5f :=
      byOrder _ 0x489cea23 [(883, 1), (263, 1)] (by decide +kernel) ⟨cert5, cert6, trivial⟩
    have cert8 : Nat.Prime 0x50c5d88571 :=
      byOrder _ 0x2c9bec246c [(0x8f989d5f, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x4f13c9ca8be100189a4b218f7765b8149 :=
      byOrder _ 0x180fb3a91ab91a4140829e5308c90a2b [(0x191c4a6766dfed653, 1), (0x50c5d88571, 1)] (by decide +kernel) ⟨cert4, cert8, trivial⟩
    have cert10 : Nat.Prime 0x1559860d71e8ea77b5849758b30d09f35353789497 :=
      byOrder _ 0x133f255d707368d33214f2ed92c783c5c63b9897f7 [(0x4f13c9ca8be100189a4b218f7765b8149, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    have cert11 : Nat.Prime 0x992d5abf083d008230843f7b296f37649ccd91bccb696003bd :=
      ProjectiveCert.byCurve _ 0 0x7f025448b43a357360f90b3671435bc767ec3c91f01c2f8c3f
        0x1ea558bcb0b392bb7f6304312ddc00249a93cdcc3dfe2443a 0x4695916109d1941e001cdfe37c0c324e23783a06cbc7ac1256 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x46d1ffa30cf4d345fdbb2de0635d326f1be3d0cbd3f5cb063fcf902c0850f :=
      byOrder _ 0x308ebf24adeb26aec39cd8cf4ae679216869ddde69fbc82ea7c403c91b4b2 [(0x992d5abf083d008230843f7b296f37649ccd91bccb696003bd, 1)] (by decide +kernel) ⟨cert11, trivial⟩
    exact witnessOfData _ 193 0x1b7e0b6deaca96781ea486aa2872b0d113e2ab10f0335da5580b7266a57d30cee 25441 0x46d1ffa30cf4d345fdbb2de0635d326f1be3d0cbd3f5cb063fcf902c0850f
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert12 (by decide +kernel)
  · have cert0 : Nat.Prime 39857 :=
      by norm_num1
    have cert1 : Nat.Prime 0x14d46e5 :=
      byOrder _ 0x13e7f5f [(39857, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x7b42b7ee82b :=
      byOrder _ 0x5c40d006922 [(0x14d46e5, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 23663 :=
      by norm_num1
    have cert4 : Nat.Prime 3880733 :=
      byOrder _ 572514 [(23663, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x1634aaf :=
      byOrder _ 64 [(3880733, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x5236b8a1c4d7c975f701c6212982b5 :=
      byOrder _ 0x142e1590d98eec63a50a7a0b9b5c4d [(0x7b42b7ee82b, 1), (0x1634aaf, 1)] (by decide +kernel) ⟨cert2, cert5, trivial⟩
    have cert7 : Nat.Prime 0x26181eb6213dd4aa431d13c43711fc11e020ccaa527d :=
      ProjectiveCert.byCurve _ 0 0x8cc46369a34b7115b9f0d1c8ecc13419f6c74659f31
        0x13adda8977766bc5bce507415e6cec0b607cec757da 0x5a4c22df1f6327809f15842fead54c047214dba6b09 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x6d3df7d38f5bd8d04ca17407172e1de3f1f8d4abf2366fc940b3d57909 :=
      ProjectiveCert.byCurve _ 0x3e5d6a8b60eb3dd322fbbb195ab9bfb87b678a0c0ed41f317fdf48ec17 0x4da4a21be13887537f0ec955235cd621f3161ee474da65255038519909
        0x6672087190e76ca7662529e7bc34c02ca5d2de6105da82ce396cf17b2e 0x42571f3bd34a132770ba283efab4267cd6a0bcfdf1f3cc0a908f0ddfc1 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x2a0235801c27aa23d8c9d193d685514946ed877b378a383468782f89f54a9eb :=
      byOrder _ 0x2802bfcacd6a212f06e4cb50838ba724875206b9964bb8ba9d17f138c6a3059 [(0x6d3df7d38f5bd8d04ca17407172e1de3f1f8d4abf2366fc940b3d57909, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    exact witnessOfData _ 197 0x1527fecb95ade5ca6f949ba0f1204210e44d6da408d787103cc0cf08fd59568f326 33005 0x2a0235801c27aa23d8c9d193d685514946ed877b378a383468782f89f54a9eb
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert9 (by decide +kernel)
  · have cert0 : Nat.Prime 937 :=
      by norm_num1
    have cert1 : Nat.Prime 397289 :=
      byOrder _ 221798 [(937, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 182969 :=
      by norm_num1
    have cert3 : Nat.Prime 0xcf14c8b1d5145 :=
      byOrder _ 0xb39ee148bc5cc [(397289, 1), (182969, 1)] (by decide +kernel) ⟨cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 0x1472d433631fda9e6649a53 :=
      byOrder _ 0x8e7cf5dcd5607d754cb921 [(0xcf14c8b1d5145, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x3c7893d855f2198c009b017c67e560b :=
      byOrder _ 0x38c00c95abbb12bd9513fc3bb49ab61 [(0x1472d433631fda9e6649a53, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x107717dc5384c930e9de097547d77b8c902acabef5d485b :=
      ProjectiveCert.byCurve _ 0x107717dc5384c930e9de097547d77b8c902acab253d485b 0xfd3d1083b66a86a311550edb4027eed8929b9d0ca47a14
        0x2f314fb7a60290aa8b8306b9501159b0a31b683f67166c 0x1afc13dab5dff310146b7db3e12b76dfea86ba58a0210 _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x648750a895c58c7b69cad28c5685e1642f84f656d89aa9195624a8d9b :=
      ProjectiveCert.byCurve _ 0 0x2dad1cd4c52a0ee4f8dfbde45722130699fe4939505e6e882f5324761
        0xab9c0dcc0861dd54e47ed16dbbfc76273d7eae968c584dc367129d01 0x55a2ad0163238aa204c93818bb7b871c7454d1d833c61e44fd87865aa _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x1ef8bf367ff2360b33ba446aa2dc0777c48f834f7e676742c8c60b761db587405 :=
      byOrder _ 0x18dd81f3c2b42de93b38d4fa1e3cccdd7f164e6372768ca1b0b60e5a16c7dc9a6 [(0x648750a895c58c7b69cad28c5685e1642f84f656d89aa9195624a8d9b, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    exact witnessOfData _ 199 0x10721710415a2da05cbc84fa1b70135b2178303a82df89fd9f39e0effcf072495028a 34799 0x1ef8bf367ff2360b33ba446aa2dc0777c48f834f7e676742c8c60b761db587405
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert8 (by decide +kernel)
  · have cert0 : Nat.Prime 829 :=
      by norm_num1
    have cert1 : Nat.Prime 37 :=
      by norm_num1
    have cert2 : Nat.Prime 9201901 :=
      byOrder _ 1932827 [(829, 1), (37, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x34a758f :=
      byOrder _ 64 [(9201901, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0xd29d63d :=
      byOrder _ 16 [(0x34a758f, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x1515011db3 :=
      byOrder _ 0x11f041e4d9 [(0xd29d63d, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x672b986d2cedb2aa3 :=
      byOrder _ 0x2cb80361a1d6dba30 [(0x1515011db3, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x394390b5e0ffbe7e8516306b58c5823 :=
      byOrder _ 0x1e3d1f6981c4d83f0340e85c8e416 [(0x672b986d2cedb2aa3, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x77aa7e526897718727db9d75fb62a033c7cc7dfe783aff :=
      ProjectiveCert.byCurve _ 0 0x9837c3a49a236b355d66d0e45ace26b706cc028b68160
        0x225e8617c7802453161b772d32deab2b8d42c62e139ddd 0x101720f2a43e9d0584946ed27b29831a767a83d7266077 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x88e519c84c5c3f78e08017bdf2f392a674cd9291724d928953fd :=
      ProjectiveCert.byCurve _ 0 0x238b63aeef3b31c39adc6963058fff7c8bc4e55e0d8e302f1ca1
        0x15ce7377c3da6b6d4418237e7321c79eedf5ad7bde8c3f1b220d 0x7aae0a501a8269458a64d45ecdf90a715d5c87b986c8dce03f8d _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x4268a371da8b000a73682384754f9bb98006cc3984a6c9b0b710b5b :=
      ProjectiveCert.byCurve _ 0 0x2dc673bb6f038726fa9ad9a07cce0827914262c8b7bb69304af211b
        0x107d7d8b7d69b415791a5313fe8ea529cccc15716f010d3c9c6ab42 0x2e81396db45a9fbc96ede7c9e36b564db0ad74a6b96779a7758f8c1 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x40d3cc685af80d82a6d1ae069ffb376e83e577836369662c3e5621b2deeadfd4f59 :=
      byOrder _ 0x259920cf29bf2d612950b404a28ca15a77c66d37b1c4afd1bfaf3944b4181ceec96 [(0x4268a371da8b000a73682384754f9bb98006cc3984a6c9b0b710b5b, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    exact witnessOfData _ 211 0xd8e090265dd539b2c6f619a249d5ff41c960fc039de3ebc0a3cb465cd7a2e326d117be 13703 0x40d3cc685af80d82a6d1ae069ffb376e83e577836369662c3e5621b2deeadfd4f59
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert11 (by decide +kernel)
  · have cert0 : Nat.Prime 80111 :=
      by norm_num1
    have cert1 : Nat.Prime 0x52f85e3 :=
      byOrder _ 0x449b0bb [(80111, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 119869 :=
      by norm_num1
    have cert3 : Nat.Prime 2637119 :=
      byOrder _ 1557185 [(119869, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 307 :=
      by norm_num1
    have cert5 : Nat.Prime 47 :=
      by norm_num1
    have cert6 : Nat.Prime 981173 :=
      byOrder _ 743630 [(307, 1), (47, 1)] (by decide +kernel) ⟨cert4, cert5, trivial⟩
    have cert7 : Nat.Prime 82373 :=
      by norm_num1
    have cert8 : Nat.Prime 577 :=
      by norm_num1
    have cert9 : Nat.Prime 7 :=
      by norm_num1
    have cert10 : Nat.Prime 0x3a09df9e3946554966259ab9087da6e9d4f6477f96704f43 :=
      byOrder _ 0x1f6dc4c6abbba6ecdacfa58051b2a9319fc3889f4d1d3e48 [(0x52f85e3, 1), (2637119, 1), (981173, 1), (82373, 1), (577, 1), (7, 1)] (by decide +kernel) ⟨cert1, cert3, cert6, cert7, cert8, cert9, trivial⟩
    have cert11 : Nat.Prime 0x139b9953e6a07d96f98e1843ebcce0f85263e1ca5c07993019f895ac2f0b9a2225 :=
      byOrder _ 0x7ccfdb89697fbdbe1b72c32997b763393df0e7cbcfad1e0ddf2fdbcbc98dd73bb [(0x3a09df9e3946554966259ab9087da6e9d4f6477f96704f43, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    have cert12 : Nat.Prime 0x9511b26e1c19a2cd0ac087fa5f6e5957e05fdb54b228c45df1721fe448a9f48e15cb5 :=
      byOrder _ 0x612fdeaeb35403f669e77eafd5d8203b98fc34818943856a846cec1ab1df971449a2a [(0x139b9953e6a07d96f98e1843ebcce0f85263e1ca5c07993019f895ac2f0b9a2225, 1)] (by decide +kernel) ⟨cert11, trivial⟩
    exact witnessOfData _ 223 0xbceb9d916bbcbd42bb5060545e51695a4e6b7b8726898a5cceae124adfd6e3ded023ae82 5191 0x9511b26e1c19a2cd0ac087fa5f6e5957e05fdb54b228c45df1721fe448a9f48e15cb5
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert12 (by decide +kernel)
  · have cert0 : Nat.Prime 14827 :=
      by norm_num1
    have cert1 : Nat.Prime 97 :=
      by norm_num1
    have cert2 : Nat.Prime 0x1b9a71d7 :=
      byOrder _ 0x19bb02f3 [(14827, 1), (97, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0xdcd38eb9 :=
      byOrder _ 256 [(0x1b9a71d7, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x4846d63498fb :=
      byOrder _ 0x2e8993623f01 [(0xdcd38eb9, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x35a492fb098a4b :=
      byOrder _ 0xbec08a2a5c16c [(0x4846d63498fb, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x10c36dee72fb3771 :=
      byOrder _ 0x6ca768424ad8e08 [(0x35a492fb098a4b, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x1b4a93040b36022fbb72a4fa0f :=
      byOrder _ 0x12659df916ffb301a0988a65f3 [(0x10c36dee72fb3771, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x78780744719cbf56c2e5e7ccee0679 :=
      byOrder _ 0x40b494288df2194e08b07f9d4bbe90 [(0x1b4a93040b36022fbb72a4fa0f, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x26d2ae578e9d03a975cf17338ab515fe9 :=
      byOrder _ 0x2553ded20d66403250be6dab8d465150f [(0x78780744719cbf56c2e5e7ccee0679, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0x29940a484d6ee24100433a914828deab61ae4949d :=
      ProjectiveCert.byCurve _ 0 0xcc4b5ca5124bc7df8106897c33ef4f56e7893e8d
        0xe71c3f7dae7aac6199f52a6477f7be6c6795aa05 0x647d6a6244adb033a89f6b8ec8f0f232c15b721 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x48bce60500c68d7c2acf9c88405c7828e5505ef4af899 :=
      ProjectiveCert.byCurve _ 0x4678e0553c09723d39269c33fd5e059ab9d0899caaae3 0x14738324c15bdd23d32dd4d7a3fa2f991a916d656770d
        0x1075107aaaf2be9090df720d8c3bf982036ac25805a45 0x24ef746e71928d8dd1d20e5930edd8b7fd8824d058fba _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x269e499cb1609d15de6cfd9421d62f8cd59510e76f0e4c66d9e2b :=
      ProjectiveCert.byCurve _ 0x269e499cb1609d15de6cfd9421d62f8cd59510e76f0e4bd74be2b 0x24b8da48ab138f351508318e6544aeeb9729a8a427c5af9b5b1a4
        0x211653d8f385ece200358a3996601973d4e5bbee941eda6aa343b 0x1845fae19af51659b30c13af5cf2014a78579dd11a136a5a4a06f _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x1321b2f56a0707f7599c5f9f39c88623cb341ac990e10ad2dcb113a5565ff6ed1 :=
      ProjectiveCert.byCurve _ 0x1321b2f56a0707f7599c5f9f39c88623cb341ac990e10ad2dcb113a555d068ed1 0xe9675deaee1cea95aee7638e7f74a6aee0700cffccd04346f871ca7008a21a8a
        0x586e14b3392e9d295c5e102b46367d3b7cf374fe02d7e149eccf798f03332820 0x6de7a2caf39507e49cecaf7f0b51dfbfe1828c1fda07fffeae2ba8b3cf05c709 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0xf79f11995fda190c8ab7e0d60e0e232ba057aa513f89afe74e468c91122c9971a61c0b5 :=
      byOrder _ 0xab50b5f49ebd69dc9d3284575f98b2507de73258dbdefbde272edf1c8c0c45daaf541ed [(0x1321b2f56a0707f7599c5f9f39c88623cb341ac990e10ad2dcb113a5565ff6ed1, 1)] (by decide +kernel) ⟨cert13, trivial⟩
    exact witnessOfData _ 227 0xa784ecb7f2885bd22c18456acfa2306b13894e88d72bf5b04b445a38647b8c0e928fa3bd46 2771 0xf79f11995fda190c8ab7e0d60e0e232ba057aa513f89afe74e468c91122c9971a61c0b5
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert14 (by decide +kernel)
  · have cert0 : Nat.Prime 1789 :=
      by norm_num1
    have cert1 : Nat.Prime 7 :=
      by norm_num1
    have cert2 : Nat.Prime 8415457 :=
      byOrder _ 5846962 [(1789, 1), (7, 2)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0xe0b789d :=
      byOrder _ 0x1f48763 [(8415457, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x11cbc8f3eef :=
      byOrder _ 0x918ff6f71f [(0xe0b789d, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x1350344c77119749 :=
      byOrder _ 0x9842826564476c5 [(0x11cbc8f3eef, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x92d948badc284dbab82f848a13b25 :=
      byOrder _ 0x36903ec378d46b29ccd9448be84fa [(0x1350344c77119749, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x9d12e365e8a2b0871381050b8f366a9cc9ca7df837f :=
      byOrder _ 0x2ada33b5d75f31ad2cfbe825b05bcf2d125537bd2c2 [(0x92d948badc284dbab82f848a13b25, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x5e7c255e8af72124329ccd6d714aef1b36a3bce90ce564f981 :=
      ProjectiveCert.byCurve _ 0 0x3a088c827c47e3b2ace965d47659efdfe378b30d7563710bdc
        0x4c9fbde553bb5e9b746dd056c10707e041fb9aa730a5f6f8ce 0x2d0d44e70552e9b665f0f1ebae5e3f0a81ff16667491abc1e9 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x854627636a2e9bc19b7a7c04976958018997ee558c0edd0f2027161e1 :=
      ProjectiveCert.byCurve _ 1 0x62248362ffcc09f05f9afd22c3e76d3a59a207fede44d84c392f920da
        0xf567e113bfb9ae3eb34677f749c630f71f281f69b4e970e145968d5b 0x63f49d8a8fa2f4d1349bdd03718f02012731f2c0290b25cb581d50969 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x1695cd78c6e47a01253b17b83f30a805610ef228e860c603eb0211b86f7fb :=
      ProjectiveCert.byCurve _ 0x1695cd78c6e47a01253b17b83f30a805610ef228e860c603eb021128e17fb 0x53472f7df1b0bf96967aad3db99ac1f8592bcf4621283fffac992543dda1
        0xd54512df0e84ad6df8d0be6410f95220a00d2487dc28cf61153e09ca6d22 0xb9a8427b5efe8510302c2a1523f367ba1dc0eceac3cb6e47f609017a4ee0 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x1bb45216379dead55ff41d465dd8b4979b6bd54b0e38551873e33b47b61e93d731c951725 :=
      byOrder _ 0x1b0c136c3670fbc8365c94762bfd14e1ce8c49630cef12028f48b12b88019ca14b8f2a2e9 [(0x1695cd78c6e47a01253b17b83f30a805610ef228e860c603eb0211b86f7fb, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    exact witnessOfData _ 229 0x95d9e7c08bf3fa230171b6188bbc154fc879d340687a52c6b35424b471e28449091a7d784f9e 22155 0x1bb45216379dead55ff41d465dd8b4979b6bd54b0e38551873e33b47b61e93d731c951725
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert11 (by decide +kernel)
  · have cert0 : Nat.Prime 1013 :=
      by norm_num1
    have cert1 : Nat.Prime 197 :=
      by norm_num1
    have cert2 : Nat.Prime 0xf9b1e3 :=
      byOrder _ 5525691 [(1013, 1), (197, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x5d6ffcfde5 :=
      byOrder _ 0x17cf530127 [(0xf9b1e3, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x19e37870ee70dffacf :=
      byOrder _ 0xa3df07c8899c31929 [(0x5d6ffcfde5, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x1116c90ec15d5a17b8996f9136b09d :=
      byOrder _ 0xd4c590bd0bc65a16122ccc5307128 [(0x19e37870ee70dffacf, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x4d11ceb505c13a0e1d4611eda955d528151 :=
      ProjectiveCert.byCurve _ 0 0x3eb0c07fcba64df9efe14e55814c035f9bf
        0x30f062ce40e868f599cd5717613d011e66e 0x34b9fecd81b5f8c0a13a756acc63b95aa99 _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x12540ee873004d977d79f1d349361a6c8c4f1a74460dd7aa73da43 :=
      ProjectiveCert.byCurve _ 0x12540ee873004d977d79f1d349361a6c8c4f1a74460dd7a17afa43 0xb2bc12ce99e092cd82d523322ec96cc8a49e4f43100369a9132e9
        0xdb3b2a2d8ccc36723c9297ceb52e3e09f6ef63b26d975a9dcbef6 0x9a5cf02e469a6443d61da3eb34efe62e08a4ae4f64c1fce44b92f _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x5e81be6a8f4dc7bf7835ca2f006e073ce091cf1d1042d402a3230dc2b342d :=
      ProjectiveCert.byCurve _ 0x5e81be6a8f4dc7bf7835ca2f006e073ce091cf1d1042d402a300d0acb342d 0x1086b5595dbac1754f6b73688517cf5fabefacb64b044fd2f09a858cc5a68
        0xd8e24687b9d2dab91b813e3f8c0fed3c13b446d007a2c5fe681c3b79b512 0x3825623267aed74e049db78b5af08e3c1f7b53048471ac87e073d6c7de2a3 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0xdf7269bcb26e0a54045ade0ba4656b13b524658f7ce10c02dff5e5c34711cb2e1945e6a4c9 :=
      byOrder _ 0x6c0c1bb9431ce4d2aadb327e5fbb51cc755fc295e7e97f9d2aa968c2108e5b284b99852ce6 [(0x5e81be6a8f4dc7bf7835ca2f006e073ce091cf1d1042d402a3230dc2b342d, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    exact witnessOfData _ 233 0x886353ee3f610ea9dc507ebc572e2f659d76e1459f175556d93795683ba72a6679491c328076ce 40002 0xdf7269bcb26e0a54045ade0ba4656b13b524658f7ce10c02dff5e5c34711cb2e1945e6a4c9
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert9 (by decide +kernel)
  · have cert0 : Nat.Prime 6053 :=
      by norm_num1
    have cert1 : Nat.Prime 31 :=
      by norm_num1
    have cert2 : Nat.Prime 0xabcad41 :=
      byOrder _ 0xa561dea [(6053, 1), (31, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0xf6c65a55704b :=
      byOrder _ 0xc5dee77fe7d2 [(0xabcad41, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 1013 :=
      by norm_num1
    have cert5 : Nat.Prime 761777 :=
      byOrder _ 463975 [(1013, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0xe879d5 :=
      byOrder _ 1048576 [(761777, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x23eceffd26796f3e1b360aa8ca5 :=
      byOrder _ 0x17ecd22e48e82c297504bb4a8a0 [(0xf6c65a55704b, 1), (0xe879d5, 1)] (by decide +kernel) ⟨cert3, cert6, trivial⟩
    have cert8 : Nat.Prime 0x24e9f7b878825e3559085b847ed44d8f944931ce1 :=
      ProjectiveCert.byCurve _ 0 0xf89b078575b1020c3a247ae7c20df8eee4ad4ed5
        0xae41dc7ce0ef594c1ede31c674c919d37d28dd1 0xf09fca07cf2be15bbf9ec6563141f994f6030bc4 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0xa65819991fd28511722481c6be8186da64c9b84111d9002abd :=
      ProjectiveCert.byCurve _ 0 0x709f64c6442249af000c1eff5484fe75c0502b844f410643b7
        0x8049d0943d9c3a199d769d816f5cbe0d1ca0fac188d57722cd 0x8ce45574710847a1251784b6bf65acb27fc7320a9b98e3a4e5 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x244048eb30869ffed6c98b96e3e383cf0805174620d1c2934a77a2176e5f3 :=
      ProjectiveCert.byCurve _ 0 0x188412825606eeae38d1faba4845d47aa2cf67feef66685fb174ded67aa91
        0x14e4fb420b9d610ed99f10bf0049e95984b7ad8151e01ce1ef83fbb55c0c5 0x89163b1f3594a520b29556ed40a0fdef27f28807cf950c802d4d03e75923 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x3c4b0f5fde8a5aea8747c49e9b47ef98a5fd13948b7fe9b28142445ac26f03c12f887 :=
      ProjectiveCert.byCurve _ 0x1d3db3581e4c4f3bc03f761e4b7f6656ef39c8b9522252fabcdf765144ee3e56510c4 0x10410e86737212319302b588d24dc7ded3886ce0674252451f7bea0c999198edc7f5b
        0x7213dc4f009ac084d7068965e682c2fb991889c7b25d4efdd1ff6e005f7d9cd83ffd 0x15d12ccea432dfbce6537aeb843a2403aea6e46976daf449ba91acdab5e170457a79a _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x23d2b3110d91da3fa3e9e301b1a6e25f170de7938b2e8daabe0547af33f1758000e8bd0288ecd :=
      byOrder _ 0x7b388ddf42fc0d2b3599ac1f2a90259ca32b7239b3564b5535aa9438e52ba16fea354a7755ba [(0x3c4b0f5fde8a5aea8747c49e9b47ef98a5fd13948b7fe9b28142445ac26f03c12f887, 1)] (by decide +kernel) ⟨cert11, trivial⟩
    exact witnessOfData _ 239 0x7f54bb5b6d2b9cb094af2651d5641e3fde01fc4fff86c8ac14cae47c4fb11095ab3b415325eeea52 14559 0x23d2b3110d91da3fa3e9e301b1a6e25f170de7938b2e8daabe0547af33f1758000e8bd0288ecd
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert12 (by decide +kernel)
  · have cert0 : Nat.Prime 4889 :=
      by norm_num1
    have cert1 : Nat.Prime 643 :=
      by norm_num1
    have cert2 : Nat.Prime 0x17fbe59 :=
      byOrder _ 256 [(4889, 1), (643, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0xa4e3ca3f :=
      byOrder _ 0x2ba1b123 [(0x17fbe59, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 34729 :=
      by norm_num1
    have cert5 : Nat.Prime 0x6f04cd9 :=
      byOrder _ 0x66020fd [(34729, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0xf0851b0975433b24287d0659d7c3b :=
      byOrder _ 0x20c4b21013f6f70373fffd00ebe16 [(0xa4e3ca3f, 1), (0x6f04cd9, 1)] (by decide +kernel) ⟨cert3, cert5, trivial⟩
    have cert7 : Nat.Prime 0x17a10fcf3a3e6e51fcc69eca4c7f8c819d5674140e33 :=
      byOrder _ 0x1762aaafbc9a3329b29436e6479260698f470027829b [(0xf0851b0975433b24287d0659d7c3b, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x5e843f3ce8f9b947f31a7b2931fe32067559d05038cd :=
      byOrder _ 16 [(0x17a10fcf3a3e6e51fcc69eca4c7f8c819d5674140e33, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x6ca20884b515fdc5820ae7a55f4d2a40f1f5fa02402a1af39a719a9 :=
      ProjectiveCert.byCurve _ 0x2b9fce540a22c9f3ce9effd5532eb69d75acb76848865553e8333a7 0x1478d8a6d9f10b8b4288a6f20d09ada4775863ad939122ccd5b9755
        0x10049f19d2c25ece652c8e014f05c18ff1706e8627c8aa4a379b8f2 0x261075b62fce31ee542a79deac9ef83799e8ac5aa22c1c11e0a9354 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0xde48fd962bd9e3a8a83bf846aea58a66f3c5977ba95d9f4ed844561ed2d :=
      ProjectiveCert.byCurve _ 1 0x1b3a13c80fb9e4721bed0f8ddf47e972b37bf8bbb48d6270dcbfeb64771
        0x96701d3ba1efccc1b7fbb4128539db283edbb84475aa35bf5e22aa76fa6 0xa6b6be30a0e36abe7e2cfa3502fc27cd36d4319cbf06377b223340971e2 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x2e495b2fd6debd25930b5925e5d660eea1306006dd4f3ebe08836ebc7df79853dd8881 :=
      ProjectiveCert.byCurve _ 0x10db7b83fafbbda2cf37f3504279bf22d35abeef21f8b9e8ec930a147801a01ce97386 0x2c6acf239351b9e3806e7f0f3202b7885aab683700710632ed72b5a8f17671b965aa37
        0x10d1ea5568b50c03c5194a360c3a83337c3d565718fc18e3aa1a0627ae33b1c2aa0c85 0x294411a67c28afdf0fd423dd8ecca64308ddb6a2bbafa9e7af9694bc19180ae1f22039 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x245b2536375213d49fc093ba2d92ed9639d0c2928c40a4a9c4d7917a85445b193cda14483135e73 :=
      byOrder _ 0x5e3795644e4f1c9d1c936c9847637b6f1d088a3f492571d3d3c6b9f109d0fc798c879b8ae5d8a7 [(0x2e495b2fd6debd25930b5925e5d660eea1306006dd4f3ebe08836ebc7df79853dd8881, 1)] (by decide +kernel) ⟨cert11, trivial⟩
    exact witnessOfData _ 241 0x77dec46111c60e823bf8e31309e3407a1fffde874f8de2e9ff9301190705b09ce632c87f46b5ea9732 13505 0x245b2536375213d49fc093ba2d92ed9639d0c2928c40a4a9c4d7917a85445b193cda14483135e73
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert12 (by decide +kernel)
  · have cert0 : Nat.Prime 9349 :=
      by norm_num1
    have cert1 : Nat.Prime 0x24607b1 :=
      byOrder _ 3668461 [(9349, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 3793 :=
      by norm_num1
    have cert3 : Nat.Prime 1881329 :=
      byOrder _ 180221 [(3793, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x21763a111a51cb5 :=
      byOrder _ 0x46a32f4764ca97 [(0x24607b1, 1), (1881329, 1)] (by decide +kernel) ⟨cert1, cert3, trivial⟩
    have cert5 : Nat.Prime 0x20ad74b4b3b3e08c3 :=
      byOrder _ 0x1e47f7ce0ffb05b40 [(0x21763a111a51cb5, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x38d965dd588cf594cefe3ce3 :=
      byOrder _ 0x9d4ea48b539960699d2a99e [(0x20ad74b4b3b3e08c3, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x551b75bf9ed106a706e21ca6d5d :=
      byOrder _ 0x3b074663546505277fc7ea33dbb [(0x38d965dd588cf594cefe3ce3, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 15359 :=
      by norm_num1
    have cert9 : Nat.Prime 127 :=
      by norm_num1
    have cert10 : Nat.Prime 0x4498934f :=
      byOrder _ 0x4442b63b [(15359, 1), (127, 1)] (by decide +kernel) ⟨cert8, cert9, trivial⟩
    have cert11 : Nat.Prime 0xd54a3f6b33b359baf9d4765c9f1d1c2d3396e6f4d3e14d6207570159 :=
      byOrder _ 0xc090f96a4515dccc71c0e1dd3c69a452eed190e9554e1a661d9a63fb [(0x551b75bf9ed106a706e21ca6d5d, 1), (0x4498934f, 1)] (by decide +kernel) ⟨cert7, cert10, trivial⟩
    have cert12 : Nat.Prime 0xa1c00e06c13ea713c5a7c03e139775451407dee7a0e898361ceb059c799e1ec20f92e8f :=
      byOrder _ 0x3ded697adfde17a5b996c4559b84e34caba62aba6c8006ebc5723da774802b1dbbc248c [(0xd54a3f6b33b359baf9d4765c9f1d1c2d3396e6f4d3e14d6207570159, 1)] (by decide +kernel) ⟨cert11, trivial⟩
    have cert13 : Nat.Prime 0x912011a65cecbc785bd30010e033f0a40fdbe0c6b3c2d392bf2b291f5f065bac7c3b5c37f69bdc1d :=
      byOrder _ 0x3dac9d220d86a5bbdde12fdeccc374e12e7af30afb94e233bb711d86d1ed094ff990edbdffb8810d [(0xa1c00e06c13ea713c5a7c03e139775451407dee7a0e898361ceb059c799e1ec20f92e8f, 1)] (by decide +kernel) ⟨cert12, trivial⟩
    exact witnessOfData _ 251 0x75876a8b2c6d3039b0cd06a3aab1d037bd5fdf2eab001d7b6d95221389e29429d5b3ca94ca545d023e06 53074 0x912011a65cecbc785bd30010e033f0a40fdbe0c6b3c2d392bf2b291f5f065bac7c3b5c37f69bdc1d
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert13 (by decide +kernel)
  · have cert0 : Nat.Prime 233 :=
      by norm_num1
    have cert1 : Nat.Prime 167 :=
      by norm_num1
    have cert2 : Nat.Prime 389111 :=
      byOrder _ 1024 [(233, 1), (167, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 778223 :=
      byOrder _ 4 [(389111, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 619 :=
      by norm_num1
    have cert5 : Nat.Prime 0x7e11220574001 :=
      byOrder _ 0x648efd1695048 [(778223, 1), (619, 1)] (by decide +kernel) ⟨cert3, cert4, trivial⟩
    have cert6 : Nat.Prime 0x4adb7d14cc2802f9ac984ed45 :=
      byOrder _ 0x25eadf2783a221de8af72c3cf [(0x7e11220574001, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x2a3f9a95c2a9e933847c20e3e77686a4d3 :=
      byOrder _ 0xb06122582eb61e2c2135c9fa43b07cb27 [(0x4adb7d14cc2802f9ac984ed45, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x93348e29a0543221b6a95abed3be26a4ce8bb569d :=
      ProjectiveCert.byCurve _ 0 0x8cb59f4641f6f7f1135139a3cd919ea93c94f3796
        0x8b2aeca31490f250ed97d78c107cc1413422ef6b3 0x5caf50073f059ad2db4e2fa78ecd0ed98b875f42a _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0xa4ac0bdf90ea88cb70d59a472f250c91885b2f4528ee6a3cc61 :=
      ProjectiveCert.byCurve _ 1 0x3e7f6c8d4298febdc276dbb126b77b3ee4a094e187e50a248ce
        0x2cdee1a29411cfcf084d54c99e9851af93646bed5f354ec3b39 0x7b8108e7acafe69894a033b5635bc96d26446373deb2cfad949 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x2bdc5ff3d8b39b06655e51c515a7fb4325913941f458ca9fa9862ffd :=
      ProjectiveCert.byCurve _ 0 0xe25f0dade5b66660f1fc8e975218d73914291f15f9c1010c0498952
        0x1a8a7615654beefd369837aec170337573cd722300f8d32e08fa99a8 0x882d5b5740373e437459265ddd47544762f73b00990af39bc506a3c _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x1b4c7a00fef3aabf5d83fb43527945a4e2eb33e09d9f301f1d7c812faff7aad :=
      ProjectiveCert.byCurve _ 0 0x1133528337eab6139747cb7e0330809038d16ee3319988e7d6894760a3fb4fa
        0x123a89335b8745cd4f2f9f599644d991e3a221fefcde7405fb72b048d809f5e 0x1438a639a068a467d37e35614692b854364f68cc4ed4bb596b2cd178a845adf _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x15b0038c230c12765c59eea195b93ecb75687267afa9abda0563790af5271daad549 :=
      ProjectiveCert.byCurve _ 0 0xe9642291ff3ddc60db432012ad6669d91afe60fc50a4be7f5ff9369fde807c73cdd
        0xae671a412140d3d86b6661beb8631827efe1a35fa1b923a593a2abab77db3e8e76b 0x2505029e5343a974fec378a0cac704ad9ea11ea21be12abb7aef5a9a5936e6f228 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x9997891f74347ec03c08e6fe5958e9b6e6957b8ba86ab4edbc1fbee0229391846aed7d :=
      ProjectiveCert.byCurve _ 0 0x1325ab40842d6cc152ba8d0fb86107a12a33fbb27ffdfe5ae183e4b5108cc6430afe42
        0x6097c074da1f010617d255a76c8c8e9234119bcaf9596cc88f3ae6ef5191160f1f91f3 0x887759bc98f38259b2a071996ce82d9b56014f4e436d5ecbfb4d420efcf7c19f97bf41 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x94155381416c6da6cb5c1812c75f525e617fe3d42dc439adc9bdc807a2ad10e8bc1c685820098055af :=
      byOrder _ 0x17df4b3e883eddbe75b596df0e4e75d3f77e9d0fecb75234690548ba84c6d22cb161c91bfca5eeead9 [(0x9997891f74347ec03c08e6fe5958e9b6e6957b8ba86ab4edbc1fbee0229391846aed7d, 1)] (by decide +kernel) ⟨cert13, trivial⟩
    exact witnessOfData _ 257 0x75fcf1f5b7999d69ea7dd3aa4e5c8207f51d3f0dd9ab1d98e902b7359d6c76bdff897e5f5f1eb15f404406 52217 0x94155381416c6da6cb5c1812c75f525e617fe3d42dc439adc9bdc807a2ad10e8bc1c685820098055af
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert14 (by decide +kernel)
  · have cert0 : Nat.Prime 17959 :=
      by norm_num1
    have cert1 : Nat.Prime 6389 :=
      by norm_num1
    have cert2 : Nat.Prime 0x67ebdd9337 :=
      byOrder _ 0x4dcab3b145 [(17959, 1), (6389, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 17761 :=
      by norm_num1
    have cert4 : Nat.Prime 1279 :=
      by norm_num1
    have cert5 : Nat.Prime 0x207ef6e9 :=
      byOrder _ 0x1000000 [(17761, 1), (1279, 1)] (by decide +kernel) ⟨cert3, cert4, trivial⟩
    have cert6 : Nat.Prime 0x79dc1de9d :=
      byOrder _ 0x6ee633ca5 [(0x207ef6e9, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x8ccd268d8820f48b98e3aef4615d45387 :=
      byOrder _ 0x6fccfb34ca9e16ffa8e5b9aaf6e42cbaf [(0x67ebdd9337, 1), (0x79dc1de9d, 1)] (by decide +kernel) ⟨cert2, cert6, trivial⟩
    have cert8 : Nat.Prime 0x1fe67abc10d77767a0a395a35e0f21aec97 :=
      byOrder _ 0x400000000000000 [(0x8ccd268d8820f48b98e3aef4615d45387, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x1ad68e9e4a0189020b2bff641e00ef444385a298316183 :=
      byOrder _ 0xcc501dbcb23af91deb1ac9515c2e089c5bb10dfdfe573 [(0x1fe67abc10d77767a0a395a35e0f21aec97, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0x10a9d0b7728188331ccc29a8d706d71e848b3d72ddea27d52aa9 :=
      byOrder _ 0x9263a4a45c6c7008252002673dc83ada25ee2f7bd94c93b5928 [(0x1ad68e9e4a0189020b2bff641e00ef444385a298316183, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    have cert11 : Nat.Prime 0x6556645e27bc90a354402dc0732f95f44a82c85d8c4beb3f6ad8482e3c9941 :=
      ProjectiveCert.byCurve _ 0x1f76c931d2e99ec77236cf3456d5b7aac8a9ec2eb4d601cce9d49f967e8186 0x243e59740460031d5931f81872f680c3c2940e682069e3079d5c76ebfa99bd
        0x5e09d456128317a48d821f02eb8b6bc11491e5457e48b0495482df9032d924 0x361bf90149a333dfe684cb0c67ae65657d707165766a1d298a1923705ea426 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x5164d306f1061023336e394f64744f3f127137b88175efd1e38c522c19983cbe4d9 :=
      ProjectiveCert.byCurve _ 0 0x23d1f534f836eb59514b5b9bb92f224abd1f5612aff234d8f7177f33fd60bd035ec
        0xd3325d9f417ad10d9d66aa013a9cc57db17534d00d000e95af5421c4d87d85d56c 0x17704cdb7239491dca2ab934a93519ad3995d0ef9c235edaec06337855e7a09fb8b _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x98c353a2a7423542868ff4c2bc8260d6410babfc6ceb3049532786f6937a2805538b5e6b9cd0f :=
      ProjectiveCert.byCurve _ 0x98c353a2a7423542868ff4c2bc8260d6410babfc6ceb3049532786f6937a2805538b5e3a5696c 0x611ae566998c1b51d5252be6bc0a087d476947552141d0f88eff8c71b2ff5479083f6ef866f91
        0xc3a061425739c386d823b946ca2b7026a63c5e8ccf0f2927be0f060bd988777567b2dd34053 0x1f80d4dc291174f3957d2f7795e5fab63126c221252ffcf6717d214a7c4df38b18de267512331 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0xb209dc3ab9fd89796ed390e0652b409c50f33e8d196d61a28e5b577ac7bc31cedc9295e59c9e60d83289 :=
      byOrder _ 0x2d78d3ff890d016bd56337386c19918a86d6113688d6a52a86dff1d2bd3bd5e950df0f8e943dce7390ab [(0x98c353a2a7423542868ff4c2bc8260d6410babfc6ceb3049532786f6937a2805538b5e6b9cd0f, 1)] (by decide +kernel) ⟨cert13, trivial⟩
    exact witnessOfData _ 263 0x7936dc936f9ed0b7cfe74473f68109962cd10bc73a9ecb681761ca3814ba6dfd318640d3fab88838db05e22a 44619 0xb209dc3ab9fd89796ed390e0652b409c50f33e8d196d61a28e5b577ac7bc31cedc9295e59c9e60d83289
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert14 (by decide +kernel)
  · have cert0 : Nat.Prime 16481 :=
      by norm_num1
    have cert1 : Nat.Prime 0x1c02337 :=
      byOrder _ 5411494 [(16481, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x19657ee3ef :=
      byOrder _ 0x1a027dc58 [(0x1c02337, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x85ed3b25fe5b :=
      byOrder _ 0x212a7a44bcaf [(0x19657ee3ef, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x7f218155575697c4e687 :=
      byOrder _ 0xac3dc7585e17ff01dd8 [(0x85ed3b25fe5b, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0xa136ea62ebaf084a7914e24102deb :=
      byOrder _ 0x4f405db464c8c84542c19ea61435a [(0x7f218155575697c4e687, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x83b3b50a37add81870d4d2687621ed5ee95 :=
      byOrder _ 0x73cd850931ce0e6b596de224c8eeacef37b [(0xa136ea62ebaf084a7914e24102deb, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x22ae129c6f164810cab735afc541a1a212850f971a8ceee70501 :=
      byOrder _ 0x1684fd708e92d0b46078580a06ff188890e96e7a3df98558ad1 [(0x83b3b50a37add81870d4d2687621ed5ee95, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0xab4391da5b572a54d652dcab325f163a2fb79cc08cfd059762fa2e975 :=
      ProjectiveCert.byCurve _ 0xab4391da5b572a54d652dcab325f163a2fb79cc08cfd057525e42e975 0x750d5fd817e821b8ce95b9d8d5181cd2b4d195251b3288d978864e3b
        0x289af8746d32752c5948ca6cc4dd9ed0ea21c0a78c47082b35af3c343 0x876258b813b393e4abd9232427c123ad1d26a8ba9d74d9b2f1044fee3 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x4af84408a59bd7f7c311a5b8b0bcbfaf669f21e26a67a304f26c9be1de729 :=
      ProjectiveCert.byCurve _ 0x1a032c9dbc7c4fff7a1d00d51273a91579557fe2c553e7e399d4fce79c57e 0xb834dd3d9febb730e67c34818113605df04f73e6a49265e5725d70567df9
        0x335f6159ccb54303b88966d2b0e619712ab4cc3b78c857d65dd29485948d4 0x3cea5d82ae0eb6104aecc87881ab00b0859b7cf8fa7e6e4582be384551bdc _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x5db6550acf02cdf5b3d60f26dcebef87fb64c7a3551c07a515ac559a114441 :=
      ProjectiveCert.byCurve _ 0x3c4fd954c8e84780c3c421edd7d379dff4fe61ffbda2cc970f04cf3a6de396 0x7255cd6a7ea8cc80de0673a609d978e531e1d611708a76db8fbcb138f1556
        0x61996d3cd6632e46a9573a59998d437dbbf00a2fa6d125059249ce74abfe9 0x4465564b2ca43982d7a6816a2be0cabfde791b807b4c345590d859d450539d _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x449f0eb7bb898cc487d410c388907769cc04d357a4dad0d0e250b83b81f941caf197affb5fb1 :=
      ProjectiveCert.byCurve _ 0x419a864ade252e0a89964bace14ff670816572a410d6f9bdb4c176ed445f0c1a072c1b6cbdf0 0x108852c7ab14d60af81ef5f8352c1ad8810aa6d498832f3f2eafdbf5a76bda0b86f006b108a3
        0x1f04b95fc3b6c83c647b9605a90044b3888a942727b6e9104f80d3c7b382140d6933f2d181d8 0xbe69a442759bd75fafa80b70cd7cbba67d35503982d660adfa7138ab09c9850a3dbb909f36 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0xbc68dfc6322a891cf8157740383e42dbed46c7b2da2553769e90c9e5d2be7bcfa1631ef6d69a9f0a110b353 :=
      byOrder _ 0x77a30a71be6d1c9cbaeb9685585617ce1cbe765ffbe8139bf3874af9ddf859084fda9b3d528132096fb3825 [(0x449f0eb7bb898cc487d410c388907769cc04d357a4dad0d0e250b83b81f941caf197affb5fb1, 1)] (by decide +kernel) ⟨cert11, trivial⟩
    exact witnessOfData _ 269 0x7f5ea5c6ec49e151257602edda059712cd17a9605898dbbc6091c17cedc7e5930d0a121ebe73e723be252ea622 2769 0xbc68dfc6322a891cf8157740383e42dbed46c7b2da2553769e90c9e5d2be7bcfa1631ef6d69a9f0a110b353
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert12 (by decide +kernel)
  · have cert0 : Nat.Prime 55487 :=
      by norm_num1
    have cert1 : Nat.Prime 0x787021d :=
      byOrder _ 0x51ebd8c [(55487, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 261673 :=
      by norm_num1
    have cert3 : Nat.Prime 0x243cc4725264fafb1b25 :=
      byOrder _ 0x1c30bc7c2ffbcd0b2cb5 [(0x787021d, 1), (261673, 1)] (by decide +kernel) ⟨cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 0x12ffcd3e247757a4b5893b86ce5b50c0f :=
      byOrder _ 0x8961354c39bc69527cf994aac2507e20 [(0x243cc4725264fafb1b25, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x10e71b27f2bc5c2cfede81b1e49517877b89e3 :=
      ProjectiveCert.byCurve _ 0 0x9ac5f49e995cd41a2316cccf3d9ec46a2b6fd
        0xced4aa7843f1dbdf748934dda70332b917d12 0x83c81be62135e72f75660e3aefdbb1802b0e6 _ cert4 (by decide +kernel)
    have cert6 : Nat.Prime 0x1a691a6e6b4650064e3e2b995b69a787cc98303 :=
      ProjectiveCert.byCurve _ 0 0xcd166fa084e783de52d0478902e52d6dc02dcd
        0xfe3ea68d712c400400fe751ef6b3ac82371a38 0x173de23d6fdde280fcb4c29c7fa146924d29afe _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x3b5eec67ba4127b0deb3fd27b86296231978162e80f3e8811675 :=
      ProjectiveCert.byCurve _ 0xdc3bff74dd9cda00000 0x1324ea3316a88347ed4399d920e192a147a2e8c0e8e57ad7655c
        0x11eb568e849a705d7220045052dd2e178a80ce0143f824757472 0x3105c13a08b1a9d36fd482618776de12b64157ab3200dd1a5738 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x74b42a297490107e41acd27fb331f3aaeba0417bcd09304289a4ae59362f :=
      ProjectiveCert.byCurve _ 0x74b42a297490107e41acd27fb331f3aaeba0417bcd0930428780dcf9362f 0x3b8b2517272bac43a11baff31d1d8fc18689bc3c85fd6482c1e56a86566e
        0x3b693000f7c4dec56ad2615ab68d4d91e7c8a9b9b0a09440ccd67ad056b1 0x447cc9cec2dbf0b5935cfc50bc13db80577ee7f03b6e8db3243a7676f7e9 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x15e94d021c1d0c39ea1de10136069f9927bb13cc1f5f73c94cb000d079b0806cd79899f13 :=
      ProjectiveCert.byCurve _ 0x15e94d021c1d0c39ea1de10136069f9927bb13cc1f5f73c94cb000d079b0806cd76753b70 0xead2c5f1d168f5465c4ad8e4f5532cf26ead147dd6c955491aeaef78e4bbeda93a9f7322
        0x527b8edad23317ecc631bf0db2fd660c54dba55dd86be7542432a70f7bf6849d8fe41927 0x8dd729d60f9c882800332a157c897897704ae5970a42b766653c686192f1838045f6f823 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x429958b4c0cc5f20b35253acda3dcf6cc8067229d64e1f1965968425a38015d6a3dfa5ff7a1d5c57d :=
      ProjectiveCert.byCurve _ 0x429958b4c0cc5f20b35253acda3dcf6cc8067229d64e1f1965968425a38015d6a3dfa5ff79ec161da 0xc011c2ce442bd56fb5efb4dc9bac2b82f87c269244ac5b0662518ab699fbe9c193d540eb0e35fbc8
        0x373d423a7646d43c8c06ad646f82b2a79ab59496ec051e819c24251214845fbf1d42f512fc0d40db8 0x26db5e3fa9ce91905eb6b01539cc262a4ea23ef737639b9771476dfb4b03f10112d45cfa6f1268e11 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x1ba928bee8345b170885205b73f1b9ab8292f2994bae9edbf40ba6d3b699baebe771c328ceea5ef859b5785ff :=
      byOrder _ 0x7932a1ecb2f5a7dbc8b1f082435e37402bbfb342018ffa27dee4ba70be2aed5459e545300f4050541165a77f [(0x429958b4c0cc5f20b35253acda3dcf6cc8067229d64e1f1965968425a38015d6a3dfa5ff7a1d5c57d, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    exact witnessOfData _ 271 0x86d5317d94223584e6a7ed19c9cbeaece71c0c4cfdc9d09c6a3a4bd33fb69c06aacda92e8b9cb1aed6495c61ddfe 19966 0x1ba928bee8345b170885205b73f1b9ab8292f2994bae9edbf40ba6d3b699baebe771c328ceea5ef859b5785ff
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert11 (by decide +kernel)
  · have cert0 : Nat.Prime 220123 :=
      by norm_num1
    have cert1 : Nat.Prime 2309 :=
      by norm_num1
    have cert2 : Nat.Prime 0x3ba4a09bc9 :=
      byOrder _ 0x35b9b47a5e [(220123, 1), (2309, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x10c64d2bd089 :=
      byOrder _ 0xb65cf0f360b [(0x3ba4a09bc9, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x2092aff5e64d26eb :=
      byOrder _ 0x19b5c16d79c1e181 [(0x10c64d2bd089, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x218ec8a1076eb7a65657271aec502d :=
      byOrder _ 0x106d0e076092955db5cad3ee4a0f3f [(0x2092aff5e64d26eb, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x29f27ac9494a658febecf0e1a764385 :=
      byOrder _ 1048576 [(0x218ec8a1076eb7a65657271aec502d, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0xd4c9fe0248fb9807ff4aa948918612f142b :=
      byOrder _ 0x65f8f6c78baa83b97b6ddedd02b043465a3 [(0x29f27ac9494a658febecf0e1a764385, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0xc81cf5a0a6229b39855576b2fedad650637705 :=
      byOrder _ 0x8d32422e2b4031b0449ee2a8e090f1c5c36ff6 [(0xd4c9fe0248fb9807ff4aa948918612f142b, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x15948aef3f0654a45d47ae14ff8769c58393489be7313 :=
      ProjectiveCert.byCurve _ 0 0x6b8390862ddb23a06376c0fca76a5af1dbe3cfd488db
        0x342734982ff41dfe9c265c3395b00c0646a1eaee75fb 0x4f213ccd5a878526517eb05fa80ac86a6ba96be651cf _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x3d90748d160fa3be5b05228ecc336ca8575a018f8bb7ecdebbd1 :=
      ProjectiveCert.byCurve _ 0x3d90c506f08b34f0372818bd5b19c30b769861595d1ba54c27f 0x426d7b3f17870350e9d71b92ef7b72018e87cd848a57570a06
        0x1d3aad4f3f3bd1921de99406565fd26ed1a44a1e8b325a7121e5 0x2d54ecc7af108d55964e7fcf9701f7a23d57fadbcd51d63ad1d6 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0xa5b7b1dbe729859378ec6db07469cd13a19e70ccc96149921857bcacb :=
      ProjectiveCert.byCurve _ 0xa5b7b1dbe729859378ec6db07469cd13a19e70ccc757dd6c5a67bcacb 0x9ff80235a7a958edf0fd869a5042b1c452d6fbd8e2535020efce901ca
        0x1b4e717096cb9bffb3e642e28dd9d60eaf5f9ed6397dee2134ebd1499 0x902ff0bc24346bfaa21191c5593a52c71dcec7dade073e4111d5dfe90 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x454e0a814353f951f518ed316ad74b3ee33e1f0d58a8717c51ffcc5306533639 :=
      ProjectiveCert.byCurve _ 0x454e0a814353f951f518ed316ad74b3ee33e1f0d58a863b892087e7938b33639 0x3b2d70ef8a6e9a3b8976881d58141fec11d2da8686c34e49edbd92df7f52a805
        0x1d9b0b619b9b8fa4b184c0bfa9d0a11d422af668bbf3cfe430ea80b28ed5df6c 0x409bf723eaf8a3c64ca92132a6eaf81b4b037e1624ec3819d98abf69f3d74306 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x50b7af65a71bb3b92dd7e992c8fda73df61030e0ec326c5d65c1e6ac942ce33d80c78ad7 :=
      ProjectiveCert.byCurve _ 0x50b7af65a71bb3b92dd7e992c8fda73df61030e0ec326c5d65c1d8e8d4359563b3278ad7 0x4c01e8b2f6f870122d7416bc571f376d05f910973c0fa7a7cae68b0fbcb045c81f2217a7
        0x2510d109fca6ced502057a07e75d571dddebd51b394782051c98d71ea02dd79dda791a5d 0xc07e7e5c043e9143b7de2a56a65dbd264ebd4f351e4558837c7e94918894f55d184c5b4 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0xc97262be61f36cb7316dc2fa705b58ffebd2bbdbb2f0660872eca4043efe3a5c49a6e8d7369a7eeff :=
      ProjectiveCert.byCurve _ 0xc97262be61f36cb7316dc2fa705b58ffebd2bbdbb2f0660872eca4043efe3a5c479d7cb178aa7eeff 0x58599c281e734f7a69c3fe41f8ab2ebb7cd0fb9eb42bb6e18bb334473087357bd43b71b29cb135153
        0x2fa21bd1b3b5fdb2f7517d04b7de66413f9a37b1bfc95a10179243f8b8c630b7b56b251900fa88f07 0x7e0134b07e11016be367b4384e7f78e542e8cd856fb7d8c38888a9aab3090e79957cbf3281b594a8 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x7e63ca6d3c16559cc7398b53e97eaf9b33f243e3728b6969fb425ba539dda954f21fb1f9a5fab7097fa2565657 :=
      byOrder _ 0x1bb82d4ed671b32d85f1e5c60d16ff569d37be24aa8f1f8abc540f7b88c81d7ba3f1141f86f0e171233a54e27a [(0xc97262be61f36cb7316dc2fa705b58ffebd2bbdbb2f0660872eca4043efe3a5c49a6e8d7369a7eeff, 1)] (by decide +kernel) ⟨cert14, trivial⟩
    exact witnessOfData _ 277 0x91e4ae8ce14903e8cd93b38ce759a5325611594f4e9b5eb93ef1140b93f096d336d0880f5d108c422ddd60f5e533d6 75649 0x7e63ca6d3c16559cc7398b53e97eaf9b33f243e3728b6969fb425ba539dda954f21fb1f9a5fab7097fa2565657
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert15 (by decide +kernel)
  · have cert0 : Nat.Prime 203897 :=
      by norm_num1
    have cert1 : Nat.Prime 0x3c7ee1c3d :=
      byOrder _ 0x8a1cb88e [(203897, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x716de74f261 :=
      byOrder _ 0x614192eb051 [(0x3c7ee1c3d, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 77101 :=
      by norm_num1
    have cert4 : Nat.Prime 0x10d148c59 :=
      byOrder _ 0x8783917e [(77101, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x5a64e725e7 :=
      byOrder _ 0x3f8575077e [(0x10d148c59, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 5741 :=
      by norm_num1
    have cert7 : Nat.Prime 269 :=
      by norm_num1
    have cert8 : Nat.Prime 0x293cefd :=
      byOrder _ 8988178 [(5741, 1), (269, 1)] (by decide +kernel) ⟨cert6, cert7, trivial⟩
    have cert9 : Nat.Prime 0x126c99a48f :=
      byOrder _ 0x16fc3aa2e [(0x293cefd, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 439 :=
      by norm_num1
    have cert11 : Nat.Prime 61 :=
      by norm_num1
    have cert12 : Nat.Prime 1285393 :=
      byOrder _ 617770 [(439, 1), (61, 1)] (by decide +kernel) ⟨cert10, cert11, trivial⟩
    have cert13 : Nat.Prime 0x19be2651 :=
      byOrder _ 0x1307aa9c [(1285393, 1)] (by decide +kernel) ⟨cert12, trivial⟩
    have cert14 : Nat.Prime 4513 :=
      by norm_num1
    have cert15 : Nat.Prime 1249 :=
      by norm_num1
    have cert16 : Nat.Prime 127 :=
      by norm_num1
    have cert17 : Nat.Prime 13 :=
      by norm_num1
    have cert18 : Nat.Prime 7 :=
      by norm_num1
    have cert19 : Nat.Prime 0x1a7c400565dd405273c16bde1f5f796db6ef72993301ce4157b0e1c14fa2e684bd262019f183335331678d9f616ab :=
      byOrder _ 0x1004cc0e4942e69f1f5e85b133f43c6651136ba4caeb8fbadb1dd010c3b2c73b769d42e4fad165aae49578877f59d [(0x716de74f261, 1), (0x5a64e725e7, 1), (0x126c99a48f, 1), (0x19be2651, 1), (4513, 1), (1249, 1), (127, 1), (13, 1), (7, 2)] (by decide +kernel) ⟨cert2, cert5, cert9, cert13, cert14, cert15, cert16, cert17, cert18, trivial⟩
    exact witnessOfData _ 281 0xa0240398a349254a89a72015a9f1665440790b080d488af956169f00b563158dd72ae558dd2729f4a457ff6de895e5e6 24766 0x1a7c400565dd405273c16bde1f5f796db6ef72993301ce4157b0e1c14fa2e684bd262019f183335331678d9f616ab
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert19 (by decide +kernel)
  · have cert0 : Nat.Prime 27631 :=
      by norm_num1
    have cert1 : Nat.Prime 79 :=
      by norm_num1
    have cert2 : Nat.Prime 31 :=
      by norm_num1
    have cert3 : Nat.Prime 0x20f7c6d90381 :=
      byOrder _ 0x10f248da94d2 [(27631, 1), (79, 1), (31, 2)] (by decide +kernel) ⟨cert0, cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 0x18b9d522c2a0d :=
      byOrder _ 4096 [(0x20f7c6d90381, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 37537 :=
      by norm_num1
    have cert6 : Nat.Prime 0x5af435b5073547d918c0b9e23 :=
      byOrder _ 0x255c931b981d456c05775fac7 [(0x18b9d522c2a0d, 1), (37537, 1)] (by decide +kernel) ⟨cert4, cert5, trivial⟩
    have cert7 : Nat.Prime 0x6870323b61cada03f4402c710c85d :=
      byOrder _ 0x5e7ab9f2d15dcc705c03aba2ef51f [(0x5af435b5073547d918c0b9e23, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0xbc493e68ef6be97e3c10a549bb28d0314291bf :=
      ProjectiveCert.byCurve _ 0 0x592824445700863bfcc212b16c2f1ac6230d59
        0x1ed9653a387c7922e07a36ad7d92596b39e546 0x768cee67ff0b0e45ffe48dff0410373b75c410 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x7bad5240e48944e8ca4f50a131e728a62d9313823abc857 :=
      ProjectiveCert.byCurve _ 0 0x177e78160dce4e9a54dec041a41b864489b8a12dbc1ea5
        0x55b839429354d885f7eaa578de3658cb320b6b6c6fd3698 0xb328a8a1df7208cdaf52a2cc1c41a997497e4c75860a97 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0xb3b020b128092f8df76e9c35276c086726fc9f75fadca65259 :=
      ProjectiveCert.byCurve _ 0xb3b020b128092f8df76e9c35276c086726dc08b39efda65259 0x3dce6e07047fb3f67954440265da46c6609a424d1bbee0eb8b
        0x136d64ebe5d6a17b8433afab3eaa9107eb2bbb8c7944a169ce 0x738d098e76d6edec7f1ad25dd14bef88d35a9a55bd7a43e0c1 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0xa9442a984218bb0b60adbc8403b5bb01e61eb00f589da42143bdae12665f71 :=
      ProjectiveCert.byCurve _ 0 0x758bf39160f07b97051d3765a6080150bb240063a7068a8eec82bd0c7833ef
        0x2cb76a1ee725127f572b915d5288915f86dbb50be70d382e0fbc64f375dbf1 0x525ea223bb480e9aa9dd2794975ee37832ed30d8235b81d26578f50908f5a _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x404d102fb31582bcfda503251774b86188467d543be416a55705dc92be089d0e73567c221 :=
      ProjectiveCert.byCurve _ 0x404d102fb31582bcfda503251774b86188467d543be416a55705dc92bbff30e8b5667c221 0x3e8708058da2c8693a48b6874086d2970899cba353e20988f0ed537190f748d3ecf9d188f
        0x3342c331b04447a32fe4a46778c416eabc73e880bf8343a8a6ec065333583109881646655 0x3fbd56a4412fc087ec591f0dac0824e9d63a084b59f8162bf7613074e0d260bee974480d _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x4267b9273b6c9e8b4fddd130dccb3c58bc145c1ab4cb610c67e997888bbb384ad2bc505eaa27158c92e8975251 :=
      ProjectiveCert.byCurve _ 0x175f83c1deb226347b68896203c0ca67bc773111d9bfb430b9ad19d4312c06755d89b371962ac2192d4410caa7 0x28662ff82d011ac4f3b3d5d9473c28a715d8829b62f94756b40965c4337178368c8c02b1ef2e9ab09a26b5d505
        0x3e7246f5a95e22213e8b3af0e1fb22b47d6cdd39b7a6cc29958fd69059241f22b66984309f41cd6cf6233a91a7 0x20012221487da4acf60ed79b3fc8fde02e3b115479e24fa9d3f4c4bec61b6b33f2d5b41d2ecdcddfa45ec2cd39 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0xa2a27c0cbf9fa3c37d586827c5a09809ea91751b402de1ed1c36aea9e108447bf062486df885bcdcca84392b10751b :=
      byOrder _ 0x3317e6384eb8a18cd8cc94b055df09cadc35c7ed1afbd9a934abb5dfcc3508396064fe909441990435ff17a88438e3 [(0x4267b9273b6c9e8b4fddd130dccb3c58bc145c1ab4cb610c67e997888bbb384ad2bc505eaa27158c92e8975251, 1)] (by decide +kernel) ⟨cert13, trivial⟩
    exact witnessOfData _ 283 0xb107cff9bc81dc39662bc077f2dddc1f2345cf31e6af31a1a22b01c5c88488d3ccdc6b893c7a4b6171ad475e801db52542 71337 0xa2a27c0cbf9fa3c37d586827c5a09809ea91751b402de1ed1c36aea9e108447bf062486df885bcdcca84392b10751b
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert14 (by decide +kernel)
  · have cert0 : Nat.Prime 5507 :=
      by norm_num1
    have cert1 : Nat.Prime 2087 :=
      by norm_num1
    have cert2 : Nat.Prime 0xb58271e76f :=
      byOrder _ 0x65c4014e97 [(5507, 1), (2087, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x317ccca6255775 :=
      byOrder _ 0x1b9a3aa8bd1d77 [(0xb58271e76f, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x2501960d6b7cb86c3f0f :=
      byOrder _ 0x4dcac722bfac7fdf8d7 [(0x317ccca6255775, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x51b3bc5be903a7e4feb5d9ffbc22f9993 :=
      byOrder _ 0x1f3ca368e9db3503c4eb6d4a27bae05d7 [(0x2501960d6b7cb86c3f0f, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x70be8c6bb7ba5b457cbfe14b59f3a812815f6cb6ab :=
      ProjectiveCert.byCurve _ 0x70be8c6bb7ba5b457cbfe14b59f3a812815673d6ab 0x12ffd3afe6356e2cfd6373c6d0f7f3bb5a18b3f34e
        0x6ddfd4827f026db228092b1062d31b949587cb3742 0x598e6b7b4c5692dd22f75f54fab7031e49cb91626 _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x34401b328f13e36d7b00b69c4992e34deed9eb889ed9659328db4613 :=
      ProjectiveCert.byCurve _ 0 0x25e2f2be921d74a7a1913604a8d8d90971f9256cdbcbe72aa72dbf96
        0x1e717697dfd2668ead3bd033ee642fbf0cd7472fff01a814dadb8809 0x20e5fe29509abe9a43f6f7b7bc8be47370763ef7349bd7a88205520c _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x25fd66e2495f03668ffb4595677e956d8c87d0668b486a0e683a44f8839cb :=
      ProjectiveCert.byCurve _ 0 0x83589bbf6ca85d27b71cab2d7ebedc0018dc174cb775c9201aec97f7b16f
        0x13dbd843ae55b3c8550f4da6835d42b593eba6fbeb35bb309a28cd92e8e20 0x2399d854e8d9548d56a3aaf6a3b9e3708c6022249e10b258f34d090298f75 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x6f409c452758a0b389ec0e72f88d0db659862ffe82a4216a7148162641668f71fcf1 :=
      ProjectiveCert.byCurve _ 0x6f409c452758a0b389ec0e72f88d0db659862ffe82a4216a71481626416686791cf1 0x1ecbb2a5041c6c575013966a0dc8d7b5b2eacd838a56e11f775cf165da7e2f29e85b
        0x40921f829bcafa19ddc974f5673826c7f037da983ebd6bee810a9f7f29dbdbd462bf 0x39d0e849d85b219184e20e38f4fb9200f6c6feaf2a851c863fe3ed099308d0e9e5a2 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x332aaa95f160a8d3859b8dddf2a66ad8bf5fd5884f6ea6752cecad1c8575f50bd56a5ec970b4d :=
      ProjectiveCert.byCurve _ 0x524e2e6dff3fcb8a09bb69b02f01ee45ded0c4f5bcfe67dfca779818783d60807bbbedf3d9a5 0x3064990655773663a32ad0252ce8abae7c36a71affe1022de29354b7f2e16be8b7a5659c4c4d9
        0x137cdddc24bf4cdf7200fe225ae8d20cb87da3ef0cc46b61f9535cc3599e9644a9d61f5750c16 0x3038371d8178dedaee927664768147e2dad3f52ebe64b64860440dd75628bfdfcb5ae0c5fc00d _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x48c0aa8d3335700cc1f92db795049fec301c439b5ea44170d5db03c734c6bc3160ea1529e70216f :=
      ProjectiveCert.byCurve _ 0 0x39cf47a46fac25eba574f34a7e182e58341c3a6a5df58ee884167788a7fafdfc5d2223251aeed28
        0xdb63176b0946a320d82088704780cce0e914fcfba2e3db5f86ce9509035c34cc525c3bebe76660 0x2dcea445f0d5cb4a672b1cc8ec0c64b127c5f1adad5df05086a657b650a30e320d9cddeaf9bef20 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x34e9a00a91ae6d6e475369eff4b14d0f973d8e6b9b93d2a50c88deae1a77939fa76b44e06dda92496b :=
      ProjectiveCert.byCurve _ 0 0x138723fba696725e31c125e26537685ae5a00f126f67425fed972336e9c612bd017a52a27d97b443a3
        0x170b1ff2db36575c399fe50f2444288dd8a1945fd49aedd584c56cb81e6fc01715df4a0c93887ce77a 0x10f810b45d95c47284332c4fecd507babe93de7b45895bebf697fc67ad7a2c1836e2680ad76460c1c8 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0xadca989cc44a0286783afaee7e507eff3a2e7574cf30fa2ef83b1b4dfd097f55aa1483f879b7b9348a36a639297be8f5 :=
      byOrder _ 0x2a90ac19593b1074c326cc46a1be884fba328151f0482483a689be200766f051a3b04410c5b967d986c7a84ef295b76f [(0x34e9a00a91ae6d6e475369eff4b14d0f973d8e6b9b93d2a50c88deae1a77939fa76b44e06dda92496b, 1)] (by decide +kernel) ⟨cert12, trivial⟩
    exact witnessOfData _ 293 0xca9df108d4c0a10db1f0134948f7ecefa35ee6241d0683cdfe9b39075e7fb09a697847141237f846871b52af28a20053a48a 76406 0xadca989cc44a0286783afaee7e507eff3a2e7574cf30fa2ef83b1b4dfd097f55aa1483f879b7b9348a36a639297be8f5
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert13 (by decide +kernel)
  · have cert0 : Nat.Prime 49663 :=
      by norm_num1
    have cert1 : Nat.Prime 157 :=
      by norm_num1
    have cert2 : Nat.Prime 0xdf4037253 :=
      byOrder _ 0x35761b1a7 [(49663, 1), (157, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 20921 :=
      by norm_num1
    have cert4 : Nat.Prime 1882891 :=
      byOrder _ 760388 [(20921, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x2018f64b :=
      byOrder _ 0x197f0d45 [(1882891, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x30492f18e5e4f1f1f21a3af :=
      byOrder _ 0x1f5da13568efac9f3edf536 [(0xdf4037253, 1), (0x2018f64b, 1)] (by decide +kernel) ⟨cert2, cert5, trivial⟩
    have cert7 : Nat.Prime 0x7405c16123f5cdc3a24b62c7b87ed144b5 :=
      byOrder _ 0x3570bde8c22eef76d31be90a6451ec0600 [(0x30492f18e5e4f1f1f21a3af, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x2f22568f769bdb977918647dd9396f04362d :=
      ProjectiveCert.byCurve _ 0x2f22568f769bdb977918647dd9396f04362c 0x8ccac75d9c55cc232695a0ca7afd50efb78
        0x3ec3f933b8b728e2f5627a24440378696d1 0xbc895a3dda6f6e5de46191f764e5bc10d8b _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x8b5f366e2485490e1128b609de5a280cee09f803f2e27 :=
      ProjectiveCert.byCurve _ 0x8b5f366e2485490e1128b609de5a280cede7baedf2e27 0x9cc5ffac4b79e81b8e8c5cfc4dba3dc791a81188f7de
        0xbbcd9a12f5cb5b5e90049f59c824f766803917bf1140 0x50fa732e190c41a8a1a2a1274e6595ca3961b24e401fc _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x35bf982fd5209e0dac312c8487623358c755f6765b814b319314acf :=
      ProjectiveCert.byCurve _ 0 0x205824641de3a1e34d6b61ee216cabe75571c0df227aa53b0a2fd23
        0xae034a49de85366b459cebd509f7f1d71632f329e1f7a94064d862 0x33c1fad8ba4555d446fff1fae12f27f6acfd721328b564da67b5185 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x4c6c6c64030a60bb70d5eb4c707fac342508611f1496d010885b34f311 :=
      ProjectiveCert.byCurve _ 0 0x56b19c6258850ff9962b54ea5ca211fe07c408ceb6041409b2c97fc33
        0x1e6115e415c26b12e9e6d775824a7e3dffef745af97ca331aea8067139 0x1ac0a8342ee89ee0f8552f5fec773bdb4c134d6961593a936c3c491905 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0xbf0f0efa0799f1d49a16cc3f193f2b0399dff73003ecc74ff5d995ca99d :=
      ProjectiveCert.byCurve _ 0xbf0f0efa0799f1d49a16cc3f193f2b0399dff73003ecc74ff5d995ca99c 0x4c81844812fb621eb79b686b74a088c834f478f8e4616182884a7332041
        0x98990083d75a0266db6d6d8f88efb285099024ccec68ecd65ce209b2394 0x2fc3c3be81e67c752685b30fc64fcac0e677fdcc00fb31d3fd766572a67 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x23f1a4f0bfea4f414bbc11b14f799ead5ccecc23c6f8dab40113eabfc2ff4f40c9 :=
      ProjectiveCert.byCurve _ 0x884c49fc974a115509c7b01befac248a587a00de31cbfe7aac8b92a58dc344c51 0x46c3642b924afad7aa88fcc293138327a286be1568a208e818f71941420919aec
        0x1a52083b625b712071e9599645f097b2d52e831a1831c733cd310b0c3b6e4c249c 0x1cff159b62716d68e5685c83fb7c021f094be496b003328c0ef896031cb959f69a _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x12785889cf1a0aac5546fad66d0f0693e4f8a6fb5afa750f510bfa0b53fc1935d9ab699 :=
      ProjectiveCert.byCurve _ 0x31c171fbcdf0a1faa036ffbac9bc4c42c22661bf769510140ac7abaa6b46543dcaf5bc 0x10d6ff4d48b4c7c9df18e12026af58d4c41d58fc1c73028ad53fa399601096a54111aa5
        0xbfa2824ef8e3c741ca74a5512593928a2c356e9e0cd16971d5dac1bcc543735f187275 0xc705c7ef37c287ea80dbfeeb26f1310b089986fdda5440502b1eaea9ad1950f72bd6f _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x2946e4f0816b14cfec3b4828d24e0b1b0c5385027b08b6f5a62e159ea5bc4318ad0b57ffc3792bd6439a6b7f :=
      ProjectiveCert.byCurve _ 0x1898d44ef9d4c4dfe93390e49b56966b6f9e74b98c750af2e3862baf8d9d8f64349d6c17f68541333af9aed 0x2661788a7a82aa295ecbaec29b7b4addfbdae7da3d247fd504d7941802be20ecc4e0da83c0c313e0905b41b9
        0xb8c3549e0d0f3452cfef929413b68e7c70ccf76e9a4d213d1a09f4941417d1776bc846ba081f45328043431 0xe455c79d1ad398c9e5b9822c4088880d2fd7e9ea50ca42d9589fea51b05a33e7dcd055c1f615475b16037b3 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x1e1a0cf7cfc38b78fcb5f1915f469577f1ae59ec6afb4adb7b3491851a0864c0f0e439aabac0bba71768c50ed97e085d679 :=
      byOrder _ 0x167fb356abe1f3a831cc3c21dfe64ffae518d9a6937bc2684e3c85b5d5cf7ca86c750e233917d3c585723e92308672c82f6 [(0x2946e4f0816b14cfec3b4828d24e0b1b0c5385027b08b6f5a62e159ea5bc4318ad0b57ffc3792bd6439a6b7f, 1)] (by decide +kernel) ⟨cert15, trivial⟩
    exact witnessOfData _ 307 0xf2fb680d972301236c62e720e281512360eacdfd4eced01008542563d65320c92c7b3d3d11d91ebc9405c4280dba46644e517e 33063 0x1e1a0cf7cfc38b78fcb5f1915f469577f1ae59ec6afb4adb7b3491851a0864c0f0e439aabac0bba71768c50ed97e085d679
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert16 (by decide +kernel)
  · have cert0 : Nat.Prime 164503 :=
      by norm_num1
    have cert1 : Nat.Prime 0x12bdc629b :=
      byOrder _ 0x105a0dffd [(164503, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 1637 :=
      by norm_num1
    have cert3 : Nat.Prime 376511 :=
      byOrder _ 310453 [(1637, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0xa9ff5cee2b433d2bedcdf1 :=
      byOrder _ 0x58cfdd2cbb1a899c0bec19 [(0x12bdc629b, 1), (376511, 1)] (by decide +kernel) ⟨cert1, cert3, trivial⟩
    have cert5 : Nat.Prime 0x2881d924c04f059377aa126d1 :=
      byOrder _ 0x1c121d6cef533f4f3fcec631d [(0xa9ff5cee2b433d2bedcdf1, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0xa96e9e21817a8595cf4dc8866647e0ad :=
      byOrder _ 0x43aa8b3c003b6a110138f184e0e209b4 [(0x2881d924c04f059377aa126d1, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x2f3b5bdb51c8e66d6b55f81c943db6786b7d56fbe1 :=
      ProjectiveCert.byCurve _ 0 0x1b6b1b19ec929e4e329ad6a4d41a59412b4a3ea05
        0x17370669dd6f4468a12fa39fd076cfd49305ded14d 0x187d97ecfaffdfc6f549056426f09780cf7065fddd _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x179a30367aca83b14d8c910f507fc53a03bc4ca7cd17d201 :=
      ProjectiveCert.byCurve _ 0 0xe785d1931f1ed4d13b7b1ab8b97d53d229d90f2b1f5e8b5
        0x10dc36e017c6744fd7d408e2f4c8f91bf2552a784c3ee70a 0x141b0ca02fb5fe67a0e009caacde9e86c0cfcf8575d1ebc8 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x4f602d0dc1113a13c4cb5c0fa775e0fde7f24912c641caa36b9a87d :=
      ProjectiveCert.byCurve _ 0 0x367b53cd408618b3a2f81c83831bc1bf1bd9cafb1e0577e8ab55622
        0xe5764c66f221d200aa4b5a0c2ff9606a2223deb89b25bd2eec6aea 0x15119a282c2728fabe296f0b28e902d3e3d62527a582e3c2b7316c3 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x1744a9982e164e3b97b914d7647307801ba12d49b32e0c29dd43ad6a556191 :=
      ProjectiveCert.byCurve _ 0x104aa0a50cc4fd644ef700fa64a3cfd014272e999d8903733483aa60c644cd 0xc6d01cfa2be9ebcfa9d78f4ec465d2c7b47becd9619d791c3a775336215ad
        0x13b9a13151eaed355e190a09b7fbc35b5e212a09264da6c039aac02403cc10 0x172d4d791c14afc5bb4bea7facf3eb820fa262605e027818590edc37d1116c _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0xa2e0a329429c23a1260f91e3bf253477189330a6e6353d963ae2e3ed889465 :=
      ProjectiveCert.byCurve _ 0 0x2ce640d46ebadbcdfbc153d669f7b2395f18663ade91ccfc393d3294778977
        0x3b74c58806c1486abb322a4d6ccf3d7a91517b1439ab8b4d4f6f6c2195ed4a 0x4a9dd895b3368ba0f4d17e7e101d7043df7a8687b9608ceb484928c5d286c8 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x7a6153407c2f657a2efdd759752601ac481033cb9d8b1770a92cbc08bc829a0620879 :=
      ProjectiveCert.byCurve _ 0x2753d9fdb9c60eb13137104f592e97540e0d352117096040d765140218c2cf56ea9eb 0x70f8a9ca3a2261f173a4390a261b0157ad4bdae806bdaa2224a4cf2c8ad019b375230
        0x76032433901b9af4c3d1efb83216337e1a522ae63f8e661f7a957e675c0558604a8f3 0x286d4b4f8d7d5d0ad80d39ea3395264015875a3b2d251dec60247402b5515a5742c99 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x11d7c63c650f24cb85bf8f5c9d6510e2d1607ecd2cbfc6d6dc0b56fbdd7b5238cd20ef9a55 :=
      ProjectiveCert.byCurve _ 0x11d7c63c650f24cb85bf8f5c9d6510e2d1607ecd2cbfc6d6dc0b56fbdd5abb767141ef9a55 0x100885b0ab08fde766e178ddc97d3193433dda3d76b3548b171395e96f42465c840741a301
        0x10bacb0478e21e331872f1e9ba628f8b971ad80c614e630537508c7f2e98980ea33dc68890 0x4ce88dd014dfe13aa15ce6f07e9aa74b0077ab205b421a6f5df6f2eb6201f90b0fef6573c _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0xd495cdbc4c26547e09d3adbc2b128e9d5865c3b9dea4c8e7b031a7d3e5a5dab132d289a4faa4ed00995 :=
      ProjectiveCert.byCurve _ 0x4ce81e3f2fbcbcd16fbdc2521f57745b3d960836074cb639bdd48b37bb21fad4bc3d56d78056c81a72f 0x2c074a5747dbe0bdc93f98c53fb672966848c496c4efc2021318fc1cdf5e71a634cbdc5f8dc024458
        0x707a0acccf1c2dfec56015f7da72ca1c8537eccb83ea76e1393e3076f571e5b2977550bcff72c31e332 0x6e08a4261c5817dd67768ff90407285682fd8cc8beb9f170a3bf5741d51980b2c126371734554d5e5f5 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x6654f85fe2fbf76e07c4f842730fd7cc77bc447e69d488cbb5ccbe7b193f57d31466e0e8f1b84337439e657 :=
      ProjectiveCert.byCurve _ 0xda4fa64ffc991bd0cfea7140111c50b7bf31f8d77d909d0b40bd2522e48ef136b19b85d5bfa351db4068d9 0x29bffb86ebe1636dd9b50e73099ca3fa9ecd9e17e92d5c43d8fb672e6da84f1628624be1b953b2c88ba2713
        0x3899c6633dc9f8be19ad6826c6e941cd3ef0d6ad2e155a347d1e8a4d7f83c940aac55d67acfde9621f0a91d 0x899309c439ff15692bd91a68cfdc8655a712f1739ccf3919c223fd880e16863523f14bdde1b462c6043211 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x28357420d44e76a96c32146fe4ea823291344a33e532b8fb84cf256e86dead35779e9139baedf8853b3f300a2b715abd1c381 :=
      byOrder _ 0x24ccc7d7aeae2f8d89b30ee424df8ad7fdc06bc70a62fcd2f1a9e746704d00b7c95a5b8684c3c55092805cbcad28bb334dfc3 [(0x6654f85fe2fbf76e07c4f842730fd7cc77bc447e69d488cbb5ccbe7b193f57d31466e0e8f1b84337439e657, 1)] (by decide +kernel) ⟨cert15, trivial⟩
    exact witnessOfData _ 311 0x1272f6b68829b866208ac26c8f32b1991fabd403ebabd3ec37a1e396c495efcd46509b76530aec45717d3014ca8ad4b83db250012 30070 0x28357420d44e76a96c32146fe4ea823291344a33e532b8fb84cf256e86dead35779e9139baedf8853b3f300a2b715abd1c381
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert16 (by decide +kernel)
  · have cert0 : Nat.Prime 1327 :=
      by norm_num1
    have cert1 : Nat.Prime 283 :=
      by norm_num1
    have cert2 : Nat.Prime 61 :=
      by norm_num1
    have cert3 : Nat.Prime 0x462b8228e5 :=
      byOrder _ 0x18d591dc54 [(1327, 1), (283, 1), (61, 1)] (by decide +kernel) ⟨cert0, cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 0x149c4522d2f56143f :=
      byOrder _ 0x1188e2030f17f405f [(0x462b8228e5, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 139 :=
      by norm_num1
    have cert6 : Nat.Prime 59 :=
      by norm_num1
    have cert7 : Nat.Prime 0xc7b81d :=
      byOrder _ 0xae03e4 [(139, 1), (59, 1)] (by decide +kernel) ⟨cert5, cert6, trivial⟩
    have cert8 : Nat.Prime 0x15d8232d :=
      byOrder _ 0x10000000 [(0xc7b81d, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x1bb1c3fc0d1fb4e9cf2cc105ae14e3a8d :=
      byOrder _ 0x7b9cda4ee4cba60e6aab86c18a1cf2da [(0x149c4522d2f56143f, 1), (0x15d8232d, 1)] (by decide +kernel) ⟨cert4, cert8, trivial⟩
    have cert10 : Nat.Prime 0x390dd4742f80164c2112f9e3e7c1ed9ffd96d164e5 :=
      byOrder _ 0x82c1c89474482fc2e0d210cbd5f5253a24d6faccb [(0x1bb1c3fc0d1fb4e9cf2cc105ae14e3a8d, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    have cert11 : Nat.Prime 0x29f601291dd2af3b3f0027e0d582e305f8df13e4a69933cb672f5cb :=
      ProjectiveCert.byCurve _ 0 0xb48f14024f842db076fe5f20b49c0549cd00d3bdbce1368b5bf49e
        0x193417094d20959134f5bf466025e3b1c1eb25de1df1d594d14dabf 0x242141a145846589d749ab5479692fe93bfec03f23025f5d08bb1ff _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x781d833282aea83bc847a227492fb857b6cebdb61fef1a9f3f590a7afd1 :=
      ProjectiveCert.byCurve _ 0x287fcbf25b53ed3050c7e7e53bb347d7fe70f397b00ff6746c9e8815b95 0x1a620c0e8e5364678db0703d9cb778c31c00928b466ec69c97e5cf5a86
        0x19262f834abcfcf83e93930a83c4bdbe8751449042e833bfc8c9ce4f4c 0x2e6af0435c8bb69af08fc2fdea8e8d4d8c23443570e1b147b035346cd91 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x677f052cdbfaedc92438e71486596dbe0167d1f81c770ba1eb47efd0cc98352bb1 :=
      ProjectiveCert.byCurve _ 0x677f052cdbfaedc92438e71486596dbe0167d1f81c770ba1eb47efd0cc8f3c4bb1 0xe28f28641b895ea60195cae3c308499464da1f0e6d7b61f01fc8232ff6caeae65
        0x5b27e156323d8471d3cd04f7484b45c9397b3295e5094866d822a4e33054d53db1 0x30b1f35b412c4e9a0a45e5a6aa38e7678a081994d21e96a5bbdee2e3280e568e8d _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x1e9d7931f1d129b5582786ea77467d43522aab48f7156e8717ecd78ad2853d8d9bc5aa1d45 :=
      ProjectiveCert.byCurve _ 0x1e9d7931f1d129b5582786ea77467d43522aab48f7156e8717ecd78ad2853d8b77f44a1d45 0x18394605a19bb4ada77b7df626f6218152df2519ad28f85c901668d10ac11e76b7c5740e94
        0x21b87cb432eace9b4e807a6ac70d96ed1f0683007043893eb64d7ab7604472b78217c2925 0x1cdcf5cfa2c3266bbea87acacbc65314b3b504678084852919ca34a1d0b40885baade74414 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x1b1452aa13fdcec1d656147eb1c364842add2ebce8be036a028ba83d6b34f9adee6df171ae7997004cce567 :=
      ProjectiveCert.byCurve _ 0x1b1452aa13fdcec1d656147eb1c364842add2ebce8be036a028ba83d6b34f9adee6df16fa50d71425cce567 0x14f0e9f7361f80ecb2fc84b5325574584a6762d3f499f33eb6ad2d97d77affbca3d556eedf2f8e05d6ac1a8
        0xce2a62436766ac5f098fde842f8cba201ab346cf96d3372e6bbb137718ec94354e80bdd309d35047911568 0xcc6836b84ad1accd7247752bbfb99c90e56f8478157eeb4b36e67db56eb0ee7292716fb751cfa6ebee5f2e _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0xce0ea506301f514afaf703f410aad0ddb62b0fa57b057564ebcf1eb4c66905a1f8129f0ffea5de525cdfae249 :=
      ProjectiveCert.byCurve _ 0x4caeaba77c13eb1a2248874f9aa6d9662ea544dcadc4622971a78c73dc9939a57271c83036519ffaacece165e 0x11a3ebb889d3df9b7cb8c3a9901c0fa577a92e0b4d693a098190b32c24bd05a57e0093be84d21af905ee4eced
        0x92ba898a1858f0418227170d1619a5767da9550006c10f0fa6a456691bc4b2c0dcadcd2436cef7d6062e7f012 0x5e639421a2866635a5208847a8aa6294ad518b708e33d21a1f6382a0e01f30860a8e3cb6a17d73af8b2d43cda _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xd9d9d3f17e0e21e9a4cab98b699b96f014f8dc0db7f740a31b37a411e500f8f26dff241cbe997c7bcc3dad188924251 :=
      ProjectiveCert.byCurve _ 0xbdff0cd5bd179a9aeb868aaaea7d63becd54f82d7d2e7d9d25e6220196fff07d1d4207fe603d720502b3c7c0748bf24 0x9118df7a7bfc05fc009d0d8fdc6f7ca369f2e90faf3abf8efd62eee970decfc5259c48e948f746dc2dcbd1f8b6d0290
        0x7b0a5ca6fd91e0b81fcc045808edc1b1925d18e9afc98f2ac0effaa60034f8defe591e1b59da6180b11a7d611fbd8bb 0xaa5a10bc0ec83b42e9e916e0aefc3e0061a39e0258aba13bd1be1b917f40fcd326aea21d268a1ffa8b90bb286c01288 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x163396427624e5456471145a54eef3fe6a37d767257c7b07ad8ec14d40cccb060f24817d1209722c112fa39421a5dd6cf01ba6b :=
      byOrder _ 0x670118e37134c96c257763e1783076db20d74e5f332978827605414c0c51ecd54ba73cfecd1be60dcade54a52c615f3fc9474e [(0xd9d9d3f17e0e21e9a4cab98b699b96f014f8dc0db7f740a31b37a411e500f8f26dff241cbe997c7bcc3dad188924251, 1)] (by decide +kernel) ⟨cert17, trivial⟩
    exact witnessOfData _ 313 0x168e8fa52c7b0274ddc9a7b6bb14fb2437b91638cb25161bd004ef43565b5231faf88e13ab885ae0e7c20fc96ba3be15436f03d1602 66585 0x163396427624e5456471145a54eef3fe6a37d767257c7b07ad8ec14d40cccb060f24817d1209722c112fa39421a5dd6cf01ba6b
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert18 (by decide +kernel)
  · have cert0 : Nat.Prime 93703 :=
      by norm_num1
    have cert1 : Nat.Prime 937031 :=
      byOrder _ 1024 [(93703, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 2593 :=
      by norm_num1
    have cert3 : Nat.Prime 0x5dc45bf4805 :=
      byOrder _ 0x4f30e27e388 [(937031, 1), (2593, 1)] (by decide +kernel) ⟨cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 100537 :=
      by norm_num1
    have cert5 : Nat.Prime 1005371 :=
      byOrder _ 1024 [(100537, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x2f38819d :=
      byOrder _ 0x127ccb5 [(1005371, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x5e71033b :=
      byOrder _ 4 [(0x2f38819d, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x760d4409d :=
      byOrder _ 1048576 [(0x5e71033b, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 107 :=
      by norm_num1
    have cert10 : Nat.Prime 79 :=
      by norm_num1
    have cert11 : Nat.Prime 0x10fa323 :=
      byOrder _ 7212845 [(107, 1), (79, 1)] (by decide +kernel) ⟨cert9, cert10, trivial⟩
    have cert12 : Nat.Prime 78607 :=
      by norm_num1
    have cert13 : Nat.Prime 9904483 :=
      byOrder _ 6432604 [(78607, 1)] (by decide +kernel) ⟨cert12, trivial⟩
    have cert14 : Nat.Prime 53 :=
      by norm_num1
    have cert15 : Nat.Prime 11 :=
      by norm_num1
    have cert16 : Nat.Prime 4232581 :=
      byOrder _ 2989496 [(53, 1), (11, 3)] (by decide +kernel) ⟨cert14, cert15, trivial⟩
    have cert17 : Nat.Prime 14897 :=
      by norm_num1
    have cert18 : Nat.Prime 4703 :=
      by norm_num1
    have cert19 : Nat.Prime 3371 :=
      by norm_num1
    have cert20 : Nat.Prime 0x9642c93ed9cec401608b0469e8c68608f48633278909579ae1de74950897cb615d53d55bf9e949ee16a0dd085f1 :=
      byOrder _ 0x636716e5d000c3be803b47b3133d9f5571835d1f9dd97f215a52f94e3cf85edcf4a71fbf97a0c7e600766107245 [(0x5dc45bf4805, 1), (0x760d4409d, 1), (0x10fa323, 1), (9904483, 1), (4232581, 1), (14897, 1), (4703, 1), (3371, 1)] (by decide +kernel) ⟨cert3, cert8, cert11, cert13, cert16, cert17, cert18, cert19, trivial⟩
    have cert21 : Nat.Prime 0x157d2d5884655f3d2beae589b6ed7b1d621b3cab0e8ba566aaff00a76bbe78528cb92c166333964603fdb198315b5167 :=
      byOrder _ 0x37fc70b4a85ea3e15bb3e9970ca1b84773d6430fa1da7cbb38e4b8083be47425504c34a86bb3f9d5ecb31b894d95874 [(0x9642c93ed9cec401608b0469e8c68608f48633278909579ae1de74950897cb615d53d55bf9e949ee16a0dd085f1, 1)] (by decide +kernel) ⟨cert20, trivial⟩
    have cert22 : Nat.Prime 0x16c174d20641f06216da0a21602d81384f1a0e46f58fc23ce178c81a4e29a264a86ac660b929b83023c7ca99dccd58e839dec1a09 :=
      byOrder _ 0x1226cb682436beab43dbf3d89e71a2bea1e6ea3819209aca630f95a768a309bdcdb2c86c167406af90c1cb8ab6b7e9ff590e50bb7 [(0x157d2d5884655f3d2beae589b6ed7b1d621b3cab0e8ba566aaff00a76bbe78528cb92c166333964603fdb198315b5167, 1)] (by decide +kernel) ⟨cert21, trivial⟩
    exact witnessOfData _ 317 0x1bee87df8814520ab6a2b4ad45a8fafbd9003084538cec6070961c4661ef14c7e3c5c7ee5b67d8887efb4d8c6a49c260548077ba4407a 80443 0x16c174d20641f06216da0a21602d81384f1a0e46f58fc23ce178c81a4e29a264a86ac660b929b83023c7ca99dccd58e839dec1a09
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert22 (by decide +kernel)
  · have cert0 : Nat.Prime 26339 :=
      by norm_num1
    have cert1 : Nat.Prime 17393 :=
      by norm_num1
    have cert2 : Nat.Prime 0x3d701a92d :=
      byOrder _ 0xa3f95b4c [(26339, 1), (17393, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x3ee0bb3240f :=
      byOrder _ 0x52d3002d2e [(0x3d701a92d, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x1230e42839e96f1 :=
      byOrder _ 0xc72265086cf5b [(0x3ee0bb3240f, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x702978258ee2b08c153 :=
      byOrder _ 0xcd3739d7a342663a00 [(0x1230e42839e96f1, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x339c6c09f2f70b02bc46a03eb92b :=
      byOrder _ 0x1a01c941d4e2cab089041aae4986 [(0x702978258ee2b08c153, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x201ae96acd3ea08f27d973776157ee10538169 :=
      ProjectiveCert.byCurve _ 0 0xa1ed479c800467de4ee61c9c136875d430247
        0xd407bc9aa166062dd1e3f6f59a536ff5303e2 0x60401af06ddd8e7a76fab9204115f36cfdd07 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x850b5d3e79a8b7d47b1b2c7d872a0cd4f029fade90d28d6c249 :=
      ProjectiveCert.byCurve _ 0x275ac8a8fd10d08cc0bc48ce1876ead8f60160428109aef40ca 0x7f1a2b84c31440784d506afd35c2fd2a65feaf80d427be79e95
        0xebdca9144ae7c89547820a4df541d16cd7f2788209812de7a0 0x38aefc74fd9027c70d5e840b3d774bb43a94a55ea826daf90f2 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x1517d97286896173c4ce895e6e9e9fba7765a2e0c4e6b6734d3ba17aa381 :=
      ProjectiveCert.byCurve _ 0x22d1c84a90f0d96e59e9f5f2776c445bff395b936060a77b7321cb60be4 0xa3a598fb4c19d00a198e8c131495dd1a603c67d3b41376b761f3b4654ae
        0x7802f1eb8aba8197a556ed160ced41b5d0613e34739f0512402fe782760 0x6374d0e21ecfe802d116f3c776da85f87d00da8100d98e6a70b74498ced _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x31e22a990b4623cfb85fe8dd6aca73d008ea5a5037fafd55ab0cc63cbd6638fd4b1 :=
      ProjectiveCert.byCurve _ 0x26bb1428a839c0490806b7b621c7b61e6dbb4079d25fa4e3b7f02eed2ee690276f9 0x202076edbdc205ad6f8806445e6f8ff9ee1fa849bdefd07e1a215a1eb1f7f2276f8
        0x115582b9c021a8e0de2d232ceecaad482c56ddb8aa7a8658a9a580a4d715b82b520 0x2888054b1f1e5fc97b9ffd819bd1a3f947889f30e83dfa993ea9bfb350f62e05ea _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x591957dadfa61bf0aaa1af784a700fbd9c4c3b74b07867140d558b9a2e69e720d1eb059cd821 :=
      ProjectiveCert.byCurve _ 1 0x2873829399b1a62f1ffe7c0e09126218c82680772d5f5e6a3eb03deea6081cc4d5a6c0e999a
        0x3e6020095ad1ff03499ce19f88c1313c693b8eab4943d0c1aaf9d41444f3d37196cbc57b365b 0x42d301e427bc94f47ff9439a37d40bce35392c97845a4d4f0a0028b3a2cf6d589d704435a219 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x10af14919543d39a454cc22d1af6a8fbf63569ba22b04ddeafa7c4421a654ea12f76efb63acd620ddbe679 :=
      ProjectiveCert.byCurve _ 0x10af14919543d39a454cc22d1af6a8fbf63569ba22b04ddeafa7c4421a654ea12f76efb63acd6204e30679 0xa83cc06f78860ed0653e76b6370482d3bdf96cdab79ed18355a7e5a87c8728452f0be0b36346750afcbc8
        0xb599503746a342384ba98f26ed0f9cd695e7a7d7195909af2363016348b899df6eb68cfd96fc0903ad2d7 0xf00808e97b1ed117c895ddebca2f2c5c77a653bac27b2ce68e473221417a8803be925b6dd16ddf76118f3 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0xa35e4adfe006e34250626040f06f13933087ae622c3aa552a95b98a77661f9e2628c4db55ed5792977e7a30b395f66d :=
      ProjectiveCert.byCurve _ 0x178b0eeb22fd06bbff9b284a50146d564c3451ade7217c867dded6a9419fd4b74ccd787318b2e8852a348ebd0008984 0x47cf1836347cefd7cb7b11b66947862726a62106878302b85f4ee8e6a80930d1c4802b323f9e7a871e49a247eac203b
        0x6d1ccb77d572f3a4678f08fb13dfd8999d6e12775473a5e9c098e55bc817f7449641ab103954d87f5b59a1c83b17b84 0x5e2c3bac8bf41aeffe6ca1294051b55930d146b79c85f219f77b5aa5067f52dd3335e1cc62cba214a8d23af4002261 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x48faf81d46f968cda1ac671f9344b3e8ee6a310b4fd69e4e2cf68e4087240ca63497eafb094d06bcb532ea96bbb4ef025ec1af93c51 :=
      byOrder _ 0xe3e6d760a8951a60cfe16021484303706ec0638755b85a6b1459a3838cbbfbfc2421d415874cbdb9b99994e6d8defe3bfcc8c80124 [(0xa35e4adfe006e34250626040f06f13933087ae622c3aa552a95b98a77661f9e2628c4db55ed5792977e7a30b395f66d, 1)] (by decide +kernel) ⟨cert13, trivial⟩
    exact witnessOfData _ 331 0x241d69ae04f24613da245f9c09117c83a1933ebb180735a0b192168f00a01fde7380b981302f44f87c2eed448d6d5e528d421acdd5f5dbe 32431 0x48faf81d46f968cda1ac671f9344b3e8ee6a310b4fd69e4e2cf68e4087240ca63497eafb094d06bcb532ea96bbb4ef025ec1af93c51
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert14 (by decide +kernel)
  · have cert0 : Nat.Prime 2153 :=
      by norm_num1
    have cert1 : Nat.Prime 101 :=
      by norm_num1
    have cert2 : Nat.Prime 0x3f0b171 :=
      byOrder _ 0x3bddb9b [(2153, 1), (101, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0xb7287840bd :=
      byOrder _ 0x4351235355 [(0x3f0b171, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x2553b361d1847d :=
      byOrder _ 0xaea0374476a16 [(0xb7287840bd, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0xc3f76dc18bf7905 :=
      byOrder _ 0x48ded96e54586ae [(0x2553b361d1847d, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x92e99c8c8e857875844a0e16e64f :=
      byOrder _ 0x61d3ba477937577be810df4583e [(0xc3f76dc18bf7905, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x1b4f22cd72870d040cd32b7d13d468f26355bd89 :=
      ProjectiveCert.byCurve _ 0 0x9d669c8fda62f384ae45187e863d76c6950d002
        0x62230097e9b963830ced5e16e99d42c73356132 0x16348680a5f79aa158902d3dc84d4ad6d332da57 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x43bcd3a8a91ca5a43d98bcb002cd7006e917d99ea567e08ae914d :=
      ProjectiveCert.byCurve _ 0 0xe48d80ba92afe05e1b156e4a2308763ad07c76e67e88d70d5e2b
        0xa584621148c7007e16250b2f7a3772462b0211cb01b06689ba2b 0x28240ba651406228705a82c71e1aed0d939c5b08addebdf380a4 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x5e59af7b58117f604d0248cc204e21309e10aa71c127f688a720b67dce2c5 :=
      ProjectiveCert.byCurve _ 0 0x21b2bcbb1b76394be1a0db774dc2b977834574db9231afed82adb4a70f03
        0x16c9757eb1156f72f3eafe15f3f18d58fd9aade294abee253a925e4d9e72f 0x46d295bf5b82f9bc5501a44a00f05b499b4a9fec846d0ae2670e6ea86efe6 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0xdcf188fcc0454cbb465c8221c955b01d7f56c0892d205a7591cbe46dd5463b25f8f :=
      ProjectiveCert.byCurve _ 0 0x83e38c06fac33cf425b705ee65b6be4fc744e8c95a56a903636c35c318d6a35ebed
        0x1f366bd84b68086a0f42f4c3eba0e11e4d0e964714e4a01468c871bc176674c21e7 0x552aaf73f6efa379ec07075364a7dffde38900f07ea76297ce4b52b65c5b5b9fb61 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x23a740148c2d3b7b998e1b8a5abf6ec09058669de4ddb1a7e78772f2eaad3b4238fee7812f :=
      ProjectiveCert.byCurve _ 0 0x4688cb248d4ce294aba4c7a99ff703d7a0bd79967c124e0c90772308aa78c0d8c087e560f
        0x147ec7b4c557105430b1036ccecdc3f9cd8de4ec1c37cb58d9c45a4f5ae1102b458480f733 0xa905ed6ae464a836fde410c8caa7fa15a2d27e2ee7a93741eacdfb04588a9430767f8bdfb _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x44b39e4745e6c301585546cf3fbde8c89f0d2be1b70eb2a8c397297fd888c541504f119d76f6790736dfbbaaa7 :=
      ProjectiveCert.byCurve _ 0x32ed06c69683ac075883cdffef473007f5406dbff95fd87daf693abc9b1f7069bea657091f634833021058f728 0xeae3c05da0f9c95dde6db6f4e20330b75c788a20d1711933fc1e5d12c2c81ec0b59ce4dcf9ced066c2ffc60f4
        0x1bc98f6df9e3c46792bc3bca5674a83afb8e125295b9b4b551fb1d95371ab7145109a0b2103311f8511fc464f5 0x335256309d5ff57b2137acaf38a45dae8781878116a623c2006548603a7b8557536d00c3d8ae537c44c4877982 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x26fde12ec9195a24919b8d489b1c579c4ace2849128ada1d25edc0e3ea09431adaad9cd61bb18b9566e976864feb16574fdf1c7 :=
      ProjectiveCert.byCurve _ 0x26fde12ec9195a24919b8d489b1c579c4ace2849128ada1d25edc0e3ea09431adaad9cd61bb18b9566e976864feb16571e98e24 0xd398510d4b5affde050c1d05e40af799b2a66c518b2c73902cf24a8cf5b00457fa08b92793f937f26bffa088657716fd6bc41a
        0x1d7b7f5e549bafab50d291408dc78e579716bdb4344f4501b91013c0cf30ead5be765f7e7f6a9caff169e640dbe88885d19b843 0xcfe7106b75455d93a927b2b9f679697f995ddf83155e647d5b5d4e48fffd14a026f265bd5146de223f348a4cd98b5b5b45d6ed _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x127945de45ff3e95e5b0582735b88ec4956363247837f39a4df5df4a3e0e264e16cc9deff2912c4a5b73bba543a812e92a372334464383 :=
      byOrder _ 0x96612c44a1baa3c14a357861a877e67a83b1cf954cb0e304bcb59f6d6d65c37bb1ca71fe1dfdef71edc91a8b0060c01f015a221eb1c7a [(0x26fde12ec9195a24919b8d489b1c579c4ace2849128ada1d25edc0e3ea09431adaad9cd61bb18b9566e976864feb16574fdf1c7, 1)] (by decide +kernel) ⟨cert13, trivial⟩
    exact witnessOfData _ 337 0x2f8ab81e1482ee402229e1dc67f004e947b2d5944aa17d9889c14fb23fd2c9f3d60c7433106e39cb1b79c6573e2cf92aabf40548f6a8a671e 10541 0x127945de45ff3e95e5b0582735b88ec4956363247837f39a4df5df4a3e0e264e16cc9deff2912c4a5b73bba543a812e92a372334464383
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert14 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem cases88 (n : ℕ) (lo : 69 ≤ n) (hi : n ≤ 88) : HasWitness n := by
  interval_cases n
  · have cert0 : Nat.Prime 8807 :=
      by norm_num1
    have cert1 : Nat.Prime 7307 :=
      by norm_num1
    have cert2 : Nat.Prime 0xc0b710e167 :=
      byOrder _ 0x25afe8656f [(8807, 1), (7307, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x3451b31531769 :=
      byOrder _ 0x51b71b56f986 [(0xc0b710e167, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x418a789a845b0758d83a121 :=
      byOrder _ 0x3ad5978fc4fed2fc9920094 [(0x3451b31531769, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x1978d796ea2651e9b6961e148583f39701 :=
      byOrder _ 0xb58285a18f98e8fdf070e9043ead6ca09 [(0x418a789a845b0758d83a121, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0xd9d1638dfa47dc328dfa17208725bfb53c5b73203 :=
      ProjectiveCert.byCurve _ 0 0xf1922d7f8bcf66eaf70ea84cd06513446aa4f6e8
        0x7033ce1fac1b12439576c3a727e757850bb0493fb 0x892505cb2bce6e32cb2bafbf25af78b47b56061dc _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x52ae9fc44cf37da5b0e867e723c2aef405694e3b295acc171eb2dab1 :=
      ProjectiveCert.byCurve _ 0 0x1153fd670e290c6bc3371306a63becb542841dec999ce4522f5b956f
        0x520ca2ad2d7475ee97bb0105750826f9f8eb59d3df5bc8cbc8822f55 0x3de7b3f912fb9a93156321959037d97e3fca413fa2f8d3d260647875 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x34407fe7df1876274b43e05c62cde785ff678471ea0f200b543a6bdd0e276b3d :=
      ProjectiveCert.byCurve _ 0 0x2077f434a674689cb1f64230fdf1d79389782ad2b6443f1bb6a6da648a171ef4
        0x2081035305f54e01e5a0b5b8895ea66c7ed0a0f7a6175b5bb870ed5d010a89c3 0x280207182291ee3646085333f8c6a0c9b1c23cc8ccf1e521ad94da68f745f670 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x7ac64c0850627c7a7b468cb67468dedb4dc948af812dac0c786e7857b24fb98ee6bbcee558d :=
      ProjectiveCert.byCurve _ 0 0x2d01b94bd29adafaf5599606406e8813fb9365ec2508039dbc020c5d6b00bbfcb342cb0636c
        0x51f7c981d628e73ad375445c99a878653762a91850b196a5e61ed3b441f432659648259921c 0x583917745b26f3a11e25070f72df2542f7452d1b5b1fb2c734fea34e2de69305c6678f63ea8 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x35b6c143a32b167595eedd8fd2ede17ff2080f4460370757bf26bf607f6a1f6947a30ff29217 :=
      ProjectiveCert.byCurve _ 0 0x721fcd4ccff0bec4261f4683c7b241083425a4aa65298c291a5d2f812de536dfbf69863675b
        0x158eac9a7be9c87f46165889ec2aabed600c54513c9e9bd59725c640e9730a42fca267a824d6 0x25a8d1fe9a1f162ccfe675b843e8b0e212d333f3b63d964bf86eb03e3f3fd8402ee523153b91 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x7f9c22b7f90b2844e7e45398568d9832a8a35ebd32d84e8c118541c38eadc3a90f5f10c031ef92cf847a734b :=
      ProjectiveCert.byCurve _ 0 0x4bbce701c6f1dfaf3a4ea1b24b254e3e5a4de1bf7b8c81375f6de61ad6926cdb5508dda11c605fa33b29e9eb
        0x4d02c1605d826bbcab7497327669ba6aa228f154bf5eedd7804343162ee8ba53fd09d4acec72576443371970 0x2e6667e8df247483cc9720dd3055f44662473261dddf006344602f8536ad6e07ca916e5542da1793de2ae629 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x538e48c421a35a1bfeabf0a5788757fff44e6600cd375cf91a3c1083393bac5c2ea2bec76ec801e1b97b7a92954891d2e02f9 :=
      ProjectiveCert.byCurve _ 0x538e48c421a35a1bfeabf0a5788757fff44e6600cd375cf91a3c1083393bac5c2ea2bec76ec801e1b97b7a9295489143522f9 0x48c1f527d7505075fbacdabab7aba41f08a0431303956b45e402dc12442dd2da3234313048f7d3eed4f8aef25c4fd0e589bd1
        0x4bd812a9a741e0092643f783db96eb868b0f8400f7e67465cd9edd261192f1d959f24bb746285578858e68287a03e60f9d8a5 0x4566ac5caa8fe04ccecf6994bceb4cd44909c594d25480804ef2300b96d6860179db3f09a79bdd3c32de85ebc15fa26cdeb31 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x4a6ab8ceadf57c40eed122535f588a5ff595d2d8b6c54ecddb5adb4941136d5870e54f87c6c5d9f72fa2b26ed776afb9e1a4033 :=
      ProjectiveCert.byCurve _ 0 0x463d9d1fab097a08f1340f272b93b56ffffdab028590c653d9a131f87a760e4fe37485a633ec9b8148690c716502c16589ec02e
        0x2e8951594c600739efbd1362f7a9388c14e20b0f861345680cf4a2d47b46ae1bbd9fc0ad60287639d7216426b8f933424b6aee6 0x3f64648a2268d22459a8ab766daa3cfc68e7ec7fb8235617a7e5199d376f5d2569a6e4eeebb20586b6ccf6d032cd66490295322 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x2866a915bab8c4c38361f97c2ed714dbc849fa503f118a4d13887f2fecec94d2e2951cdc0164fc1d3c922a3c61660952a9ceaba2746d957 :=
      byOrder _ 0x232d10a7ab6d5630ac8c1ab111f5102653737f15c54f2c08318abff06a292238b51b9db8423cb9bfb28f4f3549951f3bfab4f7cba0ccb4c [(0x4a6ab8ceadf57c40eed122535f588a5ff595d2d8b6c54ecddb5adb4941136d5870e54f87c6c5d9f72fa2b26ed776afb9e1a4033, 1)] (by decide +kernel) ⟨cert13, trivial⟩
    exact witnessOfData _ 347 0x40710790c5cd78f0ee4ec525c0e256a8342f67800128e53dc2b907069c82b7bd8322e181374568564e3e0fd84146f5bcd713c329e656999c5aa 104533 0x2866a915bab8c4c38361f97c2ed714dbc849fa503f118a4d13887f2fecec94d2e2951cdc0164fc1d3c922a3c61660952a9ceaba2746d957
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert14 (by decide +kernel)
  · have cert0 : Nat.Prime 18617 :=
      by norm_num1
    have cert1 : Nat.Prime 0x396b113 :=
      byOrder _ 0x2600b00 [(18617, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x38bc91cdc43 :=
      byOrder _ 0x2928301c4c0 [(0x396b113, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x33eda6ba8205a6b :=
      byOrder _ 0x198663615c87a6c [(0x38bc91cdc43, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x4511984311f0843519 :=
      byOrder _ 0x58007108162956c7 [(0x33eda6ba8205a6b, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0xc37a7d77ff2399ae9225343bac7 :=
      byOrder _ 0x6f487fe86a02d88572f535feac4 [(0x4511984311f0843519, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x2d9f567d20ad3a71256a51e29619dcd8e325 :=
      byOrder _ 0x2a7e6bb623a8b49b43ef4cf2c98f9df5d57b [(0xc37a7d77ff2399ae9225343bac7, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0xbd59d076541ef70e99c5aa3ca37314940125ebd :=
      ProjectiveCert.byCurve _ 0xbd59d076541ef70e99c5aa3ca37314940125ebc 0xa5f620e0147f5b54515ac757ab3c0e957c051ad
        0x1bca72b34943041b12ab28bcc8f227f0cd54322 0x2f56741d9507bdc3a6716a8f28dcc52500497af _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x2557423815becb40851b15d904931e0124652ecb255 :=
      ProjectiveCert.byCurve _ 0x2557423815becb40851b15d904931e012464fd84eb2 0x8f0ae2e3142008b9f96dc16c6dcd9733dcadb33f16
        0xab5aa1b5bf65a3d566f163b05d6a5bd9d263570f5a 0x172312dcad2fa3383da6d7058317c682d5b179dd5f _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x77657d1e9e71e17237ad832b8aca1045e7b4fc6b7ca608a858ccbd :=
      ProjectiveCert.byCurve _ 0 0x5bb60c6356ea95d7740172aee3286cdddfa2e708ee5f62cc700157
        0xdceea6b9ef0619f1db0d44d294fd242c81c721e5d84bf02fc3633 0x472adaab8c0031e5be9b75162e5b4c904acd5716ef17e9ddb2ba42 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x16bf23aca96a51ffe0be7d1d2bc10273fa4cd090f99d00364d59638f4e7347e5 :=
      ProjectiveCert.byCurve _ 0 0x109d0d68dcffb449663b61f67bc4839a80cdccf599bcaa5fe697fad7d6bf40fd
        0x12be4668b72f060155b50a025e6b658a9ccb1efcfe22abd995076e07abd7d1f7 0x15e777afbf95ca38c575102f0db0612d4fd831234f2ee3c2835f8f47a0e0c9f9 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x1589653eb5193f185549f0b608cf4e685e3ed1364bbd63f8e9ea76db26c6dccf07d92379 :=
      ProjectiveCert.byCurve _ 0 0xdcf9de8c26efe12fbcbf238499df5ac61a5dcec5027fc991c41643f09f85ce03ba490e3
        0xf5cdb5d343cce44c519900de1587c446e60c34cb95717a5069747c0b8a68789168814fc 0x86d6a53e3dfceddfec66005025eaad8e32e0263ffbf87bf6874a0efb305afc81c888edd _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x183a91e68bbc66fb5ff32eccc9e938356a06c96f297d7807678c957a5f325f1afa5f37133 :=
      ProjectiveCert.byCurve _ 0x183a91e68bbc66fb5ff32eccc9e938356a06c96f297d7807678c957a5f325f1af9cfa9133 0x978416a7e20e6ceca1d3e7c6c0d25f10b36a47ede1e5c69684f5efc69dc24f55d40c6935
        0x622aa12be60c3c3c5524db67c117726bbe5fab58b9d2ab71dc41d67079aebf3e8e2a640d 0xa8ff7eae5308393027f5cc2079510b0b6a60d8999aed09a42f8ca7246ad4f9eeb3c5dd8e _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x7711ec30ed27329817ae24371713e11ddcea9dba7c255dda64da790e2100215f3eae2ec91fe37cef :=
      ProjectiveCert.byCurve _ 0x1d76bec70c9df0dd766f3c7184fb8948a3c3184e2c12b505ad2df1e6902888ccf4083241cdfcd26 0x47e51f79895da92ff2699b8f3755118787226210265c47155af2468143c0fbb555991e027f430055
        0x1f45f524a54f4a80debd2f68ecc83c44558e27ab2e27675da5745594b3f1fa01aceacd889f1673c1 0x24524fc402632e87fddaafc895312d810b8b6b4b41a4621f2b7963e5b938dfd4149fe21ff8c83fd2 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0xbcf0ede568c5f98c103e27bced11e11745e95c3b9b647c027f76b6c7c84865ea81e2b607c49126feea6eb237ca7f655f75 :=
      ProjectiveCert.byCurve _ 0x7134c3b49c689881b437ea48c36df9462efdecb7e176f73f7752a193f6ed30ccc4214dcb3145ed350f34da07c32a854360 0xb756f74921f5e1c3040d2003572a43716fbc354d54b1989f59c0deb4ed74f5144559a67313c6087b5d263bd0ce6a8979a8
        0x5ae8f780eee28d1af77be97fe7767317871a51469617a08724ca7e3aa04d6d6c1ce0afcf0908a5c8568a1219bb0397bb8b 0x352da5646d823daf8435950310d78cf850b08f81574fdabee4ca82a246dabd41b27245db059c15f8a536628fa564810b69 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x7aa2faea5d69c97e6288ac4f57df4ec0a20fdb8431299120770b834905ba2430d2a8fc920426106fe62a35f1efa1fd8c926b23251 :=
      ProjectiveCert.byCurve _ 0x5fa2f918341354359e986922468bb1f909839337d3c55608e49a66407c0b5537bbdf71eb957a2103e7ebfb513c03a1079b65c3da1 0x5d32973c02a263fac881d7d22a24296b3a553a59fa3f86a8a584d67327667d9f87ffafc338734f491841552924c516324c61821f0
        0x54e37a0ba2371edc6d9774823a78109015b375afe73f68045160ac995d92150aa3acdc757a5d125da87eedd3bf0574c109e9ce41a 0x643988ad5217aaa313520339c83fa237232fdb9398a3e8852d641b61139dce74deb06b47941e18c67550f54eeb4c51283d6544a7e _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x289ae0e3921231f9db159cddd730bbb758c019eddc905283023c50756787760772005ef29c8015d5aaaf91cff64a2d6a562e8a1c5d9a3aaded :=
      byOrder _ 0x36d7576a83ff362debaea2da141ec624967502ae3d2cdf673acbf9c7b0c3120b9db30e7e6f6a497c5a22c9c7b8ef702c6a21eb60372ba2aca [(0x7aa2faea5d69c97e6288ac4f57df4ec0a20fdb8431299120770b834905ba2430d2a8fc920426106fe62a35f1efa1fd8c926b23251, 1)] (by decide +kernel) ⟨cert15, trivial⟩
    exact witnessOfData _ 349 0x57da17505da91de074e162c477f490234f24a0198194c08532763e94035e347d5bc68d6d28599f3da8aa9b99d0fdbd027135f1101f040f6a278c2 8862 0x289ae0e3921231f9db159cddd730bbb758c019eddc905283023c50756787760772005ef29c8015d5aaaf91cff64a2d6a562e8a1c5d9a3aaded
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert16 (by decide +kernel)
  · have cert0 : Nat.Prime 7351 :=
      by norm_num1
    have cert1 : Nat.Prime 503 :=
      by norm_num1
    have cert2 : Nat.Prime 0x2796799db :=
      byOrder _ 0x25701bb9d [(7351, 1), (503, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 29587 :=
      by norm_num1
    have cert4 : Nat.Prime 1005959 :=
      byOrder _ 101382 [(29587, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0xda5d8619a0cee58b0739 :=
      byOrder _ 0x3e851d45f0699b31a11b [(0x2796799db, 1), (1005959, 1)] (by decide +kernel) ⟨cert2, cert4, trivial⟩
    have cert6 : Nat.Prime 0x1b4bb0c33419dcb160e73 :=
      byOrder _ 4 [(0xda5d8619a0cee58b0739, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x7fd4bb324d31d6025ad6f2553 :=
      byOrder _ 0x7e46efa600a3b71b10310bab2 [(0x1b4bb0c33419dcb160e73, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x1fa103c4787d056ee8d5055d1402ae191e0be45 :=
      byOrder _ 0x14db8cc0df70801475556f60c9d175d8985983b [(0x7fd4bb324d31d6025ad6f2553, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x288b7f68b44401cdfe04633efb142bc6a9a24427ab69761c891c1 :=
      ProjectiveCert.byCurve _ 0x288b7f68b44401cdfe04633efb142bc6a9a24427ab6975eb42e1e 0x1e2b24358e2bef55e108baa2cadea0c687691ff20a2bced0a018c
        0x22fe77997e838b612caada6ab4f3c48457777901498cd0e9d62 0x2184c1a7d4f8e0c1ff1bc1f712c985da35bbb9b628b0c263d552a _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x1613eb4db00410b8dd3ec15d56fd9c375ba55e832bccf0375b9e06208ad :=
      ProjectiveCert.byCurve _ 0 0x11c41d0b4dde57048716af5ab8172c4adae3a7fcc7e3e787ab7d73abcef
        0x881d18a1c22501e6a6e2a4333ed764aee37caf494ada4c06b6cf5c6a33 0x6ac2e3259f2627b27d22dbf47e0aa4653303fdd319ce7596e3712ecf0d _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x35d08d8d5d09e8c29b48f753840a2da82db149a557ba1b9457e9ff8caf3f :=
      ProjectiveCert.byCurve _ 0 0x2ac2a5c8f10167b995b99662830a4170daaa0f98cdc72dbb1d30321c4e05
        0x182d7885e09fddec05f37e0a5727ab2f21431f3ce6d2a4df648b72cde4d0 0x2071043c013c0a9d0b379db24717ef4e6708261225a52fbe5df3116fc320 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x459bab08c7766dc714ac25c567feaafb21704ab8967985316461e587317c18ecd61 :=
      ProjectiveCert.byCurve _ 0 0x30b0cd99c257cf8ad6b59e1806b931093b18c445332303e154fcc6b53cb9f4fedd7
        0x757b942118a8a11149f350fffefc1c2c1a6a505cdac1573336d68999a444053a1a 0x4307ae2e6142a299c80e1168c2f53c5a20333e78dcc0df131e4b4ece09b9df1cf41 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x7ab97c4acce28162b42438de696414ccabd47e45d09cacffe203d5b58e209177dc3596dfd6bed :=
      ProjectiveCert.byCurve _ 0x3263d1e403e9cef5ee4bc19c99151d922b27793708ac7022b7b7a484258439bce8fc57f6136a 0x47a217d45321982a2348ffedbd0d79f926cdf1db2414ccaecedf402d818f1cab62f591b22c9d9
        0x6211dabea470187219cb81dd9ee94c3ada88f91e152523b4bed1115595d97b15e44589b9e0f0a 0x3e264d6cf680e7ed31cb4b75a7165edc9e96dd07c47108407be0c96cd7a659a2e1bebccfc3ad1 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x404b993c0d04fdd1742ff70af33ca45369a45679fb9217ee2ca62caad8093537eadf44c4ec15994a5dbeee0c1 :=
      ProjectiveCert.byCurve _ 0 0x1539da4bd58457d6b9c59dae999cfb2d9613d64d3b6d98f236a30ab770e031c026412d6a899b559d7e7d37ff9
        0x3586b14b7aa911f7660e14b8359233497dc81aa166482bb330f93b72ff52b0f59fb660e26ccd6cbfcf0fd0dbd 0xa84655f7c722efe9e17f60341412fb5258f20b2118f6dfaadb6374aa42606c6ef64efc049c1bd0d31a9a935b _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x1834bde80007dbb2fbec43856bb6c69c3d3319b9c66044fcf85d2b6a536e4f4e8d8ae95403b5e513cd98991c8aae62423 :=
      ProjectiveCert.byCurve _ 0 0x679c2cb6637546b490c55ff106df2d619940040ba295d74dfac49880e4b023ad7703b0d110f26f89ce65389783b1d325
        0x278738c35ff3208cb094e1a02808985cfb1d1c9a9b14b98dfaecc4c5d0a5200774ed15ebecfd6caf002a3fb9170a6699 0xc2ec2159b9f9a8009a2742d61665045e749b20a0cafacb49bd7ca20640687bcbd4f33f98de70975aeae12b9e6224eecc _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x483bf468626d80f99d59457c2363dc4641b3be8ef96dea082c01195cc3fa98f9b4bce61727a1e2f4278e7b71663494f7501aca5df1b95 :=
      ProjectiveCert.byCurve _ 0xc0acfa155c840df6d11cd22b219388355901d40dc07cc3692b91550821ee86e22aaef5c1805fda3ca36d464fe4e644ba499323af7ffe 0x152a23a48558e8d52ee6e8dbea8a67c9ef012993c69c41eca628693fefb7fd911cce57fdb4d80b3f1dc08f7f7e07b5e320be3776bba0a
        0xc8773de7100419e2ef8da206fe54b0cda7e415c1e148a754da6bc9658d697fe086cfedc3f1b34f0a9bd9d910317af2fe2516c493d4a4 0x376813de0ce298c4a48fa5f6ffb452acdac1d64cb5bd7663a453aace68fbc8cc34c4a244208b9f565dc5ca9846f2259114fa1c5a5fc72 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x704890ef5fd7fa4d8993e5eb813bd1e76e38f4bd850364016a073114213297d524df489a8c1c8874c7a080c6e8e91732f26aa6050ea7b15f953 :=
      byOrder _ 0x9763e4d1bed603d08e8b28314fa69c46148bcd2f81bb010619c0947d4dc5f7aa50f035087652218a25422fc449fd28da9ab83121dd0b19b4ff [(0x483bf468626d80f99d59457c2363dc4641b3be8ef96dea082c01195cc3fa98f9b4bce61727a1e2f4278e7b71663494f7501aca5df1b95, 1)] (by decide +kernel) ⟨cert16, trivial⟩
    exact witnessOfData _ 353 0x7923ba25d1263232812ac930e9683ac0b02180c32bae1d77aa950c4a18a4e660db8cc90384a394940593408f192de1a05e1b61673ac499416088382 70705 0x704890ef5fd7fa4d8993e5eb813bd1e76e38f4bd850364016a073114213297d524df489a8c1c8874c7a080c6e8e91732f26aa6050ea7b15f953
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert17 (by decide +kernel)
  · have cert0 : Nat.Prime 1019 :=
      by norm_num1
    have cert1 : Nat.Prime 313 :=
      by norm_num1
    have cert2 : Nat.Prime 7 :=
      by norm_num1
    have cert3 : Nat.Prime 0x22eea4d881 :=
      byOrder _ 0x1821269504 [(1019, 1), (313, 1), (7, 2)] (by decide +kernel) ⟨cert0, cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 0x2079dd4147ef :=
      byOrder _ 0xe5e69110fb5 [(0x22eea4d881, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0xae00f1b85f9a04ef94773 :=
      byOrder _ 0x283747e5f78d11b5ebf57 [(0x2079dd4147ef, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x854174e09d45a4f1e810d64f178fcdd25 :=
      byOrder _ 0x63027bfc88577bf166dc8276474d61505 [(0xae00f1b85f9a04ef94773, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0xce7c3ce2a522000130e4c15f12e6a24304fb9ee3246cda89 :=
      ProjectiveCert.byCurve _ 0x37eaecb8ddcb9289ce34a5d560a1506f86d522e7a18d7a59 0xbe32aefc5e6bcfdf68780c6d51c6ad5f7dfc80d2cb18d57b
        0x2540dc36809829f25eac585fabd784cb1403b691ad0215d 0x73b7eb0dcab3679581f9cbf67d2332673b871196bf41652e _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x43d5bc988d33ed74642a06aed58d6dbcacfd50d7b1eaa2ebc1a9 :=
      ProjectiveCert.byCurve _ 0x2a4929d58d28c6e31e7eaffc6d56dfb5bbb1bb32fc0ad723d2de 0x352d389c879f64203f7a7ad4807bb01eff3fff4f893529653eff
        0x2c62338fe12b9d06ee2b6748ccfb27c843f72327a65f19bbddd4 0x175893d6e34fc5016a7557584f70fef0e792399f19f29bacec1d _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x1a83b9705e4588b116d5f2e3ba307d5ebbfd53e82260f8fd7e6bbabe39 :=
      ProjectiveCert.byCurve _ 0x16a3330c92301550b57b1cb397aab5412fdd50b78b3b2ba420ced08f65 0xdd1f83c42f642850432e5c9c0ceb69fec8c1c695ce48976e5cbec1545
        0x6069bec23d8ee98d924565e5a83c99f9cca6844affef2d2298feba7ac 0xf82198f3055cd81856b58c08a17207630800cc25c9735657673a8bb5 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x6a0ee5c1791622c45b57cb8ee8c1ff98b4970d66fbc3b016ebdd659839 :=
      ProjectiveCert.byCurve _ 0x57d2bf159c328092560ae698c4e9114b359f75c9916cf2d57807f57a6a 0x385b2585cabeb881657674e6a1dba8adc264699c01bbbe86a3239cee8d
        0x37c57320c93c330ef6fd1955f16346945f74cde278f16099e7f993d02f 0x115bd7482f391c0b491fc398140846a1a3694005b5216f3e0e8310e63b _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x10d8d25d214c190d3a190e61391335216bc7eaa81d1d93b2e14c0087e805de05 :=
      ProjectiveCert.byCurve _ 0x10d8d25d214c190d3a190e61391335216bc7eaa81d1d93b2e14c0087e805de04 0x6a75e5099fac36d2f7b6f415589826974ec6c8071cb165a2094e059b3d27ed2
        0x95a97327631c54021a6cc16f3d6a10fb419e77a011e312df48a2b0fc4e88a43 0x4363497485306434e8643984e44cd485af1faaa074764ecb8530021fa017781 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x3fbcc30ad6c16843017c83be09941bdd64d41e8f6e139db955df451516960270f70531 :=
      ProjectiveCert.byCurve _ 1 0x1ca868eccf1e8533f4eb43c778880cd7deaa4debd8c5f3b6bee05bfb50b97195c75682
        0x3462ab1f0c545ef9831f315dd347ca5e6d1fd413f94e8148645e26d738a40f96eaad12 0x2fcd924821110e32411d62ce872f14e60b9f16eb928eb64b006773cfd0f081d4b943e5 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0xc583c20d7757d4861c221bd695c9b702b579fa698c540026fec70d33f76c8f68146b67052b7a486d :=
      ProjectiveCert.byCurve _ 0x31463a3 0x2ac0906269a51c490a663977296375ab93496c60252d877817b351ccce6c6664867b01c8751dbac2
        0xb3480d46321f4d898c3f828d3dd4cc95db275df7def213afda0563b253c1e8bab833289e3eaa38be 0x43c779ee7f8c8412cccd9a9e46d80f49b5fbdf19b9b81139501a3232f95e8e98f3e05f0fdec8f75e _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x49e007d4896319bd2905c1e98286323343605f68fe61682df3e4587fd5ca278d6a08a80ca66540866e7 :=
      ProjectiveCert.byCurve _ 0x2968f2f98ce8b23402ba39f52ca875f7b77c969cd35d70b50431c13d8a4131655c4b65675b07637c4f0 0x2d81a6cbe486a9df120302a2d807fc621902d359e52ab2921b36a5654854a0e8396617bfd36ed731356
        0x2890301b3468f1ce2385238f3d6186ebabb425fb3a6747b301eb5b0f619aa9aa40097b20f91a1ffd575 0x4a9be069d447f15d55890c4c093e0f57e215ebd95e8f88fc326ff9de61c20e8d99b01b99acee6ae3a0 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x3a7c68b2f73480e48d761ae089e195c62d9b5008f345f82bacc4972707800bec7f49f59e0c685a3c8a36bb1 :=
      ProjectiveCert.byCurve _ 0x376dfbe43bcc41d46aec54a0a8a5fa41218c3972d36b2412e8e3879288a31745b1e410f8e0d341584fc231 0x183859081381f855f94c78c4dc32008e0fc69f90e47ed1ba2f0a028f382161264d767429a1383f927b5fe98
        0x15cf37796f051c278fbfc4bcf212a11977ad3dc69a354431e30424589a8572b00bb400f1e331ef70c44708e 0xf09afd8d22c8dca2b800864c2eb69ccc8123b67e907f4b164c53d623cd14e3cf16182966d49989818d3f4b _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0xc4d1aa5642e72fc1220cf372a000a5866a7a29d61eac1296a0295b9d10947c5aa93a7f746287921592e2448065 :=
      ProjectiveCert.byCurve _ 0x9c38fc163072bd006d42faaa0028203c63e1fd199a48a24c2596a843afc410d6be191bff8a760812dda71ddc5b 0xb048e7f9f27579cc02ae7f9d61763c896153c4cc71e14d3bca2edf0dfd7e4b2d13906dcfd21b04a8d588847af3
        0x85fc2263d7fbef7b6ac7888fa0d696970366da27405dafe2567b15f20a751649232bd1a9b1d71f47d1323ce6 0x647e814fcf51cfa8fbfac2751901229b59404c1b7e7f2c2c712748e8ba6ca5cc0d8d656bf6b89e47d7bd584631 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xa9a84729e11ed7b12fccd1651448bab56276c442224c9de1bfad8249f6e142494e8bcd1c41236125655cba203f00ac530d03 :=
      ProjectiveCert.byCurve _ 0xa9a84729e11ed7b12fccd1651448bab56276c442224c9de1bfad8249f6e142494e8bcd1c41236125655cba203f00a93ea960 0x55a7c821d9dc5aab8d7b58bdacddaafa77e328354a4f5e8dbd1cdf4cbfb704fec0a9226cade4140ffe793ea86cd1410806c8
        0x99355618bbf8aeac6f5635eaf3b785a70600ea513a7d612f9bae7ea20d2da19812c8de3b146b1cdeb40a9ad7327c28936770 0x52106ea4bb49500e08264023808656ce933f566f8fa92ac8e46935f7b9f4e5fafe00e17d2674a988f8cd1fedca2ac4aafd61 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x66b0162a3a9dd5c87b0e3aa6eb27301bb583d12d1260bbbbe710258b19f9fb3c10927788ea807df2749ebaf6c24568cbc15cb849f16488b196ae9 :=
      byOrder _ 0x40b8c997f4ad724ba552f2c33d32f5f9bba46b5c5f4999ccf0c61af75d737f6b5cf7a02b2fb1411867c335417a5ac49c16b2b2f57bb30aa4ceae6 [(0xa9a84729e11ed7b12fccd1651448bab56276c442224c9de1bfad8249f6e142494e8bcd1c41236125655cba203f00ac530d03, 1)] (by decide +kernel) ⟨cert17, trivial⟩
    exact witnessOfData _ 359 0xa9e11a0b084c9064d323002397512a6436fefb91b2412b52d037043be88f3f11d3e26de3ef01655b93d17f88ac4f5767e3f86597c369b2eaae5f06b4e 108418 0x66b0162a3a9dd5c87b0e3aa6eb27301bb583d12d1260bbbbe710258b19f9fb3c10927788ea807df2749ebaf6c24568cbc15cb849f16488b196ae9
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert18 (by decide +kernel)
  · have cert0 : Nat.Prime 18749 :=
      by norm_num1
    have cert1 : Nat.Prime 374981 :=
      byOrder _ 298614 [(18749, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 157 :=
      by norm_num1
    have cert3 : Nat.Prime 0x59a5289b4d :=
      byOrder _ 0x434c1da9d [(374981, 1), (157, 1)] (by decide +kernel) ⟨cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 0x433bde7479d :=
      byOrder _ 4096 [(0x59a5289b4d, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x10cef79d1e75 :=
      byOrder _ 16 [(0x433bde7479d, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x48701239ccbbf52b :=
      byOrder _ 0x1e558034fba0407f [(0x10cef79d1e75, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 131 :=
      by norm_num1
    have cert8 : Nat.Prime 41 :=
      by norm_num1
    have cert9 : Nat.Prime 386713 :=
      byOrder _ 90854 [(131, 1), (41, 1)] (by decide +kernel) ⟨cert7, cert8, trivial⟩
    have cert10 : Nat.Prime 0x22aac2f :=
      byOrder _ 0x11086fc [(386713, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    have cert11 : Nat.Prime 104297 :=
      by norm_num1
    have cert12 : Nat.Prime 0x348de560b3b4205 :=
      byOrder _ 0x1e7a0e40ae8af9c [(0x22aac2f, 1), (104297, 1)] (by decide +kernel) ⟨cert10, cert11, trivial⟩
    have cert13 : Nat.Prime 0x252d49d57b808790e1eec0684f8af999 :=
      byOrder _ 0x10000000000 [(0x48701239ccbbf52b, 1), (0x348de560b3b4205, 1)] (by decide +kernel) ⟨cert6, cert12, trivial⟩
    have cert14 : Nat.Prime 0x1296a4eabdc043c870f7603427c57ccc9 :=
      byOrder _ 256 [(0x252d49d57b808790e1eec0684f8af999, 1)] (by decide +kernel) ⟨cert13, trivial⟩
    have cert15 : Nat.Prime 0x36f2d000e86a185ec3ef41a22c9108a9b2ad :=
      byOrder _ 0x60aded28549c7e750024a043fb389481962 [(0x1296a4eabdc043c870f7603427c57ccc9, 1)] (by decide +kernel) ⟨cert14, trivial⟩
    have cert16 : Nat.Prime 0x409b8e2b60852aa611a313a756897c1d67c0710b22e6f :=
      ProjectiveCert.byCurve _ 0xbabac7488909f1699ba8727f036fb255a44dc7d68a25 0x3574ad65aa25571f7d0aedfb0785c9dbe48dd13cb727d
        0xa987eb44086c795dc2846e96c45fce160337247b9de6 0x29b64d3f51e23f95e1546b28956fa95465b6ee13fa5b3 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x140b547c3d74d15fa86b58ee4ae74e630e1690c9b2c2482f295823bcb023 :=
      ProjectiveCert.byCurve _ 0 0x27b3a1c9ace5f492cc8500185c4dc0bea66c3726ddc9c92155ebfbd7c50
        0x7f2572040fb3edb0419d0cfc11a103d8cd4c40a6e8513fceb092e8c3690 0x630cfe5ed8c5b5678420083c3a8cb962ffc9737dce513507291bceaa233 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x2a805a1f038b7fa775abc5ec1d20decd33b89858da0fad7829e5dde85c868631 :=
      ProjectiveCert.byCurve _ 0 0x14a4de4694ca1f7a2e1e13ff84169707be8c229a78831b4c0aebd12747dea36f
        0x182eebe27902e86f0daeaa671ebfaa364b87edcc77e808356aa1eebe55222f5a 0x28522ba887f093ef088721dcdb64cbb2e07bfa048f359687dd4843d0faa4e8e3 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x11474e0c05fcc35393d0ed81152515ec86e7059104351d3f9ff82621dc6e2e08458be6f9b19 :=
      ProjectiveCert.byCurve _ 1 0x2e48f792f883a9e248f394e4142d548fcef1ab5a8b0bc18fff75f0942dab2fb8b112e818a
        0x9dd871c5bbd544dd4e0529a8f0ce776742b0975e5f80e9de0b667334cb69b722f9f226e9fd 0xcf57a89047d927eaedcb220cfdbd071652d442cc327d5efb7fa1c996552a2863428ed3b453 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x4dad80459b76b8991e79758a9b702e14cae45c0e2f71ef4316bcba6c24268392bf6c3a42751e9c39 :=
      ProjectiveCert.byCurve _ 1 0x19535000bdf0e7e065f429ea4ce8dab4a5a950f897f9de29a2707e1c22218651beb8197b8177ac34
        0xfa2a3b63b3cc3622b3e31781185b73ec9b189b832a254e61ac6668b17deaf944914abf3ebfb1023 0x3a42203434990a72d6db1827f494228f982b450aa3957372510d8bd11b1ce2ae0f912bb1d7d6f52b _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x13228d69259beed93811cb8474ea5259ff3ae0ed3d61461fbd58c7065ec017ac0378522a4059c359fdf :=
      ProjectiveCert.byCurve _ 0x13228d69259beed93811cb8474ea5259ff3ae0ed3d61461fbd58c7065ec017ab273c52b562bce959fdf 0x89f44d95131ec417ddb3d8116dc05aec4112b368c1754de45910fbdacd90e495788c6d72f0bb73f14c
        0x92b8a8a63884719f2a89430c7c779e2f75343182f6d27dd34f3044d21ff25f663ed65a6dabdf0de98a 0x18774dbaa21efb1d232b844ebe53b28d42a0fa61ef4fd2f15ef45c896bfab09fcb34b073df851705db _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x19b2050eb34dde03d747fd601593eca7f4394bacf3cf984644cd25db77ef26c51c37a22470ca78190e99c6d :=
      ProjectiveCert.byCurve _ 0x19b2050eb34dde03d747fd601593eca7f4394bacf3cf984644cd25db77ef26c51c37a22470ca780c6c99c6d 0x197299f95945c131aca0af064fed3e6fddb3fd372fc8e18f54b0348f9c32c7fd1270b72346bd19fc2d36052
        0xf2694662a1d1921c5adacb67110aec5e9215fb0f206bcdc1761e322075fe652e880ea083cb087b1151fcf4 0x5c7de28f91016b4bee795accc86c38adb9b2d5e98e2cc0e8d160d9295e97dded983c5d8b8178db7a536917 _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0xb8da05def8f94538b0d17e7bad975ec6ac9036ebb8d9f6f84652e1017ea6021b17bbb36453da92d958731be3b8d151 :=
      ProjectiveCert.byCurve _ 0xb8da05def8f94538b0d17e7bad975ec6ac9036ebb8d9f6f84652e1017ea6021b17bbb36453da92d95870f81258d151 0x223e235e17232680c5697efb97f005185ba5eb7af65acd46471cdca517475f7863f5550786c718abab138d4fc0db6
        0x2bdf78be8a7e18cb68da966a66834709d9cd22ff524d47404c059cc5f81e47e1cdc2097e86e7e201af330f211fefe3 0x89ed6845f0a9ac2648a55accc17539933d39a3e8335f3c88b620541a910a08ac9c54648f43d91dd28dfbd68fb1b7d4 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x12090c91e3d2610a1297668b4cdd2c681a0adf8dc2646b1db202e969c8980c2bd4532949b9fc465db3591572457eedbd23b :=
      ProjectiveCert.byCurve _ 0x12090c91e3d2610a1297668b4cdd2c681a0adf8dc2646b1db202e969c8980c2bd4532949b9fc465db3591572457e5e2f23b 0xabf7f2625322d3aa4d775987e72d495ceb9b27efe55fa65a2f232ccd290ef3f3f4363d048d382577c19ba176082a420075
        0xa05a7d15c5ea19aa3dbaf6407808bb8876c7ad75eeee84541e6395dcbc9090d063ba67b841e180f7e6578c811f52399454 0x11729ef546144d8023742379e0cb52a3d939c901f9e656d2a77445a6a898b3327b7542c93c95d9ceaa63b1d15b4c498cc33 _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0x6b08977f09591490a2ed93db7424b3a364209db804265413eacfdd1149807d4ff0a795360672bfcea3da77159777fa5c44dace1c0205 :=
      ProjectiveCert.byCurve _ 0xdc3bff74dd9cda00000 0x3078dc589f802d4802127621b7b8bb0e4364bbc17f1f8d974a100232db734c42e4697d140ff7bdfbc76a0f162ebf871c0d5fb4ae7289
        0x347d6941ee5565fe84ebd251b3df321a498b81828cecf506938aa93870b3b0515d6b7330f94867e4087c9c6614d181d5299f2c51b73f 0xe83f8ad66204748f9efdb9bdd4cf18c21ceb84c7f66018a7aaa67827535a383e15eae27df8174a0c73692eb095d1325dad7e0f4d0f8 _ cert24 (by decide +kernel)
    have cert26 : Nat.Prime 0x22c4f0f7d17172c47d604dd635470f677a0fbefd9277ce9e2ea60e5289ef2b316c735f1b40b6075c494c691fcf51c978780a943faf123991f3f86773 :=
      byOrder _ 0x14f98754c2f303762bbfb120e27395a4a19077cdee35c1ffa7b8431b9fd86c1138eb01ec0d075eb16fbd2358d9dfa4f648e9755d43db52ad4a16b824 [(0x6b08977f09591490a2ed93db7424b3a364209db804265413eacfdd1149807d4ff0a795360672bfcea3da77159777fa5c44dace1c0205, 1)] (by decide +kernel) ⟨cert25, trivial⟩
    exact witnessOfData _ 367 0xf389b455d0e5c3008aaf2d3305ed5bc5aad78aa5de8b6d1bb87edf11e2655b6a8ec19b89c3a3004e48e955d4ef05be4defd119a49124877e6ffa3a9d4d2 28690 0x22c4f0f7d17172c47d604dd635470f677a0fbefd9277ce9e2ea60e5289ef2b316c735f1b40b6075c494c691fcf51c978780a943faf123991f3f86773
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert26 (by decide +kernel)
  · have cert0 : Nat.Prime 6709 :=
      by norm_num1
    have cert1 : Nat.Prime 2576257 :=
      byOrder _ 1085229 [(6709, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x3177d60f27 :=
      byOrder _ 0xb09ac8002 [(2576257, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 12637 :=
      by norm_num1
    have cert4 : Nat.Prime 581303 :=
      byOrder _ 68860 [(12637, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x1748a07 :=
      byOrder _ 2004051 [(581303, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x22ecf0a9 :=
      byOrder _ 0x1000000 [(0x1748a07, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x786fdb99be07807beab676d :=
      byOrder _ 0x56b28b4a9623add3a048dc4 [(0x3177d60f27, 1), (0x22ecf0a9, 1)] (by decide +kernel) ⟨cert2, cert6, trivial⟩
    have cert8 : Nat.Prime 0x18cc582159e69f6e83c5eddab7f :=
      byOrder _ 0xef169d67688693aaba7478d53a [(0x786fdb99be07807beab676d, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x96dd8abba32058d864d7e9f485c74bc67 :=
      byOrder _ 0x800fe5b7c21f6baab93dcbaa6e1d5aa46 [(0x18cc582159e69f6e83c5eddab7f, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0xb57ca23927a151cd19b3e210889ea293f027f5fb1f7f577 :=
      ProjectiveCert.byCurve _ 0xb57ca23927a151cd19b3e210889ea293f027f5ee7d7f577 0x5e647c1aff0e686488de47d41b8d4378083b551faf81d5f
        0x8e778e416a3aca9a8a9c4a42589e98dffa89372c46cfb6d 0x86f557959960651beae98f46aa07ec3c6010744a5620972 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x8592c33f59e37788bfb1ee6fce7a3a018f1f2f946d924e93eb2db37 :=
      ProjectiveCert.byCurve _ 0x8592c33f59e37788bfb1ee6fce7a3a018f1f2f946d924e93b9e7794 0x22e2eb2ce6670a080d84771e73acfdb29cac86640b129bca7fd76c7
        0x1f02d7b2939fd7191f8dcc710175a0594e749627ea142e94dd1504a 0x6f84ac2f53a1831c9ecc4f8d68ad5b06b4a094bbb29c6b0d8256c89 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0xb6f4258616919b51308b6c14f7f99cc797e287feff2b8e09015d8adb9b4733 :=
      ProjectiveCert.byCurve _ 0xb6f4258616919b51308b6c14f7f99cc797e287feff2b8de86a9b2efc9b4733 0x9639a12a7889e95bee7fa918f5a2142b9165f4d81b70386892b085d66b7f3b
        0xa1e2a2ae2924c67fa69b7937f42151def4642c3c2753681b582d5c8f591b15 0xb5b9497d155a848470159dcfddbd42e7e5712bc3d3d81c7627a53057dc20e3 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x264cdc675497ee4f554a48922cf3acd266dcd6346d190699ee6276f9664792796d09db :=
      ProjectiveCert.byCurve _ 0x13623020030a582798a943b122d561e711b56778a54801186409630ed1681f225d4d87 0x3d1b056c76fc27094c264d5bb7665112e8741a071131fa2c7c30db78a3e757e39d3aa
        0x1fd39081b034f28a22f3469a632405079d6c118d7df2763cdb97e420154824b522d482 0x127bcf396f5d71dae18c425e2fe79b864e92a27b26f80fe719d9bd7a087b3622171cdb _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x5bfad1e7725b8434b34f5699359e94a2345ddd128630fe820d03dc06fcf389b138301aca343 :=
      ProjectiveCert.byCurve _ 0 0x4b312fa1efb7c46babda70601b8443be8c698e1d4df8a01e02bfbc78adf6ccb3ee7b5b39601
        0x38daefa42cb866a68089be461268dcc9c964c91270390a29923397eb130ecdd0a0ad63f2d64 0x400f1fb5b25824df2932729554606371dbdbb9a2064fbe034a40ed97b0b3761cd540879f009 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x22abcbd784a12492d2a2d62feb41233d334dc357dec2b40b258ee5d8b5bd6145fe7e4ae52513fbd6bc71 :=
      ProjectiveCert.byCurve _ 0 0x31996126dc7ab7b9afd6d65a20018280294dec6b6f9e845d9f93a8406ef8fb9614a98072c97ba95a499
        0x6157e720c20e110e930563255bcff082f9ab415f174279a3f0446352a97b8c7f9adfa3a4734ac940c84 0x81fe2005f2ff5e3f23f89c40557505d931d379ce9b190c6a4ec959d9f981a282edae848c583605ec2fb _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x890f21cff84d049468abb6b56dfd7f4deecf68375c9ce6114933c23f16f2beb973b90e1d946347a4c121d7 :=
      ProjectiveCert.byCurve _ 0x890f21cff84d049468abb6b56dfd7f4deecf68375c9ce6114933c23f16f2beb973b90e1d946346daa121d7 0x190df01a532f1f122aba7029ac7741f05923feadf9b58a8c8ed48ca4fe31c812d88463807c4596da274fa8
        0x6337e81a72170bd54d879696bee92f56f2d0178bf8886f8133bf03a8be8bebeaf65acbca479dc2251482a5 0x1d52540adf8d0de15d425ecdfdeabceb4d7a3c5c0d379443f1d91d277fff07f1fbac539081b806c7cb13a9 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x1228cb6a6e193a501cfe5b07bf221c495d67d8531f554be55d9416d91710ec4ac0a5db6034384f4ce997557a258d060d26b56b9d589 :=
      ProjectiveCert.byCurve _ 0x1228cb6a6e193a501cfe5b07bf221c495d67d8531f554be55d9416d91710ec4ac0a5db6034384f4ce997557a258d060d26a8c99d589 0xeab9f1aacf40965a444717b78edb13b397efd89fc2814421a0e29c10ad21adbaa6b193b2566324c127e32d7071e52c60e2609e9beb
        0xa1c4bfb9601177d3417e856ecece679cf139923744cccb8ea27e1da7bd744e071620c7733c752185cd921b88082a8f4bb78703d0e6 0xd7e2ea84af8621da914e4d6097885b550811b5ba5956f49f52d26a4c05946bbdec3c49bf7d62f64c3aa488a09577c7b7cb7196276c _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x1ce8a563dc69754ecd4803d6630c435be30c72e6c39f7fa4916ae22916a706c17cbe132c7ee2d0832716a6514655932cb9d0ff2961466e5 :=
      ProjectiveCert.byCurve _ 0xa1a17d3d04cdaa97717d1f8135078dd47b1e5a7d4efdbbaa4fede67b06e67c2ba094bba309a060627681d39addeea4aeede43b9b842539 0x1bf979e952ca12e2589377a921efa0300f29686203d67280fff0789adf096a15fba1cc8b5118be99741911d95759ee9ef2b3b689e0d0f1f
        0x311d5505c3b36105385611af7fd3485ee644e7699e8ab7192424c74650e28679e28dc47457b655beb44e1c203eeefe46fb32aa59daad8f 0x183501ffd9624ea577bbf75ecf1d50bc3c35cf9707f396aa164fe138bd18df01cc10e14feb509de3e72b040b6037e8f44714504d770567a _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0xdeb3b719ea57e8d1af28668fedc6d8683c7846a7f7c1172fa4bd8380ba2f2f2abea2d5d97175bc169d4e6db47646c50ea6680e3207ad8359eb :=
      ProjectiveCert.byCurve _ 0x540135d12ba1880cbc5d565910bd4ed2856a1718e723fe34561a7ef2f0d2840875a991d72382ed47f4768bfc73d57b8e144e530f4dc084f52d 0x59bcc91b4d43ffb267addf198a8b5f93b59d4df4dc36d91ddda6620b1ce5f11e3145151329cdc599759a33559044fb676f1d84982e5d2a434f
        0xd4dcefdcd11aaaebac2630b4b1d8399db9e9a8e5f15e6fb141bd89d2faeea240d3bd3f1b25833b7a12009d6dc7bcb0fa701f138bd5e181667c 0x65c499c75774ef747124b1f5f48cb7a7d9de24f354ee7cfe77b200889cabdccc5af04fc72bd8bb180d04e38b5c526c27adedd61bce52d6f98 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x37acedc67a95fa346bca19a3fb71b61a0f1e11a9fdf045cbe92f60e0310eb768cd809506a1e33ce086a6222dbaedc11abe298525af25da2cc6f :=
      ProjectiveCert.byCurve _ 0x1cc66631e3b03eb0a95583bc7401b033fb4fc053f3451230c75cdb611e80c5d4c6d04f53176cc8092aa7fccf718cf9e68dc92104739ba80d3fd 0x270944d5cf7a4799263775958a0e1cf54e112cf70b2553f8a683bf68975930fd6024bc35bb7ea4b2150153abdb128f19189dc2db858c3d5dec6
        0x12d749346609a42e6a19b0a5c16429b60f150eeed393e94a115a0d8bca9ee459119edd5ff5789af29e398ed944da2cad80060f3c7022e811c66 0x2f19fa5fa437a614f13ec3c104e18a46a7c8b250a42d634670e3633e5b0d71e8aa4f151b319b39bc9400a75d771e758ea88a557b95e04cf83f2 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0xe0bf0ca15fc126986deea75b395dd59f0522e837d9357eb27615ff4ccb117e0bcd2c1e0154c89e4ed0c3b24aa8b8dc45dd5a1535bc73e3ec082c64e6c1 :=
      byOrder _ 0xf60a523a236fe0137c394c20dda967f791888eb5765c8e2623ae1a56da257af35daa56125d34aea49357874a0b898806df1853904f72b2ff88f93a878 [(0x37acedc67a95fa346bca19a3fb71b61a0f1e11a9fdf045cbe92f60e0310eb768cd809506a1e33ce086a6222dbaedc11abe298525af25da2cc6f, 1)] (by decide +kernel) ⟨cert20, trivial⟩
    exact witnessOfData _ 373 0x162d7a3c1095ec51fca113cdb57a2d6b701ec0d03ad4125f963d0db050eddae324200179fba0c7f72103bfa0f40435e478e6baa5cc77a396b39279767315fa 6467 0xe0bf0ca15fc126986deea75b395dd59f0522e837d9357eb27615ff4ccb117e0bcd2c1e0154c89e4ed0c3b24aa8b8dc45dd5a1535bc73e3ec082c64e6c1
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert21 (by decide +kernel)
  · have cert0 : Nat.Prime 379 :=
      by norm_num1
    have cert1 : Nat.Prime 373 :=
      by norm_num1
    have cert2 : Nat.Prime 367 :=
      by norm_num1
    have cert3 : Nat.Prime 359 :=
      by norm_num1
    have cert4 : Nat.Prime 353 :=
      by norm_num1
    have cert5 : Nat.Prime 349 :=
      by norm_num1
    have cert6 : Nat.Prime 347 :=
      by norm_num1
    have cert7 : Nat.Prime 337 :=
      by norm_num1
    have cert8 : Nat.Prime 331 :=
      by norm_num1
    have cert9 : Nat.Prime 317 :=
      by norm_num1
    have cert10 : Nat.Prime 313 :=
      by norm_num1
    have cert11 : Nat.Prime 311 :=
      by norm_num1
    have cert12 : Nat.Prime 307 :=
      by norm_num1
    have cert13 : Nat.Prime 293 :=
      by norm_num1
    have cert14 : Nat.Prime 283 :=
      by norm_num1
    have cert15 : Nat.Prime 281 :=
      by norm_num1
    have cert16 : Nat.Prime 277 :=
      by norm_num1
    have cert17 : Nat.Prime 271 :=
      by norm_num1
    have cert18 : Nat.Prime 269 :=
      by norm_num1
    have cert19 : Nat.Prime 263 :=
      by norm_num1
    have cert20 : Nat.Prime 257 :=
      by norm_num1
    have cert21 : Nat.Prime 251 :=
      by norm_num1
    have cert22 : Nat.Prime 241 :=
      by norm_num1
    have cert23 : Nat.Prime 239 :=
      by norm_num1
    have cert24 : Nat.Prime 233 :=
      by norm_num1
    have cert25 : Nat.Prime 229 :=
      by norm_num1
    have cert26 : Nat.Prime 227 :=
      by norm_num1
    have cert27 : Nat.Prime 223 :=
      by norm_num1
    have cert28 : Nat.Prime 211 :=
      by norm_num1
    have cert29 : Nat.Prime 199 :=
      by norm_num1
    have cert30 : Nat.Prime 197 :=
      by norm_num1
    have cert31 : Nat.Prime 193 :=
      by norm_num1
    have cert32 : Nat.Prime 0x20d553f6ec8df4dd610278518babe13e0efd87744717f733836c634407d0230e467b622f9787080adde08cb349423bc93efd965375b51f301bd9d9d25c61891f :=
      byOrder _ 0x654585c0c0d34411d6476cfdc5fe0ea5b3aca8196ebe232edaa048eb7240444826d1fb55d79c358e611729793d9b1875284493dfbfddc5626906122bb1262d5 [(379, 1), (373, 1), (367, 1), (359, 1), (353, 1), (349, 1), (347, 1), (337, 1), (331, 1), (317, 1), (313, 1), (311, 1), (307, 1), (293, 1), (283, 1), (281, 1), (277, 1), (271, 1), (269, 1), (263, 1), (257, 1), (251, 1), (241, 1), (239, 1), (233, 1), (229, 1), (227, 1), (223, 1), (211, 1), (199, 1), (197, 1), (193, 1)] (by decide +kernel) ⟨cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, cert12, cert13, cert14, cert15, cert16, cert17, cert18, cert19, cert20, cert21, cert22, cert23, cert24, cert25, cert26, cert27, cert28, cert29, cert30, cert31, trivial⟩
    exact witnessOfData _ 379 0x20d553f6ec8df4dd610278518babe13e0efd87744717f733836c634407d0230e467b622f9787080adde08cb349423bc93efd965375b51f301bd9d9d25c61891e 1 0x20d553f6ec8df4dd610278518babe13e0efd87744717f733836c634407d0230e467b622f9787080adde08cb349423bc93efd965375b51f301bd9d9d25c61891f
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert32 (by decide +kernel)
  · have cert0 : Nat.Prime 254003 :=
      by norm_num1
    have cert1 : Nat.Prime 30829 :=
      by norm_num1
    have cert2 : Nat.Prime 0x16ca4b936f9 :=
      byOrder _ 0xab43155b24 [(254003, 1), (30829, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 7489 :=
      by norm_num1
    have cert4 : Nat.Prime 1471 :=
      by norm_num1
    have cert5 : Nat.Prime 0x1a43d3d9 :=
      byOrder _ 0x4f25019 [(7489, 1), (1471, 1)] (by decide +kernel) ⟨cert3, cert4, trivial⟩
    have cert6 : Nat.Prime 0x1caca7cfa6491f1092b484e727 :=
      byOrder _ 0x39760b7e49325300a0da76016 [(0x16ca4b936f9, 1), (0x1a43d3d9, 1)] (by decide +kernel) ⟨cert2, cert5, trivial⟩
    have cert7 : Nat.Prime 0x5e214760477e495a079757c84ea6b :=
      byOrder _ 0x1eae4ed95c6e3db37fcbd736e0907 [(0x1caca7cfa6491f1092b484e727, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x2dc78d27382fe67c589343313685591d0dbfe892d :=
      ProjectiveCert.byCurve _ 0xca200000 0x37e0a0f49a85a67e1d8ec3c47f2aacaa7f6397d8
        0x23c9467752f26d2a9f09bd49fbd6fcca8b1fe7d2 0x2a9d82c9007f35b78ea4e8773ed8e8116ff10f78b _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x7272e0e20c77c036dd703c8192fb3b955f1fa4291d :=
      ProjectiveCert.byCurve _ 0x7272e0e20c77c036dd703c8192fb3b955f1fa4291c 0x8fe8b50b873fa5f637f1d67fe2e86c463fa0f2e58
        0x61734e70cc2042a9f320f28f5beb3472285238faf3 0x1c9cb838831df00db75c0f2064becee557c7e90a47 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x11094de5ccd17c8b6f7bc23486975840902c2a02e25793ab21 :=
      ProjectiveCert.byCurve _ 0x448e6783dc540f4dbd6ac173af1b51ef20e3f86ddae1d2fbd 0xbd5fffd1edd0f6387ca6663557f6f18f1aad1352fefe2f4aa
        0x53f6697169ad1d77a7fd6dd9def132bc76db2cdd65fe75a31 0xf07d0e2f4f38a12c0fe927eb5f62b6b0e8ac58822ee02de13 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x117ebb08637cc6be58215c7cd78506bd9bfe614622226c42730ae2f68f31b7ab9 :=
      ProjectiveCert.byCurve _ 0 0x4f4726480591a5970080c224a26bf8605197136e17066f8ee38efc304d6f1f16
        0xddd2928c2ab0f3ee6387352370cbad2e9d64c53dbe62c87cf3abb2b455691024 0x10779fc2942094012fe0d6eedbebecedbab59a2790a89d4389c7a22ccfd301b07 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x8bf5d8431be635f2c10ae3e6bc2835ec851481b052f3264c381bcb7a1b3cd0c37 :=
      ProjectiveCert.byCurve _ 0x8bf5d8431be635f2c10ae3e6bc2835ec851481b052f3264c381bcb7a1b0b8a894 0xe44bf9957671a7aa410a7948b16dadd45925d5603730cf2133356b5c0e2a7c1c
        0x90e3f5788abbca3ca4a7cc6c2010bff7be19e963d49355b491347b19fa72d9c6 0xa428e07cb31bbdcb1c559839ede9ee5ec349a819cdda383f57da3e5c12395d21 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x3a5721a2261a68b7e8138d9a206c5fc1eb16414f9650001150dc2135b39d84b98485ce1610f5393a0c99ca27 :=
      ProjectiveCert.byCurve _ 0 0x194aec35db8dfd5d0fb2139a1f678398be0e5396f7d1d455c06073d16280f7ab0231e81493316edac1e6130f
        0x11b0645123bc3565e1611f0eee163512384f16b26be318057c77673594e14d347cd5bf93773a2ac44b19f613 0x22449c5c746e4bd76f2ec3eb3fa911b29fc164285831a702ed8edcbb42bceaabf4cc757e0f14c9c411760c88 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x31f1a3cf41657ab3b269b6357d1bb179c2347324eeae682bd7bb0f185da8ef5e6ed50ba8a8fd855e5114ec2c853d5a4674929b :=
      ProjectiveCert.byCurve _ 0 0xc3f7b9d8e8daa3fc415b606d1cf9045877df23f892505f92b70629148b93463236ab00237cabe654587b701e553d6175e5868
        0x7dcf8201d577c59cf200b36e3093c4e5be72340e53f19576f87e34e1d550463d065e76df554920b73905656fdbd216f32e13 0x2a8b78941b437b7ca1767ec544a5d01263103c28f13f3c4b45fe294da51e213d7adb68bf14b20950580857684b93140320eeaa _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x2ba6f2ec656871fe8f2fe5014018f45e2b7d57a3879cef8c51cdf0034b3b0f90306ca105b2aef6f5db42c368d5b9790eeafee38e9 :=
      ProjectiveCert.byCurve _ 0x264f0ea849631ae1fcfcb5ccd21aade16efec221b6df1347717203750cbf1eb85aaada88594dee92389692ed5656e706e81831f0 0xa6203cc2d5ff460bc89787165f62f69875bfced80cc520cdc93e8c7ab3bc25b736044a83e20ac06034bb1780a322219ad87900bb
        0x230d2e01e7f96410bc84a79f0d6052cd7eb06bfa18ab7bac8a74fb4fddf65d98076e7fc905d89dfc51c347b0c3efa65d8dc08b19a 0x1275687459d7d6adf644203b64e4bce07083d6ac416818b63e8eaa6ea48840ad1e69adc066ecccb74bdade8dd44aae1501b60f485 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x533ddeef713600016b585b03e7ccd1a2f0a8e5110c5fff8c47de059ac80e38cb780ba4961af7a8f700dadbb163ba2e783d3eb528da72a4ffad0243 :=
      ProjectiveCert.byCurve _ 0x533ddeef713600016b585b03e7ccd1a2f0a8e5110c5fff8c47de059ac80e38cb780ba4961af7a8f700dadbb163ba2e783d3eb528da72a4358d0243 0x379d9c4dcbf17be6d641aafabf80a6aa5f2db7a4cb4b5e983d84d0afb35f35b471ac866a91dbbb87a8d4443fc36aa59e615f445813d511e3470f5a
        0x53075f8df7e302da03bb0ab1d58552a245babfcc936679f6111c512e04e4cded7c425ef6acd42adf46d971959d4c87044085c55fa5cfe80eec3a60 0x499274ac8c64a65f122dc8b978828959488c67985bb77b837cd49b2a2b79f489d13e7c4907f3456a9b77f9ec0ba06896d80f111c2b51c2d9e20894 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x20748e26f60b39a9189a5d2d041bf37f68faa6c68239700838c71a49343919e1da85892856b9e9126829a19c99bea90dff32c6c744f633b6aa50fb132ebdb9 :=
      byOrder _ 0x1bd34f0a0f80cf84d84f93126818ef0461aedee011dd57e38b81fa2b594d6a9c15a0ad8345ae88b327270920c0c7f71056763e6c6e29060dea434738de4d51 [(0x533ddeef713600016b585b03e7ccd1a2f0a8e5110c5fff8c47de059ac80e38cb780ba4961af7a8f700dadbb163ba2e783d3eb528da72a4ffad0243, 1)] (by decide +kernel) ⟨cert16, trivial⟩
    exact witnessOfData _ 383 0x311f289e6be861573422b201fff625fbd86d4da6f65cdad6119f2882c7b064725b7297e533b3050841f2f2803a9a1772153d63e6dd19f9a8f9aaece1b835ec23e2 99190 0x20748e26f60b39a9189a5d2d041bf37f68faa6c68239700838c71a49343919e1da85892856b9e9126829a19c99bea90dff32c6c744f633b6aa50fb132ebdb9
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert17 (by decide +kernel)
  · have cert0 : Nat.Prime 172127 :=
      by norm_num1
    have cert1 : Nat.Prime 0x19efaa3 :=
      byOrder _ 3818766 [(172127, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x6290abe32b :=
      byOrder _ 0x54d479adcf [(0x19efaa3, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x9f65f5f95f8b :=
      byOrder _ 0x3eaa04ebbea1 [(0x6290abe32b, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x1716585dbfc8e5bed :=
      byOrder _ 0x6a8ca94ee800e3e7 [(0x9f65f5f95f8b, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x6b938a55876d478c361dae7fa1 :=
      byOrder _ 0x43dfcc2867f68e73953d5cccb8 [(0x1716585dbfc8e5bed, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x4aea3eb8978675ec3b547ebb9db9cf15 :=
      byOrder _ 0x242b66ce84be477334c9c071b1d37c6f [(0x6b938a55876d478c361dae7fa1, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x59b9acf598ffe4fba9d32de43e0e8da16452a769 :=
      ProjectiveCert.byCurve _ 0x4488f7172763000aca1c3325b35dd6fd59abf2a7 0x20d2699e6142c4df5ceebfeff52e427c10d77ab0
        0xd7985245f948f67589ad2e4cd8491b5e592ef34 0x322903f268e72bba0cd755a1c1b37479b4d300e5 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x1577aca1c2db39893661c6b3d504ad3a193e6ec8609 :=
      ProjectiveCert.byCurve _ 0x105733c552629293ab0b9d5873e310fb7990c3d49db 0xa98fe2fba4f22710e9838840989e8d85b34a20242a
        0x11ce9c2ffb663a070dee91e17c4dc8ee232d6daf814 0x973b819c54f7307385b59031239ef8d64b3cca73f9 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x5f4a13bfb61578736c75d48ef29b21998b38c707ec55078b119 :=
      ProjectiveCert.byCurve _ 0x4296010ae9fdf416e8ab99694e73680209f8b0b90bed3c823f3 0x13ed23beb9c359893c2efbdae873d7aa8af030ccf26adb950a0
        0xf726593e6fc4adab87af9bfa47082927e04c7cc74c2975668e 0x36d20e8d0e109d50d72d7910e2577f32a5ec6917ae447687bd6 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x157d19821c94c980af767666186da8d4540a2e418c58ece6b103265 :=
      ProjectiveCert.byCurve _ 0x157d19821c94c980af767666186da8d4540952058ce40f49d703265 0x145bb26972bf0de53f75a9d498a8ad2fd1d2fdff87dec9513211e6c
        0x1869b68345b4c03a33a5b20dbdd687f757adbf9752ac68a1c964cc 0xbd3857129b35765f7f8aad79775c6b107b5cb1e3197c543362351f _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x4d3993ab96b6b4267691b97ee7ca14675d2b67aba3deea89c37841f0d :=
      ProjectiveCert.byCurve _ 0x2288674fc5049cfa53f70bc33867fca6f3aa0b136b1ca70fee6b384d0 0x30f99cec27a956d70a9d58aaf235f208af705ce7a7ddf773e2bf60de6
        0x4876fcc1463f9cfde44bd1ba1eaad33d7e976e09a041588a51421ab7b 0x43dcdf8839edf7df99bfa2a19364aa673c9df1a6828c0800e893d9ac7 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x1d42d0f4041b3a4292ed374915d390bddfe7b372ad2a00e6e18b3574e1b :=
      ProjectiveCert.byCurve _ 0 0xecd83e2f16f473cabc8765ec16b7b15d288db995ce458ef9c492d0472b
        0xb26a2aace37f8a8daa6d73bcce6ad8be35668522f59ce3aeefc9debc12 0x1d0c68d6cf5048ac730ed3707442d74d32592b55efb29a3200e52471d17 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x985cea069961c65ca70d30df8ea6a06fe4dea7d2b7039773c81fbd5e3fe2b :=
      ProjectiveCert.byCurve _ 0 0x31ae0fd81723939a510e8c6bf9746497e7cdfe11180fa135b9fecd7ddd924
        0x8ddcc70a8536ef099aa9233d98fbb885f0324c2ed242592e0dbbcdd042fc9 0x502976216ab20b4bd5354c0b62a33d1ebc4a91066bfdbfcdd11fb18479a9b _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x283575f132a9afa20bcfd84addd75a131b257da82bea131c7e992694539fad522aba907 :=
      ProjectiveCert.byCurve _ 0x283575f132a9afa20bcfd84addd75a131b257da82bea131c7e992694539fad4588ba907 0x11fa16ed36cbadac2c893a7597dd3616f53731c3f409edea71c7e00c4c074878199d924
        0x238b4a63461cbe7ae1d79c2f92e0e905629ffb31aa869d91401f40cd100986f2cdffdcc 0x9040278835903affe671ec5858937ac61ba0277310893715a1768f21854c93c5ea74aa _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x86faab6a84c90142a73be6294e7ec44cb21ffb30576781ff7774f9fc6bde1c52125080cc15377d :=
      ProjectiveCert.byCurve _ 0x86faab6a84c90142a73be6294e7ec44cb21ffb30576781ff7774f9fc6bde1c5212508001f5377d 0x237f5d34aa6102d4c3de9a4dc519df1a924b1af032a1a5e103ef44f9463a1eb28afd5a53a02607
        0x703366ce53bd97ea05b4dbe124af9ff58a91c342678d950d600f61a76da0c0c179e468c2876225 0x469b79a6a2165dde4d37d7392da843b3ba1bd8fb9ad4430b8c60224c8d395a5dbe8159d496556d _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x437d55b5426480a1539df314a73f6226590ffd992f14e3db0609d50c059be2e00c500999b28f1111 :=
      ProjectiveCert.byCurve _ 1 0x1aab4f839bac702bd6b3cf7a4c36ced03041fc523930273126203f0ffc1e2adddb207395807dba26
        0x114d18ea44b4e032de30e7470ab583f4adf9dcce5581dd60b18cf29119fbbffe78e1cd2cdf2ac3dc 0x329e0047f1cb6078feb6764f7d6f899cc2cbfe32e34faae444875fc90434ea28093c073345eb4ccd _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x1b5a03e7e2481fec9831251fa1bb5e3eac526c86491a801d4292da56900599754370088614bd4f1c003009b :=
      ProjectiveCert.byCurve _ 0x1b5a03e7e2481fec9831251fa1bb5e3eac526c86491a801d4292da5690059975436f2c4a1548717f263009b 0x82613d51116d02e6bcf353c00c277f1b74c96e894d09c66d7c6e8f9c3e91dd3add54c8992eba165439b2c8
        0x104313a3b29140bc68be593f6e4a110b6951753d1269ff15d35a89013a32943c2a4a60cea41e11c221b7752 0xe99a83e328f96e8ac6ea3b330b6626996042eb5a54470fd2a38c581200c355bfd9a66ff8e6b2da6c9d45a _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x61068db99c84b82833adcfd74b7e8602701a3b5c61d7d1c50d17debcaca8322945e52749479b3ffe9c6ae23adbb10dd :=
      ProjectiveCert.byCurve _ 0x534eb67b9a3208c5f093779f66333b21a09fcd2f381d41d1574ac0fe260058facab60c58128106e2b526470d4eade70 0x15459a5e12c7e9bbac4f71bcec7a0cd8a200a0e2624630f70f146bb17956554e405501b7cb8f3852488a8a49983861e
        0x19e97b9c90d9bd278f6e4f0955519b9b48823e4e281691a2c8de3af61a8784e05d9fe016fffbaeeb199a0af2153027d 0x4252ae9facd52ff33239667dc146b54894083c770c78965583cd96bff8a7f4162e35491cf9d8948b4ed47fb45e66adb _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x6a373c232abb7c57a67eecf088799c74e8377f6ec46e52780ff411db20d2438f6fe1a2c3eec4cb0f5b44db0eb94ce1ca98a3 :=
      ProjectiveCert.byCurve _ 0x6a373c232abb7c57a67eecf088799c74e8377f6ec46e52780ff411db20d2438f6fe1a2c3eec4cb0f5b44db0eb94cdeb63500 0x4c1b9a0fe44c346703d6c702f63163c1e9e34f6d06483b0ab1578d4e385f1b120398fa2cc6412f09a0e413467ab4f18cb8af
        0x4cdc282cb2fab8193a228ec3305ce1c871a9859a845f4471ef73b31684379fcf254a5a3e771f06f04a8c933475fdcaf487b3 0x546d52e4d1102c0d8d5fc15414443a7a5e67e518852f57b310444a9ce79109bc88409410462aa87da8060853c2098c189503 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x518f47c274e914db81cdc84a369b799e58ebd56efaff427d4727ceb856f1523eba21885d0e3fb7aa8b40e0bd15fda58c8f58a88d :=
      ProjectiveCert.byCurve _ 0 0x49051cf142e7751068d549995666f41438d0658d5bc730e7023b7ebc2f67e329a9207d05539902a8c8d6f4a1458db52c638d3cd3
        0x374ed9478d9c0f36a8553166455c476ad922ffa6e6cf2a3acdebb2b336702e23dc091fa86a635a611c67c304c8246d612444d953 0x9c6856f1b2e7709f08946913e96c8e045726c14bebb2ba86306be81290b4545d08c8ea328c4bf9d323c0b6eb4dfe4a66141f741 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x55640a807bd9a5e2fa1ef0a26c3ec7a727628063dadfef4f5a2b2ae31b1343cb1ad6266a36ce36a570ed9e6314162e0d764f478364b13ab25df :=
      ProjectiveCert.byCurve _ 0x20d00853acbc1bc4cb0926afd1c893ddc6a0e09ea9073f2e23cfcf35673e6c6a3cb3e8896c276715b1835154452d3847559eeedebe65b921d09 0x44b9ee4f342ef16f061b72b970bc650b7af1497803e8e92073354cb6dfde55b70f0e1e2cf603765e71ed44236084ec5a222164a2526e5d1a0fd
        0xb57bfe50b3463bca18cdc364dd3ffee538eb64831668d6eca6ca64ccd00a2389c6c7d0bdc9fd8314b3f2e5bdb244c42f2bf06a96e4d2958f9a 0x2a396fcaadc78fa290c254a5a8a09987b1a7c0bc65c1830f9c5797ff6843b847ad16a37378435c696c07483b1468aa661de297e0fc54dc42e5d _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x67df2bbdd29f13a75750e0e6b6324ab02537045fd39db89c840591c625ce9f9643ef0033e0d06d9e5f2993a23f25070ec98890e36db5ebc9b3d5ea29ed4abe85 :=
      byOrder _ 0x4f77c304ac66a1eb3a51f5398c0a3dad93be3a36c18dec07c36a4f103104ba17f6f539e4c7c7ce1be06623a5598e2aba6eb3c15fd93d7da709fbbc38176b1c83 [(0x55640a807bd9a5e2fa1ef0a26c3ec7a727628063dadfef4f5a2b2ae31b1343cb1ad6266a36ce36a570ed9e6314162e0d764f478364b13ab25df, 1)] (by decide +kernel) ⟨cert21, trivial⟩
    exact witnessOfData _ 389 0x4aa458b8b9f81be98238b87d09f107b7afde16feb45b188748c6d88eb96f08a1c4f520cf478f06a58c362a7cd90c25a05a4648cdcdf8785dc360b9f2fce9efd2866a 47094 0x67df2bbdd29f13a75750e0e6b6324ab02537045fd39db89c840591c625ce9f9643ef0033e0d06d9e5f2993a23f25070ec98890e36db5ebc9b3d5ea29ed4abe85
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert22 (by decide +kernel)
  · have cert0 : Nat.Prime 6359 :=
      by norm_num1
    have cert1 : Nat.Prime 6343 :=
      by norm_num1
    have cert2 : Nat.Prime 0x39b32b19 :=
      byOrder _ 0x1000000 [(6359, 1), (6343, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 7177 :=
      by norm_num1
    have cert4 : Nat.Prime 1033489 :=
      byOrder _ 443002 [(7177, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 4273 :=
      by norm_num1
    have cert6 : Nat.Prime 683681 :=
      byOrder _ 323861 [(4273, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x220560bb3e5928bc99bf3de1abc5 :=
      byOrder _ 0x46de5317c45f500c8026cef69b5 [(0x39b32b19, 1), (1033489, 1), (683681, 1)] (by decide +kernel) ⟨cert2, cert4, cert6, trivial⟩
    have cert8 : Nat.Prime 0x79e84f7dbf21fd9eecf774e2542f8f57b :=
      byOrder _ 0x23739da47c9a29aa103c1e80609e54a3b [(0x220560bb3e5928bc99bf3de1abc5, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x5cd80349e32cae588b6f34156773100ea4f0699ea892d :=
      ProjectiveCert.byCurve _ 0 0x3f8a8399a1c326b4cb41b7551ba58b0f0b4336d9bb81d
        0x3e9da1d88dc9b5394b52881d30505221ee3875736ed8b 0x3762962f4da856060be72628c0f2c736979cdbd15f680 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x254526b1f515bbacc3590fe445c493537440604b7de197061 :=
      ProjectiveCert.byCurve _ 0x228562a02c81af6445c7c37063b1c8953f2c31f9baed30e2 0x87d4f65f9c03d1fc52bd4e649f21d6e7edd33359f7119649
        0x1169c7c6c72a8f7c80e0b6d2df889aaf7e47d33193f84fc4c 0x186a29322acbcc5112942cc294f5b23f147c96ffc2392e96d _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x46a8302e5c7ce4c56a8514001a476d7c98cbfe43cdbbdf7dce4b446c25 :=
      ProjectiveCert.byCurve _ 1 0x3a84d46dd5663a777d044fc7b5c558b2d7f09ae7d3601ad928ca25750c
        0x1829504d461ae7b8a12916a0d554df4468e245c6cd69dbca7e97f5e998 0x34fe2422c55dab940fe3cf0013b5921d7298feb2da4ce79e5ab873511c _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0xa18ef45727d1e698a9eb727ee1935cb48fd055483177bf809160479cb354e30409d2681079 :=
      ProjectiveCert.byCurve _ 0x86fdc573c7c74e13099c3428c6b567c9831e63d9165184ade267d83e49ba55ac42748ef00d 0x964dca605ec1264a7ba6cc4270522dcd450dcb4aac232a22b1d4f1c9e40984bfc4d89a6652
        0x2c330fc1f1477c2957c9e2fb4b6d1832f8ba9979904a330467e2a048c472bf598216ef7500 0x6a44bb8d802a6216813cf9586b77d3ac32c7c5bc6c98eb4abbe1bd79a66a355f1d776481b _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x1c7a48b8ed9f6d488a8a15efe65b2b9e1e0e50093d4004e33887b24588b591ba58ca2c65128b81b :=
      ProjectiveCert.byCurve _ 0 0x1a0d43543b1aa156eab8a84a3438b0da851856762ae0f3d18682a27ca142da4e11ab52d519b7d5c
        0xee06a742afb4ffdb719c9306368f78b19e424bd9aacb547b46d4b99f9b25418dc3489a9d9d3383 0x35c2f4809d9bde4e2eececa843733b126131ec456a6923d439639af3fb1b3aa78991d626a1060b _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x5bc91ccc53c2308d61c2af52f7705fa3959a6f4de9b6772deb61f7e20d54c009eb8d7052b57fb99f63d7707 :=
      ProjectiveCert.byCurve _ 0 0x19baac9e5b02b43da3dfea536432c91c9820397aa6163a9c0bdf11751560b3f018083edc5908fc343850dd7
        0x4e1ce25440eb00e8647dc96614b18bb75fae0ba9d56ea6398d33c0b504d9bb715b2b1a9f16e95021baad840 0x10ff512f51e19736a05375ccfe6a24ac840027932b47b741647a70464e5210998a6f86940ea5e001127d3ac _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x533b806dc3a351d501feb9ea5c466a730c3e5ad70b1b44cad7ed47733c67b4bb5a057fecf6634325ee7d5b0cbf9cd1 :=
      ProjectiveCert.byCurve _ 0 0x3e28935f44626e622bffc20f0d38fc79cfea0a0af77ec492d93a516922b69263480cae2a3763c0e7db335b77f3f380
        0x108f961ef90b7de24a57ec1b21a20e4b3cd53379016592774a6b29102c1dc86143fc7f16b47a5a171fefa183e5e383 0x138d699563d54868e6cfefa2547d8a1ecb7cb7ee3f217a0086aa37b0e433fd3673cfe8612f89e1cce515882e7013c0 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x5f4319fda0e9eca8cb488ac93b9c97d5ad035df81fb635bc22349a79885151e76646f828e94bc65385ccf29d1a145b199 :=
      ProjectiveCert.byCurve _ 1 0x3df20e8f70f48f7dcc6875808dddb707bb4fa5841b0c907b235e796096b3a85b6dd7204ba67f1aa00791e56fbd05dd190
        0x3e4c9b91dd6a4b7f6b1d322783f3c4643a177a35cbda5862f548e299a8096307557ead1bf3d35bc2a4d8148bdaf708078 0x4772537e38af717e98766816ecb571e041c2867a17c8a84d19a773db263cfd6d8cb53a1eaef8d4bea459b5f5d38f44533 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xe5b248f563ed7d060fa7bde563a8328bb64f55ca5b61cb547f4d54b480d4de95ee7bd4d44763a85795651ae450a4188e27a9cfcfc9 :=
      ProjectiveCert.byCurve _ 0 0x4bbec0988d8ef91fe542b1a5589b610adc805985b2e4ab9f656c292aeaf7b24cdb05f6a8e208d7e19d1332c912ec4498d3b9659123
        0xe232932f8dff1d705d6df0fc3851675b7eef115ff20674e1e5afd9ef7e69d1f001ebb6767322fe4bdfee5255e25cb21ad00db6a114 0x75106c6abcbf981802e9af78c349fb4e4883e71e8c19146b095968c688e3693dd57e45fd2996787b7a8b62343c43bb457e7293c932 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x1839cdb1e18a0c2fa3a6b1073182bd54bc3a5e0c57a35071e96d2773925cd99fdd40087396f1e696ab42580de6944624b51e0edc5413 :=
      ProjectiveCert.byCurve _ 0 0xb839e5200ecea908ea8842ad3b9bf5d43e8595acd5a1b940e454d04bfa9d0e9a9e78392385b12d89d41c0582ebf0a3dc85223257662
        0x161a90046f2f795d212804b2b13e1e6bd85b6de4da769ff1c1a51c791c8987a66037e6fe2a9c0bc1a9acd158a109cf65f1043334ab26 0x11de302cbfb22f657939e43982f1d11517a3dac7bf1fe9f82a19ab1fcdc67c953dee559a94ec7bf0dbd6fbb62fda2a2047230cc6b253 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0xc7d4ee040654e33d067d81c9421a5b14f113c4bef6f696156063eda920ce620d9032c7c8fcad4b2aac37d4ac5fcc5bd99732d641942f6b4f :=
      ProjectiveCert.byCurve _ 0 0x3cccfdca1f8ac9e69403f5d6e4578c801a47d0b93b5dd73b7b8b16c843804f594390baf211cef020c507fac405aee31c92f24e810834d65e
        0x6fc0be833fda1d34902c7b6b49ca1d0f5e6c30814414e5f091fb062fc0aec3496747d0ebcabd557ff5c695b5a004cd908a38904d44becd74 0xaa3a201664355946f290d6dad97ebf5db0eae9f801c892cfd6d9dd6a256d6ff89747b3ab360ee13750557c46fc45c98077513b41584e51ee _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x124b8e8a7e54658de6481d91dcfd49b6bad23f533bbc335d950326122a04031a979fcf189d9ece629de5e25f71037c196216d15870a58b859d3 :=
      ProjectiveCert.byCurve _ 0x542680fb0127557c792efaac84ae2e2e366d6bdfb2bcb7995ee7a2eaa4dc1942512dce86fad1590d246aae653176a6d50b498928fdda15fe40 0xae75392e69dd8f0142089442d56e2a5b7a17e1823432da97d542c5f3e431336c19a3e4a94364cf71e3dc4bc298612996bb4d48b43c6687a437
        0xa915a04d1466c45e367275531450bd809f834defba03d082a01787577b8d2160a9aefffbc430ee4542cebc77ef10f865938d9df4d2dbb55ae7 0x8271aa868b1e6276c1528ca3a44e82d9547cfb81922813b7eb9efa8908fef8c28960663a4a70a65a7ecedc32ed8ed123713e8c98e58c627375 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x4d3cbe1327d2628903e38383df440c96b048d788026889da0fe4b6efefa88b83c619ee3c1fe59c6c9c06b89f1533e102fe7f40125bc0a0a1891a3ca8217 :=
      ProjectiveCert.byCurve _ 0x21906baf74225e64b1adf54755e94686a34c8210e58b7453454515b1b2104e8dc8b45410cbedceecff1c13f5600b35d476c9560f1b3fc85151835cf3176 0xfbbe19f17f8fec18d28cbc62f48723d41981e73696f28b5594422ecc6ba8e37fb0b386133768bf6dd95637558e5a4aa6054adc71edefc01fb4879abed6
        0x378007573abebc6e539db50d611e373fb65b0e928b8a3577237ab047b765d9d1863bebdbcd236649115fa782546b589a64f00e276a5a0c287358ca2ab3a 0x2eec1481942fec52086766c2e4fc6347ec2f059a4b6f961cf17d1454bce92230fdbeb654264c37bc4626357aa48ef6e3d4f80ef6200833eb42ece480983 _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0xd153bbe45e4d8ed068c990bdb6d6219fac546265070437ad599a4349814ee4c80abd0107057cc2817c8d817035840ea6011f86a9988aecf720a490e1b9a240b810b :=
      byOrder _ 0x21b8cd62fcbf7df6650d9e029ddbde7ef13c22cc12a518c13f86e28ce17bd06919929675530150a74e2ef234caf401f083568891c6b24968e51ed21a8de8da9c2fb [(0x4d3cbe1327d2628903e38383df440c96b048d788026889da0fe4b6efefa88b83c619ee3c1fe59c6c9c06b89f1533e102fe7f40125bc0a0a1891a3ca8217, 1)] (by decide +kernel) ⟨cert21, trivial⟩
    exact witnessOfData _ 397 0x73c0dd967865c3491ef1f619e86ac8f7dbbb69a8fdb14509cbdc5dd555913062de7023e171f8cd4eba6fffe39c97d659abfefee7286a52a967fd005dd236c8e97a7262 2265 0xd153bbe45e4d8ed068c990bdb6d6219fac546265070437ad599a4349814ee4c80abd0107057cc2817c8d817035840ea6011f86a9988aecf720a490e1b9a240b810b
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert22 (by decide +kernel)
  · have cert0 : Nat.Prime 102101 :=
      by norm_num1
    have cert1 : Nat.Prime 3049 :=
      by norm_num1
    have cert2 : Nat.Prime 0x1c75445ab23 :=
      byOrder _ 0x106f2fb0034 [(102101, 1), (3049, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x5009d03f15271 :=
      byOrder _ 0x1c203d99ba1f9 [(0x1c75445ab23, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 195271 :=
      by norm_num1
    have cert5 : Nat.Prime 0xa6bdbc3b :=
      byOrder _ 0xa3b0a20a [(195271, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x12bfcfe8ca20d349a81baf683f4c7 :=
      byOrder _ 0x11b5a8cdcca69e400fc1cf554064d [(0x5009d03f15271, 1), (0xa6bdbc3b, 1)] (by decide +kernel) ⟨cert3, cert5, trivial⟩
    have cert7 : Nat.Prime 0x11eeddb7b90a634183fd33b2f42592d712b :=
      ProjectiveCert.byCurve _ 0 0x74bd9ac3d826289b6522d659b7214202d0
        0x28df902ad461459967381c3099aa3a18e0 0x74e5a5454de4e5d0fd8ef22fb2bc09082e _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x21b0dbee6438d94027242ea46e458562f8cb1374d5b :=
      ProjectiveCert.byCurve _ 0 0xd4c70809c580a4f0150c8a31db82b09e0fc14f1132
        0x10a5fa6a4413d66085b2686df3bcdcd8c4cd10d1691 0xe2e0318f1423bd4e50641e9e33c7ac9a1b59a85db5 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x1c495462d252afbca9ecd38d7317cc6492695b7c3956e6a3 :=
      ProjectiveCert.byCurve _ 0 0x13a52b2e206c05e3792b4f85f141d3ab2d2b77dec7b14b0b
        0x1934c6f2728aab87c8e7ba9ccd26614c5d0d21028ccc125b 0x18188a4137e79f2eef90da2329273c55ac20dc2773371052 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x15b63f3ba1e0c9f03f99ca48d3cad5dc826180b773b4fb959d7926140d96be5 :=
      ProjectiveCert.byCurve _ 0x2a3e92d90a3cd1f62198834e4cf45af637be63e930e1cf243daf61dd890122 0xfdf80d3dac7ea1597557e9edc657eaae607feee0624502bffacf99b4e77dff
        0xcec8f66aaeaa522a56d60e8a105c25a071adb1278bba0856c44525140a40f 0x13f106ffb8faf08e07085b21c72ff2bfa398499aa477f9d9273aa56f6addb2e _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x15b168bf105920dadf52773c153142e263da5d8c8cbde46693aa91e45c8bc1b9b6dfe9f80f1 :=
      ProjectiveCert.byCurve _ 0 0x9674fe9f2ebae19c1f752574841a4b0d410134bbfa3c95b031c2723469ce18fda4666224ec
        0x6f3cf2e8b07a54f48b052fa4d007a86a4135dca3aa2f590d7252bc596108068d953cce2e0 0x15194e1e86eabca8eae95c21cf9ae4e024b9f1efc158c4b906628b57da02758a9047386bbd4 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x3036a445655d973d73875070d139d41f18dd3b175a99897e9d20d83704581f5f7d37f313af793a5 :=
      ProjectiveCert.byCurve _ 0x645f46699d5412786bb6b8e10f1486c0d6cc363cbb8ff860b650a2bf0c1f89d3215c0b9f0c9148 0x14fec03625c57561240fe8d271cf964774ccc0fb7be9bfe0a397c383ba4ccb29d1ae141e9ac9877
        0xe3f2a6ee7faa0b12f2f09f177a2ad9a6ba6d9e3dc8d26a0798f03cfa07df7e60f5915710ef6664 0xcba36e03a2f278f51c21fcf09b7bac5ff06beeea02a94ac31fffb890a615f1047e338825771c98 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x5b53f5172ee86fad5a41fee1e954be585c5e72938d11952ef5dbc6e8df9cd20fea3483d7b369219ce9219717 :=
      ProjectiveCert.byCurve _ 0x5b53f5172ee86fad5a41fee1e954be585c5e72938d11952ef5dbc6e8df9cd20fea3483d7b369219c1f019717 0x3460aed320205191e32853ae0dd8b5180dcfaf985678b11bb35f386339ee88b14e672fb79562475da6642cd8
        0xf46a2406b7d148ce07bce042827c8bd97180eac192c43a24ac7335f3f80cd06f9cf2bfe14ad8162b2807e93 0x250d670a5af1133a8e2fb3a02373223e86442707b71e886e3fc3906422126bf16fd83a6829ba8d624a67e829 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x3940b82ad64515135736de0f543ab870135d03b41d8c10d3ada35caf2e21689cdd68764d76dacb31b5e04868039f8a3 :=
      ProjectiveCert.byCurve _ 0x3940b82ad64515135736de0f543ab870135d03b41d8c10d3ada35caf2e21689cdd68764d76dacb31b5e04867d259500 0x38679688fda49d360774d89fe8e29e7ab3c3bf761c42d354b8282d7bb5566d895460b29c851493509622d150c31e9f4
        0x168808ceaa7999362b4d6524f743f55e67fa565a57096240597733ecc3ead886a3546489e0384c12a399fe00e804335 0x1a9a29c2345954926a0d1220ab2a976104c530d762b10ac4be18c7dae3a4b86522241dacd2fc06d7d1543757556d0d0 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x23b07be7a6aff758d1cf642f7bc26c471ecdbebc146b41ccf8e98d8f8d51c5f433c2aafd6b7aa6cbd9dd983fde6517ddbe400ab9e34c1 :=
      ProjectiveCert.byCurve _ 0xa659e09da17aa99b274b81dfe0ce137934ba8e072393289098342d63fa8175ea04b2f995cf46e07560a416419818bf5d5b214faf5c34 0x18e5c271363d25e03034c0e0c6eacc6fc5faa174efeb84af55810415fba0030ed7d85a544b32f6d5ec04d29792c214da57510a0394bcd
        0xe64bbd8e8dbaec0f4a5677a10363c59e9943da63e9f9d2bf818f62bd0d033f72c27e5b59d3c5d92676a80da1576d19417d195a53e7d4 0x1745a5f9d7f10b5edc0444ca42d358bbdafdf9d7e174512ff90b38562b5fb9538359a7a4b73dc9ba48927829491c4ed43317173c6fe7f _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x1887f04a6b8c772d66c662c6bb3ad4d8aa663f17dab0f10c591ed83327f435aabb1c2e0975cc292417d22dd68802e74a100a36abb1829d4169 :=
      ProjectiveCert.byCurve _ 0x8289cf55c50756ae9b3c79f9b766d23a2fe7ef8766bd3808f81b7e32c476e8351eb18bb927d2e6a8a5ee437e2fd3f3c78e64bdec61feee2a2 0x53573abee0bad4e8ac8266ecadb95c643d90dccf2fe5f7545c784ad669bf28e325e4d32b55b2c083d9db32a103d6a43671ec21b633788baa2
        0xf0814f97c2802087f0aa6d99e182681b04f783805715e0a5f9540eef7043c2e5ad0ff1e3e0922b56cb423cc024fa38637889e0325eeb08849 0x87b077c699c5edf011bf456c98544a4f27b3050dc1a734bae32efe36246512795ccc24798b448634e43e27deb19ac20c524b8e2f502356354 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x4997d0df42a565883453285431b07e89ff32bd479012d3250b5c8899686d5db8c2e345ec88df58a8ebadfadfa46a52d24732e983efda9e85e1 :=
      ProjectiveCert.byCurve _ 0 0x1bbde1d647026f22edce7dbfd9a4788d1a8dbc5bff03f83b41915281f55615bf387bc9bb56331ad1454f7d1129a5ce9f5deecdd5513f30fa2d
        0x1f9de87074605dc27a800d2b3c865a0de8207e66ac338e07e46bc4af93312ea6c75d445393ada9d099ea45239d0c06aac816e5597be42e1aaf 0x1aa3271096114fb28910b36aafd16cb084948fe190bf9495e326defd9801dba291c113e8d577bcb811e860de45e274e65189e9bcc35608e6b _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x932fa1be854acb1068a650a86360fd13fe657a8f2025a64a16b91132e66db59f8d78a14ca9dc862c7804fdf80f941d28162d0a3011fc4b9d75 :=
      ProjectiveCert.byCurve _ 0x48ef655924a9613c3b17575d1b82f823766f2e5cf5c468712bc1f00f7c7bd12b3f1c556a0cddfc8946304e0ccf7b6fdfd462c3b58a3e4ae1dd 0x246223997fd0678a918faabeb6e85218ea1cdba5f47dc115563adb265dce64b67f491e00e9e68d07087885b080ec32869454e6399180426f04
        0x192b37f10bbd8b9398bf9dbee6e8a457d3b2f496a6d1d4bddff4cfb5af393dffc89b88fc702bcbd3bdf3e35c18400cdaa29cdfced5ced0d216 0x809f92a52d22709b5d42925591697bd7dc67e782958d56d3dbfb48ea0bf13c8279e18e54029ce3c3ab8fd1fd3f8df1d605ba7891700ccb6e8f _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x710a4bdf845c690166047d5219cbcb55750fbcdbac9a935b7dc3b6e4b9509765bac0e2e2df7186ab88e88553bd778c0b51c9eea26ab2a7ae2f656cc5a7b5 :=
      ProjectiveCert.byCurve _ 1 0x13c79e75fed4ec06b7fbb7fcb6d0df15edeff5721eacb167a08c4d0c98ef784ad1b93e7fff04d3f60fdb0c33bec161794a4f5512db6c5a3e5695934951d0
        0x5ab2e007a47c72aee01d7eee55545889c527e0aa66f6f04c4cb56514afd697a7078811454ec94297502bd68d216f303a9f15f047910a46837277644cd13a 0x54c7b8e7a3454ec10c835dfd9358d88017cbcda4c173ee849e52c92b8afc718c4c10aa2a27952500a6ae63fece19a9087d5772f9d005fdc2a38c11943dc8 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x5d4ccbaa87cf0ca6f8f5fc2871ab851536db6363bc130259b56036577464539121a21a8968b5ce8aaf35a53ceb2f8e931e8908dfddbeff9b5446ff617e46a9867a03 :=
      byOrder _ 0x98f715e014a1ddac82b4adb67920d86eb8ae5107671c90459114a098728616352010aa5ff54664029d2fe939b3fe15675988a9ba4a74005ccd2c68e6b74495557c3 [(0x710a4bdf845c690166047d5219cbcb55750fbcdbac9a935b7dc3b6e4b9509765bac0e2e2df7186ab88e88553bd778c0b51c9eea26ab2a7ae2f656cc5a7b5, 1)] (by decide +kernel) ⟨cert19, trivial⟩
    exact witnessOfData _ 401 0xb5511b18b29766e58979027e950f44cc3f309081b562ad2458542efb2b086ccade6da8342386b99852096fd38849d6c2766a6d48164e8b7b5be34d92f647d0b5b8cd2b82 127361 0x5d4ccbaa87cf0ca6f8f5fc2871ab851536db6363bc130259b56036577464539121a21a8968b5ce8aaf35a53ceb2f8e931e8908dfddbeff9b5446ff617e46a9867a03
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert20 (by decide +kernel)
  · have cert0 : Nat.Prime 11971 :=
      by norm_num1
    have cert1 : Nat.Prime 421 :=
      by norm_num1
    have cert2 : Nat.Prime 0xff55f10f :=
      byOrder _ 0xb5f8fab6 [(11971, 1), (421, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x9eb6eb0c29897 :=
      byOrder _ 0x324ccd0ccd73c [(0xff55f10f, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 331 :=
      by norm_num1
    have cert5 : Nat.Prime 293 :=
      by norm_num1
    have cert6 : Nat.Prime 0x36ea8285 :=
      byOrder _ 0x2271abcd [(331, 1), (293, 1)] (by decide +kernel) ⟨cert4, cert5, trivial⟩
    have cert7 : Nat.Prime 0xb85cab445280663ec0afc315455f09bb9 :=
      byOrder _ 0xa33718d90a14dfa756f4cebd701f51107 [(0x9eb6eb0c29897, 1), (0x36ea8285, 1)] (by decide +kernel) ⟨cert3, cert6, trivial⟩
    have cert8 : Nat.Prime 0x6668c6ec210dda1f956d38d796b3dc88dbec65fdfb9 :=
      ProjectiveCert.byCurve _ 1 0x469f469c3e5e022a5a6aa5cbb86e69d116517bd3ad6
        0x3959fa4e0c1eb39ecb4059527993f9406fcc24a6528 0x4cce953118ca6397b011eaa1b106e566a4f14c7e7cb _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x68b66e357ca42be17f4797b557e54e597e038142262f935 :=
      ProjectiveCert.byCurve _ 0x12ca04c9d6c522de4070dc3eb965c96f3324d98ff659d28 0x23babec2f9b9ccec7cf55d6302f90d0b1ddf466f9694c02
        0x259593bee7647f0393d47defaf7c46da7553402a3c7c0c3 0x4b2813275b148b7901c370fae59725bccc93663fd9674a _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0xe4f817e8e063d658734483c0e89556b8121565ff9e19c309f611a5d :=
      ProjectiveCert.byCurve _ 0x9a2febc879a4363966ea15f86e60e73579a3b1a4cbcee6e539016c2 0x9fb0145f493270a7cfa1da1a71d46169549ba8471fdcafc4129de58
        0x344aee9585e490323f1b683c4af701daecd415a3eb60d5cf58d30dc 0x990806e68e9af8ba935cc75e8fe2e52967739f6902009b3e49492df _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x1e735405af3cf22e35f86f0221b1c043d145735aa55c39996f854b3e0a6365 :=
      ProjectiveCert.byCurve _ 0x1e735405af3cf22e35f86f0221b1c043d145735aa55c39996f854b3e0a6364 0xdef70a54da1deb9f72fb6be12250466162681f35d6cd83166dcf3dd761c91
        0x112caa869ca3c9b4853a25f814c17ebefc8798f3a2eeecb01e640cc86cbdd2 0x79cd5016bcf3c8b8d7e1bc0886c7010f4515cd6a9570e665be152cf8298d9 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x305403ff226acc4e048bece1dde495d4ef8eb8767f85b7ee1659057756e6a1ff54b674e15de7 :=
      ProjectiveCert.byCurve _ 0 0x6d513de4aabd243486b9140ec20559b207961e008b93c466dabb78ff1154630d1002183b6a4
        0x1665d1e9980acf0fa2f410815a1324c3ade1a5d3b6cd3a40f4bba2f6eb996bdc0eb700013966 0x190f1e844abc1e157d9de31fc863900f98a8d16cd9d38ec74df5453465f2d8bd485e9b6b6019 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0xf0cb6d4f5475f15f77e540ad825f907ad8609a430bf09e39d24ff256a2f1c82556d66c408ce9daa0f8acb3 :=
      ProjectiveCert.byCurve _ 0 0x2c916a35cb1c96054f88963536cfbf3ac11dba3780fddc38b34ff1cc822ce35e8aa67227f91e4110386e73
        0x91d819fcfc591724d5c0e84c30fa5cc33d3f5049ac84afb4936cb1a298fb4752d49ce2f00b56550e57d1fb 0x11d62e05e054969ec682c26baad7abe32c78eefb7c24c9599dcd087831fef26194a7963dab9f8b743858a5 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0xce8578f059e067d471448f48d021165a5c345a4e20ed857e7f0afe8f0003c68f4b6905570720b313a89febd85 :=
      ProjectiveCert.byCurve _ 0 0x960b61c6fe32f3a4a6d97e4adc64047fbb35df74554a11bb274fd75aae26fc05bb67608d06f2e54185220d5f2
        0x44eec29d3d759aad79fa4171cdedf72f4d0d1f50338d7f4b658cb9250ee5db8aa7f6f8e5d54752ba652b664de 0xa19f5db818ce5b2577bfe50edb456e51bd8d896f16be71f09925628311a575dea783b0028a22329db2187114c _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x3971928b5473c1c950705a9db7fa10046ab104d546bb28f6d78d4f50a8281a21d67c635ca0012471cf11a9e5ffd1dd :=
      ProjectiveCert.byCurve _ 0x137af7f88d14547ddab9d1338151672215d29bef906b26647843240abe063d71306bfd4f51340cb5172c129d853c7e 0x29b0bec97a756fb9c1d231d2b89264821ba53b1d87753bba9493af01f769f90deb3337a2dc0e92842729b8c8b80b2e
        0xc889f007a231eb4d68d161b882023613df73925e0ce738f4356c8d3c1a1ed157139b25c9300ec9e391e77257bf537 0x2fbf0febd4e2db7a9236f5f49f1924c5c32ab8fd9612bca2bdcb5c149187006f5b42261b33bc42681cea425cac3f6a _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x1c892544d10c66a400f2a720b50f636eccaec67b513c5b6302ec4fc4ef051856c71c92d4e4ae06657b01d2e2dd00dab6d89d :=
      ProjectiveCert.byCurve _ 0 0x65d829811035b5892c32d55990dd8f24d747e99320ec619e275ed238085f143e5cabafba6ed6a760cd2f46d373d163b8cc2
        0x54eb848363c3946ba31a132588f52c7a884e71d571c23e3c3bbd0f1e6daad086bf064212da2835c762fb486ab05da3b793c 0xa919c06865071dded635a57f7351b5871bbfda8eeae0ee24cef39fd1627d02023d1b1a42ec531c6c5430bbc51da63f7de73 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x127c9545f21231aab5a13367bf6c6521b2d82613b9e3c31047d051aadd14726343a8cc6648d1004eb9da8615d3538efa6b7d91ef :=
      ProjectiveCert.byCurve _ 0 0xbc72958cb707fd720441f88638f593e5f07b1a17b0b61db0ba0562aeada34fef699de5c8fd1589dd51e387f7f388083a0819984
        0x4bc94af91a833136c5b3592bff2cfd1b28ae12043a0d1c335f20b4cb584828d1f03ef866ac993061f6b51dc53073bd4e5143fe7 0xc765539e9fb6321d3ff941212b00bc36f3519917a3c57b582077de2e25ccaed946dbc23b240c1c4b8fe1eef6556b49cd419af02 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x1c0127842032ea8de2325d5e36fdf363c1e8e5ce92c82bb0553f1c41f304ffb82cba36d480935c58351122320e3d82429a9ceb4ab167578532a67 :=
      ProjectiveCert.byCurve _ 0xe5babe5198ad76f70886ecb6eec799510cca57a82a84ab0090d4c3a2f5090a9c2f5d8f3ba9bcfea6b1cb50212f1e9b82fc9ced3cfa1b6700de46 0xf0d406e23c88ed271ab555808781c9dad5053d3fd34d0479580634bde1db6929bccd84b53470892a1ee44306f573fb9c4502bdb15e827b23499b
        0x155d610dc52d34e12518cc0ff3a1fe8531fa71e40fd74b1a05d679df3cf137d7d4b03099ed9fae85aede6810b09c6af740c613b0081a9b91f9f23 0x27319ba466c6f1028446b299e4f366bf47ef102c9977b6c0522bac30804e883a99131fbe2be152088997bdf7e2dba5d39e55631f7141bb9ec9b2 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x8949a8b8b9d99bdd8fe4e7b8df96f42e0b9cbe97b1934e2d71e863874e6079bfd133de4ff61529a35818bae1464ba3210c0e697bbae1c0a1c821a91 :=
      ProjectiveCert.byCurve _ 0x555238abcfed637b6b9d8cfef952c89156a9552794013c61c9c8c873127411bd39b02dd63f19979c115d9709edbbbdf525f89a7002482197ae08ab3 0x2169ac9f4b8d4ead6a09ac41bb9e6c1677053be30cf121c22d0201249193492d8202ec7cf2c4a1dba1254a6f034b37dbcf28b8192bea91d525cf214
        0x34c81a8a85d25665cab577e173d569c2687f64b281bc7a04c707c7ec74e1362702ce2f34154dd41858073f5574ca9215cd6b706054fd750de8a516 0x3d475de923ee1b74842368a2ba21789f6e9c98d927863a17b5a41c2dcb31640a42f09ea80ee2a893f54a3b91fe83fc4f63255da1d0e11434ed55537 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x4f870618a1ba91a2da05f391b866c68d54024b17914f48609c2a7ff08188074ca3eccc05c1659bfb5fedaaa1b0bf92db043f7dce306392882b244fab291e7b :=
      ProjectiveCert.byCurve _ 0x4f870618a1ba91a2da05f391b866c68d54024b17914f48609c2a7ff08188074ca3eccc05c1659bfb5fedaaa1b0bf92db043f7dce306392882b244fa2303e7b 0x1b39eb9da61d0d9bc9ba5c1e5dde144cd4e0d33f842fa610ff1d5c7bb52bc8bfff3c372e9279a4acf2a4afda47524eb69d3c34d5ac85860b63c345fa640f0a
        0x2148c9c649585415c25f0cfc9cc514d78cbf28096c3c849f87dbe9e4bfd004d74df3ac84075f71b6333f04656fe80084387845321bffb1f60536ec24be528a 0x495fffd65d22215998596c528898761c9f5571f75b67d4211dbe014c9780935ed68127c0be8026d6a157a567e3192c52add1c380cfb57e6ed7b9488d93334b _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x870c730d8efbcf774648881f583cca0e7ba344c335ce8977c90b5ca044e19ed3d2b7306ae612697c1da27268c1d13fdce35bae75ad6e6caae68f4f48391886f05c6e703 :=
      byOrder _ 0x5a52d5e6f0aeaf1992316a608615962e997415a4afb2db4d1c9bd5a71a6367bc036cc4a0df2efa9aab50f7e587eb9809cb0f7ca6f3073ad586e1411019b14725cd33ba1 [(0x4f870618a1ba91a2da05f391b866c68d54024b17914f48609c2a7ff08188074ca3eccc05c1659bfb5fedaaa1b0bf92db043f7dce306392882b244fab291e7b, 1)] (by decide +kernel) ⟨cert20, trivial⟩
    exact witnessOfData _ 409 0x121ae944a7553e364b8a254fc3c2564ea50f496df3acaa69f111e7f0f47c075d01d5d31bb4cc23e845b1113a8f4bdf81caf3008982ba37cd815ce26efcb78bc72543fca82b2 8786 0x870c730d8efbcf774648881f583cca0e7ba344c335ce8977c90b5ca044e19ed3d2b7306ae612697c1da27268c1d13fdce35bae75ad6e6caae68f4f48391886f05c6e703
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert21 (by decide +kernel)
  · have cert0 : Nat.Prime 13127 :=
      by norm_num1
    have cert1 : Nat.Prime 9792743 :=
      byOrder _ 6376067 [(13127, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 883 :=
      by norm_num1
    have cert3 : Nat.Prime 683 :=
      by norm_num1
    have cert4 : Nat.Prime 0x5f2b524e36f1fae93 :=
      byOrder _ 0x229d816a97f898c7 [(9792743, 1), (883, 1), (683, 1)] (by decide +kernel) ⟨cert1, cert2, cert3, trivial⟩
    have cert5 : Nat.Prime 0xb78ef8290f7889440f4aaa391cddd857 :=
      byOrder _ 0xae25f778ef01fbd878e68707401ce44e [(0x5f2b524e36f1fae93, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x17127a5f948969c4362ccb952f59158b73155d0f99 :=
      ProjectiveCert.byCurve _ 0 0x1239bdc5912eb7015481f755d96d68ae36e9c9eb41
        0xcb6b53b67bf8298ac9df73643ab2baad2a1f02b33 0x170f8a334deae2e95a2300657ab6b9f62f70c80a4f _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x6d708ecbf6fd1493a7d57bc51e4359aa9a933b9ab6ab90b1b :=
      ProjectiveCert.byCurve _ 0 0x2fd568b88c8ca3d26ec7901e1b7f80d9685d69b24b6e29287
        0x9187ac57654b5cea4c7d0b0ab6dee42083bc97c0e245d1b0 0x4dd4ac7c5ac3a6aa61f5a7e21ac2353c3e5c069beed03aaf6 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x5a283ad30d0f8b4487c2417f6a73196046b1a8e5c6ea2c00c67f5 :=
      ProjectiveCert.byCurve _ 0 0x5e1d234161d80f6e27bb89efbc611dc5238e64849d31224c761e
        0x1f1cdfe588ef02a4c74abb017e88953ee6290536bde8692a5c68f 0x3aff11aa7c3d71e8c121e78f695ff118465fa660371f1362e2263 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x5f516daafb7ef45fa76e2c3f934520c154532652ed1d7c22287f15b04019279 :=
      ProjectiveCert.byCurve _ 0x43126bf5f778808fb52afba5adb9dd46128ef9db2968f4fcf7122f05a88d7d2 0x5b210598ad5fdabb6e6b51b04e6a01b68e269efaee5afd4875df5e44b6ba5f
        0x31e14a51590840ba7d7f063ac64db1669f6d0d339f9ccbc999e53c60b482d6f 0x406d51d2fb9d9a53c101d509351107b22ecd51a040e8fb50520416998a2ff31 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x8074bccb6cee1754e8a379a1ad78292432821d232c488457e4a48cc9bf7b27477 :=
      ProjectiveCert.byCurve _ 0x8074bccb6cee1754e8a379a1ad78292432821d232c488457e4a48cc9b2d927477 0x28bd267e18e8b74f9294c3d040f7b3a5a23a8d9654682aef7e791d8e81215a515
        0x27c24a0749cbbb536618ca7cbf81ec82731b076ec126a064368b503e7e8bab0fa 0x830304636b8236f645bce347a2fe50a030c0088311a46543d6fa216d3333dd28 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x1a918d12a3d29e50c07a1c42a4e5c0e3dfe5aa6575e48f815f88fc5026dc5ebca0f5c7d :=
      ProjectiveCert.byCurve _ 0x1a918d12a3d29e50c07a1c42a4e5c0e3dfe5aa65736760ada15710167fb9a2c8d0f5c7d 0x5aff97658db38754475bd075ca4731b1ba72c9c4493d63e6d6f4fd7f9521c534c991c5
        0xd24e370e6e26aac53c35e3ab061f2096826742d5f3253597e2e25e3be3558fbe2a8470 0x189d666c930e5df73bd0c451067b615e8b1a4a637510bcaf3a69fd7099878de9c35287c _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x4fc44a1e5f6f660b6a1450d2af7c0d733782897bbcba53f39e8f72d8c89219633838fd4e91de286629ef80d1 :=
      ProjectiveCert.byCurve _ 0 0x4ea0d0e05f20e473f56bf95ca0f28938ddfca3c106b2c2e1febfd68052a1ed1f1f674a6ac785a8cdcdfe8a9a
        0x270dba0f23e49471068dbe7300bd1a4dc909b9267a775d3ebe0c5ec7a1034f1a9fde3141931005c0890c7af9 0xacc3405badf843ffa8f7007f0a431f2b5b9aa959f0c3f0025d7d8a63469f08e9e992bdc5fe9539c2891ad1c _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x2e1942794a0be7071b8745878485275abb2be2b55461fcf0fbfddf893bd9892eea0b74bd5c096eb7c0d2ac97438a619 :=
      ProjectiveCert.byCurve _ 0x208f2798d3f461fa7ffe828b101db9d8ac410e9dd2706765625a5ad931e165dcc39c5de3d426ecc64c3b94fb37f7a01 0x140d8ed65401e12306afcfe60e5948707eb734b6432c0dc71ecdb29098643b2c60bc7946b7414657426404f6821e97
        0x2852ff9612c1ccd08d094e9fd439bb3cea64cf026b24822e4ef65f181bc11a796a2accfb0298d4ca665a537d070cf50 0x209c0fcd316cc2f7117fc86286c094bdd458375522a2996f45c3711a3f9c8223bcb503fd71436c1b860d46340eb83ab _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x2cfee7c223265e200ffea8fda67977c9af7175e8bdbd24c3c131fe50163be91905818e34d3fa68dbcbf2a7134ab91ea31b :=
      ProjectiveCert.byCurve _ 0x1c90cb0a60b4e463237225c7c37c8aef4827b4d0b62e3c3ebe55f3f4752b211442d7ca60bea1987f18d3e92eefc6646f9f 0x2ce312d675118f96509137e71c63b2a2c6d1ca681151a48764a6f8765b52542767a9b59914d0d542f522ff4d0d7889daf4
        0x32a19d659cbc0b57c189b90438a94936473bd8320719be5dd08263399ec4bc034b2d460b74f76e5664234a948ee03f9ba 0xd0d65ce572c10f4fae543ff06acdae2999a74112e10ad3bb062ddcef4c3e5dd65b3a953d3a6b3574758f30708e32fcc35 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x29a7fc8eba8a8523aecec272d31e73e5b76c0a2877a81b0939910df875eadc38eb9c11b1ddfcde825f97a69f8297842b8b91 :=
      ProjectiveCert.byCurve _ 0x5ff81d475e9d546997bbb4bce783e9d908958a7cab44b800c0087d9abef6e6bda8e04cddcaac2b3e378052d39d30ca92a3 0x65f7ef2110f47d867dc0da9dcdd5d3751413d3274ead6d058df5af64576d7dc03f2ea06bc6a4d877ca71f773ffaa0b973c0
        0x119ba9fa913e01c2e07d909abaf693422c94f9908d9f23b146ce2454d155b5168f0ddc8de14ba3c4712f4a74dedcf680fd2f 0x1f481a013d753e0bbadff6157ca94619292d6e1836f33e75fbc2ef36348fc00c55431ed29e375317c97b983472a3c203dac5 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x4bd632c41c92517ec854eb4ba492462b3c9d576e00476da0db4294dcef65499cd3d17a7ba0f6240ab042cb5d9a8e03e521dc9b03b :=
      ProjectiveCert.byCurve _ 0x2e56f9a014ddde7d9a8c39beaa5255b2cd7ebdcfdf83cb2dc9740e6581ac0e1f30db27c81f7b0df464343f0d8af4ccc7fe01911fb 0x33ab213eb290e4ab5b48a5d1e51bb92b8449ed95d971cdcfadd95c2e8d6a32eec9f52d66ddb57d4654c672be27fd9c0646897a3c1
        0x26d7e0b440f22ce4d22e76767d2be7d5c4449ee7a557b26efb414762492336816df48cfec1edcd1091e514841a0508e0f782f698c 0x4a1acd21829bfdafd136cd4e47697e165600b877e993acae6115c138e0df89dbc54ae64c78d4a425b45e2dbc6f1cbd754a4733433 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x8d109a01cc19922511f9d1057bdb7235fce40829dc0cf154d5a9f60af497cea9c4973e7b8c697dc180ef419a1bf899c3ccdc7f4853732959bd70b2d :=
      ProjectiveCert.byCurve _ 0x8d109a01cc19922511f9d1057bdb7235fce40829dc0cf154d5a9f60af497cea9c4973e7b8c697dc180ef419a1bf899c3ccdc7f485373294d1b70b2d 0x741c98ffc2210e89cbcda2cb843d5f62f5a77009991aab0bcea3443de2f796a2efb63f94fcc4182797d4c5f69f4ae0a4a843db006c3fcd34fbd8f8f
        0x4ab8a7ebb7e02e3f8051a5890f8fbc60083107afa67356977c3bd0500fc4f784e247f6760967dcd88d6bb4d34760aaa54192d206a77e858b2ea3c01 0x5db224435ee29246d86bf4c0ae0a318e1ad4c3cb4e02fff5ca8c0270982561bacfd2deab921ec70fa10c5535ce8c6408f61ff7eaa560ada895768f2 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x6dd81547bbe67fc292b43b4d92a169cb1d9cfea382e96bad0a57d0de094beb1e918eac264c68995e1603be5cbd09c60bfcca8869e3097c03c461a4e7240916c471 :=
      ProjectiveCert.byCurve _ 0 0xc0922ec11d4d482cf63beaee8aa88af59b7b94a759cc3e7c3833b5f3b2ea1c7846012fb186b4223ed1e0a59da5d530f67cf37d3f82ec22d950175898c5dae7b41
        0x57ca8f0d47eab494afdcdabc789f764285580195ba7a37e1c63b4cb5a77a03d08b7cf2d0d0a80f57f78507eed04ef4fe310ebc447d3fedbaff57e2f55e923dd938 0xadce4f8a9c942adce7005afa576f901414a3d2e7523aacad0ee2a6320f3224e7bb7a0f8ef3f1d29668e20209403338cc2cbfc4e97dd5cc17ed2b95222bf29cf5a _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x2344ea18366ab8d6a25b1c6fec2be29c68e7b43b42163a407df082fe5747a17a4e9aae96d0ce6b6e277e865908f94de522092168dbbc2ef1dfd9cba85060acc296a2dee31 :=
      byOrder _ 0xaf74a610047fce928f7b58dc82b8b444b88828478250c1347a1af6fb4ea8893e38d44b1c6dde122b947ce97f7df3f4dab36653dcb4a2ab260b09ea93c8c7e9b2a1ee8524 [(0x6dd81547bbe67fc292b43b4d92a169cb1d9cfea382e96bad0a57d0de094beb1e918eac264c68995e1603be5cbd09c60bfcca8869e3097c03c461a4e7240916c471, 1)] (by decide +kernel) ⟨cert18, trivial⟩
    exact witnessOfData _ 419 0x1da20bcb5de084d2dda31b118d671342b828052ef5d39aeb65904e9f6027000d3a00f88658ea1ec52a10cf32d8892ed16f2bb9e110f6c9555abb069ba7a069c6f1fe46873e956 55063 0x2344ea18366ab8d6a25b1c6fec2be29c68e7b43b42163a407df082fe5747a17a4e9aae96d0ce6b6e277e865908f94de522092168dbbc2ef1dfd9cba85060acc296a2dee31
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert19 (by decide +kernel)
  · have cert0 : Nat.Prime 20407 :=
      by norm_num1
    have cert1 : Nat.Prime 1231 :=
      by norm_num1
    have cert2 : Nat.Prime 0x16d592d55 :=
      byOrder _ 0x13f88222c [(20407, 1), (1231, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 631 :=
      by norm_num1
    have cert4 : Nat.Prime 277 :=
      by norm_num1
    have cert5 : Nat.Prime 0xd0076b :=
      byOrder _ 0xa81c72 [(631, 1), (277, 1)] (by decide +kernel) ⟨cert3, cert4, trivial⟩
    have cert6 : Nat.Prime 0x37a33a45add770bdb7b635af1 :=
      byOrder _ 0x1c46391ad47411a75064520ae [(0x16d592d55, 1), (0xd0076b, 1)] (by decide +kernel) ⟨cert2, cert5, trivial⟩
    have cert7 : Nat.Prime 0x18982d80512a9e1c3d37919714c8b :=
      byOrder _ 0x183c72ea9ab500ab085d97b9fdcce [(0x37a33a45add770bdb7b635af1, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x1b9527a0ea60b105861ca09fe68ef3d14631 :=
      byOrder _ 0x1a0fb59a685983fbc93c50adc63e2ba613bf [(0x18982d80512a9e1c3d37919714c8b, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x10649e926aca10274a0fa58af2814cb4c22bf8d37fb :=
      ProjectiveCert.byCurve _ 0x10649e926aca10274a0fa58af2814cb4c21f56d37fb 0x4874e2106b0d93422c0638e2f3459bdb749a551800
        0x2983c878dc8c4e857180330f57e452db3bfbc15532 0xbb96a7ce3a3574f6b746f6a452d80dd772a2779b10 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0xa31060367eafa35e50fa53b6b1ce32cca0cc6d2c32472941 :=
      ProjectiveCert.byCurve _ 0xa2901951fb826f1d91b0dc8b38cff82de83f57654da2efda 0x229a08b7822a1ca4591e2f22528526534d21f34f583b62f6
        0x1660ae08440e5d94a7a910be5543127c6deb166246588bc7 0x565f8ad477bb59d30b94efd8d6063f3849d2a172af035478 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x16ee4d87a9d0b2f9436333c5ae14cc8611da02d6ede160b1d3 :=
      ProjectiveCert.byCurve _ 0 0x5a9342e86a0b9e82dd6843112bf33f935ff29957039bba628
        0x14e9fb09f33dcf742483f15e54fabd645b65a918bbc461a541 0x10fc5f5b0287a1047dc4be0db05b422a6c09c936e918b96747 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x14e06d24bf6145669262348d860982c7e31c25317c98c030fc4fceb13 :=
      ProjectiveCert.byCurve _ 0 0x1470b73a8cae42f1a0d3984d1b4c95704a525e06b7795e24ea0b156fe
        0x5c22df92d5538bafcbc4205216d7c893fc1c3e0c7211998af593151d 0xad32f1c8928f494000cfece1f93275e29e8aafd371fcbf37958c9fd1 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x2d72aec94c5c62409393884d36eaf7eb881db8d44d07f3841dce00830bd2ebbd74e95e9f :=
      ProjectiveCert.byCurve _ 0 0xa378bd973788b8e8b0de86fbabca5a6c134d98c04ec1a087e2967eb569cc783a48e5944
        0x33202edae956ac0d02e6f6ad4f13014f9428f0a29ef24ab1c13590c8741865678cc0ee6 0x8d1878794055ecaa073417cd9dc9c118fb3898b4a361b6c1cde296ca31efb0d8be77446 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x691934318095a33555452b328eff5d50aac50c17b942c5d26d83bccd1bcd94557c437acb1 :=
      ProjectiveCert.byCurve _ 0 0x2597b54f050dee5b0c962459ba5cf545f134dc8895c1a83de1c79c0b6796112c55f06ef00
        0x4322e1dde2be697932b88ff8587cf5ba42a58f9c32c70a84631589073662cda519f8d017b 0x5755f0a360c2f313dc1c47b4da83d6752140134706181877cd6d5bcd39421e77239cae947 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0xf5f50a0dd1adfb3c76224c36dfc5e3eb752bdbd54ab3e8c35fc651339efe9ffa205c2e70f732aa3f38b :=
      ProjectiveCert.byCurve _ 0 0xf3af92d87e1a27af8464c8f82c6de35abfcf64b83f2a694f0805e903f9d7f794675807185fa95420f17
        0xccdd35e2a65082acc6723d161eaf135852ca26d538a8c9819bfed7a50675540329fdc4d96cc437360d9 0xe7b5b12e29ca209412e1661f956656aa48c2849bbf5b5d09d90fa70b934434268d317a1981ea253e6fe _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x7b2e3f7e4c9d77a55b185d0ac6539642205e2183e04b7d0807ee1722b25d40265e614c3eb4f8bf334858fd8a3e3817 :=
      ProjectiveCert.byCurve _ 0x7b2e3f7e4c9d77a55b185d0ac6539642205e2183e04b7d0807ee1722b25d40265e614c3eb4f8bf334856d9b8de3817 0x3f1ff3d102cd5bca09dac39dad5fd9cdd2a3fc53d0e18409de25b903bb8ca9e9fbde3a17fbde2f709b6e6dd96fd127
        0x5b96015ade5dba2291c283829bdb06e4ca8751bbe4de6a4214cb25ca89554adb74b51d88606543daac43940d14fdd5 0x4e30cb9d249c4a9953f139333e5a422f5729283cee326be72f58b8868a9de02bf47eaa4bc1ec343fa19d56f48549af _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x454a03b70b18934d033db4560f8f04853234f2da2e2a7653f223753479e698e610a7744ba3909bed4009425d915d725d :=
      ProjectiveCert.byCurve _ 0 0x4258c5c68173d6c263db61d54e7bc1c07f206bcd819c119580e7c9e8a2bb2e54a899a4248f7fc428658ca8e9d411cbae
        0x98dbbea16a9ba1f4125eeb2ad9ceeecb933246def853088d8c654b10527e0e68266f9a14c78f7a5b5caf4beb8e971e3 0xcd4d147d2a5bc768ed289b11f535fa6e35f237dbcb287b0bb100c39200e423d914e6ade998c8ea731c8d366a9244496 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x125201db75bf0f726ccb609e813d2081f7b65ff61014da29502c361dcdaad36d6263318d6db4e9fac89c667eb129a6d661d :=
      ProjectiveCert.byCurve _ 0 0x7e3ba1bc6ec7598d8bd8917ab0523210abb97fc1182b7c271ad3e4491d591af3579a80fde4358d9dcdd209dfd06a97a05b
        0x77b44be9296603a8860f173204ea5a05312fd44337435128481b747c1986a3647de7743f8475b7be520cd543e36cd82e61 0xde1b9d4c30eb8de3cc5721403ff42eef6a45c59b7fc2b047cba94c8c898a755ffe13ba7ce20aaaeaf4d01d6fe2980e4c81 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x70ee1c5974625215dc9dc0699213c48ce271aade1c1fdbd88adfc58d2df01d703665460d42a177a772888208bfd16cfa6a76de829629 :=
      ProjectiveCert.byCurve _ 0 0x2efd2433f76723167618314297753d2378bfdfc5c5fdbcef35fe869bbf981847e0f8c5a1983242874af50cfb8a33d892473c42d4894e
        0x1b02f8cdf64010a9df437546d59a41a19eb2ab6073ad0075fd2c0425f301bded177d1e2d83fbdf1c45347df6a4c8ed8481d2e4b17803 0x65f3246f10c584e1cf35ed9758f776b0919cb0b8d10fc6ba717dd30374567f3709b6123823673065d174dfab07175aba7dc3e6a49025 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0xc1e7d88d58e61211a99e9db144e2112c27904bf2ff2a73ebfff3d9a418faaf701932bed885a24c5bb155941fd7e6479106456cf0313d493 :=
      ProjectiveCert.byCurve _ 0x393f3b6a0e5c7360425ca01affcacf4472745a7274048aebe638a332879f8b2c997bd9c88274b61e8b9af927821a88b36744c0a7e0ca586 0x6c4a94946ee8c9902ed1a7d1d23f7c6567818da8f390c63fdada7eb88168d809dca7977f66c0839f3bb5a3c2c96d6657dc6cc9bf7b9185b
        0x924994734641297f3f1a28755cbe9f7869b74555429e4fc71731a171d56179b61efc3a71d2c197d42a8643078af879402dbcc81c8c6dcf7 0x677fbe756758d9d87a882c9922a25d6e0514986e9e6536189de467be492a7d9817c05fe57a7a4cf9dc8484a5adec5152ec81cca2cbbc21f _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x36b459ab3312c5d4aaa7e96b2a33dbff94833a62c7cac7f6d715e2021a9f557af8400eb673976f53c87eec1b40c0fa9fec5ea2132f53e0c8073c2f :=
      ProjectiveCert.byCurve _ 0x13698b47380ff4e9b95758192b530371306f8c2fdf2cd11178da9a29484f8c9225a7f505a2768ba5d0d4c687a7ccc28853b6ac7844c287bc0c8c0e 0x28c9c2185d7d062e6b4a502ad7713883d66efe3049c04aae18461dde40f2a00dd42877a0d206da487725c5d7a555a61503a916a266ba46a6aa45b6
        0x1550c2dad6e9b24a6f4926e028150dc916c4e6a110ecb0878445379ab3cc73723ac7c6d469cf860668ffb75e3e8ce576545a5b996dd44b0a2d9d3f 0x2c30efe024eaa945452a7179cb3a04a1e18b2edd5ed7bbf24b203ebed6b3e78b6bd037376a3cc886659a3e4a286f044acb6a758051b8858c6c15fd _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x81b8e2db458c4df1898f4cf5c0b33a39dc1cc041721c36f6b17132f0b3bfe1dbd8d8c13d82692e487f472812b0a9ae3a94ab690a3a2453b1a59c63a01ca15 :=
      ProjectiveCert.byCurve _ 0x112882b373664c07bce49d66067fbcaa2090293f4cb75d34291d2b948fb54384c65980c4190b65951bee1595e74648da17de4ef132b78ff54d06cdc911ba2 0xe9b9985d58a054a036bb38f4ba0d64b753ed8c568cc822df6bff7f6f940f97e58eb2ba983ad04b56ba334b3c15759ef1bd039733d49bd60be8cbd4db1dfc
        0x43069bc770d15239bf0d4bdb079feb3ad3beaef13420d7d30ef6296ca2bf204789a8d7d713235dc5e3019daa611872683da8b6b9f0c76f175e3d34f9a568 0x788cea46f0c241c87b5c96536a004fe10e4d551d3028872f937025fd767602d75132142533bd6e98d9cebd85d3269f7333a073e6d4c956d7ee1dcbcd5a249 _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x18a25ae1d7b2de64c9f51965aaee531bd4f0fb6f6666b2eadf2ab69ca6dcce86139e70a22bc873970ecf1115e507af66bb085ea73017df08decf586c42db9ca1534c9569a6f :=
      byOrder _ 0xf2bdb936d501f7388b2df59cde41f6935452478dbd9f6ca3415b9f473a8449072d03fb9bd984920ef626b6d092a2b8c6b769bdea8f97f80bb6597e4da0d34444e20a5a0d2b [(0x81b8e2db458c4df1898f4cf5c0b33a39dc1cc041721c36f6b17132f0b3bfe1dbd8d8c13d82692e487f472812b0a9ae3a94ab690a3a2453b1a59c63a01ca15, 1)] (by decide +kernel) ⟨cert22, trivial⟩
    exact witnessOfData _ 421 0x30bb7d6571623a6ec67d3b83dd8a82acb8d9d0863a44fdc51e06514c19202315c06398b4f039049a3e2da4be9e1999fe6bd2e8af20e5d9195e3591ddfaaacdf42bf729fc69eba6e 129646 0x18a25ae1d7b2de64c9f51965aaee531bd4f0fb6f6666b2eadf2ab69ca6dcce86139e70a22bc873970ecf1115e507af66bb085ea73017df08decf586c42db9ca1534c9569a6f
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert23 (by decide +kernel)
  · have cert0 : Nat.Prime 887 :=
      by norm_num1
    have cert1 : Nat.Prime 53 :=
      by norm_num1
    have cert2 : Nat.Prime 0x18bf7781 :=
      byOrder _ 0xb8051b2 [(887, 1), (53, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x538633537 :=
      byOrder _ 0x4c09c5791 [(0x18bf7781, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x431b70ecfb3a6e4d :=
      byOrder _ 0x2e3a33086033b4b6 [(0x538633537, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0xb5f0c38d6a649395724a1331d :=
      byOrder _ 0xb05811d026909981d58d18a25 [(0x431b70ecfb3a6e4d, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x40676f9577ca82f562d6f972e6eebb31328d71 :=
      ProjectiveCert.byCurve _ 0 0x3615b8015b6ed1f0b72628135c0c536e30110e
        0x28fc2b64f7c0db4c7d6b255801a23abeee9234 0x182cf741789c74345279dd125f693d1f39fe28 _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x8a49a0c7445d7ef2dcbfe2efef271d607bd6b4d913d09d :=
      ProjectiveCert.byCurve _ 0 0x61c594d7664a77fdefa47494bf21eadda4756318fe2698
        0x3a79d1e32748f872cc50d5fecee6e66077d4257813b09d 0x1a3e8623e540074272671e4b72db09ebe5c964c7812f35 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x273b411b672b90fc07e7cd4813fb9fc167f5278108065240b06847 :=
      ProjectiveCert.byCurve _ 0 0x6687a15cdf3d86ae019a2bfa88c6a5bee10160e07de88bcc3a897
        0x21784b68529d0180c91627ae520b88a6691a5bafd13ebfadd71f27 0x14579d04ba3c8410e7a799d9859eea8a35e769d1209afb3dfca7d9 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x1611549f6a08818dc47263788b3d5304429e33962b20fc950d3171b :=
      ProjectiveCert.byCurve _ 0 0x15188713b7da02d717a9b16d2c6397135a2e958a0316ed336951aea
        0x13687c45f318f974d8f5089b0cef608fdfd79dad1805d4fcc65bfd4 0xf2f6a975975d1742041ed3b730c322ceeb5340d4634a95963c2150 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x7fe4d2cc2ef939cff512f685178c4960d868b2335f186f9cba67132e7f73 :=
      ProjectiveCert.byCurve _ 0x7fe4d2cc2ef939cff512f685178c4960d868b2335f186f9cba670a359f73 0x64bd9f5cdc677570581582d10542ea6720a84258f5a51854b12a6a24eea
        0x10a972e22c3d44566e020f97b358379eee1666654c56289093d2f0e51e33 0x5c9c43aba4426bd6298410f5d89d20e509457eadf8052273a130003c5192 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x28dbae82051022c83c66556de10f39a381ecce70ca27816a1e9c382e59215f09447063 :=
      ProjectiveCert.byCurve _ 0x99ad003ebc33eca238717127e8639a2f5d269e6c53195c6ee2dc3173feb8f2ecd5799 0x1760d536aadd68664f141d826efd39e6d1b18612b6a54e14ae2ba1967d183ee6abda5f
        0x4eeca5334bec3ab8ed935aa286fcb5cbc9bb163be265fa95dc51f42c23de3fd64b133 0x65307de29a93394e9a9b7733ae3cfb0907c4e283da3e18df0b0d7e8dcd908f6f79b61 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x1c0d23fa3328eebf7b4322d01647af08e8d61d240da88e811794689836273e22fcd03f0ce831b5f39 :=
      ProjectiveCert.byCurve _ 0x1c0d23fa3328eebf7b4322d01647af08e8d61d240da88e811794689836273e22fcd03f0ce8006fb96 0x1de1450e7cc1ee00f4bd39263d76e54788967918870e60bc9e2dfeed0b8f33078a99db3c4bdd5401
        0x257a114e886627970609110909f7069470fe3ca52d328953e8faeed8fc06277332d73f9dfd27187d 0xce362a959ba7e9618994d1770c2b7dd19d2a72e7b77c2b62ac50f6b37bf5e2d065189e2dcb0ccfb2 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x1e94cb6315c8243deda9148565b39fbad11b70055275c6b6b1f0f8b1663addbc1bdb4f02d1afa4f45a7b083f9 :=
      ProjectiveCert.byCurve _ 0x1e94cb6315c8243deda9148565b39fbad11b70055275c6b6b1f0f8b16638608d481d1d169808823866ab083f9 0x6e2a08d2b0f20dd93c64d44375ff14b99464d22002dc492ae90f00e7bd003aeda8e90eba60263f45d64947eb
        0x11b11cabf2e5cb6ef9ca60e2a3671cf04bf83912d10a0bc8ce95b056eb819020297aef5880321dc3ab181b92e 0x1c07553bc983ad45bc68b71b0e1ad9d870d9f7e37bc04030c37e2da5c1872b997892d8b907e652009492e76a3 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x6307d69fdd891d5c8a9c8773fa56ac3ff725d9c13c0761572cc1854591e6da2081e62400707f863bbb260d451bb :=
      ProjectiveCert.byCurve _ 0 0x2bca8d9d733402c9048119bbf8c1f8e1f39aa2ec5a4d6c81cb4b0ea58b72a4e7d2f01837180497abb5c89445712
        0x2d8aa84be1a91b00d6231097721bd11cfbf75fc8947f40a47c7ec1820e9b05d29f518fc48b1f0bb412146f0c3d2 0x5ee7d1ef5d8fa69c3d430479fb3f0512d12181c0ec5477bfbc3a2c04c1fa5f6cd766d1b7a0072c1ac8a7bd5316e _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x13b0935ef97e3b2246051fa032476147916d08f019fa6378791751735b7ae301cc46ebdb99a019aa517cdb495eb9d972a9c7 :=
      ProjectiveCert.byCurve _ 0 0x6123a9b2dd7d37b906ad9f5e1421f8989d0d22baa1e5c2eef2d111e7496ef60cf14d552cb93e8d0f778d436031964881be2
        0x2f77c1a6bdb8261681ac0cc1724eb938ea3d49fa26f106e1c2b0ad27e8b430027adaeb2b6cdc9ec6c0f60950d4e52643e26 0x41bb8963647646351fcc557c85f29e6c6da0dfc7735ac591558129a8fca8b9929818e2a77810f6c15a0dd5d39ad25782614 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0xf43a7bfa456cba6be2eb07ad005e2086e700580dce07205d05d9f50cf0ef231704deda050ab1d8811167345e411022626261f0cf9dc34455181 :=
      ProjectiveCert.byCurve _ 0 0x3e20026a0117eaef82c41a1e71a9b07b0871db379ef72b26d344423e8e4f06da5f3b27694ace653b0c865f47f8642dcf55d99fed042c05ca8b5
        0x1ad5df4a06be3d336471aa968d56bb8bd5018dc868de644eaf628e892c9ad2115a196d5ae4f347799cc860409b13a77d529dab900c41df38aa 0xaa7428475783e1873a6bc0a22ac389c6e78cdce67c83e7928d6ae628b916841099f603ed2d9cc993847262492c8fbef7c708cdd90255a8a998f _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xf43a7bfa456cba6be2eb07ad005e2086e700580dce07205d05d9f50cf1352eda9c20ade58248eb35d7a5e83f2b7f3e3ffc2f98d2f8b4c49fe5ae1 :=
      ProjectiveCert.byCurve _ 0xf43a7bfa456cba6be2eb07ad005e2086e700580dce07205d05d9f50cf1352eda9c20ade58248eb35d7a5e83f2b7f3e3ffc2f98d2f8b4c41057ae1 0xd4064a9e1ab673ad43492b4b5a8bf28935b6d7b834b7225a6bd8d6f789fdd21f1a7e76eecccf72dcee4fd13e74aff62be1aa94d6b6757203c9d22
        0x2474b0e786f1deecbc625fee6f34dabb6e1087f566ead5f46295492d4ae86cf2feec415d6acfcb78c3e27cb4e3ae1ab1df56122462aaf3a4f21b5 0xc75fd79029cb6a162d94725dc982344bd66d1fbb813fc569cee94ffe6fb284b69ea52151989631cc00db20ba7c46f8593d9849c469d3de2b0316 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x12ac46727cf45e2588b7784b78be9b0acd7004ff9c6bf2893e9c483b99992418ad134ad63eb1217b4c0543094fd06fb3d5c5b4d99d219a0844e00bc034c96100675cf :=
      ProjectiveCert.byCurve _ 0x12ac46727cf45e2588b7784b78be9b0acd7004ff9c6bf2893e9c483b99992418ad134ad63eb1217b4c0543094fd06fb3d5c5b4d99d219a0844e00bc034a723ea675cf 0x73c8305d2dfdaf48925c5c68e38808be0e929d4cd0fbdd265cd1754e964a8b5f15f253cbbf050ee97e8d6f4735aef66f91c469a8b34379eaeae14293a012c62f79be
        0x12a3a9909799fc899c39558d5f36e1b8284cecbbbdca4e4d6dedf3083bd8fe1f0a845a81cccbe25ecae869e0fbe45cfba61f522c6d8ddb836edd3735b1e4956eee939 0xae30189008a6a978ae6a798f69bc53ef063304cd5e09fc179ed4ad4da81df8c5c402564df9f1d3f00aca9c797959c0a0a472184db65313e68abb37800f2164e9dcdb _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x2bdc5bab58b5139fd0d964984dd33a60e7cadefb94538515639227edf88169271bc3361e405051d33abdf3a0825575ba43a14c2dc8925861dbc717a58e5b5875d6f5c1aa90fed :=
      byOrder _ 0x425262298b51a6875371b04aa9d4df539f983e7769eb7bd417cd297f354a338a71a717260aef5ca0dd0aedad72cc1910f850dbbd360299ccb8ccb08f9c170683ed6e31a1b8b [(0x12ac46727cf45e2588b7784b78be9b0acd7004ff9c6bf2893e9c483b99992418ad134ad63eb1217b4c0543094fd06fb3d5c5b4d99d219a0844e00bc034c96100675cf, 1)] (by decide +kernel) ⟨cert18, trivial⟩
    exact witnessOfData _ 431 0x520ba81dc9e46060802cd73301fc3200cb36b611fc1a273edd8ca2df1e4d1b119ee7ae18a06ffebfaeaed85cec2d1a43578815bed862f881b59c3094b90590be16051faff653bdf32 122591 0x2bdc5bab58b5139fd0d964984dd33a60e7cadefb94538515639227edf88169271bc3361e405051d33abdf3a0825575ba43a14c2dc8925861dbc717a58e5b5875d6f5c1aa90fed
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert19 (by decide +kernel)
  · have cert0 : Nat.Prime 1367 :=
      by norm_num1
    have cert1 : Nat.Prime 401 :=
      by norm_num1
    have cert2 : Nat.Prime 0x5af6643 :=
      byOrder _ 0x11ffbff [(1367, 1), (401, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0xd14b4a819445 :=
      byOrder _ 0x6dfe3095666d [(0x5af6643, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x21e02a24ff8707c931 :=
      byOrder _ 0x15e45b17b04d3799d2 [(0xd14b4a819445, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x8780a893fe1c1f24c5 :=
      byOrder _ 16 [(0x21e02a24ff8707c931, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x17aa5c9355af1b668c396ef571 :=
      byOrder _ 0x139e41c36ac1bb2dd73cb00126 [(0x8780a893fe1c1f24c5, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x6135a6ac75bfb686a7b2235b79fa6bd37cb9f :=
      ProjectiveCert.byCurve _ 0 0x1af020e9114ad2ab5cd1c61cd4daafdb1e6dd
        0x4a46305f7b9dcdfa42c508bba90beb15c1bf0 0x10a39e688f9ed8c034445caf6976e4cbb2c40 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0xa5afb39d434aedefc28a5dc228c1606b98720339318f :=
      ProjectiveCert.byCurve _ 0 0x1686949332c67c828009eeae9410a6e7c5febf604067
        0x4244c9b0480810a5539a6a89a654e968bb1902fb2146 0x8c27bffddf4ddaa0e6b5d31fb4ac037e361d67f3bd1b _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x6a247746a41fb2b16135587f710689e1774e26e2ff9b66af02f55 :=
      ProjectiveCert.byCurve _ 0 0x2f30ff3a48491bbc35bb9e3ae2e6d6f5b5f981b5c942588b520f
        0x4fbb001e65e7326ec8c07207b7cbbceaaa1fdf37c61f69da85d5e 0x6247b0cfa172aef017a32c04393ef171f335666067eeb46928aa4 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x7f49bb09b6d2034ab792f920d48de98d69861c282eb99c681110181 :=
      ProjectiveCert.byCurve _ 0 0x664bba334693ea027f5fdf4ac29391c0ed367c4cf19a72bedd1c1b6
        0x418ad41748e45b217026bc9006e6f75d7adb72807f470e587452bce 0x506f6d35b6729de7fef4524992ccf4fbca5b849b72d8c43cea0b146 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0xb8f723ca1da92cc892c19203b4de4de0a97bbbe912ab0f50a7de60ca7 :=
      ProjectiveCert.byCurve _ 0 0x30f16a266775a29422ce2435847693580ac5a7523a3f8e9c5607a3103
        0x2d2b97739185333bb3267c6181e59987731dfb257617063656ee2e143 0x7475ae3ce3449774ce2e069a099573678727fb0e0245c745bf07466c8 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0xd54df944e02e8d4619c5bc5bc83f71132f2e7c2e2090ca0e26be81bdaaf7b :=
      ProjectiveCert.byCurve _ 0 0x810bba2a8f93e2a2416189b11c1828a264e0ef8af1049b3737f4d11f5df62
        0x54e555ae6f9b1a96413051076b66d01a8b78de422963a3422576c3efda716 0x5e069c88abd42bfe7ad01dcef25d210e267c200779869ce378ee1bad2b9d6 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x35416169dc376785b8a47b6b80dd1308d78d2a4a83f78456e3760fac9f3d8c79c674885ba7 :=
      ProjectiveCert.byCurve _ 0x35416169dc376785b8a47b6b80dd1308d78d2a4a83f78456e3760fac9f3d8c79c5aa685ba7 0x266abcd374dea6e4d305824b52c98186d0bd92e631586d2590a25fc5a6e98210afe59ad539
        0x2a5f2ad23ef76eea2902542f18497dc86380c4892a460fac64b03bd8c5e263210853bf91f 0x725e74d04a16cab788a92676590fa2a5655fe9a9555cde239591b421b6ee2942fbbf75712 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x38e2da8207cede80827f1225912225790ddf36190ee4bbec875ab1b012094552b1eceaad3692a5 :=
      ProjectiveCert.byCurve _ 0x31463a3 0x2c7a40a7de391c9aebea09713f98713294b11827adabebf8d792e3d7eba0e4d441b7c4f45981ce
        0x1b03faf0c31758d6481affea55d2da934fc666d44cf55e39006fb2cc7384ec25c45f999158e30f 0x35f74fc4fa9ec5cf6ab4110050bd82cd372539cdf35b7a731674a72e9ba73f7c43861e89290acd _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x3ce2cddf2c5b6a258bac016c35568c1b90d8e7e63fb5f5e3a70c830ceec307c5f4a96ca4e60abe9d :=
      ProjectiveCert.byCurve _ 0xb0c5fec3a3f0e3b1985c839c5cd259bd4871da68090c972567b07f23bdaa12a91d3dd8c6e028bae 0x232455d888f0505d69c32d251797fd318e416e78e472d812ae5f962819c39d5bff69866c3bc75f23
        0x2e86679ebbef0563b718a3578a1b3ae300b0b345c27c0db32dcabe54f7ec7fefb5a67122bcbb6043 0x21347eeaa4bd78a18c3772c48c1e8f74bd8e3b5cbfff2d4e6925038306582c2d9ec9adb58e86023a _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x7bbbeae0c9e4c676cd184de42765223b051ccd45a859d4e6039372ff5bf876f1f1cd39a4945211e7489 :=
      ProjectiveCert.byCurve _ 0x209bd6436807deee5470088d63fe634833fe9196db0f3c8b0e11311f92a705936c0967e124ae1967595 0x55286ed5fe4c9ff32f5bdac6e018f9861aa0d54b13f0231f5f1d2d9b299afd49a1d76385cbbb2375286
        0x6bed2368833478e8297ce3e11ede6576ad2c7aefe5e37e8265b55ae35bd1dc2e0d5867bc7da0b49727d 0x64f3e5b9716d8c94aeee3c8e768b727e50d53e59f5072ecf4632e28769a41a9a505c4533b86913c74cc _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x3a9bc8e3124dbf1750e4945d50f211370c0b36b85f5ae68d45e315f99c9e2805fdf2eef76fe9fe663281f6172f4f :=
      ProjectiveCert.byCurve _ 0x3a9bc8e3124dbf1750e4945d50f211370c0b36b85f5ae68d45e315f99c9e2805fdf2eef76fe9fe6632812bf72f4f 0x860ae9b12c519f5fd1174026634f4ef358a19ee4750e05f3f564f4f2167cc0782deb0cef0760eac7fb2537fe870
        0x224bfd20760f3ce9f2827c442834641c76abfa4d4131476d02605b76fa4a93144f61e57c089029bec187725af56c 0x39b10253f92833156a7343b38560705de94dbbd57bc03a7ea8674ea731480505bf75ffcc484137c3f25979cb42f1 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x945a547ec654cbb304c2978c34e4bb93567c6282b15e177d405451eaf9e0063e0e28f0e1eb2e7687b179c0cca7e747 :=
      ProjectiveCert.byCurve _ 0x945a547ec654cbb304c2978c34e4bb93567c6282b15e177d405451eaf9e0063e0e28f0e1eb2e7687b179c0c99383a4 0x620c88d146e167f609e7e0c1b45f6a76942518bc15815ddbd1a7d3cd14a07cf1142860e4c8c03a967e697d83b78e28
        0x6ef29d40aa9f57cc317765883654b2c65a71ab1828c979e2c706eb7c912de20a3228dffc3ff73f3315f7a7df2237a4 0xb4dbc82073243ccc57d516695bd6431c5b1b8890f2ef9b879d3c8219830ab2faa8385f9994274a4ca44ecf1b70716 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x3bbede16e77568a23820f2465f71f51ce4e8b32ffa4858b9905ba12693cd93072aaf0953885de60f91daa1700fc74a734a7 :=
      ProjectiveCert.byCurve _ 0 0x51aa1e305bdc3ac63ff6f23592b81ce45e18368c75547f7603cb148f28d6815926bdf6e23ecdd5434a3142fededd2ead92
        0x1928a014f9b6c8671b0c444aa31363478f18ade65ac31cde27445aec3bf5b78da8d87015b9f370fea7a2dfac93f0dc48a80 0xca56165ecc1b615fbc5d96f07b5f29e0a3926f380f90b33d57e0a906977e37428e07bf02a7353f42f18f0d5498873aeaf4 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x42cdf0163e3820c9faa09ec63df2cce199d84d73b26b6aed24f0411ed4321dc4de4a2ec6a0b1cde49c9000fd6b05382c97a477bf :=
      ProjectiveCert.byCurve _ 0xa8f0aae44eae7aa0d5f379f301f6485d2e6d7986d3fd3072f004449e2f0516a4df93d76e48377e8760da0f54f61b0917f859f43 0x422b5fe6cb3970d44babef3880eada9cae88dc306c49a6af4b98f0debd2bceb2a78e6019760f016d180c10bca732209ece1f5355
        0x2bac5a70d57e03d084b052ea2f9a62ea011dcee20a2961695cc7ff9428a7a52e3b0833b63a15df74423dbbf872621f4d0bdcd879 0x40224727a26a01a9b79808e06da524a44a2cde4f71a403552fc5ccb79f6d9046e8fa90a7c405f2cede514181f1a97f0384678709 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x1d714fa40a9dd757ed7b394f703e1fa5c56022ba22223f7a8db87b4322d602f96e1b5c01227e77162db693da118cf1caa2ef85b19dd539f7 :=
      ProjectiveCert.byCurve _ 0x13d003571dd67946dcbe8c2e3aad763b137756a922e62fd76fdae1f6aeb369b1ed5e52e8a675cc8f2fa56095cfde7f1e19a62bcef92d15ca 0x11f282d7e36aecddc8970fb74bbcf9c60d2886461d0a20a4cdfcf4b13928e776e151cad4e9c0fb82ea623828df21b5315e72df87ef457e8e
        0x139c3d335aec8c0b0ac350c66d55172f6a3558d657e030f410ad8ed392989782c275546110bbf28a564b7b6bbbe830269938aeed14d60ca0 0x1aca528905f6cf56e520f8e4e431df8a40eab33635c865e7c773963a6703f0d6f04a69e0a58da6ae112e5bd741f6863cf5390541e44a0f6a _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x6e9a68d6848d3bb2a847998c62301fae0c59fdfb60344c16016560201bc5d438a93366ec0321112999044823b593de868abccbcc8fb0cbdfe72b08d5b :=
      ProjectiveCert.byCurve _ 0x37871094c3418ef8bdca7b3e834cb3d1dfac310e62b256795a7c5136a70b3763175d1c905fb3acdfb6834c37e6dc5bc866e88d681526122b3428d1dc5 0x16026bd8f0a9546e8c27aec43af8fc2d19d2dae199f7860d4444e3a073cb5f35025bba03e174064d0911c43c47fdbfb5cfd9f80dbcf15cb7102f2cbbd
        0x6a1265ea94dabfc7065ee185a1d85d94163bfcd169cdb637a0705e26f8b9891bb9a0557b5b20b75b571f350cdb35dd10a00e6bc56da5faf952fcd1274 0x11bad47ca00eb419f2ba32b88f49d0b982ad28e38bf624d4f4f3f6b618258160d6296f2e0e7874cc7d3cc99f877f8ed7ae5a53703300a72df686611e5 _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x912aa9998df95e5a7cddf98840df299470361d59ee44a3dce1d50e2a2473a0996795c0cbb884ba18ddfebdcad49fea79ed61732ce342545f95ff6f1cae1 :=
      ProjectiveCert.byCurve _ 0 0x1d34322a37587825a0f64d992ed77fbe63c80b2041cef425218df2ee49cfb0088caf86cc11a9f585114bcf64553cdd78409b2fb97b5fec42c9dc9d91413
        0x63d417d9f5b5fedc2dc348bdce1182ca6f8cb66acc9d0302a33cc58d02ee972fcbdb739cb9c7165cee078f9dac7bb22f34aefb456d021026664cd878a92 0x8bca4480e787d61e3f5a7e8334fcd2b4ddd54babeeecc3b841c3aed33f8bca0efb73c322fd894ae889ebd3351899fe3c85c6230ec7e10ee0c954c9cfc41 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x209ad1a6fb695bc87c0219cf722c3746ecc685e9ca8d53e7841c258f1b887f3a96602f658609aeeb20e0fa8099592df1f801708fc1afc215843083418959a8c33120e9fa91 :=
      ProjectiveCert.byCurve _ 0x18802663e5a6f4427c4d03c2ee614d1018fe40e383ecc22b8c78c600a9a3b73c56c871067d2c89f1105c9bf907de38e614819a9de715f34a00b3aa6dfe2f879725dc4fa1bd 0x870f751dbbf401295cea51dd6fb6e0d48a71d29033f0e3e2385eb6f6a419ff2f5164c4e18706be48994c3ad200015c5dddcd43f31d10b7e6182212f42e918740b9702e19c
        0x203b1b291310a4084d94539a039c238722fa3a0d7cec517acad57377ee995fbb7f5cce784c36de592be683d5770062447a2e742522b6932540a2a620544cb20f1dd3610398 0x206aad0c57099e17fed458320f2ba8db4f2114191a8246efde8d7e39c7931ff8fe5ef97c237493e842117a1e45ebd42f8dff57c76a673b2e0df3634e2ca884b02d1269635 _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0x4b34694429d41f72793c2e7d72e6098de921d59fe531240038c19607ca6f4209e81aa242a8fef4c41949bcfc3ff4e91025dc7e1bad2d3fe7f5f38fb7d968dc591ca0dd7f7094629 :=
      byOrder _ 0xb6db9a4eb8c68f3a5662c49ad41bb37d11d0d9613b1c7261703788a68965b82f64cec8f4b6263a7c41e73b751884011e220b1f5e499b60faa0354ed208854e4c152290d9ef3391 [(0x209ad1a6fb695bc87c0219cf722c3746ecc685e9ca8d53e7841c258f1b887f3a96602f658609aeeb20e0fa8099592df1f801708fc1afc215843083418959a8c33120e9fa91, 1)] (by decide +kernel) ⟨cert24, trivial⟩
    exact witnessOfData _ 433 0x8ac5b75a627b470338cbd7fd465b909357b789f46b683c6154badf7b62406ac8cdc5dd77a75d6de23675bbf52b78496be70d2cc7cbff6653642d2e2b8cf269d1833eaa989fa3a448392 120931 0x4b34694429d41f72793c2e7d72e6098de921d59fe531240038c19607ca6f4209e81aa242a8fef4c41949bcfc3ff4e91025dc7e1bad2d3fe7f5f38fb7d968dc591ca0dd7f7094629
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert25 (by decide +kernel)
  · have cert0 : Nat.Prime 40433 :=
      by norm_num1
    have cert1 : Nat.Prime 107 :=
      by norm_num1
    have cert2 : Nat.Prime 0x230936d92b :=
      byOrder _ 0x17bd6a9452 [(40433, 1), (107, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x5bf82ffa10f :=
      byOrder _ 0x40000000000 [(0x230936d92b, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 2417 :=
      by norm_num1
    have cert5 : Nat.Prime 2247811 :=
      byOrder _ 1445596 [(2417, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x24be32bdbb :=
      byOrder _ 0x1ea802582b [(2247811, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x213ba7c7b73817c485893e4aef8d9 :=
      byOrder _ 0xb716e27ad9f93f4960bdf8f89fba [(0x5bf82ffa10f, 1), (0x24be32bdbb, 1)] (by decide +kernel) ⟨cert3, cert6, trivial⟩
    have cert8 : Nat.Prime 0x227e494c8bdcfd75900e35654743bb8e8c75d :=
      byOrder _ 0x21e986dfaf3e1dd3802ef621709e6398eb98 [(0x213ba7c7b73817c485893e4aef8d9, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x25487c0f9b2f7b570ad2efdeb90845816b72fb28d0aab :=
      ProjectiveCert.byCurve _ 0x25487c0f9b2f7b570ad2efdeb90845816b72faf78a708 0x1a6f11e580667c483f0be48da8d00a53322c2efb2fde7
        0x91aca75f421bafc58a9b056e571a778355285de83958 0x8a0739ef5e5560437f544c1c9e27716237043fe6ebb0 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x711176a80aa8c380f106049e39cd69d64547aa7a5816f338a3 :=
      ProjectiveCert.byCurve _ 0x711176a80aa8c380f106049e39cd69d64547aa7a580dfa58a3 0x6d13ea83c08bf0682a51bc5b1333d664d58b0757cf58c47087
        0x263e49aab19435047918ff556ca3ead580627e852553189833 0x6bea340be4c27eb4a04d8e4509328b7f63964a352c02ab4442 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x1fd73dee1a36ec1baf3d080d396a616ac06516ad1cc7dbd095bc51e4c7ddf :=
      ProjectiveCert.byCurve _ 0x1fd73dee1a36ec1baf3d080d396a616ac06516ad1cc7dbd095bc51b381a3c 0xd7b6bd55aa0082954a4ef0a07e1403d093dc527bd03e0e4d1a7ec8b93cb4
        0x168148dad1f493fa62145cc35e53e7ee4935fdb885b3907e10ee1c03d5760 0x4b94c5d469d105a018ee88bfd83a38aa64b3e11e047af84ed7f668b500b2 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x44c7f4c756a0a407cd8ad6649106cc70a2702b5cfd0269851069765a26a58df1 :=
      ProjectiveCert.byCurve _ 0x44c7f4c756a0a407cd8ad6649106cc70a2702b5cfd0269851069765a23912a4e 0x26f8bffb3d42d23bcab7c7bc1b6239a1ee2ae277aa12c96d912d01333d8a62ae
        0x384ee2e9004c3758b57af415d6a065d88b88514c7fdb8c3212628358c9fcce1f 0x375111e59c4fad1d410c0b0b8de0e19bd978d2cc26e15b01125a9f09c8933e7a _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x397f269ea26a491e85d20f38113baee625ca0aa5a6d47f1bfd2d4f9eda9a548e2ad :=
      ProjectiveCert.byCurve _ 0x31463a3 0x1726973d70d7706a4c8c0d7adfd55d2cca623abc3372dff4c7135d89fcecbe2a0f4
        0x2d8863330262d5b8db86255705cf2a89e067f6c4fed97656a91bfc19071992b0dcf 0x7709fc78f53cef5ebce4514c43899f698ee215874350f1e19629a4152f6d27bc7f _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x6272a6e32ef7b08b24a9bd261c0d572291ff6106459231ddd2bedd7737342fb8fe07dca5 :=
      ProjectiveCert.byCurve _ 0x6272a6e32ef7b08b24a9bd261c0d572291ff6106459231ddd2bedd7737342fb833e7dca5 0x1cf6e49385515c5a27279eea472bff5fe808f7daedac807193c50834c2240f165d90ae6c
        0x27e9ee8fd3fec085590e15454644ac2c685f4e4075a331b6861a85ae756c34415847fd68 0x215d6d4bcc75da475cb05b786d0ba5823e8c46ef15653d41ebcd309f26882137bd985cc1 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0xf4f749434bde524a3a3a5ba7d3cd31d105485ef916147dd902e7ea03125bb356fa604f667d :=
      ProjectiveCert.byCurve _ 0 0x2e5886abffe46cc7167a9483d0387cebc6b3641b5fd98aee1a420da224bdb6ea49e65a91ed
        0x106d39e325dc84a1b597890dc12e61c5ba1d1490afee3b00f48fa3b14221ff2772eecb0376 0x86dcebd1f54ff41e7be3640b2b03f79752094a6c6f4aac5d41f080ec3cacea6aeee052883 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x192dae64b22384866bb08d316a3139064bf0868b07f7fe525a222e7a80ab0992b9803659d2b266b92c481b10d :=
      ProjectiveCert.byCurve _ 0 0x9507e8c106f5a9b523634dd4f6a328077dfe2d6324271c9615d57294ea41352a02a61759663524b96de0f7d2
        0x1224c9f5528c8f3093a4554067cc0069bda1c8cfb184e3f2e59cdac056774e53e179f8383d39352a1db0cc383 0xd59f0f447fd534ceb05561011a2afaea9a948030b4e9861bac119a2cc27b1d1bb53e1dd7b2b83c4b15fd8ec7 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x1021c19cea163b97b39d34e669fe9b7e25c591e3b1d206a8dbdde32937f2d0b2fc401d444099618cac63ed8021007 :=
      ProjectiveCert.byCurve _ 0 0x7acce0d9edb5f805885b8824cab3750b4626e2e3b25e28c14d898f611dfe26a3bf9af7e5949eb7a99371921ae330
        0x5b66c7fa14d91f4b6a7e1b7ab08398fa5781fe3fc8ee65f5ad7c6a741bf57ab35cefbd6075332533ced0bc570180 0x6c741988526834c0348f3afc7477a89c9f858bea18e4348d158eaa3d0256ff365d827098646e5f7108c3db86bc7e _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x33a104ed11870d13642224765fe1108583635607a491907bc992d3c125195adcb0d1097ea5740cd5bbb4b646c10c886b39 :=
      ProjectiveCert.byCurve _ 0x2dd8189c265d23b58fb727989fc9cb8868cc6673c0ef778b76c8b5ef77d2825c3593411096419b74a67a741d08800b4509 0x1fe5848e9ae2fa12e50e364d425809cbd0071dd42aaa85b133a9a7da240c759c27bfc415b2f3e0c2fcec8845daafbc2b41
        0x1ced6779e5cb035b97312d45e95d2099eb36eeae07c37a602579aab6051f0fc21c80626af89aede0fb154740a48b5307b3 0xb0a7716c740aea500d51b07fbe5bdc5b32c8f499432980658616f572c2b88d7aa2ea296235cb708b5eabfb8ecc9dbd5e _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x3775f84aa9d4130bd490ad2b28fec4bf6c23b56a35c85e34f980a736cad586ba15db35a52d1f2abc583be2e4d8195b158301b :=
      ProjectiveCert.byCurve _ 0x3775f84aa9d4130bd490ad2b28fec4bf6c23b56a35c85e34f980a736cad586ba15db35a52d1f2abc583be2e4d8195ae43cc78 0x546c213c61d49c1960a29a321f8607759ae51ebd023151dce9e737bd30479f9f855547ea04ba3f610cdba3eb3781e00d58e5
        0x1391220f1e071a249f3ed08fa7cdcc00bbbc2f33343df64a0ef13e45e8faeb22abf8fed220b00d48155d34ac597fa0abd9c08 0x2cd4c80168f847acdf59c8d494b08caa804998bc9917807833beab7a1f615faf919c09e1e98277d3bed1dbe226b457747f898 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x608820cd545fd3b6935660a823368f4a7da496fe80e463988c5505e9c09c80a5c5d166a3d0b21d6bd23443a3a2270e5fb9252ebef :=
      ProjectiveCert.byCurve _ 0x608820cd545fd3b6935660a823368f4a7da496fe80e463988c5505e9c09c80a5c5d166a3d0afa03cfe7611b7687feba3c5552ebef 0x56e142b7bc0fff2475b0d726d8b7c58874cc6166f423c706eaa74af0a5ed98c9205af55af0a22bbf449801a86bf79f34153a1d640
        0x186d9106bd64d8f4945aeee7d75aff7c3048a31cc638356305d73517aa4d3380d6839ccdc854cecad829fd8ccd8160d751b062614 0x55ed441496e9d6ec8c1866e1365b3ef0d90d74f1c3f50b462d083cb3d6930e020f373b8a5d4f181ddc11a48914bd6fe844a3a1d2e _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0xa3f1105d570c62a97147d1556d1597e88d53b7a3a85c6099424c210d85e84b7486d597be0f8b3a7c534d3674fb98c101b6f9f058c328f :=
      ProjectiveCert.byCurve _ 0xc4048fae63953a7153bf49ea22bb3ef421e53d08150ce39a3a9263597355b2ca45e5b1233ef4d42175f546ec43a0cb9b0b06e2159e03 0x3d56d9da3d62d6ff5e28f8e321ae9365ea9673af00311e92a360e359c38c8335ad8d0c9a304c8b9efd17cb1637f8c953fc1f269b11138
        0x97c1f92eeb0a8f4539c4285f14e07333b00a9dd0ecc1dec7bc1569acc526f43f40cb5585f84e9af197645bb8121fb0ceb02a01b5e6f75 0x873ac930f61f202c9154e5f420346d002a9a836b2fa06eba079f9306fbc7ff9060d2faf378015890ff2e075cdb91c081ca95b377da4d _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x8055f6660e53c4becaca1ad6fbdf4c1e7ec6944fad409f9b8d2bd68cd79fb93a3fa6d2c008999ec0ec829b636da479d7d8b0c972d41a3383a1a953fc250d53 :=
      ProjectiveCert.byCurve _ 0x3ec5fcc8b4730d00fb9cf5f447d87fdf5ed6ee0a8cdc086ae25e8643858f33934c4c8812ccf7213179f4c2f03734e0c9ca3a55f9da48ff43d7307eeb637768 0x15da4203e7b21d0f88a596b8c9615a8ffb1b509bd35327214344f08804f94202a71e6473c3183237d3810188154170f4dd926246da29c79bc60051770c4eb6
        0x1892eb3ed1361fa456c67774927819461daf601f2e7061dec91b466ea0b8dc2ad1601ccfae5a3675e5efdaeb48b75f05ef680d5cbc939c15a42b89fe5dc958 0x24e2c10d72d66d04f4fe4edc498d10b9dcf579b64e0fc56e0e0cab6d9df8809a2eac0882f40a46fb50e01b3b13d267851e49d6963819779a7ad322a94870ba _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x2518d939802436df269e6bc224ce8c00d0a566df0814ae22f6ceac04b6542b8a139c6847d2a566bbc445e2e1fde95440a445ddb1bdacb3842052eda4b1c043fb :=
      ProjectiveCert.byCurve _ 0x12de064f68989fac39845cad275234337074f0b74c2adbc98c2a79d1a134fa4ea40c7eaadb0618e615769744ab44e7200ab679617bda86f2c9670c0689220686 0x132fc012d834decd99890c4f93906832731c20bc4114592e3c9898be82278d057b103e81017665ffe286715534c0df3cd3cfb40c3698e86bc1a83ecdae962c28
        0x1b812d1669c9a158f4553357602dbc2c9042d26a1bf0502111a0f1fac6e894dc6cc22b400a722939b3a61670b966622e3a98fbfd9fb582536214e28291c09525 0x676b38c03efa62d62a089811de3ec7dbd28450de1de848d7726fcdb7841c73bfde53f6409c56300047f552872fdc34ecbbe10ba628a0b23fd1700f5f614b281 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x5b26598e40031a1a88cb5afc5c90866ccbbd60f00ce9156373a808d9dac0aee8cd0207e3cf945e231e7a954d8b9bc2a7ca455eb4cde6dce1b0339d116b49e337d5738fe8da1 :=
      ProjectiveCert.byCurve _ 0 0x1c27c9fcce495b173c9be8b6b05b235d403ccfa5cbdaec3c28611d48c65fa51863eeade203d5db4299faa76a3e6082f2e2598a398739749716f9b3e141a0004904b64ab8d4d
        0x2658cc03af5125f41f145babf93944f45f0efbe60b75d7c622e09769cc6d662dd9fef2a4855fbf080587fc6d7632dbafbac934c7447c0a0bd03988e8191f979e74eb1ddea7d 0x37921d340597a1bce21ea8df038a33c0206cb853e6ccf606409f018aeccd9e7e8568102475886a9da60c718bb4745fe740d939c19cfd383a595256d009cca4da9d9b8540910 _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0x22e5e535057dabd8bd28dbf4478caa35a4891d17a3dc123a267bd1a855eee466e31e645462e0a3de4bc838df553c64fd4d2d68fa58209fea26689c6cba99f4352a0871f3961f29d715 :=
      byOrder _ 0x1633ab11feee29cd63b9ee2949caf5068d92f992e99635bb84aa28866434b08ecc410ca9796fe5c0d8e8c184fa3000625ed3db1563d9f2377d401142a0ec9a6f9790ed1ead2d77206d [(0x5b26598e40031a1a88cb5afc5c90866ccbbd60f00ce9156373a808d9dac0aee8cd0207e3cf945e231e7a954d8b9bc2a7ca455eb4cde6dce1b0339d116b49e337d5738fe8da1, 1)] (by decide +kernel) ⟨cert24, trivial⟩
    exact witnessOfData _ 439 0xedf90d6bfee166c686658f6353a704ecab6bbd92242fbf8ae84c753c957c771e58de4ec83001376eeb63e5516d8b45e8093797ca9ed2f87900c97a2caeb3b3764810768bb9c19eb7d9f5e 27931 0x22e5e535057dabd8bd28dbf4478caa35a4891d17a3dc123a267bd1a855eee466e31e645462e0a3de4bc838df553c64fd4d2d68fa58209fea26689c6cba99f4352a0871f3961f29d715
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert25 (by decide +kernel)
  · have cert0 : Nat.Prime 19973 :=
      by norm_num1
    have cert1 : Nat.Prime 3169 :=
      by norm_num1
    have cert2 : Nat.Prime 0x42239e86a9 :=
      byOrder _ 0x35933a22a6 [(19973, 1), (3169, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x56a952715b6517e8a97 :=
      byOrder _ 0xfe05acefdfef005c7 [(0x42239e86a9, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x206b7ec969446b5a0d14e29ebfc070cf9 :=
      byOrder _ 0xf8d8cbfdbd5e920a5c2f76c99a500d8e [(0x56a952715b6517e8a97, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x586d3290db5eddce5e2e371d7e82a3b22285 :=
      byOrder _ 0x1935484236ddf18a6efcbda43917fb3f3b88 [(0x206b7ec969446b5a0d14e29ebfc070cf9, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x592ba11bd658b4f50b30333f3860780927b1598e881c800833 :=
      ProjectiveCert.byCurve _ 0 0xa7e2794218225872d0542126d2be5413e5b94740c7634234b
        0x2e16c7fdcaa5707be00f36a182d3b121c4805a4ac30562336e 0x48722574336b6300c11117e61938747325154df600e9f3ff3d _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x9d156b971ff816dbb5e3bcd568fd4f30620de82b498ac68b00449eb61 :=
      ProjectiveCert.byCurve _ 0 0x7d3092e6d60f655fbb3a2641648652c961c73e0c08f95781552241eb1
        0x8f1d05dc8d483f0c6c3c7411d8f4c8df35b36f8e4b88ff77c88f31367 0x1d16edff8aa933a3f2469e3a7bbd21a0a9dca640e7b1672338f043512 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x192bd241b1c6b4b179715137c12958f6e1e6a974b1e0ebb41cc1e3f234b5dd01 :=
      ProjectiveCert.byCurve _ 0x113a0cb5e23bdcba14a7b345c1e6ff980810576ac067b72c9bf8f18919c5d67f 0x12dbaf5daeb5298b49e6a8c19cd7f93f9a7308b3b240e28b97e483983cbacc6e
        0x162f1453005b2ec111bc1b1743fe1b59643dcf0b9141a56bdf2742f962397e26 0x14b35d01db5e1a01567f0709eb291b0b38ad65e83a4e6cfc6bfc62622e29305 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x2968799a932bc8af24656aaf0df35454c35c4d7719ac0fb3d7a4f7fffd045f1403cfdf :=
      ProjectiveCert.byCurve _ 0 0xf4085deb3ac631ba8a427bad6e5a5697d497eb7eca5f88b18eff7aaea199851686ebf
        0x168fb01351597fdf375e84d898e2456eb91fa7eae6a8e56ce005acad5652eef19273eb 0x14e3e4763d4546f7b913f8095d6a118abae0beade204f39c753ca354622d6e85c5dcf2 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x55d5f48b3ef0f3b9a657469cadd01620d1139757fd3cef55e293cc331f5854ae45d8de1097 :=
      ProjectiveCert.byCurve _ 0x345c40b494de03fdf0ef06a52a5d433c899787791311006eb42e65821f94ab401d117e66d 0x1d88bae352ee137e5f9bdc5e669bdef4ac7eab9593765b98905ef019111505e949b4865915
        0x39408c45565dde27f65dba761ba4a318ff44a04cf59a8526a51f98e946405f735fa4432e7b 0x20bb500a96c51f48f081a0cce60281280b7dd4dca15c5aeb18668011d993d0136db2ac9b56 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x406077686f34b6cb3cc174f5825c10989cceb53e3244c714d02cb1c601f8e3cb365005a60a9 :=
      ProjectiveCert.byCurve _ 0 0x2bd392ee8a7021ff7bf95c2b203698a432cb58ca1ed1d99d2cde2b7dc460aa97d3e3d258d93
        0x2641ac79b093c8d1d9609436d2318017fcacdc99c14cb7b010b90c00ba58b6e85dc26c50024 0x3dfe142bad7521cd310624c67d880ffb41aa9b9139e36a5fe4e8ab3073ad4d22802721e2431 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x12e3f2c56633380b40d2d80c467f437515be7565a327642772172201e79ef3c3e4db3743f10c4f8e0ee9 :=
      ProjectiveCert.byCurve _ 0 0x1275e115b9d33b468049995f08cc74cf3c813a0d228919c01544ad3ef6208eb5a07138633a5ca8710a75
        0xf0ba836af342b157f2b31e48843259636b5c2a38bb2f0c8fbca1bee8ea2ee9dd0c16eeb41df3d084f06 0x61dde36c221ff0cf2d6bef1456c3c3e37c0a4695a468fabf072df20b200655a3a6a2bbf0dbc5ddd2e6f _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x1d88e0c65c6f162bf744551d70671afb582959ac8a2bdbb91f97387f8e65f3f485efffa14d6f4420d2d00b1b0e8b5 :=
      ProjectiveCert.byCurve _ 0x1902b57bd0eaed7e0ef55bca060d47910903509b9e1ca2afa9e392cf63e1a5d62974f5275fffd96d4f2b1da717419 0x12848702fcc62574aaa7dbf01639e11afb4e95761220599b1864e4f60df62e6e172c7075463254dc6df179217ad3e
        0xabf48f310451b5d69a5b55d48870eda42b1aa446ccec89a24485ccbc4fd1b9aa0898a671c2b38fc1e0d24661cae9 0x1c6755f3b98e0c007d3096c895d0a620c45fd7684f280d76c22a4f1383c4e06ceed13d02d2136973f1e6cfbe10b8e _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x3c3e30527d11f98a773af9f1f8fbaa7ddaad9331fab37bbbf2efd03dfde4b4b4c8111163743e5b608b0b58fdfa791e497742af461 :=
      ProjectiveCert.byCurve _ 0x3c3e30527d11f98a773af9f1f8fbaa7ddaad9331fab37bbbf2efd03dfde4b4b4c8111163743e5b608b0b58fdfa791e496aa0af461 0x236b5b331ec0c9d61e3071c02cb1af523da18ec41bbcf0cdc87f2b111464069b5846074fd692a07c85606a4f34b9d77c1997d5c5c
        0x311929b7f8b63ac490c5d6a66f90c3e25924b5282ac39aa6b905b4d081fd2b786ad4f8fe68f8e176d2fa4086f69c98e0236b7d3f3 0x33b68df0365e450048ce1ea69b8da2afbe03cd6c7296048417caa01bc9a9692d94adcb754daea3bb48ff4fc810188f37ef56ea7fe _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0xa04e5e01e0e815fdfc533c6a7dc8e08a87784fa80e3414bc0ea85ac19f7bcef0c9b29d50d75a8eb3c8161c4385a5800cb62fd39d4b4750e5b029 :=
      ProjectiveCert.byCurve _ 1 0x712f7a07f67489f8c777c66c9a3acf92cd4d723feb24598d97c79e0416b5a860a6676a85beee98e2f8832dc94c10da1f6cbcd0e6d5dff8c41a72
        0x40a2a0dd5a1c2141ded129c86754b47b199562630f96f6e88a35524f0001dbc022355843961bbdcf08bb4d184a5eb4f5efc909a3f368e1b07a08 0x783ac68168ae107e7d3e6d4fde56a867e59a3bbe0aa70f8d0afe4411379cdb349745f5fca183eb06d6109532a43c200988a3deb5f8757cac441f _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x12da1748228deb0e155b5ddbd9f8ce7fea7c6306186399ec398d4664431c5738b87db081c17cb7069faef7403a47ba7bf1463d5440796be896430f21d :=
      ProjectiveCert.byCurve _ 0 0xc98306a8a8864d4f4c3ad5f02e041fd2ae796e881247cc5c23da4c344b87143cad4e4709da00775b51acd307439fbca49a05e4ba0393b1007a309955
        0x547d088831eec0d1fe5d26cdaebac2204b60a61c0545033983df5ba83a3715c3ac44b3f1fd459c57e4985965401b35ddd70b0de885a44c34c7dc5bbf 0x7ae2f693d7c305b122eb4760378542126a47431e402a7016cc7c75841446f62f5d4645aca165d877076b0956d13bdc0b7a15b5b36b63571b87a229c0 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x23254879241759cf81287a884476896ca8bb579cb99a4df661243a773ec76c3fbb37370fd94e34bd8f63a0976a8e04d85fb562cf1f7f2fd353b2036ec1d5c83d :=
      ProjectiveCert.byCurve _ 0x11a146c1814cdf23dc70b817efd4761af7c1b7af70bde249c33cc4a31cc80eb65ff7742c711b195c0a6033efa33aa3a415f8ad69289d2188b303af0f646bef15 0x1037b0e5dc9d20072694f3c0ef48e8d67681e78ff7661e6e33c36a63f1f8df08d776f6c89ca44482575087a46a7917e6b3e5c81b5b77c0fcbbe4823b1387d0df
        0x6cb3808aec62fbf90d56019c50ec3eb6e769724eecaa1b4e466ed5eac60abb246002e36e60ccd8c8bc690fd68d0f2f4dd4cf07251d05363994208e9eb9acdba 0x12a78cf6b71e655477af4bab0d087499af41de985e7a78c816f582816a862c08c64befd10c9dce9e67241e949343de07196257ce9e1736b7643aefd9569c896f _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x300a5ed3d877739b090aac11f2c0d60773874720d1e2ec1cb0dfe86b3f7e1ce4aaedbd55bb5b91a600c025d3ffba227436b58e69f260d38a2d572d6544aa1bdc178d37 :=
      ProjectiveCert.byCurve _ 0 0x1425fc62feab7399d23898fa5c4a7729005d5c2a4edba8d20d2ce67e69fe2af93860dc163024b57c83d7b533641ee8907597a6e378e300c31b30504becfd28f8dbcf3a
        0x23e99a7ddfd4ccce8145d73caf6fed79c20bc3d1ffb7f18060a76a997e86c87e6a8fa2b474b4c26f6159de7a08a71b29247947eb6397203927a2ecdccc5e48e15ecb04 0x2a4798c448263be9be4ba8925c28f51a5b19fc35eec59d40efc052e005a77cc4085c7ac6b76c8c0698051841b1a117bd41628ba01d161489a5c43e97051ceacd9d3108 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0xc24326bc39c15a313eb465da62c2d8b12851adeccb8065353b4a81a36a9c77701cc1f31c36138a2f3413260da387cd7c7646429f8215e0c1389113f08eca74ac69e20ac83bbef :=
      ProjectiveCert.byCurve _ 0xc24326bc39c15a313eb465da62c2d8b12851adeccb8065353b4a81a36a9c77701cc1f31c36138a2f3413260da387cd7c7646429f8215e0c1389113f08eca74ac69bfcdb23bbef 0x67a981e94889fe6ad1d93cfa65110072d5747e86eec88b0c61ba2cbdeb584ce959ef1ca57d2e6be3e2daaa2f78c8643b4456d98fabc7e1774945ece50e29e9b6770a60713c618
        0x86c933c9115b02a6c68a7cc5ef42785b07d97f0a7bb1d431a3eb858d831e8d316a43919211e712a177a28fad8923f9064ec962edde7a2bc902b863d7867135580a6ed44c287af 0xa4686f5276b40f484a40497e40ef74bc4199d176d534651175418403f8b70edc1491a21c84201c343bf12b4ae286d608072954955b936b1b48425e6b21c3cd1dd2b410f25bd8a _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x91579f87576d596039feae4826abf8d97e9d192a8700cd92a6368b513a0c51361b67478d05e5354adf39dd88784ef372510dc2ee0ae6b930caabced046be64d807d0a2cc7b7fabb40d5 :=
      byOrder _ 0x871c2b31861a2a83ffaecb6f09e60c56f02386daf52e5c9250a117a2289f4bd71c94397d42ff5af1da351dc50f194280171dff496a733676fd1c7bcc4ec55fc772217cd7cc5e00cf549 [(0xc24326bc39c15a313eb465da62c2d8b12851adeccb8065353b4a81a36a9c77701cc1f31c36138a2f3413260da387cd7c7646429f8215e0c1389113f08eca74ac69e20ac83bbef, 1)] (by decide +kernel) ⟨cert19, trivial⟩
    exact witnessOfData _ 443 0x19bcdfa39e2100cd98a91bf20e1c205858ca3710be49ea0755ffc4edfd6ae622183c8b2546b121aecf155ddd3e89001f887f333aba0d713f9645ca66b5250f78daeb47d23ca720da8262c7aa 185686 0x91579f87576d596039feae4826abf8d97e9d192a8700cd92a6368b513a0c51361b67478d05e5354adf39dd88784ef372510dc2ee0ae6b930caabced046be64d807d0a2cc7b7fabb40d5
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert20 (by decide +kernel)
  · have cert0 : Nat.Prime 173 :=
      by norm_num1
    have cert1 : Nat.Prime 73 :=
      by norm_num1
    have cert2 : Nat.Prime 6061921 :=
      byOrder _ 613781 [(173, 1), (73, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x22afc47 :=
      byOrder _ 64 [(6061921, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 823 :=
      by norm_num1
    have cert5 : Nat.Prime 269 :=
      by norm_num1
    have cert6 : Nat.Prime 5756063 :=
      byOrder _ 3792171 [(823, 1), (269, 1)] (by decide +kernel) ⟨cert4, cert5, trivial⟩
    have cert7 : Nat.Prime 0x38b6adbffc76725 :=
      byOrder _ 0x376968ac9edec1b [(0x22afc47, 1), (5756063, 1)] (by decide +kernel) ⟨cert3, cert6, trivial⟩
    have cert8 : Nat.Prime 4519 :=
      by norm_num1
    have cert9 : Nat.Prime 1489 :=
      by norm_num1
    have cert10 : Nat.Prime 0x3f6b333cf :=
      byOrder _ 0x2d5199f90 [(4519, 1), (1489, 1)] (by decide +kernel) ⟨cert8, cert9, trivial⟩
    have cert11 : Nat.Prime 0x5c27c6748cd :=
      byOrder _ 0x1a0fec517ff [(0x3f6b333cf, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    have cert12 : Nat.Prime 0x1afb7384e9130982820d285616cecc4a9f :=
      byOrder _ 0x11e6e34f000549f9310c7a48156fb2dea2 [(0x38b6adbffc76725, 1), (0x5c27c6748cd, 1)] (by decide +kernel) ⟨cert7, cert11, trivial⟩
    have cert13 : Nat.Prime 0x35f6e709d226130507a1d4fd3c8189b641f :=
      ProjectiveCert.byCurve _ 0x35f6e709d226130507a1d4fd3c81587007c 0x1cf88caf6847b2b823609c6d212eb1a2d47
        0x13683db779b8096545ad844bfd2b492a2d7 0xdb096576a10058b0780eac030869c288d3 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x10a05f96d9e2d547c4fb2fdab888b5e5017c5a8aff0e7d :=
      ProjectiveCert.byCurve _ 0 0x5272883d8c05103d1edfa587be48b8acd2ef4410fb8f4
        0x63888d128a28f43b45e6f8fa6f9c56e8081b9207df194 0x6c613fb1665e51d3d49e416bcf5539630034155129420 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0xdbaa7166968d289debe524d98c0d8c56ce043e1213d208fe20873 :=
      ProjectiveCert.byCurve _ 0 0xb2e5b9d6f9349ad92ddaecb405034cb2ae4dcc2d9e49c1fbfcb4e
        0x23c1f9c7117ebc9a9967a82c237dfec251a4e0b4c95f84fcee45f 0xb81345d8a3cc81a67760a7083b04d731c822afb0339ab4c65f0da _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0xa274e9a5f2cf9d4deaf99364b3c83361d1bfe9a02c002c21817898795 :=
      ProjectiveCert.byCurve _ 0 0x2e5e3cd026fbdee91315828fd3da2ba131dd8d73176982b634ea042e
        0x88c5c3718de140c93f827d0b7f91aaea39b098e99d0b0c1ceda5e6a19 0x1e15a687070a00af9d4aa9846d2512ff26d7b001378e410fafae0945e _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xa263a12881b5f62c179b07e45e8e4135e727d915135834b4b6cfd0620696782cb9d :=
      ProjectiveCert.byCurve _ 0xa263a12881b5f62c179b07e45e8e4135e727d915135834b4b6cfd0620696782cb9c 0x63307ce5d91c9c400cad12b4f7fa09a419c6cb9e460db0e46fa2ff2eb56adb12697
        0x646dfb2a3ee52f3a87bff5d416d2566cef8a33c2866215f421998705027a52d9116 0x2898e84a206d7d8b05e6c1f917a3904d79c9f64544d60d2d2db3f41881a59e0b2e7 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0xd6089cd316448c79144ea731f2e4a1a6a2b14ec87573047ad82c2e5968787cc279b874c9cf0975 :=
      ProjectiveCert.byCurve _ 0 0x9e5e270ff06e5228553257ca15a2626b897c9a4f8971768342fb3b8acc574f8de942f1950e6e67
        0xda98d8fa9e995a22e2151836e951dd05b947d3c419e7e7251d8b3239dca23033d1bc74eb78d79 0xa0aaaa448c6a8beb8e9faf1d9f5470ca06944b9bdd93dc7f0de8ed66f31d074ea80c60ad54022b _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x8a13182466fff6f56916bad10a6fcd3f043cda72c9bbb69ae23817c9b5b9604e8ebb3b3189391aeeddf5ff :=
      ProjectiveCert.byCurve _ 0 0x289143e660a36fa8da0871589bca89e91241203d1846d83cfa308b5fd0e537aefa0cc6064fcf362ee4c84a
        0x7ad95bac0de083edf195d76b3fef6b8fa6670cdc0bd540ca5b08980ca39bbea3e6b07d78883d2154a4dd38 0x6e3af314307b767e27daa75aef7ab842502e6d6d00feb63e39a69e4a83c1f42fae04691c9461053742e70 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x4d85866ef82037ec7af775f53b87135120661679b08948baae7f5d56239b701866481743cd5cc40e99c66ab78f :=
      ProjectiveCert.byCurve _ 0x4d85866ef82037ec7af775f53b87135120661679b08948baae7f5d56239b701866481743cd5cc40e98fc4ab78f 0x7457415fe77588814edca4bc9a3a2e91b3c5723ec73cb8da8c9f4a44290f39bcd7c6f60f5e06523b311645138
        0x3b554812d0fc4945494695eef0627f3829529463acdd8d9f1faa1d4609273f4bbaee8fe89d26026a5fc27f03c9 0x10b9fa4063e549399cf298839d0321ac5cc80a68ae9098ea5a6a93b4b83f531df328b4610a56eedf4549c87a97 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0xbed7975c7d16b4b77a676960e2360effcf6ac94347f8aebb40332c1acb941617b3becafdeb8c0b1fdbae24b3295db1952bd2af7 :=
      ProjectiveCert.byCurve _ 0x28f30d4587a5109f849a827a16ee3df5fcc357bd9659435c49a33b8791c5198430ce1f5ac7e26698dd638c3b81f3c90cd6bbbd9 0x8f2a47a05e702d5d92d097f0a600fe867231084d6c1161919039960146592ee3125f5446fdf9b4a639ec35b21540bb3e40636a2
        0x50c3ffa43e34a74559bccd8589dfaf629865682f448eb8b4ac63474bd184b8a1b264483a946ac5d1eb060154809b54cd688d64 0xa79d3de79b09687634d39fc642bc0fd1c3f382e539ceed0a2da4a82049f83c60b4123b1b0292d05481bfee0c2c260268bed7563 _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x14d06ccaaa7943987fafae2dfb2cd0dae930e6fb30af400ef2bc08f5dfd011f6ddbca140ebfc6f50783a18068b85e7d2f1fc6abeb7339a5bf93f :=
      ProjectiveCert.byCurve _ 0x14d06ccaaa7943987fafae2dfb2cd0dae930e6fb30af400ef2bc08f5dfd011f6ddbca140ebfc6f50783a18068b85e7d2f1fc6abeb732d03bf93f 0x65722366c847dfe528d8de6d0bce974ed220c386749f6e687175c7f955dda57b0e907e42b8bd2831c8f45744386fd7de7b8ee5e469b2d898a35
        0x4619fa885e1612bb89fe6c9314ba802f4770c6a00c4efea6ed6f170ee54f47ceb3fea363ba16ba14ebd53b5ecd58b07b7258294c116a6c38f00 0x13c2a221a9bece413a1251eab6f2319bb51389af1659dbb9e0e04050916b0acea99ed812dad0a1a80029bc7d1f18d7e8638b9dd7ece3a714ddeb _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x15fb6dbbc033a817cca59d0dc10005f16bcc59658c68eed8e0278bc0f38870e9b071c70055bef0dacf99c71a8b4042749d6a86f3fe17b5edd19b26f3610f21 :=
      ProjectiveCert.byCurve _ 0xedc3261a5384383354155f161aedefe6ac89b834a94dd2937fbd6a07ce5d841e8d6de71646576c4989d7c1734cc6a19f2ac69ed2047ac4517d673c4e19cb 0xe120fe8d513a2de5b0aa6fc61b3bc9a841917287c96c1d5094f26fbb28c2842ae9ba62de48e34aa1706f692afd4609acfa82ea3e3b934d0c2235519f4f1ad
        0x11ae1a2300d7bf83418b01785c9f4b2bc464b7a6de57a2524c0bcbaa64bf44e460cd17e885b02e3969f012bd526603d0cc838a256161c094a0409dbe3ff472 0x76bfc62b5316a0552c2546738bf0b30ef31b6844f351914bc10a7c82c665d929f99ed9ab359e9574868b46935e7ac50049b5df91fa6288ed494ebfdbc51a6 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0xc3701d993d1e736da0073b770f71b9af0bb9b32762e872744b13275a93ff28d5bba7f4f6322c9156fb9a186c850737b2a3da920f140d041f2cf343da2c38b11fb72b73bbc59 :=
      ProjectiveCert.byCurve _ 0x3a67a801a95409c3258fc453b8754773c3e0b49f29c50d108baffc636d3129c5319c93a7e7fdd5ce44e2d7f105821f7682b738ace7d17d6223d714ec3439d8020f47ba501e7 0x1522af0728d00305d3c7b9e7d39439c047704ce79a7c3e10a4b77a6d022b276d9691980ea8c42347c900b7c1b6fe243e58b0359faed108a20ced9e8bfcd51771bb436c6eebb
        0x28612774005fdbf34e120e862d30a1714dedcaa125c42f8acf6b371abfa9e8c48159eac070e24da3596f5df7d3ecf82f051d80bd43d5ac9eb346c7d2670378c1441b9c3e6f 0xa7933a070368c638968b0662365fe6502fe198f99d002f185562344d85dc07f27c001452667640a283eea5e97741142dcc5bb7db5874ece30d11800354207bf0af6f4601196 _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0x4b266c619c7065827738c7ed98004ad63f1237d375184182979e2d71e4486d43af58654373dbb1228ecbac528068626d8a44d0659d41f5fd142e0e1ec54bda1bbef2d95f722e025 :=
      ProjectiveCert.byCurve _ 0 0x1bf3b515ace44fd868b6da115bc082381bee9a1d673afeeeb0913714fdcf8c3bd941470e708f4a35200e0bf7043d33c750bf7cffc973c51fa7f1e31ff33c24a6e0fdbdd60a153ea
        0x20387f2bfc07b1df63cb98fe43a43797f5965cc87c7e1edd2720ca404eff48931f46f7c598108b358c3dc426341ca29dc7a273f11466543b9cd69192d3a040ab2cecf364ca2c479 0x37aaaf18e5a8970b4ed4ba0554262478c66c4f474d415feef50cdf4ae1fcc2b6e0b341874c56e206a2a9d4fabdee81cc666bdcbd0c30dc23c318a229c18d851e08b3e363252b8ff _ cert24 (by decide +kernel)
    have cert26 : Nat.Prime 0x376988c206bdbfdfe57531cdace15e476a550bfc04d9ce27c74addbca8139730a5cd5fea85ed6cafacdb68595099b6d5aabb271a6acac74fb0d3b5666f20f9d0765584c1fcf72314d4c4df :=
      byOrder _ 0x25ab9938e30be0f916a9dce05a477d68427f183934052725113108dc3ffb1e12ac9515a3b87b17687ae01f8c1fc127ddcc231c0b2ea24f896106b7a3725e1d2ab9dcceebab4030c26cc1d3 [(0x4b266c619c7065827738c7ed98004ad63f1237d375184182979e2d71e4486d43af58654373dbb1228ecbac528068626d8a44d0659d41f5fd142e0e1ec54bda1bbef2d95f722e025, 1)] (by decide +kernel) ⟨cert25, trivial⟩
    exact witnessOfData _ 449 0x2d24443df857e26898c09a038abf54baf3baaa945dbfa376ddd5986569787da1cc82300c60fcac13993479a10aae49374e6718da005193a0869067fe23b60022f7f6a8f7bc61209f3eaf40312a 53389 0x376988c206bdbfdfe57531cdace15e476a550bfc04d9ce27c74addbca8139730a5cd5fea85ed6cafacdb68595099b6d5aabb271a6acac74fb0d3b5666f20f9d0765584c1fcf72314d4c4df
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert26 (by decide +kernel)
  · have cert0 : Nat.Prime 7901 :=
      by norm_num1
    have cert1 : Nat.Prime 1896241 :=
      byOrder _ 1844407 [(7901, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x12fcf829 :=
      byOrder _ 0x10fe085d [(1896241, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0xeb6c6ccc57 :=
      byOrder _ 0x5e208f5c9f [(0x12fcf829, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x14253f2f5c51d9 :=
      byOrder _ 0x44d884066d7f6 [(0xeb6c6ccc57, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 751 :=
      by norm_num1
    have cert6 : Nat.Prime 13 :=
      by norm_num1
    have cert7 : Nat.Prime 820093 :=
      byOrder _ 767546 [(751, 1), (13, 1)] (by decide +kernel) ⟨cert5, cert6, trivial⟩
    have cert8 : Nat.Prime 3280373 :=
      byOrder _ 16 [(820093, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x2a52be20bf9fbd60d2fe81a4315 :=
      byOrder _ 0x29000e55857201662e579af51a1 [(0x14253f2f5c51d9, 1), (3280373, 1)] (by decide +kernel) ⟨cert4, cert8, trivial⟩
    have cert10 : Nat.Prime 0x2b71b9efb5ef18a913e935238289e057 :=
      byOrder _ 0x1d16e6e56a54052ee9d05e052816df77 [(0x2a52be20bf9fbd60d2fe81a4315, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    have cert11 : Nat.Prime 0x2fda1147c19d70e2b03a36ab832edf0977943 :=
      byOrder _ 0x22210ea987ef4a1e4df0923ecbaca20787472 [(0x2b71b9efb5ef18a913e935238289e057, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    have cert12 : Nat.Prime 0x1d04e2616fd6d7fe60e7d142666ae93e14a1d0e5a55 :=
      ProjectiveCert.byCurve _ 0 0x150801699ea62d3e794f178a12fd8221c10e9a97384
        0xc56b0c9646f7df81ed9c09959ee068b8e036238066 0x6e08ffffa5bf71e4aa82d830ac9512ce15389ac462 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x1671c7175c802b0ebef34bd915b6b7a1becf34a8b8a2459 :=
      ProjectiveCert.byCurve _ 0xb1c5991991e91d01ed49b50a2c209421ee654772ac3571 0xd3dd0be73db757e519c92d5f81429a911c34be5013d3
        0x105501006a70c2a49a0b2c12466f58fe62266e84c11245a 0x698171cd4484fcb8cd9e8d808b4eafcffa49ec077a3103 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0xda560f676a7bb62bf4342256ac99a75d1592fe3e7fe3736700819ed :=
      ProjectiveCert.byCurve _ 0 0x4b8537f547e5c1a8f0362eb27d481b5d6ffa2c2fca42223cf9a1de2
        0x9f8353c4e268173207d6477006061ca470b8dc4f0bd9a643f74b4fd 0x239b181f4c62c1c2cd79af5b4cba0f9c48a1f10365ba150136a08da _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x136725de70b67e7067f3a20d33d69f5c1b3e1069a13f56efb5318e1dc5 :=
      ProjectiveCert.byCurve _ 0 0xb2dcc235d7120b0ac625a0aaf36e4cdde5d05471be475e1a1d13c5fe3
        0x7809a69d86a33bee1f0506b99d5c4a75347b9cbbce4ea53e4fd5c7927 0x95796f952b6aea7e632ef35c3a039c40d1de1f9f84de77ce576acb900 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x297bfdf8296e3e2f2650e70e484034774bd9ed241cffa4d25a4d036f865f13 :=
      ProjectiveCert.byCurve _ 0 0x1a74eee4cd6108234f2cce6fc49e1c4a44dd6ac771fbf709d600159cefd519
        0x22b1f1bba520ed78d91e21e0768c55218590f490094e0e12e30cf73f375eaa 0x9f55c47374f9a239fc0cfc5b568f9d66ebe006330b91e1b2a738b98f081a8 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xdb5c7d2bb143abd811e809d8a1d1733cabd6bafa4fe8072b1096edf14259b4ead026a9 :=
      ProjectiveCert.byCurve _ 0x6a67b95c9f25dae57645570b0103b04109bd2371c316d644660094fcba13a777557959 0xd1216688353a007b91dcb53be3ca1d07993ca06eed36cbc4ffa63fceb5b7339ee19396
        0xc9f97bfcef009b97a50088800c50b1d05bd2cbbd88010db5d7cf8111c8b19c72f5f3a3 0x1470520fcc0fe7f7d3347f39c0962dfbfbc46d696e03770ce516b675624ed1bdc54b9d _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x94e486fc11539117efde591a8441d6ee37ca848242a86d1e5225062ac0f19e463f0a8cc384ebd9 :=
      ProjectiveCert.byCurve _ 0x3d72cd9ea38bcb7a244fc94f89ec6075f03f666599f6153b81584d642fb9748d3f6b0972b88841 0x24f34e5f2cc51a3b1ebdfbca58c449c733a2f5db2bff56700ab1e47fa25e58b4bfb031a5c0aca3
        0xf16038d4fd526d5ff5824f07c5555bc97df7d3e09990f02a4b1e4b8e64454c832fecdd345ea95 0x7e492ca7653a398af5a6a20a6b40f10f9efbe522f9222a07431c1462079b88d8305748af2da0a2 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x2b45b00ea01134bae9022b2436a4810a70028d789615d13071cb4cab7d7179ef2cb8d6b15ea32eedd4536cd :=
      ProjectiveCert.byCurve _ 1 0xaabde5821610be773cef8d0c9d81fdcafc40eda4b11130647381818d9943d1715605bf73c21129f591bf98
        0x237d7f44603f5a45a2bfa52473698f9903ad2cec27334a1abc0a9ccdd00b17c538077f33c6e54dc30ee8772 0x2074440af80ce78c2ec1a05b28fb60c7d401ea1a70905ce4555879809e151b73618aa10506fa63325f3e91a _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x12fce22276ed4e80299a4d87b569229bfb41cc255688b9b3bd772d1f1905ba8dc78c53147919e51e082d84482fd11ca6c0111 :=
      ProjectiveCert.byCurve _ 0x5b440fac13d5c46436d3d45ba9a811f48f249e809fb2d4bcac7b2e093728f09a79459c588a04ddfe0b22db57a81e91b7e88e 0x1130a42e7a801efab7de1abfde261667589432449bdbeeeaeb5db1be1c06cd8feedbafa42f9fad84d033cd6d6514288af74ec
        0x2f35edd12bc57819f4812d58e66c1e8cf80ec6479200a99a7646935e700825ada7f375fc6124b3012e0cb98826e4704be578 0x16c29b35dba8b5722c3c54329110a156650af4edef7d2c1449ff98c0ffc79a4f9f44abbdd0d86c5352f31dfba924f3a93c76 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x244d2f0ce9ba4c13048a1235551f042304d2f29cc387691e11bc68776dec58dcebd7e90eab11d21b398fddbe32818b287199122bc83 :=
      ProjectiveCert.byCurve _ 0x2164c68cd191b63efc914353c44ee3e8e61dddc16e136ee4ea57dc8e15b0da894dfebddf55c39d262936e16c66ac6845599e7104d13 0x1d78c7781c7a8ea82c4001b3ab2efb56c44fe46fce61fe524c9deb4fa28c2bb085cb0785f773effd0fb202607e5c634332ee013a692
        0x10cc18a03cd2783804cb1c5ef05662eede32dc82f6042e833d70bfc0651f2e5149280e225f7915cba06bf9c5521d13f665e7876befa 0x1bab92d1a42e62a0c610d3597bba44a500e375489159b74fd848cd5fd2539fba388ba02afb487e49854457f03c75a3f8fd4da0d61ac _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x38944c5520495c91a41332611fab57729484c82254c00cd5dda4a69a9b25e766fa0fb29cdf8e11527e19b043a70e36c5e81cd03ed38ef :=
      ProjectiveCert.byCurve _ 0 0x2f10fad650ba80aa1da2652f43eebadd39db734e8d23180c645355a2e8119d982be8c9f833cd17e3e32317049552a59b4a15e5d47d3b7
        0x17a3a05d8b2a3fc27c62ae5b4b0552645d6864185904465efad5287372f716ea1fc3c7178600b1448d48cccbca2000936c4ccbd0ceeeb 0x30c0f5b2531fcebc1b4429ffd73742414e1a347a8ff3c459f63daec700c8c2f62911a18a2f84dada843942ee61ca2e8c466d7c657904a _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x37c5449120fccca14f9857b2d39039b9055d9d951440f869e64535d4881350b17a59628862216a7d9e8bb6c39ada0b53999712840aecd808b07 :=
      ProjectiveCert.byCurve _ 0x1049728ff9c6a5220836e91339e11db67f40fe7066fc20ed6c9687a0aaa82377d0741149383ae52bd88de75c5cbe42d7a9f98cc2dc75d17ee81 0x1302bbbdeebb20188640653cd66464518cb04ddcb7db58369e57884b370418429a622c1c31ad9950f459c3ecf223d1dd1182292e47413378219
        0x9295317eb1c3d3191d4675c4771a53c71567bd0bc034eace2662cc1dd22f281ebb93ba2abb37c355599f3f2cedb889bad4c40f163851672096 0x30a799f4232bd8684c295d303e2790e9f4cc156708c02c7fab09b9ef198100e5ca4f097d838f5f83b416b0561fc5011baa0c9ce0d7c8cec10ef _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x28e7ad3eda92ad41fa9c18a72580ee6ae8752e7d82ddb2fd1c5c58858c137fb10ad05201298b76a4b8ff1d2def11d9d0a6c8c74c3e09e1722a553dc448ff :=
      ProjectiveCert.byCurve _ 0x9b986e86aae61c15d48092dba6e659021ebc20c319047dc178d5c7416e12505ef9358b165f1ced590970ca1b30b0162e31e9c4e5d2fbbcaec1311e35ce6 0x9b58d88f3a9557dc84243755262b36819681ffbdf36f83ec13ba375bbb4fb72a8f03df306517b4fafa7d877b36907607c3df696ceb538cb700b463e3def
        0x2867902b8c7301460e91a62d5fa2679cf06ebe0cbdf2b1a4efe2c0e4760f782bc6ef5ed4faaba7e960032ccaa2d36a5c751f3a7f7094a7c12a4b64f47ce 0x263a151ab2cd00f0949d7485cc0f17f7bd6c66477206075a8c2936d0a5d08cfa794aec75dda73b9b8a85d5dc80b4cb0791d013f7f8f97c2cbc0f74ea4f2f _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0xbd4eaa883029194ffdb620d0e141239f93351ed130c47e404e76a54ee34e7d296848ab37a06446206fdd54f7d7846dd29c5ef059b8f4c4f2f7942781e234d29f57 :=
      ProjectiveCert.byCurve _ 0xba4b02d38fab3a7ab457bf451427286512d404813c4669cf513853dde41a1d4b66c1632ab145e532052104b29c324497c676208aecf2c419d600a8cc90818e46fe 0x939c7a35f625ebb567279b5f0e9800fcce3d614e6cd3f71e4ebe23abc93d5c0e6901c458b89856e1df2f1588485b94b51c8775cbf4a2d924bbba1e37013b0c457f
        0x7aa109b224aa441f22d659092af38b40bba11b04de0d6e485562aa73a64766ce1d3c605592a03eee48dce8d4ebbd23c46a9877df03cb3d2647df39542aec57be56 0x2d989f2d4b2a9f0fbc5ffceaf05f2f936c6db7e410cab795fdd9c875a5c389a34543a7b1d3e015d61a06637ac62d37ce308600d531fdb8ff5d2ec7d13dbdcbd05f _ cert24 (by decide +kernel)
    have cert26 : Nat.Prime 0x3e3b611ac6c03fed8513d34364811a2098650837d2ed1f1190b29f7a3eaab60f171bf7c26d7214ad8b581164721e7b762f1c696b514099d30d88a2d5b9e12ba9297713f6b :=
      ProjectiveCert.byCurve _ 0x172dff5f34d813b98796c705942eac44c307ab2acba761159b4e3c24a6499b6d30c70e312bbac9dc71a5b3d7dc71767e4120b14ab85899720dce34350ffb28d7e71cf6706 0x22ea390bf6b00106ce337d5633a781ec872c460d0d279ca4f06749a2ff753a9edf1aded9751d42ba1585feaa9bb4733f13b55b6ac87f510735d18f4a660336830fcf6f698
        0x37924453ae94aa426d5703c87b01dac4a1dd57d321b5293d546f42cdd126f5df491d88d6ffef59e44dc86348099c6a4e1ada210b2843058feb86bd57653fc07eb8013f2a8 0x3ce37ade188481add6940aaf6b52b80bdd3cfb860b44044bc1ca54fa54598951eff421e9b3bd5d82a9bfb0447ca2c16b5d891d48e84bde0675daf7e5a5b7163b29cc40469 _ cert25 (by decide +kernel)
    have cert27 : Nat.Prime 0x46f34162ea1238d9c80d127b2297377103834619975941275d879459cb4efaca9d3ae29cf13471ea02cc7cc5b36e13aa1bcd0fd7f6f3e50b04cf075c9d5553eec72867ea2d01e3e05 :=
      ProjectiveCert.byCurve _ 0x46f34162ea1238d9c80d127b2297377103834619975941275d879459cb4efaca9d3ae29cf13471ea02cc7cc5b36e13aa1bcd0fd7f6f3e50b04cf075c9d5553eec72867c7efebe3e05 0x3781614a04a8d2b78ec108a85e74be71bc8ea38434e496680e9566d4ea0a6bf20e3d871325c320f9d5dbdf440fd11c859d6fd4a3cbb01c2c8d743ee21ba2407893d385607a7c4a559
        0x53dba3cfd0f3110006cf2c35ed29b8eef3a8be48888bc78c7f3e0a0a0bd7def4d08f773f46b3d6d1d3fdf716d9d082b0fec112e31f2860944232ae81f53a4427030aea88de5d6939 0xdb16324ab207956705ba59bc0611b4cf02c7c7290e2abf88c53e740de3f1ecc85c9b6fabce4400e6b3ccd46f7797d42e9dd93b0f85a2df638090c48f7018f8b7b246bf635b4a899b _ cert26 (by decide +kernel)
    have cert28 : Nat.Prime 0x4fb62ce0c1f4e64ec7bba2ae0e82db3ed2e4bcf8d9695561b9eadc570d2144f66af46e38f562d4006367dfcad13a4f29b3ff3594e2fcfef678f096dd8c603076804b7fe1949a99a16440b1c9 :=
      byOrder _ 0x37ed302b63031ac9ea4452687a472b20eadae501d5d14de8c6acf82075501255abe009fd31a908061c1efa1cf075d0a75b326305122e4d154e97c72057fe58f9190aaa61821afa327e7db968 [(0x46f34162ea1238d9c80d127b2297377103834619975941275d879459cb4efaca9d3ae29cf13471ea02cc7cc5b36e13aa1bcd0fd7f6f3e50b04cf075c9d5553eec72867ea2d01e3e05, 1)] (by decide +kernel) ⟨cert27, trivial⟩
    exact witnessOfData _ 457 0x5095bdd2a054e32cb8afd2f052af8e41bd183a82db5b1acf32024d0d09481845d61467c619230f2efc7ead207c1120b3baf60b5d2a91a0899037c9a4adbfe63e6ca753a23f49633c46e6d997c3fa 66254 0x4fb62ce0c1f4e64ec7bba2ae0e82db3ed2e4bcf8d9695561b9eadc570d2144f66af46e38f562d4006367dfcad13a4f29b3ff3594e2fcfef678f096dd8c603076804b7fe1949a99a16440b1c9
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert28 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem cases100 (n : ℕ) (lo : 89 ≤ n) (hi : n ≤ 100) : HasWitness n := by
  interval_cases n
  · have cert0 : Nat.Prime 1279 :=
      by norm_num1
    have cert1 : Nat.Prime 61 :=
      by norm_num1
    have cert2 : Nat.Prime 1716419 :=
      byOrder _ 761466 [(1279, 1), (61, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x20bcf3d :=
      byOrder _ 1048576 [(1716419, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 239 :=
      by norm_num1
    have cert5 : Nat.Prime 193 :=
      by norm_num1
    have cert6 : Nat.Prime 276763 :=
      byOrder _ 64 [(239, 1), (193, 1)] (by decide +kernel) ⟨cert4, cert5, trivial⟩
    have cert7 : Nat.Prime 1107053 :=
      byOrder _ 16 [(276763, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x95dddb03ba97a7 :=
      byOrder _ 0x86e49417300942 [(0x20bcf3d, 1), (1107053, 1)] (by decide +kernel) ⟨cert3, cert7, trivial⟩
    have cert9 : Nat.Prime 0x189665ee9c9ce167 :=
      byOrder _ 0x40000000000 [(0x95dddb03ba97a7, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0xef10cf0ac1ef6b4f0a56263600d1 :=
      byOrder _ 0xdebe292833d9fa56dcf73f11c245 [(0x189665ee9c9ce167, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    have cert11 : Nat.Prime 0x59a64da408b9c83da3e04e54404e61 :=
      byOrder _ 0x1000000000000000000000000 [(0xef10cf0ac1ef6b4f0a56263600d1, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    have cert12 : Nat.Prime 0x357a9443333413490b50fb8a9b6d3c54e7c6df624cf9c08d :=
      byOrder _ 0x347171cc7ab09f52ada1100805443fe25388a1fafde83d85 [(0x59a64da408b9c83da3e04e54404e61, 1)] (by decide +kernel) ⟨cert11, trivial⟩
    have cert13 : Nat.Prime 0x11e07f0407bc6960d790423923a0868bcd14bf5f5c655d2f08497e36a0f :=
      byOrder _ 0xae294ef59d06b72eaa9313205cc1a615f451860f6c49a578484750cc7e [(0x357a9443333413490b50fb8a9b6d3c54e7c6df624cf9c08d, 1)] (by decide +kernel) ⟨cert12, trivial⟩
    have cert14 : Nat.Prime 0x4233565aeca5b63a9e42353b97ee720890838d8b82686bb8ca151ebbcb5ed :=
      ProjectiveCert.byCurve _ 0x37442d91ffd654f3da1a8b5e3c47efefd26505a3b820674072ce697ad3e64 0x2a085386685023fe987c07ad5b754fb38f856391b46e0e792a91052a8aa62
        0x1ab60e7208a938996cf4ee294d13f1ee6501a8ab568c69c3c22392dd8c3eb 0x3eb88f5ae368c7cee16447ca3196ecd886ef230903a85c3cfadd62480d7cd _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x88c35ad62b7de29b8fd0fd29f2c0ebd00f28b7f2993f41a377d14425f1d9856880c8b5 :=
      ProjectiveCert.byCurve _ 1 0x5d5b1c04418559977233c6bb42e7458040e2fa2f9b2659f74b57f1e5f6d7de8e80f069
        0x23242b59ce6130ad178290c956919c06d23d5743f9bec16fd36413ad57e0842cc4a3c4 0x66928420a09e69f4abdcbddf7610b0dc0b5e89f5f2ef713a99dcf31c7563240e609688 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x19cb4f92b6da53e20976c3e2964a317ebc9dfd58a6d4d931f0dfc224d3cf03e2037d64279243c28a8a9 :=
      ProjectiveCert.byCurve _ 0x179c1d1fd3e82beaee7f840c2965e74a61b6df70eb1c3c8adca3da5a31a2f1662c4a9bc25f8efe4a95d 0xc73bd7da709e1ee49a1b649342f75469f37ac6ff49db96c1ed6f3633d5cb07a01ce16dd9cd069cd9ea
        0x38280a2e8c21f8fe94a3da26c2a48575b4023430f8dda553403f71f70e8a98ba2cf401bdbc3546f05a 0x480d43049a8fe71395f740566ac6851a3084e9e1a125d011df1e3c0ef87e98539bb4290f435b1e6d58 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x3678faeb3566d165393c6f6c62a26ec645132525574d4d9a0e20e3251fc24b360d5d99ae1b06a13f767b9d :=
      ProjectiveCert.byCurve _ 0x9d307fee094107c7417fcaabf04e8333f5979d439f2b31c20f1f9e2e2ba2af094aaa7e0c6fd043070e5 0x22a0d8ea6e714777cec38e0e2d7110f8e6393a9dca7409ab67fc29a21676a64c0d831922cc5dd40b09b6eb
        0x2ed52aa58ce110af35b7f13cdbb420886f5b60ec058a43b5f76cd9c78a2cc1088b5498dd620aaf3171c18a 0x28dd30f267c542100a0a599074a9944ec09e323a768876e051a0e6da508a66f3462b5dec8c76b830a4f8ef _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0xef7ce3291747899a872333df03a52204b0afabcfab52b4aefc76c5ba16ef34f88d18e61773191bfbd8cdea7a7 :=
      ProjectiveCert.byCurve _ 0xef7ce3291747899a872333df03a52204b0afabcfab52b4aefc76c5ba16ef34f88d18e61773191bfbd89ca4404 0x747cb0e6dad1f1559ac9c468f04d65d7e6e1c84d86ddd880c15f105530f6dfb6133fcbb8a205d40b7c66a0b51
        0xbbb3e1c1a5aa27694f44d7eaadf9882af9fb4c668c2175b012ee3ca47dfa240ee518b17f80621459249e8956 0x61508b9e52ffbc655793b0c4e0d259eaf6c064901f41adb52a12a733bd782a0d44c3ceec37205185e026352ec _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x3c1016c4c5d532dadb65f5e16cfb0cceb5b122fb18a1f10cbf828a3bf7503b7f720fdd64adafb0d1cdbd70238ef31d21f9db3 :=
      ProjectiveCert.byCurve _ 0x3c1016c4c5d532dadb65f5e16cfb0cceb5b122fb18a1f10cbf828a3bf7503b7f720fdd64adafb0d1cdbd70238ef31cf0b3a10 0x28192e537004427d1f01a0ac841403f3a0cd47fd161f383a7a43d8a7a7b9cb18ef907afe5a10b6b00f26fb866fe58efbc9f42
        0x267a48c3e607642137b3605c36922e6902d26e80959cb566020c1ca1b7022a11d7dba0fd3bd80bf24b570973a6b7fe9ead1b6 0x28ba588250cf53baaacea2b966a4bd01ba70c01ef23f0aa0cfa442794524c2556a34f77d13d916befdd3266c620cacfd8f0f3 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x801785df1893f495e95ca894324ec5462ae15344365568c595ab037616931b78caa7fd682ff47a4eabc0a00787c97864d90e7c6f4c77f :=
      ProjectiveCert.byCurve _ 0x801785df1893f495e95ca894324ec5462ae15344365568c595ab037616931b78caa7fd682ff47a4eabc0a00786ed3c656430df954c77f 0x48d2feb14a906e8dedf5bf82598e12cf7da3816dc809a5b49cd907ae8bab5c34ae09cb28617efcd4eb50805bed274a6ad57b0a92073d9
        0x4ecf152d862bb1472a0057251f6abd786c5c50abef8bc89ad59b970eb9919b87dcc6c63fd427e41abe03f2602ff1f79d8521a82dbcdb6 0x310a55910bdc71a8322e2a30427783fc20341a7e6dc06b6f967f56a56651354407d33a667652a395dbf4955eaeda93caa93096907c0e0 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x78160d81270ab54c8ac6de0aef29d8f1c8333e0ff2f012393c505328eaa300adfe7d9d0c8d0833e56bcfc7118c11b28e402b1d35073a67 :=
      ProjectiveCert.byCurve _ 0x78160d81270ab54c8ac6de0aef29d8f1c8333e0ff2f012393c505328eaa300adfe7d9d0c8d0833e56bcfc7118c11b28e402b1c6ae73a67 0x1aaa83910797d486a670813b7779815538c274cb0b3728279736a10ce1f177af6e10e538932b00353c0321a3f5f6a42673b4974909d402
        0xddb6f03a1bce73ab60d21461a274f9bf000e03f52678613ad7c7dd339c7aafabf18dbe9e65d88dbb213e31f995edf2554fc01944da50e 0xba99ca8f720d3f4322bb80cf1ac4b064a8ebef2fd2599314f0ba9d8fb947d8ed42d8658d79c69eac8957ed4ea7a2185dee9af8eaf2fda _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x3cb38d113dea662b69d0a6736a7902743c1625136285c190aecd9a2646c8b34daa78eff2fa4d5dd7a7475f4eefede15151af5182370a0ed0c4a5733aa5ae9 :=
      ProjectiveCert.byCurve _ 0x1424adca296779053cf12f54b66136bed250fd912b0ad50c6f32d8d1a3af454e53991911ed146467d4c1036cd91a1c527fd3aded1114809c17f8544192033 0x327f55788e91fae6e276c931f0ffb13d939b465c45aa5d5752594220d2c54fbec35ffd6cf8db48a36d6775b913457956dbc111ca326c9fd02f83bb79e7218
        0x1e331a6661356b173a170cbe60bbdce86e08449ea57da92211527c812a98c2bfd065d2172a711d99972ae950b79c0fc6a186d67fe89471a5f4329612edbe7 0x2d9bec58f1418dda242bd3d2fb07ada5cc21936a30a66aaaaebf9fc982b7c375c7da2ad4bdb4f562fb92bce23c9008f15143d5418c9439c4694a2218af459 _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0xac06d8485cf7c88c0860cfb8163df0746848c2126fb6100f8763ac5b7999c82634c6e6b829affb5d3ca250d9f8d7102d2a16728c8c80f440e9544784cb174b83 :=
      ProjectiveCert.byCurve _ 0x4a7b8487fce6cf93663c235ff8344c50a33a49f009dd6f541a92de18476f7699c1115c1549633c8726462db8e58db7da0211421ca14fcfc293ea3f12d6edb8b2 0x843a0661887c55bc0fea41a99f76e97bd8a31762542347ecee392f7e80cac4d9b5e3803b3132709b6f95c837541d01ddd7aee6b02645e8765fd1cda4e6f4d429
        0x21cab86aea484443f3ce78657067ce53608bda3d70b6cc35a77562377ce250e3a9ee26648c0588f521c9280ae3ab8088a9a91b6a38d76a1b18bf41f9c3ef73b8 0x61890d97588959d7f601424e7a28341519755dac03ab5abd56fc0eefc292da98f04f702e3f3d4c70b54dcd63a298d8959b0024411610b2e6b5dce2dccb0da2c9 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x5d6efe49a9b2a6207e8e75c2cf6fe4ea0fe9106765bbdfccc68e478254055188b6b68c5ba6d0622543436d53f1cfdcc3cac289743758a66123fc25ffdd63a099286ec15 :=
      ProjectiveCert.byCurve _ 0x438ccff24ced66e8096d9211b71b3da3a23c977e673f473881a8a8ec3354f264e35d4d5fd9003088f0b27181118bab1b6f5590162fedbbdbc8600a201fdf01a696473fd 0x58862313e64aeb1aacbe6e4aa4c8fc430cc1b9460e63c00122bee67b970b201e8ea78f88ee3bb1afb7f8d0720bb34028e7fea5f7438750d3ab83eb8cbd02915846582c5
        0x15de1c0874b6ae9215acc62e0e84a841d852e5af6a8e882952cdadd5df4101e18c5a376f13a0088da1cf842b0c9d829f8d3771a9c8e8fac9544a8a111f0effe281732e3 0x11883294b410f38fe469ec514553d6851fc17bbe758a025816dafbc56bcd4f96c40147454bbc50fec70268c310aae466a0d591d90e8bf60bf0776675ae5b6cc7994e7d0 _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0x41f4046568bd38f30a3069e4c1e50aa02a049237ab5bd1cf8aae6b23425b118ac75a97848185230b1ab6d7381781b348c2544319459c5cddb760beaec41a7d3cde0e71da959033 :=
      ProjectiveCert.byCurve _ 0x41f4046568bd38f30a3069e4c1e50aa02a049237ab5bd1cf8aae6b23425b118ac75a97848185230b1ab6d7381781b348c2544319459c5cddb760beaec41a7d3cde0c4e09359033 0x85df01365e771890ec562897cdebe5649e764a6614fc8034bc27fc48aba3d4d2914e6b33c361f0da08ea993579407af449418476903b83e7954e8dce812c51e0f6fd1f5c3d9c2
        0x4195e8a28810d4ac862d000ca447a67c17242a2467fd09a976021ab0d4890b1855fe5b2beab7f699199c1b599af87e56847dbdbe41b2f7466bead5d0dea7bcb53326587d878e78 0x41284ca0e22e2a0dee143c3338f9e53fe6e4f1b6e2423a821ba16298dac2db74f94e6d3794f2a9deb0fd8d6155391a84a5f398aa0cf147527f942d50c5edc06f5709d454451a64 _ cert24 (by decide +kernel)
    have cert26 : Nat.Prime 0x486825d9c84b017b2fd916c865975cf066431ed9ac810cd53f6c94747089b87025948a89264c25bb79dde5068e91f2adbbc840309a762249b9025fdfba6585648edabf814192e28a41f :=
      ProjectiveCert.byCurve _ 0 0x3972280124140389986556e32e7eccb2447322a4c5b71b026b47a292a0a8e1632800bde33357d2e0c2e31799f2c4cc6bb3462b99de8afdfab0789e86a30cc695c28bb2efe1696254b45
        0x51fb75f418544b9e06643d99cbaa23203d8fada6b8528582d723007e7c88019fd4ae0b59e91821f09aaa99f263a3759fe79422d983a7cc81a9edfba08a2bc6a2a8a90ecba99dab4f55 0x9c950b55e2b3553efbb49125424d5a40ec6aef361c77e47491635b06d6f0733f3c7da8328e5b19200f2f9eb3b077d7ac2a6e6addd9062571831818c2231408ecdc31323f94878e20fe _ cert25 (by decide +kernel)
    have cert27 : Nat.Prime 0x32799e33946cd2777d6b58a52318654716c9f55839653cf75804eb6456db6b079191a6909a2df5af2b5ea62dbd03c586d625f0294fe179c577e5b9c77eeaa1f45146061fb63fb4c4040fe63446efd :=
      ProjectiveCert.byCurve _ 0xeae8750aff2f04cad618e423487b198ec7d17761a0cc3cdfd7a04f6e3ffb1509a5c710ef47c3a7a52b5390e7a42e16d7530ab33fcbe3aee3818931a04ee49886406feecc15908c80d375018d7802 0x2a7c89ff0921fe16f59541cf0f2457032d10f0f7ba443e6dd13844f8c027685f24169452f8d8bc100fb249bb53fc319808a2a3ae5e2ba1159f842f374468f3ba658afc3a4aea8935d063aa5a190c9
        0x2056757bd3d3b1d3dfee4c4556d73e6452d6099837d7c85ccb30dc9bad1447064c447d190a924dba9b4c6faff3215a3efb8624f34a5de0cbbdee31f5c7b0c7bd7ade58799d888d8a5e022b25999c4 0x1800e72ac96e3fd37e1bae8597f283dc4eb9032ae2645bd86cafd92b5d6808806cc1b8b4b1e1dca8e03f69016322c9be569b2d7a4fa610d19432b24a3ac2d6aa406e2be15816604fb7ce3b7d915da _ cert26 (by decide +kernel)
    exact witnessOfData _ 461 0x911da6d44ab8dd1788949edac4e6232c6184a15da5030f471d0e24c079b6d3b5c282bedfbb4422579cb01dc37f6ad7e3a7ad1276c5a83e17b8b4761d8ce2919e69a9519b2bf727b38badb5d64be932 46 0x32799e33946cd2777d6b58a52318654716c9f55839653cf75804eb6456db6b079191a6909a2df5af2b5ea62dbd03c586d625f0294fe179c577e5b9c77eeaa1f45146061fb63fb4c4040fe63446efd
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert27 (by decide +kernel)
  · have cert0 : Nat.Prime 2467 :=
      by norm_num1
    have cert1 : Nat.Prime 461 :=
      by norm_num1
    have cert2 : Nat.Prime 0x1c78857d :=
      byOrder _ 0x1bfdefe9 [(2467, 1), (461, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 16339 :=
      by norm_num1
    have cert4 : Nat.Prime 0x5c3ef61 :=
      byOrder _ 0x1b1fb1f [(16339, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x336ebbea1b2e008601ad2dad :=
      byOrder _ 0x290d70515fb705b9ec8b0323 [(0x1c78857d, 1), (0x5c3ef61, 1)] (by decide +kernel) ⟨cert2, cert4, trivial⟩
    have cert6 : Nat.Prime 0x12719b0ffc3067fbfacdeb23d39e343 :=
      byOrder _ 0x772529f93123272f6e257652bd04b4 [(0x336ebbea1b2e008601ad2dad, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x18ac7cd9a576ddcbc793fa37543610428d1 :=
      ProjectiveCert.byCurve _ 0 0x1a402bc978007dd0c2a2723601d3c03d3e
        0x1290e90e9c2fa944630410bedd22bc80ad4 0x496986d68ad0042e8a0899a9b1c1bb2204 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x8873772bb0a5a719c5a09d2df08afe6dfffc48d19 :=
      ProjectiveCert.byCurve _ 0 0xa9e8380595704ef89361376ef949c8df00275cda
        0x3c2827992b7d8590d3b025350ebba5a69d9f044c3 0x7477e2a38ea84dcc06becc8c758050086afd3780 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x14b5c2b92e23707803ebc7e9676731907227d20c4e4695d5279d4b3 :=
      ProjectiveCert.byCurve _ 0x14b5c2b92e23707803ebc7e9676731907227d20c4e4695d4f657110 0x95f5801f9f33b6320097d3813ae215b3e6b3a3619930c6c250581d
        0xdf33d0e48fe7f2d836c3e965883ed7a1dd15b171c1f93701b5b1bc 0x11315c828249b90759af43eaa4c4368404fb2894a0f0df1fc668ca3 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x1f2e601008ee4bebc6e1650a8fd1955482ed165965d5dd2a41f1612829f45 :=
      ProjectiveCert.byCurve _ 0 0x1c9a5696a0ac8656acd3cc23911226e0fc9626001a86eb2e0c744f9721ac
        0xbdd61af579dc6e3d90bdf04c51f58014a8625ba351301bfd38bae2d1a761 0x1695ab9efe36cf109f52fb04a01503311ad4c780993512bc0a11a1f123b49 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x7cb9804023b92faf1b85942a3f465552c23656534d9240e6acdda28c125a1 :=
      ProjectiveCert.byCurve _ 0x32d709e28f791f364248a16d88fc1309aed70bbb06604dbdff5057b574cf9 0x486e3b008ee4de2be30b843ae529fcd6fc3470de421c4bf5e04467bf27ef9
        0x2a53c9646c41570fd739d9c17d1eaecc66bcf8b4a6788ee403e525b36d229 0x42d9bfee19b5df130225ee56cd50e27c4090d6c60b24004b97dc13d42c992 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x5f156d605d8fd324e3e8e0daa743e9079f171dd4fe1e6744c5236d78274766c471 :=
      ProjectiveCert.byCurve _ 0x5419b594d13eb7add226ba2ccad09eebcf4d75b4f0ddfaf9bd33976e9c128ca188 0x55a61dc822aae40b4429400a9c3445910386b4cbcdc12b804e983e35174d4ba107
        0x1c3ad47b125c59abe68802a4ae5a459941aaec53c1c4123a2ebb91698fc52437b4 0xc9c961a0197ab08dd1e6cb1c3b2ba92609ecc0a35455b47971b7399c61118f92d _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x3c7bf8d5fb3423bf68ec1cbc86c36e65659cc395986b04f8e739b1a5b6ad3948ccb649f :=
      ProjectiveCert.byCurve _ 0x3c7bf8d5fb3423bf68ec1cbc86c36e65659cc395986b04f8e739b1a5b6ad39489b700fc 0x2537f258bcc53f8649f89a501a6b863f8110812019c36ffe3d47782a8cbceda5ed011ba
        0x3ba6ff39c27a50dac59079cbaca50b95adb8f29487e3c8103969afdb0686071e4c9782c 0xa2c275dc411fc062c7fa16623e8387ce0949e92194189b242a11262112dadde892ad85 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x31da2e185e0bf976c37a9baf631313fd92c05b7f026fd442ad3bce000945a328311be4edd :=
      ProjectiveCert.byCurve _ 0 0x8ca9916abfee2edad5e9e2809b4450b108aaeb77d8c6e5b23d77debdbe592646dcc25ee1
        0x82fe85e1484d472072ad2639e24391e98e44ac1b0d5690da351740c87d7ebca5aaedf21f 0xac72cef35efc604447f2f2c77c0fbdbc36c6cfc7faeb11edccb734523c7c5069b22b9053 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x6a971b36aafd63756796bc63899151260f52d8bb8ffa70cc7bd5016cfe2cc1adf1d36a064ff8c1a15 :=
      ProjectiveCert.byCurve _ 0x6a971b36aafd63756796bc63899151260f52d8bb8ffa70cc7bd5016cfe2cc1adf1d36a064356c1a15 0x2389e793235178b99a9262eaa9f30002036b387b1203956994b91eeba4206605995201023043b670a
        0x28baff873867e1a0a897c6d640dc6a5aa076984cc8e01c905b41cce5e9c655bb51e5f2a5ab6ab8712 0x58c412924ed7d9feb531eeb289780ddd08699bfc26c20e4e8ca01d8df6b7da0bd9d06d8bdba7dd731 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0xfac91caf0c0c00057707f9a3a8a151c9c37ad144bb3667fb4061d71e176aa125526c8604638782880d3b54a67d :=
      ProjectiveCert.byCurve _ 0x5e2f2e2b362db1135e108920d74732c8cac799f47d8072d8246384a683fea66685674fb65d078f2bd558310bcf 0xea081595bb99bed00aa93cd434a3ab16df9c7d14957348a95a3927c23ea6aa3e9b99c9fa5d3abe6ea4847ce680
        0x1701e5f632c687b04807ed82cd7d643f154e3093b4d5a6c8bcf74ad381d68ea0e70170ab90b539c4caa215716d 0x9d3640d5fe1251eb357742c3016988344859dd5cdf1650626bf174e3dafeaac18f3c45da34b4ebb228503ef836 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xd426c153d4a0e6c49f81af1e8256f7c03e6d95a7b49f35f90d7ea6cd72f15d12d2ad43f456532a76833d8dd798695 :=
      ProjectiveCert.byCurve _ 0xd426c153d4a0e6c49f81af1e8256f7c03e6d95a7b49f35f90d7ea6cd72f15d12d2ad43f456532a76831b50c198695 0x3daaee2338b11441990c6aa3e6d3a615bb7ad81b459b73b5dc341e9a3a39afde4c2ef32642a5b1ff6f9242e0ff3d6
        0xa86fe13d68c5b0f68d04c79659001c28d3dfa8b07860ae3f6ba542abea4ffc823905a889aee2cb371430d9725e54b 0x57d9a06424dda424c14b63ff6b179d7fb8c94e1a250d4d34cb8ab37699304c2a66549aa27773e9ed8533cc9b0c8c1 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x3765b889e1317677745b931f0927af276fb11bd86499b443d44b1ebe588ae16f604c291a22851e11896d14f5cd0ab9912d79148b :=
      ProjectiveCert.byCurve _ 0 0x362c3491f92e1fb61f581ef7cfef84f6858526d4d999865c8238bf477577e7a15f02ffbcda4e271c9f7080e22019af72aebb6e97
        0x2b4a16125aaa111c4de7dc17d064c245c2576e0b9a4bed26ac5b449952ddf3390ac7d7cd715051cfe926fc3bc88011eaeb5e8fda 0xa423e9e46259aadd32d6718b5d7f1074d929360f62f6d3bf7e7fc3636529b86672a8c5a2c518a4f197303e1aab6225d414f4fa8 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x24e242b71794bae6fb97af8aeb89cffd3785568386b64c3cdc3b293422799e0bf2109375363ad2882a9f1632c8fdb7f8a66ea18379a630fb87 :=
      ProjectiveCert.byCurve _ 0x24e242b71794bae6fb97af8aeb89cffd3785568386b64c3cdc3b293422799e0bf2109375363ad2882a9f1632c8fdb7f8a66ea18155d4d0fb87 0x23df32f7905bf991a6f608cebbda307f5ebd3b03ab39eaf0d9290db0ed8b652320b9058b09d387fa685ae44173bc0daae662ccb97a113aa831
        0x4bc270b7c534afaae072647dcf5882641d0d70d6ebd82e3eb0ee11aae4fcc0c7a1cf8112dee02210f19848c364a88a821ccb3651c93424677 0x18ac68c3b92126ed58519bb46a70dc2dd4ddca5ef9240c45b968ea6d510aaf2d21e10d0fedffbae7fedb18dc3a81f7f503fe76db3894e8f049 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x704d9e06abf8cfa9e035d40cb479e6b4a0e76f9bb177cb9eaae2d90a129174aa345e6e5d7e2aace00f069a058fa2f74ab0c03e03a2895a266448a7de3eda26b7 :=
      ProjectiveCert.byCurve _ 0x704d9e06abf8cfa9e035d40cb479e6b4a0e76f9bb177cb9eaae2d90a129174aa345e6e5d7e2aace00f069a058fa2f74ab0c03e03a2895a266448a5ba6d7a26b7 0x476170cf4304efe962549a874abd16bfce569c4d1b9238a0e8e6a922550c31249a3ca8219b9a1f0fb9324f0269bd76c80cf6565b1c2d18788e2e5bcf703a5e2b
        0x34020526f846623c9c9e20513d8e17a4e4b5edc9ee31e90341798aede31fe7e1e0cf35a43cc92434b6a2345a177336220b33a751b37668608daff9673172b05d 0x579cdcf61f3c73ac35e2ddca801805f2beda0a097aeeb725d0fb948853d67a980088ba41f2adf8068149d45d92632f17dc6d815ba4a9798a0d5446f6e79498cd _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x885aed67b9eebea8b82b4df3356b3c3c2a15658d82b4872071e647fb25750f0bb297cd9cdfb031cef01fbb7a39998f2272dec9c0af40c3365282134e3d90ee1d73b951 :=
      ProjectiveCert.byCurve _ 0x6309f91fc0c7a4b939f467653de7b0523f2ad5ec84f20640ea8665415712c759fe78eeda4d87d5bd249a7e724d065b9f741751cfc7bf9877c4736c9570f25e45957b02 0x773639d32be23278d5e93603a5d107b12e48a07bbe2f52646bb5e2b3d896a563172fec9c57c137ade698962abf549d53043fffa21330706d0f3043bd7e9cbe875397c3
        0x214e9ef8568cd73ee88267071733049e2d48eba1ec22ac413f7714dfaa10f6fd975b9ca32921e29db9d963469fe6d1d1a71d881ec75ad70756c3b9a1b7233e30ed7a26 0x709305a7fa74efcc629e20f9514a39ddaee57d54fae244ed010ee7aec60be92bcff954ef9646b9ab742b85dbdbe15a8e41fc93add8ec62cff96c52779b50e53ec76c97 _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x1f152ec609617a3d3915dced220c4661daf07071f268916077b2b23c26aa98cfd04d951ca3028ce84f0feb0058f1a8de4a1a73b2797770e3fe36717ce1c31dc4bdd236b64eb087 :=
      ProjectiveCert.byCurve _ 0 0x1aebd9eb1d8c51d188b6ab14f36d8e8eff54aba72f2b6260eda04d5848e2f12915310c92109ba935da257a7d9bb26c400ec1c0fa7a53391d3cb2461e2c53fce5e3cf8017f6cc7b
        0xe56bffac3358ea188c1d8fffa876d7c734bef7230df99280117161f8ce73326b782d21891c66e1aaa60bb6c110433a65224d6ea843816763963ac206adc2718c360b2f240fd72 0x19d9cd20f4278a96adbab37c5cba5a8d971dfcdbb72ad65b449045dbc9d24e7da4faa9fbb672b028f47ded58606580ff3478667279b6ef8883d97e5100ae003b80a69adfe2492b _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x5d3f8c521c246eb7ab4196c76624d32590d15155d739b421671816b473ffca6f70e8bf63950207aeb73def48483dff6cd1d11caa28aeff0cc26206095caddfaa7872a0e51f24b1 :=
      ProjectiveCert.byCurve _ 0 0x108208039fb10f09c5bd0c30d7fa7a3f077fb6d64c245f6eb7710bd083c52b90b74a62b4467934217f9f8307a860b956edbf25091bf4fdded1ddcce6edc3fc80fed0288d580b93
        0x1124f2cf4c0e86429a8dbc0aed70466f4e6d48bb49c52a84a7b277819681dc8c544360ff2b0768bfbf8591319d4a43adda5d7bc0b0208f2e04db2d9e2caedf9dd2ad26b5db79e7 0x364458b743e9d44125d9e02cd05a33bd3039da0634db85f77bb78d12830e87b34ecd39d8d55b7cfc1962293cd9edb3608210657a894f313e522972eab1367dc613af1be90061a4 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x527ed36041260b3383a5b9d46295bf26b3884c42e3c5e881a35c9f780a3ac7b0b0bac787dcfe69b279d878cbcfd040e63ad9bb2001e979a5f9d82646402cd22dd5ae9726d3c4472be83f5 :=
      ProjectiveCert.byCurve _ 0 0x4c35e2c3b86d367042a059cd354ca50630a7955fdb04cb2fc59f01b53f85786f0362b654859d2b7431c5b89582160c92231c985e6d62e6fc83199f56990e90b6ecae6121ea4312cddd751
        0x317967930425091ce0c99b9a9d97a2552c5248c1553dee253e80bdbf1aa14e3d730b6eb24ab947b851529f1ccc803246c963b6e313d789f0935ac432699b99a5b969d7db7bf94c54dd6d8 0x46461c5b79de098ab283b1432492866356908cd0af10e281653bf023e2c9c68d085341ac9fcf3d9808fac5b719529619748095ebdbb3ec5dfac19bdd0742a01414d71876688ac15e4a94c _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0x472096e072aca81f96dab6f1b70fad826493877ed41d47241bed527aba6bb369a7419bb7adcce8b08c7c65fcf8c5160a90b84a17755ffaa949048a84933d3829df2ac78dcf27bcbcae8fbf770a715 :=
      byOrder _ 0x4245047533d401ee0e81776e05a126d7483b0c6b153f506cb5f0a955e2f0df0c2bfa10918af3ad22a5047ffa5d4d9bc330f29507c9a7d72b4369a7a2ce90f97944a21690e811dee9bde9a2b80e6a5 [(0x527ed36041260b3383a5b9d46295bf26b3884c42e3c5e881a35c9f780a3ac7b0b0bac787dcfe69b279d878cbcfd040e63ad9bb2001e979a5f9d82646402cd22dd5ae9726d3c4472be83f5, 1)] (by decide +kernel) ⟨cert24, trivial⟩
    exact witnessOfData _ 463 0x10674a0b9f32457dd9004cb4daa1c399d445edfd85d7088a19d8c94781c21a8e5baca7736a3b03a1c746285d493723c74bc420464cf7b484ce70e619f71cdc55d81193a97a48400cdb99f2bde934ac16e 15114 0x472096e072aca81f96dab6f1b70fad826493877ed41d47241bed527aba6bb369a7419bb7adcce8b08c7c65fcf8c5160a90b84a17755ffaa949048a84933d3829df2ac78dcf27bcbcae8fbf770a715
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert25 (by decide +kernel)
  · have cert0 : Nat.Prime 122021 :=
      by norm_num1
    have cert1 : Nat.Prime 0x13fd697e9 :=
      byOrder _ 0x276893b0 [(122021, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x21e6a004b9e68b5 :=
      byOrder _ 0x1453c7322c563d0 [(0x13fd697e9, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x9c5799898feb7b8255d09e4027 :=
      byOrder _ 0x374f390f2920c192979ea6e6f0 [(0x21e6a004b9e68b5, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0x9e0335a55b2253014f60ce11bb4a58bc97286b5acd :=
      byOrder _ 0x84290203bb7d32e2bd7ebc6f2984a5e8ba7b2665da [(0x9c5799898feb7b8255d09e4027, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x6bae65ede883fb1ad38d13397beb0c3aa386c8171540bf :=
      ProjectiveCert.byCurve _ 0 0x402f41833f53aad858f105e2b7796099786b91178239fb
        0x68ea569521c1807f77ebfab23c8c40952fc7a4a634d4c6 0x52c7a0012163715f87e505f9bf18812d824934b7f9437e _ cert4 (by decide +kernel)
    have cert6 : Nat.Prime 0x2dd029369e2d5bacd9ea0d38469700e9ca3507b0c4ce7474bc97 :=
      ProjectiveCert.byCurve _ 0x2dd029369e2d5bacd9ea0d38469700e9ca3507b0c4cdaa54bc97 0x7c266e8b9122d427fdf66e7640d2dc45ae687ca01a30cdddfb7
        0x160d96982c8301814e351fbaa910bf944938d02990083d7fd085 0x5090932a054543e69c0bbc6d744ac5eb5f36f301a37cf83047c _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x16560c863920d3d089c8f0cc9779d35b0ef6d8cb2a4777e9e62d19ba29d5029 :=
      ProjectiveCert.byCurve _ 0 0x5777efb694bc72afd3f31b529dab2a858757447358819f1404ba3e97709692
        0x7f3aaa40d7e9204f0e4b8b49a1b1fb2a5b5c3a24fbe8df5a1a47355942b5f9 0x13c86aec2a5a24ba788ba71e571deb3314901904dc7e216cbdebf493600f57d _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x107d873f182d3c60f5b959c70bd4f10a199056c40fef7ab940c5217e4d180afcb :=
      ProjectiveCert.byCurve _ 0 0xb5aabe57169ec4618d3553b8f0b826911be27f1a2459c9b537fd7c3ef1758bd5
        0xb2e72b3e2fc5a6a82d309aef7bff4b94ad40901526ab897e361bcd10645cdc6 0x1cb9e774802e5b4db9e8d8ae32c91d5fe59ba3c56bdaf207f8e47c6f9127049d _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x3ce736eb220cc9e28e6801f29f7a7d8e9bcc30f2b31c2c03a05c2380a7d0af42231b3d :=
      ProjectiveCert.byCurve _ 0 0xc24ea11b07001b4f428534496b48ce291f34a38b4c1979dc5054d74e890337811c05c
        0x35147036e4d25074d498aaeaff7d87980d5d12cc66ead501a5fe2395a24349d54966f5 0x33c70ebabb2b892eb9660b259525d6a7e7916d11ab61af44d2b775ed93a2e9a3eaa98 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x2528c87fb0319c052abad8a7790061fe1608b0fb7d90f1072d227a3cc8f1c030248f71bea9ed1 :=
      ProjectiveCert.byCurve _ 0 0x90b69d6b3c69558c1eb5ceca59148ebf04f607cd60e2fb47ed5585438b13b48c6871e29b95ce
        0x1ee4aa14f360b831a842539284b3f2f995210855a34aaea3d26a2fb7a663d778c50ea844593df 0x3a9af524d1a5c34c9cf64093717e9d2338d6572875fe0d4d09058a9717a8edfc26a0511be88f _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x18c79000b1d2bde55c7860d22b487692f5629da38e8747929b6d14259dd8006b34f95d76573fda82ab479cb :=
      ProjectiveCert.byCurve _ 0 0x398f47e237612d7ed0d1642dd5d8f01ead9b118bf2006f9a7ecb6ea0ca5a25e144f8ea8db838b0c4df9100
        0x17df1ee436a4ac2b4e1bc69060fcaa0a9fa47373222b4b0cc32ad78ade477e6095407b5423c12aad58d4fc0 0x5e20175408cef7b04db537b0a7f0b5814bb9da00f416f25aa120d313af8c673d94d1bcb7ced9d69edb9ffb _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x1f6137abe1300fd9e409b11c262fd3a83a1ed2008f0dfb12be654c5d46ed07f6c1478d966fd788ab8135552de1 :=
      ProjectiveCert.byCurve _ 0 0x982522d284019474dc5c40f1ea3601150670751e6115b262936572e132b444ada2dbd1b4b25c3c8a764e69a7
        0x1373e5f5161c4cce1b11d0ca7cd57f1805d397ee2b013970ea9d5622b56114f42e83ee86decf0da281899b33da 0xe2944486d3927d943ac6e92e8af1a5af58818cfce4b24b34e3b5d439f68ec9d0582c74c6db0aafd661b6d24ab _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x7d84deaf84c03f679026c47098bf4ea0e87b48023c37d9b49d7bcedc94cd15dbc7914e03899646d27d656b37df :=
      ProjectiveCert.byCurve _ 0x7d84deaf84c03f679026c47098bf4ea0e87b48023c37d9b49d7bcedc94ccee08da556ae4c5fbd4a6be286b37df 0x1294d21e9b82cc12072731991f257a51c4ad272510e96847f985a8b234523d3db4ad86fa82363048b856447bd0
        0x16c98bc6ed6b17475c8002892aa14c49d4d69f558175ed15e93f79565412f609829c6691fe7aece2c534c0fb0b 0x29d51bcf6172e1862e5c61116c2fa968ef0d0001cff2d7bd2f4e2af9f2ef3544526b8fd38e6d06d02f1dbf967d _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x52f8a99773b778a97c38b05011e84d80bb4d25fc824047371138e164a6086617437ccaea6430c0c0dd696d217fb2e1 :=
      ProjectiveCert.byCurve _ 0 0x25cbae176db262877458b79e7c396d5639c0a3a8b60f4d59e61055a4c29c12eaaa5af0360d86893cfd523c701caaec
        0x26559a618d8a4841a7da0c9f8b25252ae6cc1616d6c8f5f801ef865dae58bfc543c28f9a50ae3a9d8c85a601c09bb 0x442a0c0912baf8544e6ad61e93ad20e357069068afb22fdd17c3f52cef75e0cb655f821a439515a70dfd2a5c1bf9dc _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x25bcb0155efc5df22343372443742dccc958795138de73538acb7eaac90cda44b9b06bd04423f40aef99cbedc26557bcda9ebad550b :=
      ProjectiveCert.byCurve _ 0 0x15292ca5512eb116efc0473c1fa8bb92ebd57d62542718476e7045401d452c12ceeb3aa090d1e34e05e5bb4876f5c33d85f008ecfdc
        0x22d0121f146b08ca343e057f62393a8b807596cbb8d8bc9300774a030cc28cd5f6857467a5105a7305032afdd405cc4ff24dc0a471f 0x11dfb0d859a8d90bf43b90b6838304d4894a61a5ec6198debe204deac59ccc90c60cf88e7eccdaea720b39b3f12a6951f61451af44a _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x206e6440be8fe251e09db182b9084ca59adb277abf00e7c637cc4c7cc51c2e48de7183805bc18e8d6262e5c51a3e9aac106c9ebf706ecf7d15d :=
      ProjectiveCert.byCurve _ 0xfc1ebc1a6d0e9a57732cde85fd2dd73a7cb19f4d01e7f89451367b1acef264ebfa064b78301bf1df7cd8dadbcd0858d1aa18c8fe83d8a0fc00 0x1d554547fa42590a9691230c2ee32dcca85bdff0a04ea50e040985718aca5b84dd2f7efe963c777b74a796db49306aa128bfb51f197a7d1e879
        0xb5b9fb2050a3964c4c6f96041b2772680d5b9f7c8c4682474da9809b893c86c1ec6677e0636d0735dbbc3ec238f66d0336762c968d269ab33a 0x2cac8c7c2dda8f0a0159e7141824eaed43cce2988d39f0a4023e073fd253ba8f7a362d5db64575c119f1548fe8cb7215a4f296115e6d71740d _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x83fce9059f53b1574f5a630a8674d2f89f408e169c98ea253bfcb55eeecce75932cae720621bfed44f50dc2e3cc74d65898c98a89741bf8d95a66589 :=
      ProjectiveCert.byCurve _ 0x49cc00e883f38b49ee8c11eea0e825de9974d9dc7b2dd91c2f31106a5cf49f6ea5f1252c31b3b09a0eb3138d3628e732abe1a5d725aa9501ccaece99 0x4e16682d3f05262f708461543bb370aa9e6f875416942548a09a6e10ab64692c6f3fb4b0f8514977224938eb0ac7b0b9a223512a05ca5d61685ea09
        0x82f26ce166c5592d042f9bfb3fd6e280efa3d4b357110c8bfb90b0ba0965979f2e9d33a694c0e168cdc362cdd6f005c914cf6b42e88cb94761f96dd5 0xe8c3a0746d8098358339446f9632b468172ed0e885ac4424332e93d247611faa336707d0c1a138e9027722841a7998cb76abcb45c65caa2f23de5bc _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0xcc1ab8d791c18bdce3d5e5e7e6abe7be3743f3b93768f714542368f82d8718be3d8c2eaa5a1a8c26caa23b846cc1131a9788864bf3f0cb3c96f2e9e9011 :=
      ProjectiveCert.byCurve _ 0x99aea85bbef66874c274e09116f91346da1fdcf02e95ded12cbf357662907f9b4f62f48d1a682a110d490395fc8144cff5d7ab0d20df9741bdf0c781cde 0x47947458497cd27fcd97115d2897604400096223ff6cec0e6855263f135cb91fba4556683f4ce5c2dff53f28897045d956d996dede571bde02225567b68
        0xb40d3f11b385bc08613cbbd1f17d08bf67a34a76bdf3be1dc8b34c5edb771eb76da6632ba9bcfc6c35f89abc84cb37b2489d4f1f478db6fdc88a651d793 0x92e05fb049988eb421c0e9f51a9bb1fb30ddf12445c92e9f51c48c93608c1befbc7c346c4f7d79012f6dcfa505ab25fda041758eb7518e1804a7a3b878d _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0xf929b557ab01e224b1b396c97a7dfc44297d999d17946a0533e63a97217adc14722ea354dbf56a0035391fa2e5fc20db30cdb81debcbf5fba15bd1750dd17d541d :=
      ProjectiveCert.byCurve _ 0xc04adb9e3d6058a58e60a1deff2bd0d01fc2c514fbe2f8fb398160cf5fa4c3a710719fa6ec553ee36e363248337b57aa657cab87c0dd90147877b7bfb3b7dda60 0xde34c22843e81aef532cbea4293b0e645f98c7b966ce6e2d7985e2fb0a3957778ddb91bf338bc89f0ca089482c5ea248faed1ce22597176de5bab849f3fc2b4989
        0xf304aa265c0e97c5afb6ede235f18ec9b658485c88382d64cc6d2a07179f7dd7d1c91386e706784bc3c352d8b93130167dc2c682014d78042d26eb4064e4cf2799 0x8e6f61772bc2fd58b39094519466341e0f381fde07f16dcb64ce108e568fad43313ca20081eb5d4989787036e0bb9f355e0f94ddaa4a902e958387ca2711d4a561 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0xbdb9e7d2e2d80241c494e6665e913d457974226e20e0ac204efab9375ea51fe4370d7ae5d11e111a4e2965e213347ed44360c35f32e32129e6d343fdd1ba9a00c831b63ec70f673 :=
      ProjectiveCert.byCurve _ 0 0x4130aeec8b9c9026f9b422c36fc0b988a118bb36cdbd5b8b1abdb1b1a99dab003eaab4d255f96e67ec144c6d40b22ebb927efc5ce55cfde92f2154d2b11d24f715ea678dae7cbaf
        0x29e39b20ba7b4b50e06ed566fb762ea5dec05b664b10ccea06ba5d6794a31ff7273d4409b291cc6c847da6ca78876cdcddb6c465ad40a85ef71c2de8819159df152508dc4c4bea5 0x13bd6169a91a0151da736fa42ce51af366540db81a70bf5a9a5d88a332c1011fd86bb80455b21bcbead0b7d780d9e4d95d8706dcce7e74f44237db8c5d1ee543723d888939bdff8 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x234dbdd2f8ca25b85abd75eb359ab78d904717eb1fd7121d6a2b269de1f12dfb2a8df230e0b6063bd9b4d28603da86afa80aec7492eecb2e5ec932a66f9f9acd032503956ee1e76b21d67dcb :=
      ProjectiveCert.byCurve _ 0 0x106bffd4a4a2532b3b31da5cf57a2cf442e2cb62d6279b96a67c89e656f16c0877eb549d565daa83e565f31d9b8f31d279a649e883286b809aa2bd25b2b50566755c3a5003cb22e90d39cae3
        0x983e31d6f2fd1d78cb4ae5531e8ed6d17589679a6c5d9f10c6744a6a00578670e4c9801b0844c6745e2973f27c7aafc38e755391503474b1de92e2ba3a97534ee58472da354853abf7d8b6a 0x2111bc3e93c12918b8632674034e0d2f1308b2ff0d99e97acf1c802e577ceeb286b0f993f4c644abbeff8eb5b60d7d5689fa7fc7685f7f14faa907aa1079ea8140e117996552661f0afa4c75 _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x27a2995a8d7615dba6dc14e46a9c70cd4bbc2a0a978db2d83d0ba324eb96c5ecdcce5e3a111fcc2d7b77ac50fc929a1b164b2ed8c8761fd7a002eab89e402af7d765079df3e6f100bce1bdcba97886d :=
      byOrder _ 0xa260cac4738ff1fa81347966c07f1b37fae3095b1b701fd43901cedba8ed394f5dcd9513e2585153c6597b6b05121d6b271587270c1943b719f193b065b9e8da1c906659443c0d84036dc013695129 [(0x234dbdd2f8ca25b85abd75eb359ab78d904717eb1fd7121d6a2b269de1f12dfb2a8df230e0b6063bd9b4d28603da86afa80aec7492eecb2e5ec932a66f9f9acd032503956ee1e76b21d67dcb, 1)] (by decide +kernel) ⟨cert21, trivial⟩
    exact witnessOfData _ 467 0x1dec6c133368b4c492db8bedead517d19e3b91257b274493ed26772d71b51671b13bf5778ac9a7a01e84fba22c8f96448f36c6e03e67de4e4497f3c15dc9a5f09928105e2a11ccd77499d5d0706b15edbaa 49478 0x27a2995a8d7615dba6dc14e46a9c70cd4bbc2a0a978db2d83d0ba324eb96c5ecdcce5e3a111fcc2d7b77ac50fc929a1b164b2ed8c8761fd7a002eab89e402af7d765079df3e6f100bce1bdcba97886d
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert22 (by decide +kernel)
  · have cert0 : Nat.Prime 283 :=
      by norm_num1
    have cert1 : Nat.Prime 107 :=
      by norm_num1
    have cert2 : Nat.Prime 1816861 :=
      byOrder _ 1536178 [(283, 1), (107, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0xad44f55 :=
      byOrder _ 0x1336c2e [(1816861, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 194963 :=
      by norm_num1
    have cert5 : Nat.Prime 0x12e9ad4c9149ac6e9 :=
      byOrder _ 0x54b8ae02f86ed3f5 [(0xad44f55, 1), (194963, 1)] (by decide +kernel) ⟨cert3, cert4, trivial⟩
    have cert6 : Nat.Prime 0x17a72e0561abc3c2cc6d9b2ef1bdeb :=
      byOrder _ 0x157a4d9b51f1f15db1b15a7e0aafac [(0x12e9ad4c9149ac6e9, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x9edaa2cf74cd2ea200e499d42d7c2619e690c945 :=
      ProjectiveCert.byCurve _ 0 0x8483bec0ea82ad659775b4db4e0f9e16188996cb
        0x1ff6b48a35b0a8ffd040d93428bace8254c2370 0x9722c1a578c1c21433bb3c062eb142f48d52bd5a _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x21ce3afa78abf7198c1d889d451d32098bb7a154912cb7f :=
      ProjectiveCert.byCurve _ 0 0x153c3a9db252aac04a6ec3cbc1f8e42a644e3da1a4e3007
        0xce6620225dac86b4a3c22aba9c4407be308a892fcdcd6f 0xd7dc87659765b06b587ebf657f0b552e85e1e090012f01 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x105055d8ce0ea30cb86c82d4bf0432acdd1e8f4ede1e5a385a9f :=
      ProjectiveCert.byCurve _ 0 0x978d0d64db9a4478adce8b4de0d506b00b2f37a3192aa36ff42
        0xaad36dfa4715c8d336e3b72b4b9e6f6e958bd3cdb9c114c806b 0xc552f1d630d7bb272eebd870f97a4c6bc744b2b459f9aa7f7f5 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x658b5ae9564f414aac6b83b5a3dd0e2e3776fbf008547223d50fd1ed :=
      ProjectiveCert.byCurve _ 0 0x4d22b71bd041a717c0a17d3d5414df943c18b9fa2d9c339934d5d416
        0x10b872843dd8b5cc826fad8e701914aa12feaa0842faa9a2c75a4536 0x40b7b1d00aad38ca60cffaf17466b83cbe24f2c563b1ba333916efad _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x7a2bc8b6bce55c304c9765abb6cb02b6ed1253a1c1bfca0827a8a9c777c9b3 :=
      ProjectiveCert.byCurve _ 0 0x3a9d946f2fc271b43781d02c42a8b1f830f6f1e909afeaa025cc7019308dfc
        0x60ef5d7aae37881068c7c7c5b1797957d247b248b10f229e4f4feb9d759dfc 0x90dbbb14a7f026b70b97247f09d177b3c77b884145b6200fae9ac33bc603 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x4dd32bad6293fdc1088233154c4565b1550d0f1bd83e367375841c6e2309bedb55a160d123 :=
      ProjectiveCert.byCurve _ 0 0x98e7a1bb9d6e839f824efea666b502fae2ceb847747026738bbdef5a2b108a9021526d85e
        0x2ba771a291ca19c0a205c68992be6ddea4731c1cfe26d370ead1f6da71658d457017b51f5f 0x47b7b397b1b3a68c19b6bd4af99e644dcebfc1a570c94b166d85107487abb9460f82f0a244 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x37c0b477cd5204254ae546705741b704869a543e17004925a46f0db28abe48a91e77e4613cfa6b2fb :=
      ProjectiveCert.byCurve _ 0 0x21249250dfeb35c617ea8fb20c743c4d254ff23fba55a7278b650b033040395eb29b0b5ef0f570725
        0x189a93d8090f1298d967443d74757ff9ab7bf170eb5e6941634659dc11b8afd87464b7ed89bef9114 0x1ce8a96d86e82813563dfe9910ccbdb67eaed659156871c7aa9865eaccae847d9e054703032c836e1 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x6b5cb9bce129701808cca08dc03944b9c13b8bccd512eadb2059e7681078afc3e857ed99d840f1451e9d735f :=
      ProjectiveCert.byCurve _ 0x6b5cb9bce129701808cca08dc03944b9c13b8bccd512eadb2059e7681078afc3e857dfd61849a36b50fd735f 0x509a2e00530aa7547269bcd040b490a391f55cf820124c86a03e560089ce09a61fadf963fa17fff2334f8d20
        0x32e933b7bff3efc15b23aea80f139da5fb3c5f6a8712c22ef037f5cde1957cf412d50117338c7bca95f05385 0x3b47280b10c8ccfa3a62cbc304132fe01557ba315af271a52877cc8f31eb52dcb4f0489ad582869fa5fa4173 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x21e6c332f41d7f8314cd49c9d8df87a4945f377e904ee23165c1be39bbb44db9da4cda36c316f329cd9ea3a1d673c740cdd3ba93 :=
      ProjectiveCert.byCurve _ 0x2df0b1d5fae2c4417807db544a817afe56329d0b3a7e6cbe9c6be981dd4e74c6682f2eb3907814164d7974446e6e2163c032626 0x4d5ba047a4cdf3adf04166f861ee261f46d663bfab11f01e2b3d400ea0c7fb8adfeff48cf38141a8462d382e3ebd46362363a11
        0x16192954d8939cbedfd7dca06416a6755eeae7fc5afc783c3846366aaacba3eba554a98efa146ca9ef573a6c9764581a9eb9fa9b 0xcd9a9d89e0b0ef90e38edff5bf226211a7b09050cca3d814badedb5e0b1352d1a61b9657d103ce8988dad37513e34fc05a8191e _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x1335d40708b528539f45bbe3c1193f58929f6472957ab7bc8aee5ddc691aea735e22055ca62a219fe6af70c885ce3befcd6dcdfc5e3d68b :=
      ProjectiveCert.byCurve _ 0x53ad6a0367166accedb04423210eaf6c4ff274dbd57784e20919658dd6183789963d1178672dd2b184a40c1d67a41c2002adbcfd453577 0x2beaf509d52fb8576222b90514816c4f1499b644e5b5474c49d54a96743aa855aa96f857473564256cd696f64144dc68c416403fd4ed6
        0xc3a55a679aadda87ea307772387e944bf337e2857cee5315c52731f921b2b4d9e204217b6f46824df208545a7bae6374a926e5438ced7 0xdf648e8019aff5a4a25842c54875c02102897e86007aa2f1ae381e5e4f90950cc5a19389c3ed7006ba6cce1da5c2c132260d210525d41b _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xa61ce78ac2c53dc33113a57cfe898430704ee4d5aeddc6e08059119b727b744c1807319e24d680a263eb356af12f86cf9fe4eb23ec3fd08c1ad38b59b :=
      ProjectiveCert.byCurve _ 0xa61ce78ac2c53dc33113a57cfe898430704ee4d5aeddc6e08059119b727b744c1807319e24d680a263eb356af12f86cf9fe4eb23ec3fd08c1a43fd59b 0x23c3507c12231df6e696882ef116c477baaa139fc7aa273611368d8b581d248fcf84d04a9bd7d39ba934d4c8fdb600ba959d20f598436c340d9f65577
        0x33a1b3710fed7586a708caeccb2ad73816fb0df542d70b1a3e8bb7ae12f74f05c9b06a8609ee9d4856b24874584ee18d3fd34141b56c70c647949b31d 0x46ab10c8e0932e048f6e8d5cdc598d1a121d0b375104a7e25746ed93370e78a8781efb7545d7cef8a842419f4e0b00bb24888ea0b7ce17719e206de93 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x790205a2cd1f817f8dc42298bfacaa0ee0336617abe4ef29b5066f87ca24b9ec4b30337892d6d23ec452acf3d3e2c46039f760f4ff188c91793bb22476a12158d15 :=
      ProjectiveCert.byCurve _ 0x1ecec9e02af3f406ede855ab5b08ef8b10aa641de993406c16385e19b1b7cfd9d684cd918413540804b0831d5e58777b8bbedf3c772a70fdfe6208741412d59225e 0x11a933a2b73323f4493d3a94e1c97392c33b18d97492aba23013d090b355077ea18246be7e0718e7939f2b6771186e5a9b73b531e88495b1c19cd533d38ff3ad429
        0x6e89b5e057320e4e3cd9aaad739463069deb11d089dc57f75214f023b291a4af41ffffeca032420bf9cc968991726781402b1e1de7a9c94e3f57fc8573cc02638e2 0x42e425c0a9658fbe055f24f96514aeae9765ace1bc1ff5958dfaaca2564587ccee9b603ef0be3a277949fe2471cf1e7636cdf30c993ef64b5386365ea3cf097a978 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x1ddc4bbc08760248a5cfa239896c6f86e3bb2ef55f5ee2345eb7b28d9615c8111b1fd3d9cdf5465d2d39f2806a67406e9ec38670c214c35741da1a2a5a9109714b029e5 :=
      ProjectiveCert.byCurve _ 0x2778562955dfb4085ab19c21d45c03b30589aeccb4a887eeed50246017353aabfe416fa44f8d198a9ed745d040bfd7466a939de30d09ee5aa61e1644fb3703cbcccb30 0x1b4f9f1903b1a720757dde8970572168bf7f3a8226f1cd5f99b8e0151f66b8031f3d64fd7f62963ff88c7f73c3356c8d193ca7ab392aefd9a8847756ce1dc3dbb9b1267
        0x19156d059ac946d791dc5fb8ec77d73849a93bcf50319b6ce98ea060df10113abf7dfac0b53c915e04c540e9e2e69aebad15d53e493d9a514657bfe625ee463dfde91d6 0x55497f3ff9e1bfcc281a77227d92486f526dbe3b46bdba1fb91caf489a40f6bc765f53ae105b1999f18376edecf7dd45f5d930a91111e244e9770a58813b1cf9bf2435 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0xb27fb25b15104e8f4cd34c031bb665425943a1f2212c1dd70cb4344b986d05cced55e96aae7e6a8db9a5db2255c0a263e71f5333062149f736670dbb13f4684cf00ef24b3d6756e50de7b :=
      ProjectiveCert.byCurve _ 0xb27fb25b15104e8f4cd34c031bb665425943a1f2212c1dd70cb4344b986d05cced55e96aae7e6a8db9a5db2255c0a263e71f5333062149f736670dbb13f4684cf00ef24b3d6756b3c7ad8 0x7fa1bbcacbcf8af51518767f5edbb98142e0bd736df484333ae6eb2c88dc90a86352c10ac39512dd336d2b7c3f26b43b0d6a641d04c47963210a80a0858462b7cbd26668a145f075d3789
        0xae08e5f752e6a2fc0a75930a68c3de3b875404811147e8d8f2a962d123fb434af3c1231d44c6c1dc4a05797affdaa2e908361896e388d815b3555a2a68b16f0e68211ea047b60917c00ae 0x7801aa939a7efa339eb9863a0f0710c1a2132ca8aeab3ce822e42a37ff6391d0721e4324c59b57410fabadc49163876608e5c1d8f26343d80885eb1e46557278abcb17b725cda40154ba8 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x435f72b1a0d347a6d65f4090ac55b7f82af1270003c546c34b2b843d0868265079148d39e41c3bc72707941fe25099953c7feb7d961ef3a6148220dfed15dcb3ac1b5cfaae634f7210a96ef3 :=
      ProjectiveCert.byCurve _ 0x5d3fa854f183522201e34e659f5b39327589bf50774132679fc833b6d855b231398e468d90fe9afdcce9cc0fad73d422f6cae86770ad63f2ce0308c8fee910aa2367c71cef815eddf0b6a7c 0x41367cbc65947ba50211e5eed8f6a2f11be45edb250447c529b2d597da5cf42708967101b250dfc94fd8ca64851cf83a1d94e0b46cf5239f3e08ccc029750d7ac04c3da9319539cc681fbeb1
        0x3f66880dcbc2fed2baa1772106f32527b439a4aa36868b10bacc1d313f9b2aaf15f579b47c94b8c76ac069daad2237066c1ad9bbb4b5a8e3450d130cf29532f18d8d8d6449e5c6bce9a2fcb9 0x74293335cbd74e3dceb5c66f0e768377323c0c081c762c0902b4b439abe0a0fee0ba9540acff4aa8a41a981de3fd110eb566b2fc56c4b9089cd5b46a2ac838f907799c33dfc5cff7f74d42c _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x11a1fb047d174bc0aa1aede5dd1a6f25f33d1d3500fca1851cac639bf93342070fb060f626b36515013ec16204ece937d9360880645fbbda093adf3f3713bcf1dfa6e423fed67cb1205cdd4c0a1 :=
      ProjectiveCert.byCurve _ 0xf2be9e0698a5f9d8e07c1297796ecbebc4d8140e24bcc9a4aa67a84483dedab5a65bbf83fc4616334d34f50b81fb959d0c2128c8a4806bbf4a99513eba1793c1d20b87d2e0ed5f4b6f294d2327 0xab37edccaa20a5ce067b48e2a76f29e899e2bd63e35f175f1f4f1a054f206a6b83804390c9d2fa75eb86d325a5e65830a9a066703ba0f74afe722d18e28bc728374bcd9fb090f17310cb68ff64
        0x8e2d1863e130af8e6ad2a2085bc05ae9493681c39617c9254dca5186118960aa2599b7ce61dc2416e2b7f901c427fdd7be63a73370e2ea2a02d7eb8fe9c05f358bf2438790b3339797987c8003 0xcd49f48eed1b80b9b5585863be3be491a4c381aa41f337db030ace1f039c41e361a5edce1849a1c0ed592d7591019b13278786fe8f5819dd093717cf373232d538abd2888e20cf7d2a12a63127 _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x28bedd9c8f4f24fc6513da5b7abc657721e2e8cdcb17c6fd28121aed1c0982437131030ecdcdeb4459b093be1081b3ab1dddec052ff1788605f41a8083b58c4cab60168f6d9082830d58971f060099001 :=
      byOrder _ 0xe68e84f3bad3825f3d32d03eeba7e786fc89dd271df481afd318f276d010d9968fbbf96a6bf9f55fb35535393b9a8f25aff0a898b5682e90c65a4d580b436e896d8710371d801e1868fffc2d36326658 [(0x11a1fb047d174bc0aa1aede5dd1a6f25f33d1d3500fca1851cac639bf93342070fb060f626b36515013ec16204ece937d9360880645fbbda093adf3f3713bcf1dfa6e423fed67cb1205cdd4c0a1, 1)] (by decide +kernel) ⟨cert22, trivial⟩
    exact witnessOfData _ 479 0x37fd5e37ed30ea3bcec8cad22a64b79137117495216e7950c8baf8fe07c1d4feba9f304aacaf50a4991ad2d47160aa2a47f77e1d94c458f472585116ce7c4d7d2e91f6a030b74e47232bd71102585e07d0316 90055 0x28bedd9c8f4f24fc6513da5b7abc657721e2e8cdcb17c6fd28121aed1c0982437131030ecdcdeb4459b093be1081b3ab1dddec052ff1788605f41a8083b58c4cab60168f6d9082830d58971f060099001
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert23 (by decide +kernel)
  · have cert0 : Nat.Prime 27239 :=
      by norm_num1
    have cert1 : Nat.Prime 15473 :=
      by norm_num1
    have cert2 : Nat.Prime 0x2f1a537f3 :=
      byOrder _ 0x40000000 [(27239, 1), (15473, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0xb279c05febf :=
      byOrder _ 0x72b1a6ac80c [(0x2f1a537f3, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 0xb4bee0ee423b98e0af :=
      byOrder _ 0x27c84d424ba516a650 [(0xb279c05febf, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x14d9f7fed8dfa50d4a9a42236c3279 :=
      byOrder _ 0x133a767d07e1380505c4a872dea354 [(0xb4bee0ee423b98e0af, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x3f11575e8dfaa20116bc0a1cb0ed85e1de93 :=
      ProjectiveCert.byCurve _ 0 0x832d1130d234df259517a644f63cf186a3d
        0x1e59b9b5cfba5eedff6f560ccdfee6b09c1d 0x2eb78316a20efcbe6fa7bba379937f9dd447 _ cert5 (by decide +kernel)
    have cert7 : Nat.Prime 0x4ee8511b87ebe9400cfce1e9e239e1ea6d1fd7b7f8ea59 :=
      ProjectiveCert.byCurve _ 0 0x30e41b63eae5967400b2ad20b2dd8c1d06ab49066139b0
        0x4956b55f7550ae6b69f9535ddbd849b42dd2b05806b9ec 0x1d519ed95cbe48f7b4a4ee2f81f7fd4d20afaa7a8ea8d8 _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0xc85e6ffcb9c939b2bfa3d6319cb9a877d6c685cd5c90d8a96013 :=
      ProjectiveCert.byCurve _ 0 0x202581ce8a2071c0a3d662bb66790fca0f640c66e561833dc4be
        0x2921049aa5b67a700b3a12f08c7eaf5548fa8d53f31a90db33f3 0xed796847f8a2a332aa3d6fa318902ff653e1cdfcdf7c43278e5 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x42f1b36d2fb4ef84d6fff41c304dbb20756b79fca41cdc8addfd92f2043 :=
      ProjectiveCert.byCurve _ 0x24ac89a5c46fe3ca2f4af87625fbb3a4df32871deccd459b247b6506eb9 0x4007b6fe3129ed5a65caa37787ec3646eaf2603d1a0e025d083838db55e
        0x13e12b88566bba7d686f34093d1f1ae11781095b227d1339ae8cb61c7 0x2d4151b34efb2d53f2b6a83c0baee3232b858fc4090364c50d8ce8ddd07 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x21cf6f5349e954c79451f222b26a7ae60e7d5e4fc37354d29ecf572413a40212fbfb9 :=
      ProjectiveCert.byCurve _ 0 0x42a52300af30bd85c1ab3ec151a2d82fcbb341bfcb40c8c4ce52379e2805d7777cec
        0x1ac94defe77cc8c84f5622362a473fd6c1fb4451d1d96f3dd31339645b750f1703381 0x28124b0d61148a67cc3b31f03bc091a85d065cd04ff0fc3bfe96ec04d4e84e4f6389 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x136a1cecd370fbae9a2b0e09ec7324921a52c1aaac240172b8d6ddadf591ab56e69c2fb :=
      ProjectiveCert.byCurve _ 0 0xa32e2ae25ea0ca4655acb1785ca817b30146b8bed995ba07e9b140484f2bebb9a10434
        0xc7935c1cfa25f954e3e3a8dfa8bb00dafefaf7b5833e6f9c209af975595e1c6ac9b48e 0x4d1b21cb1e3a14dd4a985a090bff8cc82530a293273d330e681c9e8e7c6ba1c76f7aad _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x315ed78e3db05005020b7cb33c48cdff88f071f2fc9d1ff098f74990729cbcc175dca9157 :=
      ProjectiveCert.byCurve _ 0 0x2e2e3c587eb9e08b496d7e42a0df2bd7bd51b7ecf08144605e9c5740bcd2ceb1dda646955
        0x2d1e134074c5598daadabb735297d97b3ef35056f534f31bb695adbcc4eb4b692627f0d43 0x10f5ef8deed96826fc957bd227578b3ecc317fa5190b98f700f88f4ebf9be8f812626f51c _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x1b8176d79f1e5a94ca43a6595b760fc47daaf57be3d30517b526d139027c0030a0f91456d2d89 :=
      ProjectiveCert.byCurve _ 0x29e67d96ce947928ae04a8285f65c5efacd70e34c71736b395d746f9b52c13da185213965f33 0x302b9c5d9cdf129e9882e9adc3f7de9d7b00fa5dfaf6555f93fb7dfb058d49f50fdd17f9331a
        0xafda60bddcf53c82d58bcde623222437a7db962bd8b1d83f1187641c0494e598ad88f83728da 0xa7e569c54d73fc509c2d82988a88f1b5046eca5e9c1176388ae08fc0899e94c4589a36ecbebb _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0xc086129c6dd630558681556b9d68aad1cab6210d1936994acba103e02b29cbd563a8e1ab5e8b33fad1 :=
      ProjectiveCert.byCurve _ 0x3070cfb63a154ec478bd8bb9eb9739f21e61eb1ae15ca735ce7519b4c05f06e9b70eea89e2084954d 0x8277f6d7ad687a7c46d19e3c786c293fe7a89df1102f0fbbefb180678eee6c4a308e3a214ab1793543
        0x9d3fb99bb2f0e79e5bb41a767357cb7f54c3bce5143eeb46e937b6b27824020f4d6905ff724bddc00e 0xbf8f55573db349bbe706e556fc4b0945dda28ac69194d43d674363e9204b4718bc1c4e42cc4f2ee3a4 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x382b52c578dc3c566ed628e61b40ac13b2e778da81de90b7a16c8a2128697b18e85b9baf4511a4b46f3734a3caae4e2caf :=
      ProjectiveCert.byCurve _ 0x222ed843b8e6d4d74378f5a8df84be5756c2f8323e75009ac799e099cd874cbcb759388f2f688c760fc6736c4a1f0cc871 0x2343024ae98a0796d7c8580d1453f72942e523a9ebc42f6d2b709cacb9b614669d7317c591aadd86a9538980937bfccaad
        0x915d8cf67118b08a5e7fbf024ee10d603a0db6581a27a4e35cbfec5940417763cc77ac3396a4403e6bfee37ecb9aacde5 0x35ad00b7dfb186364a49f1dec7057fff71b265116532ba1792207d60e51b8759b4923064804a1ae305c244f2a9dcba4956 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0xb819e1462c4aeb04743e0f63794557b07db244a0c0c6ed785ac04bd250ff338d947ae2ab8bfe878b746cc6e306a267cbd90a863 :=
      ProjectiveCert.byCurve _ 0xb819e1462c4aeb04743e0f63794557b07db244a0c0c6ed785ac04bd250ff338d947ae2ab8bfe878b746cc6e0fd36420de90a863 0x7c5abc4394e6d523c483cb4fe9315f61cf3d7884265c8a1e015e00ddedc29071eee3da47be0ab8217031c615b148f8cf7123b7e
        0x20cb4233f5384ab18d2ef522f983771f3b453aeb0d19230d74ac665e33309ad326ec990a0f1c3f5cdf7df0d6538e1dc658e0361 0x3d0813fd17b8d5e5bb8bb2af40b98b361c18a2bd875d9a1ffe5f3742185bd0218bc6a10d5f00c315142eb37de7837de086590f8 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x111763ea68dc60f414d487b7b07f4d0396117a2ca05d1ffa73f866bb0fbec3fc5c4e3b1cd2a2ee94261157e3428e222c2283ccace672631f :=
      ProjectiveCert.byCurve _ 0x111763ea68dc60f414d487b7b07f4d0396117a2ca05d1ffa73f866bb0fbec3fc5c4e3b1cd2a2ee94261157e3428e222c01ed0a510772631f 0x9c6e6501b75a52757da50c1b7bde9d01b17e7d08a4beefe471737403b67a5f8afddc663bc6959d4206d5226b8d558b02e466c7e7b8b3611
        0x6c751c938b5b8dab032380f2ebbe483b4ad090b06ba3dd0a87adff4cf12f0993c950070c83fc40c0c395b6926bde348d74d644daa7dffd 0x107f197df910788855c16bc11c47b2a75da1bb1901cc3f844639bcd2463208dbb4bad3c87a7d61a713729c9f81aeb375e029307802c6fa39 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x399214cdc3751104766395617e78b415582ab577649ac86c658442042bd64ba85b932a85b5b04c7f17d49e88949dbe52c46c4966bdeffaa1e5e927 :=
      ProjectiveCert.byCurve _ 0x32b4d73d40cbefa96af1ec9e462a765d07988418ec736c2dc9c6f6a8f87c3b02b3c14c7b772c3cb509f8e93516593e717bfc39de7605deae994a24 0x1986f97cf49b6392b4b48a61afbd62288e2ac1b3817af4edcaf42bcd69d6f345ffe6ec3e17fab8ee7141a980e4ee0eef3668c190845586edfb6aaa
        0x12b308b1c318efd81247073a5c55b22cf2d5867dbbaab45fcab2652f3eceaf7ec573f97940e6153b164207c6e0f87931596974036c6e0770e82258 0x34518ab038a7682c295c081a85e9bd58339ec809e7c37e42d17e1af33b82ebcbac1b8a455ad4711a6ba8fd6459f7bc6de9c51417a005f8e2231a47 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x5c313e6c0920e9f5ee163c0ef956040e1020954808c8f25d03d157938ba29926713781d2ba8c44dcc01b8863d4666025e99ee667bdf7b50f00dae07426c91ef862eb :=
      ProjectiveCert.byCurve _ 0x3473481b9308df469b9df63ad4b05b430f14527c588c4a37ab28487d9b1c7a0f55f6bb2d1a93358a2e1b7a6514a5cd1066ef7a3ebbf4958a1dadeb1e8c1bebad79ce 0x3fa36d48cf5e7d24b27e7b4b19a87385af222e09bf078625c175f8397878a57df4d49758b290443a08cb3840f5d812f71f45eeb8e58bfa296b830438dd7a727b213
        0x387958da078d9e4b17cc680bce0cd74ed2957610b7805aeb46486de10b3688a3bea111867217dcbb17b64936fe506f45f11038b9304cfb503fa14fa6b90cdb77135 0x1ee2158ad8c5f058e555624684b5e5003e722e43a1e4ccfaf9ff76db80ea392e103457b51fcef150ebe794886f35e4581336b57224dee5c09800a14279b94ba755f2 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x2dbc6df798875411011d07cb6db1ac02fa002a0ebc5bb03c24e4da723245a9fa121f01a8fd3ade372474477bd890d8f01b5aeef568b04188077d678f1cfcb5d140235d :=
      ProjectiveCert.byCurve _ 0 0x16aab925b93347082a98a235290ef73830f063d31b97bb5c225352f8cdbec5d3970ece91b7aa94eb29272da1ed9c9b0f00802ecc71b822768ea79d3e9cd8ae469a0735
        0x268a9ac38045a14e4c398dda09fad0f001979f147c9627aafa49afa71feaec4a5eb2cf95ff3b25cb22a514df45003bb4d68bf4b29c49bb1d1ba538f2cf3436b58cbfb 0x2d851a2cf7b7d1d0a7a879f89e5d873a25a0a57bfaa7d1066992833a2d367619b4703871a835e781080e15abda2c374290fd2f8ec070003de6a5e08b32470e92b7f334 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x4a4f56eb7862602660bf1ada1589dc6a1610a455512938a6b83194abea8e0fdbbdd0fec120e754d1fb6ffbcbda538937419377fa9f9b1c5d1d4c46b73377aa34fcbbfa597 :=
      ProjectiveCert.byCurve _ 0x4a4f56eb7862602660bf1ada1589dc6a1610a455512938a6b83194abea8e0fdbbdd0fec120e754d1fb6ffbcbda538937419377fa9f9b1c5d1d4c46b73377aa12bfa5fa597 0xce5cd61aed1fc6c4530c38cc4c07d1c88d1cc3086370d7d97cdb377a61f087c9ba6933a0ab604e32189a19947ecbdcebe624bdf2906fb8e883efd7ed88d9387dc2a3afbb
        0x2321bfd2015788b131e700f5f8b67404e3ffe918bdfe35022a26fa214888482d1ac2ab98554053915b045b595b50566b41d8b91797cf932904fbfd1e955a6e63b9768178a 0x2850b9d61e41f99d5edae7f65afa4067756207a21d6aafc5705b59118cb399d0be5777bf1644716233862cc1353bd3d041e7d5e9aafff6d75a048f3df86420a1d5ba56945 _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0xdd5d7111dbd22e24d35bca6181017a161652fb4a179227bec5dbd2be50edc9c5bce7c1b87a1a7bb5eee95336d7c5bc5292822ec4ee4b2e8a0e92c99044db49c825bd8a9553901 :=
      ProjectiveCert.byCurve _ 0xc25f3f15df05db79da7e3153d466f9593d2a5b5b82eb48d739e81853337f9b836a86340c198f6c8324ba425b4638c41476b3680fcb832756d4c93ed04e31f9b236bacc7f05090 0x408b8f1e6c5d664ef0a0d9ad36eb0bebdad1b3e96d9eb2d74e2e94d87ee81637f5386244981f8b7b2827a1d444be5387e9bfbb62b64bdec0f77832a01229350431d810303e953
        0x8c4c20a14cbcdb0d89ed82347d96fabd985e2e5dc1ebed493e8cff5fd0732b88c85e7d9bc569ff9263619f10c1c8400e10f927561f8dca049fe51fa9db16d70e40d56ff9ba080 0x7acb58c42705352d5b2bb956e8df893c9281341eb93843f477d0881e34d2e522efa8c00afa36b4808c73e67814d4ebeb10cb9ec5f19877b70c21220235af03777fbf8898f0635 _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0xe0c068eaebbe1b8569bd1ffa6ef471f1350644687f1932dba6a44bc5eb49b0580a571fcce3754b69ec66b69f8a06151a18dd41305df96764cd99dc3aad27dc9421424ddbf74548849b4ce8dd :=
      ProjectiveCert.byCurve _ 0 0x71bca959d1a58df249247f8b69284206e9522732a3e3e23908364b566ca8233897dbd0da50d294c64fefeedfc85cb7a7efc70451f330df863bb63e05a6b15ade0893fae7b348693efa3970a2
        0x43ab5a3da1ba4971146bed4ef01670ca31df7163e9fa78d8de431c7bfe8efd31ad2c7f2762a5175535363671c17a18c087289eff70e19ac8e8002168bad005feca03e326782ae3059da4395f 0xc831a5faca61a544498ad823e1d5bbc297d7e415636ec36a80e0d89cba0c99306740b4cf3e8bb6c6dac004982e041c9453d85e48e6701e9ed084cfb6486701f06fdde2d02a5ce738251a9517 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x7303bbe7a32281a79727b444834eb18b6b61787d08fc3614296feac9ce12d6ba7c696c103de4e79c8d1caeecb9e96a46ccdadaeb811c0479b93cc566547b59ee238e9e555161f07dd1168dfeb94f3b77011 :=
      byOrder _ 0x11bb0fdf198ec77952763bb6e13a7d1a9989ad88faa66832e8f18a9c1a65331c54b664f15579e439441e8bf720105c976d1decb5af07b0d05f00876fcc88593c6c338c3454b328506a3f1aa360aa8e3864f [(0xe0c068eaebbe1b8569bd1ffa6ef471f1350644687f1932dba6a44bc5eb49b0580a571fcce3754b69ec66b69f8a06151a18dd41305df96764cd99dc3aad27dc9421424ddbf74548849b4ce8dd, 1)] (by decide +kernel) ⟨cert23, trivial⟩
    exact witnessOfData _ 487 0x6a82fe3c64380d97c65ff9d5cea599353fc234c7b29928c8addbafab40c1bc309504d4de0e8182691f42071223aee3b66ee7d0ea460185390586024262ce77692397ac2abcacb5e953e866215b761ae0dd0deda 60691 0x7303bbe7a32281a79727b444834eb18b6b61787d08fc3614296feac9ce12d6ba7c696c103de4e79c8d1caeecb9e96a46ccdadaeb811c0479b93cc566547b59ee238e9e555161f07dd1168dfeb94f3b77011
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert24 (by decide +kernel)
  · have cert0 : Nat.Prime 80449 :=
      by norm_num1
    have cert1 : Nat.Prime 277 :=
      by norm_num1
    have cert2 : Nat.Prime 0x51699ab1e701 :=
      byOrder _ 0x22c7d903f416 [(80449, 1), (277, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 6863 :=
      by norm_num1
    have cert4 : Nat.Prime 3925637 :=
      byOrder _ 1847152 [(6863, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0xb3b38f1 :=
      byOrder _ 0x11f1c86 [(3925637, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x15566d35390edf3509ae76daf17d :=
      byOrder _ 0x47ec7189c9eb3091517504cbafd [(0x51699ab1e701, 1), (0xb3b38f1, 1)] (by decide +kernel) ⟨cert2, cert5, trivial⟩
    have cert7 : Nat.Prime 0x3154a321e1c2ee137088bf362726e6d0fc05bc495 :=
      ProjectiveCert.byCurve _ 0 0x2ed0caba9fdbe6f779aab609fb71d25fcc5b0f439
        0xe09fdbe4d9e10cdc04819a78c4e664f348ad6193 0xc731bfaa7c81fd1d8ada5b0b760d6faf023f395e _ cert6 (by decide +kernel)
    have cert8 : Nat.Prime 0x196634c416e742e5ffb2cd256802e338f821744130339d161 :=
      ProjectiveCert.byCurve _ 0 0x17c19f52f230899025b5dffb072be288eef52a146e4926105
        0xcf6275953889c342bc5d135dc0cc0aa65e835bd166aab560 0x4d00a76eeffebfe9c7e096e3b7b2e70e257fff0014dd7970 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x59188517d85738aacaf1339d33a35ee53f52ebe45d4eaed83dd :=
      ProjectiveCert.byCurve _ 0x1efe486c496e70670b29c629e25c00f3dc01a1abaa04d4f3673 0x3efca52824716183a3f409e06bf9659a50b8be0eed7f2a31046
        0x2e8bfbc29a9f2bd85f2e086fdb42fe837c808e0279c2df67e33 0x1e05b36108716a447586be71c57fd7f646d5236401d4e0f2e94 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x17aa835a55772b0d5de811b5c1a498acac9a2e9d956300b75efa9 :=
      ProjectiveCert.byCurve _ 0x777f10fc4a79c2d939dffdca538517cd2f6f3459d36067dd110d 0x6ea0f0a4814270e130f5c15cc0f74bfb798cc1604c1b8b2fc279
        0x127fb5da0a7d647f4e5dae12a31b8f5842e9b3b27bb020379ff43 0x139ddec7b14347556b558d3f7a8986e0b6315fc79757c228fb802 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x1007aca4f87548d329a6168d9831a163f892cfb5832daf76aaaddc4123faf4565 :=
      ProjectiveCert.byCurve _ 0x1007aca4f87548d329a6168d9831a163f892cfb5832daf76aaaddc4123faf4564 0x9a6436837ae53515daf5ab1671cac126f67b8de87c48c6a51d00ae09dd3f31fb
        0x76b44b696cba271c8c634b8dc65f14bcd2a88081ad6921bee15ffe69da54c5a6 0x401eb293e1d5234ca6985a3660c6858fe24b3ed60cb6bddaaab771048febd159 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x1228b192e174dc7f352e258c666838d33fd3d15351602342f35851247a31beed275 :=
      ProjectiveCert.byCurve _ 0x2ee8686812731ff390816e0d138fd13bafcf6f303319f08e4a5a22e02e30ea5957 0xab7ce10a4f6930ace82801643e38294efdf34240a9438deda9d30ffac81048ef5
        0xc037fb073b5b4152258012ef8ea394df24658a0e450370c1c35daa989c7d370ad4 0x545ce0658a7039f9b8d8f1b4de84d79beb4321195247092f5ff7cd49f453364af3 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x1744238430ddba82fc23201be33588cea9bed51cc5d8bfaf90cb660b6011e68bb1535 :=
      ProjectiveCert.byCurve _ 0x1744238430ddba82fc23201be33588cea9bed51cc5d8bfaf90cb660b6011e68bb1534 0x6615657be97436b27acc218e04d5cc9511276410a30e788c90c01e2076bdaf26c723
        0x16676b3b4c39d47256e6bcd85828da147daaa498fe2fbd20b7d5b8533575e4ce2325f 0x5d108e10c376ea0bf08c806f8cd6233aa6fb54731762febe432d982d80479a2ec54d _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x1ba2e1aee7792114f3b04377b1beb76fc4e7b42cadb03778b7b1494ae016ac08e87b27400e581 :=
      ProjectiveCert.byCurve _ 0x74009371dce2a1a9d1bbd6514a8a4f5b5312960c9f09cf15b19e11d2f2ed6d293b38e0a50dc6 0x3182bd948fb96a5d189fb322b641cda267f9b0f64838bcc1c05651dc94526f69fa045f1e35b6
        0xce970ce4ba2f308543dac46375fd541d705af906be8ee340880eeac592cd9d7b2622a726365e 0xce5eb8cdb21d6230ab7ec027c830c45e9d23bb3d09281290f84661eaaeeb8634379d8259c227 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0xdbafc8015a07e1f98d22285079ef0c2d7a3ddd43ad43810f9af843d6210789b642c947283ab9e59 :=
      ProjectiveCert.byCurve _ 0x50d53d5c026b65d8ae0200280207d2a23f88dc607e525fcce51bd7450296ab5aeadd2a09ec3355e 0xa5ea2b440e09bd8cbe85084cf722be719f8fffdc0c4c5c1beb5a961552f0e0b9e0757c7523fa4c8
        0x4a9248dcabcc52b099e64831c9ed27b85a85c86d54b183fc8dcefd92c4ef13e5fb969936f30d815 0x8de754231a265135575f98d5d196753a11179a49f54bea2f78fbfef6518fa8fe4f34c2f8ddf5904 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0xcd1b807186e12111f704e7446646a0732d169882b96e3427a670340acec602a00b0a5781fa3af76a96ea9 :=
      ProjectiveCert.byCurve _ 0x9bf744558e6a746b642e1c977f090c24eca157bba519426519579254208c4888a7e4c6efb57788e256b73 0x42970a902fa8fac5a06b0341c9994afb6bf56417f7e6b6524c666916bf12eeac1e4d14655bb50f3273989
        0x5239b04897297aec1d64d368b3e031edde524843cd4058a377516ac9619854aeababb52b6068d5b6d6415 0x72d6cf3fc18e3bb2a038264d6cf2b54d26a89c7321cc5684767e427312f16fd5de4e8fe58e4e57575b822 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x3969e0b84aa4dc5b71524296757ad4a5ea7c1960e22f15ca299d0461ca5ae70bd5cbce761a8dfefbf8afeae2c3c1 :=
      ProjectiveCert.byCurve _ 0x526cd84cb6cdb612f9e99d5ebed2e6bba513df54862bb05d1ba4ce2f3a9b7aa4c2265dfd381121c5ab7cca4c71a 0xb710bbfe0f90bd9d71e08b0a9186247f4669d35b3241d5172af6e513059426e2c806a5f8f566089295f7d0f8d08
        0x16db440b057754df9d6ca0e0842d5f54b3573c448c2710a3a37e669511c4eca7cf542d5e2011f0d2e9c31896ce49 0x56b451cdb6ae15093ef264fbdf13a7b2feee0f57c0de0658e3220964a65a6caaccb02ac4878118bff9d1b7ecef7 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0xbcf390be0c54d0ec059e1fcd826f51887299f53b28244833b7748b1067c25a460df9e12a9bf8c60141c1af723ccee22e7ec334673 :=
      ProjectiveCert.byCurve _ 0 0xacd104d1ec1d1ef24c517f1d28609250d7252e5e40a0bfdbc5c5428a7c0fa13aa32e109eaef37622a4ce139693d6892ff6c70f732
        0xabc990f5e87e0fadcbd0e7f87fa1b5500b9ef271ad8ba81ac0507c5780621875fac945816fe73637157051c76269375b0f69ee0bc 0x3301a5a5946f090d5dec42fdeccf4b8432681986f3715ac53ebb11ff3f0d72a662216157158c5498b001a9d34efd6bb9bc1dad618 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x4e604799d4bd6e68e69486d10e8a8ca1c9093c6879b68cb2f3a8a8514170a6598f6649530d10a3b643064117bd29524896e4c4c44687 :=
      ProjectiveCert.byCurve _ 0x21edb03896ebf9bfcab6c663319a55f7d1c4ec8a7999ba8b49fb1690fbb876c81df04ef081e4c24eaed16ee9935e5c76f5cac40c8d63 0x2efa8ebb0da46d2c7d168495e7a64bb5e8cd4c2ea80018d05eab6c4b0fb75a854cd1b4e21015a56ff8ba70037a559dba88868caf253a
        0x4312d4e30f29de850e35b2ff3801d6c74e339eb18dae08c0e0b74d03806f6172dd3c0dda5267ffb58e4681a933da13edc3b7b314e9c0 0x441f7aa44e26c18744dc4e54328e3b32b9837f97ad4def536329d4ad344e0c386e02ecf42f814e8809051b645c2d619f278d95f7fbfe _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x4d4a5c5d927e51e95ab69d6aa70cae7081335637a1f3b2f31097d857ce1828f558bf8476ee23d7024fceeb3ca147f0ab7d31b69bf65010ad548890d199 :=
      ProjectiveCert.byCurve _ 0xb869f1ef2d78cd547ce282983ad3fcdbab41502c91f01812cf9137321de4812da69cfdde317b3828e6c5a02c8d6e28b6546ad06ec80b887227d7e6ac8 0x487a1a5a29a2e8d2790048e1b73d1069c2e3b5957047609668bf4b658aa95edd20ff47d4dd9944ffd76c777da8b9629d6d01ee6e112cc4a741b0c78170
        0x38b4a8cd79d1cf2e257732c199c31aeaa5e9f0a22127a86b32eea33e508dcbb0c705fecdecb9551238886a61d860a720bdc46f5bc2eb1d750d8b19a9df 0x37a11d034f4a566be251741c79737a43730ba390cc565ebc2f2969adee655b4ac4bb37eb5b663ce824b76a39352e9aa072c3fc6763122ecbf0d421b72 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0xc67cbfb578cd9000c22a49bfbd20ac15017bc3207c526304ff13c2e0754ec16c4787368c2355b4531c584ab6f185a28255f253c8767ede0331013d93266ebb5 :=
      ProjectiveCert.byCurve _ 0 0x6d842ae64e0844d2f203c42b0594f6150510efe4966ef628e82dcdaeddfdcfc9c4a5286babbb644b5700448375a4efae08b3c9027b91c8e380ea250a8ea268d
        0xb59b0d17e02a5fad77475e237bc3605b30b683e062db57d6646f37bd415c41772239d6e5203a499705db42d8c9383c21787d10c2ae92c62920ae79939041f74 0x4983895fa800484c21fcb304a4dcb1830a07e97453f89673a0d7e95c9d399cf8b2321433e729394e306c8d732a0b91859b176166b0a0c4012e9829c4b8e6a43 _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x319f2fed5e336400308a926fef482b05405ef0c81f1498c13fc4f0b81d53b05a459acf39b18cc9bd7e0d355b76df39ff3d6f2c49b3cff19b7785355cd1a27079 :=
      ProjectiveCert.byCurve _ 0x2b692d3f54ae39f282c3b2dc2419e5b7ed545a79a392b64d288e4e4f63906be783aded9cf6a6bed9251fd3cd7f8d878584c8ed737feb4b60615872d235f1f84b 0xff61dbe50fd70c799c0e0c1e2087e558607f54ff13695c4ceffe098c9a22d5eddf2ea1e9bf6f4b553be450731d6f8c114c3975fed334d95d53266fee2ee5b6b
        0x6c9eb324413078820fb1c8ed235435e250a062abc9231988543911a6b4b125962f52f24a447ccd52d26098fa6e2c1eef25e05f58fc4b8ce61e8ead7acac97c5 0x1742174b2cb8677cacd3915304d8842f4b6cd2d070a9d3c39a14cfc1e039071072522f35aa0ce225a8cb424a3d9b3061308e066f4ceecf3ef6376a0bc1e51a31 _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0xd83e1c25c5e09042b10e54efe0dad8e2997793fc1608f4cf841066bbc5112794538b1eeb4adb8d22c7861ed085a8af8dcef772416309160d57eb7527e65d02d70afc337b0c7 :=
      ProjectiveCert.byCurve _ 0xa3be494e2655d07b893b7c205c726aebb7072eadc5175ea4e6216f6c45400594e63ccaa74624af5949cd3c00b4379758b486b5932cab73cd0b1a415db1076f0a75551d18fb1 0x9c89480c941d46f79f8ccfb1150b316cb4e7207510b950a314162038e1e6fd625018a6b81bec454ef727899cc1b51eb0682cc883564931f7366d1a4c39797d7340d44a2faae
        0x92d189e76a2690b4a35230b17f10bf07e6b036f2162b89dfb39cfdcee2544a8d1e2c09ec9751be65835d17f444bed6c15f7d7590f4d190c9d98fa238e8b50ba73c571762309 0xa289bbb583dd1994c1383336385105ab6f14eef73ac2788383a5247340c09e62df0f812296f6b0c438ab4f861e0e202abcbbdb74ffd4503285cd8110eaf2cc252a30aeb4bb8 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0xcd53d9920dc79e7a93466fbe552d4cf809607ecfd89c39141a91e2cc42baade8e2e39531cac6200b2a0c0ff03e8dd5e30ec40a210a7ab47bb4279ee4b1f8e884d33fd6a39df6c9f :=
      ProjectiveCert.byCurve _ 0x27dd847556c95eb783eb3c49d42a544adb657f230e529d6bcd55a6afe08e9f00cda510b7f2d991723daa68362052fa3326d22e527989bcebb9fc402dbb53e5b81c5f85381ef4e84 0x3a7eff015532b833b83e5926f86c5ab011c08396e2fa89e6bbc5c5731edf6bf83838863adda3958cff2eeaf5044be4839c6d6fa98c74ed4045d8ed2a2fe44335fed3a2b5ebdc339
        0x91ebf61de9f3c420af5d7efd4ac37b57838e03a03f482015245e71ba1292a3ad9d46647500ebd16b17fb999c9473fbe503f77a24a154f218f6b24b36dbd11069c01d3ecc5e40949 0xc4aef5d3f983a570e4b07e8dba46db3c292d07e3b9b568268d7b9cb97e6ca3fe347bcf3bdf93973fcce1827aaa11d40e2b4970ff282b2f54ca60760a975a6366cdf965813c248c _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0x7b02e7a0722ca879e8715a23a6d6455943fdc4a7f025ea29d95ca77687aad55917206d036b9e98514bb7238cf931a08161f66c59f6edc6bdb4b0a21f91df0d1c5dc2ad31eeca4eec64a988319 :=
      ProjectiveCert.byCurve _ 0x77de049c70cfcf05bec85dd4f1fe48ef58425ad9fd5842fa27ba6fee20b2f4af6c65c17898ef667f3a7c3c1de2249ad34476f648811a68b31b71e78719e95813693883b4e2585b73ba757e4eb 0x16f64a984787e856cf47a1fc478cb4ccd3719733b6ccb92612d3327e4def475686a64d9948b67780b1a825468be48f07e8304d164c789d1f204fb81432875cd83ac01e0528728f9f6548d8657
        0x2a5d49ac4817e591d3ac0291ec5d8c30050d20d4a3a15e9f04101841ddc8d63087b49bbec8cd6e0d7eb2c309b1b44de67156c76de4203af2f1b4be3ddea3e1af0cd4006dfe4e52ae51cfd4a52 0x62af8e05b28b01d253aad1c588a873b6e30b1f073f39985ae0549fce86cf15c39bdfb23a0bde2b4dd0907f91c7a6ed2bb9d1abf0fc69f188b4a62192dffcd32fafbcf9ad3dc33729c569fa952 _ cert24 (by decide +kernel)
    have cert26 : Nat.Prime 0x1769824cf7c973db47553781934d7c6736ee88b137d8da63cb3fd71e3cd9963673e255d2bee64cab855583c15b6e3a260ab552566fbd48ec7282e4cb68168bc0c1fbce121f010a8e364533c5d1857a8b3 :=
      ProjectiveCert.byCurve _ 0x116321cde642528affefc960eb266360c8ac5e7672b5c543fd175fd2a143cd9bfa161be9c5d55c2fda9d64e2c3480ec695999e40e5d6c9b1b3c73e27896dd4369b02a34fe8745d6cea7c3efe128720bf 0x100ad172a8684bda029b74c6e4d242d0ba5d3ad8534a3f9497482b4322da7bfe57c88d27c62575ef0703d0382651ab860b9e2a701ea3c9d2e0073973328765fa2477ed030092cc1fc86ad66b509fae83c
        0x54a28525f7e71740e9cf0e66ed4d0ca1cf384385b14a100b60b0ce2a18c9cdaa55b9bb7d429d1e52660c0fb83da3384b45118f6ce89be06b288a47d1daea248faa7cea0c2484eb559ec5a09e51461a1e 0xabf4d9137c6a77de87bf87ff398a825fd25bf98415572797221cdc57a04c3c395a49e90c3a1033d345f05204ca52b9abbb01dbc8da3a5a8ee2c0a26cfcf0b583afd92ef45e64158f64be369476da5ecb _ cert25 (by decide +kernel)
    have cert27 : Nat.Prime 0x4bb94170f16f92b93ab79f87186e9e5dd5ab821d30a1625ac5627bc5cccfc1d81ed00d95a170dffac340962563b884130aa2764f916837dcc25f5c01e4a8ec03736a6e829c475e23f787d373d1abb85a2f401 :=
      byOrder _ 0x1b5e2d6375b94cc44a42dbc93aa4a41b5a5ed0f13e4cf6d49448c0e026c0b6652c5af4788b4b1de12b8b1eeb1f0f97936cb196c95699495204ee9e661fdd92c4da3557c117a85eac6af6848168f8275d0ee54 [(0x1769824cf7c973db47553781934d7c6736ee88b137d8da63cb3fd71e3cd9963673e255d2bee64cab855583c15b6e3a260ab552566fbd48ec7282e4cb68168bc0c1fbce121f010a8e364533c5d1857a8b3, 1)] (by decide +kernel) ⟨cert26, trivial⟩
    exact witnessOfData _ 491 0xcc493d9dd4378212197a142d13579cd921497b3b038bc138e57459ed753393f12dd04445e5d2651f9ef3a38fca706ebee6b69db15444ea845d9806555381ff06a743e735f7df40e683eebbe1fa6b858d47f9b6c1e 176802 0x4bb94170f16f92b93ab79f87186e9e5dd5ab821d30a1625ac5627bc5cccfc1d81ed00d95a170dffac340962563b884130aa2764f916837dcc25f5c01e4a8ec03736a6e829c475e23f787d373d1abb85a2f401
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert27 (by decide +kernel)
  · have cert0 : Nat.Prime 169369 :=
      by norm_num1
    have cert1 : Nat.Prime 1693691 :=
      byOrder _ 1024 [(169369, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x1d12fa7 :=
      byOrder _ 262144 [(1693691, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 1409 :=
      by norm_num1
    have cert4 : Nat.Prime 653777 :=
      byOrder _ 120139 [(1409, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x3c840859a9b24f69a293 :=
      byOrder _ 0x10bc72f4ff1fc2e2abc7 [(0x1d12fa7, 1), (653777, 1)] (by decide +kernel) ⟨cert2, cert4, trivial⟩
    have cert6 : Nat.Prime 0x2720689ff0ee7341adb19a693978b :=
      byOrder _ 0x3416cf34d4c512d12dcf936dbe08 [(0x3c840859a9b24f69a293, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x1f86f311c54fb0fe9f644c38b2bb3547e7 :=
      byOrder _ 0x1b0044f4242733636ce09abb9807a3d4e5 [(0x2720689ff0ee7341adb19a693978b, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0xbb096c315a9454b3a8a119525391b0c917339781 :=
      byOrder _ 0x10da573064e83bfaa6bf40d1e4ba386800f1d791 [(0x1f86f311c54fb0fe9f644c38b2bb3547e7, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x9e88c7ac55ef504e99e0d97fc2140ce9815454cc8efedc3cd :=
      ProjectiveCert.byCurve _ 0x6568081c564a65569c9f51af6a62a56f3d952617ad3e0d740 0x8273583f2eb51e655951d427fdda5b7d11843e4b6f0a65ae0
        0x4e2e29a2bd8f593fd0ccc099d681a21baa97bbbf864676480 0x195a020715929955a727d46bda98a95bcf654985eb4f835d0 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0x113ef3f9ea79a6acdf419479650c177b08df010b8d7430ee6d1a9b14cac7 :=
      ProjectiveCert.byCurve _ 0 0x1101bb4f741b7c67d5c94662e19fd078f059f0148e7447dc27fefc037dbf
        0xb5801e67f99f54073d40fa26fc2bcebbf8facf89b394fc385da2377afd9 0x696657c0feeade473b13d26b8c1fe38a0de5ed649cfef25255c48e63d8f _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x6762e17e6ae868f5849dd700c187bddff45980874a6ad78f1337b6a70d866761 :=
      ProjectiveCert.byCurve _ 0 0x51bc2fd406b93a05201f8ce80b24b0d9c891824598dcca135112900cb69583c6
        0x3287a116097b48ea1ff5670149c5f0cae8d8110d75cbc1b0fdcd14db59f9dc5f 0x216e1845541374fa2b0b3274d8098e126c8a0129d9c0d33efd3982c962286506 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x8025c02001e33298d1f0e48f1fe19089a628f19cdb86b9b9ea3d5b3325a41e7944cd :=
      ProjectiveCert.byCurve _ 0 0x5e65442a708221e4247d1ca6ca4b54c6f088292338a4ba404c85631210e269460bfe
        0x159d2b6513fe90bd435562fc47b0d9dc28fc8363d8ecbfb052a86566343b415e08ed 0x4bf071da1414db9cee2fefbd1c5fbdf2c147ab9f52aea6f2e99f9e5732c0120ef95d _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x4d3d4c3bc737bc8ac57d0a7315b670fb621644e4d8b107ccb1ce8ad772b2902634a30c9ddb6171 :=
      ProjectiveCert.byCurve _ 1 0x346a3d3083f41e16acb1b8e755bc40b79954e5115cca301cc4b2487e720412f3f7019c5b718102
        0x2510f78b72cda936965cd9b47a149dcc931c332cf5c5810a079f414697bfdff57806c2346bc414 0x39edf92cd569cd68141dc7d65048d4bc8990b3aba284c5d9855ae8219605ec1ca77a4976648915 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x132a9b302fd2fe44ec004ff8d685ef40896916ae8e7069d64c12350ea2b6fb776163d81babcf525ba807a87 :=
      ProjectiveCert.byCurve _ 0x132a9b302fd2fe44ec004ff8d685ef40896916ae8e7069d64c12350ea2b6fb776163d819a2632c9db807a87 0xeadb3c30e50ef48c0ca9476f1037b2b91357c87c82c350e5efe41d75ec3433fc94d3ea91dbe7600ec0937c
        0x6137c0f0fdd3b5356214bd9ec6beb7d6b961f50c4cb0a39b725a0537d33758065fd8006ac58422d7fb508b 0x17e673b374115001f6caf6c7f187b48cf7a60b4b57fe90be432a0ee62399a42ad02f39636dc118fe306069 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0xc15eec83273c44675b7b0b9ef21bbeada01e359e2bcc3057f32d420bba4f2da09d96e3171bead88b4e77dfcba6d793c3 :=
      ProjectiveCert.byCurve _ 0x4699172c5dbc9d87618732df07a501b8f7bef2ecae1615b01ed13def607e8c7dad234ac2c708900620694d54d052964d 0x4dcdcb1beb211ca1cd9ae17ec1c5beb483d8a29a4b919541bcdd74a8d127f371f51ebfc67c09930ecf66592968a99c5f
        0x63eb0179fea9b1a48cb4e5789d4ba12af59467fc98e5fa23d072547fe544bcff463624edfa76e073901616c5bf0e0263 0xa2ef59dd8288fcf8e9f174ff3ca9664987e1f9597f31e6346967b0282e22b3714d2e9d2aef6fbbf4e87aa9222e040d4b _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0xb78d1a807e3e34ee1bd5cc07dfd055fecefcace52392d1e37c3c9e40dd97c83a4f3b1b18d17e9a28f27450e14c230c576f :=
      ProjectiveCert.byCurve _ 0 0x50419adb721571c28bb1b265fb0439e37229e0a828cce233ac3d09c673335ecf31561bba9262e02d1db92bbc9937788923
        0x92fbfe9d4218536253d427ced3fbad0912cfcc2ba12d2a17d6506554c8cc91da4d3d23b39268f51fe9559292195ab3f37c 0x8999f5b7d9c331f4ff0f6472ad99b17afc80d23e2f3b6e9e527e500b9ee40e0cf1a2538198f4b3ce34f8248caae4d3c95a _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xbaaa62a01cc157d7c61cbc5bfc40124b9890ae6bed211b454a84eb57dacd35d26d53db5d4a3b96ea524328d0a6c08dd79f765593d :=
      ProjectiveCert.byCurve _ 0x486c70b3b0bcc7ec705b7c79f0e33eeb29d3681c3f2ba9a25d5cf586258e06a335cb46b5762373dfeaa4eee654d4e6ee89e1188d1 0x3cfe26a87eef5427c4f64a7e72c0a339686197ed8697db05228da724dad776391b4d026afa4e1ba5f3b974d45e7db5fb0975660f7
        0xb8d0bdea0e64f8b64d6bb31abd7a6649365e1db0c212b2d45400ba5ab3b9df33d1944c295176f1f9f863a74ed64cf65f4abe9b38c 0x7b8475dbdafb0f06af43cb63e1bac3f3428e5e4a16a7831a787c1feae0150d2d17ea5bc6cec506d4f6dfbefbb0eed0e20b2ed62a3 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0xf72e57bfda53f4aa1d96eb692f32cad53acc693207bab45b6ea2f1554feb88987e0bf6c5680ff5a1cb34ac9ada04cb21b7dfaf3453c7cd5 :=
      ProjectiveCert.byCurve _ 0x70948169a20c5109a29a2b3f526ae49028e7ec8cab48cfcbd362861f39e07801b987dffc4abb23a65e44914c4b17dc3a66cbd7cf59ec4d6 0x5facdaae941dc23b834f3277776159737f1f680330733334b49a067ac26ce030e0eca29b9f977e216a7bfef546968c34be9aee66d79907b
        0x40343d11f59b239a2d61fd5452affdc757b48d86eb6707a8bf6ffb9acefe9877e7e7d5bb72e8584a400687dc0362336e977138b70a5c623 0xc62d5b4198146f55ed5fa409925f2c5b783a306c59ba1870a1a8935f1a9a674f31b575053d2dbad6fe16bbad77f4ac9048acaa57aaf518a _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x3ff7be3566403a1106284e6bf876e4fdae7766393280112ca961aaf444a473dabdc47e1754d6a405a7a5ed85b64ef9a5e8f3dac58135532d09 :=
      ProjectiveCert.byCurve _ 0xdbc77f2062be20366a865c9e2f9528aca447ef5d431e0bdcf6c7416a3afc4953fa868d09728ef48e2a92df3bb151557d45b64d7b244cd77bf 0x33be70528b4027fa4aee366d496ccbb759d4d39a07cb0fd3fef89b28ae70521bc76810efb9e92f03fed5392b754e3d035dafd758a5ce6496a8
        0x33e64e64c6fb6e344324f47d35f26d7329ee9bb57fe82477e94d896ec0f89675baee21c03226143eb3d8dfbecae80051371af56ae1d206985a 0x136d0d89db1b07051b342d0d76dc0de21e2ef94bc1ac7c7a9e3387c2ba150e1bff5b39b9faffe4d3a293c6de5c5903bf6f53cfe74cde882932 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x4db1d78f3f5a6fcac36eea62541a8865faba6832d1adc418ae1cd0ddf1a987164dbfadc3d7fc4b97945bae437098fbbae791a10ac3ebe7f789d57d8b01 :=
      ProjectiveCert.byCurve _ 1 0x13c064a530bebf496911cb7a5638c9c386ff4e8c62c56dc0867b576bfff34cde351205aec171df67d6a9587fb3a9cd2a3c7bcb2ca3c576bd6846fcb594
        0x1ed31a86ffe499c97d4f937b016ad5d30fd092b50b045bb8da02a5f4b763b3bc7e988c9709cafb5732bb3a6eea693244ead70950ee17d89f23d5333450 0x3a4561ab6f83d3d812932fc9bf13e64c7c0bce261d42531282959ca6753f2550ba4fc252e1fd38b1af44c2b29472bccc2dad38c812f0edf9a7601e2841 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x45890ef615316e9bf212ce8e288bbc3cee782ef179677dbc649930f277875d28464511690b161f0d9e74c6f5a5225f2166466d6fec5761179f847d143dcf84254423 :=
      ProjectiveCert.byCurve _ 0x10aca9da76b993ed26a0fb2979de5ad85395a1ef737a68ce655e9350234eba49270a686ad080a182a0fba28c6b395928d7cf3937e844eebd49fa8dbcf9fd1e4af4bf 0x41f1e2b79efdb183375508ac1daf343929afa522b4e46fa987f23a6bd5466047bd94256130c961cfaf156e365983e8060ac9f2c2b50e3eb9b9a0302412956e4a19b5
        0x601a842b9b59d2d636a35d01f5266d9f03da937b91056da076503db0e4986fd857e969aa8ffa67ade3535349cf917f17e049706d4b235373194b63d8aad0c79b6e6 0x30d7d2cfbe0edd3c3759124bb2dc0b5defb017a8f81edec643a3f49b9201257f9d9360cb14a94077b2b0a3d2ab10a6b21c24b1994de9b19c0e798b3dea9cedef256b _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x9b18b45ee14541b5d4eff2b7146facdbe7e610b499c9d5733461b02cd09aecc8d4c9abc33bc5fc708dbab3241bdad7d4a5309bef9052ca8e8389bd234e4e98717f24f3 :=
      ProjectiveCert.byCurve _ 0 0x90e8ee577dec1860001f659448e58146a2b551ec93e9a2afc34f6f65048d65ebb736c6ae9b5062ce5ab09d99c14886f11ea25ea68c949b1136c3c1b0acd3169f3c8cbb
        0x36de53b27a5e6e61e1f2dddcd7ee7d3b429d108e08e826ff26f45afdc470bd0549c3b24e542e935299cb05070f5bf7081e0a4b81995e12095cfbf9c459e7394091bf4b 0x78818138a351ce3b217c56dbbb0b96decbd69dbbf7f0b149ffd8a8cac38cd482ee1d216766920277d95447df8d73d4629f8c1d6f223f6f20a603a5746c48c6766946c7 _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x16059f72deaa9cc94f7239215eb64a01f3b18eb5c60ee74d174c764fbe7afc0962da14bf99cfe2ad2a1ca382101dabdc4fe02cd90fd2a6001be0bb9915b14c86c877a34ffa546d99fcb :=
      ProjectiveCert.byCurve _ 0 0xab7d046e81812bcb345be04e9fa68cf658bf11e838aaf8c686eae76b7203d46426ea9fb860ccb92915c15c75d9a671648a51f8dbcc4ca4ac863c4c51eefd725570c5de8992f6a95715
        0xc53e8ab2460389aa21a7b25e749b2e66320c796d9eedfaa6d5f1e6688be69029aeef829a4181c4c77fe3f6d33261548d3e6e00cfd5aef96650b8ea94563226245c138c58979c519eaf 0xddd9d48534efa6bc9b9b2317485bcd1d25359dabf12dd7c6400bc452c148bba0ed529821e7968cbd824fea7398df0f302e27b0d68c70038f51bb87cd4c4f74b61c6963bd68102a3534 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x301a2225495d5665dfa7b83c098688de636a58acb8beb54eb3f6ab12ee34e29764eaccb4295ca024193f30ced8eb2cf1f4d32e934f8be5e0e0027546e2a9463522907a93d67cc5203866a7f3b1493 :=
      ProjectiveCert.byCurve _ 0x22783543bb2002b0633cc9255ee7e52d338ab47dff5342540fb2e5ce9fea5b2958ffb501f2a1a459219959c83dfe2168b4b244eb61846045c8554b4c0d85d7ae8d1dff3b04a94d32b54c5bdf71d27 0xc27694151774bf0d605916c7aa40cc44a2fcec754091888911efbcc77b5d62629828bd768c8e390fddba53ac09815e58132a1565812c4c14a7f493fc26981595a6fd0b08599a9fab6e6a9d91fa11
        0xc56b39ba078989ccc6e78c28bb7306018549fc73484b4260e69ddd65c823bcf580e72af271987b62701fc14b8c2f799f31923b10ceeafadf792e4e10b4c3c6c89cbf7b8784bfeb068e971a718459 0x2b458a0d0d9edc62d5a61abe28aa1594ef4201c04243c5460dc359cb2fa7769b0f8d62e226cca1dd160fba4431df42177030fadce5ff2beff434333ef35a253ca7b309e605a54cfb657a233a4d731 _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0xa376f704fe309d4424848bba36db7bbcc0c53e255c0b7d91d4c7d3eca4168fa116cf16a1a3e3e433a540be4caa5b80839cf7a7db4f3551893f63a0c4b6e97ce156a339c3e96726b9f83d44e3be0769ec73bc7df :=
      byOrder _ 0x33e805cb80741eb2df6532f02aad4597e5f69c738fc85b08a79a23fda674c2fd1a4d355a714442a34ad3876be2114737caa68df122e5f3608994a916d70d8bd1730de1e2ed336a0c572cc7fc1f6e9ed8ed4a708 [(0x301a2225495d5665dfa7b83c098688de636a58acb8beb54eb3f6ab12ee34e29764eaccb4295ca024193f30ced8eb2cf1f4d32e934f8be5e0e0027546e2a9463522907a93d67cc5203866a7f3b1493, 1)] (by decide +kernel) ⟨cert24, trivial⟩
    exact witnessOfData _ 499 0x18e32c31aa4a8328947a8f553dcb3c6bb3be23b3407e969a1e741cb49db73895f1c4cf5143ef91b1ca2d4e7d1479927de1bb5f560a7425520026f545851c66419f8095bae32282b81532a58397b1f9552634bbf3be7a 159645 0xa376f704fe309d4424848bba36db7bbcc0c53e255c0b7d91d4c7d3eca4168fa116cf16a1a3e3e433a540be4caa5b80839cf7a7db4f3551893f63a0c4b6e97ce156a339c3e96726b9f83d44e3be0769ec73bc7df
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert25 (by decide +kernel)
  · have cert0 : Nat.Prime 1447 :=
      by norm_num1
    have cert1 : Nat.Prime 327023 :=
      byOrder _ 69119 [(1447, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 110527 :=
      by norm_num1
    have cert3 : Nat.Prime 0x977b3d5ab3 :=
      byOrder _ 262144 [(327023, 1), (110527, 1)] (by decide +kernel) ⟨cert1, cert2, trivial⟩
    have cert4 : Nat.Prime 18253 :=
      by norm_num1
    have cert5 : Nat.Prime 4672769 :=
      byOrder _ 3869874 [(18253, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x4bc1d111 :=
      byOrder _ 0xd444e96 [(4672769, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0x803072ce24cc6235b56a34449 :=
      byOrder _ 0x7ba9a2eaca8e7406d8cd58adc [(0x977b3d5ab3, 1), (0x4bc1d111, 1)] (by decide +kernel) ⟨cert3, cert6, trivial⟩
    have cert8 : Nat.Prime 0x4c6d6cc66e934d42d242e66d3b40fc65 :=
      byOrder _ 0x4607e5728182e1f8a7cba3bf38252f93 [(0x803072ce24cc6235b56a34449, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x5a28db53e7e9a2aef4fa05d4e455fd707eae723f :=
      byOrder _ 0x2bf91f3676ca37b6692ed243d245cd7a1679b80d [(0x4c6d6cc66e934d42d242e66d3b40fc65, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0x10e7a91fbb7bce80cdeef409fa7d0ab187b4d501d :=
      ProjectiveCert.byCurve _ 0xca200000 0x8ebe4040d46e6f915e23f13ddf30d98909c02b0
        0x35899c1277da212dbd1369742a678d4a44dd47a5 0x10d40d3f1f129f6d8299a1bebf0cc10f7f2672472 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x757abc80c15fd1f3699cca672d1a1b32f47badfeb4a0bfe965 :=
      ProjectiveCert.byCurve _ 0x104fd424781cb0afbf3e128de375ab0904699cd8289c4c808c 0x7d3a486ca28f0791cfefdf0f6efefbd9cd754bd5ad0d4b323
        0x3f7ea13850ead3c0a8834a9812e3df404d82a156a9498625d3 0x413f5091e072c2befcf84a378dd6ac2411a67360a27132023 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x92d96ba0f1b7c6704403fd00f70af0dde8d77636c965d0f3be41 :=
      ProjectiveCert.byCurve _ 1 0xd77f42850ac45e7f02eb771e76a3217589ce88677641f02ccd3
        0x27ed09887f159a77390a3c9bdc465149d05c98d72d46b06e9834 0x6e2310b8b549d4d43302fdc0b94834a66ea198a9170c5cb6ceb1 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x977fb3ec533f0305b3fb4954addbd5335da97b74db05eecaee441efd :=
      ProjectiveCert.byCurve _ 0 0x9233a62af11acf5a3d5297735e2c1e199d794e50cdf9a2f6f730fe3c
        0x5e6b655f18e02d3ac3ea06f4071e8e66e66cceaab729a00c188b0c9a 0x92c2d20f91be5eb7c47a79eeb51403bf00724350ef59754b1fae677c _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0xdbc0fc877314450789edaa5ceb90b750be6d0ba5a349a9b60a40d5269d953b9 :=
      ProjectiveCert.byCurve _ 0 0xd092e129ff14b92e83b24583e3117e087f02d0fe20e529c7ed678fc4f3edc3c
        0x862ce51e87d8f7e091309dce373263e0eecc55d777d27ba0b7609193962a804 0xd55fbcfa38d8fb89cf6d2c292900a631cd5070fcc4930281c4e125375a26954 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x1e6fc62afb1b19e50e600f67618b890bf85bc58cd2af2baccbefa4bfffce47d9f69924121 :=
      ProjectiveCert.byCurve _ 0x1e6fc62afb1b19e50e600f67618b890bf85bc58cd2af2baccbefa4bfffce47b7b98324121 0x1bd33e911eeae672739d00c650557b4b56db8a020f56013a96d2f685dba69104ae5e3e5e2
        0x17e94f9264c2a227193f936afa5faa213f4de790e7583a5f4159a72e034c9bdd472ba22b4 0x1e0808e92f5b9eb6e530411b974e5d259989e5134e032f262291528c3ae0f2d466b9dcaf9 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x1253f491b4f9446fd6d6fa80b3b7dadb48c509b7b1b204b57058d60115e985aed08bfa2232b213b :=
      ProjectiveCert.byCurve _ 0 0x889455bb4b41f1711b229583070338045025e9a88170a2145903de1346a4b6c5f89542a917f252
        0x2094cc6fa4a2cc4d0a0acd9c88b66764bf4998bf33f74c2b356bd53008c7e1c8399d046602493a 0xbdf69f0f19206dae832e64a4178c9112a5875bb4c358919c6d464c9889c335d670688529142b7e _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xa86356faaeb224c385d71d7e73292abeac924947dae21fec8da4296609fb25f06825cd8d650691ffd :=
      ProjectiveCert.byCurve _ 0 0x99e7070204446b390643a8727a34e0aa3e7c8b68b8f4d74f6c33bd3b756e0a74a1c8a3e94c44b34e8
        0x77cd6515e0b63b4f528fc2664bd3ffeb0c77dbb95f3a44719716c0eec992476a862f8a66e553d6b33 0xc7922e329628776c78b319796c0add53c30c30ecdd7dc70565803110a38878d11323526eb09f7da1 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x83e2e40593607b1f299b3da170b50de026145135a2962c9bd988fadc1c99d58b20dd7dbde7645c1d011fad19 :=
      ProjectiveCert.byCurve _ 0x3f86766b55acc5b7e2294fe786a06b04f06b1529c3d77af4d54e9fe66e6acb1086b9ea6e1187681b6098de80 0x23fe5c1dc584797a755b73b4c2298ed9da8c43cf04781511cf9b57190dbf71f16cf83acefccfec6dd1135e
        0x82db26572c8817b59403acb2c48a295399056a285c40fdfd15d1c151f742bb33e0b3e5aa17284c5b6c14ee1d 0x3003aa9eee1bbf7bf12563e92c2f5394c7e4ea466ecc2809a2ac6cee7ff282863dbaf7c1381a6cc467b0e753 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x524dfe88fbc4006dc73cbd52c8c038fffefb835aeeede44670b3fc8c20e4157e352669c2cc415a703346272323fc1 :=
      ProjectiveCert.byCurve _ 0x4bd589c9ac89d5a80f9987f1da08d8f8fa9ba7fddc429d0c4d4a25b67c8dea4b862fc096835d17c09c48f72762389 0x278870efe14b2d37c8800bb1d78f2c4d36167517510241e01c52946bd3e2872d93df21a3f3d10c70ad92b581225e2
        0x29d61ce02d4e21cc5004cfb21499ff86422821c15413f9519988cbaf7d06017bb02f5af6731a91a275e49619522b3 0x331f1e1cc4a952a931b6ebc70cfe773fb723b71c31dfaeb03f27eedda4fcb74a25dc180a06e54fb424d4b188b3679 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x1b7d3c3aa85dccbb1146c4a4206461146df969d685ebc5caf77d14489d3438dec9de0698b4a6b0eec06124144e4d3070c75e8f1fc9 :=
      ProjectiveCert.byCurve _ 0x1925c57c9e8d4a8ef81ba4167b15d432c1b91e15633877bc90e1b93adfa47c08f21318b6e95b4631320cfc579890a34201f08bf9ef 0x1765ff9154511dfeedf955a90a28f5711cc358f625768efa4a8019023d694391916d4713d69152c8db1a860252a9d8b5b29cac5c67
        0x1903e815c076ae1b8ed7c512b0db6e13cece66c0d98c21cf6a18b1715756befe03a84d3fc2f8f9fc288e3b650535daa2f2a6a28e9a 0xf30ee63eea7a49737103f1c77a4a88d8933521e0dd2418c323cecc92e7800837be43e9fbb590c139bfeaae65b4fbd6a4bd67ecf23 _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x3732c5ea2c191cf1ec2c9e695c480c6d5b05187977ce512f6d4f7e902a7a48f7e3a7ba5ce5af0175e06c2e36feac3f5cf46d30c9ef87f7e981 :=
      ProjectiveCert.byCurve _ 0 0x34bd00cbe66901c5af0507958cc546a650d27824a046294ffa63738d21edbbc3472f71423065e80cd4ae5453c00750753b107260cea4cbf4be
        0x2816f43054a604ed29948f9026b7012153d0272ea87febe31221180cb92b3f7bb9346b43eb295ee98d0a18504bf93f56e577e98493d67e2491 0x1ae37b5df276e2ae5a0a8f60e92ac76b52c9d34efd16f19236fadb13c44e09d4d0e127131151b41c101ac4d34d64c66490c97a8643a38d673f _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x313704f609d1640eb2d2c83d70873d1480674b124d11b3e28936209809aa03a313bea853c20bec1b569bc2ab0337bf99cfcf0f81ebb4675f95019 :=
      ProjectiveCert.byCurve _ 0xf79261a4be55cd4efbea550044e00e8c95cf6763cdeb1afc936b72433f9bced602e2663e19ca27db5a712757dc822b76ad31fe7ecae042f3af3b 0x11b4b97becbf24dcac947cdf24e44e19e3e6a76aee3c0058a0ca3d0d2a56bc7545af009d6b48f539c4b5b02df6c2dcd2c6e84e5b07f4cea1b2ca8
        0x17f1de57ad13c53bac1daf41d87db3e3f962bd4644c3c360ae2672de97d04c28bd9a60e8d78b808713738f465858a4017f5df5cd3292bb5e92047 0x2c5a2ccad5786fb2cb7b0f0ef0b94a5f3bd0ac94a06a0b6734d1b9f8c2c8e57f3c789f33ef16b48cf29b8658a7a50c599366dda36bd6c1de43740 _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x1baef2ca6585c848449690a28f4c125b883a1a3a4b59f52f6d2e72558575a042db49bb25440d8025a2018275326215d37c4436524489b0179bb4f1 :=
      ProjectiveCert.byCurve _ 0 0x14343cda037de105b6be3f0d0b3d22009acff41dea9034c3692b167442185607f518d168daee13175ad2db97298b0c5e61e4701dbb98b142e1cca
        0xe8795a6cc6edb45fb3fa61d17fa3839d4edc033fda0e02472bced7ecfe23d0071de5e841522328069150b998aa4216b7c9a40104bb6b13226bc4e 0x35d62a77ff334869694a643f11c1ff3c3923cde46c83cf0092b8eb7100647f5fb370433d6fafa65349f6c2ababd4a286bfb3424842336fb07e715 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x4ddfc7d857247a5cc547b7d5217588d16ebf1e4a8419b3ee6ab6e224e84ebd22b403cf1319090b6671018852a6a71260b87f94dbeb3e4102f3f6a3b1dd7d9 :=
      ProjectiveCert.byCurve _ 0x1cad409a33ba21c4a68d3ea53ec433ea378e3e426f7caf8bda7ba8a406326cddb3748a37d8dee3566dc4b489c62d10d324b377eb47399074186e205216719 0x2d79bca839d0ab6e97008855c16e7740abad55d3dee2a3412da376c4b6e3f5a4c85150c7b4639c27ae50583b17885a024ed5702a327e54669da7e3ca45295
        0x3684618eab6212417e0cae1b1db18c224c77f9618166ad26fdd88dc59df0a020923e609225e2af2106d40da6d1a6beae4ff8a62d0924616d337eb40663038 0x3779dde8575c3dbe3566f71c5ab05d4dfc599a9e7db7e945f4d1b414b2d150475d8f5368f8af69009e50a11829346c1c6a0eed0b28d4160ede58acec456b1 _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0x2964033310982637576f6301b8eea78947ca7b7947c322b324901c33d7a50de364308b3c74cc1f1d66f4dc1ac8c74c05a90ae383d1496974641b4003669822e4f0735 :=
      ProjectiveCert.byCurve _ 0x2964033310982637576f6301b8eea78947ca7b7947c322b324901c33d7a50de364308b3c74cc1f1d66f4dc1ac8c74c05a90ae383d1496974641b400366981642f0735 0x1784ab047b4231724100e34be34013176473a232278734bd3bdc10945683340303062fd03180e1b82b7c532923800dd2b59dce5bd0cca3781514ebe381f72aa61952
        0x5fc2687c88b61ea6a95b925abc4c395403dedbc308895d6c88883e96b23e9ba7cbf4f4f3dd36cb39107812fbdcbf772e71342ce733a204568c23a17249a1b6dd5e48 0x2255437262a73eb5f9532a1a1da2bd23eaafb6f98ed59c929cbd1166801034bdf7d71bbb5ce6877939d8ee44fd3277b3399151a96644cb385a226e1468b387b86b2f9 _ cert24 (by decide +kernel)
    have cert26 : Nat.Prime 0xc2f2cc661d138f64b40e06c6faec1ccb1c18f1abbab1989cce503bec67fa4286b4cb25c05a8e40006930f92e4e7e6de172e1a1d9cf2050dd71465562f3790213d0cd7f437d655 :=
      ProjectiveCert.byCurve _ 0 0x9d5093f75b31cb9023a231894d7790db1d15b241d5ec3ebfee3e5ac92b26ac22cdb0c773c6f7e93815ac07f246de3f9a5701874019c22ce16e3244723994bcf2c6e2eaf524d1c
        0x5faf054e408a5faaefd78b6ede35d683e2c987de10914ea0265584827138bb6a0d4135f6fc717988d874a65883e0bcf8772779741c30b10ea7340c02ea99aaafd06d43031f76e 0x1f99ac4b54bf038434a0c793b115086d99bb0199a6c235437bd74a701adc188b05da9316d2c0baed12ba2a13e7bd058efde2c80988690e652319d3829a3ddbb3c0398fc056831 _ cert25 (by decide +kernel)
    have cert27 : Nat.Prime 0x820804fee4b0e1576f171ff0ce7ab11f35b9f6271f34d739271062b5ff96615d03ceaf68660d24b825f1558fab348df3077d85e9f727ca530c02af29c214ec3928ecb2875ab30cea409f :=
      ProjectiveCert.byCurve _ 0 0x168afb68c4854aaee62c6f8517d8b3fde15802b1e058164e3afbabaff68a99626ccdaac0df725368202db02c74d7b90736a0692ea1ace9beed84814bb8e27b7cf89f4ef4759ad865d0a6
        0x3712f302996c5a65cb5a9fffd75d4b2078a947b5bdcf736db2675f0ba40650f8743e49dd47790bb66e4162147a25e2126d69b3516871ac5ef8e04f9d031a9dfc161261cb4513fd77c3f5 0x34f9c925799d65498c12e7164128810cb712df8b32a3bffad706acf4d06cac6843ebe8a5cac2fbff2be70fe532c98f2a1f7efdab2bcdd72b50beb923f9bcac17498fd6f4c6230542fde2 _ cert26 (by decide +kernel)
    have cert28 : Nat.Prime 0x1c71ff58b8eaf9a80f2f7b1c2f659099712d2f0166bca9f53cd5e25b982b2779c7d24e817a2d4bedac4dfffc24a5d037b9fafb0b6c5e6943e0084552d08c046aedceaa5418e533af6bfef77824c1 :=
      ProjectiveCert.byCurve _ 0 0x86b10e2c530889ef646e71bc31ea363a75bb1c41cbb77a12e2500c433ecaa417689bf1dc06301eb448d2a8991ef9a9b0ff6f6e664531911c1007c6ffdbe5fc1d41002824f677876ea2d08b4a360
        0x5c0cbd006f6eb47e7aa0bf4acc19fbd08f9f65e488afbd6ee1d3eb2460c762058d50ce9a8ef99bb873a683831940571d61730a988663c3bef284d1a99d65d7825597da64bb8d4c8b214491dd5e5 0xa934b014e9dbd504720faa88ffe0afb72772257ad3f05013813084b16ffd13a12bf9e74ded912cd4eb47d75acb17b17b4cc78035e297a551ccce920978c55662363a8d2c1d1ae4279cae6144b26 _ cert27 (by decide +kernel)
    have cert29 : Nat.Prime 0x17b581dbeb70ae6724b8a2ba6ade381af75a78501913befc84c4eadc8c8d175c6ba79cc6251532119d35d3fc0190e829604187e9b9795028c8df4b9904244452e12986e209d5b99ee1c518d42654b2dc44e1c0a0ee317 :=
      ProjectiveCert.byCurve _ 0x1145f9a23fe3ec0976bc0a17af1ccb96eafee85d2d98dafd2abb69c940c83c775d5a39b49cde0420e86d22512248afb5d1cfee0a9fd04a92c25fa3c714450389abb4787d4d7299f8e8f5b047ae3e352a12e935eebcdff 0x914fa2d1b05bebf841df5a8305318a13177b03c0b43658a15cbd296f1876ea951e2d329fd99beeae3b45722f296294602fb0de6560269acd6018e5fe5fe79cb253820c2cac2f61a1a3725f3644e7def5e2c2290c831a
        0x7cf39d164f7eb88de8fc8f532b992030b4244d3881e94192cb382f8fe3881d85b3f2c59854a1106fce01b7be42cfb30edc8f535cefa86b4516e5d9b94684fe1c90ed26d83efb7c9cf58b06a9a5ca7061789c593349bb 0xb8e9e030a91e2fd30066fef5c98ed79c5fa706dcf66cb86406e2a3da5e082b09aa8de569da01b801bd6922ee0e642808c321f277cd1a5c4ac31b62da16d48cf8ab29deaf535043e66ce55522247615b2ac2af42926d8 _ cert28 (by decide +kernel)
    exact witnessOfData _ 503 0x30e65bd5959867b4bbbccfa07c6a53b79e2a982533b8b9e8d1d62466e1e3002e9e09b358ac7bb744543f0537c33aded5568728520e8a35541e4c8beb988acceaf065a6323448ced7b1a683358f0eb0e64e119d4beb41b6 33 0x17b581dbeb70ae6724b8a2ba6ade381af75a78501913befc84c4eadc8c8d175c6ba79cc6251532119d35d3fc0190e829604187e9b9795028c8df4b9904244452e12986e209d5b99ee1c518d42654b2dc44e1c0a0ee317
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert29 (by decide +kernel)
  · have cert0 : Nat.Prime 179 :=
      by norm_num1
    have cert1 : Nat.Prime 83 :=
      by norm_num1
    have cert2 : Nat.Prime 802279 :=
      byOrder _ 470836 [(179, 1), (83, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 0x19fef3a97 :=
      byOrder _ 0x9abef074 [(802279, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 79 :=
      by norm_num1
    have cert5 : Nat.Prime 41 :=
      by norm_num1
    have cert6 : Nat.Prime 1340947 :=
      byOrder _ 1055787 [(79, 1), (41, 1)] (by decide +kernel) ⟨cert4, cert5, trivial⟩
    have cert7 : Nat.Prime 0x1eb11c9 :=
      byOrder _ 0x1000000 [(1340947, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x5c1355b1 :=
      byOrder _ 0x2a47232d [(0x1eb11c9, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x18923ac438d9cbb21a7c6eef5 :=
      byOrder _ 0x144cba3737889aa062060525b [(0x19fef3a97, 1), (0x5c1355b1, 1)] (by decide +kernel) ⟨cert3, cert8, trivial⟩
    have cert10 : Nat.Prime 0x36689c4d204f06f074bceeb621a3d9df797 :=
      ProjectiveCert.byCurve _ 0 0xc7cc6b76382cf2be3be52a565c51a8b3d4
        0x6635c65f69bc926a1e4a0adc47f27bc7e3 0x2fe0510959fb7e032700a6d8336a3179be1 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x274ad8a0b75725b56bee1ad7571d9c8d83cb61ccf :=
      ProjectiveCert.byCurve _ 0 0x10e39e6a1871e417302ed864419847c28b438b6ff
        0x23d360b370df1d501726cc3164c5f56d3b498f5e1 0x145fb2b2262d2fff4171faf4660f5aa8315ff9d29 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x1130bec65036207f5f3829b26e5fd5ce6dc99657d4d :=
      ProjectiveCert.byCurve _ 0 0x1029c15d4fe8a0a6433b3db50f1251fb2f2f298a1bb
        0x91f4264ee35afb3223ba49bd244d93604a42db5f9e 0xfeac39b2dd34d7f6b210a29f46bb3018219783e5cc _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x7859de7683550ef1cc22202b50d70f18314a7acb035d93bee1 :=
      ProjectiveCert.byCurve _ 1 0x4dd2a6e75b04b92b36f4a25e4bff085c3f0b60ce6d556060d
        0x13ba3a83e2a2754a960a6733660ab9a0893f1dc919c9334fbc 0x5a4366d8e27fcb35591998207ca14b5224f7dc1842862ecf29 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x2239df9bd36d62132739244d362982a6bfdd512de97ac3e045d70d26986d2573f :=
      ProjectiveCert.byCurve _ 0x2239df9bd36d62132739244d362982a6bfdd512de97ac3e045d70d26983bdf39c 0x8e20059c8410341a7b7807e6fe32604f01c69a04542fb8140a4f9887fcb3396a
        0x1e756f757a4fddcd8b3b1145e4d59be7a16c55ab2e6a4ed5ab479120a5ede0b3d 0x101c76ef6cb8d5aa81ee3529564e9b40f6ce31ec46c57859a7e7741053667121f _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0xef951d42c7fdae86128ffe1c7b22928f797b5826a4075104fa73ee65d48d42c71 :=
      ProjectiveCert.byCurve _ 0x90a97c6ecd2c5833574c7a753eed0b279ca5e9e62567e2595f8b44e8a7a9828be 0x5f472279b461eff8b46a97f20d8451c669b4dc79dd72db352a8d2457460979cc9
        0x6410c357fdde34ac37da2d3e9e57c3cad53b50e7b0b9ee8dba2abe0b6d15b4208 0xa7658ee38a689f88d497dbf0395f6c795250d833fd2277faa62e05bb1eeb1ef4c _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x9fcf8109f47c657168d289ef35eec1dcf16bb86be38b20470588411200bd5573e802d5ac0b :=
      ProjectiveCert.byCurve _ 0x9fcf8109f47c657168d289ef35eec1dcf16bb86be38b20470588411200bd5573e7f9dccc0b 0x38836ee86715a609682bbc2a9f9510c7205fffa22bf8bc9adb3297c4aee544eeba09beeb5a
        0x290a18af0e81403f8953aeac6b0d0fb5ab2a033f14bf5246f0249f885283ddab773ee5eb22 0x7be78f2d2a9db932b35b1adc35b07fa4098a9a8cc8c143c8f672954fb37f6847b172087587 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x76421d0ccddacd511c014bf1f378dd94eee6266008f7a084fb41e2d56c00cdcaf2e503f1c9e77 :=
      ProjectiveCert.byCurve _ 0 0x6d64a260ff900451f2035ce96fab667877816bca847956f0aca0384a34783e3ac6c3aa032e278
        0x55f2b4e237de1396a8dc531f2148150b230de920454dc2000d02cfcc16aad07471b9c53a36372 0x31cc533a0208f152c1e5d7caada6806604dcb2c396f1a56075ad16a21a1f75464ae165770cedf _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x10712bfb4fdf8c00bd9e2f415d9bf566eeeda11a1c3155b510fdc973dcf8b9eb93d0eb1dcd4451bf2fe55b1 :=
      ProjectiveCert.byCurve _ 0 0x71fb66b8e53ff57f61cbec2aa95d09b8c4aa14a9be68a293f53adaa7cb73040d24b9990907e2721f7eacc7
        0x1033e91ca0a4e5421891025361efd5024fc9bbe2c2135e73d68b052a71e2c17d0bd5f25abc8b46842a42668 0x3aafab1369ba9a6d24cb939c96900f1c5ce9a264414324c5b13aa48049b4f5436eb2df0eab773f5865658c _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x2d26a3cf902122bd0673c4fa78b04a20814d62bee3025cd613b61d07de02b5fcc7a28367935ffb25ee475b7549169 :=
      ProjectiveCert.byCurve _ 1 0x21baa57c3b961290e446076b9ac66c13483f2544c2feac6ceecbd40ec188b48b0a289d2915f7b7deba37e878599c7
        0x1998bc5661c292f9306c60b1fb03c5d2cca0cd67955f3a6bcdd32913d67dc858a6dfbd648343d29498267e9d93ea6 0x21dcfadbac18da0dc4d6d3bbda84379860fa0a0f2a41c5a08ec895c5e682087d95b9e28dae87fc5c72b58497f6d0f _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x2f72dad0cb6bcaeff8c2b50ef29d3996425baf227721c3647a0964fa47b2c5a78dd5e741ef47127286753ba4b0c3f31bc9b9 :=
      ProjectiveCert.byCurve _ 0x1addae3dc952b5aa1295d2e2c1bf719f07bc286eab910bb6398078ceb7b36fac68317f29fdf190510032806ce328187b980c 0xb94bf9349521d71106f16454e710d965026d167e968cb41f38312bc38ec90b7ba95638a14d3dd507069a8873787753e1903
        0x81296891358663e1847d0a4eca5acc9741bdf28ca9051b3f13a5c28e034601fe6be43c44a028d2b583379401cb6f77de3e4 0x17f57cc4c92c728316071030b932d7d7c2ffdbdebacb0d67f3fb8b8db9ef6e169a55a18e1e63cec17767a544fee7e159c0ee _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x35ef8ebb573b87aec7c553cffdc8b875cd6e38142d6b611b36b0fd4ef79f9c41e2a9fd650cd461f244172df8f3dc51940ca3cf :=
      ProjectiveCert.byCurve _ 0 0x168013b9392c5ada4a9f6bce89697ca0876a98e4738fcd04e9c4d24766bd6427900e381cb4f4ae34e02be51c101cf4b422c082
        0x1d4322f24bf387ff37ea4bffd2b2f46c42e014fd617a797a83ad868166a788dc642a55b59efaa82df303cd426a785090506039 0x52b814a234c2e998f778e29f5c0855a7b9413fa7ecbe0c1ca6a173c185831fd13398d5f7f5a6150e7861037916ffdbe3d8217 _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x1aab84aa06e79661514ad785008e0bd086e35713515e7acfb674e8d63c7f7fe4d20c4e3b4a42b9b49f62e708ed4fe386b10be23f2e773b :=
      ProjectiveCert.byCurve _ 0x1aab84aa06e79661514ad785008e0bd086e35713515e7acfb674e8d63c7f7fe4d20c4e3b4a42b9b49f62e708ed4fe386b10be23c1a1398 0xbeb6d33001651fd881d26d033df42a4ae151414ac1b5a42e7c04c9f0a81888abd5d3299a2ba7b544f99d30c42801b33eb90a6777215e9
        0xa244e860537ec6ec153a2395b2e4b9f759783bf358db47ab818f7c410cbb0d9cda7039e422ff4eba30cb5df5e836e34439e7a30a1f6b2 0x1917bc91c7cbbe1f40dba3596dec3f138a98b10446aac6e24109985418eecfc7236706e9834f3e04d30f2b48bd6c47191e80f455ee6b3f _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x34801fda4ddd4fca0ef1e9d1b65fb38a5514249dc5c5b9a03bd900cbf6fc058ad5c1acd8680f92da660f92611b1890499cf7ebe211d15deb438f05 :=
      ProjectiveCert.byCurve _ 0x7b1eb7b49643b43f1393c0530bdf503819224ea313a7122d8ecbedab02be3629e4623986a6d2427c6e8897083c3f1a7ad1a54503ecbdbe7d51480 0x315afa44ae637dd1fd2139c22ec409eaa6e01ee1cd7f9df5ed1f67018a1e6d84a53620ff8e5f85731b1c9882490534055cfe378fbef6d5cc78ea9c
        0x2296dbface82fe1b2812630f0f9e853c7110950d3a3558c7ff3a923a2b115017ddd7386f4fbe12d253f50d5b3e3b9682576c2c78a2a2647aba052e 0x30b41e13adc749adfe047eb5feb533dacce8a7c2b7490cd2953b237142d5fd46a5dcda6fafba55750a9a10a381ace7cc9af54b03778e915d0a69b3 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x3446db178efbe020c5c91c6f685d83a5bc6ed664d4abbdb17fcfb855d87ed8421cfe20b704c6ebfee5a4674c8f2885132dcce528a6be2712be1e715c60d :=
      ProjectiveCert.byCurve _ 0x1eb08f35401ab495f7d2e158b46f83e0e05cc93be59c5d5b6b32da8e8c7d45975b27bb7b398a757c51b5eeb04963e9272344552e97c61f447dc1455b7c7 0x179341a8e9218a6fa9fcb0e3eaef154c76d1170ff2ecf99b279f026509b655ba9eec2c5c9627b5f8525460d35a0e30ba53a4fe56e2644f520ee6f3ca8b4
        0x2ff5296e6ffd40d1ed7b712adf584f122cc548e1922b9332c26d25c66fdf2f1d6999dd9eb98b756686adf514091b68ddbd92680656053dbda2b70c2d99c 0x35dbadb2458d67282003bda731fd76579118e2bbd274be1cdd17a80cb7d941c4b8aca92350a0e0bbebb14c02c8442a633d6e02d5584b4878f5dde21b32 _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0x4d674c367bd4ef2e759cf92a452ac7ece0748085e2d36893fd3073474b9c3c91d98c6ff2fde90df6db7edf23e06ee0a3645b7f5b845d9430d481237e114d564abc07 :=
      ProjectiveCert.byCurve _ 0x4d674c367bd4ef2e759cf92a452ac7ece0748085e2d36893fd3073474b9c3c91d98c6ff2fde90df6db7edf23e06ee0a3645b7f5b845d9430d48102e74ef1774abc07 0x23284b63ada9bdec3476b3597d9f3d3a6efc761d0a150b1bd89c89eb4db01dc1ac8cf9842b6d02231694659d52c52e809fc1cd7c276ccafae7f709838e935d323087
        0x115c735347d18548d856b96f0544e4e73650a96f12f7de6d72325ef3477650887fa8fd53e2980a4440602413fdb473a76199dc3f0f2b02a5ef0195fce626f91484e0 0x3af3987f5c0cc1c07d18aac219d24354667000277f5451cc7d562ba7a826be42ccaf266025d8fcbb14fedc1ce6471e03734021a9e347ffe23284ec5d6e0fa93d4141 _ cert24 (by decide +kernel)
    have cert26 : Nat.Prime 0x1d4b6d6e0e755b52587464d94680f61e18c90fa8b94d9b7cc12ea34c6aba59e8f3072c3f8e6e0ce717a370b33000ceb36a35101aa791eb78db35d43f57766d1a7617a57b25efe3 :=
      ProjectiveCert.byCurve _ 0x1aeb87d6377232525cb8237b22650e36efe250222a385e824590b8634af93d83fa089e9b598474bd512ac6696fc31acfe04867c305eeaca2efecfc2bb2ecba52af8a1cd3c19ee7 0x2570a7c623ffaf566586a5489b0800e4417c398f30524d4c2d0cc668318f7189194077a0ebf8cca726a11f8b0e1cd911e1e267c50f08b377ae9b95131dced126fca88cf2dd449
        0xb9091871ef2b20020a55e3da29514ef14c10e763f335951a225ac5076415c579e9f6346cef6311bc80964917410e00ebceda627e09a9f9c6f5e9b75b326ed927ebb4ed5a29b32 0xdae59054d24d5e516cec89c999e7d0baa3896193e19635c28df9ee05cb2ae5e741fa6c5904603207b1c018c1ef358471758782b79f4873e6fa7a7c10c12bbf49160704758e6e7 _ cert25 (by decide +kernel)
    have cert27 : Nat.Prime 0xfa5df3d583dc1fddbb6140a962ecbf8bbe13a96f84747545dedc5376b297919fdce86e06954760bc426c9885b5fe521e56bed2627b7a38068c7838c587fcc05a19fdf04abfda4b1ef20683b919c897 :=
      ProjectiveCert.byCurve _ 0xd4922889d53f110a7fd53829d38045c3011b72ba9127ebcedb60d5a04a77243f16fe11f7b992f4a59cff6acf4e47dcc699751ddd250ba603947de7497f34ac1756f99808b434e41229632e1377f242 0x80c429dab71f0fd7197952f0665b519c4a3d26da1e204fa92c802e54b1ad92074fc1351ecb3ae5f33cc5809b90f3e47cbdfc90d6d9e7635b670c002b66942b9d599475b91f628623cbe9223b1d0d68
        0xbb69ca54cdffa7f16504212ce9e4104fc1f19dd6e4e00d9ef92159f08641a72c1e00d5156efbdf5aae253656049d2ca7d6888fdc14c4e513fd15af557cce8e7e523ca55796ec971fc3d5830595a29f 0x4850036288c6a423958dafc8dc08ff558b30bef990c3b2a7c6d326d681b19f10299e05eee4db9347418700c7bc01f522c82964981993395bc14f961198148712a1a3f2417884fb5b88f81d3daf885c _ cert26 (by decide +kernel)
    have cert28 : Nat.Prime 0xf0d404b9ecbbaa466d9c487dd6d404b103fc236a50e771e88f024c4824426f8f66d2b28a74d2262ea1e55dc9ec1363bd8d6a2625bff6fd630dd7ef2c331eb7f6bfeec7b0a928198ef6ae78ebcd374d566c47d :=
      ProjectiveCert.byCurve _ 0x8bc0d6d89be75b0fde4a4f9a162ef90d99324e51500e51698280d26cc92fb49855f5cd1babed4680a4be9fb0a1b866157ace5a6d56e6ade08f9b9ec24ff92c91ebc2c5d6f29739122b505a396234d8583cb86 0xd915095daac4ecc3ab3234994e63d8b166774577787093a958b7d6caa79c1a95eefdb9633028717b5e25e553c4be592546c742f71dda5c81f4d97c5552f15dbab4f2bc6d0338c928bc349b77e47090e76a80f
        0x4ed99eb1df34418c71d0f0c197941908acb8024f86ade2de2618f37dbf4067933b736ed9a219254c0426bcb1db829e3a579e78d4b024dec575767aaa60390b395e1e32b9564d662798e5bc9e8993248782f52 0xb7b8861f2b2f133188c4f9a1f7bbb8be482ff88cdf420406bf3e71b47f5f1008a00baeb949aa149f35d5631b0ab56df2a1556198c00ceb1b6a65916e6d17c2628a33fe1037dab5350bf979a78f906e209e0be _ cert27 (by decide +kernel)
    have cert29 : Nat.Prime 0xf47a829d47a2793615a70984cd4808223c50e6e24928e30d7a768025ddcd4a6e4497a22b8abd95c514a6494b0b6275b67ae78b434840512ca51d9dca5f7410b07ce1e89efbf36b8dab82434c39cbfa667f9a37e3e691 :=
      byOrder _ 0xb9b3052b5f816c049e84436576583342e8a7c55f7f28ee003c56447e990263dd4a32412cd9da681e48fb79b3967279e50350e9b5d294ff5d866f27a62facbc987af8f850569fa18da017f1f63fd33cc583751fd8c76b [(0xf0d404b9ecbbaa466d9c487dd6d404b103fc236a50e771e88f024c4824426f8f66d2b28a74d2262ea1e55dc9ec1363bd8d6a2625bff6fd630dd7ef2c331eb7f6bfeec7b0a928198ef6ae78ebcd374d566c47d, 1)] (by decide +kernel) ⟨cert28, trivial⟩
    exact witnessOfData _ 509 0x613a0497aa700632594668d2175f6874157ab081f7d649a3e936c6608f20575cb03949974ef1fb62db814d5fdf2c0d0e2d0abb2b26e8cc08403e32336e4bf96f1ffa1b71d1f4c342dc3812e17d7035b9e93905bff2c1a6de 26063 0xf47a829d47a2793615a70984cd4808223c50e6e24928e30d7a768025ddcd4a6e4497a22b8abd95c514a6494b0b6275b67ae78b434840512ca51d9dca5f7410b07ce1e89efbf36b8dab82434c39cbfa667f9a37e3e691
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert29 (by decide +kernel)
  · have cert0 : Nat.Prime 3463 :=
      by norm_num1
    have cert1 : Nat.Prime 429413 :=
      byOrder _ 221524 [(3463, 1)] (by decide +kernel) ⟨cert0, trivial⟩
    have cert2 : Nat.Prime 0x2eaf6fb :=
      byOrder _ 1258190 [(429413, 1)] (by decide +kernel) ⟨cert1, trivial⟩
    have cert3 : Nat.Prime 0x4b79e0b0ab :=
      byOrder _ 0x611cc4fb8 [(0x2eaf6fb, 1)] (by decide +kernel) ⟨cert2, trivial⟩
    have cert4 : Nat.Prime 105751 :=
      by norm_num1
    have cert5 : Nat.Prime 0x69b1629 :=
      byOrder _ 0x393896b [(105751, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 0x8ae927ceb610921367d772728df :=
      byOrder _ 0x4da18092b0226872cf100c43bf3 [(0x4b79e0b0ab, 1), (0x69b1629, 1)] (by decide +kernel) ⟨cert3, cert5, trivial⟩
    have cert7 : Nat.Prime 0x672f2c8f01c518057c449744eda593a08eea8ab :=
      byOrder _ 0x2f3689ce35aaca622b3d141c3d543814c42704c [(0x8ae927ceb610921367d772728df, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x6483c12c71d7ef0c926fb85c02ea8e033f7400432831 :=
      ProjectiveCert.byCurve _ 0 0x1204523747baa8d37e8368a3e0d37152b8244cc898af
        0x13f92aca375527526c930a03183451dc7f9d6a7f3a97 0x24e999093ff7922d616aa142406dd27991f2c2679640 _ cert7 (by decide +kernel)
    have cert9 : Nat.Prime 0x400c7477720ab832e2cf70567f9808bdc9223b677f86609 :=
      ProjectiveCert.byCurve _ 0x3fc48e65eadd613172b00a7cfce4d9420c3836c94edf910 0x179bac40424fed0fd9dee6bc203979c8b88ac983dc4d60c
        0x25e359706349c9c2993ecbdb2e33ce59f0d3f03263c9fd6 0x301b50ddf7535fe686236db7405ed26d46142db52bce7c5 _ cert8 (by decide +kernel)
    have cert10 : Nat.Prime 0xca0d321e35a1df6073bf8b9eff07d1411377e80eae637af129cc142e8cf1 :=
      ProjectiveCert.byCurve _ 0 0x14de6dce80256c9158d2495262411ea7a353a0b181f9039917461be6806a
        0x2df12b0cbea3a5ffd6842cdc5fdac8c161f3df7d58b88b03164b8c0408e4 0x4b75430fafcfe89c5bbdfa641baf8199a97c04ded25b2970738e90dffe54 _ cert9 (by decide +kernel)
    have cert11 : Nat.Prime 0x87c0ddac4c08c214cdc4b1ced359409275f6096e51b5bed3d4d4b7850d5f3a9 :=
      ProjectiveCert.byCurve _ 0 0x56666c4fcad21d882fb2925fd60d202ad6203517f96363261267e4b757f4855
        0x2f829cb95be7602654b829e6d2aa6e72fe7e6ccd4513daae9fc2236c8e39298 0xb6c48a772294f90377d3babdcca14b5b66c2efc30fa9d935c001c7f1872cf9 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x5153bff8c64eb2efad2fcf06ac03c10fe225e87d55869c3bb74c01e086a8d352fc829 :=
      ProjectiveCert.byCurve _ 1 0x1103b9046b75b210c1397ea09904cf8ef3004685df13425ed419f533ccd0aa85344b8
        0x30241d683e3ceabff57be82d1b7807b3007c841a111118dfae967e6375589cbf649ee 0x3cfecffa94bb0633c1e3db450102d0cbe99c6e5e0024f52cc979016864fe9e7e3d61f _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x3cfecffa94bb0633c1e3db450102d0cbe9ab8a9d092ef340c4dd28afb691879a57b73f :=
      ProjectiveCert.byCurve _ 0 0xfc72d7aee7f1abb6fa9e9d6b6d72481d02d1751c3dd4773b9fd9885acab142d1e5cf
        0x39bfb04f210ba55c0fe31da9c7308cfbfaac981a4354173887655ccb7fb8d1fb3a2d24 0x484a71c0b045f463449c463ed1ca72b8c9172905f7ebcaf76e0f9884669984452596d _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x3dd580bca1001af41783b8349ac30d8e8ccb4faaedd6bbbc34b87068e7fa05cf5ad3483632dbf1ef7593 :=
      ProjectiveCert.byCurve _ 0x3dd580bca1001af41783b8349ac30d8e8ccb4faaedd6bbbc34b87041150cc9ec3c0fadc4071cb4ef7593 0xf31662f365aa28960368a7d55178956931169ae8462b168a5df5676a24f60ed520df28a0117adcd4eae
        0x3db84638a5377c41f0dff48188224ce77c7e0c552ec0a8337f7192acef8c1d540ecac59df00739df178a 0x3b16b5c68305e903fd2d2fd7ee181d8597f03e899bea8e1f468e8ac3edcb8efcd82af4c0416bdf12c867 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x56789207c92625b158e23399906cc4f558e4516908a66a2556f9d1c831b5327b4f1d4270cfc32346645ccd :=
      ProjectiveCert.byCurve _ 0x3ae5579c80bfbb59d4a3f797ed36141b9b284dc19d830213a110f23c9d6c16477686dc8f0baedf2cf13acd 0x452590bc551a2c94aaecd41e9481b0a97c922d21fad490ebae8e0d8f9a22dc1e74bf2ab92902a349f4198a
        0x28d0f0e612567e9e1f9013764e2564efc88d1463ed9d89c2864d1df85dae02cc83712fc9862c01ba0d8fef 0x34c968913fbfeca469815f5145607af9846214ddce970ba58e676271969054bc9cc1efa57650da97e26ea7 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x8725fdc1629c61fb08a48e86cbada22eada0bc571e44ed4537b23ec617d3693053fe8e8b5e9db7557b767230ed44f :=
      ProjectiveCert.byCurve _ 0 0x20b56782c688dbc58f8af493b229488e9940f821bfcab1f6a0ae7edbce7f6c51e33e5bbea39a715f84efac7345563
        0x61d0521120a904584517ab0ac51dd3b88c6809fcd991128ebdc57702ecaf46ca8d8b1fb04bb7e110ffb0d1c8a960e 0x280b41b48efeed9fb6b57f903c595f76207b7a2cc69929db9eb98ddbe1223221484b6c9b128d8ba78ce0b989c18fb _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0x1e1775800ef4d1d0e4eca3bc0359a91c64a8c9ef65bd58d7210d4ed85df8e4bb28e03694a21eb627be2a8a29248bf7d :=
      ProjectiveCert.byCurve _ 0 0xf66f116e9dc8f470e6d4c35787023710f4d30f3e194b6394cee8587e40b3bcab6176b72f37553eb077b86df61fceb6
        0xa4e3dbaba392248132555406d7e58881262a8e7474969f24d2a22344433f580e6a7c0f285e3dde9e051a99ddb45df7 0xc71d4dc37b236eac4cb091a86b6f764ef6d78442d6d075d05889df3b1158821e6a2ff4db879347d8c1c5eb4a314868 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0xdbe55b33307b4357c609e9808f46e437242a06f3544a5cfb053b4898f81c846775255d8bef9b4a8cb17e370aeddc33bb7977 :=
      ProjectiveCert.byCurve _ 0x105ad13622a811aab0e39e057c3dab758d47a33a70371372bf93a10ad57df039b443731912faeff68ef1b2595a4f658aa88f 0xab82df784ed82168d7a90c4f420c7821fcf93506471beb5954359356d0198f6814ed35089f64c0be348abf1c3c4b548ca177
        0x3a5fb692378c9f90cfe43d9e4dd45069a5ed77cae39595653066e891350e90241983e4daebba19d48083031fd03febfee5e2 0x6569b495db72d21938d7a2f22963eff38b300c3f2b45edc559ca7902f47b6386a21cf219aaf9713f1db66ef90b1362c10659 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x12e5b5d6662a97c98b04da110c50179cbd1b9c98e93e63fd926e4e309ffed5c0bd4395aa873726486a582fe18bbc9812f736bf :=
      ProjectiveCert.byCurve _ 0xb06978cab908b09fc1f41d53b49d6e15fafbf2d49dfb484357946e43d5b5f5d709a7460a7a78e4cfc3734d486070a955fa9ec 0xcb37241d82bfde9af2168a95755e6253250286b238f6191039b8b2462d24f270b4542f7852bd54af5a1b30b5ed8c0038ca5ac
        0x11f21c3d6bff59fa809609fcffdbc5c345c07a78fb66f23717a37cc84b98609f7ef35161734500c6643b0f7b561218a68f7a20 0x5e48656ced874c1508957386efa9c953a7411fadab1a894e69f3b7ef5fb3071bbd17bb0ee475fd9ae20571f5f790fd9c7253d _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0xf5701aae3b73d18966dac9faf444470e16d70e063804b85b37a55d8e80d7cf1e7aa69c865d9ff0baca39258cce34e75022b572322bb96e3 :=
      ProjectiveCert.byCurve _ 0xf5701aae3b73d18966dac9faf444470e16d70e063804b85b37a55d8e80d7cf1e7aa69c865d9ff0baca39258cce34e74e19494c743bb96e3 0x2cd6cec347bb1637524b94dc413323ae034a9e25d96278a1ef6ed5cb2b3509f32b0ae1424f6e49666e3353b8eba02bbbb3de18b86b07b35
        0x1a078f2ebf5e436928e1ed8c8677b99618f689fa2b95fef0088f03b7d98a01007d504de037cb99adec970089e5bfb4f9d5e93770825b5c7 0x780be4e91bb1c47cdffd293bc7f9fba6dfa9bef36561bdf3bdcb179240a8514b0c5b840923745e2b4846bf823e0b096d7e94e8b01d8045f _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x142735a8c925e56d68076ac16b893ef4c3413d6e911ac0478a6ef1a61bd0c7bfd8b65edd6edee74cd0deef065a42cba930ec2f901bbf00b2a5947eb :=
      ProjectiveCert.byCurve _ 0x142735a8c925e56d68076ac16b893ef4c3413d6e911ac0478a6ef1a61bd0c7bfd8b65edd6edee74cd0deef065a42cba930eb53541c4a2315cb947eb 0x54969e571c4127a74611a9ab403926b992bf645a580e70ac12f5207fe5b4fa26fa378e1e13806013fb7c817dc8e491ce71d8164e324a7b1dca2d7f
        0x92654f7b4948820d00b92087b75c3e814a98857f84fbd4512138c58cbbac0ffe6eafead23eaf33577d85763cee5c2363c8c15b5bd899b29ff3c3df 0x134eeb718a0b85b814a08fa4fabbba54689bd591e351f7f0f7e0195c4ebc9151d6be87792cfe2d72c97f68211ec3d81e9575f81879ceca7ffbcc0b8 _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0xe4b522f3e8f2b27408004fb884062bc8b1ffe1bbd19a9c56d2cd34b41c19066b77275a6dc416d930f0fbbd1afa46fd41a067dbcb895c11e3cb66c7276ca6e1 :=
      ProjectiveCert.byCurve _ 0x43de5facb1829537000e830fab949e64ac015aef81710407748d4ce0744905736ac94248335fd1bad4982c4f95809512cffccff27784c6c1b40cd6df91e23e 0x8d2269ad6a0eb1456764f0abad45542851b7eb1c9108d656c42aceb7cd1b0f3253d14449e0d507756319e74b2ee7ccfe534dbbddf7949a7ddb7323f3935a6f
        0x510a31bbf31edad0bca921d87c13322fa021cbc2084ad0663a55efa0841112e1d0e72c5b078356f0814e12aed4fc7279e2506b43ab39a01da86dd761091bba 0xbc684cfb63cac3ddda78cad2f66b8b9ebe8804c6c45050ecc1f9a2bb8806766ec97e2e5eb905d6654adf6393b59238b1c5d17b7d336d1ea47fde19a6fd2536 _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0xcd0862d5a95592fb052c4777ea5b88406b92e4dde0681b27d5faf6bf77306f415b86a9c7d45d4b9cf9fba03ac5178b7a9d6d5b844319925eafa9288f883f1662f81 :=
      ProjectiveCert.byCurve _ 0xcd0862d5a95592fb052c4777ea5b88406b92e4dde0681b27d5faf6bf77306f415b86a9c7d45d4b9cf9fba03ac5178b7a9d6d5b844319925eafa9288f883e86d4f81 0x8986d5d506ecfd8e0706cc50db495b142c0e27072d6c93bd82fd6a8adf5b4f056cbbcff5ab49e492e3eaf65fa7be57c1dcb532bb6291f68914c90dc3c63e63fe179
        0x9f81ae7c01283b6137687625bda51b56818c308a4b48489551b60b3187284d61b4c3558b4daeea82826b2645a582c39b1ff79d7c1fcb7a5d5f4bf1d884f793a5aa 0x700d602a64c3e4765c0620bec61169529af2a21774281ebec7829e116d5afc93ed8be8d2b3efe5ea892b4fde20cf004cc0bf62199cf1f0f6144ce87747137d9baac _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0xa02e8d36ec4adad41c0a97d5af178272540ac2cd575155371f2c10c5951dd6eb0fdca3dff74a3c658c1d2acbb60f598fa0470c094153281dcd2f41f4bea8ffc0ff9f5 :=
      ProjectiveCert.byCurve _ 0xa02e8d36ec4adad41c0a97d5af178272540ac2cd575155371f2c10c5951dd6eb0fdca3dff74a3c658c1d2acbb60f598fa0470c094153281dcd2f41f4bea8ffc0ff9f4 0x9c904c99d0a54b296440d10f419861283e9c83eb8e05dc6b19c15ec59aa257fd5af529f44203834aa44552e66b4d8e23ae71bbac14ec71a9892dcbd54916e2348376f
        0x6b2e8b1827899cf9a6f7cac73627b85cd56d2a8d43457851b8b93bb53378357848c7eefc3503eec04f534fb717dedab39c80bd8ddf59f53eebae95ab5c2fa19b2fedb 0x280ba34dbb12b6b50702a5f56bc5e09c9502b0b355d4554dc7cb0431654775bac3f728f7fdd28f1963074ab2ed83d663e811c3025054ca07734bd07d2faa3ff03fe7d _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0xb6b51912a5856199effc152fbbb6d0ca67dc46323798c532df8e43215e1609241e183e269174552b71b6baea34007f4906fa13869d0a8feced456f47719e1fd3bfde1a1 :=
      ProjectiveCert.byCurve _ 0xff80e2c9642e0c30756a8c2fcb6b0dfa731806536f5ea240a9e5a08570f44ede84503a5289d962468414aaee0cbf79915c239060e4cd5aae507fc150e9d10a8b972fef 0x5b0ee2b64459ab06e421391e20f9683a10ab2077348c5b9582ad3084eddf479a735826037a7658516a819457bb5594863ab83b23f1121fa5f149c0638c592780417e324
        0x616160faa95ff0cdaa0e4c65ec4cb0ca9181d3e96f95fd9edba7675ec825efb9797a1d3b86adb188aadc5450ffbf10ba3304d08edb230211f5d6fcf64e405d34ee8206a 0x381871537bc8328e0444ab65581aa647d39cd28ab5ff15010a6845cbd9ca193811d9b8cc4b8d23edd36f293e3339f9d83ede977ab7e66e46760a1e8dde7cbddfebb92d0 _ cert24 (by decide +kernel)
    have cert26 : Nat.Prime 0x1d7d49a52e0f1dc01bf48784bf3c5eefe1538ce8876867d6fdda4d380e3474ea4f51639946679c24f0f2b81009c2e8df8b1228092f9cff90a162860fcbca40f028b2acdfd356ff9 :=
      ProjectiveCert.byCurve _ 0x10462b162d542c533f1177a18a153ce655fcd8684ed78e939f5d79f6d9531573ae024528ba5347d2ba3385ebc27fb52a298447d9706b6de16d49742485d09c0e975150b0fa4a669 0x98c7f215a808707a51ed8630d935e4f8f5f8361a76d1cb588f8973621515add7d25b1a01e7d822844feff22c8ea199db4314cdeede1acaf65cd8f4a48e71017f4c3fe619362588
        0x18c427b42ac113c2051c9614a104112227badaef3fe2a62f11b80aa5f27cb457d1154b518e5fcc6890cbcd65f2f2db9ec59086fcc2c94529688610bed02433def2eeb08b2ec7a0d 0x16b77e4330b5784cabfb9cae0f1bd227e67c5dcf8078cab0752635c5a1c14ff509311f7050cd2335424a9d77c1740e5ddddead2945fc488f5e375ae5e725e0904eeded0e9ec7dc9 _ cert25 (by decide +kernel)
    have cert27 : Nat.Prime 0x11b489056f57a036cbaba68e7b92543ac1388cc2c617f08e9f500845c86f5294d22ea4fcb5d09932642b636069a36025f0f5442d38cf09c3ac70b49517bae8b2635107a756b00267d9a157d72b :=
      ProjectiveCert.byCurve _ 0x11b489056f57a036cbaba68e7b92543ac1388cc2c617f08e9f500845c86f5294d22ea4fcb5d09932642b636069a36025f0f5442d38cf09c3ac70b49517bae8b2635107a756b00267d9985ef72b 0x6b169eced8aa1103bf06b8cc2785e8de95e8f88e06c734b8bcb4005c54e1a4f0925d74544c624629d7900031c3670257908cd1b9f1593a8c62a9e4ef668e86a45290e89c181b5d2d2d14436b2
        0xc03304cc69175ffcf69da7c6f2df448966aaeba879a65e19fcdff1860c84683efca671733b6bcbb52250ba32689225e57c9d45ca81019d34cca6dd6594c86bd5de6f4a313c2d15e0a834db6f7 0xd173c3112992d45ccd0ee9fa34d0356484b93f20751e7ed3594d435466582f062b8ff2e03e736c8af12f3951003b6fd99b2e894fb18bc704849f3d3a1f53f6405d485dbfe66deaf1a9ecff965 _ cert26 (by decide +kernel)
    have cert28 : Nat.Prime 0xec58bd441c017042d725597969d024fedd03790b9c46dc026ceb629e400d03197a04060b28af169ca49bf25aea0456d4da3e63a909b9483dedc10329eeb7452b1afca09b5470dca1b6fde6c36ca4bd :=
      ProjectiveCert.byCurve _ 0 0xd959b808f322fd1ea26cbf571118ef918c66274d4581c37de1e907875125339798e407a5885733d4e5bad76c74796b7fc7cd9303d6c86c59b9bd67824cc77f4e3efc31f1d49a973d6badee28917579
        0xd2205467d563135cde89826b2c14ac43ad581d67a29b86c4132a551e0243657a9b8400f8b704b3b5bc1b1582869eea1b9312a0be5cf03cbfd156a318197825cdbaaca3070a8ee0bc40e5158cebe538 0xc873ce2a02e7d9e42403000a9e766d1313de30c83b134cfc4dc9e4b40dafcbbd9caaeaea9a9829c08edf8d0d11d8f7db70eef186bccd52648623a0921ab9724a420beda2dcecd4e31eb3af3d77c2c1 _ cert27 (by decide +kernel)
    have cert29 : Nat.Prime 0x3420d28e49d12078193d58c08de2541ef4a54e0759dfb10cfe61edfcd5e162c39f42d581c61e3b19c554449bfc4bdda01228b1e09c7a4419e777194653a398014eaf2f49a447b514d8b69a29f4dcae7725753 :=
      ProjectiveCert.byCurve _ 0x5846f30377238befc091df33626947ece182978e1bd1bc3f1a4c45afe0190d303153778a19a02ebf54c64cf0f7357f1ebb1490e2bf597d3e2add224f0c8bfce2b7854b5078e57618197f3c3e04decd907901 0x18bf6beb4ffeccf7e192f758c7efa81ec7e893f74969fee94827a0dc049f7b9190cb4931c335085b0b7367c3861b96a472f9eb85526823010e69bfcf38a393c181b2a85c485cf0b0976bb06ca3fd0cf31d9c8
        0x2bad58be29a22106d86cdfbe79800fc48eb7889db5799cd4c26dca26d45e8d19864d4fac53f2ca820fd4de7f20817e89d92dfe9e33f5024f117f57d21ef6a344505d7b77e5f4763f7786f9b2bc36b0b14e9dd 0x1b1064b01dce720a26c7c7bb612cdf18c1d824ddc90a5d4be8fb70a29b661d9dc1f14d1b60b4e6475668862175bbcc551acfd7a5ecfa68ee4112156b10415562abe7213add85e4ef775d8bed00743d54f1e0e _ cert28 (by decide +kernel)
    have cert30 : Nat.Prime 0x5eaeb0bbe42ee31a8a9e0c1e6afa56e2ee288690c010ccbccf7e1302a34e636e5c2e37dfe8df3567ed352f98b292bbd8b0e336828bd00b1e86566864ce7602380f597bdce5d29abe0016116e030216a72b5fb9846033bd79 :=
      byOrder _ 0x23bf4342e6999d4957662753c7c687fe769956a2b18ed279df478ecc26040324f188bbf6a2c9ed2e7b44a0850fd8b0606b3aa17b197765a880ef326a2af5925305922b29b91bc50c5b1fb2fc4e07b5df36f9ea0b17afb2e5 [(0x3420d28e49d12078193d58c08de2541ef4a54e0759dfb10cfe61edfcd5e162c39f42d581c61e3b19c554449bfc4bdda01228b1e09c7a4419e777194653a398014eaf2f49a447b514d8b69a29f4dcae7725753, 1)] (by decide +kernel) ⟨cert29, trivial⟩
    exact witnessOfData _ 521 0xc5df1358a9ddfc9c77b04b5391912b943fb6b13881631bde95a079ba8348d1cba2a496c4efaa789c30ba26781d30a691d9aad6ead22fc73ccabe942aab789ea3281401daa44b2163122e1e6ce8495d575ba50cb3a50c1c99ce 535 0x5eaeb0bbe42ee31a8a9e0c1e6afa56e2ee288690c010ccbccf7e1302a34e636e5c2e37dfe8df3567ed352f98b292bbd8b0e336828bd00b1e86566864ce7602380f597bdce5d29abe0016116e030216a72b5fb9846033bd79
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert30 (by decide +kernel)
  · have cert0 : Nat.Prime 6577 :=
      by norm_num1
    have cert1 : Nat.Prime 349 :=
      by norm_num1
    have cert2 : Nat.Prime 0x3028a9f :=
      byOrder _ 4194304 [(6577, 1), (349, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 10667 :=
      by norm_num1
    have cert4 : Nat.Prime 0x111bd11a1b0edd :=
      byOrder _ 0x9936091119426 [(0x3028a9f, 1), (10667, 1)] (by decide +kernel) ⟨cert2, cert3, trivial⟩
    have cert5 : Nat.Prime 0x3353734e512c971 :=
      byOrder _ 0x1000000000000 [(0x111bd11a1b0edd, 1)] (by decide +kernel) ⟨cert4, trivial⟩
    have cert6 : Nat.Prime 449 :=
      by norm_num1
    have cert7 : Nat.Prime 17 :=
      by norm_num1
    have cert8 : Nat.Prime 778567 :=
      byOrder _ 64 [(449, 1), (17, 2)] (by decide +kernel) ⟨cert6, cert7, trivial⟩
    have cert9 : Nat.Prime 7785671 :=
      byOrder _ 1024 [(778567, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0x2943e62044fd759c34716481b3da4e8a7 :=
      byOrder _ 0xd15cf61d2c869d27ef684283f9d8cd67 [(0x3353734e512c971, 1), (7785671, 1)] (by decide +kernel) ⟨cert5, cert9, trivial⟩
    have cert11 : Nat.Prime 0x26b2e3ad5eccf07507ed9266974d10f57da60743 :=
      ProjectiveCert.byCurve _ 0x144c94e556eea063731e82efc4d1e5d50475cfbc 0x1d4a431b6742ee1a45d7455d40a254c125c1d8d1
        0x1ab4b1cf76143952dd296f00432ae760327fabd2 0x62d0a0f1198fd1084a9b9da18807915db345157 _ cert10 (by decide +kernel)
    have cert12 : Nat.Prime 0x83a8d440316ad482e87cecc0bc17242b13a60d814b45 :=
      ProjectiveCert.byCurve _ 0 0x11812f43b3563f1f6a098d6d881853d59ea7b0a35ac8
        0x2b70c6cd8592c580cf1c157831f8e175defd7b33f1ae 0x30c3452141b5c9f7987a1ecc1fbcb80ff45076c79723 _ cert11 (by decide +kernel)
    have cert13 : Nat.Prime 0x1c285b64ba9198f2ff38b7a097f4627ab862e4ba5b1e36f :=
      ProjectiveCert.byCurve _ 0 0x79b7e21b9aff555efe711b5c5465ab7ed664c2b406e921
        0x1bd2d87bccecb625d6fe0f74909e63f67d683a4f4fb6cf6 0xe99aaa601ecae1f2f00f6eaf9753c8b7c0d5a27bd77f69 _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x48980b9fb0ff5e5279fe396a03bbb8b79f8c8f246c4d87657 :=
      ProjectiveCert.byCurve _ 0x48980b9fb0ff5e5279fe396a03bbb8b79f8c8f245fab87657 0x42e99ef4928b4d28d61e9afed1540f8fc876eec5c2bc42e6a
        0x887343c5d14a553016853c60f98d5368b38c4813d49c2409 0xd6600ba82c8bd48e235c90d7897b1260c611523446eed740 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x2c6c682c33f932aa83300e8b684f1b69cc7af647875016229b146469f :=
      ProjectiveCert.byCurve _ 0x255eca119bb83b05925df0d82aeef2324d90b06dbef44ff9420969407 0x1b9db2959d5bbb63602870b5257efd1616c3341f2d1ec4053916c89ba
        0x1ff853dd45b3007734c20f4f7b310a36f8556616451a4e462dccad3e9 0x1ada0215ddf728384526593cc693bebe6211498a3b25680022a817cd1 _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x2bf7abb06c13aa3cda606a4229db45acfd11becfd4b5d513caa68cea1d70dc54ef :=
      ProjectiveCert.byCurve _ 0x2bf7abb06c13aa3cda606a4229db45acfd11becfd4b5d513ca85f627c191dc54ef 0x2b2b7c9ae24408667b705ac64112ff00d55bdf0be6f283406dcd294c659faa1405
        0x1516ad05d1909ab18573e9250ed8084a863b20eb963ebf5f2ef9401b92a787f9f4 0x1751b0bad3639deef28ecf19e2dbe50eb45c4b357289cf68550ffc1403e2623213 _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xfde39446b01b3753524ed9703096efe58ab341368fba2e4ce838e243f9c3d4eb3a6b8b7 :=
      ProjectiveCert.byCurve _ 0xfde39446b01b3753524ed9703096efe58ab341368fba2e4ce838e243f9c3b2ae246b8b7 0x75f1fdcbff1ad44403ef18f3c2f8e8f0adcf49621bb0fdd786e9cb82e46b3d9ac778bdc
        0x2116458bf7554b81409352a3148a737744bc8f0e91b9ebcb86ebee691786677effb30fc 0x293d4c2e3ecb3d4225c7ec702aaec1eeede5f2a91e731d8f661c64d8ac48e79c3496f49 _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x11df5250d80ae21844059c03f548a10f7cdb18c0ac001bf23d3f469fc2e1acc44ad50cfeab665fe8d :=
      ProjectiveCert.byCurve _ 0 0x718898e7c88450a56564357e5e71466c3f3ee004d4aa3e22de106a78b9b62b38c58ee9f24178fd69
        0xe9b56227d175ab04451087cd7d610bace35b378e5c5c0ffd4ac45d5b13543548650ad4fd7411661f 0x98a4bd60a11c631ebd698459d83b53c7fcba6702dbfd09bcc907a5b967857ba70bb2a7d6162e04f9 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x59f00dfb532cc4429c4d3a5aeb12bc7e300d8b4f91c34b9b3fd17038c6217213ae0f01ddc720f17eb4b1 :=
      ProjectiveCert.byCurve _ 0x33e4be94e9e14292898aaef246311bf1ea662b9176f9f47181adc74427361c3df2524a6e1f7272a189b0 0x15ffe33d74195859c577e73081d241333cc00632970e48ef34447b7034cab1b3e4e69842984e6bb21e41
        0xb7bf3372257f9c39ab771a6f26e12b05ffc6883eba3d89312843831604032fc2a43c2f2c202b210a0bd 0x1a876ace77a0f352150745a222dc494ad80d0aa697e1f1800ca2f6fd136e273708dcef749d9bc60a022b _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x9a985c4d002dd44d1520c585f224699b64d3cf8c6ccf0f2e97ee25b4b3060de044cb0a208bdccc7593df107028f358c555 :=
      ProjectiveCert.byCurve _ 0xecea2ff8874bbc2b0518a4b2cdf9de915f794dff8f6d8c252ff9e8076afd4ca3586093d97a1785e5fad76a28a33f5fbb 0x2b24ed08dae653ced2d03a5b6da00109a32d90b831bb7c10d08223aa71e3f3fcff44c7cb9d47e74e12508f40eba879122d
        0x9a682e638e7a4918d871d61da66e18a62512fb6b2c1cec382ba31b6ed4f6687b87c8cfabd96c1c685f68b9eb8c5c3c1aa0 0x2b39712834b0e3b8b4bdcfdaf551e8100282aca231fcc0b0290dc6efcc125e1737909c10533603d49fbe7f7df7e50ef8bd _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0xe2b71ec4b9034eb610106b6453eb870eba467609020cc493178789895e51604ba16942c3a4bc1442f77f0ded0c17be817ad2c01501d :=
      ProjectiveCert.byCurve _ 1 0xc97fefa988848fe496251fff2c3a12c7b48907d98f433e7c9795157155faf960ffb198170c359f37a633ae57724c87e1bffa9f1b34d
        0x5a26a0661555001dfa0982b97edd328772fc4cecacdaf2b81286e3f76b86feb2c81f7f9aa67b1b5c5544542b7e24d1ccd8792ee89e3 0xaa0957138ac27b088c0c508b3ef0a54b0bb4d886c189936e51a5a72706bd0838b90ef212bb8d0f32399f4a71c911cee11c1e100fc16 _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x5db228bb521bdadcd81b3028e95a5ecbb539c80e94a8cfb28fddb1b75c2d0bfafa4d3a8dbbc0c1890de1c034c57fe6b1e584628b9f6dbf19 :=
      ProjectiveCert.byCurve _ 0 0x4d256f6ed84afa561746bb9bbba1c6d483ae3167f5b4706c5a66e2f3a3feaccbde8eaec97a68f975bb99d5d4ff54edbdbc4aba940eb64db4
        0x2c676bd5b27d06e82155ace91a1f142f8a34272ee2bb52846d21a96f15dbbf4536ae9ffdbb536de0deb8d0ef1b5a7069d317d06a5062c470 0x46102b9623b05714f53f0f9669296b4f12a3b691f2f69df358e655f95304958f27bbce9dd049c18c1c0c2457cd5cf5efc2b0b85ba93146cc _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x6feb02423c4450ade24c7dc7263857925040fc545697225338735dbad6d02863391895769c3ec4e9cf6b8c8819a1c99f0a5b90feba6bdbbe12853 :=
      ProjectiveCert.byCurve _ 0x3a15b2368ee6c526d4a602b5eba86e3837d20b792b12bb042d1ed793d13de63be23a020706733cb9cdf46b6295804077593c258e0c0e374db5240 0x2a0523ef1b71d35bef1ce136d42b5110e91d5e3b57267ca159bee91e29379c4a0ba16253ed1828a477b8bacc3379cd233772522448192fd004a32
        0x1c8f8bb3d263e52928b7a674dbb90cc41b9c25fc71fbec895c4c81b58c81501e80574a29c65b9e5890a2418c36e0a5f9db8c116703d50fcc34ce0 0x629f931bc2054d7d609cbb1dcb66a574dcea8467b02aa3c091c5c1337e3bfda74d84494feea07c146f0b160ae9c7612ffbd3eb72a120d91994619 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x97619fb4531cd80dd77a7f1553fb850fbc37c859a1426e931ac3c6ed404a1aeb813561306f9593f8c248365000623177e5cecced627646a9a30403842f47 :=
      ProjectiveCert.byCurve _ 0x78ba5f2f53081918180a7b9315c1595920a64ecef01906e01c7662c3ca87130896af18a9bb9ace19ffb805f56328513444da152b9bc584af93c742c5dd2b 0x40c75ecf60166bf905801ed1b5a00ff10ffc38a5f691a9d095853e9fb6edd21820a6f39072e7554bf2f822d2088e4c60109129625d4a4adb5bc584aa60bb
        0x8503f613214f5d39c84f2d01317f7295964eadad18807fbb9b49d13428244571eeed28f001ee0245d682bb99bcc1283babf0a939c838ed283f81b40586f6 0x1af29ab4d46f1ddc8d004bfec1da0026e891391f8bb574c57e7c3120796268bd89e071effcb4701fe773bbda91ff6ac2e6299d93429f81e69b9b6f170d07 _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0x8982aabd223b4475dacb02ae54b08a27821dbfdb02cec3475a20f494051510a09ae7865d5d55f756ec3b3b5a9d7898a40520f7d638c4bf9862f4b1275a6a92d1 :=
      ProjectiveCert.byCurve _ 0x8982aabd223b4475dacb02ae54b08a27821dbfdb02cec3475a20f494051510a09ae7865d5d55f756ec3b3b5a9d7898a40520f7d638c4b1d4a2fd634d8cca92d1 0x258d8bd0741e00010741f8b3f5c565e507b6c62cb8aeb6304278fe90f0dc701d6017a86de8449a17d29d813a603da82d44aea25442a7a3ce5e69f6c17cf81ffc
        0x7fd16a90f2e289f22d53566056c96e3f9f644ea3d6cddd2727671c4f391b440c1b13a158dc90dfcca07b07183d4ada6b1e392ec31e24410291082b2f414a3d5a 0x4852ed1269e014dfe0904065c7d5117e2d63c6f498a6444e572871b437c913a87afeb542ae8bb1ccb67ae6633bc4fb67cfece31acf5cc2bfc5709f49e3505879 _ cert24 (by decide +kernel)
    have cert26 : Nat.Prime 0x7a62108c2cd316294859b1c931125f72959f837968c07e4d9f56bb5105eebbb71a591363c0d3803fdd1ad87ec85063b839a72dee79347fefc9dd85d22dda13c9ad3823 :=
      ProjectiveCert.byCurve _ 0x7a62108c2cd316294859b1c931125f72959f837968c07e4d9f56bb5105eebbb71a591363c0d3803fdd1ad87ec85063b839a72dee79347fefc9cfc212368c39fc0d3823 0x76531b9170097dfb91a120890fe852a479aa2078fdb2ca7280fa7ca85bfff84f997634e49b886f97bd371559aaf5eb5843137a0f29628744cfbae83b9ed3b8537603d7
        0x24cabb1d4a96f3a600b4397cefac271f74fbdf6b6da6ec53ab12b7c0f9bb46e9e346b0ce589cb488bb7f5f1e060a535e65898df94ba5ce1affeb8bc6f8784c5169b386 0x4911a2212f0f68a35a0d88b5d98ed5e450407bf95a6de314e2b034e66ba23bc8eb11692ae588351fe67d173e2aaadeca2f9552d568768d97b7fd11aa5c80674d7e61a2 _ cert25 (by decide +kernel)
    have cert27 : Nat.Prime 0x3d31084616698b14a42cd8e498892fb94acfc1bcb4603f26cfab5da882f75ddb8d2d5f2dbcd2bf064c13a807affecbb9e27f79940afdb59d7686338e48b8c031d135b9e9 :=
      ProjectiveCert.byCurve _ 0x6441b05346c0db97243db455cb5b2a071344a2c6440fb4f7431294017ebf454d81c55812a7e6e5ba5e8347254b94585c7116b1d2f94b4ba2171796f08c8bc6c010fe07f 0x23798116ac59cd20be57c038e5b6d12b97551e2309a1c5663d41ac34b267ce24d2933efd09333d0cef45ef113263da3410889424cdd92311d25d9af26cc8255e33233c13
        0x17c4e76b5a7acefa5d66730a05a1671fc63dd9713480bfbbb6b18314354aa461810d5c98b19d937c127e8d95b7761fd25b4462bc09a88271f44b6e596fa9cb2c1748f103 0x349e4a6beef650a436d3ff9d4be484b27c4af1b044aff6adc954c8376eb0429656320694d1224e111b15cad76dfd48c431289c6293bb8d1ba3d4f4c70cd558fe2eca7ca3 _ cert26 (by decide +kernel)
    have cert28 : Nat.Prime 0x183bd87cd901f34ca47ce4bdff0cb173e543f2777949cdb8c141a7cc9c4a29cb25401ad520c9496e0a70e5dc8c5273de407ca1e53d80c7046690f5d2a8148759ebd230417d9ec4f5b :=
      ProjectiveCert.byCurve _ 0x183bd87cd901f34ca47ce4bdff0cb173e543f2777949cdb8c141a7cc9c4a29cb25401ad520c9496e0a70e5dc8c5273de407ca1e53d80c7046690f5d2a8148759ebd230417d0f36f5b 0x103a2d933b65dfa9682eec978b49b3330df73706cc09fe378c08fc50443ccc8c5a2f6391b0785c69a9e9e991942d0e8ab294f0e06a10bdecb0625e6712463fadf8ded5d911bc353a2
        0x12d29158b15dea9fa14e4ab26b8532e48393c595fedef43e2f6fa0d39343984abdc5f9ee85aca4d01222f97055eb39437bd109161adcbfad00e957e3c5e1aa916b6f9c7e57a84e4fd 0xacbd7e2efcc1ca827f0a7da15eb60194c045d34545c6fded09bbc2fc4a59b35b6105eab1c834cd3fc4378d5fbf774fe54ae889908b626fd7fabc773af205e04beeb1d9fa5ac19909 _ cert27 (by decide +kernel)
    have cert29 : Nat.Prime 0x2eb6e4a971e5057a7e978c83cb74fcd57333019593fa67a2a3f04ab0a849ea1e4b57597954a16dcb1b2ac3fd0312c333cefe5f118ea1613548711d5f3db18e7204d7173e14e634506a96d :=
      ProjectiveCert.byCurve _ 0 0x89ccddf7bb6ab3562966d9da7509d6ae872b4bb7a5c99e9bbd4bf3b5ecbd5aa8a83046d8690b244e8119affc5410feb746cd87913acac2a335c33b237353d267b87ecc98f428171fb702
        0x81a0bfb77ec7abf5ade4c27c85de6b96c7de067bbb9a413ccdb220962b8e32917eb161994ada3115f97d96787289304b30caf89ca3ef39f83a97ada65de8c93dabb4f60ddf8bef4d4d02 0x9cd41ac3f2573bb3f13b7ff8fc5e565c2539d1e53c57ff6d965b5400778da402fe69a99c64c949d45825b54c2c728b5078420c19921d345fcfac1931e75ce6bba4fa4371d5f28591f4a7 _ cert28 (by decide +kernel)
    have cert30 : Nat.Prime 0x115e8f4899717f2105479d7951871188dc76f317fffc405cdb21fe5879705c90e0479472b430849c093805b0cbdea7249a818b607c9c7ebf26e1e9178e3f201a599210c6557916b0d6043a40ede93eef69 :=
      ProjectiveCert.byCurve _ 0 0x7247e4ca95fdeb3aa587beb1ed73d2277ec0cdc3fca70158a5190e66d4d6c65ef3b9abf0cd3ff2eda3aeab2f12d5709e2e7b8230207c54dbfedd669430fe150eb0848e7b979dd9d6e7bf6af2fa1efe2ff
        0xa3e412bbc30067948b4b09e676277c3806fa01bdfef6667be867dc6e91b8ac503843f51eb2c73259c15c3716236e002aa0339e65c3437c0827c2f2c487cb36c38f742abaa42c3339d2ca285840e666e18 0x8e8410e5d05614e94ccd077299f5db52492c02bf16fa220c8b3f2a3b8b39a43d57aaa7ff0b564afd25c8320e6aac374c09cb7f1023f63980896aade8203bc33e1b10e87f9efe7eedc741466331b33fb64 _ cert29 (by decide +kernel)
    have cert31 : Nat.Prime 0xf946c7c56164b4b7846c5992ed50ee48064ab7dfe77e6b3e276e99e1ceea6a4c065a4451332f1371d3e5057d2ec9f469052eb55d904cfbbab26122df9c05820503135ebd64201c75307baf869726add16bc5c720273 :=
      ProjectiveCert.byCurve _ 0xf946c7c56164b4b7846c5992ed50ee48064ab7dfe77e6b3e276e99e1ceea6a4c065a4451332f1371d3e5057d2ec9f469052eb55d904cfbbab26122df9c05820503135ebd64201c75307baf869726add16bc53792273 0xb75ced98bfc52818106d4af82a00f66d1bd8054e1f66faae884e7f1114d022acfe34096d5f11f4d3496afeb064b56670f036dd97247ef994e8cda8c8dc501647305e6b642cc419655483d8c2f083ba868a627ca22cf
        0xd69a6e29a2668403aa95d45084a95104d977e744f0961842bb42f231215ad081216dafeea3be69bdb97efd182bca080523cb1db791710ce7f348a49f68423c568bff6d0dedad7fd26a490632ea7d5b3dcba43b90de4 0xc6ce25b926a3e4c935c5e025d235f373ce8b00e6e816ccad254f06295aea82e33b7917a59203ac81a861754d2544212b8dc65aebd9c4a6df9f690f3c6f8aa713ca45171479eaa81057014a68e0a3be3b5c9c2b47cd8 _ cert30 (by decide +kernel)
    have cert32 : Nat.Prime 0x868fbf13ca4f4184edebd078cddaaf4651647aa28da978123abf66315a86be4e06b05f4f909806183294c94ee77f2c8f26580b0f50066c65336d2b18128be1a3e65d6764ce61ccf89b024e3bb04cf535537410b9b9635b4b :=
      byOrder _ 0x68ca2b3ed6b55854a09e3f30a00b9dc39a7051095c34af1a1d2efc06f8dd0b8bd2732feb00a5d4c23a43eb8a7bb30ff8433ae15ef1eba619fa8754a13bfacf2977d89395107d191fcd444726aa46564e20f9ac989428b5a4 [(0xf946c7c56164b4b7846c5992ed50ee48064ab7dfe77e6b3e276e99e1ceea6a4c065a4451332f1371d3e5057d2ec9f469052eb55d904cfbbab26122df9c05820503135ebd64201c75307baf869726add16bc5c720273, 1)] (by decide +kernel) ⟨cert31, trivial⟩
    exact witnessOfData _ 523 0x1943ebc8623088313a88529e3ba639407de2a3c0e705579efbbaed8b00a35c49b0546400455a14467178c4c9763a2644bf7b00511bb679c09323358b32c4f6c1752e0dfc9ada57d35662438287e8de1b1783a30f3022fbe6e37da 196881 0x868fbf13ca4f4184edebd078cddaaf4651647aa28da978123abf66315a86be4e06b05f4f909806183294c94ee77f2c8f26580b0f50066c65336d2b18128be1a3e65d6764ce61ccf89b024e3bb04cf535537410b9b9635b4b
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert32 (by decide +kernel)
  · have cert0 : Nat.Prime 337 :=
      by norm_num1
    have cert1 : Nat.Prime 167 :=
      by norm_num1
    have cert2 : Nat.Prime 0xc05c21 :=
      byOrder _ 3815387 [(337, 1), (167, 1)] (by decide +kernel) ⟨cert0, cert1, trivial⟩
    have cert3 : Nat.Prime 73867 :=
      by norm_num1
    have cert4 : Nat.Prime 443203 :=
      byOrder _ 64 [(73867, 1)] (by decide +kernel) ⟨cert3, trivial⟩
    have cert5 : Nat.Prime 0x16ddf5d29e5d9 :=
      byOrder _ 0x5326bb611f04 [(0xc05c21, 1), (443203, 1)] (by decide +kernel) ⟨cert2, cert4, trivial⟩
    have cert6 : Nat.Prime 0xa3ffdf0287c704d :=
      byOrder _ 0x1576dccd973293c [(0x16ddf5d29e5d9, 1)] (by decide +kernel) ⟨cert5, trivial⟩
    have cert7 : Nat.Prime 0xe1d1d292fbf58a2069 :=
      byOrder _ 0xaf61da2a52a6f65fbe [(0xa3ffdf0287c704d, 1)] (by decide +kernel) ⟨cert6, trivial⟩
    have cert8 : Nat.Prime 0x6129ada06a14e7cc6ded97 :=
      byOrder _ 0x33f5e73bf9e01b8e440e21 [(0xe1d1d292fbf58a2069, 1)] (by decide +kernel) ⟨cert7, trivial⟩
    have cert9 : Nat.Prime 0x1ad12476d82b25646c65ca2f8701e5a76b :=
      byOrder _ 0x9939fd07d812b6e3ba185b032d00464ad [(0x6129ada06a14e7cc6ded97, 1)] (by decide +kernel) ⟨cert8, trivial⟩
    have cert10 : Nat.Prime 0x1d74370725611485d6440513172e1c08f3582c3 :=
      byOrder _ 0x15200bc9a86a4dfa03cc39aca4cf906df96bbe8 [(0x1ad12476d82b25646c65ca2f8701e5a76b, 1)] (by decide +kernel) ⟨cert9, trivial⟩
    have cert11 : Nat.Prime 0xcaeecf92101d59b20d3d2d2683d903cffafa2291c65 :=
      byOrder _ 0x11ce80827bf0aae2270986367624300e4a521a21a6f [(0x1d74370725611485d6440513172e1c08f3582c3, 1)] (by decide +kernel) ⟨cert10, trivial⟩
    have cert12 : Nat.Prime 0x9e8a922a1c96ee131a57cb4617018afa7c136b01e2ee9 :=
      byOrder _ 0x9c516bcd9909916b897d9a02908626cd67698c3372c93 [(0xcaeecf92101d59b20d3d2d2683d903cffafa2291c65, 1)] (by decide +kernel) ⟨cert11, trivial⟩
    have cert13 : Nat.Prime 0x20c244cc146321907b0349a0d39d43dc8ac56c2924fbde64cd90d :=
      ProjectiveCert.byCurve _ 1 0x1de2424da925ff982d34a4f7d97b6e2969793f84ffca562ada877
        0x2fb62132e612696cdf8576f5dda3b07f29641212db1ccf8290fa 0x1891b3990f4a592c5c4277389eb5f2e56814111edbbce6cb9a2ca _ cert12 (by decide +kernel)
    have cert14 : Nat.Prime 0x67fa4dbb25e0cc16fcde155e051a05d8240a26fce7b16909b32301b4b3c05 :=
      ProjectiveCert.byCurve _ 0xca200000 0x4f6db4475b053f039bdf8f0fcf454031283e281c59cab94794270f7b4c84
        0x11c26dc797b1f7ca7229f2961eb23e7d2aa43aa70e882a795249d0f633084 0x50d0f247c8651287d79464ab89e7c2478362c15df48b50b2bac22e4873167 _ cert13 (by decide +kernel)
    have cert15 : Nat.Prime 0x12bc5ac259519886d857a4c4dcc4a4dda8ac765e8ae7899611ae78069e89413635dfaf7 :=
      ProjectiveCert.byCurve _ 0x12bc5ac259519886d857a4c4dcc4a4dda8ac765e8ae7899611ae7804951d1b7845dfaf7 0x12065a1a2e549d489d4427e752342eaff89ede09fa10266179f02d36bdbd0fcecdd4147
        0x1069a391cd82b8fe32dd3c87fd571e1bd3d10c27637e9f27255c3831f0d404785e0c3a9 0x15c2b7c94eab48095cbf107be53248ddfbb80e89fc7e4a46bacdd7ea633d3d954f8de _ cert14 (by decide +kernel)
    have cert16 : Nat.Prime 0x78544c1133aee84d00d01acb0a32bb2b4b3ce58c05865d551a2e6a0a75e620ade415ece7c69 :=
      ProjectiveCert.byCurve _ 0 0x4d1b1bfbe42f4f7320a2dbbf62a812433241e66f784b68156553961c129f24b3d76a43180aa
        0x52ed77b85fe1141a8b093a37a578b26f65c79f2ccee8a84d95ee56f6407820518ea2955db15 0x2cd1c3b523afc17d062c7b6567d106e8b5273b925a581be502bf667588f5c27c8035cd6416b _ cert15 (by decide +kernel)
    have cert17 : Nat.Prime 0xaf00e54c31da1cf138356d8fb1e27c1d9cd885c4994cea2dd1013f2703976da2a1e40c8382c69b09897e76e1 :=
      ProjectiveCert.byCurve _ 0x62464f90804abbfe709988afd608f26659b130a5a5d2b11aa40cba406bb2064afc858e34d85bcbc4665fb179 0x2d828211e90ea2ea4f988f836d4103921cb9aa027c1795814d38e627d328d0d6132dfa0e410f1198da552793
        0xadfc2c9039e04208f5b04e4443b1cba5f672fc3b006db9ba32e00d4ef6fcf4f7c4a77a243800079666bcf9e8 0x15b6bb31cc6671a90c1e272982feb751650723afa0bdffbfd99f1237bc9193a230e4849536261eb59b78c3aa _ cert16 (by decide +kernel)
    have cert18 : Nat.Prime 0x7b2d71649156b53f08c01b0d940499bc17d5a6a750a6d116dc7b49d9cf84f42efb929b5328a84b9a59cc895cd35 :=
      ProjectiveCert.byCurve _ 0 0x2b52ac9100c27533e6591917dfd84a7ec65408ed862f95a5454b5e4c376fb4f4ec9ea9ccb9cff20bbcace54b08a
        0xd3ee9954f1db65d682058d588104027e07ab22fcaa26ca8094bc1d8740abb6aac607825ff61ff89024425d9620 0x46cd7ecc60d5b3def4f00acef9c5eb57bbfebd9d114592c8c81dbaa1b0094effa118283d2fea9889cec6f188b4 _ cert17 (by decide +kernel)
    have cert19 : Nat.Prime 0x71d51ace441ff536e4822800284dd06246b6bd2697146933b9f36bdc4fd60bfb7766548897ca0103539838ec4eb415f :=
      ProjectiveCert.byCurve _ 0 0x6fc2c0119656146448563c2e065c1d13643980e45201f93fc85df0f2480f9922525e01ec3b04e00b174db6720838d6a
        0x3c006489aebd9f91177c201d41dbf0b8fc7ff6147305e27db02973ed318353149b2176d2e9736d5edcf39068a4be7cd 0x545200e4a43d993224865684db7c02a79cad49bdc53e86d0fb84e799b665aa0f9ad08a782495a1ef804ad4d4f7edb17 _ cert18 (by decide +kernel)
    have cert20 : Nat.Prime 0x243f41213c8ccc660967fa2d0892f303200c6eec926efe403a74aa434229b21135f79ada17eabf1977710625018a9aedf31c77 :=
      ProjectiveCert.byCurve _ 0xcd84fa5545cb5e5c3cc1740820f836d39d6d94a11f02cb4de07da4543261f9d5cb5def6d518b95b4d02407aa11881cfc4b9bd 0x240b03e1d7633e8dd284646724d21127d24f34d03d7c7506d9ce33baade07879ea035dc7d05c45669610a9956dda5a5d790747
        0x1f16ba450c1a40c035abf4b0f65f814e1b79e672d3247ad615be046bf362a134dc9774a02eb6ec611c17b3adfb8df7e47f3cd2 0x128ceea89229df6d9ae9792583d764caa64f7fbee40a767e9035a01d7022fe081faf2e219c98b86dec87afa98f61858711df1e _ cert19 (by decide +kernel)
    have cert21 : Nat.Prime 0x29617e91e7c5ff35baa2b30819e4eaa09bcee1246daf8e435a6c785d0591c240ba4ef4086ec0d16200f1e92d9054cc360c480e4eaa7bb :=
      ProjectiveCert.byCurve _ 0 0x295033c89d1b4c37396282052c7ebdaefdc2c1919853044ca095c9567a5eff23e986c1b7643fe063a3ff74169f458489b93b8d7464b90
        0x85e045730c9afc9ca7fef65f0f95156554e03685490e5e8856b87175797ac31502b71d04bc6691215bddaf923d4afd5ebbe900e54787 0x1e12626123ff286fcce50ddc8c92e519c079e3c7dbb3f027ee392e89bd425f9d5741f3ce3536e32cb2a253ddb7f96e4717cf34715746 _ cert20 (by decide +kernel)
    have cert22 : Nat.Prime 0x7c247bb5b751fda12fe819184daebfe1d36ca36d490eaaca0f456922ca143411ca641de32ac4e64f6d8ef30a18d35687fd3f8a38fca63 :=
      ProjectiveCert.byCurve _ 0 0x61c4012afbf47651890709a7ee3d3226f08e1d0964f059fbe690fa4b87a1a63df15246aca2b78aa78e61d987f2602087aaa205eb9812d
        0x433ed894ccba419cd141f578048e8005f1b09d782ff8b9b2f7f6d39df63581ad9d09f2ab4b468bbff35dfa037353d666f5583a80ec6d2 0x273b1f4b224888517ace2a1b0c7e7d2f34f4a2080286c43bcd731b721c0a3cac7edc042ffb3c172c59d012c1af6f96e732b60afc8089e _ cert21 (by decide +kernel)
    have cert23 : Nat.Prime 0x4254657f529a6c89953d2c771db9f3031dfd1f1519c44578a1faa4f9b376506d71d0ae422fa958dfc5a358a67239cf0f8df1438eaff677da545 :=
      ProjectiveCert.byCurve _ 0 0x35fb2a0b4a51369daf6444b6116c6abadd339547a38b1d42177bca649ec3fa4257712fb6fc0b9257c41891129c66c71d405ee846c8bb7837362
        0x2c883888090677ef5b02e2c7703147ffb0bf35edf369fba9c3c7c596b8b8ac6b34e19bb26e0dcf1cefa77938507b14cf9cde06b13bcefa16eb3 0x40c50de5f3f570d6a1e865d09e1c189e8ac1283840a041c05caa95e9f4b5cb0d17c7441b600f6c3e36fa342a161b08d2a8722ac1ed2ea6c8ab5 _ cert22 (by decide +kernel)
    have cert24 : Nat.Prime 0x159b04fa47d7c45cfe3b4c30f4c52549d156e86ee7952aed6de30dc3bf2afb4f593a48b6d41fce8e47e91f88f01345cef331c896cae0eca5d7e8c28e88ae17 :=
      ProjectiveCert.byCurve _ 0 0xb3d1c3cb824732e9fbf0b3b6372ee4be9036583fec8a1e8252de1aed6f8560569fc6cb51f7a8956d24da00f4b045cea29159c4052451e77d6466d624a849a
        0x12f42a10947804ef51d6e483d64c3a3fadcad1ffbc15626a37cd93055dc63ae7ed209c9ebe984b177eebea64a2ae108a6a16d3282064dddfcb32afaebb84d5 0x13024ea3b53d00ff3c6464649a67858f1f83750f5c92a2c32c6ec17d429a5e14b986ea219ab4439f9e887acb035be4c8d743e863a9c1c22532fa9fe9b6115c _ cert23 (by decide +kernel)
    have cert25 : Nat.Prime 0xd1f93eb01a947eeb810068c707ccb61315e78d8753c33fe0d51fcf958dadc7bb92fa6b0466ff22c05197524bd0aa714e497b46600b878ce134b620e4393048d349 :=
      ProjectiveCert.byCurve _ 0xaff398a70d7f9ef0cae123cedd8061df4f42ebc957c785ec712679c908ac653959cade50219135123e12a81a55cf79b7e31a2a44ddb3f8c72741e3e5ef4c4aaa29 0x23984d23813379843b32cc496c0331fdcd1056438e94a8176fb76547a6802472d2aecd701c769742e0c74b1f8bfe1313c26032ef165606bae944d5214dd9157228
        0x92b7ca4ba5beccdf5cb105244f9da1106bcdddff070e1a65ae6b120943dbc1b70923b85aa0b8f56d293a77baa1c8757d9f372bbffa0841d0518955582f02d7f097 0xb029d134414077746431a699d3f90e18bab8012207ee9fa6f990a16f8dc30372e304c4422f6ab7f68c0c6e9fadcd5dae09b2ba6dead46e74ccb5fdc18701495913 _ cert24 (by decide +kernel)
    have cert26 : Nat.Prime 0xd52cdca1f4ba06d343a45252d3a460be7cf5c438ea604983ea3a8b24cee9f700b82404d9eb96dc01ff8f6dc92d0ebcc8ad03b5ffd923026925ba610684dd69100eb5df441abd :=
      ProjectiveCert.byCurve _ 0xd52cdca1f4ba06d343a45252d3a460be7cf5c438ea604983ea3a8b24cee9f700b82404d9eb96dc01ff8f6dc92d0ebcc8ad03b5ffd923026925ba61067719a918c0dc11a41abd 0x8f9fe743f9ba889ede44144b2e1f8be8e46c78325220160e0fb307af8cf2f85be7405035a4d5f82e275394db038afe1f99a412f4487b1035f57a539f2cc9586824bf2a2ddea0
        0xa0f73aed68f269152b713ede40af6bebcbdb76df994efcc33e9d33d34631063e3d58d02c1d83d2e9820a64737de2e2bd28f2639ee48d58a647b286d852f736e2beb45c8f9488 0xc4efdff0915f76871cdf734f4b05524709676f6486eb31592a67dbc05adda07ee8ac7da78f8f010cd9d74e35b50bd86e7631cd8836c4e82545d6a9aa76de3f3057462a52a5 _ cert25 (by decide +kernel)
    have cert27 : Nat.Prime 0x101099e2d8591378fc6bcc7451f7160a85eb2e3af3255c6543f31c3db0b3ee9d3cd876a1af40686c5939628ac1104f19b8e866ee37838c18b263f0a06ce482d4136c3a9a2d6e70953d :=
      ProjectiveCert.byCurve _ 0x101099e2d8591378fc6bcc7451f7160a85eb2e3af3255c6543f31c3db0b3ee9d3cd876a1af40686c5939628ac1104f19b8e866ee37838c18b263f0a06ce482d4136c3a9a2d6e70953c 0xdbe1ccd5c415848b415154962c15692647169465fb61bc0fb7b7a87e6075c5d4d87d18679cefc55c7279894d915736ed83447c221fca67c1312823c1ab20095713a65d96cc041aa14
        0x8437b80bced016612a7ed569351ec91b6aedf80ebdd78e3b93d4fe9fa8c43c1b7648b44e5a77941057bce5b7289903883b6e1e5f733d974ae0ef722412fb624161b59648c18011d9d 0x4042678b61644de3f1af31d147dc582a17acb8ebcc9571950fcc70f6c2cfba74f361da86bd01a1b164e58a2b04413c66e3a19bb8de0e3062c98fc281b3920b504db0ea68b5b9c254f _ cert26 (by decide +kernel)
    have cert28 : Nat.Prime 0x19f0ce7cac18d5d17c98914453da5b373dfea1c6705e74120498afba1d348b6d2620088f5468e41cd8add1373c5411309aa91595f7eb607203c3a408bb0f0425315ade85dd454b01162a3 :=
      ProjectiveCert.byCurve _ 0xcd77bd592caef8e13ea59017a9cd390508288129525ffa7ada4ad2d5f31c9f055801740934a91017118f485b1030572bf8d4ca38826eda33d24370028f83dd998e47799e415a88a37445 0xc64998734aae1cfa6f7f53498fe44aeaa9d309a090d563b51c7e189e9feaa11bd60cdb8c082f4428b767956c863600f217cbeea8547f20562f2aa5a660d7d87b42aa19079059aeb320e8
        0xd3f53f4cdce29b8346a7cc06a43e3daa90848027013bf578bd6411d9208670317e3c633b496958a894e92d3fa2e01212bf6584e31e839c2ae780f44a999075def54198f3f2c43cefe690 0x1703cc09b8d246411fb364e8df80fe63ba84dcb44e429658f7089d4a0c1ede54e2276c63a5cfdd90c78cb7bb47c183ba98dffd611332460d494e9e4a952a92920c037922b05c54004b326 _ cert27 (by decide +kernel)
    have cert29 : Nat.Prime 0x23d9e98ccac6fb5d46e1669b0f2456bc8a8c302fac7d48cce05ac6506d845ccf5670610dc441bb23c5020e03173f946889fc9421bcc2b04cfd09bc0c7a3b488a3ca7e411a4072f192b695656bc2b6757 :=
      ProjectiveCert.byCurve _ 0x926346a203aecd40f6f02379c08e8e71c48f950fa029bec471f5e62beaed1875a8a4ae84b33d7ae324b0f89460033b0e6d3dc4dcebb3c303ec93c38c24936d96e56e52ff32c8588a7f483dfa6b9000 0x4a9a18b56b66950c7669212a2d1f1cf768efe573582d389c4d33d7f646b492bd4c03905469b522da191da8891c59546dc9b28de2e799a5619b4841b98bb664c1f2b2b095996d74e05ca444ed915012b
        0x2aef2149d7b999b7dbde102f74e392b5a01376f999234145034567c89c4e765b479a93d3d6486e11a8f2526dc3e48ec054573ea32314c0355ab1260746916045d69f949d0c790b4ac945f15d5afe31c 0x80b6db515804a171d1369e5ac856894211791ec50c75a6378a764332337d467dc3793467d3bbeb02957104eb1cd6eba2e209da232063e108bc5b831704051d36b1bc325bbe3e75d933d59afeb26caa3 _ cert28 (by decide +kernel)
    have cert30 : Nat.Prime 0xbe28a69f50d2bca4dd84cc67bc687b022839178d7531a3617f024cbbfc0fe5d45e3357b6004697fa58ee230dfc711f1ebf83326fcfe5636091142c387a07bffdb6bda2a2cd87d266f0b3613f582ccc7e9538b99a1 :=
      ProjectiveCert.byCurve _ 0x85883c8c5254cd16f799d7602fb0c7fe8403794531841c9362a30f45b51a0a47808a32e93d4192af218c97b66211225ae2eb96403d6fd540029754653219523f5225be12ba65e06e90e90291c3e4c9bc1a4bafc18 0x2aee9c850f139df76591ad8be9c62cab0bae6c8decca3d7e6ecfccff02d6ed1d350a66699995bfc5dfb0a547fd193ff286afe062eacc45c3519393e54584f723c3830ec1f8ff689ab2c8a32ee29deb6207aa5a2a9
        0x3ca1f8f3846d39f0c41f492c17ee1e5be1f3fb26b45eb049a489f02a7575af078866e11125c2238c879fa44783075dbc001bd3953180cf11bfdb603315eca2de3d1a45f2106bbb8e001baa087b37e7152181e0ad7 0x85a9b26b6f9d0ab676e7cd96bd1b171667570025ebbfff99d8170222afe12116c94f027a5ede7076841b132e98cc385c7cef7ba910c991a7392fdb177aae0159baca36d3a955f187b7de350c95b4239ac69b6e9b8 _ cert29 (by decide +kernel)
    have cert31 : Nat.Prime 0x203700b37a84a12e60ab54c52a70cfa9542e1009a2a66c52dccce3002638c5ac90f3d94ad0b06fcaefe7cf10f474b0b740952436375acf831f1c8dc231bfcc3d94e2d79b914f9b566763d866e9b31bb66b9f3046028b9581421 :=
      byOrder _ 0x17a508ea2ad6ba970063428d3c38b968c540571cf1167c9fd27eb0e06c7cf448d9eb38577d4aa9e470fd00d3ea3ce36c37974c7c1719a533b1f81dbeba0e30c60ba1ac49ae465f4608ef6a9f198da9a4abd98c657b1fd4f8fe [(0xbe28a69f50d2bca4dd84cc67bc687b022839178d7531a3617f024cbbfc0fe5d45e3357b6004697fa58ee230dfc711f1ebf83326fcfe5636091142c387a07bffdb6bda2a2cd87d266f0b3613f582ccc7e9538b99a1, 1)] (by decide +kernel) ⟨cert30, trivial⟩
    exact witnessOfData _ 541 0x3564894677808fd008b21698640e46fd4a07f40ea8364a2af9fa07fec0593a07b9a25754928f5cd8ddcc37ddbed8e2df48a6efab67909f4bf6f168272a4a3d76d4a2538ed33f6b999d8da8aad9371d5f40b12f9718b9ee56eec07b2 108619 0x203700b37a84a12e60ab54c52a70cfa9542e1009a2a66c52dccce3002638c5ac90f3d94ad0b06fcaefe7cf10f474b0b740952436375acf831f1c8dc231bfcc3d94e2d79b914f9b566763d866e9b31bb66b9f3046028b9581421
      (by norm_num1) (by decide +kernel) (by decide +kernel) (by decide +kernel) cert31 (by decide +kernel)

end PrimorialPrefix

open PrimorialPrefix in
theorem OMA.solution : OMA.R_oeis_a295741_R1.H1 := by
  intro n hn hb
  by_cases h36 : n ≤ 36
  · exact cases36 n (by omega) h36
  by_cases h68 : n ≤ 68
  · exact cases68 n (by omega) h68
  by_cases h88 : n ≤ 88
  · exact cases88 n (by omega) h88
  exact cases100 n (by omega) hb
