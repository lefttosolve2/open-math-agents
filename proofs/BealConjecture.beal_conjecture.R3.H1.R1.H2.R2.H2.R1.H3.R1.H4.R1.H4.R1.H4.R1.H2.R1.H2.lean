import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! A standalone source adaptation of the exponent-five descent.
Copyright 2026 Anthropic, PBC. Apache License, Version 2.0.
Original file P2M/Sol/S_fermatLastTheoremFive.lean, commit
6e837e75355538c7f80bab5b956861e86c4eacc2. The namespace is renamed
and the project-specific namespace reactivation is replaced by standard
Lean attributes on the private number ring. The mathematical proof is
retained. https://github.com/anthropics/fermats-last-theorem
-/
namespace BealLayers.Dirichlet

namespace FLT5

structure Zphi where

  re : ℤ

  im : ℤ
  deriving DecidableEq, Repr

namespace Zphi

theorem ext {a b : Zphi} (h : a.re=b.re) (k : a.im=b.im) : a=b := by
  cases a; cases b; congr

theorem ext_iff {a b : Zphi} : a=b ↔ a.re=b.re ∧ a.im=b.im :=
  ⟨by rintro rfl; exact ⟨rfl,rfl⟩,fun ⟨h,k⟩ => ext h k⟩

instance : Zero Zphi := ⟨⟨0, 0⟩⟩
instance : One Zphi := ⟨⟨1, 0⟩⟩
instance : Inhabited Zphi := ⟨0⟩

@[simp] theorem re_zero : (0 : Zphi).re = 0 := rfl
@[simp] theorem im_zero : (0 : Zphi).im = 0 := rfl
@[simp] theorem re_one : (1 : Zphi).re = 1 := rfl
@[simp] theorem im_one : (1 : Zphi).im = 0 := rfl

def phi : Zphi := ⟨0, 1⟩

@[simp] theorem re_phi : phi.re = 0 := rfl
@[simp] theorem im_phi : phi.im = 1 := rfl

instance : Add Zphi := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩

@[simp] theorem add_def (x y x' y' : ℤ) :
    (⟨x, y⟩ + ⟨x', y'⟩ : Zphi) = ⟨x + x', y + y'⟩ := rfl
@[simp] theorem re_add (z w : Zphi) : (z + w).re = z.re + w.re := rfl
@[simp] theorem im_add (z w : Zphi) : (z + w).im = z.im + w.im := rfl

instance : Neg Zphi := ⟨fun z => ⟨-z.re, -z.im⟩⟩

@[simp] theorem re_neg (z : Zphi) : (-z).re = -z.re := rfl
@[simp] theorem im_neg (z : Zphi) : (-z).im = -z.im := rfl

instance : Mul Zphi :=
  ⟨fun z w => ⟨z.re * w.re + z.im * w.im, z.re * w.im + z.im * w.re + z.im * w.im⟩⟩

@[simp] theorem re_mul (z w : Zphi) :
    (z * w).re = z.re * w.re + z.im * w.im := rfl
@[simp] theorem im_mul (z w : Zphi) :
    (z * w).im = z.re * w.im + z.im * w.re + z.im * w.im := rfl

instance addCommGroup : AddCommGroup Zphi := by
  refine
  { sub := fun a b => a + -b
    nsmul := @nsmulRec Zphi ⟨0⟩ ⟨(· + ·)⟩
    zsmul := @zsmulRec Zphi ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩ (@nsmulRec Zphi ⟨0⟩ ⟨(· + ·)⟩)
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    neg_add_cancel := ?_
    add_comm := ?_ } <;>
  intros <;> apply Zphi.ext <;> simp [add_comm, add_left_comm]

@[simp] theorem re_sub (z w : Zphi) : (z - w).re = z.re - w.re := rfl
@[simp] theorem im_sub (z w : Zphi) : (z - w).im = z.im - w.im := rfl

def ofInt (n : ℤ) : Zphi := ⟨n, 0⟩

instance addGroupWithOne : AddGroupWithOne Zphi :=
  { Zphi.addCommGroup with
    natCast := fun n => ofInt n
    intCast := ofInt }

instance commRing : CommRing Zphi := by
  refine
  { Zphi.addGroupWithOne with
    npow := @npowRec Zphi ⟨1⟩ ⟨(· * ·)⟩
    add_comm := ?_
    left_distrib := ?_
    right_distrib := ?_
    zero_mul := ?_
    mul_zero := ?_
    mul_assoc := ?_
    one_mul := ?_
    mul_one := ?_
    mul_comm := ?_ } <;>
  intros <;> apply Zphi.ext <;> simp <;> ring

@[simp] theorem re_natCast (n : ℕ) : (n : Zphi).re = n := rfl
@[simp] theorem im_natCast (n : ℕ) : (n : Zphi).im = 0 := rfl
@[simp] theorem re_intCast (n : ℤ) : (n : Zphi).re = n := by cases n <;> rfl
@[simp] theorem im_intCast (n : ℤ) : (n : Zphi).im = 0 := by cases n <;> rfl
@[simp] theorem re_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Zphi).re = OfNat.ofNat n := rfl
@[simp] theorem im_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : Zphi).im = 0 := rfl

theorem intCast_val (n : ℤ) : (n : Zphi) = ⟨n, 0⟩ := by apply Zphi.ext <;> simp

instance : CharZero Zphi where
  cast_injective _ _ h := by simpa [Zphi.ext_iff] using h

instance nontrivial : Nontrivial Zphi :=
  ⟨⟨0, 1, fun h => by simpa using congrArg re h⟩⟩

def sqrt5 : Zphi := ⟨-1, 2⟩

@[simp] theorem re_sqrt5 : sqrt5.re = -1 := rfl
@[simp] theorem im_sqrt5 : sqrt5.im = 2 := rfl

theorem sqrt5_eq : sqrt5 = 2 * phi - 1 := by apply Zphi.ext <;> simp

@[simp] theorem sqrt5_sq : sqrt5 * sqrt5 = 5 := by apply Zphi.ext <;> simp

@[simp] theorem phi_sq : phi * phi = phi + 1 := by apply Zphi.ext <;> simp

def conj : Zphi →+* Zphi where
  toFun z := ⟨z.re + z.im, -z.im⟩
  map_zero' := by apply Zphi.ext <;> simp
  map_add' _ _ := by apply Zphi.ext <;> simp <;> ring
  map_one' := by apply Zphi.ext <;> simp
  map_mul' _ _ := by apply Zphi.ext <;> simp <;> ring

@[simp] theorem conj_mk (a b : ℤ) : conj ⟨a, b⟩ = ⟨a + b, -b⟩ := rfl
@[simp] theorem re_conj (z : Zphi) : (conj z).re = z.re + z.im := rfl
@[simp] theorem im_conj (z : Zphi) : (conj z).im = -z.im := rfl

@[simp] theorem conj_conj (z : Zphi) : conj (conj z) = z := by apply Zphi.ext <;> simp

@[simp] theorem conj_intCast (n : ℤ) : conj (n : Zphi) = n := by apply Zphi.ext <;> simp

theorem conj_phi : conj phi = 1 - phi := by apply Zphi.ext <;> simp

theorem conj_sqrt5 : conj sqrt5 = -sqrt5 := by apply Zphi.ext <;> simp

def norm (z : Zphi) : ℤ := z.re * z.re + z.re * z.im - z.im * z.im

@[simp] theorem norm_mk (a b : ℤ) : norm ⟨a, b⟩ = a * a + a * b - b * b := rfl

theorem mul_conj (z : Zphi) : z * conj z = (norm z : Zphi) := by
  apply Zphi.ext <;> (simp [norm]; try ring)

@[simp] theorem norm_zero : norm 0 = 0 := by simp [norm]
@[simp] theorem norm_one : norm 1 = 1 := by simp [norm]
@[simp] theorem norm_intCast (n : ℤ) : norm (n : Zphi) = n * n := by simp [norm]
@[simp] theorem norm_phi : norm phi = -1 := by simp [norm]
@[simp] theorem norm_sqrt5 : norm sqrt5 = -5 := by simp [norm]

theorem norm_mul (z w : Zphi) : norm (z * w) = norm z * norm w := by
  simp [norm] ; ring

theorem norm_neg (z : Zphi) : norm (-z) = norm z := by simp [norm]; try ring

theorem norm_conj (z : Zphi) : norm (conj z) = norm z := by simp [norm] ; ring

theorem sq_ne_five_mul_sq (x y : ℤ) (hy : y ≠ 0) : x ^ 2 ≠ 5 * y ^ 2 := by
  induction hn : y.natAbs using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
    intro hxy
    have h5 : Prime (5 : ℤ) := by norm_num
    obtain ⟨x1, hx1⟩ : (5:ℤ) ∣ x := h5.dvd_of_dvd_pow (n := 2) ⟨y ^ 2, hxy⟩
    rw [hx1] at hxy
    ring_nf at hxy
    have hy2 : y ^ 2 = 5 * x1 ^ 2 := by nlinarith [hxy]
    obtain ⟨y1, hy1⟩ : (5:ℤ) ∣ y := h5.dvd_of_dvd_pow (n := 2) ⟨x1 ^ 2, hy2⟩
    rw [hy1] at hy2
    ring_nf at hy2
    have hx2 : x1 ^ 2 = 5 * y1 ^ 2 := by nlinarith [hy2]
    have hy10 : y1 ≠ 0 := fun h => hy (by simp [hy1, h])
    have hlt : y1.natAbs < n := by
      have h5y : y.natAbs = 5 * y1.natAbs := by rw [hy1, Int.natAbs_mul]; rfl
      have : y1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy10
      omega
    exact ih y1.natAbs hlt x1 y1 hy10 rfl hx2

theorem norm_eq_zero_iff {z : Zphi} : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h

    have key : (2 * z.re + z.im) ^ 2 = 5 * z.im ^ 2 := by
      simp [norm] at h; nlinarith [h]
    have him : z.im = 0 := by
      by_contra hb
      exact sq_ne_five_mul_sq (2 * z.re + z.im) z.im hb key
    refine Zphi.ext ?_ him
    simpa [norm, him, mul_self_eq_zero] using h
  · rintro rfl; simp

theorem norm_ne_zero_iff {z : Zphi} : norm z ≠ 0 ↔ z ≠ 0 := norm_eq_zero_iff.not

instance : IsDomain Zphi := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨fun {a b} hab => ?_⟩, inferInstance⟩
  by_contra h
  push Not at h
  obtain ⟨ha, hb⟩ := h
  have : norm a * norm b = 0 := by rw [← norm_mul, hab, norm_zero]
  rcases mul_eq_zero.mp this with h | h
  · exact ha (norm_eq_zero_iff.mp h)
  · exact hb (norm_eq_zero_iff.mp h)

end Zphi

end FLT5

namespace FLT5

namespace Zphi

def ofPair (a b : ℤ) : Zphi := ⟨a - b, 2 * b⟩

@[simp] theorem re_ofPair (a b : ℤ) : (ofPair a b).re = a - b := rfl
@[simp] theorem im_ofPair (a b : ℤ) : (ofPair a b).im = 2 * b := rfl

theorem ofPair_eq (a b : ℤ) : ofPair a b = a + b * sqrt5 := by
  apply Zphi.ext <;> simp [ofPair, sqrt5] <;> ring

@[simp] theorem norm_ofPair (a b : ℤ) : norm (ofPair a b) = a ^ 2 - 5 * b ^ 2 := by
  simp [ofPair, norm]; ring

theorem conj_ofPair (a b : ℤ) : conj (ofPair a b) = ofPair a (-b) := by
  (apply Zphi.ext <;> simp [ofPair]); ring

def sA (z : Zphi) : ℤ := 2 * z.re + z.im

def sB (z : Zphi) : ℤ := z.im

theorem two_mul_eq_ofPair (z : Zphi) : 2 * z = ofPair (sA z) (sB z) := by
  apply Zphi.ext <;> simp [ofPair, sA, sB]

theorem sA_conj (z : Zphi) : sA (conj z) = sA z := by simp [sA]; ring
theorem sB_conj (z : Zphi) : sB (conj z) = -sB z := by simp [sB]

theorem four_mul_norm (z : Zphi) : 4 * norm z = (sA z) ^ 2 - 5 * (sB z) ^ 2 := by
  simp [norm, sA, sB]; ring

theorem sA_parity (z : Zphi) : sA z ≡ sB z [ZMOD 2] := by
  show (2 * z.re + z.im) % 2 = z.im % 2
  omega

theorem eq_ofPair_iff_even_im (z : Zphi) :
    (∃ a b : ℤ, z = ofPair a b) ↔ Even z.im := by
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨b, by simp [ofPair]; ring⟩
  · rintro ⟨b, hb⟩
    exact ⟨z.re + b, b, by (apply Zphi.ext <;> simp [ofPair]); omega⟩

theorem five_dvd_iff (z : Zphi) :
    (5 : Zphi) ∣ z ↔ (5:ℤ) ∣ z.re ∧ (5:ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    constructor
    · exact ⟨w.re, by simp⟩
    · exact ⟨w.im, by simp⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨⟨u, v⟩, by apply Zphi.ext <;> simp [hu, hv]⟩

theorem two_dvd_iff (z : Zphi) :
    (2 : Zphi) ∣ z ↔ (2:ℤ) ∣ z.re ∧ (2:ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.re, by simp⟩, ⟨w.im, by simp⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨⟨u, v⟩, by apply Zphi.ext <;> simp [hu, hv]⟩

theorem sqrt5_dvd_iff (z : Zphi) :
    sqrt5 ∣ z ↔ (5:ℤ) ∣ (z.re + 3 * z.im) := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.re + w.im, by simp; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨z.im - k, 2 * k - z.im⟩, by apply Zphi.ext <;> simp <;> omega⟩

theorem prime_sqrt5 : Prime sqrt5 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg im h
    simp at this
  · rintro ⟨u, hu⟩
    have h1 : sqrt5 ∣ 1 := hu ▸ ⟨↑u⁻¹, by simp [← Units.val_mul]⟩
    obtain ⟨w, hw⟩ := h1
    have := congrArg norm hw
    rw [norm_mul] at this
    simp at this
    omega
  · intro a b h
    rw [sqrt5_dvd_iff] at h
    rw [sqrt5_dvd_iff, sqrt5_dvd_iff]
    have h5 : Prime (5:ℤ) := by norm_num
    have key : (5:ℤ) ∣ (a.re + 3 * a.im) * (b.re + 3 * b.im) := by
      obtain ⟨k, hk⟩ := h
      simp at hk
      exact ⟨k + a.im * b.im, by linear_combination hk⟩
    exact h5.dvd_mul.mp key

theorem no_norm_two (z : Zphi) : norm z ≠ 2 ∧ norm z ≠ -2 := by
  have hsq : ∀ x : ZMod 5, x ^ 2 ≠ 3 ∧ x ^ 2 ≠ 2 := by decide
  have h4 : (2 * z.re + z.im) ^ 2 = 4 * norm z + 5 * z.im ^ 2 := by
    simp [norm]; ring
  have h5 : (5 : ZMod 5) = 0 := by decide
  constructor <;> intro h <;> rw [h] at h4
  · refine (hsq ((2 * z.re + z.im : ℤ) : ZMod 5)).1 ?_
    have := congrArg (Int.cast : ℤ → ZMod 5) h4
    push_cast at this ⊢
    rw [this, h5]
    ring_nf
    decide
  · refine (hsq ((2 * z.re + z.im : ℤ) : ZMod 5)).2 ?_
    have := congrArg (Int.cast : ℤ → ZMod 5) h4
    push_cast at this ⊢
    rw [this, h5]
    ring_nf
    decide

theorem prime_two : Prime (2 : Zphi) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg re h
    simp at this
  · rintro ⟨u, hu⟩
    have h1 : (2 : Zphi) ∣ 1 := hu ▸ ⟨↑u⁻¹, by simp [← Units.val_mul]⟩
    obtain ⟨w, hw⟩ := h1
    have := congrArg norm hw
    rw [norm_mul] at this
    simp [norm] at this
    omega
  · intro a b h
    rw [two_dvd_iff] at h
    rw [two_dvd_iff, two_dvd_iff]
    simp only [re_mul, im_mul] at h
    obtain ⟨h1, h2⟩ := h
    have key : ∀ x y u v : ZMod 2, x * u + y * v = 0 →
        x * v + y * u + y * v = 0 →
        (x = 0 ∧ y = 0) ∨ (u = 0 ∧ v = 0) := by decide
    have c1 : ((a.re * b.re + a.im * b.im : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h1
    have c2 : ((a.re * b.im + a.im * b.re + a.im * b.im : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
    push_cast at c1 c2
    rcases key (a.re : ZMod 2) (a.im : ZMod 2) (b.re : ZMod 2) (b.im : ZMod 2)
        c1 c2 with ⟨hx, hy⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hx,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hy⟩
    · exact Or.inr ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hu,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hv⟩

theorem sA_pow_five (z : Zphi) :
    16 * sA (z ^ 5) =
      sA z * ((sA z) ^ 4 + 50 * (sA z) ^ 2 * (sB z) ^ 2 + 125 * (sB z) ^ 4) := by
  simp [sA, sB, pow_succ]; ring

theorem sB_pow_five (z : Zphi) :
    16 * sB (z ^ 5) =
      5 * sB z * ((sA z) ^ 4 + 10 * (sA z) ^ 2 * (sB z) ^ 2 + 5 * (sB z) ^ 4) := by
  simp [sA, sB, pow_succ]; ring

theorem pow_five_congr_int (z : Zphi) :
    ∃ m : ℤ, (5 : Zphi) ∣ (z ^ 5 - (m : Zphi)) := by
  refine ⟨z.re ^ 5 + 3 * z.im ^ 5,
    ⟨⟨2 * z.re ^ 3 * z.im ^ 2 + 2 * z.re ^ 2 * z.im ^ 3 + 2 * z.re * z.im ^ 4,
      z.re ^ 4 * z.im + 2 * z.re ^ 3 * z.im ^ 2 + 4 * z.re ^ 2 * z.im ^ 3 +
        3 * z.re * z.im ^ 4 + z.im ^ 5⟩, ?_⟩⟩
  apply Zphi.ext <;> simp [pow_succ] <;> ring

end Zphi

end FLT5

namespace FLT5

namespace Zphi

def roundDiv (p q : ℤ) : ℤ := Int.fdiv (2 * p + q) (2 * q)

theorem abs_roundDiv_sub_le (p q : ℤ) (hq : q ≠ 0) :
    2 * |p - q * roundDiv p q| ≤ |q| := by
  have key : ∀ p q : ℤ, 0 < q → 2 * |p - q * roundDiv p q| ≤ |q| := by
    intro p q hq
    have hd := Int.mul_fdiv_add_fmod (2 * p + q) (2 * q)
    have h1 : 0 ≤ (2 * p + q).fmod (2 * q) := Int.fmod_nonneg_of_pos _ (by linarith)
    have h2 : (2 * p + q).fmod (2 * q) < 2 * q := Int.fmod_lt_of_pos _ (by linarith)
    have h2x : (2:ℤ) * |p - q * roundDiv p q| = |2 * (p - q * roundDiv p q)| := by
      rw [abs_mul]; norm_num
    rw [h2x, roundDiv, abs_of_pos hq, abs_le]
    constructor <;> nlinarith [hd, h1, h2]
  rcases lt_or_gt_of_ne hq with hq' | hq'
  · have h := key (-p) (-q) (by linarith)
    rw [roundDiv] at h ⊢
    have hfd : (2 * -p + -q).fdiv (2 * -q) = (2 * p + q).fdiv (2 * q) := by
      rw [show 2 * -p + -q = -(2 * p + q) by ring, show 2 * -q = -(2 * q) by ring,
        Int.neg_fdiv_neg]
    rw [hfd] at h
    calc 2 * |p - q * (2 * p + q).fdiv (2 * q)|
        = 2 * |-p - -q * (2 * p + q).fdiv (2 * q)| := by rw [← abs_neg]; ring_nf
      _ ≤ |-q| := h
      _ = |q| := abs_neg q
  · exact key p q hq'

instance : Div Zphi :=
  ⟨fun a b =>
    let c := a * conj b
    let n := norm b
    ⟨roundDiv c.re n, roundDiv c.im n⟩⟩

theorem div_def (a b : Zphi) :
    a / b = ⟨roundDiv (a * conj b).re (norm b), roundDiv (a * conj b).im (norm b)⟩ := rfl

instance : Mod Zphi := ⟨fun a b => a - b * (a / b)⟩

theorem mod_def (a b : Zphi) : a % b = a - b * (a / b) := rfl

@[simp] theorem div_zero' (a : Zphi) : a / 0 = 0 := by
  apply Zphi.ext <;> simp [div_def, roundDiv, Int.fdiv]

theorem quotient_mul_add_remainder (a b : Zphi) : b * (a / b) + a % b = a := by
  rw [mod_def]; ring

theorem natAbs_norm_mod_lt (a b : Zphi) (hb : b ≠ 0) :
    (norm (a % b)).natAbs < (norm b).natAbs := by
  have hn : norm b ≠ 0 := norm_ne_zero_iff.mpr hb

  have final : ∀ N R e1 e2 : ℤ, N ≠ 0 → 2 * |e1| ≤ |N| → 2 * |e2| ≤ |N| →
      R * N = e1 ^ 2 + e1 * e2 - e2 ^ 2 → R.natAbs < N.natAbs := by
    intro N R e1 e2 hN h1 h2 hRN
    have hs1 : 4 * e1 ^ 2 ≤ N ^ 2 := by
      nlinarith [abs_nonneg e1, abs_nonneg N, sq_abs e1, sq_abs N]
    have hs2 : 4 * e2 ^ 2 ≤ N ^ 2 := by
      nlinarith [abs_nonneg e2, abs_nonneg N, sq_abs e2, sq_abs N]

    have hup : 16 * (R * N) ≤ 5 * N ^ 2 := by
      rw [hRN]; nlinarith [sq_nonneg (e1 - 2 * e2), hs1]
    have hlo : -(5 * N ^ 2) ≤ 16 * (R * N) := by
      rw [hRN]; nlinarith [sq_nonneg (2 * e1 + e2), hs2]
    have habs : 16 * |R| * |N| ≤ 5 * |N| * |N| := by
      have h16 : |16 * (R * N)| ≤ 5 * N ^ 2 := abs_le.mpr ⟨hlo, hup⟩
      calc 16 * |R| * |N| = |16 * (R * N)| := by
            rw [abs_mul, abs_mul]; norm_num; ring
        _ ≤ 5 * N ^ 2 := h16
        _ = 5 * |N| * |N| := by rw [mul_assoc, abs_mul_abs_self]; ring
    have hNpos : 0 < |N| := abs_pos.mpr hN
    have hR : 16 * |R| ≤ 5 * |N| := _root_.le_of_mul_le_mul_right habs hNpos
    have hlt : |R| < |N| := by linarith
    rw [← @Nat.cast_lt ℤ, Int.natCast_natAbs, Int.natCast_natAbs]
    exact hlt

  have hid : ∀ q1 q2 : ℤ,
      norm (a - b * ⟨q1, q2⟩) * norm b =
        ((a * conj b).re - norm b * q1) ^ 2
        + ((a * conj b).re - norm b * q1) * ((a * conj b).im - norm b * q2)
        - ((a * conj b).im - norm b * q2) ^ 2 := by
    intro q1 q2
    simp only [show ∀ z : Zphi, norm z = z.re * z.re + z.re * z.im - z.im * z.im
        from fun _ => rfl,
      re_sub, im_sub, re_mul, im_mul, re_conj, im_conj]
    ring
  have hstar : norm (a % b) * norm b =
      ((a * conj b).re - norm b * roundDiv (a * conj b).re (norm b)) ^ 2
      + ((a * conj b).re - norm b * roundDiv (a * conj b).re (norm b))
        * ((a * conj b).im - norm b * roundDiv (a * conj b).im (norm b))
      - ((a * conj b).im - norm b * roundDiv (a * conj b).im (norm b)) ^ 2 := by
    rw [mod_def, div_def]; exact hid _ _
  exact final (norm b) (norm (a % b)) _ _ hn
    (abs_roundDiv_sub_le _ _ hn) (abs_roundDiv_sub_le _ _ hn) hstar

theorem natAbs_norm_le_natAbs_norm_mul (a b : Zphi) (hb : b ≠ 0) :
    (norm a).natAbs ≤ (norm (a * b)).natAbs := by
  rw [norm_mul, Int.natAbs_mul]
  have : (norm b).natAbs ≠ 0 := by
    simpa [Int.natAbs_ne_zero] using norm_ne_zero_iff.mpr hb
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero this)

instance : EuclideanDomain Zphi :=
  { Zphi.commRing, Zphi.nontrivial with
    quotient := (· / ·)
    remainder := (· % ·)
    quotient_zero := div_zero'
    quotient_mul_add_remainder_eq := quotient_mul_add_remainder
    r := InvImage (· < ·) (fun z => (norm z).natAbs)
    r_wellFounded := InvImage.wf _ Nat.lt_wfRel.wf
    remainder_lt := fun a b hb => natAbs_norm_mod_lt a b hb
    mul_left_not_lt := fun a b hb h =>
      absurd h (not_lt_of_ge (natAbs_norm_le_natAbs_norm_mul a b hb)) }

example : IsPrincipalIdealRing Zphi := inferInstance
example : UniqueFactorizationMonoid Zphi := inferInstance

end Zphi

end FLT5

namespace FLT5

namespace Zphi

theorem phi_mul_phi_sub_one : phi * (phi - 1) = 1 := by
  apply Zphi.ext <;> simp [phi]

theorem isUnit_phi : IsUnit phi :=
  ⟨⟨phi, phi - 1, phi_mul_phi_sub_one, by
    rw [mul_comm]; exact phi_mul_phi_sub_one⟩, rfl⟩

theorem isUnit_iff_natAbs_norm (z : Zphi) :
    IsUnit z ↔ (norm z).natAbs = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : (u : Zphi) * (u⁻¹ : Zphiˣ) = 1 := u.mul_inv
    have hn : norm (u : Zphi) * norm ((u⁻¹ : Zphiˣ) : Zphi) = 1 := by
      rw [← norm_mul, h1, norm_one]
    exact Int.isUnit_iff_natAbs_eq.mp (isUnit_of_dvd_one ⟨_, hn.symm⟩)
  · intro h
    rcases Int.natAbs_eq_iff.mp h with h1 | h1
    · exact ⟨⟨z, conj z, by rw [mul_conj, h1]; norm_num, by
        rw [mul_comm, mul_conj, h1]; norm_num⟩, rfl⟩
    · exact ⟨⟨z, -conj z, by rw [mul_neg, mul_conj, h1]; norm_num, by
        rw [neg_mul, mul_comm, mul_conj, h1]; norm_num⟩, rfl⟩

theorem phi_pow_succ_coords (n : ℕ) :
    phi ^ (n + 1) = ⟨(Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ)⟩ := by
  induction n with
  | zero => apply Zphi.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply Zphi.ext <;> simp [Nat.fib_add_two]

theorem fib_five_dvd_iff (n : ℕ) : (5:ℕ) ∣ Nat.fib n ↔ 5 ∣ n := by
  have hfib5 : Nat.fib 5 = 5 := rfl
  have h : Nat.fib (Nat.gcd 5 n) = Nat.gcd 5 (Nat.fib n) := by
    simpa [hfib5] using Nat.fib_gcd 5 n
  constructor
  · intro h5
    rw [Nat.gcd_eq_left h5] at h
    have hd : Nat.gcd 5 n ∣ 5 := Nat.gcd_dvd_left 5 n
    rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ hd with h1 | h1
    · rw [h1] at h; simp at h
    · exact h1 ▸ Nat.gcd_dvd_right 5 n
  · intro h5
    rw [Nat.gcd_eq_left h5, hfib5] at h
    exact h ▸ Nat.gcd_dvd_right 5 (Nat.fib n)

theorem isUnit_phi_sub_one : IsUnit (phi - 1) :=
  ⟨⟨phi - 1, phi, by rw [mul_comm]; exact phi_mul_phi_sub_one,
    phi_mul_phi_sub_one⟩, rfl⟩

theorem isUnit_nonneg_classify (z : Zphi) (hz : IsUnit z)
    (hre : 0 ≤ z.re) (him : 0 ≤ z.im) : ∃ n : ℕ, z = phi ^ n := by
  induction hS : (z.re + z.im).toNat using Nat.strong_induction_on generalizing z with
  | _ S ih =>
  have hnn : norm z = 1 ∨ norm z = -1 := by
    rcases Int.natAbs_eq_iff.mp ((isUnit_iff_natAbs_norm z).mp hz) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  rcases eq_or_lt_of_le him with him0 | him1
  ·
    have h0 : z.im = 0 := him0.symm
    have hre1 : z.re = 1 := by
      rcases hnn with h | h
      · have h' : z.re * z.re = 1 := by simpa [norm, h0] using h
        rcases mul_self_eq_one_iff.mp h' with h2 | h2
        · exact h2
        · omega
      · exfalso
        have h' : z.re * z.re = -1 := by simpa [norm, h0] using h
        nlinarith [mul_self_nonneg z.re]
    exact ⟨0, by apply Zphi.ext <;> simp [hre1, h0]⟩
  · rcases eq_or_lt_of_le hre with hre0 | hre1
    ·
      have h0 : z.re = 0 := hre0.symm
      have him' : z.im = 1 := by
        rcases hnn with h | h
        · exfalso
          have h' : -(z.im * z.im) = 1 := by simpa [norm, h0] using h
          nlinarith [mul_self_nonneg z.im]
        · have h' : z.im * z.im = 1 := by
            have := h; simp [norm, h0] at this; omega
          rcases mul_self_eq_one_iff.mp h' with h2 | h2
          · exact h2
          · omega
      exact ⟨1, by apply Zphi.ext <;> simp [h0, him']⟩
    ·
      have hwre : (0:ℤ) ≤ z.im - z.re := by
        by_contra hc
        push Not at hc
        rcases hnn with h | h <;>
          · simp only [norm] at h
            nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ z.re - z.im - 1) (by omega : (0:ℤ) ≤ z.re),
              mul_nonneg (by omega : (0:ℤ) ≤ z.re - z.im - 1) (by omega : (0:ℤ) ≤ z.im)]
      have hwu : IsUnit (⟨z.im - z.re, z.re⟩ : Zphi) := by
        have hw : (⟨z.im - z.re, z.re⟩ : Zphi) = z * (phi - 1) := by
          apply Zphi.ext <;> (simp [phi]; try ring)
        rw [hw]; exact hz.mul isUnit_phi_sub_one
      obtain ⟨m, hm⟩ := ih (z.im).toNat (by omega)
        (⟨z.im - z.re, z.re⟩ : Zphi) hwu hwre hre (by simp)
      refine ⟨m + 1, ?_⟩
      have hzw : z = phi * ⟨z.im - z.re, z.re⟩ := by
        apply Zphi.ext <;> (simp [phi]; try ring)
      rw [hzw, hm, pow_succ, mul_comm]

theorem phi_ne_zero : phi ≠ 0 := fun h => by simpa using congrArg im h

theorem im_phi_pow (n : ℕ) : (phi ^ n).im = (Nat.fib n : ℤ) := by
  cases n with
  | zero => simp
  | succ k => rw [phi_pow_succ_coords]

theorem phi_sub_one_pow_coords (n : ℕ) :
    (phi - 1) ^ n = ⟨(-1)^n * (Nat.fib (n+1) : ℤ), (-1)^(n+1) * (Nat.fib n : ℤ)⟩ := by
  induction n with
  | zero => apply Zphi.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply Zphi.ext <;> (simp [Nat.fib_add_two, pow_succ]; try ring)

theorem exists_phi_pow_of_isUnit (z : Zphi) (hz : IsUnit z) :
    ∃ n : ℕ, z = phi ^ n ∨ z = -(phi ^ n) ∨ z * phi ^ n = 1 ∨ z * phi ^ n = -1 := by
  suffices H : ∀ s : ℕ, ∀ z : Zphi, IsUnit z → z.re.natAbs + z.im.natAbs = s →
      ∃ n : ℕ, z = phi ^ n ∨ z = -(phi ^ n) ∨ z * phi ^ n = 1 ∨ z * phi ^ n = -1 by
    exact H _ z hz rfl
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro z hz hs
  have hnorm := (isUnit_iff_natAbs_norm z).mp hz
  have habs : z.re * z.re + z.re * z.im - z.im * z.im = 1 ∨
      z.re * z.re + z.re * z.im - z.im * z.im = -1 := Int.natAbs_eq_iff.mp hnorm
  by_cases hq1 : 0 ≤ z.re ∧ 0 ≤ z.im
  · obtain ⟨n, hn⟩ := isUnit_nonneg_classify z hz hq1.1 hq1.2
    exact ⟨n, Or.inl hn⟩
  by_cases hq3 : z.re ≤ 0 ∧ z.im ≤ 0
  · have hz' : IsUnit (-z) := hz.neg
    obtain ⟨n, hn⟩ := isUnit_nonneg_classify (-z) hz'
      (by simpa using neg_nonneg.mpr hq3.1) (by simpa using neg_nonneg.mpr hq3.2)
    exact ⟨n, Or.inr (Or.inl (by rw [← hn]; ring))⟩

  have hmixed : (0 < z.re ∧ z.im < 0) ∨ (z.re < 0 ∧ 0 < z.im) := by omega

  have hbound : (z.re + z.im).natAbs < z.re.natAbs := by
    rcases hmixed with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h2 : 0 < 2 * z.re + z.im := by
        rcases habs with h | h <;> nlinarith
      omega
    · have h2 : 2 * z.re + z.im < 0 := by
        rcases habs with h | h <;> nlinarith
      omega
  have hwre : (z * phi).re = z.im := by simp
  have hwim : (z * phi).im = z.re + z.im := by simp
  have hwunit : IsUnit (z * phi) := hz.mul isUnit_phi
  have hlt : (z * phi).re.natAbs + (z * phi).im.natAbs < s := by
    rw [hwre, hwim]; omega
  obtain ⟨n, hn | hn | hn | hn⟩ := ih _ hlt (z * phi) hwunit rfl
  ·
    cases n with
    | zero => exact ⟨1, Or.inr (Or.inr (Or.inl (by simpa using hn)))⟩
    | succ k =>
      refine ⟨k, Or.inl ?_⟩
      have h : z * phi = phi ^ k * phi := by rw [hn, pow_succ]
      exact mul_right_cancel₀ phi_ne_zero h
  ·
    cases n with
    | zero => exact ⟨1, Or.inr (Or.inr (Or.inr (by simpa using hn)))⟩
    | succ k =>
      refine ⟨k, Or.inr (Or.inl ?_)⟩
      have h : z * phi = -(phi ^ k) * phi := by rw [hn, pow_succ]; ring
      exact mul_right_cancel₀ phi_ne_zero h
  ·
    exact ⟨n + 1, Or.inr (Or.inr (Or.inl (by rw [← hn, pow_succ]; ring)))⟩
  ·
    exact ⟨n + 1, Or.inr (Or.inr (Or.inr (by rw [← hn, pow_succ]; ring)))⟩

theorem eq_pow_five_of_isUnit_of_congruent (u : Zphi) (hu : IsUnit u)
    (m : ℤ) (hm : (5 : Zphi) ∣ (u - (m : Zphi))) :
    ∃ v : Zphi, IsUnit v ∧ u = v ^ 5 := by
  obtain ⟨c, hc⟩ := hm
  have h5im : (5:ℤ) ∣ u.im := ⟨c.im, by simpa using congrArg im hc⟩
  obtain ⟨n, hn | hn | hn | hn⟩ := exists_phi_pow_of_isUnit u hu
  ·
    have h5fib : (5:ℕ) ∣ Nat.fib n := by
      have h1 : (5:ℤ) ∣ (Nat.fib n : ℤ) := by rw [← im_phi_pow, ← hn]; exact h5im
      exact_mod_cast h1
    obtain ⟨k, rfl⟩ := (fib_five_dvd_iff n).mp h5fib
    exact ⟨phi ^ k, isUnit_phi.pow k, by rw [hn, ← pow_mul, mul_comm k 5]⟩
  ·
    have h5fib : (5:ℕ) ∣ Nat.fib n := by
      have h1 : (5:ℤ) ∣ -(Nat.fib n : ℤ) := by
        rw [← im_phi_pow]
        simpa [hn] using h5im
      have h2 := (dvd_neg).mp h1
      exact_mod_cast h2
    obtain ⟨k, rfl⟩ := (fib_five_dvd_iff n).mp h5fib
    refine ⟨-(phi ^ k), (isUnit_phi.pow k).neg, ?_⟩
    rw [hn, Odd.neg_pow (by norm_num : Odd 5), ← pow_mul, mul_comm k 5]
  ·
    have hu_eq : u = (phi - 1) ^ n := by
      have hinv : phi ^ n * (phi - 1) ^ n = 1 := by
        rw [← mul_pow, phi_mul_phi_sub_one, one_pow]
      calc u = u * (phi ^ n * (phi - 1) ^ n) := by rw [hinv, mul_one]
        _ = (u * phi ^ n) * (phi - 1) ^ n := by ring
        _ = (phi - 1) ^ n := by rw [hn, one_mul]
    have h5fib : (5:ℕ) ∣ Nat.fib n := by
      have h2 : (5:ℤ) ∣ (-1)^(n+1) * (Nat.fib n : ℤ) := by
        have h : u.im = (-1)^(n+1) * (Nat.fib n : ℤ) := by
          rw [hu_eq, phi_sub_one_pow_coords]
        rwa [h] at h5im
      have h3 := Int.natAbs_dvd_natAbs.mpr h2
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h3
    obtain ⟨k, rfl⟩ := (fib_five_dvd_iff n).mp h5fib
    exact ⟨(phi - 1) ^ k, isUnit_phi_sub_one.pow k,
      by rw [hu_eq, ← pow_mul, mul_comm k 5]⟩
  ·
    have hu_eq : u = -((phi - 1) ^ n) := by
      have hinv : phi ^ n * (phi - 1) ^ n = 1 := by
        rw [← mul_pow, phi_mul_phi_sub_one, one_pow]
      calc u = u * (phi ^ n * (phi - 1) ^ n) := by rw [hinv, mul_one]
        _ = (u * phi ^ n) * (phi - 1) ^ n := by ring
        _ = -((phi - 1) ^ n) := by rw [hn]; ring
    have h5fib : (5:ℕ) ∣ Nat.fib n := by
      have h2 : (5:ℤ) ∣ -((-1)^(n+1) * (Nat.fib n : ℤ)) := by
        have h : u.im = -((-1)^(n+1) * (Nat.fib n : ℤ)) := by
          rw [hu_eq, phi_sub_one_pow_coords]; simp
        rwa [h] at h5im
      have h3 := Int.natAbs_dvd_natAbs.mpr h2
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h3
    obtain ⟨k, rfl⟩ := (fib_five_dvd_iff n).mp h5fib
    refine ⟨-((phi - 1) ^ k), (isUnit_phi_sub_one.pow k).neg, ?_⟩
    rw [hu_eq, Odd.neg_pow (by norm_num : Odd 5), ← pow_mul, mul_comm k 5]

end Zphi

end FLT5

namespace FLT5

def IsFifthPower (n : ℤ) : Prop := ∃ m : ℤ, n = m ^ 5

theorem IsFifthPower.neg {n : ℤ} : IsFifthPower n → IsFifthPower (-n) :=
  fun ⟨m, hm⟩ => ⟨-m, by rw [hm]; ring⟩

theorem isFifthPower_pow_five (m : ℤ) : IsFifthPower (m ^ 5) := ⟨m, rfl⟩

theorem pow_five_add_pow_five_sub (p q : ℤ) :
    (p + q) ^ 5 + (p - q) ^ 5 = 2 * p * (p ^ 4 + 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4) := by
  ring

theorem quartic_eq_sq_sub_five_sq (q r : ℤ) :
    q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4 =
      (q ^ 2 + 25 * r ^ 2) ^ 2 - 5 * (10 * r ^ 2) ^ 2 := by
  ring

theorem quartic_eq_sq_sub_five_sq' (c d : ℤ) :
    c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 =
      (c ^ 2 + 5 * d ^ 2) ^ 2 - 5 * (2 * d ^ 2) ^ 2 := by
  ring

theorem quartic_pos {c : ℤ} (d : ℤ) (hc : c ≠ 0) :
    0 < c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 := by
  have h1 : 0 < c ^ 4 := by positivity
  nlinarith [sq_nonneg (c * d), sq_nonneg (d ^ 2)]

theorem int_pow_of_coprime_of_mul_eq_pow {a b c : ℤ} (hab : IsCoprime a b)
    (h : a * b = c ^ 5) : IsFifthPower a := by
  have hu : IsUnit (gcd a b) := hab.isUnit_of_dvd' (gcd_dvd_left a b) (gcd_dvd_right a b)
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow hu h
  rcases Int.associated_iff.mp hd with h1 | h1
  · exact ⟨d, h1.symm⟩
  · exact ⟨-d, by rw [← neg_neg a, ← h1]; ring⟩

theorem int_pow_pow_of_coprime_of_mul_eq_pow {a b c : ℤ} (hab : IsCoprime a b)
    (h : a * b = c ^ 5) : IsFifthPower a ∧ IsFifthPower b :=
  ⟨int_pow_of_coprime_of_mul_eq_pow hab h,
   int_pow_of_coprime_of_mul_eq_pow hab.symm (by rwa [mul_comm] at h)⟩

theorem odd_pow_four_mod_32 {n : ℤ} (hn : Odd n) :
    n ^ 4 % 32 = 1 ∨ n ^ 4 % 32 = 17 := by
  have key : ∀ r : ℤ, 0 ≤ r → r < 32 → r % 2 = 1 →
      r ^ 4 % 32 = 1 ∨ r ^ 4 % 32 = 17 := by
    intro r h0 h32 hodd
    interval_cases r <;> simp_all
  rw [← Int.ModEq.pow 4 (Int.emod_emod_of_dvd n dvd_rfl)]
  exact key _ (Int.emod_nonneg n (by norm_num)) (Int.emod_lt_of_pos n (by norm_num))
    (by rw [Int.emod_emod_of_dvd n (by norm_num : (2:ℤ) ∣ 32)]; exact Int.odd_iff.mp hn)

theorem quartic_mod_32 {h k : ℤ} (hh : Odd h) (hk : Odd k) :
    (h ^ 4 + 10 * h ^ 2 * k ^ 2 + 5 * k ^ 4) % 32 = 16 := by
  obtain ⟨a, ha⟩ := hh
  obtain ⟨b, hb⟩ := hk
  have key : ∀ x y : ZMod 32,
      (2*x+1) ^ 4 + 10 * (2*x+1) ^ 2 * (2*y+1) ^ 2 + 5 * (2*y+1) ^ 4 = 16 := by decide
  have hz : ((h ^ 4 + 10 * h ^ 2 * k ^ 2 + 5 * k ^ 4 : ℤ) : ZMod 32) = ((16 : ℤ) : ZMod 32) := by
    push_cast [ha, hb]
    exact key (a : ZMod 32) (b : ZMod 32)
  have hmod := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hz
  simpa using hmod

end FLT5

namespace FLT5

namespace Zphi

noncomputable local instance : GCDMonoid Zphi := UniqueFactorizationMonoid.toGCDMonoid Zphi

theorem isCoprime_conj_int {a b : ℤ} (hab : IsCoprime a b) (ha : Odd a)
    (hb : Even b) (h5 : ¬(5:ℤ) ∣ a) :
    IsCoprime (ofPair a b) (conj (ofPair a b)) := by
  have h5' : Prime (5:ℤ) := by norm_num
  have ha5 : IsCoprime a (5:ℤ) := ((Prime.coprime_iff_not_dvd h5').mpr h5).symm
  obtain ⟨u, v, huv⟩ := ha5.mul_right hab
  have hNodd : Odd (a ^ 2 - 5 * b ^ 2) := by
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨r, rfl⟩ := hb
    exact ⟨2 * m ^ 2 + 2 * m - 10 * r ^ 2, by ring⟩
  obtain ⟨k, hk⟩ := hNodd
  have h2N : IsCoprime (2:ℤ) (a ^ 2 - 5 * b ^ 2) := ⟨-k, 1, by rw [hk]; ring⟩
  obtain ⟨s, t, hst⟩ := h2N
  set ξ := ofPair a b with hξ
  have hsum : ξ + conj ξ = ((2 * a : ℤ) : Zphi) := by
    (apply Zphi.ext <;> simp [ofPair, hξ]); ring
  have hdiff : ξ - conj ξ = ((2 * b : ℤ) : Zphi) * sqrt5 := by
    (apply Zphi.ext <;> simp [ofPair, sqrt5, hξ]); ring
  have hmc : ξ * conj ξ = ((a ^ 2 - 5 * b ^ 2 : ℤ) : Zphi) := by
    rw [mul_conj, norm_ofPair]
  set p : Zphi := (u:Zphi) + (v:Zphi) * sqrt5 with hp
  set q : Zphi := (u:Zphi) - (v:Zphi) * sqrt5 with hq
  have hcomb : p * ξ + q * conj ξ = ((2:ℤ) : Zphi) := by
    have e1 : p * ξ + q * conj ξ
        = (u:Zphi) * (ξ + conj ξ) + (v:Zphi) * (ξ - conj ξ) * sqrt5 := by
      rw [hp, hq]; ring
    rw [e1, hsum, hdiff]
    have e2 : (u:Zphi) * ((2*a:ℤ):Zphi) + (v:Zphi) * (((2*b:ℤ):Zphi) * sqrt5) * sqrt5
        = (u:Zphi) * ((2*a:ℤ):Zphi) + (v:Zphi) * ((2*b:ℤ):Zphi) * (sqrt5 * sqrt5) := by ring
    rw [e2, sqrt5_sq]
    have huv2 : ((2 * (u * a + v * (5 * b)) : ℤ) : Zphi) = ((2:ℤ):Zphi) := by
      rw [huv]; norm_num
    calc (u:Zphi) * ((2*a:ℤ):Zphi) + (v:Zphi) * ((2*b:ℤ):Zphi) * 5
        = ((2 * (u * a + v * (5 * b)) : ℤ) : Zphi) := by push_cast; ring
      _ = ((2:ℤ):Zphi) := huv2
  refine ⟨(s:Zphi) * p, (s:Zphi) * q + (t:Zphi) * ξ, ?_⟩
  have hst' : ((s * 2 + t * (a ^ 2 - 5 * b ^ 2) : ℤ) : Zphi) = 1 := by
    rw [hst]; norm_num
  calc (s:Zphi) * p * ξ + ((s:Zphi) * q + (t:Zphi) * ξ) * conj ξ
      = (s:Zphi) * (p * ξ + q * conj ξ) + (t:Zphi) * (ξ * conj ξ) := by ring
    _ = (s:Zphi) * ((2:ℤ):Zphi) + (t:Zphi) * ((a ^ 2 - 5 * b ^ 2 : ℤ) : Zphi) := by
        rw [hcomb, hmc]
    _ = ((s * 2 + t * (a ^ 2 - 5 * b ^ 2) : ℤ) : Zphi) := by push_cast; ring
    _ = 1 := hst'

theorem isCoprime_conj_half (z : Zphi) (_him : Odd z.im)
    (hab : IsCoprime (sA z) (sB z)) (h5 : ¬(5:ℤ) ∣ sA z) :
    IsCoprime z (conj z) := by
  have h5' : Prime (5:ℤ) := by norm_num
  have ha5 : IsCoprime (sA z) (5:ℤ) := ((Prime.coprime_iff_not_dvd h5').mpr h5).symm
  have hab5 : IsCoprime (sA z) (5 * sB z) := ha5.mul_right hab
  obtain ⟨u, v, huv⟩ := hab5
  have h1 : z + conj z = ((sA z : ℤ) : Zphi) := by
    (apply Zphi.ext <;> simp [sA]); ring
  have h2 : z - conj z = ((sB z : ℤ) : Zphi) * sqrt5 := by
    (apply Zphi.ext <;> simp [sB, sqrt5]); ring
  refine ⟨(u:Zphi) + (v:Zphi) * sqrt5, (u:Zphi) - (v:Zphi) * sqrt5, ?_⟩
  have key : ((u:Zphi) + (v:Zphi) * sqrt5) * z + ((u:Zphi) - (v:Zphi) * sqrt5) * conj z
      = (u:Zphi) * ((sA z : ℤ) : Zphi) + (v:Zphi) * (((sB z : ℤ) : Zphi) * sqrt5) * sqrt5 := by
    rw [← h1, ← h2]; ring
  have huv' : ((u * sA z + v * (5 * sB z) : ℤ) : Zphi) = 1 := by
    rw [huv]; norm_num
  rw [key]
  calc (u:Zphi) * ((sA z : ℤ) : Zphi) + (v:Zphi) * (((sB z : ℤ) : Zphi) * sqrt5) * sqrt5
      = (u:Zphi) * ((sA z : ℤ) : Zphi) + (v:Zphi) * ((sB z : ℤ) : Zphi) * (sqrt5 * sqrt5) := by ring
    _ = (u:Zphi) * ((sA z : ℤ) : Zphi) + (v:Zphi) * ((sB z : ℤ) : Zphi) * 5 := by rw [sqrt5_sq]
    _ = ((u * sA z + v * (5 * sB z) : ℤ) : Zphi) := by push_cast; ring
    _ = 1 := huv'

theorem eq_unit_mul_pow_five (z : Zphi) (w : ℤ)
    (hcop : IsCoprime z (conj z)) (hw : norm z = w ^ 5) :
    ∃ (ε β : Zphi), IsUnit ε ∧ z = ε * β ^ 5 := by
  have h : z * conj z = ((w : Zphi)) ^ 5 := by
    rw [mul_conj, hw]; push_cast; ring
  have hg : IsUnit (gcd z (conj z)) :=
    hcop.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow hg h
  obtain ⟨u, hu⟩ := hd
  exact ⟨u, d, u.isUnit, by rw [← hu]; ring⟩

theorem unit_congruent_of_pow (z ε β : Zphi) (a : ℤ) (hz : z = ε * β ^ 5)
    (hcong : (5 : Zphi) ∣ (z - (a : Zphi))) (hn : ¬(5:ℤ) ∣ norm z) :
    ∃ m : ℤ, (5 : Zphi) ∣ (ε - (m : Zphi)) := by
  obtain ⟨n, hn5pow⟩ := pow_five_congr_int β
  have normpow : ∀ (x : Zphi) (k : ℕ), norm (x ^ k) = (norm x) ^ k := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, norm_mul, ih, pow_succ]

  have hnint : ¬ (5:ℤ) ∣ n := by
    intro hd
    have hcast : (5:Zphi) ∣ (n : Zphi) := by
      obtain ⟨k, hk⟩ := hd
      exact ⟨(k : Zphi), by exact_mod_cast congrArg (Int.cast : ℤ → Zphi) hk⟩
    have h5b : (5:Zphi) ∣ β ^ 5 := by
      have := dvd_add hn5pow hcast
      simpa using this
    obtain ⟨v, hv⟩ := h5b
    have hnorm : (norm β) ^ 5 = 25 * norm v := by
      have := congrArg norm hv
      rw [norm_mul, normpow] at this
      simpa [norm] using this
    have h5nb : (5:ℤ) ∣ norm β := by
      have h55 : (5:ℤ) ∣ (norm β) ^ 5 := ⟨5 * norm v, by rw [hnorm]; ring⟩
      exact (Int.Prime.dvd_pow' (by norm_num) h55)
    apply hn
    rw [hz, norm_mul, normpow]
    obtain ⟨t, ht⟩ := h5nb
    exact ⟨norm ε * (5^4 * t^5), by rw [ht]; ring⟩

  have hfermat : (5:ℤ) ∣ n ^ 4 - 1 := by
    have h0 : (n : ZMod 5) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hnint
    have hx : ∀ x : ZMod 5, x ≠ 0 → x ^ 4 = 1 := by decide
    have h1 := hx _ h0
    have h2 : ((n ^ 4 - 1 : ℤ) : ZMod 5) = 0 := by push_cast [h1]; ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h2
  have hfermatZ : (5:Zphi) ∣ ((n:Zphi) ^ 4 - 1) := by
    obtain ⟨k, hk⟩ := hfermat
    exact ⟨(k : Zphi), by exact_mod_cast congrArg (Int.cast : ℤ → Zphi) hk⟩

  refine ⟨a * n ^ 3, ?_⟩
  have h1 : (5:Zphi) ∣ ε * β ^ 5 - (a:Zphi) := by rw [← hz]; exact hcong
  have h2 : (5:Zphi) ∣ ε * (β ^ 5 - (n:Zphi)) := hn5pow.mul_left ε
  have h3 : (5:Zphi) ∣ ε * (n:Zphi) - (a:Zphi) := by
    have hd := dvd_sub h1 h2
    have he : ε * β ^ 5 - (a:Zphi) - ε * (β ^ 5 - (n:Zphi)) = ε * (n:Zphi) - (a:Zphi) := by ring
    rwa [he] at hd
  have h4 : (5:Zphi) ∣ (ε * (n:Zphi) - (a:Zphi)) * (n:Zphi) ^ 3 := h3.mul_right _
  have h5 : (5:Zphi) ∣ ε * ((n:Zphi) ^ 4 - 1) := hfermatZ.mul_left ε
  have h6 := dvd_sub h5 h4
  have he2 : ε - ((a * n ^ 3 : ℤ) : Zphi) =
      -(ε * ((n:Zphi) ^ 4 - 1) - (ε * (n:Zphi) - (a:Zphi)) * (n:Zphi) ^ 3) := by
    push_cast; ring
  rw [he2]
  exact dvd_neg.mpr h6

theorem eq_pow_five_of_conj_mul (z : Zphi) (w a : ℤ)
    (hcop : IsCoprime z (conj z)) (hw : norm z = w ^ 5) (h5w : ¬(5:ℤ) ∣ w)
    (hcong : (5 : Zphi) ∣ (z - (a : Zphi))) :
    ∃ β : Zphi, z = β ^ 5 := by
  obtain ⟨ε, β, hε, hz⟩ := eq_unit_mul_pow_five z w hcop hw
  have hn : ¬(5:ℤ) ∣ norm z := by
    rw [hw]
    intro hd
    exact h5w (Int.Prime.dvd_pow' (by norm_num) hd)
  obtain ⟨m, hm⟩ := unit_congruent_of_pow z ε β a hz hcong hn
  obtain ⟨v, hv, hev⟩ := eq_pow_five_of_isUnit_of_congruent ε hε m hm
  exact ⟨v * β, by rw [hz, hev]; ring⟩

end Zphi

open Zphi in

theorem key_lemma_int {a b w : ℤ} (hab : IsCoprime a b) (ha : Odd a)
    (hb : Even b) (h5a : ¬(5:ℤ) ∣ a) (h25b : (25:ℤ) ∣ b) (hbpos : 0 < b)
    (hw : a ^ 2 - 5 * b ^ 2 = w ^ 5) :
    ∃ c d : ℤ,
      a = c * (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4) ∧
      b = 5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) ∧
      IsCoprime c d ∧ Odd c ∧ Even d ∧ ¬(5:ℤ) ∣ c ∧ (5:ℤ) ∣ d ∧
      c ≠ 0 ∧ 0 < d := by
  have h5' : Prime (5:ℤ) := by norm_num
  have h5b : (5:ℤ) ∣ b := dvd_trans (by norm_num) h25b
  set ξ := ofPair a b with hξ
  have hnorm : norm ξ = w ^ 5 := by rw [hξ, norm_ofPair, hw]

  have h5w : ¬(5:ℤ) ∣ w := by
    intro h
    apply h5a
    apply h5'.dvd_of_dvd_pow (n := 2)
    have : a ^ 2 = w ^ 5 + 5 * b ^ 2 := by linarith
    rw [this]
    exact dvd_add (dvd_pow h (by norm_num)) ⟨b ^ 2, rfl⟩

  have hcong : (5 : Zphi) ∣ (ξ - ((a : ℤ) : Zphi)) := by
    rw [five_dvd_iff]
    constructor
    · have : (ξ - ((a : ℤ) : Zphi)).re = -b := by simp [hξ, ofPair]
      rw [this]; exact dvd_neg.mpr h5b
    · have : (ξ - ((a : ℤ) : Zphi)).im = 2 * b := by simp [hξ, ofPair]
      rw [this]; exact h5b.mul_left 2
  have hcop : IsCoprime ξ (conj ξ) := isCoprime_conj_int hab ha hb h5a
  obtain ⟨β, hβ⟩ := eq_pow_five_of_conj_mul ξ w a hcop hnorm h5w hcong

  have hsAξ : sA ξ = 2 * a := by simp [sA, hξ, ofPair]; ring
  have hsBξ : sB ξ = 2 * b := by simp [sB, hξ, ofPair]

  have hA16 : sA β * ((sA β) ^ 4 + 50 * (sA β) ^ 2 * (sB β) ^ 2 + 125 * (sB β) ^ 4)
      = 32 * a := by
    have := sA_pow_five β
    rw [← hβ, hsAξ] at this
    linarith
  have hB16 : 5 * sB β * ((sA β) ^ 4 + 10 * (sA β) ^ 2 * (sB β) ^ 2 + 5 * (sB β) ^ 4)
      = 32 * b := by
    have := sB_pow_five β
    rw [← hβ, hsBξ] at this
    linarith

  have hBeven : Even (sB β) := by
    by_contra hBodd'
    have hBodd : Odd (sB β) := Int.not_even_iff_odd.mp hBodd'
    have hAodd : Odd (sA β) := by
      have h2 : sA β % 2 = sB β % 2 := sA_parity β
      obtain ⟨m, hm⟩ := hBodd
      exact ⟨(sA β - 1) / 2, by omega⟩
    have hq := quartic_mod_32 hAodd hBodd
    obtain ⟨m, hm⟩ := hBodd
    have hdm := Int.mul_ediv_add_emod ((sA β) ^ 4 + 10 * (sA β) ^ 2 * (sB β) ^ 2 + 5 * (sB β) ^ 4) 32
    set Q := (sA β) ^ 4 + 10 * (sA β) ^ 2 * (sB β) ^ 2 + 5 * (sB β) ^ 4 with hQ
    set u := Q / 32 with hu
    have hQeq : Q = 32 * u + 16 := by omega
    rw [hQeq] at hB16
    have hexp : 160 * ((sB β) * u) + 80 * (sB β) = 32 * b := by
      rw [← hB16]; ring
    omega

  obtain ⟨c, d, hβcd⟩ := (eq_ofPair_iff_even_im β).mpr hBeven
  have hsAβ : sA β = 2 * c := by rw [hβcd]; simp [sA, ofPair]; ring
  have hsBβ : sB β = 2 * d := by rw [hβcd]; simp [sB, ofPair]
  rw [hsAβ, hsBβ] at hA16 hB16

  have ha_eq : a = c * (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4) := by
    have h32 : (32:ℤ) * (c * (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4)) = 32 * a := by
      rw [← hA16]; ring
    have := mul_left_cancel₀ (by norm_num : (32:ℤ) ≠ 0) h32
    linarith
  have hb_eq : b = 5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by
    have h32 : (32:ℤ) * (5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)) = 32 * b := by
      rw [← hB16]; ring
    have := mul_left_cancel₀ (by norm_num : (32:ℤ) ≠ 0) h32
    linarith

  have hc_dvd_a : c ∣ a := Dvd.intro _ ha_eq.symm
  have hd_dvd_b : d ∣ b := ⟨5 * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4), by rw [hb_eq]; ring⟩
  have hcd_cop : IsCoprime c d :=
    (hab.of_isCoprime_of_dvd_left hc_dvd_a).of_isCoprime_of_dvd_right hd_dvd_b
  have hc_odd : Odd c := by
    rw [ha_eq] at ha
    exact (Int.odd_mul.mp ha).1
  have hQ1_odd : Odd (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4) := by
    rw [ha_eq] at ha
    exact (Int.odd_mul.mp ha).2
  have hd_even : Even d := by
    rcases Int.even_or_odd d with h | hd_odd
    · exact h
    · exfalso
      have h1 : Odd (c ^ 4) := hc_odd.pow
      have h2 : Odd (125 * d ^ 4) := (by norm_num : Odd (125:ℤ)).mul hd_odd.pow
      have h3 : Even (c ^ 4 + 125 * d ^ 4) := h1.add_odd h2
      have h4 : Even (50 * c ^ 2 * d ^ 2) := ⟨25 * c ^ 2 * d ^ 2, by ring⟩
      have h5 : Even (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4) := by
        have := h3.add h4
        have e : c ^ 4 + 125 * d ^ 4 + 50 * c ^ 2 * d ^ 2
            = c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4 := by ring
        rwa [e] at this
      exact (Int.not_even_iff_odd.mpr hQ1_odd) h5
  have h5c : ¬(5:ℤ) ∣ c := fun h => h5a (h.trans hc_dvd_a)
  have h5d : (5:ℤ) ∣ d := by
    obtain ⟨b', hb'⟩ := h25b
    have h5dQ : (5:ℤ) ∣ d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by
      have h5eq : 5 * (d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)) = 5 * (5 * b') := by
        linear_combination hb' - hb_eq
      have := mul_left_cancel₀ (by norm_num : (5:ℤ) ≠ 0) h5eq
      exact ⟨b', this⟩
    rcases h5'.dvd_mul.mp h5dQ with h | h
    · exact h
    · exfalso
      apply h5c
      apply h5'.dvd_of_dvd_pow (n := 4)
      have : c ^ 4 = (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)
          - 5 * (2 * c ^ 2 * d ^ 2 + d ^ 4) := by ring
      rw [this]
      exact dvd_sub h ⟨2 * c ^ 2 * d ^ 2 + d ^ 4, rfl⟩
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [ha_eq] at ha
    simp at ha
  have hd_pos : 0 < d := by
    have hQ2 := quartic_pos d hc_ne
    nlinarith [hb_eq, hbpos]
  exact ⟨c, d, ha_eq, hb_eq, hcd_cop, hc_odd, hd_even, h5c, h5d, hc_ne, hd_pos⟩

open Zphi in

theorem key_lemma_half {a b w : ℤ} (hab : IsCoprime a b) (ha : Odd a)
    (hb : Odd b) (h5a : ¬(5:ℤ) ∣ a) (h25b : (25:ℤ) ∣ b) (hbpos : 0 < b)
    (hw : a ^ 2 - 5 * b ^ 2 = 4 * w ^ 5) :
    ∃ c d : ℤ,
      16 * a = c * (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4) ∧
      16 * b = 5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) ∧
      IsCoprime c d ∧ Odd c ∧ Odd d ∧ ¬(5:ℤ) ∣ c ∧ (5:ℤ) ∣ d ∧
      c ≠ 0 ∧ 0 < d := by
  have prime5 : Prime (5:ℤ) := by norm_num
  obtain ⟨α, hα⟩ := ha
  obtain ⟨γ, hγ⟩ := hb
  have hbodd : Odd b := ⟨γ, hγ⟩
  set ξ : Zphi := ⟨α - γ, b⟩ with hξ
  have hsA : sA ξ = a := by simp [sA, hξ]; omega
  have hsB : sB ξ = b := rfl
  have hnorm : norm ξ = w ^ 5 := by
    have h4 : 4 * norm ξ = 4 * w ^ 5 := by
      rw [four_mul_norm, hsA, hsB, hw]
    exact mul_left_cancel₀ (by norm_num) h4
  have h5w : ¬(5:ℤ) ∣ w := by
    intro hdw
    obtain ⟨t, rfl⟩ := hdw
    have h5a2 : (5:ℤ) ∣ a ^ 2 := ⟨b ^ 2 + 2500 * t ^ 5, by linear_combination hw⟩
    exact h5a (Int.Prime.dvd_pow' (by norm_num) h5a2)
  have him : Odd ξ.im := ⟨γ, hγ⟩
  have hcopz : IsCoprime ξ (conj ξ) := by
    apply isCoprime_conj_half ξ him
    · rw [hsA, hsB]; exact hab
    · rw [hsA]; exact h5a
  have h5b : (5:ℤ) ∣ b := dvd_trans ⟨5, by norm_num⟩ h25b
  have hcong : (5 : Zphi) ∣ (ξ - ((α - γ : ℤ) : Zphi)) := by
    refine (five_dvd_iff _).mpr ⟨?_, ?_⟩
    · simp [hξ]
    · simpa [hξ] using h5b
  obtain ⟨β, hβ⟩ := eq_pow_five_of_conj_mul ξ w (α - γ) hcopz hnorm h5w hcong
  have h16a : 16 * a =
      sA β * ((sA β) ^ 4 + 50 * (sA β) ^ 2 * (sB β) ^ 2 + 125 * (sB β) ^ 4) := by
    have h := sA_pow_five β
    rw [← hβ, hsA] at h
    exact h
  have h16b : 16 * b =
      5 * sB β * ((sA β) ^ 4 + 10 * (sA β) ^ 2 * (sB β) ^ 2 + 5 * (sB β) ^ 4) := by
    have h := sB_pow_five β
    rw [← hβ, hsB] at h
    exact h
  have hpar : sA β % 2 = sB β % 2 := sA_parity β
  have hdodd : Odd (sB β) := by
    rcases Int.even_or_odd (sB β) with he | ho
    · exfalso
      obtain ⟨d', hd'⟩ := he
      have hce : Even (sA β) := by
        rcases Int.even_or_odd (sA β) with h | h
        · exact h
        · exfalso; obtain ⟨k, hk⟩ := h; omega
      obtain ⟨c', hc'⟩ := hce
      have h32 : 16 * b = 32 * (5 * d' * (c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4)) := by
        rw [h16b, hc', hd']; ring
      omega
    · exact ho
  have hcodd : Odd (sA β) := by
    obtain ⟨dd, hdd⟩ := hdodd
    rcases Int.even_or_odd (sA β) with he | ho
    · exfalso; obtain ⟨k, hk⟩ := he; omega
    · exact ho
  have h5c : ¬(5:ℤ) ∣ sA β := by
    intro h
    apply h5a
    have h516a : (5:ℤ) ∣ 16 * a := by rw [h16a]; exact h.mul_right _
    rcases prime5.dvd_mul.mp h516a with h16 | ha5
    · norm_num at h16
    · exact ha5
  have h5d : (5:ℤ) ∣ sB β := by
    obtain ⟨b', hb'⟩ := h25b
    have h16b' := h16b
    rw [hb'] at h16b'
    have hdq : sB β * ((sA β) ^ 4 + 10 * (sA β) ^ 2 * (sB β) ^ 2 + 5 * (sB β) ^ 4)
        = 80 * b' := by
      have h5eq : (5:ℤ) * (sB β * ((sA β) ^ 4 + 10 * (sA β) ^ 2 * (sB β) ^ 2 + 5 * (sB β) ^ 4))
          = 5 * (80 * b') := by linear_combination -h16b'
      exact mul_left_cancel₀ (by norm_num) h5eq
    have h5dq : (5:ℤ) ∣ sB β * ((sA β) ^ 4 + 10 * (sA β) ^ 2 * (sB β) ^ 2 + 5 * (sB β) ^ 4) :=
      ⟨16 * b', by rw [hdq]; ring⟩
    rcases prime5.dvd_mul.mp h5dq with h | h
    · exact h
    · exfalso
      obtain ⟨q, hq⟩ := h
      have h5c4 : (5:ℤ) ∣ (sA β) ^ 4 :=
        ⟨q - 2 * (sA β) ^ 2 * (sB β) ^ 2 - (sB β) ^ 4, by linear_combination hq⟩
      exact h5c (Int.Prime.dvd_pow' (by norm_num) h5c4)
  have hc0 : sA β ≠ 0 := by
    intro h
    have h16a' := h16a
    rw [h] at h16a'
    simp at h16a'
    omega
  have hQpos : 0 < (sA β) ^ 4 + 10 * (sA β) ^ 2 * (sB β) ^ 2 + 5 * (sB β) ^ 4 :=
    quartic_pos (sB β) hc0
  have hdpos : 0 < sB β := by
    by_contra hle
    push Not at hle
    nlinarith [h16b, hbpos, hQpos, mul_nonpos_of_nonpos_of_nonneg hle hQpos.le]
  have hcop_cd : IsCoprime (sA β) (sB β) := by
    obtain ⟨k, hk⟩ := hcodd
    have hc2 : IsCoprime (sA β) (2:ℤ) := ⟨1, -k, by rw [hk]; ring⟩
    have hc16 : IsCoprime (sA β) (16:ℤ) := by
      have h := hc2.pow_right (n := 4)
      norm_num at h
      exact h
    obtain ⟨u, v, huv⟩ := hab
    obtain ⟨x, y, hxy⟩ := hc16
    refine ⟨x + y * (u * ((sA β) ^ 4 + 50 * (sA β) ^ 2 * (sB β) ^ 2 + 125 * (sB β) ^ 4)),
            y * (v * 5 * ((sA β) ^ 4 + 10 * (sA β) ^ 2 * (sB β) ^ 2 + 5 * (sB β) ^ 4)), ?_⟩
    linear_combination hxy + (16 * y) * huv - (y * u) * h16a - (y * v) * h16b
  exact ⟨sA β, sB β, h16a, h16b, hcop_cd, hcodd, hdodd, h5c, h5d, hc0, hdpos⟩

end FLT5

namespace FLT5

theorem zmod25_units_pow_five :
    ∀ x y z : ZMod 25, IsUnit x → IsUnit y → IsUnit z →
      x ^ 5 + y ^ 5 ≠ z ^ 5 := by
  decide

theorem case_one {x y z : ℤ} (hx : ¬(5:ℤ) ∣ x) (hy : ¬(5:ℤ) ∣ y)
    (hz : ¬(5:ℤ) ∣ z) : x ^ 5 + y ^ 5 ≠ z ^ 5 := by
  have hunit : ∀ a : ℤ, ¬(5:ℤ) ∣ a → IsUnit ((a : ZMod 25)) := by
    intro a ha
    have h5 : Prime (5:ℤ) := by norm_num
    have hc : IsCoprime (5:ℤ) a := (h5.coprime_iff_not_dvd).mpr ha
    have hc25 : IsCoprime a (25:ℤ) := by
      have h : (25:ℤ) = 5 ^ 2 := by norm_num
      rw [h]
      exact hc.symm.pow_right
    have hm := hc25.map (Int.castRingHom (ZMod 25))
    simp only [eq_intCast] at hm
    have h0 : ((25:ℤ) : ZMod 25) = 0 := by decide
    rw [h0] at hm
    exact isCoprime_zero_right.mp hm
  intro h
  apply zmod25_units_pow_five (x : ZMod 25) (y : ZMod 25) (z : ZMod 25)
    (hunit x hx) (hunit y hy) (hunit z hz)
  have hc := congrArg (fun t : ℤ => (t : ZMod 25)) h
  push_cast at hc
  exact hc

end FLT5

namespace FLT5

structure Desc1 where

  c : ℤ

  d : ℤ

  e : ℕ
  hcop : IsCoprime c d
  hodd : Odd c
  heven : Even d
  h5c : ¬(5:ℤ) ∣ c
  h5d : (5:ℤ) ∣ d
  hc0 : c ≠ 0
  hd0 : 0 < d

  hside : IsFifthPower (2 * 5 ^ e * d)

  hquartic : IsFifthPower (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)

theorem exists_half_sum_diff {x y : ℤ} (hx : Odd x) (hy : Odd y)
    (hcop : IsCoprime x y) :
    ∃ p q : ℤ, x = p + q ∧ y = p - q ∧ IsCoprime p q ∧ Odd (p + q) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨a + b + 1, a - b, by omega, by omega, ⟨u + v, u - v, ?_⟩, ?_⟩
  · subst ha hb; linear_combination huv
  · exact ⟨a, by omega⟩

theorem shape_extraction {x y z : ℤ} (hz0 : z ≠ 0) (hx : Odd x) (hy : Odd y)
    (hcop : IsCoprime x y) (h5 : (5:ℤ) ∣ z) (heq : x ^ 5 + y ^ 5 = z ^ 5) :
    ∃ q r : ℤ, IsCoprime q r ∧ Odd (q + r) ∧ ¬(5:ℤ) ∣ q ∧ (5:ℤ) ∣ r ∧
      r ≠ 0 ∧
      IsFifthPower (2 * 5 ^ 2 * r) ∧
      IsFifthPower (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) := by
  have p5 : Prime (5:ℤ) := by norm_num
  obtain ⟨p, q, hxpq, hypq, hpq, hoddpq⟩ := exists_half_sum_diff hx hy hcop
  have hz5 : z ^ 5 = 2 * p * (p ^ 4 + 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4) := by
    rw [← heq, hxpq, hypq]; ring

  have h5p : (5:ℤ) ∣ p := by
    have h5z5 : (5:ℤ) ∣ z ^ 5 := dvd_pow h5 (by norm_num)
    rw [hz5] at h5z5
    rcases p5.dvd_mul.mp h5z5 with h | h
    · rcases p5.dvd_mul.mp h with h' | h'
      · norm_num at h'
      · exact h'
    · have h'' : (5:ℤ) ∣ 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4 :=
        ⟨2 * p ^ 2 * q ^ 2 + q ^ 4, by ring⟩
      have h4 := dvd_sub h h''
      have he : p ^ 4 + 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4 -
          (10 * p ^ 2 * q ^ 2 + 5 * q ^ 4) = p ^ 4 := by ring
      rw [he] at h4
      exact p5.dvd_of_dvd_pow h4
  have h5q : ¬(5:ℤ) ∣ q := fun hq =>
    absurd (Int.isUnit_iff.mp (hpq.isUnit_of_dvd' h5p hq)) (by norm_num)
  obtain ⟨r, hr⟩ := h5p
  subst hr
  have hqr : IsCoprime q r := hpq.of_mul_left_right.symm
  obtain ⟨k, hk⟩ := hoddpq
  have hoddqr : Odd (q + r) := ⟨k - 2 * r, by omega⟩
  have hz5' : z ^ 5 =
      (2 * 5 ^ 2 * r) * (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) := by
    rw [hz5]; ring
  have h5T : ¬(5:ℤ) ∣ (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) := by
    intro h
    have h'' : (5:ℤ) ∣ 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4 :=
      ⟨10 * q ^ 2 * r ^ 2 + 25 * r ^ 4, by ring⟩
    have h4 := dvd_sub h h''
    have he : q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4 -
        (50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) = q ^ 4 := by ring
    rw [he] at h4
    exact h5q (p5.dvd_of_dvd_pow h4)

  have h5r : (5:ℤ) ∣ r := by
    obtain ⟨u, hu⟩ := h5
    have h1 : (25:ℤ) * (2 * r * (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4)) =
        25 * (5 ^ 3 * u ^ 5) := by
      linear_combination (-1 : ℤ) * hz5' + (z ^ 4 + 5 * u * z ^ 3 +
        25 * u ^ 2 * z ^ 2 + 125 * u ^ 3 * z + 625 * u ^ 4) * hu
    have h2 := mul_left_cancel₀ (by norm_num : (25:ℤ) ≠ 0) h1
    have h5lhs : (5:ℤ) ∣ 2 * r * (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) := by
      rw [h2]; exact ⟨5 ^ 2 * u ^ 5, by ring⟩
    rcases p5.dvd_mul.mp h5lhs with h | h
    · rcases p5.dvd_mul.mp h with h' | h'
      · norm_num at h'
      · exact h'
    · exact absurd h h5T
  have hr0 : r ≠ 0 := by
    intro h0
    apply hz0
    have hzz : z ^ 5 = 0 := by rw [hz5', h0]; ring
    exact (pow_eq_zero_iff (by norm_num : (5:ℕ) ≠ 0)).mp hzz
  have hoddT : Odd (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) := by
    rcases Int.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
      rcases Int.even_or_odd r with ⟨n, hn⟩ | ⟨n, hn⟩
    · omega
    · exact ⟨8 * m ^ 4 + 400 * m ^ 2 * n ^ 2 + 400 * m ^ 2 * n + 100 * m ^ 2 +
        1000 * n ^ 4 + 2000 * n ^ 3 + 1500 * n ^ 2 + 500 * n + 62,
        by subst hm hn; ring⟩
    · exact ⟨8 * m ^ 4 + 16 * m ^ 3 + 12 * m ^ 2 + 4 * m + 400 * m ^ 2 * n ^ 2 +
        400 * m * n ^ 2 + 100 * n ^ 2 + 1000 * n ^ 4, by subst hm hn; ring⟩
    · omega
  have hAT : IsCoprime (2 * 5 ^ 2 * r)
      (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) := by
    have h2T : IsCoprime (2:ℤ) (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) := by
      obtain ⟨t, ht⟩ := hoddT
      exact ⟨-t, 1, by rw [ht]; ring⟩
    have h5T' : IsCoprime (5:ℤ) (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) := by
      have hq5 : IsCoprime (5:ℤ) (q ^ 4) :=
        (p5.coprime_iff_not_dvd).mpr fun h => h5q (p5.dvd_of_dvd_pow h)
      have h := hq5.add_mul_left_right (10 * q ^ 2 * r ^ 2 + 25 * r ^ 4)
      have he : q ^ 4 + 5 * (10 * q ^ 2 * r ^ 2 + 25 * r ^ 4) =
          q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4 := by ring
      rwa [he] at h
    have hrT : IsCoprime r (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) := by
      have h := (hqr.symm.pow_right (n := 4)).add_mul_left_right
        (50 * q ^ 2 * r + 125 * r ^ 3)
      have he : q ^ 4 + r * (50 * q ^ 2 * r + 125 * r ^ 3) =
          q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4 := by ring
      rwa [he] at h
    exact (h2T.mul_left (h5T'.pow_left (m := 2))).mul_left hrT
  obtain ⟨hP1, hP2⟩ := int_pow_pow_of_coprime_of_mul_eq_pow hAT hz5'.symm
  exact ⟨q, r, hqr, hoddqr, h5q, h5r, hr0, hP1, hP2⟩

theorem first_instance {q r : ℤ} (hcop : IsCoprime q r) (hpar : Odd (q + r))
    (h5q : ¬(5:ℤ) ∣ q) (h5r : (5:ℤ) ∣ r) (hr0 : r ≠ 0)
    (hside : IsFifthPower (2 * 5 ^ 2 * r))
    (hquart : IsFifthPower (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4)) :
    Nonempty Desc1 := by
  have p5 : Prime (5:ℤ) := by norm_num

  have haodd : Odd (q ^ 2 + 25 * r ^ 2) := by
    obtain ⟨k, hk⟩ := hpar
    rcases Int.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
      rcases Int.even_or_odd r with ⟨n, hn⟩ | ⟨n, hn⟩
    · omega
    · exact ⟨2 * m ^ 2 + 50 * n ^ 2 + 50 * n + 12, by subst hm hn; ring⟩
    · exact ⟨2 * m ^ 2 + 2 * m + 50 * n ^ 2, by subst hm hn; ring⟩
    · omega

  have hab : IsCoprime (q ^ 2 + 25 * r ^ 2) (10 * r ^ 2) := by
    have h2 : IsCoprime (q ^ 2 + 25 * r ^ 2) 2 := by
      obtain ⟨t, ht⟩ := haodd
      exact ⟨1, -t, by rw [ht]; ring⟩
    have h5' : IsCoprime (q ^ 2 + 25 * r ^ 2) (5:ℤ) := by
      have hq5 : IsCoprime (5:ℤ) (q ^ 2) :=
        (p5.coprime_iff_not_dvd).mpr fun h => h5q (p5.dvd_of_dvd_pow h)
      have h := hq5.add_mul_left_right (5 * r ^ 2)
      have he : q ^ 2 + 5 * (5 * r ^ 2) = q ^ 2 + 25 * r ^ 2 := by ring
      rw [he] at h
      exact h.symm
    have hr2 : IsCoprime (q ^ 2 + 25 * r ^ 2) (r ^ 2) :=
      (hcop.pow).add_mul_right_left 25
    have h := (h2.mul_right h5').mul_right hr2
    have he : ((2:ℤ) * 5) * r ^ 2 = 10 * r ^ 2 := by norm_num
    rwa [he] at h
  have h5a : ¬(5:ℤ) ∣ (q ^ 2 + 25 * r ^ 2) := by
    intro h
    have h25 : (5:ℤ) ∣ 25 * r ^ 2 := ⟨5 * r ^ 2, by ring⟩
    have h1 : (5:ℤ) ∣ q ^ 2 := by
      have := dvd_sub h h25
      simpa using this
    exact h5q (p5.dvd_of_dvd_pow h1)
  have h25b : (25:ℤ) ∣ 10 * r ^ 2 := by
    obtain ⟨s, hs⟩ := h5r
    exact ⟨10 * s ^ 2, by rw [hs]; ring⟩
  have hbpos : 0 < 10 * r ^ 2 := by positivity
  obtain ⟨w, hw⟩ := hquart
  have hw' : (q ^ 2 + 25 * r ^ 2) ^ 2 - 5 * (10 * r ^ 2) ^ 2 = w ^ 5 := by
    rw [← quartic_eq_sq_sub_five_sq]; exact hw
  obtain ⟨c, d, -, hbd, hcd, hodd, heven, h5c, h5d, hc0, hd0⟩ :=
    key_lemma_int hab haodd ⟨5 * r ^ 2, by ring⟩ h5a h25b hbpos hw'

  obtain ⟨s, hs⟩ := hside
  have key : (2 * 5 ^ 4 * d) * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) =
      (s ^ 2) ^ 5 := by
    linear_combination (50 * r + s ^ 5) * hs + (-250 : ℤ) * hbd
  have hQodd : Odd (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨n, hn⟩ := heven
    exact ⟨8 * m ^ 4 + 16 * m ^ 3 + 12 * m ^ 2 + 4 * m + 80 * m ^ 2 * n ^ 2 +
      80 * m * n ^ 2 + 20 * n ^ 2 + 40 * n ^ 4, by subst hm hn; ring⟩
  have hUV : IsCoprime (2 * 5 ^ 4 * d) (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by
    have h2Q : IsCoprime (2:ℤ) (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by
      obtain ⟨t, ht⟩ := hQodd
      exact ⟨-t, 1, by rw [ht]; ring⟩
    have h5Q : IsCoprime (5:ℤ) (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by
      have hc5 : IsCoprime (5:ℤ) (c ^ 4) :=
        (p5.coprime_iff_not_dvd).mpr fun h => h5c (p5.dvd_of_dvd_pow h)
      have h := hc5.add_mul_left_right (2 * c ^ 2 * d ^ 2 + d ^ 4)
      have he : c ^ 4 + 5 * (2 * c ^ 2 * d ^ 2 + d ^ 4) =
          c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 := by ring
      rwa [he] at h
    have hdQ : IsCoprime d (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by
      have h := (hcd.symm.pow_right (n := 4)).add_mul_left_right
        (10 * c ^ 2 * d + 5 * d ^ 3)
      have he : c ^ 4 + d * (10 * c ^ 2 * d + 5 * d ^ 3) =
          c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 := by ring
      rwa [he] at h
    exact (h2Q.mul_left (h5Q.pow_left (m := 4))).mul_left hdQ
  obtain ⟨hP1, hP2⟩ := int_pow_pow_of_coprime_of_mul_eq_pow hUV key
  exact ⟨⟨c, d, 4, hcd, hodd, heven, h5c, h5d, hc0, hd0, hP1, hP2⟩⟩

theorem isCoprime_UV {c d : ℤ} (hcop : IsCoprime c d) (hodd : Odd c)
    (heven : Even d) (h5c : ¬(5:ℤ) ∣ c) :
    IsCoprime (c ^ 2 + 5 * d ^ 2) (2 * d ^ 2) := by
  have hU2 : IsCoprime (c ^ 2 + 5 * d ^ 2) 2 := by
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := heven
    exact ⟨1, -(2 * k ^ 2 + 2 * k + 10 * m ^ 2), by subst hk hm; ring⟩
  have hUd : IsCoprime (c ^ 2 + 5 * d ^ 2) (d ^ 2) :=
    (hcop.pow (m := 2) (n := 2)).add_mul_right_left 5
  exact hU2.mul_right hUd

theorem desc1_step (D : Desc1) : ∃ D' : Desc1, D'.d < D.d := by
  obtain ⟨c, d, e, hcop, hodd, heven, h5c, h5d, hc0, hd0, hside, hquartic⟩ := D
  have p5 : Prime (5:ℤ) := by norm_num

  have hab : IsCoprime (c ^ 2 + 5 * d ^ 2) (2 * d ^ 2) :=
    isCoprime_UV hcop hodd heven h5c
  have haodd : Odd (c ^ 2 + 5 * d ^ 2) := by
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨n, hn⟩ := heven
    exact ⟨2 * m ^ 2 + 2 * m + 10 * n ^ 2, by subst hm hn; ring⟩
  have h5U : ¬(5:ℤ) ∣ (c ^ 2 + 5 * d ^ 2) := by
    intro h
    have h1 : (5:ℤ) ∣ c ^ 2 := by
      have h5d2 : (5:ℤ) ∣ 5 * d ^ 2 := ⟨d ^ 2, rfl⟩
      have := dvd_sub h h5d2
      simpa using this
    exact h5c (p5.dvd_of_dvd_pow h1)
  have h25V : (25:ℤ) ∣ 2 * d ^ 2 := by
    obtain ⟨t, ht⟩ := h5d
    exact ⟨2 * t ^ 2, by rw [ht]; ring⟩
  have hVpos : 0 < 2 * d ^ 2 := by nlinarith [hd0]
  obtain ⟨w, hw⟩ := hquartic
  have hw' : (c ^ 2 + 5 * d ^ 2) ^ 2 - 5 * (2 * d ^ 2) ^ 2 = w ^ 5 := by
    rw [← quartic_eq_sq_sub_five_sq']; exact hw
  obtain ⟨c', d', -, hbd, hcd', hodd', heven', h5c', h5d', hc0', hd0'⟩ :=
    key_lemma_int hab haodd ⟨d ^ 2, by ring⟩ h5U h25V hVpos hw'

  obtain ⟨s, hs⟩ := hside
  have key : (2 * 5 ^ (2 * e + 1) * d') *
      (c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4) = (s ^ 2) ^ 5 := by
    linear_combination (2 * 5 ^ e * d + s ^ 5) * hs +
      (-(2 * 5 ^ (2 * e) : ℤ)) * hbd
  have hQodd : Odd (c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4) := by
    obtain ⟨m, hm⟩ := hodd'
    obtain ⟨n, hn⟩ := heven'
    exact ⟨8 * m ^ 4 + 16 * m ^ 3 + 12 * m ^ 2 + 4 * m + 80 * m ^ 2 * n ^ 2 +
      80 * m * n ^ 2 + 20 * n ^ 2 + 40 * n ^ 4, by subst hm hn; ring⟩
  have hUV : IsCoprime (2 * 5 ^ (2 * e + 1) * d')
      (c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4) := by
    have h2Q : IsCoprime (2:ℤ) (c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4) := by
      obtain ⟨t, ht⟩ := hQodd
      exact ⟨-t, 1, by rw [ht]; ring⟩
    have h5Q : IsCoprime (5:ℤ) (c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4) := by
      have hc5 : IsCoprime (5:ℤ) (c' ^ 4) :=
        (p5.coprime_iff_not_dvd).mpr fun h => h5c' (p5.dvd_of_dvd_pow h)
      have h := hc5.add_mul_left_right (2 * c' ^ 2 * d' ^ 2 + d' ^ 4)
      have he : c' ^ 4 + 5 * (2 * c' ^ 2 * d' ^ 2 + d' ^ 4) =
          c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4 := by ring
      rwa [he] at h
    have hdQ : IsCoprime d' (c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4) := by
      have h := (hcd'.symm.pow_right (n := 4)).add_mul_left_right
        (10 * c' ^ 2 * d' + 5 * d' ^ 3)
      have he : c' ^ 4 + d' * (10 * c' ^ 2 * d' + 5 * d' ^ 3) =
          c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4 := by ring
      rwa [he] at h
    exact (h2Q.mul_left (h5Q.pow_left (m := 2 * e + 1))).mul_left hdQ
  obtain ⟨hP1, hP2⟩ := int_pow_pow_of_coprime_of_mul_eq_pow hUV key

  have hd'lt : d' < d := by
    have h1 : 1 ≤ c' ^ 2 := by rcases lt_or_gt_of_ne hc0' with h | h <;> nlinarith
    have hQge : 5 * d' ^ 4 + 1 ≤ c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4 := by
      nlinarith [sq_nonneg (c' * d'), sq_nonneg (c' ^ 2)]
    have h2 : 25 * d' ^ 5 + 5 * d' ≤ 2 * d ^ 2 := by
      rw [hbd]
      nlinarith [hd0', hQge]
    by_contra hle
    push Not at hle
    have hd1 : (1:ℤ) ≤ d' := by omega
    have h3 : d ^ 2 ≤ d' ^ 2 := pow_le_pow_left₀ (le_of_lt hd0) hle 2
    have h4 : d' ^ 2 ≤ d' ^ 5 := pow_le_pow_right₀ hd1 (by norm_num)
    linarith [sq_nonneg d']
  exact ⟨⟨c', d', 2 * e + 1, hcd', hodd', heven', h5c', h5d', hc0', hd0',
    hP1, hP2⟩, hd'lt⟩

theorem desc1_false : ¬ Nonempty Desc1 := by
  rintro ⟨D⟩
  have key : ∀ n : ℕ, ∀ D : Desc1, D.d.toNat ≤ n → False := by
    intro n
    induction n with
    | zero => intro D hD; have := D.hd0; omega
    | succ n ih =>
      intro D hD
      obtain ⟨D', hlt⟩ := desc1_step D
      exact ih D' (by have := D'.hd0; omega)
  exact key D.d.toNat D le_rfl

theorem case_two_even {x y z : ℤ} (hz0 : z ≠ 0) (hx : Odd x) (hy : Odd y)
    (hcop : IsCoprime x y) (h5 : (5:ℤ) ∣ z) :
    x ^ 5 + y ^ 5 ≠ z ^ 5 := by
  intro heq
  obtain ⟨q, r, hc, hpar, h5q, h5r, hr0, hside, hquart⟩ :=
    shape_extraction hz0 hx hy hcop h5 heq
  exact desc1_false (first_instance hc hpar h5q h5r hr0 hside hquart)

end FLT5

namespace FLT5

structure Desc2 where

  c : ℤ

  d : ℤ

  e : ℕ
  hcop : IsCoprime c d
  hcodd : Odd c
  hdodd : Odd d
  h5c : ¬(5:ℤ) ∣ c
  h5d : (5:ℤ) ∣ d
  hd0 : 0 < d

  hside : IsFifthPower (5 ^ e * d)

  hquartic : ∃ w : ℤ, c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 = 16 * w ^ 5

theorem shape_extraction_odd {x y z : ℤ} (_hx0 : x ≠ 0) (hy : Odd y)
    (hz : Even z) (hcop : IsCoprime y z) (h5x : (5:ℤ) ∣ x)
    (heq : x ^ 5 + y ^ 5 = z ^ 5) :
    ∃ q r : ℤ, IsCoprime q r ∧ Odd q ∧ Odd r ∧ ¬(5:ℤ) ∣ q ∧ (5:ℤ) ∣ r ∧
      IsFifthPower (5 ^ 2 * r) ∧
      (∃ w : ℤ, q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4 = 16 * w ^ 5) := by
  have hp5 : Prime (5 : ℤ) := by norm_num
  obtain ⟨p, hp_def⟩ : ∃ p : ℤ, p = z - y := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : ℤ, q = z + y := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := hy
  obtain ⟨n, hn⟩ := hz
  have hpodd : Odd p := ⟨n - m - 1, by omega⟩
  have hqodd : Odd q := ⟨n + m, by omega⟩

  have hkey : 32 * x ^ 5 = 2 * p * (p ^ 4 + 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4) := by
    rw [hp_def, hq_def]
    linear_combination 32 * heq

  have hpq : IsCoprime p q := by
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨k, hk⟩ := hpodd
    refine ⟨1 - k * (v - u), -(k * (v + u)), ?_⟩
    rw [hp_def] at hk
    rw [hp_def, hq_def]
    linear_combination hk - 2 * k * huv

  have h5p : (5:ℤ) ∣ p := by
    have h1 : (5:ℤ) ∣ 2 * p * (p ^ 4 + 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4) := by
      rw [← hkey]
      exact Dvd.dvd.mul_left (dvd_pow h5x (by norm_num)) 32
    rcases hp5.dvd_mul.mp h1 with h2 | h2
    · rcases hp5.dvd_mul.mp h2 with h3 | h3
      · norm_num at h3
      · exact h3
    · have h4 : (5:ℤ) ∣ p ^ 4 := by
        have hrw : p ^ 4 =
            (p ^ 4 + 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4) -
              5 * (2 * p ^ 2 * q ^ 2 + q ^ 4) := by ring
        rw [hrw]
        exact dvd_sub h2 ⟨2 * p ^ 2 * q ^ 2 + q ^ 4, rfl⟩
      exact hp5.dvd_of_dvd_pow h4

  have h5q : ¬(5:ℤ) ∣ q := by
    intro h
    have hu := hpq.isUnit_of_dvd' h5p h
    rw [Int.isUnit_iff] at hu
    norm_num at hu
  obtain ⟨r, hr⟩ := h5p
  have hrodd : Odd r := by
    rw [Int.odd_iff] at hpodd ⊢
    omega
  have hqr : IsCoprime q r :=
    hpq.symm.of_isCoprime_of_dvd_right ⟨5, by rw [hr]; ring⟩

  obtain ⟨Q, hQdef⟩ : ∃ Q : ℤ, Q = q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4 :=
    ⟨_, rfl⟩
  have hkey2 : 32 * x ^ 5 = 2 * 5 ^ 2 * r * Q := by
    rw [hQdef, hkey, hr]; ring

  have h5Q : ¬(5:ℤ) ∣ Q := by
    intro h
    have h4 : (5:ℤ) ∣ q ^ 4 := by
      have hrw : q ^ 4 = Q - 5 * (10 * q ^ 2 * r ^ 2 + 25 * r ^ 4) := by
        rw [hQdef]; ring
      rw [hrw]
      exact dvd_sub h ⟨10 * q ^ 2 * r ^ 2 + 25 * r ^ 4, rfl⟩
    exact h5q (hp5.dvd_of_dvd_pow h4)

  have h5r : (5:ℤ) ∣ r := by
    obtain ⟨t, ht⟩ := pow_dvd_pow_of_dvd h5x 5
    have h3 : (5:ℤ) ^ 2 * (2 * r * Q) = 5 ^ 2 * (5 ^ 3 * 32 * t) := by
      linear_combination -hkey2 + 32 * ht
    have h4 := mul_left_cancel₀ (by norm_num : ((5:ℤ) ^ 2) ≠ 0) h3
    have h5 : (5:ℤ) ∣ 2 * r * Q := ⟨5 ^ 2 * 32 * t, by rw [h4]; ring⟩
    rcases hp5.dvd_mul.mp h5 with h6 | h6
    · rcases hp5.dvd_mul.mp h6 with h7 | h7
      · norm_num at h7
      · exact h7
    · exact absurd h6 h5Q

  have hmod : (p ^ 4 + 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4) % 32 = 16 :=
    quartic_mod_32 hpodd hqodd
  have h5Qeq : p ^ 4 + 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4 = 5 * Q := by
    rw [hQdef, hr]; ring
  have hQmod : Q % 32 = 16 := by rw [h5Qeq] at hmod; omega
  obtain ⟨Q', hQ'⟩ : ∃ Q' : ℤ, Q = 16 * Q' := ⟨Q / 16, by omega⟩

  have h32 : (32:ℤ) * x ^ 5 = 32 * (5 ^ 2 * r * Q') := by
    linear_combination hkey2 + 2 * 5 ^ 2 * r * hQ'
  have hx5 : 5 ^ 2 * r * Q' = x ^ 5 :=
    (mul_left_cancel₀ (by norm_num : (32:ℤ) ≠ 0) h32).symm

  have hQ'dvd : Q' ∣ Q := ⟨16, by rw [hQ']; ring⟩
  have h5Q' : ¬(5:ℤ) ∣ Q' := fun h => h5Q (h.trans hQ'dvd)
  have hrQ : IsCoprime r Q := by
    have h1 : IsCoprime r (q ^ 4) := hqr.symm.pow_right
    have h2 := h1.add_mul_left_right (50 * q ^ 2 * r + 125 * r ^ 3)
    have hrw : Q = q ^ 4 + r * (50 * q ^ 2 * r + 125 * r ^ 3) := by
      rw [hQdef]; ring
    rw [hrw]; exact h2
  have hrQ' : IsCoprime r Q' := hrQ.of_isCoprime_of_dvd_right hQ'dvd
  have hcop' : IsCoprime (5 ^ 2 * r) Q' :=
    ((hp5.coprime_iff_not_dvd.mpr h5Q').pow_left).mul_left hrQ'

  obtain ⟨hfifth, hQ'fifth⟩ := int_pow_pow_of_coprime_of_mul_eq_pow hcop' hx5
  obtain ⟨w, hw⟩ := hQ'fifth
  exact ⟨q, r, hqr, hqodd, hrodd, h5q, h5r, hfifth,
    ⟨w, by linear_combination -hQdef + hQ' + 16 * hw⟩⟩

theorem first_instance_odd {q r : ℤ} (hcop : IsCoprime q r) (hq : Odd q)
    (hr : Odd r) (h5q : ¬(5:ℤ) ∣ q) (h5r : (5:ℤ) ∣ r)
    (hside : IsFifthPower (5 ^ 2 * r))
    (hquart : ∃ w : ℤ, q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4 = 16 * w ^ 5) :
    Nonempty Desc2 := by
  have p5 : Prime (5 : ℤ) := by norm_num
  obtain ⟨m, hm⟩ := hq
  obtain ⟨n, hn⟩ := hr

  obtain ⟨a, ha_def⟩ : ∃ a : ℤ, a = 2 * m ^ 2 + 2 * m + 50 * n ^ 2 + 50 * n + 13 :=
    ⟨_, rfl⟩
  have ha : 2 * a = q ^ 2 + 25 * r ^ 2 := by rw [ha_def, hm, hn]; ring
  have haodd : Odd a := ⟨m ^ 2 + m + 25 * n ^ 2 + 25 * n + 6, by rw [ha_def]; ring⟩
  have hbodd : Odd (5 * r ^ 2) := ⟨10 * n ^ 2 + 10 * n + 2, by rw [hn]; ring⟩

  have h5a : ¬(5:ℤ) ∣ a := by
    intro h
    have hq2 : q ^ 2 = 2 * a - 25 * r ^ 2 := by linear_combination -ha
    have h1 : (5:ℤ) ∣ q ^ 2 := by
      rw [hq2]
      exact dvd_sub (h.mul_left 2) ⟨5 * r ^ 2, by ring⟩
    exact h5q (p5.dvd_of_dvd_pow h1)

  have har : IsCoprime a r := by
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨2 * u ^ 2, 2 * u * v * q + v ^ 2 * r - 25 * u ^ 2 * r, by
      linear_combination u ^ 2 * ha + (u * q + v * r + 1) * huv⟩
  have hab : IsCoprime a (5 * r ^ 2) :=
    ((p5.coprime_iff_not_dvd.mpr h5a).symm).mul_right har.pow_right
  have h25b : (25:ℤ) ∣ 5 * r ^ 2 := by
    obtain ⟨r', hr'⟩ := h5r
    exact ⟨5 * r' ^ 2, by rw [hr']; ring⟩
  have hr0 : r ≠ 0 := by rw [hn]; omega
  have hbpos : 0 < 5 * r ^ 2 := by positivity

  obtain ⟨w, hw⟩ := hquart
  have h4w : 4 * (a ^ 2 - 5 * (5 * r ^ 2) ^ 2) = 4 * (4 * w ^ 5) := by
    linear_combination (2 * a + q ^ 2 + 25 * r ^ 2) * ha + hw
  have hw4 : a ^ 2 - 5 * (5 * r ^ 2) ^ 2 = 4 * w ^ 5 :=
    mul_left_cancel₀ (by norm_num : (4:ℤ) ≠ 0) h4w

  obtain ⟨c, d, -, h16b, hcd, hcodd, hdodd, h5c, h5d, -, hd0⟩ :=
    key_lemma_half hab haodd hbodd h5a h25b hbpos hw4

  have hmodcd : (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) % 32 = 16 :=
    quartic_mod_32 hcodd hdodd
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 = 16 * k :=
    ⟨(c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) / 16, by omega⟩

  have h80 : (80:ℤ) * (r ^ 2) = 80 * (d * k) := by
    linear_combination h16b + 5 * d * hk
  have hrk2 : r ^ 2 = d * k := mul_left_cancel₀ (by norm_num : (80:ℤ) ≠ 0) h80

  obtain ⟨s, hs⟩ := hside
  have key : 5 ^ 4 * d * k = (s ^ 2) ^ 5 := by
    linear_combination (5 ^ 2 * r + s ^ 5) * hs - 625 * hrk2
  have h5X : ¬(5:ℤ) ∣ (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by
    intro h
    have h1 : (5:ℤ) ∣ c ^ 4 := by
      have hrw : c ^ 4 =
          (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) -
            5 * (2 * c ^ 2 * d ^ 2 + d ^ 4) := by ring
      rw [hrw]
      exact dvd_sub h ⟨2 * c ^ 2 * d ^ 2 + d ^ 4, rfl⟩
    exact h5c (p5.dvd_of_dvd_pow h1)
  have h5k : ¬(5:ℤ) ∣ k := fun h => h5X (by rw [hk]; exact h.mul_left 16)
  have hdX : IsCoprime d (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by
    have h1 : IsCoprime d (c ^ 4) := hcd.symm.pow_right
    have h2 := h1.add_mul_left_right (10 * c ^ 2 * d + 5 * d ^ 3)
    have hrw : c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 =
        c ^ 4 + d * (10 * c ^ 2 * d + 5 * d ^ 3) := by ring
    rw [hrw]; exact h2
  have hdk : IsCoprime d k :=
    hdX.of_isCoprime_of_dvd_right ⟨16, by linear_combination hk⟩
  have hcop'' : IsCoprime (5 ^ 4 * d) k :=
    ((p5.coprime_iff_not_dvd.mpr h5k).pow_left).mul_left hdk
  obtain ⟨hside', hkfifth⟩ := int_pow_pow_of_coprime_of_mul_eq_pow hcop'' key
  obtain ⟨w', hw'⟩ := hkfifth
  exact ⟨⟨c, d, 4, hcd, hcodd, hdodd, h5c, h5d, hd0, hside',
    ⟨w', by rw [hk, hw']⟩⟩⟩

theorem isCoprime_AB {c d A : ℤ} (hcop : IsCoprime c d) (_hcodd : Odd c)
    (_hdodd : Odd d) (_h5c : ¬(5:ℤ) ∣ c) (hA : 2 * A = c ^ 2 + 5 * d ^ 2) :
    IsCoprime A (d ^ 2) := by
  obtain ⟨u, v, huv⟩ := hcop
  have h2 : (u * c + v * d) ^ 2 = 1 := by rw [huv]; ring
  have h : IsCoprime A d :=
    ⟨2 * u ^ 2, 2 * u * c * v + v ^ 2 * d - 5 * u ^ 2 * d, by
      linear_combination h2 + u ^ 2 * hA⟩
  exact h.pow_right

theorem desc2_step (D : Desc2) : ∃ D' : Desc2, D'.d < D.d := by
  obtain ⟨c, d, e, hcd, hcodd, hdodd, h5c, h5d, hd0, hside, hquartic⟩ := D
  have h5 : Prime (5:ℤ) := by norm_num
  obtain ⟨j, hj⟩ := id hcodd
  obtain ⟨l, hl⟩ := id hdodd

  obtain ⟨A, hAval⟩ : ∃ A : ℤ, A = 2*j^2 + 2*j + 10*l^2 + 10*l + 3 := ⟨_, rfl⟩
  have hA : 2 * A = c ^ 2 + 5 * d ^ 2 := by rw [hAval, hj, hl]; ring
  have hAodd : Odd A := ⟨j^2 + j + 5*l^2 + 5*l + 1, by rw [hAval]; ring⟩
  have hBodd : Odd (d ^ 2) := hdodd.pow
  have hcopAB : IsCoprime A (d ^ 2) := isCoprime_AB hcd hcodd hdodd h5c hA
  have h5A : ¬(5:ℤ) ∣ A := by
    intro h5a
    obtain ⟨t, ht⟩ := h5a
    have hc2 : (5:ℤ) ∣ c ^ 2 := ⟨2*t - d^2, by linarith [hA]⟩
    exact h5c (h5.dvd_of_dvd_pow hc2)
  have h25B : (25:ℤ) ∣ d ^ 2 := by
    obtain ⟨s, hs⟩ := h5d
    exact ⟨s ^ 2, by rw [hs]; ring⟩
  have hB0 : 0 < d ^ 2 := pow_pos hd0 2
  obtain ⟨w, hwq⟩ := hquartic
  have h4 : 4 * (A ^ 2 - 5 * (d ^ 2) ^ 2) = 4 * (4 * w ^ 5) := by
    linear_combination (2*A + c^2 + 5*d^2) * hA + hwq
  have hw5 : A ^ 2 - 5 * (d ^ 2) ^ 2 = 4 * w ^ 5 := by linarith

  obtain ⟨c', d', h16A, h16B, hcd', hcodd', hdodd', h5c', h5d', hc0', hd0'⟩ :=
    key_lemma_half hcopAB hAodd hBodd h5A h25B hB0 hw5

  obtain ⟨Q, hQdef⟩ : ∃ Q : ℤ, Q = c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4 :=
    ⟨_, rfl⟩
  rw [← hQdef] at h16B
  have hQ32 : Q % 32 = 16 := by rw [hQdef]; exact quartic_mod_32 hcodd' hdodd'
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Q = 32 * k + 16 := ⟨Q / 32, by omega⟩
  obtain ⟨Q₁, hQ₁val⟩ : ∃ q : ℤ, q = 2 * k + 1 := ⟨_, rfl⟩
  have hQ16 : Q = 16 * Q₁ := by rw [hQ₁val]; omega

  have hd2 : d ^ 2 = 5 * d' * Q₁ :=
    mul_left_cancel₀ (by norm_num : (16:ℤ) ≠ 0)
      (by linear_combination h16B + 5 * d' * hQ16)

  obtain ⟨m, hm⟩ := hside
  have hprod : 5 ^ (2*e+1) * d' * Q₁ = (m ^ 2) ^ 5 := by
    have h1 : (5 ^ e * d) ^ 2 = (m ^ 2) ^ 5 := by rw [hm]; ring
    rw [← h1, mul_pow, hd2]; ring

  have hdQ : IsCoprime d' Q₁ := by
    have h1 : IsCoprime d' (c' ^ 4) := hcd'.symm.pow_right
    have h2 : IsCoprime d' (16 * Q₁) := by
      rw [← hQ16, hQdef,
        show c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4
            = c' ^ 4 + d' * (10 * c' ^ 2 * d' + 5 * d' ^ 3) by ring]
      exact h1.add_mul_left_right _
    exact h2.of_mul_right_right
  have h5Q : ¬(5:ℤ) ∣ Q₁ := by
    intro hdvd
    apply h5c'
    obtain ⟨t, ht⟩ := hdvd
    have hQeq : c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4 = 16 * Q₁ := by
      rw [← hQdef]; exact hQ16
    have h5c4 : (5:ℤ) ∣ c' ^ 4 :=
      ⟨16 * t - 2 * c' ^ 2 * d' ^ 2 - d' ^ 4, by linarith [hQeq]⟩
    exact h5.dvd_of_dvd_pow h5c4
  have hcop5 : IsCoprime ((5:ℤ) ^ (2*e+1) * d') Q₁ :=
    ((h5.coprime_iff_not_dvd.mpr h5Q).pow_left).mul_left hdQ

  have hside' : IsFifthPower (5 ^ (2*e+1) * d') :=
    int_pow_of_coprime_of_mul_eq_pow hcop5 hprod
  obtain ⟨w', hw'⟩ : IsFifthPower Q₁ :=
    int_pow_of_coprime_of_mul_eq_pow hcop5.symm (by rw [mul_comm]; exact hprod)
  refine ⟨⟨c', d', 2*e+1, hcd', hcodd', hdodd', h5c', h5d', hd0', hside',
    ⟨w', by rw [← hQdef, hQ16, hw']⟩⟩, ?_⟩

  show d' < d
  by_contra hnot
  have hle : d ≤ d' := not_lt.mp hnot
  have hd1 : (1:ℤ) ≤ d := by omega
  have hd'1 : (1:ℤ) ≤ d' := by omega
  have hc'1 : (1:ℤ) ≤ c' ^ 2 := by nlinarith [Int.one_le_abs hc0', sq_abs c']
  have hQlow : 5 * d' ^ 4 + 10 * d' ^ 2 + 1 ≤ Q := by
    have h4' : (1:ℤ) ≤ c' ^ 4 := by nlinarith [hc'1]
    have hmid : 10 * d' ^ 2 ≤ 10 * c' ^ 2 * d' ^ 2 := by
      nlinarith [hc'1, sq_nonneg d']
    rw [hQdef]
    linarith [h4', hmid]
  have hd35 : d ^ 5 ≤ d' ^ 5 := pow_le_pow_left₀ hd0.le hle 5
  have hd'31 : (1:ℤ) ≤ d' ^ 3 := one_le_pow₀ hd'1
  have h25 : d ^ 2 ≤ d ^ 5 := by
    have hd31 : (1:ℤ) ≤ d ^ 3 := one_le_pow₀ hd1
    nlinarith [hd31, pow_pos hd0 2]
  have hmul : 5 * d' * (5 * d' ^ 4 + 10 * d' ^ 2 + 1) ≤ 5 * d' * Q :=
    mul_le_mul_of_nonneg_left hQlow (by linarith)
  have hbig : 25 * d' ^ 5 + 50 * d' ^ 3 + 5 * d' ≤ 16 * d ^ 2 := by
    linarith [hmul, h16B]
  linarith [hbig, hd35, h25, hd'31, hd'1, pow_pos hd0 2]

theorem desc2_false : ¬ Nonempty Desc2 := by
  rintro ⟨D₀⟩
  have key : ∀ n : ℕ, ∀ D : Desc2, D.d.toNat = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D hD
      obtain ⟨D', hlt⟩ := desc2_step D
      have h1 := D'.hd0
      exact ih D'.d.toNat (by omega) D' rfl
  exact key D₀.d.toNat D₀ rfl

theorem case_two_odd {x y z : ℤ} (hx0 : x ≠ 0) (_hxodd : Odd x) (hy : Odd y)
    (hz : Even z) (hcopyz : IsCoprime y z) (h5x : (5:ℤ) ∣ x) :
    x ^ 5 + y ^ 5 ≠ z ^ 5 := by
  intro heq
  obtain ⟨q, r, hcop, hq, hr, h5q, h5r, hside, hquart⟩ :=
    shape_extraction_odd hx0 hy hz hcopyz h5x heq
  exact desc2_false (first_instance_odd hcop hq hr h5q h5r hside hquart)

end FLT5

namespace FLT5

theorem normalize_parity {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : IsCoprime x y) (hyz : IsCoprime y z) (hxz : IsCoprime x z)
    (heq : x ^ 5 + y ^ 5 = z ^ 5) :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      Odd a ∧ Odd b ∧ Even c ∧
      IsCoprime a b ∧ IsCoprime b c ∧ IsCoprime a c ∧
      a ^ 5 + b ^ 5 = c ^ 5 ∧
      (a * b * c).natAbs = (x * y * z).natAbs := by
  rcases Int.even_or_odd x with hxe | hxo
  ·
    have hyo : Odd y := by
      rcases Int.even_or_odd y with hye | hyo
      · exact absurd (Int.isUnit_iff.mp (hxy.isUnit_of_dvd' hxe.two_dvd hye.two_dvd))
          (by norm_num)
      · exact hyo
    have hzo : Odd z := by
      have h5 : Odd (z ^ 5) := by
        rw [← heq]
        exact (Int.even_pow.mpr ⟨hxe, by norm_num⟩).add_odd hyo.pow
      exact (Int.odd_pow.mp h5).resolve_right (by norm_num)
    refine ⟨y, -z, -x, hy, neg_ne_zero.mpr hz, neg_ne_zero.mpr hx,
      hyo, hzo.neg, hxe.neg, hyz.neg_right, ?_, hxy.symm.neg_right,
      by linear_combination heq, by rw [show y * -z * -x = x * y * z by ring]⟩
    exact hxz.symm.neg_left.neg_right
  · rcases Int.even_or_odd y with hye | hyo
    ·
      have hzo : Odd z := by
        have h5 : Odd (z ^ 5) := by
          rw [← heq, add_comm]
          exact (Int.even_pow.mpr ⟨hye, by norm_num⟩).add_odd hxo.pow
        exact (Int.odd_pow.mp h5).resolve_right (by norm_num)
      refine ⟨x, -z, -y, hx, neg_ne_zero.mpr hz, neg_ne_zero.mpr hy,
        hxo, hzo.neg, hye.neg, hxz.neg_right, ?_, hxy.neg_right,
        by linear_combination heq, by rw [show x * -z * -y = x * y * z by ring]⟩
      exact hyz.symm.neg_left.neg_right
    ·
      have hze : Even z := by
        have h5 : Even (z ^ 5) := by
          rw [← heq]; exact hxo.pow.add_odd hyo.pow
        exact (Int.even_pow.mp h5).1
      exact ⟨x, y, z, hx, hy, hz, hxo, hyo, hze, hxy, hyz, hxz, heq, rfl⟩

theorem flt_five_coprime {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hao : Odd a) (hbo : Odd b) (hce : Even c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hac : IsCoprime a c) :
    a ^ 5 + b ^ 5 ≠ c ^ 5 := by
  by_cases h5c : (5:ℤ) ∣ c
  · exact case_two_even hc hao hbo hab h5c
  by_cases h5a : (5:ℤ) ∣ a
  · exact case_two_odd ha hao hbo hce hbc h5a
  by_cases h5b : (5:ℤ) ∣ b
  · rw [add_comm]
    exact case_two_odd hb hbo hao hce hac h5b
  exact case_one h5a h5b h5c

theorem flt_five_int : FermatLastTheoremWith ℤ 5 := by
  refine fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
    (fun x y z hx hy hz Hgcd ↦ ?_)
  intro heq
  have Hg : Finset.gcd {x, y, -z} id = 1 := by
    simp only [← Hgcd, Finset.gcd_insert, Finset.gcd_singleton, id_eq,
      ← Int.abs_eq_normalize, abs_neg]
  have Hg2 : Finset.gcd {y, -z, x} id = 1 := by
    rw [Finset.pair_comm (-z) x, Finset.insert_comm y x]; exact Hg
  have Hg3 : Finset.gcd {x, -z, y} id = 1 := by
    rw [Finset.pair_comm (-z) y]; exact Hg
  have hxy : IsCoprime x y :=
    isCoprime_of_gcd_eq_one_of_FLT Hg (n := 5) (by linear_combination heq)
  have hyz : IsCoprime y z := by
    have h := isCoprime_of_gcd_eq_one_of_FLT Hg2 (n := 5) (by linear_combination heq)
    simpa using h.neg_right
  have hxz : IsCoprime x z := by
    have h := isCoprime_of_gcd_eq_one_of_FLT Hg3 (n := 5) (by linear_combination heq)
    simpa using h.neg_right
  obtain ⟨a, b, c, ha, hb, hc, hao, hbo, hce, hab, hbc, hac, heq5, -⟩ :=
    normalize_parity hx hy hz hxy hyz hxz heq
  exact flt_five_coprime ha hb hc hao hbo hce hab hbc hac heq5

end FLT5

theorem solution : FermatLastTheoremFor 5 := by
  rw [fermatLastTheoremFor_iff_int]
  exact FLT5.flt_five_int

end BealLayers.Dirichlet

/-
Fermat's Last Theorem in Lean 4
Copyright 2026 Anthropic, PBC

This repository is made available under the Apache License, Version 2.0 (see the file LICENSE).

Portions of this repository are derived from the third-party works listed in items 1-3 below, each licensed under
the Apache License, Version 2.0; item 4 lists the libraries bundled with the web pages, under their own licences.
The file ATTRIBUTION.md lists, file by file, the files of this repository that contain such material (106 files
with material from items 1 and 2, 54 under Definitions/ and 52 under P2M/Sol/; and, in its §4, the 23 files that
reproduce Mathlib text, item 3), with the upstream file each portion comes from and that file's copyright holder
and authors. The Lean files are published byte-for-byte as they were checked and carry no attribution headers,
apart from five files that retained an FLT-project notice in place (marked in ATTRIBUTION.md) and the Mathlib
provenance header of Definitions/Def_Compat_Mathlib430.lean; for all the others ATTRIBUTION.md is where the
per-file notices are reproduced. The notices below cover the works as a whole.

1. The FLT project — the Lean formalisation of Fermat's Last Theorem led by Kevin Buzzard at
   Imperial College London. https://github.com/ImperialCollegeLondon/FLT
   Material was taken from the project's `main` branch as of 2026-05-21, two files from commit
   8387d589441c1097d606ea89370c4165147255d5 (2026-05-27) and one from commit
   7a87d3b25db19d008cd45b29edd2b92803e785b1, as recorded per file in ATTRIBUTION.md.
   Copyright (c) 2024-2026 Kevin Buzzard, Andrew Yang, Matthew Jasper, Salvatore Mercuri, Javier López-Contreras,
   Madison Crim, Yaël Dillies, David Ledvinka, Ruben Van de Velde and the other authors named in the per-file
   notices (Anatole Dedecker, Bhavik Mehta, Bryan Wang Peng Jun, David Renshaw, James Sundstrom, Michael Rothgang,
   Pietro Monticone, William Coram), and the FLT project contributors.
   Released under the Apache License, Version 2.0 ("Released under Apache 2.0 license as described in the file
   LICENSE" in the per-file notices; that project's LICENSE file is the Apache License, Version 2.0, the same licence as in this
   repository's LICENSE file).
   104 files of this repository contain such material: definition modules under Definitions/ (in particular
   Def_Mathlib_*.lean — the project's "FLT/Mathlib" files —, Def_DedekindDomain_*, Def_Deformations_*, Def_HaarMeasure_*,
   Def_NumberField_*, Def_FLTPrelim_FreyPackage/GaloisRep, Def_AbstractHeckeOperator, Def_Patching_SystemTypes,
   Def_Representation_AbsolutelyIrreducible and others) and proof modules under P2M/Sol/ that inline upstream lemmas
   (patching, depth, adic valuations and finite adeles, restricted products, Haar characters, Frobenius elements,
   the Frey curve); ATTRIBUTION.md §§1-2 is the complete list.

2. flt-regular — the Lean formalisation of Fermat's Last Theorem for regular primes (Kummer's theorem).
   https://github.com/leanprover-community/flt-regular
   A. J. Best, C. Birkbeck, R. Brasca, E. Rodriguez Boidi, R. Van de Velde, A. Yang, "A complete formalization of
   Fermat's Last Theorem for regular primes in Lean", arXiv:2410.01466.
   Copyright (c) the flt-regular authors, as recorded in that repository.
   Released under the Apache License, Version 2.0.
   P2M/Sol/S_flt_regular.lean is a port, with proofs, of that project's FltRegular/NumberTheory/* (regular primes,
   cyclotomic units, Hilbert 90/92/94, Kummer's lemma), FltRegular/MayAssume/*, FltRegular/CaseI/* and FltRegular/CaseII/*
   files, ending in the theorem that Fermat's Last Theorem holds for odd regular prime exponents; it is used here for
   the exponents 7, 11 and 13. P2M/Sol/S_IsCyclotomicExtension_Rat_seven_pid.lean adapts FltRegular/SmallNumbers/*.
   That project's per-file headers are not reproduced in this revision; this notice and ATTRIBUTION.md §3 stand in
   their place.

3. Mathlib — https://github.com/leanprover-community/mathlib4
   Copyright (c) the respective Mathlib authors, as recorded in the headers of the Mathlib source files.
   Released under the Apache License, Version 2.0.
   This repository is built against a pinned Mathlib revision (see lake-manifest.json); some files adapt or restate
   Mathlib material. One file copies Mathlib text wholesale: Definitions/Def_Compat_Mathlib430.lean reproduces,
   under new names and without their docstrings, the Mathlib v4.30.0 (commit
   c5ea00351c28e24afc9f0f84379aa41082b1188f) text of a few definitions, lemmas and one notation whose form changed
   in Mathlib v4.33.0 — verbatim apart from four lines marked `-- [port]` — each copied block headed by the Mathlib
   file and line range it is taken from, together with two small bridging declarations of our own
   (Representation.ofMulActionFinsuppEquiv, Rep.ofMulActionFinsuppIso), three one-line `example` checks and, in its
   last block, four lemmas adapted and re-proved from Mathlib/NumberTheory/RamificationInertia/Galois.lean rather
   than copied. In addition, twenty-two other modules (twenty-one under P2M/Sol/, one under Definitions/) inline or
   adapt an individual proof or auxiliary construction from one of thirteen further Mathlib files — for example the
   exactness construction of Mathlib/RingTheory/AdicCompletion/Exactness.lean and the proof of `integral_comp_abs`
   from Mathlib/MeasureTheory/Measure/Lebesgue/Integral.lean — typically a private Mathlib lemma re-proved in
   place. ATTRIBUTION.md §4 lists the modules so identified, each with the Mathlib file drawn on and that file's
   copyright and author lines, twenty-one Mathlib files in all. Shorter restatements of Mathlib lemmas elsewhere in
   the tree have not been traced individually; this notice covers Mathlib as a whole.

4. Libraries bundled with the web pages, in html/assets/vendor/ (used only by the html/ documentation, not by the Lean
   build), each distributed under its own licence; html/assets/vendor/LICENSES.txt lists them:
   - KaTeX 0.18.4 (katex/katex.min.js, and katex/katex-embedded.css with the KaTeX fonts inlined).
     Copyright (c) 2013-2020 Khan Academy and other contributors. MIT License, reproduced in
     html/assets/vendor/katex/LICENSE. The bundled KaTeX fonts are Copyright (c) 2009-2010 Design Science, Inc. and
     Copyright (c) 2014-2018 Khan Academy, under the SIL Open Font License 1.1, whose text and the fonts' notice are
     reproduced in html/assets/vendor/katex/FONTS-LICENSE.txt.
   - @hpcc-js/wasm 2.35.0 (graphviz.umd.js: Graphviz compiled to WebAssembly). Apache License, Version 2.0, reproduced
     in html/assets/vendor/graphviz.LICENSE.txt. It includes Graphviz as compiled code, licensed under the Eclipse
     Public License 1.0 / Common Public License; the Graphviz source code is published at
     https://gitlab.com/graphviz/graphviz (Eclipse Public License 1.0).

The Lean 4 toolchain (https://github.com/leanprover/lean4) and the other Lake packages listed in lake-manifest.json
are dependencies fetched at build time and are not distributed in this repository.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Anthropic, PBC

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

namespace BealLayers.FourthDifference
open Dirichlet.FLT5

def good (d : ℤ) : Prop := ∃ j k : ℕ, IsFifthPower (2^j*5^k*d)

def F10 (c d : ℤ) : ℤ := c^4+10*c^2*d^2+5*d^4

private theorem prime5 : Prime (5:ℤ) := by norm_num

theorem clean_factor {c d : ℤ} (co : IsCoprime c d) (oc : Odd c) (ed : Even d)
    (nc : ¬(5:ℤ)∣c) : IsCoprime 2 (F10 c d) ∧ IsCoprime 5 (F10 c d) ∧ IsCoprime d (F10 c d) := by
  refine ⟨?_,?_,?_⟩
  · apply (show Prime (2:ℤ) by norm_num).coprime_iff_not_dvd.mpr
    obtain ⟨u,hu⟩ := oc
    obtain ⟨v,hv⟩ := even_iff_two_dvd.mp ed
    intro h
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    dsimp [F10] at zz; rw [hu,hv] at zz; push_cast at zz
    exact (by decide : ∀ u v : ZMod 2, (2*u+1)^4+10*(2*u+1)^2*(2*v)^2+5*(2*v)^4≠0) _ _ zz
  · have h := (prime5.coprime_iff_not_dvd.mpr nc).pow_right (n:=4)
    rw [show F10 c d=c^4+5*(2*c^2*d^2+d^4) by dsimp [F10]; ring]
    exact h.add_mul_left_right _
  · rw [show F10 c d=c^4+d*(10*c^2*d+5*d^3) by dsimp [F10]; ring]
    exact co.symm.pow_right.add_mul_left_right _

theorem transfer {r d Q : ℤ} {p : ℕ} (gr : good r) (eqn : 5^p*d*Q=2*r^2)
    (c2 : IsCoprime 2 Q) (c5 : IsCoprime 5 Q) (cd : IsCoprime d Q) :
    good d ∧ IsFifthPower Q := by
  obtain ⟨j,k,s,hs⟩ := gr
  let T : ℤ := 2^(j*2+4)*5^(k*2+p)
  have e : (T*d)*Q=(2*s^2)^5 := by
    calc
      _ = (2^4*(2^j)^2*(5^k)^2)*(5^p*d*Q) := by dsimp [T]; rw [pow_add,pow_add,pow_mul,pow_mul]; ring
      _ = (2*s^2)^5 := by rw [eqn,mul_pow,show (s^2)^5=(s^5)^2 by ring,←hs]; ring
  obtain ⟨p1,p2⟩ := int_pow_pow_of_coprime_of_mul_eq_pow ((c2.pow_left.mul_left c5.pow_left).mul_left cd) e
  exact ⟨⟨j*2+4,k*2+p,p1⟩,p2⟩

/-- Two independent exponents at 2 and 5 permit the Dirichlet descent
to treat the twice-a-fifth equation as well as a pure fifth power. -/
structure Descent where
  c : ℤ
  d : ℤ
  co : IsCoprime c d
  oc : Odd c
  ed : Even d
  c5 : ¬(5:ℤ)∣c
  d5 : (5:ℤ)∣d
  cn : c≠0
  dp : 0 < d
  side : good d
  quartic : IsFifthPower (F10 c d)

end BealLayers.FourthDifference

/-! Extends the double descent of Anthropic's exponent-five proof to an
arbitrary initial valuation at 2. The construction of successive quadratic
norms and the strict bound for d adapt the source acknowledged in
H3DFltFiveStandalone.lean. Copyright 2026 Anthropic, PBC. Apache-2.0. -/

namespace BealLayers.FourthDifference
open Dirichlet.FLT5

theorem first_candidate {q r : ℤ} (hcop : IsCoprime q r) (hpar : Odd (q + r))
    (h5q : ¬(5:ℤ) ∣ q) (h5r : (5:ℤ) ∣ r) (hr0 : r ≠ 0)
    (hside : good r)
    (hquart : IsFifthPower (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4)) :
    Nonempty Descent := by
  have p5 : Prime (5:ℤ) := by norm_num

  have haodd : Odd (q ^ 2 + 25 * r ^ 2) := by
    obtain ⟨k, hk⟩ := hpar
    rcases Int.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
      rcases Int.even_or_odd r with ⟨n, hn⟩ | ⟨n, hn⟩
    · omega
    · exact ⟨2 * m ^ 2 + 50 * n ^ 2 + 50 * n + 12, by subst hm hn; ring⟩
    · exact ⟨2 * m ^ 2 + 2 * m + 50 * n ^ 2, by subst hm hn; ring⟩
    · omega

  have hab : IsCoprime (q ^ 2 + 25 * r ^ 2) (10 * r ^ 2) := by
    have h2 : IsCoprime (q ^ 2 + 25 * r ^ 2) 2 := by
      obtain ⟨t, ht⟩ := haodd
      exact ⟨1, -t, by rw [ht]; ring⟩
    have h5' : IsCoprime (q ^ 2 + 25 * r ^ 2) (5:ℤ) := by
      have hq5 : IsCoprime (5:ℤ) (q ^ 2) :=
        (p5.coprime_iff_not_dvd).mpr fun h => h5q (p5.dvd_of_dvd_pow h)
      have h := hq5.add_mul_left_right (5 * r ^ 2)
      have he : q ^ 2 + 5 * (5 * r ^ 2) = q ^ 2 + 25 * r ^ 2 := by ring
      rw [he] at h
      exact h.symm
    have hr2 : IsCoprime (q ^ 2 + 25 * r ^ 2) (r ^ 2) :=
      (hcop.pow).add_mul_right_left 25
    have h := (h2.mul_right h5').mul_right hr2
    have he : ((2:ℤ) * 5) * r ^ 2 = 10 * r ^ 2 := by norm_num
    rwa [he] at h
  have h5a : ¬(5:ℤ) ∣ (q ^ 2 + 25 * r ^ 2) := by
    intro h
    have h25 : (5:ℤ) ∣ 25 * r ^ 2 := ⟨5 * r ^ 2, by ring⟩
    have h1 : (5:ℤ) ∣ q ^ 2 := by
      have := dvd_sub h h25
      simpa using this
    exact h5q (p5.dvd_of_dvd_pow h1)
  have h25b : (25:ℤ) ∣ 10 * r ^ 2 := by
    obtain ⟨s, hs⟩ := h5r
    exact ⟨10 * s ^ 2, by rw [hs]; ring⟩
  have hbpos : 0 < 10 * r ^ 2 := by positivity
  obtain ⟨w, hw⟩ := hquart
  have hw' : (q ^ 2 + 25 * r ^ 2) ^ 2 - 5 * (10 * r ^ 2) ^ 2 = w ^ 5 := by
    rw [← quartic_eq_sq_sub_five_sq]; exact hw
  obtain ⟨c, d, -, hbd, hcd, hodd, heven, h5c, h5d, hc0, hd0⟩ :=
    key_lemma_int hab haodd ⟨5 * r ^ 2, by ring⟩ h5a h25b hbpos hw'

  obtain ⟨c2,c5,cd⟩ := clean_factor hcd hodd heven h5c
  have fac : 5^(0:ℕ)*d*F10 c d=2*r^2 := by dsimp [F10]; nlinarith only [hbd]
  obtain ⟨gd,qf⟩ := transfer hside fac c2 c5 cd
  exact ⟨⟨c,d,hcd,hodd,heven,h5c,h5d,hc0,hd0,gd,qf⟩⟩

theorem descending_step (D : Descent) : ∃ D' : Descent, D'.d < D.d := by
  obtain ⟨c, d, hcop, hodd, heven, h5c, h5d, hc0, hd0, hside, hquartic⟩ := D
  have p5 : Prime (5:ℤ) := by norm_num

  have hab : IsCoprime (c ^ 2 + 5 * d ^ 2) (2 * d ^ 2) :=
    isCoprime_UV hcop hodd heven h5c
  have haodd : Odd (c ^ 2 + 5 * d ^ 2) := by
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨n, hn⟩ := heven
    exact ⟨2 * m ^ 2 + 2 * m + 10 * n ^ 2, by subst hm hn; ring⟩
  have h5U : ¬(5:ℤ) ∣ (c ^ 2 + 5 * d ^ 2) := by
    intro h
    have h1 : (5:ℤ) ∣ c ^ 2 := by
      have h5d2 : (5:ℤ) ∣ 5 * d ^ 2 := ⟨d ^ 2, rfl⟩
      have := dvd_sub h h5d2
      simpa using this
    exact h5c (p5.dvd_of_dvd_pow h1)
  have h25V : (25:ℤ) ∣ 2 * d ^ 2 := by
    obtain ⟨t, ht⟩ := h5d
    exact ⟨2 * t ^ 2, by rw [ht]; ring⟩
  have hVpos : 0 < 2 * d ^ 2 := by nlinarith [hd0]
  obtain ⟨w, hw⟩ := hquartic
  have hw' : (c ^ 2 + 5 * d ^ 2) ^ 2 - 5 * (2 * d ^ 2) ^ 2 = w ^ 5 := by
    rw [← quartic_eq_sq_sub_five_sq']; exact hw
  obtain ⟨c', d', -, hbd, hcd', hodd', heven', h5c', h5d', hc0', hd0'⟩ :=
    key_lemma_int hab haodd ⟨d ^ 2, by ring⟩ h5U h25V hVpos hw'

  obtain ⟨c2,c5,cd⟩ := clean_factor hcd' hodd' heven' h5c'
  have fac : 5^(1:ℕ)*d'*F10 c' d'=2*d^2 := by simpa only [pow_one,F10,mul_assoc] using hbd.symm
  obtain ⟨gd,qf⟩ := transfer hside fac c2 c5 cd
  have hd'lt : d' < d := by
    have h1 : 1 ≤ c' ^ 2 := by rcases lt_or_gt_of_ne hc0' with h | h <;> nlinarith
    have hQge : 5 * d' ^ 4 + 1 ≤ c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4 := by
      nlinarith [sq_nonneg (c' * d'), sq_nonneg (c' ^ 2)]
    have h2 : 25 * d' ^ 5 + 5 * d' ≤ 2 * d ^ 2 := by
      rw [hbd]
      nlinarith [hd0', hQge]
    by_contra hle
    push Not at hle
    have hd1 : (1:ℤ) ≤ d' := by omega
    have h3 : d ^ 2 ≤ d' ^ 2 := pow_le_pow_left₀ (le_of_lt hd0) hle 2
    have h4 : d' ^ 2 ≤ d' ^ 5 := pow_le_pow_right₀ hd1 (by norm_num)
    linarith [sq_nonneg d']
  exact ⟨⟨c',d',hcd',hodd',heven',h5c',h5d',hc0',hd0',gd,qf⟩,hd'lt⟩

theorem no_candidate : ¬Nonempty Descent := by
  rintro ⟨D⟩
  have key : ∀ n : ℕ, ∀ d : Descent, d.d.toNat ≤ n → False := by
    intro n
    induction n with
    | zero => intro d bound; have := d.dp; omega
    | succ n ih =>
      intro d bound
      obtain ⟨next,lt⟩ := descending_step d
      exact ih next (by have := next.dp; omega)
  exact key D.d.toNat D le_rfl

end BealLayers.FourthDifference

namespace BealLayers.FourthDifference
open Dirichlet.FLT5

/-- Dirichlet descent for twice a fifth power with the fifth prime in
the sum of the two odd bases. -/
theorem ramified_twice_fifth {x y w : ℤ} (co : IsCoprime x y) (ox : Odd x) (oy : Odd y)
    (dw : (5:ℤ)∣w) (wn : w≠0) : x^5+y^5≠2*w^5 := by
  intro eqn
  obtain ⟨p,q,hx,hy,hpq,hopq⟩ := exists_half_sum_diff ox oy co
  rw [hx,hy] at eqn
  have p5 : Prime (5:ℤ) := by norm_num
  have dp : (5:ℤ)∣p := by
    have eq := congrArg (fun n:ℤ => (n:ZMod 5)) eqn
    push_cast at eq
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dw] at eq
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact (by decide : ∀ p q : ZMod 5, (p+q)^5+(p-q)^5=2*0^5 → p=0) _ _ eq
  obtain ⟨r,hp⟩ := dp
  subst p
  have nq : ¬(5:ℤ)∣q := fun h => (by decide : ¬IsUnit (5:ℤ)) (hpq.isUnit_of_dvd' (dvd_mul_right ..) h)
  have cqr : IsCoprime q r := hpq.of_mul_left_right.symm
  let F := q^4+50*q^2*r^2+125*r^4
  have ew : (25*r)*F=w^5 := by dsimp [F]; nlinarith only [eqn]
  have c5 : IsCoprime 5 F := by
    have c := (p5.coprime_iff_not_dvd.mpr nq).pow_right (n:=4)
    dsimp [F]
    rw [show q^4+50*q^2*r^2+125*r^4=q^4+5*(10*q^2*r^2+25*r^4) by ring]
    exact c.add_mul_left_right _
  have cr : IsCoprime r F := by
    dsimp [F]
    rw [show q^4+50*q^2*r^2+125*r^4=q^4+r*(50*q^2*r+125*r^3) by ring]
    exact cqr.symm.pow_right.add_mul_left_right _
  have fac : IsCoprime (25*r) F := by
    rw [show (25:ℤ)=5^2 from rfl]
    exact c5.pow_left.mul_left cr
  obtain ⟨left,right⟩ := int_pow_pow_of_coprime_of_mul_eq_pow fac ew
  have gr : good r := ⟨0,2,by simpa using left⟩
  have dr : (5:ℤ)∣r := by
    obtain ⟨v,hv⟩ := dw
    rw [hv] at ew
    have h : (5:ℤ)∣r*F := ⟨25*v^5,by nlinarith only [ew]⟩
    exact (p5.dvd_mul.mp h).resolve_right (p5.coprime_iff_not_dvd.mp c5)
  have rn : r≠0 := by
    intro z
    rw [z,mul_zero,zero_mul] at ew
    exact pow_ne_zero 5 wn ew.symm
  have op : Odd (q+r) := by
    obtain ⟨t,ht⟩ := hopq
    exact ⟨t-2*r,by omega⟩
  exact no_candidate (first_candidate cqr op nq dr rn gr right)

end BealLayers.FourthDifference

/-! Integral formulae for rational two-isogeny descent. -/

namespace BealLayers.RationalTwoDescent

theorem reduced (x : ℚ) : ∃ p q : ℤ, q≠0 ∧ IsRelPrime p q ∧ x=(p:ℚ)/q := by
  exact ⟨x.num,x.den,by exact_mod_cast x.den_ne_zero,
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)).isRelPrime,
    by exact_mod_cast x.num_div_den.symm⟩

theorem integer_square {z : ℚ} {n : ℤ} (h : z^2=(n:ℚ)) : ∃ r : ℤ, r^2=n := by
  obtain ⟨r,hr⟩ := Rat.isSquare_intCast_iff.mp (show IsSquare (n:ℚ) from ⟨z,by simpa [pow_two] using h.symm⟩)
  exact ⟨r,by simpa [pow_two] using hr.symm⟩

theorem common_divisor {A B p q d : ℤ} (co : IsRelPrime p q)
    (h1 : d∣p*q) (h2 : d∣p^2+A*p*q+B*q^2) : d∣B := by
  have dq : IsRelPrime d q := by
    intro t td tq
    have tf := td.trans h2
    have t1 : t∣A*p*q := tq.trans (dvd_mul_left q _)
    have t2 : t∣B*q^2 := tq.trans ⟨B*q,by ring⟩
    have tp : t∣p^2 := by
      have ee : (p^2+A*p*q+B*q^2)-B*q^2-A*p*q=p^2 := by ring
      exact ee ▸ dvd_sub (dvd_sub tf t2) t1
    exact co.symm.pow_right tq tp
  have dp := dq.dvd_of_dvd_mul_right h1
  have t1 : d∣p^2 := dp.trans ⟨p,by ring⟩
  have t2 : d∣A*p*q := dp.trans ⟨A*q,by ring⟩
  have db : d∣B*q^2 := by
    have ee : (p^2+A*p*q+B*q^2)-p^2-A*p*q=B*q^2 := by ring
    exact ee ▸ dvd_sub (dvd_sub h2 t1) t2
  exact dq.pow_right.dvd_of_dvd_mul_right db

theorem divisor_square_class {A B : ℤ} {x y : ℚ} (x0 : x≠0) (b0 : B≠0)
    (h : y^2=x*(x^2+A*x+B)) : ∃ d : ℤ, d∣B ∧ ∃ r : ℚ, x=d*r^2 := by
  obtain ⟨p,q,q0,co,rfl⟩ := reduced x
  have qn : (q:ℚ)≠0 := by exact_mod_cast q0
  have p0 : p≠0 := by rintro rfl; simp at x0
  let F := p^2+A*p*q+B*q^2
  have eq : (y*(q:ℚ)^2)^2=(((p*q)*F:ℤ):ℚ) := by
    dsimp [F]; push_cast
    field_simp [qn] at h
    linear_combination (q:ℚ)*h
  obtain ⟨l,s,d,lc,hl,hs⟩ := UniqueFactorizationMonoid.exists_reduced_factors (p*q) (mul_ne_zero p0 q0) F
  have db := common_divisor co (show d∣p*q from ⟨l,hl.symm⟩) ⟨s,hs.symm⟩
  have d0 : d≠0 := by intro z; exact b0 (zero_dvd_iff.mp (z ▸ db))
  have dn : (d:ℚ)≠0 := by exact_mod_cast d0
  obtain ⟨z,hz⟩ := integer_square (z:=y*(q:ℚ)^2/d) (n:=l*s) (by
    rw [div_pow,eq,div_eq_iff (pow_ne_zero _ dn)]
    exact_mod_cast (show (p*q)*F=(l*s)*d^2 by rw [←hl,←hs]; ring))
  obtain ⟨a,u,eu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr lc) hz.symm
  refine ⟨d*(u:ℤ),u.isUnit.mul_right_dvd.mpr db,(a:ℚ)/q,?_⟩
  field_simp [qn]
  rw [←eu] at hl
  exact_mod_cast (show p*q=d*(u:ℤ)*a^2 by linear_combination -hl)

theorem primitive_quartic {A B d c : ℤ} {x y r : ℚ} (x0 : x≠0)
    (h : y^2=x*(x^2+A*x+B)) (dc : d*c=B) (hx : x=d*r^2) :
    ∃ m e w : ℤ, IsRelPrime m e ∧ w^2=d*m^4+A*m^2*e^2+c*e^4 := by
  obtain ⟨m,e,e0,co,hr⟩ := reduced r
  have dn : (d:ℚ)≠0 := by intro z; rw [hx,z,zero_mul] at x0; contradiction
  have mn : (m:ℚ)≠0 := by intro z; rw [hx,hr,z,zero_div] at x0; simp at x0
  have en : (e:ℚ)≠0 := by exact_mod_cast e0
  have sq : (y*(e:ℚ)^3/((d:ℚ)*m))^2 = ((d*m^4+A*m^2*e^2+c*e^4:ℤ):ℚ) := by
    rw [hx,hr,←dc] at h
    push_cast at h ⊢; field_simp [en,mn,dn] at h ⊢
    linear_combination h
  obtain ⟨w,hw⟩ := integer_square sq
  exact ⟨m,e,w,co,hw⟩

end BealLayers.RationalTwoDescent

/-! Descent square classes for the elliptic curves attached to the fifth cyclotomic form. -/
namespace BealLayers.PhiFive
open RationalTwoDescent

def EC (A B : ℤ) (x : ℚ) : Prop := x ≠ 0 ∧ ∃ y : ℚ, y^2=x*(x^2+A*x+B)
def EndClass (x : ℚ) : Prop := (∃ r : ℚ, x=r^2) ∨ ∃ r : ℚ, x=5*r^2

private theorem divisor_bound {B d : ℤ} (db : d∣B) (bp : 0<B) : -B≤d ∧ d≤B := by
  have bd : 0<B.natAbs := Int.natAbs_pos.mpr bp.ne'
  have le := Nat.le_of_dvd bd (Int.natAbs_dvd_natAbs.mpr db)
  omega


set_option maxHeartbeats 1500000 in
private theorem split_divisor {d : ℤ} (dv : d∣125) : ∃ k : ℤ,
    d=k^2 ∨ d=5*k^2 ∨ d= -k^2 ∨ d= -5*k^2 := by
  obtain ⟨l,r⟩ := divisor_bound dv (by decide)
  interval_cases d <;> norm_num at dv
  all_goals first | (refine ⟨1,?_⟩; decide) | (refine ⟨5,?_⟩; decide)

private def odd32 (m : ZMod 32) : Prop := ZMod.castHom (by decide : 2∣32) (ZMod 2) m=1
private instance (m : ZMod 32) : Decidable (odd32 m) := inferInstanceAs (Decidable (_ = _))

private theorem odd32_of_odd {m : ℤ} (hm : Odd m) : odd32 m := by
  obtain ⟨u,hu⟩ := hm
  change ZMod.castHom _ (ZMod 2) (m:ZMod 32)=1
  rw [map_intCast,hu]; push_cast; rw [show (2:ZMod 2)=0 by decide]; ring

private theorem neg_classes {m e z : ℤ} (co : IsRelPrime m e) :
    z^2≠(-1)*m^4+50*m^2*e^2+(-125)*e^4 ∧
    z^2≠(-5)*m^4+50*m^2*e^2+(-25)*e^4 := by
  have prim : odd32 m ∨ odd32 e := by
    rcases Int.even_or_odd m with me|mo
    · rcases Int.even_or_odd e with ee|eo
      · exact False.elim ((by decide : ¬IsUnit (2:ℤ)) (co (even_iff_two_dvd.mp me) (even_iff_two_dvd.mp ee)))
      · exact Or.inr (odd32_of_odd eo)
    · exact Or.inl (odd32_of_odd mo)
  have cert : ∀ m e z : ZMod 32, odd32 m ∨ odd32 e →
      z^2≠(-1)*m^4+50*m^2*e^2+(-125)*e^4 ∧ z^2≠(-5)*m^4+50*m^2*e^2+(-25)*e^4 := by
    decide +kernel
  obtain ⟨c1,c2⟩ := cert m e z prim
  constructor <;> intro h <;> have he := congrArg (fun t : ℤ => (t:ZMod 32)) h <;>
    push_cast at he <;> first | exact c1 he | exact c2 he

theorem first_square_classes {x : ℚ} (pt : EC 50 125 x) : EndClass x := by
  obtain ⟨x0,y,hy⟩ := pt
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (125:ℤ)≠0) hy
  obtain ⟨k,hh⟩ := split_divisor db
  have kill (v c : ℤ) (fac : v*c=125) (hd : d=v*k^2)
      (localTest : ∀ {m e z : ℤ}, IsRelPrime m e → z^2≠v*m^4+50*m^2*e^2+c*e^4) : False := by
    have vx : x=v*((k:ℚ)*r)^2 := by rw [hr,hd]; push_cast; ring
    obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy fac vx
    exact localTest co eqn
  rcases hh with h|h|h|h
  · left; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · right; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · exact (kill (-1) (-125) (by decide) (by rw [h]; ring) (fun co => (neg_classes co).1)).elim
  · exact (kill (-5) (-25) (by decide) h (fun co => (neg_classes co).2)).elim

theorem second_square_classes {x : ℚ} (pt : EC (-25) 125 x) : EndClass x := by
  obtain ⟨x0,y,hy⟩ := pt
  have xp : 0<x := by
    by_contra! h
    have hh : x<0 := lt_of_le_of_ne h x0
    have quad : 0<x^2+(-25:ℤ)*x+125 := by push_cast; nlinarith [sq_nonneg x]
    have ng := mul_neg_of_neg_of_pos hh quad
    norm_num at hy ng; nlinarith [sq_nonneg y]
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (125:ℤ)≠0) hy
  obtain ⟨k,h|h|h|h⟩ := split_divisor db
  · left; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · right; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · rw [hr,h] at xp; push_cast at xp; nlinarith [mul_nonneg (sq_nonneg (k:ℚ)) (sq_nonneg r)]
  · rw [hr,h] at xp; push_cast at xp; nlinarith [mul_nonneg (sq_nonneg (k:ℚ)) (sq_nonneg r)]

theorem positive_of_classes {x : ℚ} (x0 : x≠0) (cls : EndClass x) : 0<x := by
  rcases cls with ⟨r,h⟩|⟨r,h⟩ <;> exact lt_of_le_of_ne (by rw [h]; positivity) (Ne.symm x0)

end BealLayers.PhiFive

/-! The two rational 2-isogenies e↔e′, with the second curve rescaled
by 2 to keep both the numerator and height of a reduced point small. -/

namespace BealLayers.PhiFive

def A : Bool → ℤ | true => 50 | false => -25
def B : Bool → ℤ | true => 125 | false => 125
def h : Bool → ℤ | true => 2 | false => 1

abbrev State := Bool × ℚ
def valid (P : State) := EC (A P.1) (B P.1) P.2
def mapX (i : Bool) (x : ℚ) := (x^2+A i*x+B i)/((h i:ℚ)^2*x)
def iso (P : State) : State := (!P.1,mapX P.1 P.2)
def tors (P : State) : State := (P.1,(B P.1:ℚ)/P.2)

theorem b_pos (i : Bool) : (0:ℚ)<B i := by cases i <;> norm_num [A,B,h]
private theorem h_pos (i : Bool) : (0:ℚ)<h i := by cases i <;> norm_num [A,B,h]
private theorem coeff_a (i : Bool) : (A (!i):ℚ)= -2*A i/(h i:ℚ)^2 := by cases i <;> norm_num [A,B,h]
private theorem coeff_b (i : Bool) : (B (!i):ℚ)=((A i:ℚ)^2-4*B i)/(h i:ℚ)^4 := by cases i <;> norm_num [A,B,h]
private theorem coeff_disc (i : Bool) : (A i:ℚ)^2-4*B i= (if i then 2000 else 125) := by cases i <;> norm_num [A,B,h]

theorem class_of_valid {i : Bool} {x : ℚ} (pt : valid (i,x)) : EndClass x := by
  cases i
  · exact second_square_classes pt
  · exact first_square_classes pt

theorem valid_positive {i : Bool} {x : ℚ} (pt : valid (i,x)) : 0<x :=
  positive_of_classes pt.1 (class_of_valid pt)

private theorem quad_nonzero (i : Bool) (x : ℚ) : x^2+A i*x+B i≠0 := by
  intro z
  have hs : IsSquare ((if i then 2000 else 125):ℚ) := ⟨2*x+A i,by linear_combination -4*z-coeff_disc i⟩
  cases i
  · exact (by norm_num : ¬IsSquare (125:ℕ)) ((Rat.isSquare_natCast_iff (n:=125)).mp hs)
  · exact (by norm_num : ¬IsSquare (2000:ℕ)) ((Rat.isSquare_natCast_iff (n:=2000)).mp hs)

theorem iso_preserves (P : State) (pt : valid P) : valid (iso P) := by
  obtain ⟨i,x⟩ := P
  obtain ⟨x0,y,hy⟩ := pt
  have h0 := (h_pos i).ne'
  refine ⟨div_ne_zero (quad_nonzero i x) (mul_ne_zero (pow_ne_zero 2 h0) x0),
    (x^2-B i)*y/((h i:ℚ)^3*x^2),?_⟩
  change _=mapX i x*((mapX i x)^2+A (!i)*mapX i x+B (!i))
  rw [coeff_a,coeff_b]
  simp only [mapX,div_pow,mul_pow]
  rw [hy]
  field_simp [h0,x0]; ring

theorem tors_preserves {i : Bool} {x : ℚ} (pt : valid (i,x)) : valid (tors (i,x)) := by
  obtain ⟨x0,y,hy⟩ := pt
  refine ⟨div_ne_zero (b_pos i).ne' x0,B i*y/x^2,?_⟩
  change _=(B i/x)*((B i/x)^2+A i*(B i/x)+B i)
  simp only [div_pow,mul_pow]; rw [hy]
  field_simp [x0]; ring

theorem iso_tors (P : State) (pt : valid P) : iso (tors P)=iso P := by
  obtain ⟨i,x⟩ := P
  have x0 : x≠0 := pt.1
  have b0 := (b_pos i).ne'
  have h0 := (h_pos i).ne'
  change (!i,mapX i (B i/x))=(!i,mapX i x)
  congr 1
  dsimp [mapX]; field_simp [x0,b0,h0]; ring

private theorem lift_square {i : Bool} {x q : ℚ} (pt : valid (i,x)) (sq : x=q^2) :
    ∃ R : State, valid R ∧ iso R=(i,x) := by
  obtain ⟨x0,y,hy⟩ := pt
  have q0 : q≠0 := by intro e; exact x0 (by simpa [e] using sq)
  let j := !i
  have ji : (!j)=i := by simp [j]
  have ha : (A i:ℚ)= -2*A j/(h j:ℚ)^2 := ji ▸ coeff_a j
  have hb : (B i:ℚ)=((A j:ℚ)^2-4*B j)/(h j:ℚ)^4 := ji ▸ coeff_b j
  have h0 := (h_pos j).ne'
  let d := (h j:ℚ)^2*y/q
  have dsq : d^2=((h j:ℚ)^2*x-A j)^2-4*B j := by
    dsimp [d]; rw [div_pow,mul_pow,hy,ha,hb,←sq]
    field_simp [h0,x0]; ring
  let r := ((h j:ℚ)^2*x-A j+d)/2
  have rq : r^2+((A j:ℚ)-(h j:ℚ)^2*x)*r+B j=0 := by
    dsimp [r]; linear_combination dsq/4
  have r0 : r≠0 := by intro z; rw [z] at rq; exact (b_pos j).ne' (by simpa using rq)
  refine ⟨(j,r),⟨r0,(h j:ℚ)*q*r,?_⟩,?_⟩
  · change _=r*(r^2+A j*r+B j)
    rw [mul_pow,mul_pow,←sq]; linear_combination -r*rq
  · change (!j,mapX j r)=(i,x)
    rw [ji]; congr 1
    dsimp [mapX]
    field_simp [r0,h0]
    linear_combination rq

/-- Every point has an isogeny predecessor, up to translation by the
nonzero 2-torsion point on its curve. -/
theorem iso_lift (P : State) (pt : valid P) :
    ∃ R : State, valid R ∧ (iso R=P ∨ iso R=tors P) := by
  obtain ⟨i,x⟩ := P
  rcases class_of_valid pt with ⟨q,hq⟩|⟨q,hq⟩
  · obtain ⟨R,hR,e⟩ := lift_square pt hq
    exact ⟨R,hR,Or.inl e⟩
  · have q0 : q≠0 := by intro z; exact pt.1 (by simpa [z] using hq)
    have hx : ∃ q' : ℚ, (B i:ℚ)/x=q'^2 := by
      refine ⟨5/q,?_⟩
      rw [hq]
      cases i <;> change 125/(5*q^2)=(5/q)^2 <;> field_simp <;> ring
    obtain ⟨u,hu⟩ := hx
    obtain ⟨R,hR,e⟩ := lift_square (tors_preserves pt) hu
    exact ⟨R,hR,Or.inr e⟩

end BealLayers.PhiFive

namespace BealLayers.CubicSextic

/-- Finite height sets and a backward lift, up to translation, bound every
admissible forward orbit for a degree-two map. -/
theorem height_bound_of_descent {α : Type*} (f t : α → α) (S : α → Prop)
    (H : α → ℕ) (C D : ℕ)
    (finite : ∀ B : ℕ, {x : α | S x ∧ H x ≤ B}.Finite)
    (growth : ∀ x, S x → H x ^ 2 ≤ C * H (f x))
    (translate : ∀ x, S x → H (t x) ≤ D * H x)
    (preserve : ∀ x, S x → S (f x)) (invariant : ∀ x, S x → f (t x) = f x)
    (lift : ∀ x, S x → ∃ y, S y ∧ (f y = x ∨ f y = t x))
    {w : α} (hw : S w) : H w ≤ C := by
  classical
  let B := max (H w) (max C (C*D))
  let T := (finite B).toFinset
  let U := T.image f
  have memT {x} : x ∈ T ↔ S x ∧ H x ≤ B := Set.Finite.mem_toFinset _
  have incl : U ⊆ U.image f := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hs,hb⟩ := memT.mp hx
    obtain ⟨y,hy,he⟩ := lift x hs
    have hyy := growth y hy
    have yy : H y ^ 2 ≤ B^2 := by
      rcases he with he|he
      · rw [he] at hyy
        exact hyy.trans (by simpa [sq] using (Nat.mul_le_mul ((le_max_left C (C*D)).trans (le_max_right (H w) _)) hb))
      · rw [he] at hyy
        calc H y^2 ≤ C*(D*H x) := hyy.trans (Nat.mul_le_mul_left _ (translate x hs))
             _ = (C*D)*H x := (Nat.mul_assoc _ _ _).symm
             _ ≤ B*B := Nat.mul_le_mul ((le_max_right C (C*D)).trans (le_max_right (H w) _)) hb
             _ = B^2 := (sq B).symm
    have hyT : y ∈ T := memT.mpr ⟨hy,by nlinarith⟩
    refine Finset.mem_image.mpr ⟨f y,Finset.mem_image.mpr ⟨y,hyT,rfl⟩,?_⟩
    rcases he with he|he
    · rw [he]
    · rw [he,invariant x hs]
  have stable : U=U.image f := Finset.eq_of_subset_of_card_le incl Finset.card_image_le
  have fw : f w ∈ U := Finset.mem_image.mpr ⟨w,memT.mpr ⟨hw,le_max_left _ _⟩,rfl⟩
  obtain ⟨z,hz,top⟩ := Finset.exists_max_image U H ⟨_,fw⟩
  have fz : f z ∈ U := stable ▸ Finset.mem_image.mpr ⟨z,hz,rfl⟩
  obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hz
  have hzS : S z := ev ▸ preserve v (memT.mp hv).1
  have up := (growth z hzS).trans (Nat.mul_le_mul_left C (top _ fz))
  have cap : H z ≤ C := by
    by_contra! h
    nlinarith [Nat.mul_lt_mul_of_pos_right h (by omega : 0<H z)]
  have hww := (growth w hw).trans (Nat.mul_le_mul_left C ((top _ fw).trans cap))
  nlinarith

end BealLayers.CubicSextic

/-! A uniform height bound for the rational points on the two isogenous
curves. The choice of normalized 2-isogenies gives a bound of 3250. -/

namespace BealLayers.PhiFive

def pairH (a b : ℤ) := max a.natAbs b.natAbs
def H (x : ℚ) := max x.num.natAbs x.den
def numF (i : Bool) (a b : ℤ) := a^2+A i*a*b+B i*b^2
def denF (i : Bool) (a b : ℤ) := (h i)^2*a*b

private theorem cop_num_den (x : ℚ) : IsRelPrime x.num (x.den:ℤ) :=
  (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)).isRelPrime

private theorem reduced_scale {x : ℚ} {p q : ℤ} (q0 : q≠0) (hv : x=(p:ℚ)/q) :
    ∃ g : ℤ, g≠0 ∧ p=g*x.num ∧ q=g*(x.den:ℤ) := by
  have dx : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
  have eq : p*(x.den:ℤ)=x.num*q := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast q0) (by exact_mod_cast x.den_ne_zero)).mp
      (hv.symm.trans x.num_div_den.symm)
  have bd : (x.den:ℤ)∣q := (cop_num_den x).symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  obtain ⟨g,hg⟩ := bd
  refine ⟨g,?_,?_,by simpa [mul_comm] using hg⟩
  · intro z; exact q0 (by simpa [z] using hg)
  · apply mul_right_cancel₀ dx
    rw [eq,hg]; ring

private theorem pair_scale (a b g : ℤ) : pairH (g*a) (g*b)=g.natAbs*pairH a b := by
  simp [pairH,Int.natAbs_mul,Nat.mul_max_mul_left]

theorem height_le_pair {x : ℚ} {p q : ℤ} (q0 : q≠0) (hx : x=(p:ℚ)/q) :
    H x ≤ pairH p q := by
  obtain ⟨g,g0,ep,eq⟩ := reduced_scale q0 hx
  rw [ep,eq,pair_scale]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr g0)

theorem height_of_reduced {x : ℚ} {p q : ℤ} (q0 : q≠0) (cop : IsRelPrime p q) (hv : x=(p:ℚ)/q) :
    H x=pairH p q := by
  obtain ⟨g,g0,ep,eq⟩ := reduced_scale q0 hv
  have gu : IsUnit g := cop (show g∣p from ⟨_,ep⟩) (show g∣q from ⟨_,eq⟩)
  rw [ep,eq,pair_scale,Int.isUnit_iff_natAbs_eq.mp gu,one_mul]; rfl

private theorem den_common {i : Bool} {p q d : ℤ} (co : IsRelPrime p q)
    (np : d∣numF i p q) (dp : d∣denF i p q) : d∣(h i)^2*B i := by
  have dv : d∣(h i)^2*(p*q) := by simpa [denF,mul_assoc] using dp
  obtain ⟨a,b,ah,bp,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  have bd : b∣d := eq ▸ dvd_mul_left _ _
  have bB := RationalTwoDescent.common_divisor co bp (bd.trans np)
  exact eq ▸ mul_dvd_mul ah bB

private theorem arch (i : Bool) (a b : ℤ) (ap : 0≤a) (bp : 0≤b) :
    (pairH a b)^2 ≤ (if i then 1 else 26)*pairH (numF i a b) (denF i a b) := by
  have f := le_max_left |numF i a b| |denF i a b|
  have g := le_max_right |numF i a b| |denF i a b|
  have fp := (le_abs_self (numF i a b)).trans f
  have gp := (le_abs_self (denF i a b)).trans g
  have hr : (max |a| |b|)^2 ≤ (if i then 1 else 26 : ℤ)*max |numF i a b| |denF i a b| := by
    generalize max |numF i a b| |denF i a b| = M at fp gp ⊢
    rw [abs_of_nonneg ap,abs_of_nonneg bp]
    rcases le_total a b with low|high
    · rw [max_eq_right low]
      cases i <;> norm_num [numF,denF,A,B,h] at fp gp ⊢ <;>
        nlinarith only [fp,gp,sq_nonneg a,sq_nonneg b,mul_nonneg ap bp]
    · rw [max_eq_left high]
      cases i <;> norm_num [numF,denF,A,B,h] at fp gp ⊢ <;>
        nlinarith only [fp,gp,sq_nonneg a,sq_nonneg b,mul_nonneg ap bp]
  apply Int.ofNat_le.mp
  cases i <;> simpa [pairH,Int.natCast_natAbs] using hr

private theorem growth (P : State) (pt : valid P) : H P.2 ^2 ≤ 3250*H (iso P).2 := by
  obtain ⟨i,x⟩ := P
  have xp := valid_positive pt
  let p := x.num
  let q : ℤ := x.den
  have pn : 0<p := Rat.num_pos.mpr xp
  have qn : 0<q := by dsimp [q]; exact_mod_cast x.den_pos
  have cop : IsRelPrime p q := cop_num_den x
  have nn : denF i p q≠0 := by
    dsimp [denF]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by cases i <;> decide : h i≠0)) pn.ne') qn.ne'
  have val : mapX i x=(numF i p q:ℚ)/(denF i p q:ℚ) := by
    have rep : x=(p:ℚ)/q := by exact_mod_cast x.num_div_den.symm
    conv_lhs => rw [rep]
    dsimp [mapX,numF,denF]
    push_cast
    have pnq : (p:ℚ)≠0 := by exact_mod_cast pn.ne'
    have qnq : (q:ℚ)≠0 := by exact_mod_cast qn.ne'
    have hnq : (h i:ℚ)≠0 := by cases i <;> norm_num [h]
    field_simp [pnq,qnq,hnq]
  obtain ⟨g,g0,eg,eh⟩ := reduced_scale nn val
  have gd := den_common cop (show g∣numF i p q from ⟨_,eg⟩) (show g∣denF i p q from ⟨_,eh⟩)
  have gcap : g.natAbs ≤ ((h i)^2*B i).natAbs := Nat.le_of_dvd
    (by cases i <;> decide) (Int.natAbs_dvd_natAbs.mpr gd)
  have raw : pairH (numF i p q) (denF i p q)=g.natAbs*H (mapX i x) := by
    rw [eg,eh,pair_scale]; rfl
  have bound := arch i p q pn.le qn.le
  rw [raw] at bound
  change (pairH p q)^2 ≤ 3250*H (mapX i x)
  calc _ ≤ (if i then 1 else 26)*(g.natAbs*H (mapX i x)) := bound
       _ = ((if i then 1 else 26)*g.natAbs)*H (mapX i x) := (Nat.mul_assoc ..).symm
       _ ≤ _ := Nat.mul_le_mul_right _ (by cases i <;> norm_num [h,B] at gcap ⊢ <;> omega)

private theorem translate_bound (P : State) (pt : valid P) : H (tors P).2 ≤ 125*H P.2 := by
  obtain ⟨i,x⟩ := P
  have pn : x.num≠0 := (Rat.num_pos.mpr (valid_positive pt)).ne'
  have val : (B i:ℚ)/x=(((B i)*(x.den:ℤ):ℤ):ℚ)/x.num := by
    conv_lhs => rw [← x.num_div_den]
    push_cast; field_simp
  refine (height_le_pair pn val).trans ?_
  dsimp [pairH,H]
  rw [Int.natAbs_mul]
  have bc : (B i).natAbs≤125 := by cases i <;> decide
  apply max_le
  · exact Nat.mul_le_mul bc (le_max_right ..)
  · exact (le_max_left ..).trans (Nat.le_mul_of_pos_left _ (by decide : 0<125))

private theorem finite_height (n : ℕ) : {P : State | valid P ∧ H P.2≤n}.Finite := by
  let den : Set ℕ := Set.Icc 0 n
  let num : Set ℤ := Set.Icc (-(n:ℤ)) n
  have dn : den.Finite := Set.finite_Icc _ _
  have nn : num.Finite := Set.finite_Icc _ _
  apply (((Set.finite_univ (α:=Bool)).prod (nn.prod dn)).image
    (fun p : Bool × (ℤ × ℕ) => (p.1,(p.2.1:ℚ)/p.2.2))).subset
  rintro ⟨i,x⟩ ⟨_,hx⟩
  change max x.num.natAbs x.den≤n at hx
  obtain ⟨le,de⟩ := max_le_iff.mp hx
  exact ⟨(i,x.num,x.den),⟨Set.mem_univ _,⟨by change -(n:ℤ)≤x.num ∧ x.num≤n; omega,
    (show x.den∈den from ⟨Nat.zero_le _,de⟩)⟩⟩,by simp [x.num_div_den]⟩

theorem uniform_height {P : State} (pt : valid P) : H P.2≤3250 :=
  CubicSextic.height_bound_of_descent iso tors valid (fun p => H p.2) 3250 125
    finite_height growth translate_bound iso_preserves iso_tors iso_lift pt

end BealLayers.PhiFive

namespace BealLayers.PhiFive

private def F (a b : ℕ) := a^4+50*a^2*b^2+125*b^4

private theorem bounded_quartic : ∀ a b : Fin 58, 0<b.val →
    (F a.val b.val).sqrt^2≠F a.val b.val := by
  decide +kernel

/-- Poonen's elliptic quartic with its point at infinity removed. -/
theorem cyclotomic_affine_quartic_empty (q v : ℚ) :
    v^2≠q^4+50*q^2+125 := by
  intro eq
  by_cases q0 : q=0
  · rw [q0] at eq
    norm_num at eq
    have sq : IsSquare (125:ℚ) := ⟨v,by rw [←pow_two,eq]⟩
    exact (by norm_num : ¬IsSquare (125:ℕ)) (Rat.isSquare_natCast_iff.mp sq)
  have valid' : valid (true,q^2) := by
    refine ⟨pow_ne_zero 2 q0,q*v,?_⟩
    change (q*v)^2=q^2*((q^2)^2+(50:ℚ)*q^2+125)
    rw [mul_pow,eq]; ring
  have height := uniform_height valid'
  change max (q^2).num.natAbs (q^2).den≤3250 at height
  rw [Rat.num_pow,Rat.den_pow,Int.natAbs_pow] at height
  obtain ⟨ncap,dcap⟩ := max_le_iff.mp height
  have cap (u : ℕ) (h : u^2≤3250) : u<58 := by
    by_contra! h'
    have := Nat.pow_le_pow_left h' 2
    omega
  let n := q.num.natAbs
  let d := q.den
  have nd : (d:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have a2 : (n:ℚ)^2=(q.num:ℚ)^2 := by
    exact_mod_cast (show (q.num.natAbs:ℤ)^2=q.num^2 by rw [Int.natCast_natAbs,sq_abs])
  have a4 : (n:ℚ)^4=(q.num:ℚ)^4 := by linear_combination ((n:ℚ)^2+(q.num:ℚ)^2)*a2
  have base : q=(q.num:ℚ)/d := q.num_div_den.symm
  rw [base] at eq
  field_simp [nd] at eq
  have sq : IsSquare ((F n d:ℕ):ℚ) := by
    refine ⟨v*d^2,?_⟩
    unfold F
    push_cast
    rw [a2,a4]
    linear_combination -eq
  obtain ⟨w,hw⟩ := Rat.isSquare_natCast_iff.mp sq
  have hs : (F n d).sqrt^2=F n d := by rw [hw,Nat.sqrt_eq,pow_two]
  exact bounded_quartic ⟨n,cap n ncap⟩ ⟨d,cap d dcap⟩ q.den_pos hs

/-- A rational point on the homogeneous twisted fifth cyclotomic form
lies on the diagonal. See Bjorn Poonen, Acta Arithmetica 86 (1998),
p. 195, equation (5), after changing the sign of one input. -/
theorem fifth_cyclotomic_five_square {x y z : ℚ}
    (eq : x^4+x^3*y+x^2*y^2+x*y^3+y^4=5*z^2) : x=y := by
  by_contra h
  apply cyclotomic_affine_quartic_empty (5*(x+y)/(x-y)) (100*z/(x-y)^2)
  field_simp [sub_ne_zero.mpr h]
  linear_combination -2000*eq

end BealLayers.PhiFive

namespace BealLayers.FourthDifference

/-- In a primitive difference of fifth powers, a square up to a factor
of 2 cannot occur when 5 divides the difference of the bases. -/
theorem ramified_fifth_square_twopower {x y w : ℤ} {j : ℕ} (co : IsCoprime x y)
    (dv : (5:ℤ)∣x-y) (eqn : 2^j*(x^5-y^5)=w^2) : x=y := by
  obtain ⟨k,hk⟩ := dv
  have hx : x=y+5*k := by linarith
  let F := x^4+x^3*y+x^2*y^2+x*y^3+y^4
  let R := y^4+(x-y)*(2*y^3+10*k*y^2+25*k^2*y+25*k^3)
  have fr : F=5*R := by dsimp [F,R]; rw [hx]; ring
  have e : (2^j*5*(x-y))*R=w^2 := by
    rw [←eqn,show x^5-y^5=(x-y)*F by dsimp [F]; ring,fr]; ring
  have cR : IsCoprime (x-y) R := by
    obtain ⟨a,b,h⟩ := co
    have cy : IsCoprime (x-y) y := ⟨a,a+b,by linear_combination h⟩
    exact (cy.pow_right (n:=4)).add_mul_left_right _
  have c5 : IsCoprime 5 R := by rw [hk] at cR; exact cR.of_mul_left_left
  have c2 : IsCoprime 2 R := by
    apply (show Prime (2:ℤ) by norm_num).coprime_iff_not_dvd.mpr
    intro rr
    have df : (2:ℤ)∣F := fr ▸ dvd_mul_of_dvd_right rr 5
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr df
    dsimp [F] at zz; push_cast at zz
    have v := (by decide : ∀ x y : ZMod 2, x^4+x^3*y+x^2*y^2+x*y^3+y^4=0 → x=0 ∧ y=0) _ _ zz
    exact (by decide : ¬IsUnit (2:ℤ)) (co.isUnit_of_dvd'
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp v.1) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp v.2))
  obtain ⟨z,zz⟩ := Int.sq_of_isCoprime ((c2.pow_left.mul_left c5).mul_left cR).symm
    (by rw [mul_comm]; exact e)
  have fp : 0≤F := by dsimp [F]; nlinarith only [sq_nonneg (2*x^2+x*y),sq_nonneg (x*y+2*y^2),sq_nonneg (x*y)]
  have form : F=5*z^2 := by
    rcases zz with z1|z1
    · rw [fr,z1]
    · nlinarith only [fr,z1,fp,sq_nonneg z]
  exact_mod_cast (PhiFive.fifth_cyclotomic_five_square (by exact_mod_cast form :
    (x:ℚ)^4+(x:ℚ)^3*y+(x:ℚ)^2*y^2+(x:ℚ)*y^3+(y:ℚ)^4=5*(z:ℚ)^2))

theorem no_sixteen_tenth_fifth {u v w : ℕ} (vp : 0<v) (wc : w.Coprime u) :
    w^5≠u^10+16*v^10 := by
  intro e
  have mod25 := congrArg (fun n:ℕ => (n:ZMod 25)) e
  push_cast at mod25
  have h25 : ∀ u v w : ZMod 25, w^5=u^10+16*v^10 → (v.val%5)=0 := by decide +kernel
  have dv25 := h25 _ _ _ mod25
  rw [ZMod.val_natCast] at dv25
  have dv : 5∣v := by omega
  have ew : (w:ℤ)^5-(u^2:ℤ)^5=(4*(v:ℤ)^5)^2 := by
    have h : (w:ℤ)^5=(u:ℤ)^10+16*(v:ℤ)^10 := by exact_mod_cast e
    linear_combination h
  have gap : (5:ℤ)∣(w:ℤ)-(u:ℤ)^2 := by
    have z := congrArg (fun n:ℤ => (n:ZMod 5)) ew
    push_cast at z
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr dv] at z
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast
    exact (by decide : ∀ a b : ZMod 5, a^5-(b^2)^5=(4*0^5)^2 → a-b^2=0) _ _ z
  have eq := ramified_fifth_square_twopower (j:=0) wc.isCoprime.pow_right gap (by simpa using ew)
  rw [eq] at ew
  have vn : (v:ℤ)≠0 := by exact_mod_cast vp.ne'
  rw [sub_self] at ew
  exact pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero 5 vn)) ew.symm

end BealLayers.FourthDifference

namespace BealLayers.FourthDifference

private def res5 : ZMod 25 →+* ZMod 5 := ZMod.castHom (by decide : 5∣25) _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem local25 : ∀ p q r : ZMod 25, p^10+q^10=2*r^5 →
    res5 r=0 ∨ res5 (r-p*q)=0 ∨ res5 (r+p*q)=0 := by decide +kernel

theorem no_double_tenth_fifth {p q r : ℕ} (pp : 0<p) (qp : 0<q) (co : p.Coprime q) (ne : p≠q) :
    p^10+q^10≠2*r^5 := by
  intro eqn
  have rc {a b : ℕ} (cc : a.Coprime b) (e : a^10+b^10=2*r^5) : r.Coprime a := by
    by_contra no
    obtain ⟨s,hs,sr,sa⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have se : s∣a^10+b^10 := e ▸ dvd_mul_of_dvd_right (dvd_pow sr (by decide)) _
    have sb : s∣b := hs.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow sa (by decide : (10:ℕ)≠0))).mp
      (by simpa only [add_comm] using se : s∣b^10+a^10))
    exact (Nat.not_coprime_of_dvd_of_dvd hs.one_lt sa sb) cc
  have rev := (add_comm (q^10) (p^10)).trans eqn
  have cr := (rc co eqn).mul_right (rc co.symm rev)
  have ro : 0<r := by
    by_contra! h
    have rh : r=0 := by omega
    rw [rh] at eqn
    have ppow : 0<p^10 := pow_pos pp _
    simp only [zero_pow (by decide : (5:ℕ)≠0),mul_zero] at eqn
    omega
  have odd1 {a b : ℕ} (cc : a.Coprime b) (e : a^10+b^10=2*r^5) : Odd a := by
    apply Nat.not_even_iff_odd.mp
    intro ae
    have aa := even_iff_two_dvd.mp ae
    have both : 2∣a^10+b^10 := e ▸ dvd_mul_right .. 
    have bb := Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow aa (by decide : (10:ℕ)≠0))).mp
      (by simpa only [add_comm] using both : 2∣b^10+a^10))
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) aa bb) cc
  have po := odd1 co eqn
  have qo := odd1 co.symm rev
  have er : (p:ℤ)^10+(q:ℤ)^10=2*(r:ℤ)^5 := by exact_mod_cast eqn
  have cc : IsCoprime (r:ℤ) ((p:ℤ)*(q:ℤ)) := by exact_mod_cast cr.isCoprime
  have sc : IsCoprime ((p:ℤ)^2) ((q:ℤ)^2) := co.isCoprime.pow_left.pow_right
  have e := congrArg (fun n:ℤ => (n:ZMod 25)) er
  push_cast at e
  have cases25 := local25 _ _ _ e
  simp only [map_sub,map_add,map_mul,map_natCast] at cases25
  rcases cases25 with h|h|h
  · apply ramified_twice_fifth (x:=(p:ℤ)^2) (y:=(q:ℤ)^2) (w:=(r:ℤ)) sc (po.natCast.pow) (qo.natCast.pow)
      (by exact_mod_cast ((ZMod.natCast_eq_zero_iff _ _).mp h)) (by exact_mod_cast ro.ne')
    linear_combination er
  · have dv : (5:ℤ)∣(r:ℤ)-(p:ℤ)*q := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast; exact h
    have same := ramified_fifth_square_twopower (j:=1) cc dv
      (w:=(p:ℤ)^5-(q:ℤ)^5) (by linear_combination -er)
    have zs : ((p:ℤ)^5-(q:ℤ)^5)^2=0 := by rw [same] at er; linear_combination er
    have pz : (p:ℤ)^5=(q:ℤ)^5 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero zs)
    apply ne
    exact_mod_cast (Odd.pow_inj (by decide : Odd 5)).mp pz
  · have dv : (5:ℤ)∣(r:ℤ)-(-((p:ℤ)*q)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; push_cast; simpa using h
    have same := ramified_fifth_square_twopower (j:=1) cc.neg_right dv
      (w:=(p:ℤ)^5+(q:ℤ)^5) (by linear_combination -er)
    have a : (0:ℤ)<r := by exact_mod_cast ro
    have b : (0:ℤ)≤(p:ℤ)*q := by positivity
    omega

end BealLayers.FourthDifference

namespace BealLayers.FourthDifference

private theorem split_three {P Q R c : ℕ} (pq : P.Coprime Q) (pr : P.Coprime R)
    (qr : Q.Coprime R) (eq : P*Q*R=c^5) :
    ∃ u v w : ℕ, P=u^5 ∧ Q=v^5 ∧ R=w^5 := by
  have take {a b : ℕ} (co : a.Coprime b) (e : a*b=c^5) :
      ∃ z : ℕ, a=z^5 := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) e
  obtain ⟨u,hu⟩ := take (pq.mul_right pr) (by simpa [mul_assoc] using eq)
  obtain ⟨v,hv⟩ := take (pq.symm.mul_right qr) (by simpa only [←mul_assoc,mul_comm Q P] using eq)
  obtain ⟨w,hw⟩ := take (pr.mul_left qr).symm ((mul_comm ..).trans eq)
  exact ⟨u,v,w,hu,hv,hw⟩

private theorem cop_square_sum {a b R n : ℕ} (co : a.Coprime b) (eq : a^2+b^2=n*R) :
    a.Coprime R := by
  by_contra hc
  obtain ⟨p,pp,pa,pr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have pb : p∣b^2 := (Nat.dvd_add_iff_right (dvd_pow pa (by decide : (2:ℕ)≠0))).mpr
    (eq ▸ dvd_mul_of_dvd_right pr n)
  exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pa (pp.dvd_of_dvd_pow pb)) co

private theorem fifth_roots_coprime {a b : ℕ} (h : (a^5).Coprime (b^5)) : a.Coprime b := by
  rwa [Nat.coprime_pow_left_iff (by decide : 0<5),Nat.coprime_pow_right_iff (by decide : 0<5)] at h

private theorem odd_factor_of_odd {a b : ℕ} (h : a∣b) (hb : Odd b) : Odd a :=
  Nat.not_even_iff_odd.mp (fun bad => hb.not_two_dvd_nat ((even_iff_two_dvd.mp bad).trans h))

theorem odd_fifth_difference_parameters {a b c : ℕ} (bp : 0<b) (lt : b<a) (co : a.Coprime b)
    (odd : Odd c) (eq : b^4+c^5=a^4) :
    ∃ P Q R : ℕ, 0<P ∧ 0<Q ∧ 0<R ∧ P.Coprime Q ∧ P≠Q ∧ P^10+Q^10=2*R^5 := by
  let h := a-b
  let k := a+b
  let F := a^2+b^2
  have bh : a=b+h := by dsimp [h]; omega
  have hp : 0<h := Nat.sub_pos_of_lt lt
  have kp : 0<k := by dsimp [k]; omega
  have fp : 0<F := by dsimp [F]; positivity
  have prod : h*k*F=c^5 := by dsimp [k,F]; rw [bh] at eq ⊢; nlinarith only [eq]
  have oh := odd_factor_of_odd (prod ▸ ((dvd_mul_right h k).trans (dvd_mul_right _ F))) (odd.pow (n:=5))
  have hk : h.Coprime k := by
    by_contra H
    obtain ⟨p,pp,ph,pk⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
    have p2 : ¬p∣2 := by
      intro v
      have pe := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp v
      exact oh.not_two_dvd_nat (pe ▸ ph)
    have rel : h+2*b=k := by dsimp [k]; omega
    have pb := (pp.dvd_mul.mp ((Nat.dvd_add_iff_right ph).mpr (rel ▸ pk))).resolve_left p2
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt (bh ▸ dvd_add pb ph) pb) co
  have sq : h^2+k^2=2*F := by dsimp [k,F]; rw [bh]; ring
  obtain ⟨P,Q,R,eP,eQ,eR⟩ := split_three hk (cop_square_sum hk sq)
    (cop_square_sum hk.symm ((add_comm ..).trans sq)) prod
  have pos {z w : ℕ} (hw : 0<w) (e : w=z^5) : 0<z := by
    by_contra! nz; simp [Nat.eq_zero_of_le_zero nz] at e; omega
  exact ⟨P,Q,R,pos hp eP,pos kp eQ,pos fp eR,
    fifth_roots_coprime (by rwa [←eP,←eQ]),fun hq => by rw [hq,←eQ] at eP; dsimp [k] at eP; omega,
    by rw [eP,eQ,eR] at sq; simpa [←pow_mul] using sq⟩

private theorem orient_even {h k c : ℕ} (hp : 0<h) (kp : 0<k) (co : h.Coprime k)
    (ho : Odd h) (ke : Even k) (eq : 8*(h*k*(h^2+k^2))=c^5) :
    ∃ U V W : ℕ, 0<U ∧ 0<V ∧ 0<W ∧ U.Coprime V ∧ W.Coprime U ∧ W^5=U^10+16*V^10 := by
  let f := h^2+k^2
  have fo : Odd f := (ho.pow (n:=2)).add_even (ke.pow_of_ne_zero (by decide : (2:ℕ)≠0))
  have cf := cop_square_sum co (R:=f) (n:=1) (by simp [f])
  have kf := cop_square_sum co.symm (R:=f) (n:=1) (by simp [f,add_comm])
  have eight {x : ℕ} (odd : Odd x) : (8:ℕ).Coprime x :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).pow_left 3
  obtain ⟨U,T,W,eU,eT,eW⟩ := split_three (co.mul_right (eight ho).symm) cf (kf.mul_left (eight fo))
    (show h*(k*8)*f=c^5 by dsimp [f]; convert eq using 1; ring)
  have te := Nat.prime_two.dvd_of_dvd_pow (show 2∣T^5 by rw [←eT]; exact dvd_mul_of_dvd_right (by decide : 2∣8) _)
  obtain ⟨V,hV⟩ := te
  have ek : k=4*V^5 := by rw [hV,mul_pow] at eT; omega
  have uv : U.Coprime V := by
    have cv := (co.coprime_dvd_right (show V^5∣k from ek ▸ dvd_mul_left _ _))
    exact fifth_roots_coprime (eU ▸ cv)
  have wu : W.Coprime U := fifth_roots_coprime (by rw [←eW,←eU]; exact cf.symm)
  have wf : W^5=U^10+16*V^10 := by rw [←eW]; dsimp [f]; rw [eU,ek]; ring
  refine ⟨U,V,W,?_,?_,?_,uv,wu,wf⟩
  · by_contra! z; simp [Nat.eq_zero_of_le_zero z] at eU; omega
  · by_contra! z; simp [Nat.eq_zero_of_le_zero z] at ek; omega
  · have positive : 0<f := by dsimp [f]; positivity
    by_contra! z; simp [Nat.eq_zero_of_le_zero z] at eW; omega

theorem even_fifth_difference_parameters {a b c : ℕ} (bp : 0<b) (lt : b<a) (co : a.Coprime b)
    (even : Even c) (eq : b^4+c^5=a^4) :
    ∃ U V W : ℕ, 0<U ∧ 0<V ∧ 0<W ∧ U.Coprime V ∧ W.Coprime U ∧ W^5=U^10+16*V^10 := by
  have pair : Odd a ∧ Odd b := by
    have e := congrArg (fun z:ℕ => (z:ZMod 2)) eq
    push_cast at e
    have c0 := (ZMod.natCast_eq_zero_iff c 2).mpr (even_iff_two_dvd.mp even)
    have same : (a:ZMod 2)=(b:ZMod 2) := (by decide : ∀ a b c:ZMod 2, c=0 → b^4+c^5=a^4 → a=b) _ _ _ c0 e
    have n2 : ¬2∣a := by
      intro h
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) h ((ZMod.natCast_eq_zero_iff b 2).mp
        (same.symm.trans ((ZMod.natCast_eq_zero_iff a 2).mpr h)))) co
    refine ⟨Nat.not_even_iff_odd.mp (fun e => n2 (even_iff_two_dvd.mp e)),Nat.not_even_iff_odd.mp ?_⟩
    intro eb
    exact n2 ((ZMod.natCast_eq_zero_iff a 2).mp
      (same.trans ((ZMod.natCast_eq_zero_iff b 2).mpr (even_iff_two_dvd.mp eb))))
  obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := pair
  let h := (a-b)/2
  let k := (a+b)/2
  have bh : b+h=k := by dsimp [h,k]; omega
  have ak : a=h+k := by dsimp [h,k]; omega
  have hp : 0<h := by dsimp [h]; omega
  have kp : 0<k := by omega
  have cp : h.Coprime k := by
    by_contra H
    obtain ⟨p,pp,p1,p2⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
    have pb := (Nat.dvd_add_left p1).mp (bh ▸ p2)
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt (ak ▸ dvd_add p1 p2) pb) co
  have prod : 8*(h*k*(h^2+k^2))=c^5 := by
    rw [ak,←bh] at eq
    rw [←bh]; nlinarith only [eq]
  rcases Nat.even_or_odd h with he|ho
  · apply orient_even kp hp cp.symm (Nat.not_even_iff_odd.mp (by rintro ⟨u,hu⟩; obtain ⟨v,hv⟩ := he; omega)) he
    convert prod using 1; ring
  · exact orient_even hp kp cp ho (Nat.not_odd_iff_even.mp (by rintro ⟨u,hu⟩; obtain ⟨v,hv⟩ := ho; omega)) prod

end BealLayers.FourthDifference

/-! The two Selmer groups for the isogenous curves with coefficients
(20,80) and (−10,5). Each nonzero point has positive square class 1 or 5. -/

namespace BealLayers.QuarticQuintic
open RationalTwoDescent

def EC (A B : ℤ) (x : ℚ) : Prop := x ≠ 0 ∧ ∃ y : ℚ, y^2=x*(x^2+A*x+B)
def EndClass (x : ℚ) : Prop := (∃ r : ℚ, x=r^2) ∨ ∃ r : ℚ, x=5*r^2

private theorem divisor_bound {B d : ℤ} (db : d∣B) (bp : 0<B) : -B≤d ∧ d≤B := by
  have bd : 0<B.natAbs := Int.natAbs_pos.mpr bp.ne'
  have le := Nat.le_of_dvd bd (Int.natAbs_dvd_natAbs.mpr db)
  omega

set_option maxHeartbeats 1700000 in
private theorem split_eighty {d : ℤ} (db : d∣80) : ∃ k : ℤ,
    d=k^2 ∨ d=5*k^2 ∨ d= -k^2 ∨ d= -5*k^2 ∨ d=2*k^2 ∨ d= -2*k^2 ∨ d=10*k^2 ∨ d= -10*k^2 := by
  obtain ⟨lo,hi⟩ := divisor_bound db (by decide)
  interval_cases d <;> norm_num at db
  all_goals first | (refine ⟨1,?_⟩; decide) | (refine ⟨2,?_⟩; decide) | (refine ⟨4,?_⟩; decide)

private def odd16 (m : ZMod 16) : Prop := ZMod.castHom (by decide : 2∣16) (ZMod 2) m=1
private instance (m : ZMod 16) : Decidable (odd16 m) := inferInstanceAs (Decidable (_ = _))

private theorem odd16_of_odd {m : ℤ} (hm : Odd m) : odd16 m := by
  obtain ⟨u,hu⟩ := hm
  change ZMod.castHom _ (ZMod 2) (m:ZMod 16)=1
  rw [map_intCast,hu]; push_cast; rw [show (2:ZMod 2)=0 by decide]; ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
private theorem mod16_even_classes : ∀ m e z : ZMod 16, odd16 m ∨ odd16 e →
    z^2≠2*m^4+20*m^2*e^2+40*e^4 ∧ z^2≠ -2*m^4+20*m^2*e^2-40*e^4 ∧
    z^2≠10*m^4+20*m^2*e^2+8*e^4 ∧ z^2≠ -10*m^4+20*m^2*e^2-8*e^4 := by decide

private theorem even_classes_impossible {m e z : ℤ} (co : IsRelPrime m e) :
    z^2≠2*m^4+20*m^2*e^2+40*e^4 ∧ z^2≠ -2*m^4+20*m^2*e^2-40*e^4 ∧
    z^2≠10*m^4+20*m^2*e^2+8*e^4 ∧ z^2≠ -10*m^4+20*m^2*e^2-8*e^4 := by
  have prim : odd16 m ∨ odd16 e := by
    rcases Int.even_or_odd m with me|mo
    · rcases Int.even_or_odd e with ee|eo
      · exact False.elim ((by decide : ¬IsUnit (2:ℤ)) (co (even_iff_two_dvd.mp me) (even_iff_two_dvd.mp ee)))
      · exact Or.inr (odd16_of_odd eo)
    · exact Or.inl (odd16_of_odd mo)
  obtain ⟨h1,h2,h3,h4⟩ := mod16_even_classes _ _ (z:ZMod 16) prim
  refine ⟨?_,?_,?_,?_⟩ <;> intro eqn <;>
    have h := congrArg (fun a : ℤ => (a:ZMod 16)) eqn <;> push_cast at h <;>
    first | exact h1 h | exact h2 h | exact h3 h | exact h4 h

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 32000 in
private theorem mod64_neg_even : ∀ u v : ZMod 64,
    -(2*u)^4+20*(2*u)^2*(2*v+1)^2-80*(2*v+1)^4=48 ∧
    -5*(2*u)^4+20*(2*u)^2*(2*v+1)^2-16*(2*v+1)^4=48 := by decide

private theorem neg_classes_impossible {m e z : ℤ} (co : IsRelPrime m e) :
    z^2≠ -m^4+20*m^2*e^2-80*e^4 ∧ z^2≠ -5*m^4+20*m^2*e^2-16*e^4 := by
  rcases Int.even_or_odd m with me|mo
  · have eo : Odd e := (Int.even_or_odd e).resolve_left (fun ee =>
      (by decide : ¬IsUnit (2:ℤ)) (co (even_iff_two_dvd.mp me) (even_iff_two_dvd.mp ee)))
    obtain ⟨u,hu⟩ := even_iff_two_dvd.mp me
    obtain ⟨v,hv⟩ := eo
    rw [hu,hv]
    obtain ⟨h1,h2⟩ := mod64_neg_even (u:ZMod 64) (v:ZMod 64)
    have h := (by decide : ∀ a : ZMod 64, a^2≠48) (z:ZMod 64)
    constructor <;> intro eqn <;> apply h <;>
      have ee := congrArg (fun a : ℤ => (a:ZMod 64)) eqn <;> push_cast at ee <;>
      first | exact ee.trans h1 | exact ee.trans h2
  · obtain ⟨u,hu⟩ := mo
    rw [hu]
    have t : ∀ u e z : ZMod 16, z^2≠ -(2*u+1)^4+20*(2*u+1)^2*e^2-80*e^4 ∧
        z^2≠ -5*(2*u+1)^4+20*(2*u+1)^2*e^2-16*e^4 := by decide
    obtain ⟨h1,h2⟩ := t u e z
    constructor <;> intro eqn <;> have ee := congrArg (fun a : ℤ => (a:ZMod 16)) eqn <;>
      push_cast at ee <;> first | exact h1 ee | exact h2 ee

theorem first_square_classes {x : ℚ} (pt : EC 20 80 x) : EndClass x := by
  obtain ⟨x0,y,hy⟩ := pt
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (80:ℤ)≠0) hy
  obtain ⟨k,hh⟩ := split_eighty db
  have kill (v c : ℤ) (fac : v*c=80) (hd : d=v*k^2)
      (localTest : ∀ {m e z : ℤ}, IsRelPrime m e → z^2≠v*m^4+20*m^2*e^2+c*e^4) : False := by
    have vx : x=v*((k:ℚ)*r)^2 := by rw [hr,hd]; push_cast; ring
    obtain ⟨m,e,z,co,eqn⟩ := primitive_quartic x0 hy fac vx
    exact localTest co eqn
  rcases hh with h|h|h|h|h|h|h|h
  · left; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · right; exact ⟨(k:ℚ)*r,by rw [hr,h]; push_cast; ring⟩
  · exact (kill (-1) (-80) (by decide) (by rw [h]; ring) (fun co => by simpa [sub_eq_add_neg] using (neg_classes_impossible co).1)).elim
  · exact (kill (-5) (-16) (by decide) h (fun co => by simpa [sub_eq_add_neg] using (neg_classes_impossible co).2)).elim
  · exact (kill 2 40 (by decide) h (fun co => (even_classes_impossible co).1)).elim
  · exact (kill (-2) (-40) (by decide) h (fun co => by simpa [sub_eq_add_neg] using (even_classes_impossible co).2.1)).elim
  · exact (kill 10 8 (by decide) h (fun co => (even_classes_impossible co).2.2.1)).elim
  · exact (kill (-10) (-8) (by decide) h (fun co => by simpa [sub_eq_add_neg] using (even_classes_impossible co).2.2.2)).elim

theorem second_square_classes {x : ℚ} (pt : EC (-10) 5 x) : EndClass x := by
  obtain ⟨x0,y,hy⟩ := pt
  have xp : 0<x := by
    by_contra! h
    have hh : x<0 := lt_of_le_of_ne h x0
    have quad : 0<x^2+(-10:ℤ)*x+5 := by push_cast; nlinarith [sq_nonneg x]
    have ng := mul_neg_of_neg_of_pos hh quad
    norm_num at hy ng; nlinarith [sq_nonneg y]
  obtain ⟨d,db,r,hr⟩ := divisor_square_class x0 (by decide : (5:ℤ)≠0) hy
  have dp : 0<d := by
    by_contra! nn
    have n : (d:ℚ)≤0 := by exact_mod_cast nn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg n (sq_nonneg r)]
  obtain ⟨_,hi⟩ := divisor_bound db (by decide)
  have dd : d=1 ∨ d=5 := by
    interval_cases d <;> first | decide | norm_num at db
  rcases dd with rfl|rfl
  · exact Or.inl ⟨r,by simpa using hr⟩
  · exact Or.inr ⟨r,by simpa using hr⟩

theorem positive_of_classes {x : ℚ} (x0 : x≠0) (cls : EndClass x) : 0<x := by
  rcases cls with ⟨r,h⟩|⟨r,h⟩ <;> exact lt_of_le_of_ne (by rw [h]; positivity) (Ne.symm x0)

end BealLayers.QuarticQuintic

/-! The two rational 2-isogenies e↔e′, with the second curve rescaled
by 2 to keep both the numerator and height of a reduced point small. -/

namespace BealLayers.QuarticQuintic

def A : Bool → ℤ | true => 20 | false => -10
def B : Bool → ℤ | true => 80 | false => 5
def h : Bool → ℤ | true => 2 | false => 1

abbrev State := Bool × ℚ
def valid (P : State) := EC (A P.1) (B P.1) P.2
def mapX (i : Bool) (x : ℚ) := (x^2+A i*x+B i)/((h i:ℚ)^2*x)
def iso (P : State) : State := (!P.1,mapX P.1 P.2)
def tors (P : State) : State := (P.1,(B P.1:ℚ)/P.2)

theorem b_pos (i : Bool) : (0:ℚ)<B i := by cases i <;> norm_num [A,B,h]
private theorem h_pos (i : Bool) : (0:ℚ)<h i := by cases i <;> norm_num [A,B,h]
private theorem coeff_a (i : Bool) : (A (!i):ℚ)= -2*A i/(h i:ℚ)^2 := by cases i <;> norm_num [A,B,h]
private theorem coeff_b (i : Bool) : (B (!i):ℚ)=((A i:ℚ)^2-4*B i)/(h i:ℚ)^4 := by cases i <;> norm_num [A,B,h]
private theorem coeff_disc (i : Bool) : (A i:ℚ)^2-4*B i=80 := by cases i <;> norm_num [A,B,h]

theorem class_of_valid {i : Bool} {x : ℚ} (pt : valid (i,x)) : EndClass x := by
  cases i
  · exact second_square_classes pt
  · exact first_square_classes pt

theorem valid_positive {i : Bool} {x : ℚ} (pt : valid (i,x)) : 0<x :=
  positive_of_classes pt.1 (class_of_valid pt)

private theorem quad_nonzero (i : Bool) (x : ℚ) : x^2+A i*x+B i≠0 := by
  intro z
  have hs : IsSquare (80:ℚ) := ⟨2*x+A i,by linear_combination -4*z-coeff_disc i⟩
  exact (by norm_num : ¬IsSquare (80:ℕ)) ((Rat.isSquare_natCast_iff (n:=80)).mp hs)

theorem iso_preserves (P : State) (pt : valid P) : valid (iso P) := by
  obtain ⟨i,x⟩ := P
  obtain ⟨x0,y,hy⟩ := pt
  have h0 := (h_pos i).ne'
  refine ⟨div_ne_zero (quad_nonzero i x) (mul_ne_zero (pow_ne_zero 2 h0) x0),
    (x^2-B i)*y/((h i:ℚ)^3*x^2),?_⟩
  change _=mapX i x*((mapX i x)^2+A (!i)*mapX i x+B (!i))
  rw [coeff_a,coeff_b]
  simp only [mapX,div_pow,mul_pow]
  rw [hy]
  field_simp [h0,x0]; ring

theorem tors_preserves {i : Bool} {x : ℚ} (pt : valid (i,x)) : valid (tors (i,x)) := by
  obtain ⟨x0,y,hy⟩ := pt
  refine ⟨div_ne_zero (b_pos i).ne' x0,B i*y/x^2,?_⟩
  change _=(B i/x)*((B i/x)^2+A i*(B i/x)+B i)
  simp only [div_pow,mul_pow]; rw [hy]
  field_simp [x0]; ring

theorem iso_tors (P : State) (pt : valid P) : iso (tors P)=iso P := by
  obtain ⟨i,x⟩ := P
  have x0 : x≠0 := pt.1
  have b0 := (b_pos i).ne'
  have h0 := (h_pos i).ne'
  change (!i,mapX i (B i/x))=(!i,mapX i x)
  congr 1
  dsimp [mapX]; field_simp [x0,b0,h0]; ring

private theorem lift_square {i : Bool} {x q : ℚ} (pt : valid (i,x)) (sq : x=q^2) :
    ∃ R : State, valid R ∧ iso R=(i,x) := by
  obtain ⟨x0,y,hy⟩ := pt
  have q0 : q≠0 := by intro e; exact x0 (by simpa [e] using sq)
  let j := !i
  have ji : (!j)=i := by simp [j]
  have ha : (A i:ℚ)= -2*A j/(h j:ℚ)^2 := ji ▸ coeff_a j
  have hb : (B i:ℚ)=((A j:ℚ)^2-4*B j)/(h j:ℚ)^4 := ji ▸ coeff_b j
  have h0 := (h_pos j).ne'
  let d := (h j:ℚ)^2*y/q
  have dsq : d^2=((h j:ℚ)^2*x-A j)^2-4*B j := by
    dsimp [d]; rw [div_pow,mul_pow,hy,ha,hb,←sq]
    field_simp [h0,x0]; ring
  let r := ((h j:ℚ)^2*x-A j+d)/2
  have rq : r^2+((A j:ℚ)-(h j:ℚ)^2*x)*r+B j=0 := by
    dsimp [r]; linear_combination dsq/4
  have r0 : r≠0 := by intro z; rw [z] at rq; exact (b_pos j).ne' (by simpa using rq)
  refine ⟨(j,r),⟨r0,(h j:ℚ)*q*r,?_⟩,?_⟩
  · change _=r*(r^2+A j*r+B j)
    rw [mul_pow,mul_pow,←sq]; linear_combination -r*rq
  · change (!j,mapX j r)=(i,x)
    rw [ji]; congr 1
    dsimp [mapX]
    field_simp [r0,h0]
    linear_combination rq

/-- Every point has an isogeny predecessor, up to translation by the
nonzero 2-torsion point on its curve. -/
theorem iso_lift (P : State) (pt : valid P) :
    ∃ R : State, valid R ∧ (iso R=P ∨ iso R=tors P) := by
  obtain ⟨i,x⟩ := P
  rcases class_of_valid pt with ⟨q,hq⟩|⟨q,hq⟩
  · obtain ⟨R,hR,e⟩ := lift_square pt hq
    exact ⟨R,hR,Or.inl e⟩
  · have q0 : q≠0 := by intro z; exact pt.1 (by simpa [z] using hq)
    have hx : ∃ q' : ℚ, (B i:ℚ)/x=q'^2 := by
      cases i
      · refine ⟨1/q,?_⟩; rw [hq]; change 5/(5*q^2)=(1/q)^2; field_simp
      · refine ⟨4/q,?_⟩; rw [hq]; change 80/(5*q^2)=(4/q)^2; field_simp; ring
    obtain ⟨u,hu⟩ := hx
    obtain ⟨R,hR,e⟩ := lift_square (tors_preserves pt) hu
    exact ⟨R,hR,Or.inr e⟩

end BealLayers.QuarticQuintic

/-! A uniform height bound for the rational points on the two isogenous
curves. The choice of normalized 2-isogenies gives a bound of 320. -/

namespace BealLayers.QuarticQuintic

def pairH (a b : ℤ) := max a.natAbs b.natAbs
def H (x : ℚ) := max x.num.natAbs x.den
def numF (i : Bool) (a b : ℤ) := a^2+A i*a*b+B i*b^2
def denF (i : Bool) (a b : ℤ) := (h i)^2*a*b

private theorem cop_num_den (x : ℚ) : IsRelPrime x.num (x.den:ℤ) :=
  (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)).isRelPrime

private theorem reduced_scale {x : ℚ} {p q : ℤ} (q0 : q≠0) (hv : x=(p:ℚ)/q) :
    ∃ g : ℤ, g≠0 ∧ p=g*x.num ∧ q=g*(x.den:ℤ) := by
  have dx : (x.den:ℤ)≠0 := by exact_mod_cast x.den_ne_zero
  have eq : p*(x.den:ℤ)=x.num*q := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast q0) (by exact_mod_cast x.den_ne_zero)).mp
      (hv.symm.trans x.num_div_den.symm)
  have bd : (x.den:ℤ)∣q := (cop_num_den x).symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  obtain ⟨g,hg⟩ := bd
  refine ⟨g,?_,?_,by simpa [mul_comm] using hg⟩
  · intro z; exact q0 (by simpa [z] using hg)
  · apply mul_right_cancel₀ dx
    rw [eq,hg]; ring

private theorem pair_scale (a b g : ℤ) : pairH (g*a) (g*b)=g.natAbs*pairH a b := by
  simp [pairH,Int.natAbs_mul,Nat.mul_max_mul_left]

theorem height_le_pair {x : ℚ} {p q : ℤ} (q0 : q≠0) (hx : x=(p:ℚ)/q) :
    H x ≤ pairH p q := by
  obtain ⟨g,g0,ep,eq⟩ := reduced_scale q0 hx
  rw [ep,eq,pair_scale]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr g0)

theorem height_of_reduced {x : ℚ} {p q : ℤ} (q0 : q≠0) (cop : IsRelPrime p q) (hv : x=(p:ℚ)/q) :
    H x=pairH p q := by
  obtain ⟨g,g0,ep,eq⟩ := reduced_scale q0 hv
  have gu : IsUnit g := cop (show g∣p from ⟨_,ep⟩) (show g∣q from ⟨_,eq⟩)
  rw [ep,eq,pair_scale,Int.isUnit_iff_natAbs_eq.mp gu,one_mul]; rfl

private theorem den_common {i : Bool} {p q d : ℤ} (co : IsRelPrime p q)
    (np : d∣numF i p q) (dp : d∣denF i p q) : d∣(h i)^2*B i := by
  have dv : d∣(h i)^2*(p*q) := by simpa [denF,mul_assoc] using dp
  obtain ⟨a,b,ah,bp,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  have bd : b∣d := eq ▸ dvd_mul_left _ _
  have bB := RationalTwoDescent.common_divisor co bp (bd.trans np)
  exact eq ▸ mul_dvd_mul ah bB

private theorem arch (i : Bool) (a b : ℤ) (ap : 0≤a) (bp : 0≤b) :
    (pairH a b)^2 ≤ (if i then 1 else 11)*pairH (numF i a b) (denF i a b) := by
  have f := le_max_left |numF i a b| |denF i a b|
  have g := le_max_right |numF i a b| |denF i a b|
  have fp := (le_abs_self (numF i a b)).trans f
  have gp := (le_abs_self (denF i a b)).trans g
  have hr : (max |a| |b|)^2 ≤ (if i then 1 else 11 : ℤ)*max |numF i a b| |denF i a b| := by
    generalize max |numF i a b| |denF i a b| = M at fp gp ⊢
    rw [abs_of_nonneg ap,abs_of_nonneg bp]
    rcases le_total a b with low|high
    · rw [max_eq_right low]
      cases i <;> norm_num [numF,denF,A,B,h] at fp gp ⊢ <;>
        nlinarith only [fp,gp,sq_nonneg a,sq_nonneg b,mul_nonneg ap bp]
    · rw [max_eq_left high]
      cases i <;> norm_num [numF,denF,A,B,h] at fp gp ⊢ <;>
        nlinarith only [fp,gp,sq_nonneg a,sq_nonneg b,mul_nonneg ap bp]
  apply Int.ofNat_le.mp
  cases i <;> simpa [pairH,Int.natCast_natAbs] using hr

private theorem growth (P : State) (pt : valid P) : H P.2 ^2 ≤ 320*H (iso P).2 := by
  obtain ⟨i,x⟩ := P
  have xp := valid_positive pt
  let p := x.num
  let q : ℤ := x.den
  have pn : 0<p := Rat.num_pos.mpr xp
  have qn : 0<q := by dsimp [q]; exact_mod_cast x.den_pos
  have cop : IsRelPrime p q := cop_num_den x
  have nn : denF i p q≠0 := by
    dsimp [denF]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by cases i <;> decide : h i≠0)) pn.ne') qn.ne'
  have val : mapX i x=(numF i p q:ℚ)/(denF i p q:ℚ) := by
    have rep : x=(p:ℚ)/q := by exact_mod_cast x.num_div_den.symm
    conv_lhs => rw [rep]
    dsimp [mapX,numF,denF]
    push_cast
    have pnq : (p:ℚ)≠0 := by exact_mod_cast pn.ne'
    have qnq : (q:ℚ)≠0 := by exact_mod_cast qn.ne'
    have hnq : (h i:ℚ)≠0 := by cases i <;> norm_num [h]
    field_simp [pnq,qnq,hnq]
  obtain ⟨g,g0,eg,eh⟩ := reduced_scale nn val
  have gd := den_common cop (show g∣numF i p q from ⟨_,eg⟩) (show g∣denF i p q from ⟨_,eh⟩)
  have gcap : g.natAbs ≤ ((h i)^2*B i).natAbs := Nat.le_of_dvd
    (by cases i <;> decide) (Int.natAbs_dvd_natAbs.mpr gd)
  have raw : pairH (numF i p q) (denF i p q)=g.natAbs*H (mapX i x) := by
    rw [eg,eh,pair_scale]; rfl
  have bound := arch i p q pn.le qn.le
  rw [raw] at bound
  change (pairH p q)^2 ≤ 320*H (mapX i x)
  calc _ ≤ (if i then 1 else 11)*(g.natAbs*H (mapX i x)) := bound
       _ = ((if i then 1 else 11)*g.natAbs)*H (mapX i x) := (Nat.mul_assoc ..).symm
       _ ≤ _ := Nat.mul_le_mul_right _ (by cases i <;> norm_num [h,B] at gcap ⊢ <;> omega)

private theorem translate_bound (P : State) (pt : valid P) : H (tors P).2 ≤ 80*H P.2 := by
  obtain ⟨i,x⟩ := P
  have pn : x.num≠0 := (Rat.num_pos.mpr (valid_positive pt)).ne'
  have val : (B i:ℚ)/x=(((B i)*(x.den:ℤ):ℤ):ℚ)/x.num := by
    conv_lhs => rw [← x.num_div_den]
    push_cast; field_simp
  refine (height_le_pair pn val).trans ?_
  dsimp [pairH,H]
  rw [Int.natAbs_mul]
  have bc : (B i).natAbs≤80 := by cases i <;> decide
  apply max_le
  · exact Nat.mul_le_mul bc (le_max_right ..)
  · exact (le_max_left ..).trans (Nat.le_mul_of_pos_left _ (by decide : 0<80))

private theorem finite_height (n : ℕ) : {P : State | valid P ∧ H P.2≤n}.Finite := by
  let den : Set ℕ := Set.Icc 0 n
  let num : Set ℤ := Set.Icc (-(n:ℤ)) n
  have dn : den.Finite := Set.finite_Icc _ _
  have nn : num.Finite := Set.finite_Icc _ _
  apply (((Set.finite_univ (α:=Bool)).prod (nn.prod dn)).image
    (fun p : Bool × (ℤ × ℕ) => (p.1,(p.2.1:ℚ)/p.2.2))).subset
  rintro ⟨i,x⟩ ⟨_,hx⟩
  change max x.num.natAbs x.den≤n at hx
  obtain ⟨le,de⟩ := max_le_iff.mp hx
  exact ⟨(i,x.num,x.den),⟨Set.mem_univ _,⟨by change -(n:ℤ)≤x.num ∧ x.num≤n; omega,
    (show x.den∈den from ⟨Nat.zero_le _,de⟩)⟩⟩,by simp [x.num_div_den]⟩

theorem uniform_height {P : State} (pt : valid P) : H P.2≤320 :=
  CubicSextic.height_bound_of_descent iso tors valid (fun p => H p.2) 320 80
    finite_height growth translate_bound iso_preserves iso_tors iso_lift pt

end BealLayers.QuarticQuintic

/-! Primitive two-square layers with odd perfect-power norm are
actual odd powers in the Gaussian integers. -/

namespace BealLayers.GaussianPowers

private def I : GaussianInt := ⟨0,1⟩

private theorem unit_fourth {u : GaussianInt} (hu : IsUnit u) : u^4=1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ)≤0) u).mpr hu
  rcases u with ⟨r,s⟩
  change r*r-(-1)*s*s=1 at hn
  have ⟨rl,rh⟩ : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg s]
  have ⟨sl,sh⟩ : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith [sq_nonneg r]
  interval_cases r <;> interval_cases s <;> first | decide | norm_num at hn

/-- For every odd exponent, both coordinates of the marked primitive
point are the coordinates of one and the same Gaussian power. -/
theorem extract_odd_power {a b c n : ℕ} (co : a.Coprime b) (oc : Odd c) (on : Odd n)
    (eqn : a^2+b^2=c^n) : ∃ w : GaussianInt, w^n=(⟨(a:ℤ),(b:ℤ)⟩:GaussianInt) := by
  let G : GaussianInt := ⟨a,b⟩
  have su : G+star G=2*(a:GaussianInt) := by ext <;> simp [G] <;> ring
  have df : (G-star G)*(-I)=2*(b:GaussianInt) := by ext <;> simp [G,I] <;> ring
  have norm : G*star G=(c:GaussianInt)^n := by
    rw [← Nat.cast_pow,← eqn]
    ext <;> simp [G,pow_two] <;> ring
  have cp : IsRelPrime G (star G) := by
    intro d d1 d2
    have da : d∣2*(a:GaussianInt) := su ▸ dvd_add d1 d2
    have db : d∣2*(b:GaussianInt) := df ▸ dvd_mul_of_dvd_left (dvd_sub d1 d2) _
    obtain ⟨U,V,bez⟩ : IsCoprime (a:GaussianInt) b := co.cast
    have dd : d∣2 := by
      convert dvd_add (dvd_mul_of_dvd_right da U) (dvd_mul_of_dvd_right db V) using 1
      linear_combination -2*bez
    have d3 : d∣(c:GaussianInt)^n := norm ▸ dvd_mul_of_dvd_left d1 _
    have cpo : (2:ℕ).Coprime c := Nat.prime_two.coprime_iff_not_dvd.mpr oc.not_two_dvd_nat
    exact (show IsCoprime (2:GaussianInt) ((c:GaussianInt)^n) from
      (show IsCoprime (2:GaussianInt) c from cpo.cast).pow_right).isUnit_of_dvd' dd d3
  letI := UniqueFactorizationMonoid.toGCDMonoid GaussianInt
  obtain ⟨r,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cp) norm
  obtain ⟨j,nj⟩ := on
  have nn : n*n=4*(j^2+j)+1 := by rw [nj]; ring
  refine ⟨r*(u:GaussianInt)^n,?_⟩
  rw [mul_pow,←pow_mul,nn,pow_add,pow_mul,unit_fourth u.isUnit,one_pow,pow_one,one_mul,hu]

end BealLayers.GaussianPowers

namespace BealLayers.QuarticQuintic

private def quinticFactor (s t : ℤ) := s^4-10*s^2*t^2+5*t^4

private theorem factor_coprime {s t : ℤ} (co : IsCoprime s t) (s5 : ¬5∣s) : IsCoprime s (quinticFactor s t) := by
  have c5 : IsCoprime s 5 := Int.isCoprime_iff_nat_coprime.mpr (Nat.Coprime.symm
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (fun h => s5 (Int.natAbs_dvd_natAbs.mp h))))
  have base : IsCoprime s (5*t^4) := c5.mul_right co.pow_right
  rw [show quinticFactor s t=5*t^4+s*(s^3-10*s*t^2) by dsimp [quinticFactor]; ring]
  exact base.add_mul_left_right _

private theorem even_coeff_forces_five {s t y : ℤ} (co : IsCoprime s t) (so : Odd s) (te : Even t)
    (eqn : y^2=t*quinticFactor t s) : 5∣t := by
  by_contra no
  have cop := factor_coprime co.symm no
  obtain ⟨v,vv⟩ := Int.sq_of_isCoprime cop.symm (by simpa only [mul_comm] using eqn.symm)
  obtain ⟨r,hr⟩ := so
  obtain ⟨k,hk⟩ := even_iff_two_dvd.mp te
  have loc : ∀ r k : ZMod 8, (2*k)^4-10*(2*k)^2*(2*r+1)^2+5*(2*r+1)^4=5 := by decide
  have ex : ∀ v : ZMod 8, (5:ZMod 8)≠v^2 ∧ (5:ZMod 8)≠ -v^2 := by decide
  rcases vv with vv|vv <;> dsimp [quinticFactor] at vv <;> rw [hr,hk] at vv <;>
    have ht := congrArg (fun n : ℤ => (n:ZMod 8)) vv <;> push_cast at ht <;> rw [loc] at ht
  · exact (ex v).1 ht
  · exact (ex v).2 ht

private theorem ordered_quintic_cover {x y s t : ℤ} (xn : x≠0) (yn : y≠0) (co : IsCoprime s t)
    (so : Odd s) (te : Even t) (es : x^2=s*quinticFactor s t) (et : y^2=t*quinticFactor t s) :
    ∃ m n v : ℤ, m≠0 ∧ n≠0 ∧ IsCoprime m n ∧ Odd m ∧ Even n ∧ 5∣n ∧
      v^2=m^4-10*m^2*n^2+5*n^4 := by
  have five := even_coeff_forces_five co so te et
  have s5 : ¬5∣s := fun h => (by decide : ¬IsUnit (5:ℤ)) (co.isUnit_of_dvd' h five)
  have cop := factor_coprime co s5
  obtain ⟨v,vv⟩ := Int.sq_of_isCoprime cop.symm (by simpa only [mul_comm] using es.symm)
  have s0 : s≠0 := by rintro rfl; simp_all
  have t0 : t≠0 := by rintro rfl; simp_all
  refine ⟨s,t,v,s0,t0,co,so,te,five,?_⟩
  rcases vv with vv|vv
  · exact vv.symm
  · obtain ⟨r,hr⟩ := so
    obtain ⟨k,hk⟩ := even_iff_two_dvd.mp te
    dsimp [quinticFactor] at vv
    rw [hr,hk] at vv
    have ee := congrArg (fun n : ℤ => (n:ZMod 8)) vv
    push_cast at ee
    rw [(by decide : ∀ r k : ZMod 8, (2*r+1)^4-10*(2*r+1)^2*(2*k)^2+5*(2*k)^4=1)] at ee
    exact False.elim ((by decide : ∀ z : ZMod 8, (1:ZMod 8)≠ -z^2) _ ee)

theorem fifth_power_quartic_cover {a b c : ℕ} (ap : 0<a) (bp : 0<b) (co : a.Coprime b)
    (eqn : a^4+b^4=c^5) : ∃ m n v : ℤ, m≠0 ∧ n≠0 ∧ IsCoprime m n ∧ Odd m ∧ Even n ∧ 5∣n ∧
      v^2=m^4-10*m^2*n^2+5*n^4 := by
  have oc : Odd c := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    have elim {a b : ℕ} (o : Odd a) (eq : a^4+b^4=c^5) : False := by
      obtain ⟨u,hu⟩ := o
      have zz := congrArg (fun n:ℕ => (n:ZMod 4)) eq
      rw [hu,hk] at zz; push_cast at zz
      exact (by decide : ∀ u b k : ZMod 4, (2*u+1)^4+b^4≠(k+k)^5) _ _ _ zz
    have ae := (Nat.even_or_odd a).resolve_right (fun ao => elim ao eqn)
    have be := (Nat.even_or_odd b).resolve_right (fun bo => elim bo ((add_comm ..).trans eqn))
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (even_iff_two_dvd.mp ae) (even_iff_two_dvd.mp be)) co
  obtain ⟨w,hw⟩ := GaussianPowers.extract_odd_power (a:=a^2) (b:=b^2) (co.pow 2 2) oc
    (by decide : Odd 5) (by simpa [←pow_mul] using eqn)
  have wr := congrArg Zsqrtd.re hw
  have wi := congrArg Zsqrtd.im hw
  change (w^5).re=((a^2:ℕ):ℤ) at wr
  change (w^5).im=((b^2:ℕ):ℤ) at wi
  simp [pow_succ] at wr wi
  have ar : (a:ℤ)^2=w.re*quinticFactor w.re w.im := by dsimp [quinticFactor]; linear_combination -wr
  have br : (b:ℤ)^2=w.im*quinticFactor w.im w.re := by dsimp [quinticFactor]; linear_combination -wi
  have ic : IsCoprime ((a:ℤ)^2) ((b:ℤ)^2) := co.isCoprime.pow_left.pow_right
  rw [ar,br] at ic
  have st := ic.of_mul_left_left.of_mul_right_left
  have opposite : (Odd w.re ∧ Even w.im) ∨ (Odd w.im ∧ Even w.re) := by
    rcases Int.even_or_odd w.re with er|rr <;> rcases Int.even_or_odd w.im with ei|ri
    · exact False.elim ((by decide : ¬IsUnit (2:ℤ)) (st.isUnit_of_dvd' (even_iff_two_dvd.mp er) (even_iff_two_dvd.mp ei)))
    · exact Or.inr ⟨ri,er⟩
    · exact Or.inl ⟨rr,ei⟩
    · obtain ⟨r,hr⟩ := rr
      obtain ⟨s,hs⟩ := ri
      have even_of {a : ℕ} {s t : ℤ} (u v : ℤ) (su : s=2*u+1) (tv : t=2*v+1)
          (e : (a:ℤ)^2=s*quinticFactor s t) : 2∣a := by
        have ee := congrArg (fun n:ℤ => (n:ZMod 2)) e
        dsimp [quinticFactor] at ee
        rw [su,tv] at ee; push_cast at ee
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        exact (by decide : ∀ a u v : ZMod 2, a^2=(2*u+1)*((2*u+1)^4-10*(2*u+1)^2*(2*v+1)^2+5*(2*v+1)^4) → a=0) _ _ _ ee
      exact False.elim ((Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2)
        (even_of r s hr hs ar) (even_of s r hs hr br)) co)
  have a0 : (a:ℤ)≠0 := by exact_mod_cast ap.ne'
  have b0 : (b:ℤ)≠0 := by exact_mod_cast bp.ne'
  rcases opposite with ⟨so,te⟩|⟨so,te⟩
  · exact ordered_quintic_cover a0 b0 st so te ar br
  · exact ordered_quintic_cover b0 a0 st.symm so te br ar

end BealLayers.QuarticQuintic

namespace BealLayers.QuarticQuintic

private def binaryForm (a b : ℕ) : ℤ :=
  (a:ℤ)^4-10*(a:ℤ)^2*(b:ℤ)^2+5*(b:ℤ)^4

private def squareMod (n : ℕ) [NeZero n] (v : ℤ) : Prop :=
  ∃ r : ZMod n, r^2=(v:ZMod n)

private instance (n : ℕ) [NeZero n] (v : ℤ) : Decidable (squareMod n v) :=
  inferInstanceAs (Decidable (∃ r : ZMod n, r^2=(v:ZMod n)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem bounded_quartic :
    ∀ a b : Fin 18, b.val≠0 → a.val.Coprime b.val → 0≤binaryForm a.val b.val →
    squareMod 16 (binaryForm a.val b.val) → squareMod 3 (binaryForm a.val b.val) →
    squareMod 7 (binaryForm a.val b.val) → False := by decide +kernel

/-- The affine quartic has no rational points. Rational points would give
points on the degree-two isogenous pair with their x-coordinate a rational square. -/
theorem quartic_quintic_curve_empty (x y : ℚ) : y^2≠x^4-10*x^2+5 := by
  intro eqn
  have x0 : x≠0 := by
    rintro rfl
    have hs : IsSquare (5:ℚ) := ⟨y,by nlinarith⟩
    exact (by norm_num : ¬IsSquare (5:ℕ)) ((Rat.isSquare_natCast_iff (n:=5)).mp hs)
  have pt : valid (false,x^2) := by
    refine ⟨pow_ne_zero _ x0,x*y,?_⟩
    change (x*y)^2=x^2*((x^2)^2+(-10:ℚ)*x^2+5)
    linear_combination x^2*eqn
  obtain ⟨m,n,n0,co,hx⟩ := RationalTwoDescent.reduced x
  have nq : (n:ℚ)≠0 := by exact_mod_cast n0
  have hx2 : x^2=((m^2:ℤ):ℚ)/(n^2:ℤ) := by push_cast; rw [hx,div_pow]
  have ht := uniform_height pt
  change H (x^2)≤320 at ht
  rw [height_of_reduced (pow_ne_zero _ n0) co.pow_left.pow_right hx2] at ht
  change max (m^2).natAbs (n^2).natAbs≤320 at ht
  rw [Int.natAbs_pow,Int.natAbs_pow] at ht
  obtain ⟨hm,hn⟩ := max_le_iff.mp ht
  have small {a : ℕ} (ha : a^2≤320) : a<18 := by
    by_contra! no; nlinarith [Nat.pow_le_pow_left no 2]
  have hsq : (y*(n:ℚ)^2)^2=(((m^4-10*m^2*n^2+5*n^4):ℤ):ℚ) := by
    rw [hx] at eqn
    field_simp [nq] at eqn
    push_cast
    linear_combination eqn
  obtain ⟨d,ed⟩ := RationalTwoDescent.integer_square hsq
  have sign (k : ℤ) : (k.natAbs:ℤ)^2=k^2 ∧ (k.natAbs:ℤ)^4=k^4 := by
    rw [Int.natCast_natAbs]
    constructor
    · exact sq_abs k
    · rw [show (4:ℕ)=2*2 from rfl,pow_mul,pow_mul,sq_abs]
  have fb : d^2=binaryForm m.natAbs n.natAbs := by
    dsimp [binaryForm]
    rw [(sign m).1,(sign m).2,(sign n).1,(sign n).2]
    exact ed
  have lift (N : ℕ) [NeZero N] : squareMod N (binaryForm m.natAbs n.natAbs) := by
    refine ⟨d,?_⟩
    rw [←fb,Int.cast_pow]
  exact bounded_quartic ⟨_,small hm⟩ ⟨_,small hn⟩ (Int.natAbs_ne_zero.mpr n0)
    (Int.isCoprime_iff_nat_coprime.mp (isRelPrime_iff_isCoprime.mp co)) (fb ▸ sq_nonneg d)
    (lift 16) (lift 3) (lift 7)

/-- The primitive positive signature (4,4,5) of Cohen's Proposition 14.6.7. -/
theorem primitive_fourth_sum_no_fifth {a b c : ℕ} (ap : 0<a) (bp : 0<b) (co : a.Coprime b) :
    a^4+b^4≠c^5 := by
  intro eqn
  obtain ⟨m,n,v,_,n0,_,_,_,_,hv⟩ := fifth_power_quartic_cover ap bp co eqn
  apply quartic_quintic_curve_empty ((m:ℚ)/n) ((v:ℚ)/(n:ℚ)^2)
  have nq : (n:ℚ)≠0 := by exact_mod_cast n0
  have ev : (v:ℚ)^2=(m:ℚ)^4-10*(m:ℚ)^2*n^2+5*(n:ℚ)^4 := by exact_mod_cast hv
  field_simp [nq]
  linear_combination ev

theorem signed_fourth_sum_no_fifth {x y z : ℤ} (hx : x≠0) (hy : y≠0)
    (co : x.natAbs.Coprime y.natAbs) : x^4+y^4≠z^5 := by
  intro e
  have fourth (k : ℤ) : (k.natAbs:ℤ)^4=k^4 := by
    rw [Int.natCast_natAbs,show (4:ℕ)=2*2 from rfl,pow_mul,pow_mul,sq_abs]
  have zp : 0≤z := by
    by_contra! zn
    have zh : z^5<0 := Odd.pow_neg (by decide : Odd 5) zn
    nlinarith only [e,zh,show 0≤x^4 by positivity,show 0≤y^4 by positivity]
  apply primitive_fourth_sum_no_fifth (c:=z.natAbs) (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy) co
  exact_mod_cast (show (x.natAbs:ℤ)^4+(y.natAbs:ℤ)^4=(z.natAbs:ℤ)^5 by
    rw [fourth,fourth,Int.natCast_natAbs,abs_of_nonneg zp,e])

end BealLayers.QuarticQuintic

namespace BealLayers.FourthDifference

/-- The primitive positive difference of fourth powers cannot be a fifth power. -/
theorem primitive_fourth_difference_no_fifth {a b c : ℕ} (bp : 0<b) (cp : 0<c)
    (co : a.Coprime b) : b^4+c^5≠a^4 := by
  intro eqn
  have ba : b<a := by
    by_contra! h
    have bound := Nat.pow_le_pow_left h 4
    have pos := pow_pos cp 5
    omega
  rcases Nat.even_or_odd c with even|odd
  · obtain ⟨u,v,w,_,vp,_,_,wu,eq⟩ := even_fifth_difference_parameters bp ba co even eqn
    exact no_sixteen_tenth_fifth vp wu eq
  · obtain ⟨p,q,r,pp,qp,_,pq,ne,eq⟩ := odd_fifth_difference_parameters bp ba co odd eqn
    exact no_double_tenth_fifth pp qp pq ne eq

/-- Both placements of a fifth alongside two fourth powers, for signed
nonzero integers of arbitrary magnitude. -/
theorem signed_primitive_fourth_pair_fifth {x y z : ℤ} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (co : x.natAbs.Coprime y.natAbs) : x^4+y^4≠z^5 ∧ x^4-y^4≠z^5 := by
  refine ⟨QuarticQuintic.signed_fourth_sum_no_fifth hx hy co,?_⟩
  intro eqn
  have fourth (k : ℤ) : (k.natAbs:ℤ)^4=k^4 := by
    rw [Int.natCast_natAbs,show (4:ℕ)=2*2 from rfl,pow_mul,pow_mul,sq_abs]
  rw [←fourth x,←fourth y] at eqn
  have px := Int.natAbs_pos.mpr hx
  have py := Int.natAbs_pos.mpr hy
  have pz := Int.natAbs_pos.mpr hz
  have sign : z=(z.natAbs:ℤ) ∨ z= -(z.natAbs:ℤ) := by omega
  rcases sign with zp|zn
  · rw [zp] at eqn
    exact primitive_fourth_difference_no_fifth py pz co (by exact_mod_cast
      (show (y.natAbs:ℤ)^4+(z.natAbs:ℤ)^5=(x.natAbs:ℤ)^4 by linarith only [eqn]))
  · rw [zn] at eqn
    exact primitive_fourth_difference_no_fifth px pz co.symm (by exact_mod_cast
      (show (x.natAbs:ℤ)^4+(z.natAbs:ℤ)^5=(y.natAbs:ℤ)^4 by nlinarith only [eqn]))

end BealLayers.FourthDifference

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro x y z hx hy hz xy
  refine ⟨BealLayers.QuarticQuintic.primitive_fourth_sum_no_fifth hx hy xy,?_⟩
  intro eq
  have h : (y:ℤ)^4-(x:ℤ)^4=(z:ℤ)^5 := by
    have e : (x:ℤ)^4+(z:ℤ)^5=(y:ℤ)^4 := by exact_mod_cast eq
    linear_combination -e
  exact (BealLayers.FourthDifference.signed_primitive_fourth_pair_fifth
    (by exact_mod_cast hy.ne') (by exact_mod_cast hx.ne') (by exact_mod_cast hz.ne')
    (by simpa using xy.symm)).2 h
