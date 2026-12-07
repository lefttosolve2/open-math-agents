import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Tactic

/-!
# Proof of R2.H3.R1.H3.R1.H3.R1.H1: Complete Mordell `X^2 + Y^3 = 1 -> |Y| <= 2` and Semistable `(2,3,7)` Frey Curve

Proves `OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1.H1` completely from scratch with
zero `sorry`:
1. Builds the Euclidean domain `ℤ[ω]` (`Eis`) and proves Euler's theorem
   `X ^ 3 + Y ^ 3 ≠ 2 * Z ^ 3` (`IsCoprime X Y`, `X ≠ ±Y`) by infinite descent on `|Z|`.
2. Deduces the complete Mordell curve classification `X ^ 2 + Y ^ 3 = 1 → Y.natAbs ≤ 2`.
3. Constructs Poonen-Schaefer-Stoll's semistable Frey-Hellegouarch elliptic curve
   `E : Y² = X³ + 3 Y X + 2 X` over `WeierstrassCurve ℤ` with `E.c₄ = -144 * Y`,
   `E.Δ = -1728 * Z ^ 7 ≠ 0`, semistability at every prime `l >= 5`, `7 ∣ v_l(E.Δ)`, and
   `Even Z → Odd X ∧ Odd Y ∧ Y % 8 = 7`.
-/

namespace OMA.Proof_R2_H3_R1_H3_R1_H3_R1_H1

private structure Eis where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace Eis

private lemma mk_ext {x y : Eis} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private def zero : Eis := ⟨0, 0⟩
private def one : Eis := ⟨1, 0⟩
private def neg (x : Eis) : Eis := ⟨-x.re, -x.im⟩
private def add (x y : Eis) : Eis := ⟨x.re + y.re, x.im + y.im⟩
private def sub (x y : Eis) : Eis := ⟨x.re - y.re, x.im - y.im⟩
private def mul (x y : Eis) : Eis :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩
private def conj (x : Eis) : Eis := ⟨x.re - x.im, -x.im⟩
private def norm (x : Eis) : ℤ := x.re ^ 2 - x.re * x.im + x.im ^ 2

private instance : Zero Eis := ⟨zero⟩
private instance : One Eis := ⟨one⟩
private instance : Neg Eis := ⟨neg⟩
private instance : Add Eis := ⟨add⟩
private instance : Sub Eis := ⟨sub⟩
private instance : Mul Eis := ⟨mul⟩

private lemma zero_re₀ : (0 : Eis).re = 0 := rfl
private lemma zero_im₀ : (0 : Eis).im = 0 := rfl
private lemma one_re₀ : (1 : Eis).re = 1 := rfl
private lemma one_im₀ : (1 : Eis).im = 0 := rfl
private lemma neg_re₀ (x : Eis) : (-x).re = -x.re := rfl
private lemma neg_im₀ (x : Eis) : (-x).im = -x.im := rfl
private lemma add_re₀ (x y : Eis) : (x + y).re = x.re + y.re := rfl
private lemma add_im₀ (x y : Eis) : (x + y).im = x.im + y.im := rfl
private lemma sub_re₀ (x y : Eis) : (x - y).re = x.re - y.re := rfl
private lemma sub_im₀ (x y : Eis) : (x - y).im = x.im - y.im := rfl
private lemma mul_re₀ (x y : Eis) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma mul_im₀ (x y : Eis) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

private instance : CommRing Eis where
  add_assoc a b c := by apply mk_ext <;> simp only [add_re₀, add_im₀] <;> ring
  zero_add a := by apply mk_ext <;> simp only [add_re₀, add_im₀, zero_re₀, zero_im₀, zero_add]
  add_zero a := by apply mk_ext <;> simp only [add_re₀, add_im₀, zero_re₀, zero_im₀, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply mk_ext <;> simp only [add_re₀, add_im₀, neg_re₀, neg_im₀, zero_re₀, zero_im₀, neg_add_cancel]
  add_comm a b := by apply mk_ext <;> simp only [add_re₀, add_im₀] <;> ring
  mul_assoc a b c := by apply mk_ext <;> simp only [mul_re₀, mul_im₀] <;> ring
  one_mul a := by apply mk_ext <;> simp only [mul_re₀, mul_im₀, one_re₀, one_im₀] <;> ring
  mul_one a := by apply mk_ext <;> simp only [mul_re₀, mul_im₀, one_re₀, one_im₀] <;> ring
  left_distrib a b c := by apply mk_ext <;> simp only [add_re₀, add_im₀, mul_re₀, mul_im₀] <;> ring
  right_distrib a b c := by apply mk_ext <;> simp only [add_re₀, add_im₀, mul_re₀, mul_im₀] <;> ring
  zero_mul a := by apply mk_ext <;> simp only [mul_re₀, mul_im₀, zero_re₀, zero_im₀] <;> ring
  mul_zero a := by apply mk_ext <;> simp only [mul_re₀, mul_im₀, zero_re₀, zero_im₀] <;> ring
  mul_comm a b := by apply mk_ext <;> simp only [mul_re₀, mul_im₀] <;> ring
  sub_eq_add_neg a b := by apply mk_ext <;> simp only [sub_re₀, sub_im₀, add_re₀, add_im₀, neg_re₀, neg_im₀, sub_eq_add_neg]

@[simp] private lemma zero_re : (0 : Eis).re = 0 := rfl
@[simp] private lemma zero_im : (0 : Eis).im = 0 := rfl
@[simp] private lemma one_re : (1 : Eis).re = 1 := rfl
@[simp] private lemma one_im : (1 : Eis).im = 0 := rfl
@[simp] private lemma neg_re (x : Eis) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : Eis) : (-x).im = -x.im := rfl
@[simp] private lemma add_re (x y : Eis) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im (x y : Eis) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma sub_re (x y : Eis) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : Eis) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : Eis) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma mul_im (x y : Eis) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

@[simp] private lemma natCast_re (n : ℕ) : (n : Eis).re = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] private lemma natCast_im (n : ℕ) : (n : Eis).im = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.cast_succ, ih]

@[simp] private lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Eis).re = (OfNat.ofNat n : ℤ) := by
  rw [← Nat.cast_ofNat (R := Eis), natCast_re]; simp

@[simp] private lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : Eis).im = 0 := by
  rw [← Nat.cast_ofNat (R := Eis), natCast_im]

@[simp] private lemma intCast_re (n : ℤ) : (n : Eis).re = n := by
  cases n with
  | ofNat k => exact natCast_re k
  | negSucc k => rw [Int.cast_negSucc, Int.negSucc_eq]; simp

@[simp] private lemma intCast_im (n : ℤ) : (n : Eis).im = 0 := by
  cases n with
  | ofNat k => exact natCast_im k
  | negSucc k => rw [Int.cast_negSucc]; simp

private lemma norm_nonneg (x : Eis) : 0 ≤ x.norm := by
  have h : 4 * x.norm = (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 := by dsimp [norm]; ring
  nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]

private lemma norm_eq_zero_iff (x : Eis) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 0 := by dsimp [norm] at h; linarith
    have him : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
    have hre : x.re = 0 := by rw [him] at h4; nlinarith
    apply mk_ext <;> simp [hre, him]
  · rintro rfl; rfl

private lemma norm_mul (x y : Eis) : (x * y).norm = x.norm * y.norm := by
  change (x.re * y.re - x.im * y.im) ^ 2 -
      (x.re * y.re - x.im * y.im) * (x.re * y.im + x.im * y.re - x.im * y.im) +
      (x.re * y.im + x.im * y.re - x.im * y.im) ^ 2 =
    (x.re ^ 2 - x.re * x.im + x.im ^ 2) * (y.re ^ 2 - y.re * y.im + y.im ^ 2)
  ring
private lemma mul_conj (x : Eis) : x * x.conj = (x.norm : Eis) := by
  apply mk_ext <;> simp only [conj, norm, mul_re, mul_im, intCast_re, intCast_im] <;> ring
private lemma norm_conj (x : Eis) : x.conj.norm = x.norm := by dsimp [norm, conj]; ring
private lemma norm_intCast (n : ℤ) : (n : Eis).norm = n ^ 2 := by
  dsimp [norm]; simp only [intCast_re, intCast_im]; ring

private instance : Nontrivial Eis :=
  ⟨⟨0, 1, by intro h; have := congrArg Eis.re h; simp at this⟩⟩

private instance : NoZeroDivisors Eis where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hn : a.norm * b.norm = 0 := by
      rw [← norm_mul, h, (norm_eq_zero_iff 0).mpr rfl]
    rcases mul_eq_zero.mp hn with ha0 | hb0
    · exact Or.inl ((norm_eq_zero_iff a).mp ha0)
    · exact Or.inr ((norm_eq_zero_iff b).mp hb0)

private lemma rounded_square (a : ℤ) (m : ℕ) (hm : 0 < m) :
    4 * (a - (m : ℤ) * a.bdiv m) ^ 2 ≤ (m : ℤ) ^ 2 := by
  rw [← Int.bmod_eq_self_sub_mul_bdiv]
  have lo := Int.le_bmod (x := a) hm
  have hi := Int.bmod_le (x := a) hm
  have h1 : 0 ≤ (m : ℤ) - 2 * a.bmod m := by omega
  have h2 : 0 ≤ (m : ℤ) + 2 * a.bmod m := by omega
  nlinarith only [mul_nonneg h1 h2]

private lemma exists_div (x y : Eis) (hy : y ≠ 0) : ∃ q : Eis, (x - y * q).norm < y.norm := by
  let m := y.norm.natAbs
  have hp : 0 < y.norm := lt_of_le_of_ne (norm_nonneg y) (Ne.symm <| mt (norm_eq_zero_iff y).mp hy)
  have hm : (m : ℤ) = y.norm := Int.natAbs_of_nonneg (norm_nonneg y)
  have hmp : 0 < m := by omega
  let e := x * y.conj
  let q : Eis := ⟨e.re.bdiv m, e.im.bdiv m⟩
  refine ⟨q, ?_⟩
  have hf : (x - y * q) * y.conj = e - (y.norm : Eis) * q := by
    dsimp only [e]; rw [sub_mul, mul_assoc, mul_comm q y.conj, ← mul_assoc, mul_conj]
  have h := congrArg Eis.norm hf
  rw [norm_mul, norm_conj] at h
  set r1 := e.re - y.norm * e.re.bdiv m
  set r2 := e.im - y.norm * e.im.bdiv m
  have rb : 4 * r1 ^ 2 ≤ y.norm ^ 2 := by simpa [r1, hm] using rounded_square e.re m hmp
  have ib : 4 * r2 ^ 2 ≤ y.norm ^ 2 := by simpa [r2, hm] using rounded_square e.im m hmp
  have h' : (e - (y.norm : Eis) * q).norm = r1 ^ 2 - r1 * r2 + r2 ^ 2 := by
    dsimp only [norm, r1, r2, q]; simp only [sub_re, sub_im, mul_re, mul_im, intCast_re, intCast_im]; ring
  rw [h'] at h
  have hbd : 4 * (r1 ^ 2 - r1 * r2 + r2 ^ 2) ≤ 3 * y.norm ^ 2 := by
    have htri : -2 * r1 * r2 ≤ r1 ^ 2 + r2 ^ 2 := by nlinarith [sq_nonneg (r1 + r2)]
    nlinarith
  apply (mul_lt_mul_iff_of_pos_right hp).mp
  nlinarith [sq_pos_of_pos hp]

private noncomputable instance : EuclideanDomain Eis := by
  let q (x y : Eis) := if h : y = 0 then 0 else (exists_div x y h).choose
  exact {
    quotient := q
    quotient_zero := fun _ => dif_pos rfl
    remainder := fun x y => x - y * q x y
    quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure fun x : Eis => x.norm.natAbs).wf
    remainder_lt := by
      intro x y hy
      have h := (exists_div x y hy).choose_spec
      simp only [q, dif_neg hy]
      apply Int.ofNat_lt.mp
      simpa only [Int.natAbs_of_nonneg (norm_nonneg _)] using h
    mul_left_not_lt := by
      intro x y hy
      rw [norm_mul, Int.natAbs_mul]
      have hz : 0 < y.norm.natAbs := Nat.pos_of_ne_zero fun h =>
        hy ((norm_eq_zero_iff y).mp (Int.natAbs_eq_zero.mp h))
      exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left x.norm.natAbs hz) }

private lemma unit_classification {u : Eis} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩ := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have h1 : u.norm * v.norm = 1 := by rw [← norm_mul, hv]; simp [norm]
  have hun : u.norm = 1 := Int.eq_one_of_mul_eq_one_right (norm_nonneg u) h1
  have h4 : (2 * u.re - u.im) ^ 2 + 3 * u.im ^ 2 = 4 := by dsimp [norm] at hun; linarith
  have h4' : (u.re - 2 * u.im) ^ 2 + 3 * u.re ^ 2 = 4 := by dsimp [norm] at hun; linarith
  have him_lo : -1 ≤ u.im := by nlinarith [sq_nonneg (2 * u.re - u.im)]
  have him_hi : u.im ≤ 1 := by nlinarith [sq_nonneg (2 * u.re - u.im)]
  have hre_lo : -1 ≤ u.re := by nlinarith [sq_nonneg (u.re - 2 * u.im)]
  have hre_hi : u.re ≤ 1 := by nlinarith [sq_nonneg (u.re - 2 * u.im)]
  rcases u with ⟨a, b⟩
  dsimp at hun him_lo him_hi hre_lo hre_hi
  interval_cases b <;> interval_cases a
  all_goals first
    | (exfalso; norm_num [norm] at hun; done)
    | (left; apply mk_ext <;> simp; done)
    | (right; left; apply mk_ext <;> simp; done)
    | (right; right; left; rfl)
    | (right; right; right; left; rfl)
    | (right; right; right; right; left; rfl)
    | (right; right; right; right; right; rfl)

private lemma cube_expand (a b : ℤ) :
    (⟨a, b⟩ : Eis) ^ 3 = ⟨a ^ 3 - 3 * a * b ^ 2 + b ^ 3, 3 * a * b * (a - b)⟩ := by
  rw [pow_succ, pow_two]; apply mk_ext <;> simp <;> ring

private lemma cube_mod2_re_im (w : Eis) (h2 : ¬ (2 : ℤ) ∣ w.re ∨ ¬ (2 : ℤ) ∣ w.im) :
    (w ^ 3).re % 2 = 1 ∧ (w ^ 3).im % 2 = 0 := by
  rcases w with ⟨a, b⟩
  rw [cube_expand]; dsimp
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · exfalso; rcases h2 with h | h <;> exact h (Int.dvd_of_emod_eq_zero (by assumption))
  · obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero ha
    have hb' : ∃ m, b = 2 * m + 1 := ⟨b / 2, by omega⟩
    obtain ⟨m, rfl⟩ := hb'
    have hre : (2 * k) ^ 3 - 3 * (2 * k) * (2 * m + 1) ^ 2 + (2 * m + 1) ^ 3 =
        2 * (4 * k ^ 3 - 3 * k * (2 * m + 1) ^ 2 + 4 * m ^ 3 + 6 * m ^ 2 + 3 * m) + 1 := by ring
    have him : 3 * (2 * k) * (2 * m + 1) * (2 * k - (2 * m + 1)) =
        2 * (3 * k * (2 * m + 1) * (2 * k - (2 * m + 1))) := by ring
    rw [hre, him]; constructor <;> omega
  · obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero hb
    have ha' : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    obtain ⟨k, rfl⟩ := ha'
    have hre : (2 * k + 1) ^ 3 - 3 * (2 * k + 1) * (2 * m) ^ 2 + (2 * m) ^ 3 =
        2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k - 6 * (2 * k + 1) * m ^ 2 + 4 * m ^ 3) + 1 := by ring
    have him : 3 * (2 * k + 1) * (2 * m) * (2 * k + 1 - 2 * m) =
        2 * (3 * (2 * k + 1) * m * (2 * k + 1 - 2 * m)) := by ring
    rw [hre, him]; constructor <;> omega
  · have ha' : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
    have hb' : ∃ m, b = 2 * m + 1 := ⟨b / 2, by omega⟩
    obtain ⟨k, rfl⟩ := ha'; obtain ⟨m, rfl⟩ := hb'
    have hre : (2 * k + 1) ^ 3 - 3 * (2 * k + 1) * (2 * m + 1) ^ 2 + (2 * m + 1) ^ 3 =
        2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k + 4 * m ^ 3 + 6 * m ^ 2 + 3 * m -
          3 * k * (2 * m + 1) ^ 2 - 6 * m ^ 2 - 6 * m - 1) + 1 := by ring
    have him : 3 * (2 * k + 1) * (2 * m + 1) * (2 * k + 1 - (2 * m + 1)) =
        2 * (3 * (2 * k + 1) * (2 * m + 1) * (k - m)) := by ring
    rw [hre, him]; constructor <;> omega

lemma euler_factor {p q r : ℤ} (hcop : IsCoprime p q) (hpar : (p + q) % 2 = 1)
    (h3p : ¬ (3 : ℤ) ∣ p) (heq : p ^ 2 + 3 * q ^ 2 = r ^ 3) :
    ∃ a b : ℤ, IsCoprime a b ∧ 2 * q = 3 * a * b * (a - b) ∧
      2 * p = (a + b) * (2 * a - b) * (a - 2 * b) := by
  let _ := IsBezout.toGCDDomain Eis
  let z : Eis := ⟨p + q, 2 * q⟩
  have hznorm : z.norm = r ^ 3 := by dsimp [z, norm]; linear_combination heq
  have hprod : z * z.conj = (r : Eis) ^ 3 := by rw [mul_conj, hznorm, Int.cast_pow]
  have hr_cop6 : IsCoprime (r ^ 3) (36 : ℤ) := by
    have hr_odd : (r ^ 3) % 2 = 1 := by
      rw [← heq]
      have h1 : p ^ 2 + 3 * q ^ 2 = (p + q) ^ 2 + 2 * (q * (q - p)) := by ring
      rw [h1]
      have hsq : (p + q) ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hpar]; norm_num
      have h2q : (2 * (q * (q - p))) % 2 = 0 := by omega
      rw [Int.add_emod, hsq, h2q]; norm_num
    have hr_not3 : ¬ (3 : ℤ) ∣ r ^ 3 := by
      intro h3; rw [← heq] at h3
      have h3p2 : (3 : ℤ) ∣ p ^ 2 := by
        have := dvd_sub h3 (⟨q ^ 2, by ring⟩ : (3 : ℤ) ∣ 3 * q ^ 2); simpa using this
      exact h3p (Int.prime_three.dvd_of_dvd_pow h3p2)
    have hcop2 : IsCoprime (r ^ 3) (2 : ℤ) := ⟨1, -(r ^ 3 / 2), by omega⟩
    have hcop3 : IsCoprime (r ^ 3) (3 : ℤ) := (Int.prime_three.coprime_iff_not_dvd.mpr hr_not3).symm
    have h36 : (36 : ℤ) = 2 ^ 2 * 3 ^ 2 := by norm_num
    rw [h36]; exact (hcop2.pow_right).mul_right (hcop3.pow_right)
  have hrel : IsRelPrime z z.conj := by
    intro d dz dc
    have hsum : z + z.conj = ((2 * p : ℤ) : Eis) := by
      apply mk_ext <;> simp only [z, conj, add_re, add_im, intCast_re, intCast_im] <;> ring
    have hdiff : (z - z.conj) * (⟨1, 2⟩ : Eis) = ((-6 * q : ℤ) : Eis) := by
      apply mk_ext <;> simp only [z, conj, sub_re, sub_im, mul_re, mul_im, intCast_re, intCast_im] <;> ring
    have hd2p : d ∣ ((2 * p : ℤ) : Eis) := hsum ▸ dvd_add dz dc
    have hd6q : d ∣ ((-6 * q : ℤ) : Eis) := hdiff ▸ (dvd_sub dz dc).trans (dvd_mul_right _ _)
    have hd6p : d ∣ ((6 * p : ℤ) : Eis) := by
      have : ((6 * p : ℤ) : Eis) = ((3 : ℤ) : Eis) * ((2 * p : ℤ) : Eis) := by
        apply mk_ext <;> simp only [mul_re, mul_im, intCast_re, intCast_im] <;> ring
      rw [this]; exact dvd_mul_of_dvd_right hd2p _
    obtain ⟨u, v, huv⟩ := hcop
    have hd6 : d ∣ ((6 : ℤ) : Eis) := by
      have hid : ((6 : ℤ) : Eis) = (u : Eis) * ((6 * p : ℤ) : Eis) - (v : Eis) * ((-6 * q : ℤ) : Eis) := by
        apply mk_ext <;> simp only [sub_re, sub_im, mul_re, mul_im, intCast_re, intCast_im]
        · linear_combination -6 * huv
        · ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hd6p _) (dvd_mul_of_dvd_right hd6q _)
    have hdn_r3 : d.norm ∣ r ^ 3 := by
      obtain ⟨k, hk⟩ := dz; exact ⟨k.norm, by rw [← hznorm, hk, norm_mul]⟩
    have hdn_36 : d.norm ∣ 36 := by
      obtain ⟨k, hk⟩ := hd6
      have hnm := congrArg Eis.norm hk; rw [norm_mul, norm_intCast] at hnm
      exact ⟨k.norm, by linarith⟩
    have hdn_unit : IsUnit d.norm := hr_cop6.isUnit_of_dvd' hdn_r3 hdn_36
    have hdn1 : d.norm = 1 := by
      have h0 := norm_nonneg d
      rcases Int.isUnit_iff.mp hdn_unit with h1 | hm1
      · exact h1
      · omega
    exact isUnit_iff_exists_inv.mpr ⟨d.conj, by rw [mul_conj, hdn1]; rfl⟩
  obtain ⟨w₀, e, he⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hrel) hprod
  have hw₀_not2 : ¬ (2 : ℤ) ∣ w₀.re ∨ ¬ (2 : ℤ) ∣ w₀.im := by
    by_contra h; push Not at h
    obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := h
    have hw2 : w₀ = ((2 : ℤ) : Eis) * ⟨k, m⟩ := by
      apply mk_ext <;> simp only [mul_re, mul_im, intCast_re, intCast_im, hk, hm] <;> ring
    have hz2 : ((2 : ℤ) : Eis) ∣ z := by
      rw [← he, hw2, mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self ((2 : ℤ) : Eis) (by norm_num)) _) _
    obtain ⟨t, ht⟩ := hz2
    have hre := congrArg Eis.re ht
    simp only [z, mul_re, intCast_re, intCast_im] at hre
    omega
  obtain ⟨hre1, him0⟩ := cube_mod2_re_im w₀ hw₀_not2
  have hex : ∃ w : Eis, w ^ 3 = z := by
    rcases unit_classification e.isUnit with h | h | h | h | h | h
    · exact ⟨w₀, by rw [← he, h, mul_one]⟩
    · exact ⟨-w₀, by rw [← he, h]; ring⟩
    · exfalso; have him := congrArg Eis.im he; rw [h] at him; simp [z] at him; omega
    · exfalso; have him := congrArg Eis.im he; rw [h] at him; simp [z] at him; omega
    · exfalso; have him := congrArg Eis.im he; rw [h] at him; simp [z] at him; omega
    · exfalso; have him := congrArg Eis.im he; rw [h] at him; simp [z] at him; omega
  obtain ⟨⟨a, b⟩, hab⟩ := hex
  rw [cube_expand] at hab
  have hre_eq : a ^ 3 - 3 * a * b ^ 2 + b ^ 3 = p + q := congrArg Eis.re hab
  have him_eq : 3 * a * b * (a - b) = 2 * q := congrArg Eis.im hab
  have h2p : 2 * p = (a + b) * (2 * a - b) * (a - 2 * b) := by linear_combination -2 * hre_eq + him_eq
  have hab_cop : IsCoprime a b := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨rfl, rfl⟩; simp at hre_eq; omega
    · intro l hl hla hlb
      have hl3_2q : l ^ 3 ∣ 2 * q := by
        rw [← him_eq]; obtain ⟨a', rfl⟩ := hla; obtain ⟨b', rfl⟩ := hlb
        exact ⟨3 * a' * b' * (a' - b'), by ring⟩
      have hl3_2p : l ^ 3 ∣ 2 * p := by
        rw [h2p]; obtain ⟨a', rfl⟩ := hla; obtain ⟨b', rfl⟩ := hlb
        exact ⟨(a' + b') * (2 * a' - b') * (a' - 2 * b'), by ring⟩
      have hl_2p : l ∣ 2 * p := (dvd_pow_self l (by norm_num)).trans hl3_2p
      have hl_2q : l ∣ 2 * q := (dvd_pow_self l (by norm_num)).trans hl3_2q
      obtain ⟨u, v, huv⟩ := hcop
      have hl_2 : l ∣ (2 : ℤ) := by
        have : (2 : ℤ) = u * (2 * p) + v * (2 * q) := by linear_combination -2 * huv
        rw [this]; exact dvd_add (dvd_mul_of_dvd_right hl_2p u) (dvd_mul_of_dvd_right hl_2q v)
      have hassoc := (hl.dvd_prime_iff_associated Int.prime_two).mp hl_2
      have hassoc3 : Associated (l ^ 3) ((2 : ℤ) ^ 3) := by
        obtain ⟨u', hu'⟩ := hassoc
        exact ⟨u' ^ 3, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu']⟩
      have h8_sum : (8 : ℤ) ∣ 2 * (p + q) := by
        have h23 : (2 : ℤ) ^ 3 ∣ 2 * (p + q) := by
          have : 2 * (p + q) = 2 * p + 2 * q := by ring
          rw [this]
          exact dvd_add (hassoc3.dvd_iff_dvd_left.mp hl3_2p)
            (hassoc3.dvd_iff_dvd_left.mp hl3_2q)
        simpa using h23
      obtain ⟨k, hk⟩ := h8_sum; omega
  exact ⟨a, b, hab_cop, him_eq.symm, h2p⟩

end Eis

private lemma three_factor_descent {u f1 f2 f3 : ℤ}
    (hsum : f1 + f2 = f3) (hprod : f1 * f2 * f3 = 2 * u ^ 3)
    (hf1 : f1 ≠ 0) (hf2 : f2 ≠ 0) (hf3 : f3 ≠ 0)
    (hne1 : f1 ≠ f2) (hne2 : f1 ≠ -f3) (hne3 : f2 ≠ -f3)
    (hcop12 : IsCoprime f1 f2) :
    ∃ X1 Y1 Z1 : ℤ, IsCoprime X1 Y1 ∧ X1 ≠ Y1 ∧ X1 ≠ -Y1 ∧
      X1 ^ 3 + Y1 ^ 3 = 2 * Z1 ^ 3 ∧ Z1.natAbs ^ 3 ∣ u.natAbs ^ 3 := by
  have hodd3 : Odd 3 := by decide
  have hcop13 : IsCoprime f1 f3 := by
    obtain ⟨x, y, hxy⟩ := hcop12
    exact ⟨x - y, y, by linear_combination hxy - y * hsum⟩
  have hcop23 : IsCoprime f2 f3 := by
    obtain ⟨x, y, hxy⟩ := hcop12
    exact ⟨y - x, x, by linear_combination hxy - x * hsum⟩
  have h2_prod : (2 : ℤ) ∣ f1 * f2 * f3 := ⟨u ^ 3, hprod⟩
  have hdiv_case : ∀ {u' A B C : ℤ}, A + B = 2 * C → A * B * C = u' ^ 3 →
      A ≠ 0 → B ≠ 0 → C ≠ 0 → A ≠ B → A ≠ -B →
      IsCoprime A B → IsCoprime A C → IsCoprime B C →
      ∃ X1 Y1 Z1 : ℤ, IsCoprime X1 Y1 ∧ X1 ≠ Y1 ∧ X1 ≠ -Y1 ∧
        X1 ^ 3 + Y1 ^ 3 = 2 * Z1 ^ 3 ∧ Z1.natAbs ^ 3 ∣ u'.natAbs ^ 3 := by
    intro u' A B C hAB hABC _ _ _ hne_eq hne_neg hABc hACc hBCc
    have hcopAB_C : IsCoprime (A * B) C := hACc.mul_left hBCc
    obtain ⟨w, hw⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcopAB_C hodd3 hABC
    obtain ⟨Z1, hZ1⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcopAB_C hodd3 hABC
    obtain ⟨X1, hX1⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hABc hodd3 hw
    obtain ⟨Y1, hY1⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hABc hodd3 hw
    have hXY_cop : IsCoprime X1 Y1 := by
      rw [hX1, hY1] at hABc
      exact (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp hABc)
    have hZ1_dvd : Z1.natAbs ^ 3 ∣ u'.natAbs ^ 3 := by
      have h1 : Z1 ^ 3 ∣ u' ^ 3 := ⟨A * B, by rw [← hZ1]; linear_combination hABC.symm⟩
      simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
    exact ⟨X1, Y1, Z1, hXY_cop, fun h => hne_eq (by rw [hX1, hY1, h]),
      fun h => hne_neg (by rw [hX1, hY1, h]; ring),
      by linear_combination hAB - hX1 - hY1 + 2 * hZ1, hZ1_dvd⟩
  rcases Int.prime_two.dvd_or_dvd h2_prod with h2_12 | h2_3
  · rcases Int.prime_two.dvd_or_dvd h2_12 with ⟨c1, hc1⟩ | ⟨c2, hc2⟩
    · have hc1_ne : c1 ≠ 0 := fun h => hf1 (by rw [hc1, h]; simp)
      have ⟨X1, Y1, Z1, h1, h2, h3, h4, h5⟩ := hdiv_case (u' := -u) (A := f3) (B := -f2) (C := c1)
        (by linear_combination -hsum + hc1)
        (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by linear_combination -hprod + f2 * f3 * hc1))
        hf3 (neg_ne_zero.mpr hf2) hc1_ne (fun h => hne3 (by linarith)) (fun h => hf1 (by linarith))
        hcop23.symm.neg_right (hc1 ▸ hcop13.symm).of_mul_right_right (hc1 ▸ hcop12.symm).neg_left.of_mul_right_right
      exact ⟨X1, Y1, Z1, h1, h2, h3, h4, by simpa [Int.natAbs_neg] using h5⟩
    · have hc2_ne : c2 ≠ 0 := fun h => hf2 (by rw [hc2, h]; simp)
      have ⟨X1, Y1, Z1, h1, h2, h3, h4, h5⟩ := hdiv_case (u' := -u) (A := f3) (B := -f1) (C := c2)
        (by linear_combination -hsum + hc2)
        (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by linear_combination -hprod + f1 * f3 * hc2))
        hf3 (neg_ne_zero.mpr hf1) hc2_ne (fun h => hne2 (by linarith)) (fun h => hf2 (by linarith))
        hcop13.symm.neg_right (hc2 ▸ hcop23.symm).of_mul_right_right (hc2 ▸ hcop12).neg_left.of_mul_right_right
      exact ⟨X1, Y1, Z1, h1, h2, h3, h4, by simpa [Int.natAbs_neg] using h5⟩
  · obtain ⟨c3, hc3⟩ := h2_3
    have hc3_ne : c3 ≠ 0 := fun h => hf3 (by rw [hc3, h]; simp)
    exact hdiv_case (u' := u) (A := f1) (B := f2) (C := c3)
      (by linear_combination hsum + hc3)
      (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by linear_combination hprod - f1 * f2 * hc3))
      hf1 hf2 hc3_ne hne1 (fun h => hf3 (by linarith))
      hcop12 (hc3 ▸ hcop13).of_mul_right_right (hc3 ▸ hcop23).of_mul_right_right

private lemma euler_two_cubes :
    ∀ X Y Z : ℤ, IsCoprime X Y → X ≠ Y → X ≠ -Y → X ^ 3 + Y ^ 3 ≠ 2 * Z ^ 3 := by
  suffices hmain : ∀ n : ℕ, ∀ X Y Z : ℤ, Z.natAbs = n →
      IsCoprime X Y → X ≠ Y → X ≠ -Y → X ^ 3 + Y ^ 3 ≠ 2 * Z ^ 3 by
    intro X Y Z; exact hmain Z.natAbs X Y Z rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X Y Z hZn hcop hne1 hne2 heq
    have hXY_odd : X % 2 = 1 ∧ Y % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one X with hX | hX <;>
        rcases Int.emod_two_eq_zero_or_one Y with hY | hY
      · exfalso
        exact Int.prime_two.not_isUnit (hcop.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hX) (Int.dvd_of_emod_eq_zero hY))
      · exfalso
        have h1 : (X ^ 3 + Y ^ 3) % 2 = 1 := by
          have hX3 : X ^ 3 % 2 = 0 := Int.emod_eq_zero_of_dvd (dvd_pow (Int.dvd_of_emod_eq_zero hX) (by norm_num))
          have hY3 : Y ^ 3 % 2 = 1 := by
            obtain ⟨k, hk⟩ : ∃ k, Y = 2 * k + 1 := ⟨Y / 2, by omega⟩
            have : Y ^ 3 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k) + 1 := by rw [hk]; ring
            rw [this]; omega
          rw [Int.add_emod, hX3, hY3]; norm_num
        rw [heq] at h1; omega
      · exfalso
        have h1 : (X ^ 3 + Y ^ 3) % 2 = 1 := by
          have hX3 : X ^ 3 % 2 = 1 := by
            obtain ⟨k, hk⟩ : ∃ k, X = 2 * k + 1 := ⟨X / 2, by omega⟩
            have : X ^ 3 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k) + 1 := by rw [hk]; ring
            rw [this]; omega
          have hY3 : Y ^ 3 % 2 = 0 := Int.emod_eq_zero_of_dvd (dvd_pow (Int.dvd_of_emod_eq_zero hY) (by norm_num))
          rw [Int.add_emod, hX3, hY3]; norm_num
        rw [heq] at h1; omega
      · exact ⟨hX, hY⟩
    let p : ℤ := (X + Y) / 2
    let q : ℤ := (X - Y) / 2
    have hX_eq : X = p + q := by dsimp [p, q]; omega
    have hY_eq : Y = p - q := by dsimp [p, q]; omega
    have hp0 : p ≠ 0 := by intro h; exact hne2 (by omega)
    have hq0 : q ≠ 0 := by intro h; exact hne1 (by omega)
    have hpar_pq : (p + q) % 2 = 1 := by rw [← hX_eq]; exact hXY_odd.1
    have hcop_pq : IsCoprime p q := by
      apply isCoprime_of_prime_dvd
      · rintro ⟨h1, _⟩; exact hp0 h1
      · intro l hl hlp hlq
        exact hl.not_isUnit (hcop.isUnit_of_dvd' (hX_eq ▸ dvd_add hlp hlq) (hY_eq ▸ dvd_sub hlp hlq))
    have hfac : p * (p ^ 2 + 3 * q ^ 2) = Z ^ 3 :=
      mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) (by
        linear_combination heq - (X ^ 2 + X * (p + q) + (p + q) ^ 2) * hX_eq -
          (Y ^ 2 + Y * (p - q) + (p - q) ^ 2) * hY_eq)
    have hquad_ge3 : 3 ≤ p ^ 2 + 3 * q ^ 2 := by
      have hq2 : 1 ≤ q ^ 2 := by nlinarith [sq_pos_of_ne_zero hq0]
      nlinarith [sq_nonneg p]
    have hodd3 : Odd 3 := by decide
    have hZ_nat_gt : p.natAbs < Z.natAbs ^ 3 := by
      have h1 := congrArg Int.natAbs hfac
      rw [Int.natAbs_mul, Int.natAbs_pow] at h1
      have h3 : 3 ≤ (p ^ 2 + 3 * q ^ 2).natAbs := by omega
      have hp_pos : 0 < p.natAbs := Int.natAbs_pos.mpr hp0
      nlinarith
    by_cases h3p : (3 : ℤ) ∣ p
    · obtain ⟨p', hp'⟩ := h3p
      have hp'0 : p' ≠ 0 := fun h => hp0 (by rw [hp', h]; simp)
      have hcop_qp' : IsCoprime q p' := ((hp' ▸ hcop_pq).of_mul_left_right).symm
      have h3q : ¬ (3 : ℤ) ∣ q := fun h3q' => Int.prime_three.not_isUnit (hcop_pq.isUnit_of_dvd' ⟨p', hp'⟩ h3q')
      have hpar_qp' : (q + p') % 2 = 1 := by omega
      have hfac' : (9 * p') * (q ^ 2 + 3 * p' ^ 2) = Z ^ 3 := by
        rw [hp'] at hfac; linear_combination hfac
      have hcop9 : IsCoprime (9 * p') (q ^ 2 + 3 * p' ^ 2) := by
        apply isCoprime_of_prime_dvd
        · rintro ⟨h1, _⟩; exact hp'0 (by omega)
        · intro l hl hl1 hl2
          rcases hl.dvd_or_dvd hl1 with hl9 | hlp'
          · have hl3sq : l ∣ (3 : ℤ) ^ 2 := by simpa [show (9 : ℤ) = 3 ^ 2 by norm_num] using hl9
            have hl3 : l ∣ (3 : ℤ) := hl.dvd_of_dvd_pow hl3sq
            have hassoc := (hl.dvd_prime_iff_associated Int.prime_three).mp hl3
            have h3q2 : (3 : ℤ) ∣ q ^ 2 := by
              have := dvd_sub (hassoc.dvd_iff_dvd_left.mp hl2) (⟨p' ^ 2, by ring⟩ : (3 : ℤ) ∣ 3 * p' ^ 2); simpa using this
            exact h3q (Int.prime_three.dvd_of_dvd_pow h3q2)
          · have hlq2 : l ∣ q ^ 2 := by
              have := dvd_sub hl2 (dvd_mul_of_dvd_right (dvd_pow hlp' (n := 2) (by norm_num)) 3); simpa using this
            exact hl.not_isUnit (hcop_qp'.isUnit_of_dvd' (hl.dvd_of_dvd_pow hlq2) hlp')
      obtain ⟨u₀, hu₀⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop9 hodd3 hfac'
      obtain ⟨v₀, hv₀⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop9 hodd3 hfac'
      have h3u₀ : (3 : ℤ) ∣ u₀ := Int.prime_three.dvd_of_dvd_pow (by rw [← hu₀]; exact ⟨3 * p', by ring⟩)
      obtain ⟨u₁, rfl⟩ := h3u₀
      have hp'_eq : p' = 3 * u₁ ^ 3 :=
        mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) (by linear_combination hu₀)
      obtain ⟨a, b, hab_cop, h2p', h2q⟩ := Eis.euler_factor hcop_qp' hpar_qp' h3q hv₀
      have hprod_u : b * (a - b) * a = 2 * u₁ ^ 3 :=
        mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linear_combination -h2p' + 2 * hp'_eq)
      have ha0 : a ≠ 0 := fun h => hp'0 (by rw [h] at h2p'; linarith)
      have hb0 : b ≠ 0 := fun h => hp'0 (by rw [h] at h2p'; linarith)
      have hab0 : a - b ≠ 0 := fun h => hp'0 (by rw [h] at h2p'; linarith)
      have hne1' : b ≠ a - b := fun h => hq0 (by have : a - 2 * b = 0 := (by linarith); rw [this] at h2q; linarith)
      have hne2' : b ≠ -a := fun h => hq0 (by have : a + b = 0 := (by linarith); rw [this] at h2q; linarith)
      have hne3' : a - b ≠ -a := fun h => hq0 (by have : 2 * a - b = 0 := (by linarith); rw [this] at h2q; linarith)
      have hcop_b_ab : IsCoprime b (a - b) := by
        simpa [sub_eq_add_neg] using hab_cop.symm.add_mul_right_right (-1)
      obtain ⟨X1, Y1, Z1, hXY1, hne1_1, hne2_1, heq1, hZ1_dvd⟩ :=
        three_factor_descent (u := u₁) (f1 := b) (f2 := a - b) (f3 := a)
          (by ring) hprod_u hb0 hab0 ha0 hne1' hne2' hne3' hcop_b_ab
      have hlt : Z1.natAbs < n := by
        have hu1_le : u₁.natAbs ^ 3 ≤ p.natAbs := by
          have h1 : p.natAbs = 9 * u₁.natAbs ^ 3 := by
            rw [hp', hp'_eq]; have : 3 * (3 * u₁ ^ 3) = 9 * u₁ ^ 3 := by ring
            rw [this, Int.natAbs_mul, Int.natAbs_pow]; norm_num
          omega
        have hZ1_le : Z1.natAbs ^ 3 ≤ u₁.natAbs ^ 3 :=
          Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr (fun h => hp'0 (by rw [hp'_eq, h]; simp))) 3) hZ1_dvd
        have hlt3 : Z1.natAbs ^ 3 < n ^ 3 := by rw [← hZn]; omega
        by_contra hge; push Not at hge
        have : n ^ 3 ≤ Z1.natAbs ^ 3 := Nat.pow_le_pow_left hge 3
        omega
      exact ih Z1.natAbs hlt X1 Y1 Z1 rfl hXY1 hne1_1 hne2_1 heq1
    · have hcop_p : IsCoprime p (p ^ 2 + 3 * q ^ 2) := by
        apply isCoprime_of_prime_dvd
        · rintro ⟨h1, _⟩; exact hp0 h1
        · intro l hl hlp hl2
          have hl3q2 : l ∣ 3 * q ^ 2 := by have := dvd_sub hl2 (dvd_pow hlp (n := 2) (by norm_num)); simpa using this
          rcases hl.dvd_or_dvd hl3q2 with hl3 | hlq2
          · exact h3p (((hl.dvd_prime_iff_associated Int.prime_three).mp hl3).dvd_iff_dvd_left.mp hlp)
          · exact hl.not_isUnit (hcop_pq.isUnit_of_dvd' hlp (hl.dvd_of_dvd_pow hlq2))
      obtain ⟨u₀, hu₀⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop_p hodd3 hfac
      obtain ⟨v₀, hv₀⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop_p hodd3 hfac
      obtain ⟨a, b, hab_cop, h2q, h2p⟩ := Eis.euler_factor hcop_pq hpar_pq h3p hv₀
      have hprod_u : (a + b) * (a - 2 * b) * (2 * a - b) = 2 * u₀ ^ 3 := by linear_combination -h2p + 2 * hu₀
      have hf1 : a + b ≠ 0 := fun h => hp0 (by rw [h] at h2p; linarith)
      have hf2 : a - 2 * b ≠ 0 := fun h => hp0 (by rw [h] at h2p; linarith)
      have hf3 : 2 * a - b ≠ 0 := fun h => hp0 (by rw [h] at h2p; linarith)
      have hne1' : a + b ≠ a - 2 * b := fun h => hq0 (by have : b = 0 := (by linarith); rw [this] at h2q; linarith)
      have hne2' : a + b ≠ -(2 * a - b) := fun h => hq0 (by have : a = 0 := (by linarith); rw [this] at h2q; linarith)
      have hne3' : a - 2 * b ≠ -(2 * a - b) := fun h => hq0 (by have : a - b = 0 := (by linarith); rw [this] at h2q; linarith)
      have hcop12 : IsCoprime (a + b) (a - 2 * b) := by
        apply isCoprime_of_prime_dvd
        · rintro ⟨h1, _⟩; exact hf1 h1
        · intro l hl hl1 hl2
          have hl3b : l ∣ 3 * b := by
            have hid : 3 * b = (a + b) - (a - 2 * b) := by ring
            rw [hid]; exact dvd_sub hl1 hl2
          rcases hl.dvd_or_dvd hl3b with hl3 | hlb
          · have h3_ab : (3 : ℤ) ∣ a + b := ((hl.dvd_prime_iff_associated Int.prime_three).mp hl3).dvd_iff_dvd_left.mp hl1
            have h3_2p : (3 : ℤ) ∣ 2 * p := by rw [h2p]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3_ab _) _
            rcases Int.prime_three.dvd_or_dvd h3_2p with h32 | h3p'
            · omega
            · exact h3p h3p'
          · exact hl.not_isUnit (hab_cop.isUnit_of_dvd' (by have := dvd_sub hl1 hlb; simpa using this) hlb)
      obtain ⟨X1, Y1, Z1, hXY1, hne1_1, hne2_1, heq1, hZ1_dvd⟩ :=
        three_factor_descent (u := u₀) (f1 := a + b) (f2 := a - 2 * b) (f3 := 2 * a - b)
          (by ring) hprod_u hf1 hf2 hf3 hne1' hne2' hne3' hcop12
      have hlt : Z1.natAbs < n := by
        have hu0_eq : u₀.natAbs ^ 3 = p.natAbs := by
          have := congrArg Int.natAbs hu₀; simpa [Int.natAbs_pow] using this.symm
        have hZ1_le : Z1.natAbs ^ 3 ≤ p.natAbs := by
          rw [← hu0_eq]
          exact Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr (fun h => hp0 (by rw [hu₀, h]; simp))) 3) hZ1_dvd
        have hlt3 : Z1.natAbs ^ 3 < n ^ 3 := by rw [← hZn]; omega
        by_contra hge; push Not at hge
        have : n ^ 3 ≤ Z1.natAbs ^ 3 := Nat.pow_le_pow_left hge 3
        omega
      exact ih Z1.natAbs hlt X1 Y1 Z1 rfl hXY1 hne1_1 hne2_1 heq1

lemma mordell_one {X Y : ℤ} (heq : X ^ 2 + Y ^ 3 = 1) : Y.natAbs ≤ 2 := by
  have hodd3 : Odd 3 := by decide
  have hfac : (1 - X) * (1 + X) = Y ^ 3 := by linear_combination -heq
  rcases Int.even_or_odd X with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hcop : IsCoprime (1 - (m + m)) (1 + (m + m)) := by
      apply isCoprime_of_prime_dvd
      · rintro ⟨h1, _⟩; omega
      · intro l hl hl1 hl2
        have hl2' : l ∣ (2 : ℤ) := by
          have hid : (2 : ℤ) = (1 - (m + m)) + (1 + (m + m)) := by ring
          rw [hid]; exact dvd_add hl1 hl2
        have h2d : (2 : ℤ) ∣ 1 - (m + m) := ((hl.dvd_prime_iff_associated Int.prime_two).mp hl2').dvd_iff_dvd_left.mp hl1
        omega
    obtain ⟨u, hu⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop hodd3 hfac
    obtain ⟨v, hv⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop hodd3 hfac
    have huv : IsCoprime u v := by
      rw [hu, hv] at hcop
      exact (IsCoprime.pow_left_iff (by norm_num)).mp ((IsCoprime.pow_right_iff (by norm_num)).mp hcop)
    have hsum : u ^ 3 + v ^ 3 = 2 * (1 : ℤ) ^ 3 := by linear_combination -hu - hv
    by_cases heq1 : u = v
    · subst heq1
      have hm0 : m = 0 := by linarith
      subst hm0
      have hY3 : Y ^ 3 = 1 := by linarith
      have hY1 : Y = 1 := by nlinarith [sq_nonneg (Y - 1), sq_nonneg Y]
      rw [hY1]; decide
    · by_cases heq2 : u = -v
      · subst heq2; ring_nf at hsum; omega
      · exact (euler_two_cubes u v 1 huv heq1 heq2 hsum).elim
  · let a : ℤ := -m
    let b : ℤ := m + 1
    have hab_sum : a + b = 1 := by dsimp [a, b]; ring
    have hab_cop : IsCoprime a b := ⟨1, 1, by linear_combination hab_sum⟩
    have h4ab : 4 * a * b = Y ^ 3 := by dsimp [a, b]; linear_combination hfac
    have h2Y : (2 : ℤ) ∣ Y := Int.prime_two.dvd_of_dvd_pow (show (2 : ℤ) ∣ Y ^ 3 from ⟨2 * a * b, by linarith⟩)
    obtain ⟨y, rfl⟩ := h2Y
    have hab2y : a * b = 2 * y ^ 3 := by linarith
    have hstep : ∀ {p q : ℤ}, p + q = 1 → p * q = 2 * y ^ 3 → (2 : ℤ) ∣ p → (2 * y).natAbs ≤ 2 := by
      intro p q hpq hpq_mul ⟨p', hp'⟩
      have hmul' : p' * q = y ^ 3 := by rw [hp'] at hpq_mul; linarith
      have hcop' : IsCoprime p' q := by
        have h1 : IsCoprime (2 * p') q := ⟨1, 1, by linear_combination -hp' + hpq⟩
        exact h1.of_mul_left_right
      obtain ⟨u, hu⟩ := Int.eq_pow_of_mul_eq_pow_odd_left hcop' hodd3 hmul'
      obtain ⟨v, hv⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop' hodd3 hmul'
      have h2u_v : (1 : ℤ) ^ 3 + (-v) ^ 3 = 2 * u ^ 3 := by
        have h1 : 2 * p' + q = 1 := by linarith
        rw [hu, hv] at h1; linear_combination -h1
      by_cases hv1 : (1 : ℤ) = -v
      · have hvm1 : v = -1 := by linarith
        have hq_eq : q = -1 := by rw [hv, hvm1]; norm_num
        have hp_eq : p = 2 := by linarith
        have hy3 : y ^ 3 = -1 := by rw [hp_eq, hq_eq] at hpq_mul; linarith
        have hym1 : y = -1 := by nlinarith [sq_nonneg (y + 1), sq_nonneg y]
        rw [hym1]; decide
      · by_cases hv2 : (1 : ℤ) = -(-v)
        · have hv_eq : v = 1 := by linarith
          have hq_eq : q = 1 := by rw [hv, hv_eq]; norm_num
          have hp_eq : p = 0 := by linarith
          have hy3 : y ^ 3 = 0 := by rw [hp_eq, hq_eq] at hpq_mul; linarith
          have hy0 : y = 0 := by by_contra h; exact pow_ne_zero 3 h hy3
          rw [hy0]; decide
        · exact (euler_two_cubes 1 (-v) u isCoprime_one_left hv1 hv2 h2u_v).elim
    rcases Int.prime_two.dvd_or_dvd ⟨y ^ 3, hab2y⟩ with h2a | h2b
    · exact hstep hab_sum hab2y h2a
    · exact hstep (add_comm a b ▸ hab_sum) (mul_comm a b ▸ hab2y) h2b

private lemma not_dvd_144 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 144 := by
  intro h
  have h1 : l ∣ 2 ^ 4 * 3 ^ 2 := by simpa [show 2 ^ 4 * 3 ^ 2 = 144 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

private lemma not_dvd_1728 {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) : ¬ l ∣ 1728 := by
  intro h
  have h1 : l ∣ 2 ^ 6 * 3 ^ 3 := by simpa [show 2 ^ 6 * 3 ^ 3 = 1728 by norm_num] using h
  rcases hl.dvd_mul.mp h1 with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hl.dvd_of_dvd_pow h3); omega

private lemma int_dvd_of_prime_dvd_mul_const {l : ℕ} {c x : ℤ} (hl : l.Prime)
    (hc : ¬ l ∣ c.natAbs) (h : (l : ℤ) ∣ c * x) : (l : ℤ) ∣ x := by
  have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rcases hlZ.dvd_or_dvd h with h1 | h2
  · exfalso; exact hc (Int.natCast_dvd.mp h1)
  · exact h2

private lemma odd_sq_mod8 {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨m, rfl⟩ := hx
  have h1 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
  have hev : (2 : ℤ) ∣ m * (m + 1) := by
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hm) _
    · exact dvd_mul_of_dvd_right ⟨(m + 1) / 2, by omega⟩ _
  obtain ⟨r, hr⟩ := hev; rw [h1, hr]; omega

lemma frey_2_3_7 {X Y Z : ℤ} (hcop : X.natAbs.Coprime Y.natAbs) (hZ : Z ≠ 0)
    (heq : X ^ 2 + Y ^ 3 = Z ^ 7) :
    (Even Z → Odd X ∧ Odd Y ∧ Y % 8 = 7) ∧
    ∃ E : WeierstrassCurve ℤ, E.Δ ≠ 0 ∧ E.c₄ = -144 * Y ∧ E.Δ = -1728 * Z ^ 7 ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → (l : ℤ) ∣ E.Δ → ¬ (l : ℤ) ∣ E.c₄) ∧
      (∀ l : ℕ, l.Prime → 5 ≤ l → 7 ∣ E.Δ.natAbs.factorization l) := by
  have hXY_cop : IsCoprime X Y := by
    have h1 : IsCoprime (X.natAbs : ℤ) (Y.natAbs : ℤ) := hcop.isCoprime
    rcases Int.natAbs_eq X with hX | hX <;> rcases Int.natAbs_eq Y with hY | hY
    · rwa [← hX, ← hY] at h1
    · have := h1.neg_right; rwa [← hX, ← hY] at this
    · have := h1.neg_left; rwa [← hX, ← hY] at this
    · have := h1.neg_neg; rwa [← hX, ← hY] at this
  constructor
  · intro hZe
    have h2Z : (2 : ℤ) ∣ Z := even_iff_two_dvd.mp hZe
    have h8Z : (8 : ℤ) ∣ Z ^ 7 := by
      have : (2 : ℤ) ^ 3 ∣ Z ^ 7 := (pow_dvd_pow_of_dvd h2Z 3).trans (pow_dvd_pow Z (by norm_num))
      simpa using this
    have h8sum : (X ^ 2 + Y ^ 3) % 8 = 0 := by rw [heq]; exact Int.emod_eq_zero_of_dvd h8Z
    have hXY_odd : Odd X ∧ Odd Y := by
      rcases Int.even_or_odd X with hXe | hXo <;> rcases Int.even_or_odd Y with hYe | hYo
      · exfalso
        exact Int.prime_two.not_isUnit (hXY_cop.isUnit_of_dvd' (even_iff_two_dvd.mp hXe) (even_iff_two_dvd.mp hYe))
      · exfalso
        have hX2 : X ^ 2 % 2 = 0 := Int.emod_eq_zero_of_dvd (dvd_pow (even_iff_two_dvd.mp hXe) (by norm_num))
        have hY3 : Y ^ 3 % 2 = 1 := by
          obtain ⟨k, rfl⟩ := hYo
          have : (2 * k + 1) ^ 3 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k) + 1 := by ring
          rw [this]; omega
        omega
      · exfalso
        have hX2 : X ^ 2 % 2 = 1 := by have := odd_sq_mod8 hXo; omega
        have hY3 : Y ^ 3 % 2 = 0 := Int.emod_eq_zero_of_dvd (dvd_pow (even_iff_two_dvd.mp hYe) (by norm_num))
        omega
      · exact ⟨hXo, hYo⟩
    have hX2_8 : X ^ 2 % 8 = 1 := odd_sq_mod8 hXY_odd.1
    have hY3_8 : Y ^ 3 % 8 = Y % 8 := by
      have hY2 : Y ^ 2 % 8 = 1 := odd_sq_mod8 hXY_odd.2
      rw [pow_succ, Int.mul_emod, hY2, one_mul, Int.emod_emod]
    refine ⟨hXY_odd.1, hXY_odd.2, ?_⟩
    omega
  · let E : WeierstrassCurve ℤ :=
      { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 3 * Y, a₆ := 2 * X }
    have hc4 : E.c₄ = -144 * Y := by
      simp only [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have hΔ : E.Δ = -1728 * Z ^ 7 := by
      simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination -1728 * heq
    have hΔ0 : E.Δ ≠ 0 := by rw [hΔ]; exact mul_ne_zero (by norm_num) (pow_ne_zero 7 hZ)
    refine ⟨E, hΔ0, hc4, hΔ, ?_, ?_⟩
    · intro l hl h5 hlΔ hlc4
      have hlZ : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
      rw [hΔ] at hlΔ; rw [hc4] at hlc4
      have hlZ' : (l : ℤ) ∣ Z := hlZ.dvd_of_dvd_pow
        (int_dvd_of_prime_dvd_mul_const (c := -1728) hl (by simpa using not_dvd_1728 hl h5) hlΔ)
      have hlY : (l : ℤ) ∣ Y :=
        int_dvd_of_prime_dvd_mul_const (c := -144) hl (by simpa using not_dvd_144 hl h5) hlc4
      have hlX2 : (l : ℤ) ∣ X ^ 2 := by
        have hid : X ^ 2 = Z ^ 7 - Y ^ 3 := by linear_combination heq
        rw [hid]; exact dvd_sub (dvd_pow hlZ' (n := 7) (by norm_num)) (dvd_pow hlY (n := 3) (by norm_num))
      exact hlZ.not_isUnit (hXY_cop.isUnit_of_dvd' (hlZ.dvd_of_dvd_pow hlX2) hlY)
    · intro l hl h5
      have hnat : E.Δ.natAbs = 1728 * Z.natAbs ^ 7 := by
        rw [hΔ, Int.natAbs_mul, Int.natAbs_pow]; norm_num
      rw [hnat, Nat.factorization_mul (by norm_num) (pow_ne_zero 7 (Int.natAbs_ne_zero.mpr hZ)),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (not_dvd_1728 hl h5), zero_add,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right 7 _

end OMA.Proof_R2_H3_R1_H3_R1_H3_R1_H1

open OMA.Proof_R2_H3_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H3_R1.H1 :=
  ⟨fun h => mordell_one h, fun hcop hZ heq => frey_2_3_7 hcop hZ heq⟩
