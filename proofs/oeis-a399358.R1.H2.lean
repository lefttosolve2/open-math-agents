-- Credit: @longvvy
import OMAReductions.R_oeis_a399358_R1
import Mathlib

open scoped BigOperators

namespace A399358H2Proof

structure EInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace EInt

lemma ext {x y : EInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

def zero : EInt := ⟨0, 0⟩
def one : EInt := ⟨1, 0⟩
def omega : EInt := ⟨0, 1⟩
def add (x y : EInt) : EInt := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : EInt) : EInt := ⟨-x.re, -x.im⟩
def sub (x y : EInt) : EInt := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : EInt) : EInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩

instance : Zero EInt := ⟨zero⟩
instance : One EInt := ⟨one⟩
instance : Add EInt := ⟨add⟩
instance : Neg EInt := ⟨neg⟩
instance : Sub EInt := ⟨sub⟩
instance : Mul EInt := ⟨mul⟩

@[simp] lemma zero_re : (0 : EInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : EInt).im = 0 := rfl
@[simp] lemma one_re : (1 : EInt).re = 1 := rfl
@[simp] lemma one_im : (1 : EInt).im = 0 := rfl
@[simp] lemma omega_re : omega.re = 0 := rfl
@[simp] lemma omega_im : omega.im = 1 := rfl
@[simp] lemma add_re (x y : EInt) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : EInt) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : EInt) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : EInt) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : EInt) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : EInt) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : EInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : EInt) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

private def ofNatE (n : ℕ) : EInt := ⟨n, 0⟩
private def ofIntE (n : ℤ) : EInt := ⟨n, 0⟩

instance : NatCast EInt := ⟨ofNatE⟩
instance : IntCast EInt := ⟨ofIntE⟩

private lemma natCast_re_aux (n : ℕ) : (n : EInt).re = n := rfl
private lemma natCast_im_aux (n : ℕ) : (n : EInt).im = 0 := rfl

instance : CommRing EInt where
  add := (· + ·)
  add_assoc a b c := by apply EInt.ext <;> simp <;> ring
  zero := 0
  zero_add a := by apply EInt.ext <;> simp
  add_zero a := by apply EInt.ext <;> simp
  nsmul := nsmulRec
  neg := (-·)
  zsmul := zsmulRec
  neg_add_cancel a := by apply EInt.ext <;> simp
  add_comm a b := by apply EInt.ext <;> simp <;> ring
  sub := (· - ·)
  sub_eq_add_neg a b := by apply EInt.ext <;> simp <;> ring
  mul := (· * ·)
  mul_assoc a b c := by apply EInt.ext <;> simp <;> ring
  one := 1
  one_mul a := by apply EInt.ext <;> simp
  mul_one a := by apply EInt.ext <;> simp
  left_distrib a b c := by apply EInt.ext <;> simp <;> ring
  right_distrib a b c := by apply EInt.ext <;> simp <;> ring
  zero_mul a := by apply EInt.ext <;> simp
  mul_zero a := by apply EInt.ext <;> simp
  mul_comm a b := by apply EInt.ext <;> simp <;> ring
  natCast := ofNatE
  natCast_zero := rfl
  natCast_succ n := by apply EInt.ext <;> simp [ofNatE]
  intCast := ofIntE
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    apply EInt.ext
    · dsimp only [ofIntE, neg_re]
      rw [natCast_re_aux, Int.negSucc_eq]; push_cast; ring
    · dsimp only [ofIntE, neg_im]
      rw [natCast_im_aux, neg_zero]

@[simp] lemma natCast_re (n : ℕ) : (n : EInt).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : EInt).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : EInt).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : EInt).im = 0 := rfl

lemma omega_sq : omega ^ 2 = -1 - omega := by
  apply EInt.ext <;> simp [pow_two]

lemma omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  rw [omega_sq]; ring

lemma omega_cube : omega ^ 3 = 1 := by
  calc omega ^ 3 = omega * omega ^ 2 := by ring
    _ = omega * (-1 - omega) := by rw [omega_sq]
    _ = -(omega ^ 2 + omega) := by ring
    _ = 1 := by
      have h : omega ^ 2 + omega = -1 := by
        rw [omega_sq]; ring
      rw [h]; ring

lemma isPrimitiveRoot_omega : IsPrimitiveRoot omega 3 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨omega_cube, fun l hl => ?_⟩
  have hmod : l % 3 < 3 := Nat.mod_lt l (by decide)
  have hpow : omega ^ (l % 3) = 1 := by
    have hd := Nat.div_add_mod l 3
    rw [← hd, pow_add, pow_mul, omega_cube, one_pow, one_mul] at hl
    exact hl
  have hl0 : l % 3 = 0 := by
    interval_cases h : l % 3
    · rfl
    · simp only [pow_one] at hpow
      have := congrArg EInt.im hpow
      simp at this
    · rw [omega_sq] at hpow
      have := congrArg EInt.im hpow
      simp at this
  exact Nat.dvd_of_mod_eq_zero hl0

def norm (x : EInt) : ℤ := x.re ^ 2 - x.re * x.im + x.im ^ 2

lemma norm_nonneg (x : EInt) : 0 ≤ norm x := by
  dsimp only [norm]
  nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]

lemma norm_eq_zero_iff (x : EInt) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    dsimp only [norm] at h
    have h4 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 0 := by linarith
    have him : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im)]
    have hre : x.re = 0 := by nlinarith [sq_nonneg x.im]
    apply EInt.ext <;> simp [hre, him]
  · rintro rfl
    simp [norm]

lemma norm_mul (x y : EInt) : norm (x * y) = norm x * norm y := by
  dsimp only [norm]
  simp only [mul_re, mul_im]
  ring

instance : Nontrivial EInt where
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg EInt.re h; simp at this⟩

instance : NoZeroDivisors EInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have h : norm (a * b) = 0 := by rw [hab]; simp [norm]
    rw [norm_mul] at h
    rcases mul_eq_zero.mp h with ha | hb
    · exact Or.inl ((norm_eq_zero_iff a).mp ha)
    · exact Or.inr ((norm_eq_zero_iff b).mp hb)

instance : IsDomain EInt := NoZeroDivisors.to_isDomain EInt

instance : CharZero EInt where
  cast_injective m n h := by
    have := congrArg EInt.re h
    simpa using this

def conj : EInt →+* EInt where
  toFun x := ⟨x.re - x.im, -x.im⟩
  map_one' := by apply EInt.ext <;> simp
  map_mul' x y := by apply EInt.ext <;> simp <;> ring
  map_zero' := by apply EInt.ext <;> simp
  map_add' x y := by apply EInt.ext <;> simp <;> ring

@[simp] lemma conj_re (x : EInt) : (conj x).re = x.re - x.im := rfl
@[simp] lemma conj_im (x : EInt) : (conj x).im = -x.im := rfl

lemma conj_omega : conj omega = omega ^ 2 := by
  apply EInt.ext <;> simp [pow_two]

lemma conj_omega_sq : conj (omega ^ 2) = omega := by
  apply EInt.ext <;> simp [pow_two]

lemma mul_conj (x : EInt) : x * conj x = (norm x : EInt) := by
  apply EInt.ext <;> simp only [mul_re, mul_im, conj_re, conj_im, intCast_re, intCast_im, norm] <;> ring

lemma unit_mem {u : EInt} (hu : norm u = 1) :
    u = 1 ∨ u = -1 ∨ u = omega ∨ u = -omega ∨ u = omega ^ 2 ∨ u = -omega ^ 2 := by
  rcases u with ⟨a, b⟩
  dsimp only [norm] at hu
  have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by linarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
  have hb_range : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
    omega
  rcases hb_range with rfl | rfl | rfl
  · have ha : a = 0 ∨ a = -1 := by
      have hsq : (2 * a + 1) ^ 2 = 1 := by nlinarith
      have : -1 ≤ a ∧ a ≤ 0 := by constructor <;> nlinarith
      omega
    rcases ha with rfl | rfl
    · right; right; right; left; apply EInt.ext <;> simp
    · right; right; right; right; left; apply EInt.ext <;> simp [pow_two]
  · have ha : a = 1 ∨ a = -1 := by
      have hsq : a ^ 2 = 1 := by nlinarith
      have hrange : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
      rcases hrange with ⟨ha1, ha2⟩
      interval_cases a <;> simp_all
    rcases ha with rfl | rfl
    · left; rfl
    · right; left; apply EInt.ext <;> simp
  · have ha : a = 0 ∨ a = 1 := by
      have hsq : (2 * a - 1) ^ 2 = 1 := by nlinarith
      have : 0 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
      omega
    rcases ha with rfl | rfl
    · right; right; left; rfl
    · right; right; right; right; right; apply EInt.ext <;> simp [pow_two]

private lemma int_eq_of_nat_sq {m p : ℕ} (hp : m ^ 2 - m + 1 = p) (hm : 1 ≤ m) :
    (m : ℤ) ^ 2 - (m : ℤ) + 1 = (p : ℤ) := by
  have hle : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
  zify [hle] at hp
  exact hp

def toZMod (m p : ℕ) (hp : m ^ 2 - m + 1 = p) (hm : 1 ≤ m) : EInt →+* ZMod p where
  toFun x := (x.re : ZMod p) + (x.im : ZMod p) * (-(m : ZMod p))
  map_one' := by simp
  map_mul' x y := by
    have h0 : (-(m : ZMod p)) ^ 2 + (-(m : ZMod p)) + 1 = 0 := by
      have h1 := int_eq_of_nat_sq hp hm
      have h2 := congrArg (Int.cast : ℤ → ZMod p) h1
      push_cast at h2
      rw [ZMod.natCast_self] at h2
      linear_combination h2
    simp only [mul_re, mul_im, Int.cast_sub, Int.cast_mul, Int.cast_add]
    linear_combination -((x.im : ZMod p) * (y.im : ZMod p)) * h0
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im, Int.cast_add]; ring

def pi (m : ℕ) : EInt := ⟨-1, (m : ℤ) - 1⟩
def pibar (m : ℕ) : EInt := conj (pi m)

lemma pi_mul_pibar (m p : ℕ) (hp : m ^ 2 - m + 1 = p) (hm : 1 ≤ m) :
    pi m * pibar m = (p : EInt) := by
  have h1 := int_eq_of_nat_sq hp hm
  apply EInt.ext <;> simp only [mul_re, mul_im, pi, pibar, conj_re, conj_im, natCast_re,
    natCast_im, ← h1] <;> ring

lemma pi_dvd_of_toZMod_eq_zero {m p : ℕ} (hp : m ^ 2 - m + 1 = p) (hm : 2 ≤ m)
    {z : EInt} (hz : toZMod m p hp (by omega) z = 0) : pi m ∣ z := by
  have hpz := (int_eq_of_nat_sq hp (by omega)).symm
  have h1 : ((z.re - z.im * (m : ℤ) : ℤ) : ZMod p) = 0 := by
    dsimp only [toZMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hz
    push_cast
    linear_combination hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  rcases h1 with ⟨k, hk⟩
  have hzre : z.re = z.im * (m : ℤ) + (p : ℤ) * k := by linarith
  let q : EInt := ⟨z.im + k * (m : ℤ) - k, -k⟩
  have hmul_eq : z * ⟨(m : ℤ) - 1, -1⟩ = (p : EInt) * q := by
    apply EInt.ext
    · simp only [mul_re, natCast_re, natCast_im, q, hzre, hpz]; ring
    · simp only [mul_im, natCast_re, natCast_im, q, hzre, hpz]; ring
  have hfactor : ⟨(m : ℤ), 1⟩ * ⟨(m : ℤ) - 1, -1⟩ = (p : EInt) := by
    apply EInt.ext <;> simp only [mul_re, mul_im, natCast_re, natCast_im, hpz] <;> ring
  have hne : (⟨(m : ℤ) - 1, -1⟩ : EInt) ≠ 0 := by
    intro h0
    have := congrArg EInt.im h0
    simp at this
  have hdiv : z = ⟨(m : ℤ), 1⟩ * q := by
    apply mul_right_cancel₀ hne
    calc z * ⟨(m : ℤ) - 1, -1⟩ = (p : EInt) * q := hmul_eq
      _ = (⟨(m : ℤ), 1⟩ * ⟨(m : ℤ) - 1, -1⟩) * q := by rw [hfactor]
      _ = (⟨(m : ℤ), 1⟩ * q) * ⟨(m : ℤ) - 1, -1⟩ := by ring
  have hpi_eq : pi m = omega * ⟨(m : ℤ), 1⟩ := by
    apply EInt.ext <;> simp [pi] <;> ring
  refine ⟨omega ^ 2 * q, ?_⟩
  calc z = ⟨(m : ℤ), 1⟩ * q := hdiv
    _ = 1 * ⟨(m : ℤ), 1⟩ * q := by ring
    _ = omega ^ 3 * ⟨(m : ℤ), 1⟩ * q := by rw [omega_cube]
    _ = (omega * ⟨(m : ℤ), 1⟩) * (omega ^ 2 * q) := by ring
    _ = pi m * (omega ^ 2 * q) := by rw [← hpi_eq]

def toZMod7 : EInt →+* ZMod 7 where
  toFun x := (x.re : ZMod 7) + (x.im : ZMod 7) * 2
  map_one' := by simp
  map_mul' x y := by
    have h0 : (2 : ZMod 7) ^ 2 + 2 + 1 = 0 := by decide
    simp only [mul_re, mul_im, Int.cast_sub, Int.cast_mul, Int.cast_add]
    linear_combination -((x.im : ZMod 7) * (y.im : ZMod 7)) * h0
  map_zero' := by simp
  map_add' x y := by simp only [add_re, add_im, Int.cast_add]; ring

end EInt

section FiniteFieldHelpers

lemma sum_pow_zmod_eq {p : ℕ} [Fact p.Prime] {k : ℕ} (hk0 : 0 < k) (hkp : k ≤ p - 1) :
    ∑ x : ZMod p, x ^ k = (if k = p - 1 then -1 else 0) := by
  classical
  have hp_pos : 0 < p := (Fact.out (p := p.Prime)).pos
  have hsum_units : ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ k = if k = p - 1 then -1 else 0 := by
    by_cases hkeq : k = p - 1
    · subst hkeq
      rw [if_pos rfl]
      have h1 : ∀ x : (ZMod p)ˣ, (x : ZMod p) ^ (p - 1) = 1 := fun x =>
        ZMod.pow_card_sub_one_eq_one x.ne_zero
      simp_rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card_units, nsmul_one]
      rw [Nat.cast_sub hp_pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    · rw [if_neg hkeq]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hg_ne : (g : ZMod p) ^ k ≠ 1 := by
        intro hgk
        have hdvd : orderOf g ∣ k := by
          rw [orderOf_dvd_iff_pow_eq_one]
          ext; simpa using hgk
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            ZMod.card_units]
        rw [hord] at hdvd
        have := Nat.le_of_dvd hk0 hdvd
        omega
      have hshift : ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ k =
          ∑ x : (ZMod p)ˣ, ((g * x : (ZMod p)ˣ) : ZMod p) ^ k :=
        (Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ fun _ => rfl).symm
      have hmul : ∑ x : (ZMod p)ˣ, ((g * x : (ZMod p)ˣ) : ZMod p) ^ k =
          (g : ZMod p) ^ k * ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        push_cast [Units.val_mul]
        ring
      have hself : ((g : ZMod p) ^ k - 1) * ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ k = 0 := by
        linear_combination hmul.symm.trans hshift.symm
      exact (mul_eq_zero.mp hself).resolve_left (sub_ne_zero.mpr hg_ne)
  have hbij : ∑ x : ZMod p, x ^ k = ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod p => x = 0)]
    have hz : ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x = 0), x ^ k = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2, zero_pow hk0.ne']
    rw [hz, zero_add]
    symm
    refine Finset.sum_bij (s := (Finset.univ : Finset (ZMod p)ˣ)) (fun x _ => (x : ZMod p))
      ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.ne_zero⟩
    · intro x1 _ x2 _ h
      exact Units.ext h
    · intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_filter.mp hy).2
      exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hbij, hsum_units]

private lemma zmod_m_sq {m p : ℕ} (hm : m ^ 2 - m + 1 = p) (hm1 : 1 ≤ m) :
    (m : ZMod p) ^ 2 = (m : ZMod p) - 1 := by
  have h1 := EInt.int_eq_of_nat_sq hm hm1
  have h2 := congrArg (Int.cast : ℤ → ZMod p) h1
  push_cast at h2
  rw [ZMod.natCast_self] at h2
  linear_combination h2

private lemma m_add_one_lt_p {m p : ℕ} (hm : m ^ 2 - m + 1 = p) (hm2 : 3 ≤ m) :
    m + 1 < p := by
  have h1 := EInt.int_eq_of_nat_sq hm (by omega)
  zify at hm2 ⊢; nlinarith

noncomputable def liftCubeRoot {p m : ℕ} (u : ZMod p) : EInt :=
  if u = 1 then 1 else if u = -(m : ZMod p) then EInt.omega else EInt.omega ^ 2

lemma liftCubeRoot_spec {p m : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p) (hm2 : 3 ≤ m)
    {u : ZMod p} (hu : u ^ 3 = 1) :
    u = 1 ∨ u = -(m : ZMod p) ∨ u = (-(m : ZMod p)) ^ 2 := by
  have hmsq := zmod_m_sq hm (by omega)
  have hfac : (u - 1) * (u - (-(m : ZMod p))) * (u - (-(m : ZMod p)) ^ 2) = 0 := by
    have heq : (u - 1) * (u - (-(m : ZMod p))) * (u - (-(m : ZMod p)) ^ 2) = u ^ 3 - 1 := by
      calc (u - 1) * (u - (-(m : ZMod p))) * (u - (-(m : ZMod p)) ^ 2)
          = (u - 1) * ((u + (m : ZMod p)) * (u - ((m : ZMod p) - 1))) := by
            rw [← hmsq]; ring
        _ = (u - 1) * (u ^ 2 + u - (m : ZMod p) ^ 2 + (m : ZMod p)) := by ring
        _ = (u - 1) * (u ^ 2 + u + 1) := by rw [hmsq]; ring
        _ = u ^ 3 - 1 := by ring
    rw [heq, hu, sub_self]
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; left; exact sub_eq_zero.mp h2
  · right; right; exact sub_eq_zero.mp h3

private lemma zmod_m_distinct {p m : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p) (hm2 : 3 ≤ m) :
    (-(m : ZMod p)) ≠ 1 ∧ (-(m : ZMod p)) ^ 2 ≠ 1 ∧ (-(m : ZMod p)) ^ 2 ≠ -(m : ZMod p) := by
  have hlt := m_add_one_lt_p hm hm2
  have hmsq := zmod_m_sq hm (by omega)
  have h1 : (-(m : ZMod p)) ≠ 1 := by
    intro heq
    have h0 : ((m + 1 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -heq
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  have h2 : (-(m : ZMod p)) ^ 2 ≠ 1 := by
    intro heq
    have h0 : ((m - 2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_two]
      have : (m : ZMod p) ^ 2 = 1 := by linear_combination heq
      linear_combination this - hmsq
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  have h3 : (-(m : ZMod p)) ^ 2 ≠ -(m : ZMod p) := by
    intro heq
    have hm0 : (m : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0
      omega
    have hfac : (-(m : ZMod p)) * (-(m : ZMod p) - 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hz | ho
    · exact hm0 (by linear_combination -hz)
    · exact h1 (sub_eq_zero.mp ho)
  exact ⟨h1, h2, h3⟩

lemma liftCubeRoot_toZMod {p m : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p) (hm2 : 3 ≤ m)
    (hm1 : 1 ≤ m) {u : ZMod p} (hu : u ^ 3 = 1) :
    EInt.toZMod m p hm hm1 (liftCubeRoot (m := m) u) = u := by
  obtain ⟨hne1, hne2, hne3⟩ := zmod_m_distinct hm hm2
  have hmsq := zmod_m_sq hm hm1
  rcases liftCubeRoot_spec hm hm2 hu with rfl | rfl | rfl
  · simp [liftCubeRoot]
  · simp [liftCubeRoot, hne1, EInt.toZMod]
  · simp only [liftCubeRoot, hne2, hne3, ↓reduceIte, EInt.omega_sq, map_sub, map_neg, map_one]
    simp only [EInt.toZMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, EInt.omega_re,
      EInt.omega_im, Int.cast_zero, Int.cast_one, zero_add, one_mul]
    linear_combination -hmsq

lemma liftCubeRoot_mul {p m : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p) (hm2 : 3 ≤ m)
    (hm1 : 1 ≤ m) {u v : ZMod p} (hu : u ^ 3 = 1) (hv : v ^ 3 = 1) :
    liftCubeRoot (m := m) (u * v) = liftCubeRoot (m := m) u * liftCubeRoot (m := m) v := by
  obtain ⟨hne1, hne2, hne3⟩ := zmod_m_distinct hm hm2
  have huv : (u * v) ^ 3 = 1 := by rw [mul_pow, hu, hv, mul_one]
  have heq : EInt.toZMod m p hm hm1 (liftCubeRoot (m := m) (u * v)) =
      EInt.toZMod m p hm hm1 (liftCubeRoot (m := m) u * liftCubeRoot (m := m) v) := by
    rw [map_mul, liftCubeRoot_toZMod hm hm2 hm1 huv, liftCubeRoot_toZMod hm hm2 hm1 hu,
      liftCubeRoot_toZMod hm hm2 hm1 hv]
  have hmem : ∀ w : ZMod p, w ^ 3 = 1 →
      liftCubeRoot (m := m) w = 1 ∨ liftCubeRoot (m := m) w = EInt.omega ∨
      liftCubeRoot (m := m) w = EInt.omega ^ 2 := by
    intro w _
    dsimp only [liftCubeRoot]
    split_ifs <;> simp
  have hinj : ∀ a b : EInt,
      (a = 1 ∨ a = EInt.omega ∨ a = EInt.omega ^ 2) →
      (b = 1 ∨ b = EInt.omega ∨ b = EInt.omega ^ 2) →
      EInt.toZMod m p hm hm1 a = EInt.toZMod m p hm hm1 b → a = b := by
    intro a b ha hb hab
    have hto1 : EInt.toZMod m p hm hm1 1 = 1 := map_one _
    have hto2 : EInt.toZMod m p hm hm1 EInt.omega = -(m : ZMod p) := by
      simp [EInt.toZMod]
    have hto3 : EInt.toZMod m p hm hm1 (EInt.omega ^ 2) = (-(m : ZMod p)) ^ 2 := by
      rw [map_pow, hto2]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · rfl
    · rw [hto1, hto2] at hab; exact absurd hab.symm hne1
    · rw [hto1, hto3] at hab; exact absurd hab.symm hne2
    · rw [hto2, hto1] at hab; exact absurd hab hne1
    · rfl
    · rw [hto2, hto3] at hab; exact absurd hab.symm hne3
    · rw [hto3, hto1] at hab; exact absurd hab hne2
    · rw [hto3, hto2] at hab; exact absurd hab hne3
    · rfl
  have hmul_mem : liftCubeRoot (m := m) u * liftCubeRoot (m := m) v = 1 ∨
      liftCubeRoot (m := m) u * liftCubeRoot (m := m) v = EInt.omega ∨
      liftCubeRoot (m := m) u * liftCubeRoot (m := m) v = EInt.omega ^ 2 := by
    rcases hmem u hu with hu1 | hu1 | hu1 <;> rcases hmem v hv with hv1 | hv1 | hv1 <;>
      rw [hu1, hv1]
    · left; ring
    · right; left; ring
    · right; right; ring
    · right; left; ring
    · right; right; ring
    · left; rw [show EInt.omega * EInt.omega ^ 2 = EInt.omega ^ 3 by ring, EInt.omega_cube]
    · right; right; ring
    · left; rw [show EInt.omega ^ 2 * EInt.omega = EInt.omega ^ 3 by ring, EInt.omega_cube]
    · right; left; rw [show EInt.omega ^ 2 * EInt.omega ^ 2 = EInt.omega ^ 3 * EInt.omega by ring,
        EInt.omega_cube, one_mul]
  exact hinj _ _ (hmem (u * v) huv) hmul_mem heq

noncomputable def cubicChar (m p : ℕ) [Fact p.Prime] (hm : m ^ 2 - m + 1 = p) (hm2 : 3 ≤ m)
    (hp3 : 3 ∣ p - 1) : MulChar (ZMod p) EInt where
  toFun x := if x = 0 then 0 else liftCubeRoot (m := m) (x ^ ((p - 1) / 3))
  map_one' := by simp [liftCubeRoot]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        have hxu : (x ^ ((p - 1) / 3)) ^ 3 = 1 := by
          rw [← pow_mul, Nat.div_mul_cancel hp3]
          exact ZMod.pow_card_sub_one_eq_one hx
        have hyv : (y ^ ((p - 1) / 3)) ^ 3 = 1 := by
          rw [← pow_mul, Nat.div_mul_cancel hp3]
          exact ZMod.pow_card_sub_one_eq_one hy
        simp only [hx, hy, hxy, ↓reduceIte, mul_pow]
        exact liftCubeRoot_mul hm hm2 (by omega) hxu hyv
  map_nonunit' a ha := by
    have ha0 : a = 0 := by_contra fun h => ha (isUnit_iff_ne_zero.mpr h)
    simp [ha0]

noncomputable def quadChar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : MulChar (ZMod p) EInt where
  toFun x := if x = 0 then 0 else if x ^ ((p - 1) / 2) = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        have hp_odd : 2 ∣ p - 1 := by
          rcases Fact.out (p := p.Prime).eq_two_or_odd with h | h
          · exact absurd h hp2
          · exact Nat.dvd_of_mod_eq_zero (by omega)
        have hxs : (x ^ ((p - 1) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, Nat.div_mul_cancel hp_odd]
          exact ZMod.pow_card_sub_one_eq_one hx
        have hys : (y ^ ((p - 1) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, Nat.div_mul_cancel hp_odd]
          exact ZMod.pow_card_sub_one_eq_one hy
        have hne : (-1 : ZMod p) ≠ 1 := by
          intro he
          have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
          rw [ZMod.natCast_eq_zero_iff] at h2
          have hle := Nat.le_of_dvd (by decide) h2
          exact hp2 (by have := (Fact.out (p := p.Prime)).two_le; omega)
        rcases sq_eq_one_iff.mp hxs with hx1 | hx1 <;>
          rcases sq_eq_one_iff.mp hys with hy1 | hy1 <;>
          simp [hx, hy, hxy, mul_pow, hx1, hy1, hne]
  map_nonunit' a ha := by
    have ha0 : a = 0 := by_contra fun h => ha (isUnit_iff_ne_zero.mpr h)
    simp [ha0]

end FiniteFieldHelpers

section MainCongruence

private lemma cubicChar_pow_three {m p : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p)
    (hm2 : 3 ≤ m) (hp3 : 3 ∣ p - 1) :
    (cubicChar m p hm hm2 hp3) ^ 3 = 1 := by
  ext x
  have h3 : ((cubicChar m p hm hm2 hp3) ^ 3) (x : ZMod p) =
      (cubicChar m p hm hm2 hp3 (x : ZMod p)) ^ 3 := by
    rw [pow_three, MulChar.mul_apply, MulChar.mul_apply, pow_three]
  rw [h3, MulChar.one_apply_coe]
  simp only [cubicChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, x.ne_zero, ↓reduceIte]
  dsimp only [liftCubeRoot]
  split_ifs
  · ring
  · exact EInt.omega_cube
  · rw [show (EInt.omega ^ 2) ^ 3 = (EInt.omega ^ 3) ^ 2 by ring, EInt.omega_cube, one_pow]

private lemma cubicChar_ne_one {m p : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p)
    (hm2 : 3 ≤ m) (hp3 : 3 ∣ p - 1) :
    cubicChar m p hm hm2 hp3 ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hp1_pos : 0 < (p - 1) / 3 := by
    have : 4 ≤ p := by
      have hle : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
      have h1 := hm
      zify [hle] at h1
      zify at hm2
      nlinarith
    omega
  have hg_ne : (g : ZMod p) ^ ((p - 1) / 3) ≠ 1 := by
    intro heq
    have hdvd : orderOf g ∣ (p - 1) / 3 := by
      rw [orderOf_dvd_iff_pow_eq_one]
      ext; simpa using heq
    rw [hord] at hdvd
    have := Nat.le_of_dvd hp1_pos hdvd
    omega
  intro heq
  have hval := congrArg (fun f : MulChar (ZMod p) EInt => f (g : ZMod p)) heq
  simp only [MulChar.one_apply_coe] at hval
  have hto := congrArg (EInt.toZMod m p hm (by omega)) hval
  have hg_pow3 : ((g : ZMod p) ^ ((p - 1) / 3)) ^ 3 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hp3]
    exact ZMod.pow_card_sub_one_eq_one g.ne_zero
  simp only [cubicChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, g.ne_zero,
    ↓reduceIte, map_one] at hto
  rw [liftCubeRoot_toZMod hm hm2 (by omega) hg_pow3] at hto
  exact hg_ne hto

private lemma cubicChar_inv_eq_conj {m p : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p)
    (hm2 : 3 ≤ m) (hp3 : 3 ∣ p - 1) :
    (cubicChar m p hm hm2 hp3)⁻¹ = (cubicChar m p hm hm2 hp3).ringHomComp EInt.conj := by
  ext x
  have h3 : (cubicChar m p hm hm2 hp3 (x : ZMod p)) ^ 3 = 1 := by
    have hpow := congrArg (fun f : MulChar (ZMod p) EInt => f (x : ZMod p))
      (cubicChar_pow_three hm hm2 hp3)
    rw [pow_three, MulChar.mul_apply, MulChar.mul_apply, ← pow_three, MulChar.one_apply_coe] at hpow
    exact hpow
  have hmul : cubicChar m p hm hm2 hp3 (x : ZMod p) *
      ((cubicChar m p hm hm2 hp3).ringHomComp EInt.conj (x : ZMod p)) = 1 := by
    simp only [MulChar.ringHomComp_apply, cubicChar, MulChar.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, x.ne_zero, ↓reduceIte]
    dsimp only [liftCubeRoot]
    split_ifs
    · simp
    · rw [EInt.conj_omega, ← pow_succ', EInt.omega_cube]
    · rw [EInt.conj_omega_sq, ← pow_succ, EInt.omega_cube]
  have hinv_mul : cubicChar m p hm hm2 hp3 (x : ZMod p) *
      (cubicChar m p hm hm2 hp3)⁻¹ (x : ZMod p) = 1 := by
    have h1 := congrArg (fun f : MulChar (ZMod p) EInt => f (x : ZMod p))
      (mul_inv_cancel (cubicChar m p hm hm2 hp3))
    rwa [MulChar.mul_apply, MulChar.one_apply_coe] at h1
  exact mul_left_cancel₀ (fun h0 => by rw [h0, zero_pow (by decide)] at h3; exact zero_ne_one h3)
    (hinv_mul.trans hmul.symm)

private lemma cubicChar_neg_one {m p : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p)
    (hm2 : 3 ≤ m) (hp3 : 3 ∣ p - 1) (hp6 : 6 ∣ p - 1) :
    cubicChar m p hm hm2 hp3 (-1) = 1 := by
  have heven : Even ((p - 1) / 3) := by
    rcases hp6 with ⟨k, hk⟩
    have : (p - 1) / 3 = 2 * k := by omega
    rw [this]; exact even_two_mul k
  have hm1_ne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  simp only [cubicChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hm1_ne, ↓reduceIte,
    heven.neg_one_pow, liftCubeRoot, ↓reduceIte]

private lemma cubicChar_toZMod {m p : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p)
    (hm2 : 3 ≤ m) (hp3 : 3 ∣ p - 1) (hp_gt : 3 < p) (x : ZMod p) :
    EInt.toZMod m p hm (by omega) (cubicChar m p hm hm2 hp3 x) = x ^ ((p - 1) / 3) := by
  have hpos : 0 < (p - 1) / 3 := by omega
  by_cases hx : x = 0
  · subst hx; simp [cubicChar, zero_pow hpos.ne']
  · simp only [cubicChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hx, ↓reduceIte]
    have hxu : (x ^ ((p - 1) / 3)) ^ 3 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hp3]
      exact ZMod.pow_card_sub_one_eq_one hx
    exact liftCubeRoot_toZMod hm hm2 (by omega) hxu

private lemma cubicChar_inv_toZMod {m p : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p)
    (hm2 : 3 ≤ m) (hp3 : 3 ∣ p - 1) (hp_gt : 3 < p) (x : ZMod p) :
    EInt.toZMod m p hm (by omega) ((cubicChar m p hm hm2 hp3)⁻¹ x) = x ^ (2 * ((p - 1) / 3)) := by
  have hpos : 0 < 2 * ((p - 1) / 3) := by omega
  by_cases hx : x = 0
  · subst hx; simp [MulChar.map_zero, zero_pow hpos.ne']
  · have hxu : (x ^ ((p - 1) / 3)) ^ 3 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hp3]
      exact ZMod.pow_card_sub_one_eq_one hx
    have hmul : EInt.toZMod m p hm (by omega) (cubicChar m p hm hm2 hp3 x) *
        EInt.toZMod m p hm (by omega) ((cubicChar m p hm hm2 hp3)⁻¹ x) = 1 := by
      have h1 := congrArg (fun f : MulChar (ZMod p) EInt => f (Units.mk0 x hx : ZMod p))
        (mul_inv_cancel (cubicChar m p hm hm2 hp3))
      rw [MulChar.mul_apply, MulChar.one_apply_coe] at h1
      simp only [Units.val_mk0] at h1
      rw [← map_mul, h1, map_one]
    rw [cubicChar_toZMod hm hm2 hp3 hp_gt x] at hmul
    have hpow2 : x ^ ((p - 1) / 3) * x ^ (2 * ((p - 1) / 3)) = 1 := by
      rw [← pow_add, show (p - 1) / 3 + 2 * ((p - 1) / 3) = 3 * ((p - 1) / 3) by ring,
        mul_comm, pow_mul, hxu]
    have hxpow_ne : x ^ ((p - 1) / 3) ≠ 0 := pow_ne_zero _ hx
    exact mul_left_cancel₀ hxpow_ne (hmul.trans hpow2.symm)

private lemma quadChar_toZMod {m p : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p)
    (_hm2 : 3 ≤ m) (hp2 : p ≠ 2) (hp_gt : 3 < p) (x : ZMod p) :
    EInt.toZMod m p hm (by omega) (quadChar p hp2 x) = x ^ ((p - 1) / 2) := by
  have hpos : 0 < (p - 1) / 2 := by omega
  by_cases hx : x = 0
  · subst hx; simp [quadChar, zero_pow hpos.ne']
  · have hp_odd : 2 ∣ p - 1 := by
      rcases Fact.out (p := p.Prime).eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact Nat.dvd_of_mod_eq_zero (by omega)
    have hxs : (x ^ ((p - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel hp_odd]
      exact ZMod.pow_card_sub_one_eq_one hx
    simp only [quadChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hx, ↓reduceIte]
    rcases sq_eq_one_iff.mp hxs with hx1 | hx1
    · simp [hx1]
    · have hne : (-1 : ZMod p) ≠ 1 := by
        intro he
        have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
        rw [ZMod.natCast_eq_zero_iff] at h2
        have := Nat.le_of_dvd (by decide) h2
        omega
      simp [hx1, hne]

private lemma norm_jacobiSum_cubic {m p : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p)
    (hm2 : 3 ≤ m) (hp3 : 3 ∣ p - 1) :
    let χ := cubicChar m p hm hm2 hp3
    EInt.norm (jacobiSum χ χ) = p := by
  intro χ
  let F' := FractionRing EInt
  let i : EInt →+* F' := algebraMap EInt F'
  have hinj : Function.Injective i := IsFractionRing.injective EInt F'
  have hcz : CharZero F' := ⟨fun a b hab => Nat.cast_injective (R := EInt) (hinj (by simpa using hab))⟩
  have hchar : ringChar F' ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out (p := p.Prime)).ne_zero.symm
  have hχ1 : χ ≠ 1 := cubicChar_ne_one hm hm2 hp3
  have hχF : χ.ringHomComp i ≠ 1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr hχ1
  have hχF2 : χ.ringHomComp i * χ.ringHomComp i ≠ 1 := by
    rw [← MulChar.ringHomComp_mul]
    intro heq
    have hmul : χ * χ = 1 := by
      ext x
      apply hinj
      have := congrArg (fun f : MulChar (ZMod p) F' => f (x : ZMod p)) heq
      simpa [MulChar.ringHomComp_apply, MulChar.one_apply_coe] using this
    have h3 := cubicChar_pow_three hm hm2 hp3
    have h1 : χ = 1 := by
      calc χ = χ * (χ * χ) := by rw [hmul, mul_one]
        _ = χ ^ 3 := by rw [← pow_three]
        _ = 1 := h3
    exact hχ1 h1
  have hprodF := jacobiSum_mul_jacobiSum_inv hchar hχF hχF hχF2
  rw [MulChar.ringHomComp_inv, jacobiSum_ringHomComp, jacobiSum_ringHomComp, ← map_mul,
    ZMod.card] at hprodF
  have hprod : jacobiSum χ χ * jacobiSum χ⁻¹ χ⁻¹ = (p : EInt) := by
    apply hinj
    simpa [map_natCast] using hprodF
  have hconj : jacobiSum χ⁻¹ χ⁻¹ = EInt.conj (jacobiSum χ χ) := by
    rw [cubicChar_inv_eq_conj hm hm2 hp3, jacobiSum_ringHomComp]
  rw [hconj, EInt.mul_conj] at hprod
  have := congrArg EInt.re hprod
  simpa using this

private lemma norm_jacobiSum_cubic_quad {m p : ℕ} [Fact p.Prime] (hm : m ^ 2 - m + 1 = p)
    (hm2 : 3 ≤ m) (hp3 : 3 ∣ p - 1) (hp2 : p ≠ 2) (hp_gt : 3 < p) :
    let χ := cubicChar m p hm hm2 hp3
    let ρ := quadChar p hp2
    EInt.norm (jacobiSum χ ρ) = p := by
  intro χ ρ
  let F' := FractionRing EInt
  let i : EInt →+* F' := algebraMap EInt F'
  have hinj : Function.Injective i := IsFractionRing.injective EInt F'
  have hcz : CharZero F' := ⟨fun a b hab => Nat.cast_injective (R := EInt) (hinj (by simpa using hab))⟩
  have hchar : ringChar F' ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact (Fact.out (p := p.Prime)).ne_zero.symm
  have hχ1 : χ ≠ 1 := cubicChar_ne_one hm hm2 hp3
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hp_odd : 2 ∣ p - 1 := by
    rcases Fact.out (p := p.Prime).eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact Nat.dvd_of_mod_eq_zero (by omega)
  have hgp2_ne : (g : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
    intro heq
    have hdvd : orderOf g ∣ (p - 1) / 2 := by
      rw [orderOf_dvd_iff_pow_eq_one]; ext; simpa using heq
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hρg : ρ (g : ZMod p) = -1 := by
    simp [ρ, quadChar, g.ne_zero, hgp2_ne]
  have hρ1 : ρ ≠ 1 := by
    intro h
    have := congrArg (fun f : MulChar (ZMod p) EInt => f (g : ZMod p)) h
    rw [hρg, MulChar.one_apply_coe] at this
    have := congrArg EInt.re this
    simp at this
  have hχρ1 : χ * ρ ≠ 1 := by
    intro h
    have hmul : (χ * ρ) (g : ZMod p) = 1 := by rw [h, MulChar.one_apply_coe]
    rw [MulChar.mul_apply, hρg, mul_neg_one] at hmul
    have hχg : χ (g : ZMod p) = -1 := by linear_combination -hmul
    have h3 : (χ (g : ZMod p)) ^ 3 = 1 := by
      have hpow := congrArg (fun f : MulChar (ZMod p) EInt => f (g : ZMod p))
        (cubicChar_pow_three hm hm2 hp3)
      rw [pow_three, MulChar.mul_apply, MulChar.mul_apply, ← pow_three, MulChar.one_apply_coe] at hpow
      exact hpow
    rw [hχg] at h3
    have := congrArg EInt.re h3
    simp [pow_three] at this
  have hχF : χ.ringHomComp i ≠ 1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr hχ1
  have hρF : ρ.ringHomComp i ≠ 1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr hρ1
  have hχρF : χ.ringHomComp i * ρ.ringHomComp i ≠ 1 := by
    rw [← MulChar.ringHomComp_mul]
    exact (MulChar.ringHomComp_ne_one_iff hinj).mpr hχρ1
  have hprodF := jacobiSum_mul_jacobiSum_inv hchar hχF hρF hχρF
  have hρinv : ρ⁻¹ = ρ.ringHomComp EInt.conj := by
    ext x
    have hsq : ρ (x : ZMod p) * ρ (x : ZMod p) = 1 := by
      simp only [ρ, quadChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, x.ne_zero, ↓reduceIte]
      split_ifs <;> ring
    have hinv : ρ (x : ZMod p) * ρ⁻¹ (x : ZMod p) = 1 := by
      have h1 := congrArg (fun f : MulChar (ZMod p) EInt => f (x : ZMod p)) (mul_inv_cancel ρ)
      rwa [MulChar.mul_apply, MulChar.one_apply_coe] at h1
    have hconj_ρ : EInt.conj (ρ (x : ZMod p)) = ρ (x : ZMod p) := by
      simp only [ρ, quadChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, x.ne_zero, ↓reduceIte]
      split_ifs <;> simp
    have hne0 : ρ (x : ZMod p) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsq; exact zero_ne_one hsq
    rw [MulChar.ringHomComp_apply, hconj_ρ]
    exact mul_left_cancel₀ hne0 (hinv.trans hsq.symm)
  rw [MulChar.ringHomComp_inv χ i, MulChar.ringHomComp_inv ρ i, jacobiSum_ringHomComp,
    jacobiSum_ringHomComp, ← map_mul, ZMod.card] at hprodF
  have hprod : jacobiSum χ ρ * jacobiSum χ⁻¹ ρ⁻¹ = (p : EInt) := by
    apply hinj; simpa [map_natCast] using hprodF
  have hconj : jacobiSum χ⁻¹ ρ⁻¹ = EInt.conj (jacobiSum χ ρ) := by
    rw [cubicChar_inv_eq_conj hm hm2 hp3, hρinv, jacobiSum_ringHomComp]
  rw [hconj, EInt.mul_conj] at hprod
  have := congrArg EInt.re hprod
  simpa using this

private lemma m_sq_sub_m_add_one (t : ℕ) :
    (84 * t + 7) ^ 2 - (84 * t + 7) + 1 = 7056 * t ^ 2 + 1092 * t + 43 := by
  have hle : 84 * t + 7 ≤ (84 * t + 7) ^ 2 := Nat.le_self_pow (by decide) _
  zify [hle]; ring

private lemma p_sub_one_dvd_three (t : ℕ) :
    3 ∣ (7056 * t ^ 2 + 1092 * t + 43) - 1 :=
  ⟨2352 * t ^ 2 + 364 * t + 14, by omega⟩

private lemma jacobiSum_cubic_eq_pi {t : ℕ} (hp : (7056 * t ^ 2 + 1092 * t + 43).Prime) :
    haveI : Fact (7056 * t ^ 2 + 1092 * t + 43).Prime := ⟨hp⟩
    jacobiSum (cubicChar (84 * t + 7) (7056 * t ^ 2 + 1092 * t + 43)
        (m_sq_sub_m_add_one t) (by omega) (p_sub_one_dvd_three t))
      (cubicChar (84 * t + 7) (7056 * t ^ 2 + 1092 * t + 43)
        (m_sq_sub_m_add_one t) (by omega) (p_sub_one_dvd_three t)) =
    EInt.pi (84 * t + 7) := by
  let m := 84 * t + 7
  let p := 7056 * t ^ 2 + 1092 * t + 43
  haveI : Fact p.Prime := ⟨hp⟩
  have hm : m ^ 2 - m + 1 = p := m_sq_sub_m_add_one t
  have hp3 : 3 ∣ p - 1 := p_sub_one_dvd_three t
  let χ := cubicChar m p hm (by omega) hp3
  have hm2 : 3 ≤ m := by dsimp [m]; omega
  have hp_gt : 3 < p := by dsimp [p]; omega
  have hp6 : 6 ∣ p - 1 := ⟨1176 * t ^ 2 + 182 * t + 7, by dsimp [p]; omega⟩
  have htoZMod : EInt.toZMod m p hm (by omega) (jacobiSum χ χ) = 0 := by
    rw [← jacobiSum_ringHomComp]
    change ∑ x : ZMod p,
      EInt.toZMod m p hm (by omega) (χ x) * EInt.toZMod m p hm (by omega) (χ (1 - x)) = 0
    have hto1 : ∀ x : ZMod p,
        EInt.toZMod m p hm (by omega) (χ x) = x ^ ((p - 1) / 3) :=
      cubicChar_toZMod hm hm2 hp3 hp_gt
    simp_rw [hto1]
    have hexp : ∀ x : ZMod p, (1 - x) ^ ((p - 1) / 3) =
        ∑ k ∈ Finset.range ((p - 1) / 3 + 1),
          (((p - 1) / 3).choose k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k := by
      intro x
      rw [show (1 - x) = (-x) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, show (-x) ^ k = (-1 : ZMod p) ^ k * x ^ k by rw [← mul_pow]; ring_nf]
      ring
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ (p - 1) / 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsum_x : ∑ x : ZMod p, x ^ ((p - 1) / 3) *
        ((((p - 1) / 3).choose k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k) =
        (((p - 1) / 3).choose k : ZMod p) * (-1 : ZMod p) ^ k *
          ∑ x : ZMod p, x ^ ((p - 1) / 3 + k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_add]; ring
    rw [hsum_x, sum_pow_zmod_eq (by omega) (by omega), if_neg (by omega), mul_zero]
  obtain ⟨u, hu⟩ := EInt.pi_dvd_of_toZMod_eq_zero hm (by omega) htoZMod
  have hnorm_J : EInt.norm (jacobiSum χ χ) = p := norm_jacobiSum_cubic hm hm2 hp3
  have hnorm_pi : EInt.norm (EInt.pi m) = p := by
    have h1 := EInt.pi_mul_pibar m p hm (by omega)
    rw [EInt.pibar, EInt.mul_conj] at h1
    have := congrArg EInt.re h1
    simp only [EInt.intCast_re, EInt.natCast_re] at this
    exact this
  have hnorm_u : EInt.norm u = 1 := by
    have hmul : (p : ℤ) * EInt.norm u = (p : ℤ) * 1 := by
      calc (p : ℤ) * EInt.norm u = EInt.norm (EInt.pi m) * EInt.norm u := by rw [hnorm_pi]
        _ = EInt.norm (EInt.pi m * u) := (EInt.norm_mul _ _).symm
        _ = EInt.norm (jacobiSum χ χ) := by rw [← hu]
        _ = p := hnorm_J
        _ = (p : ℤ) * 1 := by ring
    exact mul_left_cancel₀ (by positivity : (p : ℤ) ≠ 0) hmul
  have hchi3 : χ ^ 3 = 1 := cubicChar_pow_three hm hm2 hp3
  have hp_card : 3 ∣ Fintype.card (ZMod p) - 1 := by simpa [ZMod.card] using hp3
  obtain ⟨z, _, hz⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3) hchi3 hchi3
    hp_card EInt.isPrimitiveRoot_omega
  have hlam2 : (EInt.omega - 1) ^ 2 = -3 * EInt.omega := by
    rw [sub_sq, EInt.omega_sq]; ring
  have h3_dvd_J : (3 : EInt) ∣ jacobiSum χ χ + 1 := by
    refine ⟨-EInt.omega * z, ?_⟩
    rw [hz, hlam2]
    ring
  have h3_dvd_pi : (3 : EInt) ∣ EInt.pi m + 1 := by
    refine ⟨⟨0, (28 * t + 2 : ℤ)⟩, ?_⟩
    rw [show (3 : EInt) = ⟨3, 0⟩ from rfl]
    apply EInt.ext <;> simp [EInt.pi, m] <;> ring
  have h3_dvd_u : (3 : EInt) ∣ u - 1 := by
    rcases h3_dvd_J with ⟨q1, hq1⟩
    rcases h3_dvd_pi with ⟨q2, hq2⟩
    have hpi_neg : EInt.pi m = 3 * q2 - 1 := by linear_combination hq2
    have hJ_neg : jacobiSum χ χ = 3 * q1 - 1 := by linear_combination hq1
    have hu_eq : u - 1 = 3 * (q2 * u - q1) := by
      have h1 : (3 * q2 - 1) * u = 3 * q1 - 1 := by rw [← hpi_neg, ← hJ_neg, hu]
      linear_combination -h1
    exact ⟨q2 * u - q1, hu_eq⟩
  have hu_one : u = 1 := by
    rcases h3_dvd_u with ⟨q, hq⟩
    rw [show (3 : EInt) = ⟨3, 0⟩ from rfl] at hq
    have hre : 3 ∣ u.re - 1 := ⟨q.re, by have := congrArg EInt.re hq; simpa using this⟩
    have him : 3 ∣ u.im := ⟨q.im, by have := congrArg EInt.im hq; simpa using this⟩
    rcases EInt.unit_mem hnorm_u with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals
      exfalso
      simp only [EInt.neg_re, EInt.one_re, EInt.omega_re, EInt.omega_im, EInt.neg_im,
        EInt.one_im, EInt.omega_sq, EInt.sub_re, EInt.sub_im] at hre him
      omega
  rw [hu, hu_one, mul_one]

private lemma choose_eq_m_add_one {t : ℕ} (hp : (7056 * t ^ 2 + 1092 * t + 43).Prime) :
    (((7056 * t ^ 2 + 1092 * t + 43 - 1) / 2).choose
      ((7056 * t ^ 2 + 1092 * t + 43 - 1) / 3) : ZMod (7056 * t ^ 2 + 1092 * t + 43)) =
    ((84 * t + 7 : ℕ) : ZMod (7056 * t ^ 2 + 1092 * t + 43)) + 1 := by
  set m := 84 * t + 7
  set p := 7056 * t ^ 2 + 1092 * t + 43
  haveI : Fact p.Prime := ⟨hp⟩
  have hm : m ^ 2 - m + 1 = p := m_sq_sub_m_add_one t
  have hm2 : 3 ≤ m := by dsimp [m]; omega
  have hp3 : 3 ∣ p - 1 := ⟨2352 * t ^ 2 + 364 * t + 14, by dsimp [p]; omega⟩
  have hp2 : p ≠ 2 := by dsimp [p]; omega
  have hp_gt : 3 < p := by dsimp [p]; omega
  let χ := cubicChar m p hm hm2 hp3
  let ρ := quadChar p hp2
  have htoZMod : EInt.toZMod m p hm (by omega) (jacobiSum χ ρ) = 0 := by
    rw [← jacobiSum_ringHomComp]
    change ∑ x : ZMod p,
      EInt.toZMod m p hm (by omega) (χ x) * EInt.toZMod m p hm (by omega) (ρ (1 - x)) = 0
    have hto1 : ∀ x : ZMod p,
        EInt.toZMod m p hm (by omega) (χ x) = x ^ ((p - 1) / 3) :=
      cubicChar_toZMod hm hm2 hp3 hp_gt
    have hto2 : ∀ x : ZMod p,
        EInt.toZMod m p hm (by omega) (ρ x) = x ^ ((p - 1) / 2) :=
      quadChar_toZMod hm hm2 hp2 hp_gt
    simp_rw [hto1, hto2]
    have hexp : ∀ x : ZMod p, (1 - x) ^ ((p - 1) / 2) =
        ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
          (((p - 1) / 2).choose k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k := by
      intro x
      rw [show (1 - x) = (-x) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, show (-x) ^ k = (-1 : ZMod p) ^ k * x ^ k by rw [← mul_pow]; ring_nf]
      ring
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_le : k ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hlt : (p - 1) / 3 + k < p - 1 := by dsimp [p] at *; omega
    have hsum_x : ∑ x : ZMod p, x ^ ((p - 1) / 3) *
        ((((p - 1) / 2).choose k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k) =
        (((p - 1) / 2).choose k : ZMod p) * (-1 : ZMod p) ^ k *
          ∑ x : ZMod p, x ^ ((p - 1) / 3 + k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_add]; ring
    rw [hsum_x, sum_pow_zmod_eq (by omega) hlt.le, if_neg hlt.ne, mul_zero]
  obtain ⟨u, hu⟩ := EInt.pi_dvd_of_toZMod_eq_zero hm (by omega) htoZMod
  have hnorm_J : EInt.norm (jacobiSum χ ρ) = p := norm_jacobiSum_cubic_quad hm hm2 hp3 hp2 hp_gt
  have hnorm_pi : EInt.norm (EInt.pi m) = p := by
    have h1 := EInt.pi_mul_pibar m p hm (by omega)
    rw [EInt.pibar, EInt.mul_conj] at h1
    have := congrArg EInt.re h1
    simp only [EInt.intCast_re, EInt.natCast_re] at this
    exact this
  have hnorm_u : EInt.norm u = 1 := by
    have hmul : (p : ℤ) * EInt.norm u = (p : ℤ) * 1 := by
      calc (p : ℤ) * EInt.norm u = EInt.norm (EInt.pi m) * EInt.norm u := by rw [hnorm_pi]
        _ = EInt.norm (EInt.pi m * u) := (EInt.norm_mul _ _).symm
        _ = EInt.norm (jacobiSum χ ρ) := by rw [← hu]
        _ = p := hnorm_J
        _ = (p : ℤ) * 1 := by ring
    exact mul_left_cancel₀ (by positivity : (p : ℤ) ≠ 0) hmul
  let modLam : EInt →+* ZMod 3 :=
    { toFun := fun x => (x.re : ZMod 3) + (x.im : ZMod 3)
      map_one' := by simp
      map_mul' := fun x y => by
        have h0 : (1 : ZMod 3) ^ 2 + 1 + 1 = 0 := by decide
        simp only [EInt.mul_re, EInt.mul_im, Int.cast_sub, Int.cast_mul, Int.cast_add]
        linear_combination -((x.im : ZMod 3) * (y.im : ZMod 3)) * h0
      map_zero' := by simp
      map_add' := fun x y => by simp only [EInt.add_re, EInt.add_im, Int.cast_add]; ring }
  have hρ1 : ρ ≠ 1 := by
    intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hp_odd : 2 ∣ p - 1 := ⟨3528 * t ^ 2 + 546 * t + 21, by dsimp [p]; omega⟩
    have hne : (g : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
      intro heq
      have hd : orderOf g ∣ (p - 1) / 2 := by
        rw [orderOf_dvd_iff_pow_eq_one]; ext; simpa using heq
      rw [hord] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have h1 := congrArg (fun f : MulChar (ZMod p) EInt => f (g : ZMod p)) h
    simp [ρ, quadChar, g.ne_zero, hne, MulChar.one_apply_coe] at h1
    have hre := congrArg EInt.re h1
    simp at hre
  have hmodLam_J : modLam (jacobiSum χ ρ) = -1 := by
    rw [jacobiSum, map_sum]
    have hterm : ∀ x : ZMod p, modLam (χ x * ρ (1 - x)) =
        modLam (ρ (1 - x)) - (if x = 0 then 1 else 0) := by
      intro x
      by_cases hx : x = 0
      · subst hx
        simp [χ, cubicChar, ρ, quadChar, modLam]
      · have hχ_mod : modLam (χ x) = 1 := by
          simp only [χ, cubicChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hx, ↓reduceIte]
          dsimp only [liftCubeRoot]
          split_ifs <;> decide
        rw [map_mul, hχ_mod, one_mul, if_neg hx, sub_zero]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hsum_ρ : ∑ x : ZMod p, ρ (1 - x) = 0 := by
      rw [show (∑ x : ZMod p, ρ (1 - x)) = ∑ x : ZMod p, ρ ((Equiv.subLeft 1) x) from rfl,
        (Equiv.subLeft 1).sum_comp ρ]
      exact MulChar.sum_eq_zero_of_ne_one hρ1
    have hsum_m : ∑ x : ZMod p, modLam (ρ (1 - x)) = 0 := by
      rw [← map_sum, hsum_ρ, map_zero]
    rw [hsum_m, zero_sub]
  have hmodLam_pi : modLam (EInt.pi m) = -1 := by
    simp only [modLam, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, EInt.pi, m]
    push_cast
    rw [show (84 : ZMod 3) = 0 by decide, show (7 : ZMod 3) = 1 by decide]
    ring
  have hmodLam_u : modLam u = 1 := by
    have heq := congrArg modLam hu
    rw [map_mul, hmodLam_J, hmodLam_pi] at heq
    linear_combination heq
  have h2_dvd_J : (2 : EInt) ∣ jacobiSum χ ρ + 1 := by
    have hχ1 : χ ≠ 1 := cubicChar_ne_one hm hm2 hp3
    have hsum_χ : ∑ x : ZMod p, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ1
    have hsplit : jacobiSum χ ρ + 1 =
        ∑ x ∈ Finset.univ \ {1}, χ x * (ρ (1 - x) - 1) := by
      rw [jacobiSum, Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ (1 : ZMod p)),
        sub_self, ρ.map_zero, mul_zero, add_zero]
      have hsub : ∑ x ∈ Finset.univ \ {(1 : ZMod p)}, χ x = -1 := by
        have := Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ (1 : ZMod p)) χ
        rw [hsum_χ, χ.map_one] at this
        linear_combination -this
      have hsum_mul : ∑ x ∈ Finset.univ \ {(1 : ZMod p)}, χ x * (ρ (1 - x) - 1) =
          ∑ x ∈ Finset.univ \ {(1 : ZMod p)}, χ x * ρ (1 - x) -
            ∑ x ∈ Finset.univ \ {(1 : ZMod p)}, χ x := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [hsum_mul, hsub]
      ring
    rw [hsplit]
    refine Finset.dvd_sum fun x hx => ?_
    have hx1 : 1 - x ≠ 0 := by
      have := (Finset.mem_sdiff.mp hx).2
      rw [Finset.mem_singleton] at this
      exact sub_ne_zero.mpr (Ne.symm this)
    have h2ρ : (2 : EInt) ∣ ρ (1 - x) - 1 := by
      simp only [ρ, quadChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hx1, ↓reduceIte]
      split_ifs
      · exact ⟨0, by ring⟩
      · exact ⟨-1, by ring⟩
    exact dvd_mul_of_dvd_right h2ρ (χ x)
  have h2_dvd_pi : (2 : EInt) ∣ EInt.pi m + 1 := by
    refine ⟨⟨0, (42 * t + 3 : ℤ)⟩, ?_⟩
    rw [show (2 : EInt) = ⟨2, 0⟩ from rfl]
    apply EInt.ext <;> simp [EInt.pi, m] <;> ring
  have h2_dvd_u : (2 : EInt) ∣ u - 1 := by
    rcases h2_dvd_J with ⟨q1, hq1⟩
    rcases h2_dvd_pi with ⟨q2, hq2⟩
    have hpi_neg : EInt.pi m = 2 * q2 - 1 := by linear_combination hq2
    have hJ_neg : jacobiSum χ ρ = 2 * q1 - 1 := by linear_combination hq1
    have h1 : (2 * q2 - 1) * u = 2 * q1 - 1 := by rw [← hpi_neg, ← hJ_neg, hu]
    exact ⟨q2 * u - q1, by linear_combination -h1⟩
  have hu_one : u = 1 := by
    rcases h2_dvd_u with ⟨q, hq⟩
    rw [show (2 : EInt) = ⟨2, 0⟩ from rfl] at hq
    have h2re : 2 ∣ u.re - 1 := ⟨q.re, by have := congrArg EInt.re hq; simpa using this⟩
    have h2im : 2 ∣ u.im := ⟨q.im, by have := congrArg EInt.im hq; simpa using this⟩
    rcases EInt.unit_mem hnorm_u with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; simp [modLam] at hmodLam_u; exact absurd hmodLam_u (by decide)
    · exfalso
      simp only [EInt.omega_re, EInt.omega_im] at h2re h2im
      omega
    · exfalso; simp [modLam] at hmodLam_u; exact absurd hmodLam_u (by decide)
    · exfalso
      simp only [EInt.omega_sq, EInt.sub_re, EInt.sub_im, EInt.neg_re, EInt.one_re,
        EInt.omega_re, EInt.neg_im, EInt.one_im, EInt.omega_im] at h2re h2im
      omega
    · exfalso
      simp [modLam, EInt.omega_sq] at hmodLam_u
  have hJ_eq : jacobiSum χ ρ = EInt.pi m := by rw [hu, hu_one, mul_one]
  have hJ_inv : jacobiSum χ⁻¹ ρ = EInt.pibar m := by
    have hρ_conj : ρ = ρ.ringHomComp EInt.conj := by
      ext x
      simp only [MulChar.ringHomComp_apply, ρ, quadChar, MulChar.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, x.ne_zero, ↓reduceIte]
      split_ifs <;> simp
    rw [cubicChar_inv_eq_conj hm hm2 hp3, hρ_conj, jacobiSum_ringHomComp, hJ_eq]
    rfl
  have hZMod_rhs : EInt.toZMod m p hm (by omega) (EInt.pibar m) = -(((m : ZMod p) + 1)) := by
    simp only [EInt.toZMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, EInt.pibar,
      EInt.conj_re, EInt.conj_im, EInt.pi]
    have h0 : (m ^ 2 - m + 1 : ℤ) = (p : ℤ) := by
      have hle : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
      zify [hle] at hm; exact hm
    have h2 : ((m : ZMod p) ^ 2 - (m : ZMod p) + 1) = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod p) h0
      push_cast at this
      rw [ZMod.natCast_self] at this
      exact this
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    linear_combination h2
  have hZMod_lhs : EInt.toZMod m p hm (by omega) (jacobiSum χ⁻¹ ρ) =
      -(((p - 1) / 2).choose ((p - 1) / 3) : ZMod p) := by
    rw [← jacobiSum_ringHomComp]
    change ∑ x : ZMod p,
      EInt.toZMod m p hm (by omega) (χ⁻¹ x) * EInt.toZMod m p hm (by omega) (ρ (1 - x)) = _
    have hto1 : ∀ x : ZMod p,
        EInt.toZMod m p hm (by omega) (χ⁻¹ x) = x ^ (2 * ((p - 1) / 3)) :=
      cubicChar_inv_toZMod hm hm2 hp3 hp_gt
    have hto2 : ∀ x : ZMod p,
        EInt.toZMod m p hm (by omega) (ρ x) = x ^ ((p - 1) / 2) :=
      quadChar_toZMod hm hm2 hp2 hp_gt
    simp_rw [hto1, hto2]
    have hexp : ∀ x : ZMod p, (1 - x) ^ ((p - 1) / 2) =
        ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
          (((p - 1) / 2).choose k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k := by
      intro x
      rw [show (1 - x) = (-x) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, show (-x) ^ k = (-1 : ZMod p) ^ k * x ^ k by rw [← mul_pow]; ring_nf]
      ring
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    let j := (p - 1) / 3
    have hj_mem : j ∈ Finset.range ((p - 1) / 2 + 1) := by
      rw [Finset.mem_range]; dsimp [j, p]; omega
    have hsingle : ∀ k ∈ Finset.range ((p - 1) / 2 + 1), k ≠ j →
        ∑ x : ZMod p, x ^ (2 * j) *
          ((((p - 1) / 2).choose k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k) = 0 := by
      intro k hk hne
      have hk_le : k ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpos : 0 < 2 * j + k := by dsimp [j, p] at *; omega
      by_cases hle : 2 * j + k ≤ p - 1
      · have hsum_x : ∑ x : ZMod p, x ^ (2 * j) *
            ((((p - 1) / 2).choose k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k) =
            (((p - 1) / 2).choose k : ZMod p) * (-1 : ZMod p) ^ k *
              ∑ x : ZMod p, x ^ (2 * j + k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [pow_add]; ring
        have hne_p1 : 2 * j + k ≠ p - 1 := by dsimp [j] at *; omega
        rw [hsum_x, sum_pow_zmod_eq hpos hle, if_neg hne_p1, mul_zero]
      · have hgt : p - 1 < 2 * j + k := by omega
        have hred : 0 < 2 * j + k - (p - 1) ∧ 2 * j + k - (p - 1) < p - 1 := by
          dsimp [j, p] at *; omega
        have hpow_eq : ∀ x : ZMod p, x ^ (2 * j + k) = x ^ (2 * j + k - (p - 1)) := by
          intro x
          by_cases hx0 : x = 0
          · subst hx0; rw [zero_pow hpos.ne', zero_pow hred.1.ne']
          · have : x ^ (2 * j + k) = x ^ ((2 * j + k - (p - 1)) + (p - 1)) := by
              congr 1; omega
            rw [this, pow_add, ZMod.pow_card_sub_one_eq_one hx0, mul_one]
        have hsum_x : ∑ x : ZMod p, x ^ (2 * j) *
            ((((p - 1) / 2).choose k : ZMod p) * (-1 : ZMod p) ^ k * x ^ k) =
            (((p - 1) / 2).choose k : ZMod p) * (-1 : ZMod p) ^ k *
              ∑ x : ZMod p, x ^ (2 * j + k - (p - 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hpow_eq, pow_add]; ring
        rw [hsum_x, sum_pow_zmod_eq hred.1 hred.2.le, if_neg hred.2.ne, mul_zero]
    rw [Finset.sum_eq_single j hsingle (fun hj => absurd hj_mem hj)]
    have hsum_j : ∑ x : ZMod p, x ^ (2 * j) *
        ((((p - 1) / 2).choose j : ZMod p) * (-1 : ZMod p) ^ j * x ^ j) =
        (((p - 1) / 2).choose j : ZMod p) * (-1 : ZMod p) ^ j *
          ∑ x : ZMod p, x ^ (2 * j + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_add]; ring
    have h3j : 2 * j + j = p - 1 := by dsimp [j]; omega
    have heven_j : Even j := by
      dsimp [j]
      refine ⟨1176 * t ^ 2 + 182 * t + 7, ?_⟩
      dsimp [p]; omega
    rw [hsum_j, h3j, sum_pow_zmod_eq (by dsimp [p]; omega) le_rfl, if_pos rfl,
      heven_j.neg_one_pow, mul_one, mul_neg_one]
  have hcomb := congrArg (EInt.toZMod m p hm (by omega)) hJ_inv
  rw [hZMod_lhs, hZMod_rhs] at hcomb
  linear_combination -hcomb

private lemma zmod7_omega_ne_one : EInt.toZMod7 EInt.omega ≠ 1 := by decide
private lemma zmod7_omega_sq_ne_one : EInt.toZMod7 (EInt.omega ^ 2) ≠ 1 := by decide
private lemma zmod7_one_ne_two : EInt.toZMod7 1 ≠ 2 := by decide
private lemma zmod7_omega_sq_ne_two : EInt.toZMod7 (EInt.omega ^ 2) ≠ 2 := by decide
private lemma zmod7_84_eq : (84 : ZMod 7) = 0 := by decide
private lemma zmod7_pi_val : (-1 + (7 - 1) * 2 : ZMod 7) = 4 := by decide
private lemma zmod7_sq_val : ((1 * 4 : ZMod 7) ^ 2) = 2 := by decide

private lemma seven_pow_div_six_eq {t : ℕ} (hp : (7056 * t ^ 2 + 1092 * t + 43).Prime) :
    (7 : ZMod (7056 * t ^ 2 + 1092 * t + 43)) ^ ((7056 * t ^ 2 + 1092 * t + 43 - 1) / 6) =
    ((84 * t + 7 : ℕ) : ZMod (7056 * t ^ 2 + 1092 * t + 43)) := by
  set m := 84 * t + 7
  set p := 7056 * t ^ 2 + 1092 * t + 43
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hm : m ^ 2 - m + 1 = p := m_sq_sub_m_add_one t
  have hm2 : 3 ≤ m := by dsimp [m]; omega
  have hp3 : 3 ∣ p - 1 := p_sub_one_dvd_three t
  have hp6 : 6 ∣ p - 1 := ⟨1176 * t ^ 2 + 182 * t + 7, by dsimp [p]; omega⟩
  have hp2 : p ≠ 2 := by dsimp [p]; omega
  have hp_gt : 3 < p := by dsimp [p]; omega
  let χ := cubicChar m p hm hm2 hp3
  let χ7 : MulChar (ZMod p) (ZMod 7) := χ.ringHomComp EInt.toZMod7
  have hchar7p : ringChar (ZMod 7) ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ZMod.ringChar_zmod_n]
    dsimp [p]; omega
  let ψ := AddChar.FiniteField.primitiveChar (ZMod p) (ZMod 7) hchar7p
  let FF' := CyclotomicField ψ.n (ZMod 7)
  let ι : ZMod 7 →+* FF' := algebraMap (ZMod 7) FF'
  have hι_inj : Function.Injective ι := RingHom.injective ι
  let χ' : MulChar (ZMod p) FF' := χ7.ringHomComp ι
  have hχ7_ne : χ7 ≠ 1 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hg_ne : (g : ZMod p) ^ ((p - 1) / 3) ≠ 1 := by
      intro heq
      have hd : orderOf g ∣ (p - 1) / 3 := by
        rw [orderOf_dvd_iff_pow_eq_one]; ext; simpa using heq
      rw [hord] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hmem : χ (g : ZMod p) = EInt.omega ∨ χ (g : ZMod p) = EInt.omega ^ 2 := by
      have h1 : χ (g : ZMod p) ≠ 1 := by
        intro h
        have := congrArg (EInt.toZMod m p hm (by omega)) h
        rw [cubicChar_toZMod hm hm2 hp3 hp_gt, map_one] at this
        exact hg_ne this
      simp only [χ, cubicChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, g.ne_zero,
        ↓reduceIte, liftCubeRoot] at h1 ⊢
      split_ifs at h1 ⊢
      · contradiction
      · left; rfl
      · right; rfl
    intro heq
    have := congrArg (fun f : MulChar (ZMod p) (ZMod 7) => f (g : ZMod p)) heq
    rw [MulChar.one_apply_coe] at this
    rcases hmem with h | h
    · have hval : χ7 (g : ZMod p) = EInt.toZMod7 EInt.omega := by simp [χ7, h]
      rw [hval] at this
      exact zmod7_omega_ne_one this
    · have hval : χ7 (g : ZMod p) = EInt.toZMod7 (EInt.omega ^ 2) := by simp [χ7, h]
      rw [hval] at this
      exact zmod7_omega_sq_ne_one this
  have hχ'_ne : χ' ≠ 1 := (MulChar.ringHomComp_ne_one_iff hι_inj).mpr hχ7_ne
  have hχ'_pow3 : χ' ^ 3 = 1 := by
    ext x
    have h3x : (χ' ^ 3) (x : ZMod p) = χ' (x : ZMod p) ^ 3 := by
      rw [pow_three, MulChar.mul_apply, MulChar.mul_apply, pow_three]
    rw [h3x, MulChar.one_apply_coe]
    simp only [χ', χ7, MulChar.ringHomComp_apply]
    rw [← map_pow, ← map_pow]
    have h3 : χ (x : ZMod p) ^ 3 = 1 := by
      have hpow := congrArg (fun f : MulChar (ZMod p) EInt => f (x : ZMod p))
        (cubicChar_pow_three hm hm2 hp3)
      rw [pow_three, MulChar.mul_apply, MulChar.mul_apply, ← pow_three, MulChar.one_apply_coe] at hpow
      exact hpow
    rw [h3, map_one, map_one]
  have hord_χ' : orderOf χ' = 3 := by
    have hdvd : orderOf χ' ∣ 3 := orderOf_dvd_of_pow_eq_one hχ'_pow3
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hχ'_ne
    · exact h3
  haveI hcharFF' : CharP FF' 7 := ⟨fun n => by
    rw [← map_natCast ι, hι_inj.eq_iff' (map_zero ι), ZMod.natCast_eq_zero_iff]⟩
  have hcard_ne : (Fintype.card (ZMod p) : FF') ≠ 0 := by
    rw [ZMod.card]
    have hp7 : p % 7 = 1 := by dsimp [p]; omega
    intro h0
    rw [CharP.cast_eq_zero_iff FF' 7] at h0
    have := Nat.dvd_iff_mod_eq_zero.mp h0
    omega
  have hg_ne0 : gaussSum χ' ψ.char ≠ 0 :=
    gaussSum_ne_zero_of_nontrivial hcard_ne hχ'_ne ψ.prim
  have hg_pow3 : gaussSum χ' ψ.char ^ 3 = (p : FF') * jacobiSum χ' χ' := by
    have h := gaussSum_pow_eq_prod_jacobiSum (χ := χ') (ψ := ψ.char) (by omega) ψ.prim
    rw [hord_χ'] at h
    have hm1 : χ' (-1) = 1 := by
      dsimp only [χ', χ7, χ]
      rw [MulChar.ringHomComp_apply, MulChar.ringHomComp_apply, cubicChar_neg_one hm hm2 hp3 hp6,
        map_one, map_one]
    have hprod : ∏ i ∈ Finset.Ico 1 (3 - 1), jacobiSum χ' (χ' ^ i) = jacobiSum χ' χ' := by
      have : Finset.Ico 1 (3 - 1) = {1} := by decide
      rw [this, Finset.prod_singleton, pow_one]
    rw [hm1, one_mul, ZMod.card, hprod] at h
    exact h
  have hg_pow7_lhs : gaussSum χ' ψ.char ^ 7 =
      gaussSum χ' ψ.char * ((p : FF') * jacobiSum χ' χ') ^ 2 := by
    calc gaussSum χ' ψ.char ^ 7 = gaussSum χ' ψ.char * (gaussSum χ' ψ.char ^ 3) ^ 2 := by ring
      _ = gaussSum χ' ψ.char * ((p : FF') * jacobiSum χ' χ') ^ 2 := by rw [hg_pow3]
  have h7_ne : (7 : ZMod p) ≠ 0 := by
    intro h0
    change ((7 : ℕ) : ZMod p) = 0 at h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by decide) h0
    dsimp [p] at this; omega
  let u7 : (ZMod p)ˣ := Units.mk0 (7 : ZMod p) h7_ne
  have hψ7 : ψ.char ^ 7 = ψ.char.mulShift u7 := by
    ext x
    rw [AddChar.pow_apply, AddChar.mulShift_apply, Units.val_mk0,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_ofNat, mul_comm]
  have hχ7_pow : χ' ^ 7 = χ' := by
    calc χ' ^ 7 = χ' ^ (3 * 2 + 1) := rfl
      _ = (χ' ^ 3) ^ 2 * χ' := by rw [pow_add, pow_mul, pow_one]
      _ = 1 ^ 2 * χ' := by rw [hχ'_pow3]
      _ = χ' := by rw [one_pow, one_mul]
  have hg_pow7_rhs : gaussSum χ' ψ.char ^ 7 = χ'⁻¹ u7 * gaussSum χ' ψ.char := by
    rw [gaussSum_frob 7 χ' ψ.char, hχ7_pow, hψ7, gaussSum_mulShift_eq]
  have heq_FF' : χ'⁻¹ (7 : ZMod p) = ((p : FF') * jacobiSum χ' χ') ^ 2 := by
    apply mul_right_cancel₀ hg_ne0
    calc χ'⁻¹ (7 : ZMod p) * gaussSum χ' ψ.char
        = χ'⁻¹ u7 * gaussSum χ' ψ.char := rfl
      _ = gaussSum χ' ψ.char ^ 7 := hg_pow7_rhs.symm
      _ = gaussSum χ' ψ.char * ((p : FF') * jacobiSum χ' χ') ^ 2 := hg_pow7_lhs
      _ = ((p : FF') * jacobiSum χ' χ') ^ 2 * gaussSum χ' ψ.char := by ring
  have hJ_pi := jacobiSum_cubic_eq_pi hp
  have heq_7 : χ7⁻¹ (7 : ZMod p) = ((p : ZMod 7) * EInt.toZMod7 (EInt.pi m)) ^ 2 := by
    apply hι_inj
    have hl : ι (χ7⁻¹ (7 : ZMod p)) = χ'⁻¹ (7 : ZMod p) := by
      rw [show χ' = χ7.ringHomComp ι from rfl, MulChar.ringHomComp_inv χ7 ι,
        MulChar.ringHomComp_apply]
    have hsub : ι (EInt.toZMod7 (jacobiSum χ χ)) = jacobiSum χ' χ' := by
      rw [← jacobiSum_ringHomComp, ← jacobiSum_ringHomComp]
    have hr : ι ((p : ZMod 7) * EInt.toZMod7 (EInt.pi m)) ^ 2 =
        ((p : FF') * jacobiSum χ' χ') ^ 2 := by
      rw [map_mul, map_natCast, ← hJ_pi, hsub]
    rw [← hl, ← hr, ← map_pow] at heq_FF'
    exact heq_FF'
  have hrhs_7 : ((p : ZMod 7) * EInt.toZMod7 (EInt.pi m)) ^ 2 = (2 : ZMod 7) := by
    have hp7 : (p : ZMod 7) = 1 := by
      rw [← ZMod.natCast_mod]
      have : p % 7 = 1 := by dsimp [p]; omega
      rw [this]; rfl
    have hpi7 : EInt.toZMod7 (EInt.pi m) = 4 := by
      simp only [EInt.toZMod7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, EInt.pi, m]
      push_cast
      rw [zmod7_84_eq, zero_mul, zero_add]
      exact zmod7_pi_val
    rw [hp7, hpi7]
    exact zmod7_sq_val
  rw [hrhs_7] at heq_7
  have hχ7_inv : χ⁻¹ (7 : ZMod p) = EInt.omega := by
    have hmem : χ⁻¹ (7 : ZMod p) = 1 ∨ χ⁻¹ (7 : ZMod p) = EInt.omega ∨
        χ⁻¹ (7 : ZMod p) = EInt.omega ^ 2 := by
      rw [cubicChar_inv_eq_conj hm hm2 hp3, MulChar.ringHomComp_apply]
      have h7z : (7 : ZMod p) ≠ 0 := h7_ne
      simp only [χ, cubicChar, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, h7z, ↓reduceIte]
      dsimp only [liftCubeRoot]
      split_ifs
      · left; simp
      · right; right; exact EInt.conj_omega
      · right; left; exact EInt.conj_omega_sq
    have hto : EInt.toZMod7 (χ⁻¹ (7 : ZMod p)) = 2 := by
      simpa [χ7, MulChar.ringHomComp_inv] using heq_7
    rcases hmem with h | h | h
    · rw [h] at hto; exact absurd hto zmod7_one_ne_two
    · exact h
    · rw [h] at hto; exact absurd hto zmod7_omega_sq_ne_two
  have hχ_7 : χ (7 : ZMod p) = EInt.omega ^ 2 := by
    have hmul : χ (7 : ZMod p) * χ⁻¹ (7 : ZMod p) = 1 := by
      have h1 := congrArg (fun f : MulChar (ZMod p) EInt => f (Units.mk0 7 h7_ne : ZMod p))
        (mul_inv_cancel χ)
      rwa [MulChar.mul_apply, MulChar.one_apply_coe] at h1
    rw [hχ7_inv] at hmul
    calc χ (7 : ZMod p) = χ (7 : ZMod p) * 1 := by ring
      _ = χ (7 : ZMod p) * EInt.omega ^ 3 := by rw [EInt.omega_cube]
      _ = (χ (7 : ZMod p) * EInt.omega) * EInt.omega ^ 2 := by ring
      _ = EInt.omega ^ 2 := by rw [hmul, one_mul]
  have hpow_div3 : (7 : ZMod p) ^ ((p - 1) / 3) = (m : ZMod p) ^ 2 := by
    have h := congrArg (EInt.toZMod m p hm (by omega)) hχ_7
    rw [cubicChar_toZMod hm hm2 hp3 hp_gt] at h
    rw [h]
    simp only [map_pow, EInt.toZMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      EInt.omega_re, EInt.omega_im, Int.cast_zero, Int.cast_one, zero_add, one_mul]
    ring
  have hp4 : p % 4 = 3 := by dsimp [p]; omega
  have hnon_sq : ¬ IsSquare (7 : ZMod p) := by
    change ¬ IsSquare ((7 : ℕ) : ZMod p)
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 7) hp4 (by decide)
      (by dsimp [p]; omega)]
    intro hsq
    exact hsq ⟨1, by
      have : (p : ZMod 7) = 1 := by
        rw [← ZMod.natCast_mod, show p % 7 = 1 by dsimp [p]; omega]; rfl
      rw [this]; ring⟩
  have h7_20 : (7 : ZMod p) ≠ 0 := h7_ne
  have hpow_div2 : (7 : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have hdiv : p / 2 = (p - 1) / 2 := by omega
    rw [← hdiv]
    exact (ZMod.pow_div_two_eq_neg_one_or_one p h7_20).resolve_left
      (fun h => hnon_sq ((ZMod.euler_criterion p h7_20).mpr h))
  let s := (7 : ZMod p) ^ ((p - 1) / 6)
  have hs2 : s ^ 2 = (m : ZMod p) ^ 2 := by
    dsimp [s]
    rw [← pow_mul, show (p - 1) / 6 * 2 = (p - 1) / 3 by omega, hpow_div3]
  have hs3 : s ^ 3 = -1 := by
    dsimp [s]
    rw [← pow_mul, show (p - 1) / 6 * 3 = (p - 1) / 2 by omega, hpow_div2]
  have hm3 : (m : ZMod p) ^ 3 = -1 := by
    have h0 : (m ^ 2 - m + 1 : ℤ) = (p : ℤ) := by
      have hle : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
      zify [hle] at hm; exact hm
    have h2 : ((m : ZMod p) ^ 2 - (m : ZMod p) + 1) = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod p) h0
      push_cast at this
      rw [ZMod.natCast_self] at this
      exact this
    linear_combination ((m : ZMod p) + 1) * h2
  have hfac : (s - (m : ZMod p)) * (s + (m : ZMod p)) = 0 := by
    linear_combination hs2
  rcases mul_eq_zero.mp hfac with hsm | hsnm
  · exact sub_eq_zero.mp hsm
  · exfalso
    have hsm_neg : s = -(m : ZMod p) := eq_neg_of_add_eq_zero_left hsnm
    have hcontr : (-1 : ZMod p) = 1 := by
      calc (-1 : ZMod p) = s ^ 3 := hs3.symm
        _ = (-(m : ZMod p)) ^ 3 := by rw [hsm_neg]
        _ = -((m : ZMod p) ^ 3) := by ring
        _ = -(-1) := by rw [hm3]
        _ = 1 := by ring
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -hcontr
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by decide) h2
    dsimp [p] at this; omega

end MainCongruence

end A399358H2Proof

theorem OMA.solution : OMA.R_oeis_a399358_R1.H2 := by
  intro t
  dsimp only
  intro hp
  set m := 84 * t + 7
  set p := 7056 * t ^ 2 + 1092 * t + 43
  have hc := A399358H2Proof.choose_eq_m_add_one hp
  have hs := A399358H2Proof.seven_pow_div_six_eq hp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  change (((p - 1) / 2).choose ((p - 1) / 3) : ZMod p) * (7 : ZMod p) ^ ((p - 1) / 6) =
    (168 * (t : ZMod p) + 13)
  rw [hc, hs]
  have h0 : ((m : ℤ) ^ 2 - (m : ℤ) + 1) = (p : ℤ) := by
    dsimp [m, p]
    ring
  have h2 : ((m : ZMod p) ^ 2 - (m : ZMod p) + 1) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) h0
    push_cast at this
    rw [ZMod.natCast_self] at this
    exact this
  have h168 : (168 * (t : ZMod p) + 13) = 2 * (m : ZMod p) - 1 := by
    dsimp [m]; push_cast; ring
  rw [h168]
  linear_combination h2

