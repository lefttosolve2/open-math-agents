import OMAStatements.S_oeis_a357508

/-!
Peter Bala's congruence, for the full family
C((m+2)n,(k+1)n) - C(m,k) C((m+2)n,n), 0 ≤ k ≤ m.

The factorial split and the unit pairing are adapted from the merged
A357508 proof (Claude Opus 5.5 and Codex). Here the fourth moment is
annihilated by 15, so one lost p suffices even at (p,r)=(5,2).
A product recurrence transports one common first-order correction
through binomial coefficients of arbitrary shape. Its dependence on
the two lower indices cancels by the elementary pointed-subset identity.
-/

namespace BalaFamily

open Finset

def unitBlock (p q b : ℕ) : ℕ := ∏ i ∈ (Finset.Icc 1 q).filter (fun i => ¬ p ∣ i), (b * q + i)

/-- `(m + n)! = m! * ∏_{i=1}^n (m + i)`. -/
lemma factorial_add_eq (m n : ℕ) : (m + n).factorial = m.factorial * ∏ i ∈ Finset.Icc 1 n, (m + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, ← Nat.add_assoc,
      Nat.factorial_succ]
    ring

/-- Multiples of `p` in `[1, p*N]` contribute `p^N * ∏_{m=1}^N (aN + m)`. -/
lemma step (p N a : ℕ) (hp : 0 < p) :
    ∏ i ∈ Finset.Icc 1 (p * N), (a * (p * N) + i)
      = p ^ N * (∏ m ∈ Finset.Icc 1 N, (a * N + m)) * unitBlock p (p * N) a := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * N)) (fun i => p ∣ i)]
  unfold unitBlock
  congr 1
  have himg : (Finset.Icc 1 (p * N)).filter (fun i => p ∣ i) = (Finset.Icc 1 N).image (fun m => p * m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at h1
        · exact h
      · exact Nat.le_of_mul_le_mul_left h2 hp
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by nlinarith, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p m⟩
  rw [himg, Finset.prod_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  have : ∀ m ∈ Finset.Icc 1 N, a * (p * N) + p * m = p * (a * N + m) := fun m _ => by ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel]

/-- `(k q)! = p^(k N) (k N)! ∏_{j<k} U_j` with `q = p N`. -/
lemma factorial_blocks (p N : ℕ) (hp : 0 < p) (k : ℕ) :
    (k * (p * N)).factorial
      = p ^ (k * N) * (k * N).factorial * ∏ j ∈ Finset.range k, unitBlock p (p * N) j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * (p * N) = k * (p * N) + p * N by ring, factorial_add_eq, ih, step p N k hp,
      show (k + 1) * N = k * N + N by ring, factorial_add_eq, Finset.prod_range_succ, pow_add]
    ring
lemma prod_quad {R : Type*} [CommRing R] {α : Type*}
    (s : Finset α) (f : α → R) (x : R) (hx : x ^ 3 = 0) :
    2 * (∏ i ∈ s, (1 + x * f i)) =
      2 + 2 * x * (∑ i ∈ s, f i) +
        x ^ 2 * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [← mul_assoc, mul_comm (2 : R), mul_assoc, ih]
    linear_combination (f a * ((∑ i ∈ s, f i)^2 - ∑ i ∈ s, f i ^ 2)) * hx

lemma mul_pow_eq_zero {p a m r : ℕ} [NeZero (p^m)] (hr : r ≤ m)
    (h : m ≤ a + r) (z : ZMod (p^m))
    (hz : ZMod.castHom (pow_dvd_pow p hr) (ZMod (p^r)) z = 0) :
    (p : ZMod (p^m)) ^ a * z = 0 := by
  have hv : (z.val : ZMod (p^m)) = z := by simp [ZMod.natCast_val]
  rw [← hv, map_natCast, ZMod.natCast_eq_zero_iff] at hz
  rw [← hv, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  apply (pow_dvd_pow p h).trans
  rw [pow_add]
  exact Nat.mul_dvd_mul_left _ hz

lemma cast_pow_zero {p m a : ℕ} (h : m ≤ a) :
    (p : ZMod (p^m)) ^ a = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow _ h

lemma zmod_hom_inv {m n : ℕ} (h : n ∣ m) (a : ZMod m) (ha : IsUnit a) :
    ZMod.castHom h (ZMod n) a⁻¹ = (ZMod.castHom h (ZMod n) a)⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← map_mul, ZMod.mul_inv_of_unit _ ha, map_one]


-- Dilation gives an annihilator even when the scalar is not a unit.
lemma moment {p r : ℕ} [NeZero (p^r)] (hp : p.Prime)
    (hr : 0 < r) (h5 : 5 ≤ p) (j : ℕ) :
    ((2 : ZMod (p^r))^j-1) * (∑ i : (ZMod (p^r))ˣ, (↑i⁻¹ : ZMod (p^r))^j) = 0 := by
  let G := (ZMod (p^r))ˣ
  let c : G := ((ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))).unit
  have he := Equiv.sum_comp (Equiv.mulLeft c) (fun i : G => (↑i : ZMod (p^r))^j)
  change (∑ i : G, ((↑c : ZMod (p^r)) * ↑i)^j) = _ at he
  change (2^j-1) * ∑ i : G, (↑((Equiv.inv G) i) : ZMod (p^r))^j = 0
  rw [Equiv.sum_comp (Equiv.inv G) (fun i : G => (↑i : ZMod (p^r))^j), sub_mul, one_mul]
  have h2 : (↑c : ZMod (p^r)) = 2 := rfl
  simp only [h2, mul_pow, ← mul_sum] at he
  exact sub_eq_zero.mpr he

lemma small {p n r : ℕ} (hp : p.Prime) (hr : 0 < r) (hn : 0 < n) (h : n < p) :
    IsUnit (n : ZMod (p^r)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr (Nat.not_dvd_of_pos_of_lt hn h)

section Modular

variable {p r m : ℕ} [NeZero (p^r)] [NeZero (p^m)]

private def rep (i : (ZMod (p^r))ˣ) : ℕ := (↑i : ZMod (p^r)).val

lemma rep_lt (i : (ZMod (p^r))ˣ) : rep i < p^r := ZMod.val_lt _

lemma rep_not_dvd (hp : p.Prime) (hr : 0 < r) (i : (ZMod (p^r))ˣ) :
    ¬ p ∣ rep i := by
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mp
  simp [rep, ZMod.natCast_val, i.isUnit]

lemma rep_neg (hp : p.Prime) (hr : 0 < r) (i : (ZMod (p^r))ˣ) :
    rep (-i) = p^r - rep i := by
  have hi : (↑i : ZMod (p^r)) ≠ 0 := by
    intro hz
    exact rep_not_dvd hp hr i (by simp [rep, hz])
  have : NeZero (↑i : ZMod (p^r)) := ⟨hi⟩
  simp only [rep, Units.val_neg, ZMod.val_neg_of_ne_zero]

private def lift (i : (ZMod (p^r))ˣ) : ZMod (p^m) := rep i

private def Q (p r m : ℕ) : ZMod (p^m) := (p : ZMod (p^m)) ^ r

omit [NeZero (p^m)] in
lemma lift_unit (hp : p.Prime) (hr : 0 < r) (hm : 0 < m)
    (i : (ZMod (p^r))ˣ) : IsUnit (lift i : ZMod (p^m)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).mpr (rep_not_dvd hp hr i)

omit [NeZero (p^m)] in
lemma lift_add_neg (hp : p.Prime) (hr : 0 < r) (i : (ZMod (p^r))ˣ) :
    lift i + lift (-i) = Q p r m := by
  rw [lift, lift, Q, ← Nat.cast_pow, ← Nat.cast_add, rep_neg hp hr]
  congr 1
  have := rep_lt i
  omega

private def D (i : (ZMod (p^r))ˣ) : ZMod (p^m) := (lift i * lift (-i))⁻¹

omit [NeZero (p^m)] in
lemma red_lift (hrm : r ≤ m) (i : (ZMod (p^r))ˣ) :
    ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) (lift i : ZMod (p^m)) = ↑i := by
  simp [lift, rep, ZMod.natCast_val]

omit [NeZero (p^m)] in
lemma red_D (hp : p.Prime) (hr : 0 < r) (hm : 0 < m) (hrm : r ≤ m)
    (i : (ZMod (p^r))ˣ) :
    ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) (D i : ZMod (p^m)) =
      -((↑i⁻¹ : ZMod (p^r))^2) := by
  rw [D, zmod_hom_inv _ _ ((lift_unit hp hr hm i).mul (lift_unit hp hr hm (-i)))]
  rw [map_mul, red_lift hrm i, red_lift hrm (-i), Units.val_neg]
  apply ZMod.inv_eq_of_mul_eq_one
  calc
    _ = ((↑i : ZMod (p^r)) * ↑i⁻¹)^2 := by ring
    _ = 1 := by simp

omit [NeZero (p^m)] in
lemma red_sum_D (hp : p.Prime) (h5 : 5 ≤ p) (hr : 0 < r) (hm : 0 < m)
    (hrm : r ≤ m) :
    ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) (∑ i : (ZMod (p^r))ˣ, (D i : ZMod (p^m))) = 0 := by
  rw [map_sum]
  simp_rw [red_D hp hr hm hrm]

  rw [sum_neg_distrib, neg_eq_zero]
  apply (small hp hr (by decide : 0 < 3) (by omega)).mul_left_cancel
  rw [mul_zero]
  have he := moment hp hr h5 2
  rw [show (2 : ZMod (p^r))^2-1 = (3:ℕ) by push_cast; ring] at he
  exact he

omit [NeZero (p^m)] in
lemma fourth (hp : p.Prime) (h5 : 5 ≤ p) (hr : 0 < r) (hm : 0 < m) (h : r ≤ m) :
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p^r))
      ((p : ZMod (p^m))^(if p = 5 then 1 else 0) * ∑ i : (ZMod (p^r))ˣ, (D i : ZMod (p^m))^2) = 0 := by
  rw [map_mul, map_pow, map_natCast, map_sum]
  simp_rw [map_pow, red_D hp hr hm h, neg_sq, ← pow_mul]
  have he := moment hp hr h5 4
  rw [show (2 : ZMod (p^r))^4-1 = ((3:ℕ):ZMod (p^r))*((5:ℕ):ZMod (p^r)) by push_cast; ring, mul_assoc] at he
  have h' := (small hp hr (by decide : 0 < 3) (by omega)).mul_left_cancel (he.trans (mul_zero _).symm)
  by_cases hq : p = 5
  · subst p; simpa using h'
  rw [if_neg hq, pow_zero, one_mul]
  exact (small hp hr (by decide : 0 < 5) (by omega)).mul_left_cancel (h'.trans (mul_zero _).symm)

private def B (p r m b : ℕ) [NeZero (p^r)] : ZMod (p^m) :=
  ∏ i : (ZMod (p^r))ˣ, (1 + (b : ZMod (p^m)) * Q p r m * (lift i)⁻¹)

omit [NeZero (p^m)] in
lemma pairing (hp : p.Prime) (hr : 0 < r) (hm : 0 < m) (b : ℕ) :
    B p r m b ^ 2 = ∏ i : (ZMod (p^r))ˣ, (1 + ((b*(b+1) : ℕ) : ZMod (p^m)) * Q p r m ^ 2 * D i) := by
  classical
  let f : (ZMod (p^r))ˣ → ZMod (p^m) := fun i =>
    1 + (b : ZMod (p^m)) * Q p r m * (lift i)⁻¹
  have hf : (∏ i, f (-i)) = ∏ i, f i := Equiv.prod_comp (Equiv.neg ((ZMod (p^r))ˣ)) f
  change (∏ i, f i)^2 = _
  calc
    _ = (∏ i, f i) * (∏ i, f (-i)) := by rw [hf, pow_two]
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      let z : ZMod (p^m) := lift i
      let w : ZMod (p^m) := lift (-i)
      have hz := lift_unit (m := m) hp hr hm i
      have hw := lift_unit (m := m) hp hr hm (-i)
      have h1 : z⁻¹ * z = 1 := ZMod.inv_mul_of_unit _ hz
      have h2 : w⁻¹ * w = 1 := ZMod.inv_mul_of_unit _ hw
      have h3 : (z*w)⁻¹ * (z*w) = 1 := ZMod.inv_mul_of_unit _ (hz.mul hw)
      have h4 : z + w = Q p r m := lift_add_neg hp hr i
      apply (hz.mul hw).mul_right_cancel
      change (1 + (b : ZMod (p^m)) * Q p r m * z⁻¹) *
        (1 + (b : ZMod (p^m)) * Q p r m * w⁻¹) * (z*w) =
        (1 + ((b*(b+1) : ℕ) : ZMod (p^m))*Q p r m^2*(z*w)⁻¹) * (z*w)
      push_cast

      rw [mul_mul_mul_comm, add_mul _ _ z, add_mul _ _ w, one_mul, one_mul,
        mul_assoc _ z⁻¹, h1, mul_one, mul_assoc _ w⁻¹, h2, mul_one]
      linear_combination
        (b : ZMod (p^m))*Q p r m * h4 -
        (b : ZMod (p^m))*(b+1)*Q p r m^2 * h3

private def primeRed (p m : ℕ) (hm : 0 < m) : ZMod (p^m) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hm.ne') _

lemma unit_of_primeRed (hp : p.Prime) (hm : 0 < m) (v : ZMod (p^m))
    (hv : primeRed p m hm v ≠ 0) : IsUnit v := by
  have hc : (v.val : ZMod (p^m)) = v := by simp [ZMod.natCast_val]
  rw [← hc]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hm).mpr
  intro hd
  apply hv
  rw [← hc, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hd

omit [NeZero (p^r)] [NeZero (p^m)] in
lemma primeRed_Q (hr : 0 < r) (hm : 0 < m) :
    primeRed p m hm (Q p r m) = 0 := by
  simp [Q, zero_pow hr.ne']

omit [NeZero (p^m)] in
lemma primeRed_B (hr : 0 < r) (hm : 0 < m) (b : ℕ) :
    primeRed p m hm (B p r m b) = 1 := by
  simp [B, map_prod, primeRed_Q hr hm]

lemma root_unique (hp : p.Prime) (h5 : 5 ≤ p) (hm : 0 < m)
    (v w : ZMod (p^m)) (hv : primeRed p m hm v = 1) (hw : primeRed p m hm w = 1)
    (he : v^2 = w^2) : v = w := by
  have hu : IsUnit (v+w) := unit_of_primeRed hp hm _ (by
    rw [map_add, hv, hw, one_add_one_eq_two]
    intro he
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)
      ((ZMod.natCast_eq_zero_iff 2 p).mp he))
  apply hu.mul_right_cancel
  linear_combination he

private def T (p r m : ℕ) [NeZero (p^r)] : ZMod (p^m) :=
  Q p r m ^ 2 * ∑ i : (ZMod (p^r))ˣ, D i

omit [NeZero (p^m)] in
lemma primeRed_T (hr : 0 < r) (hm : 0 < m) :
    primeRed p m hm (T p r m) = 0 := by
  simp [T, primeRed_Q hr hm]

lemma linear_block (hp : p.Prime) (h5 : 5 ≤ p)
    (hr : 0 < r) (hrm : r ≤ m) (hm6 : m ≤ 6*r)
    (hsmall : m+(if p = 5 then 1 else 0) ≤ 5*r) (b t : ℕ) (hbt : b*(b+1) = 2*t) :
    B p r m b = 1 + (t : ZMod (p^m))*T p r m := by
  have hm : 0 < m := by omega
  let R := ZMod (p^m)
  let s₁ : R := ∑ i : (ZMod (p^r))ˣ, D i
  let s₂ : R := ∑ i : (ZMod (p^r))ˣ, (D i : R)^2
  let x : R := ((b*(b+1) : ℕ) : R)*Q p r m^2
  have hx : x^3 = 0 := by
    have hz : Q p r m ^ 6 = 0 := by
      rw [Q, ← pow_mul]
      exact cast_pow_zero (by omega)
    dsimp [x]
    rw [mul_pow, ← pow_mul]
    norm_num [hz]
  have he4 : x^2 = (((b*(b+1) : ℕ) : R)^2) * (p : R)^(4*r) := by
    dsimp [x, Q]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [show r*(2*2) = 4*r by omega]
  have hred : ZMod.castHom (pow_dvd_pow p hrm) (ZMod (p^r)) s₁ = 0 :=
    red_sum_D hp h5 hr hm hrm
  have hquad : x^2*(s₁^2-s₂) = 0 := by
    rw [he4, mul_assoc]

    let δ : ℕ := if p = 5 then 1 else 0
    have hd : δ ≤ 1 := by unfold δ; split <;> omega
    rw [show 4*r = 4*r-δ+δ by omega, pow_add (p:R), mul_assoc]
    have hz := mul_pow_eq_zero hrm (a := 4*r-δ) (by unfold δ; omega) ((p:R)^δ*(s₁^2-s₂)) (by
      rw [mul_sub, map_sub, map_mul, map_pow, map_pow, hred, fourth hp h5 hr hm hrm]; simp)
    rw [hz, mul_zero]
  have hT : T p r m ^ 2 = 0 := by
    change (Q p r m^2*s₁)^2 = 0
    rw [mul_pow, Q, ← pow_mul, ← pow_mul]
    have hzero := mul_pow_eq_zero hrm (a := r*(2*2)) (by omega : m ≤ r*(2*2)+r) (s₁^2) (by
      rw [map_pow, hred]; simp)
    exact hzero
  apply root_unique hp h5 hm _ _ (primeRed_B hr hm b)
  · simp [primeRed_T hr hm]
  · have he := prod_quad Finset.univ (D (p := p) (r := r) (m := m)) x hx
    change 2 * (∏ i : (ZMod (p^r))ˣ, (1 + x*D i)) =
      2 + 2*x*s₁ + x^2*(s₁^2-s₂) at he
    rw [hquad, add_zero, ← pairing hp hr hm b] at he
    have hu : IsUnit (2 : R) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp hm).mpr
        (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))
    apply hu.mul_left_cancel
    rw [he]
    have hx' : x*s₁ = 2*(t : R)*T p r m := by
      dsimp [x, T, s₁]
      rw [hbt, Nat.cast_mul]
      ring
    have hxe : 2*x*s₁ = 2*(2*(t : R)*T p r m) := by rw [mul_assoc, hx']
    rw [hxe]
    linear_combination -(2 : R)*(t : R)^2 * hT

lemma B_mod_cube (hp : p.Prime) (h5 : 5 ≤ p) (hr : 0 < r) (b : ℕ)
    [NeZero (p^3)] : B p r 3 b = 1 := by
  have hm : 0 < (3 : ℕ) := by decide
  by_cases h : r = 1
  · subst r
    obtain ⟨t,ht⟩ := Nat.two_dvd_mul_add_one b
    rw [linear_block hp h5 hr (by decide) (by decide) (by split <;> omega) b t ht]
    have hv : T p 1 3 = 0 := by
      change Q p 1 3 ^ 2 * _ = 0
      rw [Q, ← pow_mul]
      exact mul_pow_eq_zero (by decide : 1 ≤ 3) (by decide : 3 ≤ 1*2+1) _ (red_sum_D hp h5 hr hm (by decide))
    rw [hv,mul_zero,add_zero]
  · apply root_unique hp h5 hm _ _ (primeRed_B hr hm b) (map_one _)
    rw [pairing hp hr hm b]
    have hz : Q p r 3 ^ 2 = 0 := by
      rw [Q, ← pow_mul]
      exact cast_pow_zero (by omega)
    simp [hz]

lemma rep_product {R : Type*} [CommMonoid R] (hp : p.Prime) (hr : 0 < r)
    (g : ℕ → R) :
    (∏ i : (ZMod (p^r))ˣ, g (rep i)) =
      ∏ j ∈ (Finset.Icc 1 (p^r)).filter (fun j => ¬p ∣ j), g j := by
  classical
  apply Finset.prod_bij (fun i _ => rep i)
  · intro i _
    have h := rep_not_dvd hp hr i
    have hpos : 0 < rep i := by
      by_contra! hn
      apply h
      simp [show rep i = 0 by omega]
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpos, (rep_lt i).le⟩, h⟩
  · intro i _ j _ he
    apply Units.ext
    have hc := congrArg (fun k : ℕ => (k : ZMod (p^r))) he
    simpa [rep, ZMod.natCast_val] using hc
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    have hlt : j < p^r := by
      refine lt_of_le_of_ne hj.1.2 ?_
      intro he
      exact hj.2 (he ▸ dvd_pow_self p hr.ne')
    let v : IsUnit (j : ZMod (p^r)) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hj.2
    refine ⟨v.unit, Finset.mem_univ _, ?_⟩
    rw [rep, v.unit_spec, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · intro i _
    rfl

omit [NeZero (p^m)] in
lemma rawBlock_eq (hp : p.Prime) (hr : 0 < r) (hm : 0 < m) (b : ℕ) :
    (unitBlock p (p^r) b : ZMod (p^m)) =
      (unitBlock p (p^r) 0 : ZMod (p^m)) * B p r m b := by
  rw [unitBlock, unitBlock, Nat.cast_prod, Nat.cast_prod]
  rw [← rep_product hp hr, ← rep_product hp hr]
  rw [B, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h : lift i * (lift i)⁻¹ = (1 : ZMod (p^m)) :=
    ZMod.mul_inv_of_unit _ (lift_unit hp hr hm i)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, zero_mul, zero_add]
  change (b : ZMod (p^m)) * Q p r m + lift i =
    lift i * (1 + (b : ZMod (p^m)) * Q p r m * (lift i)⁻¹)
  calc
    _ = lift i + ((b : ZMod (p^m)) * Q p r m)*(lift i * (lift i)⁻¹) := by rw [h]; ring
    _ = _ := by ring

end Modular

theorem block_low {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (r b : ℕ) (hr : 0 < r) :
    (unitBlock p (p^r) b : ZMod (p^3)) = (unitBlock p (p^r) 0 : ZMod (p^3)) := by
  have : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [rawBlock_eq hp hr (m := 3) (by decide) b, B_mod_cube hp h5 hr b, mul_one]



def C (x y n : ℕ) := ((x+y)*n).choose (y*n)
def U (p q k : ℕ) := ∏ i ∈ range k, unitBlock p q i

lemma fact (x y n : ℕ) :
    C x y n * (x*n).factorial * (y*n).factorial = ((x+y)*n).factorial := by
  rw [C, add_mul, Nat.add_choose_mul_factorial_mul_factorial]

lemma cleared (x y p n : ℕ) (hp : p.Prime) :
    C x y (p*n) * (U p (p*n) x * U p (p*n) y) = C x y n * U p (p*n) (x+y) := by
  have h := fact x y (p*n)
  rw [factorial_blocks p n hp.pos, factorial_blocks p n hp.pos, factorial_blocks p n hp.pos,
    ← fact x y n, add_mul, pow_add] at h
  apply Nat.eq_of_mul_eq_mul_left (mul_pos (mul_pos (mul_pos
    (pow_pos hp.pos (x*n)) (pow_pos hp.pos (y*n))) (Nat.factorial_pos (x*n))) (Nat.factorial_pos (y*n)))
  unfold U
  convert h using 1 <;> ring

/-- Summing the block corrections in a rectangle gives xy(x+y). -/
lemma rectangle {R : Type*} [CommRing R] (F : ℕ → R) (d : R) (hd : d^2 = 0)
    (hf : ∀ j : ℕ, F (j+1) = F j * F 1 * (1+j*(j+1:R)*d))
    (h0 : F 0 = 1) (x y : ℕ) :
    F (x+y) = F x * F y * (1+(x:R)*y*(x+y:R)*d) := by
  induction y with
  | zero => simp [h0]
  | succ y ih =>
    rw [← add_assoc, hf (x+y), hf y, ih]
    push_cast
    linear_combination F x * F y * F 1 *
      (x*y*(x+y:R)^2*(x+y+1)-y*(y+1:R)*x*(y+1:R)*(x+y+1)) * hd

lemma step_binom {p r m : ℕ} (hp : p.Prime) (hr : 0 < r)
    (d : ZMod (p^m)) (hd : d^2 = 0)
    (h : ∀ b : ℕ, (unitBlock p (p^r) b : ZMod (p^m)) =
      (unitBlock p (p^r) 0 : ZMod (p^m)) * (1+b*(b+1:ZMod (p^m))*d)) (x y : ℕ) :
    (C x y (p^r) : ZMod (p^m)) =
      C x y (p^(r-1)) * (1+x*y*(x+y:ZMod (p^m))*d : ZMod (p^m)) := by
  let F := fun j => (U p (p^r) j : ZMod (p^m))
  have hu (j : ℕ) : IsUnit (F j) := by
    suffices h : Nat.Coprime (U p (p^r) j) p from (ZMod.unitOfCoprime _ (h.pow_right m)).isUnit
    refine Nat.Coprime.prod_left (fun t _ => ?_)
    refine Nat.Coprime.prod_left (fun i hi => ?_)
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hd => (mem_filter.mp hi).2 ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right (dvd_pow_self p hr.ne') t)).mpr hd)
  have hs : ∀ j : ℕ, F (j+1) = F j * F 1 * (1+j*(j+1:ZMod (p^m))*d) := by
    intro j
    simp only [F,U,prod_range_succ,prod_range_zero,one_mul,Nat.cast_mul,h j,mul_assoc]
  have ht := congrArg (Nat.cast : ℕ → ZMod (p^m)) (cleared x y p (p^(r-1)) hp)
  rw [← pow_succ', Nat.sub_add_cancel hr, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at ht
  have he := rectangle F d hd hs (by simp [F,U]) x y
  apply ((hu x).mul (hu y)).mul_right_cancel
  unfold F at he ⊢
  rw [ht, he]
  ring


lemma low {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (x y s : ℕ) :
    (C x y (p^s) : ZMod (p^3)) = C x y 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := step_binom (m:=3) hp (Nat.succ_pos s) 0 (by simp)
      (fun j => by simpa using block_low hp h5 (s+1) j (by omega)) x y
    simpa using h.trans (by simpa using ih : _ = (C x y 1 : ZMod (p^3)))

/-- The same scalar describes the increment for all x,y. -/
theorem expansion {p r m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr' : 0 < r)
    (hrm : r ≤ m) (hm5 : m+(if p = 5 then 1 else 0) ≤ 5*r) (hm3 : m ≤ 3*r+3) :
    ∃ d : ZMod (p^m), ∀ x y : ℕ,
      (C x y (p^r) : ZMod (p^m)) - C x y (p^(r-1)) =
        (C x y 1 : ZMod (p^m)) * x * y * (x+y:ZMod (p^m)) * d := by
  let R := ZMod (p^m)
  have : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hm : 0 < m := by omega
  have hred := red_sum_D hp h5 hr' hm hrm
  have hT : (p : R)^3*T p r m = 0 := by
    rw [T, Q, ← mul_assoc, ← pow_mul, ← pow_add]
    exact mul_pow_eq_zero hrm (by omega) _ hred
  let d := (2 : R)⁻¹ * T p r m
  have hd : d^2 = 0 := by
    have hz : T p r m ^ 2 = 0 := by
      rw [T, mul_pow, Q, ← pow_mul, ← pow_mul]
      apply mul_pow_eq_zero hrm (by omega)
      rw [map_pow, hred]; simp
    unfold d
    rw [mul_pow, hz, mul_zero]
  have hb (b : ℕ) : (unitBlock p (p^r) b : R) =
      (unitBlock p (p^r) 0 : R) * (1+b*(b+1:R)*d) := by
    obtain ⟨t, ht⟩ := Nat.two_dvd_mul_add_one b
    rw [rawBlock_eq hp hr' hm b, linear_block hp h5 hr' hrm
      (by omega) hm5 b t ht]
    congr 2
    have he : (b:R)*(b+1:R) = 2*t := by
      have hc := congrArg (Nat.cast : ℕ → ZMod (p^m)) ht
      push_cast at hc
      exact hc
    have hi : (2:R)*(2:R)⁻¹ = 1 := by
      apply ZMod.mul_inv_of_unit
      simpa using small hp hm (by decide : 0 < 2) (by omega : 2 < p)
    rw [he]
    unfold d
    linear_combination -(t:R) * T p r m * hi
  refine ⟨d, fun x y => ?_⟩
  have hl : (C x y (p^(r-1)) : R)*d = (C x y 1 : R)*d := by
    have hs : (p:R)^3 ∣ (C x y (p^(r-1)) : R) - (C x y 1 : R) := by
      have hx := low hp h5 x y (r-1)
      have hw : (p:ℤ)^3 ∣ (C x y (p^(r-1)) : ℤ) - (C x y 1 : ℤ) := by
        rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr hx
      simpa using map_dvd (Int.castRingHom R) hw
    obtain ⟨z,hz⟩ := hs
    rw [← sub_eq_zero, ← sub_mul, hz]
    unfold d
    linear_combination z*(2:R)⁻¹ * hT
  rw [step_binom hp hr' d hd hb]
  linear_combination (x:R)*y*(x+y:R) * hl


lemma pointed (x y : ℕ) :
    C (x+1) (y+1) 1 * (x+1) * (y+1) * (x+1+(y+1)) =
    (x+y).choose y * (C (x+y+1) 1 1 * (x+y+1) * 1 * (x+y+1+1)) := by
  have h := fact (x+1) (y+1) 1
  have g := fact x y 1
  simp only [mul_one, show x+1+(y+1) = x+y+1+1 by omega, Nat.factorial_succ] at h
  simp only [C, mul_one] at g
  rw [show C (x+y+1) 1 1 = x+y+1+1 by simp [C]]
  apply Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos x) (Nat.factorial_pos y))
  rw [show x+1+(y+1) = x+y+1+1 by omega]
  calc
    _ = (x+y+1+1) * (C (x+1) (y+1) 1 * ((x+1)*x.factorial) * ((y+1)*y.factorial)) := by ring
    _ = _ := by rw [h, ← g]; ring

def u (x y n : ℕ) : ℤ :=
  (C (x+1) (y+1) n : ℤ) - (x+y).choose y * (C (x+y+1) 1 n : ℤ)

/-- Bala's entire two-parameter family, with m=x+y and k=y. -/
theorem family_mod (x y : ℕ) {p r m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 0 < r)
    (hrm : r ≤ m) (hm5 : m+(if p = 5 then 1 else 0) ≤ 5*r) (hm3 : m ≤ 3*r+3) :
    u x y (p^r) ≡ u x y (p^(r-1)) [ZMOD (p:ℤ)^m] := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  obtain ⟨d, hd⟩ := expansion hp h5 hr hrm hm5 hm3
  have h := hd (x+1) (y+1)
  have g := hd (x+y+1) 1
  have e := congrArg (Nat.cast : ℕ → ZMod (p^m)) (pointed x y)
  unfold u
  push_cast at e h g ⊢
  linear_combination h - (((x+y).choose y : ℕ) : ZMod (p^m)) * g + d * e

theorem family (x y : ℕ) {p r : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 2 ≤ r) :
    u x y (p^r) ≡ u x y (p^(r-1)) [ZMOD (p:ℤ)^(3*r+3)] :=
  family_mod x y hp h5 (by omega) (by omega) (by split <;> omega) le_rfl

theorem first (x y : ℕ) {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    u x y p ≡ u x y 1 [ZMOD (p:ℤ)^5] := by
  simpa using family_mod x y (r:=1) (m:=5) hp (by omega) (by decide) (by decide)
    (by split <;> omega) (by decide)

end BalaFamily

theorem OMA.solution : type_of% @OMA.S_oeis_a357508.main := by
  intro p hp h5 r hr
  simpa [BalaFamily.u, BalaFamily.C, OMA.S_oeis_a357508.a, show Nat.choose 2 1 = 2 by decide] using
    BalaFamily.family 1 1 hp h5 hr

