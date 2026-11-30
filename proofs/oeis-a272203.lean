import OMAStatements.S_oeis_a272203

namespace OMA_a272203

open OMA.S_oeis_a272203

/-! ### Step 1: Uniqueness of `p = A^2 + 3*B^2` -/

private lemma sq_eq_of_dvd_sub {p : ℕ} (hp : p.Prime) {a b A B : ℤ}
    (h1 : (p : ℤ) = a ^ 2 + 3 * b ^ 2) (h2 : (p : ℤ) = A ^ 2 + 3 * B ^ 2)
    (hdvd : (p : ℤ) ∣ a * B - A * b) : a ^ 2 = A ^ 2 := by
  obtain ⟨k, hk⟩ := hdvd
  have hp0 : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
  have hprod : (a * A + 3 * b * B) ^ 2 + 3 * (a * B - A * b) ^ 2 = (p : ℤ) ^ 2 := by
    have : (a * A + 3 * b * B) ^ 2 + 3 * (a * B - A * b) ^ 2 =
        (a ^ 2 + 3 * b ^ 2) * (A ^ 2 + 3 * B ^ 2) := by ring
    rw [this, ← h1, ← h2]; ring
  have hk0 : k = 0 := by
    by_contra hkne
    have hk1 : 1 ≤ k ^ 2 := by
      have : 1 ≤ k ∨ k ≤ -1 := by omega
      rcases this with h | h <;> nlinarith
    have hsq : 0 ≤ (a * A + 3 * b * B) ^ 2 := sq_nonneg _
    rw [hk] at hprod
    nlinarith [sq_pos_of_pos hp0]
  have heq : a * B = A * b := by
    rw [hk0, mul_zero] at hk
    linarith
  have hpb : (p : ℤ) * b ^ 2 = (p : ℤ) * B ^ 2 := by
    calc (p : ℤ) * b ^ 2 = (A ^ 2 + 3 * B ^ 2) * b ^ 2 := by rw [h2]
      _ = (A * b) ^ 2 + 3 * b ^ 2 * B ^ 2 := by ring
      _ = (a * B) ^ 2 + 3 * b ^ 2 * B ^ 2 := by rw [heq]
      _ = (a ^ 2 + 3 * b ^ 2) * B ^ 2 := by ring
      _ = (p : ℤ) * B ^ 2 := by rw [← h1]
  have hb2 : b ^ 2 = B ^ 2 := mul_left_cancel₀ (ne_of_gt hp0) hpb
  linarith

private lemma unique_rep {p : ℕ} (hp : p.Prime) {a b A B : ℤ}
    (h1 : (p : ℤ) = a ^ 2 + 3 * b ^ 2) (h2 : (p : ℤ) = A ^ 2 + 3 * B ^ 2) :
    a ^ 2 = A ^ 2 := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ (a * B - A * b) * (a * B + A * b) := by
    refine ⟨B ^ 2 - b ^ 2, ?_⟩
    have : (a * B - A * b) * (a * B + A * b) =
        (a ^ 2 + 3 * b ^ 2) * B ^ 2 - (A ^ 2 + 3 * B ^ 2) * b ^ 2 := by ring
    rw [this, ← h1, ← h2]; ring
  rcases hp_int.dvd_or_dvd hdvd with hsub | hadd
  · exact sq_eq_of_dvd_sub hp h1 h2 hsub
  · refine sq_eq_of_dvd_sub hp (b := -b) ?_ h2 ?_
    · linarith [show (-b) ^ 2 = b ^ 2 by ring]
    · simpa [sub_neg_eq_add] using hadd

/-! ### Step 2: Eisenstein integers `ℤ[ω]` -/

private structure E where
  re : ℤ
  im : ℤ

namespace E

private lemma ext {x y : E} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private instance : Zero E := ⟨⟨0, 0⟩⟩
private instance : One E := ⟨⟨1, 0⟩⟩
private instance : Add E := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg E := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub E := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul E := ⟨fun x y =>
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

@[simp] private lemma zero_re : (0 : E).re = 0 := rfl
@[simp] private lemma zero_im : (0 : E).im = 0 := rfl
@[simp] private lemma one_re : (1 : E).re = 1 := rfl
@[simp] private lemma one_im : (1 : E).im = 0 := rfl
@[simp] private lemma add_re (x y : E) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im (x y : E) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma neg_re (x : E) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : E) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : E) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : E) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : E) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma mul_im (x y : E) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

private instance : CommRing E where
  add := (· + ·)
  add_assoc a b c := E.ext (by simp; ring) (by simp; ring)
  zero := 0
  zero_add a := E.ext (by simp) (by simp)
  add_zero a := E.ext (by simp) (by simp)
  nsmul := nsmulRec
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg a b := E.ext (by simp; ring) (by simp; ring)
  zsmul := zsmulRec
  neg_add_cancel a := E.ext (by simp) (by simp)
  add_comm a b := E.ext (by simp; ring) (by simp; ring)
  mul := (· * ·)
  left_distrib a b c := E.ext (by simp; ring) (by simp; ring)
  right_distrib a b c := E.ext (by simp; ring) (by simp; ring)
  zero_mul a := E.ext (by simp) (by simp)
  mul_zero a := E.ext (by simp) (by simp)
  mul_assoc a b c := E.ext (by simp; ring) (by simp; ring)
  one := 1
  one_mul a := E.ext (by simp) (by simp)
  mul_one a := E.ext (by simp) (by simp)
  mul_comm a b := E.ext (by simp; ring) (by simp; ring)
  npow := npowRec

private def ofInt : ℤ →+* E where
  toFun z := ⟨z, 0⟩
  map_one' := rfl
  map_mul' a b := E.ext (by simp) (by simp)
  map_zero' := rfl
  map_add' a b := E.ext (by simp) (by simp)

@[simp] private lemma ofInt_re (z : ℤ) : (ofInt z).re = z := rfl
@[simp] private lemma ofInt_im (z : ℤ) : (ofInt z).im = 0 := rfl

private def conj : E →+* E where
  toFun x := ⟨x.re - x.im, -x.im⟩
  map_one' := E.ext (by simp) (by simp)
  map_mul' x y := E.ext (by simp; ring) (by simp; ring)
  map_zero' := E.ext (by simp) (by simp)
  map_add' x y := E.ext (by simp; ring) (by simp; ring)

@[simp] private lemma conj_re (x : E) : (conj x).re = x.re - x.im := rfl
@[simp] private lemma conj_im (x : E) : (conj x).im = -x.im := rfl

@[simp] private lemma conj_ofInt (z : ℤ) : conj (ofInt z) = ofInt z :=
  E.ext (by simp) (by simp)

private lemma add_conj (x : E) : x + conj x = ofInt (2 * x.re - x.im) :=
  E.ext (by simp only [add_re, conj_re, ofInt_re]; ring)
        (by simp only [add_im, conj_im, ofInt_im]; ring)

private lemma mul_conj (x : E) : x * conj x = ofInt (x.re ^ 2 - x.re * x.im + x.im ^ 2) :=
  E.ext (by simp only [mul_re, conj_re, conj_im, ofInt_re]; ring)
        (by simp only [mul_im, conj_re, conj_im, ofInt_im]; ring)

private def ω : E := ⟨0, 1⟩

@[simp] private lemma ω_re : ω.re = 0 := rfl
@[simp] private lemma ω_im : ω.im = 1 := rfl

private lemma ω_sq : ω ^ 2 = ⟨-1, -1⟩ := by
  rw [sq]; exact E.ext (by simp) (by simp)

private lemma ω_cube : ω ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, ω_sq]
  exact E.ext (by simp) (by simp)

private lemma one_add_ω_add_ω_sq : 1 + ω + ω ^ 2 = 0 := by
  rw [ω_sq]; exact E.ext (by simp) (by simp)

private lemma conj_ω : conj ω = ω ^ 2 := by
  rw [ω_sq]; exact E.ext (by simp) (by simp)

private lemma ω_pow_mod (k : ℕ) : ω ^ k = ω ^ (k % 3) := by
  have hk : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  conv_lhs => rw [hk, pow_add, pow_mul, ω_cube, one_pow, one_mul]

private lemma mul_ω_eq_self {x : E} (h : ω * x = x) : x = 0 := by
  have hre := congrArg E.re h
  have him := congrArg E.im h
  simp at hre him
  exact E.ext (by simp; omega) (by simp; omega)

private lemma mul_neg_ω_eq_self {x : E} (h : (-ω) * x = x) : x = 0 := by
  have hre := congrArg E.re h
  have him := congrArg E.im h
  simp at hre him
  exact E.ext (by simp; omega) (by simp; omega)

end E

/-! ### Step 3 & 4 & 5: Characters and Jacobi sums over `ZMod p` -/

section ZModChar

variable {p : ℕ} [hp : Fact p.Prime]

private lemma neg_one_pow_mod (k : ℕ) : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k % 2) := by
  have hk : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  conv_lhs => rw [hk, pow_add, pow_mul]
  norm_num

private lemma card_units_zmod : Fintype.card (ZMod p)ˣ = p - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]

private lemma exists_pow_of_gen {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (x : (ZMod p)ˣ) : ∃ k : ℕ, g ^ k = x := by
  have hx := hg x
  rw [Subgroup.mem_zpowers_iff] at hx
  obtain ⟨z, rfl⟩ := hx
  have hord : 0 < orderOf g := orderOf_pos g
  have hmod : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z (by omega)
  refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hmod, zpow_mod_orderOf]

private lemma orderOf_gen {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    orderOf g = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, card_units_zmod]

private noncomputable def dlog {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (x : ZMod p) : ℕ :=
  if hx : x = 0 then 0 else Classical.choose (exists_pow_of_gen hg (Units.mk0 x hx))

private lemma g_pow_dlog {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    {x : ZMod p} (hx : x ≠ 0) : ((g ^ dlog hg x : (ZMod p)ˣ) : ZMod p) = x := by
  simp only [dlog, dif_neg hx]
  have h := Classical.choose_spec (exists_pow_of_gen hg (Units.mk0 x hx))
  exact congrArg Units.val h

private noncomputable def chi {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (x : ZMod p) : E :=
  if x = 0 then 0 else E.ω ^ dlog hg x

private noncomputable def rho {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) (x : ZMod p) : ℤ :=
  if x = 0 then 0 else (-1 : ℤ) ^ dlog hg x

private lemma chi_zero {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    chi hg 0 = 0 := if_pos rfl

private lemma rho_zero {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    rho hg 0 = 0 := if_pos rfl

private lemma chi_pow_g {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) (k : ℕ) :
    chi hg ((g ^ k : (ZMod p)ˣ) : ZMod p) = E.ω ^ k := by
  have hne : ((g ^ k : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
  simp only [chi, if_neg hne]
  have hpow : g ^ dlog hg ((g ^ k : (ZMod p)ˣ) : ZMod p) = g ^ k := by
    apply Units.ext
    exact g_pow_dlog hg hne
  rw [pow_eq_pow_iff_modEq, orderOf_gen hg] at hpow
  have h3 : 3 ∣ p - 1 := by omega
  have hmod3 : dlog hg ((g ^ k : (ZMod p)ˣ) : ZMod p) % 3 = k % 3 :=
    Nat.ModEq.of_dvd h3 hpow
  rw [E.ω_pow_mod, hmod3, ← E.ω_pow_mod]

private lemma rho_pow_g {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp2 : p % 2 = 1) (k : ℕ) :
    rho hg ((g ^ k : (ZMod p)ˣ) : ZMod p) = (-1 : ℤ) ^ k := by
  have hne : ((g ^ k : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
  simp only [rho, if_neg hne]
  have hpow : g ^ dlog hg ((g ^ k : (ZMod p)ˣ) : ZMod p) = g ^ k := by
    apply Units.ext
    exact g_pow_dlog hg hne
  rw [pow_eq_pow_iff_modEq, orderOf_gen hg] at hpow
  have h2 : 2 ∣ p - 1 := by omega
  have hmod2 : dlog hg ((g ^ k : (ZMod p)ˣ) : ZMod p) % 2 = k % 2 :=
    Nat.ModEq.of_dvd h2 hpow
  rw [neg_one_pow_mod, hmod2, ← neg_one_pow_mod]

private lemma chi_one {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) : chi hg 1 = 1 := by
  simpa using chi_pow_g hg hp3 0

private lemma rho_one {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp2 : p % 2 = 1) : rho hg 1 = 1 := by
  simpa using rho_pow_g hg hp2 0

private lemma chi_g {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) : chi hg (g : ZMod p) = E.ω := by
  simpa using chi_pow_g hg hp3 1

private lemma rho_g {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp2 : p % 2 = 1) : rho hg (g : ZMod p) = -1 := by
  simpa using rho_pow_g hg hp2 1

private lemma chi_mul {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) (x y : ZMod p) : chi hg (x * y) = chi hg x * chi hg y := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero]
  by_cases hy : y = 0
  · subst hy; simp [chi_zero]
  have hgx := g_pow_dlog hg hx
  have hgy := g_pow_dlog hg hy
  have hmul : x * y = ((g ^ (dlog hg x + dlog hg y) : (ZMod p)ˣ) : ZMod p) := by
    rw [pow_add, Units.val_mul, hgx, hgy]
  rw [hmul, chi_pow_g hg hp3, pow_add]
  simp only [chi, if_neg hx, if_neg hy]

private lemma rho_mul {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp2 : p % 2 = 1) (x y : ZMod p) : rho hg (x * y) = rho hg x * rho hg y := by
  by_cases hx : x = 0
  · subst hx; simp [rho_zero]
  by_cases hy : y = 0
  · subst hy; simp [rho_zero]
  have hgx := g_pow_dlog hg hx
  have hgy := g_pow_dlog hg hy
  have hmul : x * y = ((g ^ (dlog hg x + dlog hg y) : (ZMod p)ˣ) : ZMod p) := by
    rw [pow_add, Units.val_mul, hgx, hgy]
  rw [hmul, rho_pow_g hg hp2, pow_add]
  simp only [rho, if_neg hx, if_neg hy]

private lemma conj_chi {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (x : ZMod p) : E.conj (chi hg x) = chi hg x ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp [chi_zero]
  simp only [chi, if_neg hx, map_pow, E.conj_ω]
  rw [← pow_mul, mul_comm 2, pow_mul]

private lemma chi_cube {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    {x : ZMod p} (hx : x ≠ 0) : chi hg x ^ 3 = 1 := by
  simp only [chi, if_neg hx]
  rw [← pow_mul, mul_comm (dlog hg x) 3, pow_mul, E.ω_cube, one_pow]

private lemma rho_sq {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    {x : ZMod p} (hx : x ≠ 0) : rho hg x ^ 2 = 1 := by
  simp only [rho, if_neg hx]
  rw [← pow_mul, mul_comm (dlog hg x) 2, pow_mul]
  norm_num

private lemma sum_chi {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) : ∑ x : ZMod p, chi hg x = 0 := by
  apply E.mul_ω_eq_self
  rw [Finset.mul_sum]
  calc ∑ x : ZMod p, E.ω * chi hg x
      = ∑ x : ZMod p, chi hg ((g : ZMod p) * x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [chi_mul hg hp3, chi_g hg hp3]
    _ = ∑ x : ZMod p, chi hg x :=
          Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g)) _ _ (fun _ => rfl)

private lemma sum_rho {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp2 : p % 2 = 1) : ∑ x : ZMod p, rho hg x = 0 := by
  have h : (-1 : ℤ) * (∑ x : ZMod p, rho hg x) = ∑ x : ZMod p, rho hg x := by
    rw [Finset.mul_sum]
    calc ∑ x : ZMod p, (-1 : ℤ) * rho hg x
        = ∑ x : ZMod p, rho hg ((g : ZMod p) * x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [rho_mul hg hp2, rho_g hg hp2]
      _ = ∑ x : ZMod p, rho hg x :=
            Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g)) _ _ (fun _ => rfl)
  linarith

private lemma sum_chi_rho {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) (hp2 : p % 2 = 1) :
    ∑ x : ZMod p, chi hg x * E.ofInt (rho hg x) = 0 := by
  apply E.mul_neg_ω_eq_self
  rw [Finset.mul_sum]
  calc ∑ x : ZMod p, (-E.ω) * (chi hg x * E.ofInt (rho hg x))
      = ∑ x : ZMod p, chi hg ((g : ZMod p) * x) * E.ofInt (rho hg ((g : ZMod p) * x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [chi_mul hg hp3, rho_mul hg hp2, chi_g hg hp3, rho_g hg hp2,
              map_mul, map_neg, map_one]
          ring
    _ = ∑ x : ZMod p, chi hg x * E.ofInt (rho hg x) :=
          Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) (Units.ne_zero g)) _ _ (fun _ => rfl)

private lemma card_sq_eq {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp2 : p % 2 = 1) (t : ZMod p) :
    ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = t)).card : ℤ) = 1 + rho hg t := by
  by_cases ht : t = 0
  · subst ht
    have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hf, Finset.card_singleton, rho_zero]; norm_num
  · set k := dlog hg t
    have hgt : ((g ^ k : (ZMod p)ˣ) : ZMod p) = t := g_pow_dlog hg ht
    by_cases h2k : k % 2 = 0
    · set y₀ : ZMod p := ((g ^ (k / 2) : (ZMod p)ˣ) : ZMod p)
      have hy₀_ne : y₀ ≠ 0 := Units.ne_zero _
      have hy₀_sq : y₀ ^ 2 = t := by
        change ((g ^ (k / 2) : (ZMod p)ˣ) : ZMod p) ^ 2 = t
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, show k / 2 * 2 = k by omega, hgt]
      have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = t) = {y₀, -y₀} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hy₀_sq]
        constructor
        · intro h
          have h0 : (y - y₀) * (y + y₀) = 0 := by linear_combination h
          rcases mul_eq_zero.mp h0 with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        · rintro (rfl | rfl) <;> ring
      have hne_neg : y₀ ≠ -y₀ := by
        intro heq
        have h2y : (2 : ZMod p) * y₀ = 0 := by
          calc (2 : ZMod p) * y₀ = y₀ + y₀ := two_mul y₀
            _ = y₀ + -(-y₀) := by rw [neg_neg]
            _ = 0 := by rw [← heq]; ring
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h20
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
          have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          have hge : 2 ≤ p := hp.out.two_le
          omega
        exact hy₀_ne ((mul_eq_zero.mp h2y).resolve_left h2ne)
      rw [hf, Finset.card_pair hne_neg, ← hgt, rho_pow_g hg hp2, neg_one_pow_mod, h2k]
      norm_num
    · have hk1 : k % 2 = 1 := by omega
      have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        have hy_ne : y ≠ 0 := by
          intro h0; subst h0; simp at hy; exact ht hy.symm
        have hgy := g_pow_dlog hg hy_ne
        have hpow : g ^ (dlog hg y * 2) = g ^ k := by
          apply Units.ext
          rw [pow_mul, Units.val_pow_eq_pow_val, hgy, hy, hgt]
        rw [pow_eq_pow_iff_modEq, orderOf_gen hg] at hpow
        have h2 : 2 ∣ p - 1 := by omega
        have hmod : (dlog hg y * 2) % 2 = k % 2 := Nat.ModEq.of_dvd h2 hpow
        omega
      rw [hf, Finset.card_empty, ← hgt, rho_pow_g hg hp2, neg_one_pow_mod, hk1]
      norm_num

private lemma card_cube_eq {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) (t : ZMod p) :
    E.ofInt ((Finset.univ.filter (fun x : ZMod p => x ^ 3 = t)).card : ℤ) =
      1 + chi hg t + chi hg t ^ 2 := by
  by_cases ht : t = 0
  · subst ht
    have hf : Finset.univ.filter (fun x : ZMod p => x ^ 3 = 0) = {0} := by
      ext x; simp
    rw [hf, Finset.card_singleton, chi_zero]
    exact E.ext (by simp) (by simp)
  · set k := dlog hg t
    have hgt : ((g ^ k : (ZMod p)ˣ) : ZMod p) = t := g_pow_dlog hg ht
    have hp_ge : 4 ≤ p := by
      have := hp.out.two_le
      have hne2 : p ≠ 2 := by omega
      have hne3 : p ≠ 3 := by omega
      omega
    by_cases h3k : k % 3 = 0
    · set q := (p - 1) / 3
      have hq3 : 3 * q = p - 1 := by omega
      have hq_pos : 0 < q := by omega
      set η : ZMod p := ((g ^ q : (ZMod p)ˣ) : ZMod p)
      have hη3 : η ^ 3 = 1 := by
        change ((g ^ q : (ZMod p)ˣ) : ZMod p) ^ 3 = 1
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm q 3, hq3, ← orderOf_gen hg,
            pow_orderOf_eq_one, Units.val_one]
      have hη_ne1 : η ≠ 1 := by
        intro h1
        have h1' : g ^ q = 1 := Units.ext h1
        have hdvd := orderOf_dvd_of_pow_eq_one h1'
        rw [orderOf_gen hg] at hdvd
        have hle := Nat.le_of_dvd hq_pos hdvd
        omega
      have hη2_ne1 : η ^ 2 ≠ 1 := by
        intro h1
        have h1' : g ^ (2 * q) = 1 := by
          apply Units.ext
          rw [mul_comm, pow_mul, Units.val_pow_eq_pow_val]
          exact h1
        have hdvd := orderOf_dvd_of_pow_eq_one h1'
        rw [orderOf_gen hg] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hη_ne_η2 : η ≠ η ^ 2 := by
        intro h
        have h0 : η * (1 - η) = 0 := by linear_combination h
        have hη0 : η ≠ 0 := Units.ne_zero _
        exact hη_ne1 (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hη0)).symm
      have hη_sum : 1 + η + η ^ 2 = 0 := by
        have h0 : (η - 1) * (1 + η + η ^ 2) = 0 := by linear_combination hη3
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hη_ne1)
      set y₀ : ZMod p := ((g ^ (k / 3) : (ZMod p)ˣ) : ZMod p)
      have hy₀_ne : y₀ ≠ 0 := Units.ne_zero _
      have hy₀_cube : y₀ ^ 3 = t := by
        change ((g ^ (k / 3) : (ZMod p)ˣ) : ZMod p) ^ 3 = t
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, show k / 3 * 3 = k by omega, hgt]
      have hf : Finset.univ.filter (fun x : ZMod p => x ^ 3 = t) =
          {y₀, η * y₀, η ^ 2 * y₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hy₀_cube]
        constructor
        · intro hx
          have hfac : (x - y₀) * (x - η * y₀) * (x - η ^ 2 * y₀) = 0 := by
            linear_combination hx - y₀ * x ^ 2 * hη_sum + y₀ ^ 2 * x * (η * hη_sum) -
              y₀ ^ 3 * hη3
          rcases mul_eq_zero.mp hfac with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · left; exact sub_eq_zero.mp h1
            · right; left; exact sub_eq_zero.mp h2
          · right; right; exact sub_eq_zero.mp h3
        · rintro (rfl | rfl | rfl)
          · rfl
          · rw [mul_pow, hη3, one_mul]
          · rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hη3, one_pow, one_mul]
      have h12 : y₀ ≠ η * y₀ := by
        intro h; exact hη_ne1 (mul_right_cancel₀ hy₀_ne (by simpa using h.symm))
      have h13 : y₀ ≠ η ^ 2 * y₀ := by
        intro h; exact hη2_ne1 (mul_right_cancel₀ hy₀_ne (by simpa using h.symm))
      have h23 : η * y₀ ≠ η ^ 2 * y₀ := by
        intro h; exact hη_ne_η2 (mul_right_cancel₀ hy₀_ne h)
      have hcard : ({y₀, η * y₀, η ^ 2 * y₀} : Finset (ZMod p)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [h12, h13]
      rw [hf, hcard, ← hgt, chi_pow_g hg hp3, E.ω_pow_mod, h3k]
      rw [show ((3 : ℕ) : ℤ) = 1 + 1 + 1 by norm_num, map_add, map_add, map_one]
      ring
    · have hf : Finset.univ.filter (fun x : ZMod p => x ^ 3 = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        have hx_ne : x ≠ 0 := by
          intro h0; subst h0; simp at hx; exact ht hx.symm
        have hgx := g_pow_dlog hg hx_ne
        have hpow : g ^ (dlog hg x * 3) = g ^ k := by
          apply Units.ext
          rw [pow_mul, Units.val_pow_eq_pow_val, hgx, hx, hgt]
        rw [pow_eq_pow_iff_modEq, orderOf_gen hg] at hpow
        have h3 : 3 ∣ p - 1 := by omega
        have hmod : (dlog hg x * 3) % 3 = k % 3 := Nat.ModEq.of_dvd h3 hpow
        omega
      rw [hf, Finset.card_empty, ← hgt, chi_pow_g hg hp3, E.ω_pow_mod]
      have hk12 : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hk12 with hk1 | hk2
      · rw [hk1, pow_one, E.one_add_ω_add_ω_sq]; simp
      · rw [hk2, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, pow_one, E.ω_cube, one_mul,
            show (1 : E) + E.ω ^ 2 + E.ω = 1 + E.ω + E.ω ^ 2 by ring, E.one_add_ω_add_ω_sq]
        simp

private lemma card_cube_eq_one {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) :
    (Finset.univ.filter (fun x : ZMod p => x ^ 3 = 1)).card = 3 := by
  have h := card_cube_eq hg hp3 1
  rw [chi_one hg hp3] at h
  have hre := congrArg E.re h
  simp only [E.ofInt_re, E.add_re, E.one_re, sq, E.mul_re, E.one_im] at hre
  omega

private lemma N_eq_card_zmod :
    N p = ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun xy => xy.2 ^ 2 = xy.1 ^ 3 - 1)).card := by
  unfold N
  refine Finset.card_bij (fun xy _ => ((xy.1 : ZMod p), (xy.2 : ZMod p))) ?_ ?_ ?_
  · intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      true_and] at hxy ⊢
    have hdvd : (p : ℤ) ∣ (xy.2 : ℤ) ^ 2 - ((xy.1 : ℤ) ^ 3 - 1) :=
      Int.dvd_iff_emod_eq_zero.mpr hxy.2
    have h0 : (((xy.2 : ℤ) ^ 2 - ((xy.1 : ℤ) ^ 3 - 1) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  · intro xy1 h1 xy2 h2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    have h1' : (xy1.1 : ZMod p) = (xy2.1 : ZMod p) := congrArg Prod.fst heq
    have h2' : (xy1.2 : ZMod p) = (xy2.2 : ZMod p) := congrArg Prod.snd heq
    ext
    · have := congrArg ZMod.val h1'
      rwa [ZMod.val_natCast_of_lt h1.1.1, ZMod.val_natCast_of_lt h2.1.1] at this
    · have := congrArg ZMod.val h2'
      rwa [ZMod.val_natCast_of_lt h1.1.2, ZMod.val_natCast_of_lt h2.1.2] at this
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    refine ⟨(ab.1.val, ab.2.val), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨ZMod.val_lt ab.1, ZMod.val_lt ab.2⟩, ?_⟩
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hab, sub_self]
    · ext <;> simp

private lemma neg_d_eq_sum_rho {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp2 : p % 2 = 1) :
    -d p = ∑ x : ZMod p, rho hg (x ^ 3 - 1) := by
  have hN : N p = ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - 1)).card := by
    rw [N_eq_card_zmod, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hNz : (N p : ℤ) = (p : ℤ) + ∑ x : ZMod p, rho hg (x ^ 3 - 1) := by
    rw [hN, Nat.cast_sum]
    calc ∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 - 1)).card : ℤ)
        = ∑ x : ZMod p, (1 + rho hg (x ^ 3 - 1)) :=
            Finset.sum_congr rfl fun x _ => card_sq_eq hg hp2 (x ^ 3 - 1)
      _ = (∑ _x : ZMod p, (1 : ℤ)) + ∑ x : ZMod p, rho hg (x ^ 3 - 1) := Finset.sum_add_distrib
      _ = (p : ℤ) + ∑ x : ZMod p, rho hg (x ^ 3 - 1) := by
            simp [ZMod.card]
  unfold d
  linarith

private lemma two_dvd_d {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) (hp2 : p % 2 = 1) : (2 : ℤ) ∣ d p := by
  suffices h : ((-d p : ℤ) : ZMod 2) = 0 by
    have hdvd : (2 : ℤ) ∣ -d p := (ZMod.intCast_zmod_eq_zero_iff_dvd (-d p) 2).mp h
    exact dvd_neg.mp hdvd
  rw [neg_d_eq_sum_rho hg hp2, Int.cast_sum]
  have hterm : ∀ x : ZMod p, (rho hg (x ^ 3 - 1) : ZMod 2) =
      if x ^ 3 ≠ 1 then 1 else 0 := by
    intro x
    by_cases hx : x ^ 3 = 1
    · rw [if_neg (not_not.mpr hx), hx, sub_self, rho_zero, Int.cast_zero]
    · rw [if_pos hx]
      have hne : x ^ 3 - 1 ≠ 0 := sub_ne_zero.mpr hx
      have hsq := rho_sq hg hne
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; decide
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun x : ZMod p => x ^ 3 ≠ 1)).card = p - 3 := by
    have hdisj : Disjoint (Finset.univ.filter (fun x : ZMod p => x ^ 3 = 1))
        (Finset.univ.filter (fun x : ZMod p => x ^ 3 ≠ 1)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Finset.univ.filter (fun x : ZMod p => x ^ 3 = 1) ∪
        Finset.univ.filter (fun x : ZMod p => x ^ 3 ≠ 1) = Finset.univ := by
      ext x; simp [em]
    have hadd : (Finset.univ.filter (fun x : ZMod p => x ^ 3 = 1)).card +
        (Finset.univ.filter (fun x : ZMod p => x ^ 3 ≠ 1)).card = p := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
    rw [card_cube_eq_one hg hp3] at hadd
    omega
  rw [hcard]
  have hp_ge : 3 ≤ p := by
    have := hp.out.two_le
    omega
  rw [ZMod.natCast_eq_zero_iff]
  omega

private lemma jacobi_add_conj {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) (hp2 : p % 2 = 1) :
    let J := ∑ t : ZMod p, chi hg t * E.ofInt (rho hg (t - 1))
    J + E.conj J = E.ofInt (-d p) := by
  intro J
  have hJconj : E.conj J = ∑ t : ZMod p, chi hg t ^ 2 * E.ofInt (rho hg (t - 1)) := by
    simp only [J, map_sum, map_mul, conj_chi, E.conj_ofInt]
  have hsum0 : ∑ t : ZMod p, E.ofInt (rho hg (t - 1)) = 0 := by
    rw [← map_sum]
    have : ∑ t : ZMod p, rho hg (t - 1) = ∑ t : ZMod p, rho hg t :=
      Fintype.sum_equiv (Equiv.subRight (1 : ZMod p)) _ _ (fun _ => rfl)
    rw [this, sum_rho hg hp2, map_zero]
  rw [neg_d_eq_sum_rho hg hp2]
  symm
  conv_lhs => rw [map_sum]
  calc ∑ x : ZMod p, E.ofInt (rho hg (x ^ 3 - 1))
      = ∑ t : ZMod p, ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = t),
          E.ofInt (rho hg (x ^ 3 - 1)) := by
            rw [Finset.sum_fiberwise]
    _ = ∑ t : ZMod p,
          E.ofInt ((Finset.univ.filter (fun x : ZMod p => x ^ 3 = t)).card : ℤ) *
            E.ofInt (rho hg (t - 1)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have : ∀ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 3 = t),
                E.ofInt (rho hg (x ^ 3 - 1)) = E.ofInt (rho hg (t - 1)) := by
              intro x hx
              rw [(Finset.mem_filter.mp hx).2]
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
            congr 1
            rw [map_natCast]
    _ = ∑ t : ZMod p, (1 + chi hg t + chi hg t ^ 2) * E.ofInt (rho hg (t - 1)) := by
            refine Finset.sum_congr rfl fun t _ => by rw [card_cube_eq hg hp3]
    _ = (∑ t : ZMod p, E.ofInt (rho hg (t - 1))) + J + E.conj J := by
            rw [hJconj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
    _ = J + E.conj J := by rw [hsum0, zero_add]

private lemma inner_sum_eq {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp2 : p % 2 = 1) {u : ZMod p} (hu1 : u ≠ 1) :
    ∑ s ∈ Finset.univ.erase (0 : ZMod p), rho hg (u * s - 1) * rho hg (s - 1) =
      -rho hg u - 1 := by
  have hfull : ∑ s : ZMod p, rho hg (u * s - 1) * rho hg (s - 1) = -rho hg u := by
    have hdrop1 : ∑ s : ZMod p, rho hg (u * s - 1) * rho hg (s - 1) =
        ∑ s ∈ Finset.univ.erase (1 : ZMod p), rho hg (u * s - 1) * rho hg (s - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))]
      simp [rho_zero]
    rw [hdrop1]
    have hbij : ∑ s ∈ Finset.univ.erase (1 : ZMod p), rho hg (u * s - 1) * rho hg (s - 1) =
        ∑ v ∈ Finset.univ.erase u, rho hg v := by
      refine Finset.sum_nbij (fun s => u + (u - 1) * (s - 1)⁻¹) ?_ ?_ ?_ ?_
      · intro s hs
        have hs1 : s ≠ 1 := (Finset.mem_erase.mp hs).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have h0 : (u - 1) * (s - 1)⁻¹ = 0 := by linear_combination heq
        exact mul_ne_zero (sub_ne_zero.mpr hu1) (inv_ne_zero (sub_ne_zero.mpr hs1)) h0
      · intro s1 hs1 s2 hs2 heq
        have h1 : (s1 - 1)⁻¹ = (s2 - 1)⁻¹ :=
          mul_left_cancel₀ (sub_ne_zero.mpr hu1) (by linear_combination heq)
        have h2 : s1 - 1 = s2 - 1 := inv_injective h1
        linear_combination h2
      · intro v hv
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        refine ⟨1 + (u - 1) * (v - u)⁻¹, ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq
          have h0 : (u - 1) * (v - u)⁻¹ = 0 := by linear_combination heq
          exact mul_ne_zero (sub_ne_zero.mpr hu1) (inv_ne_zero (sub_ne_zero.mpr hvu)) h0
        · have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
          have hvu' : v - u ≠ 0 := sub_ne_zero.mpr hvu
          field_simp [hu1', hvu']
          ring
      · intro s hs
        have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs).1
        have hval : (u + (u - 1) * (s - 1)⁻¹) * (s - 1) = u * s - 1 := by
          field_simp [hs1]
          ring
        rw [← hval, rho_mul hg hp2, mul_assoc, ← sq, rho_sq hg hs1, mul_one]
    rw [hbij]
    have hsum := sum_rho hg hp2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hsum
    linarith
  have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun s => rho hg (u * s - 1) * rho hg (s - 1)) (Finset.mem_univ (0 : ZMod p))).symm
  rw [hfull] at hsplit
  have hm1 : (-1 : ZMod p) ≠ 0 := by
    simp
  have h0term : rho hg (u * 0 - 1) * rho hg (0 - 1) = 1 := by
    simp only [mul_zero, zero_sub, ← sq, rho_sq hg hm1]
  linarith

private lemma jacobi_mul_conj {g : (ZMod p)ˣ} (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (hp3 : p % 3 = 1) (hp2 : p % 2 = 1) :
    let J := ∑ t : ZMod p, chi hg t * E.ofInt (rho hg (t - 1))
    J * E.conj J = E.ofInt p := by
  intro J
  have hJconj : E.conj J = ∑ s : ZMod p, chi hg s ^ 2 * E.ofInt (rho hg (s - 1)) := by
    simp only [J, map_sum, map_mul, conj_chi, E.conj_ofInt]
  have hstep1 : J * E.conj J =
      ∑ u : ZMod p, chi hg u *
        E.ofInt (∑ s ∈ Finset.univ.erase (0 : ZMod p), rho hg (u * s - 1) * rho hg (s - 1)) := by
    rw [hJconj, Finset.sum_mul_sum, Finset.sum_comm]
    have hdrop0 : ∑ s : ZMod p, ∑ t : ZMod p,
          (chi hg t * E.ofInt (rho hg (t - 1))) * (chi hg s ^ 2 * E.ofInt (rho hg (s - 1))) =
        ∑ s ∈ Finset.univ.erase (0 : ZMod p), ∑ t : ZMod p,
          (chi hg t * E.ofInt (rho hg (t - 1))) * (chi hg s ^ 2 * E.ofInt (rho hg (s - 1))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      simp [chi_zero]
    rw [hdrop0]
    have hsubst : ∀ s ∈ Finset.univ.erase (0 : ZMod p),
        ∑ t : ZMod p,
          (chi hg t * E.ofInt (rho hg (t - 1))) * (chi hg s ^ 2 * E.ofInt (rho hg (s - 1))) =
        ∑ u : ZMod p,
          chi hg u * E.ofInt (rho hg (u * s - 1) * rho hg (s - 1)) := by
      intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      calc ∑ t : ZMod p,
              (chi hg t * E.ofInt (rho hg (t - 1))) * (chi hg s ^ 2 * E.ofInt (rho hg (s - 1)))
          = ∑ u : ZMod p,
              (chi hg (u * s) * E.ofInt (rho hg (u * s - 1))) *
                (chi hg s ^ 2 * E.ofInt (rho hg (s - 1))) :=
              (Fintype.sum_equiv (Equiv.mulRight₀ s hs0) _ _ (fun _ => rfl)).symm
        _ = ∑ u : ZMod p,
              chi hg u * E.ofInt (rho hg (u * s - 1) * rho hg (s - 1)) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [chi_mul hg hp3, map_mul]
              have h3 : chi hg s * chi hg s ^ 2 = 1 := by
                rw [← pow_succ', chi_cube hg hs0]
              linear_combination chi hg u * E.ofInt (rho hg (u * s - 1)) *
                E.ofInt (rho hg (s - 1)) * h3
    rw [Finset.sum_congr rfl hsubst, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum, Finset.mul_sum]
  rw [hstep1]
  -- Split off u = 0 and u = 1
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), chi_zero, zero_mul, zero_add]
  have h1mem : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
    Finset.mem_erase.mpr ⟨h10, Finset.mem_univ 1⟩
  rw [← Finset.add_sum_erase _ _ h1mem]
  -- Evaluate u = 1 term
  have hu1 : chi hg 1 *
      E.ofInt (∑ s ∈ Finset.univ.erase (0 : ZMod p), rho hg (1 * s - 1) * rho hg (s - 1)) =
      E.ofInt ((p : ℤ) - 2) := by
    rw [chi_one hg hp3, one_mul]
    congr 1
    rw [← Finset.add_sum_erase _ _ h1mem]
    simp only [one_mul, sub_self, rho_zero, mul_zero, zero_add]
    have hones : ∀ s ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
        rho hg (s - 1) * rho hg (s - 1) = 1 := by
      intro s hs
      have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs).1
      rw [← sq, rho_sq hg hs1]
    rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ.erase (0 : ZMod p)).erase 1).card = p - 2 := by
      rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ, ZMod.card]
      omega
    have hp2' : 2 ≤ p := hp.out.two_le
    rw [hcard, Nat.cast_sub hp2']
    norm_num
  -- Evaluate remaining sum over u ≠ 0, 1
  set U := (Finset.univ.erase (0 : ZMod p)).erase 1
  have hU : ∑ u ∈ U, chi hg u *
      E.ofInt (∑ s ∈ Finset.univ.erase (0 : ZMod p), rho hg (u * s - 1) * rho hg (s - 1)) =
      E.ofInt 2 := by
    have hterm : ∀ u ∈ U, chi hg u *
        E.ofInt (∑ s ∈ Finset.univ.erase (0 : ZMod p), rho hg (u * s - 1) * rho hg (s - 1)) =
        -(chi hg u * E.ofInt (rho hg u)) - chi hg u := by
      intro u hu
      have hu1' : u ≠ 1 := (Finset.mem_erase.mp hu).1
      rw [inner_sum_eq hg hp2 hu1', map_sub, map_neg, map_one]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hsum1 : ∑ u ∈ U, chi hg u * E.ofInt (rho hg u) = -1 := by
      have htot := sum_chi_rho hg hp3 hp2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), chi_zero, zero_mul, zero_add,
          ← Finset.add_sum_erase _ _ h1mem, chi_one hg hp3, rho_one hg hp2, map_one, mul_one] at htot
      exact eq_neg_of_add_eq_zero_right htot
    have hsum2 : ∑ u ∈ U, chi hg u = -1 := by
      have htot := sum_chi hg hp3
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), chi_zero, zero_add,
          ← Finset.add_sum_erase _ _ h1mem, chi_one hg hp3] at htot
      exact eq_neg_of_add_eq_zero_right htot
    rw [hsum1, hsum2, show (2 : ℤ) = 1 + 1 by norm_num, map_add, map_one]
    ring
  rw [hu1, hU, ← map_add]
  congr 1
  ring

end ZModChar

end OMA_a272203

theorem OMA.solution : type_of% @OMA.S_oeis_a272203.main := by
  intro p hp hp3 A B hA hB hpAB
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set J : OMA_a272203.E :=
    ∑ t : ZMod p, OMA_a272203.chi hg t * OMA_a272203.E.ofInt (OMA_a272203.rho hg (t - 1))
  have hadd := OMA_a272203.jacobi_add_conj hg hp3 hp2
  have hmul := OMA_a272203.jacobi_mul_conj hg hp3 hp2
  dsimp only at hadd hmul
  rw [OMA_a272203.E.add_conj] at hadd
  rw [OMA_a272203.E.mul_conj] at hmul
  have hre_add : 2 * J.re - J.im = -OMA.S_oeis_a272203.d p := congrArg OMA_a272203.E.re hadd
  have hre_mul : J.re ^ 2 - J.re * J.im + J.im ^ 2 = (p : ℤ) := congrArg OMA_a272203.E.re hmul
  have h4p : 4 * (p : ℤ) = OMA.S_oeis_a272203.d p ^ 2 + 3 * J.im ^ 2 := by
    calc 4 * (p : ℤ) = 4 * (J.re ^ 2 - J.re * J.im + J.im ^ 2) := by rw [← hre_mul]
      _ = (2 * J.re - J.im) ^ 2 + 3 * J.im ^ 2 := by ring
      _ = (-OMA.S_oeis_a272203.d p) ^ 2 + 3 * J.im ^ 2 := by rw [hre_add]
      _ = OMA.S_oeis_a272203.d p ^ 2 + 3 * J.im ^ 2 := by ring
  obtain ⟨a, ha⟩ := OMA_a272203.two_dvd_d hg hp3 hp2
  have hJim_even : (2 : ℤ) ∣ J.im := by
    have h2 : (2 : ℤ) ∣ 3 * J.im ^ 2 := by
      refine ⟨2 * (p : ℤ) - 2 * a ^ 2, ?_⟩
      rw [ha] at h4p
      linarith
    have h2' : (2 : ℤ) ∣ J.im ^ 2 := by
      have : J.im ^ 2 = 3 * J.im ^ 2 - 2 * J.im ^ 2 := by ring
      rw [this]
      exact dvd_sub h2 (dvd_mul_right 2 _)
    exact Int.prime_two.dvd_of_dvd_pow h2'
  obtain ⟨b, hb⟩ := hJim_even
  have hp_ab : (p : ℤ) = a ^ 2 + 3 * b ^ 2 := by
    rw [ha, hb] at h4p
    linarith
  have hp_AB : (p : ℤ) = (A : ℤ) ^ 2 + 3 * (B : ℤ) ^ 2 := by exact_mod_cast hpAB
  have haA : a ^ 2 = (A : ℤ) ^ 2 := OMA_a272203.unique_rep hp hp_ab hp_AB
  rw [ha, hp_AB]
  linear_combination -4 * haA
