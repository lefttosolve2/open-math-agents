import OMAStatements.S_mo_404733
import Mathlib

open OMA.S_mo_404733
open scoped Matrix

private lemma odd_pow_units (u : ℤˣ) {k : ℕ} (hk : Odd k) : u ^ k = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · ext
    simp [hk.neg_one_pow]

private lemma odd_neZero {n : ℕ} (hn : Odd n) : NeZero n :=
  ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩

private noncomputable def unitOfIntCoprime (n : ℕ) [NeZero n] (a : ℤ) (ha : a.gcd n = 1) :
    (ZMod n)ˣ :=
  Units.mkOfMulEqOne (a : ZMod n) (a.gcdA n : ZMod n) <| by
    have hbez : (a.gcd n : ℤ) = a * a.gcdA n + (n : ℤ) * a.gcdB n := Int.gcd_eq_gcd_ab a n
    rw [ha] at hbez
    have hcast := congrArg (Int.cast (R := ZMod n)) hbez
    simpa [ZMod.natCast_self] using hcast.symm

@[simp]
private lemma unitOfIntCoprime_val (n : ℕ) [NeZero n] (a : ℤ) (ha : a.gcd n = 1) :
    ((unitOfIntCoprime n a ha : (ZMod n)ˣ) : ZMod n) = (a : ZMod n) := rfl

private noncomputable def mulPermZMod (n : ℕ) [NeZero n] (a : ℤ) (ha : a.gcd n = 1) :
    Equiv.Perm (ZMod n) :=
  MulAction.toPerm (unitOfIntCoprime n a ha)

@[simp]
private lemma mulPermZMod_apply (n : ℕ) [NeZero n] (a : ℤ) (ha : a.gcd n = 1) (x : ZMod n) :
    mulPermZMod n a ha x = (a : ZMod n) * x := rfl

private lemma sign_addRight_one_zmod {n : ℕ} [NeZero n] (hn : Odd n) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = 1 := by
  have heq : Equiv.Perm.sign (finRotate n) = Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) := by
    apply Equiv.Perm.sign_eq_sign_of_equiv _ _ (ZMod.finEquiv n).toEquiv
    intro i
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      exact finRotate_apply i
  rw [← heq, sign_finRotate]
  obtain ⟨k, rfl⟩ := hn
  simp [pow_mul]

private lemma sign_addRight_zmod {n : ℕ} [NeZero n] (hn : Odd n) (c : ZMod n) :
    Equiv.Perm.sign (Equiv.addRight c) = 1 := by
  have hpow : Equiv.addRight c = (Equiv.addRight (1 : ZMod n)) ^ c.val := by
    ext x
    have : ∀ k : ℕ, ((Equiv.addRight (1 : ZMod n)) ^ k) x = x + (k : ZMod n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        simp [add_assoc]
    rw [this, ZMod.natCast_zmod_val]
    rfl
  rw [hpow, map_pow, sign_addRight_one_zmod hn, one_pow]

private lemma sign_mulLeft_units_zmod_prime {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p)
    (u : (ZMod p)ˣ) :
    ((Equiv.Perm.sign (Equiv.mulLeft u) : ℤˣ) : ℤ) = quadraticChar (ZMod p) (u : ZMod p) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hp2 : 2 < p := by
    have hge : 2 ≤ p := hp.out.two_le
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact absurd hodd (by decide)
    · exact hlt
  have hord : orderOf g = p - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  have hg_ne_one : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    omega
  have hg_sign : Equiv.Perm.sign (Equiv.mulLeft g) = -1 := by
    have hsupp : (Equiv.mulLeft g).support = Finset.univ := by
      ext x
      simp only [Equiv.Perm.mem_support, Equiv.coe_mulLeft, Finset.mem_univ, iff_true]
      intro hx
      exact hg_ne_one (mul_right_cancel (hx.trans (one_mul x).symm))
    have hcyc : (Equiv.mulLeft g).IsCycle := by
      refine ⟨1, ?_, ?_⟩
      · simpa using hg_ne_one
      · intro x _
        obtain ⟨k, hk⟩ := hg x
        refine ⟨k, ?_⟩
        have hpow : ∀ (m : ℤ) (z : (ZMod p)ˣ), ((Equiv.mulLeft g) ^ m) z = g ^ m * z := by
          intro m
          induction m using Int.induction_on with
          | zero => intro z; simp
          | succ m ih =>
            intro z
            rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one]
            simp [mul_assoc]
          | pred m ih =>
            intro z
            rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one]
            have hinv : (Equiv.mulLeft g)⁻¹ z = g⁻¹ * z := rfl
            rw [hinv, mul_assoc]
        change ((Equiv.mulLeft g) ^ k) 1 = x
        rw [hpow, mul_one]
        exact hk
    rw [hcyc.sign, hsupp, Finset.card_univ, hcard]
    obtain ⟨k, rfl⟩ := hodd
    simp [pow_mul]
  have hg_char : quadraticChar (ZMod p) (g : ZMod p) = -1 := by
    rw [quadraticChar_eq_neg_one_iff_not_one g.ne_zero, quadraticChar_one_iff_isSquare g.ne_zero]
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    let v : (ZMod p)ˣ := Units.mk0 y hy0
    have hgv : g = v ^ 2 := by
      ext
      simpa [v, sq] using hy
    have hpow1 : g ^ ((p - 1) / 2) = 1 := by
      rw [hgv, ← pow_mul]
      have h2m : 2 * ((p - 1) / 2) = Fintype.card (ZMod p)ˣ := by
        rw [hcard]
        obtain ⟨k, rfl⟩ := hodd
        omega
      rw [h2m, pow_card_eq_one]
    have hdvd : orderOf g ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hpow1
    rw [hord] at hdvd
    have hpos : 0 < (p - 1) / 2 := by omega
    have hle : p - 1 ≤ (p - 1) / 2 := Nat.le_of_dvd hpos hdvd
    omega
  obtain ⟨k, hk⟩ := hg u
  have hk' : g ^ k = u := hk
  have hk_nat : ∃ m : ℕ, g ^ m = u := by
    refine ⟨(k % (p - 1 : ℕ)).toNat, ?_⟩
    have hmod_nonneg : 0 ≤ k % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg k (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
    have hdiv : ((p - 1 : ℕ) : ℤ) * (k / (p - 1 : ℕ)) + k % (p - 1 : ℕ) = k :=
      Int.mul_ediv_add_emod k (p - 1 : ℕ)
    rw [← hk']
    conv_rhs => rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one,
      one_zpow, one_mul]
    rw [hord]
  obtain ⟨m, rfl⟩ := hk_nat
  have hmul : Equiv.mulLeft (g ^ m) = (Equiv.mulLeft g) ^ m := by
    clear hk hk'
    induction m with
    | zero => ext x; simp
    | succ m ih =>
      apply Equiv.ext
      intro x
      conv_rhs => rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
      change g ^ (m + 1) * x = g * (g ^ m * x)
      rw [pow_succ', mul_assoc]
  rw [hmul, map_pow, Units.val_pow_eq_pow_val, hg_sign, Units.val_neg, Units.val_one]
  rw [Units.val_pow_eq_pow_val, map_pow, hg_char]

private lemma zolotarev_prime {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (a : ℤ)
    (ha : a.gcd p = 1) :
    ((Equiv.Perm.sign (mulPermZMod p a ha) : ℤˣ) : ℤ) = legendreSym p a := by
  let u : (ZMod p)ˣ := unitOfIntCoprime p a ha
  have hsign : Equiv.Perm.sign (mulPermZMod p a ha) = Equiv.Perm.sign (Equiv.mulLeft u) := by
    rw [← Equiv.Perm.sign_extendDomain (Equiv.mulLeft u) (unitsEquivNeZero (G₀ := ZMod p))]
    congr 1
    ext x
    by_cases hx : x = 0
    · subst hx
      simp [mulPermZMod, Equiv.Perm.extendDomain]
    · simp only [mulPermZMod_apply]
      have hne : (fun y : ZMod p => y ≠ 0) x := hx
      rw [Equiv.Perm.extendDomain_apply_subtype (Equiv.mulLeft u) (unitsEquivNeZero (G₀ := ZMod p))
        hne]
      simp [unitsEquivNeZero, u]
  rw [hsign, sign_mulLeft_units_zmod_prime hodd u]
  simp [legendreSym, u]

private lemma sign_mulPermZMod_mul {p m : ℕ} [NeZero p] [NeZero m] (hp : Odd p) (hm : Odd m)
    (a : ℤ) (hpm : a.gcd (p * m) = 1) (hp1 : a.gcd p = 1) (hm1 : a.gcd m = 1) :
    Equiv.Perm.sign (mulPermZMod (p * m) a hpm) =
      Equiv.Perm.sign (mulPermZMod p a hp1) * Equiv.Perm.sign (mulPermZMod m a hm1) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hpm_pos : 0 < p * m := Nat.mul_pos hp_pos hm_pos
  have : NeZero (p * m) := ⟨hpm_pos.ne'⟩
  let e : ZMod m × ZMod p ≃ ZMod (p * m) :=
    { toFun := fun rq => ((rq.1.val + m * rq.2.val : ℕ) : ZMod (p * m))
      invFun := fun x => (((x.val % m : ℕ) : ZMod m), ((x.val / m : ℕ) : ZMod p))
      left_inv := by
        rintro ⟨r, q⟩
        have hlt : r.val + m * q.val < p * m := by
          have hr : r.val < m := r.val_lt
          have hq : q.val < p := q.val_lt
          nlinarith
        have hval : (((r.val + m * q.val : ℕ) : ZMod (p * m))).val = r.val + m * q.val :=
          ZMod.val_natCast_of_lt hlt
        apply Prod.ext
        · simp only [hval]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.val_lt, ZMod.natCast_zmod_val]
        · simp only [hval]
          rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt r.val_lt, zero_add,
            ZMod.natCast_zmod_val]
      right_inv := by
        intro x
        have hlt1 : x.val % m < m := Nat.mod_lt _ hm_pos
        have hlt2 : x.val / m < p := by
          have hxlt : x.val < p * m := x.val_lt
          rw [Nat.div_lt_iff_lt_mul hm_pos]
          linarith
        simp only [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2]
        rw [Nat.mod_add_div, ZMod.natCast_zmod_val] }
  let a₀ : ℕ := (a % ((p * m : ℕ) : ℤ)).toNat
  have ha₀_mod : (a₀ : ℤ) = a % ((p * m : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (by positivity))
  have ha₀_pm : (a₀ : ZMod (p * m)) = (a : ZMod (p * m)) := by
    rw [← Int.cast_natCast, ha₀_mod, ZMod.intCast_mod]
  have ha₀_p : (a₀ : ZMod p) = (a : ZMod p) := by
    have hcast : ((a₀ : ℤ) : ZMod p) = ((a % ((p * m : ℕ) : ℤ)) : ZMod p) := by rw [ha₀_mod]
    rw [Int.cast_natCast] at hcast
    rw [hcast]
    have hdvd : (p : ℤ) ∣ ((p * m : ℕ) : ℤ) := by push_cast; exact dvd_mul_right _ _
    rw [← ZMod.intCast_mod, Int.emod_emod_of_dvd a hdvd, ZMod.intCast_mod]
  have ha₀_m : (a₀ : ZMod m) = (a : ZMod m) := by
    have hcast : ((a₀ : ℤ) : ZMod m) = ((a % ((p * m : ℕ) : ℤ)) : ZMod m) := by rw [ha₀_mod]
    rw [Int.cast_natCast] at hcast
    rw [hcast]
    have hdvd : (m : ℤ) ∣ ((p * m : ℕ) : ℤ) := by push_cast; exact dvd_mul_left _ _
    rw [← ZMod.intCast_mod, Int.emod_emod_of_dvd a hdvd, ZMod.intCast_mod]
  let c : ZMod m → ZMod p := fun r => (((a₀ * r.val) / m : ℕ) : ZMod p)
  let Φ₁ : Equiv.Perm (ZMod m × ZMod p) :=
    Equiv.prodCongrRight (fun r => (Equiv.addRight (c r)) * (mulPermZMod p a hp1))
  let Φ₂ : Equiv.Perm (ZMod m × ZMod p) :=
    Equiv.prodCongrLeft (fun _ => mulPermZMod m a hm1)
  have hconj : ∀ x : ZMod m × ZMod p, e ((Φ₂ * Φ₁) x) = mulPermZMod (p * m) a hpm (e x) := by
    rintro ⟨r, q⟩
    have hΦ : (Φ₂ * Φ₁) (r, q) = (mulPermZMod m a hm1 r, (a : ZMod p) * q + c r) := by
      simp [Φ₁, Φ₂, Equiv.Perm.mul_apply]
    rw [hΦ]
    change e (mulPermZMod m a hm1 r, (a : ZMod p) * q + c r) =
      (a : ZMod (p * m)) * ((r.val + m * q.val : ℕ) : ZMod (p * m))
    have h1 : (mulPermZMod m a hm1 r).val = (a₀ * r.val) % m := by
      simp only [mulPermZMod_apply, ← ha₀_m]
      conv_lhs => rw [← ZMod.natCast_zmod_val r, ← Nat.cast_mul, ZMod.val_natCast]
    have h2 : ((a : ZMod p) * q + c r).val = (a₀ * q.val + (a₀ * r.val) / m) % p := by
      simp only [← ha₀_p, c]
      conv_lhs => rw [← ZMod.natCast_zmod_val q, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
    change (((mulPermZMod m a hm1 r).val + m * ((a : ZMod p) * q + c r).val : ℕ) : ZMod (p * m)) = _
    rw [h1, h2, ← ha₀_pm]
    rw [← Nat.cast_mul]
    have heq_mod : ((a₀ * r.val) % m + m * ((a₀ * q.val + (a₀ * r.val) / m) % p)) % (p * m) =
        (a₀ * (r.val + m * q.val)) % (p * m) := by
      have hdiv_r : (a₀ * r.val) % m + m * ((a₀ * r.val) / m) = a₀ * r.val := Nat.mod_add_div _ _
      have hdiv_q : (a₀ * q.val + (a₀ * r.val) / m) % p +
          p * ((a₀ * q.val + (a₀ * r.val) / m) / p) = a₀ * q.val + (a₀ * r.val) / m :=
        Nat.mod_add_div _ _
      have hsum : a₀ * (r.val + m * q.val) =
          ((a₀ * r.val) % m + m * ((a₀ * q.val + (a₀ * r.val) / m) % p)) +
          (p * m) * ((a₀ * q.val + (a₀ * r.val) / m) / p) := by
        nlinarith
      rw [hsum, Nat.add_mul_mod_self_left]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, heq_mod]
  have hsign := Equiv.Perm.sign_eq_sign_of_equiv (Φ₂ * Φ₁) (mulPermZMod (p * m) a hpm) e hconj
  rw [← hsign, map_mul]
  have hΦ₂ : Equiv.Perm.sign Φ₂ = Equiv.Perm.sign (mulPermZMod m a hm1) := by
    simp only [Φ₂, Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_univ, ZMod.card]
    exact odd_pow_units _ hp
  have hΦ₁ : Equiv.Perm.sign Φ₁ = Equiv.Perm.sign (mulPermZMod p a hp1) := by
    simp only [Φ₁, Equiv.Perm.sign_prodCongrRight, map_mul, sign_addRight_zmod hp, one_mul,
      Finset.prod_const, Finset.card_univ, ZMod.card]
    exact odd_pow_units _ hm
  rw [hΦ₂, hΦ₁, mul_comm]

private lemma zolotarev_odd (n : ℕ) (hn : Odd n) (a : ℤ) (ha : a.gcd n = 1) :
    haveI : NeZero n := odd_neZero hn
    ((Equiv.Perm.sign (mulPermZMod n a ha) : ℤˣ) : ℤ) = jacobiSym a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have : NeZero n := odd_neZero hn
    by_cases hn1 : n = 1
    · subst hn1
      have : mulPermZMod 1 a ha = 1 := Subsingleton.elim _ _
      simp [this, jacobiSym.one_right]
    · have hgt1 : 1 < n := by
        have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
        omega
      let p := n.minFac
      let m := n / p
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hpm : p * m = n := Nat.mul_div_cancel' hp_dvd
      have hodd_pm : Odd (p * m) := hpm.symm ▸ hn
      have hp_odd : Odd p := (Nat.odd_mul.mp hodd_pm).1
      have hm_odd : Odd m := (Nat.odd_mul.mp hodd_pm).2
      have : NeZero p := odd_neZero hp_odd
      have : NeZero m := odd_neZero hm_odd
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp_prime.one_lt
      have hap : a.gcd p = 1 := by
        have h1 : a.gcd p ∣ a.gcd n := Nat.gcd_dvd_gcd_of_dvd_right _ hp_dvd
        rw [ha] at h1
        exact Nat.eq_one_of_dvd_one h1
      have ham : a.gcd m = 1 := by
        have hm_dvd : m ∣ n := ⟨p, by linarith⟩
        have h1 : a.gcd m ∣ a.gcd n := Nat.gcd_dvd_gcd_of_dvd_right _ hm_dvd
        rw [ha] at h1
        exact Nat.eq_one_of_dvd_one h1
      have ha_pm : a.gcd ((p * m : ℕ) : ℤ) = 1 := by rwa [hpm]
      have hsign_eq : Equiv.Perm.sign (mulPermZMod n a ha) =
          Equiv.Perm.sign (mulPermZMod (p * m) a ha_pm) := by
        have haux : ∀ (k : ℕ) [NeZero k] (hk : k = n) (hka : a.gcd k = 1),
            Equiv.Perm.sign (mulPermZMod n a ha) = Equiv.Perm.sign (mulPermZMod k a hka) := by
          rintro k _ rfl hka
          rfl
        exact haux (p * m) hpm ha_pm
      rw [hsign_eq, sign_mulPermZMod_mul hp_odd hm_odd a ha_pm hap ham, Units.val_mul]
      rw [zolotarev_prime hp_odd a hap, ih m hm_lt hm_odd ham]
      rw [jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.mul_right, hpm]

private lemma qint_three_term (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (x s : ℤ) :
    q ^ s * qint q x - (1 + q ^ s) * qint q (x + s) + qint q (x + 2 * s) = 0 := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  simp only [qint]
  have h1 : q ^ (x + s) = q ^ x * q ^ s := zpow_add₀ hq0 x s
  have h2 : q ^ (x + 2 * s) = q ^ x * q ^ s * q ^ s := by
    rw [two_mul, ← add_assoc, zpow_add₀ hq0, zpow_add₀ hq0]
  rw [h1, h2]
  field_simp [h1q]
  ring

private lemma det_eq_zero_of_not_coprime_a {a : ℤ} {n : ℕ} (hn : Odd n)
    (hnc : a.gcd n ≠ 1) (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun j k : Fin n =>
      qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det = 0 := by
  let d := a.gcd n
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right _ _
  have hd_odd : Odd d := hn.of_dvd_nat hd_dvd_n
  have hd_ge3 : 3 ≤ d := by
    obtain ⟨t, ht⟩ := hd_odd
    have : d ≠ 1 := hnc
    omega
  let m := n / d
  have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd_n
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (odd_neZero hn).out
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
    rw [hm0, mul_zero] at hdm
    omega
  have hm_lt : m < n := by nlinarith
  have h2m_lt : 2 * m < n := by nlinarith
  have hd_dvd_a : (d : ℤ) ∣ a := Int.gcd_dvd_left a n
  obtain ⟨a', ha'⟩ := hd_dvd_a
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k : Fin n => qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)
  let j₀ : Fin n := ⟨0, hn_pos⟩
  let j₁ : Fin n := ⟨m, hm_lt⟩
  let j₂ : Fin n := ⟨2 * m, h2m_lt⟩
  have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]; omega
  have hj02 : j₀ ≠ j₂ := by simp [j₀, j₂, Fin.ext_iff]; omega
  have hj12 : j₁ ≠ j₂ := by simp [j₁, j₂, Fin.ext_iff]; omega
  let v : Fin n → ℝ := fun j =>
    if j = j₀ then q ^ a' else if j = j₁ then -(1 + q ^ a') else if j = j₂ then 1 else 0
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have h2 := congrFun hv0 j₂
    simp [v, hj02.symm, hj12.symm] at h2
  · ext k
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hsum : ∑ j : Fin n, v j * M j k =
        q ^ a' * M j₀ k + -(1 + q ^ a') * M j₁ k + 1 * M j₂ k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩)]
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_erase.mpr ⟨hj02.symm, Finset.mem_univ j₂⟩⟩)]
      have hrest : ∑ x ∈ ((Finset.univ.erase j₀).erase j₁).erase j₂, v x * M x k = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_erase] at hx
        simp [v, hx.1, hx.2.1, hx.2.2.1]
      rw [hrest, add_zero]
      simp [v, hj01.symm, hj02.symm, hj12.symm, add_assoc]
    rw [hsum, one_mul]
    have hn_ne : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have ham_eq : a * (m : ℤ) = a' * (n : ℤ) := by
      have hdmz : (d : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast hdm
      rw [ha', ← hdmz]
      ring
    have he1 : (a * ((j₁ : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / (n : ℤ) =
        (a * ((j₀ : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / (n : ℤ) + a' := by
      have hnum : a * ((j₁ : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ) =
          (a * ((j₀ : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) + a' * (n : ℤ) := by
        simp only [j₀, j₁, Nat.cast_zero, zero_add]
        linarith
      rw [hnum, Int.add_mul_ediv_right _ _ hn_ne]
    have he2 : (a * ((j₂ : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / (n : ℤ) =
        (a * ((j₀ : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / (n : ℤ) + 2 * a' := by
      have hnum : a * ((j₂ : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ) =
          (a * ((j₀ : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) + (2 * a') * (n : ℤ) := by
        simp only [j₀, j₂, Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      rw [hnum, Int.add_mul_ediv_right _ _ hn_ne]
    simp only [M, Matrix.of_apply, he1, he2]
    have h3 := qint_three_term q hq0 hq1 ((a * ((j₀ : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n) a'
    linarith

private lemma det_eq_zero_of_not_coprime_a_succ {a : ℤ} {n : ℕ} (hn : Odd n)
    (hnc : (a + 1).gcd n ≠ 1) (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun j k : Fin n =>
      qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det = 0 := by
  let d := (a + 1).gcd n
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right _ _
  have hd_odd : Odd d := hn.of_dvd_nat hd_dvd_n
  have hd_ge3 : 3 ≤ d := by
    obtain ⟨t, ht⟩ := hd_odd
    have : d ≠ 1 := hnc
    omega
  let m := n / d
  have hdm : d * m = n := Nat.mul_div_cancel' hd_dvd_n
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (odd_neZero hn).out
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
    rw [hm0, mul_zero] at hdm
    omega
  have hm_lt : m < n := by nlinarith
  have h2m_lt : 2 * m < n := by nlinarith
  have hd_dvd_b : (d : ℤ) ∣ (a + 1) := Int.gcd_dvd_left (a + 1) n
  obtain ⟨b', hb'⟩ := hd_dvd_b
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k : Fin n => qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)
  let k₀ : Fin n := ⟨0, hn_pos⟩
  let k₁ : Fin n := ⟨m, hm_lt⟩
  let k₂ : Fin n := ⟨2 * m, h2m_lt⟩
  have hk01 : k₀ ≠ k₁ := by simp [k₀, k₁, Fin.ext_iff]; omega
  have hk02 : k₀ ≠ k₂ := by simp [k₀, k₂, Fin.ext_iff]; omega
  have hk12 : k₁ ≠ k₂ := by simp [k₁, k₂, Fin.ext_iff]; omega
  let v : Fin n → ℝ := fun k =>
    if k = k₀ then q ^ (-b') else if k = k₁ then -(1 + q ^ (-b')) else if k = k₂ then 1 else 0
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have h2 := congrFun hv0 k₂
    simp [v, hk02.symm, hk12.symm] at h2
  · ext j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum : ∑ k : Fin n, M j k * v k =
        q ^ (-b') * M j k₀ + -(1 + q ^ (-b')) * M j k₁ + 1 * M j k₂ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k₁⟩)]
      rw [← Finset.add_sum_erase _ _
        (Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_erase.mpr ⟨hk02.symm, Finset.mem_univ k₂⟩⟩)]
      have hrest : ∑ x ∈ ((Finset.univ.erase k₀).erase k₁).erase k₂, M j x * v x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_erase] at hx
        simp [v, hx.1, hx.2.1, hx.2.2.1]
      rw [hrest, add_zero]
      simp [v, hk01.symm, hk02.symm, hk12.symm, mul_comm, add_assoc]
    rw [hsum, one_mul]
    have hn_ne : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hbm_eq : (a + 1) * (m : ℤ) = b' * (n : ℤ) := by
      have hdmz : (d : ℤ) * (m : ℤ) = (n : ℤ) := by exact_mod_cast hdm
      rw [hb', ← hdmz]
      ring
    have he1 : (a * (j + 1 : ℤ) - (a + 1) * ((k₁ : ℕ) + 1 : ℤ)) / (n : ℤ) =
        (a * (j + 1 : ℤ) - (a + 1) * ((k₀ : ℕ) + 1 : ℤ)) / (n : ℤ) + (-b') := by
      have hnum : a * (j + 1 : ℤ) - (a + 1) * ((k₁ : ℕ) + 1 : ℤ) =
          (a * (j + 1 : ℤ) - (a + 1) * ((k₀ : ℕ) + 1 : ℤ)) + (-b') * (n : ℤ) := by
        simp only [k₀, k₁, Nat.cast_zero, zero_add]
        linarith
      rw [hnum, Int.add_mul_ediv_right _ _ hn_ne]
    have he2 : (a * (j + 1 : ℤ) - (a + 1) * ((k₂ : ℕ) + 1 : ℤ)) / (n : ℤ) =
        (a * (j + 1 : ℤ) - (a + 1) * ((k₀ : ℕ) + 1 : ℤ)) / (n : ℤ) + 2 * (-b') := by
      have hnum : a * (j + 1 : ℤ) - (a + 1) * ((k₂ : ℕ) + 1 : ℤ) =
          (a * (j + 1 : ℤ) - (a + 1) * ((k₀ : ℕ) + 1 : ℤ)) + (2 * (-b')) * (n : ℤ) := by
        simp only [k₀, k₂, Nat.cast_zero, zero_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      rw [hnum, Int.add_mul_ediv_right _ _ hn_ne]
    simp only [M, Matrix.of_apply, he1, he2]
    have h3 := qint_three_term q hq0 hq1 ((a * (j + 1 : ℤ) - (a + 1) * ((k₀ : ℕ) + 1 : ℤ)) / n) (-b')
    linarith

private lemma two_mul_sum_fin_succ (n : ℕ) :
    2 * ∑ j : Fin n, (j.val + 1) = n * (n + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => k + 1) n]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma prod_zpow_eq_zpow_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ℝ)
    (hq0 : q ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, q ^ f i = q ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hq0, ih]

private noncomputable def Vmat (n : ℕ) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r s =>
    (if s = r then 1 else 0) -
      if r.val = 0 then (if s.val = n - 1 then q⁻¹ else 0)
      else (if s.val + 1 = r.val then 1 else 0)

private noncomputable def Tmat (n : ℕ) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r s => if s ≤ r then 1 else q⁻¹

private def Wmat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r s => if s ≤ r then 1 else 0

private lemma Vmat_mul_Tmat {n : ℕ} (hn : 0 < n) (q : ℝ) :
    Vmat n q * Tmat n q = (1 - q⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext r s
  simp only [Matrix.mul_apply, Vmat, sub_mul, Finset.sum_sub_distrib, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have h1 : ∑ x : Fin n, (if x = r then (1 : ℝ) else 0) * Tmat n q x s = Tmat n q r s := by
    simp
  rw [h1]
  by_cases hr : r.val = 0
  · simp only [hr, ↓reduceIte]
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
    have h2 : ∑ x : Fin n, (if x.val = n - 1 then q⁻¹ else 0) * Tmat n q x s =
        q⁻¹ * Tmat n q last s := by
      rw [Finset.sum_eq_single last]
      · simp [last]
      · intro b _ hb
        have hbn : b.val ≠ n - 1 := fun h => hb (Fin.ext h)
        simp [hbn]
      · intro h; exact absurd (Finset.mem_univ last) h
    rw [h2]
    have hlast : s ≤ last := by
      change s.val ≤ n - 1
      omega
    have hTlast : Tmat n q last s = 1 := by simp [Tmat, hlast]
    rw [hTlast, mul_one]
    by_cases hsr : r = s
    · subst hsr
      simp [Tmat]
    · have hnotle : ¬ s ≤ r := by
        intro hle
        apply hsr
        apply Fin.ext
        have : s.val ≤ r.val := hle
        omega
      simp [Tmat, hnotle, hsr]
  · simp only [hr, ↓reduceIte]
    let prev : Fin n := ⟨r.val - 1, by omega⟩
    have hprev_val : prev.val = r.val - 1 := rfl
    have h2 : ∑ x : Fin n, (if x.val + 1 = r.val then (1 : ℝ) else 0) * Tmat n q x s =
        Tmat n q prev s := by
      rw [Finset.sum_eq_single prev]
      · simp [hprev_val, Nat.sub_add_cancel (by omega : 1 ≤ r.val)]
      · intro b _ hb
        have hbn : b.val + 1 ≠ r.val := fun h => hb (Fin.ext (by omega))
        simp [hbn]
      · intro h; exact absurd (Finset.mem_univ prev) h
    rw [h2]
    by_cases hsr : r = s
    · subst hsr
      have hnotle : ¬ r ≤ prev := by
        change ¬ r.val ≤ prev.val
        omega
      simp [Tmat, hnotle]
    · by_cases hle : s ≤ r
      · have hlep : s ≤ prev := by
          have hlt : s.val < r.val := lt_of_le_of_ne hle (fun h => hsr (Fin.ext h.symm))
          change s.val ≤ prev.val
          omega
        simp [Tmat, hle, hlep, hsr]
      · have hnotlep : ¬ s ≤ prev := by
          intro h
          apply hle
          have : s.val ≤ prev.val := h
          change s.val ≤ r.val
          omega
        simp [Tmat, hle, hnotlep, hsr]

private lemma det_Vmat {n : ℕ} (hn : 0 < n) (q : ℝ) : (Vmat n q).det = 1 - q⁻¹ := by
  have hW_lower : (Wmat n).IsLowerTriangular := by
    intro r s hlt
    have hnotle : ¬ s ≤ r := not_le.mpr hlt
    simp [Wmat, hnotle]
  have hW_det : (Wmat n).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hW_lower]
    apply Finset.prod_eq_one
    intro i _
    simp [Wmat]
  have hVW_entry : ∀ r s : Fin n, (Vmat n q * Wmat n) r s =
      if r.val = 0 then (if s.val = 0 then 1 - q⁻¹ else -q⁻¹)
      else (if s = r then 1 else 0) := by
    intro r s
    simp only [Matrix.mul_apply, Vmat, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ x : Fin n, (if x = r then (1 : ℝ) else 0) * Wmat n x s = Wmat n r s := by simp
    rw [h1]
    by_cases hr : r.val = 0
    · simp only [hr, ↓reduceIte]
      let last : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
      have h2 : ∑ x : Fin n, (if x.val = n - 1 then q⁻¹ else 0) * Wmat n x s =
          q⁻¹ * Wmat n last s := by
        rw [Finset.sum_eq_single last]
        · simp [last]
        · intro b _ hb
          have hbn : b.val ≠ n - 1 := fun h => hb (Fin.ext h)
          simp [hbn]
        · intro h; exact absurd (Finset.mem_univ last) h
      rw [h2]
      have hlast : s ≤ last := by change s.val ≤ n - 1; omega
      rw [show Wmat n last s = 1 by simp [Wmat, hlast], mul_one]
      by_cases hs : s.val = 0
      · have hsr : s ≤ r := by change s.val ≤ r.val; omega
        simp [Wmat, hsr, hs]
      · have hnotle : ¬ s ≤ r := by change ¬ s.val ≤ r.val; omega
        simp [Wmat, hnotle, hs]
    · simp only [hr, ↓reduceIte]
      let prev : Fin n := ⟨r.val - 1, by omega⟩
      have hprev_val : prev.val = r.val - 1 := rfl
      have h2 : ∑ x : Fin n, (if x.val + 1 = r.val then (1 : ℝ) else 0) * Wmat n x s =
          Wmat n prev s := by
        rw [Finset.sum_eq_single prev]
        · simp [hprev_val, Nat.sub_add_cancel (by omega : 1 ≤ r.val)]
        · intro b _ hb
          have hbn : b.val + 1 ≠ r.val := fun h => hb (Fin.ext (by omega))
          simp [hbn]
        · intro h; exact absurd (Finset.mem_univ prev) h
      rw [h2]
      by_cases hsr : s = r
      · subst hsr
        have hnotle : ¬ s ≤ prev := by
          change ¬ s.val ≤ prev.val
          omega
        simp [Wmat, hnotle]
      · by_cases hle : s ≤ r
        · have hlep : s ≤ prev := by
            have hlt : s.val < r.val := lt_of_le_of_ne hle (fun h => hsr (Fin.ext h))
            change s.val ≤ prev.val
            omega
          simp [Wmat, hle, hlep, hsr]
        · have hnotlep : ¬ s ≤ prev := by
            intro h
            apply hle
            have : s.val ≤ prev.val := h
            change s.val ≤ r.val
            omega
          simp [Wmat, hle, hnotlep, hsr]
  have hVW_upper : (Vmat n q * Wmat n).IsUpperTriangular := by
    intro r s hlt
    rw [hVW_entry]
    have hr0 : r.val ≠ 0 := by
      have : s.val < r.val := hlt
      omega
    have hsr : s ≠ r := ne_of_lt hlt
    simp [hr0, hsr]
  have hVW_det : (Vmat n q * Wmat n).det = 1 - q⁻¹ := by
    rw [Matrix.det_of_isUpperTriangular hVW_upper]
    let z0 : Fin n := ⟨0, hn⟩
    rw [Finset.prod_eq_single z0]
    · rw [hVW_entry]; simp [z0]
    · intro b _ hb
      rw [hVW_entry]
      have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [hb0]
    · intro h; exact absurd (Finset.mem_univ z0) h
  calc (Vmat n q).det = (Vmat n q).det * 1 := (mul_one _).symm
    _ = (Vmat n q).det * (Wmat n).det := by rw [hW_det]
    _ = (Vmat n q * Wmat n).det := (Matrix.det_mul _ _).symm
    _ = 1 - q⁻¹ := hVW_det

private lemma det_first_coprime {a : ℤ} {n : ℕ} (hn : Odd n)
    (ha : a.gcd n = 1) (ha1 : (a + 1).gcd n = 1) (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun j k : Fin n =>
      qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det =
    -(jacobiSym (a * (a + 1)) n : ℝ) * q ^ ((1 - 3 * (n : ℤ)) / 2) := by
  have : NeZero n := odd_neZero hn
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_z_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn_pos
  let eZ : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  have heZ_val : ∀ i : Fin n, (eZ i).val = i.val := by
    intro i
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m => rfl
  have heZ_cast : ∀ i : Fin n, eZ i = ((i.val : ℕ) : ZMod n) := by
    intro i
    apply ZMod.val_injective
    rw [heZ_val, ZMod.val_natCast_of_lt i.isLt]
  let π : Equiv.Perm (Fin n) :=
    eZ.symm.permCongr ((mulPermZMod n a ha) * Equiv.addRight 1)
  let σ : Equiv.Perm (Fin n) :=
    eZ.symm.permCongr ((mulPermZMod n (a + 1) ha1) * Equiv.addRight 1)
  have hπ_apply : ∀ j : Fin n, eZ (π j) = (a : ZMod n) * ((j.val + 1 : ℤ) : ZMod n) := by
    intro j
    simp only [π, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.Perm.mul_apply, mulPermZMod_apply, Equiv.coe_addRight]
    rw [heZ_cast]
    push_cast
    rfl
  have hσ_apply : ∀ k : Fin n, eZ (σ k) = ((a + 1 : ℤ) : ZMod n) * ((k.val + 1 : ℤ) : ZMod n) := by
    intro k
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.Perm.mul_apply, mulPermZMod_apply, Equiv.coe_addRight]
    rw [heZ_cast]
    push_cast
    rfl
  let Q : Fin n → ℤ := fun r => (a * (((π.symm r).val : ℤ) + 1)) / (n : ℤ)
  let P : Fin n → ℤ := fun s => ((a + 1) * (((σ.symm s).val : ℤ) + 1)) / (n : ℤ)
  have hQ_eq : ∀ r : Fin n, a * (((π.symm r).val : ℤ) + 1) = Q r * (n : ℤ) + (r.val : ℤ) := by
    intro r
    have hrem : (a * (((π.symm r).val : ℤ) + 1)) % (n : ℤ) = (r.val : ℤ) := by
      have hz : Int.cast (R := ZMod n) (a * (((π.symm r).val : ℤ) + 1)) = eZ r := by
        have h1 := hπ_apply (π.symm r)
        simp only [Equiv.apply_symm_apply] at h1
        rw [Int.cast_mul, h1]
      rw [← ZMod.val_intCast, hz, heZ_val]
    have hdiv := Int.mul_ediv_add_emod (a * (((π.symm r).val : ℤ) + 1)) (n : ℤ)
    rw [hrem] at hdiv
    dsimp only [Q]
    linarith
  have hP_eq : ∀ s : Fin n, (a + 1) * (((σ.symm s).val : ℤ) + 1) = P s * (n : ℤ) + (s.val : ℤ) := by
    intro s
    have hrem : ((a + 1) * (((σ.symm s).val : ℤ) + 1)) % (n : ℤ) = (s.val : ℤ) := by
      have hz : Int.cast (R := ZMod n) ((a + 1) * (((σ.symm s).val : ℤ) + 1)) = eZ s := by
        have h1 := hσ_apply (σ.symm s)
        simp only [Equiv.apply_symm_apply] at h1
        rw [Int.cast_mul, h1]
      rw [← ZMod.val_intCast, hz, heZ_val]
    have hdiv := Int.mul_ediv_add_emod ((a + 1) * (((σ.symm s).val : ℤ) + 1)) (n : ℤ)
    rw [hrem] at hdiv
    dsimp only [P]
    linarith
  have hsum_PQ : ∑ s : Fin n, P s - ∑ r : Fin n, Q r = ((n : ℤ) + 1) / 2 := by
    have hsumP : (n : ℤ) * ∑ s : Fin n, P s =
        (a + 1) * ∑ k : Fin n, ((k.val : ℤ) + 1) - ∑ s : Fin n, (s.val : ℤ) := by
      rw [Finset.mul_sum]
      have : ∑ s : Fin n, (n : ℤ) * P s =
          ∑ s : Fin n, ((a + 1) * (((σ.symm s).val : ℤ) + 1) - (s.val : ℤ)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        linarith [hP_eq s]
      rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      rw [Equiv.sum_comp σ.symm (fun k : Fin n => ((k.val : ℤ) + 1))]
    have hsumQ : (n : ℤ) * ∑ r : Fin n, Q r =
        a * ∑ j : Fin n, ((j.val : ℤ) + 1) - ∑ r : Fin n, (r.val : ℤ) := by
      rw [Finset.mul_sum]
      have : ∑ r : Fin n, (n : ℤ) * Q r =
          ∑ r : Fin n, (a * (((π.symm r).val : ℤ) + 1) - (r.val : ℤ)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        linarith [hQ_eq r]
      rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      rw [Equiv.sum_comp π.symm (fun j : Fin n => ((j.val : ℤ) + 1))]
    have hsum_id : 2 * ∑ j : Fin n, ((j.val : ℤ) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by
      exact_mod_cast two_mul_sum_fin_succ n
    obtain ⟨t, ht⟩ := hn
    have hdiv2 : ((n : ℤ) + 1) / 2 = (t : ℤ) + 1 := by omega
    have hsum_id' : ∑ j : Fin n, ((j.val : ℤ) + 1) = (n : ℤ) * (((n : ℤ) + 1) / 2) := by
      rw [hdiv2]
      have : (n : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      nlinarith
    have hdiff : (n : ℤ) * (∑ s : Fin n, P s - ∑ r : Fin n, Q r) =
        (n : ℤ) * (((n : ℤ) + 1) / 2) := by
      linarith
    exact mul_left_cancel₀ hn_z_pos.ne' hdiff
  let v : Matrix (Fin n) Unit ℝ := fun r _ => q ^ (-Q r)
  let u : Matrix Unit (Fin n) ℝ := fun _ s => q ^ (P s)
  have hS : (u * (Vmat n q * v)) () () = q - 1 := by
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩
    let prev : Fin n → Fin n := fun r =>
      if hr : r.val = 0 then last else ⟨r.val - 1, by omega⟩
    have hprev_zmod : ∀ r : Fin n, eZ (prev r) = eZ r - 1 := by
      intro r
      by_cases hr : r.val = 0
      · simp only [prev, hr, ↓reduceDIte, heZ_cast, last]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ZMod.natCast_self, Nat.cast_zero]
      · simp only [prev, hr, ↓reduceDIte, heZ_cast]
        rw [Nat.cast_sub (by omega : 1 ≤ r.val), Nat.cast_one]
    let negExp : Fin n → ℤ := fun r =>
      if r.val = 0 then P r - 1 - Q last else P r - Q (prev r)
    have hneg_eq : ∀ r : Fin n, (n : ℤ) * negExp r =
        (a + 1) * (((σ.symm r).val : ℤ) + 1) - a * (((π.symm (prev r)).val : ℤ) + 1) - 1 := by
      intro r
      by_cases hr : r.val = 0
      · simp only [negExp, hr, ↓reduceIte, prev, ↓reduceDIte]
        have hP := hP_eq r
        have hQ := hQ_eq last
        have hlast_val : (last.val : ℤ) = (n : ℤ) - 1 := by
          simp only [last]
          exact_mod_cast Nat.cast_sub hn_pos
        rw [hr, Nat.cast_zero] at hP
        rw [hlast_val] at hQ
        linarith
      · simp only [negExp, hr, ↓reduceIte]
        have hP := hP_eq r
        have hQ := hQ_eq (prev r)
        have hprev_val : ((prev r).val : ℤ) = (r.val : ℤ) - 1 := by
          simp only [prev, hr, ↓reduceDIte]
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ r.val)
        rw [hprev_val] at hQ
        linarith
    have hpos_eq : ∀ r : Fin n, (n : ℤ) * (P r - Q r) =
        (a + 1) * (((σ.symm r).val : ℤ) + 1) - a * (((π.symm r).val : ℤ) + 1) := by
      intro r
      linarith [hP_eq r, hQ_eq r]
    have hVv : ∀ r : Fin n, (Vmat n q * v) r () = q ^ (-Q r) - q ^ (negExp r - P r) := by
      intro r
      rw [Matrix.mul_apply]
      simp only [Vmat, v, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ x : Fin n, (if x = r then (1 : ℝ) else 0) * q ^ (-Q x) = q ^ (-Q r) := by simp
      rw [h1]
      congr 1
      by_cases hr : r.val = 0
      · simp only [hr, ↓reduceIte, negExp]
        rw [Finset.sum_eq_single last]
        · simp only [last, ↓reduceIte]
          rw [show P r - 1 - Q ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩ - P r =
              -1 + (-Q ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩) by ring, zpow_add₀ hq0, zpow_neg_one]
        · intro b _ hb
          have hbn : b.val ≠ n - 1 := fun h => hb (Fin.ext h)
          simp [hbn]
        · intro h; exact absurd (Finset.mem_univ last) h
      · simp only [hr, ↓reduceIte, negExp]
        have hprev_val : (prev r).val = r.val - 1 := by simp only [prev, hr, ↓reduceDIte]
        rw [Finset.sum_eq_single (prev r)]
        · simp only [hprev_val, Nat.sub_add_cancel (by omega : 1 ≤ r.val), ↓reduceIte, one_mul]
          congr 1
          ring
        · intro b _ hb
          have hbn : b.val + 1 ≠ r.val := fun h => hb (Fin.ext (by omega))
          simp [hbn]
        · intro h; exact absurd (Finset.mem_univ (prev r)) h
    have hS_split : (u * (Vmat n q * v)) () () =
        ∑ r : Fin n, q ^ (P r - Q r) - ∑ r : Fin n, q ^ (negExp r) := by
      rw [Matrix.mul_apply]
      simp only [u, hVv, mul_sub, Finset.sum_sub_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_
      · rw [← zpow_add₀ hq0]; congr 1
      · rw [← zpow_add₀ hq0]; congr 1; ring
    rw [hS_split]
    let τ : Equiv.Perm (Fin n) := eZ.symm.permCongr (Equiv.addRight ((a + 1 : ℤ) : ZMod n))
    have hτ_apply : ∀ r : Fin n, eZ (τ r) = eZ r + ((a + 1 : ℤ) : ZMod n) := by
      intro r
      simp [τ, add_assoc]
    let z0 : Fin n := ⟨0, hn_pos⟩
    have hσ_last : σ last = z0 := by
      apply eZ.injective
      rw [hσ_apply]
      have hlast1 : ((last.val : ℤ) + 1) = (n : ℤ) := by
        simp only [last]
        exact_mod_cast Nat.sub_add_cancel hn_pos
      rw [hlast1, heZ_cast]
      simp [z0]
    have hπ_last : π last = z0 := by
      apply eZ.injective
      rw [hπ_apply]
      have hlast1 : ((last.val : ℤ) + 1) = (n : ℤ) := by
        simp only [last]
        exact_mod_cast Nat.sub_add_cancel hn_pos
      rw [hlast1, heZ_cast]
      simp [z0]
    have hσ_symm_z0 : σ.symm z0 = last := by rw [← hσ_last, Equiv.symm_apply_apply]
    have hπ_symm_z0 : π.symm z0 = last := by rw [← hπ_last, Equiv.symm_apply_apply]
    have hτ_match : ∀ r : Fin n, r ≠ z0 → negExp (τ r) = P r - Q r := by
      intro r hr
      have hσ_ne : σ.symm r ≠ last := fun h => hr (by rw [← hσ_last, ← h, Equiv.apply_symm_apply])
      have hπ_ne : π.symm r ≠ last := fun h => hr (by rw [← hπ_last, ← h, Equiv.apply_symm_apply])
      have hσ_lt : (σ.symm r).val + 1 < n := by
        have h1 := (σ.symm r).isLt
        have h2 : (σ.symm r).val ≠ n - 1 := fun h => hσ_ne (Fin.ext h)
        omega
      have hπ_lt : (π.symm r).val + 1 < n := by
        have h1 := (π.symm r).isLt
        have h2 : (π.symm r).val ≠ n - 1 := fun h => hπ_ne (Fin.ext h)
        omega
      let k' : Fin n := ⟨(σ.symm r).val + 1, hσ_lt⟩
      let j' : Fin n := ⟨(π.symm r).val + 1, hπ_lt⟩
      have hσk' : σ k' = τ r := by
        apply eZ.injective
        rw [hσ_apply, hτ_apply]
        have hr_eq := hσ_apply (σ.symm r)
        rw [Equiv.apply_symm_apply] at hr_eq
        rw [hr_eq]
        simp only [k', Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      have hπj' : π j' = prev (τ r) := by
        apply eZ.injective
        rw [hπ_apply, hprev_zmod, hτ_apply]
        have hr_eq := hπ_apply (π.symm r)
        rw [Equiv.apply_symm_apply] at hr_eq
        rw [hr_eq]
        simp only [j', Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      have hk'_symm : σ.symm (τ r) = k' := by rw [← hσk', Equiv.symm_apply_apply]
      have hj'_symm : π.symm (prev (τ r)) = j' := by rw [← hπj', Equiv.symm_apply_apply]
      have hmul : (n : ℤ) * negExp (τ r) = (n : ℤ) * (P r - Q r) := by
        rw [hneg_eq, hpos_eq, hk'_symm, hj'_symm]
        simp only [k', j', Nat.cast_add, Nat.cast_one]
        ring
      exact mul_left_cancel₀ hn_z_pos.ne' hmul
    have hpos_z0 : P z0 - Q z0 = 1 := by
      have hmul : (n : ℤ) * (P z0 - Q z0) = (n : ℤ) * 1 := by
        rw [hpos_eq, hσ_symm_z0, hπ_symm_z0]
        have hlast1 : ((last.val : ℤ) + 1) = (n : ℤ) := by
          simp only [last]
          exact_mod_cast Nat.sub_add_cancel hn_pos
        rw [hlast1]
        ring
      exact mul_left_cancel₀ hn_z_pos.ne' hmul
    have hneg_z0 : negExp (τ z0) = 0 := by
      have hσ0 : σ z0 = τ z0 := by
        apply eZ.injective
        rw [hσ_apply, hτ_apply, heZ_cast]
        simp [z0]
      have hπ0 : π z0 = prev (τ z0) := by
        apply eZ.injective
        rw [hπ_apply, hprev_zmod, hτ_apply, heZ_cast]
        simp [z0]
      have hσ0' : σ.symm (τ z0) = z0 := by rw [← hσ0, Equiv.symm_apply_apply]
      have hπ0' : π.symm (prev (τ z0)) = z0 := by rw [← hπ0, Equiv.symm_apply_apply]
      have hmul : (n : ℤ) * negExp (τ z0) = (n : ℤ) * 0 := by
        rw [hneg_eq, hσ0', hπ0']
        simp [z0]
      exact mul_left_cancel₀ hn_z_pos.ne' hmul
    rw [← Equiv.sum_comp τ (fun r => q ^ (negExp r)), ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single z0]
    · rw [hpos_z0, hneg_z0]; simp
    · intro r _ hr
      rw [hτ_match r hr, sub_self]
    · intro h; exact absurd (Finset.mem_univ z0) h
  have h1qinv_ne : 1 - q⁻¹ ≠ 0 := by
    intro h
    have : q⁻¹ = 1 := by linarith
    exact hq1 (inv_eq_one.mp this)
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hdet_Tvu : (Tmat n q - v * u).det = q ^ (1 - (n : ℤ)) * (1 - q) ^ n := by
    have hmul_eq : Vmat n q * (Tmat n q - v * u) =
        (1 - q⁻¹) • (1 - ((1 - q⁻¹)⁻¹ • (Vmat n q * v)) * u) := by
      rw [Matrix.mul_sub, Vmat_mul_Tmat hn_pos q, smul_sub, Matrix.smul_mul, smul_smul,
        mul_inv_cancel₀ h1qinv_ne, one_smul, Matrix.mul_assoc]
    have hdet_eq := congrArg Matrix.det hmul_eq
    rw [Matrix.det_mul, det_Vmat hn_pos q, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one_sub_mul_comm] at hdet_eq
    have h1x1 : (1 - u * ((1 - q⁻¹)⁻¹ • (Vmat n q * v))).det = 1 - (1 - q⁻¹)⁻¹ * (q - 1) := by
      rw [Matrix.det_unique]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_smul, Matrix.smul_apply,
        smul_eq_mul, hS]
    rw [h1x1] at hdet_eq
    have hrhs_alg : (1 - q⁻¹) ^ n * (1 - (1 - q⁻¹)⁻¹ * (q - 1)) =
        (1 - q⁻¹) * (q ^ (1 - (n : ℤ)) * (1 - q) ^ n) := by
      have hfactor : 1 - q⁻¹ = -(q⁻¹) * (1 - q) := by field_simp [hq0]; ring
      have hneg_pow : (-(q⁻¹)) ^ n = -(q⁻¹) ^ n := by
        rw [neg_eq_neg_one_mul, mul_pow, hn.neg_one_pow, neg_one_mul]
      have hpow_z : (q⁻¹) ^ n = q ^ (-(n : ℤ)) := by
        rw [inv_pow, ← zpow_natCast, zpow_neg]
      have hinner : 1 - (1 - q⁻¹)⁻¹ * (q - 1) = (1 - q⁻¹) * (-q) := by
        field_simp [hq0, h1qinv_ne]
        ring
      have hq1n : q * q ^ (-(n : ℤ)) = q ^ (1 - (n : ℤ)) := by
        rw [zpow_sub₀ hq0, zpow_one, zpow_neg, div_eq_mul_inv]
      rw [hinner]
      calc (1 - q⁻¹) ^ n * ((1 - q⁻¹) * -q)
          = (1 - q⁻¹) * (-q * (1 - q⁻¹) ^ n) := by ring
        _ = (1 - q⁻¹) * (-q * (-(q⁻¹) * (1 - q)) ^ n) := by rw [hfactor]
        _ = (1 - q⁻¹) * (-q * (-(q⁻¹) ^ n * (1 - q) ^ n)) := by rw [mul_pow, hneg_pow]
        _ = (1 - q⁻¹) * (q * q ^ (-(n : ℤ)) * (1 - q) ^ n) := by rw [hpow_z]; ring
        _ = (1 - q⁻¹) * (q ^ (1 - (n : ℤ)) * (1 - q) ^ n) := by rw [hq1n]
    rw [hrhs_alg] at hdet_eq
    exact mul_left_cancel₀ h1qinv_ne hdet_eq
  let M1 : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k : Fin n => qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)
  let M' : Matrix (Fin n) (Fin n) ℝ := M1.submatrix π.symm σ.symm
  let D_Q : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun r => q ^ Q r)
  let D_P : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun s => q ^ (-P s))
  have hM'_eq : M' = (-(1 - q)⁻¹) • (D_Q * (Tmat n q - v * u) * D_P) := by
    ext r s
    have hexp : (a * (((π.symm r).val : ℤ) + 1) - (a + 1) * (((σ.symm s).val : ℤ) + 1)) / (n : ℤ) =
        Q r - P s + if s ≤ r then 0 else -1 := by
      have hnum : a * (((π.symm r).val : ℤ) + 1) - (a + 1) * (((σ.symm s).val : ℤ) + 1) =
          (Q r - P s) * (n : ℤ) + ((r.val : ℤ) - (s.val : ℤ)) := by
        linarith [hQ_eq r, hP_eq s]
      rw [hnum, add_comm, Int.add_mul_ediv_right _ _ hn_z_pos.ne', add_comm]
      congr 1
      by_cases hle : s ≤ r
      · simp only [hle, ↓reduceIte]
        have h0 : 0 ≤ (r.val : ℤ) - (s.val : ℤ) := by
          have : s.val ≤ r.val := hle
          omega
        have hlt : (r.val : ℤ) - (s.val : ℤ) < (n : ℤ) := by omega
        exact Int.ediv_eq_zero_of_lt h0 hlt
      · simp only [hle, ↓reduceIte]
        have hlt : r.val < s.val := not_le.mp hle
        have hrew : (r.val : ℤ) - (s.val : ℤ) = ((r.val : ℤ) - (s.val : ℤ) + (n : ℤ)) + (-1) * (n : ℤ) := by
          ring
        rw [hrew, Int.add_mul_ediv_right _ _ hn_z_pos.ne']
        have h0 : 0 ≤ (r.val : ℤ) - (s.val : ℤ) + (n : ℤ) := by omega
        have hlt2 : (r.val : ℤ) - (s.val : ℤ) + (n : ℤ) < (n : ℤ) := by omega
        rw [Int.ediv_eq_zero_of_lt h0 hlt2, zero_add]
    have hvu : (v * u) r s = q ^ (-Q r) * q ^ P s := by
      rw [Matrix.mul_apply, Fintype.sum_unique]
    have hD : (D_Q * (Tmat n q - v * u) * D_P) r s =
        q ^ Q r * (Tmat n q r s - (v * u) r s) * q ^ (-P s) := by
      simp [D_Q, D_P, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [M', M1, Matrix.submatrix_apply, Matrix.of_apply, hexp, qint,
      Matrix.smul_apply, smul_eq_mul, hD, hvu, Tmat]
    have hqp : q ^ (Q r - P s) = q ^ Q r * q ^ (-P s) := by
      rw [zpow_sub₀ hq0, zpow_neg, div_eq_mul_inv]
    have hcancel : q ^ Q r * (q ^ (-Q r) * q ^ P s) * q ^ (-P s) = 1 := by
      calc q ^ Q r * (q ^ (-Q r) * q ^ P s) * q ^ (-P s)
          = (q ^ Q r * q ^ (-Q r)) * (q ^ P s * q ^ (-P s)) := by ring
        _ = 1 * 1 := by
            rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, add_neg_cancel, add_neg_cancel, zpow_zero]
        _ = 1 := one_mul 1
    by_cases hle : s ≤ r
    · simp only [hle, ↓reduceIte, add_zero]
      rw [hqp]
      have hv1 : q ^ Q r * (1 - q ^ (-Q r) * q ^ P s) * q ^ (-P s) = q ^ Q r * q ^ (-P s) - 1 := by
        rw [mul_sub, sub_mul, mul_one, hcancel]
      rw [hv1]
      field_simp [h1q_ne]
      ring
    · simp only [hle, ↓reduceIte]
      rw [zpow_add₀ hq0, hqp, zpow_neg_one]
      have hv2 : q ^ Q r * (q⁻¹ - q ^ (-Q r) * q ^ P s) * q ^ (-P s) =
          q ^ Q r * q ^ (-P s) * q⁻¹ - 1 := by
        rw [mul_sub, sub_mul, hcancel]
        ring
      rw [hv2]
      field_simp [h1q_ne]
      ring
  have hdet_M' : M'.det = -q ^ ((1 - 3 * (n : ℤ)) / 2) := by
    rw [hM'_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal, hdet_Tvu]
    have hprodQ : ∏ r : Fin n, q ^ Q r = q ^ (∑ r : Fin n, Q r) :=
      prod_zpow_eq_zpow_sum Finset.univ q hq0 Q
    have hprodP : ∏ s : Fin n, q ^ (-P s) = q ^ (-(∑ s : Fin n, P s)) := by
      rw [prod_zpow_eq_zpow_sum Finset.univ q hq0 (fun s => -P s), Finset.sum_neg_distrib]
    rw [hprodQ, hprodP]
    have hneg_inv : (-(1 - q)⁻¹) ^ n = -((1 - q) ^ n)⁻¹ := by
      rw [neg_eq_neg_one_mul, mul_pow, hn.neg_one_pow, neg_one_mul, inv_pow]
    rw [hneg_inv]
    have hexp_arith : (∑ r : Fin n, Q r) + (1 - (n : ℤ)) + -(∑ s : Fin n, P s) =
        (1 - 3 * (n : ℤ)) / 2 := by
      obtain ⟨t, ht⟩ := hn
      have hn_eq : (n : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      omega
    calc -((1 - q) ^ n)⁻¹ * (q ^ (∑ r : Fin n, Q r) * (q ^ (1 - (n : ℤ)) * (1 - q) ^ n) *
          q ^ (-(∑ s : Fin n, P s)))
        = -(q ^ (∑ r : Fin n, Q r) * q ^ (1 - (n : ℤ)) * q ^ (-(∑ s : Fin n, P s))) *
          (((1 - q) ^ n)⁻¹ * (1 - q) ^ n) := by ring
      _ = -(q ^ ((∑ r : Fin n, Q r) + (1 - (n : ℤ)) + -(∑ s : Fin n, P s))) * 1 := by
          rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, inv_mul_cancel₀ (pow_ne_zero n h1q_ne)]
      _ = -q ^ ((1 - 3 * (n : ℤ)) / 2) := by rw [hexp_arith, mul_one]
  have hdet_sub : M'.det = ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) * M1.det := by
    have h1 : M' = (M1.submatrix π.symm id).submatrix id σ.symm := rfl
    rw [h1]
    have hcol : ((M1.submatrix π.symm id).submatrix id σ.symm).det =
        ((Equiv.Perm.sign σ.symm : ℤ) : ℝ) * (M1.submatrix π.symm id).det := by
      rw [← Matrix.det_transpose]
      have htr : ((M1.submatrix π.symm id).submatrix id σ.symm)ᵀ =
          (M1.submatrix π.symm id)ᵀ.submatrix σ.symm id := rfl
      rw [htr, Matrix.det_permute, Matrix.det_transpose]
    rw [hcol, Matrix.det_permute, Equiv.Perm.sign_symm, Equiv.Perm.sign_symm]
    ring
  have hsign_prod : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) =
      (jacobiSym (a * (a + 1)) n : ℝ) := by
    have hπs : Equiv.Perm.sign π = Equiv.Perm.sign (mulPermZMod n a ha) := by
      simp [π, map_mul, sign_addRight_zmod hn]
    have hσs : Equiv.Perm.sign σ = Equiv.Perm.sign (mulPermZMod n (a + 1) ha1) := by
      simp [σ, map_mul, sign_addRight_zmod hn]
    rw [hπs, hσs]
    have hz1 := zolotarev_odd n hn a ha
    have hz2 := zolotarev_odd n hn (a + 1) ha1
    rw [jacobiSym.mul_left, Int.cast_mul, ← hz1, ← hz2]
  rw [hsign_prod] at hdet_sub
  have hsq : (jacobiSym (a * (a + 1)) n : ℝ) * (jacobiSym (a * (a + 1)) n : ℝ) = 1 := by
    have hcop : (a * (a + 1)).gcd n = 1 := by
      rw [Int.gcd_eq_natAbs, Int.natAbs_mul]
      have h1 : Nat.Coprime a.natAbs n := by simpa [Int.gcd_eq_natAbs] using ha
      have h2 : Nat.Coprime (a + 1).natAbs n := by simpa [Int.gcd_eq_natAbs] using ha1
      exact h1.mul_left h2
    have h1 : jacobiSym (a * (a + 1)) n ^ 2 = 1 := jacobiSym.sq_one hcop
    have h2 : (jacobiSym (a * (a + 1)) n : ℝ) ^ 2 = 1 := by exact_mod_cast h1
    linarith [sq (jacobiSym (a * (a + 1)) n : ℝ)]
  calc M1.det = 1 * M1.det := (one_mul _).symm
    _ = ((jacobiSym (a * (a + 1)) n : ℝ) * (jacobiSym (a * (a + 1)) n : ℝ)) * M1.det := by rw [hsq]
    _ = (jacobiSym (a * (a + 1)) n : ℝ) * M'.det := by rw [mul_assoc, ← hdet_sub]
    _ = -(jacobiSym (a * (a + 1)) n : ℝ) * q ^ ((1 - 3 * (n : ℤ)) / 2) := by
        rw [hdet_M']; ring

private lemma det_first (a : ℤ) (n : ℕ) (hn : Odd n) (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun j k : Fin n =>
      qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det =
    -(jacobiSym (a * (a + 1)) n : ℝ) * q ^ ((1 - 3 * (n : ℤ)) / 2) := by
  by_cases ha : a.gcd n = 1
  · by_cases ha1 : (a + 1).gcd n = 1
    · exact det_first_coprime hn ha ha1 q hq0 hq1
    · have hjac0 : jacobiSym (a * (a + 1)) n = 0 := by
        rw [jacobiSym.mul_left, jacobiSym.eq_zero_iff.mpr ⟨(odd_neZero hn).out, ha1⟩, mul_zero]
      rw [hjac0, Int.cast_zero, neg_zero, zero_mul]
      exact det_eq_zero_of_not_coprime_a_succ hn ha1 q hq0 hq1
  · have hjac0 : jacobiSym (a * (a + 1)) n = 0 := by
      rw [jacobiSym.mul_left, jacobiSym.eq_zero_iff.mpr ⟨(odd_neZero hn).out, ha⟩, zero_mul]
    rw [hjac0, Int.cast_zero, neg_zero, zero_mul]
    exact det_eq_zero_of_not_coprime_a hn ha q hq0 hq1

private lemma qint_neg (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (m : ℤ) :
    qint q (-m) = -q⁻¹ * qint q⁻¹ m := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h1qinv : 1 - q⁻¹ ≠ 0 := by
    intro h
    exact hq1 (inv_eq_one.mp (by linarith))
  simp only [qint, inv_zpow, zpow_neg]
  field_simp [hq0, h1q, h1qinv]
  ring

private lemma det_second (a : ℤ) (n : ℕ) (hn : Odd n) (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun j k : Fin n =>
      qint q (-((-((a + 1) * (j + 1 : ℤ) - a * (k + 1 : ℤ))) / n))).det =
    (jacobiSym (a * (a + 1)) n : ℝ) * q ^ (((n : ℤ) - 1) / 2) := by
  let M1_inv : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k : Fin n => qint q⁻¹ ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)
  let M2 : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun j k : Fin n =>
      qint q (-((-((a + 1) * (j + 1 : ℤ) - a * (k + 1 : ℤ))) / n))
  have hM2_eq : M2 = (-q⁻¹) • M1_invᵀ := by
    ext j k
    simp only [M2, M1_inv, Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    have hnum : -((a + 1) * (j + 1 : ℤ) - a * (k + 1 : ℤ)) =
        a * (k + 1 : ℤ) - (a + 1) * (j + 1 : ℤ) := by ring
    rw [hnum, qint_neg q hq0 hq1]
  have hqinv0 : q⁻¹ ≠ 0 := inv_ne_zero hq0
  have hqinv1 : q⁻¹ ≠ 1 := fun h => hq1 (inv_eq_one.mp h)
  have hdet1 := det_first a n hn q⁻¹ hqinv0 hqinv1
  change M1_inv.det = -(jacobiSym (a * (a + 1)) n : ℝ) * (q⁻¹) ^ ((1 - 3 * (n : ℤ)) / 2) at hdet1
  change M2.det = _
  rw [hM2_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, hdet1]
  have hneg_pow : (-q⁻¹) ^ n = -q ^ (-(n : ℤ)) := by
    rw [neg_eq_neg_one_mul, mul_pow, hn.neg_one_pow, neg_one_mul, inv_pow, ← zpow_natCast,
      zpow_neg]
  rw [hneg_pow, inv_zpow, ← zpow_neg]
  have hexp : -(n : ℤ) + -((1 - 3 * (n : ℤ)) / 2) = ((n : ℤ) - 1) / 2 := by
    obtain ⟨t, ht⟩ := hn
    have : (n : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
    omega
  calc -q ^ (-(n : ℤ)) * (-(jacobiSym (a * (a + 1)) n : ℝ) * q ^ (-((1 - 3 * (n : ℤ)) / 2)))
      = (jacobiSym (a * (a + 1)) n : ℝ) * (q ^ (-(n : ℤ)) * q ^ (-((1 - 3 * (n : ℤ)) / 2))) := by
        ring
    _ = (jacobiSym (a * (a + 1)) n : ℝ) * q ^ (((n : ℤ) - 1) / 2) := by
        rw [← zpow_add₀ hq0, hexp]

theorem OMA.solution : type_of% @OMA.S_mo_404733.main :=
  fun a n hn q hq0 hq1 => ⟨det_first a n hn q hq0 hq1, det_second a n hn q hq0 hq1⟩
