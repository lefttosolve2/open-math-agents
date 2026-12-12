import OMAStatements.S_mo_444229

open OMA.S_mo_444229

namespace OMA.P_mo_444229

private lemma upperTri_ext {m : ℕ} {g₁ g₂ : UpperTri m}
    (hd : g₁.diag = g₂.diag) (he : g₁.entry = g₂.entry) : g₁ = g₂ := by
  cases g₁
  cases g₂
  exact congrArg₂ UpperTri.mk hd he

private lemma mul_diag {m : ℕ} (g₁ g₂ : UpperTri m) :
    (g₁ * g₂).diag = g₁.diag * g₂.diag := rfl

private lemma mul_entry {m : ℕ} (g₁ g₂ : UpperTri m) :
    (g₁ * g₂).entry = (g₁.diag : ZMod m) * g₂.entry + g₁.entry := rfl

private lemma one_diag (m : ℕ) : (1 : UpperTri m).diag = 1 := rfl

private lemma one_entry (m : ℕ) : (1 : UpperTri m).entry = 0 := rfl

private lemma inv_diag {m : ℕ} (g : UpperTri m) : g⁻¹.diag = g.diag⁻¹ := rfl

private lemma inv_entry {m : ℕ} (g : UpperTri m) :
    g⁻¹.entry = -(((g.diag⁻¹ : (ZMod m)ˣ) : ZMod m) * g.entry) := rfl

private lemma unip_zero (m : ℕ) : unip m 0 = 1 := rfl

private lemma unip_add {m : ℕ} (b₁ b₂ : ZMod m) :
    unip m b₁ * unip m b₂ = unip m (b₁ + b₂) := by
  apply upperTri_ext
  · change (1 : (ZMod m)ˣ) * 1 = 1
    exact one_mul 1
  · change ((1 : (ZMod m)ˣ) : ZMod m) * b₂ + b₁ = b₁ + b₂
    rw [Units.val_one, one_mul, add_comm]

private lemma unip_neg {m : ℕ} (b : ZMod m) : (unip m b)⁻¹ = unip m (-b) := by
  apply upperTri_ext
  · change (1 : (ZMod m)ˣ)⁻¹ = 1
    exact inv_one
  · rw [inv_entry]
    simp [unip]

private lemma unip_conj {m : ℕ} (u : ZMod m) (g : UpperTri m) :
    unip m u * g * (unip m u)⁻¹ =
      ⟨g.diag, g.entry + (1 - (g.diag : ZMod m)) * u⟩ := by
  rw [unip_neg]
  apply upperTri_ext
  · change (1 : (ZMod m)ˣ) * g.diag * 1 = g.diag
    rw [one_mul, mul_one]
  · change (((1 : (ZMod m)ˣ) * g.diag : (ZMod m)ˣ) : ZMod m) * (-u) +
      (((1 : (ZMod m)ˣ) : ZMod m) * g.entry + u) =
      g.entry + (1 - (g.diag : ZMod m)) * u
    rw [one_mul, Units.val_one, one_mul, mul_neg, sub_mul, one_mul]
    rw [add_comm g.entry u, ← add_assoc, add_comm (-(↑g.diag * u)) u]
    rw [sub_eq_add_neg, add_comm]

private lemma unip_conj_unip {m : ℕ} (u b : ZMod m) :
    unip m u * unip m b * (unip m u)⁻¹ = unip m b := by
  rw [unip_conj]
  apply upperTri_ext
  · rfl
  · change b + (1 - ((1 : (ZMod m)ˣ) : ZMod m)) * u = b
    rw [Units.val_one, sub_self, zero_mul, add_zero]

private lemma inv_unip_conj_unip {m : ℕ} (u b : ZMod m) :
    (unip m u)⁻¹ * unip m b * unip m u = unip m b := by
  have h := unip_conj_unip (-u) b
  rw [unip_neg, neg_neg] at h
  rwa [unip_neg]

private lemma neg_one_conj_comm {m : ℕ} (g : UpperTri m) :
    g * (⟨-1, 0⟩ * g * (⟨-1, 0⟩ : UpperTri m)⁻¹)⁻¹ =
      unip m ((2 : ZMod m) * g.entry) := by
  have hneg_inv : (⟨-1, 0⟩ : UpperTri m)⁻¹ = ⟨-1, 0⟩ := by
    apply upperTri_ext
    · change (-1 : (ZMod m)ˣ)⁻¹ = -1
      exact inv_neg_one
    · change -((((-1 : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ) : ZMod m) * (0 : ZMod m)) = 0
      rw [mul_zero, neg_zero]
  have hconj : (⟨-1, 0⟩ : UpperTri m) * g * (⟨-1, 0⟩ : UpperTri m)⁻¹ =
      ⟨g.diag, -g.entry⟩ := by
    rw [hneg_inv]
    apply upperTri_ext
    · change (-1 : (ZMod m)ˣ) * g.diag * (-1 : (ZMod m)ˣ) = g.diag
      rw [neg_one_mul, mul_neg_one, neg_neg]
    · change (((-1 : (ZMod m)ˣ) * g.diag : (ZMod m)ˣ) : ZMod m) * 0 +
        (((-1 : (ZMod m)ˣ) : ZMod m) * g.entry + 0) = -g.entry
      rw [mul_zero, zero_add, add_zero, Units.val_neg, Units.val_one, neg_one_mul]
  rw [hconj]
  apply upperTri_ext
  · change g.diag * g.diag⁻¹ = 1
    exact mul_inv_cancel g.diag
  · change (g.diag : ZMod m) * (-(((g.diag⁻¹ : (ZMod m)ˣ) : ZMod m) * (-g.entry))) +
      g.entry = (2 : ZMod m) * g.entry
    rw [mul_neg, mul_neg, mul_neg, neg_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul, two_mul]

private lemma unip_nsmul_mem {m : ℕ} {H : Subgroup (UpperTri m)}
    {b : ZMod m} (hb : unip m b ∈ H) :
    ∀ c : ℕ, unip m ((c : ZMod m) * b) ∈ H
  | 0 => by
      simp [unip_zero, H.one_mem]
  | c + 1 => by
      have ih := unip_nsmul_mem hb c
      have hmul := H.mul_mem ih hb
      rw [unip_add] at hmul
      simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hmul

private lemma unip_zsmul_mem {m : ℕ} {H : Subgroup (UpperTri m)}
    {b : ZMod m} (hb : unip m b ∈ H) (z : ℤ) :
    unip m ((z : ZMod m) * b) ∈ H := by
  cases z with
  | ofNat c =>
      simpa [Int.cast_natCast] using unip_nsmul_mem hb c
  | negSucc c =>
      have hpos := unip_nsmul_mem hb (c + 1)
      have hinv := H.inv_mem hpos
      rw [unip_neg] at hinv
      have heq : (Int.negSucc c : ZMod m) * b = -(((c + 1 : ℕ) : ZMod m) * b) := by
        rw [Int.cast_negSucc, neg_mul, Nat.cast_add, Nat.cast_one]
      rw [heq]
      exact hinv

private lemma dvd_zmod_pow_iff {p n k : ℕ} (hp : Nat.Prime p) (hk : k ≤ n)
    (b : ZMod (p ^ n)) :
    ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b ↔ p ^ k ∣ b.val := by
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt hpos⟩
  constructor
  · rintro ⟨c, hc⟩
    have hval : b.val = (p ^ k * c.val) % (p ^ n) := by
      have h1 : b = ((p ^ k * c.val : ℕ) : ZMod (p ^ n)) := by
        rw [hc, Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast]
    rw [hval]
    have hkn : p ^ k ∣ p ^ n := Nat.pow_dvd_pow p hk
    exact (Nat.dvd_mod_iff hkn).mpr (dvd_mul_right (p ^ k) c.val)
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ n)), ?_⟩
    have h1 : ((b.val : ℕ) : ZMod (p ^ n)) = b := ZMod.natCast_zmod_val b
    rw [← h1, hq, Nat.cast_mul]

private lemma pow_dvd_pow_zmod_iff {p n k₁ k₂ : ℕ} (hp : Nat.Prime p)
    (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) :
    ((p ^ k₁ : ℕ) : ZMod (p ^ n)) ∣ ((p ^ k₂ : ℕ) : ZMod (p ^ n)) ↔ k₁ ≤ k₂ := by
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt hpos⟩
  constructor
  · intro hdvd
    rw [dvd_zmod_pow_iff hp hk₁] at hdvd
    rw [ZMod.val_natCast] at hdvd
    by_cases hlt : k₂ < n
    · have hpow_lt : p ^ k₂ < p ^ n := Nat.pow_lt_pow_right hp.one_lt hlt
      rw [Nat.mod_eq_of_lt hpow_lt] at hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    · omega
  · intro hle
    have hnat : p ^ k₁ ∣ p ^ k₂ := Nat.pow_dvd_pow p hle
    rcases hnat with ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ n)), ?_⟩
    rw [← Nat.cast_mul, ← hq]

private lemma exists_unique_unip_exponent {p n : ℕ} (hp : Nat.Prime p)
    (H : Subgroup (UpperTri (p ^ n))) :
    ∃! k : ℕ, k ≤ n ∧
      ∀ b : ZMod (p ^ n),
        unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b := by
  classical
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt hpos⟩
  have hex : ∃ j : ℕ, j ≤ n ∧ unip (p ^ n) ((p ^ j : ℕ) : ZMod (p ^ n)) ∈ H := by
    refine ⟨n, le_rfl, ?_⟩
    rw [ZMod.natCast_self, unip_zero]
    exact H.one_mem
  let k := Nat.find hex
  have hk_spec : k ≤ n ∧ unip (p ^ n) ((p ^ k : ℕ) : ZMod (p ^ n)) ∈ H :=
    Nat.find_spec hex
  have hk_le : k ≤ n := hk_spec.1
  have hk_mem : unip (p ^ n) ((p ^ k : ℕ) : ZMod (p ^ n)) ∈ H := hk_spec.2
  refine ⟨k, ⟨hk_le, ?_⟩, ?_⟩
  · intro b
    constructor
    · intro hb
      rw [dvd_zmod_pow_iff hp hk_le]
      let d := Nat.gcd b.val (p ^ n)
      have hd_dvd_pow : d ∣ p ^ n := Nat.gcd_dvd_right b.val (p ^ n)
      have hd_dvd_b : d ∣ b.val := Nat.gcd_dvd_left b.val (p ^ n)
      rcases (Nat.dvd_prime_pow hp).mp hd_dvd_pow with ⟨j, hj_le, hj_eq⟩
      have hd_mem : unip (p ^ n) ((d : ℕ) : ZMod (p ^ n)) ∈ H := by
        have hbez : (d : ℤ) = (b.val : ℤ) * Nat.gcdA b.val (p ^ n) +
            ((p ^ n : ℕ) : ℤ) * Nat.gcdB b.val (p ^ n) :=
          Nat.gcd_eq_gcd_ab b.val (p ^ n)
        have hcast : ((d : ℕ) : ZMod (p ^ n)) =
            (Nat.gcdA b.val (p ^ n) : ZMod (p ^ n)) * b := by
          have h1 := congrArg (Int.cast (R := ZMod (p ^ n))) hbez
          simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul,
            ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at h1
          rw [h1, mul_comm]
        rw [hcast]
        exact unip_zsmul_mem hb (Nat.gcdA b.val (p ^ n))
      rw [hj_eq] at hd_mem
      have hkj : k ≤ j := Nat.find_min' hex ⟨hj_le, hd_mem⟩
      exact dvd_trans (Nat.pow_dvd_pow p hkj) (hj_eq ▸ hd_dvd_b)
    · rintro ⟨c, hc⟩
      have hmul := unip_nsmul_mem hk_mem c.val
      rw [ZMod.natCast_zmod_val, mul_comm, ← hc] at hmul
      exact hmul
  · rintro k' ⟨hk'_le, hk'_iff⟩
    have h1 : ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ ((p ^ k' : ℕ) : ZMod (p ^ n)) := by
      have hm : unip (p ^ n) ((p ^ k' : ℕ) : ZMod (p ^ n)) ∈ H :=
        (hk'_iff _).mpr (dvd_refl _)
      rw [dvd_zmod_pow_iff hp hk_le]
      let d := Nat.gcd (((p ^ k' : ℕ) : ZMod (p ^ n)).val) (p ^ n)
      have hd_dvd_pow : d ∣ p ^ n := Nat.gcd_dvd_right _ _
      rcases (Nat.dvd_prime_pow hp).mp hd_dvd_pow with ⟨j, hj_le, hj_eq⟩
      have hd_mem : unip (p ^ n) ((d : ℕ) : ZMod (p ^ n)) ∈ H := by
        have hbez := Nat.gcd_eq_gcd_ab (((p ^ k' : ℕ) : ZMod (p ^ n)).val) (p ^ n)
        have hcast : ((d : ℕ) : ZMod (p ^ n)) =
            (Nat.gcdA (((p ^ k' : ℕ) : ZMod (p ^ n)).val) (p ^ n) : ZMod (p ^ n)) *
              ((p ^ k' : ℕ) : ZMod (p ^ n)) := by
          have h2 := congrArg (Int.cast (R := ZMod (p ^ n))) hbez
          simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul,
            ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at h2
          rw [h2, mul_comm]
        rw [hcast]
        exact unip_zsmul_mem hm _
      rw [hj_eq] at hd_mem
      have hkj : k ≤ j := Nat.find_min' hex ⟨hj_le, hd_mem⟩
      exact dvd_trans (Nat.pow_dvd_pow p hkj) (hj_eq ▸ Nat.gcd_dvd_left _ _)
    have h2 : ((p ^ k' : ℕ) : ZMod (p ^ n)) ∣ ((p ^ k : ℕ) : ZMod (p ^ n)) :=
      (hk'_iff _).mp hk_mem
    have hle1 : k ≤ k' := (pow_dvd_pow_zmod_iff hp hk_le hk'_le).mp h1
    have hle2 : k' ≤ k := (pow_dvd_pow_zmod_iff hp hk'_le hk_le).mp h2
    omega

private lemma card_multiples_zmod_pow {p n k : ℕ} (hp : Nat.Prime p) (hk : k ≤ n) :
    Nat.card { b : ZMod (p ^ n) // ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b } =
      p ^ (n - k) := by
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  have hposk : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt hpos⟩
  have hmul_pow : p ^ k * p ^ (n - k) = p ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  let e : Fin (p ^ (n - k)) ≃
      { b : ZMod (p ^ n) // ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b } :=
    { toFun := fun i =>
        ⟨((p ^ k * i.val : ℕ) : ZMod (p ^ n)),
          ⟨(i.val : ZMod (p ^ n)), by rw [Nat.cast_mul]⟩⟩
      invFun := fun b =>
        ⟨b.1.val / p ^ k, by
          have hlt : b.1.val < p ^ k * p ^ (n - k) := by
            rw [hmul_pow]
            exact ZMod.val_lt b.1
          exact Nat.div_lt_of_lt_mul hlt⟩
      left_inv := fun i => by
        apply Fin.ext
        have hlt : p ^ k * i.val < p ^ n := by
          rw [← hmul_pow]
          exact Nat.mul_lt_mul_of_pos_left i.isLt hposk
        change (((p ^ k * i.val : ℕ) : ZMod (p ^ n)).val) / p ^ k = i.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right i.val hposk]
      right_inv := fun b => by
        apply Subtype.ext
        have hdvd : p ^ k ∣ b.1.val := (dvd_zmod_pow_iff hp hk b.1).mp b.2
        change ((p ^ k * (b.1.val / p ^ k) : ℕ) : ZMod (p ^ n)) = b.1
        rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val] }
  rw [← Nat.card_congr e, Nat.card_fin]

private lemma card_units_zmod_pow {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    Nat.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1) := by
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt hpos⟩
  have hmul_pow : p ^ (n - 1) * p = p ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  let e1 : (ZMod (p ^ n))ˣ ≃ { x : ZMod (p ^ n) // Nat.Coprime x.val (p ^ n) } :=
    { toFun := fun u => ⟨(u : ZMod (p ^ n)), ZMod.val_coe_unit_coprime u⟩
      invFun := fun x => ZMod.unitOfCoprime x.1.val x.2
      left_inv := fun u => by
        apply Units.ext
        change ((ZMod.unitOfCoprime ((u : ZMod (p ^ n)).val)
          (ZMod.val_coe_unit_coprime u) : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) =
          (u : ZMod (p ^ n))
        rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
      right_inv := fun x => by
        apply Subtype.ext
        change ((ZMod.unitOfCoprime x.1.val x.2 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = x.1
        rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] }
  let e2 : { x : ZMod (p ^ n) // Nat.Coprime x.val (p ^ n) } ≃
      Fin (p ^ (n - 1)) × Fin (p - 1) :=
    { toFun := fun x =>
        (⟨x.1.val / p, by
            have hlt : x.1.val < p ^ (n - 1) * p := by
              rw [hmul_pow]
              exact ZMod.val_lt x.1
            exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
         ⟨x.1.val % p - 1, by
            have hmod_lt : x.1.val % p < p := Nat.mod_lt _ hp.pos
            have hmod_ne : x.1.val % p ≠ 0 := by
              intro h0
              have hdvd : p ∣ x.1.val := Nat.dvd_of_mod_eq_zero h0
              have hpn : p ∣ p ^ n := dvd_pow_self p (by omega)
              have h1 : p ∣ Nat.gcd x.1.val (p ^ n) := Nat.dvd_gcd hdvd hpn
              rw [x.2.gcd_eq_one] at h1
              exact hp.not_dvd_one h1
            omega⟩)
      invFun := fun qr =>
        let v := qr.1.val * p + (qr.2.val + 1)
        have hv_lt : v < p ^ n := by
          have h1 : qr.1.val + 1 ≤ p ^ (n - 1) := qr.1.isLt
          have h2 : qr.2.val + 1 < p := by
            have := qr.2.isLt
            have := hp.two_le
            omega
          calc v = qr.1.val * p + (qr.2.val + 1) := rfl
            _ < qr.1.val * p + p := Nat.add_lt_add_left h2 _
            _ = (qr.1.val + 1) * p := by rw [add_mul, one_mul]
            _ ≤ p ^ (n - 1) * p := Nat.mul_le_mul_right p h1
            _ = p ^ n := hmul_pow
        have hv_cop : Nat.Coprime (((v : ℕ) : ZMod (p ^ n)).val) (p ^ n) := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt]
          refine Nat.Coprime.pow_right n ?_
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro hdvd
          have hmod : v % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have h2 : qr.2.val + 1 < p := by
            have := qr.2.isLt
            have := hp.two_le
            omega
          have hmod2 : v % p = qr.2.val + 1 := by
            change (qr.1.val * p + (qr.2.val + 1)) % p = qr.2.val + 1
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
          omega
        ⟨((v : ℕ) : ZMod (p ^ n)), hv_cop⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hmod_ne : x.1.val % p ≠ 0 := by
          intro h0
          have hdvd : p ∣ x.1.val := Nat.dvd_of_mod_eq_zero h0
          have hpn : p ∣ p ^ n := dvd_pow_self p (by omega)
          have h1 : p ∣ Nat.gcd x.1.val (p ^ n) := Nat.dvd_gcd hdvd hpn
          rw [x.2.gcd_eq_one] at h1
          exact hp.not_dvd_one h1
        have hrec : x.1.val / p * p + (x.1.val % p - 1 + 1) = x.1.val := by
          have hdm := Nat.div_add_mod x.1.val p
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hmod_ne), mul_comm]
          exact hdm
        change ((x.1.val / p * p + (x.1.val % p - 1 + 1) : ℕ) : ZMod (p ^ n)) = x.1
        rw [hrec, ZMod.natCast_zmod_val]
      right_inv := fun qr => by
        have h2 : qr.2.val + 1 < p := by
          have := qr.2.isLt
          have := hp.two_le
          omega
        have hv_lt : qr.1.val * p + (qr.2.val + 1) < p ^ n := by
          have h1 : qr.1.val + 1 ≤ p ^ (n - 1) := qr.1.isLt
          calc qr.1.val * p + (qr.2.val + 1)
              < qr.1.val * p + p := Nat.add_lt_add_left h2 _
            _ = (qr.1.val + 1) * p := by rw [add_mul, one_mul]
            _ ≤ p ^ (n - 1) * p := Nat.mul_le_mul_right p h1
            _ = p ^ n := hmul_pow
        have hval : (((qr.1.val * p + (qr.2.val + 1) : ℕ) : ZMod (p ^ n)).val) =
            qr.1.val * p + (qr.2.val + 1) := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt]
        apply Prod.ext
        · apply Fin.ext
          change (((qr.1.val * p + (qr.2.val + 1) : ℕ) : ZMod (p ^ n)).val) / p = qr.1.val
          rw [hval, mul_comm qr.1.val p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h2, add_zero]
        · apply Fin.ext
          change (((qr.1.val * p + (qr.2.val + 1) : ℕ) : ZMod (p ^ n)).val) % p - 1 = qr.2.val
          rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
          omega }
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private lemma card_surj_subgroup {p n k : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (H : Subgroup (UpperTri (p ^ n)))
    (hsurj : ∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H, diagProj (p ^ n) g = a)
    (hk : k ≤ n)
    (hunip : ∀ b : ZMod (p ^ n),
      unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b) :
    Nat.card H = p ^ (2 * n - k - 1) * (p - 1) := by
  classical
  let s : (ZMod (p ^ n))ˣ → UpperTri (p ^ n) := fun a => Classical.choose (hsurj a)
  have hs_mem : ∀ a, s a ∈ H := fun a => (Classical.choose_spec (hsurj a)).1
  have hs_diag : ∀ a, (s a).diag = a := fun a => (Classical.choose_spec (hsurj a)).2
  let e : H ≃ (ZMod (p ^ n))ˣ × { b : ZMod (p ^ n) // unip (p ^ n) b ∈ H } :=
    { toFun := fun h =>
        let a := h.1.diag
        let q := h.1 * (s a)⁻¹
        have hq_diag : q.diag = 1 := by
          rw [mul_diag, inv_diag, hs_diag, mul_inv_cancel]
        have hq_eq : unip (p ^ n) q.entry = q :=
          upperTri_ext hq_diag.symm rfl
        have hq_mem : unip (p ^ n) q.entry ∈ H := by
          rw [hq_eq]
          exact H.mul_mem h.2 (H.inv_mem (hs_mem a))
        (a, ⟨q.entry, hq_mem⟩)
      invFun := fun ab =>
        ⟨unip (p ^ n) ab.2.1 * s ab.1, H.mul_mem ab.2.2 (hs_mem ab.1)⟩
      left_inv := fun h => by
        apply Subtype.ext
        let a := h.1.diag
        let q := h.1 * (s a)⁻¹
        have hq_diag : q.diag = 1 := by
          rw [mul_diag, inv_diag, hs_diag, mul_inv_cancel]
        have hq_eq : unip (p ^ n) q.entry = q :=
          upperTri_ext hq_diag.symm rfl
        change unip (p ^ n) q.entry * s a = h.1
        rw [hq_eq]
        exact inv_mul_cancel_right h.1 (s a)
      right_inv := fun ab => by
        have hdiag : (unip (p ^ n) ab.2.1 * s ab.1).diag = ab.1 := by
          rw [mul_diag, hs_diag]
          exact one_mul ab.1
        apply Prod.ext
        · exact hdiag
        · apply Subtype.ext
          change (unip (p ^ n) ab.2.1 * s ab.1 *
            (s (unip (p ^ n) ab.2.1 * s ab.1).diag)⁻¹).entry = ab.2.1
          rw [hdiag, mul_inv_cancel_right]
          rfl }
  let e_unip : { b : ZMod (p ^ n) // unip (p ^ n) b ∈ H } ≃
      { b : ZMod (p ^ n) // ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b } :=
    Equiv.subtypeEquivRight hunip
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr e_unip,
    card_units_zmod_pow hp hn, card_multiples_zmod_pow hp hk]
  have hexp : n - 1 + (n - k) = 2 * n - k - 1 := by omega
  calc p ^ (n - 1) * (p - 1) * p ^ (n - k)
      = p ^ (n - 1) * p ^ (n - k) * (p - 1) := by rw [mul_right_comm]
    _ = p ^ (n - 1 + (n - k)) * (p - 1) := by rw [← pow_add]
    _ = p ^ (2 * n - k - 1) * (p - 1) := by rw [hexp]

private lemma odd_prime_conjugacy {p n : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (H : Subgroup (UpperTri (p ^ n)))
    (hsurj : ∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H, diagProj (p ^ n) g = a) :
    ∃! k : ℕ, k ≤ n ∧
      ∃ u : ZMod (p ^ n), ∀ g : UpperTri (p ^ n),
        unip (p ^ n) u * g * (unip (p ^ n) u)⁻¹ ∈ canonicalSubgroup p n k ↔ g ∈ H := by
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt hpos⟩
  rcases exists_unique_unip_exponent hp H with ⟨k, ⟨hk_le, hunip⟩, hk_uniq⟩
  have hcop2 : Nat.Coprime 2 (p ^ n) := by
    refine Nat.Coprime.pow_right n ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  let u2 : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime 2 hcop2
  let inv2 : ZMod (p ^ n) := ((u2⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))
  have h2_mul : (2 : ZMod (p ^ n)) * inv2 = 1 := by
    have hcoe : (u2 : ZMod (p ^ n)) = 2 := ZMod.coe_unitOfCoprime 2 hcop2
    rw [← hcoe, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rcases hsurj (-1) with ⟨g₀, hg₀_mem, hg₀_diag⟩
  let u : ZMod (p ^ n) := -(inv2 * g₀.entry)
  have hneg1_conj : unip (p ^ n) u * g₀ * (unip (p ^ n) u)⁻¹ = ⟨-1, 0⟩ := by
    rw [unip_conj]
    apply upperTri_ext
    · exact hg₀_diag
    · change g₀.diag = -1 at hg₀_diag
      change g₀.entry + (1 - (g₀.diag : ZMod (p ^ n))) * (-(inv2 * g₀.entry)) = 0
      rw [hg₀_diag, Units.val_neg, Units.val_one, sub_neg_eq_add, one_add_one_eq_two,
        mul_neg, ← mul_assoc, h2_mul, one_mul, add_neg_cancel]
  have h_fwd : ∀ g ∈ H,
      unip (p ^ n) u * g * (unip (p ^ n) u)⁻¹ ∈ canonicalSubgroup p n k := by
    intro g hg
    let g' := unip (p ^ n) u * g * (unip (p ^ n) u)⁻¹
    have hcomm_eq : unip (p ^ n) ((2 : ZMod (p ^ n)) * g'.entry) =
        unip (p ^ n) u *
          (g * (g₀ * g * g₀⁻¹)⁻¹) *
          (unip (p ^ n) u)⁻¹ := by
      have hc1 : unip (p ^ n) u * (g₀ * g * g₀⁻¹) * (unip (p ^ n) u)⁻¹ =
          ⟨-1, 0⟩ * g' * (⟨-1, 0⟩ : UpperTri (p ^ n))⁻¹ := by
        rw [← hneg1_conj]
        simp only [g', mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left]
      have hc2 : unip (p ^ n) u * (g * (g₀ * g * g₀⁻¹)⁻¹) * (unip (p ^ n) u)⁻¹ =
          g' * (⟨-1, 0⟩ * g' * (⟨-1, 0⟩ : UpperTri (p ^ n))⁻¹)⁻¹ := by
        rw [← hc1]
        simp only [g', mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left]
      rw [hc2, neg_one_conj_comm]
    have hinner_mem : g * (g₀ * g * g₀⁻¹)⁻¹ ∈ H :=
      H.mul_mem hg (H.inv_mem (H.mul_mem (H.mul_mem hg₀_mem hg) (H.inv_mem hg₀_mem)))
    have h2_mem : unip (p ^ n) ((2 : ZMod (p ^ n)) * g'.entry) ∈ H := by
      have hconj_back : unip (p ^ n) ((2 : ZMod (p ^ n)) * g'.entry) =
          g * (g₀ * g * g₀⁻¹)⁻¹ := by
        have h1 := congrArg (fun x => (unip (p ^ n) u)⁻¹ * x * unip (p ^ n) u) hcomm_eq
        have hL : (unip (p ^ n) u)⁻¹ * unip (p ^ n) ((2 : ZMod (p ^ n)) * g'.entry) *
            unip (p ^ n) u = unip (p ^ n) ((2 : ZMod (p ^ n)) * g'.entry) :=
          inv_unip_conj_unip u ((2 : ZMod (p ^ n)) * g'.entry)
        rw [hL] at h1
        simpa [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h1
      rw [hconj_back]
      exact hinner_mem
    have hdvd2 : ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ (2 : ZMod (p ^ n)) * g'.entry :=
      (hunip _).mp h2_mem
    have hge : g'.entry = inv2 * ((2 : ZMod (p ^ n)) * g'.entry) := by
      rw [← mul_assoc, mul_comm inv2 2, h2_mul, one_mul]
    show ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ g'.entry
    rw [hge]
    exact dvd_mul_of_dvd_right hdvd2 inv2
  refine ⟨k, ⟨hk_le, u, ?_⟩, ?_⟩
  · intro g
    constructor
    · intro hg'
      let g' := unip (p ^ n) u * g * (unip (p ^ n) u)⁻¹
      rcases hsurj g'.diag with ⟨h, hh_mem, hh_diag⟩
      let h' := unip (p ^ n) u * h * (unip (p ^ n) u)⁻¹
      have hh'_mem : h' ∈ canonicalSubgroup p n k := h_fwd h hh_mem
      have hh'_diag : h'.diag = g'.diag := by
        change (unip (p ^ n) u * h * (unip (p ^ n) u)⁻¹).diag = g'.diag
        rw [unip_conj]
        exact hh_diag
      have hdiff_diag : (g' * h'⁻¹).diag = 1 := by
        rw [mul_diag, inv_diag, hh'_diag, mul_inv_cancel]
      have hdiff_entry : (g' * h'⁻¹).entry = g'.entry - h'.entry := by
        rw [mul_entry, inv_entry, hh'_diag, mul_neg, ← mul_assoc,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
          add_comm, sub_eq_add_neg]
      have hdiff_eq : g' * h'⁻¹ = unip (p ^ n) (g'.entry - h'.entry) :=
        upperTri_ext hdiff_diag hdiff_entry
      have hdiff_dvd : ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ g'.entry - h'.entry :=
        dvd_sub hg' hh'_mem
      have hdiff_H : unip (p ^ n) (g'.entry - h'.entry) ∈ H :=
        (hunip _).mpr hdiff_dvd
      have hgh_eq : g * h⁻¹ = unip (p ^ n) (g'.entry - h'.entry) := by
        have hc : unip (p ^ n) u * (g * h⁻¹) * (unip (p ^ n) u)⁻¹ = g' * h'⁻¹ := by
          simp only [g', h', mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left]
        rw [hdiff_eq] at hc
        have h1 := congrArg (fun x => (unip (p ^ n) u)⁻¹ * x * unip (p ^ n) u) hc
        have hR : (unip (p ^ n) u)⁻¹ * unip (p ^ n) (g'.entry - h'.entry) *
            unip (p ^ n) u = unip (p ^ n) (g'.entry - h'.entry) :=
          inv_unip_conj_unip u (g'.entry - h'.entry)
        rw [hR] at h1
        simpa [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h1
      have hgh_mem : g * h⁻¹ ∈ H := hgh_eq ▸ hdiff_H
      have hrec : g = (g * h⁻¹) * h := (inv_mul_cancel_right g h).symm
      rw [hrec]
      exact H.mul_mem hgh_mem hh_mem
    · exact h_fwd g
  · rintro k' ⟨hk'_le, u', hu'⟩
    apply hk_uniq k'
    refine ⟨hk'_le, ?_⟩
    intro b
    have h := hu' (unip (p ^ n) b)
    rw [unip_conj_unip] at h
    exact h.symm

private lemma realizability_and_sharpness (p n : ℕ) (hp : Nat.Prime p) (hn : 1 ≤ n) :
    (∀ k : ℕ, k ≤ n →
      (∀ a : (ZMod (p ^ n))ˣ, ⟨a, 0⟩ ∈ canonicalSubgroup p n k) ∧
      (∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ canonicalSubgroup p n k, diagProj (p ^ n) g = a) ∧
      Nat.card (canonicalSubgroup p n k) = p ^ (2 * n - k - 1) * (p - 1)) ∧
    ((∃ b : ZMod (p ^ n), b ≠ 0 ∧ unip (p ^ n) b ∈ canonicalSubgroup p n (n - 1)) ∧
      Nat.card (canonicalSubgroup p n (n - 1)) = p ^ n * (p - 1)) := by
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt hpos⟩
  have hreal : ∀ k : ℕ, k ≤ n →
      (∀ a : (ZMod (p ^ n))ˣ, ⟨a, 0⟩ ∈ canonicalSubgroup p n k) ∧
      (∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ canonicalSubgroup p n k, diagProj (p ^ n) g = a) ∧
      Nat.card (canonicalSubgroup p n k) = p ^ (2 * n - k - 1) * (p - 1) := by
    intro k hk
    have hdiag : ∀ a : (ZMod (p ^ n))ˣ, ⟨a, 0⟩ ∈ canonicalSubgroup p n k :=
      fun _ => dvd_zero _
    have hsurj : ∀ a : (ZMod (p ^ n))ˣ,
        ∃ g ∈ canonicalSubgroup p n k, diagProj (p ^ n) g = a :=
      fun a => ⟨⟨a, 0⟩, hdiag a, rfl⟩
    have hunip : ∀ b : ZMod (p ^ n),
        unip (p ^ n) b ∈ canonicalSubgroup p n k ↔
          ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b := fun _ => Iff.rfl
    exact ⟨hdiag, hsurj, card_surj_subgroup hp hn (canonicalSubgroup p n k) hsurj hk hunip⟩
  refine ⟨hreal, ?_, ?_⟩
  · refine ⟨((p ^ (n - 1) : ℕ) : ZMod (p ^ n)), ?_, dvd_refl _⟩
    intro h0
    have hval := congrArg ZMod.val h0
    have hlt : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hval
    exact Nat.ne_of_gt (pow_pos hp.pos (n - 1)) hval
  · have hcard := (hreal (n - 1) (Nat.sub_le n 1)).2.2
    have hexp : 2 * n - (n - 1) - 1 = n := by omega
    rw [hexp] at hcard
    exact hcard

private lemma twistedSubgroup2_obstruction :
    (∀ a : (ZMod (2 ^ 2))ˣ, ∃ g ∈ twistedSubgroup2, diagProj (2 ^ 2) g = a) ∧
      Nat.card twistedSubgroup2 = 2 ∧
      ∀ (k : ℕ), k ≤ 2 → ∀ (c : UpperTri (2 ^ 2)),
        ¬ (∀ g : UpperTri (2 ^ 2),
          c * g * c⁻¹ ∈ canonicalSubgroup 2 2 k ↔ g ∈ twistedSubgroup2) := by
  have hunit_cases : ∀ a : (ZMod (2 ^ 2))ˣ, a = 1 ∨ a = -1 := by
    intro a
    have hlt : (a : ZMod (2 ^ 2)).val < 4 := ZMod.val_lt (a : ZMod (2 ^ 2))
    have hcop : Nat.Coprime (a : ZMod (2 ^ 2)).val 4 := ZMod.val_coe_unit_coprime a
    have hval_cases : (a : ZMod (2 ^ 2)).val = 1 ∨ (a : ZMod (2 ^ 2)).val = 3 := by
      have hne0 : (a : ZMod (2 ^ 2)).val ≠ 0 := by
        intro h0
        rw [h0] at hcop
        exact absurd hcop (by decide)
      have hne2 : (a : ZMod (2 ^ 2)).val ≠ 2 := by
        intro h2
        rw [h2] at hcop
        exact absurd hcop (by decide)
      omega
    rcases hval_cases with h1 | h3
    · left
      apply Units.ext
      rw [← ZMod.natCast_zmod_val (a : ZMod (2 ^ 2)), h1]
      rfl
    · right
      apply Units.ext
      rw [← ZMod.natCast_zmod_val (a : ZMod (2 ^ 2)), h3]
      decide
  have hsurj : ∀ a : (ZMod (2 ^ 2))ˣ,
      ∃ g ∈ twistedSubgroup2, diagProj (2 ^ 2) g = a := by
    intro a
    rcases hunit_cases a with rfl | rfl
    · exact ⟨⟨1, 0⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨⟨-1, 1⟩, Or.inr ⟨rfl, rfl⟩, rfl⟩
  have hcard : Nat.card twistedSubgroup2 = 2 := by
    let e : Fin 2 ≃ twistedSubgroup2 :=
      { toFun := fun i =>
          if i.val = 0 then ⟨⟨1, 0⟩, Or.inl ⟨rfl, rfl⟩⟩
          else ⟨⟨-1, 1⟩, Or.inr ⟨rfl, rfl⟩⟩
        invFun := fun g => if g.1.entry = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
        left_inv := fun i => by
          apply Fin.ext
          have hi : i.val = 0 ∨ i.val = 1 := by omega
          rcases hi with h0 | h1
          · simp [h0]
          · have h10 : (1 : ZMod (2 ^ 2)) ≠ 0 := by decide
            simp [h1, h10]
        right_inv := fun g => by
          apply Subtype.ext
          rcases g with ⟨⟨a, b⟩, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩
          · change a = 1 at ha
            change b = 0 at hb
            subst ha
            subst hb
            rfl
          · change a = -1 at ha
            change b = 1 at hb
            subst ha
            subst hb
            have h10 : (1 : ZMod (2 ^ 2)) ≠ 0 := by decide
            simp [h10] }
    rw [← Nat.card_congr e, Nat.card_fin]
  refine ⟨hsurj, hcard, ?_⟩
  intro k hk c hconj
  have hcard_eq : Nat.card (canonicalSubgroup 2 2 k) = Nat.card twistedSubgroup2 := by
    let e : twistedSubgroup2 ≃ canonicalSubgroup 2 2 k :=
      { toFun := fun g => ⟨c * g.1 * c⁻¹, (hconj g.1).mpr g.2⟩
        invFun := fun h => ⟨c⁻¹ * h.1 * c, by
          apply (hconj (c⁻¹ * h.1 * c)).mp
          have heq : c * (c⁻¹ * h.1 * c) * c⁻¹ = h.1 := by simp [mul_assoc]
          rw [heq]
          exact h.2⟩
        left_inv := fun g => by
          apply Subtype.ext
          simp [mul_assoc]
        right_inv := fun h => by
          apply Subtype.ext
          simp [mul_assoc] }
    exact (Nat.card_congr e).symm
  have hcard_can : Nat.card (canonicalSubgroup 2 2 k) = 2 ^ (2 * 2 - k - 1) * (2 - 1) :=
    (realizability_and_sharpness 2 2 Nat.prime_two (by omega)).1 k hk |>.2.2
  rw [hcard_can, hcard] at hcard_eq
  have hk2 : k = 2 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact absurd hcard_eq (by decide)
    · exact absurd hcard_eq (by decide)
    · rfl
  subst hk2
  have hmem : c * ⟨-1, 1⟩ * c⁻¹ ∈ canonicalSubgroup 2 2 2 :=
    (hconj ⟨-1, 1⟩).mpr (Or.inr ⟨rfl, rfl⟩)
  have hentry0 : (c * ⟨-1, 1⟩ * c⁻¹).entry = 0 := by
    have h0 : ((2 ^ 2 : ℕ) : ZMod (2 ^ 2)) = 0 := ZMod.natCast_self (2 ^ 2)
    rw [show c * ⟨-1, 1⟩ * c⁻¹ ∈ canonicalSubgroup 2 2 2 ↔
      ((2 ^ 2 : ℕ) : ZMod (2 ^ 2)) ∣ (c * ⟨-1, 1⟩ * c⁻¹).entry from Iff.rfl] at hmem
    rw [h0, zero_dvd_iff] at hmem
    exact hmem
  have hentry_calc : (c * ⟨-1, 1⟩ * c⁻¹).entry = (c.diag : ZMod (2 ^ 2)) + 2 * c.entry := by
    change (((c.diag * (-1 : (ZMod (2 ^ 2))ˣ) : (ZMod (2 ^ 2))ˣ) : ZMod (2 ^ 2)) *
        (-(((c.diag⁻¹ : (ZMod (2 ^ 2))ˣ) : ZMod (2 ^ 2)) * c.entry)) +
        ((c.diag : ZMod (2 ^ 2)) * 1 + c.entry)) =
      (c.diag : ZMod (2 ^ 2)) + 2 * c.entry
    rw [Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one,
      two_mul]
    rw [add_comm (c.diag : ZMod (2 ^ 2)) c.entry, ← add_assoc]
    exact add_comm (c.entry + c.entry) (c.diag : ZMod (2 ^ 2))
  rw [hentry_calc] at hentry0
  rcases hunit_cases c.diag with h1 | hm1
  · rw [h1, Units.val_one] at hentry0
    have hlt : c.entry.val < 4 := ZMod.val_lt c.entry
    have h1' : ((1 + 2 * c.entry.val : ℕ) : ZMod (2 ^ 2)) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hentry0
    have hmod : (1 + 2 * c.entry.val) % 4 = 0 := by
      have hv := congrArg ZMod.val h1'
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      exact hv
    omega
  · rw [hm1, Units.val_neg, Units.val_one] at hentry0
    have hlt : c.entry.val < 4 := ZMod.val_lt c.entry
    have hm1' : (-1 : ZMod (2 ^ 2)) = ((3 : ℕ) : ZMod (2 ^ 2)) := by decide
    rw [hm1'] at hentry0
    have h1' : ((3 + 2 * c.entry.val : ℕ) : ZMod (2 ^ 2)) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hentry0
    have hmod : (3 + 2 * c.entry.val) % 4 = 0 := by
      have hv := congrArg ZMod.val h1'
      rw [ZMod.val_natCast, ZMod.val_zero] at hv
      exact hv
    omega

end OMA.P_mo_444229

theorem OMA.solution : type_of% @OMA.S_mo_444229.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p n hp hn H hsurj
    have hex := OMA.P_mo_444229.exists_unique_unip_exponent hp H
    refine ⟨hex, ?_, ?_, ?_⟩
    · intro k hk hunip
      exact OMA.P_mo_444229.card_surj_subgroup hp hn H hsurj hk hunip
    · rintro ⟨b, hb_ne, hb_mem⟩
      rcases hex with ⟨k, ⟨hk_le, hunip⟩, _⟩
      have hcard := OMA.P_mo_444229.card_surj_subgroup hp hn H hsurj hk_le hunip
      rw [hcard]
      have hk_ne : k ≠ n := by
        intro hkn
        subst hkn
        have hdvd := (hunip b).mp hb_mem
        rw [ZMod.natCast_self, zero_dvd_iff] at hdvd
        exact hb_ne hdvd
      have hexp : n ≤ 2 * n - k - 1 := by omega
      exact Nat.mul_le_mul_right (p - 1) (Nat.pow_le_pow_right hp.pos hexp)
    · intro hn1
      subst hn1
      rcases hex with ⟨k, ⟨hk_le, hunip⟩, _⟩
      have hcard := OMA.P_mo_444229.card_surj_subgroup hp hn H hsurj hk_le hunip
      rw [hcard]
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · right
        simp
      · left
        simp
  · intro p n hp hp2 _hn H hsurj
    exact OMA.P_mo_444229.odd_prime_conjugacy hp hp2 H hsurj
  · intro p n hp hn
    exact OMA.P_mo_444229.realizability_and_sharpness p n hp hn
  · exact OMA.P_mo_444229.twistedSubgroup2_obstruction
