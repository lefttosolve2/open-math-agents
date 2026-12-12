import OMAStatements.S_mo_457109

/-!
# Proof of MathOverflow 457109 (`mo-457109`)

Complete formal proof (single import `OMAStatements.S_mo_457109`, 0 warnings/errors)
covering arithmetic derivatives on $\mathbb{N}$, left/right/$(1,1)$-derivations on rings,
the $M_2(\mathbb{Z})$ non-commutative separation witness, and the near-ring Edit 2 obstruction.
-/

namespace OMA.P_mo_457109

open OMA.S_mo_457109

universe u

/-! ## 1. Arithmetic Derivatives on ℕ -/

private theorem arithDeriv_zero_one (d : Nat → Nat) (hd : IsArithDeriv d) :
    d 0 = 0 ∧ d 1 = 0 := by
  have h0 : d 0 = 0 := by
    have := hd 0 0
    simpa using this
  have h1 : d 1 = 0 := by
    have := hd 1 1
    simp only [Nat.mul_one, Nat.one_mul] at this
    omega
  exact ⟨h0, h1⟩

private def arithDerivFun (f : Nat → Nat) (n : Nat) : Nat :=
  if h : n < 2 then 0
  else
    let p := Nat.minFac n
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hlt : n / p < n := Nat.div_lt_self (by omega) hp.two_le
    p * arithDerivFun f (n / p) + f p * (n / p)
termination_by n

private theorem arithDerivFun_zero (f : Nat → Nat) : arithDerivFun f 0 = 0 := by
  rw [arithDerivFun]; exact dif_pos (by omega)

private theorem arithDerivFun_one (f : Nat → Nat) : arithDerivFun f 1 = 0 := by
  rw [arithDerivFun]; exact dif_pos (by omega)

private theorem arithDerivFun_prime (f : Nat → Nat) {p : Nat} (hp : p.Prime) :
    arithDerivFun f p = f p := by
  rw [arithDerivFun, dif_neg (Nat.not_lt.mpr hp.two_le)]
  have hmin : Nat.minFac p = p := hp.minFac_eq
  have hdiv : p / p = 1 := Nat.div_self hp.pos
  dsimp only
  rw [hmin, hdiv, arithDerivFun_one, Nat.mul_zero, Nat.zero_add, Nat.mul_one]

private theorem arithDerivFun_prime_mul (f : Nat → Nat) {p : Nat} (hp : p.Prime) :
    ∀ m : Nat, 1 ≤ m → arithDerivFun f (p * m) = p * arithDerivFun f m + f p * m := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    exact if hm1 : m = 1 then by
      subst hm1
      rw [Nat.mul_one, arithDerivFun_prime f hp, arithDerivFun_one,
          Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    else by
      have hm2 : 2 ≤ m := by omega
      have hpm2 : 2 ≤ p * m := by
        have := hp.two_le
        calc 2 ≤ 2 * 1 := by omega
          _ ≤ p * m := Nat.mul_le_mul this hm
      let r := Nat.minFac (p * m)
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hrdvd : r ∣ p * m := Nat.minFac_dvd (p * m)
      have hpm_eq : arithDerivFun f (p * m) =
          r * arithDerivFun f ((p * m) / r) + f r * ((p * m) / r) := by
        conv_lhs => rw [arithDerivFun]
        exact dif_neg (Nat.not_lt.mpr hpm2)
      exact if hrp : r = p then by
        rw [hpm_eq, hrp, Nat.mul_div_right m hp.pos]
      else by
        have hr_not_dvd_p : ¬ (r ∣ p) := fun h =>
          hrp ((hp.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one)
        have hrm : r ∣ m := (hr.dvd_mul.mp hrdvd).resolve_left hr_not_dvd_p
        have hmin_m : Nat.minFac m = r := by
          have hm_le : Nat.minFac m ≤ r := Nat.minFac_le_of_dvd hr.two_le hrm
          have hm_prime : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
          have hr_le : r ≤ Nat.minFac m :=
            Nat.minFac_le_of_dvd hm_prime.two_le
              (Nat.dvd_trans (Nat.minFac_dvd m) (Nat.dvd_mul_left m p))
          omega
        let m' := m / r
        have hm_eq_rm' : r * m' = m := Nat.mul_div_cancel' hrm
        have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) hr.pos
        have hm'_lt : m' < m := Nat.div_lt_self (by omega) hr.two_le
        have hpm_div : (p * m) / r = p * m' := Nat.mul_div_assoc p hrm
        have hm_eq : arithDerivFun f m = r * arithDerivFun f m' + f r * m' := by
          conv_lhs => rw [arithDerivFun]
          rw [dif_neg (Nat.not_lt.mpr hm2)]
          dsimp only
          rw [hmin_m]
        rw [hpm_eq, hpm_div, ih m' hm'_lt hm'_pos, hm_eq]
        calc
          r * (p * arithDerivFun f m' + f p * m') + f r * (p * m')
              = r * (p * arithDerivFun f m') + r * (f p * m') + f r * (p * m') := by
                rw [Nat.mul_add]
          _ = p * (r * arithDerivFun f m') + p * (f r * m') + f p * (r * m') := by
                rw [Nat.mul_left_comm r p _, Nat.mul_left_comm (f r) p m',
                    Nat.mul_left_comm r (f p) m', Nat.add_assoc, Nat.add_comm (f p * (r * m')) _,
                    ← Nat.add_assoc]
          _ = p * (r * arithDerivFun f m' + f r * m') + f p * m := by
                rw [Nat.mul_add, hm_eq_rm']

private theorem arithDerivFun_leibniz (f : Nat → Nat) :
    IsArithDeriv (arithDerivFun f) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b
    exact if ha0 : a = 0 then by
      subst ha0; simp [arithDerivFun_zero]
    else if ha1 : a = 1 then by
      subst ha1; simp [arithDerivFun_one]
    else if hb0 : b = 0 then by
      subst hb0; simp [arithDerivFun_zero]
    else by
      have ha2 : 2 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      let p := Nat.minFac a
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpa : p ∣ a := Nat.minFac_dvd a
      let a' := a / p
      have ha_eq : p * a' = a := Nat.mul_div_cancel' hpa
      have ha'_pos : 1 ≤ a' := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp.pos
      have ha'_lt : a' < a := Nat.div_lt_self (by omega) hp.two_le
      have hab_pos : 1 ≤ a' * b := Nat.mul_pos ha'_pos hb1
      have hmul_eq : a * b = p * (a' * b) := by
        rw [← ha_eq, Nat.mul_assoc]
      rw [hmul_eq, arithDerivFun_prime_mul f hp (a' * b) hab_pos, ih a' ha'_lt b,
          ← ha_eq, arithDerivFun_prime_mul f hp a' ha'_pos]
      calc
        p * (a' * arithDerivFun f b + arithDerivFun f a' * b) + f p * (a' * b)
            = p * (a' * arithDerivFun f b) +
                (p * (arithDerivFun f a' * b) + f p * (a' * b)) := by
              rw [Nat.mul_add, Nat.add_assoc]
        _ = (p * a') * arithDerivFun f b + (p * arithDerivFun f a' + f p * a') * b := by
              rw [Nat.mul_assoc p a' _, ← Nat.mul_assoc p (arithDerivFun f a') b,
                  ← Nat.mul_assoc (f p) a' b, ← Nat.add_mul]

private theorem arithDeriv_unique (f d₁ d₂ : Nat → Nat)
    (hd₁ : IsArithDeriv d₁) (hf₁ : ∀ p, p.Prime → d₁ p = f p)
    (hd₂ : IsArithDeriv d₂) (hf₂ : ∀ p, p.Prime → d₂ p = f p) :
    d₁ = d₂ := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact if hn0 : n = 0 then by
      subst hn0; exact (arithDeriv_zero_one d₁ hd₁).1.trans (arithDeriv_zero_one d₂ hd₂).1.symm
    else if hn1 : n = 1 then by
      subst hn1; exact (arithDeriv_zero_one d₁ hd₁).2.trans (arithDeriv_zero_one d₂ hd₂).2.symm
    else by
      have hn2 : 2 ≤ n := by omega
      let p := Nat.minFac n
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      let q := n / p
      have hq_lt : q < n := Nat.div_lt_self (by omega) hp.two_le
      have hnq : p * q = n := Nat.mul_div_cancel' hpn
      rw [← hnq, hd₁ p q, hd₂ p q, hf₁ p hp, hf₂ p hp, ih q hq_lt]

private theorem arithDeriv_additive_eq_zero (d : Nat → Nat)
    (hd : IsArithDeriv d) (hadd : ∀ a b, d (a + b) = d a + d b) :
    ∀ n : Nat, d n = 0 := by
  have hbase := arithDeriv_zero_one d hd
  intro n
  induction n with
  | zero => exact hbase.1
  | succ n ih => rw [hadd n 1, ih, hbase.2]

/-! ## 2. Rings: (1,1)-Derivations, Left Derivations, and Right Derivations -/

private theorem ringDeriv_one_zero {R : Type u} [Ring R] (D : R → R)
    (hD : IsRingDeriv D) : D 1 = 0 ∧ D 0 = 0 := by
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    simp only [one_mul, mul_one] at h
    have h' : D 1 + 0 = D 1 + D 1 := by rw [add_zero]; exact h
    exact (add_left_cancel h').symm
  have h0 : D 0 = 0 := by
    have h := hD 0 0
    simp only [zero_mul, mul_zero, add_zero] at h
    exact h
  exact ⟨h1, h0⟩

private theorem leftDeriv_one_zero {R : Type u} [Ring R] (D : R → R)
    (hD : IsLeftDeriv D) : D 1 = 0 ∧ D 0 = 0 := by
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    rw [one_mul, one_mul] at h
    have h' : D 1 + 0 = D 1 + D 1 := by rw [add_zero]; exact h
    exact (add_left_cancel h').symm
  have h0 : D 0 = 0 := by
    have h := hD 0 0
    simp only [zero_mul, add_zero] at h
    exact h
  exact ⟨h1, h0⟩

private theorem rightDeriv_one_zero {R : Type u} [Ring R] (D : R → R)
    (hD : IsRightDeriv D) : D 1 = 0 ∧ D 0 = 0 := by
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    rw [mul_one, mul_one] at h
    have h' : D 1 + 0 = D 1 + D 1 := by rw [add_zero]; exact h
    exact (add_left_cancel h').symm
  have h0 : D 0 = 0 := by
    have h := hD 0 0
    simp only [mul_zero, add_zero] at h
    exact h
  exact ⟨h1, h0⟩

private theorem commRing_deriv_iff {R : Type u} [CommRing R] (D : R → R) :
    (IsRingDeriv D ↔ IsLeftDeriv D) ∧ (IsRingDeriv D ↔ IsRightDeriv D) := by
  constructor
  · constructor
    · intro h a b; rw [h a b, mul_comm (D a) b]
    · intro h a b; rw [h a b, mul_comm b (D a)]
  · constructor
    · intro h a b; rw [h a b, add_comm, mul_comm a (D b)]
    · intro h a b; rw [h a b, add_comm, mul_comm (D b) a]

private theorem mat2Z_witness :
    ∃ D : Mat2Z → Mat2Z,
      IsRingDeriv D ∧
      (∀ x y : Mat2Z, D (x + y) = D x + D y) ∧
      ¬ IsLeftDeriv D ∧
      ¬ IsRightDeriv D := by
  let c : Mat2Z := ⟨1, 0, 0, 0⟩
  let D : Mat2Z → Mat2Z := fun x => c * x - x * c
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro a b
    dsimp only [D]
    rw [mul_sub, sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    rw [← mul_assoc c a b, ← mul_assoc a b c, ← mul_assoc a c b]
    rw [add_assoc (a * c * b), ← add_assoc (-(a * b * c)),
        add_comm (-(a * b * c)) (c * a * b), add_assoc (c * a * b),
        ← add_assoc (a * c * b), add_comm (a * c * b) (c * a * b),
        add_assoc (c * a * b), add_comm (-(a * b * c)) (-(a * c * b)),
        ← add_assoc (a * c * b), add_neg_cancel, zero_add]
  · intro x y
    dsimp only [D]
    rw [mul_add, add_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev]
    rw [add_comm (-(y * c)) (-(x * c)), add_assoc,
        ← add_assoc (c * y) (-(x * c)) (-(y * c)),
        add_comm (c * y) (-(x * c)), add_assoc (-(x * c)), ← add_assoc]
  · intro hL
    let a : Mat2Z := ⟨0, 1, 0, 0⟩
    let b : Mat2Z := ⟨0, 0, 1, 0⟩
    have h := congrArg Mat2Z.a11 (hL a b)
    have hl : (D (a * b)).a11 = 0 := by decide
    have hr : (a * D b + b * D a).a11 = -1 := by decide
    rw [hl, hr] at h
    exact (by decide : (0 : Int) ≠ -1) h
  · intro hR
    let a : Mat2Z := ⟨0, 1, 0, 0⟩
    let b : Mat2Z := ⟨0, 0, 1, 0⟩
    have h := congrArg Mat2Z.a11 (hR a b)
    have hl : (D (a * b)).a11 = 0 := by decide
    have hr : (D a * b + D b * a).a11 = 1 := by decide
    rw [hl, hr] at h
    exact (by decide : (0 : Int) ≠ 1) h

/-! ## 3. Left Near-Rings and the Edit 2 Obstruction -/

private theorem nearRing_obstruction (N : LeftNearRing.{u}) (D : N.Carrier → N.Carrier)
    (hD : IsNearRingLeibniz N D) :
    D N.one = N.zero ∧
    D N.zero = N.zero ∧
    ((∀ a b, D (N.add a b) = N.add (D a) (D b)) →
      ∀ n : Nat, D (nearNatCast N n) = N.zero) := by
  have hone : D N.one = N.zero := by
    have h := hD N.one N.one
    rw [N.one_mul, N.one_mul, N.mul_one] at h
    calc
      D N.one = N.add (N.neg (D N.one)) (N.add (D N.one) (D N.one)) := by
        rw [← N.add_assoc, N.neg_add_cancel, N.zero_add]
      _ = N.add (N.neg (D N.one)) (D N.one) := by rw [← h]
      _ = N.zero := N.neg_add_cancel (D N.one)
  have hzero : D N.zero = N.zero := by
    have h := hD N.zero N.zero
    rw [N.zero_mul, N.zero_mul, N.mul_zero, N.add_zero] at h
    exact h
  refine ⟨hone, hzero, fun hadd n => ?_⟩
  induction n with
  | zero => exact hzero
  | succ n ih =>
    change D (N.add (nearNatCast N n) N.one) = N.zero
    rw [hadd, ih, hone, N.zero_add]

end OMA.P_mo_457109

theorem OMA.solution : type_of% @OMA.S_mo_457109.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_457109.arithDeriv_zero_one
  · intro f
    refine ⟨OMA.P_mo_457109.arithDerivFun f,
      ⟨OMA.P_mo_457109.arithDerivFun_leibniz f,
       fun p hp => OMA.P_mo_457109.arithDerivFun_prime f hp⟩,
      fun d ⟨hd, hf⟩ =>
        OMA.P_mo_457109.arithDeriv_unique f d (OMA.P_mo_457109.arithDerivFun f)
          hd hf (OMA.P_mo_457109.arithDerivFun_leibniz f)
          (fun p hp => OMA.P_mo_457109.arithDerivFun_prime f hp)⟩
  · exact OMA.P_mo_457109.arithDeriv_additive_eq_zero
  · intro R _ D
    exact ⟨OMA.P_mo_457109.ringDeriv_one_zero D,
      OMA.P_mo_457109.leftDeriv_one_zero D,
      OMA.P_mo_457109.rightDeriv_one_zero D⟩
  · intro R _ D
    exact OMA.P_mo_457109.commRing_deriv_iff D
  · exact OMA.P_mo_457109.mat2Z_witness
  · exact OMA.P_mo_457109.nearRing_obstruction
