import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace BealLayers

private theorem principal_unit_exponent {p k t : ℕ} (hp : p.Prime)
    (ht : t.Coprime p) :
    ((t : ZMod (p ^ (k + 1))) ^ (p - 1)) ^ (p ^ k) = 1 := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (Nat.ModEq.pow_totient (ht.pow_right (k + 1)))
  simpa only [Nat.cast_one, Nat.cast_pow, Nat.totient_prime_pow_succ hp,
    ← pow_mul, Nat.mul_comm (p - 1) (p ^ k)] using h

/-- A powered direction lying in the image of a p^k-th power modulo p^(k+1)
has trivial principal-unit component if its exponent is coprime to p. -/
theorem ramified_direction_unit {p k b c j r : ℕ}
    (hp : p.Prime) (hb : b.Coprime p) (hc : c.Coprime p)
    (hj : j.Coprime p) (hr : p ^ k ∣ r)
    (he : b ^ j ≡ c ^ r [MOD p ^ (k + 1)]) :
    b ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)] := by
  let U : ZMod (p ^ (k + 1)) := (b : ZMod (p ^ (k + 1))) ^ (p - 1)
  have hu : U ^ (p ^ k) = 1 := principal_unit_exponent hp hb
  obtain ⟨s, hs⟩ := hr
  have hbc : (b : ZMod (p ^ (k + 1))) ^ j = (c : ZMod (p ^ (k + 1))) ^ r := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have hv : U ^ j = 1 := calc
    U ^ j = ((b : ZMod (p ^ (k + 1))) ^ j) ^ (p - 1) := by
      dsimp [U]
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = (((c : ZMod (p ^ (k + 1))) ^ (p - 1)) ^ (p ^ k)) ^ s := by
      rw [hbc, hs, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    _ = 1 := by rw [principal_unit_exponent hp hc, one_pow]
  have hord := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hv)
    (orderOf_dvd_iff_pow_eq_one.mpr hu)
  rw [(hj.pow_right k).gcd_eq_one] at hord
  have hh : U = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_one] using hh

/-- Removing the p-divisible summand of a primitive Beal layer at precision
p^(k+1) gives a necessary congruence at the other summand. -/
theorem ramified_layer_obstruction {p k a b c i j r : ℕ}
    (hp : p.Prime) (ha : p ∣ a) (hab : a.Coprime b) (hac : a.Coprime c)
    (hi : k + 1 ≤ i) (hj : j.Coprime p) (hr : p ^ k ∣ r)
    (he : a ^ i + b ^ j = c ^ r) :
    b ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)] := by
  have hb : b.Coprime p := (hab.coprime_dvd_left ha).symm
  have hc : c.Coprime p := (hac.coprime_dvd_left ha).symm
  have hd : p ^ (k + 1) ∣ a ^ i :=
    (pow_dvd_pow_of_dvd ha _).trans (pow_dvd_pow a hi)
  have hz : ((a ^ i : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  apply ramified_direction_unit hp hb hc hj hr
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_add, hz, zero_add] using
    congrArg (fun n : ℕ => (n : ZMod (p ^ (k + 1)))) he

/-- In the (3,5,11) layer, the unramified base must be a tenth root of one
modulo 121 whenever the other summand's base is divisible by 11. -/
theorem ramified_3511 {a b c : ℕ}
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (he : a ^ 3 + b ^ 5 = c ^ 11) :
    (11 ∣ a → b ^ 10 ≡ 1 [MOD 121]) ∧ (11 ∣ b → a ^ 10 ≡ 1 [MOD 121]) := by
  constructor
  · intro h
    exact ramified_layer_obstruction (k := 1) (by decide : Nat.Prime 11)
      h hab hac (by decide) (by decide) (by decide) he
  · intro h
    rw [Nat.add_comm] at he
    exact ramified_layer_obstruction (k := 1) (by decide : Nat.Prime 11)
      h hab.symm hbc (by decide) (by decide) (by decide) he

/-- In these two complete residue classes the signature (3,5,11) has no
solution for any positive or zero choice of the third base. -/
theorem ramified_3511_forbidden_classes {a b : ℕ}
    (ha : 11 ∣ a) (hb : b ≡ 2 [MOD 121]) (c : ℕ) : a ^ 3 + b ^ 5 ≠ c ^ 11 := by
  intro he
  have hp : Nat.Prime 11 := by decide
  have hbn : ¬ 11 ∣ b := by
    intro h
    have hmod := hb.of_dvd (by decide : 11 ∣ 121)
    exact (by decide : ¬ (2 ≡ 0 [MOD 11]))
      (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have hc : c.Coprime 11 := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hsum : 11 ∣ a ^ 3 + b ^ 5 := by
      rw [he, pow_succ]
      exact dvd_mul_of_dvd_right h _
    have hleft : 11 ∣ a ^ 3 := by
      rw [pow_succ]
      exact dvd_mul_of_dvd_right ha _
    exact hbn (hp.dvd_of_dvd_pow ((Nat.dvd_add_right hleft).mp hsum))
  have hpow : b ^ 5 ≡ c ^ 11 [MOD 11 ^ (1 + 1)] := by
    have hd : 11 ^ 2 ∣ a ^ 3 :=
      (pow_dvd_pow_of_dvd ha 2).trans (pow_dvd_pow a (by decide))
    have hz := (ZMod.natCast_eq_zero_iff (a ^ 3) (11 ^ 2)).mpr hd
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_add, hz, zero_add] using
      congrArg (fun n : ℕ => (n : ZMod (11 ^ 2))) he
  have htest := ramified_direction_unit (k := 1) hp
    (hp.coprime_iff_not_dvd.mpr hbn).symm hc (by decide : Nat.Coprime 5 11)
    (by decide : 11 ^ 1 ∣ 11) hpow
  exact (by decide : ¬ (2 ^ 10 ≡ 1 [MOD 121])) ((hb.pow 10).symm.trans htest)

/-- A rational point on the diagonal of the twisted cone forces all three
old square-character tests, for any divisor moduli. -/
theorem diagonal_passes_quadratic_tests {a b c n : ℕ}
    (he : a + b = c * n ^ 2) (d : ℕ) :
    (d ∣ a → IsSquare ((b : ZMod d) * (c : ZMod d))) ∧
    (d ∣ b → IsSquare ((a : ZMod d) * (c : ZMod d))) ∧
    (d ∣ c → IsSquare (-((a : ZMod d) * (b : ZMod d)))) := by
  have hz : (a : ZMod d) + b = c * (n : ZMod d) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      congrArg (fun t : ℕ => (t : ZMod d)) he
  constructor
  · intro hd
    have ha := (ZMod.natCast_eq_zero_iff a d).mpr hd
    rw [ha, zero_add] at hz
    refine ⟨(c : ZMod d) * n, ?_⟩
    rw [hz]
    ring
  constructor
  · intro hd
    have hb := (ZMod.natCast_eq_zero_iff b d).mpr hd
    rw [hb, add_zero] at hz
    refine ⟨(c : ZMod d) * n, ?_⟩
    rw [hz]
    ring
  · intro hd
    have hc := (ZMod.natCast_eq_zero_iff c d).mpr hd
    rw [hc, zero_mul] at hz
    have hz' : (b : ZMod d) + a = 0 := by rw [add_comm]; exact hz
    have hb : (b : ZMod d) = -a := eq_neg_of_add_eq_zero_left hz'
    exact ⟨a, by rw [hb]; ring⟩

/-- An infinite family of primitive coefficient triples passes every signed
quadratic test and has positive rational diagonal points. No choice of the
hypotenuse base can make their first two power marks a (3,5,11) solution. -/
theorem strict_ramified_filter_family (t : ℕ) :
    let a := 11 * (572 * t ^ 2 + 52 * t + 1)
    let n := 22 * t + 1
    a.Coprime 2 ∧ a.Coprime 13 ∧
    (∀ d : ℕ, (d ∣ a → IsSquare ((2 : ZMod d) * 13)) ∧
      (d ∣ 2 → IsSquare ((a : ZMod d) * 13)) ∧
      (d ∣ 13 → IsSquare (-((a : ZMod d) * 2)))) ∧
    ((a : ℚ) * (1 / (n : ℚ)) ^ 2 + 2 * (1 / (n : ℚ)) ^ 2 = 13) ∧
    (∀ c : ℕ, a ^ 3 + 2 ^ 5 ≠ c ^ 11) := by
  dsimp only
  let a := 11 * (572 * t ^ 2 + 52 * t + 1)
  let n := 22 * t + 1
  have hd : a + 2 = 13 * n ^ 2 := by dsimp [a, n]; ring
  have hn : 0 < (n : ℚ) := by dsimp [n]; positivity
  have ha2 : a.Coprime 2 := Nat.coprime_two_right.mpr
    ⟨11 * (286 * t ^ 2 + 26 * t) + 5, by dsimp [a]; ring⟩
  have ha13 : a.Coprime 13 := by
    apply Nat.Coprime.symm
    apply (by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr
    intro h
    have hdvd : 13 ∣ a + 2 := hd ▸ dvd_mul_right _ _
    exact (by decide : ¬ 13 ∣ 2) ((Nat.dvd_add_right h).mp hdvd)
  refine ⟨ha2, ha13, fun d => ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using diagonal_passes_quadratic_tests hd d
  · have he : (a : ℚ) + 2 = 13 * (n : ℚ) ^ 2 := by exact_mod_cast hd
    change (a : ℚ) * (1 / (n : ℚ)) ^ 2 + 2 * (1 / (n : ℚ)) ^ 2 = 13
    field_simp
    linarith
  · exact ramified_3511_forbidden_classes (dvd_mul_right _ _) (by rfl)

end BealLayers

namespace BealLayers

/-- Sharp local projection of the ramified layer. The residue is itself a
p^k-th root when the Euler condition holds. The statement is about one
finite quotient and does not assume an integer solution. -/
theorem principal_unit_lift_iff {p k b j : ℕ}
    (hp : p.Prime) (hb : b.Coprime p) (hj : j.Coprime p) :
    (∃ c : ℕ, c.Coprime p ∧ b ^ j ≡ c ^ (p ^ k) [MOD p ^ (k + 1)]) ↔
      b ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)] := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ramified_direction_unit hp hb hc hj (dvd_refl _) h
  · intro h
    let B : ZMod (p ^ (k + 1)) := b
    have hB : B ^ (p - 1) = 1 := by
      simpa only [B, Nat.cast_pow, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    have hBp : B ^ p = B := by
      calc
        B ^ p = B ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.one_le]
        _ = B := by rw [pow_succ B (p - 1), hB, one_mul]
    have fixed (n : ℕ) : B ^ (p ^ n) = B := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ p n, pow_mul, ih, hBp]
    refine ⟨b ^ j, hb.pow_left _, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_pow]
    change B ^ j = (B ^ j) ^ (p ^ k)
    rw [← pow_mul, Nat.mul_comm j _, pow_mul, fixed]

/-- When 11 divides A and the other base is an 11-adic unit, this condition
classifies precisely the pairs of power marks that lift modulo 121. -/
theorem mod_121_marked_layer_iff {a b : ℕ} (ha : 11 ∣ a) (hb : b.Coprime 11) :
    (∃ c : ℕ, c.Coprime 11 ∧ a ^ 3 + b ^ 5 ≡ c ^ 11 [MOD 121]) ↔
      b ^ 10 ≡ 1 [MOD 121] := by
  have hda : 11 ^ 2 ∣ a ^ 3 :=
    (pow_dvd_pow_of_dvd ha _).trans (pow_dvd_pow a (by decide))
  have hzero : a ^ 3 ≡ 0 [MOD 121] := Nat.modEq_zero_iff_dvd.mpr hda
  have hsum : a ^ 3 + b ^ 5 ≡ b ^ 5 [MOD 121] := by
    simpa only [zero_add] using hzero.add_right (b ^ 5)
  have h := principal_unit_lift_iff (k := 1) (by decide : Nat.Prime 11)
    hb (by decide : Nat.Coprime 5 11)
  constructor
  · rintro ⟨c, hc, he⟩
    exact h.mp ⟨c, hc, hsum.symm.trans he⟩
  · intro he
    obtain ⟨c, hc, hbc⟩ := h.mpr he
    exact ⟨c, hc, hsum.trans hbc⟩

end BealLayers

namespace BealLayers

private theorem remove_vanishing_summand {p k a b c i j r : ℕ}
    (ha : p ∣ a) (hi : k + 1 ≤ i) (he : a ^ i + b ^ j = c ^ r) :
    b ^ j ≡ c ^ r [MOD p ^ (k + 1)] := by
  have hd : p ^ (k + 1) ∣ a ^ i :=
    (pow_dvd_pow_of_dvd ha _).trans (pow_dvd_pow a hi)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_add]
    using congrArg (fun x : ℕ => (x : ZMod (p ^ (k + 1)))) he

/-- At a divisor of the hypotenuse, squaring removes the sign between the
summands. For odd p the factor two preserves coprimality of the exponent. -/
theorem ramified_hypotenuse_test {p k a b c i j r : ℕ}
    (hp : p.Prime) (hp2 : p.Coprime 2) (hpc : p ∣ c)
    (hac : a.Coprime c) (hbc : b.Coprime c)
    (hi : p ^ k ∣ i) (hj : j.Coprime p) (hr : k + 1 ≤ r)
    (he : a ^ i + b ^ j = c ^ r) :
    b ^ (p - 1) ≡ 1 [MOD p ^ (k + 1)] := by
  have hpow : p ^ (k + 1) ∣ c ^ r :=
    (pow_dvd_pow_of_dvd hpc _).trans (pow_dvd_pow c hr)
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hpow
  have h : (a : ZMod (p ^ (k + 1))) ^ i + (b : ZMod (p ^ (k + 1))) ^ j = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using
      (congrArg (fun x : ℕ => (x : ZMod (p ^ (k + 1)))) he).trans hzero
  have neg : (b : ZMod (p ^ (k + 1))) ^ j = -(a : ZMod (p ^ (k + 1))) ^ i := by
    apply eq_neg_of_add_eq_zero_left
    exact (add_comm _ _).trans h
  apply ramified_direction_unit hp (hbc.coprime_dvd_right hpc) (hac.coprime_dvd_right hpc)
    (hj.mul_left hp2.symm) (dvd_mul_of_dvd_left hi 2)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [Nat.cast_pow, pow_mul, neg, neg_sq]

/-- The hard signature has a signed test for each ordered choice of a
vanishing base and a different base carrying the ramified exponent. -/
theorem all_six_ramified_tests_3511 {a b c : ℕ}
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (he : a ^ 3 + b ^ 5 = c ^ 11) :
    (11 ∣ a → b ^ 10 ≡ 1 [MOD 121]) ∧
    (11 ∣ b → a ^ 10 ≡ 1 [MOD 121]) ∧
    (5 ∣ a → c ^ 4 ≡ 1 [MOD 25]) ∧
    (5 ∣ c → a ^ 4 ≡ 1 [MOD 25]) ∧
    (3 ∣ b → c ^ 2 ≡ 1 [MOD 9]) ∧
    (3 ∣ c → b ^ 2 ≡ 1 [MOD 9]) := by
  obtain ⟨h11a, h11b⟩ := ramified_3511 hab hac hbc he
  have sw : b ^ 5 + a ^ 3 = c ^ 11 := (Nat.add_comm _ _).trans he
  refine ⟨h11a, h11b, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ramified_direction_unit (k := 1) (by decide : Nat.Prime 5)
      (hac.symm.coprime_dvd_right h) (hab.symm.coprime_dvd_right h)
      (by decide : Nat.Coprime 11 5) (by decide : 5 ^ 1 ∣ 5)
      (remove_vanishing_summand (k := 1) h (by decide) he).symm
  · intro h
    exact ramified_hypotenuse_test (k := 1) (by decide : Nat.Prime 5)
      (by decide) h hbc hac (by decide) (by decide) (by decide) sw
  · intro h
    exact ramified_direction_unit (k := 1) (by decide : Nat.Prime 3)
      (hbc.symm.coprime_dvd_right h) (hab.coprime_dvd_right h)
      (by decide : Nat.Coprime 11 3) (by decide : 3 ^ 1 ∣ 3)
      (remove_vanishing_summand (k := 1) h (by decide) sw).symm
  · intro h
    exact ramified_hypotenuse_test (k := 1) (by decide : Nat.Prime 3)
      (by decide) h hac hbc (by decide) (by decide) (by decide) he

end BealLayers

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1.H1 := by
  intro p k a b c i j r hp hpa hab hac hk hj hr he
  exact BealLayers.ramified_layer_obstruction hp hpa hab hac hk hj hr he
