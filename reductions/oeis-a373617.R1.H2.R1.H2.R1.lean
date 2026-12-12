import OMAReductions.R_oeis_a373617_R1_H2_R1

-- Reduction oeis-a373617.R1.H2.R1.H2.R1 of step oeis-a373617.R1.H2.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a373617_R1_H2_R1_H2_R1

open OMA.S_oeis_a373617 PracticalTetradecagonal

/-- A root with discriminant divisible by `d^2` has an index below `d * 2^a`. -/
theorem index {d n : ℕ} (hd : 5 ≤ d) (hc : d.Coprime 6)
    (hdisc : d ^ 2 ∣ 24 * n + 25) (a : ℕ) :
    ∃ k < d * 2 ^ a, polygonal k ≡ n [MOD d ^ 2 * 2 ^ a] := by
  have hd0 : d ≠ 0 := by omega
  let : NeZero d := ⟨hd0⟩
  have hc2 : d.Coprime 2 := hc.of_dvd_right (by decide)
  have hc12 : d.Coprime 12 := hc.mul_right hc2
  have hc24 : d.Coprime 24 := hc.mul_right (hc2.pow_right 2)
  have hcop : d.Coprime (2 ^ a) := hc2.pow_right a
  obtain ⟨u, _, hu⟩ : ∃ u < 2 ^ a, polygonal u ≡ n [MOD 2 ^ a] := by
    simpa using index_surjective a 0 n
  let z : ZMod d := (12 : ZMod d)⁻¹ * 5
  have hz : 12 * (z.val : ZMod d) = 5 := by
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    rw [← mul_assoc, show (12 : ZMod d) * 12⁻¹ = 1 from
      ZMod.coe_mul_inv_eq_one 12 hc12.symm, one_mul]
  let k := Nat.chineseRemainder hcop z.val u
  refine ⟨k.val, Nat.chineseRemainder_lt_mul hcop z.val u hd0 (by positivity), ?_⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hcop.pow_left 2)).mp
  constructor
  · have hk : 12 * (k.val : ZMod d) = 5 := by
      rw [(ZMod.natCast_eq_natCast_iff ..).mpr k.property.1]
      exact hz
    have hdiv : (d : ℤ) ∣ 12 * (k.val : ℤ) - 5 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
        sub_eq_zero.mpr hk
    have hsq : (12 * (k.val : ZMod (d ^ 2)) - 5) ^ 2 = 0 := by
      have hdivSq : ((d ^ 2 : ℕ) : ℤ) ∣ (12 * (k.val : ℤ) - 5) ^ 2 := by
        simpa only [Nat.cast_pow] using pow_dvd_pow_of_dvd hdiv 2
      simpa only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hdivSq
    have hpoly : 24 * (polygonal k.val : ZMod (d ^ 2)) + 25 = 0 := by
      rw [cast_index, ← hsq]
      ring
    have hn : 24 * (n : ZMod (d ^ 2)) + 25 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        (ZMod.natCast_eq_zero_iff ..).mpr hdisc
    have hunit : IsUnit (24 : ZMod (d ^ 2)) :=
      (ZMod.isUnit_iff_coprime ..).mpr (hc24.pow_left 2).symm
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    exact hunit.mul_left_cancel (add_right_cancel (hpoly.trans hn.symm))
  · refine (Nat.ModEq.trans ?_ hu)
    have hk := (ZMod.natCast_eq_natCast_iff ..).mpr k.property.2
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [cast_index, cast_index, hk]

theorem scale {d n : ℕ} (hd : 5 ≤ d) (hn : d^6 < n) :
    ∃ a : ℕ, d ≤ 2^a ∧ 6*(d*2^a)^2 ≤ n ∧ n ≤ (d^2*2^a)^2 := by
  have hdpos : 0 < d := by omega
  have existsScale : ∃ a : ℕ, n ≤ (d^2*2^a)^2 := by
    refine ⟨n, ?_⟩
    calc
      n ≤ 2^n := (Nat.lt_pow_self (by decide : 1 < 2)).le
      _ ≤ d^2*2^n := Nat.le_mul_of_pos_left _ (pow_pos hdpos _)
      _ ≤ (d^2*2^n)^2 := Nat.le_self_pow (by decide) _
  let a := Nat.find existsScale
  have upper : n ≤ (d^2*2^a)^2 := Nat.find_spec existsScale
  have hda : d ≤ 2^a := by
    by_contra! h
    have hle : n ≤ d^6 := calc
      n ≤ (d^2*2^a)^2 := upper
      _ ≤ (d^2*d)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h.le) 2
      _ = d^6 := by ring
    exact (not_le_of_gt hn) hle
  have hapos : 0 < a := by
    by_contra! h
    have ha : a = 0 := by omega
    simp [ha] at hda
    omega
  have prev : (d^2*2^(a-1))^2 < n :=
    Nat.lt_of_not_ge (Nat.find_min existsScale (Nat.sub_lt hapos (by decide)))
  have h24 : 24 ≤ d^2 :=
    (show 24 ≤ (5 : ℕ)^2 by decide).trans (Nat.pow_le_pow_left hd 2)
  have hpow : 2^a = 2^(a-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hapos]
  refine ⟨a, hda, ?_, upper⟩
  calc
    6*(d*2^a)^2 = 24*(d*2^(a-1))^2 := by rw [hpow]; ring
    _ ≤ d^2*(d*2^(a-1))^2 := Nat.mul_le_mul_right _ h24
    _ = (d^2*2^(a-1))^2 := by ring
    _ ≤ n := prev.le

private theorem sigma_self {v : ℕ} (hv : 0 < v) : v ≤ ∑ i ∈ v.divisors, i :=
  Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl v,hv.ne'⟩)

theorem window {d n a k : ℕ} (hd : 5 ≤ d) (dt : d ≤ 2^a)
    (low : 6*(d*2^a)^2 ≤ n) (high : n ≤ (d^2*2^a)^2) (hk : k < d*2^a)
    (residue : polygonal k ≡ n [MOD d^2*2^a]) : IsRepresentable n := by
  have td : 0 < 2^a := pow_pos (by decide) _
  have dp : 0 < d := by omega
  have p1 := practical_two_pow a
  have p2 := practical_mul p1 dp (by have := sigma_self td; omega)
  have p3 := practical_mul p2 dp (by have := sigma_self p2.1; have := Nat.le_mul_of_pos_right (2^a) dp; omega)
  have base : IsPractical (d^2*2^a) := by convert p3 using 1; ring
  have polybound : polygonal k ≤ 6*k^2 := by
    rw [index_formula, show 6*k^2 = k*(6*k) by ring]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have small : polygonal k < n := lt_of_le_of_lt polybound <|
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)) (by decide)) low
  have dvd := (Nat.modEq_iff_dvd' small.le).mp residue
  obtain ⟨v,hv⟩ := dvd
  have eqn : d^2*2^a*v + polygonal k = n := by omega
  have vp : 0 < v := by by_contra! h; simp [show v = 0 by omega] at eqn; omega
  have vb : v ≤ d^2*2^a := by
    apply Nat.le_of_mul_le_mul_left _ base.1
    rw [← sq]; omega
  exact ⟨d^2*2^a*v,k,practical_mul base vp (by have := sigma_self base.1; omega),eqn⟩

/-- A square divisor of the discriminant supplies enough practical divisors. -/
theorem square_divisor {d n : ℕ} (hd : 5 ≤ d) (hc : d.Coprime 6)
    (disc : d^2 ∣ 24*n+25) (large : d^6 < n) : IsRepresentable n := by
  obtain ⟨a, dt, low, high⟩ := scale hd large
  obtain ⟨k, hk, residue⟩ := index hd hc disc a
  exact window hd dt low high hk residue

/-- The squarefree discriminants in the three target classes. -/
def H1 : Prop := ∀ n : ℕ, 10^8 < n → (n%5=0 ∨ n%5=2 ∨ n%5=3) →
  Squarefree (24*n+25) → IsRepresentable n

/-- Repeated prime factors remain only when all their sixth powers reach `n`. -/
def H2 : Prop := ∀ n : ℕ, 10^8 < n → (n%5=0 ∨ n%5=2 ∨ n%5=3) →
  ¬ Squarefree (24*n+25) → (∀ p : ℕ, p.Prime → p^2 ∣ 24*n+25 → n ≤ p^6) →
  IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373617_R1_H2_R1.H2 := by
  intro free rough n large residue
  by_cases h : Squarefree (24*n+25)
  · exact free n large residue h
  by_cases tail : ∀ p : ℕ, p.Prime → p^2 ∣ 24*n+25 → n ≤ p^6
  · exact rough n large residue h tail
  push_neg at tail
  obtain ⟨p,hp,div,small⟩ := tail
  have hd : p ∣ 24*n+25 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) div
  have h2 : p ≠ 2 := by rintro rfl; omega
  have h3 : p ≠ 3 := by rintro rfl; omega
  have ge : 5 ≤ p := by
    by_contra! lt
    interval_cases p <;> norm_num at *
  exact square_divisor ge (hp.coprime_iff_not_dvd.mpr (by
    intro bad
    rcases hp.dvd_mul.mp (show p ∣ 2*3 from bad) with b | b
    · exact h2 ((Nat.dvd_prime Nat.prime_two).mp b |>.resolve_left hp.ne_one)
    · exact h3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp b |>.resolve_left hp.ne_one))) div small

end OMA.R_oeis_a373617_R1_H2_R1_H2_R1
