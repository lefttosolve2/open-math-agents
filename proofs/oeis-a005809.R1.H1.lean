import OMAReductions.R_oeis_a005809_R1

namespace Jacobsthal3
open Finset
open scoped Nat

private lemma prod_quad {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R) (t : R) (ht : t ^ 3 = 0) :
    ∏ i ∈ s, (1 + 2 * t * f i) =
      1 + 2 * t * (∑ i ∈ s, f i) + 2 * t ^ 2 * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha, ih]
    set s1 := ∑ i ∈ s, f i
    set s2 := ∑ i ∈ s, f i ^ 2
    linear_combination 4 * f a * (s1 ^ 2 - s2) * ht

theorem choose_three_mod {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    (3 * p).choose p ≡ 3 [MOD p ^ 3] := by
  letI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  let R := ZMod (p ^ 3)
  let t : R := (p : R)
  have ht3 : t ^ 3 = 0 := by change (p : ZMod (p ^ 3)) ^ 3 = 0; rw [← Nat.cast_pow, ZMod.natCast_self]
  let u : ℕ → R := fun k => Ring.inverse (k : R)
  have isU : ∀ a : ℕ, a.Coprime (p ^ 3) → IsUnit (a : R) := fun a h => ⟨ZMod.unitOfCoprime a h, rfl⟩
  have hu : ∀ k ∈ Ico 1 p, (k : R) * u k = 1 := fun k hk =>
    Ring.mul_inverse_cancel _ (isU k ((hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)).symm.pow_right 3))
  have hprod : (p - 1)! * (3 * p - 1).choose (p - 1) = ∏ k ∈ Ico 1 p, (2 * p + k) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    exact prod_bij (fun i _ => p - 1 - i) (fun i hi => mem_Ico.mpr (by rw [mem_range] at hi; omega))
      (fun a ha b hb h => by rw [mem_range] at ha hb; omega)
      (fun k hk => ⟨p - 1 - k, mem_range.mpr (by rw [mem_Ico] at hk; omega), by rw [mem_Ico] at hk; omega⟩)
      (fun i hi => by rw [mem_range] at hi; omega)
  have hfac : ((p - 1)! : R) = ∏ k ∈ Ico 1 p, (k : R) := by
    have h := Finset.prod_Ico_id_eq_factorial (p - 1)
    rw [show p - 1 + 1 = p by omega] at h
    rw [← h, Nat.cast_prod]
  have hP : ((3 * p - 1).choose (p - 1) : R) = ∏ k ∈ Ico 1 p, (1 + 2 * t * u k) := by
    refine (isU (p - 1)! ((hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)).symm.pow_right 3)).mul_left_cancel ?_
    have h0 : ((p - 1)! : R) * ((3 * p - 1).choose (p - 1) : R) = ∏ k ∈ Ico 1 p, (2 * t + (k : R)) := by
      have := congrArg (Nat.cast : ℕ → R) hprod
      rw [Nat.cast_mul, Nat.cast_prod] at this
      exact this.trans (prod_congr rfl fun k _ => by push_cast; rfl)
    rw [h0, hfac, ← prod_mul_distrib]
    exact prod_congr rfl fun k hk => by linear_combination -(2 * t) * hu k hk
  set S1 := ∑ k ∈ Ico 1 p, u k
  set S2 := ∑ k ∈ Ico 1 p, u k ^ 2
  let castP := ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)
  have hS2_0 : castP S2 = 0 := by
    simp only [S2, map_sum, map_pow]
    have hmap : ∀ k ∈ Ico 1 p, castP (u k) = (k : ZMod p)⁻¹ := fun k hk =>
      eq_inv_of_mul_eq_one_right (by simpa using congrArg castP (hu k hk))
    rw [sum_congr rfl fun k hk => by rw [hmap k hk]]
    have hrange : ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
      have h0 : ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ 2 = ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 2 := by
        rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hp.pos]; simp
      rw [← h0]
      exact sum_bij (fun k _ => (k : ZMod p)) (fun _ _ => mem_univ _)
        (fun a ha b hb hab => by
          have := congrArg ZMod.val hab
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)] using this)
        (fun x _ => ⟨x.val, mem_range.mpr (ZMod.val_lt x), by simp⟩) (fun _ _ => rfl)
    rw [hrange]
    have h2ne : (2 : ZMod p) ≠ 0 := fun h => by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd (by decide) h) (by omega)
    have hperm : ∑ x : ZMod p, (x⁻¹) ^ 2 = ((2 : ZMod p)⁻¹) ^ 2 * ∑ x : ZMod p, (x⁻¹) ^ 2 := by
      let e := Equiv.mulLeft₀ (2 : ZMod p) h2ne
      calc ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, ((e x)⁻¹) ^ 2 :=
            (Fintype.sum_equiv e (fun x => ((e x)⁻¹) ^ 2) (fun x => (x⁻¹) ^ 2) fun _ => rfl).symm
        _ = ((2 : ZMod p)⁻¹) ^ 2 * ∑ x : ZMod p, (x⁻¹) ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun x _ => by simp only [e, Equiv.mulLeft₀_apply, mul_inv_rev, mul_pow]; ring
    have hne : ((2 : ZMod p)⁻¹) ^ 2 - 1 ≠ 0 := fun h => by
      have h1 : (2 : ZMod p) ^ 2 = 1 := by
        calc (2 : ZMod p) ^ 2 = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by rw [mul_pow, sub_eq_zero.mp h, mul_one]
          _ = 1 := by rw [mul_inv_cancel₀ h2ne, one_pow]
      have h3 : ((3 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_ofNat]; linear_combination h1
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact absurd (Nat.le_of_dvd (by decide) h3) (by omega)
    exact (mul_eq_zero.mp (show (((2 : ZMod p)⁻¹) ^ 2 - 1) * ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 by
      linear_combination -hperm)).resolve_left hne
  have ht2S2 : t ^ 2 * S2 = 0 := by
    obtain ⟨c, hc⟩ : p ∣ S2.val := by
      rwa [← ZMod.natCast_eq_zero_iff, ← map_natCast castP, ZMod.natCast_zmod_val]
    have hS2 : S2 = t * (c : R) := by
      have h := congrArg (Nat.cast : ℕ → R) hc; rw [ZMod.natCast_zmod_val, Nat.cast_mul] at h; exact h
    rw [hS2]; linear_combination (c : R) * ht3
  have htS1 : t * S1 = 0 := by
    have h2 : (2 : R) * (t * S1) = -(t ^ 2 * S2) := by
      have h2S1 : 2 * S1 = ∑ k ∈ Ico 1 p, (u k + u (p - k)) := by
        rw [sum_add_distrib, two_mul]; congr 1
        exact sum_bij (fun k _ => p - k) (fun k hk => mem_Ico.mpr (by rw [mem_Ico] at hk; omega))
          (fun a ha b hb h => by rw [mem_Ico] at ha hb; omega)
          (fun k hk => ⟨p - k, mem_Ico.mpr (by rw [mem_Ico] at hk; omega), by rw [mem_Ico] at hk; omega⟩)
          (fun k hk => by rw [mem_Ico] at hk; rw [Nat.sub_sub_self (by omega)])
      rw [← mul_assoc, mul_comm (2 : R) t, mul_assoc, h2S1, mul_sum, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_Ico.mp hk
      have hpk : p - k ∈ Ico 1 p := mem_Ico.mpr (by omega)
      have hsum : (k : R) + ((p - k : ℕ) : R) = t := by
        have := congrArg (Nat.cast : ℕ → R) (show k + (p - k) = p by omega); simpa [t] using this
      linear_combination -(t * u k + t ^ 2 * u k ^ 2) * hu (p - k) hpk
        - (t * u (p - k) + t ^ 2 * u k * u (p - k)) * hu k hk
        + (t * u k * u (p - k) + t ^ 2 * u k ^ 2 * u (p - k)) * hsum + u k ^ 2 * u (p - k) * ht3
    rw [ht2S2, neg_zero] at h2
    exact (isU 2 (((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_right 3)).mul_left_cancel
      (by simpa using h2)
  have hC : ((3 * p - 1).choose (p - 1) : R) = 1 := by
    rw [hP, prod_quad (Ico 1 p) u t ht3]
    linear_combination 2 * htS1 + 2 * (t * S1) * htS1 - 2 * ht2S2
  have hid : (3 * p).choose p = 3 * (3 * p - 1).choose (p - 1) := by
    have h := (Nat.add_one_mul_choose_eq (3 * p - 1) (p - 1)).symm
    rw [show 3 * p - 1 + 1 = 3 * p by omega, show p - 1 + 1 = p by omega] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by rw [h]; ring)
  rw [← ZMod.natCast_eq_natCast_iff, hid, Nat.cast_mul, hC]
  norm_num

end Jacobsthal3

theorem OMA.solution : OMA.R_oeis_a005809_R1.H1 := fun _ hn hp _ =>
  Jacobsthal3.choose_three_mod hp (by omega)
