import OMAReductions.R_oeis_a290281_R1

-- Step oeis-a290281.R1.H2: hypothesis H2 of reduction oeis-a290281.R1
-- Credit: @xor2k

namespace OMA.Proof_oeis_a290281_R1_H2

open OMA.S_oeis_a290281 OMA.R_oeis_a290281_R1

private lemma one_add_pow_of_sq_zero {R : Type*} [CommRing R] {x : R} (hx : x * x = 0) :
    ∀ t : ℕ, (1 + x) ^ t = 1 + (t : R) * x := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc (1 + (t : R) * x) * (1 + x)
        = 1 + ((t : R) + 1) * x + (t : R) * (x * x) := by ring
      _ = 1 + ((t : R) + 1) * x := by rw [hx, mul_zero, add_zero]

private lemma prime_dvd_carmichael_of_sq_dvd {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hsq : p * p ∣ k) : p ∣ carmichael k := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨m, hm⟩ := hsq
  let d : ℕ := p * m
  have hpd : p * d = k := by dsimp [d]; linarith
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hpd
    omega
  have hk_dvd_d2 : k ∣ d * d := by
    refine ⟨m, ?_⟩
    dsimp [d]
    rw [hm]
    ring
  have hd2_zero : (d : ZMod k) * (d : ZMod k) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact hk_dvd_d2
  let u : (ZMod k)ˣ := {
    val := 1 + (d : ZMod k)
    inv := 1 - (d : ZMod k)
    val_inv := by
      calc (1 + (d : ZMod k)) * (1 - (d : ZMod k))
          = 1 - (d : ZMod k) * (d : ZMod k) := by ring
        _ = 1 := by rw [hd2_zero, sub_zero]
    inv_val := by
      calc (1 - (d : ZMod k)) * (1 + (d : ZMod k))
          = 1 - (d : ZMod k) * (d : ZMod k) := by ring
        _ = 1 := by rw [hd2_zero, sub_zero]
  }
  have hpow : u ^ carmichael k = 1 := Monoid.pow_exponent_eq_one u
  have hval : ((u ^ carmichael k : (ZMod k)ˣ) : ZMod k) = 1 := by
    rw [hpow]; rfl
  rw [Units.val_pow_eq_pow_val] at hval
  change (1 + (d : ZMod k)) ^ carmichael k = 1 at hval
  rw [one_add_pow_of_sq_zero hd2_zero] at hval
  have hmul_zero : ((carmichael k * d : ℕ) : ZMod k) = 0 := by
    rw [Nat.cast_mul]
    linear_combination hval
  have hk_dvd : k ∣ carmichael k * d := (ZMod.natCast_eq_zero_iff _ _).mp hmul_zero
  have hk_dvd' : p * d ∣ carmichael k * d := hpd.symm ▸ hk_dvd
  exact (mul_dvd_mul_iff_right hd_pos.ne').mp hk_dvd'

theorem solution : OMA.R_oeis_a290281_R1.H2 := by
  intro k hk hnsq hmod
  exfalso
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hsq⟩ := hnsq
  have hp_lam : p ∣ carmichael k := prime_dvd_carmichael_of_sq_dvd hk hp hsq
  have hp_phi : p ∣ k.totient := hp_lam.trans (lam_dvd k hk)
  have hdm : k.totient * ((k - 1) / k.totient) + carmichael k = k - 1 := by
    have h := Nat.div_add_mod (k - 1) k.totient
    rwa [hmod] at h
  have hp_km1 : p ∣ k - 1 := by
    rw [← hdm]
    exact dvd_add (dvd_mul_of_dvd_left hp_phi _) hp_lam
  have hp_k : p ∣ k := dvd_trans (dvd_mul_right p p) hsq
  have hp_one : p ∣ 1 := by
    have hsub := Nat.dvd_sub hp_k hp_km1
    rwa [show k - (k - 1) = 1 by omega] at hsub
  exact hp.ne_one (Nat.dvd_one.mp hp_one)

end OMA.Proof_oeis_a290281_R1_H2

theorem OMA.solution : OMA.R_oeis_a290281_R1.H2 :=
  OMA.Proof_oeis_a290281_R1_H2.solution
