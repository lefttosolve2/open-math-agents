import OMAReductions.R_oeis_a357506_R1

-- Step oeis-a357506.R1.H1: hypothesis H1 of reduction oeis-a357506.R1
-- Credit: @Inous2018
-- H1 := (∀ p : ℕ, p.Prime → 3 ≤ p → a p ≡ 27 [MOD p ^ 5])

namespace OMA.P_oeis_a357506_R1_H1

open Finset

private lemma coprime_of_mem_Icc {p e k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 (p - 1)) :
    Nat.Coprime k (p ^ e) := by
  rw [mem_Icc] at hk
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 (by omega))).symm.pow_right e

private lemma mul_inv_Icc {p e k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 (p - 1)) :
    (k : ZMod (p ^ e)) * (k : ZMod (p ^ e))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one k (coprime_of_mem_Icc hp hk)

private lemma inv_mul_Icc {p e k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 (p - 1)) :
    (k : ZMod (p ^ e))⁻¹ * (k : ZMod (p ^ e)) = 1 := by
  rw [mul_comm, mul_inv_Icc hp hk]

private lemma inv_mul_p {p k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 (p - 1)) :
    (k : ZMod p) * (k : ZMod p)⁻¹ = 1 := by
  rw [mem_Icc] at hk
  exact ZMod.coe_mul_inv_eq_one k (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 (by omega))).symm

private lemma p5_eq_zero (p : ℕ) : ((p : ZMod (p ^ 5)) ^ 5) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma sum_Icc_sub {M : Type*} [AddCommMonoid M] (p : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc 1 (p - 1), f (p - k) = ∑ k ∈ Icc 1 (p - 1), f k := by
  refine sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Icc] at hk ⊢
    omega
  · intro a ha b hb h
    rw [mem_Icc] at ha hb
    omega
  · intro b hb
    rw [mem_Icc] at hb
    refine ⟨p - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

private lemma unit_mul_eq_zero_iff {p e : ℕ} (hp : p.Prime) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (x : ZMod (p ^ e)) : (c : ZMod (p ^ e)) * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hcop : Nat.Coprime c (p ^ e) :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc1 hcp)).symm.pow_right e
    have h1 := congrArg (fun z => (c : ZMod (p ^ e))⁻¹ * z) h
    simp only [mul_zero, ← mul_assoc, mul_comm (c : ZMod (p ^ e))⁻¹ (c : ZMod (p ^ e)),
      ZMod.coe_mul_inv_eq_one c hcop, one_mul] at h1
    exact h1
  · intro h
    rw [h, mul_zero]

private lemma p4_mul_eq_zero_of_cast_eq_zero {p : ℕ} (hp : p.Prime) {x : ZMod (p ^ 5)}
    (hx : (ZMod.cast x : ZMod p) = 0) : (p : ZMod (p ^ 5)) ^ 4 * x = 0 := by
  have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne_zero⟩
  have hval : ((x.val : ℕ) : ZMod p) = 0 := by
    rwa [← ZMod.cast_natCast (dvd_pow_self p (by decide : 5 ≠ 0)) x.val, ZMod.natCast_zmod_val]
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff x.val p).mp hval
  rw [← ZMod.natCast_zmod_val x, ht, Nat.cast_mul, ← mul_assoc, ← pow_succ]
  rw [p5_eq_zero p, zero_mul]

/-! ### Part 1: Harmonic sums in ZMod p and ZMod (p ^ 5) -/

private noncomputable def H (p r : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Icc 1 (p - 1), ((k : ZMod (p ^ 5))⁻¹) ^ r

private noncomputable def Hp (p r : ℕ) : ZMod p :=
  ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ r

private lemma cast_H {p r : ℕ} (hp : p.Prime) :
    (ZMod.cast (H p r) : ZMod p) = Hp p r := by
  let f : ZMod (p ^ 5) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)
  change f (H p r) = Hp p r
  unfold H Hp
  rw [map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [map_pow]
  congr 1
  have h5 := mul_inv_Icc (e := 5) hp hk
  have h1 := congrArg f h5
  rw [map_mul, map_one, map_natCast] at h1
  have hp1 := inv_mul_p hp hk
  have hsub : (k : ZMod p) * (f (k : ZMod (p ^ 5))⁻¹ - (k : ZMod p)⁻¹) = 0 := by
    rw [mul_sub, h1, hp1, sub_self]
  have hmul := congrArg (fun z => (k : ZMod p)⁻¹ * z) hsub
  rw [mul_zero, ← mul_assoc, mul_comm (k : ZMod p)⁻¹ (k : ZMod p), hp1, one_mul] at hmul
  exact sub_eq_zero.mp hmul

private lemma Hp_eq_zero {p r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hr2 : r < p - 1) :
    Hp p r = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  have hgr : (g : ZMod p) ^ r ≠ 1 := by
    intro heq
    have hgu : g ^ r = 1 := Units.ext (by simpa using heq)
    have hd := orderOf_dvd_of_pow_eq_one hgu
    rw [hord] at hd
    exact absurd (Nat.le_of_dvd hr1 hd) (not_le_of_gt hr2)
  have hsum : Hp p r = ∑ x : (ZMod p)ˣ, ((x : ZMod p)⁻¹) ^ r := by
    unfold Hp
    refine sum_bij (fun k hk => Units.mk0 (k : ZMod p) (by
      rw [mem_Icc] at hk
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff k p).mp h0
      exact absurd (Nat.le_of_dvd hk.1 hd) (not_le_of_gt (by omega)))) ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro a ha b hb hab
      rw [mem_Icc] at ha hb
      have hcast : (a : ZMod p) = (b : ZMod p) := congrArg Units.val hab
      rw [ZMod.natCast_eq_natCast_iff] at hcast
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcast
      exact hcast
    · intro u _
      have hu0 : (u : ZMod p).val ≠ 0 := by
        intro h0
        apply u.ne_zero
        rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero]
      have hlt : (u : ZMod p).val < p := ZMod.val_lt _
      refine ⟨(u : ZMod p).val, mem_Icc.mpr ⟨Nat.pos_of_ne_zero hu0, by omega⟩, ?_⟩
      ext; simp
    · intro k _
      rfl
  have hmul : (g : ZMod p)⁻¹ ^ r * Hp p r = Hp p r := by
    rw [hsum, mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => ?_
    change (g : ZMod p)⁻¹ ^ r * ((x : ZMod p)⁻¹) ^ r = (((g * x : (ZMod p)ˣ) : ZMod p)⁻¹) ^ r
    rw [Units.val_mul, mul_inv_rev]
    ring
  have hsub : ((g : ZMod p)⁻¹ ^ r - 1) * Hp p r = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  rcases mul_eq_zero.mp hsub with h0 | h0
  · exfalso
    have hinv : ((g : ZMod p) ^ r)⁻¹ = (g : ZMod p)⁻¹ ^ r := by rw [inv_pow]
    rw [sub_eq_zero, ← hinv, inv_eq_one] at h0
    exact hgr h0
  · exact h0

private lemma p4_mul_H_eq_zero {p : ℕ} (hp : p.Prime) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < p - 1) :
    (p : ZMod (p ^ 5)) ^ 4 * H p r = 0 :=
  p4_mul_eq_zero_of_cast_eq_zero hp (by rw [cast_H hp, Hp_eq_zero hp hr1 hr2])

private lemma p3_mul_H3_eq_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 3 * H p 3 = 0 := by
  have hsub_inv : ∀ k ∈ Icc 1 (p - 1),
      (p : ZMod (p ^ 5)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ ^ 3 =
      (p : ZMod (p ^ 5)) ^ 3 * (-((k : ZMod (p ^ 5))⁻¹) ^ 3 - 3 * (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4) := by
    intro k hk
    have hkm : p - k ∈ Icc 1 (p - 1) := by rw [mem_Icc] at hk ⊢; omega
    have h1 := mul_inv_Icc (e := 5) hp hkm
    have h2 := mul_inv_Icc (e := 5) hp hk
    have hcast : ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)) := by
      rw [mem_Icc] at hk; rw [Nat.cast_sub (by omega)]
    have hp5 := p5_eq_zero p
    have h2a : (k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 = (k : ZMod (p ^ 5)) := by
      calc _ = (k : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) ^ 3 := by ring
        _ = (k : ZMod (p ^ 5)) := by rw [h2, one_pow, mul_one]
    have h2b : (k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4 = 1 := by
      calc _ = ((k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) ^ 4 := by ring
        _ = 1 := by rw [h2, one_pow]
    have hmain : (k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 *
        ((p : ZMod (p ^ 5)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ ^ 3) =
        (k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 *
        ((p : ZMod (p ^ 5)) ^ 3 * (-((k : ZMod (p ^ 5))⁻¹) ^ 3 - 3 * (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4)) := by
      calc (k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3 *
            ((p : ZMod (p ^ 5)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ ^ 3)
          = (k : ZMod (p ^ 5)) ^ 4 * (p : ZMod (p ^ 5)) ^ 3 *
            (((p - k : ℕ) : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 := by ring
        _ = (k : ZMod (p ^ 5)) ^ 4 * (p : ZMod (p ^ 5)) ^ 3 := by rw [h1, one_pow, mul_one]
        _ = (k : ZMod (p ^ 5)) ^ 4 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5))) ^ 3 *
            ((p : ZMod (p ^ 5)) ^ 3 * (-((k : ZMod (p ^ 5))⁻¹) ^ 3 - 3 * (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4)) := by
              rw [show (k : ZMod (p ^ 5)) ^ 4 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5))) ^ 3 *
                  ((p : ZMod (p ^ 5)) ^ 3 * (-((k : ZMod (p ^ 5))⁻¹) ^ 3 - 3 * (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4)) =
                  -((p : ZMod (p ^ 5)) ^ 3 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5))) ^ 3) * ((k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 3) -
                  (3 * (p : ZMod (p ^ 5)) ^ 4 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5))) ^ 3) * ((k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4) by ring]
              rw [h2a, h2b]
              linear_combination (6 * (k : ZMod (p ^ 5)) ^ 2 - 8 * (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5)) + 3 * (p : ZMod (p ^ 5)) ^ 2) * hp5
        _ = _ := by rw [hcast]
    have hmul_inv := congrArg (fun z => ((k : ZMod (p ^ 5))⁻¹) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ ^ 3 * z) hmain
    have hl1 : ((k : ZMod (p ^ 5))⁻¹) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ ^ 3 *
        ((k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) ^ 3) = 1 := by
      calc _ = ((k : ZMod (p ^ 5))⁻¹ * k) ^ 4 * (((p - k : ℕ) : ZMod (p ^ 5))⁻¹ * (p - k : ℕ)) ^ 3 := by ring
        _ = 1 := by rw [inv_mul_Icc hp hk, inv_mul_Icc hp hkm, one_pow, one_pow, mul_one]
    simpa only [← mul_assoc, hl1, one_mul] using hmul_inv
  have hsum : (p : ZMod (p ^ 5)) ^ 3 * H p 3 =
      -(p : ZMod (p ^ 5)) ^ 3 * H p 3 - 3 * ((p : ZMod (p ^ 5)) ^ 4 * H p 4) := by
    calc (p : ZMod (p ^ 5)) ^ 3 * H p 3
        = ∑ k ∈ Icc 1 (p - 1), (p : ZMod (p ^ 5)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ ^ 3 := by
            unfold H
            rw [mul_sum]
            exact (sum_Icc_sub p (fun k => (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 3)).symm
      _ = ∑ k ∈ Icc 1 (p - 1), (p : ZMod (p ^ 5)) ^ 3 * (-((k : ZMod (p ^ 5))⁻¹) ^ 3 -
            3 * (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 4) := sum_congr rfl hsub_inv
      _ = -(p : ZMod (p ^ 5)) ^ 3 * H p 3 - 3 * ((p : ZMod (p ^ 5)) ^ 4 * H p 4) := by
            unfold H
            simp only [mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
            ring
  rw [p4_mul_H_eq_zero hp (r := 4) (by decide) (by omega), mul_zero, sub_zero] at hsum
  have h2 : (2 : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) ^ 3 * H p 3) = 0 := by
    linear_combination hsum
  exact (unit_mul_eq_zero_iff hp (c := 2) (by decide) (by omega) _).mp h2

private lemma two_p_H1_eq_neg_p2_H2 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    2 * (p : ZMod (p ^ 5)) * H p 1 = -((p : ZMod (p ^ 5)) ^ 2 * H p 2) := by
  have hsub_inv : ∀ k ∈ Icc 1 (p - 1),
      (p : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ =
      (p : ZMod (p ^ 5)) * (-((k : ZMod (p ^ 5))⁻¹) - (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
        (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 - (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 4) := by
    intro k hk
    have hkm : p - k ∈ Icc 1 (p - 1) := by rw [mem_Icc] at hk ⊢; omega
    have h1 := mul_inv_Icc (e := 5) hp hkm
    have h2 := mul_inv_Icc (e := 5) hp hk
    have hcast : ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)) := by
      rw [mem_Icc] at hk; rw [Nat.cast_sub (by omega)]
    have hp5 := p5_eq_zero p
    have h2a : (k : ZMod (p ^ 5)) ^ 4 * (k : ZMod (p ^ 5))⁻¹ = (k : ZMod (p ^ 5)) ^ 3 := by
      calc _ = (k : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) := by ring
        _ = (k : ZMod (p ^ 5)) ^ 3 := by rw [h2, mul_one]
    have h2b : (k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 = (k : ZMod (p ^ 5)) ^ 2 := by
      calc _ = (k : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) ^ 2 := by ring
        _ = (k : ZMod (p ^ 5)) ^ 2 := by rw [h2, one_pow, mul_one]
    have h2c : (k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 = (k : ZMod (p ^ 5)) := by
      calc _ = (k : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) ^ 3 := by ring
        _ = (k : ZMod (p ^ 5)) := by rw [h2, one_pow, mul_one]
    have h2d : (k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4 = 1 := by
      calc _ = ((k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) ^ 4 := by ring
        _ = 1 := by rw [h2, one_pow]
    have hmain : (k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) *
        ((p : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) =
        (k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) *
        ((p : ZMod (p ^ 5)) * (-((k : ZMod (p ^ 5))⁻¹) - (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
          (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 - (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 4)) := by
      calc (k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5)) *
            ((p : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹)
          = (k : ZMod (p ^ 5)) ^ 4 * (p : ZMod (p ^ 5)) *
            (((p - k : ℕ) : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) := by ring
        _ = (k : ZMod (p ^ 5)) ^ 4 * (p : ZMod (p ^ 5)) := by rw [h1, mul_one]
        _ = (k : ZMod (p ^ 5)) ^ 4 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5))) *
            ((p : ZMod (p ^ 5)) * (-((k : ZMod (p ^ 5))⁻¹) - (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
              (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 - (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 4)) := by
              rw [show (k : ZMod (p ^ 5)) ^ 4 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5))) *
                  ((p : ZMod (p ^ 5)) * (-((k : ZMod (p ^ 5))⁻¹) - (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
                    (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 - (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 4)) =
                  -((p : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) * ((k : ZMod (p ^ 5)) ^ 4 * (k : ZMod (p ^ 5))⁻¹) -
                  ((p : ZMod (p ^ 5)) ^ 2 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) * ((k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 2) -
                  ((p : ZMod (p ^ 5)) ^ 3 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) * ((k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 3) -
                  ((p : ZMod (p ^ 5)) ^ 4 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) * ((k : ZMod (p ^ 5)) ^ 4 * ((k : ZMod (p ^ 5))⁻¹) ^ 4) by ring]
              rw [h2a, h2b, h2c, h2d]
              linear_combination hp5
        _ = _ := by rw [hcast]
    have hmul_inv := congrArg (fun z => ((k : ZMod (p ^ 5))⁻¹) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ * z) hmain
    have hl1 : ((k : ZMod (p ^ 5))⁻¹) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ *
        ((k : ZMod (p ^ 5)) ^ 4 * ((p - k : ℕ) : ZMod (p ^ 5))) = 1 := by
      calc _ = ((k : ZMod (p ^ 5))⁻¹ * k) ^ 4 * (((p - k : ℕ) : ZMod (p ^ 5))⁻¹ * (p - k : ℕ)) := by ring
        _ = 1 := by rw [inv_mul_Icc hp hk, inv_mul_Icc hp hkm, one_pow, mul_one]
    simpa only [← mul_assoc, hl1, one_mul] using hmul_inv
  have hsum : (p : ZMod (p ^ 5)) * H p 1 =
      -(p : ZMod (p ^ 5)) * H p 1 - (p : ZMod (p ^ 5)) ^ 2 * H p 2 -
        (p : ZMod (p ^ 5)) ^ 3 * H p 3 - (p : ZMod (p ^ 5)) ^ 4 * H p 4 := by
    calc (p : ZMod (p ^ 5)) * H p 1
        = ∑ k ∈ Icc 1 (p - 1), (p : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ := by
            unfold H
            simp only [pow_one, mul_sum]
            exact (sum_Icc_sub p (fun k => (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹)).symm
      _ = ∑ k ∈ Icc 1 (p - 1), (p : ZMod (p ^ 5)) * (-((k : ZMod (p ^ 5))⁻¹) -
            (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2 -
            (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 -
            (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 4) := sum_congr rfl hsub_inv
      _ = -(p : ZMod (p ^ 5)) * H p 1 - (p : ZMod (p ^ 5)) ^ 2 * H p 2 -
            (p : ZMod (p ^ 5)) ^ 3 * H p 3 - (p : ZMod (p ^ 5)) ^ 4 * H p 4 := by
            unfold H
            simp only [pow_one, mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
            ring
  rw [p3_mul_H3_eq_zero hp hp7, p4_mul_H_eq_zero hp (r := 4) (by decide) (by omega), sub_zero, sub_zero] at hsum
  linear_combination hsum

private lemma p3_mul_H1_eq_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 3 * H p 1 = 0 := by
  have h1 := congrArg (fun z => (p : ZMod (p ^ 5)) ^ 2 * z) (two_p_H1_eq_neg_p2_H2 hp hp7)
  have h2 : (2 : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) ^ 3 * H p 1) =
      -((p : ZMod (p ^ 5)) ^ 4 * H p 2) := by
    linear_combination h1
  rw [p4_mul_H_eq_zero hp (r := 2) (by decide) (by omega), neg_zero] at h2
  exact (unit_mul_eq_zero_iff hp (c := 2) (by decide) (by omega) _).mp h2


/-! ### Part 2: Weight-4 multiple harmonic sums vanish in ZMod p -/

private lemma unit_mul_p_eq_zero_iff {p : ℕ} (hp : p.Prime) {c : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (x : ZMod p) : (c : ZMod p) * x = 0 ↔ x = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hc0 : (c : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff c p).mp h
    exact absurd (Nat.le_of_dvd hc1 hd) (not_le_of_gt hcp)
  exact mul_eq_zero.trans ⟨fun h => h.resolve_left hc0, fun h => Or.inr h⟩

private lemma sum_Icc_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ Icc 1 n, ∑ j ∈ Icc 1 (k - 1), f k j =
    ∑ j ∈ Icc 1 n, ∑ k ∈ Icc (j + 1) n, f k j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hR : ∀ j ∈ Icc 1 n, Icc (j + 1) (n + 1) = insert (n + 1) (Icc (j + 1) n) := by
      intro j hj; rw [mem_Icc] at hj; ext x; simp only [mem_Icc, mem_insert]; omega
    have hlast : Icc (n + 1 + 1) (n + 1) = ∅ := by
      ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [hL, sum_insert (by simp), Nat.add_sub_cancel, ih]
    rw [sum_insert (by simp), hlast, sum_empty, zero_add]
    have hcon : ∑ j ∈ Icc 1 n, ∑ k ∈ Icc (j + 1) (n + 1), f k j =
        ∑ j ∈ Icc 1 n, (f (n + 1) j + ∑ k ∈ Icc (j + 1) n, f k j) :=
      sum_congr rfl fun j hj => by rw [hR j hj, sum_insert (by simp [mem_Icc])]
    rw [hcon, sum_add_distrib]

private lemma sum_Icc_rev {M : Type*} [AddCommMonoid M] (p : ℕ) (f : ℕ → ℕ → M) :
    ∑ k ∈ Icc 1 (p - 1), ∑ j ∈ Icc 1 (k - 1), f k j =
    ∑ k ∈ Icc 1 (p - 1), ∑ j ∈ Icc 1 (k - 1), f (p - j) (p - k) := by
  rw [sum_Icc_swap]
  rw [← sum_Icc_sub p (fun j => ∑ k ∈ Icc (j + 1) (p - 1), f k j)]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_Icc] at hj
  refine sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_Icc] at hk ⊢; omega
  · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
  · intro b hb; rw [mem_Icc] at hb; refine ⟨p - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk; rw [mem_Icc] at hk; simp [show p - (p - k) = k by omega]

private noncomputable def hSum (p n : ℕ) : ZMod p :=
  ∑ j ∈ Icc 1 n, (j : ZMod p)⁻¹

private noncomputable def S22p (p : ℕ) : ZMod p :=
  ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc 1 (k - 1), ((j : ZMod p)⁻¹) ^ 2

private noncomputable def S31p (p : ℕ) : ZMod p :=
  ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 3 * hSum p (k - 1)

private noncomputable def S13p (p : ℕ) : ZMod p :=
  ∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (k - 1), ((j : ZMod p)⁻¹) ^ 3

private noncomputable def Xp (p : ℕ) : ZMod p :=
  ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)

private noncomputable def Yp (p : ℕ) : ZMod p :=
  ∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (k - 1), ((j : ZMod p)⁻¹) ^ 2 * hSum p (j - 1)

private noncomputable def Zp (p : ℕ) : ZMod p :=
  ∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹ * ∑ i ∈ Icc 1 (j - 1), ((i : ZMod p)⁻¹) ^ 2

private noncomputable def S1111p (p : ℕ) : ZMod p :=
  ∑ m ∈ Icc 1 (p - 1), (m : ZMod p)⁻¹ * ∑ r ∈ Icc 1 (m - 1), (r : ZMod p)⁻¹ *
    ∑ j ∈ Icc 1 (r - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)

private lemma sub_inv_p {p k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 (p - 1)) :
    ((p - k : ℕ) : ZMod p)⁻¹ = -(k : ZMod p)⁻¹ := by
  have hkm : p - k ∈ Icc 1 (p - 1) := by rw [mem_Icc] at hk ⊢; omega
  have h1 := inv_mul_p hp hkm
  have h2 := inv_mul_p hp hk
  have hcast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
    rw [mem_Icc] at hk
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have hsub : ((p - k : ℕ) : ZMod p) * (((p - k : ℕ) : ZMod p)⁻¹ + (k : ZMod p)⁻¹) = 0 := by
    rw [mul_add, h1, hcast, neg_mul, h2, add_neg_cancel]
  have hmul := congrArg (fun z => ((p - k : ℕ) : ZMod p)⁻¹ * z) hsub
  rw [mul_zero, ← mul_assoc, mul_comm ((p - k : ℕ) : ZMod p)⁻¹ _, h1, one_mul] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

private lemma S22p_eq_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : S22p p = 0 := by
  have hprod : Hp p 2 * Hp p 2 = 2 * S22p p + Hp p 4 := by
    unfold Hp S22p
    rw [sum_mul]
    have hsplit : ∀ k ∈ Icc 1 (p - 1),
        ((k : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 2 =
        ((k : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc 1 (k - 1), ((j : ZMod p)⁻¹) ^ 2 +
        ((k : ZMod p)⁻¹) ^ 4 +
        ((k : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc (k + 1) (p - 1), ((j : ZMod p)⁻¹) ^ 2 := by
      intro k hk
      rw [mem_Icc] at hk
      have hdecomp : Icc 1 (p - 1) = Icc 1 (k - 1) ∪ ({k} ∪ Icc (k + 1) (p - 1)) := by
        ext j; simp only [mem_Icc, mem_union, mem_singleton]; omega
      rw [hdecomp, sum_union (by rw [disjoint_left]; simp [mem_Icc]; omega),
        sum_union (by rw [disjoint_left]; simp [mem_Icc]), sum_singleton, mul_add, mul_add]
      ring
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib]
    have hswap : ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc (k + 1) (p - 1), ((j : ZMod p)⁻¹) ^ 2 =
        ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc 1 (k - 1), ((j : ZMod p)⁻¹) ^ 2 := by
      simp_rw [mul_sum]
      rw [← sum_Icc_swap (p - 1) (fun j k => ((k : ZMod p)⁻¹) ^ 2 * ((j : ZMod p)⁻¹) ^ 2)]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_comm _ _
    rw [hswap]
    have h4 : ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 4 = Hp p 4 := rfl
    rw [h4]
    ring
  rw [Hp_eq_zero hp (by decide) (by omega), Hp_eq_zero hp (by decide) (by omega), zero_mul, add_zero] at hprod
  exact (unit_mul_p_eq_zero_iff hp (c := 2) (by decide) (by omega) _).mp (by simpa using hprod.symm)

private lemma S31p_eq_S13p {p : ℕ} (hp : p.Prime) : S31p p = S13p p := by
  unfold S31p S13p hSum
  simp_rw [mul_sum]
  rw [sum_Icc_rev p (fun k j => ((k : ZMod p)⁻¹) ^ 3 * (j : ZMod p)⁻¹)]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => ?_
  rw [mem_Icc] at hk hj
  rw [sub_inv_p hp (mem_Icc.mpr ⟨hj.1, by omega⟩), sub_inv_p hp (mem_Icc.mpr hk)]
  ring

private lemma S31p_eq_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : S31p p = 0 := by
  have hprod : Hp p 3 * Hp p 1 = S31p p + S13p p + Hp p 4 := by
    unfold Hp S31p S13p hSum
    rw [sum_mul]
    have hsplit : ∀ k ∈ Icc 1 (p - 1),
        ((k : ZMod p)⁻¹) ^ 3 * ∑ j ∈ Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 1 =
        ((k : ZMod p)⁻¹) ^ 3 * ∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹ +
        ((k : ZMod p)⁻¹) ^ 4 +
        ((k : ZMod p)⁻¹) ^ 3 * ∑ j ∈ Icc (k + 1) (p - 1), (j : ZMod p)⁻¹ := by
      intro k hk
      rw [mem_Icc] at hk
      have hdecomp : Icc 1 (p - 1) = Icc 1 (k - 1) ∪ ({k} ∪ Icc (k + 1) (p - 1)) := by
        ext j; simp only [mem_Icc, mem_union, mem_singleton]; omega
      rw [hdecomp, sum_union (by rw [disjoint_left]; simp [mem_Icc]; omega),
        sum_union (by rw [disjoint_left]; simp [mem_Icc]), sum_singleton, mul_add, mul_add]
      simp only [pow_one]; ring
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib]
    have hswap : ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 3 * ∑ j ∈ Icc (k + 1) (p - 1), (j : ZMod p)⁻¹ =
        ∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (k - 1), ((j : ZMod p)⁻¹) ^ 3 := by
      simp_rw [mul_sum]
      rw [sum_Icc_swap (p - 1) (fun k j => (k : ZMod p)⁻¹ * ((j : ZMod p)⁻¹) ^ 3)]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_comm _ _
    rw [hswap]
    have h4 : ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 4 = Hp p 4 := rfl
    rw [h4]
    ring
  rw [Hp_eq_zero hp (by decide) (by omega), Hp_eq_zero hp (by decide) (by omega),
    Hp_eq_zero hp (by decide) (by omega), zero_mul, add_zero, ← S31p_eq_S13p hp] at hprod
  have h2 : ((2 : ℕ) : ZMod p) * S31p p = 0 := by
    push_cast; linear_combination -hprod
  exact (unit_mul_p_eq_zero_iff hp (c := 2) (by decide) (by omega) _).mp (by simpa using h2)

private lemma Zp_eq_Xp {p : ℕ} (hp : p.Prime) : Zp p = Xp p := by
  unfold Zp Xp hSum
  simp_rw [mul_sum]
  -- Swap outer (k, j) -> (j, k) with j < k, then reverse j -> p-j and k -> p-k, then swap inner sums
  rw [sum_Icc_swap (p - 1) (fun k j => ∑ i ∈ Icc 1 (j - 1), (k : ZMod p)⁻¹ * ((j : ZMod p)⁻¹ * ((i : ZMod p)⁻¹) ^ 2))]
  -- Swap j and i via sum_Icc_swap after pulling k inside? Simpler:
  have h1 : ∑ j ∈ Icc 1 (p - 1), ∑ k ∈ Icc (j + 1) (p - 1), ∑ i ∈ Icc 1 (j - 1),
      (k : ZMod p)⁻¹ * ((j : ZMod p)⁻¹ * ((i : ZMod p)⁻¹) ^ 2) =
      ∑ i ∈ Icc 1 (p - 1), ∑ j ∈ Icc (i + 1) (p - 1), ∑ k ∈ Icc (j + 1) (p - 1),
      ((i : ZMod p)⁻¹) ^ 2 * ((j : ZMod p)⁻¹ * (k : ZMod p)⁻¹) := by
    rw [sum_congr rfl fun j _ => sum_comm]
    rw [sum_Icc_swap (p - 1) (fun j i => ∑ k ∈ Icc (j + 1) (p - 1), (k : ZMod p)⁻¹ * ((j : ZMod p)⁻¹ * ((i : ZMod p)⁻¹) ^ 2))]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [h1, ← sum_Icc_sub p (fun i => ∑ j ∈ Icc (i + 1) (p - 1), ∑ k ∈ Icc (j + 1) (p - 1),
    ((i : ZMod p)⁻¹) ^ 2 * ((j : ZMod p)⁻¹ * (k : ZMod p)⁻¹))]
  have h2 : ∑ i ∈ Icc 1 (p - 1), ∑ j ∈ Icc (p - i + 1) (p - 1), ∑ k ∈ Icc (j + 1) (p - 1),
      (((p - i : ℕ) : ZMod p)⁻¹) ^ 2 * (((j : ZMod p)⁻¹) * (k : ZMod p)⁻¹) =
      ∑ i ∈ Icc 1 (p - 1), ∑ j ∈ Icc 1 (i - 1), ∑ k ∈ Icc 1 (j - 1),
      ((i : ZMod p)⁻¹) ^ 2 * ((j : ZMod p)⁻¹ * (k : ZMod p)⁻¹) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_Icc] at hi
    rw [sub_inv_p hp (mem_Icc.mpr hi)]
    -- Reverse j in Icc (p - i + 1) (p - 1) -> Icc 1 (i - 1) via j ↦ p - j
    refine sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Icc] at hj ⊢; omega
    · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
    · intro b hb; rw [mem_Icc] at hb; refine ⟨p - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [mem_Icc] at hj
      refine sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Icc] at hk ⊢; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro b hb; rw [mem_Icc] at hb; refine ⟨p - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [mem_Icc] at hk
        rw [sub_inv_p hp (mem_Icc.mpr ⟨by omega, by omega⟩), sub_inv_p hp (mem_Icc.mpr ⟨by omega, by omega⟩)]
        ring
  exact h2

private lemma Xp_add_Yp_add_Zp {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    Xp p + Yp p + Zp p = 0 := by
  -- Expand Hp p 1 * Hp p 1 * Hp p 2 = 0!
  -- First, Hp p 1 * Hp p 1 = 2 * ∑_{j} j⁻¹ * hSum (j - 1) + Hp p 2
  have h11 : ∑ j ∈ Icc 1 (p - 1), (j : ZMod p)⁻¹ * hSum p (j - 1) = 0 := by
    have hprod : Hp p 1 * Hp p 1 = 2 * (∑ j ∈ Icc 1 (p - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)) + Hp p 2 := by
      unfold Hp hSum
      rw [sum_mul]
      have hsplit : ∀ k ∈ Icc 1 (p - 1),
          ((k : ZMod p)⁻¹) ^ 1 * ∑ j ∈ Icc 1 (p - 1), ((j : ZMod p)⁻¹) ^ 1 =
          (k : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹ +
          ((k : ZMod p)⁻¹) ^ 2 +
          (k : ZMod p)⁻¹ * ∑ j ∈ Icc (k + 1) (p - 1), (j : ZMod p)⁻¹ := by
        intro k hk; rw [mem_Icc] at hk
        have hdecomp : Icc 1 (p - 1) = Icc 1 (k - 1) ∪ ({k} ∪ Icc (k + 1) (p - 1)) := by
          ext j; simp only [mem_Icc, mem_union, mem_singleton]; omega
        rw [hdecomp, sum_union (by rw [disjoint_left]; simp [mem_Icc]; omega),
          sum_union (by rw [disjoint_left]; simp [mem_Icc]), sum_singleton, mul_add, mul_add]
        simp only [pow_one]; ring
      rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib]
      have hswap : ∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹ * ∑ j ∈ Icc (k + 1) (p - 1), (j : ZMod p)⁻¹ =
          ∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹ := by
        simp_rw [mul_sum]
        rw [← sum_Icc_swap (p - 1) (fun j k => (k : ZMod p)⁻¹ * (j : ZMod p)⁻¹)]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => mul_comm _ _
      rw [hswap]
      have h2 : ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 = Hp p 2 := rfl
      rw [h2]; ring
    rw [Hp_eq_zero hp (by decide) (by omega), Hp_eq_zero hp (by decide) (by omega), zero_mul, add_zero] at hprod
    exact (unit_mul_p_eq_zero_iff hp (c := 2) (by decide) (by omega) _).mp (by simpa using hprod.symm)
  -- Now multiply (∑_{j} j⁻¹ * hSum (j - 1)) by Hp p 2 = 0!
  -- Each term j⁻¹ * i⁻¹ (i < j) * k⁻¹^2 splits into: k > j (gives Xp), k = j (S31p), i < k < j (Yp), k = i (S13p), k < i (Zp)!
  have hprod : (∑ j ∈ Icc 1 (p - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)) * Hp p 2 =
      Xp p + Yp p + Zp p + S31p p + S13p p := by
    unfold Hp hSum Xp Yp Zp
    rw [sum_mul, sum_congr rfl fun j _ => by rw [mul_assoc, sum_mul, mul_sum]]
    have hsplit : ∀ j ∈ Icc 1 (p - 1), ∀ i ∈ Icc 1 (j - 1),
        (j : ZMod p)⁻¹ * (i : ZMod p)⁻¹ * ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 =
        (∑ k ∈ Icc (j + 1) (p - 1), ((k : ZMod p)⁻¹) ^ 2 * ((j : ZMod p)⁻¹ * (i : ZMod p)⁻¹)) +
        ((j : ZMod p)⁻¹) ^ 3 * (i : ZMod p)⁻¹ +
        (∑ k ∈ Icc (i + 1) (j - 1), (j : ZMod p)⁻¹ * (((k : ZMod p)⁻¹) ^ 2 * (i : ZMod p)⁻¹)) +
        (j : ZMod p)⁻¹ * ((i : ZMod p)⁻¹) ^ 3 +
        (∑ k ∈ Icc 1 (i - 1), (j : ZMod p)⁻¹ * ((i : ZMod p)⁻¹ * ((k : ZMod p)⁻¹) ^ 2)) := by
      intro j hj i hi
      rw [mem_Icc] at hj hi
      have hdecomp : Icc 1 (p - 1) = Icc 1 (i - 1) ∪ ({i} ∪ (Icc (i + 1) (j - 1) ∪ ({j} ∪ Icc (j + 1) (p - 1)))) := by
        ext k; simp only [mem_Icc, mem_union, mem_singleton]; omega
      rw [hdecomp, sum_union (by rw [disjoint_left]; simp [mem_Icc]; omega),
        sum_union (by rw [disjoint_left]; simp [mem_Icc]; omega),
        sum_union (by rw [disjoint_left]; simp [mem_Icc]; omega),
        sum_union (by rw [disjoint_left]; simp [mem_Icc]), sum_singleton, sum_singleton]
      simp only [mul_add, mul_sum]
      have s1 : ∑ k ∈ Icc (j + 1) (p - 1), (j : ZMod p)⁻¹ * (i : ZMod p)⁻¹ * ((k : ZMod p)⁻¹) ^ 2 =
          ∑ k ∈ Icc (j + 1) (p - 1), ((k : ZMod p)⁻¹) ^ 2 * ((j : ZMod p)⁻¹ * (i : ZMod p)⁻¹) :=
        sum_congr rfl fun k _ => by ring
      have s2 : ∑ k ∈ Icc (i + 1) (j - 1), (j : ZMod p)⁻¹ * (i : ZMod p)⁻¹ * ((k : ZMod p)⁻¹) ^ 2 =
          ∑ k ∈ Icc (i + 1) (j - 1), (j : ZMod p)⁻¹ * (((k : ZMod p)⁻¹) ^ 2 * (i : ZMod p)⁻¹) :=
        sum_congr rfl fun k _ => by ring
      have s3 : ∑ k ∈ Icc 1 (i - 1), (j : ZMod p)⁻¹ * (i : ZMod p)⁻¹ * ((k : ZMod p)⁻¹) ^ 2 =
          ∑ k ∈ Icc 1 (i - 1), (j : ZMod p)⁻¹ * ((i : ZMod p)⁻¹ * ((k : ZMod p)⁻¹) ^ 2) :=
        sum_congr rfl fun k _ => by ring
      rw [s1, s2, s3]; ring
    have hsum1 : ∑ j ∈ Icc 1 (p - 1), ∑ i ∈ Icc 1 (j - 1),
        (j : ZMod p)⁻¹ * (i : ZMod p)⁻¹ * ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 =
        (∑ j ∈ Icc 1 (p - 1), ∑ i ∈ Icc 1 (j - 1), ∑ k ∈ Icc (j + 1) (p - 1), ((k : ZMod p)⁻¹) ^ 2 * ((j : ZMod p)⁻¹ * (i : ZMod p)⁻¹)) +
        (∑ j ∈ Icc 1 (p - 1), ∑ i ∈ Icc 1 (j - 1), ((j : ZMod p)⁻¹) ^ 3 * (i : ZMod p)⁻¹) +
        (∑ j ∈ Icc 1 (p - 1), ∑ i ∈ Icc 1 (j - 1), ∑ k ∈ Icc (i + 1) (j - 1), (j : ZMod p)⁻¹ * (((k : ZMod p)⁻¹) ^ 2 * (i : ZMod p)⁻¹)) +
        (∑ j ∈ Icc 1 (p - 1), ∑ i ∈ Icc 1 (j - 1), (j : ZMod p)⁻¹ * ((i : ZMod p)⁻¹) ^ 3) +
        (∑ j ∈ Icc 1 (p - 1), ∑ i ∈ Icc 1 (j - 1), ∑ k ∈ Icc 1 (i - 1), (j : ZMod p)⁻¹ * ((i : ZMod p)⁻¹ * ((k : ZMod p)⁻¹) ^ 2)) := by
      rw [sum_congr rfl fun j hj => sum_congr rfl fun i hi => hsplit j hj i hi]
      simp only [sum_add_distrib]
    simp_rw [← mul_assoc]
    rw [hsum1]
    have tX : ∑ j ∈ Icc 1 (p - 1), ∑ i ∈ Icc 1 (j - 1), ∑ k ∈ Icc (j + 1) (p - 1), ((k : ZMod p)⁻¹) ^ 2 * ((j : ZMod p)⁻¹ * (i : ZMod p)⁻¹) =
        ∑ k ∈ Icc 1 (p - 1), ∑ j ∈ Icc 1 (k - 1), ∑ i ∈ Icc 1 (j - 1), ((k : ZMod p)⁻¹) ^ 2 * ((j : ZMod p)⁻¹ * (i : ZMod p)⁻¹) := by
      rw [sum_congr rfl fun j _ => sum_comm]
      exact (sum_Icc_swap (p - 1) (fun k j => ∑ i ∈ Icc 1 (j - 1), ((k : ZMod p)⁻¹) ^ 2 * ((j : ZMod p)⁻¹ * (i : ZMod p)⁻¹))).symm
    have tY : ∑ j ∈ Icc 1 (p - 1), ∑ i ∈ Icc 1 (j - 1), ∑ k ∈ Icc (i + 1) (j - 1), (j : ZMod p)⁻¹ * (((k : ZMod p)⁻¹) ^ 2 * (i : ZMod p)⁻¹) =
        ∑ j ∈ Icc 1 (p - 1), ∑ k ∈ Icc 1 (j - 1), ∑ i ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹ * (((k : ZMod p)⁻¹) ^ 2 * (i : ZMod p)⁻¹) := by
      refine sum_congr rfl fun j _ => ?_
      exact (sum_Icc_swap (j - 1) (fun k i => (j : ZMod p)⁻¹ * (((k : ZMod p)⁻¹) ^ 2 * (i : ZMod p)⁻¹))).symm
    rw [tX, tY]
    unfold S31p S13p hSum; simp_rw [mul_sum]
    ring
  rw [h11, zero_mul, S31p_eq_zero hp hp7, ← S31p_eq_S13p hp, S31p_eq_zero hp hp7, add_zero, add_zero] at hprod
  exact hprod.symm

/-! ### Binomial star-sum duality in ZMod p for S1111p = 0 and Xp + Yp = 0 -/

private lemma nat_choose_mul_eq (n m : ℕ) : (m + 1) * (n + 1).choose (m + 1) = (n + 1) * n.choose m := by
  by_cases h : m ≤ n
  · rw [Nat.choose_succ_succ, mul_add, mul_comm (m + 1) (n.choose (m + 1)),
      Nat.choose_succ_right_eq n m, mul_comm (n.choose m) (n - m), ← add_mul,
      show (m + 1) + (n - m) = n + 1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega), mul_zero, mul_zero]

private noncomputable def Ep (p r n : ℕ) : ZMod p :=
  ∑ k ∈ Icc 1 n, (n.choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ r

private noncomputable def starp (p : ℕ) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | r + 1, n => ∑ m ∈ Icc 1 n, (m : ZMod p)⁻¹ * starp p r m

private lemma Ep_zero {p n : ℕ} (hn : 1 ≤ n) : Ep p 0 n = 1 := by
  unfold Ep
  have h0 : (0 : ZMod p) ^ n = 0 := zero_pow (by omega)
  have hbin : ((-1 : ZMod p) + 1) ^ n = ∑ k ∈ range (n + 1), (n.choose k : ZMod p) * (-1 : ZMod p) ^ k := by
    rw [add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm]
  have hdecomp : range (n + 1) = insert 0 (Icc 1 n) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [neg_add_cancel, h0, hdecomp, sum_insert (by simp)] at hbin
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hbin
  have hneg : ∑ k ∈ Icc 1 n, (n.choose k : ZMod p) * (-1 : ZMod p) ^ k =
      -∑ k ∈ Icc 1 n, (n.choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]
    ring
  rw [hneg] at hbin
  simp only [pow_zero, mul_one]
  linear_combination hbin

private lemma choose_mul_inv_p {p n k : ℕ} (hp : p.Prime) (hn : n + 1 ≤ p - 1) (hk : k ∈ Icc 1 (n + 1)) :
    (n.choose (k - 1) : ZMod p) * (k : ZMod p)⁻¹ =
      ((n + 1 : ℕ) : ZMod p)⁻¹ * ((n + 1).choose k : ZMod p) := by
  rw [mem_Icc] at hk
  have hkIcc : k ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨hk.1, by omega⟩
  have hnIcc : n + 1 ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨by omega, hn⟩
  have hid : k * (n + 1).choose k = (n + 1) * n.choose (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one]
    exact nat_choose_mul_eq n m
  have hidZ : (k : ZMod p) * ((n + 1).choose k : ZMod p) = ((n + 1 : ℕ) : ZMod p) * (n.choose (k - 1) : ZMod p) := by
    rw [← Nat.cast_mul, hid, Nat.cast_mul]
  have ik := inv_mul_p hp hkIcc
  have in1 := inv_mul_p hp hnIcc
  linear_combination -((n + 1 : ℕ) : ZMod p)⁻¹ * (k : ZMod p)⁻¹ * hidZ +
    ((n + 1 : ℕ) : ZMod p)⁻¹ * ((n + 1).choose k : ZMod p) * ik -
    (n.choose (k - 1) : ZMod p) * (k : ZMod p)⁻¹ * in1

private lemma Ep_step {p r n : ℕ} (hp : p.Prime) (hn : n + 1 ≤ p - 1) :
    Ep p (r + 1) (n + 1) - Ep p (r + 1) n = ((n + 1 : ℕ) : ZMod p)⁻¹ * Ep p r (n + 1) := by
  unfold Ep
  have hdecomp : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have h1 : ∑ k ∈ Icc 1 (n + 1), ((n + 1).choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) =
      ∑ k ∈ Icc 1 n, (n.choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) +
      ∑ k ∈ Icc 1 (n + 1), (n.choose (k - 1) : ZMod p) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) := by
    rw [hdecomp, sum_insert (by simp [mem_Icc]), sum_insert (by simp [mem_Icc])]
    have hsplit : ∑ k ∈ Icc 1 n, ((n + 1).choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) =
        ∑ k ∈ Icc 1 n, (n.choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) +
        ∑ k ∈ Icc 1 n, (n.choose (k - 1) : ZMod p) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hsplit]
    simp only [Nat.choose_self, Nat.add_sub_cancel, Nat.cast_one]
    ring
  rw [h1, add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc := choose_mul_inv_p hp hn hk
  calc (n.choose (k - 1) : ZMod p) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1)
      = ((n.choose (k - 1) : ZMod p) * (k : ZMod p)⁻¹) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ r := by
        rw [pow_succ]; ring
    _ = (((n + 1 : ℕ) : ZMod p)⁻¹ * ((n + 1).choose k : ZMod p)) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ r := by
        rw [hc]
    _ = ((n + 1 : ℕ) : ZMod p)⁻¹ * (((n + 1).choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * ((k : ZMod p)⁻¹) ^ r) := by
        ring

private lemma Ep_eq_starp {p r n : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hn : n ≤ p - 1) :
    Ep p r n = starp p r n := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r
    · induction n with
      | zero => simp [Ep, starp]
      | succ n ihn =>
        have hstep := Ep_step (r := 0) hp hn
        rw [Ep_zero (by omega), ihn (by omega)] at hstep
        have hdecomp : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [show starp p (0 + 1) (n + 1) = ∑ m ∈ Icc 1 (n + 1), (m : ZMod p)⁻¹ * starp p 0 m from rfl]
        rw [hdecomp, sum_insert (by simp [mem_Icc])]
        rw [show starp p (0 + 1) n = ∑ m ∈ Icc 1 n, (m : ZMod p)⁻¹ * starp p 0 m from rfl] at hstep
        simp only [starp, mul_one] at hstep ⊢
        linear_combination hstep
    · induction n with
      | zero => simp [Ep, starp]
      | succ n ihn =>
        have hstep := Ep_step (r := r + 1) hp hn
        rw [ih (by omega) hn, ihn (by omega)] at hstep
        have hdecomp : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [show starp p (r + 1 + 1) (n + 1) = ∑ m ∈ Icc 1 (n + 1), (m : ZMod p)⁻¹ * starp p (r + 1) m from rfl]
        rw [hdecomp, sum_insert (by simp [mem_Icc])]
        rw [show starp p (r + 1 + 1) n = ∑ m ∈ Icc 1 n, (m : ZMod p)⁻¹ * starp p (r + 1) m from rfl] at hstep
        linear_combination hstep

private lemma choose_p_sub_one {p k : ℕ} (hp : p.Prime) (hk : k ≤ p - 1) :
    ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnat : (k + 1) * (p - 1).choose (k + 1) = (p - 1 - k) * (p - 1).choose k := by
      rw [mul_comm (k + 1), Nat.choose_succ_right_eq (p - 1) k, mul_comm]
    have hid' : ((k + 1 : ℕ) : ZMod p) * ((p - 1).choose (k + 1) : ZMod p) =
        ((p - 1 - k : ℕ) : ZMod p) * ((p - 1).choose k : ZMod p) := by
      rw [← Nat.cast_mul, hnat, Nat.cast_mul]
    rw [ih (by omega)] at hid'
    have hcast : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      have := hp.two_le
      rw [show p - 1 - k = p - (k + 1) by omega, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hcast] at hid'
    have hsub : ((k + 1 : ℕ) : ZMod p) * (((p - 1).choose (k + 1) : ZMod p) - (-1 : ZMod p) ^ (k + 1)) = 0 := by
      rw [mul_sub, hid', pow_succ]; ring
    exact sub_eq_zero.mp ((unit_mul_p_eq_zero_iff hp (by omega) (by omega) _).mp hsub)

private lemma peel_Icc {M : Type*} [AddCommMonoid M] (r : ℕ) (hr : 1 ≤ r) (f : ℕ → M) :
    ∑ j ∈ Icc 1 r, f j = ∑ j ∈ Icc 1 (r - 1), f j + f r := by
  have hdec : Icc 1 r = insert r (Icc 1 (r - 1)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hdec, sum_insert (by simp [mem_Icc]; omega), add_comm]

private lemma starp_two {p n : ℕ} :
    starp p 2 n = ∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * hSum p (r - 1) + ∑ r ∈ Icc 1 n, ((r : ZMod p)⁻¹) ^ 2 := by
  show ∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * starp p 1 r = _
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_Icc] at hr
  have h1 : starp p 1 r = hSum p r := by simp [starp, hSum]
  rw [h1, show hSum p r = hSum p (r - 1) + (r : ZMod p)⁻¹ from peel_Icc r hr.1 _, mul_add]
  ring

private lemma starp_three {p n : ℕ} :
    starp p 3 n =
      (∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)) +
      (∑ r ∈ Icc 1 n, ((r : ZMod p)⁻¹) ^ 2 * hSum p (r - 1)) +
      (∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), ((j : ZMod p)⁻¹) ^ 2) +
      (∑ r ∈ Icc 1 n, ((r : ZMod p)⁻¹) ^ 3) := by
  show ∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * starp p 2 r = _
  simp_rw [starp_two, mul_add, sum_add_distrib]
  have ha : ∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹ * hSum p (j - 1) =
      ∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), (j : ZMod p)⁻¹ * hSum p (j - 1) +
      ∑ r ∈ Icc 1 n, ((r : ZMod p)⁻¹) ^ 2 * hSum p (r - 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_Icc] at hr
    rw [peel_Icc r hr.1 (fun j => (j : ZMod p)⁻¹ * hSum p (j - 1)), mul_add]
    ring
  have hb : ∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 r, ((j : ZMod p)⁻¹) ^ 2 =
      ∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), ((j : ZMod p)⁻¹) ^ 2 +
      ∑ r ∈ Icc 1 n, ((r : ZMod p)⁻¹) ^ 3 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [mem_Icc] at hr
    rw [peel_Icc r hr.1 (fun j => ((j : ZMod p)⁻¹) ^ 2), mul_add]
    ring
  rw [ha, hb]
  abel

private lemma starp_four {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    starp p 4 (p - 1) = S1111p p := by
  have h4 : starp p 4 (p - 1) = S1111p p + Xp p + Yp p + S31p p + Zp p + S13p p + S22p p + Hp p 4 := by
    show ∑ m ∈ Icc 1 (p - 1), (m : ZMod p)⁻¹ * starp p 3 m = _
    simp_rw [starp_three, mul_add, sum_add_distrib]
    have c1 : ∑ m ∈ Icc 1 (p - 1), (m : ZMod p)⁻¹ * ∑ r ∈ Icc 1 m, (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), (j : ZMod p)⁻¹ * hSum p (j - 1) =
        S1111p p + Xp p := by
      unfold S1111p Xp
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m hm => ?_
      rw [mem_Icc] at hm
      rw [peel_Icc m hm.1 (fun r => (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)), mul_add]
      ring
    have c2 : ∑ m ∈ Icc 1 (p - 1), (m : ZMod p)⁻¹ * ∑ r ∈ Icc 1 m, ((r : ZMod p)⁻¹) ^ 2 * hSum p (r - 1) =
        Yp p + S31p p := by
      unfold Yp S31p
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m hm => ?_
      rw [mem_Icc] at hm
      rw [peel_Icc m hm.1 (fun r => ((r : ZMod p)⁻¹) ^ 2 * hSum p (r - 1)), mul_add]
      ring
    have c3 : ∑ m ∈ Icc 1 (p - 1), (m : ZMod p)⁻¹ * ∑ r ∈ Icc 1 m, (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), ((j : ZMod p)⁻¹) ^ 2 =
        Zp p + S22p p := by
      unfold Zp S22p
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m hm => ?_
      rw [mem_Icc] at hm
      rw [peel_Icc m hm.1 (fun r => (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), ((j : ZMod p)⁻¹) ^ 2), mul_add]
      ring
    have c4 : ∑ m ∈ Icc 1 (p - 1), (m : ZMod p)⁻¹ * ∑ r ∈ Icc 1 m, ((r : ZMod p)⁻¹) ^ 3 =
        S13p p + Hp p 4 := by
      unfold S13p Hp
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m hm => ?_
      rw [mem_Icc] at hm
      rw [peel_Icc m hm.1 (fun r => ((r : ZMod p)⁻¹) ^ 3), mul_add]
      ring
    rw [c1, c2, c3, c4]
    abel
  rw [h4]
  have hxyz := Xp_add_Yp_add_Zp hp hp7
  have hs31 := S31p_eq_zero hp hp7
  have hs13 : S13p p = 0 := by rw [← S31p_eq_S13p hp, hs31]
  have hs22 := S22p_eq_zero hp hp7
  have hh4 := Hp_eq_zero hp (r := 4) (by decide) (by omega)
  linear_combination hxyz + hs31 + hs13 + hs22 + hh4

private lemma S1111p_eq_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : S1111p p = 0 := by
  have hE : Ep p 4 (p - 1) = -Hp p 4 := by
    unfold Ep Hp
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    rw [choose_p_sub_one hp hk.2]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one]
    rw [pow_succ, mul_comm ((-1 : ZMod p) ^ m) (-1), mul_assoc (-1 : ZMod p),
      ← mul_pow, show (-1 : ZMod p) * -1 = 1 by ring, one_pow, mul_one]; ring
  rw [Ep_eq_starp hp (by decide) le_rfl, starp_four hp hp7] at hE
  rw [hE, Hp_eq_zero hp (r := 4) (by decide) (by omega), neg_zero]

private noncomputable def Fp (p r n : ℕ) : ZMod p :=
  ∑ k ∈ Icc 1 n, (n.choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ r

private lemma Fp_zero {p n : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n) (hn : n ≤ p - 1) :
    Fp p 0 n = -hSum p (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp [Fp, hSum]
    · have hstep : Fp p 0 (n + 2) - Fp p 0 (n + 1) = -((n + 1 : ℕ) : ZMod p)⁻¹ := by
        unfold Fp
        simp only [pow_zero, mul_one]
        have hdecomp : Icc 1 (n + 2) = insert (n + 2) (Icc 1 (n + 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have h1 : ∑ k ∈ Icc 1 (n + 2), ((n + 2).choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) =
            ∑ k ∈ Icc 1 (n + 1), ((n + 1).choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) +
            ∑ k ∈ Icc 1 (n + 2), ((n + 1).choose (k - 1) : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) := by
          rw [hdecomp, sum_insert (by simp [mem_Icc]), sum_insert (by simp [mem_Icc])]
          have hs : ∑ k ∈ Icc 1 (n + 1), ((n + 2).choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) =
              ∑ k ∈ Icc 1 (n + 1), ((n + 1).choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) +
              ∑ k ∈ Icc 1 (n + 1), ((n + 1).choose (k - 1) : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun k hk => ?_
            rw [mem_Icc] at hk
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]; ring
          rw [hs]
          simp only [Nat.choose_self, Nat.cast_one, show n + 2 - 1 = n + 1 by omega]
          ring
        rw [h1, add_sub_cancel_left]
        have hre : ∑ k ∈ Icc 1 (n + 2), ((n + 1).choose (k - 1) : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) =
            ∑ j ∈ range (n + 2), ((n + 1).choose j : ZMod p) * (-1 : ZMod p) ^ j * hSum p j := by
          refine sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
          · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
          · intro j hj; rw [mem_range] at hj; exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
          · intro _ _; rfl
        rw [hre]
        have hr0 : range (n + 2) = insert 0 (Icc 1 (n + 1)) := by
          ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hr0, sum_insert (by simp)]
        have hz : ((n + 1).choose 0 : ZMod p) * (-1 : ZMod p) ^ 0 * hSum p 0 = 0 := by simp [hSum]
        rw [hz, zero_add]
        have hsplit : ∑ j ∈ Icc 1 (n + 1), ((n + 1).choose j : ZMod p) * (-1 : ZMod p) ^ j * hSum p j =
            -(∑ j ∈ Icc 1 (n + 1), ((n + 1).choose j : ZMod p) * (-1 : ZMod p) ^ (j - 1) * hSum p (j - 1)) -
            ∑ j ∈ Icc 1 (n + 1), ((n + 1).choose j : ZMod p) * (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ := by
          rw [sub_eq_add_neg, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun j hj => ?_
          rw [mem_Icc] at hj
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          rw [Nat.succ_sub_one, pow_succ]; unfold hSum
          rw [peel_Icc (m + 1) (by omega) (fun i => (i : ZMod p)⁻¹)]
          simp only [Nat.succ_sub_one]; ring
        rw [hsplit]
        have hFp1 : ∑ j ∈ Icc 1 (n + 1), ((n + 1).choose j : ZMod p) * (-1 : ZMod p) ^ (j - 1) * hSum p (j - 1) =
            Fp p 0 (n + 1) := by unfold Fp; simp
        have hEp1 : ∑ j ∈ Icc 1 (n + 1), ((n + 1).choose j : ZMod p) * (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ =
            Ep p 1 (n + 1) := by unfold Ep; simp
        rw [hFp1, hEp1, ih (by omega) (by omega), Ep_eq_starp hp (by decide) (by omega)]
        have hst1 : starp p 1 (n + 1) = hSum p (n + 1) := by simp [starp, hSum]
        rw [hst1, show hSum p (n + 1) = hSum p n + ((n + 1 : ℕ) : ZMod p)⁻¹ from peel_Icc (n + 1) (by omega) _]
        simp only [Nat.add_sub_cancel]
        ring
      rw [ih (by omega) (by omega)] at hstep
      rw [show n + 2 - 1 = n + 1 by omega, show hSum p (n + 1) = hSum p n + ((n + 1 : ℕ) : ZMod p)⁻¹ from
        peel_Icc (n + 1) (by omega) _]
      simp only [Nat.add_sub_cancel] at hstep
      linear_combination hstep

private lemma Fp_step {p r n : ℕ} (hp : p.Prime) (hn : n + 1 ≤ p - 1) :
    Fp p (r + 1) (n + 1) - Fp p (r + 1) n = ((n + 1 : ℕ) : ZMod p)⁻¹ * Fp p r (n + 1) := by
  unfold Fp
  have hdecomp : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have h1 : ∑ k ∈ Icc 1 (n + 1), ((n + 1).choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) =
      ∑ k ∈ Icc 1 n, (n.choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) +
      ∑ k ∈ Icc 1 (n + 1), (n.choose (k - 1) : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) := by
    rw [hdecomp, sum_insert (by simp [mem_Icc]), sum_insert (by simp [mem_Icc])]
    have hs : ∑ k ∈ Icc 1 n, ((n + 1).choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) =
        ∑ k ∈ Icc 1 n, (n.choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) +
        ∑ k ∈ Icc 1 n, (n.choose (k - 1) : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hs]; simp only [Nat.choose_self, Nat.add_sub_cancel, Nat.cast_one]; ring
  rw [h1, add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc := choose_mul_inv_p hp hn hk
  calc (n.choose (k - 1) : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ (r + 1)
      = ((n.choose (k - 1) : ZMod p) * (k : ZMod p)⁻¹) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ r := by
        rw [pow_succ]; ring
    _ = (((n + 1 : ℕ) : ZMod p)⁻¹ * ((n + 1).choose k : ZMod p)) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ r := by
        rw [hc]
    _ = ((n + 1 : ℕ) : ZMod p)⁻¹ * (((n + 1).choose k : ZMod p) * (-1 : ZMod p) ^ (k - 1) * hSum p (k - 1) * ((k : ZMod p)⁻¹) ^ r) := by
        ring

private lemma Fp_three_eq {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    Fp p 3 (p - 1) = -(S1111p p + Xp p + Yp p + S31p p) := by
  have hF1 : ∀ n, n ≤ p - 1 → Fp p 1 n = -∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * hSum p (r - 1) := by
    intro n hn
    induction n with
    | zero => simp [Fp]
    | succ n ih =>
      have hstep := Fp_step (r := 0) hp hn
      rw [Fp_zero hp (by omega) hn, ih (by omega)] at hstep
      rw [peel_Icc (n + 1) (by omega) (fun r => (r : ZMod p)⁻¹ * hSum p (r - 1))]
      simp only [Nat.add_sub_cancel] at hstep ⊢
      linear_combination hstep
  have hF2 : ∀ n, n ≤ p - 1 →
      Fp p 2 n = -(∑ r ∈ Icc 1 n, (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), (j : ZMod p)⁻¹ * hSum p (j - 1) +
        ∑ r ∈ Icc 1 n, ((r : ZMod p)⁻¹) ^ 2 * hSum p (r - 1)) := by
    intro n hn
    induction n with
    | zero => simp [Fp]
    | succ n ih =>
      have hstep := Fp_step (r := 1) hp hn
      rw [hF1 (n + 1) hn, ih (by omega)] at hstep
      rw [peel_Icc (n + 1) (by omega) (fun r => (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)),
        peel_Icc (n + 1) (by omega) (fun r => ((r : ZMod p)⁻¹) ^ 2 * hSum p (r - 1))]
      have hp1 := peel_Icc (n + 1) (by omega) (fun r => (r : ZMod p)⁻¹ * hSum p (r - 1))
      rw [hp1] at hstep
      simp only [Nat.add_sub_cancel] at hstep ⊢
      linear_combination hstep
  have hF3 : ∀ n, n ≤ p - 1 →
      Fp p 3 n = -(
        (∑ m ∈ Icc 1 n, (m : ZMod p)⁻¹ * ∑ r ∈ Icc 1 (m - 1), (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)) +
        (∑ m ∈ Icc 1 n, ((m : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc 1 (m - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)) +
        (∑ m ∈ Icc 1 n, (m : ZMod p)⁻¹ * ∑ r ∈ Icc 1 (m - 1), ((r : ZMod p)⁻¹) ^ 2 * hSum p (r - 1)) +
        (∑ m ∈ Icc 1 n, ((m : ZMod p)⁻¹) ^ 3 * hSum p (m - 1))) := by
    intro n hn
    induction n with
    | zero => simp [Fp]
    | succ n ih =>
      have hstep := Fp_step (r := 2) hp hn
      rw [hF2 (n + 1) hn, ih (by omega)] at hstep
      rw [peel_Icc (n + 1) (by omega) (fun m => (m : ZMod p)⁻¹ * ∑ r ∈ Icc 1 (m - 1), (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)),
        peel_Icc (n + 1) (by omega) (fun m => ((m : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc 1 (m - 1), (j : ZMod p)⁻¹ * hSum p (j - 1)),
        peel_Icc (n + 1) (by omega) (fun m => (m : ZMod p)⁻¹ * ∑ r ∈ Icc 1 (m - 1), ((r : ZMod p)⁻¹) ^ 2 * hSum p (r - 1)),
        peel_Icc (n + 1) (by omega) (fun m => ((m : ZMod p)⁻¹) ^ 3 * hSum p (m - 1))]
      have ha := peel_Icc (n + 1) (by omega) (fun r => (r : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (r - 1), (j : ZMod p)⁻¹ * hSum p (j - 1))
      have hb := peel_Icc (n + 1) (by omega) (fun r => ((r : ZMod p)⁻¹) ^ 2 * hSum p (r - 1))
      rw [ha, hb] at hstep
      simp only [Nat.add_sub_cancel] at hstep ⊢
      linear_combination hstep
  exact hF3 (p - 1) le_rfl

private lemma Xp_eq_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : Xp p = 0 := by
  have hF : Fp p 3 (p - 1) = -S31p p := by
    unfold Fp S31p
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    rw [choose_p_sub_one hp hk.2]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one]
    rw [pow_succ, mul_comm ((-1 : ZMod p) ^ m) (-1), mul_assoc (-1 : ZMod p),
      ← mul_pow, show (-1 : ZMod p) * -1 = 1 by ring, one_pow, mul_one]; ring
  rw [Fp_three_eq hp hp7, S1111p_eq_zero hp hp7, zero_add] at hF
  have hxy : Xp p + Yp p = 0 := by linear_combination -hF
  have hxyz := Xp_add_Yp_add_Zp hp hp7
  rw [Zp_eq_Xp hp] at hxyz
  linear_combination hxyz - hxy

private noncomputable def Tp (p : ℕ) : ZMod p :=
  ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 * hSum p (k - 1) ^ 2

private lemma Tp_eq_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : Tp p = 0 := by
  have hT : Tp p = S22p p + 2 * Xp p := by
    unfold Tp S22p Xp hSum
    have h1 : ∀ k ∈ Icc 1 (p - 1),
        ((k : ZMod p)⁻¹) ^ 2 * (∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹) ^ 2 =
        ((k : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc 1 (k - 1), ((j : ZMod p)⁻¹) ^ 2 +
        2 * (((k : ZMod p)⁻¹) ^ 2 * ∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹ * ∑ i ∈ Icc 1 (j - 1), (i : ZMod p)⁻¹) := by
      intro k _
      have hsq : (∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹) ^ 2 =
          2 * (∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹ * ∑ i ∈ Icc 1 (j - 1), (i : ZMod p)⁻¹) +
          ∑ j ∈ Icc 1 (k - 1), ((j : ZMod p)⁻¹) ^ 2 := by
        rw [sq, sum_mul]
        have hsplit : ∀ j ∈ Icc 1 (k - 1),
            (j : ZMod p)⁻¹ * ∑ i ∈ Icc 1 (k - 1), (i : ZMod p)⁻¹ =
            (j : ZMod p)⁻¹ * ∑ i ∈ Icc 1 (j - 1), (i : ZMod p)⁻¹ + ((j : ZMod p)⁻¹) ^ 2 +
            (j : ZMod p)⁻¹ * ∑ i ∈ Icc (j + 1) (k - 1), (i : ZMod p)⁻¹ := by
          intro j hj; rw [mem_Icc] at hj
          have hdec : Icc 1 (k - 1) = Icc 1 (j - 1) ∪ ({j} ∪ Icc (j + 1) (k - 1)) := by
            ext i; simp only [mem_Icc, mem_union, mem_singleton]; omega
          rw [hdec, sum_union (by rw [disjoint_left]; simp [mem_Icc]; omega),
            sum_union (by rw [disjoint_left]; simp [mem_Icc]), sum_singleton, mul_add, mul_add]; ring
        rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib]
        have hswap : ∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹ * ∑ i ∈ Icc (j + 1) (k - 1), (i : ZMod p)⁻¹ =
            ∑ j ∈ Icc 1 (k - 1), (j : ZMod p)⁻¹ * ∑ i ∈ Icc 1 (j - 1), (i : ZMod p)⁻¹ := by
          simp_rw [mul_sum]
          rw [← sum_Icc_swap (k - 1) (fun i j => (j : ZMod p)⁻¹ * (i : ZMod p)⁻¹)]
          refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
        rw [hswap]; ring
      rw [hsq]; ring
    rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum]
  rw [hT, S22p_eq_zero hp hp7, Xp_eq_zero hp hp7, mul_zero, add_zero]


/-! ### Part 3: Weight-3 sum 2 * p^3 * S21 = 3 * p^2 * H2 in ZMod (p^5) -/

private noncomputable def h5 (p n : ℕ) : ZMod (p ^ 5) :=
  ∑ j ∈ Icc 1 n, (j : ZMod (p ^ 5))⁻¹

private noncomputable def h2_5 (p n : ℕ) : ZMod (p ^ 5) :=
  ∑ j ∈ Icc 1 n, ((j : ZMod (p ^ 5))⁻¹) ^ 2

private noncomputable def S21_5 (p : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Icc 1 (p - 1), ((k : ZMod (p ^ 5))⁻¹) ^ 2 * h5 p (k - 1)

private noncomputable def S22_5 (p : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Icc 1 (p - 1), ((k : ZMod (p ^ 5))⁻¹) ^ 2 * h2_5 p (k - 1)

private noncomputable def S31_5 (p : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Icc 1 (p - 1), ((k : ZMod (p ^ 5))⁻¹) ^ 3 * h5 p (k - 1)

private noncomputable def T5 (p : ℕ) : ZMod (p ^ 5) :=
  ∑ k ∈ Icc 1 (p - 1), ((k : ZMod (p ^ 5))⁻¹) ^ 2 * h5 p (k - 1) ^ 2

private lemma castHom_inv_Icc {p k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 (p - 1)) :
    ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p) ((k : ZMod (p ^ 5))⁻¹) = (k : ZMod p)⁻¹ := by
  let f : ZMod (p ^ 5) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)
  change f (k : ZMod (p ^ 5))⁻¹ = (k : ZMod p)⁻¹
  have h1 := congrArg f (mul_inv_Icc (e := 5) hp hk)
  rw [map_mul, map_one, map_natCast] at h1
  have hp1 := inv_mul_p hp hk
  have hsub : (k : ZMod p) * (f (k : ZMod (p ^ 5))⁻¹ - (k : ZMod p)⁻¹) = 0 := by
    rw [mul_sub, h1, hp1, sub_self]
  have hmul := congrArg (fun z => (k : ZMod p)⁻¹ * z) hsub
  rw [mul_zero, ← mul_assoc, mul_comm (k : ZMod p)⁻¹ (k : ZMod p), hp1, one_mul] at hmul
  exact sub_eq_zero.mp hmul

private lemma p4_mul_S22_eq_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 * S22_5 p = 0 := by
  refine p4_mul_eq_zero_of_cast_eq_zero hp ?_
  let f : ZMod (p ^ 5) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)
  change f (S22_5 p) = 0
  have hcast : f (S22_5 p) = S22p p := by
    unfold S22_5 h2_5 S22p
    rw [map_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [map_mul, map_pow, castHom_inv_Icc hp hk, map_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [map_pow, castHom_inv_Icc hp (by rw [mem_Icc] at hk hj; exact mem_Icc.mpr ⟨hj.1, by omega⟩)]
  rw [hcast, S22p_eq_zero hp hp7]

private lemma p4_mul_S31_eq_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 * S31_5 p = 0 := by
  refine p4_mul_eq_zero_of_cast_eq_zero hp ?_
  let f : ZMod (p ^ 5) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)
  change f (S31_5 p) = 0
  have hcast : f (S31_5 p) = S31p p := by
    unfold S31_5 h5 S31p hSum
    rw [map_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [map_mul, map_pow, castHom_inv_Icc hp hk, map_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    exact castHom_inv_Icc hp (by rw [mem_Icc] at hk hj; exact mem_Icc.mpr ⟨hj.1, by omega⟩)
  rw [hcast, S31p_eq_zero hp hp7]

private lemma p4_mul_T_eq_zero {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ZMod (p ^ 5)) ^ 4 * T5 p = 0 := by
  refine p4_mul_eq_zero_of_cast_eq_zero hp ?_
  let f : ZMod (p ^ 5) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 5 ≠ 0)) (ZMod p)
  change f (T5 p) = 0
  have hcast : f (T5 p) = Tp p := by
    unfold T5 h5 Tp hSum
    rw [map_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [map_mul, map_pow, map_pow, castHom_inv_Icc hp hk, map_sum]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    exact castHom_inv_Icc hp (by rw [mem_Icc] at hk hj; exact mem_Icc.mpr ⟨hj.1, by omega⟩)
  rw [hcast, Tp_eq_zero hp hp7]

private lemma two_p3_S21_eq_three_p2_H2 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    2 * (p : ZMod (p ^ 5)) ^ 3 * S21_5 p = 3 * (p : ZMod (p ^ 5)) ^ 2 * H p 2 := by
  let W : ZMod (p ^ 5) :=
    (p : ZMod (p ^ 5)) ^ 3 * ∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1),
      (a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹
  have hpart : ∀ k ∈ Icc 1 (p - 1), ∀ a ∈ Icc 1 (k - 1),
      (a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ =
      (k : ZMod (p ^ 5))⁻¹ * ((a : ZMod (p ^ 5))⁻¹ + ((k - a : ℕ) : ZMod (p ^ 5))⁻¹) := by
    intro k hk a ha
    rw [mem_Icc] at hk ha
    have haI : a ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨ha.1, by omega⟩
    have hkaI : k - a ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 := mul_inv_Icc (e := 5) hp (mem_Icc.mpr hk)
    have h2 := mul_inv_Icc (e := 5) hp haI
    have h3 := mul_inv_Icc (e := 5) hp hkaI
    have hsum : (a : ZMod (p ^ 5)) + ((k - a : ℕ) : ZMod (p ^ 5)) = (k : ZMod (p ^ 5)) := by
      rw [← Nat.cast_add, show a + (k - a) = k by omega]
    linear_combination -(a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ * h1 +
      (k : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ * h2 +
      (k : ZMod (p ^ 5))⁻¹ * (a : ZMod (p ^ 5))⁻¹ * h3 -
      (k : ZMod (p ^ 5))⁻¹ * (a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ * hsum
  have hW1 : W = -3 * (p : ZMod (p ^ 5)) ^ 2 * H p 2 := by
    have h1 : ∀ k ∈ Icc 1 (p - 1), ∀ a ∈ Icc 1 (k - 1),
        (p : ZMod (p ^ 5)) ^ 3 * ((a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) =
        (p : ZMod (p ^ 5)) ^ 2 * (
          ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ +
          (a : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ +
          (a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹) := by
      intro k hk a ha
      rw [mem_Icc] at hk ha
      have haI : a ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨ha.1, by omega⟩
      have hkaI : k - a ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
      have hpkI : p - k ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
      have hsum : (a : ZMod (p ^ 5)) + ((k - a : ℕ) : ZMod (p ^ 5)) + ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) := by
        rw [← Nat.cast_add, ← Nat.cast_add, show a + (k - a) + (p - k) = p by omega]
      linear_combination (p : ZMod (p ^ 5)) ^ 2 * (((k - a : ℕ) : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) * mul_inv_Icc (e := 5) hp haI +
        (p : ZMod (p ^ 5)) ^ 2 * ((a : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) * mul_inv_Icc (e := 5) hp hkaI +
        (p : ZMod (p ^ 5)) ^ 2 * ((a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹) * mul_inv_Icc (e := 5) hp hpkI -
        (p : ZMod (p ^ 5)) ^ 2 * ((a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) * hsum
    have hW_eq : W = (p : ZMod (p ^ 5)) ^ 2 * (
        (∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1), ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) +
        (∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1), (a : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) +
        (∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1), (a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹)) := by
      dsimp only [W]
      rw [mul_sum]
      simp_rw [mul_sum]
      rw [sum_congr rfl fun k hk => sum_congr rfl fun a ha => h1 k hk a ha]
      simp_rw [← mul_sum, sum_add_distrib]
    have hsym1 : ∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1), ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ =
        ∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1), (a : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ := by
      refine sum_congr rfl fun k hk => ?_
      refine sum_bij (fun a _ => k - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [mem_Icc] at ha ⊢; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨k - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hsym2 : ∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1), (a : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ =
        ∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1), (a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ := by
      rw [sum_Icc_swap (p - 1) (fun k a => (a : ZMod (p ^ 5))⁻¹ * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹)]
      have hR : ∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1), (a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ =
          ∑ a ∈ Icc 1 (p - 1), ∑ b ∈ Icc 1 (p - 1 - a), (a : ZMod (p ^ 5))⁻¹ * (b : ZMod (p ^ 5))⁻¹ := by
        rw [sum_Icc_swap]
        refine sum_congr rfl fun a ha => ?_
        rw [mem_Icc] at ha
        refine sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [mem_Icc] at hk₁ hk₂; omega
        · intro b hb; rw [mem_Icc] at hb; exact ⟨a + b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hR]
      refine sum_congr rfl fun a ha => ?_
      rw [mem_Icc] at ha
      refine sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [mem_Icc] at hk₁ hk₂; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨p - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hsum_ab : ∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1), (a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ =
        2 * ∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 5))⁻¹ * h5 p (k - 1) := by
      have hs : ∑ k ∈ Icc 1 (p - 1), ∑ a ∈ Icc 1 (k - 1), (a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ =
          ∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 5))⁻¹ * ∑ a ∈ Icc 1 (k - 1), ((a : ZMod (p ^ 5))⁻¹ + ((k - a : ℕ) : ZMod (p ^ 5))⁻¹) := by
        refine sum_congr rfl fun k hk => ?_
        rw [mul_sum]
        exact sum_congr rfl fun a ha => hpart k hk a ha
      rw [hs, two_mul, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_add_distrib, mul_add]
      congr 1
      unfold h5
      rw [mul_sum, mul_sum]
      refine sum_bij (fun a _ => k - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [mem_Icc] at ha ⊢; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨k - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hpair : 2 * ∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 5))⁻¹ * h5 p (k - 1) = H p 1 ^ 2 - H p 2 := by
      have hsq : H p 1 * H p 1 = 2 * (∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 5))⁻¹ * h5 p (k - 1)) + H p 2 := by
        unfold H h5
        rw [sum_mul]
        have hsp : ∀ k ∈ Icc 1 (p - 1),
            ((k : ZMod (p ^ 5))⁻¹) ^ 1 * ∑ j ∈ Icc 1 (p - 1), ((j : ZMod (p ^ 5))⁻¹) ^ 1 =
            (k : ZMod (p ^ 5))⁻¹ * ∑ j ∈ Icc 1 (k - 1), (j : ZMod (p ^ 5))⁻¹ + ((k : ZMod (p ^ 5))⁻¹) ^ 2 +
            (k : ZMod (p ^ 5))⁻¹ * ∑ j ∈ Icc (k + 1) (p - 1), (j : ZMod (p ^ 5))⁻¹ := by
          intro k hk; rw [mem_Icc] at hk
          have hdec : Icc 1 (p - 1) = Icc 1 (k - 1) ∪ ({k} ∪ Icc (k + 1) (p - 1)) := by
            ext j; simp only [mem_Icc, mem_union, mem_singleton]; omega
          rw [hdec, sum_union (by rw [disjoint_left]; simp [mem_Icc]; omega),
            sum_union (by rw [disjoint_left]; simp [mem_Icc]), sum_singleton, mul_add, mul_add]
          simp only [pow_one]; ring
        rw [sum_congr rfl hsp, sum_add_distrib, sum_add_distrib]
        have hsw : ∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 5))⁻¹ * ∑ j ∈ Icc (k + 1) (p - 1), (j : ZMod (p ^ 5))⁻¹ =
            ∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 5))⁻¹ * ∑ j ∈ Icc 1 (k - 1), (j : ZMod (p ^ 5))⁻¹ := by
          simp_rw [mul_sum]
          rw [← sum_Icc_swap (p - 1) (fun j k => (k : ZMod (p ^ 5))⁻¹ * (j : ZMod (p ^ 5))⁻¹)]
          refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
        rw [hsw]
        have h2p : ∑ k ∈ Icc 1 (p - 1), ((k : ZMod (p ^ 5))⁻¹) ^ 2 = H p 2 := rfl
        rw [h2p]; ring
      linear_combination -hsq
    rw [hW_eq, hsym1, hsym2, hsum_ab, hpair]
    have hp2H1 : (p : ZMod (p ^ 5)) ^ 2 * H p 1 ^ 2 = 0 := by
      have hpH1 : (p : ZMod (p ^ 5)) * H p 1 = -((2 : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)) ^ 2 * H p 2) := by
        have h2 := two_p_H1_eq_neg_p2_H2 hp hp7
        have hcop : Nat.Coprime 2 (p ^ 5) := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm.pow_right 5
        have h2i : (2 : ZMod (p ^ 5))⁻¹ * (2 : ZMod (p ^ 5)) = 1 := by rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one 2 hcop
        linear_combination (2 : ZMod (p ^ 5))⁻¹ * h2 - (p : ZMod (p ^ 5)) * H p 1 * h2i
      calc (p : ZMod (p ^ 5)) ^ 2 * H p 1 ^ 2 = ((p : ZMod (p ^ 5)) * H p 1) ^ 2 := by ring
        _ = (-((2 : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)) ^ 2 * H p 2)) ^ 2 := by rw [hpH1]
        _ = ((2 : ZMod (p ^ 5))⁻¹ ^ 2 * H p 2) * ((p : ZMod (p ^ 5)) ^ 4 * H p 2) := by ring
        _ = 0 := by rw [p4_mul_H_eq_zero hp (r := 2) (by decide) (by omega), mul_zero]
    linear_combination 3 * hp2H1
  have hW2 : W = -2 * (p : ZMod (p ^ 5)) ^ 3 * S21_5 p := by
    have hpk : ∀ k ∈ Icc 1 (p - 1),
        (p : ZMod (p ^ 5)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ =
        (p : ZMod (p ^ 5)) ^ 3 * (-(k : ZMod (p ^ 5))⁻¹ - (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2) := by
      intro k hk
      have hkm : p - k ∈ Icc 1 (p - 1) := by rw [mem_Icc] at hk ⊢; omega
      have h1 := mul_inv_Icc (e := 5) hp hkm
      have h2 := mul_inv_Icc (e := 5) hp hk
      have hcast : ((p - k : ℕ) : ZMod (p ^ 5)) = (p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)) := by
        rw [mem_Icc] at hk; rw [Nat.cast_sub (by omega)]
      have hp5 := p5_eq_zero p
      have h2a : (k : ZMod (p ^ 5)) ^ 2 * (k : ZMod (p ^ 5))⁻¹ = (k : ZMod (p ^ 5)) := by
        calc _ = (k : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) := by ring
          _ = (k : ZMod (p ^ 5)) := by rw [h2, mul_one]
      have h2b : (k : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 = 1 := by
        calc _ = ((k : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) ^ 2 := by ring
          _ = 1 := by rw [h2, one_pow]
      have hmain : (k : ZMod (p ^ 5)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 5)) *
          ((p : ZMod (p ^ 5)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) =
          (k : ZMod (p ^ 5)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 5)) *
          ((p : ZMod (p ^ 5)) ^ 3 * (-(k : ZMod (p ^ 5))⁻¹ - (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2)) := by
        calc (k : ZMod (p ^ 5)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 5)) *
              ((p : ZMod (p ^ 5)) ^ 3 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹)
            = (k : ZMod (p ^ 5)) ^ 2 * (p : ZMod (p ^ 5)) ^ 3 *
              (((p - k : ℕ) : ZMod (p ^ 5)) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) := by ring
          _ = (k : ZMod (p ^ 5)) ^ 2 * (p : ZMod (p ^ 5)) ^ 3 := by rw [h1, mul_one]
          _ = (k : ZMod (p ^ 5)) ^ 2 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5))) *
              ((p : ZMod (p ^ 5)) ^ 3 * (-(k : ZMod (p ^ 5))⁻¹ - (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2)) := by
                rw [show (k : ZMod (p ^ 5)) ^ 2 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5))) *
                    ((p : ZMod (p ^ 5)) ^ 3 * (-(k : ZMod (p ^ 5))⁻¹ - (p : ZMod (p ^ 5)) * ((k : ZMod (p ^ 5))⁻¹) ^ 2)) =
                    -((p : ZMod (p ^ 5)) ^ 3 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) * ((k : ZMod (p ^ 5)) ^ 2 * (k : ZMod (p ^ 5))⁻¹) -
                    ((p : ZMod (p ^ 5)) ^ 4 * ((p : ZMod (p ^ 5)) - (k : ZMod (p ^ 5)))) * ((k : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2) by ring]
                rw [h2a, h2b]
                linear_combination hp5
          _ = _ := by rw [hcast]
      have hmul_inv := congrArg (fun z => ((k : ZMod (p ^ 5))⁻¹) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ * z) hmain
      have hl1 : ((k : ZMod (p ^ 5))⁻¹) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹ *
          ((k : ZMod (p ^ 5)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 5))) = 1 := by
        calc _ = ((k : ZMod (p ^ 5))⁻¹ * k) ^ 2 * (((p - k : ℕ) : ZMod (p ^ 5))⁻¹ * (p - k : ℕ)) := by ring
          _ = 1 := by rw [inv_mul_Icc hp hk, inv_mul_Icc hp hkm, one_pow, mul_one]
      simpa only [← mul_assoc, hl1, one_mul] using hmul_inv
    have hinner : ∀ k ∈ Icc 1 (p - 1),
        ∑ a ∈ Icc 1 (k - 1), (a : ZMod (p ^ 5))⁻¹ * ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ =
        2 * (k : ZMod (p ^ 5))⁻¹ * h5 p (k - 1) := by
      intro k hk
      have hswap : ∑ a ∈ Icc 1 (k - 1), ((k - a : ℕ) : ZMod (p ^ 5))⁻¹ = h5 p (k - 1) := by
        unfold h5
        refine sum_bij (fun a _ => k - a) ?_ ?_ ?_ ?_
        · intro a ha; rw [mem_Icc] at ha ⊢; omega
        · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
        · intro b hb; rw [mem_Icc] at hb; exact ⟨k - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [sum_congr rfl fun a ha => hpart k hk a ha, ← mul_sum, sum_add_distrib, mul_add, hswap]
      have hid : ∑ a ∈ Icc 1 (k - 1), (a : ZMod (p ^ 5))⁻¹ = h5 p (k - 1) := rfl
      rw [hid]; ring
    dsimp only [W]
    rw [sum_congr rfl fun k hk => by rw [← sum_mul, hinner k hk]]
    rw [mul_sum]
    have hterm : ∑ k ∈ Icc 1 (p - 1), (p : ZMod (p ^ 5)) ^ 3 * (2 * (k : ZMod (p ^ 5))⁻¹ * h5 p (k - 1) * ((p - k : ℕ) : ZMod (p ^ 5))⁻¹) =
        -2 * (p : ZMod (p ^ 5)) ^ 3 * S21_5 p - 2 * ((p : ZMod (p ^ 5)) ^ 4 * S31_5 p) := by
      unfold S21_5 S31_5
      simp_rw [mul_sum]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k hk => ?_
      have hk3 := hpk k hk
      linear_combination (2 * (k : ZMod (p ^ 5))⁻¹ * h5 p (k - 1)) * hk3
    rw [hterm, p4_mul_S31_eq_zero hp hp7, mul_zero, sub_zero]
  linear_combination hW2 - hW1

/-! ### Part 4: Wolstenholme expansion of (2p choose p) in ZMod (p^5) -/

private noncomputable def P5 (p n : ℕ) : ZMod (p ^ 5) :=
  ∏ j ∈ Icc 1 n, (1 + (p : ZMod (p ^ 5)) * (j : ZMod (p ^ 5))⁻¹)

private noncomputable def h3_5 (p n : ℕ) : ZMod (p ^ 5) :=
  ∑ j ∈ Icc 1 n, ((j : ZMod (p ^ 5))⁻¹) ^ 3

private noncomputable def h4_5 (p n : ℕ) : ZMod (p ^ 5) :=
  ∑ j ∈ Icc 1 n, ((j : ZMod (p ^ 5))⁻¹) ^ 4

private lemma P5_poly (p n : ℕ) :
    24 * P5 p n =
      24 + 24 * (p : ZMod (p ^ 5)) * h5 p n +
      12 * (p : ZMod (p ^ 5)) ^ 2 * (h5 p n ^ 2 - h2_5 p n) +
      4 * (p : ZMod (p ^ 5)) ^ 3 * (h5 p n ^ 3 - 3 * h5 p n * h2_5 p n + 2 * h3_5 p n) +
      (p : ZMod (p ^ 5)) ^ 4 * (h5 p n ^ 4 - 6 * h5 p n ^ 2 * h2_5 p n + 3 * h2_5 p n ^ 2 +
        8 * h5 p n * h3_5 p n - 6 * h4_5 p n) := by
  induction n with
  | zero => simp [P5, h5, h2_5, h3_5, h4_5]
  | succ n ih =>
    have hdec : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hP : P5 p (n + 1) = P5 p n * (1 + (p : ZMod (p ^ 5)) * ((n + 1 : ℕ) : ZMod (p ^ 5))⁻¹) := by
      unfold P5; rw [hdec, prod_insert (by simp [mem_Icc]), mul_comm]
    have hh1 : h5 p (n + 1) = h5 p n + ((n + 1 : ℕ) : ZMod (p ^ 5))⁻¹ := by
      unfold h5; rw [hdec, sum_insert (by simp [mem_Icc]), add_comm]
    have hh2 : h2_5 p (n + 1) = h2_5 p n + (((n + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 := by
      unfold h2_5; rw [hdec, sum_insert (by simp [mem_Icc]), add_comm]
    have hh3 : h3_5 p (n + 1) = h3_5 p n + (((n + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 3 := by
      unfold h3_5; rw [hdec, sum_insert (by simp [mem_Icc]), add_comm]
    have hh4 : h4_5 p (n + 1) = h4_5 p n + (((n + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 4 := by
      unfold h4_5; rw [hdec, sum_insert (by simp [mem_Icc]), add_comm]
    rw [hP, hh1, hh2, hh3, hh4]
    have hp5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := p5_eq_zero p
    have hp6 : (p : ZMod (p ^ 5)) ^ 6 = 0 := by rw [show (p : ZMod (p ^ 5)) ^ 6 = (p : ZMod (p ^ 5)) ^ 5 * p by ring, hp5, zero_mul]
    have hp7 : (p : ZMod (p ^ 5)) ^ 7 = 0 := by rw [show (p : ZMod (p ^ 5)) ^ 7 = (p : ZMod (p ^ 5)) ^ 5 * p ^ 2 by ring, hp5, zero_mul]
    have hp8 : (p : ZMod (p ^ 5)) ^ 8 = 0 := by rw [show (p : ZMod (p ^ 5)) ^ 8 = (p : ZMod (p ^ 5)) ^ 5 * p ^ 3 by ring, hp5, zero_mul]
    have hp9 : (p : ZMod (p ^ 5)) ^ 9 = 0 := by rw [show (p : ZMod (p ^ 5)) ^ 9 = (p : ZMod (p ^ 5)) ^ 5 * p ^ 4 by ring, hp5, zero_mul]
    rw [show 24 * (P5 p n * (1 + (p : ZMod (p ^ 5)) * ((n + 1 : ℕ) : ZMod (p ^ 5))⁻¹)) =
        (24 * P5 p n) * (1 + (p : ZMod (p ^ 5)) * ((n + 1 : ℕ) : ZMod (p ^ 5))⁻¹) by ring]
    rw [ih]
    ring_nf
    simp only [hp5, hp6, hp7, hp8, hp9, zero_mul, mul_zero, add_zero, sub_zero, zero_add]

private lemma P5_sub_one {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    P5 p (p - 1) - 1 = -((p : ZMod (p ^ 5)) ^ 2 * H p 2) := by
  have hpol := P5_poly p (p - 1)
  have e1 : h5 p (p - 1) = H p 1 := by unfold h5 H; simp
  have e2 : h2_5 p (p - 1) = H p 2 := rfl
  have e3 : h3_5 p (p - 1) = H p 3 := rfl
  have e4 : h4_5 p (p - 1) = H p 4 := rfl
  rw [e1, e2, e3, e4] at hpol
  have h1 := two_p_H1_eq_neg_p2_H2 hp hp7
  have hp3H1 := p3_mul_H1_eq_zero hp hp7
  have hp3H3 := p3_mul_H3_eq_zero hp hp7
  have hp4H2 := p4_mul_H_eq_zero hp (r := 2) (by decide) (by omega)
  have hp4H4 := p4_mul_H_eq_zero hp (r := 4) (by decide) (by omega)
  have hpH1_sq : (p : ZMod (p ^ 5)) ^ 2 * H p 1 ^ 2 = 0 := by
    have hcop : Nat.Coprime 2 (p ^ 5) := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm.pow_right 5
    have h2i : (2 : ZMod (p ^ 5))⁻¹ * (2 : ZMod (p ^ 5)) = 1 := by rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one 2 hcop
    have hpH1 : (p : ZMod (p ^ 5)) * H p 1 = -((2 : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)) ^ 2 * H p 2) := by
      linear_combination (2 : ZMod (p ^ 5))⁻¹ * h1 - (p : ZMod (p ^ 5)) * H p 1 * h2i
    calc (p : ZMod (p ^ 5)) ^ 2 * H p 1 ^ 2 = ((p : ZMod (p ^ 5)) * H p 1) ^ 2 := by ring
      _ = (-((2 : ZMod (p ^ 5))⁻¹ * (p : ZMod (p ^ 5)) ^ 2 * H p 2)) ^ 2 := by rw [hpH1]
      _ = ((2 : ZMod (p ^ 5))⁻¹ ^ 2 * H p 2) * ((p : ZMod (p ^ 5)) ^ 4 * H p 2) := by ring
      _ = 0 := by rw [hp4H2, mul_zero]
  have hp4H2_sq : (p : ZMod (p ^ 5)) ^ 4 * H p 2 ^ 2 = 0 := by
    calc (p : ZMod (p ^ 5)) ^ 4 * H p 2 ^ 2 = H p 2 * ((p : ZMod (p ^ 5)) ^ 4 * H p 2) := by ring
      _ = 0 := by rw [hp4H2, mul_zero]
  have h24 : ((24 : ℕ) : ZMod (p ^ 5)) * (P5 p (p - 1) - 1 + (p : ZMod (p ^ 5)) ^ 2 * H p 2) = 0 := by
    push_cast
    rw [show (24 : ZMod (p ^ 5)) * (P5 p (p - 1) - 1 + (p : ZMod (p ^ 5)) ^ 2 * H p 2) =
        24 * P5 p (p - 1) - 24 + 24 * (p : ZMod (p ^ 5)) ^ 2 * H p 2 by ring, hpol]
    have t1 : 24 * (p : ZMod (p ^ 5)) * H p 1 = -12 * (p : ZMod (p ^ 5)) ^ 2 * H p 2 := by linear_combination 12 * h1
    have t2 : 12 * (p : ZMod (p ^ 5)) ^ 2 * (H p 1 ^ 2 - H p 2) = -12 * (p : ZMod (p ^ 5)) ^ 2 * H p 2 := by
      linear_combination 12 * hpH1_sq
    have t3 : 4 * (p : ZMod (p ^ 5)) ^ 3 * (H p 1 ^ 3 - 3 * H p 1 * H p 2 + 2 * H p 3) = 0 := by
      linear_combination 4 * (p : ZMod (p ^ 5)) * H p 1 * hpH1_sq - 12 * H p 2 * hp3H1 + 8 * hp3H3
    have t4 : (p : ZMod (p ^ 5)) ^ 4 * (H p 1 ^ 4 - 6 * H p 1 ^ 2 * H p 2 + 3 * H p 2 ^ 2 +
        8 * H p 1 * H p 3 - 6 * H p 4) = 0 := by
      linear_combination (p : ZMod (p ^ 5)) ^ 2 * H p 1 ^ 2 * hpH1_sq - 6 * (p : ZMod (p ^ 5)) ^ 2 * H p 2 * hpH1_sq +
        3 * hp4H2_sq + 8 * H p 1 * (p : ZMod (p ^ 5)) * hp3H3 - 6 * hp4H4
    rw [t1, t2, t3, t4]
    ring
  have hcop24 : Nat.Coprime 24 (p ^ 5) := by
    have h2 : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))).symm
    have h3 : Nat.Coprime 3 p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega))).symm
    exact ((h2.pow_left 3).mul_left h3).pow_right 5
  have h24i : ((24 : ℕ) : ZMod (p ^ 5))⁻¹ * ((24 : ℕ) : ZMod (p ^ 5)) = 1 := by
    rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one 24 hcop24
  have hres : P5 p (p - 1) - 1 + (p : ZMod (p ^ 5)) ^ 2 * H p 2 = 0 := by
    linear_combination ((24 : ℕ) : ZMod (p ^ 5))⁻¹ * h24 - (P5 p (p - 1) - 1 + (p : ZMod (p ^ 5)) ^ 2 * H p 2) * h24i
  linear_combination hres

private lemma choose_two_mul_p {p : ℕ} (hp : p.Prime) :
    ((2 * p).choose p : ZMod (p ^ 5)) = 2 * P5 p (p - 1) := by
  have hp1 := hp.one_lt
  have hprod : (2 * p).choose p * (p - 1).factorial = 2 * ∏ j ∈ Icc 1 (p - 1), (p + j) := by
    have hmul : (2 * p).choose p * p.factorial = ∏ j ∈ range p, (2 * p - j) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose (2 * p) p]
      exact Nat.descFactorial_eq_prod_range (2 * p) p
    have hrev : ∏ j ∈ range p, (2 * p - j) = 2 * p * ∏ j ∈ Icc 1 (p - 1), (p + j) := by
      have h0 : range p = insert 0 (Icc 1 (p - 1)) := by
        ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [h0, prod_insert (by simp), Nat.sub_zero]
      congr 1
      refine prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨p - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [mem_Icc] at hj; omega
    have hfac : p.factorial = p * (p - 1).factorial := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ, show p - 1 + 1 = p by omega]
    rw [hfac, hrev] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
  have hZ : ((2 * p).choose p : ZMod (p ^ 5)) * ((p - 1).factorial : ZMod (p ^ 5)) =
      2 * P5 p (p - 1) * ((p - 1).factorial : ZMod (p ^ 5)) := by
    have h1 : ((2 * p).choose p : ZMod (p ^ 5)) * ((p - 1).factorial : ZMod (p ^ 5)) =
        2 * ∏ j ∈ Icc 1 (p - 1), ((p + j : ℕ) : ZMod (p ^ 5)) := by
      have hZ0 : (((2 * p).choose p * (p - 1).factorial : ℕ) : ZMod (p ^ 5)) =
          ((2 * ∏ j ∈ Icc 1 (p - 1), (p + j) : ℕ) : ZMod (p ^ 5)) := by rw [hprod]
      simpa [Nat.cast_mul, Nat.cast_prod] using hZ0
    rw [h1]
    have h2 : P5 p (p - 1) * ((p - 1).factorial : ZMod (p ^ 5)) =
        ∏ j ∈ Icc 1 (p - 1), ((p + j : ℕ) : ZMod (p ^ 5)) := by
      have hfac : ((p - 1).factorial : ZMod (p ^ 5)) = ∏ j ∈ Icc 1 (p - 1), (j : ZMod (p ^ 5)) := by
        have hnat : (p - 1).factorial = ∏ j ∈ Icc 1 (p - 1), j := by
          clear hprod
          induction (p - 1) with
          | zero => simp
          | succ m ihm =>
            have hdec : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
              ext x; simp only [mem_Icc, mem_insert]; omega
            rw [Nat.factorial_succ, hdec, prod_insert (by simp [mem_Icc]), ihm]
        have hZ0 : (((p - 1).factorial : ℕ) : ZMod (p ^ 5)) =
            ((∏ j ∈ Icc 1 (p - 1), j : ℕ) : ZMod (p ^ 5)) := by rw [hnat]
        simpa [Nat.cast_prod] using hZ0
      rw [hfac]
      unfold P5
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j hj => ?_
      rw [add_mul, one_mul, mul_assoc, mul_comm (j : ZMod (p ^ 5))⁻¹ (j : ZMod (p ^ 5)),
        mul_inv_Icc (e := 5) hp hj, mul_one, Nat.cast_add, add_comm]
    linear_combination -2 * h2
  have hcop : Nat.Coprime ((p - 1).factorial) (p ^ 5) := by
    refine Nat.Coprime.pow_right 5 ?_
    have hle : ¬ p ≤ p - 1 := by have := hp.two_le; omega
    exact (hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp hle)).symm
  have hinv := ZMod.coe_mul_inv_eq_one ((p - 1).factorial) hcop
  linear_combination ((p - 1).factorial : ZMod (p ^ 5))⁻¹ * hZ -
    ((2 * p).choose p : ZMod (p ^ 5)) * hinv + (2 * P5 p (p - 1)) * hinv

/-! ### Part 5: Telescoping B(p) + B(p - 1) = 4 in ZMod (p^5) and finishing a(p) ≡ 27 [MOD p^5] -/

private noncomputable def Q5 (p : ℕ) : ℕ → ZMod (p ^ 5)
  | 0 => 1
  | k + 1 => Q5 p k * (1 - (p : ZMod (p ^ 5)) * ((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
      (1 + (p : ZMod (p ^ 5)) * ((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹)

private lemma Q5_p_sub_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : Q5 p (p - 1) = P5 p (p - 1) := by
  have hQ : ∀ n, Q5 p n = (∏ j ∈ Icc 1 n, (1 - (p : ZMod (p ^ 5)) * (j : ZMod (p ^ 5))⁻¹)) ^ 2 * P5 p n := by
    intro n
    induction n with
    | zero => simp [Q5, P5]
    | succ n ih =>
      have hdec : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [Q5, ih]
      unfold P5
      rw [hdec, prod_insert (by simp [mem_Icc]), prod_insert (by simp [mem_Icc])]
      ring
  rw [hQ (p - 1)]
  have hneg : ∏ j ∈ Icc 1 (p - 1), (1 - (p : ZMod (p ^ 5)) * (j : ZMod (p ^ 5))⁻¹) = 1 := by
    have hmul : (∏ j ∈ Icc 1 (p - 1), (1 - (p : ZMod (p ^ 5)) * (j : ZMod (p ^ 5))⁻¹)) *
        (∏ j ∈ Icc 1 (p - 1), (j : ZMod (p ^ 5))) =
        ∏ j ∈ Icc 1 (p - 1), ((j : ZMod (p ^ 5)) - (p : ZMod (p ^ 5))) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j hj => ?_
      rw [sub_mul, one_mul, mul_assoc, mul_comm (j : ZMod (p ^ 5))⁻¹ _, mul_inv_Icc (e := 5) hp hj, mul_one]
    have hrev : ∏ j ∈ Icc 1 (p - 1), ((j : ZMod (p ^ 5)) - (p : ZMod (p ^ 5))) =
        ∏ j ∈ Icc 1 (p - 1), -(j : ZMod (p ^ 5)) := by
      refine prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨p - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [mem_Icc] at hj; rw [Nat.cast_sub (by omega)]; ring
    have heven : (-1 : ZMod (p ^ 5)) ^ (p - 1) = 1 := by
      have hodd : Odd p := hp.odd_of_ne_two (by omega)
      have hev : Even (p - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
      exact hev.neg_one_pow
    have hprod_neg : ∏ j ∈ Icc 1 (p - 1), -(j : ZMod (p ^ 5)) =
        ∏ j ∈ Icc 1 (p - 1), (j : ZMod (p ^ 5)) := by
      rw [show (∏ j ∈ Icc 1 (p - 1), -(j : ZMod (p ^ 5))) = ∏ j ∈ Icc 1 (p - 1), ((-1 : ZMod (p ^ 5)) * (j : ZMod (p ^ 5))) from prod_congr rfl fun _ _ => by ring, prod_mul_distrib, prod_const]
      have hcard : (Icc 1 (p - 1)).card = p - 1 := by simp
      rw [hcard, heven, one_mul]
    rw [hrev, hprod_neg] at hmul
    have hcop : Nat.Coprime (∏ j ∈ Icc 1 (p - 1), j) (p ^ 5) :=
      Nat.Coprime.prod_left fun j hj => coprime_of_mem_Icc hp hj
    have hinv := ZMod.coe_mul_inv_eq_one (∏ j ∈ Icc 1 (p - 1), j) hcop
    push_cast at hinv
    linear_combination ((∏ j ∈ Icc 1 (p - 1), (j : ZMod (p ^ 5)))⁻¹) * hmul -
      (∏ j ∈ Icc 1 (p - 1), (1 - (p : ZMod (p ^ 5)) * (j : ZMod (p ^ 5))⁻¹)) * hinv + hinv
  rw [hneg, one_pow, one_mul]

private lemma choose_p_term {p k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 (p - 1)) :
    (p.choose k : ZMod (p ^ 5)) ^ 2 * ((p + k).choose k : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 *
        (1 + (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) * Q5 p (k - 1) := by
  rw [mem_Icc] at hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  induction m with
  | zero => simp [Q5]; ring
  | succ m ih =>
    have hmIcc : m + 1 ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hm1 := ih (by omega)
    have hc1 : ((m + 2 : ℕ) : ZMod (p ^ 5)) * (p.choose (m + 2) : ZMod (p ^ 5)) =
        ((p : ZMod (p ^ 5)) - ((m + 1 : ℕ) : ZMod (p ^ 5))) * (p.choose (m + 1) : ZMod (p ^ 5)) := by
      have hnat : (m + 2) * p.choose (m + 2) = (p - (m + 1)) * p.choose (m + 1) := by
        rw [mul_comm (m + 2), Nat.choose_succ_right_eq p (m + 1), mul_comm]
      have hZ : ((m + 2 : ℕ) : ZMod (p ^ 5)) * (p.choose (m + 2) : ZMod (p ^ 5)) =
          ((p - (m + 1) : ℕ) : ZMod (p ^ 5)) * (p.choose (m + 1) : ZMod (p ^ 5)) := by
        rw [← Nat.cast_mul, hnat, Nat.cast_mul]
      rwa [Nat.cast_sub (by omega)] at hZ
    have hc2 : ((m + 2 : ℕ) : ZMod (p ^ 5)) * ((p + (m + 2)).choose (m + 2) : ZMod (p ^ 5)) =
        ((p : ZMod (p ^ 5)) + ((m + 2 : ℕ) : ZMod (p ^ 5))) * ((p + (m + 1)).choose (m + 1) : ZMod (p ^ 5)) := by
      have hnat := nat_choose_mul_eq (p + (m + 1)) (m + 1)
      rw [show p + (m + 1) + 1 = p + (m + 2) by omega] at hnat
      have hZ : ((m + 2 : ℕ) : ZMod (p ^ 5)) * ((p + (m + 2)).choose (m + 2) : ZMod (p ^ 5)) =
          ((p + (m + 2) : ℕ) : ZMod (p ^ 5)) * ((p + (m + 1)).choose (m + 1) : ZMod (p ^ 5)) := by
        rw [← Nat.cast_mul, hnat, Nat.cast_mul]
      simpa [Nat.cast_add] using hZ
    have im1 := mul_inv_Icc (e := 5) hp hmIcc
    have im2 := mul_inv_Icc (e := 5) hp (mem_Icc.mpr hk)
    have hstep1 : (p.choose (m + 2) : ZMod (p ^ 5)) =
        ((p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹ - 1) *
          (((m + 1 : ℕ) : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) * (p.choose (m + 1) : ZMod (p ^ 5)) := by
      linear_combination ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ * hc1 -
        (p.choose (m + 2) : ZMod (p ^ 5)) * im2 -
        (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ * (p.choose (m + 1) : ZMod (p ^ 5)) * im1
    have hstep2 : ((p + (m + 2)).choose (m + 2) : ZMod (p ^ 5)) =
        (1 + (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) * ((p + (m + 1)).choose (m + 1) : ZMod (p ^ 5)) := by
      linear_combination ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ * hc2 -
        (((p + (m + 2)).choose (m + 2) : ZMod (p ^ 5)) - ((p + (m + 1)).choose (m + 1) : ZMod (p ^ 5))) * im2
    rw [hstep1, hstep2]
    have hQ : Q5 p (m + 1) = Q5 p m * (1 - (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        (1 + (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) := rfl
    rw [hQ]
    calc (((p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹ - 1) *
            (((m + 1 : ℕ) : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) * (p.choose (m + 1) : ZMod (p ^ 5))) ^ 2 *
          ((1 + (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) * ((p + (m + 1)).choose (m + 1) : ZMod (p ^ 5)))
        = (1 - (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
          ((m + 1 : ℕ) : ZMod (p ^ 5)) ^ 2 * (((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
          (1 + (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) *
          ((p.choose (m + 1) : ZMod (p ^ 5)) ^ 2 * ((p + (m + 1)).choose (m + 1) : ZMod (p ^ 5))) := by ring
      _ = (1 - (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
          ((m + 1 : ℕ) : ZMod (p ^ 5)) ^ 2 * (((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
          (1 + (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) *
          ((p : ZMod (p ^ 5)) ^ 2 * (((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
            (1 + (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) * Q5 p m) := by rw [hm1]
      _ = (p : ZMod (p ^ 5)) ^ 2 * (((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
          (1 + (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) *
          (Q5 p m * (1 - (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
            (1 + (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹)) *
          (((m + 1 : ℕ) : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 := by ring
      _ = _ := by rw [im1, one_pow, mul_one]

private lemma choose_p_sub_one_term {p k : ℕ} (hp : p.Prime) (hk : k ∈ Icc 1 (p - 1)) :
    ((p - 1).choose k : ZMod (p ^ 5)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 5)) =
      (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹ *
        (1 - (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) ^ 2 * Q5 p (k - 1) := by
  rw [mem_Icc] at hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  induction m with
  | zero =>
    simp only [Nat.choose_one_right, Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.cast_one, mul_one, Q5]
    rw [Nat.cast_sub (by omega)]
    have h1inv : (1 : ZMod (p ^ 5))⁻¹ = 1 := by
      have h := ZMod.coe_mul_inv_eq_one 1 (Nat.coprime_one_left (p ^ 5))
      simpa using h
    simp only [Nat.cast_one, h1inv]
    ring
  | succ m ih =>
    have hmIcc : m + 1 ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hm1 := ih (by omega)
    have hc1 : ((m + 2 : ℕ) : ZMod (p ^ 5)) * ((p - 1).choose (m + 2) : ZMod (p ^ 5)) =
        ((p : ZMod (p ^ 5)) - ((m + 2 : ℕ) : ZMod (p ^ 5))) * ((p - 1).choose (m + 1) : ZMod (p ^ 5)) := by
      have hnat : (m + 2) * (p - 1).choose (m + 2) = (p - 1 - (m + 1)) * (p - 1).choose (m + 1) := by
        rw [mul_comm (m + 2), Nat.choose_succ_right_eq (p - 1) (m + 1), mul_comm]
      have hZ : ((m + 2 : ℕ) : ZMod (p ^ 5)) * ((p - 1).choose (m + 2) : ZMod (p ^ 5)) =
          ((p - (m + 2) : ℕ) : ZMod (p ^ 5)) * ((p - 1).choose (m + 1) : ZMod (p ^ 5)) := by
        rw [show p - (m + 2) = p - 1 - (m + 1) by omega, ← Nat.cast_mul, hnat, Nat.cast_mul]
      rwa [Nat.cast_sub (by omega)] at hZ
    have hc2 : ((m + 2 : ℕ) : ZMod (p ^ 5)) * ((p - 1 + (m + 2)).choose (m + 2) : ZMod (p ^ 5)) =
        ((p : ZMod (p ^ 5)) + ((m + 1 : ℕ) : ZMod (p ^ 5))) * ((p - 1 + (m + 1)).choose (m + 1) : ZMod (p ^ 5)) := by
      have hnat : (m + 2) * (p - 1 + (m + 2)).choose (m + 2) =
          (p + (m + 1)) * (p - 1 + (m + 1)).choose (m + 1) := by
        have h0 := nat_choose_mul_eq (p - 1 + (m + 1)) (m + 1)
        have ha : p - 1 + (m + 1) + 1 = p - 1 + (m + 2) := by omega
        have hb : p - 1 + (m + 1) + 1 = p + (m + 1) := by omega
        calc (m + 2) * (p - 1 + (m + 2)).choose (m + 2)
            = (m + 1 + 1) * (p - 1 + (m + 1) + 1).choose (m + 1 + 1) := by rw [← ha]
          _ = (p - 1 + (m + 1) + 1) * (p - 1 + (m + 1)).choose (m + 1) := h0
          _ = (p + (m + 1)) * (p - 1 + (m + 1)).choose (m + 1) := by rw [hb]
      have hZ : ((m + 2 : ℕ) : ZMod (p ^ 5)) * ((p - 1 + (m + 2)).choose (m + 2) : ZMod (p ^ 5)) =
          ((p + (m + 1) : ℕ) : ZMod (p ^ 5)) * ((p - 1 + (m + 1)).choose (m + 1) : ZMod (p ^ 5)) := by
        rw [← Nat.cast_mul, hnat, Nat.cast_mul]
      simpa [Nat.cast_add] using hZ
    have im1 := mul_inv_Icc (e := 5) hp hmIcc
    have im2 := mul_inv_Icc (e := 5) hp (mem_Icc.mpr hk)
    have hstep1 : ((p - 1).choose (m + 2) : ZMod (p ^ 5)) =
        ((p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ - 1) * ((p - 1).choose (m + 1) : ZMod (p ^ 5)) := by
      linear_combination ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ * hc1 -
        (((p - 1).choose (m + 2) : ZMod (p ^ 5)) + ((p - 1).choose (m + 1) : ZMod (p ^ 5))) * im2
    have hstep2 : ((p - 1 + (m + 2)).choose (m + 2) : ZMod (p ^ 5)) =
        (1 + (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) *
          (((m + 1 : ℕ) : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) *
          ((p - 1 + (m + 1)).choose (m + 1) : ZMod (p ^ 5)) := by
      linear_combination ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ * hc2 -
        ((p - 1 + (m + 2)).choose (m + 2) : ZMod (p ^ 5)) * im2 -
        (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ * ((p - 1 + (m + 1)).choose (m + 1) : ZMod (p ^ 5)) * im1
    rw [hstep1, hstep2]
    have hQ : Q5 p (m + 1) = Q5 p m * (1 - (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        (1 + (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) := rfl
    rw [hQ]
    calc (((p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ - 1) * ((p - 1).choose (m + 1) : ZMod (p ^ 5))) ^ 2 *
          ((1 + (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) *
            (((m + 1 : ℕ) : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) *
            ((p - 1 + (m + 1)).choose (m + 1) : ZMod (p ^ 5)))
        = (1 - (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
          (1 + (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) *
          ((m + 1 : ℕ) : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ *
          (((p - 1).choose (m + 1) : ZMod (p ^ 5)) ^ 2 * ((p - 1 + (m + 1)).choose (m + 1) : ZMod (p ^ 5))) := by ring
      _ = (1 - (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
          (1 + (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) *
          ((m + 1 : ℕ) : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ *
          ((p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹ *
            (1 - (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 * Q5 p m) := by rw [hm1]
      _ = (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹ *
          (1 - (p : ZMod (p ^ 5)) * ((m + 2 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
          (Q5 p m * (1 - (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
            (1 + (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹)) *
          (((m + 1 : ℕ) : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) := by ring
      _ = _ := by rw [im1, mul_one]

private lemma two_p2_Q5_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    2 * (p : ZMod (p ^ 5)) ^ 2 * Q5 p k =
      2 * (p : ZMod (p ^ 5)) ^ 2 - 2 * (p : ZMod (p ^ 5)) ^ 3 * h5 p k +
      (p : ZMod (p ^ 5)) ^ 4 * (h5 p k ^ 2 - 3 * h2_5 p k) := by
  induction k with
  | zero => simp [Q5, h5, h2_5]
  | succ k ih =>
    have hdec : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hh1 : h5 p (k + 1) = h5 p k + ((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹ := by
      unfold h5; rw [hdec, sum_insert (by simp [mem_Icc]), add_comm]
    have hh2 : h2_5 p (k + 1) = h2_5 p k + (((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 := by
      unfold h2_5; rw [hdec, sum_insert (by simp [mem_Icc]), add_comm]
    have hQ : Q5 p (k + 1) = Q5 p k * (1 - (p : ZMod (p ^ 5)) * ((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        (1 + (p : ZMod (p ^ 5)) * ((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹) := rfl
    rw [hQ, hh1, hh2]
    have hp5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := p5_eq_zero p
    have hp6 : (p : ZMod (p ^ 5)) ^ 6 = 0 := by rw [show (p : ZMod (p ^ 5)) ^ 6 = (p : ZMod (p ^ 5)) ^ 5 * p by ring, hp5, zero_mul]
    have hp7 : (p : ZMod (p ^ 5)) ^ 7 = 0 := by rw [show (p : ZMod (p ^ 5)) ^ 7 = (p : ZMod (p ^ 5)) ^ 5 * p ^ 2 by ring, hp5, zero_mul]
    rw [show 2 * (p : ZMod (p ^ 5)) ^ 2 * (Q5 p k * (1 - (p : ZMod (p ^ 5)) * ((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        (1 + (p : ZMod (p ^ 5)) * ((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹)) =
        (2 * (p : ZMod (p ^ 5)) ^ 2 * Q5 p k) * (1 - (p : ZMod (p ^ 5)) * ((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        (1 + (p : ZMod (p ^ 5)) * ((k + 1 : ℕ) : ZMod (p ^ 5))⁻¹) by ring]
    rw [ih]
    ring_nf
    simp only [hp5, hp6, hp7, zero_mul, mul_zero, add_zero, sub_zero, zero_add]

private lemma tel_Q5 (p n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (Q5 p (k - 1) - Q5 p k) = 1 - Q5 p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hdec : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hdec, sum_insert (by simp [mem_Icc])]
    rcases n with _ | n
    · simp [Q5]
    · rw [ih (by omega)]; simp only [Nat.add_sub_cancel]; ring

private lemma aperyB_sum_eq_four {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (OMA.S_oeis_a357506.aperyB p : ZMod (p ^ 5)) + (OMA.S_oeis_a357506.aperyB (p - 1) : ZMod (p ^ 5)) = 4 := by
  unfold OMA.S_oeis_a357506.aperyB
  have hBp : ∑ k ∈ range (p + 1), (p.choose k : ZMod (p ^ 5)) ^ 2 * ((p + k).choose k : ZMod (p ^ 5)) =
      1 + ((2 * p).choose p : ZMod (p ^ 5)) +
      ∑ k ∈ Icc 1 (p - 1), (p.choose k : ZMod (p ^ 5)) ^ 2 * ((p + k).choose k : ZMod (p ^ 5)) := by
    have hr : range (p + 1) = insert 0 (insert p (Icc 1 (p - 1))) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hr, sum_insert (by simp only [mem_insert, mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega)]
    simp only [Nat.choose_zero_right, Nat.add_zero, Nat.cast_one, one_pow, one_mul,
      Nat.choose_self, show p + p = 2 * p by omega]
    ring
  have hBm : ∑ k ∈ range p, ((p - 1).choose k : ZMod (p ^ 5)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 5)) =
      1 + ∑ k ∈ Icc 1 (p - 1), ((p - 1).choose k : ZMod (p ^ 5)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 5)) := by
    have hr : range p = insert 0 (Icc 1 (p - 1)) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hr, sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.add_zero, Nat.cast_one, one_pow, mul_one]
  push_cast
  rw [show p - 1 + 1 = p by omega, hBp, hBm, choose_two_mul_p hp]
  have hsum : ∑ k ∈ Icc 1 (p - 1),
        ((p.choose k : ZMod (p ^ 5)) ^ 2 * ((p + k).choose k : ZMod (p ^ 5)) +
         ((p - 1).choose k : ZMod (p ^ 5)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 5))) =
      (1 - Q5 p (p - 1)) +
      ∑ k ∈ Icc 1 (p - 1), (-2 * (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 +
        3 * (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 3) * Q5 p (k - 1) := by
    rw [← tel_Q5 p (p - 1) (by omega), ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [choose_p_term hp hk, choose_p_sub_one_term hp hk]
    have hk' := hk; rw [mem_Icc] at hk'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one]
    have hQ : Q5 p (m + 1) = Q5 p m * (1 - (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) ^ 2 *
        (1 + (p : ZMod (p ^ 5)) * ((m + 1 : ℕ) : ZMod (p ^ 5))⁻¹) := rfl
    rw [hQ]
    ring
  have hQsum : ∑ k ∈ Icc 1 (p - 1), (-2 * (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 +
        3 * (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 3) * Q5 p (k - 1) =
      (p : ZMod (p ^ 5)) ^ 2 * H p 2 := by
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        (-2 * (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 +
          3 * (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 3) * Q5 p (k - 1) =
        -2 * (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 +
        2 * (p : ZMod (p ^ 5)) ^ 3 * (((k : ZMod (p ^ 5))⁻¹) ^ 2 * h5 p (k - 1)) +
        3 * (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 -
        (p : ZMod (p ^ 5)) ^ 4 * (((k : ZMod (p ^ 5))⁻¹) ^ 2 * h5 p (k - 1) ^ 2) +
        3 * (p : ZMod (p ^ 5)) ^ 4 * (((k : ZMod (p ^ 5))⁻¹) ^ 2 * h2_5 p (k - 1)) -
        3 * (p : ZMod (p ^ 5)) ^ 4 * (((k : ZMod (p ^ 5))⁻¹) ^ 3 * h5 p (k - 1)) := by
      intro k hk
      have h2Q := two_p2_Q5_eq hp (k - 1)
      have hp5 := p5_eq_zero p
      have hp3Q : (p : ZMod (p ^ 5)) ^ 3 * Q5 p (k - 1) =
          (p : ZMod (p ^ 5)) ^ 3 - (p : ZMod (p ^ 5)) ^ 4 * h5 p (k - 1) := by
        have h2p3 : ((2 : ℕ) : ZMod (p ^ 5)) * ((p : ZMod (p ^ 5)) ^ 3 * Q5 p (k - 1) -
            ((p : ZMod (p ^ 5)) ^ 3 - (p : ZMod (p ^ 5)) ^ 4 * h5 p (k - 1))) = 0 := by
          push_cast
          have h1 := congrArg (fun z => (p : ZMod (p ^ 5)) * z) h2Q
          have h2 : 2 * (p : ZMod (p ^ 5)) ^ 3 * Q5 p (k - 1) =
              2 * (p : ZMod (p ^ 5)) ^ 3 - 2 * (p : ZMod (p ^ 5)) ^ 4 * h5 p (k - 1) := by
            calc _ = (p : ZMod (p ^ 5)) * (2 * (p : ZMod (p ^ 5)) ^ 2 * Q5 p (k - 1)) := by ring
              _ = (p : ZMod (p ^ 5)) * (2 * (p : ZMod (p ^ 5)) ^ 2 - 2 * (p : ZMod (p ^ 5)) ^ 3 * h5 p (k - 1) +
                  (p : ZMod (p ^ 5)) ^ 4 * (h5 p (k - 1) ^ 2 - 3 * h2_5 p (k - 1))) := h1
              _ = 2 * (p : ZMod (p ^ 5)) ^ 3 - 2 * (p : ZMod (p ^ 5)) ^ 4 * h5 p (k - 1) +
                  (p : ZMod (p ^ 5)) ^ 5 * (h5 p (k - 1) ^ 2 - 3 * h2_5 p (k - 1)) := by ring
              _ = _ := by rw [hp5, zero_mul, add_zero]
          linear_combination h2
        exact sub_eq_zero.mp ((unit_mul_eq_zero_iff hp (c := 2) (by decide) (by omega) _).mp h2p3)
      linear_combination -((k : ZMod (p ^ 5))⁻¹) ^ 2 * h2Q + 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 * hp3Q
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib]
    have s1 : ∑ k ∈ Icc 1 (p - 1), -2 * (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 =
        -2 * (p : ZMod (p ^ 5)) ^ 2 * H p 2 := by
      unfold H; rw [← mul_sum]
    have s2 : ∑ k ∈ Icc 1 (p - 1), 2 * (p : ZMod (p ^ 5)) ^ 3 * (((k : ZMod (p ^ 5))⁻¹) ^ 2 * h5 p (k - 1)) =
        2 * (p : ZMod (p ^ 5)) ^ 3 * S21_5 p := by
      unfold S21_5; rw [← mul_sum]
    have s3 : ∑ k ∈ Icc 1 (p - 1), 3 * (p : ZMod (p ^ 5)) ^ 3 * ((k : ZMod (p ^ 5))⁻¹) ^ 3 =
        3 * ((p : ZMod (p ^ 5)) ^ 3 * H p 3) := by
      unfold H; rw [← mul_sum]; ring
    have s4 : ∑ k ∈ Icc 1 (p - 1), (p : ZMod (p ^ 5)) ^ 4 * (((k : ZMod (p ^ 5))⁻¹) ^ 2 * h5 p (k - 1) ^ 2) =
        (p : ZMod (p ^ 5)) ^ 4 * T5 p := by
      unfold T5; rw [← mul_sum]
    have s5 : ∑ k ∈ Icc 1 (p - 1), 3 * (p : ZMod (p ^ 5)) ^ 4 * (((k : ZMod (p ^ 5))⁻¹) ^ 2 * h2_5 p (k - 1)) =
        3 * ((p : ZMod (p ^ 5)) ^ 4 * S22_5 p) := by
      unfold S22_5; rw [← mul_sum]; ring
    have s6 : ∑ k ∈ Icc 1 (p - 1), 3 * (p : ZMod (p ^ 5)) ^ 4 * (((k : ZMod (p ^ 5))⁻¹) ^ 3 * h5 p (k - 1)) =
        3 * ((p : ZMod (p ^ 5)) ^ 4 * S31_5 p) := by
      unfold S31_5; rw [← mul_sum]; ring
    rw [s1, s2, s3, s4, s5, s6, two_p3_S21_eq_three_p2_H2 hp hp7, p3_mul_H3_eq_zero hp hp7,
      p4_mul_T_eq_zero hp hp7, p4_mul_S22_eq_zero hp hp7, p4_mul_S31_eq_zero hp hp7]
    ring
  rw [show 1 + 2 * P5 p (p - 1) +
        ∑ k ∈ Icc 1 (p - 1), (p.choose k : ZMod (p ^ 5)) ^ 2 * ((p + k).choose k : ZMod (p ^ 5)) +
        (1 + ∑ k ∈ Icc 1 (p - 1), ((p - 1).choose k : ZMod (p ^ 5)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 5))) =
      2 + 2 * P5 p (p - 1) +
        ∑ k ∈ Icc 1 (p - 1), ((p.choose k : ZMod (p ^ 5)) ^ 2 * ((p + k).choose k : ZMod (p ^ 5)) +
          ((p - 1).choose k : ZMod (p ^ 5)) ^ 2 * ((p - 1 + k).choose k : ZMod (p ^ 5))) by
      rw [sum_add_distrib]; ring]
  rw [hsum, hQsum, Q5_p_sub_one hp (by omega)]
  have hP := P5_sub_one hp hp7
  linear_combination hP

private lemma aperyB_p_mod_p3 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (OMA.S_oeis_a357506.aperyB p : ZMod (p ^ 3)) = 3 := by
  let f : ZMod (p ^ 5) →+* ZMod (p ^ 3) :=
    ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3))
  have hBp : (OMA.S_oeis_a357506.aperyB p : ZMod (p ^ 5)) =
      1 + 2 * P5 p (p - 1) +
      ∑ k ∈ Icc 1 (p - 1), (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 *
        (1 + (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) * Q5 p (k - 1) := by
    unfold OMA.S_oeis_a357506.aperyB
    have hr : range (p + 1) = insert 0 (insert p (Icc 1 (p - 1))) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    push_cast
    rw [hr, sum_insert (by simp only [mem_insert, mem_Icc]; omega), sum_insert (by simp only [mem_Icc]; omega)]
    simp only [Nat.choose_zero_right, Nat.add_zero, Nat.cast_one, one_pow, one_mul,
      Nat.choose_self, show p + p = 2 * p by omega]
    rw [choose_two_mul_p hp]
    rw [sum_congr rfl fun k hk => choose_p_term hp hk]
    ring
  have hcast := congrArg f hBp
  rw [map_natCast] at hcast
  rw [hcast, map_add, map_add, map_one, map_mul, map_ofNat]
  have hp3_0 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hp4_0 : (p : ZMod (p ^ 3)) ^ 4 = 0 := by
    rw [show (p : ZMod (p ^ 3)) ^ 4 = (p : ZMod (p ^ 3)) ^ 3 * p by ring, hp3_0, zero_mul]
  have hp2H2 : (p : ZMod (p ^ 3)) ^ 2 * f (H p 2) = 0 := by
    have : NeZero (p ^ 5) := ⟨pow_ne_zero 5 hp.ne_zero⟩
    have hval : (((H p 2).val : ℕ) : ZMod p) = 0 := by
      rw [← ZMod.cast_natCast (dvd_pow_self p (by decide : 5 ≠ 0)) (H p 2).val,
        ZMod.natCast_zmod_val, cast_H hp, Hp_eq_zero hp (by decide) (by omega)]
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (H p 2).val p).mp hval
    have hH2 : H p 2 = (p : ZMod (p ^ 5)) * (t : ZMod (p ^ 5)) := by
      rw [← ZMod.natCast_zmod_val (H p 2), ht, Nat.cast_mul]
    rw [hH2, map_mul, map_natCast, ← mul_assoc, show (p : ZMod (p ^ 3)) ^ 2 * p = (p : ZMod (p ^ 3)) ^ 3 by ring,
      hp3_0, zero_mul]
  have hfP : f (P5 p (p - 1)) = 1 := by
    have hP := congrArg f (P5_sub_one hp hp7)
    rw [map_sub, map_one, map_neg, map_mul, map_pow, map_natCast, hp2H2, neg_zero] at hP
    exact sub_eq_zero.mp hP
  have hfsum : f (∑ k ∈ Icc 1 (p - 1), (p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 *
        (1 + (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) * Q5 p (k - 1)) = 0 := by
    rw [map_sum]
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        f ((p : ZMod (p ^ 5)) ^ 2 * ((k : ZMod (p ^ 5))⁻¹) ^ 2 *
          (1 + (p : ZMod (p ^ 5)) * (k : ZMod (p ^ 5))⁻¹) * Q5 p (k - 1)) =
        (p : ZMod (p ^ 3)) ^ 2 * (f ((k : ZMod (p ^ 5))⁻¹)) ^ 2 := by
      intro k _
      have h2Q := congrArg f (two_p2_Q5_eq hp (k - 1))
      simp only [map_mul, map_ofNat, map_pow, map_natCast, map_sub, map_add, hp3_0, hp4_0,
        zero_mul, mul_zero, sub_zero] at h2Q
      have hf2Q : f ((p : ZMod (p ^ 5)) ^ 2 * Q5 p (k - 1)) = (p : ZMod (p ^ 3)) ^ 2 := by
        have h2 : ((2 : ℕ) : ZMod (p ^ 3)) * (f ((p : ZMod (p ^ 5)) ^ 2 * Q5 p (k - 1)) - (p : ZMod (p ^ 3)) ^ 2) = 0 := by
          push_cast
          simp only [map_mul, map_pow, map_natCast] at h2Q ⊢
          linear_combination h2Q
        exact sub_eq_zero.mp ((unit_mul_eq_zero_iff hp (c := 2) (by decide) (by omega) _).mp h2)
      simp only [map_mul, map_pow, map_natCast, map_add, map_one]
      have hsub : (p : ZMod (p ^ 3)) ^ 2 * f (k : ZMod (p ^ 5))⁻¹ ^ 2 *
          (1 + (p : ZMod (p ^ 3)) * f (k : ZMod (p ^ 5))⁻¹) * f (Q5 p (k - 1)) =
          (f ((p : ZMod (p ^ 5)) ^ 2 * Q5 p (k - 1))) * f (k : ZMod (p ^ 5))⁻¹ ^ 2 +
          (p : ZMod (p ^ 3)) ^ 3 * f (k : ZMod (p ^ 5))⁻¹ ^ 3 * f (Q5 p (k - 1)) := by
        simp only [map_mul, map_pow, map_natCast]; ring
      rw [hsub, hf2Q, hp3_0, zero_mul, zero_mul, add_zero]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hfH : (p : ZMod (p ^ 3)) ^ 2 * ∑ k ∈ Icc 1 (p - 1), f (k : ZMod (p ^ 5))⁻¹ ^ 2 =
        (p : ZMod (p ^ 3)) ^ 2 * f (H p 2) := by
      unfold H; rw [map_sum]; congr 1; exact sum_congr rfl fun k _ => by rw [map_pow]
    rw [hfH, hp2H2]
  rw [hfP, hfsum]
  ring

private lemma mod_p5_of_prime_ge_7 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    OMA.S_oeis_a357506.a p ≡ 27 [MOD p ^ 5] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold OMA.S_oeis_a357506.a
  push_cast
  have hsum := aperyB_sum_eq_four hp hp7
  have hBp3 := aperyB_p_mod_p3 hp hp7
  have hu : ((p ^ 3 : ℕ) : ℤ) ∣ (OMA.S_oeis_a357506.aperyB p : ℤ) - 3 := by
    have hZ : (((OMA.S_oeis_a357506.aperyB p : ℤ) - 3 : ℤ) : ZMod (p ^ 3)) = 0 := by
      push_cast; rw [hBp3, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
  have hBm3 : (OMA.S_oeis_a357506.aperyB (p - 1) : ZMod (p ^ 3)) = 1 := by
    let f : ZMod (p ^ 5) →+* ZMod (p ^ 3) :=
      ZMod.castHom (pow_dvd_pow p (by decide : 3 ≤ 5)) (ZMod (p ^ 3))
    have hf := congrArg f hsum
    simp only [map_add, map_natCast, map_ofNat] at hf
    rw [hBp3] at hf
    linear_combination hf
  have hv : ((p ^ 3 : ℕ) : ℤ) ∣ (OMA.S_oeis_a357506.aperyB (p - 1) : ℤ) - 1 := by
    have hZ : (((OMA.S_oeis_a357506.aperyB (p - 1) : ℤ) - 1 : ℤ) : ZMod (p ^ 3)) = 0 := by
      push_cast; rw [hBm3, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ
  obtain ⟨u, hu'⟩ := hu
  obtain ⟨v, hv'⟩ := hv
  have hBu : (OMA.S_oeis_a357506.aperyB p : ZMod (p ^ 5)) = 3 + (p : ZMod (p ^ 5)) ^ 3 * (u : ZMod (p ^ 5)) := by
    have hZ := congrArg (fun z : ℤ => (z : ZMod (p ^ 5))) hu'
    push_cast at hZ
    linear_combination hZ
  have hBv : (OMA.S_oeis_a357506.aperyB (p - 1) : ZMod (p ^ 5)) = 1 + (p : ZMod (p ^ 5)) ^ 3 * (v : ZMod (p ^ 5)) := by
    have hZ := congrArg (fun z : ℤ => (z : ZMod (p ^ 5))) hv'
    push_cast at hZ
    linear_combination hZ
  have huv : (p : ZMod (p ^ 5)) ^ 3 * (u : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) ^ 3 * (v : ZMod (p ^ 5)) = 0 := by
    linear_combination hsum - hBu - hBv
  have hp5 := p5_eq_zero p
  have hp6 : (p : ZMod (p ^ 5)) ^ 6 = 0 := by
    rw [show (p : ZMod (p ^ 5)) ^ 6 = (p : ZMod (p ^ 5)) ^ 5 * p by ring, hp5, zero_mul]
  have hp9 : (p : ZMod (p ^ 5)) ^ 9 = 0 := by
    rw [show (p : ZMod (p ^ 5)) ^ 9 = (p : ZMod (p ^ 5)) ^ 6 * (p : ZMod (p ^ 5)) ^ 3 by ring, hp6, zero_mul]
  have hp12 : (p : ZMod (p ^ 5)) ^ 12 = 0 := by
    rw [show (p : ZMod (p ^ 5)) ^ 12 = (p : ZMod (p ^ 5)) ^ 6 * (p : ZMod (p ^ 5)) ^ 6 by ring, hp6, zero_mul]
  rw [hBu, hBv]
  calc (3 + (p : ZMod (p ^ 5)) ^ 3 * (u : ZMod (p ^ 5))) ^ 3 * (1 + (p : ZMod (p ^ 5)) ^ 3 * (v : ZMod (p ^ 5)))
      = 27 + 27 * ((p : ZMod (p ^ 5)) ^ 3 * (u : ZMod (p ^ 5)) + (p : ZMod (p ^ 5)) ^ 3 * (v : ZMod (p ^ 5))) +
        (9 * (u : ZMod (p ^ 5)) ^ 2 + 27 * (u : ZMod (p ^ 5)) * (v : ZMod (p ^ 5))) * (p : ZMod (p ^ 5)) ^ 6 +
        ((u : ZMod (p ^ 5)) ^ 3 + 9 * (u : ZMod (p ^ 5)) ^ 2 * (v : ZMod (p ^ 5))) * (p : ZMod (p ^ 5)) ^ 9 +
        (u : ZMod (p ^ 5)) ^ 3 * (v : ZMod (p ^ 5)) * (p : ZMod (p ^ 5)) ^ 12 := by ring
    _ = 27 := by rw [huv, hp6, hp9, hp12]; ring

end OMA.P_oeis_a357506_R1_H1

theorem OMA.solution : OMA.R_oeis_a357506_R1.H1 := by
  intro p hp hp3
  by_cases hp7 : 7 ≤ p
  · exact OMA.P_oeis_a357506_R1_H1.mod_p5_of_prime_ge_7 hp hp7
  · have hcases : p = 3 ∨ p = 5 := by
      have := hp.two_le
      rcases Nat.eq_or_lt_of_le hp3 with rfl | h4
      · exact Or.inl rfl
      · have h5 : p = 4 ∨ p = 5 ∨ p = 6 := by omega
        rcases h5 with rfl | rfl | rfl
        · exfalso; exact absurd hp (by decide)
        · exact Or.inr rfl
        · exfalso; exact absurd hp (by decide)
    rcases hcases with rfl | rfl
    · decide
    · decide
