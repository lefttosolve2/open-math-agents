import OMAStatements.S_mo_221091
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic

/-!
# Proof of MathOverflow 221091: Properties of Higman's group

We prove all five parts of `OMA.S_mo_221091.main` for Higman's group
`HigmanGroup = PresentedGroup (Set.range higmanRel)`:
1. Defining relations `a_i a_{i+1} a_i⁻¹ = a_{i+1}^2`.
2. Iterated conjugation power law `a_i^k a_{i+1} a_i⁻^k = a_{i+1}^{2^k}`.
3. Cyclic kernel collapse for any group homomorphism `φ : HigmanGroup →* K`.
4. Trivial abelianization (`CommGroup` target).
5. Higman's theorem (1951): no non-trivial finite quotients (`Fintype` group target),
   via the smallest-prime-divisor argument on generator orders and Fermat's Little Theorem.
-/

namespace OMA.P_mo_221091

open OMA.S_mo_221091

private lemma higman_rel_eq (i : Fin 4) :
    higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ = higmanGen (i + 1) ^ 2 := by
  have hmem : higmanRel i ∈ Subgroup.normalClosure (Set.range higmanRel) :=
    Subgroup.subset_normalClosure ⟨i, rfl⟩
  have h1 : PresentedGroup.mk (Set.range higmanRel) (higmanRel i) = 1 :=
    (QuotientGroup.eq_one_iff (higmanRel i)).mpr hmem
  have h2 : higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ * (higmanGen (i + 1) ^ 2)⁻¹ = 1 := by
    simpa [higmanGen, higmanRel, PresentedGroup.of, map_mul, map_inv, map_pow] using h1
  exact mul_inv_eq_one.mp h2

private lemma higman_conj_pow (i : Fin 4) (k : ℕ) :
    higmanGen i ^ k * higmanGen (i + 1) * (higmanGen i ^ k)⁻¹ = higmanGen (i + 1) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        higmanGen i ^ (k + 1) * higmanGen (i + 1) * (higmanGen i ^ (k + 1))⁻¹ =
          higmanGen i * (higmanGen i ^ k * higmanGen (i + 1) * (higmanGen i ^ k)⁻¹) *
            (higmanGen i)⁻¹ := by
      rw [pow_succ', mul_inv_rev]
      group
    rw [hstep, ih]
    have hconj :
        ∀ (a b : HigmanGroup) (m : ℕ), a * b ^ m * a⁻¹ = (a * b * a⁻¹) ^ m := by
      intro a b m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hsplit : a * (b ^ m * b) * a⁻¹ = (a * b ^ m * a⁻¹) * (a * b * a⁻¹) := by
          group
        rw [pow_succ, hsplit, ihm, ← pow_succ]
    rw [hconj, higman_rel_eq i, ← pow_mul, pow_succ, Nat.mul_comm]

private lemma eq_one_of_sq_eq_self {K : Type} [Group K] {x : K} (hx : x = x ^ 2) : x = 1 := by
  have h : x * 1 = x * x := by
    simpa [pow_two] using hx
  exact (mul_left_cancel h).symm

private lemma higman_cyclic_collapse {K : Type} [Group K] (φ : HigmanGroup →* K)
    (hi : ∃ i : Fin 4, φ (higmanGen i) = 1) : ∀ g : HigmanGroup, φ g = 1 := by
  have hnext : ∀ j : Fin 4, φ (higmanGen j) = 1 → φ (higmanGen (j + 1)) = 1 := by
    intro j hj
    have hrel := congrArg φ (higman_rel_eq j)
    simp only [map_mul, map_inv, map_pow, hj, one_mul, inv_one, mul_one] at hrel
    exact eq_one_of_sq_eq_self hrel
  rcases hi with ⟨i, hi0⟩
  have hi1 : φ (higmanGen (i + 1)) = 1 := hnext i hi0
  have hi2 : φ (higmanGen (i + 2)) = 1 := by
    simpa [add_assoc] using hnext (i + 1) hi1
  have hi3 : φ (higmanGen (i + 3)) = 1 := by
    simpa [add_assoc] using hnext (i + 2) hi2
  have hall : ∀ j : Fin 4, φ (higmanGen j) = 1 := by
    intro j
    fin_cases i <;> fin_cases j <;> simp_all
  let ψ : FreeGroup (Fin 4) →* K := φ.comp (PresentedGroup.mk (Set.range higmanRel))
  have hψ : ∀ w : FreeGroup (Fin 4), ψ w = 1 := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => exact ψ.map_one
    | of a => simpa [ψ, higmanGen, PresentedGroup.of] using hall a
    | inv_of a =>
      have ha : ψ (FreeGroup.of a) = 1 := by
        simpa [ψ, higmanGen, PresentedGroup.of] using hall a
      rw [map_inv, ha, inv_one]
    | mul x y hx hy => rw [map_mul, hx, hy, mul_one]
  intro g
  refine QuotientGroup.induction_on g ?_
  intro w
  exact hψ w

private lemma higman_comm_trivial {A : Type} [CommGroup A] (φ : HigmanGroup →* A) :
    ∀ g : HigmanGroup, φ g = 1 := by
  have hrel := congrArg φ (higman_rel_eq 0)
  simp only [map_mul, map_inv, map_pow] at hrel
  have hcomm : φ (higmanGen 0) * φ (higmanGen (0 + 1)) * (φ (higmanGen 0))⁻¹ =
      φ (higmanGen (0 + 1)) := by
    rw [mul_comm (φ (higmanGen 0)) (φ (higmanGen (0 + 1))), mul_assoc, mul_inv_cancel, mul_one]
  rw [hcomm] at hrel
  exact higman_cyclic_collapse φ ⟨0 + 1, eq_one_of_sq_eq_self hrel⟩

private lemma orderOf_conj_eq {H : Type} [Group H] (c y : H) :
    orderOf (c * y * c⁻¹) = orderOf y := by
  have hpow : ∀ n : ℕ, (c * y * c⁻¹) ^ n = c * y ^ n * c⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ, ihn, pow_succ]
      group
  refine Nat.dvd_antisymm ?_ ?_
  · refine orderOf_dvd_iff_pow_eq_one.mpr ?_
    rw [hpow, pow_orderOf_eq_one]
    group
  · refine orderOf_dvd_iff_pow_eq_one.mpr ?_
    have h1 : (c * y * c⁻¹) ^ orderOf (c * y * c⁻¹) = 1 := pow_orderOf_eq_one (c * y * c⁻¹)
    rw [hpow] at h1
    have h2 : c⁻¹ * (c * y ^ orderOf (c * y * c⁻¹) * c⁻¹) * c = c⁻¹ * 1 * c :=
      congrArg (fun z => c⁻¹ * z * c) h1
    simpa [mul_assoc] using h2

private lemma higman_finite_trivial {H : Type} [Group H] [Fintype H] (φ : HigmanGroup →* H) :
    ∀ g : HigmanGroup, φ g = 1 := by
  let x : Fin 4 → H := fun i => φ (higmanGen i)
  let m : Fin 4 → ℕ := fun i => orderOf (x i)
  have hm_pos : ∀ i : Fin 4, 0 < m i := fun i => orderOf_pos (x i)
  let N : ℕ := m 0 * m 1 * m 2 * m 3
  have hm_dvd_N : ∀ i : Fin 4, m i ∣ N := by
    intro i
    fin_cases i
    · exact ⟨m 1 * m 2 * m 3, by simp [N, mul_assoc]⟩
    · exact ⟨m 0 * m 2 * m 3, by simp [N]; ring⟩
    · exact ⟨m 0 * m 1 * m 3, by simp [N]; ring⟩
    · exact ⟨m 0 * m 1 * m 2, by simp [N]; ring⟩
  by_cases hN1 : N = 1
  · have hm0 : m 0 = 1 := Nat.eq_one_of_dvd_one (hN1 ▸ hm_dvd_N 0)
    have hx0 : x 0 = 1 := by
      have hpow : x 0 ^ m 0 = 1 := pow_orderOf_eq_one (x 0)
      simpa [hm0] using hpow
    exact higman_cyclic_collapse φ ⟨0, hx0⟩
  · exfalso
    let p : ℕ := N.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hN1
    have hp_dvd_N : p ∣ N := Nat.minFac_dvd N
    have hex : ∃ j : Fin 4, p ∣ m j := by
      have h12 : p ∣ m 0 * m 1 * m 2 ∨ p ∣ m 3 := hp.dvd_mul.mp hp_dvd_N
      rcases h12 with h12 | h3
      · have h01 : p ∣ m 0 * m 1 ∨ p ∣ m 2 := hp.dvd_mul.mp h12
        rcases h01 with h01 | h2
        · have h0 : p ∣ m 0 ∨ p ∣ m 1 := hp.dvd_mul.mp h01
          rcases h0 with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    rcases hex with ⟨j, hp_dvd_mj⟩
    let i : Fin 4 := j - 1
    have hij : i + 1 = j := sub_add_cancel j 1
    have hp_dvd_mi1 : p ∣ m (i + 1) := hij ▸ hp_dvd_mj
    have hconj : x i * x (i + 1) * (x i)⁻¹ = x (i + 1) ^ 2 := by
      simpa [x, map_mul, map_inv, map_pow] using congrArg φ (higman_rel_eq i)
    have hord_sq : orderOf (x (i + 1) ^ 2) = m (i + 1) := by
      rw [← hconj]
      exact orderOf_conj_eq (x i) (x (i + 1))
    have hord_div : m (i + 1) / Nat.gcd (m (i + 1)) 2 = m (i + 1) := by
      rw [← orderOf_pow' (x (i + 1)) (by norm_num : 2 ≠ 0)]
      exact hord_sq
    have hgcd : Nat.gcd (m (i + 1)) 2 = 1 := by
      by_contra hne
      have hle : Nat.gcd (m (i + 1)) 2 ≤ 2 := Nat.gcd_le_right (m (i + 1)) (by norm_num)
      have hpos_gcd : 0 < Nat.gcd (m (i + 1)) 2 := Nat.gcd_pos_of_pos_right (m (i + 1)) (by norm_num)
      have h2 : Nat.gcd (m (i + 1)) 2 = 2 := by omega
      rw [h2] at hord_div
      have hm_pos_i1 : 0 < m (i + 1) := hm_pos (i + 1)
      omega
    have hp_ne_2 : p ≠ 2 := by
      intro h2
      rw [h2] at hp_dvd_mi1
      have h2_dvd_gcd : 2 ∣ Nat.gcd (m (i + 1)) 2 := Nat.dvd_gcd hp_dvd_mi1 (dvd_refl 2)
      rw [hgcd] at h2_dvd_gcd
      omega
    have hp_gt_2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp_ne_2)
    have hpow_conj : x i ^ m i * x (i + 1) * (x i ^ m i)⁻¹ = x (i + 1) ^ (2 ^ m i) := by
      simpa [x, map_mul, map_inv, map_pow] using congrArg φ (higman_conj_pow i (m i))
    have hxi_pow : x i ^ m i = 1 := pow_orderOf_eq_one (x i)
    rw [hxi_pow, one_mul, inv_one, mul_one] at hpow_conj
    have hone_le : 1 ≤ 2 ^ m i := Nat.one_le_two_pow
    have hpow_sub : x (i + 1) ^ (2 ^ m i - 1) = 1 := by
      have hmul : x (i + 1) ^ (2 ^ m i - 1) * x (i + 1) = 1 * x (i + 1) := by
        rw [← pow_succ, Nat.sub_add_cancel hone_le, ← hpow_conj, one_mul]
      exact mul_right_cancel hmul
    have hmi1_dvd : m (i + 1) ∣ 2 ^ m i - 1 := orderOf_dvd_iff_pow_eq_one.mpr hpow_sub
    have hp_dvd_pow : p ∣ 2 ^ m i - 1 := dvd_trans hp_dvd_mi1 hmi1_dvd
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hz_pow : (2 : ZMod p) ^ m i = 1 := by
      have hzero : ((2 ^ m i - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff (2 ^ m i - 1) p).mpr hp_dvd_pow
      rw [Nat.cast_sub hone_le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hzero
      exact sub_eq_zero.mp hzero
    let d : ℕ := orderOf (2 : ZMod p)
    have hd_dvd_mi : d ∣ m i := orderOf_dvd_iff_pow_eq_one.mpr hz_pow
    have h2_ne_0 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
      omega
    have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne_0
    have hd_dvd_p1 : d ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hflt
    have hd_ne_1 : d ≠ 1 := by
      intro hd1
      have h2_eq_1 : (2 : ZMod p) = 1 := by
        have hpow : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
        simpa [hd1] using hpow
      have hzero : ((1 : ℕ) : ZMod p) = 0 := by
        have h1 : (1 : ZMod p) = 0 := by
          rw [← sub_eq_zero.mpr h2_eq_1]
          ring
        rw [Nat.cast_one]
        exact h1
      have hdiv : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp hzero
      exact hp.not_dvd_one hdiv
    let q : ℕ := d.minFac
    have hq : Nat.Prime q := Nat.minFac_prime hd_ne_1
    have hq_dvd_d : q ∣ d := Nat.minFac_dvd d
    have hq_dvd_p1 : q ∣ p - 1 := dvd_trans hq_dvd_d hd_dvd_p1
    have hq_le_p1 : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt (by omega)) hq_dvd_p1
    have hq_lt_p : q < p := by omega
    have hq_dvd_N : q ∣ N := dvd_trans (dvd_trans hq_dvd_d hd_dvd_mi) (hm_dvd_N i)
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hq_dvd_N
    omega

end OMA.P_mo_221091

theorem OMA.solution : type_of% @OMA.S_mo_221091.main := by
  refine ⟨OMA.P_mo_221091.higman_rel_eq, OMA.P_mo_221091.higman_conj_pow, ?_, ?_, ?_⟩
  · intro K _ φ hi g
    exact OMA.P_mo_221091.higman_cyclic_collapse φ hi g
  · intro A _ φ g
    exact OMA.P_mo_221091.higman_comm_trivial φ g
  · intro H _ _ φ g
    exact OMA.P_mo_221091.higman_finite_trivial φ g
