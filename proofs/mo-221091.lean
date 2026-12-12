import OMAStatements.S_mo_221091
import Mathlib

-- Problem: mo-221091
-- Upstream: https://mathoverflow.net/questions/221091
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_221091

open OMA.S_mo_221091

theorem generator_relation (i : Fin 4) :
    higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ = higmanGen (i + 1) ^ 2 := by
  have h := PresentedGroup.one_of_mem (Set.mem_range_self (f := higmanRel) i)
  apply eq_of_mul_inv_eq_one
  simpa only [higmanRel, higmanGen, PresentedGroup.of, map_mul, map_inv, map_pow] using h

theorem conjugate_pow {G : Type*} [Group G] {a b : G}
    (h : a * b * a⁻¹ = b ^ 2) (k : ℕ) :
    a ^ k * b * (a ^ k)⁻¹ = b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      a ^ (k + 1) * b * (a ^ (k + 1))⁻¹ =
          a * (a ^ k * b * (a ^ k)⁻¹) * a⁻¹ := by
        simp only [pow_succ' a, mul_inv_rev, mul_assoc]
      _ = b ^ (2 ^ (k + 1)) := by
        rw [ih, ← conj_pow, h, ← pow_mul, pow_succ']

theorem image_relation {K : Type*} [Group K] (φ : HigmanGroup →* K) (i : Fin 4) :
    φ (higmanGen i) * φ (higmanGen (i + 1)) * (φ (higmanGen i))⁻¹ =
      φ (higmanGen (i + 1)) ^ 2 := by
  simpa only [map_mul, map_inv, map_pow] using congrArg φ (generator_relation i)

theorem eq_one_of_eq_sq {G : Type*} [Group G] {b : G} (h : b = b ^ 2) : b = 1 := by
  apply mul_left_cancel (a := b)
  simpa only [pow_two, mul_one] using h.symm

theorem image_eq_one {K : Type*} [Group K] (φ : HigmanGroup →* K)
    (h : ∃ i : Fin 4, φ (higmanGen i) = 1) (g : HigmanGroup) : φ g = 1 := by
  obtain ⟨i, hi⟩ := h
  have next (j : Fin 4) (hj : φ (higmanGen j) = 1) :
      φ (higmanGen (j + 1)) = 1 := by
    apply eq_one_of_eq_sq
    simpa [hj] using image_relation φ j
  have h₁ := next i hi
  have h₂ := next (i + 1) h₁
  have h₃ := next (i + 1 + 1) h₂
  apply MonoidHom.mem_ker.mp
  apply PresentedGroup.generated_by (Set.range higmanRel) φ.ker
  intro j
  apply MonoidHom.mem_ker.mpr
  change φ (higmanGen j) = 1
  fin_cases i <;> fin_cases j <;> first | exact hi | exact h₁ | exact h₂ | exact h₃

theorem finite_generators_eq_one {G : Type*} [Group G] [Finite G] (v : Fin 4 → G)
    (h : ∀ i, v i * v (i + 1) * (v i)⁻¹ = v (i + 1) ^ 2) (j : Fin 4) :
    v j = 1 := by
  classical
  by_contra hj
  have hex : ∃ p : ℕ, p.Prime ∧ ∃ i, p ∣ orderOf (v i) := by
    have hj' : orderOf (v j) ≠ 1 := fun he => hj (orderOf_eq_one_iff.mp he)
    exact ⟨_, Nat.minFac_prime hj', j, Nat.minFac_dvd _⟩
  let p := Nat.find hex
  obtain ⟨hp, i, hi⟩ := Nat.find_spec hex
  change p.Prime at hp
  change p ∣ orderOf (v i) at hi
  let : Fact p.Prime := ⟨hp⟩
  let a := v (i - 1)
  have hconj : a * v i * a⁻¹ = v i ^ 2 := by
    simpa only [a, sub_add_cancel] using h (i - 1)
  have hpow : v i ^ (2 ^ orderOf a) = v i := by
    simpa only [pow_orderOf_eq_one, inv_one, one_mul, mul_one] using
      (conjugate_pow hconj (orderOf a)).symm
  have hmod : 2 ^ orderOf a ≡ 1 [MOD orderOf (v i)] :=
    pow_eq_pow_iff_modEq.mp (hpow.trans (pow_one _).symm)
  have htwo : (2 : ZMod p) ^ orderOf a = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hmod.of_dvd hi)
  have hzero : (2 : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (orderOf_pos a).ne'] at htwo
    exact zero_ne_one htwo
  have hne : (2 : ZMod p) ≠ 1 := by
    intro he
    rw [show (2 : ZMod p) = 1 + 1 by norm_num] at he
    exact one_ne_zero (add_left_cancel (he.trans (add_zero _).symm))
  let d := orderOf (2 : ZMod p)
  have hd : d ≠ 1 := fun he => hne (orderOf_eq_one_iff.mp he)
  have hd₁ : d ∣ orderOf a := orderOf_dvd_iff_pow_eq_one.mpr htwo
  have hd₂ : d ∣ p - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hzero)
  have hlt : d.minFac < p := by
    have hle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1) hd₂
    exact lt_of_le_of_lt (Nat.minFac_le (Nat.pos_of_dvd_of_pos hd₁ (orderOf_pos a)))
      (lt_of_le_of_lt hle (Nat.sub_lt hp.pos (by decide)))
  exact (Nat.find_min hex hlt) ⟨Nat.minFac_prime hd, i - 1,
    (Nat.minFac_dvd d).trans hd₁⟩

end OMA.Aux_mo_221091

open OMA.S_mo_221091 OMA.Aux_mo_221091 in
theorem OMA.solution : type_of% @OMA.S_mo_221091.main := by
  refine ⟨generator_relation, ?_, ?_, ?_, ?_⟩
  · intro i k
    exact conjugate_pow (generator_relation i) k
  · intro K _ φ h g
    exact image_eq_one φ h g
  · intro A _ φ g
    apply image_eq_one φ _ g
    refine ⟨(0 : Fin 4) + 1, eq_one_of_eq_sq ?_⟩
    simpa only [mul_comm (φ (higmanGen 0)), mul_assoc, inv_mul_cancel, mul_one] using
      image_relation φ 0
  · intro H _ _ φ g
    exact image_eq_one φ ⟨0, finite_generators_eq_one
      (fun i => φ (higmanGen i)) (image_relation φ) 0⟩ g
