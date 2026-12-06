import OMAStatements.S_mo_484164
import Mathlib

namespace P484164

open OMA.S_mo_484164

lemma ev_single {K : Type} [Field K] (u : Kˣ × Kˣ) (m : ℤ × ℤ) (r : K) :
    evaluate u (AddMonoidAlgebra.single m r) = r * ((u.1 : K) ^ m.1 * (u.2 : K) ^ m.2) := by
  unfold evaluate
  rw [AddMonoidAlgebra.lift_single]
  rfl

lemma mem_point {K : Type} [Field K] (u : Kˣ × Kˣ) (p : Laurent K) :
    p ∈ point u ↔ evaluate u p = 0 := by
  unfold point
  rw [RingHom.mem_ker]
  rfl

lemma point_max {K : Type} [Field K] (u : Kˣ × Kˣ) : (point u).IsMaximal := by
  unfold point
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  refine ⟨AddMonoidAlgebra.single 0 c, ?_⟩
  change evaluate u (AddMonoidAlgebra.single 0 c) = c
  rw [ev_single]
  simp

lemma hind (m n : ℤ) (h : (2 : ℂ) ^ m * (3 : ℂ) ^ n = 1) : m = 0 ∧ n = 0 := by
  have hq : ((2 : ℚ) ^ m * (3 : ℚ) ^ n) = 1 := by
    have hc : (((2 : ℚ) ^ m * (3 : ℚ) ^ n : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by
      push_cast
      exact h
    exact Rat.cast_injective hc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have v2 := congrArg (padicValRat 2) hq
  have v3 := congrArg (padicValRat 3) hq
  have h2 : (2 : ℚ) ^ m ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h3 : (3 : ℚ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [padicValRat.mul h2 h3, padicValRat.zpow, padicValRat.zpow] at v2 v3
  have a22 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  have a33 : padicValRat 3 (3 : ℚ) = 1 := by simpa using padicValRat.self (p := 3) (by norm_num)
  have a23 : padicValRat 2 (3 : ℚ) = 0 := by
    have := padicValRat.of_nat (p := 2) (n := 3)
    simp only [Nat.cast_ofNat] at this
    rw [this, padicValNat_primes (by norm_num)]
    simp
  have a32 : padicValRat 3 (2 : ℚ) = 0 := by
    have := padicValRat.of_nat (p := 3) (n := 2)
    simp only [Nat.cast_ofNat] at this
    rw [this, padicValNat_primes (by norm_num)]
    simp
  rw [a22, a23] at v2
  rw [a32, a33] at v3
  simp at v2 v3
  exact ⟨v2, v3⟩

noncomputable def a0 : ℂˣ × ℂˣ := (Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero)

noncomputable def uk (k : ℕ) : ℂˣ × ℂˣ := (1, Units.mk0 ((k : ℂ) + 1) (Nat.cast_add_one_ne_zero k))

noncomputable def f0 : Laurent ℂ := AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 0) 1
noncomputable def g0 : Laurent ℂ := AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 0) 2
noncomputable def y0 (c : ℂ) : Laurent ℂ :=
  AddMonoidAlgebra.single (0, 1) 1 - AddMonoidAlgebra.single (0, 0) c

lemma ev_f0 (u : ℂˣ × ℂˣ) : evaluate u f0 = (u.1 : ℂ) - 1 := by
  unfold f0; rw [map_sub, ev_single, ev_single]; simp
lemma ev_g0 (u : ℂˣ × ℂˣ) : evaluate u g0 = (u.1 : ℂ) - 2 := by
  unfold g0; rw [map_sub, ev_single, ev_single]; simp
lemma ev_y0 (u : ℂˣ × ℂˣ) (c : ℂ) : evaluate u (y0 c) = (u.2 : ℂ) - c := by
  unfold y0; rw [map_sub, ev_single, ev_single]; simp

lemma card_f0 : 1 < f0.coeff.support.card := by
  rw [Finset.one_lt_card]
  refine ⟨(1, 0), ?_, (0, 0), ?_, by simp⟩ <;>
    simp [f0, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma card_g0 : 1 < g0.coeff.support.card := by
  rw [Finset.one_lt_card]
  refine ⟨(1, 0), ?_, (0, 0), ?_, by simp⟩ <;>
    simp [g0, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma part1 : ∀ (K : Type) [Field K] [IsAlgClosed K] (u v : Kˣ × Kˣ),
    fullOrbit u = fullOrbit v := by
  intro K _ _ u v
  ext P
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b * u * v⁻¹, by simp only [inv_mul_cancel_right]⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b * v * u⁻¹, by simp only [inv_mul_cancel_right]⟩

lemma part2 : ¬ FiniteFixedOrbits := by
  intro H
  unfold FiniteFixedOrbits at H
  have hfin := H ℂ a0 (fun m n h => hind m n (by simpa [a0] using h)) f0 g0 card_f0 card_g0
  refine (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => orbit a0 (uk k)) ?_ ?_) hfin
  · intro k k' h
    have hm : point (uk k) ∈ orbit a0 (uk k') := by
      have : point (uk k) ∈ orbit a0 (uk k) := ⟨0, by simp⟩
      simpa [h] using this
    obtain ⟨m, hm⟩ := hm
    have e1 : f0 ∈ point (uk k) := by
      rw [mem_point, ev_f0]; simp [uk]
    rw [← hm, mem_point, ev_f0] at e1
    have e1' : (2 : ℂ) ^ m * (3 : ℂ) ^ (0 : ℤ) = 1 := by
      simp [a0, uk] at e1
      simp
      linear_combination e1
    obtain ⟨rfl, -⟩ := hind m 0 e1'
    have e2 : y0 ((k : ℂ) + 1) ∈ point (uk k) := by
      rw [mem_point, ev_y0]; simp [uk]
    rw [← hm, mem_point, ev_y0] at e2
    simp [uk] at e2
    exact_mod_cast (sub_eq_zero.mp e2).symm
  · intro k
    refine ⟨?_, uk k, rfl, ⟨point (uk k), ⟨0, by simp⟩, ?_⟩, ⟨point (a0 * uk k), ⟨1, by simp⟩, ?_⟩⟩
    · rintro P ⟨m, rfl⟩
      exact point_max _
    · rw [mem_point, ev_f0]; simp [uk]
    · rw [mem_point, ev_g0]; simp [uk, a0]

end P484164

theorem OMA.solution : type_of% @OMA.S_mo_484164.main :=
  ⟨P484164.part1, P484164.part2⟩
