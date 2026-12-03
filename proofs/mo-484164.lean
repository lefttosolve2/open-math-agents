import OMAStatements.S_mo_484164
import Mathlib

open OMA.S_mo_484164

lemma OMA.h_eval_single {K : Type} [Field K] (u : Kˣ × Kˣ) (i j : ℤ) (c : K) :
    evaluate u (AddMonoidAlgebra.single (i, j) c) = c * ((u.1 : K)^i * (u.2 : K)^j) := by
  unfold evaluate
  rw [AddMonoidAlgebra.lift_single]
  rfl

lemma OMA.h_mem_point {K : Type} [Field K] (u : Kˣ × Kˣ) (f : Laurent K) :
    f ∈ point u ↔ evaluate u f = 0 := by
  unfold point
  rw [RingHom.mem_ker]
  rfl

lemma OMA.h_point_isMaximal {K : Type} [Field K] (u : Kˣ × Kˣ) : (point u).IsMaximal := by
  unfold point
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  refine ⟨AddMonoidAlgebra.single (0, 0) c, ?_⟩
  change evaluate u (AddMonoidAlgebra.single (0, 0) c) = c
  rw [OMA.h_eval_single]
  simp

lemma OMA.h_point_injective {K : Type} [Field K] {u v : Kˣ × Kˣ} (h : point u = point v) :
    u = v := by
  have h1 : (AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 0) (u.1 : K) :
      Laurent K) ∈ point u := by
    rw [OMA.h_mem_point, map_sub, OMA.h_eval_single, OMA.h_eval_single]
    simp
  have h2 : (AddMonoidAlgebra.single (0, 1) 1 - AddMonoidAlgebra.single (0, 0) (u.2 : K) :
      Laurent K) ∈ point u := by
    rw [OMA.h_mem_point, map_sub, OMA.h_eval_single, OMA.h_eval_single]
    simp
  rw [h, OMA.h_mem_point, map_sub, OMA.h_eval_single, OMA.h_eval_single] at h1 h2
  simp only [zpow_one, zpow_zero, mul_one, one_mul] at h1 h2
  apply Prod.ext
  · apply Units.ext
    exact (sub_eq_zero.mp h1).symm
  · apply Units.ext
    exact (sub_eq_zero.mp h2).symm

lemma OMA.h_indep23 (m n : ℤ) (h : (2:ℂ)^m * (3:ℂ)^n = 1) : m = 0 ∧ n = 0 := by
  have hq : (2:ℚ)^m * (3:ℚ)^n = 1 := by
    have hc : (((2:ℚ)^m * (3:ℚ)^n : ℚ) : ℂ) = ((1:ℚ) : ℂ) := by
      push_cast
      exact h
    exact Rat.cast_injective hc
  have a22 : padicValRat 2 (2:ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    exact_mod_cast this
  have a33 : padicValRat 3 (3:ℚ) = 1 := by
    have := padicValRat.self (p := 3) (by norm_num)
    exact_mod_cast this
  have a23 : padicValRat 2 (3:ℚ) = 0 := by
    have : padicValRat 2 ((3:ℕ):ℚ) = 0 := by
      rw [padicValRat.of_nat]
      have : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
      exact_mod_cast this
    exact_mod_cast this
  have a32 : padicValRat 3 (2:ℚ) = 0 := by
    have : padicValRat 3 ((2:ℕ):ℚ) = 0 := by
      rw [padicValRat.of_nat]
      have : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
      exact_mod_cast this
    exact_mod_cast this
  have n2 : ((2:ℚ)^m) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have n3 : ((3:ℚ)^n) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have e2 : padicValRat 2 ((2:ℚ)^m * (3:ℚ)^n) = m := by
    rw [padicValRat.mul n2 n3, padicValRat.zpow, padicValRat.zpow, a22, a23]
    ring
  have e3 : padicValRat 3 ((2:ℚ)^m * (3:ℚ)^n) = n := by
    rw [padicValRat.mul n2 n3, padicValRat.zpow, padicValRat.zpow, a33, a32]
    ring
  rw [hq, padicValRat.one] at e2 e3
  exact ⟨e2.symm, e3.symm⟩

lemma OMA.h_supp_card (c : ℂ) (hc : c ≠ 0) :
    1 < (AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 0) c :
      Laurent ℂ).coeff.support.card := by
  rw [Finset.one_lt_card]
  refine ⟨(1, 0), ?_, (0, 0), ?_, by decide⟩
  · rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide)]
    simp
  · rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide)]
    simpa using hc

lemma OMA.h_orbit_inj {K : Type} [Field K] (a : Kˣ × Kˣ)
    (ha : ∀ m n : ℤ, (a.1 : K)^m * (a.2 : K)^n = 1 → m = 0 ∧ n = 0) (s t : Kˣ)
    (h : orbit a (1, s) = orbit a (1, t)) : s = t := by
  have hmem : point (a ^ (0:ℤ) * (1, s)) ∈ orbit a (1, s) := ⟨0, rfl⟩
  rw [h] at hmem
  obtain ⟨m, hm⟩ := hmem
  have hm' := OMA.h_point_injective hm
  rw [zpow_zero, one_mul] at hm'
  have h1 : a.1 ^ m = 1 := by
    have := congrArg Prod.fst hm'
    simpa using this
  have h1' : (a.1 : K)^m * (a.2 : K)^(0:ℤ) = 1 := by
    rw [zpow_zero, mul_one, ← Units.val_zpow_eq_zpow_val, h1, Units.val_one]
  have hm0 := (ha m 0 h1').1
  subst hm0
  rw [zpow_zero, one_mul] at hm'
  exact ((Prod.mk.inj hm').2).symm

lemma OMA.h_mem_set (a : ℂˣ × ℂˣ) (ha1 : (a.1 : ℂ) = 2) (t : ℂˣ) :
    orbit a (1, t) ∈ {O | (∀ P ∈ O, Ideal.IsMaximal P) ∧
      ∃ u, O = orbit a u ∧
        (∃ P ∈ O, (AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 0) 1 :
          Laurent ℂ) ∈ P) ∧
        (∃ Q ∈ O, (AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 0) 2 :
          Laurent ℂ) ∈ Q)} := by
  refine ⟨?_, (1, t), rfl, ⟨point (a ^ (0:ℤ) * (1, t)), ⟨0, rfl⟩, ?_⟩,
    ⟨point (a ^ (1:ℤ) * (1, t)), ⟨1, rfl⟩, ?_⟩⟩
  · rintro P ⟨m, rfl⟩
    exact OMA.h_point_isMaximal _
  · rw [OMA.h_mem_point, map_sub, OMA.h_eval_single, OMA.h_eval_single]
    simp
  · rw [OMA.h_mem_point, map_sub, OMA.h_eval_single, OMA.h_eval_single]
    simp [ha1]

theorem OMA.solution : type_of% @OMA.S_mo_484164.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ u v
    unfold fullOrbit
    apply Set.eq_of_subset_of_subset
    · rintro P ⟨a, rfl⟩
      exact ⟨a * u * v⁻¹, by simp only [inv_mul_cancel_right]⟩
    · rintro P ⟨a, rfl⟩
      exact ⟨a * v * u⁻¹, by simp only [inv_mul_cancel_right]⟩
  · intro hF
    have hfin := hF ℂ (Units.mk0 (2:ℂ) two_ne_zero, Units.mk0 (3:ℂ) three_ne_zero)
      (fun m n h => OMA.h_indep23 m n h)
      (AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 0) 1)
      (AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 0) 2)
      (OMA.h_supp_card 1 one_ne_zero) (OMA.h_supp_card 2 two_ne_zero)
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ =>
      orbit (Units.mk0 (2:ℂ) two_ne_zero, Units.mk0 (3:ℂ) three_ne_zero)
        (1, Units.mk0 ((k:ℂ) + 1) (Nat.cast_add_one_ne_zero k))) ?_ ?_ hfin
    · intro j k hjk
      have hu := OMA.h_orbit_inj _ (fun m n h => OMA.h_indep23 m n h) _ _ hjk
      have h2 : (j:ℂ) + 1 = (k:ℂ) + 1 := congrArg Units.val hu
      exact Nat.cast_injective (add_right_cancel h2)
    · intro k
      exact OMA.h_mem_set _ rfl _
