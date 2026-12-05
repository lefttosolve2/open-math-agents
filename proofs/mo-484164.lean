import OMAStatements.S_mo_484164
import Mathlib

open OMA.S_mo_484164

private noncomputable def a : ℂˣ × ℂˣ :=
  (Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num))

private theorem independent (m n : ℤ)
    (h : (a.1 : ℂ)^m * (a.2 : ℂ)^n = 1) : m = 0 ∧ n = 0 := by
  change (2 : ℂ)^m * (3 : ℂ)^n = 1 at h
  have hq : (2 : ℚ)^m * (3 : ℚ)^n = 1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 : padicValRat 2 (3 : ℚ) = 0 := by
    exact_mod_cast padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ (3 : ℕ))
  have h3 : padicValRat 3 (2 : ℚ) = 0 := by
    exact_mod_cast padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (2 : ℕ))
  have he (p : ℕ) [Fact p.Prime] :
      m * padicValRat p 2 + n * padicValRat p 3 = 0 := by
    rw [← padicValRat.zpow, ← padicValRat.zpow,
      ← padicValRat.mul (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)), hq]
    simp
  have h22 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have h33 : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by decide : 1 < 3)
  exact ⟨by simpa [h2, h22] using he 2, by simpa [h3, h33] using he 3⟩

private noncomputable def poly (e : ℤ × ℤ) (v : ℂ) : Laurent ℂ :=
  AddMonoidAlgebra.single e 1 - AddMonoidAlgebra.single 0 v

private theorem eval_poly (e : ℤ × ℤ) (u : ℂˣ × ℂˣ) (v : ℂ) :
    evaluate u (poly e v) = (u.1 : ℂ)^e.1 * (u.2 : ℂ)^e.2 - v := by
  rw [poly, map_sub]
  simp [evaluate, AddMonoidAlgebra.lift_apply']

private theorem point_max (u : ℂˣ × ℂˣ) : (point u).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro z
  exact ⟨algebraMap ℂ (Laurent ℂ) z, (evaluate u).commutes z⟩

private theorem point_inj : Function.Injective (point (K := ℂ)) := by
  intro u v h
  have he (e : ℤ × ℤ) :
      (u.1 : ℂ)^e.1 * (u.2 : ℂ)^e.2 = (v.1 : ℂ)^e.1 * (v.2 : ℂ)^e.2 := by
    let c := (u.1 : ℂ)^e.1 * (u.2 : ℂ)^e.2
    have hu : poly e c ∈ point u := by
      change evaluate u (poly e c) = 0
      rw [eval_poly, sub_self]
    rw [h] at hu
    change evaluate v (poly e c) = 0 at hu
    rw [eval_poly, sub_eq_zero] at hu
    exact hu.symm
  exact Prod.ext (Units.ext (by simpa using he (1, 0)))
    (Units.ext (by simpa using he (0, 1)))

private theorem poly_nonmono (v : ℂ) (hv : v ≠ 0) :
    1 < (poly (1, 0) v).coeff.support.card := by
  classical
  have hne : ((1, 0) : ℤ × ℤ) ≠ 0 := by decide
  have hf : ({(1, 0), 0} : Finset (ℤ × ℤ)) ⊆ (poly (1, 0) v).coeff.support := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;>
      simp [poly, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single,
        hne, Ne.symm hne, hv]
  have hc := Finset.card_le_card hf
  have hc' : 2 ≤ (poly (1, 0) v).coeff.support.card := by simpa [hne] using hc
  omega

private noncomputable def b (j : ℕ) : ℂˣ :=
  Units.mk0 ((j : ℂ) + 1) (by exact_mod_cast (show j + 1 ≠ 0 by omega))

private theorem fixed_counterexample : ¬ FiniteFixedOrbits := by
  intro h
  let f := poly (1, 0) 1
  let g := poly (1, 0) 2
  have hfin := h ℂ a independent f g (poly_nonmono 1 one_ne_zero)
    (poly_nonmono 2 (by norm_num))
  let o (j : ℕ) := orbit a (1, b j)
  have hinj : Function.Injective o := by
    intro j k he
    have hj : point ((1 : ℂˣ), b j) ∈ o j := ⟨0, by simp⟩
    rw [he] at hj
    obtain ⟨m, hm⟩ := hj
    have hp := point_inj hm
    have hfirst : (2 : ℂ)^m = 1 := by
      have hp₁ := congrArg (fun x : ℂˣ × ℂˣ => (x.1 : ℂ)) hp
      simpa [a] using hp₁
    have hm₀ : m = 0 := (independent m 0 (by simpa [a] using hfirst)).1
    subst m
    simp only [zpow_zero, one_mul] at hp
    have hv := congrArg (fun x : ℂˣ × ℂˣ => (x.2 : ℂ)) hp
    have hc : (k : ℂ) + 1 = (j : ℂ) + 1 := hv
    exact (by exact_mod_cast add_right_cancel hc : k = j).symm
  have hsub : Set.range o ⊆ {O | (∀ P ∈ O, Ideal.IsMaximal P) ∧
      ∃ u, O = orbit a u ∧
      (∃ P ∈ O, f ∈ P) ∧ (∃ Q ∈ O, g ∈ Q)} := by
    rintro O ⟨j, rfl⟩
    refine ⟨?_, (1, b j), rfl, ⟨point (1, b j), ⟨0, by simp⟩, ?_⟩,
      ⟨point (a * (1, b j)), ⟨1, by simp⟩, ?_⟩⟩
    · rintro _ ⟨m, rfl⟩
      exact point_max _
    · change evaluate (1, b j) (poly (1, 0) 1) = 0
      rw [eval_poly]
      simp
    · change evaluate (a * (1, b j)) (poly (1, 0) 2) = 0
      rw [eval_poly]
      simp [a]
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)


theorem OMA.solution : type_of% @OMA.S_mo_484164.main := by
  refine ⟨?_, fixed_counterexample⟩
  intro K _ _ u v
  have horbit (w : Kˣ × Kˣ) : fullOrbit w = Set.range (point (K := K)) := by
    ext P
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a * w, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a * w⁻¹, by simp [mul_assoc]⟩
  rw [horbit u, horbit v]
