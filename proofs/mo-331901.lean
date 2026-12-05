import OMAStatements.S_mo_331901

section
open Polynomial OMA.S_mo_331901
theorem m2_point_prime (a : ℂ) : (pointPrime a).IsPrime := by
  exact (Ideal.span_singleton_prime (irreducible_X_sub_C a).ne_zero).2 (irreducible_X_sub_C a).prime
end

section
open Polynomial OMA.S_mo_331901
theorem m2_member (a : ℂ) (Q : ℂ[X]) : Q ∈ pointPrime a ↔ Q.eval a = 0 := by
  rw [pointPrime, Ideal.mem_span_singleton]
  exact dvd_iff_isRoot
end

section
open Polynomial OMA.S_mo_331901
theorem m2_comap (P : ℂ[X]) (a : ℂ) : Ideal.comap (pull P) (pointPrime a) = pointPrime (P.eval a) := by
  ext Q
  change (pull P Q ∈ pointPrime a) ↔ _
  rw [m2_member, m2_member]
  change (Q.comp P).eval a = 0 ↔ _
  rw [eval_comp]
end

section
open Polynomial OMA.S_mo_331901
theorem m2_sub_ne (P : ℂ[X]) (hp : 0 < P.natDegree) (a : ℂ) : P - C (P.eval a) ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have hz := congrArg natDegree he
  simp at hz
  omega
end

section
open Polynomial OMA.S_mo_331901
theorem m2_mult_pos (P : ℂ[X]) (hp : 0 < P.natDegree) (a : ℂ) : 0 < rootMultiplicity a (P - C (P.eval a)) := by
  apply (rootMultiplicity_pos (m2_sub_ne P hp a)).2
  simp [IsRoot]
end

section
open Polynomial OMA.S_mo_331901
theorem m2_bound (P : ℂ[X]) (hp : 0 < P.natDegree) (a : ℂ) (n : ℕ) : Ideal.map (pull P) (pointPrime (P.eval a)) ≤ pointPrime a ^ n ↔ n ≤ rootMultiplicity a (P - C (P.eval a)) := by
  simp only [pointPrime, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, le_rootMultiplicity_iff (m2_sub_ne P hp a)]
  simp [pull]
end

section
open Polynomial OMA.S_mo_331901
theorem m2_pull_inj (P : ℂ[X]) (hp : 0 < P.natDegree) : Function.Injective (pull P) := by
  apply (injective_iff_map_eq_zero (pull P)).2
  intro Q h
  change Q.comp P = 0 at h
  have hd := congrArg natDegree h
  rw [natDegree_comp, natDegree_zero] at hd
  have hq : Q.natDegree = 0 := (Nat.mul_eq_zero.mp hd).resolve_right (Nat.ne_of_gt hp)
  rw [eq_C_of_natDegree_eq_zero hq] at h ⊢
  simpa using h
end

section
open Polynomial OMA.S_mo_331901
theorem m2_field (P : ℂ[X]) (hp : 0 < P.natDegree) : ∃ i : F →+* F, ∀ Q : ℂ[X], i (algebraMap ℂ[X] F Q) = algebraMap ℂ[X] F (pull P Q) := by
  let g := (algebraMap ℂ[X] F).comp (pull P)
  have hg : Function.Injective g := (IsFractionRing.injective ℂ[X] F).comp (m2_pull_inj P hp)
  refine ⟨IsFractionRing.lift hg, ?_⟩
  intro Q
  simp [IsFractionRing.lift_algebraMap, g]
end

section
open Polynomial OMA.S_mo_331901
theorem m2_apply_bridge (h : ∀ (Q : ℂ[X]) (a : ℂ), Q ≠ 0 → analyticOrderAt (fun z : ℂ => Q.eval z) a = (rootMultiplicity a Q : ℕ∞)) (P : ℂ[X]) (hp : 0 < P.natDegree) (a : ℂ) : analyticOrderAt (fun z : ℂ => P.eval z - P.eval a) a = (rootMultiplicity a (P - C (P.eval a)) : ℕ∞) := by
  simpa using h (P - C (P.eval a)) a (m2_sub_ne P hp a)
end

section
open Polynomial OMA.S_mo_331901
theorem m2_pointwise (P : ℂ[X]) (hp : 0 < P.natDegree) (a : ℂ) (h : analyticOrderAt (fun z : ℂ => P.eval z - P.eval a) a = (rootMultiplicity a (P - C (P.eval a)) : ℕ∞)) : ∃ e : ℕ, 0 < e ∧ analyticOrderAt (fun z : ℂ => P.eval z - P.eval a) a = e ∧ (pointPrime a).IsPrime ∧ Ideal.comap (pull P) (pointPrime a) = pointPrime (P.eval a) ∧ ∀ n : ℕ, Ideal.map (pull P) (pointPrime (P.eval a)) ≤ pointPrime a ^ n ↔ n ≤ e :=
  ⟨_, m2_mult_pos P hp a, h, m2_point_prime a, m2_comap P a, m2_bound P hp a⟩
end

open Polynomial OMA.S_mo_331901

theorem m1_analytic (Q : ℂ[X]) (a : ℂ) : AnalyticAt ℂ (fun z : ℂ => Q.eval z) a := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n c => simp only [Polynomial.eval_monomial]; fun_prop

theorem m1_order (Q : ℂ[X]) (a : ℂ) (hQ : Q ≠ 0) :
    analyticOrderAt (fun z : ℂ => Q.eval z) a = Q.rootMultiplicity a := by
  apply (m1_analytic Q a).analyticOrderAt_eq_natCast.mpr
  obtain ⟨R, hR, hn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ a
  refine ⟨fun z => R.eval z, m1_analytic R a, ?_, Filter.Eventually.of_forall (fun z => ?_)⟩
  · simpa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot] using hn
  · simpa using congrArg (Polynomial.eval z) hR

open Polynomial OMA.S_mo_331901

theorem OMA.solution : type_of% @OMA.S_mo_331901.main := by
  intro P hp
  obtain ⟨i, hi⟩ := m2_field P hp
  exact ⟨i, hi, fun a => m2_pointwise P hp a (m2_apply_bridge m1_order P hp a)⟩
