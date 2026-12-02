import OMAStatements.S_mo_264738

/-
Copyright (c) 2021 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
/- The following polynomial lemmas are from Thomas Browning’s Mathlib Archive/Wiedijk100Theorems/AbelRuffini.lean (Apache-2.0). -/
namespace ReciprocalQuintic

open Function Polynomial Polynomial.Gal Ideal

local instance {g : ℚ[X]} : Fact ((g.map (algebraMap ℚ ℂ)).Splits) := splits_ℚ_ℂ

variable (R : Type*) [CommRing R] (a b : ℕ)

/-- A quintic polynomial that we will show is irreducible -/
noncomputable def Φ : R[X] :=
  X ^ 5 - C (a : R) * X + C (b : R)

variable {R}

@[simp]
theorem map_Phi {S : Type*} [CommRing S] (f : R →+* S) : (Φ R a b).map f = Φ S a b := by simp [Φ]

@[simp]
theorem coeff_zero_Phi : (Φ R a b).coeff 0 = (b : R) := by simp [Φ, coeff_X_pow]

@[simp]
theorem coeff_five_Phi : (Φ R a b).coeff 5 = 1 := by
  simp [Φ, -map_natCast]

variable [Nontrivial R]

theorem degree_Phi : (Φ R a b).degree = ((5 : ℕ) : WithBot ℕ) := by
  suffices degree (X ^ 5 - C (a : R) * X) = ((5 : ℕ) : WithBot ℕ) by
    rwa [Φ, degree_add_eq_left_of_degree_lt]
    convert! (degree_C_le (R := R)).trans_lt (WithBot.coe_lt_coe.mpr (show 0 < 5 by simp))
  rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact (degree_C_mul_X_le (a : R)).trans_lt (WithBot.coe_lt_coe.mpr (show 1 < 5 by simp))

theorem natDegree_Phi : (Φ R a b).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (degree_Phi a b)

theorem leadingCoeff_Phi : (Φ R a b).leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, natDegree_Phi, coeff_five_Phi]

theorem monic_Phi : (Φ R a b).Monic :=
  leadingCoeff_Phi a b

theorem irreducible_Phi (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) :
    Irreducible (Φ ℚ a b) := by
  rw [← map_Phi a b (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
  on_goal 1 =>
    apply irreducible_of_eisenstein_criterion
    · rwa [span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero), Int.prime_iff_natAbs_prime]
    · rw [leadingCoeff_Phi, mem_span_singleton]
      exact mod_cast mt Nat.dvd_one.mp hp.ne_one
    · intro n hn
      rw [mem_span_singleton]
      rw [degree_Phi] at hn; norm_cast at hn
      interval_cases n <;>
      simp +decide only [Φ, coeff_X_pow, coeff_C, Int.natCast_dvd_natCast.mpr,
        hpb, if_true, coeff_C_mul, if_false, coeff_X_zero, hpa, coeff_add, zero_add, mul_zero,
        coeff_sub, add_zero, zero_sub, dvd_neg, neg_zero, dvd_mul_of_dvd_left]
    · simp only [degree_Phi, ← WithBot.coe_zero]
      decide
    · rw [coeff_zero_Phi, span_singleton_pow, mem_span_singleton]
      exact mt Int.natCast_dvd_natCast.mp hp2b
  all_goals exact Monic.isPrimitive (monic_Phi a b)

theorem real_roots_Phi_le : Fintype.card ((Φ ℚ a b).rootSet ℝ) ≤ 3 := by
  rw [← map_Phi a b (algebraMap ℤ ℚ), Φ, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc, map_ofNat] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

theorem real_roots_Phi_ge_aux (hab : b < a) :
    ∃ x y : ℝ, x ≠ y ∧ aeval x (Φ ℚ a b) = 0 ∧ aeval y (Φ ℚ a b) = 0 := by
  let f : ℝ → ℝ := fun x : ℝ => aeval x (Φ ℚ a b)
  have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f, Φ]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => (Φ ℚ a b).continuousOn_aeval
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hf0 : 0 ≤ f 0 := by simp [hf]
  by_cases hb : (1 : ℝ) - a + b < 0
  · have hf1 : f 1 < 0 := by simp [hf, hb]
    have hfa : 0 ≤ f a := by
      simp_rw [hf, ← sq]
      refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
    obtain ⟨y, ⟨hy1, -⟩, hy2⟩ := intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
    exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
  · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
    have hf1 : f 1 = 0 := by simp [hf, hb]
    have hfa :=
      calc
        f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
          norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
        _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
        _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
        _ ≤ 0 := by nlinarith
    have ha' := neg_nonpos.mpr (hle.trans ha)
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
    exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩

theorem real_roots_Phi_ge (hab : b < a) : 2 ≤ Fintype.card ((Φ ℚ a b).rootSet ℝ) := by
  have q_ne_zero : Φ ℚ a b ≠ 0 := (monic_Phi a b).ne_zero
  obtain ⟨x, y, hxy, hx, hy⟩ := real_roots_Phi_ge_aux a b hab
  have key : ↑({x, y} : Finset ℝ) ⊆ (Φ ℚ a b).rootSet ℝ := by
    simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

theorem complex_roots_Phi (h : (Φ ℚ a b).Separable) : Fintype.card ((Φ ℚ a b).rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree h (IsAlgClosed.splits _)).trans (natDegree_Phi a b)

theorem gal_Phi (hab : b < a) (h_irred : Irreducible (Φ ℚ a b)) :
    Bijective (galActionHom (Φ ℚ a b) ℂ) := by
  apply galActionHom_bijective_of_prime_degree' h_irred
  · simp only [natDegree_Phi]; decide
  · rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
    exact (real_roots_Phi_le a b).trans (Nat.le_succ 3)
  · simp_rw [complex_roots_Phi a b h_irred.separable, Nat.succ_le_succ_iff]
    exact real_roots_Phi_ge a b hab

theorem not_solvable_by_rad (p : ℕ) (x : ℂ) (hx : aeval x (Φ ℚ a b) = 0) (hab : b < a)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) : x ∉ solvableByRad ℚ ℂ := by
  have h_irred := irreducible_Phi a b p hp hpa hpb hp2b
  apply mt (isSolvable_gal_of_irreducible · h_irred hx)
  intro h
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_)
    (Group.isSolvable_of_surjective (gal_Phi a b hab h_irred).2)
  rw_mod_cast [Cardinal.mk_fintype, complex_roots_Phi a b h_irred.separable]

end ReciprocalQuintic

namespace ReciprocalSystem
open OMA.S_mo_264738

private noncomputable def p (t : ℝ) := t^2-2*t/3+6
private noncomputable def q (t : ℝ) := t^3+4*t-2/3
private noncomputable def r (t : ℝ) := t^4+3*t^2-6
private noncomputable def f (t : ℝ) := t^5-18*t+2

private theorem eqs (x : Idx → ℝ) : Sol x ↔
    (∀ i, x i ≠ 0) ∧
    x 0 + x 1 - 20/3 + 17/x 0 = 0 ∧
    x 0 + x 2 - 7/3 + (14/9)/x 1 = 0 ∧
    x 0 + x 3 - 3 + 1/x 2 = 0 ∧
    x 0 - 3 + 3/x 3 = 0 := by
  simp [Sol, Fin.forall_fin_succ, Fin.sum_univ_succ, A, b, c, sub_eq_add_neg, and_assoc]
  <;> norm_num

private theorem existsSol : ∃ x, Sol x := by
  obtain ⟨t, ht, hf⟩ := intermediate_value_Icc (f := f) (show (2:ℝ) ≤ 3 by norm_num)
    (by unfold f; fun_prop) (show (0:ℝ) ∈ Set.Icc (f 2) (f 3) by norm_num [f])
  have ht2 := ht.1
  have ha : t + 3 ≠ 0 := by linarith
  have hb : p t ≠ 0 := by unfold p; nlinarith [sq_nonneg (t-1/3)]
  have hc : q t ≠ 0 := by unfold q; nlinarith [show 0 ≤ t^3 by positivity]
  have hd : r t ≠ 0 := by unfold r; nlinarith [sq_nonneg (t-2), show 0 ≤ t^4 by positivity]
  let x : Idx → ℝ := ![t+3,-p t/(t+3),-q t/p t,-r t/q t]
  refine ⟨x,(eqs x).2 ⟨?_,?_,?_,?_,?_⟩⟩
  · intro i
    fin_cases i <;> simp [x, ha, hb, hc, hd]
  all_goals dsimp [x]
  all_goals field_simp [ha, hb, hc, hd]
  all_goals unfold p q r f at * <;> first | linear_combination | linear_combination hf

private theorem obstruction (x : Idx → ℝ) (hx : Sol x) :
    (x 0 : ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨hn, h₀, h₁, h₂, h₃⟩ := (eqs x).1 hx
  let t := x 0 - 3
  have e₁ : x 1 * (t+3) = -p t := by
    field_simp [hn] at h₀
    dsimp [t,p]; linear_combination h₀ / 3
  have e₂ : x 2 * p t = -q t := by
    field_simp [hn] at h₁
    dsimp [p,q,t] at *
    linear_combination ((x 0 - 3+2/3)+x 2)*e₁ - (x 0)/27*h₁
  have e₃ : x 3 * q t = -r t := by
    field_simp [hn] at h₂
    dsimp [p,q,r,t] at *
    linear_combination (x 3+x 0-3)*e₂ - ((x 0-3)^2-2*(x 0-3)/3+6)*h₂
  have e₄ : f t = 0 := by
    field_simp [hn] at h₃
    dsimp [p,q,r,f,t] at *
    linear_combination (x 0-3)*e₃ - ((x 0-3)^3+4*(x 0-3)-2/3)*h₃
  have hz : Polynomial.aeval (t : ℂ) (ReciprocalQuintic.Φ ℚ 18 2) = 0 := by
    simp [ReciprocalQuintic.Φ]
    unfold f at e₄
    have he := congrArg Complex.ofReal e₄
    push_cast at he ⊢
    exact he
  have hrad := ReciprocalQuintic.not_solvable_by_rad 18 2 2 (t:ℂ) hz
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro h
  apply hrad
  simpa [t] using (solvableByRad ℚ ℂ).sub_mem h (show (3:ℂ) ∈ solvableByRad ℚ ℂ from
    (solvableByRad ℚ ℂ).toSubalgebra.natCast_mem 3)

open OMA.S_mo_264738 in
private theorem verified : type_of% @OMA.S_mo_264738.main := by
  refine ⟨?_, ?_, ?_, existsSol, obstruction⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · norm_num [A, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix]
    change ¬(0 : ℚ) + -1 = 0
    norm_num
  · intro i; fin_cases i <;> norm_num [c]
end ReciprocalSystem

open ReciprocalSystem in
theorem OMA.solution : type_of% @OMA.S_mo_264738.main := verified
