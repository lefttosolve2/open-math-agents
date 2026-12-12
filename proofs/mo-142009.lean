import OMAStatements.S_mo_142009
import Mathlib

-- Problem: mo-142009
-- Upstream: https://mathoverflow.net/questions/142009
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_142009

open MvPolynomial
open OMA.S_mo_142009 (R jac)

noncomputable def quintic : R := X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5

def bound (i : Fin 5) : ℕ := if i.val < 3 then 4 else 1

noncomputable def powers (m : ℕ) : Ideal R :=
  Ideal.span ((fun i : Fin 5 => (X i : R) ^ bound i) '' {i | i.val < m})

lemma power_mem (i : Fin 5) (m : ℕ) (hi : i.val < m) :
    (X i : R) ^ bound i ∈ powers m :=
  Ideal.subset_span ⟨i, hi, rfl⟩

lemma bound_pos (i : Fin 5) : 0 < bound i := by
  unfold bound
  split <;> omega

lemma jac_quintic : jac quintic = powers 3 := by
  have hd (i : Fin 5) : pderiv i quintic =
      if i.val < 3 then C (5 : ℂ) * X i ^ 4 else 0 := by
    fin_cases i <;> norm_num [quintic, pderiv_pow, pderiv_X, Pi.single_apply, Fin.ext_iff,
      Fin.val_ofNat] <;> rw [map_ofNat]
    rfl
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro g hg
    rcases hg with rfl | ⟨i, rfl⟩
    · have h (i : Fin 5) (hi : i.val < 3) : (X i : R) ^ 5 ∈ powers 3 := by
        have hp := power_mem i 3 hi
        rw [bound, if_pos hi] at hp
        simpa [pow_succ, mul_comm] using Ideal.mul_mem_left (powers 3) (X i) hp
      exact Ideal.add_mem _ (Ideal.add_mem _ (h 0 (by decide)) (h 1 (by decide)))
        (h 2 (by decide))
    · change pderiv i quintic ∈ powers 3
      rw [hd]
      split
      · next hi =>
          exact Ideal.mul_mem_left _ _ (by simpa [bound, hi] using power_mem i 3 hi)
      · exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro g ⟨i, hi, rfl⟩
    change i.val < 3 at hi
    have hp : pderiv i quintic ∈ jac quintic :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))
    rw [hd, if_pos hi] at hp
    have h5 : (5 : ℂ)⁻¹ * 5 = 1 := by norm_num
    have h := Ideal.mul_mem_left (jac quintic) (C (5 : ℂ)⁻¹) hp
    rw [← mul_assoc, ← map_mul, h5, map_one, one_mul] at h
    simpa [bound, hi] using h

lemma powers_succ (i : Fin 5) (m : ℕ) (hi : i.val = m) (hb : bound i = 1) :
    powers m ⊔ Ideal.span {X i} = powers (m + 1) := by
  apply le_antisymm
  · apply sup_le
    · apply Ideal.span_le.mpr
      rintro g ⟨j, hj, rfl⟩
      change j.val < m at hj
      exact power_mem j _ (by omega)
    · apply Ideal.span_le.mpr
      intro g hg
      rw [Set.mem_singleton_iff.mp hg]
      simpa [hb] using power_mem i (m + 1) (by omega)
  · apply Ideal.span_le.mpr
    rintro g ⟨j, hj, rfl⟩
    change j.val < m + 1 at hj
    change (X j : R) ^ bound j ∈ powers m ⊔ Ideal.span {X i}
    by_cases h : j.val < m
    · exact (le_sup_left : powers m ≤ powers m ⊔ Ideal.span {X i}) (power_mem j m h)
    · have e : j = i := Fin.ext (by omega)
      subst j
      rw [hb, pow_one]
      exact (le_sup_right : Ideal.span {X i} ≤ powers m ⊔ Ideal.span {X i})
        (Ideal.subset_span (Set.mem_singleton _))

lemma mem_powers (m : ℕ) (f : R) :
    f ∈ powers m ↔
      ∀ d : Fin 5 →₀ ℕ, (∀ i : Fin 5, i.val < m → d i < bound i) → coeff d f = 0 := by
  classical
  unfold powers
  simp_rw [X_pow_eq_monomial]
  rw [← Set.image_image (fun d : Fin 5 →₀ ℕ => monomial d (1 : ℂ))
    (fun i : Fin 5 => Finsupp.single i (bound i)), mem_ideal_span_monomial_image]
  constructor
  · intro h d hd
    by_contra hn
    obtain ⟨_, ⟨i, hi, rfl⟩, hle⟩ := h d (mem_support_iff.mpr hn)
    exact (Nat.not_lt_of_ge (Finsupp.single_le_iff.mp hle)) (hd i hi)
  · intro h d hd
    by_contra hn
    apply (mem_support_iff.mp hd)
    apply h d
    intro i hi
    exact Nat.lt_of_not_ge (fun hle => hn
      ⟨Finsupp.single i (bound i), ⟨i, hi, rfl⟩, Finsupp.single_le_iff.mpr hle⟩)

lemma regular (m : ℕ) (i : Fin 5) (hi : m ≤ i.val) (f : R)
    (hf : f * X i ∈ powers m) : f ∈ powers m := by
  apply (mem_powers m f).mpr
  intro d hd
  rw [← coeff_mul_X d i f]
  apply (mem_powers m _).mp hf
  intro j hj
  have hji : i ≠ j := by
    intro e
    subst j
    omega
  simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne' hji] using hd j hj

noncomputable def topDegree : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => bound i - 1)

lemma topDegree_apply (i : Fin 5) : topDegree i = bound i - 1 := rfl

lemma top_lt (i : Fin 5) : topDegree i < bound i := by
  rw [topDegree_apply]
  have := bound_pos i
  omega

noncomputable def topTerm : R := monomial topDegree 1

lemma topTerm_not_mem : topTerm ∉ powers 5 := by
  intro h
  have hz := (mem_powers 5 topTerm).mp h topDegree (fun i _ => top_lt i)
  simp [topTerm] at hz

lemma topTerm_mul (i : Fin 5) : topTerm * X i ∈ powers 5 := by
  classical
  apply (mem_powers 5 _).mpr
  intro d hd
  have hne : topDegree + Finsupp.single i 1 ≠ d := by
    intro he
    have he' := congrArg (fun v : Fin 5 →₀ ℕ => v i) he
    simp [Finsupp.add_apply, topDegree_apply] at he'
    have hlt := hd i i.isLt
    have hpos := bound_pos i
    omega
  simp [topTerm, X, monomial_mul, coeff_monomial, hne]

lemma socle (f : R) : (∀ i, f * X i ∈ powers 5) ↔
    ∃ c : ℂ, f - c • topTerm ∈ powers 5 := by
  classical
  constructor
  · intro h
    refine ⟨coeff topDegree f, (mem_powers 5 _).mpr ?_⟩
    intro d hd
    by_cases he : d = topDegree
    · subst d
      simp [topTerm, coeff_smul, coeff_sub]
    · have hi : ∃ i : Fin 5, d i + 1 < bound i := by
        by_contra hn
        apply he
        ext i
        rw [topDegree_apply]
        have hlt := hd i i.isLt
        have hh : ¬ d i + 1 < bound i := fun hlt' => hn ⟨i, hlt'⟩
        omega
      obtain ⟨i, hi⟩ := hi
      have hz : coeff d f = 0 := by
        rw [← coeff_mul_X d i f]
        apply (mem_powers 5 _).mp (h i)
        intro j hj
        by_cases e : j = i
        · subst j
          simpa [Finsupp.add_apply] using hi
        · simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne e] using hd j hj
      simp [topTerm, coeff_smul, coeff_sub, hz, Ne.symm he]
  · rintro ⟨c, hc⟩ i
    have h₁ := Ideal.mul_mem_right (X i) (powers 5) hc
    have h₂ : (c • topTerm) * X i ∈ powers 5 := by
      rw [smul_eq_C_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ (topTerm_mul i)
    simpa [sub_mul] using Ideal.add_mem (powers 5) h₁ h₂

lemma zero_locus (a : Fin 5 → ℂ) :
    (∀ f ∈ powers 3, eval a f = 0) ↔ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
  have hb (i : Fin 5) (hi : i.val < 3) : bound i = 4 := if_pos hi
  constructor
  · intro h
    have hz (i : Fin 5) (hi : i.val < 3) : a i = 0 := by
      have hp := h _ (power_mem i 3 hi)
      rw [hb i hi, map_pow, eval_X] at hp
      exact (pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0)).mp hp
    exact ⟨hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)⟩
  · rintro ⟨h0, h1, h2⟩
    have hle : powers 3 ≤ RingHom.ker (eval a) := by
      apply Ideal.span_le.mpr
      rintro g ⟨i, hi, rfl⟩
      change i.val < 3 at hi
      change eval a ((X i : R) ^ bound i) = 0
      rw [hb i hi, map_pow, eval_X]
      have h : a i = 0 := by
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        all_goals exact False.elim (by revert hi; decide)
      simp [h]
    exact fun f hf => hle hf

end OMA.Aux_mo_142009

theorem OMA.solution : type_of% @OMA.S_mo_142009.main := by
  open MvPolynomial OMA.Aux_mo_142009 in
  refine ⟨quintic, ?_, ?_, ?_, ?_⟩
  · intro hz
    let a : Fin 5 → ℂ := fun i => if i.val = 0 then 1 else 0
    have h0 : eval a (X 0 : OMA.S_mo_142009.R) = 1 := by
      rw [eval_X]
      rfl
    have h1 : eval a (X 1 : OMA.S_mo_142009.R) = 0 := by
      rw [eval_X]
      rfl
    have h2 : eval a (X 2 : OMA.S_mo_142009.R) = 0 := by
      rw [eval_X]
      rfl
    have h : eval a quintic = eval a 0 := congrArg (eval a) hz
    simp only [quintic, map_add, map_pow, map_zero, h0, h1, h2] at h
    norm_num at h
  · exact ((isHomogeneous_X_pow (R := ℂ) (0 : Fin 5) 5).add
      (isHomogeneous_X_pow (R := ℂ) 1 5)).add (isHomogeneous_X_pow (R := ℂ) 2 5)
  · simpa only [jac_quintic] using zero_locus
  · dsimp only
    rw [jac_quintic, powers_succ 3 3 (by decide) (by decide),
      powers_succ 4 4 (by decide) (by decide)]
    refine ⟨regular 3 3 (by decide), regular 4 4 (by decide), ?_, topTerm, topTerm_not_mem, socle⟩
    intro i
    have h := power_mem i 5 i.isLt
    by_cases hi : i.val < 3
    · simpa [bound, hi] using h
    · rw [bound, if_neg hi, pow_one] at h
      rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
      exact Ideal.mul_mem_left (powers 5) ((X i : OMA.S_mo_142009.R) ^ 3) h
