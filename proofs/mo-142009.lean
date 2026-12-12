import OMAStatements.S_mo_142009

-- Crux:
-- ∀ (G : Set (Fin 5 →₀ ℕ)) (f : R),
--   f ∈ Ideal.span ((fun g => monomial g (1 : ℂ)) '' G) ↔
--     ∀ d ∈ f.support, ∃ g ∈ G, g ≤ d

open MvPolynomial
open OMA.S_mo_142009 (R jac)

private def width (i : Fin 5) : ℕ := if i.val < 3 then 4 else 1

private theorem width_pos (i : Fin 5) : 0 < width i := by
  unfold width
  split <;> decide

private noncomputable def cut (n : ℕ) : Ideal R :=
  Ideal.span ((fun i : Fin 5 => (X i : R) ^ width i) '' {i | i.val < n})

private theorem mem_cut (n : ℕ) (f : R) :
    f ∈ cut n ↔
      ∀ d : Fin 5 →₀ ℕ, (∀ i : Fin 5, i.val < n → d i < width i) → coeff d f = 0 := by
  classical
  have hgen :
      (fun i : Fin 5 => (X i : R) ^ width i) '' {i | i.val < n} =
        (fun d => monomial d (1 : ℂ)) ''
          ((fun i : Fin 5 => Finsupp.single i (width i)) '' {i | i.val < n}) := by
    rw [Set.image_image]
    simp only [Function.comp_def, X_pow_eq_monomial]
  rw [cut, hgen, mem_ideal_span_monomial_image]
  simp only [mem_support_iff]
  constructor
  · intro h d hd
    by_contra hne
    obtain ⟨_, ⟨i, hi, rfl⟩, hle⟩ := h d hne
    exact (Nat.not_le_of_lt (hd i hi)) (Finsupp.single_le_iff.mp hle)
  · intro h d hne
    by_cases hd : ∀ i : Fin 5, i.val < n → d i < width i
    · exact (hne (h d hd)).elim
    · push_neg at hd
      obtain ⟨i, hi, hle⟩ := hd
      exact ⟨_, ⟨i, hi, rfl⟩, Finsupp.single_le_iff.mpr hle⟩

private theorem generator_mem_cut (n : ℕ) (i : Fin 5) (hi : i.val < n) :
    (X i : R) ^ width i ∈ cut n :=
  Ideal.subset_span ⟨i, hi, rfl⟩

private theorem cut_succ (j : Fin 5) (hj : ¬j.val < 3) :
    cut (j.val + 1) = cut j.val ⊔ Ideal.span {X j} := by
  have hset : {i : Fin 5 | i.val < j.val + 1} =
      {i : Fin 5 | i.val < j.val} ∪ {j} := by
    ext i
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff]
    omega
  rw [cut, hset, Set.image_union, Set.image_singleton, Ideal.span_union]
  simp [cut, width, hj]

private theorem coeff_X_shift (d : Fin 5 →₀ ℕ) (i : Fin 5) (f : R) :
    coeff (d + Finsupp.single i 1) (f * X i) = coeff d f := by
  simpa only [X, mul_one] using coeff_mul_monomial d (Finsupp.single i 1) (1 : ℂ) f

private theorem cut_cancel (j : Fin 5) (f : R) (h : f * X j ∈ cut j.val) :
    f ∈ cut j.val := by
  apply (mem_cut _ _).2
  intro d hd
  have hshift : ∀ i : Fin 5, i.val < j.val →
      (d + Finsupp.single j 1 : Fin 5 →₀ ℕ) i < width i := by
    intro i hi
    have hji : j ≠ i := by
      intro he
      subst i
      omega
    simpa [Finsupp.add_apply, Finsupp.single_apply, hji] using hd i hi
  simpa only [coeff_X_shift] using (mem_cut _ _).1 h _ hshift

private theorem mem_cut_five (f : R) :
    f ∈ cut 5 ↔ ∀ d : Fin 5 →₀ ℕ, (∀ i : Fin 5, d i < width i) → coeff d f = 0 := by
  simpa only [Fin.isLt, true_implies] using mem_cut 5 f

private noncomputable def socleExponent : Fin 5 →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i => width i - 1) (by simp)

private theorem socleExponent_apply (i : Fin 5) :
    socleExponent i = width i - 1 := by
  simp [socleExponent]

private theorem socleExponent_lt (i : Fin 5) : socleExponent i < width i := by
  rw [socleExponent_apply]
  have := width_pos i
  omega

private theorem cut_four (i : Fin 5) : (X i : R) ^ 4 ∈ cut 5 := by
  classical
  apply (mem_cut_five _).2
  intro d hd
  rw [coeff_X_pow, if_neg]
  intro he
  subst d
  have hdi := hd i
  simp only [Finsupp.single_eq_same] at hdi
  unfold width at hdi
  split at hdi <;> omega

private theorem cut_socle :
    ∃ s : R, s ∉ cut 5 ∧ ∀ f : R, (∀ i, f * X i ∈ cut 5) ↔
      ∃ c : ℂ, f - c • s ∈ cut 5 := by
  classical
  let s : R := monomial socleExponent 1
  refine ⟨s, ?_, ?_⟩
  · intro hs
    have h := (mem_cut_five s).1 hs socleExponent socleExponent_lt
    simpa [s, coeff_monomial] using h
  · intro f
    constructor
    · intro h
      refine ⟨coeff socleExponent f, (mem_cut_five _).2 ?_⟩
      intro d hd
      by_cases he : socleExponent = d
      · subst d
        simp [s, coeff_sub, coeff_smul, coeff_monomial]
      · have hf : coeff d f = 0 := by
          by_contra hne
          apply he
          ext i
          rw [socleExponent_apply]
          have hn : ¬(d + Finsupp.single i 1 : Fin 5 →₀ ℕ) i < width i := by
            intro hi
            have hb : ∀ j : Fin 5, (d + Finsupp.single i 1 : Fin 5 →₀ ℕ) j < width j := by
              intro j
              by_cases hij : i = j
              · subst j
                exact hi
              · simpa [Finsupp.add_apply, Finsupp.single_apply, hij] using hd j
            exact hne (by simpa only [coeff_X_shift] using (mem_cut_five _).1 (h i) _ hb)
          have hdi := hd i
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hn
          omega
        simp [s, coeff_sub, coeff_smul, coeff_monomial, he, hf]
    · rintro ⟨c, hc⟩ i
      have hsi : s * X i ∈ cut 5 := by
        change monomial socleExponent (1 : ℂ) * monomial (Finsupp.single i 1) 1 ∈ cut 5
        rw [monomial_mul, one_mul]
        apply (mem_cut_five _).2
        intro d hd
        rw [coeff_monomial, if_neg]
        intro he
        subst d
        have hdi := hd i
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, socleExponent_apply] at hdi
        omega
      have hprod := (cut 5).mul_mem_right (X i) hc
      have hsum := (cut 5).add_mem hprod ((cut 5).mul_mem_left (C c) hsi)
      simpa only [← C_mul', sub_mul, mul_assoc, sub_add_cancel] using hsum

private noncomputable def quintic : R :=
  X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5

private theorem quintic_pderiv (i : Fin 5) :
    pderiv i quintic = if i.val < 3 then 5 * (X i : R) ^ 4 else 0 := by
  fin_cases i <;> norm_num [quintic, pderiv_pow, pderiv_X, Pi.single_apply, Fin.ext_iff] <;> rfl

private theorem jac_quintic : jac quintic = cut 3 := by
  have hpow (i : Fin 5) (hi : i.val < 3) : (X i : R) ^ 4 ∈ cut 3 := by
    simpa [width, hi] using generator_mem_cut 3 i hi
  apply le_antisymm
  · apply Ideal.span_le.2
    intro f hf
    rcases Set.mem_insert_iff.1 hf with rfl | ⟨i, rfl⟩
    · have hterm (i : Fin 5) (hi : i.val < 3) : (X i : R) ^ 5 ∈ cut 3 := by
        simpa only [pow_succ] using (cut 3).mul_mem_right (X i) (hpow i hi)
      exact (cut 3).add_mem
        ((cut 3).add_mem (hterm 0 (by decide)) (hterm 1 (by decide))) (hterm 2 (by decide))
    · change pderiv i quintic ∈ cut 3
      rw [quintic_pderiv]
      split_ifs with hi
      · exact (cut 3).mul_mem_left _ (hpow i hi)
      · exact (cut 3).zero_mem
  · apply Ideal.span_le.2
    rintro _ ⟨i, hi, rfl⟩
    change i.val < 3 at hi
    have hd : pderiv i quintic ∈ jac quintic :=
      Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rw [quintic_pderiv, if_pos hi] at hd
    have hfive : (5 : R) = C (5 : ℂ) := (map_ofNat C 5).symm
    rw [hfive] at hd
    have hp := (jac quintic).mul_mem_left (C ((5 : ℂ)⁻¹)) hd
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul] at hp
    simpa [width, hi] using hp

private theorem quintic_zero_locus (a : Fin 5 → ℂ) :
    (∀ f ∈ jac quintic, eval a f = 0) ↔ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
  rw [jac_quintic]
  constructor
  · intro h
    have hz (i : Fin 5) (hi : i.val < 3) : a i = 0 := by
      have hgen := h _ (generator_mem_cut 3 i hi)
      simpa [width, hi] using hgen
    exact ⟨hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)⟩
  · rintro ⟨h0, h1, h2⟩
    have hker : cut 3 ≤ RingHom.ker (eval a) := by
      apply Ideal.span_le.2
      rintro _ ⟨i, hi, rfl⟩
      change i.val < 3 at hi
      change eval a (X i ^ width i) = 0
      have hz : a i = 0 := by
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact False.elim ((by decide : ¬ (3 : ℕ) < 3) hi)
        · exact False.elim ((by decide : ¬ (4 : ℕ) < 3) hi)
      simp [width, hi, hz]
    exact fun f hf => hker hf

theorem OMA.solution : type_of% @OMA.S_mo_142009.main := by
  refine ⟨quintic, ?_, ?_, quintic_zero_locus, ?_⟩
  · intro h
    have hd := quintic_pderiv (0 : Fin 5)
    rw [h, map_zero, if_pos (by decide : (0 : Fin 5).val < 3)] at hd
    have he := congrArg (eval (fun _ : Fin 5 => (1 : ℂ))) hd
    norm_num at he
  · exact (((isHomogeneous_X (R := ℂ) (0 : Fin 5)).pow 5).add
      ((isHomogeneous_X (R := ℂ) (1 : Fin 5)).pow 5)).add
      ((isHomogeneous_X (R := ℂ) (2 : Fin 5)).pow 5)
  · dsimp only
    have h3 : cut 4 = cut 3 ⊔ Ideal.span {X 3} := cut_succ 3 (by decide)
    have h4 : cut 5 = cut 4 ⊔ Ideal.span {X 4} := cut_succ 4 (by decide)
    rw [jac_quintic, ← h3, ← h4]
    exact ⟨cut_cancel 3, cut_cancel 4, cut_four, cut_socle⟩

