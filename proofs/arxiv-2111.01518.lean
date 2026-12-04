import OMAStatements.S_arxiv_2111_01518

open Polynomial

namespace OMA.X_arxiv_2111_01518

noncomputable def push (φ : ℝ →ₗ[ℚ] ℚ) (q : ℝ[X]) : ℚ[X] :=
  ∑ i ∈ q.support, monomial i (φ (q.coeff i))

lemma coeff_push (φ : ℝ →ₗ[ℚ] ℚ) (q : ℝ[X]) (i : ℕ) :
    (push φ q).coeff i = φ (q.coeff i) := by
  classical
  simp only [push, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi
    simp [notMem_support_iff.mp hi]

lemma push_add (φ : ℝ →ₗ[ℚ] ℚ) (a b : ℝ[X]) :
    push φ (a + b) = push φ a + push φ b := by
  ext i
  simp only [coeff_push, coeff_add, map_add]

lemma push_monomial (φ : ℝ →ₗ[ℚ] ℚ) (i : ℕ) (a : ℝ) :
    push φ (monomial i a) = monomial i (φ a) := by
  ext j
  simp only [coeff_push, coeff_monomial]
  split <;> simp

lemma push_comp_rat (φ : ℝ →ₗ[ℚ] ℚ) (q : ℝ[X]) (p : ℚ[X]) :
    push φ (q.comp (p.map (Rat.castHom ℝ))) = (push φ q).comp p := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [add_comp, push_add, ha, hb, push_add, add_comp]
  | monomial n a =>
    rw [push_monomial, monomial_comp, monomial_comp]
    ext i
    simp only [coeff_push, coeff_C_mul, ← Polynomial.map_pow, coeff_map]
    change φ (a * ((p ^ n).coeff i : ℝ)) = φ a * (p ^ n).coeff i
    rw [mul_comm a _, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma exists_extractor (P : ℝ[X]) (hP : 0 < P.natDegree)
    (hli : LinearIndependent ℚ (fun i : Fin (P.natDegree + 1) =>
      if (i : ℕ) = 0 then (1 : ℝ) else P.coeff i)) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, φ 1 = 0 ∧ ∀ i, 0 < i → φ (P.coeff i) = if i = 1 then 1 else 0 := by
  let v : Fin (P.natDegree + 1) → ℝ := fun i => if (i : ℕ) = 0 then 1 else P.coeff i
  let i1 : Fin (P.natDegree + 1) := ⟨1, by omega⟩
  let T : Submodule ℚ ℝ := Submodule.span ℚ (v '' {i | i ≠ i1})
  have hv : v i1 ∉ T := hli.notMem_span_image (by simp)
  obtain ⟨φ,hzero,hone⟩ :=
    LinearMap.exists_extend_of_notMem (0 : T →ₗ[ℚ] ℚ) hv 1
  have hvanish (i : Fin (P.natDegree + 1)) (hi : i ≠ i1) : φ (v i) = 0 := by
    have hm : v i ∈ T := Submodule.subset_span ⟨i, hi, rfl⟩
    simpa using DFunLike.congr_fun hzero ⟨v i,hm⟩
  refine ⟨φ, ?_, ?_⟩
  · simpa [v] using hvanish 0 (by intro h; have := congrArg Fin.val h; simp [i1] at this)
  · intro i hi
    by_cases h₁ : i = 1
    · subst i
      simpa [v,i1] using hone
    · rw [if_neg h₁]
      by_cases hin : i ≤ P.natDegree
      · let ix : Fin (P.natDegree + 1) := ⟨i,by omega⟩
        have ht : ix ≠ i1 := fun he => h₁ (congrArg Fin.val he)
        simpa [v,ix,hi.ne'] using hvanish ix ht
      · simp [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hin)]

end OMA.X_arxiv_2111_01518

open OMA.X_arxiv_2111_01518

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01518.main := by
  intro P Q p hP hp hli
  by_contra! hn
  obtain ⟨φ,hφ,hPφ⟩ := exists_extractor P hP hli
  let s := p.map (Int.castRingHom ℚ)
  let R := (push φ Q).comp s
  have hs : s.map (Rat.castHom ℝ) = p.map (Int.castRingHom ℝ) := by
    ext i
    simp [s, Polynomial.coeff_map]
  have hR (i : ℕ) (hi : 0 < i) : (X + R).coeff i = 0 := by
    have hrat := hn i hi
    rw [Irrational, not_not] at hrat
    obtain ⟨r,hr⟩ := hrat
    have hzero : φ ((P + Q.comp (p.map (Int.castRingHom ℝ))).coeff i) = 0 := by
      rw [← hr, ← mul_one (r : ℝ), ← Rat.smul_def, map_smul, hφ, smul_zero]
    rw [← coeff_push, push_add, ← hs, push_comp_rat, coeff_add, coeff_push, hPφ i hi] at hzero
    simpa only [coeff_add, coeff_X, R, eq_comm] using hzero
  have he : X + R = C ((X + R).coeff 0) := by
    ext i
    cases i with
    | zero => simp
    | succ i => rw [hR _ (by omega)]; simp
  have hsdeg : s.natDegree = p.natDegree := by
    exact natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective _
  have hdeg : R.natDegree = 1 := by
    have heq : R = C ((X + R).coeff 0) - X := by linear_combination he
    rw [heq, natDegree_sub, natDegree_X_sub_C]
  have hd : R.natDegree = (push φ Q).natDegree * s.natDegree := natDegree_comp
  rw [hsdeg, hdeg] at hd
  have hpos : 0 < (push φ Q).natDegree := by
    by_contra! h
    have hzero : (push φ Q).natDegree = 0 := by omega
    simp [hzero] at hd
  nlinarith
