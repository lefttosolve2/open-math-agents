import OMAStatements.S_mo_142009

open OMA.S_mo_142009 MvPolynomial

namespace OMA.P_mo_142009

noncomputable def F : R := X 0 ^ 5 + X 1 ^ 5 + X 2 ^ 5

def b (i : Fin 5) : ℕ := if i.val < 3 then 4 else 1

def G (n : ℕ) : Set R := {p | ∃ i : Fin 5, i.val < n ∧ p = X i ^ b i}

noncomputable def B (n : ℕ) : Ideal R := Ideal.span (G n)

theorem memB (n : ℕ) (f : R) :
    f ∈ B n ↔ ∀ d : Fin 5 →₀ ℕ, (∀ i : Fin 5, i.val < n → d i < b i) → coeff d f = 0 := by
  classical
  have h : G n = (fun d => monomial d (1 : ℂ)) ''
      {d | ∃ i : Fin 5, i.val < n ∧ d = Finsupp.single i (b i)} := by
    ext p
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, X_pow_eq_monomial.symm⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, X_pow_eq_monomial.symm⟩
  rw [B, h, mem_ideal_span_monomial_image]
  simp only [mem_support_iff, Set.mem_setOf_eq]
  constructor
  · intro hf d hd
    by_contra hn
    obtain ⟨_, ⟨i, hi, rfl⟩, hle⟩ := hf d hn
    exact (Nat.not_le_of_lt (hd i hi)) (Finsupp.single_le_iff.mp hle)
  · intro hf d hd
    by_contra hn
    apply hd (hf d fun i hi => Nat.lt_of_not_ge fun hle =>
      hn ⟨_, ⟨i, hi, rfl⟩, Finsupp.single_le_iff.mpr hle⟩)

theorem gen {n : ℕ} (i : Fin 5) (hi : i.val < n) : (X i : R) ^ b i ∈ B n :=
  Ideal.subset_span ⟨i, hi, rfl⟩

theorem nextB (i : Fin 5) (hi : b i = 1) :
    B (i.val + 1) = B i.val ⊔ Ideal.span {X i} := by
  have h : G (i.val + 1) = G i.val ∪ {X i} := by
    ext p
    change (∃ j : Fin 5, j.val < i.val + 1 ∧ p = X j ^ b j) ↔
      (∃ j : Fin 5, j.val < i.val ∧ p = X j ^ b j) ∨ p = X i
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases he : j = i
      · subst j
        exact Or.inr (by rw [hi, pow_one])
      · exact Or.inl ⟨j, by have hne : j.val ≠ i.val := fun h => he (Fin.ext h); omega, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨i, by omega, by rw [hi, pow_one]⟩
  rw [B, h, Ideal.span_union, B]

theorem derivF (i : Fin 5) : pderiv i F = if i.val < 3 then 5 * X i ^ 4 else 0 := by
  fin_cases i <;> norm_num [F, pderiv_pow, pderiv_X, Pi.single_apply, Fin.ext_iff] <;> rfl

theorem jacF : jac F = B 3 := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro p (rfl | ⟨i, rfl⟩)
    · have h (i : Fin 5) (hi : i.val < 3) : (X i : R) ^ 5 ∈ B 3 := by
        rw [pow_succ (X i : R) 4]
        exact Ideal.mul_mem_right _ _ (by simpa [b, hi] using gen i hi)
      exact (B 3).add_mem ((B 3).add_mem (h 0 (by decide)) (h 1 (by decide))) (h 2 (by decide))
    · change pderiv i F ∈ B 3
      rw [derivF]
      split
      · rename_i hi
        exact Ideal.mul_mem_left _ _ (by simpa [b, hi] using gen i hi)
      · exact (B 3).zero_mem
  · apply Ideal.span_le.mpr
    rintro p ⟨i, hi, rfl⟩
    have hd : pderiv i F ∈ jac F := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    rw [derivF, if_pos hi] at hd
    have hm := Ideal.mul_mem_left (jac F) (C ((5 : ℂ)⁻¹)) hd
    have hc : (C ((5 : ℂ)⁻¹) : R) * 5 = 1 := calc
      _ = C ((5 : ℂ)⁻¹ * 5) := by rw [map_mul, map_ofNat]
      _ = 1 := by norm_num
    rw [← mul_assoc, hc, one_mul] at hm
    change (X i : R) ^ b i ∈ jac F
    rw [b, if_pos hi]
    exact hm

theorem regularB (n : ℕ) (i : Fin 5) (hi : n ≤ i.val) (f : R)
    (hf : f * X i ∈ B n) : f ∈ B n := by
  rw [memB] at hf ⊢
  intro d hd
  rw [← MvPolynomial.coeff_mul_X d i f]
  exact hf (d + Finsupp.single i 1) fun j hj => by
    have hne : i ≠ j := by intro h; subst j; omega
    simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne' hne] using hd j hj

noncomputable def topExp : Fin 5 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => b i - 1

theorem top_lt (i : Fin 5) : topExp i < b i := by
  change b i - 1 < b i
  unfold b
  split <;> decide

theorem socleB : ∃ s : R, s ∉ B 5 ∧ ∀ f : R, (∀ i, f * X i ∈ B 5) ↔
    ∃ c : ℂ, f - c • s ∈ B 5 := by
  classical
  refine ⟨monomial topExp 1, ?_, ?_⟩
  · intro h
    simpa using (memB 5 _).mp h topExp (fun i _ => top_lt i)
  intro f
  constructor
  · intro hf
    refine ⟨coeff topExp f, (memB 5 _).mpr fun d hd => ?_⟩
    by_cases he : d = topExp
    · subst d
      simp
    · have hz : coeff d f = 0 := by
        have hn : ∃ i, d i ≠ topExp i := by
          by_contra! h
          exact he (Finsupp.ext h)
        obtain ⟨i, hi⟩ := hn
        rw [← MvPolynomial.coeff_mul_X d i f]
        exact (memB 5 _).mp (hf i) (d + Finsupp.single i 1) (fun j hj => by
            by_cases h : i = j
            · subst j
              have hh := hd i i.isLt
              change d i ≠ b i - 1 at hi
              simp [Finsupp.add_apply]
              omega
            · simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne' h] using hd j hj)
      simp [coeff_sub, coeff_smul, coeff_monomial, he, Ne.symm he, hz]
  · rintro ⟨c, hc⟩ i
    have hs : monomial topExp (1 : ℂ) * X i ∈ B 5 := by
      apply (memB 5 _).mpr
      intro d hd
      change coeff d (monomial topExp (1 : ℂ) * monomial (Finsupp.single i 1) 1) = 0
      rw [monomial_mul, coeff_monomial]
      have hn : topExp + Finsupp.single i 1 ≠ d := by
        intro h
        have hh := hd i i.isLt
        rw [← h, Finsupp.add_apply, Finsupp.single_eq_same] at hh
        change b i - 1 + 1 < b i at hh
        omega
      simp [hn, Ne.symm hn]
    have hs' : c • (monomial topExp 1 * X i : R) ∈ B 5 := by
      simpa only [C_mul'] using Ideal.mul_mem_left (B 5) (C c) hs
    have hm := (B 5).add_mem (Ideal.mul_mem_right (X i) (B 5) hc) hs'
    simpa only [sub_mul, smul_mul_assoc, sub_add_cancel] using hm

end OMA.P_mo_142009

open OMA.P_mo_142009

theorem OMA.solution : type_of% @OMA.S_mo_142009.main := by
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro h
    let a : Fin 5 → ℂ := fun i => if i = 0 then 1 else 0
    have hv : eval a F = eval a 0 := congrArg (eval a) h
    have h1 : a 1 = 0 := if_neg (by decide)
    have h2 : a 2 = 0 := if_neg (by decide)
    simp only [F, map_add, map_pow, eval_X, map_zero, h1, h2] at hv
    have h0 : a 0 = 1 := if_pos rfl
    norm_num [h0] at hv
  · exact ((isHomogeneous_X_pow (R := ℂ) 0 5).add (isHomogeneous_X_pow 1 5)).add
      (isHomogeneous_X_pow 2 5)
  · intro a
    rw [jacF]
    constructor
    · intro h
      have hz (i : Fin 5) (hi : i.val < 3) : a i = 0 := by
        have hp := h _ (gen i hi)
        simpa [b, hi] using hp
      exact ⟨hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)⟩
    · rintro ⟨h0, h1, h2⟩ f hf
      have hk : B 3 ≤ RingHom.ker (eval a) := by
        apply Ideal.span_le.mpr
        rintro p ⟨i, hi, rfl⟩
        change eval a (X i ^ b i) = 0
        fin_cases i <;> norm_num at hi <;> norm_num [b, h0, h1, h2] <;> exact h2
      exact hk hf
  · dsimp only
    have hJ : B 4 = B 3 ⊔ Ideal.span {X 3} := nextB 3 (by decide)
    have hK : B 5 = B 4 ⊔ Ideal.span {X 4} := nextB 4 (by decide)
    rw [jacF, ← hJ, ← hK]
    refine ⟨regularB 3 3 (by decide), regularB 4 4 (by decide), ?_, socleB⟩
    intro i
    have hg := gen i i.isLt
    by_cases h : i.val < 3
    · simpa [b, h] using hg
    · exact (B 5).pow_mem_of_mem (by simpa [b, h] using hg) 4 (by decide)
