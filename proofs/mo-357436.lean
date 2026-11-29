import OMAStatements.S_mo_357436

namespace A9mo357436

open Matrix Set OMA.S_mo_357436

lemma key {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    sqDot (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  show (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((Aᵀ * A) *ᵥ x)
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma sqDot_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqDot x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

lemma entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j (1 : ℝ)) = M i j := by
  rw [single_one_dotProduct]
  exact dotProduct_single_one (fun k => M i k) j

lemma qadd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ⬝ᵥ
      (M *ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) =
    M i i + M i j + (M j i + M j j) := by
  simp only [mulVec_add, add_dotProduct, dotProduct_add, entry]

lemma qsub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)) ⬝ᵥ
      (M *ᵥ (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) =
    M i i - M i j - (M j i - M j j) := by
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, entry]

lemma core {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hs : Mᵀ = M) (g : ℝ → ℝ)
    (hg : ∀ x : Fin n → ℝ,
      x ⬝ᵥ (M *ᵥ x) = g (x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x))) :
    (∀ i, M i i = g 1) ∧ ∀ i j, i ≠ j → M i j = 0 := by
  refine ⟨?_, ?_⟩
  · intro i
    have h := hg (Pi.single i (1 : ℝ))
    simp only [entry, one_apply_eq] at h
    exact h
  · intro i j hij
    have hji : M j i = M i j := congrFun (congrFun hs i) j
    have hp := hg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
    have hm := hg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
    simp only [qadd, one_apply_eq, one_apply_ne hij, one_apply_ne (Ne.symm hij)] at hp
    simp only [qsub, one_apply_eq, one_apply_ne hij, one_apply_ne (Ne.symm hij)] at hm
    have e1 : (1 : ℝ) + 0 + (0 + 1) = 2 := by norm_num
    have e2 : (1 : ℝ) - 0 - (0 - 1) = 2 := by norm_num
    rw [e1] at hp
    rw [e2] at hm
    linarith

lemma hderiv (c t : ℝ) : HasDerivAt (fun y : ℝ => c / 2 * (y * y)) (c * t) t := by
  have h1 : HasDerivAt (fun y : ℝ => y * y) (1 * t + t * 1) t :=
    (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  have h2 : HasDerivAt (fun y : ℝ => c / 2 * (y * y)) (c / 2 * (1 * t + t * 1)) t :=
    h1.const_mul (c / 2)
  have e : c / 2 * (1 * t + t * 1) = c * t := by ring
  rw [e] at h2
  exact h2

lemma hconv (c : ℝ) (hc : 0 ≤ c) : ConvexOn ℝ (Ici (0 : ℝ)) (fun y : ℝ => c / 2 * (y * y)) := by
  have hc2 : 0 ≤ c / 2 := by linarith
  have h := (convexOn_pow (𝕜 := ℝ) 2).smul hc2
  simpa only [smul_eq_mul, pow_two] using h

end A9mo357436

open Matrix Set OMA.S_mo_357436 A9mo357436

theorem OMA.solution : type_of% @OMA.S_mo_357436.main := by
  intro n A
  constructor
  · rintro ⟨f, -, -, hf⟩
    have hs : (Aᵀ * A)ᵀ = Aᵀ * A := by rw [transpose_mul, transpose_transpose]
    obtain ⟨hd, ho⟩ := core (Aᵀ * A) hs (derivWithin f (Ici 0)) (fun x => by
      rw [← key A x, one_mulVec]
      exact hf x)
    rcases isEmpty_or_nonempty (Fin n) with he | hne
    · refine ⟨0, le_refl 0, ?_⟩
      ext i j
      exact he.elim i
    · obtain ⟨i⟩ := hne
      refine ⟨derivWithin f (Ici 0) 1, ?_, ?_⟩
      · have h1 : sqDot (A *ᵥ Pi.single i (1 : ℝ)) = (Aᵀ * A) i i := by
          rw [key, entry]
        rw [← hd i, ← h1]
        exact sqDot_nonneg _
      · ext a b
        rw [Matrix.smul_apply, smul_eq_mul]
        by_cases h : a = b
        · subst h
          rw [one_apply_eq, mul_one]
          exact hd a
        · rw [one_apply_ne h, mul_zero]
          exact ho a b h
  · rintro ⟨c, hc, hM⟩
    refine ⟨fun y : ℝ => c / 2 * (y * y), hconv c hc,
      fun t _ => (hderiv c t).differentiableAt.differentiableWithinAt, fun x => ?_⟩
    have h1 : sqDot (A *ᵥ x) = c * (x ⬝ᵥ x) := by
      rw [key A x, hM, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have hd : derivWithin (fun y : ℝ => c / 2 * (y * y)) (Ici 0) (sqDot x) = c * sqDot x :=
      ((hderiv c (sqDot x)).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Ici 0 _ (sqDot_nonneg x))
    exact h1.trans hd.symm
