import OMAStatements.S_arxiv_1904_13284
import Mathlib
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_13284.main := by
  intro A _
  let ε : TrivSqZeroExt A A := TrivSqZeroExt.inr 1
  let φ : A[X] →+* TrivSqZeroExt A A := (aeval (R := A) ε).toRingHom
  have hφ : ∀ p : A[X], φ p = aeval ε p := fun _ => rfl
  have hε2 : ε * ε = 0 := TrivSqZeroExt.inr_mul_inr A (1 : A) (1 : A)
  have hsurj : Function.Surjective φ := by
    intro x
    refine ⟨C x.fst + C x.snd * X, ?_⟩
    rw [hφ]
    simp only [map_add, map_mul, aeval_C, aeval_X, TrivSqZeroExt.algebraMap_eq_inl]
    ext
    · simp [ε]
    · simp [ε]
  have hker : RingHom.ker φ = Ideal.span {(X : A[X]) ^ 2} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker, hφ] at hp
      have hm : (X ^ 2 : A[X]).Monic := monic_X_pow 2
      have hdecomp := modByMonic_add_div p (X ^ 2 : A[X])
      obtain ⟨r, hr⟩ : ∃ r, r = p %ₘ X ^ 2 := ⟨_, rfl⟩
      rw [← hr] at hdecomp
      have hX2 : aeval ε (X ^ 2 : A[X]) = 0 := by
        rw [map_pow, aeval_X, sq, hε2]
      have hr0 : aeval ε r = 0 := by
        rw [← hdecomp, map_add, map_mul, hX2, zero_mul, add_zero] at hp
        exact hp
      have hdeg : r.degree ≤ 1 := by
        by_cases hnt : Nontrivial A
        · have := degree_modByMonic_lt p hm
          rw [degree_X_pow, ← hr] at this
          apply degree_le_of_natDegree_le
          by_cases hr0 : r = 0
          · simp [hr0]
          · rw [degree_eq_natDegree hr0] at this
            have : r.natDegree < 2 := by exact_mod_cast this
            exact Nat.lt_succ_iff.1 this
        · rw [not_nontrivial_iff_subsingleton] at hnt
          simp [Subsingleton.elim r 0]
      have hrep := eq_X_add_C_of_degree_le_one hdeg
      rw [hrep] at hr0
      simp only [map_add, map_mul, aeval_C, aeval_X, TrivSqZeroExt.algebraMap_eq_inl] at hr0
      have h1 := congrArg TrivSqZeroExt.fst hr0
      have h2 := congrArg TrivSqZeroExt.snd hr0
      simp [ε] at h1 h2
      have hrz : r = 0 := by rw [hrep, h1, h2]; simp
      rw [← hdecomp, hrz, zero_add]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker, hφ, map_pow, aeval_X, sq, hε2]
  exact ⟨((Ideal.quotEquivOfEq hker).symm.trans (RingHom.quotientKerEquivOfSurjective hsurj)).symm⟩
