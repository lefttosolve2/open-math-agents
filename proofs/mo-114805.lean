import OMAStatements.S_mo_114805

open OMA.S_mo_114805

section

variable {A : Type*} [Ring A] [Algebra ℂ A]

private def center (φ : A →ₗ[ℂ] ℂ) (x : Fin 2 × A) : Fin 2 × A :=
  (x.1, x.2 - φ x.2 • (1 : A))

omit [Algebra ℂ A] in
private theorem wordProduct_cons (x : Fin 2 × A) (w : Word A) :
    wordProduct (x :: w) = x.2 * wordProduct w := rfl

/-- In the centered product, each letter is either kept or replaced by its negative scalar moment. -/
private theorem centered_product (φ : A →ₗ[ℂ] ℂ) (w : Word A) :
    wordProduct (w.map (center φ)) =
      (((1, w) :: properTerms φ w).map (fun p => p.1 • wordProduct p.2)).sum := by
  induction w with
  | nil => simp [properTerms, wordProduct]
  | cons x xs ih =>
    have hterms :
        (1, x :: xs) :: properTerms φ (x :: xs) =
          (((1, xs) :: properTerms φ xs).map (fun p => (p.1, x :: p.2))) ++
          (((1, xs) :: properTerms φ xs).map (fun p => (-φ x.2 * p.1, p.2))) := rfl
    rw [hterms, List.map_cons, wordProduct_cons, ih]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
      wordProduct_cons, ← Algebra.mul_smul_comm, ← smul_smul, List.sum_map_mul_left]
    simp only [center, sub_eq_add_neg, ← neg_smul, add_mul, Algebra.smul_mul_assoc,
      one_mul, List.smul_sum, List.map_map, Function.comp_def]

private theorem properTerms_length (φ : A →ₗ[ℂ] ℂ) (w : Word A)
    (p : ℂ × Word A) (hp : p ∈ properTerms φ w) : p.2.length < w.length := by
  induction w generalizing p with
  | nil => simp [properTerms] at hp
  | cons x xs ih =>
    simp only [properTerms, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Nat.succ_lt_succ (ih q hq)
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ih q hq)

end

theorem OMA.solution : type_of% @OMA.S_mo_114805.main := by
  intro A _ _ φ S h_one h_free
  refine ⟨?_, properTerms_length φ, ?_⟩
  · intro w hw h_chain h_mem
    have h_zero : φ (wordProduct (w.map (center φ))) = 0 := by
      apply h_free
      · simpa using hw
      · exact (List.isChain_map (center φ)).mpr h_chain
      · intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        refine ⟨?_, ?_⟩
        · exact sub_mem (h_mem q hq) ((S q.1).smul_mem (one_mem _) _)
        · simp [center, h_one, smul_eq_mul]
    rw [centered_product, map_list_sum] at h_zero
    simp only [List.map_map, Function.comp_def, LinearMap.map_smul, smul_eq_mul,
      List.map_cons, List.sum_cons, one_mul] at h_zero
    exact eq_neg_of_add_eq_zero_left h_zero
  · intro u v i x y
    simp only [wordProduct, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, mul_assoc]
