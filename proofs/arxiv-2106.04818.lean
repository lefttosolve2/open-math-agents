import OMAStatements.S_arxiv_2106_04818

open OMA.S_arxiv_2106_04818 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n ζ hq hdvd hndvd hord
  -- n ≥ 2
  have hn : 2 ≤ n := by
    by_contra hlt
    push_neg at hlt
    apply hndvd
    have h4 : 4 ∣ Fintype.card F - 1 := by
      have := Fintype.card_pos (α := F)
      omega
    have : 2 ^ (n + 1) ∣ 4 := by
      interval_cases n <;> norm_num
    exact this.trans h4
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  set w := ζ ^ (2 ^ m) with hw
  have hw2 : w ^ 2 = 1 := by
    rw [hw, ← pow_mul, ← pow_succ, ← hord, pow_orderOf_eq_one]
  have hw1 : w ≠ 1 := by
    apply pow_ne_one_of_lt_orderOf (by positivity)
    rw [hord, pow_succ]; have : 0 < 2 ^ m := by positivity
    omega
  have hwneg : w = -1 := by
    have : (w - 1) * (w + 1) = 0 := by linear_combination hw2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hw1
    · exact eq_neg_of_add_eq_zero_left h
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply hw1
    rw [hwneg]
    linear_combination -h
  -- M = x z
  have hM2 : (xm ζ * zm) * (xm ζ * zm) = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xm, zm, Matrix.mul_apply, Fin.sum_univ_two]
  have hMpow : ∀ k : ℕ, (xm ζ * zm) ^ (2 * k) = ζ ^ k • (1 : Matrix (Fin 2) (Fin 2) F) := by
    intro k
    rw [pow_mul, sq, hM2, smul_pow, one_pow]
  have hMn : (xm ζ * zm) ^ (2 ^ (m + 1)) = -1 := by
    rw [pow_succ, mul_comm, hMpow, ← hw, hwneg, neg_one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xm, ym, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · let G : Matrix (Fin 2) (Fin 2) F := !![1, -1; 1, 1]
    let G' : Matrix (Fin 2) (Fin 2) F := !![1 / 2, 1 / 2; -1 / 2, 1 / 2]
    have hGG' : G * G' = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [G, G', Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp <;> ring
    have hG'G : G' * G = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [G, G', Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp <;> ring
    refine ⟨⟨G, G', hGG', hG'G⟩, ?_⟩
    have hx : xm ζ = Matrix.diagonal ![ζ, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [xm]
    rw [hx, Matrix.diagonal_pow]
    show G * zm * G' = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, G', zm, Matrix.mul_apply, Fin.sum_univ_two, ← hw, hwneg] <;>
      field_simp <;> ring
  · apply orderOf_eq_prime_pow
    · rw [hMn]
      intro h
      have := congrFun (congrFun h 0) 0
      simp at this
      apply h2
      linear_combination -this
    · rw [pow_succ, mul_comm, hMpow, ← hord, pow_orderOf_eq_one, one_smul]
  · rw [pow_succ, hMn, neg_one_mul]
  · let G : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, -1]
    have hGG : G * G = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨⟨G, G, hGG, hGG⟩, ?_⟩
    show G * (xm ζ * zm) * G = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, xm, zm, Matrix.mul_apply, Fin.sum_univ_two]
