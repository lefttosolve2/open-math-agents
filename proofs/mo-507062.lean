import OMAStatements.S_mo_507062

open OMA.S_mo_507062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507062.main) := by
  intro h
  let A : Fin 4 → P := ![(1, 0), (-1, 0), (0, 1), (0, -1)]
  let b : Fin 4 → ℝ := ![-2, 4, 1, 0]
  let X : Set P := {x | x = ((0 : ℝ), (0 : ℝ)) ∨ x = ((1 : ℝ), (0 : ℝ))}
  have hstrict : ∃ p, ∀ i, dot (A i) p < b i := by
    refine ⟨(-3, (1 / 2 : ℝ)), ?_⟩
    intro i
    fin_cases i <;> norm_num [dot, A, b]
  have hnon : ∀ i, ∃ p, b i < dot (A i) p ∧ ∀ j, j ≠ i → dot (A j) p ≤ b j := by
    intro i
    fin_cases i
    · refine ⟨(-1, (1 / 2 : ℝ)), ?_, ?_⟩
      · norm_num [dot, A, b]
      · intro j hj
        fin_cases j <;> simp [dot, A, b] at hj ⊢ <;> norm_num
    · refine ⟨(-5, (1 / 2 : ℝ)), ?_, ?_⟩
      · norm_num [dot, A, b]
      · intro j hj
        fin_cases j <;> simp [dot, A, b] at hj ⊢ <;> norm_num
    · refine ⟨(-3, (2 : ℝ)), ?_, ?_⟩
      · norm_num [dot, A, b]
      · intro j hj
        fin_cases j <;> simp [dot, A, b] at hj ⊢ <;> norm_num
    · refine ⟨(-3, (-1 : ℝ)), ?_, ?_⟩
      · norm_num [dot, A, b]
      · intro j hj
        fin_cases j <;> simp [dot, A, b] at hj ⊢ <;> norm_num
  have hbounded : ∃ R : ℝ, ∀ p ∈ poly A b, |p.1| ≤ R ∧ |p.2| ≤ R := by
    refine ⟨4, ?_⟩
    intro p hp
    have hp' : ∀ i, dot (A i) p ≤ b i := by simpa [poly] using hp
    have h0 : p.1 ≤ -2 := by simpa [dot, A, b] using hp' 0
    have h1 : -p.1 ≤ 4 := by simpa [dot, A, b] using hp' 1
    have h2 : p.2 ≤ 1 := by simpa [dot, A, b] using hp' 2
    have h3 : -p.2 ≤ 0 := by simpa [dot, A, b] using hp' 3
    constructor
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  have hdecomp : decom (poly A b) X := by
    unfold decom
    ext p
    constructor
    · intro hp
      have hp' : ∀ i, dot (A i) p ≤ b i := by simpa [poly] using hp
      have h0 : p.1 ≤ -2 := by simpa [dot, A, b] using hp' 0
      have h1 : -p.1 ≤ 4 := by simpa [dot, A, b] using hp' 1
      have h2 : p.2 ≤ 1 := by simpa [dot, A, b] using hp' 2
      have h3 : -p.2 ≤ 0 := by simpa [dot, A, b] using hp' 3
      have hL : -4 ≤ p.1 := by linarith
      by_cases hmid : p.1 ≤ -3
      · refine ⟨((0 : ℝ), (0 : ℝ)), ?_, p, ?_, ?_⟩
        · simp [X]
        · intro x hx
          simp [X] at hx
          rcases hx with rfl | rfl
          · intro i
            have hpp : p + ((0 : ℝ), (0 : ℝ)) = p := by ext <;> simp
            rw [hpp]
            exact hp' i
          · intro i
            fin_cases i <;> simp [dot, A, b] <;> linarith
        · simp
      · have hge : -3 ≤ p.1 := by linarith [not_le.mp hmid]
        refine ⟨((1 : ℝ), (0 : ℝ)), ?_, p - ((1 : ℝ), (0 : ℝ)), ?_, ?_⟩
        · simp [X]
        · intro x hx
          simp [X] at hx
          rcases hx with rfl | rfl
          · intro i
            fin_cases i <;> simp [dot, A, b] <;> linarith
          · have hsum : p - ((1 : ℝ), (0 : ℝ)) + ((1 : ℝ), (0 : ℝ)) = p := by
              ext <;> simp
            rw [hsum]
            exact hp
        · ext <;> simp
    · rintro ⟨x, hxX, s, hs, rfl⟩
      have hh := hs x hxX
      simpa [add_comm] using hh
  have hconcl := h 4 A b X hstrict hnon hbounded hdecomp
  rcases hconcl with ⟨ε, hεpos, hεall⟩
  let t : ℝ := min (ε / 2) (1 / 2)
  have htpos : 0 < t := by
    dsimp [t]
    exact lt_min (by linarith) (by norm_num)
  have htle_half : t ≤ (1 / 2 : ℝ) := by
    dsimp [t]
    exact min_le_right _ _
  have htle_eps_half : t ≤ ε / 2 := by
    dsimp [t]
    exact min_le_left _ _
  have htlt : t < ε := lt_of_le_of_lt htle_eps_half (by linarith)
  let s : Fin 4 → ℝ := ![3 * t / 4, t / 4, t / 2, t / 2]
  have hs : ∀ i, 0 < s i ∧ s i < ε := by
    intro i
    fin_cases i <;> simp [s] <;> constructor <;> linarith [htpos, htlt]
  let B : Fin 4 → ℝ := fun i => b i * (1 + s i)
  have hdec2 : decom (poly A B) X := by
    simpa [B] using hεall s hs
  let z : P := (-3 - 5 * t / 4, 0)
  have hzY : z ∈ poly A B := by
    intro i
    fin_cases i <;> simp [dot, A, B, b, s, z] <;> linarith [htpos, htle_half]
  have hnot : ¬ decom (poly A B) X := by
    intro hdec
    have hzright : z ∈ {p | ∃ x ∈ X, ∃ r ∈ diff (poly A B) X, p = x + r} := by
      rw [← hdec]
      exact hzY
    rcases hzright with ⟨x, hxX, r, hrdiff, hzx⟩
    simp [X] at hxX
    rcases hxX with hx0 | hx1
    · have hr_eq : r = z := by
        rw [hx0] at hzx
        have hzero : ((0 : ℝ), (0 : ℝ)) + r = r := by ext <;> simp
        rw [hzero] at hzx
        exact hzx.symm
      have hX1 : ((1 : ℝ), (0 : ℝ)) ∈ X := by simp [X]
      have hmem : r + ((1 : ℝ), (0 : ℝ)) ∈ poly A B := hrdiff _ hX1
      have hmem' : z + ((1 : ℝ), (0 : ℝ)) ∈ poly A B := by
        simpa [hr_eq] using hmem
      have hmem'' : ∀ i, dot (A i) (z + ((1 : ℝ), (0 : ℝ))) ≤ B i := by
        simpa [poly] using hmem'
      have hineq : dot (A 0) (z + ((1 : ℝ), (0 : ℝ))) ≤ B 0 := hmem'' 0
      simp [dot, A, B, b, s, z] at hineq
      linarith [htpos]
    · have hX0 : ((0 : ℝ), (0 : ℝ)) ∈ X := by simp [X]
      have hmem : r ∈ poly A B := by
        have hh := hrdiff ((0 : ℝ), (0 : ℝ)) hX0
        have h' : r + ((0 : ℝ), (0 : ℝ)) = r := by ext <;> simp
        rw [h'] at hh
        exact hh
      have hmem' : ∀ i, dot (A i) r ≤ B i := by
        simpa [poly] using hmem
      have hineq : dot (A 1) r ≤ B 1 := hmem' 1
      have hz1 : z.1 = 1 + r.1 := by
        rw [hx1] at hzx
        have := congrArg Prod.fst hzx
        simpa using this
      simp [dot, A, B, b, s, z] at hineq hz1
      linarith [htpos]
  exact hnot hdec2
