import OMAStatements.S_mo_322231

namespace OMA.P_mo_322231
open OMA.S_mo_322231

private lemma R2_finite (n : ℕ) : (R2 n).Finite := by
  refine ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)).subset ?_
  rintro ⟨x, y⟩ hxy
  simp only [R2, Set.mem_ofPred_eq] at hxy
  have hx2 : x ^ 2 ≤ n := by nlinarith [sq_nonneg y]
  have hy2 : y ^ 2 ≤ n := by nlinarith [sq_nonneg x]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

private lemma R25_finite (n : ℕ) : (R25 n).Finite := by
  refine ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)).subset ?_
  rintro ⟨x, y⟩ hxy
  simp only [R25, Set.mem_ofPred_eq] at hxy
  have hx2 : x ^ 2 ≤ n := by nlinarith [sq_nonneg y]
  have hy2 : y ^ 2 ≤ n := by nlinarith [sq_nonneg x]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

private lemma sq_mod_five (x : ℤ) : x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  have h : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := by
    rw [sq, sq, Int.mul_emod]
  rw [h]
  have hlt : 0 ≤ x % 5 ∧ x % 5 < 5 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
  rcases (by omega : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4) with
    hm | hm | hm | hm | hm <;> rw [hm] <;> decide

private lemma dvd_five_of_sq_mod_five_zero {x : ℤ} (h : x ^ 2 % 5 = 0) : (5 : ℤ) ∣ x := by
  have h1 : (x % 5) ^ 2 % 5 = 0 := by
    rw [sq, ← Int.mul_emod, ← sq]
    exact h
  have hlt : 0 ≤ x % 5 ∧ x % 5 < 5 := ⟨Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩
  have h0 : x % 5 = 0 := by
    rcases (by omega : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4) with
      hm | hm | hm | hm | hm
    · exact hm
    · rw [hm] at h1; norm_num at h1
    · rw [hm] at h1; norm_num at h1
    · rw [hm] at h1; norm_num at h1
    · rw [hm] at h1; norm_num at h1
  exact Int.dvd_of_emod_eq_zero h0

theorem solution : ∀ n : ℕ,
    (R25 n).Finite ∧ (R2 n).Finite ∧
    ((n % 5 = 1 ∨ n % 5 = 4) → 2 * (R25 n).ncard = (R2 n).ncard) ∧
    ((n % 5 = 2 ∨ n % 5 = 3) → R25 n = ∅) ∧
    (5 ∣ n → ¬ 25 ∣ n → R25 n = ∅) ∧
    (25 ∣ n → (R25 n).ncard = (R2 (n / 25)).ncard) := by
  intro n
  refine ⟨R25_finite n, R2_finite n, ?_, ?_, ?_, ?_⟩
  · intro hmod
    let A : Set (ℤ × ℤ) := {p ∈ R2 n | (5 : ℤ) ∣ p.2}
    let B : Set (ℤ × ℤ) := {p ∈ R2 n | (5 : ℤ) ∣ p.1}
    have hA_fin : A.Finite := (R2_finite n).subset (fun _ hp => hp.1)
    have hB_fin : B.Finite := (R2_finite n).subset (fun _ hp => hp.1)
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hxy, ⟨b, rfl⟩⟩ ⟨_, ⟨a, rfl⟩⟩
      simp only [R2, Set.mem_ofPred_eq] at hxy
      have h5 : (5 : ℤ) ∣ (n : ℤ) := ⟨5 * a ^ 2 + 5 * b ^ 2, by linarith⟩
      have h5' : 5 ∣ n := by exact_mod_cast h5
      omega
    have hunion : R2 n = A ∪ B := by
      ext ⟨x, y⟩
      constructor
      · intro hxy
        simp only [R2, Set.mem_ofPred_eq] at hxy
        have hmodZ : (x ^ 2 + y ^ 2) % 5 = 1 ∨ (x ^ 2 + y ^ 2) % 5 = 4 := by
          rw [hxy]
          omega
        have hx := sq_mod_five x
        have hy := sq_mod_five y
        have hsum : (x ^ 2 + y ^ 2) % 5 = (x ^ 2 % 5 + y ^ 2 % 5) % 5 := Int.add_emod _ _ _
        by_cases hy0 : y ^ 2 % 5 = 0
        · exact Or.inl ⟨hxy, dvd_five_of_sq_mod_five_zero hy0⟩
        · have hx0 : x ^ 2 % 5 = 0 := by omega
          exact Or.inr ⟨hxy, dvd_five_of_sq_mod_five_zero hx0⟩
      · rintro (h | h) <;> exact h.1
    have hA_eq : A.ncard = (R25 n).ncard := by
      let f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 5 * p.2)
      have hIm : f '' R25 n = A := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨⟨x', y'⟩, hxy', hfeq⟩
          simp only [f, Prod.mk.injEq] at hfeq
          rcases hfeq with ⟨rfl, rfl⟩
          simp only [R25, Set.mem_ofPred_eq] at hxy'
          exact ⟨by simp only [R2, Set.mem_ofPred_eq]; linarith, ⟨y', rfl⟩⟩
        · rintro ⟨hxy, ⟨b, rfl⟩⟩
          simp only [R2, Set.mem_ofPred_eq] at hxy
          exact ⟨(x, b), by simp only [R25, Set.mem_ofPred_eq]; linarith, rfl⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
        simp only [f, Prod.mk.injEq] at h
        exact Prod.ext h.1 (by omega)
      rw [← hIm, Set.ncard_image_of_injective _ hf_inj]
    have hB_eq : B.ncard = A.ncard := by
      let sw : ℤ × ℤ → ℤ × ℤ := fun p => (p.2, p.1)
      have hIm : sw '' A = B := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨⟨a, b⟩, ⟨hab, h5b⟩, hsw⟩
          simp only [sw, Prod.mk.injEq] at hsw
          rcases hsw with ⟨rfl, rfl⟩
          simp only [R2, Set.mem_ofPred_eq] at hab
          exact ⟨by simp only [R2, Set.mem_ofPred_eq]; linarith, h5b⟩
        · rintro ⟨hxy, h5x⟩
          simp only [R2, Set.mem_ofPred_eq] at hxy
          exact ⟨(y, x), ⟨by simp only [R2, Set.mem_ofPred_eq]; linarith, h5x⟩, rfl⟩
      have hsw_inj : Function.Injective sw := by
        rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
        simp only [sw, Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      rw [← hIm, Set.ncard_image_of_injective _ hsw_inj]
    rw [hunion, Set.ncard_union_eq hdisj hA_fin hB_fin, hB_eq, hA_eq, two_mul]
  · intro hmod
    ext ⟨x, y⟩
    simp only [R25, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hxy
    have h1 : x ^ 2 % 5 = (n : ℤ) % 5 := by
      have : (x ^ 2 + 25 * y ^ 2) % 5 = (n : ℤ) % 5 := congrArg (· % 5) hxy
      omega
    have hx := sq_mod_five x
    omega
  · intro h5 h25
    ext ⟨x, y⟩
    simp only [R25, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hxy
    have h5x2 : x ^ 2 % 5 = 0 := by
      rcases h5 with ⟨k, rfl⟩
      omega
    rcases dvd_five_of_sq_mod_five_zero h5x2 with ⟨a, rfl⟩
    have h25Z : (25 : ℤ) ∣ (n : ℤ) := ⟨a ^ 2 + y ^ 2, by linarith⟩
    have h25N : 25 ∣ n := by exact_mod_cast h25Z
    exact h25 h25N
  · rintro ⟨k, rfl⟩
    have hdiv : 25 * k / 25 = k := Nat.mul_div_right k (by decide)
    rw [hdiv]
    let f : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.1, p.2)
    have hIm : f '' R2 k = R25 (25 * k) := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨⟨a, b⟩, hab, hfeq⟩
        simp only [f, Prod.mk.injEq] at hfeq
        rcases hfeq with ⟨rfl, rfl⟩
        simp only [R2, Set.mem_ofPred_eq] at hab
        simp only [R25, Set.mem_ofPred_eq, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      · intro hxy
        simp only [R25, Set.mem_ofPred_eq, Nat.cast_mul, Nat.cast_ofNat] at hxy
        have hx2 : x ^ 2 % 5 = 0 := by omega
        rcases dvd_five_of_sq_mod_five_zero hx2 with ⟨a, rfl⟩
        exact ⟨(a, y), by simp only [R2, Set.mem_ofPred_eq]; linarith, rfl⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨x1, y1⟩ ⟨x2, y2⟩ h
      simp only [f, Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
    rw [← hIm, Set.ncard_image_of_injective _ hf_inj]

end OMA.P_mo_322231

theorem OMA.solution : type_of% @OMA.S_mo_322231.main := OMA.P_mo_322231.solution
