import OMAStatements.S_mo_299939
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pigeonhole

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro hAA
    -- For each row i, ∑ j, (A i j)^2 = 1
    have hrow_sq : ∀ i : Fin n, ∑ j : Fin n, A i j ^ 2 = 1 := by
      intro i
      have h := congrFun (congrFun hAA i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
      simpa [sq] using h
    -- Therefore each row has a unique j with A i j ≠ 0, and A i j = ±1
    have hex_uniq : ∀ i : Fin n, ∃ j : Fin n, (A i j = 1 ∨ A i j = -1) ∧
        ∀ k : Fin n, k ≠ j → A i k = 0 := by
      intro i
      have hsum := hrow_sq i
      have hex : ∃ j : Fin n, A i j ≠ 0 := by
        by_contra hall
        push_neg at hall
        have h0 : ∑ j : Fin n, A i j ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hall j]; norm_num
        omega
      obtain ⟨j, hj⟩ := hex
      have hj_ge : 1 ≤ A i j ^ 2 := by
        have h1 : 1 ≤ (A i j).natAbs := Int.natAbs_pos.mpr hj
        have h2 : (1 : ℤ) ≤ ((A i j).natAbs : ℤ) := by exact_mod_cast h1
        have h3 : ((A i j).natAbs : ℤ) ^ 2 = A i j ^ 2 := Int.natAbs_sq (A i j)
        nlinarith
      have hrest : ∑ k ∈ Finset.univ.erase j, A i k ^ 2 = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin n => A i k ^ 2) (Finset.mem_univ j)
        have hnonneg : 0 ≤ ∑ k ∈ Finset.univ.erase j, A i k ^ 2 :=
          Finset.sum_nonneg fun k _ => sq_nonneg _
        linarith
      have hothers : ∀ k : Fin n, k ≠ j → A i k = 0 := by
        intro k hkj
        have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
        have hk_le : A i k ^ 2 ≤ ∑ l ∈ Finset.univ.erase j, A i l ^ 2 :=
          Finset.single_le_sum (fun l _ => sq_nonneg (A i l)) hk_mem
        have hk_sq0 : A i k ^ 2 = 0 := by nlinarith [sq_nonneg (A i k)]
        exact sq_eq_zero_iff.mp hk_sq0
      have hj_sq : A i j ^ 2 = 1 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin n => A i k ^ 2) (Finset.mem_univ j)
        linarith
      have hj_pm : A i j = 1 ∨ A i j = -1 := by
        have hfac : (A i j - 1) * (A i j + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; omega
        · right; omega
      exact ⟨j, hj_pm, hothers⟩
    let σFun : Fin n → Fin n := fun i => (hex_uniq i).choose
    let ε : Fin n → ℤ := fun i => A i (σFun i)
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => (hex_uniq i).choose_spec.1
    have hA_eq : ∀ i j, A i j = if j = σFun i then ε i else 0 := by
      intro i j
      split_ifs with h
      · subst h; rfl
      · exact (hex_uniq i).choose_spec.2 j h
    have hσ_inj : Function.Injective σFun := by
      intro i₁ i₂ hEq
      by_contra hne
      have h0 := congrFun (congrFun hAA i₁) i₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hne] at h0
      simp_rw [hA_eq, hEq] at h0
      rw [Finset.sum_eq_single (σFun i₂)] at h0
      · simp only [↓reduceIte] at h0
        rcases hε i₁ with h1 | h1 <;> rcases hε i₂ with h2 | h2 <;> rw [h1, h2] at h0 <;> norm_num at h0
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    exact ⟨σ, ε, hε, hA_eq⟩
  · rintro ⟨σ, ε, hε, hA⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    simp_rw [hA]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rcases hε i with h1 | h1 <;> rw [h1] <;> norm_num
      · have hσne : σ i ≠ σ j := fun h => hij (σ.injective h)
        simp [hij, hσne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
