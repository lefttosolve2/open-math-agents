import OMAStatements.S_mo_476847

open OMA.S_mo_476847

theorem OMA.solution : type_of% @OMA.S_mo_476847.main := by
  intro h
  have h2 := h 2 ⟨1, rfl⟩ 1 ⟨by norm_num, by norm_num⟩
  let p₀ : Fin 2 → ℝ := fun _ => 1 / 2 + 1 / (2 * (2 : ℝ))
  let q₀ : Fin 2 → ℝ := fun _ => 1 / 2 - 1 / (2 * (2 : ℝ))
  let p : Fin 2 → ℝ := ![1, 1 / 2]
  let q : Fin 2 → ℝ := ![1 / 2, 0]
  have hfeas : feasible 1 p q := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [p, q] <;> norm_num
    · simp [Fin.sum_univ_two, p, q]
  have hdist_eq : distance p q = distance p₀ q₀ := by
    have hsum : ∀ f : (Fin 2 → Bool) → ℝ,
        (∑ x : Fin 2 → Bool, f x) =
          f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
      intro f
      have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
          {![false, false], ![false, true], ![true, false], ![true, true]} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases h0 : x 0 <;> cases h1 : x 1
        · left; ext i; fin_cases i <;> simp [h0, h1]
        · right; left; ext i; fin_cases i <;> simp [h0, h1]
        · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
        · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
      rw [huniv]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp [funext_iff, Fin.forall_fin_two]
      · simp [funext_iff, Fin.forall_fin_two]
      · simp [funext_iff, Fin.forall_fin_two]
    unfold distance mass
    rw [hsum, hsum]
    simp [Fin.prod_univ_two, p, q, p₀, q₀]
    norm_num
  have huniq := (h2.2 p q hfeas).2 hdist_eq
  have h0 : p 0 = p₀ 0 := congrFun huniq.1 0
  simp [p, p₀] at h0
  norm_num at h0
