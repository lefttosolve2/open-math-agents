import OMAStatements.S_mo_474725

open Finset OMA.S_mo_474725

private lemma coeff_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → BasisAlgebra)
    (x : (ℕ → ℕ) × (ℕ → ℕ)) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := by
  have h : (∑ i ∈ s, f i).coeff = ∑ i ∈ s, (f i).coeff :=
    map_sum AddMonoidAlgebra.coeffAddEquiv f s
  rw [h, Finsupp.finset_sum_apply]

private lemma exists_add_of_mul_coeff_ne_zero {p q : BasisAlgebra} {x : (ℕ → ℕ) × (ℕ → ℕ)}
    (h : (p * q).coeff x ≠ 0) :
    ∃ x₁ x₂, p.coeff x₁ ≠ 0 ∧ q.coeff x₂ ≠ 0 ∧ x₁ + x₂ = x := by
  rw [AddMonoidAlgebra.mul_def] at h
  unfold Finsupp.sum at h
  rw [coeff_finset_sum_apply] at h
  obtain ⟨x₁, hx₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_finset_sum_apply] at h1
  obtain ⟨x₂, hx₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [Finsupp.mem_support_iff] at hx₁ hx₂
  refine ⟨x₁, x₂, hx₁, hx₂, ?_⟩
  by_contra hne
  apply h2
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne' hne

private lemma splitColumn_coeff_ne_zero {k : ℕ} {x : (ℕ → ℕ) × (ℕ → ℕ)}
    (hx : (splitColumn k).coeff x ≠ 0) :
    ∃ i : Fin (k + 1), x = (column i.val, column (k - i.val)) := by
  unfold splitColumn at hx
  rw [coeff_finset_sum_apply] at hx
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  refine ⟨i, ?_⟩
  by_contra hne
  apply hi
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne hne

private lemma prod_splitColumn_support {m : ℕ} (h : Fin m → ℕ) :
    ∀ (s : Finset (Fin m)) (μ ν : ℕ → ℕ),
      (∏ j ∈ s, splitColumn (h j)).coeff (μ, ν) ≠ 0 →
      ∃ f : Fin m → ℕ,
        (∀ j ∈ s, f j ≤ h j) ∧
        (∀ r, μ r = ∑ j ∈ s, column (f j) r) ∧
        (∀ t, ν t = ∑ j ∈ s, column (h j - f j) t) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro μ ν hne
    simp only [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hne
    have hzero : (μ, ν) = 0 := by
      by_contra h0
      exact hne (Finsupp.single_eq_of_ne h0)
    rcases Prod.mk.inj hzero with ⟨rfl, rfl⟩
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    intro μ ν hne
    rw [Finset.prod_insert ha] at hne
    obtain ⟨x₁, x₂, hx₁, hx₂, hadd⟩ := exists_add_of_mul_coeff_ne_zero hne
    obtain ⟨i, rfl⟩ := splitColumn_coeff_ne_zero hx₁
    obtain ⟨f, hf, hμ, hν⟩ := ih x₂.1 x₂.2 hx₂
    refine ⟨fun j => if j = a then i.val else f j, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hja : j = a
      · subst hja; simp; omega
      · simp [hja, hf j (Finset.mem_of_mem_insert_of_ne hj hja)]
    · intro r
      have h1 : column i.val r + x₂.1 r = μ r := congrFun (congrArg Prod.fst hadd) r
      rw [← h1, hμ r, Finset.sum_insert ha]
      simp only [ite_true]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hja : j ≠ a := fun hEq => ha (hEq ▸ hj)
      simp [hja]
    · intro t
      have h2 : column (h a - i.val) t + x₂.2 t = ν t := congrFun (congrArg Prod.snd hadd) t
      rw [← h2, hν t, Finset.sum_insert ha]
      simp only [ite_true]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hja : j ≠ a := fun hEq => ha (hEq ▸ hj)
      simp [hja]

private lemma sum_eq_ite_second (a b u k : ℕ) :
    (∑ s ∈ Finset.range k, if u = a + s ∧ u < b then (1 : ℕ) else 0) =
      if a ≤ u ∧ u < b ∧ u < a + k then 1 else 0 := by
  by_cases h : a ≤ u ∧ u < b ∧ u < a + k
  · rw [if_pos h]
    rw [Finset.sum_eq_single (u - a)]
    · rw [if_pos]; omega
    · intro s _ hne; rw [if_neg]; omega
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_range] at hs
    rw [if_neg]; omega

private lemma sum_eq_ite_first (a b u k : ℕ) :
    (∑ i ∈ Finset.range k, if i = a + u ∧ i < b then (1 : ℕ) else 0) =
      if a + u < k ∧ a + u < b then 1 else 0 := by
  by_cases h : a + u < k ∧ a + u < b
  · rw [if_pos h]
    rw [Finset.sum_eq_single (a + u)]
    · rw [if_pos]; omega
    · intro i _ hne; rw [if_neg]; omega
    · intro hmem; exfalso; apply hmem; rw [Finset.mem_range]; omega
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg]; omega

theorem OMA.solution : type_of% @OMA.S_mo_474725.main := by
  intro m h μ ν hcoeff
  obtain ⟨f, hf, hμ, hν⟩ := prod_splitColumn_support h Finset.univ μ ν hcoeff
  have hf' : ∀ j : Fin m, f j ≤ h j := fun j => hf j (Finset.mem_univ j)
  let M : ℕ := (∑ j : Fin m, h j) + 1
  have hltM : ∀ j : Fin m, h j < M := by
    intro j
    have hle : h j ≤ ∑ k : Fin m, h k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  refine ⟨M, M, fun r t => ∑ j : Fin m, if r = f j + t ∧ r < h j then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t hrt
    apply Finset.sum_eq_zero
    intro j _
    have := hltM j
    rw [if_neg]; omega
  · intro r
    rw [hμ r, Finset.sum_comm, ← Finset.sum_add_distrib]
    unfold heightSum
    apply Finset.sum_congr rfl
    intro j _
    rw [sum_eq_ite_second (f j) (h j) r M]
    unfold column
    have := hf' j
    have := hltM j
    split_ifs <;> omega
  · intro t
    rw [hν t, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [sum_eq_ite_first (f j) (h j) t M]
    unfold column
    have := hf' j
    have := hltM j
    split_ifs <;> omega
  · intro r t
    rw [hμ (r + 1), hμ r, Finset.sum_comm, Finset.sum_comm (s := Finset.range t),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [sum_eq_ite_second (f j) (h j) (r + 1) (t + 1),
      sum_eq_ite_second (f j) (h j) r t]
    unfold column
    have := hf' j
    split_ifs <;> omega
  · intro r t
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range r)]
    apply Finset.sum_le_sum
    intro j _
    rw [sum_eq_ite_first (f j) (h j) (t + 1) (r + 1),
      sum_eq_ite_first (f j) (h j) t r]
    split_ifs <;> omega
