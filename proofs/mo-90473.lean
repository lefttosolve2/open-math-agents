import OMAStatements.S_mo_90473

noncomputable def psi (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma h10 : (1 : ZMod 2) ≠ 0 := by decide

lemma h11 : (1 : ZMod 2) + 1 = 0 := by decide

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma psi_eq (a : ZMod 2) : (-1:ℝ)^(a.val) = psi a := by
  have v1 : (1:ZMod 2).val = 1 := rfl
  rcases z2 a with rfl | rfl <;> simp [psi, v1, h10]

lemma psi_add (a b : ZMod 2) : psi (a + b) = psi a * psi b := by
  rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;> simp [psi, h10, h11]

lemma psi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    psi (∑ i ∈ s, f i) = ∏ i ∈ s, psi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, psi_add, ih]

lemma psi_sum_char (b : ZMod 2) : ∑ a : ZMod 2, psi (a * b) = if b = 0 then 2 else 0 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair h10.symm]
  rcases z2 b with rfl | rfl <;> simp [psi, h10]
  norm_num

lemma char_sum (n : ℕ) (y : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, psi (x ⬝ᵥ y) = if y = 0 then (2:ℝ)^n else 0 := by
  have h : ∀ x : Fin n → ZMod 2, psi (x ⬝ᵥ y) = ∏ i, psi (x i * y i) := by
    intro x
    unfold dotProduct
    exact psi_sum _ _
  simp_rw [h]
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (ZMod 2)))
    (fun i a => psi (a * y i))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp_rw [psi_sum_char]
  by_cases hy : y = 0
  · subst hy; simp
  · rw [if_neg hy]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra hc; push Not at hc; exact hy (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma sq_bound (n : ℕ) (A B : Finset (Fin n → ZMod 2)) :
    (∑ x ∈ A, ∑ y ∈ B, psi (x ⬝ᵥ y))^2 ≤ (A.card : ℝ) * ((2:ℝ)^n * B.card) := by
  classical
  have h1 := sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => ∑ y ∈ B, psi (x ⬝ᵥ y))
  have h2 : ∑ x ∈ A, (∑ y ∈ B, psi (x ⬝ᵥ y))^2 ≤ ∑ x, (∑ y ∈ B, psi (x ⬝ᵥ y))^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h3 : ∑ x, (∑ y ∈ B, psi (x ⬝ᵥ y))^2 = (2:ℝ)^n * B.card := by
    have : ∀ x : Fin n → ZMod 2, (∑ y ∈ B, psi (x ⬝ᵥ y))^2
        = ∑ y ∈ B, ∑ y' ∈ B, psi (x ⬝ᵥ (y + y')) := by
      intro x
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      rw [dotProduct_add, psi_add]
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := B)]
    have h4 : ∀ y y' : Fin n → ZMod 2, ∑ x, psi (x ⬝ᵥ (y + y')) = if y = y' then (2:ℝ)^n else 0 := by
      intro y y'
      rw [char_sum]
      have : y + y' = 0 ↔ y = y' := by
        constructor
        · intro h
          funext i
          have := congrFun h i
          simp only [Pi.add_apply, Pi.zero_apply] at this
          generalize y i = a at this ⊢
          generalize y' i = b at this ⊢
          revert a b; decide
        · intro h; subst h; funext i; simp only [Pi.add_apply, Pi.zero_apply]
          generalize y i = a; revert a; decide
      simp only [this]
    simp_rw [h4]
    simp [Finset.sum_ite_eq, mul_comm]
  calc _ ≤ _ := h1
    _ ≤ (A.card : ℝ) * ∑ x, (∑ y ∈ B, psi (x ⬝ᵥ y))^2 := by gcongr
    _ = _ := by rw [h3]

theorem OMA.solution : type_of% @OMA.S_mo_90473.main := by
  intro n ε A B hε h
  have hε2 : 0 < ε^2 := by positivity
  have hpos : 0 < (A.card : ℝ) * B.card := lt_of_lt_of_le (by positivity) h
  have hmul : (2:ℝ)^n ≤ ε^2 * ((A.card : ℝ) * B.card) := by
    rw [div_le_iff₀ hε2] at h; linarith
  have hS := sq_bound n A B
  simp_rw [psi_eq]
  set S := ∑ x ∈ A, ∑ y ∈ B, psi (x ⬝ᵥ y)
  set P := (A.card : ℝ) * B.card
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  apply abs_le_of_sq_le_sq _ (by positivity)
  have : S^2 ≤ 2^n * P := by
    have : (A.card : ℝ) * ((2:ℝ)^n * B.card) = 2^n * P := by simp only [P]; ring
    linarith
  calc S^2 ≤ 2^n * P := this
    _ ≤ (ε^2 * P) * P := by gcongr
    _ = (ε * P)^2 := by ring
