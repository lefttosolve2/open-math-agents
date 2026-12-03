import OMAStatements.S_mo_198082
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X _ f mf dr S pick step best O k hk hc
  have key : ∀ (A T : Finset X), f (A ∪ T) - f A ≤ ∑ x ∈ T, (f (insert x A) - f A) := by
    intro A T
    induction T using Finset.induction_on with
    | empty => simp
    | insert t T' ht ih =>
      rw [Finset.sum_insert ht]
      have e : A ∪ insert t T' = insert t (A ∪ T') := Finset.union_insert _ _ _
      rw [e]
      by_cases hmem : t ∈ A ∪ T'
      · rw [Finset.insert_eq_of_mem hmem]
        have hA : t ∈ A := by
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exact absurd h ht
        rw [Finset.insert_eq_of_mem hA]
        linarith
      · have := dr A (A ∪ T') Finset.subset_union_left t hmem
        linarith
  have hg : ∀ i, 0 ≤ f (S (i+1)) - f (S i) := by
    intro i
    have hsub : S i ⊆ S (i+1) := by
      rw [step i]
      exact Finset.subset_insert _ _
    linarith [mf hsub]
  have hd : ∀ i, f O - f (S i) ≤ (k : ℝ) * (f (S (i+1)) - f (S i)) := by
    intro i
    have h1 : f O ≤ f (S i ∪ O) := mf Finset.subset_union_right
    have h2 := key (S i) O
    have h3 : ∑ x ∈ O, (f (insert x (S i)) - f (S i)) ≤ ∑ _x ∈ O, (f (S (i+1)) - f (S i)) :=
      Finset.sum_le_sum (fun x _ => best i x)
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : (O.card : ℝ) * (f (S (i+1)) - f (S i)) ≤ (k : ℝ) * (f (S (i+1)) - f (S i)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hg i)
    linarith
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (0:ℝ) ≤ 1 - 1/(k:ℝ) := by
    have h1k : (1:ℝ) ≤ k := by exact_mod_cast hk
    rw [sub_nonneg, div_le_one hk']
    exact h1k
  have hrec : ∀ i, f O - f (S (i+1)) ≤ (1 - 1/(k:ℝ)) * (f O - f (S i)) := by
    intro i
    have h := hd i
    have e : (1 - 1/(k:ℝ)) * (f O - f (S i)) = (f O - f (S i)) - (f O - f (S i)) / k := by ring
    rw [e]
    have h5 : (f O - f (S i)) / k ≤ f (S (i+1)) - f (S i) := by
      rw [div_le_iff₀ hk']
      linarith
    linarith
  have hall : ∀ i, f O - f (S i) ≤ (1 - 1/(k:ℝ))^i * (f O - f (S 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      calc f O - f (S (n+1)) ≤ (1 - 1/(k:ℝ)) * (f O - f (S n)) := hrec n
        _ ≤ (1 - 1/(k:ℝ)) * ((1 - 1/(k:ℝ))^n * (f O - f (S 0))) :=
            mul_le_mul_of_nonneg_left ih hk1
        _ = (1 - 1/(k:ℝ))^(n+1) * (f O - f (S 0)) := by ring
  refine ⟨hall, fun h0 => ?_⟩
  have h := hall k
  rw [h0, sub_zero] at h
  linarith
