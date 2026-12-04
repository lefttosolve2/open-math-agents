import OMAStatements.S_mo_198082
import Mathlib

lemma OMA.key_198082 {X : Type} [DecidableEq X] (f : Finset X → ℝ) (mf : Monotone f)
    (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B, f (insert x B) - f B ≤ f (insert x A) - f A)
    (A T : Finset X) : f (A ∪ T) - f A ≤ ∑ x ∈ T, (f (insert x A) - f A) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T' hy ih =>
    rw [Finset.sum_insert hy, Finset.union_insert]
    have h0 : 0 ≤ f (insert y A) - f A := sub_nonneg.mpr (mf (Finset.subset_insert y A))
    by_cases hmem : y ∈ A ∪ T'
    · rw [Finset.insert_eq_of_mem hmem]
      linarith
    · have h1 := dr A (A ∪ T') Finset.subset_union_left y hmem
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X _ f mf dr S pick step best O k hk hc
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hnn : (0:ℝ) ≤ 1 - 1/(k:ℝ) := by
    have h : (1:ℝ)/(k:ℝ) ≤ 1 := by
      rw [div_le_one hkR]; exact hk1
    linarith
  have hstep : ∀ i, f O - f (S (i+1)) ≤ (1 - 1/(k:ℝ)) * (f O - f (S i)) := by
    intro i
    have hg : 0 ≤ f (S (i+1)) - f (S i) := by
      have hsub : S i ⊆ S (i+1) := by rw [step i]; exact Finset.subset_insert _ _
      exact sub_nonneg.mpr (mf hsub)
    have h1 : f O ≤ f (S i ∪ O) := mf Finset.subset_union_right
    have h2 := OMA.key_198082 f mf dr (S i) O
    have h3 : ∑ x ∈ O, (f (insert x (S i)) - f (S i)) ≤ O.card • (f (S (i+1)) - f (S i)) :=
      Finset.sum_le_card_nsmul _ _ _ (fun x _ => best i x)
    rw [nsmul_eq_mul] at h3
    have hcR : (O.card : ℝ) ≤ (k:ℝ) := by exact_mod_cast hc
    have h4 : (O.card : ℝ) * (f (S (i+1)) - f (S i)) ≤ (k:ℝ) * (f (S (i+1)) - f (S i)) :=
      mul_le_mul_of_nonneg_right hcR hg
    have h5 : f O - f (S i) ≤ (k:ℝ) * (f (S (i+1)) - f (S i)) := by linarith
    have h6 : (1 - 1/(k:ℝ)) * (f O - f (S i)) = (f O - f (S i)) - (f O - f (S i)) / k := by ring
    rw [h6]
    have h7 : (f O - f (S i)) / k ≤ f (S (i+1)) - f (S i) := by
      rw [div_le_iff₀ hkR]; linarith
    linarith
  have part1 : ∀ i, f O - f (S i) ≤ (1 - 1/(k : ℝ))^i * (f O - f (S 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      calc f O - f (S (n+1)) ≤ (1 - 1/(k:ℝ)) * (f O - f (S n)) := hstep n
        _ ≤ (1 - 1/(k:ℝ)) * ((1 - 1/(k : ℝ))^n * (f O - f (S 0))) :=
            mul_le_mul_of_nonneg_left ih hnn
        _ = (1 - 1/(k : ℝ))^(n+1) * (f O - f (S 0)) := by ring
  refine ⟨part1, ?_⟩
  intro h0
  have hk' := part1 k
  rw [h0, sub_zero] at hk'
  linarith
