import OMAStatements.S_mo_198082

namespace OMA.P_mo_198082

open OMA.S_mo_198082

theorem solution : ∀ {X : Type} [DecidableEq X] (f : Finset X → ℝ) (mf : Monotone f) (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B, f (insert x B) - f B ≤ f (insert x A) - f A) (S : ℕ → Finset X) (pick : ℕ → X) (step : ∀ i, S (i+1) = insert (pick i) (S i)) (best : ∀ i x, f (insert x (S i)) - f (S i) ≤ f (S (i+1)) - f (S i)) (O : Finset X) (k : ℕ) (hk : 0 < k) (hc : O.card ≤ k),
    (∀ i, f O - f (S i) ≤ (1 - 1/(k : ℝ))^i * (f O - f (S 0))) ∧
    (f (S 0) = 0 → (1 - (1 - 1/(k : ℝ))^k) * f O ≤ f (S k)) := by
  intro X _ f mf dr S pick step best O k hk hc
  have hsub : ∀ A B : Finset X, f (A ∪ B) - f B ≤ ∑ x ∈ A, (f (insert x B) - f B) := by
    intro A B
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih =>
      rw [Finset.sum_insert hx, Finset.insert_union]
      by_cases hmem : x ∈ A ∪ B
      · rw [Finset.insert_eq_of_mem hmem]
        have hnonneg : 0 ≤ f (insert x B) - f B :=
          sub_nonneg.mpr (mf (Finset.subset_insert x B))
        linarith
      · have h1 : f (insert x (A ∪ B)) - f (A ∪ B) ≤ f (insert x B) - f B :=
          dr B (A ∪ B) Finset.subset_union_right x hmem
        linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1m_nonneg : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (le_of_lt hkpos)
    linarith
  have hmain : ∀ i, f O - f (S i) ≤ (1 - 1 / (k : ℝ)) ^ i * (f O - f (S 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hmono : f O ≤ f (O ∪ S i) := mf Finset.subset_union_left
      have hsum := hsub O (S i)
      have hgain_nonneg : 0 ≤ f (S (i + 1)) - f (S i) := by
        rw [step i]
        exact sub_nonneg.mpr (mf (Finset.subset_insert _ _))
      have hsum_le : ∑ x ∈ O, (f (insert x (S i)) - f (S i)) ≤
          (O.card : ℝ) * (f (S (i + 1)) - f (S i)) := by
        calc ∑ x ∈ O, (f (insert x (S i)) - f (S i))
            ≤ ∑ _x ∈ O, (f (S (i + 1)) - f (S i)) :=
              Finset.sum_le_sum fun x _ => best i x
          _ = (O.card : ℝ) * (f (S (i + 1)) - f (S i)) := by
              simp [nsmul_eq_mul]; ring
      have hcard_le : (O.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc
      have hstep : f O - f (S i) ≤ (k : ℝ) * (f (S (i + 1)) - f (S i)) := by
        nlinarith
      have hstep' : f O - f (S (i + 1)) ≤ (1 - 1 / (k : ℝ)) * (f O - f (S i)) := by
        have hdiv : (f O - f (S i)) / (k : ℝ) ≤ f (S (i + 1)) - f (S i) :=
          (div_le_iff₀ hkpos).mpr (by linarith)
        have hrew : (1 - 1 / (k : ℝ)) * (f O - f (S i)) =
            (f O - f (S i)) - (f O - f (S i)) / (k : ℝ) := by ring
        linarith
      calc f O - f (S (i + 1))
          ≤ (1 - 1 / (k : ℝ)) * (f O - f (S i)) := hstep'
        _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ i * (f O - f (S 0))) :=
            mul_le_mul_of_nonneg_left ih h1m_nonneg
        _ = (1 - 1 / (k : ℝ)) ^ (i + 1) * (f O - f (S 0)) := by ring
  refine ⟨hmain, fun h0 => ?_⟩
  have hk_ineq := hmain k
  rw [h0, sub_zero] at hk_ineq
  linarith

end OMA.P_mo_198082

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := OMA.P_mo_198082.solution
