import OMAStatements.S_mo_239562

open OMA.S_mo_239562
open Finset

private lemma shapley_factorial_succ (n : ℕ) :
    ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

private lemma shapley_weight_split {m k : ℕ} (hk : k ≤ m) :
    w (m + 1) k + w (m + 1) (k + 1) = w m k := by
  have h₁ : m + 1 - k = (m - k) + 1 := by omega
  have h₂ : m + 1 - (k + 1) = m - k := by omega
  have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk
  unfold w
  rw [h₁, h₂, shapley_factorial_succ (m - k), shapley_factorial_succ k,
    shapley_factorial_succ (m + 1), hcast]
  push_cast
  have hf : (0 : ℝ) < ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 1)
  have hm : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp [hf.ne', hm] <;> ring

private lemma shapley_powerset_insert {P : Type*} [DecidableEq P]
    (s : Finset P) (j : P) :
    (insert j s).powerset = s.powerset ∪ s.powerset.image (insert j) := by
  ext t
  simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
  constructor
  · intro ht
    by_cases hjt : j ∈ t
    · right
      refine ⟨t.erase j, ?_, Finset.insert_erase hjt⟩
      intro x hx
      obtain ⟨hne, hxt⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (ht hxt)).resolve_left hne
    · left
      intro x hx
      rcases Finset.mem_insert.mp (ht hx) with h | h
      · subst x
        exact (hjt hx).elim
      · exact h
  · rintro (ht | ⟨u, hu, rfl⟩) x hx
    · exact Finset.mem_insert_of_mem (ht hx)
    · exact Finset.mem_insert.mpr ((Finset.mem_insert.mp hx).imp_right fun h => hu h)

private lemma shapley_payoff_diff {P : Type*} [DecidableEq P]
    (v : Finset P → ℝ) (s : Finset P) (i j : P) (hj : j ∉ s) :
    payoff v (insert j s) i - payoff v s i = edge v s i j := by
  have hnot : ∀ t ∈ s.powerset, j ∉ t :=
    fun t ht h => hj (Finset.mem_powerset.mp ht h)
  have hdisj : Disjoint s.powerset (s.powerset.image (insert j)) := by
    refine Finset.disjoint_left.mpr ?_
    intro t ht him
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp him
    exact hnot _ ht (Finset.mem_insert_self _ _)
  have hinj : ∀ a ∈ s.powerset, ∀ b ∈ s.powerset,
      insert j a = insert j b → a = b := by
    intro a ha b hb hab
    ext x
    by_cases hx : x = j
    · subst x
      simp [hnot a ha, hnot b hb]
    · have heq := Iff.of_eq (congrArg (fun t : Finset P => x ∈ t) hab)
      simpa only [Finset.mem_insert, hx, false_or] using heq
  unfold payoff edge
  rw [shapley_powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem (hnot t ht)]
  rw [← shapley_weight_split (Finset.card_le_card (Finset.mem_powerset.mp ht))]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_239562.main := by
  intro P inst v s i j hij hi hj
  refine ⟨shapley_payoff_diff v s i j hj, ?_⟩
  rw [shapley_payoff_diff v s j i hi]
  unfold edge
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.insert_comm j i t]
  ring
