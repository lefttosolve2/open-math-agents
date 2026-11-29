import OMAStatements.S_oeis_a220237

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a220237

private lemma collatzStep_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ collatzStep m := by
  unfold collatzStep
  split_ifs with he
  · rcases he with ⟨r, rfl⟩
    omega
  · omega

private lemma collatzStep_iter_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ collatzStep^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact collatzStep_pos ih

theorem main_proof : CollatzConjecture → ∀ n : ℕ, 1 ≤ n → T n 1 = some 1 := by
  intro hcc n hn
  have h : ∃ k : ℕ, collatzStep^[k] n = 1 := hcc n (by omega)
  have h1_traj : 1 ∈ trajectory n h := by
    unfold trajectory
    exact List.mem_map.mpr ⟨Nat.find h, List.mem_range.mpr (Nat.lt_succ_self _), Nat.find_spec h⟩
  have hge_traj : ∀ x ∈ trajectory n h, 1 ≤ x := by
    intro x hx
    unfold trajectory at hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    exact collatzStep_iter_pos k hn
  set S := (trajectory n h).mergeSort (· ≤ ·) with hS_def
  have hperm : S.Perm (trajectory n h) := List.mergeSort_perm _ _
  have h1_S : 1 ∈ S := hperm.mem_iff.mpr h1_traj
  have hge_S : ∀ x ∈ S, 1 ≤ x := fun x hx => hge_traj x (hperm.mem_iff.mp hx)
  have hsorted : S.Pairwise (fun a b => decide (a ≤ b) = true) := by
    refine List.pairwise_mergeSort (le := fun a b => decide (a ≤ b)) ?_ ?_ _
    · intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc
    · intro a b
      by_cases hab : a ≤ b <;> simp [hab] <;> omega
  have hT : T n 1 = S[0]? := by
    simp [T, row, hn, h, hS_def]
  rw [hT]
  cases hS : S with
  | nil =>
    rw [hS] at h1_S
    cases h1_S
  | cons a t =>
    simp only [List.getElem?_cons_zero, Option.some.injEq]
    have ha_ge : 1 ≤ a := hge_S a (by simp [hS])
    rw [hS] at h1_S hsorted
    rcases List.mem_cons.mp h1_S with rfl | h1_t
    · rfl
    · have ha_le : decide (a ≤ 1) = true := (List.pairwise_cons.mp hsorted).1 1 h1_t
      simp only [decide_eq_true_eq] at ha_le
      omega

end OMA.S_oeis_a220237

theorem OMA.solution : type_of% @OMA.S_oeis_a220237.main :=
  OMA.S_oeis_a220237.main_proof
