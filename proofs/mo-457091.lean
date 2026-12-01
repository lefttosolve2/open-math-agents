import OMAStatements.S_mo_457091

open OMA.S_mo_457091

namespace OMA.X_mo_457091

def numerators : List ℕ := [
  0, 1, 2, 1, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2,
  1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2,
  2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2,
  1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1,
  2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2,
  1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2,
  2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1,
  2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2,
  1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1,
  1, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 1,
  2]

def v (n : ℕ) : ℕ := numerators[n]?.getD 0

def blocks : List (Fin 3) := [0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1]

lemma sum_congr_before {u w : ℕ → ℕ} {n : ℕ} (h : ∀ k, 1 ≤ k → k < n → u k = w k) :
    S u n = S w n := by
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hk
  rw [h k h₁ h₂]

def partialSum : ℕ → ℚ
  | 0 => 0
  | n + 1 => partialSum n + (if n = 0 then 0 else (-1) ^ (n - 1) * (v n : ℚ) / n)

lemma partialSum_eq (n : ℕ) : S v n = partialSum n := by
  induction n with
  | zero => simp [S, partialSum]
  | succ n ih =>
    cases n with
    | zero => simp [S, partialSum]
    | succ k =>
      have h : 1 ≤ k + 1 := by omega
      rw [S, Nat.Ico_succ_right_eq_insert_Ico h, Finset.sum_insert (by simp)]
      change (-1) ^ (k + 1 - 1) * (v (k + 1) : ℚ) / (k + 1 : ℕ) + S v (k + 1) = _
      rw [ih]
      conv_rhs => rw [partialSum]
      simp only [Nat.succ_ne_zero, if_false]
      exact add_comm _ _

end OMA.X_mo_457091

open OMA.X_mo_457091

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : type_of% @OMA.S_mo_457091.main := by
  intro u h1 hmin
  have cert : ∀ i : Fin 201, 2 ≤ i.val →
      (v i.val = 1 ∧ Cond v i.val 1) ∨ (v i.val = 2 ∧ ¬ Cond v i.val 1 ∧ Cond v i.val 2) := by
    simp only [Cond, partialSum_eq]
    decide +kernel
  have hv (n : ℕ) (hl : 1 ≤ n) (hu : n < 201) : u n = v n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n = 1
      · subst n
        exact h1
      have h₂ : 2 ≤ n := by omega
      have hvCond (m : ℕ) : Cond u n m ↔ Cond v n m := by
        unfold Cond
        rw [sum_congr_before (fun k hk hn => ih k hn hk (hn.trans hu))]
      apply (hmin n h₂).unique
      rcases cert ⟨n, hu⟩ h₂ with ⟨he, hc⟩ | ⟨he, hn, hc⟩
      · rw [show v n = 1 from he]
        exact ⟨⟨by decide, (hvCond 1).mpr hc⟩, fun m hm => hm.1⟩
      · rw [show v n = 2 from he]
        refine ⟨⟨by decide, (hvCond 2).mpr hc⟩, ?_⟩
        intro m hm
        by_contra! h
        have hm1 : m = 1 := by have := hm.1; omega
        exact hn ((hvCond 1).mp (hm1 ▸ hm.2))
  refine ⟨blocks, by decide, ?_⟩
  calc
    (List.range' 51 150).map u = (List.range' 51 150).map v := by
      apply List.map_congr_left
      intro n hn
      have hm := List.mem_range'.mp hn
      exact hv n (by omega) (by omega)
    _ = ((blocks.map word).flatten).take 150 := by decide
