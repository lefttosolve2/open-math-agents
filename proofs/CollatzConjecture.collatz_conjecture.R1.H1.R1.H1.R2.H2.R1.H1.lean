import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R1

-- Credit: @HrBDev

/-! # Finite Collatz descent below 2^20 -/

namespace CollatzDescent

def halves (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def falls (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | t+1, x => if x < n then true else falls n t (halves x)

def block : ℕ → ℕ → Bool
  | 0, i => falls (4*i+3) 256 (4*i+3)
  | d+1, i => block d (2*i) && block d (2*i+1)

private lemma readBlock (d i : ℕ) (ok : block d i = true) (j : ℕ)
    (hj : j / 2^d = i) : falls (4*j+3) 256 (4*j+3) = true := by
  induction d generalizing i with
  | zero =>
    simp at hj
    subst i
    exact ok
  | succ d ih =>
    rw [block, Bool.and_eq_true] at ok
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at hj
    rcases show j / 2^d = 2*i ∨ j / 2^d = 2*i+1 by omega with h | h
    · exact ih _ ok.1 h
    · exact ih _ ok.2 h

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 4096 in
theorem checked : block 18 0 = true := by
  -- Split the table to limit the kernel's working set.
  iterate 4
    all_goals rw [block, Bool.and_eq_true]; constructor
  all_goals as_aux_lemma => decide +kernel




theorem descends (f : ℕ → ℕ) (hf : ∀ x, 1 < x → f x = halves x)
    (n : ℕ) (hn : 1 < n) (hmax : n < 1048576) : ∃ j : ℕ, f^[j] n < n := by
  have sound : ∀ t x, falls n t x = true → ∃ j, f^[j] x < n := by
    intro t
    induction t with
    | zero =>
      intro x h
      exact ⟨0, of_decide_eq_true h⟩
    | succ t ih =>
      intro x h
      by_cases hlt : x < n
      · exact ⟨0, hlt⟩
      rw [falls, if_neg hlt] at h
      obtain ⟨j, hj⟩ := ih _ h
      exact ⟨j+1, by rw [Function.iterate_succ_apply, hf x (by omega)]; exact hj⟩
  by_cases h : n = 4 * (n/4) + 3
  · have ok := readBlock 18 0 checked (n/4) (Nat.div_eq_of_lt (by norm_num; omega))
    rw [← h] at ok
    exact sound 256 n ok
  have hsmall : halves n < n ∨ halves (halves n) < n := by
    simp only [halves]
    split_ifs <;> omega
  by_cases lt : halves n < n
  · exact ⟨1, by rw [Function.iterate_one, hf n hn]; exact lt⟩
  · refine ⟨2, ?_⟩
    change f (f n) < n
    rw [hf n hn, hf _ (by omega)]
    exact hsmall.resolve_left lt

end CollatzDescent

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R1.H1 := by
  exact CollatzDescent.descends CollatzDescent.halves (fun _ _ => rfl)
