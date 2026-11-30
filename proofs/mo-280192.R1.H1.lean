import OMAReductions.R_mo_280192_R1

set_option maxHeartbeats 4000000 in
private def chk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, A, B =>
      let m := (A - 1) / B + 1
      decide (A + m ≤ B * m) && chk n (3 * A) (2 * B)

set_option maxHeartbeats 4000000 in
private lemma chk_sound (n A B : ℕ) (h : chk n A B = true) :
    ∀ j < n, A * 3 ^ j + ((A * 3 ^ j - 1) / (B * 2 ^ j) + 1) ≤
      (B * 2 ^ j) * ((A * 3 ^ j - 1) / (B * 2 ^ j) + 1) := by
  induction n generalizing A B with
  | zero =>
      intro j hj
      omega
  | succ n ih =>
      intro j hj
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨h0, hrest⟩ := h
      cases j with
      | zero =>
          simpa using h0
      | succ j' =>
          have hj' : j' < n := by omega
          have hstep := ih (3 * A) (2 * B) hrest j' hj'
          convert hstep using 2 <;> ring_nf

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_mo_280192_R1.H1 := by
  intro i
  have h := chk_sound 4095 9 4 (by decide) i.val i.isLt
  have e1 : 9 * 3 ^ i.val = 3 ^ (i.val + 2) := by ring_nf
  have e2 : 4 * 2 ^ i.val = 2 ^ (i.val + 2) := by ring_nf
  simpa [e1, e2] using h
