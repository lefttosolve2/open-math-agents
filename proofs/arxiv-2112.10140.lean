import OMAStatements.S_arxiv_2112_10140

open OMA.S_arxiv_2112_10140

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  let a : ℕ → V := Nat.rec v (fun n x => step A α n x + b n)
  have ha (n : ℕ) : a (n + 1) = step A α n (a n) + b n := rfl
  refine ⟨a, ⟨?_, rfl, ha⟩, ?_⟩
  · obtain ⟨N, hb⟩ := hb
    have hblock (s : ℕ) (hs : N ≤ s) (hcast : (s : k) = 0) (m : ℕ) :
        a (s + m) = transition A α m (a s) := by
      induction m with
      | zero => simp [transition]
      | succ m ih =>
        have hstep : step A α (s + m) = step A α m := by
          simp [step, Nat.cast_add, hcast]
        rw [Nat.add_succ, ha, hb _ (hs.trans (Nat.le_add_right s m)), add_zero,
          hstep, ih, transition, Module.End.mul_apply]
    let start (j : ℕ) := (N + j) * p
    have hstart_ge (j : ℕ) : N ≤ start j := calc
      N ≤ N + j := Nat.le_add_right N j
      _ = (N + j) * 1 := (Nat.mul_one _).symm
      _ ≤ start j := Nat.mul_le_mul_left _ hp
    have hstart_cast (j : ℕ) : (start j : k) = 0 := by
      simp [start, Nat.cast_mul]
    have hiter (j : ℕ) : a (start j) = (transition A α p ^ j) (a (start 0)) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hs : start (j + 1) = start j + p := by
          change (N + (j + 1)) * p = (N + j) * p + p
          rw [← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
        rw [hs, hblock (start j) (hstart_ge j) (hstart_cast j) p, ih, pow_succ',
          Module.End.mul_apply]
    obtain ⟨e, he⟩ := hnil
    have hzero : a (start e) = 0 := by
      rw [hiter, he, LinearMap.zero_apply]
    refine ⟨start e, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hblock (start e) (hstart_ge e) (hstart_cast e) m, hzero, map_zero]
  · intro c hc
    funext n
    induction n with
    | zero => exact hc.2.1
    | succ n ih => rw [hc.2.2 n, ha n, ih]
