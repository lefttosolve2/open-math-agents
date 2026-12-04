import OMAStatements.S_mo_34936

open OMA.S_mo_34936

private lemma trace_word_value {K : Type*} [Field K] {n k : ℕ}
    (w : Word K n k) (hk : 2 ≤ k) : Matrix.trace w.value = 0 := by
  cases w with
  | leaf A => omega
  | bracket u v =>
    rw [Word.value, Matrix.trace_sub, Matrix.trace_mul_comm u.value v.value, sub_self]

private lemma trace_word_sum {K : Type*} [Field K] {n : ℕ}
    (l : List (Σ k : ℕ, Word K n k)) (h : ∀ w ∈ l, 2 ≤ w.1) :
    Matrix.trace (l.map (fun w => w.2.value)).sum = 0 := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.map_cons, List.sum_cons, Matrix.trace_add,
      trace_word_value w.2 (h w (List.mem_cons_self ..)), zero_add]
    exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem OMA.solution : type_of% @OMA.S_mo_34936.main := by
  intro K _ _ d h
  obtain ⟨n, hn, hA⟩ := h
  obtain ⟨l, hl, hs⟩ := hA 1
  have ht := trace_word_sum l (fun w hw => (hl w hw).1)
  rw [hs] at ht
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn) : (n : K) ≠ 0) (by simpa using ht)
