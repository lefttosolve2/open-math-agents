import OMAReductions.R_oeis_a401617_R1

private def borrowDigits (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | 0 :: t => (b - 1) :: borrowDigits b t
  | (d + 1) :: t => if d = 0 ∧ t = [] then [] else d :: t

private theorem digits_sub_one (b n : ℕ) (hb : 2 ≤ b) (hn : 0 < n) :
    Nat.digits b (n - 1) = borrowDigits b (Nat.digits b n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hv := Nat.mod_add_div n b
    have hd := Nat.mod_lt n (by omega : 0 < b)
    rw [Nat.digits_def' hb hn]
    cases hr : n % b with
    | zero =>
      have hq : 0 < n / b := by
        apply Nat.pos_of_ne_zero
        intro hzero
        rw [hr, hzero, Nat.mul_zero] at hv
        omega
      simp only [borrowDigits]
      rw [← ih (n / b) (Nat.div_lt_self hn hb) hq]
      have hprod : b * (n / b - 1) + b = b * (n / b) := by
        calc
          b * (n / b - 1) + b = b * ((n / b - 1) + 1) := by ring
          _ = b * (n / b) := by rw [Nat.sub_add_cancel hq]
      have hs : n - 1 = (b - 1) + b * (n / b - 1) := by
        rw [hr] at hv
        omega
      rw [hs]
      exact Nat.digits_add b hb _ _ (by omega) (Or.inl (by omega))
    | succ d =>
      have hs : n - 1 = d + b * (n / b) := by
        rw [hr] at hv
        omega
      simp only [borrowDigits]
      by_cases h : d = 0 ∧ n / b = 0
      · obtain ⟨rfl, hq⟩ := h
        simp [hs, hq]
      · rw [if_neg (fun h' => h ⟨h'.1, Nat.digits_eq_nil_iff_eq_zero.mp h'.2⟩), hs]
        exact Nat.digits_add b hb _ _ (by omega) (by omega)

private theorem borrow_zero_block (b k : ℕ) (tail : List ℕ) :
    borrowDigits b (List.replicate k 0 ++ tail) =
      List.replicate k (b - 1) ++ borrowDigits b tail := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, borrowDigits, ih]

private theorem borrow_run (b k d : ℕ) (hk : 0 < k) (left right : List ℕ) :
    ∃ d' : ℕ, (List.replicate k d').IsInfix
      (borrowDigits b (left ++ List.replicate (k + 1) d ++ right)) := by
  induction left with
  | nil =>
    simp only [List.nil_append]
    cases d with
    | zero =>
      refine ⟨b - 1, [], (b - 1) :: borrowDigits b right, ?_⟩
      rw [borrow_zero_block, List.replicate_succ']
      simp
    | succ d =>
      have htail : List.replicate k (d + 1) ++ right ≠ [] := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        simp [List.replicate_succ]
      refine ⟨d + 1, [d], right, ?_⟩
      simp [List.replicate_succ, borrowDigits, htail]
  | cons a left ih =>
    cases a with
    | zero =>
      obtain ⟨d', pre, post, h⟩ := ih
      refine ⟨d', (b - 1) :: pre, post, ?_⟩
      simpa only [List.cons_append, borrowDigits] using congrArg (List.cons (b - 1)) h
    | succ a =>
      have htail : left ++ List.replicate (k + 1) d ++ right ≠ [] := by simp
      refine ⟨d, a :: left, d :: right, ?_⟩
      simp only [List.cons_append, borrowDigits, htail, and_false, if_false]
      rw [List.replicate_succ']
      simp [List.append_assoc]

theorem OMA.solution : OMA.R_oeis_a401617_R1.H2 := by
  intro n k hk run
  obtain ⟨b, d, hb, left, right, shape⟩ := run
  obtain ⟨d', witness⟩ := borrow_run b k d (by omega) left right
  refine ⟨b, d', hb, ?_⟩
  rw [shape, ← digits_sub_one b (n + 1) hb (by omega)] at witness
  simpa using witness
