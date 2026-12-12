import OMAStatements.S_oeis_a359807


open OMA.S_oeis_a359807

namespace OMA.Tolunsky

private def event : ℕ → ℕ
  | 0 => 0
  | i+1 => term i + i + 1

private lemma q7 (i : ℕ) : i ≤ event i := by
  cases i with
  | zero => rfl
  | succ i => simp only [event]; omega

private lemma q3 (n b : ℕ) :
    term n ≤ b ↔ ∀ i < n, event (i+1) ≤ n → event (i+1) ≤ b := by
  conv_lhs => rw [term]
  simp only [Finset.sup_le_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h i hi he
    have q := h ⟨i, hi⟩
    change (if event (i+1) ≤ n then event (i+1) else 0) ≤ b at q
    simpa [he] using q
  · intro h i
    change (if event (i.val+1) ≤ n then event (i.val+1) else 0) ≤ b
    split_ifs with he
    · exact h i i.isLt he
    · exact Nat.zero_le _

private lemma q4 {n i : ℕ} (h : event i ≤ n) : event i ≤ term n := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact (q3 n _).mp le_rfl i (by have := q7 (i+1); omega) h

private lemma q5 (n : ℕ) : term n ≤ n := (q3 n _).mpr fun _ _ h => h

private lemma q9 : Monotone term := by
  intro n m h
  exact (q3 n _).mpr fun _ _ he => q4 (he.trans h)

private lemma q1 : StrictMono event := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => have := q7 1; change 0 < event 1; omega
  | succ i =>
    have h : term i ≤ term (i+1) := q9 (Nat.le_succ i)
    simp only [event]
    omega

private lemma phase (i n : ℕ) :
    term n = event i ↔ event i ≤ n ∧ n < event (i+1) := by
  constructor
  · intro h
    refine ⟨h ▸ q5 n, ?_⟩
    by_contra! he
    have hh := q4 he
    have lt : event i < event (i+1) := q1 (Nat.lt_succ_self i)
    omega
  · rintro ⟨lo, hi⟩
    apply le_antisymm _ (q4 lo)
    apply (q3 n _).mpr
    intro j _ hj
    have h : j+1 < i+1 := q1.lt_iff_lt.mp (hj.trans_lt hi)
    exact q1.monotone (by omega)

private lemma covers (n : ℕ) : ∃ i, event i ≤ n ∧ n < event (i+1) := by
  induction n with
  | zero => exact ⟨0, le_rfl, q1 (Nat.zero_lt_succ 0)⟩
  | succ n ih =>
    obtain ⟨i, lo, hi⟩ := ih
    by_cases h : n+1 < event (i+1)
    · exact ⟨i, by omega, h⟩
    · have next : event (i+1) < event (i+1+1) := q1 (Nat.lt_succ_self (i+1))
      exact ⟨i+1, by omega, by omega⟩

private lemma grows (i : ℕ) : event i < event (i+1) := q1 (Nat.lt_succ_self i)

private def gap (i : ℕ) : ℕ := event (i+1) - event i

private lemma qd (i : ℕ) : 0 < gap i := Nat.sub_pos_of_lt (grows i)

private lemma q2 (i : ℕ) : event i + gap i = event (i+1) := by
  unfold gap
  have := grows i
  omega

private lemma qh : gap 0 = 1 := by
  have h := q5 0
  simp only [gap, event]
  omega

private lemma qc (t : ℕ) : gap (t+1) + term t = term (t+1)+1 := by
  have h : term t ≤ term (t+1) := q9 (Nat.le_succ t)
  simp only [gap, event]
  omega

private lemma qb (i t : ℕ) (lo : event i ≤ t) (hi : t+1 < event (i+1)) :
    gap (t+1) = 1 := by
  have left := (phase i t).mpr ⟨lo, by omega⟩
  have right := (phase i (t+1)).mpr ⟨by omega, hi⟩
  have inc := qc t
  omega

private lemma qg (i : ℕ) : gap (event (i+1)) = gap i + 1 := by
  have lt := grows i
  have h : event (i+1)-1+1 = event (i+1) := by omega
  have left := (phase i (event (i+1)-1)).mpr ⟨by omega, by omega⟩
  have right := (phase (i+1) (event (i+1))).mpr ⟨le_rfl, grows (i+1)⟩
  have inc := qc (event (i+1)-1)
  rw [h] at inc
  have eq := q2 i
  omega

private def q0 (p len : ℕ) : List ℕ :=
  match len with
  | 0 => []
  | k+1 => gap p :: q0 (p+1) k

private lemma q6 (p u v : ℕ) :
    q0 p (u+v) = q0 p u ++ q0 (p+u) v := by
  induction u generalizing p with
  | zero => simp [q0]
  | succ u ih =>
    rw [show u+1+v = (u+v)+1 by omega]
    simp only [q0, List.cons_append]
    rw [ih, show p+1+u = p+(u+1) by omega]

private lemma qa (p len : ℕ) (h : ∀ t, p ≤ t → t < p+len → gap t = 1) :
    q0 p len = List.replicate len 1 := by
  induction len generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [q0, h p le_rfl (by omega), List.replicate_succ]
    congr 1
    exact ih (p+1) (fun t lo hi => h t (by omega) (by omega))

private lemma qi (i : ℕ) : q0 (event i+1) (gap i) = substLetter (gap i) := by
  have pos := qd i
  have sum := q2 i
  have ones : q0 (event i+1) (gap i-1) = List.replicate (gap i-1) 1 := by
    apply qa
    intro t lo hi
    obtain ⟨u, rfl⟩ : ∃ u, t = u+1 := ⟨t-1, by omega⟩
    exact qb i u (by omega) (by omega)
  calc
    q0 (event i+1) (gap i) = q0 (event i+1) ((gap i-1)+1) := by congr 1; omega
    _ = q0 (event i+1) (gap i-1) ++ q0 (event i+1+(gap i-1)) 1 := q6 _ _ _
    _ = substLetter (gap i) := by
      rw [ones, show event i+1+(gap i-1) = event (i+1) by omega]
      simp [q0, qg, substLetter]

private lemma qe (i : ℕ) : unread i = gap i :: q0 (i+1) (event i-i) := by
  induction i with
  | zero => simp [unread, qh, event, q0]
  | succ i ih =>
    rw [unread, ih]
    change q0 (i+1) (event i-i) ++ substLetter (gap i) =
      gap (i+1) :: q0 (i+1+1) (event (i+1)-(i+1))
    have ei := q7 i
    have en := q7 (i+1)
    have sum := q2 i
    rw [← qi, ← show i+1+(event i-i) = event i+1 by omega, ← q6]
    rw [show event i-i+gap i = (event (i+1)-(i+1))+1 by omega, q0]

private lemma qf (i : ℕ) : runLength i = gap i := by
  rw [runLength, qe]
  rfl

private lemma q8 (i : ℕ) : start i = event i := by
  induction i with
  | zero => simp [start, event]
  | succ i ih =>
    calc start (i+1) = start i + runLength i := Finset.sum_range_succ _ _
         _ = _ := by rw [ih, qf, q2]

end OMA.Tolunsky

open OMA.Tolunsky

theorem OMA.solution : type_of% @OMA.S_oeis_a359807.main := by
  refine ⟨fun i => ⟨by rw [qf]; exact qd i, fun n => by simpa only [q8] using phase i n⟩, ?_⟩
  ext v
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨i, h⟩ := covers n
    exact ⟨i, (q8 i).trans ((phase i n).mpr h).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨event i, ?_⟩
    rw [q8]
    exact (phase i _).mpr ⟨le_rfl, grows i⟩
