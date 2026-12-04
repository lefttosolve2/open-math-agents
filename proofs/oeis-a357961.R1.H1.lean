import OMAReductions.R_oeis_a357961_R1

open OMA.S_oeis_a357961

private def weightB : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m = 0 then 0 else m % 2 + weightB fuel (m / 2)

private lemma weightB_eq : ∀ (fuel m : ℕ), m < 2 ^ fuel → weightB fuel m = weight m := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [weightB, weight]
  | succ fuel ih =>
    intro m hm
    simp only [weightB, weight]
    split_ifs with hm0
    · subst hm0; simp
    · have hlt : m / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [Nat.digits_def' (by omega) (by omega), List.sum_cons, ih (m / 2) hlt]
      rfl

private def countUnused (l : List ℕ) (v : ℕ) : ℕ :=
  ((List.range v).filter (fun m => decide (0 < m ∧ m ∉ l))).length

private lemma countUnused_eq (l : List ℕ) (v : ℕ) :
    countUnused l v = Nat.count (fun m => 0 < m ∧ m ∉ l) v := by
  unfold countUnused
  rw [Nat.count_eq_card_filter_range]
  have hnodup : ((List.range v).filter (fun m => decide (0 < m ∧ m ∉ l))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext m
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_range]

private lemma next_eq_of_check (l : List ℕ) (v : ℕ)
    (hhead : l.headD 0 < 2 ^ 10)
    (hvpos : 0 < v) (hvmem : v ∉ l)
    (hcnt : countUnused l v = weightB 10 (l.headD 0) - 1) :
    next l = v := by
  unfold next
  rw [← weightB_eq 10 (l.headD 0) hhead, ← hcnt, countUnused_eq]
  exact Nat.nth_count (p := fun m => 0 < m ∧ m ∉ l) ⟨hvpos, hvmem⟩

private def seqTable : List ℕ := [
  1, 2, 3, 5, 6, 7, 9, 8, 4, 10, 12, 13, 15, 17, 14, 18, 16, 11, 21, 22,
  23, 25, 24, 20, 26, 28, 29, 31, 33, 27, 34, 30, 36, 32, 19, 38, 39, 41, 40, 37,
  43, 45, 46, 47, 49, 44, 48, 42, 51, 53, 54, 55, 57, 56, 52, 58, 60, 61, 63, 65,
  50, 62, 67, 64, 35, 68, 66, 69, 71, 73, 72, 70, 75, 77, 78, 79, 81, 76, 80, 74,
  83, 85, 86, 87, 89, 88, 84, 90, 92, 93, 95, 97, 91, 98, 94, 100, 96, 82, 101, 103,
  105, 104, 102, 107, 109, 110, 111, 113, 108, 112, 106, 115, 117, 118, 119, 121, 120, 116, 122, 124,
  125, 127, 129, 99, 126, 131, 123, 133, 128, 59, 135, 134, 132, 130, 136, 137, 139, 141, 142, 143
]

private def checkPrefix : List ℕ → List ℕ → Bool
  | _, [] => true
  | acc, v :: rest =>
    decide (acc.headD 0 < 2 ^ 10 ∧ 0 < v ∧ v ∉ acc ∧
      countUnused acc v = weightB 10 (acc.headD 0) - 1) &&
      checkPrefix (v :: acc) rest

private lemma checkPrefix_sound : ∀ (rest acc : List ℕ) (k : ℕ),
    acc = terms k →
    checkPrefix acc rest = true →
    ∀ j : ℕ, j < rest.length → a (k + 2 + j) = rest.getD j 0 := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ j hj; simp at hj
  | cons v tl ih =>
    intro acc k hacc h j hj
    simp only [checkPrefix, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hhd, hvpos, hvmem, hcnt⟩, hrest⟩
    have hnext : next acc = v := next_eq_of_check acc v hhd hvpos hvmem hcnt
    have hterms : v :: acc = terms (k + 1) := by
      simp only [terms, ← hacc, hnext]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      unfold a
      rw [show k + 2 - 1 = k + 1 by omega, ← hterms]
      rfl
    | succ j' =>
      simp only [List.getD_cons_succ]
      simp only [List.length_cons] at hj
      have hrec := ih (v :: acc) (k + 1) hterms hrest j' (by omega)
      rw [show k + 2 + (j' + 1) = k + 1 + 2 + j' by omega]
      exact hrec

private lemma seqPrefix_ok : checkPrefix [1] seqTable.tail = true := by decide +kernel
private lemma seqTable_head : seqTable.getD 0 0 = 1 := by decide +kernel
private lemma seqTable_len : seqTable.length = 140 := by decide +kernel

private lemma a_eq_seqTable (m : ℕ) (hm1 : 1 ≤ m) (hmle : m ≤ 140) :
    a m = seqTable.getD (m - 1) 0 := by
  by_cases hm : m = 1
  · subst hm
    rw [Nat.sub_self, seqTable_head]
    simp [a, terms]
  · have h := checkPrefix_sound seqTable.tail [1] 0 rfl seqPrefix_ok (m - 2)
    have htl_len : seqTable.tail.length = 139 := by
      rw [List.length_tail, seqTable_len]
    rw [htl_len] at h
    have h1 := h (by omega)
    rw [show 0 + 2 + (m - 2) = m by omega] at h1
    rw [h1]
    cases hst : seqTable with
    | nil =>
      have hlen := seqTable_len
      rw [hst] at hlen
      simp at hlen
    | cons hd tl =>
      simp only [List.tail_cons]
      have : m - 1 = (m - 2) + 1 := by omega
      rw [this, List.getD_cons_succ]

private def stepT (T : List ℕ) (x : ℕ) : ℕ := T.getD (x - 1) 0

private def checkOrbit (T : List ℕ) (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x = n)
  | fuel + 1, x =>
    decide (1 ≤ x ∧ x ≤ 140) && checkOrbit T n fuel (stepT T x)

private lemma checkOrbit_sound (T : List ℕ) (hT : ∀ m, 1 ≤ m → m ≤ 140 → a m = stepT T m)
    (n : ℕ) : ∀ (fuel x : ℕ), checkOrbit T n fuel x = true → a^[fuel] x = n := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    simp only [checkOrbit, decide_eq_true_eq] at h
    simpa using h
  | succ f ih =>
    intro x h
    simp only [checkOrbit, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Function.iterate_succ_apply, hT x h.1.1 h.1.2]
    exact ih (stepT T x) h.2

private def cycLens : List ℕ := [
  1, 1, 1, 5, 5, 5, 5, 1, 5, 1, 8, 8, 8, 8, 8, 8, 8, 8, 38, 38, 38, 38, 38, 38, 38,
  38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 3, 38, 3, 3, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38,
  38, 2, 38, 38, 2, 38, 38, 38, 53, 38, 38, 1, 53, 1, 38, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53,
  53, 53, 53, 53, 53, 53, 53, 53, 2, 53, 53, 2, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 9, 53
]

private def checkCycs : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | n, k :: rest, T =>
    decide (1 ≤ k) && checkOrbit T n k n && checkCycs (n + 1) rest T

private lemma checkCycs_sound : ∀ (i : ℕ) (L T : List ℕ),
    (∀ m, 1 ≤ m → m ≤ 140 → a m = stepT T m) →
    checkCycs i L T = true →
    ∀ n : ℕ, i ≤ n → n < i + L.length → ∃ k : ℕ, 1 ≤ k ∧ a^[k] n = n := by
  intro i L T hT
  induction L generalizing i with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons k tl ih =>
    intro h n h1 h2
    simp only [checkCycs, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hk1, horb⟩, hrest⟩
    by_cases hni : n = i
    · subst hni
      exact ⟨k, hk1, checkOrbit_sound T hT n k n horb⟩
    · simp only [List.length_cons] at h2
      exact ih (i + 1) hrest n (by omega) (by omega)

private lemma cycLens_ok : checkCycs 1 cycLens seqTable = true := by decide +kernel
private lemma cycLens_len : cycLens.length = 100 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a357961_R1.H1 := by
  intro n hle h1
  have h := checkCycs_sound 1 cycLens seqTable a_eq_seqTable cycLens_ok n h1
  rw [cycLens_len] at h
  exact h (by omega)
