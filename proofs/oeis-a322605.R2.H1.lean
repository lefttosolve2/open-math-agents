import OMAReductions.R_oeis_a322605_R2

-- Step oeis-a322605.R2.H1: hypothesis H1 of reduction oeis-a322605.R2
-- Credit: @markgoho
-- H1 := ∀ k : ℕ, k ≤ 44 →     (P k ↔ k ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44} : Finset ℕ))

open OMA.S_oeis_a322605 OMA.R_oeis_a322605_R2

namespace OMA.A322605H1

/-- The Ulam numbers below 47. -/
abbrev small : List ℕ := [1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38]

/-- In a strictly decreasing list the sum of the two largest entries has exactly one
representation as a sum of two distinct entries. -/
lemma reps_top (a b : ℕ) (t : List ℕ) (h : (a :: b :: t).Pairwise (· > ·)) :
    reps (a :: b :: t) (a + b) = 1 := by
  have hab : b < a := (List.pairwise_cons.mp h).1 b (by simp)
  have hle : ∀ z ∈ a :: b :: t, z ≤ a := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_rfl
    · exact ((List.pairwise_cons.mp h).1 z hz).le
  have hle2 : ∀ z ∈ a :: b :: t, z ≠ a → z ≤ b := by
    intro z hz hne
    rcases List.mem_cons.mp hz with rfl | hz
    · exact absurd rfl hne
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 z hz).le
  unfold reps
  rw [Finset.card_eq_one]
  refine ⟨(b, a), ?_⟩
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hlt, hsum⟩
    have hya := hle y hy
    by_cases hy' : y = a
    · omega
    · have := hle2 y hy hy'
      omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by simp, by simp⟩, hab, by omega⟩

/-- For a strictly decreasing list with positive second entry, `next` exceeds the head. -/
lemma next_gt (a b : ℕ) (t : List ℕ) (h : (a :: b :: t).Pairwise (· > ·)) (hb : 0 < b) :
    a < next (a :: b :: t) := by
  have hne : {p : ℕ | (a :: b :: t).headD 0 < p ∧ reps (a :: b :: t) p = 1}.Nonempty :=
    ⟨a + b, by
      refine ⟨?_, reps_top a b t h⟩
      show a < a + b
      omega⟩
  have hmem := Nat.sInf_mem hne
  exact hmem.1

/-- Every stage of the Ulam list is strictly decreasing with a positive second entry. -/
lemma inv (k : ℕ) :
    ∃ a b t, ulamL k = a :: b :: t ∧ (a :: b :: t).Pairwise (· > ·) ∧ 0 < b := by
  induction k with
  | zero => exact ⟨2, 1, [], rfl, by simp, by norm_num⟩
  | succ k ih =>
    obtain ⟨a, b, t, he, hp, hb⟩ := ih
    have hgt := next_gt a b t hp hb
    have hab : b < a := (List.pairwise_cons.mp hp).1 b (by simp)
    refine ⟨next (a :: b :: t), a, b :: t, ?_, ?_, ?_⟩
    · show next (ulamL k) :: ulamL k = _
      rw [he]
    · rw [List.pairwise_cons]
      refine ⟨?_, hp⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hgt
      · have := (List.pairwise_cons.mp hp).1 z hz
        omega
    · omega

lemma next_13 :
    next [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 47 := by
  refine next_eq [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 47 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide
  · decide

lemma ulamL_13 :
    ulamL 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 12) :: ulamL 12 = _
  rw [ulamL_12, next_13]

/-- Earlier stages are contained in later ones. -/
lemma mem_mono (k d x : ℕ) (h : x ∈ ulamL k) : x ∈ ulamL (k + d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    show x ∈ next (ulamL (k + d)) :: ulamL (k + d)
    exact List.mem_cons_of_mem _ ih

/-- From stage 13 on, the head is at least 47 and every entry is small or at least 47. -/
lemma late (j : ℕ) :
    ∃ a l, ulamL (13 + j) = a :: l ∧ 47 ≤ a ∧ ∀ x ∈ a :: l, x ∈ small ∨ 47 ≤ x := by
  induction j with
  | zero =>
    refine ⟨47, [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1], ulamL_13, le_rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [small, List.mem_cons, List.not_mem_nil, or_false]
    omega
  | succ j ih =>
    obtain ⟨a, l, he, ha, hall⟩ := ih
    obtain ⟨a', b, t, he', hp, hb⟩ := inv (13 + j)
    have hgt := next_gt a' b t hp hb
    rw [he] at he'
    obtain ⟨rfl, rfl⟩ := List.cons.inj he'
    refine ⟨next (a :: b :: t), a :: b :: t, ?_, by omega, ?_⟩
    · show next (ulamL (13 + j)) :: ulamL (13 + j) = _
      rw [he]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · right; omega
      · exact hall x hx

/-- Below 47 the Ulam numbers are exactly the listed ones. -/
lemma isUlam_iff (x : ℕ) (hx : x < 47) : IsUlam x ↔ x ∈ small := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.lt_or_ge k 13 with hk13 | hk13
    · have h12 : x ∈ ulamL (k + (12 - k)) := mem_mono k (12 - k) x hk
      rw [show k + (12 - k) = 12 by omega, ulamL_12] at h12
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
      simp only [small, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · obtain ⟨a, l, he, _, hall⟩ := late (k - 13)
      rw [show 13 + (k - 13) = k by omega] at he
      rw [he] at hk
      rcases hall x hk with h | h
      · exact h
      · omega
  · intro h
    exact mem_ulamBelow44_isUlam x h

/-- For `k` at most 44, `P k` is a bounded statement about the short list. -/
lemma P_iff (k : ℕ) (hk : k ≤ 44) :
    P k ↔ ((∃ u ∈ small, k ≤ 2 * u ∧ u < k) ∧
      ∀ u ∈ small, k ≤ 2 * u → u < k → (k - u) ∈ small) := by
  unfold P
  constructor
  · rintro ⟨⟨u, hu, h1, h2⟩, hall⟩
    refine ⟨⟨u, (isUlam_iff u (by omega)).mp hu, h1, h2⟩, ?_⟩
    intro u hu h1 h2
    exact (isUlam_iff (k - u) (by omega)).mp
      (hall u ((isUlam_iff u (by omega)).mpr hu) h1 h2)
  · rintro ⟨⟨u, hu, h1, h2⟩, hall⟩
    refine ⟨⟨u, (isUlam_iff u (by omega)).mpr hu, h1, h2⟩, ?_⟩
    intro u hu h1 h2
    exact (isUlam_iff (k - u) (by omega)).mpr
      (hall u ((isUlam_iff u (by omega)).mp hu) h1 h2)

end OMA.A322605H1

theorem OMA.solution : OMA.R_oeis_a322605_R2.H1 := by
  intro k hk
  rw [OMA.A322605H1.P_iff k hk]
  interval_cases k <;> decide
