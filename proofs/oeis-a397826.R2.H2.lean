import OMAReductions.R_oeis_a397826_R2

-- Credit: @sunidhiashtekar
open OMA.S_oeis_a397826

private theorem moves_succ (k : ℕ) : moves (k+1) = moves k ++ ringMoves (k+1) := by
  simp [moves, List.range_succ]

private theorem ring_first (k : ℕ) : ((ringMoves (k+1)).sum).1 = 1 := by
  simp [ringMoves, List.sum_append, List.sum_replicate]
  omega

private theorem moves_first (k : ℕ) : ((moves k).sum).1 = (k : ℤ) + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [moves_succ, List.sum_append, Prod.fst_add, ih, ring_first]; push_cast; ring

private theorem moves_length (k : ℕ) : k < (moves k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [moves_succ, List.length_append]
    have : 0 < (ringMoves (k+1)).length := by simp [ringMoves]
    omega

private theorem moves_prefix {k n : ℕ} (h : k ≤ n) : List.IsPrefix (moves k) (moves n) := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n hn ih =>
    obtain ⟨tail, he⟩ := ih
    exact ⟨tail ++ ringMoves (n+1), by rw [moves_succ, ← he, List.append_assoc]⟩

private theorem distant (N : ℕ) : ∃ i ≥ N, ∀ j < N, ¬ Adj (pos j) (pos i) := by
  let k := N + (Finset.range N).sup (fun j => (pos j).1.natAbs) + 2
  let i := (moves k).length
  have hki : k < i := moves_length k
  obtain ⟨t, ht⟩ := moves_prefix hki.le
  have hi : (pos i).1 = k + 1 := by
    unfold pos
    rw [← ht, show i = (moves k).length from rfl, List.take_left, moves_first]
  refine ⟨i, by dsimp [k] at hki; omega, ?_⟩
  intro j hj ha
  have hjk := Finset.le_sup (f := fun j => (pos j).1.natAbs) (Finset.mem_range.mpr hj)
  have hbound : (pos j).1 + 1 < (pos i).1 := by rw [hi]; dsimp [k]; omega
  simp [Adj, List.mem_cons, Prod.mk.injEq] at ha
  omega

-- Prefix facts follow the proof of R1.H2 by @DTitovAI.
private theorem tab_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

private theorem tab_value {j n : ℕ} (hj : j < n) : (tab n).getD j 0 = b j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j < n
    · rw [tab, List.getD_append _ _ _ _ (by simpa only [tab_length] using h)]
      exact ih h
    · obtain rfl : j = n := by omega
      rfl

private def eligible (n : ℕ) := {m : ℕ | 2 < m ∧ m ∉ tab n ∧
  ∀ j < n, Adj (pos j) (pos n) → Nat.Coprime m ((tab n).getD j 0)}

private theorem least {n : ℕ} (hn : n ≠ 0) : b n = sInf (eligible n) := by
  unfold b
  rw [tab, if_neg hn, List.getD_append_right _ _ _ _ (by rw [tab_length])]
  simp [tab_length, eligible]

private theorem prefix_mem {j n : ℕ} (h : j < n) : b j ∈ tab n := by
  have hj : j < (tab n).length := by simpa [tab_length] using h
  rw [← tab_value h, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

private theorem available {n : ℕ} (posval : ∀ j < n, 0 < b j) : (eligible n).Nonempty := by
  let M := (tab n).toFinset.sup id
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (M+3)
  have bound (x : ℕ) (hx : x ∈ tab n) : x ≤ M :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr hx)
  refine ⟨p, by omega, fun h => (by have := bound p h; omega), ?_⟩
  intro j hj _
  rw [tab_value hj, prime.coprime_iff_not_dvd]
  intro hd
  have := Nat.le_of_dvd (posval j hj) hd
  have := bound (b j) (prefix_mem hj)
  omega

private theorem positive (n : ℕ) : 0 < b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; decide +revert
    · have hmem := Nat.sInf_mem (available ih)
      rw [← least hn] at hmem
      exact lt_trans (by decide : 0 < 2) hmem.1

private theorem chosen {n : ℕ} (hn : n ≠ 0) : b n ∈ eligible n := by
  rw [least hn]
  exact Nat.sInf_mem (available (fun j _ => positive j))

private theorem injective_b : Function.Injective b := by
  have ne {j n : ℕ} (h : j < n) : b j ≠ b n := by
    intro eq
    exact (chosen (by omega : n ≠ 0)).2.1 (eq ▸ prefix_mem h)
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (ne h he).elim
  · exact h
  · exact (ne h he.symm).elim

private theorem missing_unused {m : ℕ} (absent : ¬ ∃ i, b i = m) (n : ℕ) : m ∉ tab n := by
  intro hm
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
  have hj' : j < n := hj.trans_eq (tab_length n)
  apply absent
  exact ⟨j, by rw [← tab_value hj', List.getD_eq_getElem _ _ hj]; exact he⟩

/-- An omitted candidate below the next selected label must be blocked by an earlier neighbor. -/
private theorem blocker {m n : ℕ} (hm : 2 < m) (absent : ¬ ∃ i, b i = m)
    (large : m < b n) : ∃ j < n, Adj (pos j) (pos n) ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ b j := by
  by_contra h
  have hn : n ≠ 0 := by rintro rfl; have he : b 0 = 2 := rfl; omega
  have adm : m ∈ eligible n := by
    refine ⟨hm, missing_unused absent n, ?_⟩
    intro j hj ha
    rw [tab_value hj]
    by_contra hc
    exact h ⟨j, hj, ha, Nat.Prime.not_coprime_iff_dvd.mp hc⟩
  have small := Nat.sInf_le adm
  rw [← least hn] at small
  omega

/-- An omitted label forces two distinct prime factors along two successive blocking edges.
Ring starts let us choose the intermediate label arbitrarily late. -/
theorem CoprimeHexSpiral.omitted_forces_blocking_edge {m : ℕ} (hm : 2 < m) (absent : ¬ ∃ i, b i = m) (cutoff : ℕ) :
    ∃ j ≥ cutoff, ∃ k < j, Adj (pos k) (pos j) ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ m ∧ q ∣ m ∧ p ∣ b j ∧ q ∣ b k ∧ p ≠ q := by
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp
    (Function.Injective.nat_tendsto_atTop injective_b) (m+1)
  obtain ⟨i, hi, far⟩ := distant (max N cutoff)
  obtain ⟨j, hj, ha, p, hp, hpm, hpj⟩ := blocker hm absent (hN i (le_trans (le_max_left _ _) hi))
  have late : max N cutoff ≤ j := by
    by_contra! early
    exact far j early ha
  obtain ⟨k, hk, hkadj, q, hq, hqm, hqk⟩ := blocker hm absent (hN j (le_trans (le_max_left _ _) late))
  have cop := (chosen (by omega : j ≠ 0)).2.2 k hk hkadj
  rw [tab_value hk] at cop
  refine ⟨j, le_trans (le_max_right _ _) late, k, hk, hkadj, p, q, hp, hq, hpm, hqm, hpj, hqk, ?_⟩
  rintro rfl
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpj, hqk⟩ cop

theorem OMA.solution : OMA.R_oeis_a397826_R2.H2 := by
  intro m p hm _ unique
  by_cases h : m = 2
  · exact ⟨0, h ▸ rfl⟩
  by_contra absent
  obtain ⟨_, _, _, _, _, q, r, hq, hr, hqm, hrm, _, _, hne⟩ :=
    CoprimeHexSpiral.omitted_forces_blocking_edge (by omega) absent 0
  exact hne ((unique q hq hqm).trans (unique r hr hrm).symm)
