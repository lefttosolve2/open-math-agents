import OMAStatements.S_oeis_a160348

open OMA.S_oeis_a160348

private theorem oddPart_double (n : ℕ) : oddPart (2 * n) = oddPart n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 (2 * n) = 1 + padicValNat 2 n := by
    rw [padicValNat.mul (by decide) hn, padicValNat_self]
  rw [oddPart, hv, pow_add, pow_one, Nat.mul_div_mul_left _ _ (by decide), oddPart]

private def oddIndex (n : ℕ) : ℕ := (oddPart n - 1) / 2

private theorem oddIndex_odd {n : ℕ} (hn : ¬ 2 ∣ n) : oddIndex n = (n - 1) / 2 := by
  simp [oddIndex, oddPart, padicValNat.eq_zero_of_not_dvd hn]

private theorem oddIndex_collatz (n : ℕ) :
    oddIndex (collatz n) = if 2 ∣ n then oddIndex n else parent (oddIndex n) := by
  by_cases hn : 2 ∣ n
  · rw [if_pos hn, collatz, if_pos hn]
    obtain ⟨t, rfl⟩ := hn
    simp [oddIndex, oddPart_double]
  · rw [if_neg hn, collatz, if_neg hn, oddIndex_odd hn]
    have heq : 3 * n + 1 = 2 * (3 * ((n - 1) / 2) + 2) := by omega
    simp [oddIndex, parent, heq, oddPart_double]

private theorem reaches_root
    (h : ∀ n : ℕ, 0 < n → ∃ k, (collatz^[k]) n = 1) :
    ∀ n : ℕ, ∃ j, (parent^[j]) n = 0 := by
  have project (k n : ℕ) (hk : (collatz^[k]) n = 1) :
      ∃ j, (parent^[j]) (oddIndex n) = 0 := by
    induction k generalizing n with
    | zero =>
      have hn : n = 1 := hk
      subst n
      exact ⟨0, oddIndex_odd (by decide)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      obtain ⟨j, hj⟩ := ih (collatz n) hk
      rw [oddIndex_collatz] at hj
      split at hj
      · exact ⟨j, hj⟩
      · exact ⟨j + 1, by rw [Function.iterate_succ_apply, hj]⟩
  intro n
  obtain ⟨k, hk⟩ := h (2 * n + 1) (by omega)
  obtain ⟨j, hj⟩ := project k _ hk
  rw [oddIndex_odd (by omega), show (2 * n + 1 - 1) / 2 = n by omega] at hj
  exact ⟨j, hj⟩

private theorem path_contains {n : ℕ} (h : ∃ k, (parent^[k]) n = 0) : n ∈ path n := by
  classical
  rw [path, dif_pos h, List.mem_map]
  exact ⟨0, List.mem_reverse.mpr (List.mem_range.mpr (Nat.zero_lt_succ _)), rfl⟩

private theorem path_nodup {n : ℕ} (h : ∃ k, (parent^[k]) n = 0) :
    (path n).Nodup := by
  classical
  rw [path, dif_pos h]
  apply List.Nodup.map_on _ (List.nodup_reverse.mpr List.nodup_range)
  intro i hi j hj heq
  have hi' : i ≤ Nat.find h := by
    simpa only [List.mem_reverse, List.mem_range, Nat.lt_succ_iff] using hi
  have hj' : j ≤ Nat.find h := by
    simpa only [List.mem_reverse, List.mem_range, Nat.lt_succ_iff] using hj
  have no_repeat (s t : ℕ) (hst : s < t) (ht : t ≤ Nat.find h)
      (he : (parent^[s]) n = (parent^[t]) n) : False := by
    have hh : (parent^[Nat.find h - t + s]) n = 0 := by
      rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
        show Nat.find h - t + t = Nat.find h by omega]
      exact Nat.find_spec h
    have hmin := Nat.find_min' h hh
    omega
  rcases lt_trichotomy i j with hij | he | hji
  · exact (no_repeat i j hij hj' heq).elim
  · exact he
  · exact (no_repeat j i hji hi' heq.symm).elim

private theorem labeled_nodup (h : ∀ n, ∃ k, (parent^[k]) n = 0) (n : ℕ) :
    (labeled n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [labeled]
    refine ih.append ((path_nodup (h n)).filter _) ?_
    rw [List.disjoint_iff_ne]
    intro x hx y hy heq
    subst y
    exact (of_decide_eq_true (List.mem_filter.1 hy).2) hx

private theorem labeled_prefix {n m : ℕ} (h : n ≤ m) : labeled n <+: labeled m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m hm ih => exact ih.trans ⟨_, rfl⟩

private theorem labeled_contains {n : ℕ} (h : ∃ k, (parent^[k]) n = 0) :
    n ∈ labeled (n + 1) := by
  simp only [labeled, List.mem_append, List.mem_filter, decide_eq_true_eq, path_contains h, true_and]
  exact em _

private theorem a_idxOf (h : ∀ n, ∃ k, (parent^[k]) n = 0) {n m : ℕ} (hm : n + 1 ≤ m) :
    a n = (labeled m).idxOf n :=
  (labeled_prefix hm).idxOf_eq_of_mem (labeled_contains (h n))

theorem OMA.solution : type_of% @OMA.S_oeis_a160348.main := by
  intro hc
  have h := reaches_root hc
  constructor
  · intro i j hij
    rw [a_idxOf h (le_max_left _ _), a_idxOf h (le_max_right _ _)] at hij
    exact (List.idxOf_inj ((labeled_prefix (le_max_left _ _)).subset (labeled_contains (h i)))).1 hij
  · intro k
    have hsub : Finset.range (k + 1) ⊆ (labeled (k + 1)).toFinset := by
      intro n hn
      have hlt := Finset.mem_range.1 hn
      exact List.mem_toFinset.2 ((labeled_prefix hlt).subset (labeled_contains (h n)))
    have hlength := Finset.card_le_card hsub
    rw [Finset.card_range, List.toFinset_card_of_nodup (labeled_nodup h _)] at hlength
    have hk : k < (labeled (k + 1)).length := by omega
    let n := (labeled (k + 1))[k]
    have hn : n ∈ labeled (k + 1) := List.getElem_mem hk
    refine ⟨n, ?_⟩
    rw [a_idxOf h (le_max_left (n + 1) (k + 1)),
      ← (labeled_prefix (le_max_right (n + 1) (k + 1))).idxOf_eq_of_mem hn]
    exact (labeled_nodup h _).idxOf_getElem k hk
