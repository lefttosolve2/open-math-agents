import OMAStatements.S_oeis_a384931

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a384931

private lemma splitBy_loop_length {α : Type*} (r : α → α → Bool) :
    ∀ (l : List α) (a : α) (g : List α) (gs : List (List α)),
      (List.splitBy.loop r l a g gs).length =
        gs.length + 1 + (a :: l).consecutivePairs.countP (fun p => !r p.1 p.2)
  | [], a, g, gs => by
    simp [List.splitBy.loop, List.consecutivePairs]
  | b :: t, a, g, gs => by
    simp only [List.splitBy.loop, List.consecutivePairs, List.zip_cons_cons, List.tail_cons]
    cases h : r a b
    · simp [splitBy_loop_length r t b, List.consecutivePairs, h]; omega
    · simp [splitBy_loop_length r t b, List.consecutivePairs, h]

private lemma splitBy_length_of_ne_nil {α : Type*} (r : α → α → Bool) {L : List α} (hL : L ≠ []) :
    (L.splitBy r).length = 1 + L.consecutivePairs.countP (fun p => !r p.1 p.2) := by
  cases L with
  | nil => contradiction
  | cons a t =>
    simpa [List.splitBy] using splitBy_loop_length r t a [] []

private lemma no_between_of_mem_consecutivePairs :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) →
      ∀ {x y : ℕ}, (x, y) ∈ L.consecutivePairs →
        x ∈ L ∧ y ∈ L ∧ ∀ d ∈ L, ¬(x < d ∧ d < y)
  | [], _, _, _, h => by simp [List.consecutivePairs] at h
  | [a], _, _, _, h => by simp [List.consecutivePairs] at h
  | a :: b :: t, hL, x, y, hxy => by
    simp only [List.consecutivePairs, List.tail_cons, List.zip_cons_cons, List.mem_cons,
      Prod.mk.injEq] at hxy
    have hL' := List.pairwise_cons.mp hL
    have hbt := List.pairwise_cons.mp hL'.2
    rcases hxy with ⟨rfl, rfl⟩ | hmem
    · refine ⟨by simp, by simp, ?_⟩
      intro d hd ⟨h1, h2⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · omega
      · rcases List.mem_cons.mp hd' with rfl | hdt
        · omega
        · have := hbt.1 d hdt
          omega
    · have ih := no_between_of_mem_consecutivePairs hL'.2 hmem
      refine ⟨List.mem_cons_of_mem a ih.1, List.mem_cons_of_mem a ih.2.1, ?_⟩
      intro d hd ⟨h1, h2⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · have := hL'.1 x ih.1
        omega
      · exact ih.2.2 d hd' ⟨h1, h2⟩

private lemma denseBlocks_length_eq_a237271 {k : ℕ} (hk : k ≠ 0) :
    (denseBlocks k).length = a237271 k := by
  unfold denseBlocks a237271
  have h1 : 1 ∈ sortedDivisors k := by
    rw [sortedDivisors, Finset.mem_sort]
    exact Nat.one_mem_divisors.mpr hk
  have hne : sortedDivisors k ≠ [] := List.ne_nil_of_mem h1
  rw [splitBy_length_of_ne_nil _ hne]
  congr 1
  apply List.countP_congr
  intro p hp
  have hpw : (sortedDivisors k).Pairwise (· < ·) := by
    have hle : (sortedDivisors k).Pairwise (· ≤ ·) := Finset.pairwise_sort k.divisors (· ≤ ·)
    have hnd : (sortedDivisors k).Nodup := Finset.sort_nodup k.divisors (· ≤ ·)
    exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have ⟨_, hy, hno⟩ := no_between_of_mem_consecutivePairs hpw hp
  rw [← decide_not]
  simp only [decide_eq_true_eq]
  constructor
  · intro hlt
    have hle : 2 * p.1 ≤ p.2 := by omega
    refine ⟨?_, hle⟩
    rcases Nat.even_or_odd p.2 with ⟨d, hd⟩ | hodd
    · exfalso
      have hyd : p.2 ∈ k.divisors := (Finset.mem_sort _).mp hy
      have hdiv : d ∣ k := dvd_trans ⟨2, by omega⟩ (Nat.dvd_of_mem_divisors hyd)
      have hdm : d ∈ sortedDivisors k := (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨hdiv, hk⟩)
      exact hno d hdm ⟨by omega, by omega⟩
    · exact hodd
  · rintro ⟨⟨m, hm⟩, hle⟩
    omega

private lemma a000041_ne_zero (n : ℕ) : a000041 n ≠ 0 := by
  have : Nonempty (Nat.Partition n) :=
    ⟨⟨Multiset.replicate n 1, by simp [Multiset.mem_replicate], by simp⟩⟩
  exact Fintype.card_ne_zero

end OMA.S_oeis_a384931

theorem OMA.solution : type_of% @OMA.S_oeis_a384931.main := by
  intro n
  exact OMA.S_oeis_a384931.denseBlocks_length_eq_a237271 (OMA.S_oeis_a384931.a000041_ne_zero n)
