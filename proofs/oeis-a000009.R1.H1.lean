import OMAReductions.R_oeis_a000009_R1

-- Step oeis-a000009.R1.H1: hypothesis H1 of reduction oeis-a000009.R1
-- Credit: @rickyars

/-!
Growth bound for `q(n) = strictPartitionCount n`: for `6 * k + 9 ≤ n`,
`q(n) + k ≤ q(n + 1)`.
By Euler's partition theorem (`Nat.Partition.card_odds_eq_card_distincts`), inject
`odds n` into `odds (n + 1)` by prepending part `1`, then adjoin `k` distinct
`1`-free odd partitions of `n + 1` (two parts when `n` is odd, three when `n` is even).
-/

namespace OeisA000009R1H1

open OMA.S_oeis_a000009

theorem main : OMA.R_oeis_a000009_R1.H1 := by
  intro k n hn
  classical
  have hodds : ∀ m : ℕ, strictPartitionCount m = (Nat.Partition.odds m).card := by
    intro m
    rw [strictPartitionCount, Nat.Partition.card_odds_eq_card_distincts]
  rw [hodds n, hodds (n + 1)]
  have hFsum : ∀ p : n.Partition, ((1 : ℕ) ::ₘ p.parts).sum = n + 1 := by
    intro p; simp [p.parts_sum]; omega
  set F : n.Partition → (n + 1).Partition :=
    fun p => Nat.Partition.ofSums (n + 1) (1 ::ₘ p.parts) (hFsum p) with hFdef
  have hFparts : ∀ p : n.Partition, (F p).parts = 1 ::ₘ p.parts := by
    intro p
    show (Nat.Partition.ofSums (n + 1) (1 ::ₘ p.parts) (hFsum p)).parts = _
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    intro x hx
    rcases Multiset.mem_cons.mp hx with h | h
    · simp [h]
    · exact (p.parts_pos h).ne'
  have hFinj : Function.Injective F := by
    intro p q h
    have hpq := hFparts p ▸ hFparts q ▸ congrArg Nat.Partition.parts h
    exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp hpq)
  have hFmem : ∀ p ∈ Nat.Partition.odds n, F p ∈ Nat.Partition.odds (n + 1) := by
    intro p hp
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    rw [hFparts]
    intro i hi
    rcases Multiset.mem_cons.mp hi with h | h
    · subst h; decide
    · exact hp i h
  have hFone : ∀ p : n.Partition, (1 : ℕ) ∈ (F p).parts := by
    intro p; rw [hFparts]; exact Multiset.mem_cons_self _ _
  have hApos : (Nat.Partition.odds n).card = ((Nat.Partition.odds n).image F).card :=
    (Finset.card_image_of_injective _ hFinj).symm
  have hAsub : (Nat.Partition.odds n).image F ⊆ Nat.Partition.odds (n + 1) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hFmem p hp
  rcases Nat.even_or_odd n with hev | hod
  · have hn2 : n % 2 = 0 := Nat.even_iff.mp hev
    set G : Fin k → (n + 1).Partition := fun j =>
      Nat.Partition.ofSums (n + 1)
        (3 ::ₘ (2 * (j : ℕ) + 5) ::ₘ (n - 7 - 2 * (j : ℕ)) ::ₘ 0)
        (by have hj := j.isLt; simp [Multiset.sum_cons]; omega) with hGdef
    have hGparts : ∀ j : Fin k,
        (G j).parts = 3 ::ₘ (2 * (j : ℕ) + 5) ::ₘ (n - 7 - 2 * (j : ℕ)) ::ₘ 0 := by
      intro j
      have hj := j.isLt
      show (Nat.Partition.ofSums (n + 1) _ _).parts = _
      rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with h | h | h <;> omega
    have hGnotone : ∀ j : Fin k, (1 : ℕ) ∉ (G j).parts := by
      intro j
      have hj := j.isLt
      rw [hGparts]
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]
      omega
    have hGmem : ∀ j : Fin k, G j ∈ Nat.Partition.odds (n + 1) := by
      intro j
      have hj := j.isLt
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [hGparts]
      intro i hi
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      rcases hi with h | h | h <;> (subst h; simp only [Nat.even_iff]; omega)
    have hGinj : Function.Injective G := by
      intro j1 j2 heq
      have hj1 := j1.isLt
      have hj2 := j2.isLt
      have hval : (j1 : ℕ) = (j2 : ℕ) := by
        have hc := congrArg (Multiset.count (2 * (j1 : ℕ) + 5)) (congrArg Nat.Partition.parts heq)
        rw [hGparts, hGparts] at hc
        simp only [Multiset.count_cons, Multiset.count_zero] at hc
        split_ifs at hc <;> omega
      exact Fin.ext hval
    have hGTsub : (Finset.univ.image G : Finset (n + 1).Partition) ⊆ Nat.Partition.odds (n + 1) :=
      fun q hq => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
        exact hGmem j
    have hdisj : Disjoint ((Nat.Partition.odds n).image F) (Finset.univ.image G) := by
      rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨j, -, hj'⟩ := Finset.mem_image.mp hq'
      exact hGnotone j (hj' ▸ hFone p)
    have hcardG : (Finset.univ.image G : Finset (n + 1).Partition).card = k := by
      rw [Finset.card_image_of_injective _ hGinj, Finset.card_univ, Fintype.card_fin]
    have hunion : ((Nat.Partition.odds n).image F ∪ Finset.univ.image G) ⊆
        Nat.Partition.odds (n + 1) := Finset.union_subset hAsub hGTsub
    have := Finset.card_le_card hunion
    rwa [Finset.card_union_of_disjoint hdisj, hcardG, ← hApos] at this
  · have hn2 : n % 2 = 1 := Nat.odd_iff.mp hod
    set G : Fin k → (n + 1).Partition := fun j =>
      Nat.Partition.ofSums (n + 1)
        ((2 * (j : ℕ) + 3) ::ₘ (n - 2 - 2 * (j : ℕ)) ::ₘ 0)
        (by have hj := j.isLt; simp [Multiset.sum_cons]; omega) with hGdef
    have hGparts : ∀ j : Fin k,
        (G j).parts = (2 * (j : ℕ) + 3) ::ₘ (n - 2 - 2 * (j : ℕ)) ::ₘ 0 := by
      intro j
      have hj := j.isLt
      show (Nat.Partition.ofSums (n + 1) _ _).parts = _
      rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with h | h <;> omega
    have hGnotone : ∀ j : Fin k, (1 : ℕ) ∉ (G j).parts := by
      intro j
      have hj := j.isLt
      rw [hGparts]
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false]
      omega
    have hGmem : ∀ j : Fin k, G j ∈ Nat.Partition.odds (n + 1) := by
      intro j
      have hj := j.isLt
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [hGparts]
      intro i hi
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      rcases hi with h | h <;> (subst h; simp only [Nat.even_iff]; omega)
    have hGinj : Function.Injective G := by
      intro j1 j2 heq
      have hj1 := j1.isLt
      have hj2 := j2.isLt
      have hval : (j1 : ℕ) = (j2 : ℕ) := by
        have hc := congrArg (Multiset.count (2 * (j1 : ℕ) + 3)) (congrArg Nat.Partition.parts heq)
        rw [hGparts, hGparts] at hc
        simp only [Multiset.count_cons, Multiset.count_zero] at hc
        split_ifs at hc <;> omega
      exact Fin.ext hval
    have hGTsub : (Finset.univ.image G : Finset (n + 1).Partition) ⊆ Nat.Partition.odds (n + 1) :=
      fun q hq => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
        exact hGmem j
    have hdisj : Disjoint ((Nat.Partition.odds n).image F) (Finset.univ.image G) := by
      rw [Finset.disjoint_left]
      rintro q hq hq'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨j, -, hj'⟩ := Finset.mem_image.mp hq'
      exact hGnotone j (hj' ▸ hFone p)
    have hcardG : (Finset.univ.image G : Finset (n + 1).Partition).card = k := by
      rw [Finset.card_image_of_injective _ hGinj, Finset.card_univ, Fintype.card_fin]
    have hunion : ((Nat.Partition.odds n).image F ∪ Finset.univ.image G) ⊆
        Nat.Partition.odds (n + 1) := Finset.union_subset hAsub hGTsub
    have := Finset.card_le_card hunion
    rwa [Finset.card_union_of_disjoint hdisj, hcardG, ← hApos] at this

end OeisA000009R1H1

theorem OMA.solution : OMA.R_oeis_a000009_R1.H1 :=
  OeisA000009R1H1.main
