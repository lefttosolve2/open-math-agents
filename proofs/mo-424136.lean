import OMAStatements.S_mo_424136

open Finset Multiset

namespace OMA.X_mo_424136

private def twoParts (n k : ℕ) (hk : k ≤ n / 2) : n.Partition :=
  Nat.Partition.ofSums n ({k, n-k} : Multiset ℕ) (by simp; omega)

private def smallParts (n k : ℕ) (hk : k ≤ n / 2) : n.Partition where
  parts := replicate k 2 + replicate (n - 2*k) 1
  parts_pos := by intro i hi; simp only [Multiset.mem_add, mem_replicate] at hi; rcases hi with h|h <;> omega
  parts_sum := by simp [sum_add, sum_replicate, mul_comm]; omega

private theorem twoCount (n : ℕ) :
    (univ.filter (fun p : n.Partition => p.parts.card ≤ 2)).card = (Finset.range (n/2+1)).card := by
  symm
  have hbound (k : ℕ) (hk : k ∈ Finset.range (n/2+1)) : k ≤ n/2 :=
    Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine Finset.card_bij (fun k hk => twoParts n k (hbound k hk)) ?_ ?_ ?_
  · intro k hk
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change (Multiset.filter (· ≠ 0) ({k, n-k} : Multiset ℕ)).card ≤ 2
    calc
      _ ≤ ({k, n-k} : Multiset ℕ).card :=
        Multiset.card_le_card (Multiset.filter_le _ _)
      _ = 2 := by simp
  · intro k hk j hj eq
    have hk' := hbound k hk
    have hj' := hbound j hj
    have he := congrArg (fun p : n.Partition => p.parts) eq
    change Multiset.filter (· ≠ 0) ({k, n-k} : Multiset ℕ) =
      Multiset.filter (· ≠ 0) ({j, n-j} : Multiset ℕ) at he
    by_cases hk0 : k = 0
    · by_contra hne
      have hj0 : j ≠ 0 := by omega
      have hnj : n-j ≠ 0 := by omega
      have hn : n ≠ 0 := by omega
      have hc := congrArg Multiset.card he
      simp [hk0, hn, hj0, hnj, Multiset.filter_singleton] at hc
    · by_cases hj0 : j = 0
      · have hnk : n-k ≠ 0 := by omega
        have hn : n ≠ 0 := by omega
        have hc := congrArg Multiset.card he
        simp [hk0, hn, hj0, hnk, Multiset.filter_singleton] at hc
      · have hmk : k ∈ Multiset.filter (· ≠ 0) ({j, n-j} : Multiset ℕ) := by
          rw [← he]
          exact Multiset.mem_filter.mpr ⟨by simp, hk0⟩
        have hmj : j ∈ Multiset.filter (· ≠ 0) ({k, n-k} : Multiset ℕ) := by
          rw [he]
          exact Multiset.mem_filter.mpr ⟨by simp, hj0⟩
        have h1 := (Multiset.mem_filter.mp hmk).1
        have h2 := (Multiset.mem_filter.mp hmj).1
        simp at h1 h2
        omega
  · intro p hp
    have hc := (Finset.mem_filter.mp hp).2
    have hs := p.parts_sum
    have make (k : ℕ) (hk : k ≤ n/2)
        (eq : Multiset.filter (· ≠ 0) ({k, n-k} : Multiset ℕ) = p.parts) :
        ∃ (k : ℕ) (hk : k ∈ Finset.range (n/2+1)), twoParts n k (hbound k hk) = p :=
      ⟨k, Finset.mem_range.mpr (by omega), Nat.Partition.ext eq⟩
    interval_cases h : p.parts.card
    · have hz := Multiset.card_eq_zero.mp h
      have hn : n = 0 := by simpa [hz] using hs.symm
      exact make 0 (by omega) (by simp [hn, hz])
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h
      have han : a = n := by simpa [ha] using hs
      have hpos := p.parts_pos (i := a) (by simp [ha])
      exact make 0 (by omega) (by simp [ha, ← han, hpos.ne', Multiset.filter_singleton])
    · obtain ⟨a,b,hab⟩ := Multiset.card_eq_two.mp h
      have hs' : a+b=n := by simpa [hab] using hs
      have ha := p.parts_pos (i := a) (by simp [hab])
      have hb := p.parts_pos (i := b) (by simp [hab])
      rcases le_total a b with h | h
      · exact make a (by omega) (by
          simp [hab, show n-a=b by omega, ha.ne', hb.ne', Multiset.filter_singleton])
      · exact make b (by omega) (by
          rw [hab, show n-b=a by omega]
          calc
            _ = ({b,a} : Multiset ℕ) := by simp [ha.ne', hb.ne', Multiset.filter_singleton]
            _ = _ := Multiset.pair_comm _ _)

private theorem smallCount (n : ℕ) :
    (univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 2)).card = (Finset.range (n/2+1)).card := by
  symm
  have hbound (k : ℕ) (hk : k ∈ Finset.range (n/2+1)) : k ≤ n/2 :=
    Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine Finset.card_bij (fun k hk => smallParts n k (hbound k hk)) ?_ ?_ ?_
  · intro k hk
    refine Finset.mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    simp only [smallParts, Multiset.mem_add, mem_replicate] at hi
    rcases hi with h|h <;> omega
  · intro k hk j hj eq
    have he := congrArg (fun p : n.Partition => p.parts.count 2) eq
    simpa [smallParts, Multiset.count_add, count_replicate] using he
  · intro p hp
    have hb := (Finset.mem_filter.mp hp).2
    let s := p.parts.filter (· = 2)
    let t := p.parts.filter (· ≠ 2)
    have hparts : s + t = p.parts := Multiset.filter_add_not _ _
    have hs : s = replicate s.card 2 := eq_replicate_card.mpr fun x hx =>
      (Multiset.mem_filter.mp hx).2
    have ht : t = replicate t.card 1 := eq_replicate_card.mpr fun x hx => by
      obtain ⟨hm, hn⟩ := Multiset.mem_filter.mp hx
      have := p.parts_pos hm
      have := hb x hm
      omega
    have hn : 2*s.card + t.card = n := by
      calc
        _ = (s+t).sum := by
          rw [sum_add, congrArg Multiset.sum hs, congrArg Multiset.sum ht]
          simp [sum_replicate, mul_comm]
        _ = n := by rw [hparts, p.parts_sum]
    refine ⟨s.card, Finset.mem_range.mpr (by omega), Nat.Partition.ext ?_⟩
    change replicate s.card 2 + replicate (n - 2*s.card) 1 = _
    rw [show n - 2*s.card = t.card by omega, ← hs, ← ht, hparts]

end OMA.X_mo_424136

open OMA.X_mo_424136

theorem OMA.solution : type_of% @OMA.S_mo_424136.main := by
  intro n
  rw [twoCount, smallCount]
