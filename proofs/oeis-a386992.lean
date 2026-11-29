import OMAStatements.S_oeis_a386992

open OMA.S_oeis_a386992

private theorem blocks_length (r : ℕ → ℕ → Bool) (xs : List ℕ) (a : ℕ)
    (group : List ℕ) (done : List (List ℕ)) :
    (List.splitBy.loop r xs a group done).length =
      done.length + 1 + ((a::xs).consecutivePairs.countP (fun p => !r p.1 p.2)) := by
  induction xs generalizing a group done with
  | nil => simp [List.splitBy.loop,List.consecutivePairs]
  | cons b xs ih =>
    change (List.splitBy.loop r (b::xs) a group done).length =
      done.length + 1 + (((a,b)::(b::xs).consecutivePairs).countP (fun p => !r p.1 p.2))
    cases h : r a b <;> simp [List.splitBy.loop,h,ih] <;> omega

private theorem adjacent_decomp {l : List ℕ} {x y : ℕ}
    (h : (x,y) ∈ l.consecutivePairs) : ∃ u v, l = u ++ x::y::v := by
  induction l with
  | nil => simp [List.consecutivePairs] at h
  | cons a l ih =>
    cases l with
    | nil => simp [List.consecutivePairs] at h
    | cons b l =>
      change (x,y) ∈ (a,b)::(b::l).consecutivePairs at h
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact ⟨[],l,rfl⟩
      · obtain ⟨u,v,he⟩ := ih h
        exact ⟨a::u,v,congrArg (List.cons a) he⟩

private theorem odd_after_gap {n x y : ℕ}
    (h : (x,y) ∈ (sortedDivisors n).consecutivePairs) (hgap : 2*x < y) : Odd y := by
  obtain ⟨u,v,hl⟩ := adjacent_decomp h
  have hy : y ∈ n.divisors := by
    apply (Finset.mem_sort (· ≤ ·)).mp
    change y ∈ sortedDivisors n
    rw [hl]
    simp
  rcases Nat.even_or_odd y with ⟨k,hk⟩ | ho
  · have hkdvd : k ∣ y := ⟨2, by omega⟩
    have hkdiv : k ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨hkdvd.trans (Nat.dvd_of_mem_divisors hy), Nat.ne_zero_of_mem_divisors hy⟩
    have hklist : k ∈ sortedDivisors n := (Finset.mem_sort (· ≤ ·)).mpr hkdiv
    have hs : List.Pairwise (· ≤ ·) (sortedDivisors n) := Finset.pairwise_sort _ _
    rw [hl] at hs hklist
    obtain ⟨_, ht, hcross⟩ := List.pairwise_append.mp hs
    rw [List.mem_append] at hklist
    rcases hklist with hu | htmem
    · have := hcross k hu x (by simp)
      omega
    · simp only [List.mem_cons] at htmem
      rcases htmem with he | he | hv <;> try omega
      have htail := (List.pairwise_cons.mp ht).2
      have := (List.pairwise_cons.mp htail).1 k hv
      omega
  · exact ho

theorem OMA.solution : type_of% @OMA.S_oeis_a386992.main := by
  intro n hn
  unfold row denseBlocks a237271
  rw [List.length_map]
  let r := fun x y : ℕ => decide (y ≤ 2*x)
  have hsplit : ((sortedDivisors n).splitBy r).length =
      1 + (sortedDivisors n).consecutivePairs.countP (fun p => !r p.1 p.2) := by
    have hmem : 1 ∈ sortedDivisors n := (Finset.mem_sort (· ≤ ·)).mpr
      (Nat.one_mem_divisors.mpr (by omega))
    revert hmem
    cases sortedDivisors n with
    | nil => simp
    | cons a xs =>
      intro _
      simpa [List.splitBy] using blocks_length r xs a [] []
  rw [hsplit]
  congr 1
  apply List.countP_congr
  intro p hp
  change (!decide (p.2 ≤ 2*p.1)) = true ↔ decide (Odd p.2 ∧ 2*p.1 ≤ p.2) = true
  by_cases h : p.2 ≤ 2*p.1
  · have hn : ¬ (Odd p.2 ∧ 2*p.1 ≤ p.2) := by
      rintro ⟨ho,hle⟩
      have := Nat.odd_iff.mp ho
      omega
    simp [h,hn]
  · have hh : 2*p.1 < p.2 := by omega
    have ho := odd_after_gap hp hh
    simp [h,ho,hh.le]