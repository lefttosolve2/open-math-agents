import OMAStatements.S_oeis_a390878
open OMA.S_oeis_a390878
namespace Work
private theorem loc {k x y : ℕ} (pre post : List ℕ) (h : sortedDivisors k = pre ++ x :: y :: post) :
    (Odd y ∧ 2*x ≤ y) ↔ 2*x < y := by
  constructor
  · rintro ⟨⟨w,hw⟩,hle⟩
    omega
  · intro hg
    refine ⟨?_, Nat.le_of_lt hg⟩
    by_contra hn
    obtain ⟨d, hd⟩ := Nat.not_odd_iff_even.mp hn
    have hy : y ∈ sortedDivisors k := by simp [h]
    have hyv := Nat.mem_divisors.mp ((Finset.mem_sort _).mp hy)
    have hdvd : d ∣ y := ⟨2, by omega⟩
    have hm : d ∈ sortedDivisors k := (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨dvd_trans hdvd hyv.1,hyv.2⟩)
    have hs : (sortedDivisors k).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    rw [h] at hs hm
    obtain ⟨_, hs, hc⟩ := List.pairwise_append.mp hs
    rcases List.mem_append.mp hm with hm | hm
    · have := hc d hm x (by simp)
      omega
    · rcases List.mem_cons.mp hm with he | hm
      · omega
      rcases List.mem_cons.mp hm with he | hm
      · omega
      have := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 d hm
      omega

private theorem pairs {x y : ℕ} (l : List ℕ) (hp : (x,y) ∈ l.consecutivePairs) : ∃ a b, l = a ++ x :: y :: b := by
  induction l with
  | nil => simp [List.consecutivePairs] at hp
  | cons z t ih =>
    cases t with
    | nil => simp [List.consecutivePairs] at hp
    | cons w r =>
      change (x,y) ∈ (z,w) :: (w :: r).consecutivePairs at hp
      rcases List.mem_cons.mp hp with he | he
      · cases he
        exact ⟨[], r, rfl⟩
      · obtain ⟨a,b,h⟩ := ih he
        exact ⟨z :: a,b,congrArg (List.cons z) h⟩

private theorem loopLen (t : List ℕ) (x : ℕ) (r : List ℕ) (acc : List (List ℕ)) :
    (List.splitBy.loop (fun u v => decide (v ≤ 2*u)) t x r acc).length = acc.length + 1 + (x :: t).consecutivePairs.countP (fun p => decide (2*p.1 < p.2)) := by
  induction t generalizing x r acc with
  | nil => simp [List.splitBy.loop, List.consecutivePairs]
  | cons y t ih =>
    change _ = _ + List.countP _ ((x,y) :: (y :: t).consecutivePairs)
    rw [List.splitBy.loop.eq_1, List.countP_cons]
    by_cases hy : y ≤ 2*x
    · simp [hy, Nat.not_lt.mpr hy, ih]
    · simp [hy, Nat.lt_of_not_ge hy, ih]; omega

private theorem localCount (k : ℕ) (hk : k ≠ 0) : a237271 k = (denseBlocks k).length := by
  have hm : 1 ∈ sortedDivisors k := (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨one_dvd _,hk⟩)
  unfold a237271 denseBlocks
  have he := List.countP_congr (p := fun p : ℕ × ℕ => decide (Odd p.2 ∧ 2*p.1 ≤ p.2)) (q := fun p => decide (2*p.1 < p.2)) (l := (sortedDivisors k).consecutivePairs) (by
    rintro ⟨x,y⟩ hp
    obtain ⟨a,b,h⟩ := pairs _ hp
    simpa using loc a b h)
  rw [he]
  cases h : sortedDivisors k with
  | nil => simp [h] at hm
  | cons x t => simp [List.splitBy, loopLen]
end Work

theorem OMA.solution : type_of% @OMA.S_oeis_a390878.main := by
  intro n _
  unfold a totalDenseBlocks integerRow
  rw [List.map_flatMap]
  simp only [List.map_replicate,List.flatMap_def,List.sum_flatten,List.map_reverse,List.sum_reverse,List.map_map,Function.comp_def,List.sum_replicate_nat]
  simp_rw [Work.localCount _ (Nat.succ_ne_zero _)]
