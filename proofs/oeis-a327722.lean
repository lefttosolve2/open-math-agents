import OMAStatements.S_oeis_a327722

namespace OMA.P327722

open OMA.S_oeis_a327722

private def leftWords (n : ℕ) : Finset (List ℕ) :=
  (Finset.range n).image fun x => block n {x} ++ [x]

private def rightWords (n : ℕ) : Finset (List ℕ) :=
  (Finset.range n).image fun x => x :: block n {x}

private theorem singleton_gap (n x : ℕ) :
    placements n {x} = {block n {x} ++ [x], x :: block n {x}} := by
  unfold placements
  rw [Finset.sort_singleton]
  have h : [x].permutations.toFinset = {[x]} := by
    ext w
    simp [List.mem_permutations]
  rw [h]
  simp [gaps, Finset.range_add_one]
  ext v
  simp [or_comm]

private theorem diagonal_set (m : ℕ) :
    forbidden m (m+4) = leftWords (m+4) ∪ rightWords (m+4) := by
  unfold forbidden
  rw [if_neg (by omega), show m+4-(m+3)=1 by omega, Finset.powersetCard_one]
  ext word
  simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk,
    leftWords, rightWords, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨s, ⟨x, hx, rfl⟩, hw⟩
    rw [singleton_gap] at hw
    rcases Finset.mem_insert.mp hw with h | h
    · exact Or.inl ⟨x, hx, h.symm⟩
    · exact Or.inr ⟨x, hx, (Finset.mem_singleton.mp h).symm⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨{x}, ⟨x,hx,rfl⟩, by simp [singleton_gap]⟩
    · exact ⟨{x}, ⟨x,hx,rfl⟩, by simp [singleton_gap]⟩

private theorem block_shape (m x : ℕ) (hx : x ∈ Finset.range (m+4)) :
    ∃ a b c : ℕ, ∃ tail : List ℕ, block (m+4) {x} = b :: a :: c :: tail ∧ b < a ∧ c < a := by
  have hs : ({x} : Finset ℕ) ⊆ Finset.range (m+4) := Finset.singleton_subset_iff.mpr hx
  have hlen : (descending (m+4) {x}).length = m+3 := by
    rw [descending, List.length_reverse, Finset.length_sort, Finset.card_sdiff_of_subset hs]
    simp
  have hp : (descending (m+4) {x}).Pairwise (· > ·) := by
    apply List.pairwise_reverse.mpr
    let s := Finset.range (m+4) \ {x}
    change (s.sort (· ≤ ·)).Pairwise (· < ·)
    exact s.sortedLT_sort.pairwise
  unfold block
  generalize h : descending (m+4) {x} = l at hp hlen ⊢
  cases l with
  | nil => simp at hlen
  | cons a l =>
    cases l with
    | nil => simp at hlen
    | cons b l =>
      cases l with
      | nil => simp at hlen
      | cons c tail =>
        refine ⟨a,b,c,tail,rfl, ?_, ?_⟩
        · exact (List.pairwise_cons.mp hp).1 b (by simp)
        · exact (List.pairwise_cons.mp hp).1 c (by simp)

private theorem disjoint_windows (m : ℕ) :
    Disjoint (leftWords (m+4)) (rightWords (m+4)) := by
  apply Finset.disjoint_left.mpr
  intro w hl hr
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hr
  obtain ⟨a,b,c,t,hx,_,hc⟩ := block_shape m x hx
  obtain ⟨d,e,f,u,hy,he,_⟩ := block_shape m y hy
  simp only [hx,hy,List.cons_append,List.cons.injEq] at heq
  omega

private theorem left_card (n : ℕ) : (leftWords n).card = n := by
  unfold leftWords
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro x y h
  simpa using congrArg List.getLast? h

private theorem right_card (n : ℕ) : (rightWords n).card = n := by
  unfold rightWords
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro x y h
  exact (List.cons.inj h).1

theorem solution : type_of% @OMA.S_oeis_a327722.main := by
  intro m
  rw [T, diagonal_set, Finset.card_union_of_disjoint (disjoint_windows m), left_card, right_card,
    a242569, Nat.cast_add]
  ring


private theorem controls :
    [T 0 0,T 1 0,T 0 1,T 2 0,T 1 1,T 0 2,T 3 0,T 2 1,T 1 2,T 0 3,T 0 4] =
      [1,1,1,1,1,2,1,1,2,5,16] ∧
    [T 0 4,T 1 5,T 2 6,T 3 7] = [16,110,708,5026] := by
  have small (m n : ℕ) (hn : n < m+3) : T m n = n.factorial := by simp [T, forbidden, hn]
  have single : T 0 3 = 5 := by
    simp [T, forbidden, placements, gaps, Finset.range_one, Nat.factorial]
  rw [small 0 0 (by decide), small 1 0 (by decide), small 0 1 (by decide), small 2 0 (by decide),
    small 1 1 (by decide), small 0 2 (by decide), small 3 0 (by decide), small 2 1 (by decide),
    small 1 2 (by decide), single, solution 0, solution 1, solution 2, solution 3]
  decide


end OMA.P327722

theorem OMA.solution : type_of% @OMA.S_oeis_a327722.main := OMA.P327722.solution
