import OMAStatements.S_mo_336383

-- Problem: MO 336383, g(1) = 1, g(2) = 3, g(3) = 6, g(4) = 9 for n-good sequences with positive
-- entries. Lower bounds by explicit sequences; upper bounds: a length-k sequence has k(k+1)/2
-- contiguous blocks, so at most that many distinct block sums; for k = 4 all ten block sums would
-- have to be exactly 1, …, 10, but their total 4(a+d) + 6(b+c) is even while 1 + ⋯ + 10 = 55.
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)

open OMA.S_mo_336383

namespace OMA.P336383

theorem good_iff (n : ℕ) (A : List ℕ) : Good n A ↔
    ∀ m ∈ Finset.Icc 1 n, ∃ i ∈ Finset.range (A.length + 1), ∃ j ∈ Finset.range (A.length + 1),
      i < j ∧ ((A.drop i).take (j - i)).sum = m := by
  constructor
  · intro h m hm
    obtain ⟨i, j, hij, hj, hs⟩ := h m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
    exact ⟨i, Finset.mem_range.mpr (by omega), j, Finset.mem_range.mpr (by omega), hij, hs⟩
  · intro h m h1 h2
    obtain ⟨i, -, j, hj, hij, hs⟩ := h m (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    exact ⟨i, j, hij, by have := Finset.mem_range.mp hj; omega, hs⟩

/-- The blocks `(i, j)` with `i < j ≤ k`. -/
def blocks (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p : ℕ × ℕ => p.1 < p.2)

/-- The sum of the block `(i, j)` of `A`. -/
def bsum (A : List ℕ) (p : ℕ × ℕ) : ℕ := ((A.drop p.1).take (p.2 - p.1)).sum

theorem subset_image {n : ℕ} {A : List ℕ} (hgood : Good n A) :
    Finset.Icc 1 n ⊆ (blocks A.length).image (bsum A) := by
  intro m hm
  obtain ⟨i, j, hij, hj, hs⟩ := hgood m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  refine Finset.mem_image.mpr ⟨(i, j), ?_, hs⟩
  simp only [blocks, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem upper_general (k g n : ℕ) (hP : (blocks k).card = g) (h : Achievable k n) : n ≤ g := by
  obtain ⟨A, hlen, -, hgood⟩ := h
  have hsub := subset_image hgood
  rw [hlen] at hsub
  calc n = (Finset.Icc 1 n).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (blocks k).card := Finset.card_image_le
    _ = g := hP

theorem blocks4_card : (blocks 4).card = 10 := by decide +kernel

theorem sum_Icc_ten : ∑ m ∈ Finset.Icc 1 10, m = 55 := by decide +kernel

theorem upper4 (n : ℕ) (h : Achievable 4 n) : n ≤ 9 := by
  obtain ⟨A, hlen, -, hgood⟩ := h
  by_contra hn
  have hg : Good 10 A := fun m h1 h2 => hgood m h1 (by omega)
  have hsub := subset_image hg
  rw [hlen] at hsub
  have hcard : ((blocks 4).image (bsum A)).card ≤ (Finset.Icc 1 10).card := by
    calc ((blocks 4).image (bsum A)).card ≤ (blocks 4).card := Finset.card_image_le
      _ = 10 := blocks4_card
      _ = (Finset.Icc 1 10).card := by simp
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hinj : Set.InjOn (bsum A) (blocks 4) := by
    rw [← Finset.card_image_iff, ← heq]
    simp [blocks4_card]
  have hsum : ∑ m ∈ Finset.Icc 1 10, m = ∑ p ∈ blocks 4, bsum A p := by
    rw [heq, Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
  rw [sum_Icc_ten] at hsum
  rcases A with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, A⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp [blocks, bsum, Finset.sum_filter, Finset.sum_product, Finset.sum_range_succ] at hsum
  omega

end OMA.P336383

open OMA.P336383 in
theorem OMA.solution : type_of% @OMA.S_mo_336383.main := by
  refine ⟨⟨?_, fun n hn => upper_general 1 1 n (by decide +kernel) hn⟩,
    ⟨?_, fun n hn => upper_general 2 3 n (by decide +kernel) hn⟩,
    ⟨?_, fun n hn => upper_general 3 6 n (by decide +kernel) hn⟩,
    ⟨?_, fun n hn => upper4 n hn⟩⟩
  · exact ⟨[1], rfl, by decide, by rw [good_iff]; decide +kernel⟩
  · exact ⟨[1, 2], rfl, by decide, by rw [good_iff]; decide +kernel⟩
  · exact ⟨[1, 3, 2], rfl, by decide, by rw [good_iff]; decide +kernel⟩
  · exact ⟨[1, 3, 3, 2], rfl, by decide, by rw [good_iff]; decide +kernel⟩
