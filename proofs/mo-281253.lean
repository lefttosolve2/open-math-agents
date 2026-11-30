import OMAStatements.S_mo_281253

open Finset

private def weight (n : ℕ) : ℕ := n.bitIndices.length
private def totalWeight (n : ℕ) : ℕ := ∑ i ∈ range n, weight i

private theorem weight_even (n : ℕ) : weight (2*n) = weight n := by
  simp [weight]

private theorem weight_odd (n : ℕ) : weight (2*n+1) = weight n + 1 := by
  simp [weight]

private theorem totalWeight_succ (n : ℕ) :
    totalWeight (n+1) = totalWeight n + weight n := by
  exact sum_range_succ _ _

private theorem totalWeight_even (n : ℕ) :
    totalWeight (2*n) = 2 * totalWeight n + n := by
  induction n with
  | zero => simp [totalWeight]
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, totalWeight_succ,
      totalWeight_succ, weight_even, weight_odd, ih, totalWeight_succ]
    omega

private theorem totalWeight_odd (n : ℕ) :
    totalWeight (2*n+1) = totalWeight n + totalWeight (n+1) + n := by
  rw [totalWeight_succ, totalWeight_even, weight_even, totalWeight_succ]
  omega

private theorem totalWeight_add (a b : ℕ) :
    totalWeight a + totalWeight b + min a b ≤ totalWeight (a+b) := by
  induction hn : a+b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    rw [← hn]
    have aux (x y : ℕ) (hxy : x+y < a+b) :
        totalWeight x + totalWeight y + min x y ≤ totalWeight (x+y) :=
      ih _ (hn ▸ hxy) _ _ rfl
    by_cases ha : a = 0
    · simp [ha, totalWeight]
    by_cases hb : b = 0
    · simp [hb, totalWeight]
    obtain ⟨x, hx | hx⟩ : ∃ x, a = 2*x ∨ a = 2*x+1 := ⟨a/2, by omega⟩
      <;> obtain ⟨y, hy | hy⟩ : ∃ y, b = 2*y ∨ b = 2*y+1 := ⟨b/2, by omega⟩
    · have h := aux x y (by omega)
      rw [hx, hy, show 2*x+2*y = 2*(x+y) by omega, totalWeight_even,
        totalWeight_even, totalWeight_even]
      omega
    · have h₁ := aux x y (by omega)
      have h₂ := aux x (y+1) (by omega)
      rw [hx, hy, show 2*x+(2*y+1) = 2*(x+y)+1 by omega, totalWeight_even,
        totalWeight_odd, totalWeight_odd]
      rw [show x+(y+1) = x+y+1 by omega] at h₂
      omega
    · have h₁ := aux x y (by omega)
      have h₂ := aux (x+1) y (by omega)
      rw [hx, hy, show 2*x+1+2*y = 2*(x+y)+1 by omega, totalWeight_odd,
        totalWeight_even, totalWeight_odd]
      rw [show (x+1)+y = x+y+1 by omega] at h₂
      omega
    · have h₁ := aux x (y+1) (by omega)
      have h₂ := aux (x+1) y (by omega)
      rw [hx, hy, show 2*x+1+(2*y+1) = 2*(x+y+1) by omega,
        totalWeight_odd, totalWeight_odd, totalWeight_even]
      rw [show x+(y+1) = x+y+1 by omega] at h₁
      rw [show (x+1)+y = x+y+1 by omega] at h₂
      omega

private theorem family_weight (F : Finset (Finset ℕ)) (hF : IsLowerSet (F : Set (Finset ℕ))) :
    ∑ A ∈ F, A.card ≤ totalWeight F.card := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    rw [← hn]
    by_cases he : ∃ s ∈ F, s.Nonempty
    · obtain ⟨s, hs, i, hi⟩ := he
      let G := F.filter fun t => i ∉ t
      let H := F.filter fun t => i ∈ t
      let J := H.image fun t => t.erase i
      have h₀ : ∅ ∈ F := hF (empty_subset s) hs
      have hJ : ∀ t : Finset ℕ, t ∈ J ↔ i ∉ t ∧ insert i t ∈ F := by
        intro t
        constructor
        · intro ht
          obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
          obtain ⟨huF, hiu⟩ := mem_filter.mp hu
          exact ⟨notMem_erase _ _, by rwa [insert_erase hiu]⟩
        · rintro ⟨hit, ht⟩
          exact mem_image.mpr ⟨insert i t, mem_filter.mpr ⟨ht, mem_insert_self _ _⟩,
            erase_insert hit⟩
      have hGdown : IsLowerSet (G : Set (Finset ℕ)) := by
        intro x y hxy hy
        obtain ⟨hyF, hiy⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hF hxy hyF, fun hix => hiy (hxy hix)⟩
      have hJdown : IsLowerSet (J : Set (Finset ℕ)) := by
        intro y x hxy hy
        obtain ⟨hiy, hyF⟩ := (hJ y).mp hy
        exact (hJ x).mpr ⟨fun hix => hiy (hxy hix), hF (insert_subset_insert _ hxy) hyF⟩
      have hJG : J ⊆ G := fun t ht => by
        obtain ⟨hit, htF⟩ := (hJ t).mp ht
        exact mem_filter.mpr ⟨hF (subset_insert _ _) htF, hit⟩
      have hinj : Set.InjOn (fun t : Finset ℕ => t.erase i) (H : Set (Finset ℕ)) := by
        intro a ha b hb hab
        have hia := (mem_filter.mp ha).2
        have hib := (mem_filter.mp hb).2
        simpa [insert_erase hia, insert_erase hib] using congrArg (insert i) hab
      have hcardJ : J.card = H.card := card_image_of_injOn hinj
      have hcardF : G.card + H.card = F.card := by
        simpa [G, H, add_comm] using card_filter_add_card_filter_not (s := F) (p := fun t => i ∈ t)
      have hGpos : 0 < G.card := card_pos.mpr ⟨∅, mem_filter.mpr ⟨h₀, by simp⟩⟩
      have hHpos : 0 < H.card := card_pos.mpr ⟨s, mem_filter.mpr ⟨hs,hi⟩⟩
      have hGbound := ih G.card (by omega) G hGdown rfl
      have hJbound := ih J.card (by omega) J hJdown rfl
      have hsumJ : ∑ t ∈ H, t.card = (∑ t ∈ J, t.card) + H.card := by
        rw [show (∑ t ∈ J, t.card) = ∑ t ∈ H, (t.erase i).card from sum_image hinj,
          card_eq_sum_ones H, ← sum_add_distrib]
        apply sum_congr rfl
        intro t ht
        exact (card_erase_add_one (mem_filter.mp ht).2).symm
      have hsumF : (∑ t ∈ G, t.card) + (∑ t ∈ H, t.card) = ∑ t ∈ F, t.card := by
        simpa [G, H, add_comm] using sum_filter_add_sum_filter_not F (fun t => i ∈ t) (fun t => t.card)
      have htotal := totalWeight_add G.card J.card
      rw [min_eq_right (card_le_card hJG), show G.card + J.card = F.card by omega] at htotal
      omega
    · have hz : ∑ t ∈ F, t.card = 0 := by
        apply sum_eq_zero
        intro t ht
        exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun h => he ⟨t, ht, h⟩))
      rw [hz]
      exact Nat.zero_le _

private def binaryCode : Finset ℕ ↪ ℕ :=
  ⟨fun s => ∑ i ∈ s, 2^i, geomSum_injective (by decide : 2 ≤ 2)⟩

private theorem initial_weight (I : Finset (Finset ℕ))
    (hI : ∀ s ∈ I, ∀ t : Finset ℕ, toColex t < toColex s → t ∈ I) :
    totalWeight I.card = ∑ s ∈ I, s.card := by
  let J := I.map binaryCode
  have hJcard : J.card = I.card := card_map _
  have hJ : J ⊆ range I.card := by
    intro a ha
    obtain ⟨s,hs,rfl⟩ := mem_map.mp ha
    have hsub : range (binaryCode s + 1) ⊆ J := by
      intro b hb
      have hle : b ≤ binaryCode s := by simpa using hb
      by_cases he : b = binaryCode s
      · simpa [he] using ha
      have hcode : binaryCode b.bitIndices.toFinset = b := sum_toFinset_bitIndices_two_pow b
      have hlt : toColex b.bitIndices.toFinset < toColex s :=
        (geomSum_lt_geomSum_iff_toColex_lt_toColex (by decide : 2 ≤ 2)).mp
          (show binaryCode b.bitIndices.toFinset < binaryCode s by omega)
      exact mem_map.mpr ⟨_, hI s hs _ hlt, hcode⟩
    have hc := card_le_card hsub
    rw [card_range, hJcard] at hc
    exact mem_range.mpr (by omega)
  have he : J = range I.card :=
    eq_of_subset_of_card_le hJ (by rw [card_range, hJcard])
  unfold totalWeight
  rw [← he, sum_map]
  apply sum_congr rfl
  intro s _
  have he' : (binaryCode s).bitIndices.toFinset = s := toFinset_bitIndices_sum_two_pow s
  rw [weight, ← List.toFinset_card_of_nodup Nat.bitIndices_nodup, he']

theorem OMA.solution : type_of% @OMA.S_mo_281253.main := by
  intro F I hF hI hc
  rw [← initial_weight I hI, hc]
  exact family_weight F hF
