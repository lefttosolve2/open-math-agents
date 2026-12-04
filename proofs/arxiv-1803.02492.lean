import OMAStatements.S_arxiv_1803_02492

namespace A180302492Proof

open Finset OMA.S_arxiv_1803_02492

lemma val_sub_wrap {N : ℕ} [NeZero N] {a b : ZMod N} (h : a.val < b.val) :
    (a - b).val = a.val + N - b.val := by
  have hb : b.val < N := ZMod.val_lt b
  have e : a - b = ((a.val + N - b.val : ℕ) : ZMod N) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    simp
  rw [e, ZMod.val_natCast_of_lt (by omega)]

variable (n : ℕ)

lemma mem_halfDisk {i x : ZMod (2 * n + 2)} : x ∈ halfDisk n i ↔ (x - i).val ≤ n + 1 := by
  simp [halfDisk]

lemma exists_start {S : Finset (ZMod (2 * n + 2))} (hS : S.Nonempty) {i : ZMod (2 * n + 2)}
    (h : S ⊆ halfDisk n i) : ∃ j ∈ S, S ⊆ halfDisk n j := by
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun x => (x - i).val) hS
  refine ⟨j, hj, fun x hx => ?_⟩
  have h1 := hmin x hx
  have h2 := (mem_halfDisk n).1 (h hx)
  rw [mem_halfDisk]
  have e : x - j = (x - i) - (j - i) := by ring
  rw [e, ZMod.val_sub h1]
  omega

lemma start_unique {S : Finset (ZMod (2 * n + 2))} (hS : 2 < S.card) {i j : ZMod (2 * n + 2)}
    (hi : i ∈ S) (hj : j ∈ S) (hSi : S ⊆ halfDisk n i) (hSj : S ⊆ halfDisk n j) : i = j := by
  by_contra hne
  have hji := (mem_halfDisk n).1 (hSi hj)
  have hij := (mem_halfDisk n).1 (hSj hi)
  have hne' : j - i ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have : NeZero (j - i) := ⟨hne'⟩
  have hneg : (i - j).val = (2 * n + 2) - (j - i).val := by
    rw [← neg_sub, ZMod.val_neg_of_ne_zero]
  have hlt : (j - i).val < 2 * n + 2 := ZMod.val_lt _
  have ha : (j - i).val = n + 1 := by omega
  have hsub : S ⊆ {i, j} := by
    intro x hx
    have hx1 := (mem_halfDisk n).1 (hSi hx)
    have hx2 := (mem_halfDisk n).1 (hSj hx)
    have e : x - j = (x - i) - (j - i) := by ring
    rcases lt_or_eq_of_le hx1 with hlt' | heq
    · rw [e, val_sub_wrap (by omega)] at hx2
      have h0 : (x - i).val = 0 := by omega
      rw [ZMod.val_eq_zero, sub_eq_zero] at h0
      simp [h0]
    · have h0 : x - i = j - i := ZMod.val_injective _ (by omega)
      simp [sub_left_inj.1 h0]
  have h2 := (card_le_card hsub).trans (card_insert_le i {j})
  simp at h2
  omega

/-- The 4-sets whose half-disk starts at `i`. -/
def A (i : ZMod (2 * n + 2)) : Finset (Finset (ZMod (2 * n + 2))) :=
  (powersetCard 3 ((halfDisk n i).erase i)).image (insert i)

lemma self_mem_halfDisk (i : ZMod (2 * n + 2)) : i ∈ halfDisk n i := by
  rw [mem_halfDisk]; simp

lemma mem_A {i : ZMod (2 * n + 2)} {S : Finset (ZMod (2 * n + 2))} :
    S ∈ A n i ↔ S.card = 4 ∧ i ∈ S ∧ S ⊆ halfDisk n i := by
  constructor
  · intro h
    obtain ⟨T, hT, rfl⟩ := mem_image.1 h
    rw [mem_powersetCard] at hT
    have hiT : i ∉ T := fun h => by simpa using hT.1 h
    refine ⟨by rw [card_insert_of_notMem hiT, hT.2], mem_insert_self _ _, ?_⟩
    exact insert_subset (self_mem_halfDisk n i) (hT.1.trans (erase_subset _ _))
  · rintro ⟨h4, hi, hsub⟩
    refine mem_image.2 ⟨S.erase i, ?_, insert_erase hi⟩
    rw [mem_powersetCard]
    exact ⟨erase_subset_erase _ hsub, by rw [card_erase_of_mem hi, h4]⟩

lemma Q₁_eq : Q₁ n = univ.biUnion (A n) := by
  ext S
  simp only [Q₁, mem_filter, mem_powersetCard, subset_univ, true_and, mem_biUnion, mem_univ,
    mem_A]
  constructor
  · rintro ⟨h4, i, hi⟩
    obtain ⟨j, hj, hsub⟩ := exists_start n (card_pos.1 (by omega)) hi
    exact ⟨j, h4, hj, hsub⟩
  · rintro ⟨j, h4, -, hsub⟩
    exact ⟨h4, j, hsub⟩

lemma card_halfDisk (i : ZMod (2 * n + 2)) : (halfDisk n i).card = n + 2 := by
  have h1 : (halfDisk n i).card = (halfDisk n 0).card := by
    refine card_nbij' (· - i) (· + i) ?_ ?_ ?_ ?_
    · intro x hx; simpa [mem_halfDisk] using (mem_halfDisk n).1 hx
    · intro x hx; simpa [mem_halfDisk] using (mem_halfDisk n).1 hx
    · intro x _; simp
    · intro x _; simp
  rw [h1]
  have h2 : (halfDisk n 0).map ⟨ZMod.val, ZMod.val_injective _⟩ = range (n + 2) := by
    ext y
    simp only [mem_map, mem_halfDisk, sub_zero, Function.Embedding.coeFn_mk, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; omega
    · intro hy
      exact ⟨(y : ZMod (2 * n + 2)), by rw [ZMod.val_natCast_of_lt (by omega)]; omega,
        ZMod.val_natCast_of_lt (by omega)⟩
  rw [← card_map, h2, card_range]

lemma card_A (i : ZMod (2 * n + 2)) : (A n i).card = (n + 1).choose 3 := by
  rw [A, card_image_of_injOn, card_powersetCard, card_erase_of_mem (self_mem_halfDisk n i),
    card_halfDisk]
  · rfl
  intro T hT U hU h
  have hT' : i ∉ T := fun hm => by
    have := (mem_powersetCard.1 hT).1 hm; simp at this
  have hU' : i ∉ U := fun hm => by
    have := (mem_powersetCard.1 hU).1 hm; simp at this
  have := congrArg (fun s => Finset.erase s i) h
  simpa [erase_insert hT', erase_insert hU'] using this

lemma card_Q₁ : (Q₁ n).card = (2 * n + 2) * (n + 1).choose 3 := by
  rw [Q₁_eq, card_biUnion]
  · simp [card_A, ZMod.card]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro S hSi hSj
    rw [mem_A] at hSi hSj
    exact hij (start_unique n (by omega) hSi.2.1 hSj.2.1 hSi.2.2 hSj.2.2)

lemma choose_ident (m : ℕ) :
    ((2 * (m + 1) + 2 : ℕ) : ℚ) * ((m + 1 + 1).choose 3 : ℚ) =
      (((2 * (m + 1) + 2).choose 4 : ℕ) - ((m + 1 + 1).choose 2 : ℕ) : ℚ) / 2 := by
  have a1 := Nat.add_one_mul_choose_eq (m + 1) 2
  have a2 := Nat.add_one_mul_choose_eq (2 * m + 3) 3
  have a3 := Nat.add_one_mul_choose_eq (2 * m + 2) 2
  have b1 : ((m + 1).choose 2 : ℚ) = (m + 1) * m / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have b2 : ((m + 1 + 1).choose 2 : ℚ) = (m + 2) * (m + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have b3 : ((2 * m + 2).choose 2 : ℚ) = (2 * m + 2) * (2 * m + 1) / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  have e2 : 2 * (m + 1) + 2 = 2 * m + 3 + 1 := by omega
  rw [e2]
  have c1 : ((m + 1 + 1).choose 3 : ℚ) = (m + 2) * ((m + 1) * m / 2) / 3 := by
    have := congrArg (fun k : ℕ => (k : ℚ)) a1
    push_cast at this
    rw [b1] at this
    linarith
  have c3 : ((2 * m + 2 + 1).choose 3 : ℚ) = (2 * m + 3) * ((2 * m + 2) * (2 * m + 1) / 2) / 3 := by
    have := congrArg (fun k : ℕ => (k : ℚ)) a3
    push_cast at this
    rw [b3] at this
    linarith
  have c2 : ((2 * m + 3 + 1).choose 4 : ℚ) =
      (2 * m + 4) * ((2 * m + 3) * ((2 * m + 2) * (2 * m + 1) / 2) / 3) / 4 := by
    have := congrArg (fun k : ℕ => (k : ℚ)) a2
    push_cast at this
    have e3 : 2 * m + 3 = 2 * m + 2 + 1 := rfl
    rw [e3, c3] at this
    linarith
  push_cast
  rw [c1, c2, b2]
  ring

theorem solve : ∀ n : ℕ, 1 ≤ n →
    ((Q₁ n).card : ℚ) = (((2 * n + 2).choose 4 : ℕ) - ((n + 1).choose 2 : ℕ) : ℚ) / 2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [card_Q₁, Nat.cast_mul, ← choose_ident m]

end A180302492Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_02492.main := A180302492Proof.solve
