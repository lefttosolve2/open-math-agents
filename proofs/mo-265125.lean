import OMAStatements.S_mo_265125
open OMA.S_mo_265125
namespace OMAAux_S_mo_265125

theorem main_aux : ∀ n r : ℕ,
    (if r % 2 = 1 ∧ n % 2 = 0 then 0 else (n / 2).choose (r / 2)) ≤
      Nat.card (RegularGraphs n r)  := by
  intro n r
  classical
  split_ifs with hpar
  · exact Nat.zero_le _
  have fin : Finite (OMA.S_mo_265125.RegularGraphs n r) := by
    unfold OMA.S_mo_265125.RegularGraphs
    infer_instance
  by_cases hr : r / 2 ≤ n / 2
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _
  let H : Finset (ZMod (n + 1)) := if r % 2 = 1 then {(((n + 1) / 2 : ℕ) : ZMod (n + 1))} else ∅
  have odd_n : r % 2 = 1 → n % 2 = 1 := fun h => by omega
  have cast_inj : ∀ a b : ℕ, a < n + 1 → b < n + 1 → (a : ZMod (n + 1)) = b → a = b := by
    intro a b ha hb h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  have neg_cast : ∀ a : ℕ, a ≤ n + 1 → -(a : ZMod (n + 1)) = ((n + 1 - a : ℕ) : ZMod (n + 1)) := by
    intro a ha
    rw [Nat.cast_sub ha, ZMod.natCast_self, zero_sub]
  let P : Finset (Finset ℕ) := (Finset.Icc 1 (n / 2)).powersetCard (r / 2)
  let S : Finset ℕ → Finset (ZMod (n + 1)) := fun J =>
    J.image (fun j : ℕ => (j : ZMod (n + 1))) ∪ J.image (fun j : ℕ => -(j : ZMod (n + 1))) ∪ H
  have Hneg : ∀ d ∈ H, -d ∈ H := by
    intro d hd
    simp only [H] at hd ⊢
    split_ifs at hd ⊢ with h
    · rw [Finset.mem_singleton] at hd ⊢
      have := odd_n h
      rw [hd, neg_cast _ (by omega)]
      congr 1
      omega
    · exact absurd hd (Finset.notMem_empty _)
  have Sneg : ∀ J, ∀ d ∈ S J, -d ∈ S J := by
    intro J d hd
    simp only [S, Finset.mem_union, Finset.mem_image] at hd ⊢
    rcases hd with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | h
    · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inl ⟨j, hj, (neg_neg _).symm⟩)
    · exact Or.inr (Hneg d h)
  have props : ∀ J ∈ P, (∀ j ∈ J, 1 ≤ j ∧ j ≤ n / 2) ∧ J.card = r / 2 := by
    intro J hJ
    rw [Finset.mem_powersetCard] at hJ
    exact ⟨fun j hj => Finset.mem_Icc.mp (hJ.1 hj), hJ.2⟩
  have S0 : ∀ J ∈ P, (0 : ZMod (n + 1)) ∉ S J := by
    intro J hJ h
    have hp := (props J hJ).1
    have nz : ∀ a : ℕ, 1 ≤ a → a < n + 1 → (a : ZMod (n + 1)) ≠ 0 := by
      intro a a1 a2 h
      have := cast_inj a 0 a2 (by omega) (by rw [h, Nat.cast_zero])
      omega
    simp only [S, Finset.mem_union, Finset.mem_image] at h
    rcases h with (⟨j, hj, e⟩ | ⟨j, hj, e⟩) | h
    · have := hp j hj
      exact nz j this.1 (by omega) e
    · have := hp j hj
      exact nz j this.1 (by omega) (neg_eq_zero.mp e)
    · simp only [H] at h
      split_ifs at h with h1
      · have := odd_n h1
        rw [Finset.mem_singleton] at h
        exact nz ((n + 1) / 2) (by omega) (by omega) h.symm
      · exact Finset.notMem_empty _ h
  have card : ∀ J ∈ P, (S J).card = r := by
    intro J hJ
    have hp := (props J hJ).1
    have c1 : (J.image (fun j : ℕ => (j : ZMod (n + 1)))).card = r / 2 := by
      rw [Finset.card_image_of_injOn, (props J hJ).2]
      intro a ha b hb h
      have := hp a ha
      have := hp b hb
      exact cast_inj a b (by omega) (by omega) h
    have c2 : (J.image (fun j : ℕ => -(j : ZMod (n + 1)))).card = r / 2 := by
      rw [Finset.card_image_of_injOn, (props J hJ).2]
      intro a ha b hb h
      have := hp a ha
      have := hp b hb
      exact cast_inj a b (by omega) (by omega) (neg_inj.mp h)
    have d12 : Disjoint (J.image (fun j : ℕ => (j : ZMod (n + 1)))) (J.image (fun j : ℕ => -(j : ZMod (n + 1)))) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, e⟩ := Finset.mem_image.mp h2
      have := hp a ha
      have := hp b hb
      rw [neg_cast b (by omega)] at e
      have := cast_inj _ _ (by omega) (by omega) e
      omega
    have dH : Disjoint (J.image (fun j : ℕ => (j : ZMod (n + 1))) ∪ J.image (fun j : ℕ => -(j : ZMod (n + 1)))) H := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [H] at h2
      split_ifs at h2 with ho
      · have := odd_n ho
        rw [Finset.mem_singleton] at h2
        rcases Finset.mem_union.mp h1 with h1 | h1
        · obtain ⟨a, ha, e⟩ := Finset.mem_image.mp h1
          have := hp a ha
          have := cast_inj a ((n + 1) / 2) (by omega) (by omega) (e.trans h2)
          omega
        · obtain ⟨a, ha, e⟩ := Finset.mem_image.mp h1
          have := hp a ha
          rw [neg_cast a (by omega)] at e
          have := cast_inj _ ((n + 1) / 2) (by omega) (by omega) (e.trans h2)
          omega
      · exact Finset.notMem_empty _ h2
    have cH : H.card = r % 2 := by
      simp only [H]
      split_ifs with h
      · rw [Finset.card_singleton, h]
      · rw [Finset.card_empty]
        omega
    simp only [S]
    rw [Finset.card_union_of_disjoint dH, Finset.card_union_of_disjoint d12, c1, c2, cH]
    omega
  let G : P → OMA.S_mo_265125.RegularGraphs n r := fun J =>
    ⟨{ Adj := fun a b => b - a ∈ S J.1
       symm := ⟨fun a b h => by
         have := Sneg J.1 _ h
         rwa [neg_sub] at this⟩
       loopless := ⟨fun a h => by
         rw [sub_self] at h
         exact S0 J.1 J.2 h⟩ },
     fun v => by
       rw [show (SimpleGraph.neighborSet _ v) = ((S J.1).image (fun d => v + d) : Set (ZMod (n + 1))) from ?_,
         Set.ncard_coe_finset, Finset.card_image_of_injective _ (add_right_injective v), card J.1 J.2]
       ext w
       rw [Finset.coe_image, Set.mem_image]
       constructor
       · intro h
         exact ⟨w - v, h, add_sub_cancel v w⟩
       · rintro ⟨d, hd, rfl⟩
         show v + d - v ∈ S J.1
         rwa [add_sub_cancel_left]⟩
  have Ginj : Function.Injective G := by
    intro J K h
    have same : ∀ d, d ∈ S J.1 ↔ d ∈ S K.1 := by
      intro d
      have := congrArg (fun g : OMA.S_mo_265125.RegularGraphs n r => g.1.Adj 0 d) h
      simpa [G] using this
    have rec_ : ∀ J ∈ P, ∀ j : ℕ, 1 ≤ j → j ≤ n / 2 → ((j : ZMod (n + 1)) ∈ S J ↔ j ∈ J) := by
      intro J hJ j j1 j2
      have hp := (props J hJ).1
      constructor
      · intro h
        simp only [S, Finset.mem_union, Finset.mem_image] at h
        rcases h with (⟨a, ha, e⟩ | ⟨a, ha, e⟩) | h
        · have := hp a ha
          rwa [cast_inj a j (by omega) (by omega) e] at ha
        · have := hp a ha
          rw [neg_cast a (by omega)] at e
          have := cast_inj _ j (by omega) (by omega) e
          omega
        · simp only [H] at h
          split_ifs at h with ho
          · have := odd_n ho
            rw [Finset.mem_singleton] at h
            have := cast_inj j ((n + 1) / 2) (by omega) (by omega) h
            omega
          · exact absurd h (Finset.notMem_empty _)
      · intro h
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
    apply Subtype.ext
    ext j
    constructor
    · intro hj
      have := (props J.1 J.2).1 j hj
      exact (rec_ K.1 K.2 j this.1 this.2).mp ((same _).mp ((rec_ J.1 J.2 j this.1 this.2).mpr hj))
    · intro hj
      have := (props K.1 K.2).1 j hj
      exact (rec_ J.1 J.2 j this.1 this.2).mp ((same _).mpr ((rec_ K.1 K.2 j this.1 this.2).mpr hj))
  have := Nat.card_le_card_of_injective G Ginj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at this
  simpa [P, Finset.card_powersetCard] using this
end OMAAux_S_mo_265125

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by exact @OMAAux_S_mo_265125.main_aux
