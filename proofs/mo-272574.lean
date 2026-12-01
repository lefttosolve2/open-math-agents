import OMAStatements.S_mo_272574
import Mathlib

open OMA.S_mo_272574 Set

private def lens {G : Type} [Group G] (S : Finset G) (x : G) : Set ℕ :=
  {r | ∃ l : List G, l.length = r ∧ (∀ a ∈ l, a ∈ S) ∧ l.prod = x}

private theorem prefixLen {G : Type} [Group G] {S : Finset G} {l : List G}
    (hs : ∀ a ∈ l, a ∈ S) (hmin : wordLen S l.prod = l.length) (t : ℕ) (ht : t ≤ l.length) :
    wordLen S (l.take t).prod = t := by
  have hlen : (l.take t).length = t := by simp [ht]
  have hw : t ∈ lens S (l.take t).prod := ⟨_, hlen, fun a ha => hs a (List.mem_of_mem_take ha), rfl⟩
  apply le_antisymm (Nat.sInf_le hw)
  change t ≤ wordLen S (l.take t).prod
  obtain ⟨p, hp, hps, hprod⟩ := Nat.sInf_mem (show (lens S (l.take t).prod).Nonempty from ⟨_, hw⟩)
  have hall : (p ++ l.drop t).length ∈ lens S l.prod := by
    refine ⟨_, rfl, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hps a h
      · exact hs a (List.mem_of_mem_drop h)
    · rw [List.prod_append, hprod, List.prod_take_mul_prod_drop]
  have hh : wordLen S l.prod ≤ (p ++ l.drop t).length := Nat.sInf_le hall
  rw [hmin, List.length_append, List.length_drop] at hh
  change p.length = wordLen S (l.take t).prod at hp
  omega

theorem OMA.solution : type_of% @OMA.S_mo_272574.main := by
  classical
  intro G inst S _ _ _ m hm
  let evalW : (Σ n : Fin (m+1), Fin n.val → ↥S) → G := fun w =>
    (List.ofFn fun i => (w.2 i : G)).prod
  let T := range evalW
  have hT : T.Finite := finite_range _
  have memT (l : List G) (hl : l.length ≤ m) (hs : ∀ a ∈ l, a ∈ S) : l.prod ∈ T := by
    refine ⟨⟨⟨l.length, by omega⟩, fun i => ⟨l[i.val], hs _ (List.getElem_mem _)⟩⟩, ?_⟩
    change (List.ofFn fun i : Fin l.length => l[i.val]).prod = l.prod
    rw [List.ofFn_getElem]
  refine ⟨(T.ncard : ℝ) + 1, by positivity, ?_⟩
  intro g k
  let B := wordBall S k
  let A := sphereUnion S m
  change (((fun x => g * x) '' B ∩ A).ncard : ℝ) / B.ncard ≤ _ * (((B ∩ A).ncard : ℝ) / B.ncard)
  by_cases hb : B.Finite
  · have cover : B ⊆ (fun p : G × G => p.1 * p.2) '' ((B ∩ A) ×ˢ T) := by
      intro x hx
      have hk : wordLen S x ≤ k := hx
      by_cases he : (lens S x).Nonempty
      · obtain ⟨l, hl, hs, hp⟩ := Nat.sInf_mem he
        change l.length = wordLen S x at hl
        let t := m * (l.length / m)
        have ht : t ≤ l.length := Nat.mul_div_le _ _
        have hpre := prefixLen hs (by rw [hp, hl]) t ht
        refine ⟨((l.take t).prod, (l.drop t).prod), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · change wordLen S (l.take t).prod ≤ k
          omega
        · exact ⟨_, hpre⟩
        · apply memT
          · rw [List.length_drop]
            have heq := Nat.mod_add_div l.length m
            have hlt := Nat.mod_lt l.length (by omega : 0 < m)
            dsimp [t]
            omega
          · exact fun a ha => hs a (List.mem_of_mem_drop ha)
        · exact (l.prod_take_mul_prod_drop t).trans hp
      · have hz : wordLen S x = 0 := by
          change sInf (lens S x) = 0
          rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty]
        refine ⟨(x, 1), ⟨⟨hx, ⟨0, by simpa using hz⟩⟩, ?_⟩, mul_one x⟩
        simpa using memT [] (by simp) (by simp)
    have hF := (hb.inter_of_left A).prod hT
    have hbound : B.ncard ≤ (B ∩ A).ncard * T.ncard := calc
      _ ≤ _ := ncard_le_ncard cover (hF.image _)
      _ ≤ _ := ncard_image_le hF
      _ = _ := ncard_prod
    have hnum : ((fun x => g * x) '' B ∩ A).ncard ≤ B.ncard :=
      (ncard_le_ncard inter_subset_left (hb.image _)).trans (ncard_image_le hb)
    have hr : (((fun x => g * x) '' B ∩ A).ncard : ℝ) ≤ ((B ∩ A).ncard : ℝ) * T.ncard := by exact_mod_cast hnum.trans hbound
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) (B ∩ A).ncard]
  · rw [Set.Infinite.ncard hb]
    simp
