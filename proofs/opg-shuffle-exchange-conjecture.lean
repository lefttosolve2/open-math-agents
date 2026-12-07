import OMAStatements.S_opg_shuffle_exchange_conjecture

namespace ShuffleExchangeDisproof

open OMA.S_opg_shuffle_exchange_conjecture

abbrev W3 := Word 3 3

private def basePerm : Equiv.Perm W3 where
  toFun w | 0 => w 0 | 1 => w 2 | 2 => if w 0 = 2 then w 1 + 1 else w 1
  invFun w | 0 => w 0 | 1 => if w 0 = 2 then w 2 - 1 else w 2 | 2 => w 1
  left_inv w := funext fun i => by fin_cases i <;> [rfl; (dsimp; split_ifs <;> simp); rfl]
  right_inv w := funext fun i => by fin_cases i <;> [rfl; rfl; (dsimp; split_ifs <;> simp)]

private def counterPerm : Equiv.Perm W3 := basePerm * Equiv.swap ![0, 2, 2] ![2, 0, 2]

private lemma w3ext {u v : W3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v :=
  funext fun i => by fin_cases i <;> assumption

private lemma exists_five_step_coords {p : Equiv.Perm W3} (hp : p ∈ shuffleExchangePow 3 3 5) :
    ∃ y₁ y₂ : W3 → Fin 3,
      (∀ u v, u 0 = v 0 → u 1 = v 1 → y₁ u = y₁ v → u = v) ∧
      (∀ u v, u 1 = v 1 → y₁ u = y₁ v → y₂ u = y₂ v → u = v) ∧
      (∀ u v, p u 2 = p v 2 → y₁ u = y₁ v → y₂ u = y₂ v → u = v) ∧
      (∀ u v, p u 2 = p v 2 → p u 0 = p v 0 → y₂ u = y₂ v → u = v) := by
  rcases hp with ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ha0, g1, hg1, rfl⟩, g2, hg2, rfl⟩, g3, hg3, rfl⟩, g4, hg4, rfl⟩, g5, hg5, rfl⟩
  rw [Set.mem_singleton_iff.mp ha0]
  set σ : Equiv.Perm W3 := shuffle 3 3
  set t₁ := g5; set t₂ := g4 * (σ * t₁); set t₃ := g3 * (σ * t₂); set t₄ := g2 * (σ * t₃); set t₅ := g1 * (σ * t₄)
  have hpeq : 1 * (σ * g1) * (σ * g2) * (σ * g3) * (σ * g4) * (σ * g5) = σ * t₅ := by
    simp only [t₅, t₄, t₃, t₂, t₁, one_mul, mul_assoc]
  have s0 : ∀ w, σ w 0 = w 1 := fun _ => rfl
  have s1 : ∀ w, σ w 1 = w 2 := fun _ => rfl
  have s2 : ∀ w, σ w 2 = w 0 := fun _ => rfl
  have e0 : ∀ {g}, g ∈ exchange 3 3 → ∀ w, g w 0 = w 0 := fun hg w => hg w 0 (by decide)
  have e1 : ∀ {g}, g ∈ exchange 3 3 → ∀ w, g w 1 = w 1 := fun hg w => hg w 1 (by decide)
  have ht1_0 : ∀ w, t₁ w 0 = w 0 := e0 hg5
  have ht1_1 : ∀ w, t₁ w 1 = w 1 := e1 hg5
  have ht2_0 : ∀ w, t₂ w 0 = w 1 := fun w => by simp only [t₂, Equiv.Perm.mul_apply, e0 hg4, s0, ht1_1]
  have ht2_1 : ∀ w, t₂ w 1 = t₁ w 2 := fun w => by simp only [t₂, Equiv.Perm.mul_apply, e1 hg4, s1]
  have ht3_0 : ∀ w, t₃ w 0 = t₁ w 2 := fun w => by simp only [t₃, Equiv.Perm.mul_apply, e0 hg3, s0, ht2_1]
  have ht3_1 : ∀ w, t₃ w 1 = t₂ w 2 := fun w => by simp only [t₃, Equiv.Perm.mul_apply, e1 hg3, s1]
  have ht4_0 : ∀ w, t₄ w 0 = t₂ w 2 := fun w => by simp only [t₄, Equiv.Perm.mul_apply, e0 hg2, s0, ht3_1]
  have ht4_1 : ∀ w, t₄ w 1 = t₃ w 2 := fun w => by simp only [t₄, Equiv.Perm.mul_apply, e1 hg2, s1]
  have hp_0 : ∀ w, (σ * t₅) w 0 = t₄ w 2 := fun w => by simp only [t₅, Equiv.Perm.mul_apply, s0, e1 hg1, s1]
  have hp_2 : ∀ w, (σ * t₅) w 2 = t₃ w 2 := fun w => by simp only [t₅, Equiv.Perm.mul_apply, s2, e0 hg1, s0, ht4_1]
  refine ⟨fun w => t₁ w 2, fun w => t₂ w 2,
    fun u v h0 h1 hy1 => t₁.injective (w3ext (by rw [ht1_0, ht1_0, h0]) (by rw [ht1_1, ht1_1, h1]) hy1),
    fun u v h1 hy1 hy2 => t₂.injective (w3ext (by rw [ht2_0, ht2_0, h1]) (by rw [ht2_1, ht2_1]; exact hy1) hy2),
    fun u v hz2 hy1 hy2 => by rw [hpeq] at hz2; exact t₃.injective (w3ext (by rw [ht3_0, ht3_0]; exact hy1) (by rw [ht3_1, ht3_1]; exact hy2) (by rw [← hp_2 u, ← hp_2 v, hz2])),
    fun u v hz2 hz0 hy2 => by rw [hpeq] at hz2 hz0; exact t₄.injective (w3ext (by rw [ht4_0, ht4_0]; exact hy2) (by rw [ht4_1, ht4_1, ← hp_2 u, ← hp_2 v, hz2]) (by rw [← hp_0 u, ← hp_0 v, hz0]))⟩

private def LSet (a b : Fin 3) : Finset W3 := Finset.univ.filter fun w => w 0 = a ∧ w 1 = b
private def RSet (c d : Fin 3) : Finset W3 := Finset.univ.filter fun w => counterPerm w 2 = c ∧ counterPerm w 0 = d
private def IsMatching (M : Finset (Fin 3 × Fin 3)) : Prop :=
  M.card = 3 ∧ (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧ (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)

private lemma third_part_eq {A B C C' : Finset (Fin 3 × Fin 3)}
    (h1 : A ∪ B ∪ C = Finset.univ) (h2 : A ∪ B ∪ C' = Finset.univ)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hAC' : Disjoint A C') (hBC' : Disjoint B C') : C = C' := by
  ext x; refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hA := Finset.disjoint_right.mp hAC hx; have hB := Finset.disjoint_right.mp hBC hx
    have hU : x ∈ A ∪ B ∪ C' := h2 ▸ Finset.mem_univ x; simp only [Finset.mem_union] at hU; tauto
  · have hA := Finset.disjoint_right.mp hAC' hx; have hB := Finset.disjoint_right.mp hBC' hx
    have hU : x ∈ A ∪ B ∪ C := h1 ▸ Finset.mem_univ x; simp only [Finset.mem_union] at hU; tauto

private lemma counterPerm_not_mem_pow5 : counterPerm ∉ shuffleExchangePow 3 3 5 := fun hmem => by
  rcases exists_five_step_coords hmem with ⟨y₁, y₂, h1, h2, h3, h4⟩
  let col : W3 → Fin 3 × Fin 3 := fun w => (y₁ w, y₂ w)
  let F : Fin 3 → Fin 3 → Finset (Fin 3 × Fin 3) := fun a b => (LSet a b).image col
  let H : Fin 3 → Fin 3 → Finset (Fin 3 × Fin 3) := fun c d => (RSet c d).image col
  have h3c : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hL_union : ∀ b, F 0 b ∪ F 1 b ∪ F 2 b = Finset.univ := fun b => by
    let S : Finset W3 := Finset.univ.filter fun w => w 1 = b
    rw [show F 0 b ∪ F 1 b ∪ F 2 b = S.image col by
      simp only [F, ← Finset.image_union]; congr 1; ext w
      simp only [Finset.mem_union, LSet, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h, fun h => by rcases h3c (w 0) with h0 | h0 | h0 <;> simp [h, h0]⟩]
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn fun u hu v hv huv => by
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact h2 u v (hu.trans hv.symm) (congrArg Prod.fst huv) (congrArg Prod.snd huv),
      show S.card = 9 by fin_cases b <;> decide]; decide
  have hL_disj : ∀ b a₁ a₂, a₁ ≠ a₂ → Disjoint (F a₁ b) (F a₂ b) := fun b a₁ a₂ hne =>
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      rcases Finset.mem_image.mp hx1 with ⟨u, hu, rfl⟩; rcases Finset.mem_image.mp hx2 with ⟨v, hv, huv⟩
      simp only [LSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      obtain rfl := h2 u v (hu.2.trans hv.2.symm) (congrArg Prod.fst huv.symm) (congrArg Prod.snd huv.symm)
      exact hne (hu.1.symm.trans hv.1)
  have hR_union : ∀ c, H c 0 ∪ H c 1 ∪ H c 2 = Finset.univ := fun c => by
    let T : Finset W3 := Finset.univ.filter fun w => counterPerm w 2 = c
    rw [show H c 0 ∪ H c 1 ∪ H c 2 = T.image col by
      simp only [H, ← Finset.image_union]; congr 1; ext w
      simp only [Finset.mem_union, RSet, T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun h => by rcases h3c (counterPerm w 0) with h0 | h0 | h0 <;> simp [h, h0]⟩]
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn fun u hu v hv huv => by
      simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact h3 u v (hu.trans hv.symm) (congrArg Prod.fst huv) (congrArg Prod.snd huv),
      show T.card = 9 by fin_cases c <;> decide]; decide
  have hR_disj : ∀ c d₁ d₂, d₁ ≠ d₂ → Disjoint (H c d₁) (H c d₂) := fun c d₁ d₂ hne =>
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      rcases Finset.mem_image.mp hx1 with ⟨u, hu, rfl⟩; rcases Finset.mem_image.mp hx2 with ⟨v, hv, huv⟩
      simp only [RSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      obtain rfl := h3 u v (hu.1.trans hv.1.symm) (congrArg Prod.fst huv.symm) (congrArg Prod.snd huv.symm)
      exact hne (hu.2.symm.trans hv.2)
  have hLR00 : LSet 0 0 = RSet 0 0 := by decide
  have hLR10 : LSet 1 0 = RSet 0 1 := by decide
  have hLR01 : LSet 0 1 = RSet 1 0 := by decide
  have hLR11 : LSet 1 1 = RSet 1 1 := by decide
  have hLR21 : LSet 2 1 = RSet 2 2 := by decide
  have hLR22 : LSet 2 2 = RSet 0 2 := by decide
  have mkM : ∀ a b c d, LSet a b = RSet c d → IsMatching (F a b) := fun a b c d hLR =>
    ⟨by rw [Finset.card_image_of_injOn fun u hu v hv huv => by
          simp only [Finset.mem_coe, LSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          exact h1 u v (hu.1.trans hv.1.symm) (hu.2.trans hv.2.symm) (congrArg Prod.fst huv)]
        fin_cases a <;> fin_cases b <;> decide,
     fun p hp q hq hpq => by
        rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩; rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
        simp only [LSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        rw [h1 u v (hu.1.trans hv.1.symm) (hu.2.trans hv.2.symm) hpq],
     fun p hp q hq hpq => by
        have hFH : F a b = H c d := congrArg (Finset.image col) hLR
        rw [hFH] at hp hq
        rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩; rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
        simp only [RSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        rw [h4 u v (hu.1.trans hv.1.symm) (hu.2.trans hv.2.symm) hpq]⟩
  have hFH00 : F 0 0 = H 0 0 := congrArg (Finset.image col) hLR00
  have hFH10 : F 1 0 = H 0 1 := congrArg (Finset.image col) hLR10
  have hFH01 : F 0 1 = H 1 0 := congrArg (Finset.image col) hLR01
  have hFH11 : F 1 1 = H 1 1 := congrArg (Finset.image col) hLR11
  have hFH21 : F 2 1 = H 2 2 := congrArg (Finset.image col) hLR21
  have hFH22 : F 2 2 = H 0 2 := congrArg (Finset.image col) hLR22
  have hF20 : F 2 0 = H 0 2 := third_part_eq (hL_union 0) (by rw [hFH00, hFH10]; exact hR_union 0)
    (hL_disj 0 0 2 (by decide)) (hL_disj 0 1 2 (by decide)) (by rw [hFH00]; exact hR_disj 0 0 2 (by decide)) (by rw [hFH10]; exact hR_disj 0 1 2 (by decide))
  have hH12 : F 2 1 = H 1 2 := third_part_eq (hL_union 1) (by rw [hFH01, hFH11]; exact hR_union 1)
    (hL_disj 1 0 2 (by decide)) (hL_disj 1 1 2 (by decide)) (by rw [hFH01]; exact hR_disj 1 0 2 (by decide)) (by rw [hFH11]; exact hR_disj 1 1 2 (by decide))
  let u₁ : W3 := ![2, 0, 0]; let u₂ : W3 := ![2, 0, 1]
  have hpq : col u₁ ≠ col u₂ := fun hc => absurd (congrFun (h1 u₁ u₂ rfl rfl (congrArg Prod.fst hc)) 2) (by decide)
  have hM1 : IsMatching (H 0 2) := hFH22 ▸ mkM 2 2 0 2 hLR22
  have hM2 : IsMatching (F 2 1) := mkM 2 1 2 2 hLR21
  have hp1 : col u₁ ∈ H 0 2 := hF20 ▸ Finset.mem_image_of_mem col (by decide : u₁ ∈ LSet 2 0)
  have hq1 : col u₂ ∈ H 0 2 := hF20 ▸ Finset.mem_image_of_mem col (by decide : u₂ ∈ LSet 2 0)
  have hp2 : col u₁ ∈ F 2 1 := hH12 ▸ Finset.mem_image_of_mem col (by decide : u₁ ∈ RSet 1 2)
  have hq2 : col u₂ ∈ F 2 1 := hH12 ▸ Finset.mem_image_of_mem col (by decide : u₂ ∈ RSet 1 2)
  have hXeq : H 0 2 = F 2 1 := by
    have hsub : ({col u₁, col u₂} : Finset (Fin 3 × Fin 3)) ⊆ F 2 1 := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    obtain ⟨s, hs⟩ : (F 2 1 \ {col u₁, col u₂}).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hM2.1, Finset.card_pair hpq]; omega
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    have f3 : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by decide
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) (by rw [hM1.1, hM2.1])
    by_cases hrp : r = col u₁; · exact hrp ▸ hp2
    by_cases hrq : r = col u₂; · exact hrq ▸ hq2
    have hrs : r = s := Prod.ext
      (f3 _ _ _ _ (fun h => hpq (hM1.2.1 _ hp1 _ hq1 h)) (fun h => hrp (hM1.2.1 _ hr _ hp1 h)) (fun h => hrq (hM1.2.1 _ hr _ hq1 h))
        (fun h => hs.2.1 (hM2.2.1 _ hs.1 _ hp2 h)) (fun h => hs.2.2 (hM2.2.1 _ hs.1 _ hq2 h)))
      (f3 _ _ _ _ (fun h => hpq (hM1.2.2 _ hp1 _ hq1 h)) (fun h => hrp (hM1.2.2 _ hr _ hp1 h)) (fun h => hrq (hM1.2.2 _ hr _ hq1 h))
        (fun h => hs.2.1 (hM2.2.2 _ hs.1 _ hp2 h)) (fun h => hs.2.2 (hM2.2.2 _ hs.1 _ hq2 h)))
    exact hrs ▸ hs.1
  let wB : W3 := ![2, 0, 2]
  exact Finset.disjoint_left.mp (hR_disj 2 0 2 (by decide))
    (Finset.mem_image_of_mem col (by decide : wB ∈ RSet 2 0))
    (by rw [← hFH21, ← hXeq, ← hF20]; exact Finset.mem_image_of_mem col (by decide : wB ∈ LSet 2 0))

end ShuffleExchangeDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_shuffle_exchange_conjecture.main) := fun hmain => by
  let S : Set ℕ := {m : ℕ | 2 ≤ m ∧ OMA.S_opg_shuffle_exchange_conjecture.shuffleExchangePow 3 3 m = Set.univ}
  have hsInf : sInf S = 5 := hmain 3 3 (by decide) (by decide)
  have hne : S.Nonempty := by by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hsInf; omega
  have h5 : 5 ∈ S := hsInf ▸ Nat.sInf_mem hne
  exact ShuffleExchangeDisproof.counterPerm_not_mem_pow5 (h5.2 ▸ Set.mem_univ _)
