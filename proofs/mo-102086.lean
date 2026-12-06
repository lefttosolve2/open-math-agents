import OMAStatements.S_mo_102086
import Mathlib

namespace OMA.S_mo_102086.Proof

open scoped BigOperators

private lemma card_ne_fin (q : ℕ) (a : Fin q) :
    Fintype.card {y : Fin q // y ≠ a} = q - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private lemma card_ne_two_fin (q : ℕ) {a b : Fin q} (hab : a ≠ b) :
    Fintype.card {y : Fin q // y ≠ a ∧ y ≠ b} = q - 2 := by
  classical
  have h1 : (Finset.univ.filter fun y : Fin q => y ≠ a ∧ y ≠ b) =
      (Finset.univ.erase a).erase b := by
    ext y
    simp [and_comm]
  rw [Fintype.card_subtype, h1]
  have hb : b ∈ (Finset.univ : Finset (Fin q)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma card_fiber_diff {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℕ) (x : α → Fin q) (T : Finset α) :
    (Finset.univ.filter fun w : α → Fin q =>
      Finset.univ.filter (fun k : α => x k ≠ w k) = T).card = (q - 1) ^ T.card := by
  classical
  let P : α → Fin q → Prop := fun k y => (x k ≠ y) ↔ k ∈ T
  have heq : (Finset.univ.filter fun w : α → Fin q =>
      Finset.univ.filter (fun k : α => x k ≠ w k) = T) =
      Finset.univ.filter (fun w : α → Fin q => ∀ k : α, P k (w k)) := by
    ext w
    simp [P, Finset.ext_iff]
  rw [heq, ← Fintype.card_subtype]
  let e : {w : α → Fin q // ∀ k : α, P k (w k)} ≃ ((k : α) → {y : Fin q // P k y}) :=
    { toFun := fun w k => ⟨w.1 k, w.2 k⟩
      invFun := fun f => ⟨fun k => (f k).1, fun k => (f k).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  have hterm : ∀ k : α, Fintype.card {y : Fin q // P k y} = if k ∈ T then q - 1 else 1 := by
    intro k
    by_cases hk : k ∈ T
    · simp only [hk, ↓reduceIte, P, iff_true]
      have e' : {y : Fin q // x k ≠ y} ≃ {y : Fin q // y ≠ x k} :=
        Equiv.subtypeEquivRight (fun _ => ne_comm)
      rw [Fintype.card_congr e', card_ne_fin]
    · simp only [hk, ↓reduceIte, P, iff_false, not_not]
      have e' : {y : Fin q // x k = y} ≃ {y : Fin q // y = x k} :=
        Equiv.subtypeEquivRight (fun _ => eq_comm)
      rw [Fintype.card_congr e', Fintype.card_unique]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma card_shell_type {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℕ) (x : α → Fin q) (d : ℕ) :
    (Finset.univ.filter fun w : α → Fin q => hammingDist x w = d).card =
      shellSize q (Fintype.card α) d := by
  classical
  have hmaps : ∀ w ∈ (Finset.univ.filter fun w : α → Fin q => hammingDist x w = d),
      (Finset.univ.filter fun k : α => x k ≠ w k) ∈
        (Finset.univ : Finset α).powersetCard d := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    simpa [hammingDist] using hw.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ T ∈ (Finset.univ : Finset α).powersetCard d,
      ((Finset.univ.filter fun w : α → Fin q => hammingDist x w = d).filter
        fun w => Finset.univ.filter (fun k : α => x k ≠ w k) = T).card = (q - 1) ^ d := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hfilt : ((Finset.univ.filter fun w : α → Fin q => hammingDist x w = d).filter
        fun w => Finset.univ.filter (fun k : α => x k ≠ w k) = T) =
        (Finset.univ.filter fun w : α → Fin q =>
          Finset.univ.filter (fun k : α => x k ≠ w k) = T) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hEq
      simpa [hammingDist, hEq] using hT.2
    rw [hfilt, card_fiber_diff, hT.2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, smul_eq_mul, shellSize]

private lemma card_ball_type {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℕ) (x : α → Fin q) (r : ℕ) :
    (Finset.univ.filter fun w : α → Fin q => hammingDist x w ≤ r).card =
      ballVolume q (Fintype.card α) r := by
  classical
  have hmaps : ∀ w ∈ (Finset.univ.filter fun w : α → Fin q => hammingDist x w ≤ r),
      hammingDist x w ∈ Finset.range (min (Fintype.card α) r + 1) := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
    exact ⟨hammingDist_le_card_fintype, hw.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, ballVolume]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hd
  have hfilt : ((Finset.univ.filter fun w : α → Fin q => hammingDist x w ≤ r).filter
      fun w => hammingDist x w = d) =
      (Finset.univ.filter fun w : α → Fin q => hammingDist x w = d) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hEq
    omega
  rw [hfilt, card_shell_type]

private lemma card_shell_word (q length d : ℕ) (x : Word q length) :
    (Finset.univ.filter fun w : Word q length => hammingDist x w = d).card =
      shellSize q length d := by
  simpa using card_shell_type q x d

private lemma card_ball_word (q length radius : ℕ) (x : Word q length) :
    (Finset.univ.filter fun w : Word q length => hammingDist x w ≤ radius).card =
      ballVolume q length radius := by
  simpa using card_ball_type q x radius

private lemma hammingDist_split {length q : ℕ} (D : Finset (Fin length))
    (x w : Word q length) :
    hammingDist x w =
      (D.filter fun k => x k ≠ w k).card +
      hammingDist (fun k : {k : Fin length // k ∈ Dᶜ} => x k.1)
                  (fun k : {k : Fin length // k ∈ Dᶜ} => w k.1) := by
  classical
  have h1 : (Finset.univ.filter fun k : Fin length => x k ≠ w k) =
      (D.filter fun k => x k ≠ w k) ∪ (Dᶜ.filter fun k => x k ≠ w k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_compl]
    tauto
  have hdisj : Disjoint (D.filter fun k => x k ≠ w k) (Dᶜ.filter fun k => x k ≠ w k) :=
    Finset.disjoint_filter_filter disjoint_compl_right
  have h2 : (Dᶜ.filter fun k => x k ≠ w k).card =
      hammingDist (fun k : {k : Fin length // k ∈ Dᶜ} => x k.1)
                  (fun k : {k : Fin length // k ∈ Dᶜ} => w k.1) := by
    unfold hammingDist
    refine Finset.card_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).1⟩) ?_ ?_ ?_
    · intro k hk
      simp [(Finset.mem_filter.mp hk).2]
    · intro k₁ _ k₂ _ h
      exact congrArg Subtype.val h
    · intro k hk
      refine ⟨k.1, Finset.mem_filter.mpr ⟨k.2, (Finset.mem_filter.mp hk).2⟩, rfl⟩
  conv_lhs => unfold hammingDist
  rw [h1, Finset.card_union_of_disjoint hdisj, h2]

private lemma card_inter_pair_fixed {q length radius : ℕ}
    (x y : Word q length) (D A B : Finset (Fin length))
    (hD_eq : Finset.univ.filter (fun k : Fin length => x k ≠ y k) = D)
    (hA : A ⊆ D) (hB : B ⊆ D \ A) :
    (Finset.univ.filter fun w : Word q length =>
      hammingDist x w ≤ radius ∧ hammingDist y w ≤ radius ∧
      D.filter (fun k => w k = x k) = A ∧
      (D \ A).filter (fun k => w k = y k) = B).card =
      if D.card - min A.card B.card ≤ radius then
        (q - 2) ^ (D.card - A.card - B.card) *
          ballVolume q (length - D.card) (radius - (D.card - min A.card B.card))
      else 0 := by
  classical
  have hmemD : ∀ k ∈ D, x k ≠ y k := by
    intro k hk
    rw [← hD_eq, Finset.mem_filter] at hk
    exact hk.2
  have hnotD : ∀ k ∈ Dᶜ, x k = y k := by
    intro k hk
    rw [Finset.mem_compl, ← hD_eq, Finset.mem_filter] at hk
    push_neg at hk
    exact hk (Finset.mem_univ k)
  have hB_sub_D : B ⊆ D := hB.trans Finset.sdiff_subset
  have hdisjAB : Disjoint A B :=
    Finset.disjoint_of_subset_right hB disjoint_sdiff_self_right
  have hA_le : A.card ≤ D.card := Finset.card_le_card hA
  have hB_le : B.card ≤ D.card := Finset.card_le_card hB_sub_D
  have hcond_iff : ∀ w : Word q length,
      (D.filter (fun k => w k = x k) = A ∧ (D \ A).filter (fun k => w k = y k) = B) →
      ((hammingDist x w ≤ radius ∧ hammingDist y w ≤ radius) ↔
        D.card - min A.card B.card ≤ radius ∧
        hammingDist (fun k : {k : Fin length // k ∈ Dᶜ} => x k.1)
                    (fun k : {k : Fin length // k ∈ Dᶜ} => w k.1) ≤
          radius - (D.card - min A.card B.card)) := by
    intro w ⟨hwA, hwB⟩
    have hDx : (D.filter fun k => x k ≠ w k).card = D.card - A.card := by
      have hpart : (D.filter fun k => x k ≠ w k) = D \ A := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_sdiff, ← hwA]
        constructor
        · rintro ⟨hk, hne⟩; exact ⟨hk, fun h => hne h.2.symm⟩
        · rintro ⟨hk, hnot⟩; exact ⟨hk, fun h => hnot ⟨hk, h.symm⟩⟩
      rw [hpart, Finset.card_sdiff_of_subset hA]
    have hDy : (D.filter fun k => y k ≠ w k).card = D.card - B.card := by
      have hpart : (D.filter fun k => y k ≠ w k) = D \ B := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_sdiff, ← hwB]
        constructor
        · rintro ⟨hk, hne⟩; exact ⟨hk, fun h => hne h.2.symm⟩
        · rintro ⟨hk, hnot⟩
          refine ⟨hk, fun h => ?_⟩
          by_cases hkA : k ∈ A
          · rw [← hwA, Finset.mem_filter] at hkA
            exact hmemD k hk (hkA.2.symm.trans h.symm)
          · exact hnot ⟨⟨hk, hkA⟩, h.symm⟩
      rw [hpart, Finset.card_sdiff_of_subset hB_sub_D]
    have hDc_eq :
        hammingDist (fun k : {k : Fin length // k ∈ Dᶜ} => y k.1)
                    (fun k : {k : Fin length // k ∈ Dᶜ} => w k.1) =
        hammingDist (fun k : {k : Fin length // k ∈ Dᶜ} => x k.1)
                    (fun k : {k : Fin length // k ∈ Dᶜ} => w k.1) := by
      congr 1
      funext k
      exact (hnotD k.1 k.2).symm
    rw [hammingDist_split D x w, hammingDist_split D y w, hDx, hDy, hDc_eq]
    omega
  split_ifs with hrad
  · let P : {k : Fin length // k ∈ D} → Fin q → Prop := fun k z =>
      if k.1 ∈ A then z = x k.1
      else if k.1 ∈ B then z = y k.1
      else z ≠ x k.1 ∧ z ≠ y k.1
    have hP_iff : ∀ w : Word q length,
        (D.filter (fun k => w k = x k) = A ∧ (D \ A).filter (fun k => w k = y k) = B) ↔
        ∀ k : {k : Fin length // k ∈ D}, P k (w k.1) := by
      intro w
      constructor
      · rintro ⟨hwA, hwB⟩ ⟨k, hk⟩
        dsimp only [P]
        by_cases hkA : k ∈ A
        · simp only [hkA, ↓reduceIte]
          rw [← hwA, Finset.mem_filter] at hkA
          exact hkA.2
        · simp only [hkA, ↓reduceIte]
          by_cases hkB : k ∈ B
          · simp only [hkB, ↓reduceIte]
            rw [← hwB, Finset.mem_filter] at hkB
            exact hkB.2
          · simp only [hkB, ↓reduceIte]
            refine ⟨?_, ?_⟩
            · intro hEq
              have : k ∈ D.filter (fun k => w k = x k) := Finset.mem_filter.mpr ⟨hk, hEq⟩
              rw [hwA] at this
              exact hkA this
            · intro hEq
              have : k ∈ (D \ A).filter (fun k => w k = y k) :=
                Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hk, hkA⟩, hEq⟩
              rw [hwB] at this
              exact hkB this
      · intro hP
        constructor
        · ext k
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hk, hEq⟩
            have hPk := hP ⟨k, hk⟩
            dsimp only [P] at hPk
            by_cases hkA : k ∈ A
            · exact hkA
            · simp only [hkA, ↓reduceIte] at hPk
              by_cases hkB : k ∈ B
              · simp only [hkB, ↓reduceIte] at hPk
                exact absurd (hEq.symm.trans hPk) (hmemD k hk)
              · simp only [hkB, ↓reduceIte] at hPk
                exact absurd hEq hPk.1
          · intro hkA
            have hk := hA hkA
            have hPk := hP ⟨k, hk⟩
            dsimp only [P] at hPk
            simp only [hkA, ↓reduceIte] at hPk
            exact ⟨hk, hPk⟩
        · ext k
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hk, hkA⟩, hEq⟩
            have hPk := hP ⟨k, hk⟩
            dsimp only [P] at hPk
            simp only [hkA, ↓reduceIte] at hPk
            by_cases hkB : k ∈ B
            · exact hkB
            · simp only [hkB, ↓reduceIte] at hPk
              exact absurd hEq hPk.2
          · intro hkB
            have hkDA := hB hkB
            rw [Finset.mem_sdiff] at hkDA
            have hPk := hP ⟨k, hkDA.1⟩
            dsimp only [P] at hPk
            simp only [hkDA.2, ↓reduceIte, hkB] at hPk
            exact ⟨hkDA, hPk⟩
    let r' := radius - (D.card - min A.card B.card)
    let S₁ := Finset.univ.filter fun f : {k : Fin length // k ∈ D} → Fin q =>
      ∀ k, P k (f k)
    let S₂ := Finset.univ.filter fun g : {k : Fin length // k ∈ Dᶜ} → Fin q =>
      hammingDist (fun k : {k : Fin length // k ∈ Dᶜ} => x k.1) g ≤ r'
    have hbij : (Finset.univ.filter fun w : Word q length =>
        hammingDist x w ≤ radius ∧ hammingDist y w ≤ radius ∧
        D.filter (fun k => w k = x k) = A ∧
        (D \ A).filter (fun k => w k = y k) = B).card = S₁.card * S₂.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij
        (fun w _ => ((fun k : {k : Fin length // k ∈ D} => w k.1),
                     (fun k : {k : Fin length // k ∈ Dᶜ} => w k.1)))
        ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨hxw, hyw, hwA, hwB⟩ := hw.2
        have hcond := (hcond_iff w ⟨hwA, hwB⟩).mp ⟨hxw, hyw⟩
        have hPw := (hP_iff w).mp ⟨hwA, hwB⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPw⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2⟩⟩
      · intro w₁ _ w₂ _ hEq
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        funext k
        by_cases hk : k ∈ D
        · exact congrFun h1 ⟨k, hk⟩
        · exact congrFun h2 ⟨k, Finset.mem_compl.mpr hk⟩
      · rintro ⟨f, g⟩ hfg
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hfg
        let w : Word q length := fun k =>
          if hk : k ∈ D then f ⟨k, hk⟩ else g ⟨k, Finset.mem_compl.mpr hk⟩
        have hw1 : (fun k : {k : Fin length // k ∈ D} => w k.1) = f := by
          funext ⟨k, hk⟩; simp [w, hk]
        have hw2 : (fun k : {k : Fin length // k ∈ Dᶜ} => w k.1) = g := by
          funext ⟨k, hk⟩; simp [w, Finset.mem_compl.mp hk]
        refine ⟨w, ?_, Prod.ext hw1 hw2⟩
        rw [Finset.mem_filter]
        have hAB : D.filter (fun k => w k = x k) = A ∧
            (D \ A).filter (fun k => w k = y k) = B := by
          rw [hP_iff]
          intro k
          have hwk : w k.1 = f k := congrFun hw1 k
          rw [hwk]
          exact hfg.1.2 k
        have hdist : hammingDist x w ≤ radius ∧ hammingDist y w ≤ radius := by
          rw [hcond_iff w hAB]
          exact ⟨hrad, by simpa [hw2] using hfg.2.2⟩
        exact ⟨Finset.mem_univ _, hdist.1, hdist.2, hAB.1, hAB.2⟩
    rw [hbij]
    have hS₁ : S₁.card = (q - 2) ^ (D.card - A.card - B.card) := by
      rw [← Fintype.card_subtype]
      let e : {f : {k : Fin length // k ∈ D} → Fin q // ∀ k, P k (f k)} ≃
          ((k : {k : Fin length // k ∈ D}) → {z : Fin q // P k z}) :=
        { toFun := fun f k => ⟨f.1 k, f.2 k⟩
          invFun := fun g => ⟨fun k => (g k).1, fun k => (g k).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_pi]
      have hterm : ∀ k : {k : Fin length // k ∈ D},
          Fintype.card {z : Fin q // P k z} =
            if k.1 ∈ D \ (A ∪ B) then q - 2 else 1 := by
        intro ⟨k, hk⟩
        dsimp only [P]
        by_cases hkA : k ∈ A
        · have hnot : k ∉ D \ (A ∪ B) := by simp [hkA]
          simp only [hkA, ↓reduceIte, hnot, Fintype.card_unique]
        · by_cases hkB : k ∈ B
          · have hnot : k ∉ D \ (A ∪ B) := by simp [hkB]
            simp only [hkA, hkB, ↓reduceIte, hnot, Fintype.card_unique]
          · have hmem : k ∈ D \ (A ∪ B) := by simp [hk, hkA, hkB]
            simp only [hkA, hkB, ↓reduceIte, hmem]
            exact card_ne_two_fin q (hmemD k hk)
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      have hcard_filt :
          (Finset.univ.filter fun k : {k : Fin length // k ∈ D} => k.1 ∈ D \ (A ∪ B)).card =
          (D \ (A ∪ B)).card := by
        refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
        · intro k hk; exact (Finset.mem_filter.mp hk).2
        · intro k₁ _ k₂ _ h; exact Subtype.ext h
        · intro k hk
          exact ⟨⟨k, (Finset.mem_sdiff.mp hk).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      rw [hcard_filt, Finset.card_sdiff_of_subset (Finset.union_subset hA hB_sub_D),
        Finset.card_union_of_disjoint hdisjAB]
      omega
    have hS₂ : S₂.card = ballVolume q (length - D.card) r' := by
      have hcard_Dc : Fintype.card {k : Fin length // k ∈ Dᶜ} = length - D.card := by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
      simpa [S₂, hcard_Dc] using
        card_ball_type q (fun k : {k : Fin length // k ∈ Dᶜ} => x k.1) r'
    rw [hS₁, hS₂]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ ⟨hxw, hyw, hwA, hwB⟩
    exact hrad ((hcond_iff w ⟨hwA, hwB⟩).mp ⟨hxw, hyw⟩).1

private lemma card_inter_balls {q length radius d : ℕ}
    (x y : Word q length) (hd : hammingDist x y = d) :
    (Finset.univ.filter fun w : Word q length =>
      hammingDist x w ≤ radius ∧ hammingDist y w ≤ radius).card =
      intersectionVolume q length radius d := by
  classical
  let D : Finset (Fin length) := Finset.univ.filter (fun k => x k ≠ y k)
  have hD_card : D.card = d := by simpa [D, hammingDist] using hd
  let W := Finset.univ.filter fun w : Word q length =>
    hammingDist x w ≤ radius ∧ hammingDist y w ≤ radius
  let f : Word q length → Finset (Fin length) × Finset (Fin length) := fun w =>
    (D.filter (fun k => w k = x k),
     (D \ (D.filter (fun k => w k = x k))).filter (fun k => w k = y k))
  let T : Finset (Finset (Fin length) × Finset (Fin length)) :=
    D.powerset.biUnion fun A => (D \ A).powerset.image fun B => (A, B)
  have hmaps : ∀ w ∈ W, f w ∈ T := by
    intro w _
    simp only [T, f, Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_image]
    exact ⟨D.filter (fun k => w k = x k), Finset.filter_subset _ _,
      (D \ (D.filter (fun k => w k = x k))).filter (fun k => w k = y k),
      Finset.filter_subset _ _, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hT_sum : ∀ g : Finset (Fin length) × Finset (Fin length) → ℕ,
      ∑ p ∈ T, g p =
        ∑ A ∈ D.powerset, ∑ B ∈ (D \ A).powerset, g (A, B) := by
    intro g
    dsimp only [T]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_image]
      intro B₁ _ B₂ _ h
      exact (Prod.mk.inj h).2
    · intro A₁ _ A₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨B₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨B₂, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  rw [hT_sum]
  have hfib : ∀ A ∈ D.powerset, ∀ B ∈ (D \ A).powerset,
      (W.filter fun w => f w = (A, B)).card =
        if d - min A.card B.card ≤ radius then
          (q - 2) ^ (d - A.card - B.card) *
            ballVolume q (length - d) (radius - (d - min A.card B.card))
        else 0 := by
    intro A hA B hB
    rw [Finset.mem_powerset] at hA hB
    have hfilt : (W.filter fun w => f w = (A, B)) =
        (Finset.univ.filter fun w : Word q length =>
          hammingDist x w ≤ radius ∧ hammingDist y w ≤ radius ∧
          D.filter (fun k => w k = x k) = A ∧
          (D \ A).filter (fun k => w k = y k) = B) := by
      ext w
      simp only [W, f, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; subst h3; exact ⟨h1, h2, rfl, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩; subst h3; exact ⟨⟨h1, h2⟩, rfl, h4⟩
    rw [hfilt, card_inter_pair_fixed x y D A B rfl hA hB, hD_card]
  have hpow_sum : ∀ (S : Finset (Fin length)) (h : Finset (Fin length) → ℕ),
      ∑ A ∈ S.powerset, h A =
        ∑ i ∈ Finset.range (S.card + 1), ∑ A ∈ S.powersetCard i, h A := by
    intro S h
    have hcard_maps : ∀ A ∈ S.powerset, A.card ∈ Finset.range (S.card + 1) := by
      intro A hA
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Finset.card_le_card (Finset.mem_powerset.mp hA)
    rw [← Finset.sum_fiberwise_of_maps_to hcard_maps]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext A
    simp [Finset.mem_powersetCard]
  rw [Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => hfib A hA B hB]
  rw [hpow_sum D]
  rw [hD_card]
  unfold intersectionVolume
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ A ∈ D.powersetCard i,
      (∑ B ∈ (D \ A).powerset,
        if d - min A.card B.card ≤ radius then
          (q - 2) ^ (d - A.card - B.card) *
            ballVolume q (length - d) (radius - (d - min A.card B.card))
        else 0) =
      ∑ j ∈ Finset.range (d - i + 1),
        if d - min i j ≤ radius then
          (d - i).choose j * (q - 2) ^ (d - i - j) *
            ballVolume q (length - d) (radius - (d - min i j))
        else 0 := by
    intro A hA
    rw [Finset.mem_powersetCard] at hA
    rw [hpow_sum (D \ A)]
    have hDA_card : (D \ A).card = d - i := by
      rw [Finset.card_sdiff_of_subset hA.1, hD_card, hA.2]
    rw [hDA_card]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hB_const : ∀ B ∈ (D \ A).powersetCard j,
        (if d - min A.card B.card ≤ radius then
          (q - 2) ^ (d - A.card - B.card) *
            ballVolume q (length - d) (radius - (d - min A.card B.card))
        else 0) =
        (if d - min i j ≤ radius then
          (q - 2) ^ (d - i - j) *
            ballVolume q (length - d) (radius - (d - min i j))
        else 0) := by
      intro B hB
      rw [Finset.mem_powersetCard] at hB
      rw [hA.2, hB.2]
    rw [Finset.sum_congr rfl hB_const, Finset.sum_const, Finset.card_powersetCard,
      hDA_card, smul_eq_mul]
    split_ifs
    · ring
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
    hD_card, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · ring
  · simp

private lemma card_miss_word (q length radius draws : ℕ) (w : Word q length) :
    (Finset.univ.filter fun c : Sample q length draws =>
      ∀ i : Fin draws, ¬ hammingDist (c i) w ≤ radius).card =
      (q ^ length - ballVolume q length radius) ^ draws := by
  classical
  let A : Finset (Word q length) :=
    Finset.univ.filter fun u => ¬ hammingDist u w ≤ radius
  have hA : A.card = q ^ length - ballVolume q length radius := by
    have hsym : (Finset.univ.filter fun u : Word q length => hammingDist u w ≤ radius) =
        (Finset.univ.filter fun u : Word q length => hammingDist w u ≤ radius) := by
      ext u; simp [hammingDist_comm]
    have hcompl : A = Finset.univ \ (Finset.univ.filter fun u : Word q length =>
        hammingDist u w ≤ radius) := by
      ext u; simp [A]
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), hsym,
      card_ball_word, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have heq : (Finset.univ.filter fun c : Sample q length draws =>
      ∀ i : Fin draws, ¬ hammingDist (c i) w ≤ radius) =
      Fintype.piFinset (fun _ : Fin draws => A) := by
    ext c; simp [A]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hA]

private lemma card_miss_pair (q length radius draws d : ℕ)
    (w₁ w₂ : Word q length) (hd : hammingDist w₁ w₂ = d) :
    ((Finset.univ.filter fun c : Sample q length draws =>
      (∀ i : Fin draws, ¬ hammingDist (c i) w₁ ≤ radius) ∧
      (∀ i : Fin draws, ¬ hammingDist (c i) w₂ ≤ radius)).card : ℚ) =
      (((q ^ length : ℕ) : ℚ) -
        (2 * ((ballVolume q length radius : ℕ) : ℚ) -
          (intersectionVolume q length radius d : ℚ))) ^ draws := by
  classical
  let B₁ : Finset (Word q length) :=
    Finset.univ.filter fun u => hammingDist w₁ u ≤ radius
  let B₂ : Finset (Word q length) :=
    Finset.univ.filter fun u => hammingDist w₂ u ≤ radius
  let A : Finset (Word q length) := Finset.univ \ (B₁ ∪ B₂)
  have hheq : (Finset.univ.filter fun c : Sample q length draws =>
      (∀ i : Fin draws, ¬ hammingDist (c i) w₁ ≤ radius) ∧
      (∀ i : Fin draws, ¬ hammingDist (c i) w₂ ≤ radius)) =
      Fintype.piFinset (fun _ : Fin draws => A) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      A, B₁, B₂, Finset.mem_sdiff, Finset.mem_union, not_or, hammingDist_comm]
    exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [hheq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  have hB₁ : B₁.card = ballVolume q length radius := card_ball_word q length radius w₁
  have hB₂ : B₂.card = ballVolume q length radius := card_ball_word q length radius w₂
  have hInter : (B₁ ∩ B₂).card = intersectionVolume q length radius d := by
    have hEq : B₁ ∩ B₂ = Finset.univ.filter (fun u : Word q length =>
        hammingDist w₁ u ≤ radius ∧ hammingDist w₂ u ≤ radius) := by
      ext u; simp [B₁, B₂]
    rw [hEq, card_inter_balls w₁ w₂ hd]
  have hU : (B₁ ∪ B₂).card + (B₁ ∩ B₂).card = B₁.card + B₂.card :=
    Finset.card_union_add_card_inter B₁ B₂
  have hU_le : (B₁ ∪ B₂).card ≤ q ^ length := by
    have hcard_univ : (Finset.univ : Finset (Word q length)).card = q ^ length := by
      simp
    rw [← hcard_univ]
    exact Finset.card_le_univ _
  have hA : A.card = q ^ length - (B₁ ∪ B₂).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    simp
  rw [hA]
  have hU_q : ((B₁ ∪ B₂).card : ℚ) =
      2 * ((ballVolume q length radius : ℕ) : ℚ) - (intersectionVolume q length radius d : ℚ) := by
    have hq : ((B₁ ∪ B₂).card : ℚ) + ((B₁ ∩ B₂).card : ℚ) = (B₁.card : ℚ) + (B₂.card : ℚ) := by
      exact_mod_cast hU
    rw [hB₁, hB₂, hInter] at hq
    linarith
  have hsub_q : ((q ^ length - (B₁ ∪ B₂).card : ℕ) : ℚ) =
      ((q ^ length : ℕ) : ℚ) - ((B₁ ∪ B₂).card : ℚ) :=
    Nat.cast_sub hU_le
  rw [hsub_q, hU_q]
  push_cast
  rfl

private lemma ballVolume_le_pow (q length radius : ℕ) (hq : 0 < q) :
    ballVolume q length radius ≤ q ^ length := by
  let x : Word q length := fun _ => ⟨0, hq⟩
  rw [← card_ball_word q length radius x]
  have hcard : (Finset.univ : Finset (Word q length)).card = q ^ length := by simp
  rw [← hcard]
  exact Finset.card_le_univ _

private lemma card_sample_eq (q length draws : ℕ) :
    (Fintype.card (Sample q length draws) : ℚ) = ((q ^ length : ℕ) : ℚ) ^ draws := by
  have h : Fintype.card (Sample q length draws) = (q ^ length) ^ draws := by
    simp [Sample, Word]
  rw [h]
  push_cast
  rfl

end OMA.S_mo_102086.Proof

theorem OMA.solution : type_of% @OMA.S_mo_102086.main := by
  classical
  intro q length radius draws hq
  dsimp only
  set N : ℚ := ((q ^ length : ℕ) : ℚ) with hN_def
  set V : ℚ := ((OMA.S_mo_102086.ballVolume q length radius : ℕ) : ℚ) with hV_def
  set miss : ℚ := 1 - V / N with hmiss_def
  have hN_pos : (0 : ℚ) < N := by
    rw [hN_def]
    exact_mod_cast pow_pos hq length
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hS_card : (Fintype.card (OMA.S_mo_102086.Sample q length draws) : ℚ) = N ^ draws :=
    OMA.S_mo_102086.Proof.card_sample_eq q length draws
  have hS_ne : N ^ draws ≠ 0 := pow_ne_zero draws hN_ne
  let U : OMA.S_mo_102086.Sample q length draws → ℕ := fun c =>
    (Finset.univ.filter fun w : OMA.S_mo_102086.Word q length =>
      ∀ i : Fin draws, ¬ hammingDist (c i) w ≤ radius).card
  have hcov_add_U : ∀ c : OMA.S_mo_102086.Sample q length draws,
      (OMA.S_mo_102086.coveredSize radius c : ℚ) = N - (U c : ℚ) := by
    intro c
    have hdisj : Disjoint
        (Finset.univ.filter fun w : OMA.S_mo_102086.Word q length =>
          ∃ i : Fin draws, hammingDist (c i) w ≤ radius)
        (Finset.univ.filter fun w : OMA.S_mo_102086.Word q length =>
          ∀ i : Fin draws, ¬ hammingDist (c i) w ≤ radius) := by
      rw [Finset.disjoint_filter]
      intro w _ ⟨i, hi⟩ hall
      exact hall i hi
    have hunion :
        (Finset.univ.filter fun w : OMA.S_mo_102086.Word q length =>
          ∃ i : Fin draws, hammingDist (c i) w ≤ radius) ∪
        (Finset.univ.filter fun w : OMA.S_mo_102086.Word q length =>
          ∀ i : Fin draws, ¬ hammingDist (c i) w ≤ radius) = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : ∃ i : Fin draws, hammingDist (c i) w ≤ radius
      · exact Or.inl h
      · push_neg at h; exact Or.inr fun i => not_le.mpr (h i)
    have hsum : OMA.S_mo_102086.coveredSize radius c + U c = q ^ length := by
      dsimp only [OMA.S_mo_102086.coveredSize, U]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      simp [OMA.S_mo_102086.Word]
    have hsum_q : (OMA.S_mo_102086.coveredSize radius c : ℚ) + (U c : ℚ) = N := by
      rw [hN_def]
      exact_mod_cast hsum
    linarith
  have hsum_U : (∑ c : OMA.S_mo_102086.Sample q length draws, (U c : ℚ)) =
      N * (N - V) ^ draws := by
    have h1 : ∀ c : OMA.S_mo_102086.Sample q length draws,
        (U c : ℚ) = ∑ w : OMA.S_mo_102086.Word q length,
          if ∀ i : Fin draws, ¬ hammingDist (c i) w ≤ radius then (1 : ℚ) else 0 := by
      intro c
      simp [U]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ w : OMA.S_mo_102086.Word q length,
        (∑ c : OMA.S_mo_102086.Sample q length draws,
          if ∀ i : Fin draws, ¬ hammingDist (c i) w ≤ radius then (1 : ℚ) else 0) =
        (N - V) ^ draws := by
      intro w
      rw [Finset.sum_boole, OMA.S_mo_102086.Proof.card_miss_word]
      push_cast
      have hle := OMA.S_mo_102086.Proof.ballVolume_le_pow q length radius hq
      have hsub : ((q ^ length - OMA.S_mo_102086.ballVolume q length radius : ℕ) : ℚ) = N - V := by
        rw [hN_def, hV_def]
        exact Nat.cast_sub hle
      rw [hsub]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ]
    have hW_card : (Fintype.card (OMA.S_mo_102086.Word q length) : ℚ) = N := by
      simp [OMA.S_mo_102086.Word, hN_def]
    rw [nsmul_eq_mul, hW_card]
  have havg_U : OMA.S_mo_102086.uniformAverage (fun c => (U c : ℚ)) = N * miss ^ draws := by
    unfold OMA.S_mo_102086.uniformAverage
    rw [hsum_U, hS_card]
    have hmiss_eq : (N - V) / N = miss := by
      rw [hmiss_def]; field_simp [hN_ne]
    rw [mul_div_assoc, ← div_pow, hmiss_eq]
  have hmean : OMA.S_mo_102086.meanCoverage q length radius draws = N * (1 - miss ^ draws) := by
    unfold OMA.S_mo_102086.meanCoverage OMA.S_mo_102086.uniformAverage
    simp_rw [hcov_add_U]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hsum_U, hS_card, sub_div, mul_div_cancel_left₀ _ hS_ne]
    have hmiss_eq : (N - V) / N = miss := by
      rw [hmiss_def]; field_simp [hN_ne]
    rw [mul_div_assoc, ← div_pow, hmiss_eq]
    ring
  refine ⟨hmean, ?_⟩
  unfold OMA.S_mo_102086.varianceCoverage OMA.S_mo_102086.uniformAverage
  have hdiff : ∀ c : OMA.S_mo_102086.Sample q length draws,
      ((OMA.S_mo_102086.coveredSize radius c : ℚ) -
        OMA.S_mo_102086.meanCoverage q length radius draws) ^ 2 =
      ((U c : ℚ) - N * miss ^ draws) ^ 2 := by
    intro c
    rw [hcov_add_U c, hmean]
    ring
  simp_rw [hdiff]
  have hexp : ∀ c : OMA.S_mo_102086.Sample q length draws,
      ((U c : ℚ) - N * miss ^ draws) ^ 2 =
      (U c : ℚ) ^ 2 - 2 * (N * miss ^ draws) * (U c : ℚ) + (N * miss ^ draws) ^ 2 := by
    intro c; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hS_card]
  have hsum_U2 : (∑ c : OMA.S_mo_102086.Sample q length draws, (U c : ℚ) ^ 2) =
      N * (∑ d ∈ Finset.range (length + 1),
        (OMA.S_mo_102086.shellSize q length d : ℚ) *
          (N - (2 * V - (OMA.S_mo_102086.intersectionVolume q length radius d : ℚ))) ^ draws) := by
    have hsq : ∀ c : OMA.S_mo_102086.Sample q length draws,
        (U c : ℚ) ^ 2 =
          ∑ w₁ : OMA.S_mo_102086.Word q length, ∑ w₂ : OMA.S_mo_102086.Word q length,
            if (∀ i : Fin draws, ¬ hammingDist (c i) w₁ ≤ radius) ∧
               (∀ i : Fin draws, ¬ hammingDist (c i) w₂ ≤ radius)
            then (1 : ℚ) else 0 := by
      intro c
      have h1 : (U c : ℚ) = ∑ w : OMA.S_mo_102086.Word q length,
          if ∀ i : Fin draws, ¬ hammingDist (c i) w ≤ radius then (1 : ℚ) else 0 := by
        simp [U]
      rw [sq, h1, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => ?_
      split_ifs <;> simp_all
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hmid : ∀ w₁ : OMA.S_mo_102086.Word q length,
        (∑ c : OMA.S_mo_102086.Sample q length draws,
          ∑ w₂ : OMA.S_mo_102086.Word q length,
            if (∀ i : Fin draws, ¬ hammingDist (c i) w₁ ≤ radius) ∧
               (∀ i : Fin draws, ¬ hammingDist (c i) w₂ ≤ radius)
            then (1 : ℚ) else 0) =
        ∑ d ∈ Finset.range (length + 1),
          (OMA.S_mo_102086.shellSize q length d : ℚ) *
            (N - (2 * V - (OMA.S_mo_102086.intersectionVolume q length radius d : ℚ))) ^ draws := by
      intro w₁
      rw [Finset.sum_comm]
      have hpair : ∀ w₂ : OMA.S_mo_102086.Word q length,
          (∑ c : OMA.S_mo_102086.Sample q length draws,
            if (∀ i : Fin draws, ¬ hammingDist (c i) w₁ ≤ radius) ∧
               (∀ i : Fin draws, ¬ hammingDist (c i) w₂ ≤ radius)
            then (1 : ℚ) else 0) =
          (N - (2 * V -
            (OMA.S_mo_102086.intersectionVolume q length radius (hammingDist w₁ w₂) : ℚ))) ^ draws := by
        intro w₂
        rw [Finset.sum_boole]
        exact OMA.S_mo_102086.Proof.card_miss_pair q length radius draws (hammingDist w₁ w₂) w₁ w₂ rfl
      simp_rw [hpair]
      have hmaps : ∀ w₂ ∈ (Finset.univ : Finset (OMA.S_mo_102086.Word q length)),
          hammingDist w₁ w₂ ∈ Finset.range (length + 1) := by
        intro w₂ _
        rw [Finset.mem_range, Nat.lt_succ_iff]
        simpa using (hammingDist_le_card_fintype (x := w₁) (y := w₂))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hconst : ∀ w₂ ∈ (Finset.univ.filter fun w₂ : OMA.S_mo_102086.Word q length =>
            hammingDist w₁ w₂ = d),
          (N - (2 * V -
            (OMA.S_mo_102086.intersectionVolume q length radius (hammingDist w₁ w₂) : ℚ))) ^ draws =
          (N - (2 * V -
            (OMA.S_mo_102086.intersectionVolume q length radius d : ℚ))) ^ draws := by
        intro w₂ hw₂
        rw [(Finset.mem_filter.mp hw₂).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        OMA.S_mo_102086.Proof.card_shell_word]
    simp_rw [hmid]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hW_card : (Fintype.card (OMA.S_mo_102086.Word q length) : ℚ) = N := by
      simp [OMA.S_mo_102086.Word, hN_def]
    rw [hW_card]
  rw [hsum_U2, hsum_U]
  have hmiss_mul : (N - V) ^ draws / N ^ draws = miss ^ draws := by
    rw [← div_pow, hmiss_def]
    congr 1
    field_simp [hN_ne]
  have hdiv_sum :
      (N * ∑ d ∈ Finset.range (length + 1),
        (OMA.S_mo_102086.shellSize q length d : ℚ) *
          (N - (2 * V - (OMA.S_mo_102086.intersectionVolume q length radius d : ℚ))) ^ draws) /
        N ^ draws =
      N * ∑ d ∈ Finset.range (length + 1),
        (OMA.S_mo_102086.shellSize q length d : ℚ) *
          (1 - (2 * V - (OMA.S_mo_102086.intersectionVolume q length radius d : ℚ)) / N) ^ draws := by
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_div_assoc, ← div_pow]
    congr 2
    field_simp [hN_ne]
  rw [add_div, sub_div, hdiv_sum, mul_div_cancel_left₀ _ hS_ne]
  have hmid2 :
      2 * (N * miss ^ draws) * (N * (N - V) ^ draws) / N ^ draws =
        2 * N ^ 2 * miss ^ (2 * draws) := by
    calc 2 * (N * miss ^ draws) * (N * (N - V) ^ draws) / N ^ draws
        = 2 * N ^ 2 * miss ^ draws * ((N - V) ^ draws / N ^ draws) := by ring
      _ = 2 * N ^ 2 * miss ^ draws * miss ^ draws := by rw [hmiss_mul]
      _ = 2 * N ^ 2 * miss ^ (2 * draws) := by
          rw [show 2 * draws = draws + draws by omega, pow_add]; ring
  rw [hmid2]
  have hsq_miss : (N * miss ^ draws) ^ 2 = N ^ 2 * miss ^ (2 * draws) := by
    rw [mul_pow, ← pow_mul, mul_comm draws 2]
  rw [hsq_miss]
  ring
