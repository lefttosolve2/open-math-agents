import OMAReductions.R_oeis_a261280_R2

namespace OMA.P_oeis_a261280_R2_H1

open scoped Classical
open Finset

private lemma finpartition_parts_card_le {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) : P.parts.card ≤ s.card := by
  have hbi : P.parts.biUnion id = s := by
    rw [← Finset.sup_eq_biUnion]
    exact P.sup_parts
  have hsum : s.card = ∑ A ∈ P.parts, A.card := by
    calc s.card = (P.parts.biUnion id).card := by rw [hbi]
      _ = ∑ A ∈ P.parts, A.card := Finset.card_biUnion P.supIndep.pairwiseDisjoint
  rw [hsum]
  calc P.parts.card = ∑ _A ∈ P.parts, 1 := by simp
    _ ≤ ∑ A ∈ P.parts, A.card := Finset.sum_le_sum fun A hA =>
        Finset.one_le_card.mpr (P.nonempty_of_mem_parts hA)

private lemma card_finpartition_eq_stirlingSecond {α : Type*} [DecidableEq α] :
    ∀ (s : Finset α) (k : ℕ),
      Nat.card {P : Finpartition s // P.parts.card = k} = Nat.stirlingSecond s.card k := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hempty_uniq : ∀ P : Finpartition (∅ : Finset α), P = ⊥ := by
      intro P
      ext B
      simp only [Finpartition.parts_bot, Finset.map_empty, Finset.notMem_empty, iff_false]
      intro hB
      have hBe : B = ∅ := Finset.subset_empty.mp (P.le hB)
      rw [hBe] at hB
      exact P.bot_notMem hB
    intro k
    rw [Finset.card_empty]
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_zero]
      haveI : Unique {P : Finpartition (∅ : Finset α) // P.parts.card = 0} :=
        { default := ⟨⊥, by simp⟩
          uniq := fun ⟨P, _⟩ => by ext1; exact hempty_uniq P }
      exact Nat.card_unique
    | succ k =>
      rw [Nat.stirlingSecond_zero_succ]
      haveI : IsEmpty {P : Finpartition (∅ : Finset α) // P.parts.card = k + 1} :=
        ⟨fun ⟨P, hP⟩ => by
          rw [hempty_uniq P] at hP
          simp at hP⟩
      simp
  | insert a s ha ih =>
    intro k
    rw [Finset.card_insert_of_notMem ha]
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero]
      haveI : IsEmpty {P : Finpartition (insert a s) // P.parts.card = 0} :=
        ⟨fun ⟨P, hP⟩ => by
          have hempty : P.parts = ∅ := Finset.card_eq_zero.mp hP
          have hsup := P.sup_parts
          rw [hempty, Finset.sup_empty] at hsup
          exact Finset.insert_ne_empty a s hsup.symm⟩
      simp
    | succ k =>
      rw [Nat.stirlingSecond_succ_succ]
      let S := {P : Finpartition (insert a s) // P.parts.card = k + 1}
      let S1 := {P : S // ({a} : Finset α) ∈ P.1.parts}
      let S2 := {P : S // ({a} : Finset α) ∉ P.1.parts}
      have hsplit : Nat.card S = Nat.card S2 + Nat.card S1 := by
        have h1 := Nat.card_congr (Equiv.sumCompl (fun P : S => ({a} : Finset α) ∈ P.1.parts))
        rw [Nat.card_sum, add_comm] at h1
        exact h1.symm
      -- Bijection S1 ≃ {Q : Finpartition s // Q.parts.card = k}
      have hS1 : Nat.card S1 = Nat.stirlingSecond s.card k := by
        rw [← ih k]
        refine Nat.card_congr
          { toFun := fun ⟨⟨P, hP⟩, hmem⟩ =>
              ⟨{ parts := P.parts.erase {a}
                 supIndep := P.supIndep.subset (Finset.erase_subset _ _)
                 sup_parts := by
                   ext x
                   simp only [Finset.mem_sup, Finset.mem_erase, id_eq]
                   constructor
                   · rintro ⟨B, ⟨hBne, hBP⟩, hxB⟩
                     have hxins : x ∈ insert a s := P.le hBP hxB
                     rcases Finset.mem_insert.mp hxins with rfl | hxs
                     · have hdisj := P.supIndep.pairwiseDisjoint hBP hmem hBne
                       exact absurd hxB (Finset.disjoint_right.mp hdisj (Finset.mem_singleton_self x))
                     · exact hxs
                   · intro hxs
                     obtain ⟨B, hBP, hxB⟩ := P.exists_mem (Finset.mem_insert_of_mem hxs)
                     refine ⟨B, ⟨?_, hBP⟩, hxB⟩
                     intro hBa
                     rw [hBa, Finset.mem_singleton] at hxB
                     exact ha (hxB ▸ hxs)
                 bot_notMem := fun h => P.bot_notMem (Finset.mem_of_mem_erase h) },
               by rw [Finset.card_erase_of_mem hmem, hP]; omega⟩
            invFun := fun ⟨Q, hQ⟩ =>
              ⟨⟨{ parts := insert {a} Q.parts
                  supIndep := by
                    rw [Finset.supIndep_iff_pairwiseDisjoint]
                    intro A hA B hB hne
                    simp only [Finset.mem_coe, Finset.mem_insert] at hA hB
                    rcases hA with rfl | hA <;> rcases hB with rfl | hB
                    · exact absurd rfl hne
                    · dsimp [Function.onFun]; rw [Finset.disjoint_singleton_left]
                      exact fun h => ha (Q.le hB h)
                    · dsimp [Function.onFun]; rw [Finset.disjoint_singleton_right]
                      exact fun h => ha (Q.le hA h)
                    · exact Q.supIndep.pairwiseDisjoint hA hB hne
                  sup_parts := by
                    rw [Finset.sup_insert, Q.sup_parts]
                    ext x; simp
                  bot_notMem := by
                    simp only [Finset.mem_insert, Finset.bot_eq_empty, not_or]
                    exact ⟨(Finset.singleton_ne_empty a).symm, Q.bot_notMem⟩ },
                by
                  have hnot : ({a} : Finset α) ∉ Q.parts := fun h =>
                    ha (Q.le h (Finset.mem_singleton_self a))
                  rw [Finset.card_insert_of_notMem hnot, hQ]⟩,
               Finset.mem_insert_self _ _⟩
            left_inv := fun ⟨⟨P, _⟩, hmem⟩ => by
              ext1; ext1; ext B
              simp [Finset.insert_erase hmem]
            right_inv := fun ⟨Q, _⟩ => by
              ext1; ext B
              have hnot : ({a} : Finset α) ∉ Q.parts := fun h =>
                ha (Q.le h (Finset.mem_singleton_self a))
              simp [Finset.erase_insert hnot] }
      -- Bijection S2 ≃ (Q : {Q : Finpartition s // Q.parts.card = k + 1}) × Q.1.parts
      have hS2 : Nat.card S2 = (k + 1) * Nat.stirlingSecond s.card (k + 1) := by
        let T := Σ Q : {Q : Finpartition s // Q.parts.card = k + 1}, {B : Finset α // B ∈ Q.1.parts}
        have hTcard : Nat.card T = (k + 1) * Nat.stirlingSecond s.card (k + 1) := by
          rw [← ih (k + 1)]
          haveI : Fintype {Q : Finpartition s // Q.parts.card = k + 1} := Fintype.ofFinite _
          haveI : ∀ Q : {Q : Finpartition s // Q.parts.card = k + 1},
              Fintype {B : Finset α // B ∈ Q.1.parts} := fun _ => Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
          calc ∑ Q : {Q : Finpartition s // Q.parts.card = k + 1}, Fintype.card {B // B ∈ Q.1.parts}
              = ∑ Q : {Q : Finpartition s // Q.parts.card = k + 1}, Q.1.parts.card :=
                Finset.sum_congr rfl fun Q _ => Fintype.card_coe Q.1.parts
            _ = ∑ Q : {Q : Finpartition s // Q.parts.card = k + 1}, (k + 1) :=
                Finset.sum_congr rfl fun Q _ => Q.2
            _ = (k + 1) * Fintype.card {Q : Finpartition s // Q.parts.card = k + 1} := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        rw [← hTcard]
        refine Nat.card_congr
          { toFun := fun ⟨⟨P, hP⟩, hnot⟩ =>
              let A := P.part a
              have hAP : A ∈ P.parts := P.part_mem.mpr (Finset.mem_insert_self a s)
              have haA : a ∈ A := P.mem_part_self.mpr (Finset.mem_insert_self a s)
              have hAne : A.erase a ≠ ∅ := by
                intro hempty
                apply hnot
                have hAeq : A = {a} := by
                  ext x
                  simp only [Finset.mem_singleton]
                  constructor
                  · intro hx
                    by_contra hxa
                    have : x ∈ A.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
                    rw [hempty] at this; exact Finset.notMem_empty _ this
                  · rintro rfl; exact haA
                rwa [← hAeq]
              have hA_erase_not : A.erase a ∉ P.parts.erase A := by
                intro hmem
                have hBP := Finset.mem_of_mem_erase hmem
                have hne := Finset.ne_of_mem_erase hmem
                have hdisj := P.supIndep.pairwiseDisjoint hBP hAP hne
                obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
                exact Finset.disjoint_left.mp hdisj hx (Finset.mem_of_mem_erase hx)
              ⟨⟨{ parts := insert (A.erase a) (P.parts.erase A)
                  supIndep := by
                    rw [Finset.supIndep_iff_pairwiseDisjoint]
                    intro X hX Y hY hne
                    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hX hY
                    rcases hX with rfl | ⟨hXA, hXP⟩ <;> rcases hY with rfl | ⟨hYA, hYP⟩
                    · exact absurd rfl hne
                    · exact (P.supIndep.pairwiseDisjoint hAP hYP (Ne.symm hYA)).mono_left (Finset.erase_subset a A)
                    · exact (P.supIndep.pairwiseDisjoint hXP hAP hXA).mono_right (Finset.erase_subset a A)
                    · exact P.supIndep.pairwiseDisjoint hXP hYP hne
                  sup_parts := by
                    ext x
                    simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_erase, id_eq]
                    constructor
                    · rintro ⟨B, rfl | ⟨hBA, hBP⟩, hxB⟩
                      · have hxA := Finset.mem_of_mem_erase hxB
                        have hxa := Finset.ne_of_mem_erase hxB
                        rcases Finset.mem_insert.mp (P.le hAP hxA) with rfl | hxs
                        · exact absurd rfl hxa
                        · exact hxs
                      · rcases Finset.mem_insert.mp (P.le hBP hxB) with rfl | hxs
                        · exact absurd haA (Finset.disjoint_left.mp (P.supIndep.pairwiseDisjoint hBP hAP hBA) hxB)
                        · exact hxs
                    · intro hxs
                      obtain ⟨B, hBP, hxB⟩ := P.exists_mem (Finset.mem_insert_of_mem hxs)
                      by_cases hBA : B = A
                      · subst hBA
                        exact ⟨A.erase a, Or.inl rfl, Finset.mem_erase.mpr ⟨fun h => by rw [h] at hxs; exact ha hxs, hxB⟩⟩
                      · exact ⟨B, Or.inr ⟨hBA, hBP⟩, hxB⟩
                  bot_notMem := by
                    simp only [Finset.mem_insert, Finset.mem_erase, Finset.bot_eq_empty, not_or]
                    exact ⟨hAne.symm, fun h => P.bot_notMem h.2⟩ },
                by rw [Finset.card_insert_of_notMem hA_erase_not, Finset.card_erase_of_mem hAP, hP]; omega⟩,
               ⟨A.erase a, Finset.mem_insert_self _ _⟩⟩
            invFun := fun ⟨⟨Q, hQ⟩, ⟨B, hBQ⟩⟩ =>
              have hnotB : insert a B ∉ Q.parts.erase B := fun h =>
                ha (Q.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a B))
              ⟨⟨{ parts := insert (insert a B) (Q.parts.erase B)
                  supIndep := by
                    rw [Finset.supIndep_iff_pairwiseDisjoint]
                    intro X hX Y hY hne
                    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hX hY
                    rcases hX with rfl | ⟨hXB, hXQ⟩ <;> rcases hY with rfl | ⟨hYB, hYQ⟩
                    · exact absurd rfl hne
                    · dsimp [Function.onFun]; rw [Finset.disjoint_insert_left]
                      exact ⟨fun h => ha (Q.le hYQ h), Q.supIndep.pairwiseDisjoint hBQ hYQ (Ne.symm hYB)⟩
                    · dsimp [Function.onFun]; rw [Finset.disjoint_insert_right]
                      exact ⟨fun h => ha (Q.le hXQ h), Q.supIndep.pairwiseDisjoint hXQ hBQ hXB⟩
                    · exact Q.supIndep.pairwiseDisjoint hXQ hYQ hne
                  sup_parts := by
                    ext x
                    simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_erase, id_eq]
                    constructor
                    · rintro ⟨C, rfl | ⟨_, hCQ⟩, hxC⟩
                      · rcases Finset.mem_insert.mp hxC with rfl | hxB
                        · exact Or.inl rfl
                        · exact Or.inr (Q.le hBQ hxB)
                      · exact Or.inr (Q.le hCQ hxC)
                    · rintro (hxa | hxs)
                      · rw [hxa]; exact ⟨insert a B, Or.inl rfl, Finset.mem_insert_self a B⟩
                      · obtain ⟨C, hCQ, hxC⟩ := Q.exists_mem hxs
                        by_cases hCB : C = B
                        · subst hCB; exact ⟨insert a C, Or.inl rfl, Finset.mem_insert_of_mem hxC⟩
                        · exact ⟨C, Or.inr ⟨hCB, hCQ⟩, hxC⟩
                  bot_notMem := by
                    simp only [Finset.mem_insert, Finset.mem_erase, Finset.bot_eq_empty, not_or]
                    exact ⟨(Finset.insert_ne_empty a B).symm, fun h => Q.bot_notMem h.2⟩ },
                by rw [Finset.card_insert_of_notMem hnotB, Finset.card_erase_of_mem hBQ, hQ]; omega⟩,
               by
                 simp only [Finset.mem_insert, Finset.mem_erase, not_or]
                 refine ⟨?_, fun h => ha (Q.le h.2 (Finset.mem_singleton_self a))⟩
                 intro heq
                 obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hBQ
                 have hxmem : x ∈ ({a} : Finset α) := heq ▸ Finset.mem_insert_of_mem hx
                 rw [Finset.mem_singleton] at hxmem
                 exact ha (hxmem ▸ Q.le hBQ hx)⟩
            left_inv := fun ⟨⟨P, _⟩, _⟩ => by
              ext1; ext1; ext C
              have hAP : P.part a ∈ P.parts := P.part_mem.mpr (Finset.mem_insert_self a s)
              have haA : a ∈ P.part a := P.mem_part_self.mpr (Finset.mem_insert_self a s)
              have hins : insert a ((P.part a).erase a) = P.part a := Finset.insert_erase haA
              have hnotA : (P.part a).erase a ∉ P.parts.erase (P.part a) := by
                intro hmem
                have hBP := Finset.mem_of_mem_erase hmem
                have hne := Finset.ne_of_mem_erase hmem
                have hdisj := P.supIndep.pairwiseDisjoint hBP hAP hne
                have hAne : (P.part a).erase a ≠ ∅ := by
                  intro hempty
                  have hAeq : P.part a = {a} := by
                    ext x; simp only [Finset.mem_singleton]
                    constructor
                    · intro hx; by_contra hxa
                      have : x ∈ (P.part a).erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
                      rw [hempty] at this; exact Finset.notMem_empty _ this
                    · rintro rfl; exact haA
                  exact ‹({a} : Finset α) ∉ P.parts› (hAeq ▸ hAP)
                obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
                exact Finset.disjoint_left.mp hdisj hx (Finset.mem_of_mem_erase hx)
              simp only [Finset.mem_insert, Finset.mem_erase, hins, Finset.erase_insert hnotA]
              constructor
              · rintro (rfl | ⟨_, hC⟩)
                · exact hAP
                · exact hC
              · intro hC
                by_cases hCA : C = P.part a
                · exact Or.inl hCA
                · exact Or.inr ⟨hCA, hC⟩
            right_inv := fun ⟨⟨Q, hQ⟩, ⟨B, hBQ⟩⟩ => by
              have hnotB : insert a B ∉ Q.parts.erase B := fun h =>
                ha (Q.le (Finset.mem_of_mem_erase h) (Finset.mem_insert_self a B))
              have hpart_eq : ∀ P : Finpartition (insert a s),
                  P.parts = insert (insert a B) (Q.parts.erase B) → P.part a = insert a B := by
                intro P hPparts
                have hmem : insert a B ∈ P.parts := by rw [hPparts]; exact Finset.mem_insert_self _ _
                exact P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_insert_self a s)) hmem
                  (P.mem_part_self.mpr (Finset.mem_insert_self a s)) (Finset.mem_insert_self a B)
              have haB : a ∉ B := fun h => ha (Q.le hBQ h)
              have herase : (insert a B).erase a = B := Finset.erase_insert haB
              refine Sigma.ext ?_ ?_
              · ext1; ext C
                dsimp only
                rw [hpart_eq _ rfl, herase, Finset.erase_insert hnotB]
                simp only [Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro (rfl | ⟨_, hC⟩); exact hBQ; exact hC
                · intro hC
                  by_cases hCB : C = B
                  · exact Or.inl hCB
                  · exact Or.inr ⟨hCB, hC⟩
              · refine (Subtype.heq_iff_coe_eq fun X => by
                  dsimp only
                  rw [hpart_eq _ rfl, herase, Finset.erase_insert hnotB]
                  simp only [Finset.mem_insert, Finset.mem_erase]
                  constructor
                  · rintro (rfl | ⟨_, hX⟩); exact hBQ; exact hX
                  · intro hX
                    by_cases hXB : X = B
                    · exact Or.inl hXB
                    · exact Or.inr ⟨hXB, hX⟩).mpr ?_
                dsimp only
                rw [hpart_eq _ rfl, herase] }
      exact hsplit.trans (by rw [hS1, hS2])

private lemma card_coarsenings_eq_stirlingSecond {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) (m : ℕ) :
    Nat.card {Q : Finpartition s // P ≤ Q ∧ Q.parts.card = m} =
      Nat.stirlingSecond P.parts.card m := by
  rw [← card_finpartition_eq_stirlingSecond P.parts m]
  refine Nat.card_congr
    { toFun := fun ⟨Q, hPQ, hQm⟩ =>
        have hinj : Set.InjOn (fun C : Finset α => P.parts.filter (fun A => A ⊆ C)) ↑Q.parts := by
          intro C1 h1 C2 h2 heq
          dsimp at heq
          have h1Q : C1 ∈ Q.parts := Finset.mem_coe.mp h1
          have h2Q : C2 ∈ Q.parts := Finset.mem_coe.mp h2
          obtain ⟨x, hx1⟩ := Q.nonempty_of_mem_parts h1Q
          obtain ⟨A, hAP, hxA⟩ := P.exists_mem (Q.le h1Q hx1)
          obtain ⟨C1', hC1'Q, hAC1'⟩ := hPQ hAP
          have hC1'eq : C1' = C1 := Q.eq_of_mem_parts hC1'Q h1Q (hAC1' hxA) hx1
          rw [hC1'eq] at hAC1'
          have hAmem1 : A ∈ P.parts.filter (fun A => A ⊆ C1) := Finset.mem_filter.mpr ⟨hAP, hAC1'⟩
          rw [heq] at hAmem1
          have hAC2 : A ⊆ C2 := (Finset.mem_filter.mp hAmem1).2
          exact Q.eq_of_mem_parts h1Q h2Q hx1 (hAC2 hxA)
        ⟨{ parts := Q.parts.image (fun C => P.parts.filter (fun A => A ⊆ C))
           supIndep := by
             rw [Finset.supIndep_iff_pairwiseDisjoint]
             intro X hX Y hY hne
             obtain ⟨C1, hC1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
             obtain ⟨C2, hC2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
             have hCne : C1 ≠ C2 := fun h => hne (by rw [h])
             dsimp [Function.onFun]
             rw [Finset.disjoint_left]
             intro A hA1 hA2
             have hAP := (Finset.mem_filter.mp hA1).1
             have h1 := (Finset.mem_filter.mp hA1).2
             have h2 := (Finset.mem_filter.mp hA2).2
             obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
             exact Finset.disjoint_left.mp (Q.supIndep.pairwiseDisjoint hC1 hC2 hCne) (h1 hxA) (h2 hxA)
           sup_parts := by
             ext A
             simp only [Finset.mem_sup, Finset.mem_image, id_eq]
             constructor
             · rintro ⟨_, ⟨C, _, rfl⟩, hA⟩
               exact (Finset.mem_filter.mp hA).1
             · intro hAP
               obtain ⟨C, hCQ, hAC⟩ := hPQ hAP
               exact ⟨P.parts.filter (fun A => A ⊆ C), ⟨C, hCQ, rfl⟩, Finset.mem_filter.mpr ⟨hAP, hAC⟩⟩
           bot_notMem := by
             intro hbot
             obtain ⟨C, hCQ, hCe⟩ := Finset.mem_image.mp hbot
             obtain ⟨x, hxC⟩ := Q.nonempty_of_mem_parts hCQ
             obtain ⟨A, hAP, hxA⟩ := P.exists_mem (Q.le hCQ hxC)
             obtain ⟨C', hC'Q, hAC'⟩ := hPQ hAP
             have hC'eq : C' = C := Q.eq_of_mem_parts hC'Q hCQ (hAC' hxA) hxC
             rw [hC'eq] at hAC'
             have hmem : A ∈ P.parts.filter (fun A => A ⊆ C) := Finset.mem_filter.mpr ⟨hAP, hAC'⟩
             rw [hCe] at hmem
             exact Finset.notMem_empty A hmem },
         by rw [Finset.card_image_of_injOn hinj, hQm]⟩
      invFun := fun ⟨R, hRm⟩ =>
        have hinj : Set.InjOn (fun B : Finset (Finset α) => B.biUnion id) ↑R.parts := by
          intro B1 h1 B2 h2 heq
          dsimp at heq
          have h1R : B1 ∈ R.parts := Finset.mem_coe.mp h1
          have h2R : B2 ∈ R.parts := Finset.mem_coe.mp h2
          obtain ⟨A, hAB1⟩ := R.nonempty_of_mem_parts h1R
          have hAP : A ∈ P.parts := R.le h1R hAB1
          obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
          have hx1 : x ∈ B1.biUnion id := Finset.mem_biUnion.mpr ⟨A, hAB1, hxA⟩
          rw [heq] at hx1
          obtain ⟨A', hA'B2, hxA'⟩ := Finset.mem_biUnion.mp hx1
          have hA'P : A' ∈ P.parts := R.le h2R hA'B2
          have hAA' : A = A' := P.eq_of_mem_parts hAP hA'P hxA hxA'
          rw [← hAA'] at hA'B2
          exact R.eq_of_mem_parts h1R h2R hAB1 hA'B2
        ⟨{ parts := R.parts.image (fun B => B.biUnion id)
           supIndep := by
             rw [Finset.supIndep_iff_pairwiseDisjoint]
             intro X hX Y hY hne
             obtain ⟨B1, hB1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
             obtain ⟨B2, hB2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hY)
             have hBne : B1 ≠ B2 := fun h => hne (by rw [h])
             dsimp [Function.onFun]
             rw [Finset.disjoint_left]
             intro x hx1 hx2
             obtain ⟨A1, hA1, hxA1⟩ := Finset.mem_biUnion.mp hx1
             obtain ⟨A2, hA2, hxA2⟩ := Finset.mem_biUnion.mp hx2
             have hAeq : A1 = A2 := P.eq_of_mem_parts (R.le hB1 hA1) (R.le hB2 hA2) hxA1 hxA2
             rw [← hAeq] at hA2
             exact Finset.disjoint_left.mp (R.supIndep.pairwiseDisjoint hB1 hB2 hBne) hA1 hA2
           sup_parts := by
             ext x
             simp only [Finset.mem_sup, Finset.mem_image, id_eq]
             constructor
             · rintro ⟨_, ⟨B, hBR, rfl⟩, hx⟩
               obtain ⟨A, hAB, hxA⟩ := Finset.mem_biUnion.mp hx
               exact P.le (R.le hBR hAB) hxA
             · intro hxs
               obtain ⟨A, hAP, hxA⟩ := P.exists_mem hxs
               obtain ⟨B, hBR, hAB⟩ := R.exists_mem hAP
               exact ⟨B.biUnion id, ⟨B, hBR, rfl⟩, Finset.mem_biUnion.mpr ⟨A, hAB, hxA⟩⟩
           bot_notMem := by
             intro hbot
             obtain ⟨B, hBR, hBe⟩ := Finset.mem_image.mp hbot
             obtain ⟨A, hAB⟩ := R.nonempty_of_mem_parts hBR
             obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts (R.le hBR hAB)
             have hx : x ∈ B.biUnion id := Finset.mem_biUnion.mpr ⟨A, hAB, hxA⟩
             rw [hBe] at hx
             exact Finset.notMem_empty x hx },
         by
           intro A hAP
           obtain ⟨B, hBR, hAB⟩ := R.exists_mem hAP
           exact ⟨B.biUnion id, Finset.mem_image_of_mem _ hBR,
             fun x hx => Finset.mem_biUnion.mpr ⟨A, hAB, hx⟩⟩,
         by rw [Finset.card_image_of_injOn hinj, hRm]⟩
      left_inv := fun ⟨Q, hPQ, _⟩ => by
        ext1; ext C
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨C', hC'Q, rfl⟩, rfl⟩
          have hCeq : (P.parts.filter (fun A => A ⊆ C')).biUnion id = C' := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
            constructor
            · rintro ⟨A, ⟨_, hAC'⟩, hxA⟩; exact hAC' hxA
            · intro hxC'
              obtain ⟨A, hAP, hxA⟩ := P.exists_mem (Q.le hC'Q hxC')
              obtain ⟨C'', hC''Q, hAC''⟩ := hPQ hAP
              have hCeq' : C'' = C' := Q.eq_of_mem_parts hC''Q hC'Q (hAC'' hxA) hxC'
              rw [hCeq'] at hAC''
              exact ⟨A, ⟨hAP, hAC''⟩, hxA⟩
          rwa [hCeq]
        · intro hCQ
          refine ⟨P.parts.filter (fun A => A ⊆ C), ⟨C, hCQ, rfl⟩, ?_⟩
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
          constructor
          · rintro ⟨A, ⟨_, hAC⟩, hxA⟩; exact hAC hxA
          · intro hxC
            obtain ⟨A, hAP, hxA⟩ := P.exists_mem (Q.le hCQ hxC)
            obtain ⟨C'', hC''Q, hAC''⟩ := hPQ hAP
            have hCeq' : C'' = C := Q.eq_of_mem_parts hC''Q hCQ (hAC'' hxA) hxC
            rw [hCeq'] at hAC''
            exact ⟨A, ⟨hAP, hAC''⟩, hxA⟩
      right_inv := fun ⟨R, _⟩ => by
        ext1; ext B
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨B', hB'R, rfl⟩, rfl⟩
          have hBeq : P.parts.filter (fun A => A ⊆ B'.biUnion id) = B' := by
            ext A
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hAP, hAsub⟩
              obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
              obtain ⟨A', hA'B', hxA'⟩ := Finset.mem_biUnion.mp (hAsub hxA)
              have hAA' : A = A' := P.eq_of_mem_parts hAP (R.le hB'R hA'B') hxA hxA'
              rwa [hAA']
            · intro hAB'
              exact ⟨R.le hB'R hAB', fun x hx => Finset.mem_biUnion.mpr ⟨A, hAB', hx⟩⟩
          rwa [hBeq]
        · intro hBR
          refine ⟨B.biUnion id, ⟨B, hBR, rfl⟩, ?_⟩
          ext A
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hAP, hAsub⟩
            obtain ⟨x, hxA⟩ := P.nonempty_of_mem_parts hAP
            obtain ⟨A', hA'B, hxA'⟩ := Finset.mem_biUnion.mp (hAsub hxA)
            have hAA' : A = A' := P.eq_of_mem_parts hAP (R.le hBR hA'B) hxA hxA'
            rwa [hAA']
          · intro hAB
            exact ⟨R.le hBR hAB, fun x hx => Finset.mem_biUnion.mpr ⟨A, hAB, hx⟩⟩ }

private def stirlingMat (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ :=
  Matrix.of fun i j => Nat.stirlingSecond i.val j.val

private lemma card_chains_eq_matrix_pow {n : ℕ} :
    ∀ (k : ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin (n + 2)),
      Nat.card {g : Fin (k + 1) → Finpartition (Finset.univ : Finset (Fin n)) //
        Monotone g ∧ g 0 = P ∧ (g (Fin.last k)).parts.card = j.val} =
      (stirlingMat n ^ k) ⟨P.parts.card, by
        have := finpartition_parts_card_le P; simp at this; omega⟩ j := by
  intro k
  induction k with
  | zero =>
    intro P j
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : (⟨P.parts.card, by
        have := finpartition_parts_card_le P; simp at this; omega⟩ : Fin (n + 2)) = j
    · rw [if_pos hij]
      have hcard : P.parts.card = j.val := congrArg Fin.val hij
      haveI : Unique {g : Fin 1 → Finpartition (Finset.univ : Finset (Fin n)) //
          Monotone g ∧ g 0 = P ∧ (g (Fin.last 0)).parts.card = j.val} :=
        { default := ⟨fun _ => P, monotone_const, rfl, hcard⟩
          uniq := fun ⟨g, _, hg0, _⟩ => by
            ext1; funext i; dsimp; rw [Subsingleton.elim i 0, hg0] }
      exact Nat.card_unique
    · rw [if_neg hij]
      have hne : P.parts.card ≠ j.val := fun h => hij (Fin.ext h)
      haveI : IsEmpty {g : Fin 1 → Finpartition (Finset.univ : Finset (Fin n)) //
          Monotone g ∧ g 0 = P ∧ (g (Fin.last 0)).parts.card = j.val} :=
        ⟨fun ⟨g, _, hg0, hgl⟩ => hne (by simpa [hg0] using hgl)⟩
      exact Nat.card_of_isEmpty
  | succ k ih =>
    intro P j
    rw [pow_succ', Matrix.mul_apply]
    let Chain := {g : Fin (k + 2) → Finpartition (Finset.univ : Finset (Fin n)) //
      Monotone g ∧ g 0 = P ∧ (g (Fin.last (k + 1))).parts.card = j.val}
    let Step' := Σ (m : Fin (n + 2))
      (Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q ∧ Q.parts.card = m.val}),
      {h : Fin (k + 1) → Finpartition (Finset.univ : Finset (Fin n)) //
        Monotone h ∧ h 0 = Q.1 ∧ (h (Fin.last k)).parts.card = j.val}
    have hbij : Nat.card Chain = Nat.card Step' := by
      refine Nat.card_congr
        { toFun := fun ⟨g, hmono, hg0, hgl⟩ =>
            let Q := g 1
            have hPQ : P ≤ Q := by rw [← hg0]; exact hmono (Fin.zero_le 1)
            have hQlt : Q.parts.card < n + 2 := by
              have := finpartition_parts_card_le Q; simp at this; omega
            ⟨⟨Q.parts.card, hQlt⟩, ⟨Q, hPQ, rfl⟩,
             ⟨fun i => g i.succ, fun a b hab => hmono (Fin.succ_le_succ_iff.mpr hab), rfl, hgl⟩⟩
          invFun := fun ⟨_, ⟨Q, hPQ, _⟩, ⟨h, hmono, hh0, hhl⟩⟩ =>
            ⟨Fin.cons P h,
             by
               intro a b
               refine Fin.cases ?_ (fun a' => ?_) a
               · refine Fin.cases (fun _ => le_rfl) (fun b' _ => ?_) b
                 simp only [Fin.cons_zero, Fin.cons_succ]
                 have hh0' : h 0 = Q := hh0
                 exact hPQ.trans (by rw [← hh0']; exact hmono (Fin.zero_le b'))
               · refine Fin.cases (fun hab => absurd hab (by simp)) (fun b' hab => ?_) b
                 simp only [Fin.cons_succ]
                 exact hmono (Fin.succ_le_succ_iff.mp hab),
             rfl, hhl⟩
          left_inv := fun ⟨g, _, hg0, _⟩ => by
            ext1; funext i
            refine Fin.cases ?_ (fun i' => ?_) i
            · simp [hg0]
            · simp
          right_inv := fun ⟨⟨mv, hmv⟩, ⟨Q, hPQ, hQm⟩, ⟨h, hmono, hh0, hhl⟩⟩ => by
            dsimp only at hQm hh0 ⊢
            subst hQm
            have h1 : (Fin.cons P h : Fin (k + 2) → Finpartition (Finset.univ : Finset (Fin n))) 1 = Q := by
              have hsucc : (1 : Fin (k + 2)) = Fin.succ 0 := rfl
              rw [hsucc, Fin.cons_succ]
              exact hh0
            have hfun : (fun i : Fin (k + 1) => (Fin.cons P h : Fin (k + 2) → Finpartition (Finset.univ : Finset (Fin n))) i.succ) = h := by
              funext i; simp
            simp only [hfun]
            subst h1
            rfl }
    rw [hbij]
    haveI : ∀ m : Fin (n + 2), Fintype
        {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q ∧ Q.parts.card = m.val} :=
      fun _ => Fintype.ofFinite _
    haveI : ∀ (m : Fin (n + 2))
        (Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q ∧ Q.parts.card = m.val}),
        Fintype {h : Fin (k + 1) → Finpartition (Finset.univ : Finset (Fin n)) //
          Monotone h ∧ h 0 = Q.1 ∧ (h (Fin.last k)).parts.card = j.val} :=
      fun _ _ => Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Fintype.card_sigma]
    have hinner : ∀ Q : {Q : Finpartition (Finset.univ : Finset (Fin n)) // P ≤ Q ∧ Q.parts.card = m.val},
        Fintype.card {h : Fin (k + 1) → Finpartition (Finset.univ : Finset (Fin n)) //
          Monotone h ∧ h 0 = Q.1 ∧ (h (Fin.last k)).parts.card = j.val} =
        (stirlingMat n ^ k) m j := by
      intro Q
      rw [← Nat.card_eq_fintype_card, ih Q.1 j]
      have hidx : (⟨Q.1.parts.card, by
          have := finpartition_parts_card_le Q.1; simp at this; omega⟩ : Fin (n + 2)) = m :=
        Fin.ext Q.2.2
      rw [hidx]
    rw [Finset.sum_congr rfl fun Q _ => hinner Q, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, card_coarsenings_eq_stirlingSecond P m.val]
    rfl

theorem main : OMA.R_oeis_a261280_R2.H1 := by
  intro n hn
  unfold OMA.S_oeis_a261280.a
  have hbot_card : (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card = n := by
    simp
  have htop_parts : (⊤ : Finpartition (Finset.univ : Finset (Fin n))).parts = {Finset.univ} := by
    have hsub : (⊤ : Finpartition (Finset.univ : Finset (Fin n))).parts ⊆ {Finset.univ} :=
      Finpartition.parts_top_subset _
    have hne : (⊤ : Finpartition (Finset.univ : Finset (Fin n))).parts.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsup := (⊤ : Finpartition (Finset.univ : Finset (Fin n))).sup_parts
      rw [hempty, Finset.sup_empty] at hsup
      have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
      exact huniv.ne_empty hsup.symm
    obtain ⟨B, hB⟩ := hne
    have hBeq : B = Finset.univ := Finset.mem_singleton.mp (hsub hB)
    subst hBeq
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hB)
  have htop_unique : ∀ Q : Finpartition (Finset.univ : Finset (Fin n)),
      Q.parts.card = 1 → Q = ⊤ := by
    intro Q hQ1
    obtain ⟨A, hAeq⟩ := Finset.card_eq_one.mp hQ1
    have hsup : A = Finset.univ := by
      have := Q.sup_parts
      rw [hAeq, Finset.sup_singleton] at this
      exact this
    ext B
    rw [hAeq, hsup, htop_parts]
  have hchains := card_chains_eq_matrix_pow (n := n) (n + 1) ⊥
    ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
  have hidx_eq : (⟨(⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card, by
      have := finpartition_parts_card_le (⊥ : Finpartition (Finset.univ : Finset (Fin n)))
      simp at this; omega⟩ : Fin (n + 2)) = Fin.castSucc (Fin.last n) := by
    ext; simp [hbot_card]
  rw [hidx_eq] at hchains
  unfold stirlingMat at hchains
  rw [← hchains]
  refine Nat.card_congr
    { toFun := fun ⟨f, hanti⟩ =>
        ⟨fun i =>
          if h0 : i.val = 0 then ⊥
          else if hl : i.val = n + 1 then ⊤
          else f ⟨n - i.val, by omega⟩,
         by
           intro a b hab
           by_cases ha0 : a.val = 0
           · simp [ha0]
           · by_cases hbl : b.val = n + 1
             · simp [ha0, hbl]
             · have hb0 : b.val ≠ 0 := by omega
               have hal : a.val ≠ n + 1 := by omega
               simp only [ha0, hb0, hal, hbl, ↓reduceDIte]
               exact hanti (show (⟨n - b.val, by omega⟩ : Fin n) ≤ ⟨n - a.val, by omega⟩ by
                 change n - b.val ≤ n - a.val; omega),
         by simp,
         by
           have hlast : (Fin.last (n + 1)).val = n + 1 := rfl
           simp only [hlast, ↓reduceDIte, Nat.succ_ne_zero]
           rw [htop_parts, Finset.card_singleton]⟩
      invFun := fun ⟨g, hmono, _, _⟩ =>
        ⟨fun i => g ⟨n - i.val, by omega⟩,
         fun a b hab => hmono (show (⟨n - b.val, by omega⟩ : Fin (n + 2)) ≤ ⟨n - a.val, by omega⟩ by
           change n - b.val ≤ n - a.val; omega)⟩
      left_inv := fun ⟨f, _⟩ => by
        ext1; funext i
        have h1 : n - i.val ≠ 0 := by omega
        have h2 : n - i.val ≠ n + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      right_inv := fun ⟨g, _, hg0, hgl⟩ => by
        ext1; funext i
        by_cases h0 : i.val = 0
        · have hi0 : i = 0 := Fin.ext h0
          simp [h0, hi0, hg0]
        · by_cases hl : i.val = n + 1
          · have hil : i = Fin.last (n + 1) := Fin.ext hl
            simp [h0, hl, hil, (htop_unique (g (Fin.last (n + 1))) hgl).symm]
          · simp only [h0, hl, ↓reduceDIte]
            congr 1; ext; dsimp; omega }

end OMA.P_oeis_a261280_R2_H1

theorem OMA.solution : OMA.R_oeis_a261280_R2.H1 :=
  OMA.P_oeis_a261280_R2_H1.main
