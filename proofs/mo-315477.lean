import OMAStatements.S_mo_315477
import Mathlib

open OMA.S_mo_315477

private lemma bl315477_adj {m n : ℕ} (y : Grid m n) :
    Adjacent ((0, 0) : Grid m n) y ↔ y = (1, 0) ∨ y = (0, 1) := by
  obtain ⟨y1, y2⟩ := y
  simp only [Adjacent, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  omega

private lemma bl315477_ne1 {m n : ℕ} : ((0, 0) : Grid m n) ≠ (1, 0) := by
  simp [Prod.ext_iff]

private lemma bl315477_ne2 {m n : ℕ} : ((0, 0) : Grid m n) ≠ (0, 1) := by
  simp [Prod.ext_iff]

private lemma bl315477_ne3 {m n : ℕ} : ((1, 0) : Grid m n) ≠ (0, 1) := by
  simp [Prod.ext_iff]

private lemma bl315477_key {m n k : ℕ} (a b : Grid m n) (hab : a ≠ b)
    (hbc : b ≠ ((0, 0) : Grid m n))
    (hadj : ∀ y, Adjacent ((0, 0) : Grid m n) y ↔ y = a ∨ y = b)
    (t : Finset (Grid m n)) (hbt : b ∉ t) :
    insert ((0, 0) : Grid m n) (insert a t) ∉ evenSubsets m n (k + 2) := by
  classical
  intro hmem
  rw [evenSubsets, Finset.mem_filter] at hmem
  have h0 := hmem.2 (0, 0) (Finset.mem_insert_self _ _)
  have hf : (insert ((0, 0) : Grid m n) (insert a t)).filter
      (Adjacent ((0, 0) : Grid m n)) = {a} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, hadj]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact h2
      · subst h2
        exfalso
        rcases h1 with h | h | h
        · exact hbc h
        · exact hab h.symm
        · exact hbt h
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
  have hc := h0
  rw [hf, Finset.card_singleton] at hc
  exact Nat.not_even_one hc

theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  intro m n k
  classical
  set N := (m + 2) * (n + 2) with hNdef
  have hN : Fintype.card (Grid m n) = N := by simp [hNdef]
  set c : Grid m n := (0, 0) with hc
  set a : Grid m n := (1, 0) with ha
  set b : Grid m n := (0, 1) with hb
  have hca : c ≠ a := bl315477_ne1
  have hcb : c ≠ b := bl315477_ne2
  have hab : a ≠ b := bl315477_ne3
  set U : Finset (Grid m n) := Finset.univ \ {c, a, b} with hUdef
  have h3 : ({c, a, b} : Finset (Grid m n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hca, hcb]), Finset.card_pair hab]
  have hU : U.card = N - 3 := by
    rw [hUdef, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hN, h3]
  have memU : ∀ t ∈ U.powersetCard k, c ∉ t ∧ a ∉ t ∧ b ∉ t ∧ t.card = k := by
    intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ht.2⟩ <;>
      · have := ht.1 h
        simp [hUdef] at this
  set fA : Finset (Grid m n) → Finset (Grid m n) := fun t => insert c (insert a t) with hfA
  set fB : Finset (Grid m n) → Finset (Grid m n) := fun t => insert c (insert b t) with hfB
  set A := (U.powersetCard k).image fA with hAdef
  set B := (U.powersetCard k).image fB with hBdef
  have hAc : A.card = Nat.choose (N - 3) k := by
    rw [hAdef, Finset.card_image_of_injOn, Finset.card_powersetCard, hU]
    intro t1 h1 t2 h2 heq
    obtain ⟨c1, a1, -, -⟩ := memU t1 h1
    obtain ⟨c2, a2, -, -⟩ := memU t2 h2
    have e1 : ((fA t1).erase c).erase a = t1 := by
      simp only [hfA]
      rw [Finset.erase_insert (by simp [hca, c1]), Finset.erase_insert a1]
    have e2 : ((fA t2).erase c).erase a = t2 := by
      simp only [hfA]
      rw [Finset.erase_insert (by simp [hca, c2]), Finset.erase_insert a2]
    rw [← e1, ← e2]
    rw [heq]
  have hBc : B.card = Nat.choose (N - 3) k := by
    rw [hBdef, Finset.card_image_of_injOn, Finset.card_powersetCard, hU]
    intro t1 h1 t2 h2 heq
    obtain ⟨c1, -, b1, -⟩ := memU t1 h1
    obtain ⟨c2, -, b2, -⟩ := memU t2 h2
    have e1 : ((fB t1).erase c).erase b = t1 := by
      simp only [hfB]
      rw [Finset.erase_insert (by simp [hcb, c1]), Finset.erase_insert b1]
    have e2 : ((fB t2).erase c).erase b = t2 := by
      simp only [hfB]
      rw [Finset.erase_insert (by simp [hcb, c2]), Finset.erase_insert b2]
    rw [← e1, ← e2]
    rw [heq]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro s hsA hsB
    rw [hAdef, Finset.mem_image] at hsA
    rw [hBdef, Finset.mem_image] at hsB
    obtain ⟨t1, h1, rfl⟩ := hsA
    obtain ⟨t2, h2, he⟩ := hsB
    obtain ⟨-, -, b1, -⟩ := memU t1 h1
    have : b ∈ fB t2 := by simp [hfB]
    rw [he] at this
    simp only [hfA, Finset.mem_insert] at this
    rcases this with h | h | h
    · exact hcb h.symm
    · exact hab h.symm
    · exact b1 h
  set P := (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) with hPdef
  have hsub : A ∪ B ⊆ P := by
    intro s hs
    rw [hPdef, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rcases Finset.mem_union.mp hs with hs | hs
    · rw [hAdef, Finset.mem_image] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      obtain ⟨ct, at', -, tk⟩ := memU t ht
      simp only [hfA]
      rw [Finset.card_insert_of_notMem (by simp [hca, ct]), Finset.card_insert_of_notMem at', tk]
    · rw [hBdef, Finset.mem_image] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      obtain ⟨ct, -, bt, tk⟩ := memU t ht
      simp only [hfB]
      rw [Finset.card_insert_of_notMem (by simp [hcb, ct]), Finset.card_insert_of_notMem bt, tk]
  have hE : evenSubsets m n (k + 2) ⊆ P \ (A ∪ B) := by
    intro s hs
    rw [Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rw [evenSubsets, Finset.mem_filter] at hs
      exact hs.1
    · intro hAB
      rcases Finset.mem_union.mp hAB with h | h
      · rw [hAdef, Finset.mem_image] at h
        obtain ⟨t, ht, rfl⟩ := h
        obtain ⟨ct, -, bt, -⟩ := memU t ht
        exact bl315477_key a b hab hcb.symm bl315477_adj t bt hs
      · rw [hBdef, Finset.mem_image] at h
        obtain ⟨t, ht, rfl⟩ := h
        obtain ⟨ct, at', -, -⟩ := memU t ht
        exact bl315477_key b a hab.symm hca.symm (fun y => (bl315477_adj y).trans or_comm) t at' hs
  calc (evenSubsets m n (k + 2)).card ≤ (P \ (A ∪ B)).card := Finset.card_le_card hE
    _ = P.card - (A ∪ B).card := Finset.card_sdiff_of_subset hsub
    _ = Nat.choose N (k + 2) - 2 * Nat.choose (N - 3) k := by
      rw [Finset.card_union_of_disjoint hdisj, hAc, hBc, hPdef, Finset.card_powersetCard,
        Finset.card_univ, hN]
      ring_nf
