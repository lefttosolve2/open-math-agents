import OMAStatements.S_mo_424136
import Mathlib

namespace OMA.W265_424136

lemma rep12 (s : Multiset ℕ) (h : ∀ i ∈ s, i = 1 ∨ i = 2) :
    s = Multiset.replicate (s.count 1) 1 + Multiset.replicate (s.count 2) 2 := by
  ext a
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases h1 : a = 1
  · subst h1; simp
  by_cases h2 : a = 2
  · subst h2; simp
  have : a ∉ s := fun ha => by rcases h a ha with h' | h' <;> contradiction
  rw [Multiset.count_eq_zero_of_notMem this]
  simp [Ne.symm h1, Ne.symm h2]

def jB (n m : ℕ) : n.Partition :=
  Nat.Partition.ofSums n
    (Multiset.replicate (min m (n / 2)) 2 + Multiset.replicate (n - 2 * min m (n / 2)) 1) (by
      simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      have : 2 * min m (n / 2) ≤ n := by omega
      omega)

def jA (n m : ℕ) : n.Partition :=
  Nat.Partition.ofSums n {n - min m (n / 2), min m (n / 2)} (by
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega)

lemma cardB (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 2)).card = n / 2 + 1 := by
  rw [← Finset.card_range (n / 2 + 1)]
  apply Finset.card_nbij' (fun p => p.parts.count 2) (jB n)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_range, Set.mem_Iio]
    have h1 := Multiset.le_count_iff_replicate_le.mp (le_refl (p.parts.count 2))
    have hs := p.parts_sum
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp h1
    have hle : (Multiset.replicate (p.parts.count 2) 2).sum ≤ p.parts.sum := by
      calc _ ≤ (Multiset.replicate (p.parts.count 2) 2).sum + t.sum := Nat.le_add_right _ _
        _ = _ := by rw [← Multiset.sum_add, ← ht]
    simp only [Multiset.sum_replicate, smul_eq_mul] at hle
    omega
  · intro m _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    intro i hi
    simp only [jB, Nat.Partition.ofSums, Multiset.mem_filter, Multiset.mem_add,
      Multiset.mem_replicate] at hi
    omega
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    have h12 : ∀ i ∈ p.parts, i = 1 ∨ i = 2 := by
      intro i hi; have := hp i hi; have := p.parts_pos hi; omega
    have hr := rep12 p.parts h12
    have hs := p.parts_sum
    rw [hr] at hs
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
    apply Nat.Partition.ext
    simp only [jB, Nat.Partition.ofSums]
    have hm : min (p.parts.count 2) (n / 2) = p.parts.count 2 := by omega
    rw [hm]
    conv_rhs => rw [hr]
    rw [Multiset.filter_eq_self.mpr]
    · rw [add_comm]; congr 2; omega
    · intro a ha
      simp only [Multiset.mem_add, Multiset.mem_replicate] at ha
      omega
  · intro m hm
    simp only [Finset.coe_range, Set.mem_Iio] at hm
    simp only [jB, Nat.Partition.ofSums, Multiset.count_filter, Multiset.count_add,
      Multiset.count_replicate]
    simp
    omega

lemma cardA (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => Multiset.card p.parts ≤ 2)).card = n / 2 + 1 := by
  rw [← Finset.card_range (n / 2 + 1)]
  apply Finset.card_nbij' (fun p => n - p.parts.sup) (jA n)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_range, Set.mem_Iio]
    have hs := p.parts_sum
    rcases (show Multiset.card p.parts = 0 ∨ Multiset.card p.parts = 1 ∨
      Multiset.card p.parts = 2 by omega) with h | h | h
    · rw [Multiset.card_eq_zero] at h; rw [h] at hs ⊢; simp at hs ⊢; omega
    · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp h; rw [hx] at hs ⊢; simp at hs ⊢; omega
    · obtain ⟨x, y, hx⟩ := Multiset.card_eq_two.mp h; rw [hx] at hs ⊢; simp at hs ⊢; omega
  · intro m _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    simp only [jA, Nat.Partition.ofSums]
    exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) (by simp)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    have hs := p.parts_sum
    have hpos : ∀ i ∈ p.parts, 0 < i := fun i hi => p.parts_pos hi
    apply Nat.Partition.ext
    simp only [jA, Nat.Partition.ofSums]
    rcases (show Multiset.card p.parts = 0 ∨ Multiset.card p.parts = 1 ∨
      Multiset.card p.parts = 2 by omega) with h | h | h
    · rw [Multiset.card_eq_zero] at h; rw [h] at hs ⊢; simp at hs; subst hs; simp
    · obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp h
      rw [hx] at hs hpos ⊢; simp at hs hpos; subst hs
      simp [Multiset.filter_singleton, hpos.ne']
    · obtain ⟨x, y, hx⟩ := Multiset.card_eq_two.mp h
      rw [hx] at hs hpos ⊢; simp at hs hpos; subst hs
      rcases le_total x y with hxy | hxy
      · have e1 : min (x + y - max x y) ((x + y) / 2) = x := by omega
        have e2 : x + y - x = y := by omega
        rw [show (({x, y} : Multiset ℕ).sup) = max x y by simp, e1, e2,
          Multiset.filter_eq_self.mpr (by simp; omega)]
        exact Multiset.pair_comm y x
      · have e1 : min (x + y - max x y) ((x + y) / 2) = y := by omega
        have e2 : x + y - y = x := by omega
        rw [show (({x, y} : Multiset ℕ).sup) = max x y by simp, e1, e2,
          Multiset.filter_eq_self.mpr (by simp; omega)]
  · intro m hm
    simp only [Finset.coe_range, Set.mem_Iio] at hm
    simp only [jA, Nat.Partition.ofSums]
    have e : min m (n / 2) = m := by omega
    rw [e]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      · simp [Multiset.filter_singleton, Nat.pos_iff_ne_zero.mp hn]
    · rw [Multiset.filter_eq_self.mpr (by simp; omega)]
      simp
      omega

end OMA.W265_424136

theorem OMA.solution : type_of% @OMA.S_mo_424136.main := by
  intro n
  rw [OMA.W265_424136.cardA, OMA.W265_424136.cardB]
