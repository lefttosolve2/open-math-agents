import FormalConjectures.Wikipedia.DedekindNumber

namespace W4Ded

open Finset Classical

lemma tS (T : Finset ℕ) (m : ℕ) : (∑ i ∈ T, 2 ^ i).testBit m = true ↔ m ∈ T := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]

def c {n : ℕ} (s : Finset (Fin n)) : ℕ := ∑ i ∈ s.map Fin.valEmbedding, 2 ^ i

lemma c_lt {n : ℕ} (s : Finset (Fin n)) : c s < 2 ^ n := Nat.geomSum_lt le_rfl (by simp)

lemma c_inj {n : ℕ} : Function.Injective (c (n := n)) :=
  (geomSum_injective le_rfl).comp (map_injective Fin.valEmbedding)

lemma c_sub {n : ℕ} (s t : Finset (Fin n)) :
    (∀ m, (c s).testBit m = true → (c t).testBit m = true) ↔ s ⊆ t := by
  simp only [c, tS, ← subset_iff, map_subset_map]

def φ {n : ℕ} (A : Finset (Finset (Fin n))) : ℕ := ∑ i ∈ A.image c, 2 ^ i

lemma tb_φ {n : ℕ} (A : Finset (Finset (Fin n))) (m : ℕ) :
    (φ A).testBit m = true ↔ ∃ s ∈ A, c s = m := by
  rw [φ, tS, mem_image]

lemma φ_lt {n : ℕ} (A : Finset (Finset (Fin n))) : φ A < 2 ^ (2 ^ n) :=
  Nat.geomSum_lt le_rfl (by simp [c_lt])

abbrev good (n k : ℕ) : Prop :=
  ∀ j ∈ Icc 1 (2 ^ n), ∀ i ∈ range j,
    ¬ (k.testBit i = true ∧ k.testBit j = true ∧ ∀ m, i.testBit m = true → j.testBit m = true)

lemma good_iff {n : ℕ} (A : Finset (Finset (Fin n))) :
    good n (φ A) ↔ DedekindNumber.IsSperner A := by
  constructor
  · intro hg s hs t ht hne hst
    have hlt : c s < c t := lt_of_le_of_ne (sum_le_sum_of_subset (map_subset_map.2 hst)) (c_inj.ne hne)
    exact hg (c t) (mem_Icc.2 ⟨by omega, (c_lt t).le⟩) (c s) (mem_range.2 hlt)
      ⟨(tb_φ A _).2 ⟨s, hs, rfl⟩, (tb_φ A _).2 ⟨t, ht, rfl⟩, (c_sub s t).2 hst⟩
  · rintro hA j _ i hi ⟨h1, h2, h3⟩
    obtain ⟨s, hs, rfl⟩ := (tb_φ A _).1 h1
    obtain ⟨t, ht, rfl⟩ := (tb_φ A _).1 h2
    exact hA hs ht (by rintro rfl; simp at hi) ((c_sub s t).1 h3)

lemma card_eq (n : ℕ) :
    (univ.filter (fun A : Finset (Finset (Fin n)) => DedekindNumber.IsSperner A)).card =
      ((range (2 ^ (2 ^ n))).filter (good n)).card := by
  have hi : Function.Injective (φ (n := n)) :=
    (geomSum_injective le_rfl).comp (image_injective c_inj)
  refine card_bij (fun A _ => φ A) (fun A hA => ?_) (fun A _ B _ h => hi h) fun k hk => ?_
  · exact mem_filter.2 ⟨mem_range.2 (φ_lt A), (good_iff A).2 (mem_filter.1 hA).2⟩
  · obtain ⟨A, _, rfl⟩ := surjOn_of_injOn_of_card_le φ (s := univ)
      (fun A _ => mem_range.2 (φ_lt A)) hi.injOn (by simp) (mem_filter.1 hk).1
    exact ⟨A, mem_filter.2 ⟨mem_univ _, (good_iff A).1 (mem_filter.1 hk).2⟩, rfl⟩

lemma factor (i j k : ℕ) :
    (1 - (k.testBit i).toNat * (k.testBit j).toNat * ∏ m ∈ range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat)) =
    if ¬(k.testBit i = true ∧ k.testBit j = true ∧
      ∀ m, i.testBit m = true → j.testBit m = true) then 1 else 0 := by
  have hP : ∏ m ∈ range (i.log2 + 1),
      (1 - (i.testBit m).toNat + (i.testBit m).toNat * (j.testBit m).toNat) =
      if ∀ m, i.testBit m = true → j.testBit m = true then 1 else 0 := by
    split_ifs with h
    · exact prod_eq_one fun m _ => by cases h1 : i.testBit m <;> simp [h1, h m]
    · push Not at h
      obtain ⟨m, h1, h2⟩ := h
      exact prod_eq_zero (mem_range.2 ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).1
        (lt_of_le_of_lt (Nat.ge_two_pow_of_testBit h1) Nat.lt_log2_self))) (by simp [h1, h2])
  rw [hP]
  split_ifs <;> cases hb1 : k.testBit i <;> cases hb2 : k.testBit j <;> simp_all

end W4Ded

theorem OMA.solution : type_of% @DedekindNumber.M_eq_kisielewiczFormula := by
  rw [DedekindNumber.M_eq_M']
  funext n
  unfold DedekindNumber.M' DedekindNumber.kisielewiczFormula
  rw [Fintype.card_subtype]
  simp only [W4Ded.factor, Finset.prod_boole, Finset.sum_boole, Nat.cast_id]
  exact W4Ded.card_eq n
