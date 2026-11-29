import OMAStatements.S_mo_447280

namespace Mo447280Aux

lemma count_bad (n : ℕ) (x y : Fin n) (hxy : x ≠ y) :
    (Finset.univ.filter (fun F : Finset (Fin n) => y ∈ F ∧ x ∉ F)).card = 2 ^ (n - 2) := by
  have hc : (Finset.univ \ {x, y} : Finset (Fin n)).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hxy,
      Finset.card_univ, Fintype.card_fin]
  rw [← hc, ← Finset.card_powerset]
  apply Finset.card_nbij' (fun F => F.erase y) (fun G => insert y G)
  · intro F hF
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hF
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and]
    rw [Finset.mem_erase] at hz
    rintro (rfl | rfl)
    · exact hF.2 hz.2
    · exact hz.1 rfl
  · intro G hG
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hG
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨Finset.mem_insert_self _ _, ?_⟩
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hxy h
    · have := hG h; simp at this
  · intro F hF
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hF
    exact Finset.insert_erase hF.1
  · intro G hG
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
      Finset.coe_subset] at hG
    apply Finset.erase_insert
    intro h; have := hG h; simp at this

lemma count_good (n : ℕ) (hn : 2 ≤ n) (x y : Fin n) (hxy : x ≠ y) :
    (Finset.univ.filter (fun F : Finset (Fin n) => y ∈ F → x ∈ F)).card = 3 * 2 ^ (n - 2) := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin n)))) (fun F : Finset (Fin n) => y ∈ F → x ∈ F)
  have e : (Finset.univ.filter (fun F : Finset (Fin n) => ¬ (y ∈ F → x ∈ F))) =
      Finset.univ.filter (fun F : Finset (Fin n) => y ∈ F ∧ x ∉ F) := by
    apply Finset.filter_congr; intro F _; tauto
  rw [e, count_bad n x y hxy, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [pow_add] at h
  omega

lemma ncard_set (n : ℕ) (x y : Fin n) :
    {U : Set (Fin n) | y ∈ U → x ∈ U}.ncard =
      (Finset.univ.filter (fun F : Finset (Fin n) => y ∈ F → x ∈ F)).card := by
  have : {U : Set (Fin n) | y ∈ U → x ∈ U} =
      (fun F : Finset (Fin n) => (F : Set (Fin n))) ''
        ((Finset.univ.filter (fun F : Finset (Fin n) => y ∈ F → x ∈ F)) : Set (Finset (Fin n))) := by
    ext U
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨U.toFinite.toFinset, ?_, by simp⟩
      simpa using h
    · rintro ⟨F, hF, rfl⟩
      simpa using hF
  rw [this, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

end Mo447280Aux

open Mo447280Aux in
theorem OMA.solution : type_of% @OMA.S_mo_447280.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro t
    by_cases hall : ∀ y : Fin n, @IsOpen (Fin n) t {y}
    · left
      have : {s : Set (Fin n) | @IsOpen (Fin n) t s} = Set.univ := by
        ext s
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        rw [← Set.biUnion_of_singleton s]
        exact @isOpen_biUnion _ _ t _ _ (fun y _ => hall y)
      rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]
    · right
      push_neg at hall
      obtain ⟨y, hy⟩ := hall
      let N : Set (Fin n) := ⋂₀ {U : Set (Fin n) | @IsOpen (Fin n) t U ∧ y ∈ U}
      have hN : @IsOpen (Fin n) t N :=
        @Set.Finite.isOpen_sInter _ t _ (Set.toFinite _) (fun U hU => hU.1)
      have hyN : y ∈ N := Set.mem_sInter.mpr (fun U hU => hU.2)
      have hne : N ≠ {y} := fun h => hy (h ▸ hN)
      obtain ⟨x, hxN, hxy⟩ : ∃ x ∈ N, x ≠ y := by
        by_contra hc
        push_neg at hc
        apply hne
        ext z
        simp only [Set.mem_singleton_iff]
        exact ⟨fun hz => hc z hz, fun hz => hz ▸ hyN⟩
      have hsub : {s : Set (Fin n) | @IsOpen (Fin n) t s} ⊆ {U : Set (Fin n) | y ∈ U → x ∈ U} := by
        intro U hU hyU
        exact Set.mem_sInter.mp hxN U ⟨hU, hyU⟩
      calc _ ≤ {U : Set (Fin n) | y ∈ U → x ∈ U}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 3 * 2 ^ (n - 2) := by rw [ncard_set, count_good n hn x y hxy]
  · let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨1, by omega⟩
    have hxy : x ≠ y := by simp [x, y, Fin.ext_iff]
    let t : TopologicalSpace (Fin n) :=
      { IsOpen := fun U => y ∈ U → x ∈ U
        isOpen_univ := fun _ => Set.mem_univ _
        isOpen_inter := fun U V hU hV h => ⟨hU h.1, hV h.2⟩
        isOpen_sUnion := fun S hS h => by
          obtain ⟨U, hUS, hyU⟩ := Set.mem_sUnion.mp h
          exact Set.mem_sUnion.mpr ⟨U, hUS, hS U hUS hyU⟩ }
    refine ⟨t, ?_⟩
    have : {s : Set (Fin n) | @IsOpen (Fin n) t s} = {U : Set (Fin n) | y ∈ U → x ∈ U} := rfl
    rw [this, ncard_set, count_good n hn x y hxy]

