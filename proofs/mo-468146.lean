import OMAStatements.S_mo_468146

namespace Mo468146Proof

open OMA.S_mo_468146
open scoped BigOperators

private lemma mem_columns_iff {α : Type*} [DecidableEq α] (S T : Finset α) :
    T ∈ columns S ↔ T.Nonempty ∧ T ⊆ S := by
  simp only [columns, Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]

private lemma partitionToBinary {α : Type*} [DecidableEq α] {S : Finset α} {g : ℕ}
    {z : Finset α → ℝ} {D : ℝ} {P : Finset (Finset α)} (hP : PartitionOK S g z D P) :
    BinaryOK S g z D (fun T => decide (T ∈ P)) := by
  obtain ⟨hP_sub, hP_uniq, hP_card, hP_cost⟩ := hP
  have hP_cols : P ⊆ columns S := fun T hT => (mem_columns_iff S T).mpr (hP_sub T hT)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    exact hP_cols (of_decide_eq_true hT)
  · intro a ha
    obtain ⟨T₀, ⟨hT₀_P, ha_T₀⟩, hT₀_uniq⟩ := hP_uniq a ha
    rw [Finset.sum_eq_single T₀]
    · simp [hT₀_P, ha_T₀]
    · intro T _ hne
      rw [if_neg]
      rintro ⟨hT_P, ha_T⟩
      exact hne (hT₀_uniq T ⟨of_decide_eq_true hT_P, ha_T⟩)
    · intro hnot
      exact absurd (hP_cols hT₀_P) hnot
  · have hfilt : (columns S).filter (fun T => decide (T ∈ P) = true) = P := by
      ext T
      simp only [Finset.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hP_cols h, h⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one, hP_card]
  · have hfilt : (columns S).filter (fun T => decide (T ∈ P) = true) = P := by
      ext T
      simp only [Finset.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hP_cols h, h⟩⟩
    rw [← Finset.sum_filter, hfilt]
    exact hP_cost

private lemma binaryToPartition {α : Type*} [DecidableEq α] {S : Finset α} {g : ℕ}
    {z : Finset α → ℝ} {D : ℝ} {x : Finset α → Bool} (hx : BinaryOK S g z D x) :
    PartitionOK S g z D ((columns S).filter (fun T => x T = true)) := by
  obtain ⟨hx_cols, hx_cov, hx_card, hx_cost⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT
    exact (mem_columns_iff S T).mp (Finset.mem_filter.mp hT).1
  · intro a ha
    have hsum := hx_cov a ha
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at hsum
    obtain ⟨T₀, hT₀_eq⟩ := Finset.card_eq_one.mp hsum
    have hT₀_mem : T₀ ∈ (columns S).filter (fun T => x T = true ∧ a ∈ T) := by
      rw [hT₀_eq]; exact Finset.mem_singleton_self T₀
    simp only [Finset.mem_filter] at hT₀_mem
    refine ⟨T₀, ⟨Finset.mem_filter.mpr ⟨hT₀_mem.1, hT₀_mem.2.1⟩, hT₀_mem.2.2⟩, ?_⟩
    rintro T ⟨hT_mem, ha_T⟩
    have hT_f : T ∈ (columns S).filter (fun T => x T = true ∧ a ∈ T) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT_mem).1, (Finset.mem_filter.mp hT_mem).2, ha_T⟩
    rw [hT₀_eq, Finset.mem_singleton] at hT_f
    exact hT_f
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at hx_card
    exact hx_card
  · rw [← Finset.sum_filter] at hx_cost
    exact hx_cost

private lemma main_proof {α : Type*} [DecidableEq α] (S : Finset α) (g : ℕ)
    (z u : Finset α → ℝ) (D : ℝ) :
    ∃ e : {P // PartitionOK S g z D P} ≃ {x // BinaryOK S g z D x},
      ∀ P, (∀ T, (e P).val T = true ↔ T ∈ P.val) ∧
        (∑ T ∈ columns S, if (e P).val T = true then z T else 0) =
          (∑ T ∈ P.val, z T) ∧
        (∑ T ∈ columns S, if (e P).val T = true then u T else 0) =
          (∑ T ∈ P.val, u T) := by
  let e : {P // PartitionOK S g z D P} ≃ {x // BinaryOK S g z D x} :=
    { toFun := fun P => ⟨fun T => decide (T ∈ P.val), partitionToBinary P.property⟩
      invFun := fun x => ⟨(columns S).filter (fun T => x.val T = true), binaryToPartition x.property⟩
      left_inv := fun P => by
        apply Subtype.ext
        ext T
        simp only [Finset.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨(mem_columns_iff S T).mpr (P.property.1 T h), h⟩⟩
      right_inv := fun x => by
        apply Subtype.ext
        funext T
        by_cases hT : x.val T = true
        · simp [hT, x.property.1 T hT]
        · have hfalse : x.val T = false := Bool.eq_false_iff.mpr hT
          simp [hfalse] }
  refine ⟨e, fun P => ?_⟩
  have hP_cols : P.val ⊆ columns S := fun T hT => (mem_columns_iff S T).mpr (P.property.1 T hT)
  have hfilt : (columns S).filter (fun T => decide (T ∈ P.val) = true) = P.val := by
    ext T
    simp only [Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hP_cols h, h⟩⟩
  refine ⟨fun T => by simp [e], ?_, ?_⟩
  · change (∑ T ∈ columns S, if decide (T ∈ P.val) = true then z T else 0) = ∑ T ∈ P.val, z T
    rw [← Finset.sum_filter, hfilt]
  · change (∑ T ∈ columns S, if decide (T ∈ P.val) = true then u T else 0) = ∑ T ∈ P.val, u T
    rw [← Finset.sum_filter, hfilt]

end Mo468146Proof

theorem OMA.solution : type_of% @OMA.S_mo_468146.main :=
  fun {_} _ S g z u D => Mo468146Proof.main_proof S g z u D
