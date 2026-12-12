import OMAStatements.S_mo_483143

open OMA.S_mo_483143 Finset Real

theorem OMA.solution : type_of% @OMA.S_mo_483143.main := by
  intro n F _ A hA
  rw [q, coInformation, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  let B := below F A
  let T := below F S
  let f := report (A \ S)
  have hSA := mem_powerset.mp hS
  have sub : T ⊆ B := fun c hc => mem_filter.mpr
    ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2.trans hSA⟩
  have rep {b} (hb : b ∈ B) : f b = if b ∈ T then none else some b := by
    have ⟨hbF, hbA⟩ := mem_filter.mp hb
    have hd : Disjoint (A \ S) b ↔ b ∈ T := by
      change _ ↔ b ∈ F.filter (· ⊆ S)
      rw [mem_filter, disjoint_left]
      simp only [hbF, true_and, mem_sdiff]
      exact ⟨fun h x hx => by
        by_contra hn
        exact h ⟨hbA hx, hn⟩ hx, fun h _ hx hy => hx.2 (h hy)⟩
    simp [f, report, hd]
  have fiber (b) (hb : b ∈ B) :
      B.filter (fun c => f c = f b) = if b ∈ T then T else {b} := by
    split_ifs with ht
    · ext c
      constructor
      · intro hc
        obtain ⟨hc, e⟩ := mem_filter.mp hc
        rw [rep hc, rep hb, if_pos ht] at e
        split_ifs at e <;> simp_all
      · intro hc
        exact mem_filter.mpr ⟨sub hc, by simp [rep (sub hc), rep hb, hc, ht]⟩
    · ext c
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hc, e⟩
        rw [rep hc, rep hb, if_neg ht] at e
        split_ifs at e <;> simp_all
      · rintro rfl
        exact ⟨hb, rfl⟩
  have hAB : A ∈ B := mem_filter.mpr ⟨hA, Subset.rfl⟩
  have hB : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨A, hAB⟩).ne'
  have hterm : (B.card : ℝ) * conditionalBits B f = T.card * logb 2 T.card := by
    rw [conditionalBits, mul_div_cancel₀ _ hB]
    calc
      _ = ∑ b ∈ B, if b ∈ T then logb 2 T.card else 0 := by
        refine sum_congr rfl fun b hb => ?_
        rw [fiber b hb]
        split_ifs <;> simp
      _ = _ := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
        simp
  change _ * (T.card * logb 2 T.card) = B.card * (_ * conditionalBits B f)
  rw [← hterm]
  ring
