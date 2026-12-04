import OMAStatements.S_mo_483143
open OMA.S_mo_483143 Finset

theorem OMA.solution : type_of% @OMA.S_mo_483143.main := by
  intro n F _ A hA
  have hd (S b : Finset (Fin n)) (hb : b ⊆ A) : Disjoint (A \ S) b ↔ b ⊆ S :=
    ⟨fun h x hx => by_contra fun h' => disjoint_left.1 h (mem_sdiff.2 ⟨hb hx, h'⟩) hx,
      fun h => disjoint_of_subset_right h sdiff_disjoint⟩
  rw [q, coInformation, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hSA := mem_powerset.1 hS
  rw [mul_left_comm (((below F A).card : ℝ))]; congr 1; symm
  rw [conditionalBits, mul_div_cancel₀ _ (by exact_mod_cast (card_pos.2 ⟨A, show A ∈ below F A from mem_filter.2 ⟨hA, subset_rfl⟩⟩).ne'),
    ← sum_filter_add_sum_filter_not _ (· ⊆ S), sum_eq_zero (s := filter (fun b => ¬ b ⊆ S) _) fun b hb => ?_,
    sum_congr rfl (g := fun _ => Real.logb 2 (below F S).card) fun b hb => ?_]
  · rw [sum_const, nsmul_eq_mul, add_zero, show filter (· ⊆ S) (below F A) = below F S by
      ext c; simp only [below, mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hSA⟩, h.2⟩⟩]
  · simp only [mem_filter, below] at hb
    congr 3; ext c; simp only [below, mem_filter, report, if_pos ((hd S b hb.1.2).2 hb.2)]
    rw [ite_eq_left_iff]; simp only [reduceCtorEq, imp_false, not_not]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, (hd S c h2).1 h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hSA⟩, (hd S c (h2.trans hSA)).2 h2⟩⟩
  · simp only [mem_filter, below] at hb
    have hr : report (A \ S) b = some b := if_neg (mt (hd S b hb.1.2).1 hb.2)
    rw [(eq_singleton_iff_unique_mem (s := filter (fun c => report (A \ S) c = report (A \ S) b) (below F A))).2 ⟨mem_filter.2 ⟨show b ∈ below F A from mem_filter.2 hb.1, rfl⟩, fun c hc => ?_⟩]
    · simp
    · have h := (mem_filter.1 hc).2; rw [hr] at h; unfold report at h; split_ifs at h; exact Option.some.inj h
