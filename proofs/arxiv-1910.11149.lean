import OMAStatements.S_arxiv_1910_11149

namespace OMA.S_arxiv_1910_11149

open Module

theorem mem_firstLine_iff {m : ℕ} {x : Ambient m} :
    x ∈ firstLine m ↔ x.2 = 0 := by
  rw [firstLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rw [← hc]
    exact smul_zero c
  · rcases x with ⟨a, b⟩
    change b = 0 → _
    rintro rfl
    refine ⟨a, Prod.ext ?_ ?_⟩
    · change a * 1 = a
      exact mul_one a
    · exact smul_zero a

theorem mem_lastHyperplane_iff {m : ℕ} {x : Ambient m} :
    x ∈ lastHyperplane m ↔ x.2.2 = 0 := by
  simp [lastHyperplane]

theorem mem_oppositeFlag_iff {m r : ℕ} {x : Ambient m} :
    x ∈ oppositeFlag m r ↔ x.1 = 0 ∧ x.2.1 ∈ middleFlag m r := by
  simp [oppositeFlag]

theorem mem_exchangedFlag_iff {m r : ℕ} {x : Ambient m} :
    x ∈ exchangedFlag m r ↔ x.2.1 ∈ middleFlag m r ∧ x.2.2 = 0 := by
  simp [exchangedFlag]

theorem firstLine_le_lastHyperplane (m : ℕ) :
    firstLine m ≤ lastHyperplane m := by
  intro x hx
  exact mem_lastHyperplane_iff.mpr (congrArg Prod.snd (mem_firstLine_iff.mp hx))

theorem exchangedFlag_le_lastHyperplane (m r : ℕ) :
    exchangedFlag m r ≤ lastHyperplane m := by
  intro x hx
  exact mem_lastHyperplane_iff.mpr (mem_exchangedFlag_iff.mp hx).2

theorem finrank_firstLine (m : ℕ) : finrank ℝ (firstLine m) = 1 := by
  unfold firstLine
  apply finrank_span_singleton
  intro h
  have : (1 : ℝ) = 0 := congrArg Prod.fst h
  exact one_ne_zero this

theorem firstLine_le_iff {m : ℕ} {U : Submodule ℝ (Ambient m)} :
    firstLine m ≤ U ↔ 1 ≤ finrank ℝ ↥(U ⊓ firstLine m) := by
  constructor
  · intro h
    rw [inf_eq_right.mpr h, finrank_firstLine]
  · intro h
    have he : U ⊓ firstLine m = firstLine m :=
      Submodule.eq_of_le_of_finrank_le inf_le_right (by simpa [finrank_firstLine] using h)
    rw [← he]
    exact inf_le_left

theorem finrank_exchanged_intersection {m : ℕ} (r : ℕ)
    {U : Submodule ℝ (Ambient m)} (hline : firstLine m ≤ U)
    (hplane : U ≤ lastHyperplane m) :
    finrank ℝ ↥(U ⊓ exchangedFlag m r) = finrank ℝ ↥(U ⊓ oppositeFlag m r) + 1 := by
  have hsum : firstLine m ⊔ (U ⊓ oppositeFlag m r) = U ⊓ exchangedFlag m r := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro x hx
        have hzero := mem_firstLine_iff.mp hx
        refine ⟨hline hx, mem_exchangedFlag_iff.mpr ?_⟩
        rw [hzero]
        exact ⟨(middleFlag m r).zero_mem, rfl⟩
      · intro x hx
        exact ⟨hx.1, mem_exchangedFlag_iff.mpr
          ⟨(mem_oppositeFlag_iff.mp hx.2).2, mem_lastHyperplane_iff.mp (hplane hx.1)⟩⟩
    · rintro ⟨a, b⟩ hx
      have ha : (a, (0 : (Fin m → ℝ) × ℝ)) ∈ firstLine m := mem_firstLine_iff.mpr rfl
      have hb : ((0 : ℝ), b) ∈ U := by
        have hsub := U.sub_mem hx.1 (hline ha)
        change (a - a, b - 0) ∈ U at hsub
        simpa only [sub_self, sub_zero] using hsub
      refine Submodule.mem_sup.mpr ⟨_, ha, _, ⟨hb, ?_⟩, ?_⟩
      · exact mem_oppositeFlag_iff.mpr ⟨rfl, (mem_exchangedFlag_iff.mp hx.2).1⟩
      · change (a + 0, 0 + b) = (a, b)
        rw [add_zero, zero_add]
  have hdisj : Disjoint (firstLine m) (U ⊓ oppositeFlag m r) := by
    refine Submodule.disjoint_def.mpr fun x hx hy => ?_
    exact Prod.ext (mem_oppositeFlag_iff.mp hy.2).1 (mem_firstLine_iff.mp hx)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (firstLine m) (U ⊓ oppositeFlag m r)
  rw [hsum, hdisj.eq_bot, finrank_bot, add_zero, finrank_firstLine, Nat.add_comm] at hd
  exact hd

end OMA.S_arxiv_1910_11149

open OMA.S_arxiv_1910_11149 Module

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149.main := by
  intro m t I
  ext U
  change (finrank ℝ U = t + 1 ∧ firstLine m ≤ U ∧ U ≤ lastHyperplane m ∧ _) ↔
    (finrank ℝ U = t + 1 ∧ 1 ≤ finrank ℝ ↥(U ⊓ firstLine m) ∧ _)
  constructor
  · rintro ⟨hdim, hline, hplane, hflags⟩
    refine ⟨hdim, firstLine_le_iff.mp hline, fun i => ?_⟩
    rw [finrank_exchanged_intersection _ hline hplane]
    exact Nat.add_le_add_right (hflags i) 1
  · rintro ⟨hdim, hfirst, hflags⟩
    have hline := firstLine_le_iff.mpr hfirst
    have hplane : U ≤ lastHyperplane m := by
      cases t with
      | zero =>
        have he : firstLine m = U :=
          Submodule.eq_of_le_of_finrank_le hline (by rw [hdim, finrank_firstLine])
        rw [← he]
        exact firstLine_le_lastHyperplane m
      | succ s =>
        have he : U ⊓ exchangedFlag m ((I (Fin.last s)).val + 1) = U :=
          Submodule.eq_of_le_of_finrank_le inf_le_left (by
            rw [hdim]
            exact hflags (Fin.last s))
        rw [← he]
        exact inf_le_right.trans (exchangedFlag_le_lastHyperplane _ _)
    refine ⟨hdim, hline, hplane, fun i => ?_⟩
    have hi := hflags i
    rw [finrank_exchanged_intersection _ hline hplane] at hi
    change i.val + 1 + 1 ≤ _ at hi
    exact Nat.le_of_add_le_add_right hi
