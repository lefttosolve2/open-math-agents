import OMAStatements.S_arxiv_1910_11149
import Mathlib

namespace OMA.X_arxiv_1910_11149
open OMA.S_arxiv_1910_11149 Module

theorem mem_line {m : ℕ} (x : Ambient m) : x ∈ firstLine m ↔ x.2 = 0 := by
  unfold firstLine
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; refine ⟨x.1, ?_⟩
    ext <;> simp [h]

theorem mem_hyp {m : ℕ} (x : Ambient m) : x ∈ lastHyperplane m ↔ x.2.2 = 0 := by
  simp [lastHyperplane, Submodule.mem_prod]

theorem mem_opp {m r : ℕ} (x : Ambient m) :
    x ∈ oppositeFlag m r ↔ x.1 = 0 ∧ x.2.1 ∈ middleFlag m r := by
  simp [oppositeFlag, Submodule.mem_prod]

theorem mem_exch {m r : ℕ} (x : Ambient m) :
    x ∈ exchangedFlag m r ↔ x.2.1 ∈ middleFlag m r ∧ x.2.2 = 0 := by
  simp [exchangedFlag, Submodule.mem_prod]

theorem finrank_line (m : ℕ) : finrank ℝ (firstLine m) = 1 := by
  unfold firstLine
  apply finrank_span_singleton
  intro h; have := congrArg Prod.fst h; simp at this

theorem exch_le_hyp (m r : ℕ) : exchangedFlag m r ≤ lastHyperplane m := by
  intro x hx; rw [mem_exch] at hx; rw [mem_hyp]; exact hx.2

theorem key (m r : ℕ) (U : Submodule ℝ (Ambient m)) (h1 : firstLine m ≤ U)
    (h2 : U ≤ lastHyperplane m) :
    finrank ℝ ↥(U ⊓ exchangedFlag m r) = finrank ℝ ↥(U ⊓ oppositeFlag m r) + 1 := by
  have heq : U ⊓ exchangedFlag m r = firstLine m ⊔ (U ⊓ oppositeFlag m r) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨hxU, hxE⟩ := Submodule.mem_inf.mp hx
      rw [mem_exch] at hxE
      rw [Submodule.mem_sup]
      refine ⟨(x.1, 0, 0), (mem_line _).mpr rfl, (0, x.2.1, x.2.2), ?_, ?_⟩
      · refine Submodule.mem_inf.mpr ⟨?_, (mem_opp _).mpr ⟨rfl, hxE.1⟩⟩
        have hy : ((x.1, 0, 0) : Ambient m) ∈ U := h1 ((mem_line _).mpr rfl)
        have : ((0, x.2.1, x.2.2) : Ambient m) = x - (x.1, 0, 0) := by
          ext <;> simp
        rw [this]; exact U.sub_mem hxU hy
      · ext <;> simp
    · apply sup_le
      · intro x hx
        refine Submodule.mem_inf.mpr ⟨h1 hx, ?_⟩
        rw [mem_line] at hx; rw [mem_exch, hx]
        exact ⟨Submodule.zero_mem _, rfl⟩
      · intro x hx
        obtain ⟨hxU, hxO⟩ := Submodule.mem_inf.mp hx
        rw [mem_opp] at hxO
        refine Submodule.mem_inf.mpr ⟨hxU, (mem_exch _).mpr ⟨hxO.2, (mem_hyp _).mp (h2 hxU)⟩⟩
  have hdis : firstLine m ⊓ (U ⊓ oppositeFlag m r) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hl, hx2⟩ := Submodule.mem_inf.mp hx
    obtain ⟨_, ho⟩ := Submodule.mem_inf.mp hx2
    rw [mem_line] at hl; rw [mem_opp] at ho
    rw [Submodule.mem_bot]
    ext
    · exact ho.1
    · rw [hl]; rfl
    · rw [hl]; rfl
  have := Submodule.finrank_sup_add_finrank_inf_eq (firstLine m) (U ⊓ oppositeFlag m r)
  rw [hdis, finrank_bot, add_zero, ← heq, finrank_line] at this
  omega

end OMA.X_arxiv_1910_11149

open OMA.X_arxiv_1910_11149 OMA.S_arxiv_1910_11149 Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149.main := by
  intro m t I
  ext U
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hd, h1, h2, h3⟩
    refine ⟨hd, ?_, fun i => ?_⟩
    · rw [inf_eq_right.mpr h1, finrank_line]
    · rw [key m _ U h1 h2]; have := h3 i; omega
  · rintro ⟨hd, h1, h3⟩
    have hl : firstLine m ≤ U := by
      have hle : U ⊓ firstLine m ≤ firstLine m := inf_le_right
      have := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_line]; exact h1)
      rw [← this]; exact inf_le_left
    have hH : U ≤ lastHyperplane m := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · subst ht
        have := Submodule.eq_of_le_of_finrank_le hl (by rw [finrank_line, hd])
        rw [← this]; intro x hx; rw [mem_line] at hx; rw [mem_hyp, hx]; rfl
      · have hle : U ⊓ exchangedFlag m ((I ⟨t - 1, by omega⟩).val + 1) ≤ U := inf_le_left
        have h4 := h3 ⟨t - 1, by omega⟩
        have := Submodule.eq_of_le_of_finrank_le hle (by rw [hd]; simp at h4; omega)
        rw [← this]; exact inf_le_right.trans (exch_le_hyp _ _)
    refine ⟨hd, hl, hH, fun i => ?_⟩
    have := h3 i
    rw [key m _ U hl hH] at this
    omega
