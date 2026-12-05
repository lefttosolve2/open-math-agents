import OMAStatements.S_arxiv_1910_11149
import Mathlib

/-!
Dimension counting. Left to right: the first line F meets every opposite-flag piece W = U ⊓ O r
trivially, and W ⊔ F lies in U ⊓ X r, so the dimension goes up by one. Right to left: F ≤ U
because F is a line meeting U in dimension one; U lies in the hyperplane because some U ⊓ X r is
all of U (or U = F when t = 0); and the kernel of the first coordinate on U ⊓ X r has codimension
at most one and lies in U ⊓ O r.
-/

open OMA.S_arxiv_1910_11149 in
open Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149.main := by
  intro m t I
  have hFm : ∀ v : Ambient m, v ∈ firstLine m ↔ v.2.1 = 0 ∧ v.2.2 = 0 := by
    intro v
    rw [firstLine, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      simp
    · rintro ⟨h1, h2⟩
      refine ⟨v.1, ?_⟩
      rcases v with ⟨a, b, d⟩
      dsimp only at h1 h2
      subst h1 h2
      simp
  have hOm : ∀ (r : ℕ) (v : Ambient m), v ∈ oppositeFlag m r ↔ v.1 = 0 ∧ v.2.1 ∈ middleFlag m r := by
    intro r v
    simp [oppositeFlag, Submodule.mem_prod]
  have hXm : ∀ (r : ℕ) (v : Ambient m),
      v ∈ exchangedFlag m r ↔ v.2.1 ∈ middleFlag m r ∧ v.2.2 = 0 := by
    intro r v
    simp [exchangedFlag, Submodule.mem_prod]
  have hHm : ∀ v : Ambient m, v ∈ lastHyperplane m ↔ v.2.2 = 0 := by
    intro v
    simp [lastHyperplane, Submodule.mem_prod]
  have hFX : ∀ r, firstLine m ≤ exchangedFlag m r := by
    intro r v hv
    obtain ⟨h1, h2⟩ := (hFm v).1 hv
    refine (hXm r v).2 ⟨?_, h2⟩
    rw [h1]
    exact (middleFlag m r).zero_mem
  have hXH : ∀ r, exchangedFlag m r ≤ lastHyperplane m := fun r v hv =>
    (hHm v).2 ((hXm r v).1 hv).2
  have hOHX : ∀ r (v : Ambient m), v ∈ oppositeFlag m r → v ∈ lastHyperplane m →
      v ∈ exchangedFlag m r := fun r v h1 h2 =>
    (hXm r v).2 ⟨((hOm r v).1 h1).2, (hHm v).1 h2⟩
  have hXO : ∀ r (v : Ambient m), v ∈ exchangedFlag m r → v.1 = 0 → v ∈ oppositeFlag m r :=
    fun r v h1 h2 => (hOm r v).2 ⟨h2, ((hXm r v).1 h1).1⟩
  have hOF : ∀ r, oppositeFlag m r ⊓ firstLine m = ⊥ := by
    intro r
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf] at hv
    rw [Submodule.mem_bot]
    obtain ⟨h1, -⟩ := (hOm r v).1 hv.1
    obtain ⟨h2, h3⟩ := (hFm v).1 hv.2
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hFr : finrank ℝ (firstLine m) = 1 := by
    rw [firstLine]
    apply finrank_span_singleton
    intro h
    have := congrArg Prod.fst h
    simp at this
  ext U
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hd, hFU, hUH, hI⟩
    refine ⟨hd, ?_, ?_⟩
    · rw [inf_eq_right.mpr hFU, hFr]
    · intro i
      have h1 := hI i
      have hle : (U ⊓ oppositeFlag m ((I i).val + 1)) ⊔ firstLine m ≤
          U ⊓ exchangedFlag m ((I i).val + 1) := by
        refine sup_le (le_inf inf_le_left ?_) (le_inf hFU (hFX _))
        intro v hv
        exact hOHX _ v hv.2 (hUH hv.1)
      have hbot : (U ⊓ oppositeFlag m ((I i).val + 1)) ⊓ firstLine m = ⊥ := by
        rw [eq_bot_iff, ← hOF ((I i).val + 1)]
        exact inf_le_inf_right _ inf_le_right
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq
        (U ⊓ oppositeFlag m ((I i).val + 1)) (firstLine m)
      rw [hbot, finrank_bot, hFr] at h2
      have h3 := Submodule.finrank_mono hle
      omega
  · rintro ⟨hd, hF1, hI⟩
    have hFU : firstLine m ≤ U := by
      have : U ⊓ firstLine m = firstLine m :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [hFr]; exact hF1)
      exact inf_eq_right.mp this
    refine ⟨hd, hFU, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos t with ht | ht
      · have : firstLine m = U :=
          Submodule.eq_of_le_of_finrank_le hFU (by rw [hd, hFr]; omega)
        rw [← this]
        exact (hFX 0).trans (hXH 0)
      · obtain ⟨i, hi⟩ : ∃ i : Fin t, i.val = t - 1 := ⟨⟨t - 1, by omega⟩, rfl⟩
        have h1 := hI i
        have : U ⊓ exchangedFlag m ((I i).val + 1) = U :=
          Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [hd]; omega)
        rw [← this]
        exact inf_le_right.trans (hXH _)
    · intro i
      have h1 := hI i
      set Y := U ⊓ exchangedFlag m ((I i).val + 1) with hY
      let φ : Y →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ((Fin m → ℝ) × ℝ)).comp Y.subtype
      have h2 := LinearMap.finrank_range_add_finrank_ker φ
      have h3 : finrank ℝ (LinearMap.range φ) ≤ 1 := by
        have := Submodule.finrank_le (LinearMap.range φ)
        rwa [Module.finrank_self] at this
      have h4 := Submodule.finrank_map_subtype_eq Y (LinearMap.ker φ)
      have h5 : (LinearMap.ker φ).map Y.subtype ≤ U ⊓ oppositeFlag m ((I i).val + 1) := by
        rintro v ⟨y, hy, rfl⟩
        have hy' : (y : Ambient m).1 = 0 := LinearMap.mem_ker.mp hy
        have hyY : (y : Ambient m) ∈ U ⊓ exchangedFlag m ((I i).val + 1) := y.2
        exact ⟨hyY.1, hXO _ _ hyY.2 hy'⟩
      have h6 := Submodule.finrank_mono h5
      omega
