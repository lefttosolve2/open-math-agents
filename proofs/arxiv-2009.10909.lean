import OMAStatements.S_arxiv_2009_10909
import Mathlib

namespace OMA.X_arxiv_2009_10909
open Module OMA.S_arxiv_2009_10909

variable {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module ℂ U] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

lemma schur (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U) (c : End ℂ U) (d : End ℂ W)
    (s t : ℝ) (hS : Stable a b c d s t) (ψU : End ℂ U) (ψW : End ℂ W)
    (ha : ∀ i x, ψW (a i x) = a i (ψU x)) (hb : ∀ i y, ψU (b i y) = b i (ψW y))
    (hc : ∀ x, ψU (c x) = c (ψU x)) (hd : ∀ y, ψW (d y) = d (ψW y))
    (hk : LinearMap.ker ψU ≠ ⊥) : ψU = 0 ∧ ψW = 0 := by
  obtain ⟨h0, hst⟩ := hS
  have rnU := LinearMap.finrank_range_add_finrank_ker ψU
  have rnW := LinearMap.finrank_range_add_finrank_ker ψW
  by_cases htop : LinearMap.ker ψU = ⊤ ∧ LinearMap.ker ψW = ⊤
  · exact ⟨LinearMap.ker_eq_top.mp htop.1, LinearMap.ker_eq_top.mp htop.2⟩
  exfalso
  have hK := hst (LinearMap.ker ψU) (LinearMap.ker ψW)
    (fun i x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [ha, hx, map_zero])
    (fun i y hy => by rw [LinearMap.mem_ker] at hy ⊢; rw [hb, hy, map_zero])
    (fun x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [hc, hx, map_zero])
    (fun y hy => by rw [LinearMap.mem_ker] at hy ⊢; rw [hd, hy, map_zero])
    (Or.inl hk) (by tauto)
  have hsum : s * (finrank ℂ (LinearMap.range ψU) : ℝ) + t * finrank ℂ (LinearMap.range ψW) +
      (s * finrank ℂ (LinearMap.ker ψU) + t * finrank ℂ (LinearMap.ker ψW)) = 0 := by
    rw [← h0, ← rnU, ← rnW]; push_cast; ring
  have hI_ne : LinearMap.range ψU ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at rnU
    exact hk (Submodule.finrank_eq_zero.mp (by omega))
  by_cases hI0 : LinearMap.range ψU = ⊥ ∧ LinearMap.range ψW = ⊥
  · rw [hI0.1, hI0.2, finrank_bot, finrank_bot] at hsum
    push_cast at hsum
    linarith
  · have hI := hst (LinearMap.range ψU) (LinearMap.range ψW)
      (fun i x hx => by
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hx
        exact LinearMap.mem_range.mpr ⟨a i z, ha i z⟩)
      (fun i y hy => by
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
        exact LinearMap.mem_range.mpr ⟨b i z, hb i z⟩)
      (fun x hx => by
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hx
        exact LinearMap.mem_range.mpr ⟨c z, hc z⟩)
      (fun y hy => by
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
        exact LinearMap.mem_range.mpr ⟨d z, hd z⟩)
      (by tauto) (Or.inl hI_ne)
    linarith

lemma scalar (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U) (c : End ℂ U) (d : End ℂ W)
    (s t : ℝ) (hS : Stable a b c d s t) [Nontrivial U]
    (aba : ∀ i j j' x, a i (b j (a j' x)) = a j' (b j (a i x)))
    (bab : ∀ i j j' y, b i (a j (b j' y)) = b j' (a j (b i y)))
    (ca : ∀ i x, d (a i x) = a i (c x))
    (db : ∀ j y, c (b j y) = b j (d y)) (i j : Fin 2) :
    ∃ μ : ℂ, (∀ x, b j (a i x) = μ • x) ∧ (∀ y, a i (b j y) = μ • y) := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((b j).comp (a i))
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at hμ
  have := schur a b c d s t hS ((b j).comp (a i) - μ • 1) ((a i).comp (b j) - μ • 1)
    (fun k x => by simp [aba i j k])
    (fun k y => by simp [bab j i k])
    (fun x => by simp [db, ca])
    (fun y => by simp [db, ca]) hμ
  refine ⟨μ, fun x => ?_, fun y => ?_⟩
  · have h := congrArg (fun f => f x) this.1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Module.End.one_apply, LinearMap.zero_apply] at h
    exact sub_eq_zero.mp h
  · have h := congrArg (fun f => f y) this.2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Module.End.one_apply, LinearMap.zero_apply] at h
    exact sub_eq_zero.mp h

end OMA.X_arxiv_2009_10909

open OMA.S_arxiv_2009_10909 OMA.X_arxiv_2009_10909 Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10909.main := by
  intro U W _ _ _ _ _ _ a b c d s t aba bab ca db hS
  by_cases hU : Nontrivial U
  swap
  · right; left
    rw [not_nontrivial_iff_subsingleton] at hU
    funext i; ext x; rw [Subsingleton.elim x 0]; simp
  by_cases hW : Nontrivial W
  swap
  · right; right
    rw [not_nontrivial_iff_subsingleton] at hW
    funext i; ext x; rw [Subsingleton.elim x 0]; simp
  by_cases ha0 : a = 0
  · right; left; exact ha0
  by_cases hb0 : b = 0
  · right; right; exact hb0
  left
  have hn : 1 ≤ finrank ℂ U := Module.finrank_pos
  have hm : 1 ≤ finrank ℂ W := Module.finrank_pos
  obtain ⟨h0, hst⟩ := id hS
  choose μ hμ1 hμ2 using scalar a b c d s t hS aba bab ca db
  by_cases hall : ∀ i j, μ i j = 0
  · exfalso
    obtain ⟨i0, x0, hx0⟩ : ∃ i x, a i x ≠ 0 := by
      by_contra h; push Not at h; apply ha0; funext i; ext x; simp [h i x]
    obtain ⟨j0, y0, hy0⟩ : ∃ j y, b j y ≠ 0 := by
      by_contra h; push Not at h; apply hb0; funext i; ext x; simp [h i x]
    have Qmem : ∀ i x, a i x ∈ LinearMap.range ((a 0).coprod (a 1)) := by
      intro i x
      fin_cases i
      · exact ⟨(x, 0), by simp⟩
      · exact ⟨(0, x), by simp⟩
    have Pmem : ∀ i y, b i y ∈ LinearMap.range ((b 0).coprod (b 1)) := by
      intro i y
      fin_cases i
      · exact ⟨(y, 0), by simp⟩
      · exact ⟨(0, y), by simp⟩
    have hQ := hst ⊥ (LinearMap.range ((a 0).coprod (a 1)))
      (fun i x hx => by rw [Submodule.mem_bot] at hx; rw [hx, map_zero]; exact Submodule.zero_mem _)
      (fun i y hy => by
        obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hy
        rw [Submodule.mem_bot]
        simp [hμ1, hall])
      (fun x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
      (fun y hy => by
        obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hy
        exact ⟨(c p.1, c p.2), by simp [ca]⟩)
      (Or.inr (fun h => hx0 (by
        have := Qmem i0 x0; rw [h, Submodule.mem_bot] at this; exact this)))
      (Or.inl (fun h => by
        have := (Submodule.eq_bot_iff _).mp h.symm (Classical.choose (exists_ne (0 : U)))
          Submodule.mem_top
        exact Classical.choose_spec (exists_ne (0 : U)) this))
    have hP := hst (LinearMap.range ((b 0).coprod (b 1))) ⊥
      (fun i x hx => by
        obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hx
        rw [Submodule.mem_bot]
        simp [hμ2, hall])
      (fun i y hy => by rw [Submodule.mem_bot] at hy; rw [hy, map_zero]; exact Submodule.zero_mem _)
      (fun x hx => by
        obtain ⟨p, rfl⟩ := LinearMap.mem_range.mp hx
        exact ⟨(d p.1, d p.2), by simp [db]⟩)
      (fun y hy => by rw [Submodule.mem_bot] at hy ⊢; rw [hy, map_zero])
      (Or.inl (fun h => hy0 (by
        have := Pmem j0 y0; rw [h, Submodule.mem_bot] at this; exact this)))
      (Or.inr (fun h => by
        have := (Submodule.eq_bot_iff _).mp h.symm (Classical.choose (exists_ne (0 : W)))
          Submodule.mem_top
        exact Classical.choose_spec (exists_ne (0 : W)) this))
    rw [finrank_bot] at hQ hP
    push_cast at hQ hP
    have hq : (0 : ℝ) ≤ finrank ℂ (LinearMap.range ((a 0).coprod (a 1))) := Nat.cast_nonneg _
    have hp : (0 : ℝ) ≤ finrank ℂ (LinearMap.range ((b 0).coprod (b 1))) := Nat.cast_nonneg _
    have hnR : (1 : ℝ) ≤ finrank ℂ U := by exact_mod_cast hn
    have hmR : (1 : ℝ) ≤ finrank ℂ W := by exact_mod_cast hm
    have ht : t < 0 := by
      by_contra h; push Not at h; nlinarith
    have hs : s < 0 := by
      by_contra h; push Not at h; nlinarith
    nlinarith
  · push Not at hall
    obtain ⟨i0, j0, hμ0⟩ := hall
    have hinjA : Function.Injective (a i0) := by
      intro x y h
      have := congrArg (b j0) h
      rw [hμ1, hμ1] at this
      exact smul_right_injective U hμ0 this
    have hinjB : Function.Injective (b j0) := by
      intro x y h
      have := congrArg (a i0) h
      rw [hμ2, hμ2] at this
      exact smul_right_injective W hμ0 this
    have hnm : finrank ℂ U = finrank ℂ W :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective hinjA)
        (LinearMap.finrank_le_finrank_of_injective hinjB)
    by_cases hn1 : finrank ℂ U = 1
    · exact ⟨hn1, hnm ▸ hn1⟩
    exfalso
    obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue c
    obtain ⟨u, hu, hu0⟩ := hν.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hu
    obtain ⟨κ, hκ⟩ := Module.End.exists_eigenvalue d
    obtain ⟨w, hw, hw0⟩ := hκ.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hw
    have hA := hst (ℂ ∙ u) (Submodule.span ℂ {a 0 u, a 1 u})
      (fun i x hx => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul]
        apply Submodule.smul_mem
        fin_cases i
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp))
      (fun i y hy => by
        obtain ⟨r1, r2, rfl⟩ := Submodule.mem_span_pair.mp hy
        rw [Submodule.mem_span_singleton]
        exact ⟨r1 * μ 0 i + r2 * μ 1 i, by simp [hμ1, smul_smul, add_smul]⟩)
      (fun x hx => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [Submodule.mem_span_singleton]
        exact ⟨r * ν, by rw [map_smul, hu, smul_smul]⟩)
      (fun y hy => by
        obtain ⟨r1, r2, rfl⟩ := Submodule.mem_span_pair.mp hy
        rw [Submodule.mem_span_pair]
        exact ⟨r1 * ν, r2 * ν, by simp [ca, hu, smul_smul]⟩)
      (Or.inl (by simpa using hu0))
      (Or.inl (fun h => by
        have := congrArg (fun P : Submodule ℂ U => finrank ℂ P) h
        simp only [finrank_span_singleton hu0, finrank_top] at this
        exact hn1 this.symm))
    have hB := hst (Submodule.span ℂ {b 0 w, b 1 w}) (ℂ ∙ w)
      (fun i x hx => by
        obtain ⟨r1, r2, rfl⟩ := Submodule.mem_span_pair.mp hx
        rw [Submodule.mem_span_singleton]
        exact ⟨r1 * μ i 0 + r2 * μ i 1, by simp [hμ2, smul_smul, add_smul]⟩)
      (fun i y hy => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [map_smul]
        apply Submodule.smul_mem
        fin_cases i
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp))
      (fun x hx => by
        obtain ⟨r1, r2, rfl⟩ := Submodule.mem_span_pair.mp hx
        rw [Submodule.mem_span_pair]
        exact ⟨r1 * κ, r2 * κ, by simp [db, hw, smul_smul]⟩)
      (fun y hy => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [Submodule.mem_span_singleton]
        exact ⟨r * κ, by rw [map_smul, hw, smul_smul]⟩)
      (Or.inr (by simpa using hw0))
      (Or.inr (fun h => by
        have := congrArg (fun P : Submodule ℂ W => finrank ℂ P) h
        simp only [finrank_span_singleton hw0, finrank_top] at this
        exact hn1 (hnm.trans this.symm)))
    have hq : 1 ≤ finrank ℂ (Submodule.span ℂ {a 0 u, a 1 u}) := by
      apply Submodule.one_le_finrank_iff.mpr
      intro h
      have hmem : a i0 u ∈ Submodule.span ℂ {a 0 u, a 1 u} := by
        fin_cases i0
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      rw [h, Submodule.mem_bot] at hmem
      have := hμ1 i0 j0 u
      rw [hmem, map_zero] at this
      exact hu0 (smul_right_injective U hμ0 (this.symm.trans (smul_zero _).symm))
    have hp : 1 ≤ finrank ℂ (Submodule.span ℂ {b 0 w, b 1 w}) := by
      apply Submodule.one_le_finrank_iff.mpr
      intro h
      have hmem : b j0 w ∈ Submodule.span ℂ {b 0 w, b 1 w} := by
        fin_cases j0
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
      rw [h, Submodule.mem_bot] at hmem
      have := hμ2 i0 j0 w
      rw [hmem, map_zero] at this
      exact hw0 (smul_right_injective W hμ0 (this.symm.trans (smul_zero _).symm))
    rw [finrank_span_singleton hu0] at hA
    rw [finrank_span_singleton hw0] at hB
    rw [hnm] at h0
    have hqR : (1 : ℝ) ≤ finrank ℂ (Submodule.span ℂ {a 0 u, a 1 u}) := by exact_mod_cast hq
    have hpR : (1 : ℝ) ≤ finrank ℂ (Submodule.span ℂ {b 0 w, b 1 w}) := by exact_mod_cast hp
    have hmR : (1 : ℝ) ≤ finrank ℂ W := by exact_mod_cast hm
    push_cast at hA hB
    have hst' : s = -t := by
      have : (s + t) * finrank ℂ W = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    subst hst'
    have ht1 : t < 0 := by
      by_contra h; push Not at h; nlinarith [mul_nonneg h (sub_nonneg.mpr hqR)]
    have ht2 : 0 < t := by
      by_contra h; push Not at h; nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hpR)]
    linarith
