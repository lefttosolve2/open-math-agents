import OMAStatements.S_arxiv_2009_10909
import Mathlib

open Module in
theorem OMA.schur_aux {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [Module ℂ U] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [Nontrivial U]
    (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U)
    (c : Module.End ℂ U) (d : Module.End ℂ W) (s t : ℝ)
    (hst : OMA.S_arxiv_2009_10909.Stable a b c d s t)
    (φ : Module.End ℂ U) (ψ : Module.End ℂ W)
    (h1 : ∀ i x, ψ (a i x) = a i (φ x)) (h2 : ∀ j y, φ (b j y) = b j (ψ y))
    (h3 : ∀ x, φ (c x) = c (φ x)) (h4 : ∀ y, ψ (d y) = d (ψ y)) :
    ∃ μ : ℂ, (∀ x, φ x = μ • x) ∧ (∀ y, ψ y = μ • y) := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue φ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  refine ⟨μ, ?_⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : U →ₗ[ℂ] U, ∀ x, φ' x = φ x - μ • x :=
    ⟨φ - μ • LinearMap.id, fun x => by simp⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : W →ₗ[ℂ] W, ∀ y, ψ' y = ψ y - μ • y :=
    ⟨ψ - μ • LinearMap.id, fun y => by simp⟩
  have e1 : ∀ i x, ψ' (a i x) = a i (φ' x) := by intro i x; simp [hφ', hψ', h1]
  have e2 : ∀ j y, φ' (b j y) = b j (ψ' y) := by intro j y; simp [hφ', hψ', h2]
  have e3 : ∀ x, φ' (c x) = c (φ' x) := by intro x; simp [hφ', h3]
  have e4 : ∀ y, ψ' (d y) = d (ψ' y) := by intro y; simp [hψ', h4]
  have hv0 : φ' v = 0 := by rw [hφ', hv.apply_eq_smul, sub_self]
  have hkU : LinearMap.ker φ' ≠ ⊥ := by
    intro h
    have hvk : v ∈ LinearMap.ker φ' := LinearMap.mem_ker.2 hv0
    rw [h, Submodule.mem_bot] at hvk
    exact hv.2 hvk
  by_cases hfull : LinearMap.ker φ' = ⊤ ∧ LinearMap.ker ψ' = ⊤
  · constructor
    · intro x
      have hx : x ∈ LinearMap.ker φ' := by rw [hfull.1]; exact Submodule.mem_top
      rw [LinearMap.mem_ker, hφ'] at hx
      exact sub_eq_zero.1 hx
    · intro y
      have hy : y ∈ LinearMap.ker ψ' := by rw [hfull.2]; exact Submodule.mem_top
      rw [LinearMap.mem_ker, hψ'] at hy
      exact sub_eq_zero.1 hy
  · exfalso
    have hK := hst.2 (LinearMap.ker φ') (LinearMap.ker ψ')
      (fun i x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [e1, hx, map_zero])
      (fun j y hy => by rw [LinearMap.mem_ker] at hy ⊢; rw [e2, hy, map_zero])
      (fun x hx => by rw [LinearMap.mem_ker] at hx ⊢; rw [e3, hx, map_zero])
      (fun y hy => by rw [LinearMap.mem_ker] at hy ⊢; rw [e4, hy, map_zero])
      (Or.inl hkU) (by tauto)
    have hne : LinearMap.range φ' ≠ ⊥ ∨ LinearMap.range ψ' ≠ ⊥ := by
      by_contra hh
      push_neg at hh
      exact hfull ⟨LinearMap.ker_eq_top.2 (LinearMap.range_eq_bot.1 hh.1),
        LinearMap.ker_eq_top.2 (LinearMap.range_eq_bot.1 hh.2)⟩
    have hnt : LinearMap.range φ' ≠ ⊤ := fun h =>
      hkU (LinearMap.ker_eq_bot.2 (LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 h)))
    have hI := hst.2 (LinearMap.range φ') (LinearMap.range ψ')
      (fun i x hx => by obtain ⟨z, rfl⟩ := hx; exact ⟨a i z, e1 i z⟩)
      (fun j y hy => by obtain ⟨z, rfl⟩ := hy; exact ⟨b j z, e2 j z⟩)
      (fun x hx => by obtain ⟨z, rfl⟩ := hx; exact ⟨c z, e3 z⟩)
      (fun y hy => by obtain ⟨z, rfl⟩ := hy; exact ⟨d z, e4 z⟩)
      hne (Or.inl hnt)
    have r1 : (finrank ℂ (LinearMap.range φ') : ℝ) + finrank ℂ (LinearMap.ker φ') = finrank ℂ U := by
      exact_mod_cast LinearMap.finrank_range_add_finrank_ker φ'
    have r2 : (finrank ℂ (LinearMap.range ψ') : ℝ) + finrank ℂ (LinearMap.ker ψ') = finrank ℂ W := by
      exact_mod_cast LinearMap.finrank_range_add_finrank_ker ψ'
    have h0 := hst.1
    rw [← r1, ← r2] at h0
    linarith

open Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10909.main := by
  intro U W _ _ _ _ _ _ a b c d s t aba bab ca db hst
  by_contra hcon
  push_neg at hcon
  obtain ⟨hdim, ha, hb⟩ := hcon
  obtain ⟨i0, x0, hx0⟩ : ∃ i x, a i x ≠ 0 := by
    by_contra h
    push_neg at h
    exact ha (funext fun i => LinearMap.ext fun x => by simpa using h i x)
  obtain ⟨j0, y0, hy0⟩ : ∃ j y, b j y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hb (funext fun j => LinearMap.ext fun y => by simpa using h j y)
  haveI : Nontrivial U := ⟨⟨x0, 0, fun h => hx0 (by rw [h, map_zero])⟩⟩
  haveI : Nontrivial W := ⟨⟨a i0 x0, 0, hx0⟩⟩
  have pU : (0 : ℝ) < finrank ℂ U := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := U))
  have pW : (0 : ℝ) < finrank ℂ W := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := W))
  have key : ∀ i j, ∃ μ : ℂ, (∀ x, b j (a i x) = μ • x) ∧ (∀ y, a i (b j y) = μ • y) := by
    intro i j
    exact OMA.schur_aux a b c d s t hst ((b j).comp (a i)) ((a i).comp (b j))
      (fun k x => by simpa using aba i j k x)
      (fun k y => by simpa using bab j i k y)
      (fun x => by simp [db, ca])
      (fun y => by simp [db, ca])
  choose lam hl1 hl2 using key
  by_cases hz : ∀ i j, lam i j = 0
  · have hP : (⨅ i, LinearMap.ker (a i)) ≠ ⊥ := by
      intro hbot
      have hm : b j0 y0 ∈ (⨅ i, LinearMap.ker (a i)) := by
        rw [Submodule.mem_iInf]
        intro i
        rw [LinearMap.mem_ker, hl2 i j0, hz i j0, zero_smul]
      rw [hbot, Submodule.mem_bot] at hm
      exact hy0 hm
    have hQ : (⨅ j, LinearMap.ker (b j)) ≠ ⊥ := by
      intro hbot
      have hm : a i0 x0 ∈ (⨅ j, LinearMap.ker (b j)) := by
        rw [Submodule.mem_iInf]
        intro j
        rw [LinearMap.mem_ker, hl1 i0 j, hz i0 j, zero_smul]
      rw [hbot, Submodule.mem_bot] at hm
      exact hx0 hm
    have h1 := hst.2 (⨅ i, LinearMap.ker (a i)) ⊥
      (fun i x hx => by rw [Submodule.mem_iInf] at hx; simpa using hx i)
      (fun j y hy => by rw [Submodule.mem_bot] at hy; subst hy; simp)
      (fun x hx => by
        rw [Submodule.mem_iInf] at hx ⊢
        intro i
        have h := hx i
        rw [LinearMap.mem_ker] at h ⊢
        rw [← ca, h, map_zero])
      (fun y hy => by rw [Submodule.mem_bot] at hy; subst hy; simp)
      (Or.inl hP) (Or.inr bot_ne_top)
    have h2 := hst.2 ⊥ (⨅ j, LinearMap.ker (b j))
      (fun i x hx => by rw [Submodule.mem_bot] at hx; subst hx; simp)
      (fun j y hy => by rw [Submodule.mem_iInf] at hy; simpa using hy j)
      (fun x hx => by rw [Submodule.mem_bot] at hx; subst hx; simp)
      (fun y hy => by
        rw [Submodule.mem_iInf] at hy ⊢
        intro j
        have h := hy j
        rw [LinearMap.mem_ker] at h ⊢
        rw [← db, h, map_zero])
      (Or.inr hQ) (Or.inl bot_ne_top)
    simp only [finrank_bot, Nat.cast_zero, mul_zero, add_zero, zero_add] at h1 h2
    have hs : s < 0 := by
      by_contra hs
      push_neg at hs
      exact absurd h1 (not_lt.mpr (mul_nonneg hs (Nat.cast_nonneg _)))
    have ht : t < 0 := by
      by_contra ht
      push_neg at ht
      exact absurd h2 (not_lt.mpr (mul_nonneg ht (Nat.cast_nonneg _)))
    have h0 := hst.1
    have := mul_neg_of_neg_of_pos hs pU
    have := mul_neg_of_neg_of_pos ht pW
    linarith
  · push_neg at hz
    obtain ⟨i, j, hij⟩ := hz
    have ainj : Function.Injective (a i) := by
      intro x y hxy
      have h1 := hl1 i j x
      rw [hxy] at h1
      exact smul_right_injective U hij (h1.symm.trans (hl1 i j y))
    have binj : Function.Injective (b j) := by
      intro x y hxy
      have h1 := hl2 i j x
      rw [hxy] at h1
      exact smul_right_injective W hij (h1.symm.trans (hl2 i j y))
    have hUW : finrank ℂ U = finrank ℂ W :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective ainj)
        (LinearMap.finrank_le_finrank_of_injective binj)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue c
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hcx : c x = μ • x := hx.apply_eq_smul
    have hxne : x ≠ 0 := hx.2
    have hax : a i x ≠ 0 := fun h => hxne (ainj (by rw [h, map_zero]))
    have hak : ∀ k, a k x = (lam k j / lam i j) • a i x := by
      intro k
      have h1 : lam i j • a k x = lam k j • a i x := by
        rw [← (a k).map_smul, ← hl1 i j x, aba k j i x, hl1 k j x, (a i).map_smul]
      rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hij, one_smul]
    have hPQ := hst.2 (Submodule.span ℂ {x}) (Submodule.span ℂ {a i x})
      (fun k z hz => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
        rw [map_smul, hak k, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (fun k y hy => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
        rw [map_smul, hl1 i k x, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (fun z hz => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
        rw [map_smul, hcx, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (fun y hy => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
        rw [map_smul, ca, hcx, map_smul, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Or.inl (fun h => hxne (by
        have hm := Submodule.mem_span_singleton_self (R := ℂ) x
        rw [h, Submodule.mem_bot] at hm
        exact hm)))
    rw [finrank_span_singleton hxne, finrank_span_singleton hax] at hPQ
    have hst0 := hst.1
    rw [hUW] at hst0
    have hsum : s + t = 0 := by
      have h : (s + t) * (finrank ℂ W : ℝ) = 0 := by linarith
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h pW.ne'
    by_cases htop : Submodule.span ℂ {x} = ⊤ ∧ Submodule.span ℂ {a i x} = ⊤
    · refine hdim ?_ ?_
      · rw [← finrank_top ℂ U, ← htop.1, finrank_span_singleton hxne]
      · rw [← finrank_top ℂ W, ← htop.2, finrank_span_singleton hax]
    · have h := hPQ (by tauto)
      simp only [Nat.cast_one, mul_one] at h
      linarith
