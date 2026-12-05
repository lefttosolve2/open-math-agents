import OMAStatements.S_arxiv_2009_10909
import Mathlib

/-!
Schur-type dichotomy: an endomorphism pair commuting with the representation has its kernel
pair and range pair invariant, so stability forces it to be zero or injective; over ℂ such
pairs are scalars. The compositions `b j ∘ a i` are then scalars. If all vanish, the ranges
of `b j0` and `a i0` give subrepresentations forcing `s < 0` and `t < 0`. Otherwise some
`a i` is an isomorphism, `s + t = 0`, and the span of one vector gives a one-dimensional
subrepresentation, which must be everything.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10909.main := by
  intro U W _ _ _ _ _ _ a b c d s t aba bab ca db hStable
  obtain ⟨hst, hstab⟩ := hStable
  have lemS : ∀ (φ : Module.End ℂ U) (ψ : Module.End ℂ W),
      (∀ k x, a k (φ x) = ψ (a k x)) → (∀ k y, b k (ψ y) = φ (b k y)) →
      (∀ x, c (φ x) = φ (c x)) → (∀ y, d (ψ y) = ψ (d y)) →
      (φ = 0 ∧ ψ = 0) ∨ (Function.Injective φ ∧ Function.Injective ψ) := by
    intro φ ψ h1 h2 h3 h4
    have hK := hstab (LinearMap.ker φ) (LinearMap.ker ψ)
      (fun k x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [← h1, hx, map_zero])
      (fun k y hy => by
        rw [LinearMap.mem_ker] at hy ⊢
        rw [← h2, hy, map_zero])
      (fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [← h3, hx, map_zero])
      (fun y hy => by
        rw [LinearMap.mem_ker] at hy ⊢
        rw [← h4, hy, map_zero])
    have hR := hstab (LinearMap.range φ) (LinearMap.range ψ)
      (fun k x hx => by
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hx
        rw [h1]
        exact LinearMap.mem_range_self _ _)
      (fun k y hy => by
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
        rw [h2]
        exact LinearMap.mem_range_self _ _)
      (fun x hx => by
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hx
        rw [h3]
        exact LinearMap.mem_range_self _ _)
      (fun y hy => by
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
        rw [h4]
        exact LinearMap.mem_range_self _ _)
    have r1 := LinearMap.finrank_range_add_finrank_ker φ
    have r2 := LinearMap.finrank_range_add_finrank_ker ψ
    have e1 : (Module.finrank ℂ (LinearMap.range φ) : ℝ) + Module.finrank ℂ (LinearMap.ker φ)
        = Module.finrank ℂ U := by exact_mod_cast r1
    have e2 : (Module.finrank ℂ (LinearMap.range ψ) : ℝ) + Module.finrank ℂ (LinearMap.ker ψ)
        = Module.finrank ℂ W := by exact_mod_cast r2
    have hsum : (s * Module.finrank ℂ (LinearMap.ker φ) + t * Module.finrank ℂ (LinearMap.ker ψ))
        + (s * Module.finrank ℂ (LinearMap.range φ) + t * Module.finrank ℂ (LinearMap.range ψ))
        = 0 := by
      linear_combination s * e1 + t * e2 + hst
    by_cases hk1 : LinearMap.ker φ = ⊥ ∧ LinearMap.ker ψ = ⊥
    · right
      exact ⟨LinearMap.ker_eq_bot.mp hk1.1, LinearMap.ker_eq_bot.mp hk1.2⟩
    by_cases hk2 : LinearMap.ker φ = ⊤ ∧ LinearMap.ker ψ = ⊤
    · left
      exact ⟨LinearMap.ker_eq_top.mp hk2.1, LinearMap.ker_eq_top.mp hk2.2⟩
    exfalso
    have hKneg := hK (not_and_or.mp hk1) (not_and_or.mp hk2)
    by_cases hr1 : LinearMap.range φ = ⊥ ∧ LinearMap.range ψ = ⊥
    · have f1 : Module.finrank ℂ (LinearMap.range φ) = 0 := Submodule.finrank_eq_zero.mpr hr1.1
      have f2 : Module.finrank ℂ (LinearMap.range ψ) = 0 := Submodule.finrank_eq_zero.mpr hr1.2
      rw [f1, f2] at hsum
      norm_num at hsum
      linarith
    by_cases hr2 : LinearMap.range φ = ⊤ ∧ LinearMap.range ψ = ⊤
    · have f1 : Module.finrank ℂ (LinearMap.range φ) = Module.finrank ℂ U := by
        rw [hr2.1, finrank_top]
      have f2 : Module.finrank ℂ (LinearMap.range ψ) = Module.finrank ℂ W := by
        rw [hr2.2, finrank_top]
      rw [f1, f2] at hsum
      linarith
    have hRneg := hR (not_and_or.mp hr1) (not_and_or.mp hr2)
    linarith
  have lemS' : ∀ (φ : Module.End ℂ U) (ψ : Module.End ℂ W), Nontrivial U →
      (∀ k x, a k (φ x) = ψ (a k x)) → (∀ k y, b k (ψ y) = φ (b k y)) →
      (∀ x, c (φ x) = φ (c x)) → (∀ y, d (ψ y) = ψ (d y)) →
      ∃ μ : ℂ, (∀ x, φ x = μ • x) ∧ (∀ y, ψ y = μ • y) := by
    intro φ ψ hU h1 h2 h3 h4
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue φ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have key := lemS (φ - μ • 1) (ψ - μ • 1)
      (fun k x => by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
          map_smul, h1])
      (fun k y => by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
          map_smul, h2])
      (fun x => by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
          map_smul, h3])
      (fun y => by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
          map_smul, h4])
    rcases key with ⟨k1, k2⟩ | ⟨i1, _⟩
    · refine ⟨μ, fun x => ?_, fun y => ?_⟩
      · have := LinearMap.congr_fun k1 x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          LinearMap.zero_apply, sub_eq_zero] at this
        exact this
      · have := LinearMap.congr_fun k2 y
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          LinearMap.zero_apply, sub_eq_zero] at this
        exact this
    · exfalso
      apply hv.2
      apply i1
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_zero,
        hv.apply_eq_smul, sub_self]
  by_cases ha : a = 0
  · right; left; exact ha
  by_cases hb : b = 0
  · right; right; exact hb
  obtain ⟨i0, x0, hx0⟩ : ∃ i x, a i x ≠ 0 := by
    by_contra hcon
    exact ha (funext fun i => LinearMap.ext fun x => by
      by_contra hne
      exact hcon ⟨i, x, hne⟩)
  obtain ⟨j0, y0, hy0⟩ : ∃ j y, b j y ≠ 0 := by
    by_contra hcon
    exact hb (funext fun j => LinearMap.ext fun y => by
      by_contra hne
      exact hcon ⟨j, y, hne⟩)
  have hx0' : x0 ≠ 0 := fun h => hx0 (by rw [h, map_zero])
  have hy0' : y0 ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  have hU : Nontrivial U := ⟨⟨x0, 0, hx0'⟩⟩
  have hW : Nontrivial W := ⟨⟨y0, 0, hy0'⟩⟩
  have hUpos : 0 < Module.finrank ℂ U := Module.finrank_pos
  have hWpos : 0 < Module.finrank ℂ W := Module.finrank_pos
  have hUposR : (0 : ℝ) < Module.finrank ℂ U := by exact_mod_cast hUpos
  have hWposR : (0 : ℝ) < Module.finrank ℂ W := by exact_mod_cast hWpos
  have hμ : ∀ i j, ∃ μ : ℂ, (∀ x, b j (a i x) = μ • x) ∧ (∀ y, a i (b j y) = μ • y) := by
    intro i j
    obtain ⟨μ, h1, h2⟩ := lemS' ((b j).comp (a i)) ((a i).comp (b j)) hU
      (fun k x => by simp only [LinearMap.comp_apply]; exact aba k j i x)
      (fun k y => by simp only [LinearMap.comp_apply]; exact bab k i j y)
      (fun x => by simp only [LinearMap.comp_apply]; rw [db, ca])
      (fun y => by simp only [LinearMap.comp_apply]; rw [ca, db])
    exact ⟨μ, h1, h2⟩
  choose μ hμ1 hμ2 using hμ
  by_cases hall : ∀ i j, μ i j = 0
  · exfalso
    have hA := hstab (LinearMap.range (b j0)) ⊥
      (fun k x hx => by
        obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
        rw [Submodule.mem_bot, hμ2, hall, zero_smul])
      (fun k y hy => by
        rw [Submodule.mem_bot] at hy
        rw [hy, map_zero]
        exact Submodule.zero_mem _)
      (fun x hx => by
        obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
        rw [db]
        exact LinearMap.mem_range_self _ _)
      (fun y hy => by
        rw [Submodule.mem_bot] at hy ⊢
        rw [hy, map_zero])
      (Or.inl (fun h => by
        have hm : b j0 y0 ∈ LinearMap.range (b j0) := LinearMap.mem_range_self _ _
        rw [h, Submodule.mem_bot] at hm
        exact hy0 hm))
      (Or.inr bot_ne_top)
    have hB := hstab ⊥ (LinearMap.range (a i0))
      (fun k x hx => by
        rw [Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact Submodule.zero_mem _)
      (fun k y hy => by
        obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
        rw [Submodule.mem_bot, hμ1, hall, zero_smul])
      (fun x hx => by
        rw [Submodule.mem_bot] at hx ⊢
        rw [hx, map_zero])
      (fun y hy => by
        obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
        rw [ca]
        exact LinearMap.mem_range_self _ _)
      (Or.inr (fun h => by
        have hm : a i0 x0 ∈ LinearMap.range (a i0) := LinearMap.mem_range_self _ _
        rw [h, Submodule.mem_bot] at hm
        exact hx0 hm))
      (Or.inl bot_ne_top)
    rw [finrank_bot] at hA hB
    have n1 : (1 : ℝ) ≤ Module.finrank ℂ (LinearMap.range (b j0)) := by
      have : 1 ≤ Module.finrank ℂ (LinearMap.range (b j0)) :=
        Submodule.one_le_finrank_iff.mpr (fun h => by
          have hm : b j0 y0 ∈ LinearMap.range (b j0) := LinearMap.mem_range_self _ _
          rw [h, Submodule.mem_bot] at hm
          exact hy0 hm)
      exact_mod_cast this
    have n2 : (1 : ℝ) ≤ Module.finrank ℂ (LinearMap.range (a i0)) := by
      have : 1 ≤ Module.finrank ℂ (LinearMap.range (a i0)) :=
        Submodule.one_le_finrank_iff.mpr (fun h => by
          have hm : a i0 x0 ∈ LinearMap.range (a i0) := LinearMap.mem_range_self _ _
          rw [h, Submodule.mem_bot] at hm
          exact hx0 hm)
      exact_mod_cast this
    push_cast at hA hB
    have hs : s < 0 := by nlinarith
    have ht : t < 0 := by nlinarith
    nlinarith
  · simp only [not_forall] at hall
    obtain ⟨i, j, hm⟩ := hall
    have inj : Function.Injective (a i) := by
      intro x1 x2 h
      have h' := congrArg (b j) h
      rw [hμ1, hμ1] at h'
      exact smul_right_injective U hm h'
    have surj : Function.Surjective (a i) := by
      intro y
      exact ⟨(μ i j)⁻¹ • b j y, by rw [map_smul, hμ2, smul_smul, inv_mul_cancel₀ hm, one_smul]⟩
    have hUW : Module.finrank ℂ U = Module.finrank ℂ W :=
      LinearEquiv.finrank_eq (LinearEquiv.ofBijective (a i) ⟨inj, surj⟩)
    rw [← hUW] at hst
    have hst0 : s + t = 0 := by
      have h := mul_eq_zero.mp
        (show (s + t) * (Module.finrank ℂ U : ℝ) = 0 by linear_combination hst)
      rcases h with h | h
      · exact h
      · exact absurd h hUposR.ne'
    obtain ⟨γ, hc, hd⟩ := lemS' c d hU (fun k x => (ca k x).symm) (fun k y => (db k y).symm)
      (fun _ => rfl) (fun _ => rfl)
    have hai : a i x0 ≠ 0 := fun h => hx0' (inj (by rw [h, map_zero]))
    have hP := hstab (Submodule.span ℂ {x0}) (Submodule.span ℂ {a i x0})
      (fun k x hx => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [Submodule.mem_span_singleton]
        have e : a k x0 = ((μ i j)⁻¹ * μ k j) • a i x0 := by
          have h1 := hμ2 k j (a i x0)
          rw [hμ1, map_smul] at h1
          rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hm, one_smul]
        exact ⟨r * ((μ i j)⁻¹ * μ k j), by rw [map_smul, e, smul_smul]⟩)
      (fun k y hy => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [Submodule.mem_span_singleton]
        exact ⟨r * μ i k, by rw [map_smul, hμ1, smul_smul]⟩)
      (fun x hx => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [Submodule.mem_span_singleton]
        exact ⟨r * γ, by rw [map_smul, hc, smul_smul]⟩)
      (fun y hy => by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [Submodule.mem_span_singleton]
        exact ⟨r * γ, by rw [map_smul, hd, smul_smul]⟩)
      (Or.inl (by rw [Ne, Submodule.span_singleton_eq_bot]; exact hx0'))
    have f1 : ((Module.finrank ℂ (Submodule.span ℂ {x0}) : ℕ) : ℝ) = 1 := by
      exact_mod_cast finrank_span_singleton hx0'
    have f2 : ((Module.finrank ℂ (Submodule.span ℂ {a i x0}) : ℕ) : ℝ) = 1 := by
      exact_mod_cast finrank_span_singleton hai
    by_cases htop : Submodule.span ℂ {x0} = ⊤ ∧ Submodule.span ℂ {a i x0} = ⊤
    · left
      have g1 := finrank_span_singleton (K := ℂ) hx0'
      have g2 := finrank_span_singleton (K := ℂ) hai
      rw [htop.1, finrank_top] at g1
      rw [htop.2, finrank_top] at g2
      exact ⟨g1, g2⟩
    · exfalso
      have h := hP (not_and_or.mp htop)
      rw [f1, f2] at h
      linarith
