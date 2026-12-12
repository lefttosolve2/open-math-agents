import OMAStatements.S_mo_162697
import Mathlib
open OMA.S_mo_162697

theorem OMA.S_mo_162697.zero_left {V : Type} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (hB : IsSymmBilinear B) (y : V) : B 0 y = 0 := by
  have := hB.2.1 0 0 y
  simpa using this

theorem OMA.S_mo_162697.nonneg {V : Type} [AddCommGroup V] [Module ℝ V] {B : V → V → ℝ}
    (hB : IsSymmBilinear B) (hP : IsPosDef B) (x : V) : 0 ≤ B x x := by
  by_cases hx : x = 0
  · rw [hx, OMA.S_mo_162697.zero_left hB]
  · exact (hP x hx).le

theorem OMA.S_mo_162697.prod_symm {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {B₁ : V₁ → V₁ → ℝ} {B₂ : V₂ → V₂ → ℝ}
    (h₁ : IsSymmBilinear B₁) (h₂ : IsSymmBilinear B₂) : IsSymmBilinear (prodBilinear B₁ B₂) := by
  refine ⟨fun x₁ x₂ y => ?_, fun c x y => ?_, fun x y => ?_⟩
  · simp only [prodBilinear, Prod.fst_add, Prod.snd_add, h₁.1, h₂.1]; ring
  · simp only [prodBilinear, Prod.smul_fst, Prod.smul_snd, h₁.2.1, h₂.2.1]; ring
  · simp only [prodBilinear, h₁.2.2 x.1, h₂.2.2 x.2]

theorem OMA.S_mo_162697.euclDot_pos (k : ℕ) (x : Fin k → ℝ) (hx : x ≠ 0) : 0 < euclDot k x x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push_neg at h; exact hx (funext h)
  simp only [euclDot]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Affine functions with matched slopes keep R + |∇f|² − 2λf constant; products of solitons are
solitons by summing componentwise identities (bilinear forms vanish at 0), Gaussian solitons are
direct computations, and the explicit product has a Ricci eigenvalue λ/2 ∉ {0, λ}. -/
theorem OMA.solution : type_of% @OMA.S_mo_162697.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam R₀ f₀ gN R f G hd hR hf hG t
    obtain ⟨dR, df, dg, h1, h2, h3, h4⟩ := hd 0
    have e1 := h1 t
    have e2 := h2 t
    have e3 := h3 t
    simp only [zero_add] at e1 e2 e3
    rw [hR] at e1; rw [hf] at e2; rw [hG] at e3
    linear_combination e1 + e3 - 2 * lam * e2 + t * h4
  · intro V₁ V₂ _ _ _ _ lam g₁ Ric₁ H₁ g₂ Ric₂ H₂ hg₁ hR₁ hH₁ hg₂ hR₂ hH₂ hp₁ hp₂ hn₁ hn₂ hs₁ hs₂
    refine ⟨OMA.S_mo_162697.prod_symm hg₁ hg₂, fun x hx => ?_, fun x => ?_, ⟨hs₁.1, fun x y => ?_⟩,
      fun ⟨u, hu1, hu2⟩ hE => ?_⟩
    · simp only [prodBilinear]
      have a1 := OMA.S_mo_162697.nonneg hg₁ hp₁ x.1
      have a2 := OMA.S_mo_162697.nonneg hg₂ hp₂ x.2
      by_cases h1 : x.1 = 0
      · have h2 : x.2 ≠ 0 := fun h => hx (Prod.ext h1 h)
        have := hp₂ _ h2; linarith
      · have := hp₁ _ h1; linarith
    · simp only [HasNonnegRicci, prodBilinear]
      have := hn₁ x.1; have := hn₂ x.2; linarith
    · simp only [prodBilinear]
      linear_combination hs₁.2 x.1 y.1 + hs₂.2 x.2 y.2
    · rcases hE (u, 0) with h | h
      · simp only [prodBilinear, OMA.S_mo_162697.zero_left hR₂, add_zero] at h
        exact hu1 h
      · simp only [prodBilinear, OMA.S_mo_162697.zero_left hR₂,
          OMA.S_mo_162697.zero_left hg₂, add_zero] at h
        exact hu2 h
  · intro k lam hlam
    have hsym : IsSymmBilinear (euclDot k) := by
      refine ⟨fun x₁ x₂ y => ?_, fun c x y => ?_, fun x y => ?_⟩
      · simp only [euclDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      · simp only [euclDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      · simp only [euclDot, mul_comm]
    refine ⟨hsym, OMA.S_mo_162697.euclDot_pos k, fun _ => le_refl _, ⟨hlam, fun u v => by ring⟩,
      fun x => ?_⟩
    have e : euclDot k (lam • x) (lam • x) = lam * (lam * euclDot k x x) := by
      rw [hsym.2.1, hsym.2.2, hsym.2.1, hsym.2.2]
    rw [e]; simp only [gaussianPotential]; ring
  · intro lam hlam
    dsimp only
    refine ⟨fun v hv => ?_, fun v => ?_, ⟨hlam, fun u v => ?_⟩,
      ⟨((0, 0), fun _ => 1), fun h => ?_, ?_⟩, ⟨((1, 0), 0), ?_, ?_⟩, fun hE => ?_⟩
    · obtain ⟨⟨a, b⟩, w⟩ := v
      simp only [prodBilinear, stdR2Dot]
      by_cases hw : w = 0
      · subst hw
        have hab : a ≠ 0 ∨ b ≠ 0 := by
          by_contra h; push_neg at h; obtain ⟨rfl, rfl⟩ := h; exact hv rfl
        have : euclDot 1 (0 : Fin 1 → ℝ) 0 = 0 := by simp [euclDot]
        rw [this]
        rcases hab with h | h
        · have := mul_self_pos.mpr h; nlinarith [mul_self_nonneg b]
        · have := mul_self_pos.mpr h; nlinarith [mul_self_nonneg a]
      · have := OMA.S_mo_162697.euclDot_pos 1 w hw
        nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    · simp only [HasNonnegRicci, prodBilinear, nonEinsteinRic]
      nlinarith [mul_self_nonneg v.1.1, mul_self_nonneg v.1.2]
    · simp only [prodBilinear, nonEinsteinRic, nonEinsteinHess, stdR2Dot]; ring
    · have := congrArg (fun p : (ℝ × ℝ) × (Fin 1 → ℝ) => p.2 0) h
      simp at this
    · simp [prodBilinear, nonEinsteinRic]
    · simp only [prodBilinear, nonEinsteinRic]; norm_num; linarith
    · simp only [prodBilinear, nonEinsteinRic, stdR2Dot, euclDot]; norm_num; linarith
    · rcases hE ((1, 0), 0) with h | h
      · simp only [prodBilinear, nonEinsteinRic] at h; norm_num at h; linarith
      · simp only [prodBilinear, nonEinsteinRic, stdR2Dot, euclDot] at h; norm_num at h; linarith
