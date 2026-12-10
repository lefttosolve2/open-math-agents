import OMAStatements.S_mo_266016
import Mathlib

/-!
# Explicit polyhedron for two subspaces

Write the two singleton log-indices as `x₀`, `x₁` and the pair log-index as
`x₀₁`. Monotonicity and the dimension formula for a sum and intersection
imply `x₀ ≤ x₀₁`, `x₁ ≤ x₀₁`, and `x₀₁ ≤ x₀ + x₁`. Conversely, the three
one-dimensional configurations with at least one zero subspace give the
rays `(1,0,1)`, `(0,1,1)`, and `(1,1,1)`, scaled by the positive `log₂ p`.
The three slacks are exactly their nonnegative coefficients after scaling.
-/

namespace OMA.R_mo_266016_R1

open OMA.S_mo_266016 Set
open scoped NNReal

private def s₀ : Idx 2 := ⟨{0}, by simp⟩
private def s₁ : Idx 2 := ⟨{1}, by simp⟩
private def s₀₁ : Idx 2 := ⟨{0, 1}, by simp⟩

private theorem idx_cases (a : Idx 2) : a = s₀ ∨ a = s₁ ∨ a = s₀₁ := by
  have h : ∀ a : Finset (Fin 2), a.Nonempty → a = {0} ∨ a = {1} ∨ a = {0, 1} := by decide
  rcases h a.val a.property with ha | ha | ha
  · exact Or.inl (Subtype.ext ha)
  · exact Or.inr (Or.inl (Subtype.ext ha))
  · exact Or.inr (Or.inr (Subtype.ext ha))

private def coord (i : Idx 2) : (Idx 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i

private theorem share_pos (p : ℕ) [Fact p.Prime] : 0 < Real.logb 2 (p : ℝ) := by
  exact Real.logb_pos (by norm_num) (by exact_mod_cast (Fact.out (p := p.Prime)).one_lt)

private theorem generator_values (p d : ℕ) [Fact p.Prime]
    (W : Fin 2 → Submodule (ZMod p) (Fin d → ZMod p)) :
    indexVector p 2 d W s₀ = (↑(d - Module.finrank (ZMod p) (W 0)) : ℝ) * Real.logb 2 p ∧
    indexVector p 2 d W s₁ = (↑(d - Module.finrank (ZMod p) (W 1)) : ℝ) * Real.logb 2 p ∧
    indexVector p 2 d W s₀₁ = (↑(d - Module.finrank (ZMod p) ↥(W 0 ⊓ W 1)) : ℝ) * Real.logb 2 p := by
  have hsingle (j : Fin 2) : (⨅ i ∈ ({j} : Finset (Fin 2)), W i) = W j := by
    apply le_antisymm
    · exact iInf_le_of_le j (iInf_le _ (Finset.mem_singleton_self j))
    · apply le_iInf
      intro i
      apply le_iInf
      intro hi
      rw [Finset.mem_singleton.mp hi]
  have hpair : (⨅ i ∈ ({0, 1} : Finset (Fin 2)), W i) = W 0 ⊓ W 1 := by
    apply le_antisymm
    · exact le_inf (iInf_le_of_le 0 (iInf_le _ (by simp))) (iInf_le_of_le 1 (iInf_le _ (by simp)))
    · apply le_iInf
      intro i
      apply le_iInf
      intro _
      fin_cases i
      · exact inf_le_left
      · exact inf_le_right
  let value (V : Submodule (ZMod p) (Fin d → ZMod p)) : ℝ :=
    (↑(d - Module.finrank (ZMod p) V) : ℝ) * Real.logb 2 (p : ℝ)
  simp only [indexVector, s₀, s₁, s₀₁, Real.logb_pow]
  exact ⟨congrArg value (hsingle 0), congrArg value (hsingle 1), congrArg value hpair⟩

private theorem generator_inequalities (p d : ℕ) [Fact p.Prime]
    (W : Fin 2 → Submodule (ZMod p) (Fin d → ZMod p)) :
    let x := indexVector p 2 d W
    x s₀ ≤ x s₀₁ ∧ x s₁ ≤ x s₀₁ ∧ x s₀₁ ≤ x s₀ + x s₁ := by
  obtain ⟨h₀, h₁, h₀₁⟩ := generator_values p d W
  dsimp only
  rw [h₀, h₁, h₀₁]
  have hambient (V : Submodule (ZMod p) (Fin d → ZMod p)) : Module.finrank (ZMod p) V ≤ d := by
    have h := Submodule.finrank_mono (show V ≤ ⊤ from le_top)
    simpa [finrank_top, Module.finrank_pi] using h
  have hinf₀ : Module.finrank (ZMod p) ↥(W 0 ⊓ W 1) ≤ Module.finrank (ZMod p) (W 0) :=
    Submodule.finrank_mono inf_le_left
  have hinf₁ : Module.finrank (ZMod p) ↥(W 0 ⊓ W 1) ≤ Module.finrank (ZMod p) (W 1) :=
    Submodule.finrank_mono inf_le_right
  have hsup := hambient (W 0 ⊔ W 1)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (W 0) (W 1)
  have h₀d := hambient (W 0)
  have h₁d := hambient (W 1)
  have hmono₀ : d - Module.finrank (ZMod p) (W 0) ≤ d - Module.finrank (ZMod p) ↥(W 0 ⊓ W 1) := by omega
  have hmono₁ : d - Module.finrank (ZMod p) (W 1) ≤ d - Module.finrank (ZMod p) ↥(W 0 ⊓ W 1) := by omega
  have hsub : d - Module.finrank (ZMod p) ↥(W 0 ⊓ W 1) ≤
      (d - Module.finrank (ZMod p) (W 0)) + (d - Module.finrank (ZMod p) (W 1)) := by omega
  refine ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast hmono₀) (share_pos p).le,
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmono₁) (share_pos p).le, ?_⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsub) (share_pos p).le

private theorem cone_inequalities (p : ℕ) [Fact p.Prime] {x : Idx 2 → ℝ} (hx : x ∈ gamma p 2) :
    x s₀ ≤ x s₀₁ ∧ x s₁ ≤ x s₀₁ ∧ x s₀₁ ≤ x s₀ + x s₁ := by
  refine Submodule.span_induction (p := fun x _ =>
    x s₀ ≤ x s₀₁ ∧ x s₁ ≤ x s₀₁ ∧ x s₀₁ ≤ x s₀ + x s₁) ?_ ?_ ?_ ?_ hx
  · rintro x ⟨d, W, rfl⟩
    exact generator_inequalities p d W
  · simp
  · intro x y _ _ hx hy
    simp only [Pi.add_apply]
    exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2.1 hy.2.1, by linarith [hx.2.2, hy.2.2]⟩
  · intro a x _ hx
    change (a : ℝ) * x s₀ ≤ (a : ℝ) * x s₀₁ ∧
      (a : ℝ) * x s₁ ≤ (a : ℝ) * x s₀₁ ∧
      (a : ℝ) * x s₀₁ ≤ (a : ℝ) * x s₀ + (a : ℝ) * x s₁
    refine ⟨mul_le_mul_of_nonneg_left hx.1 a.coe_nonneg,
      mul_le_mul_of_nonneg_left hx.2.1 a.coe_nonneg, ?_⟩
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hx.2.2 a.coe_nonneg

private def oneDim (p : ℕ) (a b : Bool) (i : Fin 2) : Submodule (ZMod p) (Fin 1 → ZMod p) :=
  if (if i = 0 then a else b) = true then ⊥ else ⊤

private theorem mem_of_inequalities (p : ℕ) [Fact p.Prime] {x : Idx 2 → ℝ}
    (h₀ : x s₀ ≤ x s₀₁) (h₁ : x s₁ ≤ x s₀₁) (h₂ : x s₀₁ ≤ x s₀ + x s₁) : x ∈ gamma p 2 := by
  let c := Real.logb 2 (p : ℝ)
  have hc : 0 < c := share_pos p
  let g (a b : Bool) := indexVector p 2 1 (oneDim p a b)
  have hg (a b : Bool) : g a b ∈ gamma p 2 := Submodule.subset_span ⟨1, oneDim p a b, rfl⟩
  let a : ℝ≥0 := ⟨(x s₀₁ - x s₁) / c, div_nonneg (sub_nonneg.mpr h₁) hc.le⟩
  let b : ℝ≥0 := ⟨(x s₀₁ - x s₀) / c, div_nonneg (sub_nonneg.mpr h₀) hc.le⟩
  let e : ℝ≥0 := ⟨(x s₀ + x s₁ - x s₀₁) / c, div_nonneg (sub_nonneg.mpr h₂) hc.le⟩
  have hg₀ := generator_values p 1 (oneDim p true false)
  have hg₁ := generator_values p 1 (oneDim p false true)
  have hg₂ := generator_values p 1 (oneDim p true true)
  change g true false s₀ = _ ∧ g true false s₁ = _ ∧ g true false s₀₁ = _ at hg₀
  change g false true s₀ = _ ∧ g false true s₁ = _ ∧ g false true s₀₁ = _ at hg₁
  change g true true s₀ = _ ∧ g true true s₁ = _ ∧ g true true s₀₁ = _ at hg₂
  have hbot : Module.finrank (ZMod p) (⊥ : Submodule (ZMod p) (Fin 1 → ZMod p)) = 0 := finrank_bot _ _
  have htop : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin 1 → ZMod p)) = 1 := by
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin]
  let value (V : Submodule (ZMod p) (Fin 1 → ZMod p)) : ℝ :=
    (↑(1 - Module.finrank (ZMod p) V) : ℝ) * c
  have vb : value ⊥ = c := by simp only [value, hbot, Nat.sub_zero, Nat.cast_one, one_mul]
  have vt : value ⊤ = 0 := by simp only [value, htop, Nat.sub_self, Nat.cast_zero, zero_mul]
  have vi (V W : Submodule (ZMod p) (Fin 1 → ZMod p)) (h : V = W) : value V = value W :=
    congrArg value h
  have g₀ : g true false s₀ = c ∧ g true false s₁ = 0 ∧ g true false s₀₁ = c := by
    refine ⟨hg₀.1.trans vb, hg₀.2.1.trans vt, hg₀.2.2.trans ?_⟩
    exact (vi (⊥ ⊓ ⊤) ⊥ (by simp)).trans vb
  have g₁ : g false true s₀ = 0 ∧ g false true s₁ = c ∧ g false true s₀₁ = c := by
    refine ⟨hg₁.1.trans vt, hg₁.2.1.trans vb, hg₁.2.2.trans ?_⟩
    exact (vi (⊤ ⊓ ⊥) ⊥ (by simp)).trans vb
  have g₂ : g true true s₀ = c ∧ g true true s₁ = c ∧ g true true s₀₁ = c := by
    refine ⟨hg₂.1.trans vb, hg₂.2.1.trans vb, hg₂.2.2.trans ?_⟩
    exact (vi (⊥ ⊓ ⊥) ⊥ (by simp)).trans vb
  have ha : (a : ℝ) = (x s₀₁ - x s₁) / c := rfl
  have hb : (b : ℝ) = (x s₀₁ - x s₀) / c := rfl
  have he : (e : ℝ) = (x s₀ + x s₁ - x s₀₁) / c := rfl
  have heq : x = a • g true false + b • g false true + e • g true true := by
    funext i
    change x i = (a : ℝ) * g true false i + (b : ℝ) * g false true i + (e : ℝ) * g true true i
    rcases idx_cases i with rfl | rfl | rfl
    · rw [g₀.1, g₁.1, g₂.1, ha, hb, he]
      field_simp [hc.ne']
      ring
    · rw [g₀.2.1, g₁.2.1, g₂.2.1, ha, hb, he]
      field_simp [hc.ne']
      ring
    · rw [g₀.2.2, g₁.2.2, g₂.2.2, ha, hb, he]
      field_simp [hc.ne']
      ring
  rw [heq]
  change _ ∈ Submodule.span ℝ≥0 _
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ a (hg true false))
    (Submodule.smul_mem _ b (hg false true))) (Submodule.smul_mem _ e (hg true true))

/-- The three inequalities hold over every prime field. -/
theorem two_subspaces (p : ℕ) [Fact p.Prime] :
    ∃ F : Finset ((Idx 2 → ℝ) →ₗ[ℝ] ℝ), gamma p 2 = {x | ∀ f ∈ F, 0 ≤ f x} := by
  classical
  refine ⟨{coord s₀₁ - coord s₀, coord s₀₁ - coord s₁, coord s₀ + coord s₁ - coord s₀₁}, ?_⟩
  ext x
  simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    LinearMap.sub_apply, LinearMap.add_apply, coord, LinearMap.proj_apply, sub_nonneg]
  exact ⟨cone_inequalities p, fun h => mem_of_inequalities p h.1 h.2.1 h.2.2⟩

/-- Finite inequality descriptions for three, four, and five subspaces. -/
def H1 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 3 ≤ n → n ≤ 5 →
    ∃ F : Finset ((Idx n → ℝ) →ₗ[ℝ] ℝ), gamma p n = {x | ∀ f ∈ F, 0 ≤ f x}

/-- Finite inequality descriptions for six or more subspaces. -/
def H2 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], 6 ≤ n →
    ∃ F : Finset ((Idx n → ℝ) →ₗ[ℝ] ℝ), gamma p n = {x | ∀ f ∈ F, 0 ≤ f x}

theorem main : H1 → H2 → type_of% @OMA.S_mo_266016.main := by
  intro h₁ h₂ p n _ h₂n
  by_cases hn : n = 2
  · subst n
    exact two_subspaces p
  by_cases hle : n ≤ 5
  · exact h₁ p n (by omega) hle
  · exact h₂ p n (by omega)

end OMA.R_mo_266016_R1
