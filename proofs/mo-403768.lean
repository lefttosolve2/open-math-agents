import OMAStatements.S_mo_403768
import Mathlib

namespace MO403768

open OMA.S_mo_403768
open scoped ContDiff

theorem poly_rep {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ m : ℕ, ∀ γ ∈ segmentCurves V m, ∃ a : ℕ → V,
      ∀ t : Set.Icc (0 : ℝ) 1, γ t = ∑ i ∈ Finset.range (m + 1), (t.val) ^ i • a i := by
  intro m
  induction m with
  | zero =>
    rintro γ ⟨v, rfl⟩
    exact ⟨fun _ => v, fun t => by simp⟩
  | succ m ih =>
    rintro γ ⟨l, hl, r, hr, rfl⟩
    obtain ⟨a, ha⟩ := ih l hl
    obtain ⟨b, hb⟩ := ih r hr
    refine ⟨fun i => (if i ≤ m then a i else 0) + (if 1 ≤ i then b (i - 1) - a (i - 1) else 0), ?_⟩
    intro t
    show (1 - t.val) • l t + t.val • r t = _
    rw [ha t, hb t]
    simp only [smul_add, Finset.sum_add_distrib]
    have e1 : ∑ i ∈ Finset.range (m + 1 + 1), (t.val) ^ i • (if i ≤ m then a i else 0) =
        ∑ i ∈ Finset.range (m + 1), (t.val) ^ i • a i := by
      rw [Finset.sum_range_succ]
      simp only [show ¬ (m + 1 ≤ m) by omega, if_false, smul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [if_pos (by omega)]
    have e2 : ∑ i ∈ Finset.range (m + 1 + 1), (t.val) ^ i • (if 1 ≤ i then b (i - 1) - a (i - 1) else 0) =
        t.val • ∑ i ∈ Finset.range (m + 1), (t.val) ^ i • (b i - a i) := by
      rw [Finset.sum_range_succ', Finset.smul_sum]
      simp only [show ¬ (1 ≤ 0) by omega, if_false, smul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      rw [if_pos (by omega), Nat.add_sub_cancel, pow_succ, mul_comm, mul_smul]
    rw [e1, e2]
    simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul]
    abel

theorem key {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) (f : X → Y)
    (hf : ContDiff ℝ (n : ℕ∞ω) f)
    (hseg : ∀ b ∈ segmentCurves X 1, f ∘ b ∈ segmentCurves Y n) (y : X) :
    f y = ∑ i ∈ Finset.range (n + 1),
      ((i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0) (fun _ => y - 0) := by
  let L : ℝ →L[ℝ] X := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) y
  have hL : ∀ t : ℝ, L t = t • y := fun t => by simp [L]
  have hb : (fun t : Set.Icc (0 : ℝ) 1 => (1 - t.val) • (fun _ => (0 : X)) t + t.val • (fun _ => y) t)
      ∈ segmentCurves X 1 :=
    ⟨fun _ => 0, ⟨0, rfl⟩, fun _ => y, ⟨y, rfl⟩, rfl⟩
  obtain ⟨a, ha⟩ := poly_rep n _ (hseg _ hb)
  set φ : ℝ → Y := f ∘ L with hφ
  set g : ℝ → Y := fun t => ∑ i ∈ Finset.range (n + 1), t ^ i • a i with hg
  have heq : Set.EqOn φ g (Set.Icc 0 1) := by
    intro t ht
    have := ha ⟨t, ht⟩
    simp only [Function.comp_apply, smul_zero, zero_add] at this
    simp only [hφ, hg, Function.comp_apply, hL]
    exact this
  have hgs : ContDiff ℝ ⊤ g := by
    apply ContDiff.sum; intro i _
    exact (contDiff_id.pow i).smul contDiff_const
  have hφs : ContDiff ℝ (n : ℕ∞ω) φ := hf.comp L.contDiff
  have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have hder : ∀ i ≤ n, iteratedDeriv i φ 0 = iteratedDeriv i g 0 := by
    intro i hi
    have hi' : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hi
    rw [← iteratedDerivWithin_eq_iteratedDeriv hU ((hφs.of_le hi').contDiffAt) h0,
      ← iteratedDerivWithin_eq_iteratedDeriv hU ((hgs.of_le le_top).contDiffAt) h0]
    exact iteratedDerivWithin_congr heq h0
  have hgder : ∀ i ≤ n, iteratedDeriv i g 0 = (i.factorial : ℝ) • a i := by
    intro i hi
    rw [hg, iteratedDeriv_fun_sum (fun j _ => ((contDiff_id.pow j).smul contDiff_const).contDiffAt)]
    have : ∀ j ∈ Finset.range (n + 1), iteratedDeriv i (fun t : ℝ => t ^ j • a j) 0 =
        if i = j then (j.factorial : ℝ) • a j else 0 := by
      intro j _
      rw [iteratedDeriv_smul_const ((contDiff_id.pow j).contDiffAt), iteratedDeriv_fun_pow_zero]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (by omega))]
  have hφder : ∀ i ≤ n, iteratedDeriv i φ 0 = iteratedFDeriv ℝ i f 0 (fun _ => y) := by
    intro i hi
    have hi' : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hi
    rw [iteratedDeriv_eq_iteratedFDeriv, hφ, L.iteratedFDeriv_comp_right hf 0 hi']
    simp [L]
  have hy : f y = g 1 := by
    have := heq ⟨zero_le_one, le_refl (1 : ℝ)⟩
    simp only [hφ, Function.comp_apply, hL, one_smul] at this
    exact this
  rw [hy, hg]
  simp only [one_pow, one_smul, sub_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi2 : i ≤ n := by rw [Finset.mem_range] at hi; omega
  rw [ContinuousMultilinearMap.smul_apply, ← hφder i hi2, hder i hi2, hgder i hi2, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos i).ne'), one_smul]

end MO403768

theorem OMA.solution : type_of% @OMA.S_mo_403768.main := by
  intro X Y _ _ _ _ n f hf hseg
  exact ⟨0, fun i => ((i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0),
    fun y => MO403768.key n f hf hseg y⟩
