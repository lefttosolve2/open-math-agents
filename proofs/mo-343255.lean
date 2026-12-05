import OMAStatements.S_mo_343255
import Mathlib

namespace OMA.Aux343255

noncomputable def lam (x : Fin 3 → ℝ) : ℝ := ∑ j, x j ^ 2

lemma lam_le {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) : lam x ≤ 1 := by
  unfold lam
  rw [← hx.2]
  apply Finset.sum_le_sum
  intro j _
  have h0 := hx.1 j
  have h1 : x j ≤ 1 := by
    rw [← hx.2]
    exact Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ j)
  nlinarith

lemma lam_nonneg (x : Fin 3 → ℝ) : 0 ≤ lam x := by
  unfold lam
  exact Finset.sum_nonneg (fun j _ => sq_nonneg _)

noncomputable def g (x : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨fun i => 1 / 3 + lam x.1 * (x.1 i - 1 / 3), by
    constructor
    · intro i
      have h1 := lam_le x.2
      have h0 := lam_nonneg x.1
      have hx := x.2.1 i
      nlinarith [mul_nonneg h0 hx]
    · have hs := x.2.2
      rw [Fin.sum_univ_three] at hs ⊢
      linear_combination (lam x.1) * hs⟩

lemma g_val (x : stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    (g x).1 i = 1 / 3 + lam x.1 * (x.1 i - 1 / 3) := rfl

end OMA.Aux343255

open OMA.Aux343255 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343255.main) := by
  intro h
  apply h 3
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · refine continuous_induced_rng.2 ?_
    show Continuous (fun x : stdSimplex ℝ (Fin 3) => fun i => 1 / 3 + lam x.1 * (x.1 i - 1 / 3))
    apply continuous_pi
    intro i
    unfold lam
    have hc : ∀ j : Fin 3, Continuous (fun a : stdSimplex ℝ (Fin 3) => a.1 j) :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    exact continuous_const.add
      ((continuous_finset_sum _ (fun j _ => (hc j).pow 2)).mul ((hc i).sub continuous_const))
  · intro i x hx
    apply Subtype.ext
    funext k
    rw [g_val]
    have hl : lam x.1 = 1 := by
      unfold lam
      rw [hx, Fin.sum_univ_three]
      fin_cases i <;> simp
    rw [hl]; ring
  · intro hsurj
    have hm : (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) := by
      constructor
      · intro i
        fin_cases i <;> simp
      · rw [Fin.sum_univ_three]
        simp
        norm_num
    obtain ⟨x, hx⟩ := hsurj ⟨_, hm⟩
    have hx' := congrArg Subtype.val hx
    have e0 : 1 / 3 + lam x.1 * (x.1 0 - 1 / 3) = 1 / 2 := congrFun hx' 0
    have e1 : 1 / 3 + lam x.1 * (x.1 1 - 1 / 3) = 1 / 2 := congrFun hx' 1
    have e2 : 1 / 3 + lam x.1 * (x.1 2 - 1 / 3) = 0 := congrFun hx' 2
    have hl1 := lam_le x.2
    have hl0 := lam_nonneg x.1
    have hx2 := x.2.1 2
    have hlam : lam x.1 = 1 := by nlinarith [mul_nonneg hl0 hx2]
    rw [hlam] at e0 e1 e2
    have h0 : x.1 0 = 1 / 2 := by linarith
    have h1 : x.1 1 = 1 / 2 := by linarith
    have h2 : x.1 2 = 0 := by linarith
    have hh : lam x.1 = 1 / 2 := by
      unfold lam
      rw [Fin.sum_univ_three, h0, h1, h2]
      norm_num
    linarith
  · intro i j x y _ hy
    funext k
    have hl : lam y.1 = lam x.1 := by
      unfold lam
      rw [hy]
      exact Equiv.sum_comp (Equiv.swap i j) (fun l => x.1 l ^ 2)
    have hk : y.1 k = x.1 (Equiv.swap i j k) := by rw [hy]; rfl
    show (g y).1 k = (g x).1 (Equiv.swap i j k)
    rw [g_val, g_val, hl, hk]
