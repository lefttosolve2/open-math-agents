import OMAStatements.S_mo_430375
import Mathlib

/-!
# Proof of mo-430375: Uniform shell vs. Gibbs distribution under irrationality

Proves all five conjuncts: two-sided zero-window inclusion forces `∑ f (x i) = 0`, irrationality
of `√2` forces `shell n δ = {fun _ => none}`, hence `mass n δ = 0` and `L ≡ 0` satisfies both
limits; meanwhile IVT on `exp t - √2 * exp (-t * √2)` between `0` and `1` produces a finite
Gibbs parameter `t` with `0 < p t (some true)`.
-/

namespace OMA.P_mo_430375

open OMA.S_mo_430375 Filter

private lemma shell_eq {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    shell n δ = {fun _ => none} := by
  ext x
  simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    have hmean : mean f x = 0 := by
      have hm : mean (fun a => -f a) x = -mean f x := by
        simp [mean, Finset.sum_neg_distrib, neg_div]
      linarith
    have hsum : ∑ i : Fin (n + 1), f (x i) = 0 := by
      have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
      simpa [mean, hpos] using hmean
    let c₁ : ℕ := (Finset.univ.filter fun i : Fin (n + 1) => x i = some true).card
    let c₂ : ℕ := (Finset.univ.filter fun i : Fin (n + 1) => x i = some false).card
    have hsum_eq : ∑ i : Fin (n + 1), f (x i) = (c₁ : ℝ) - (c₂ : ℝ) * Real.sqrt 2 := by
      have hterm : ∀ i : Fin (n + 1), f (x i) =
          (if x i = some true then (1 : ℝ) else 0) +
            (if x i = some false then -Real.sqrt 2 else 0) := by
        intro i
        rcases hxi : x i with _ | b
        · simp [f]
        · cases b <;> simp [f]
      have h1 : ∑ i : Fin (n + 1), (if x i = some true then (1 : ℝ) else 0) = (c₁ : ℝ) := by
        rw [← Finset.sum_filter]
        simp [c₁]
      have h2 : ∑ i : Fin (n + 1), (if x i = some false then -Real.sqrt 2 else 0) =
          -((c₂ : ℝ) * Real.sqrt 2) := by
        rw [← Finset.sum_filter]
        simp [c₂, Finset.sum_const]
      simp_rw [hterm, Finset.sum_add_distrib, h1, h2]
      ring
    have hrel : (c₁ : ℝ) = (c₂ : ℝ) * Real.sqrt 2 := by linarith
    have hc₂ : c₂ = 0 := by
      by_contra hne
      have hirr := irrational_sqrt_two
      have hq : Real.sqrt 2 = ((c₁ : ℚ) / (c₂ : ℚ) : ℚ) := by
        have hc₂R : (c₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
        push_cast
        exact (eq_div_iff hc₂R).mpr (by linarith)
      exact hirr ⟨(c₁ : ℚ) / (c₂ : ℚ), hq.symm⟩
    have hc₁ : c₁ = 0 := by
      rw [hc₂, Nat.cast_zero, zero_mul] at hrel
      exact Nat.cast_eq_zero.mp hrel
    ext i
    rcases hxi : x i with _ | b
    · rfl
    · cases b
      · have hmem : i ∈ Finset.univ.filter fun j : Fin (n + 1) => x j = some false :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
        have hcpos : 0 < c₂ := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      · have hmem : i ∈ Finset.univ.filter fun j : Fin (n + 1) => x j = some true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
        have hcpos : 0 < c₁ := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
  · intro hx
    subst hx
    have hf0 : mean f (fun _ : Fin (n + 1) => none) = 0 := by simp [mean, f]
    have hnf0 : mean (fun a => -f a) (fun _ : Fin (n + 1) => none) = 0 := by simp [mean, f]
    rw [hf0, hnf0]
    exact ⟨⟨le_rfl, hδ.le⟩, ⟨le_rfl, hδ.le⟩⟩

private lemma univ_sum_A (g : A → ℝ) :
    (∑ a : A, g a) = g none + g (some true) + g (some false) := by
  have huniv : (Finset.univ : Finset A) = {none, some true, some false} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem main_proof :
    (∀ n δ, 0 < δ → shell n δ = {fun _ => none}) ∧
    (∃ t : ℝ, (∑ a : A, p t a * f a) = 0 ∧ (∑ a : A, p t a * (-f a)) = 0) ∧
    (∀ n δ, 0 < δ → mass n δ = 0) ∧
    (∃ L : ℝ → ℝ, (∀ δ, 0 < δ → Filter.Tendsto (fun n => mass n δ) Filter.atTop (nhds (L δ))) ∧
      Filter.Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ t, 0 < p t (some true)) := by
  have hshell : ∀ n δ, 0 < δ → shell n δ = {fun _ => none} := fun _ _ hδ => shell_eq hδ
  have hmass : ∀ n δ, 0 < δ → mass n δ = 0 := by
    intro n δ hδ
    rw [mass, hshell n δ hδ]
    have hempty : ({fun _ : Fin (n + 1) => (none : A)} : Finset (Fin (n + 1) → A)).filter
        (fun x => x 0 = some true) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      simp
    rw [hempty]
    simp
  have hgibbs : ∃ t : ℝ, (∑ a : A, p t a * f a) = 0 ∧ (∑ a : A, p t a * (-f a)) = 0 := by
    let g : ℝ → ℝ := fun t => Real.exp t - Real.sqrt 2 * Real.exp (-t * Real.sqrt 2)
    have hg_cont : Continuous g :=
      Real.continuous_exp.sub (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)))
    have hsqrt_gt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_lt2 : Real.sqrt 2 < 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by norm_num
      rw [h4]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hg0 : g 0 ≤ 0 := by
      simp only [g, neg_zero, zero_mul, Real.exp_zero, mul_one]
      linarith
    have hg1 : 0 ≤ g 1 := by
      simp only [g, neg_mul, one_mul]
      have hexp1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_neg : Real.exp (-Real.sqrt 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      nlinarith
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn
      ⟨hg0, hg1⟩
    have hsum1 : ∑ a : A, p t a * f a = 0 := by
      rw [univ_sum_A]
      simp only [p, univ_sum_A, f, mul_zero, Real.exp_zero, mul_one, mul_neg]
      have hden : 1 + Real.exp t + Real.exp (-(t * Real.sqrt 2)) ≠ 0 := by positivity
      have hnum : Real.exp t - Real.sqrt 2 * Real.exp (-(t * Real.sqrt 2)) = 0 := by
        simpa [g, neg_mul] using ht
      have hnum' : Real.exp t / (1 + Real.exp t + Real.exp (-(t * Real.sqrt 2))) -
          Real.exp (-(t * Real.sqrt 2)) / (1 + Real.exp t + Real.exp (-(t * Real.sqrt 2))) *
            Real.sqrt 2 =
          (Real.exp t - Real.sqrt 2 * Real.exp (-(t * Real.sqrt 2))) /
            (1 + Real.exp t + Real.exp (-(t * Real.sqrt 2))) := by ring
      rw [zero_add, ← sub_eq_add_neg, hnum', hnum, zero_div]
    refine ⟨t, hsum1, ?_⟩
    have hneg : ∑ a : A, p t a * (-f a) = -(∑ a : A, p t a * f a) := by
      simp [mul_neg, Finset.sum_neg_distrib]
    rw [hneg, hsum1, neg_zero]
  refine ⟨hshell, hgibbs, hmass, ⟨fun _ => 0, ?_, tendsto_const_nhds⟩, ?_⟩
  · intro δ hδ
    have hfun : (fun n => mass n δ) = fun _ => 0 := funext fun n => hmass n δ hδ
    rw [hfun]
    exact tendsto_const_nhds
  · intro t
    rw [p]
    have hnum : 0 < Real.exp (t * f (some true)) := Real.exp_pos _
    have hden : 0 < ∑ b : A, Real.exp (t * f b) :=
      Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
    exact div_pos hnum hden

end OMA.P_mo_430375

theorem OMA.solution : type_of% @OMA.S_mo_430375.main := OMA.P_mo_430375.main_proof
