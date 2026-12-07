import OMAStatements.S_mo_430375

open Filter Topology OMA.S_mo_430375
open scoped BigOperators

namespace OMA.S_mo_430375_Proof

private lemma shell_eq_singleton (n : ℕ) (δ : ℝ) (_hδ : 0 < δ) :
    shell n δ = {fun _ => none} := by
  ext x
  simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    have hmean0 : mean f x = 0 := by
      have hneg : mean (fun a => -f a) x = -mean f x := by
        unfold mean
        rw [Finset.sum_neg_distrib, neg_div]
      linarith
    have hsum0 : ∑ i : Fin (n + 1), f (x i) = 0 := by
      unfold mean at hmean0
      have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
      exact (div_eq_zero_iff.mp hmean0).resolve_right hpos
    let a : ℕ := (Finset.univ.filter fun i : Fin (n + 1) => x i = some true).card
    let b : ℕ := (Finset.univ.filter fun i : Fin (n + 1) => x i = some false).card
    have hsum_ab : ∑ i : Fin (n + 1), f (x i) = (a : ℝ) - (b : ℝ) * Real.sqrt 2 := by
      have h1 : ∀ i : Fin (n + 1), f (x i) =
          (if x i = some true then (1 : ℝ) else 0) +
          (if x i = some false then -Real.sqrt 2 else 0) := by
        intro i
        cases hxi : x i with
        | none => simp [f]
        | some v => cases v <;> simp [f]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
      simp [a, b, sub_eq_add_neg]
    rw [hsum_ab] at hsum0
    have hb0 : b = 0 := by
      by_contra hbn
      have hbn' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbn
      have hrat : (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
        push_cast
        have h : (b : ℝ) * Real.sqrt 2 = (a : ℝ) := by linarith
        field_simp [hbn']
        linarith
      exact irrational_sqrt_two ⟨(a : ℚ) / (b : ℚ), hrat⟩
    have ha0 : a = 0 := by
      rw [hb0] at hsum0
      simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_eq_zero] at hsum0
      exact hsum0
    ext i
    cases hxi : x i with
    | none => rfl
    | some v =>
      cases v with
      | true =>
        have hmem : i ∈ Finset.univ.filter (fun j : Fin (n + 1) => x j = some true) := by
          simp [hxi]
        have hpos : 0 < a := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      | false =>
        have hmem : i ∈ Finset.univ.filter (fun j : Fin (n + 1) => x j = some false) := by
          simp [hxi]
        have hpos : 0 < b := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
  · rintro rfl
    have hmean0 : mean f (fun _ : Fin (n + 1) => none) = 0 := by
      simp [mean, f]
    have hmean0' : mean (fun a => -f a) (fun _ : Fin (n + 1) => none) = 0 := by
      simp [mean, f]
    rw [hmean0, hmean0']
    exact ⟨⟨le_rfl, le_of_lt _hδ⟩, ⟨le_rfl, le_of_lt _hδ⟩⟩

private lemma part2 :
    ∃ t : ℝ, (∑ a : A, p t a * f a) = 0 ∧ (∑ a : A, p t a * (-f a)) = 0 := by
  let t : ℝ := Real.log (Real.sqrt 2) / (1 + Real.sqrt 2)
  have hmain : ∑ a : A, p t a * f a = 0 := by
    have hden_pos : 0 < 1 + Real.sqrt 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hexp : Real.exp (t * (1 + Real.sqrt 2)) = Real.sqrt 2 := by
      dsimp only [t]
      rw [div_mul_cancel₀ _ (ne_of_gt hden_pos), Real.exp_log hsqrt_pos]
    have hnum : Real.exp t - Real.sqrt 2 * Real.exp (t * (-Real.sqrt 2)) = 0 := by
      have hmul : Real.exp (t * (1 + Real.sqrt 2)) * Real.exp (t * (-Real.sqrt 2)) = Real.exp t := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp] at hmul
      linarith
    have hsum_f : ∑ a : A, p t a * f a =
        (∑ a : A, Real.exp (t * f a) * f a) / ∑ b : A, Real.exp (t * f b) := by
      simp_rw [p, div_mul_eq_mul_div, Finset.sum_div]
    have hnum_eq : ∑ a : A, Real.exp (t * f a) * f a =
        Real.exp t - Real.sqrt 2 * Real.exp (t * (-Real.sqrt 2)) := by
      have huniv : (Finset.univ : Finset A) = {none, some true, some false} := by
        ext a; cases a with | none => simp | some v => cases v <;> simp
      rw [huniv]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        Option.some.injEq, Bool.true_eq_false, or_self, not_false_eq_true, Finset.sum_singleton]
      unfold f
      ring
    rw [hsum_f, hnum_eq, hnum, zero_div]
  refine ⟨t, hmain, ?_⟩
  have hsum_neg : ∑ a : A, p t a * (-f a) = -(∑ a : A, p t a * f a) := by
    simp [mul_neg, Finset.sum_neg_distrib]
  rw [hsum_neg, hmain, neg_zero]

private lemma mass_eq_zero (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : mass n δ = 0 := by
  unfold mass
  rw [shell_eq_singleton n δ hδ]
  have hemp : ({fun _ : Fin (n + 1) => none} : Finset (Fin (n + 1) → A)).filter
      (fun x => x 0 = some true) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    simp
  rw [hemp]
  simp

private lemma main_proof :
    (∀ n δ, 0 < δ → shell n δ = {fun _ => none}) ∧
    (∃ t : ℝ, (∑ a : A, p t a * f a) = 0 ∧ (∑ a : A, p t a * (-f a)) = 0) ∧
    (∀ n δ, 0 < δ → mass n δ = 0) ∧
    (∃ L : ℝ → ℝ, (∀ δ, 0 < δ → Filter.Tendsto (fun n => mass n δ) Filter.atTop (nhds (L δ))) ∧
      Filter.Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (∀ t, 0 < p t (some true)) := by
  refine ⟨shell_eq_singleton, part2, mass_eq_zero, ?_, ?_⟩
  · refine ⟨fun _ => 0, fun δ hδ => ?_, tendsto_const_nhds⟩
    have heq : (fun n => mass n δ) = fun _ => 0 := by
      ext n
      exact mass_eq_zero n δ hδ
    rw [heq]
    exact tendsto_const_nhds
  · intro t
    unfold p
    apply div_pos (Real.exp_pos _)
    exact Finset.sum_pos (fun b _ => Real.exp_pos _) ⟨none, Finset.mem_univ _⟩

end OMA.S_mo_430375_Proof

theorem OMA.solution : type_of% @OMA.S_mo_430375.main :=
  OMA.S_mo_430375_Proof.main_proof
