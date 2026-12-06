import OMAStatements.S_mo_430375

open scoped BigOperators
open OMA.S_mo_430375

private lemma oma430375_sum_A (g : A → ℝ) :
    (∑ a : A, g a) = g none + g (some true) + g (some false) := by
  rw [Fintype.sum_option]
  rw [Fintype.sum_bool]
  ring

private lemma oma430375_sum_f_eq_zero_imp_all_none {m : ℕ} {x : Fin m → A}
    (hsum : (∑ i : Fin m, f (x i)) = 0) : ∀ i, x i = none := by
  set T : Finset (Fin m) := Finset.univ.filter (fun i => x i = some true) with hT
  set F : Finset (Fin m) := Finset.univ.filter (fun i => x i = some false) with hF
  have h1 : (∑ i : Fin m, (if x i = some true then (1 : ℝ) else 0)) = (T.card : ℝ) := by
    rw [← Finset.sum_filter]
    rw [← hT]
    simp
  have h2 : (∑ i : Fin m, (if x i = some false then Real.sqrt 2 else 0)) =
      (F.card : ℝ) * Real.sqrt 2 := by
    rw [← Finset.sum_filter]
    rw [← hF]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcount : (∑ i : Fin m, f (x i)) =
      (T.card : ℝ) - (F.card : ℝ) * Real.sqrt 2 := by
    calc
      (∑ i : Fin m, f (x i))
          = ∑ i : Fin m,
              ((if x i = some true then (1 : ℝ) else 0) -
                (if x i = some false then Real.sqrt 2 else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            cases hxi : x i with
            | none => simp [f, hxi]
            | some b => cases b <;> simp [f, hxi]
      _ = (∑ i : Fin m, (if x i = some true then (1 : ℝ) else 0)) -
            (∑ i : Fin m, (if x i = some false then Real.sqrt 2 else 0)) := by
            rw [Finset.sum_sub_distrib]
      _ = (T.card : ℝ) - (F.card : ℝ) * Real.sqrt 2 := by
            rw [h1, h2]
  have hEq : (T.card : ℝ) = (F.card : ℝ) * Real.sqrt 2 := by
    linarith [hcount, hsum]
  have hFzero : F.card = 0 := by
    by_contra hFnz
    have hFpos : 0 < F.card := Nat.pos_of_ne_zero hFnz
    have hFposR : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFpos
    exact irrational_sqrt_two ⟨(T.card : ℚ) / (F.card : ℚ), by
      push_cast
      rw [hEq]
      rw [div_eq_iff (ne_of_gt hFposR)]
      ring⟩
  have hTzero : T.card = 0 := by
    have hTreal : (T.card : ℝ) = 0 := by
      rw [hEq]
      simp [hFzero]
    exact_mod_cast hTreal
  intro i
  cases hxi : x i with
  | none => rfl
  | some b =>
      cases b with
      | true =>
          have hmem : i ∈ T := by
            rw [hT]
            simp [hxi]
          have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
      | false =>
          have hmem : i ∈ F := by
            rw [hF]
            simp [hxi]
          have hpos : 0 < F.card := Finset.card_pos.mpr ⟨i, hmem⟩
          omega

private lemma oma430375_shell_eq_singleton {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    shell n δ = {fun _ => none} := by
  ext x
  constructor
  · intro hx
    have hx' : mean f x ∈ Set.Icc 0 δ ∧
        mean (fun a => -f a) x ∈ Set.Icc 0 δ := by
      simpa [shell] using hx
    rcases hx' with ⟨h1, h2⟩
    have hneg : mean (fun a => -f a) x = -mean f x := by
      simp [mean, Finset.sum_neg_distrib, neg_div]
    have h2' : 0 ≤ -mean f x := by
      simpa [hneg] using h2.1
    have hm0 : mean f x = 0 := by
      linarith [h1.1, h2']
    have hsum : (∑ i : Fin (n + 1), f (x i)) = 0 := by
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hm : (∑ i : Fin (n + 1), f (x i)) / (n + 1 : ℝ) = 0 := by
        simpa [mean] using hm0
      exact (div_eq_zero_iff.mp hm).resolve_right (ne_of_gt hpos)
    have hall := oma430375_sum_f_eq_zero_imp_all_none hsum
    rw [Finset.mem_singleton]
    funext i
    exact hall i
  · intro hx
    have hxeq : x = (fun _ => none : Fin (n + 1) → A) := by
      simpa using hx
    rw [hxeq]
    simp [shell, mean, f, Set.mem_Icc, hδ.le]

private lemma oma430375_mass_eq_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    mass n δ = 0 := by
  rw [mass, oma430375_shell_eq_singleton hδ]
  simp

private lemma oma430375_exists_L :
    ∃ L : ℝ → ℝ,
      (∀ δ, 0 < δ →
        Filter.Tendsto (fun n => mass n δ) Filter.atTop (nhds (L δ))) ∧
      Filter.Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro δ hδ
    have hconst : (fun n => mass n δ) = fun _ => (0 : ℝ) := by
      funext n
      exact oma430375_mass_eq_zero hδ
    rw [hconst]
    exact tendsto_const_nhds
  · exact tendsto_const_nhds

private lemma oma430375_exists_t :
    ∃ t : ℝ,
      (∑ a : A, p t a * f a) = 0 ∧
      (∑ a : A, p t a * (-f a)) = 0 := by
  let t : ℝ := Real.log (Real.sqrt 2) / (1 + Real.sqrt 2)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hden_pos : 0 < 1 + Real.sqrt 2 := by linarith
  have hden_ne : (1 + Real.sqrt 2) ≠ 0 := ne_of_gt hden_pos
  have hlin : Real.log (Real.sqrt 2) + t * (-Real.sqrt 2) = t := by
    dsimp [t]
    field_simp [hden_ne]
    ring
  have hrel : Real.exp t = Real.sqrt 2 * Real.exp (t * (-Real.sqrt 2)) := by
    calc
      Real.exp t = Real.exp (Real.log (Real.sqrt 2) + t * (-Real.sqrt 2)) := by
        rw [hlin]
      _ = Real.exp (Real.log (Real.sqrt 2)) * Real.exp (t * (-Real.sqrt 2)) := by
        rw [Real.exp_add]
      _ = Real.sqrt 2 * Real.exp (t * (-Real.sqrt 2)) := by
        rw [Real.exp_log hs_pos]
  have hnum : (∑ a : A, Real.exp (t * f a) * f a) = 0 := by
    rw [oma430375_sum_A]
    simp only [f, mul_zero, Real.exp_zero, zero_mul, one_mul, mul_one, zero_add, add_zero]
    rw [hrel]
    ring
  have hsum_pf : (∑ a : A, p t a * f a) =
      (∑ a : A, Real.exp (t * f a) * f a) /
        (∑ b : A, Real.exp (t * f b)) := by
    calc
      (∑ a : A, p t a * f a)
          = ∑ a : A,
              (Real.exp (t * f a) * f a) / (∑ b : A, Real.exp (t * f b)) := by
            apply Finset.sum_congr rfl
            intro a _
            simp only [p, div_eq_mul_inv]
            ring
      _ = (∑ a : A, Real.exp (t * f a) * f a) /
            (∑ b : A, Real.exp (t * f b)) := by
            rw [Finset.sum_div]
  have hpf : (∑ a : A, p t a * f a) = 0 := by
    rw [hsum_pf, hnum]
    simp
  have hpnf : (∑ a : A, p t a * (-f a)) = 0 := by
    calc
      (∑ a : A, p t a * (-f a)) = ∑ a : A, -(p t a * f a) := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [mul_neg]
      _ = -(∑ a : A, p t a * f a) := by
        rw [Finset.sum_neg_distrib]
      _ = 0 := by
        rw [hpf]
        simp
  exact ⟨t, hpf, hpnf⟩

private lemma oma430375_p_pos (t : ℝ) : 0 < p t (some true) := by
  have hZpos : 0 < ∑ b : A, Real.exp (t * f b) := by
    apply Finset.sum_pos
    · intro b _
      exact Real.exp_pos (t * f b)
    · exact ⟨none, Finset.mem_univ _⟩
  rw [p]
  exact div_pos (Real.exp_pos (t * f (some true))) hZpos

theorem OMA.solution : type_of% @OMA.S_mo_430375.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n δ hδ
    exact oma430375_shell_eq_singleton hδ
  · exact oma430375_exists_t
  · intro n δ hδ
    exact oma430375_mass_eq_zero hδ
  · exact oma430375_exists_L
  · intro t
    exact oma430375_p_pos t
