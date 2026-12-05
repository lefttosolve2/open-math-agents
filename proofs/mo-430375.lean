import OMAStatements.S_mo_430375

-- Problem: High-dimensional uniform distribution
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA.S_mo_430375

lemma f_split (y : A) : f y = (if y = some true then 1 else 0) -
    Real.sqrt 2 * (if y = some false then 1 else 0) := by
  rcases y with _ | _ | _ <;> simp [f]

lemma sum_eq {n : ℕ} (x : Fin (n+1) → A) : ∑ i, f (x i) =
    ((Finset.univ.filter fun i => x i = some true).card : ℝ) -
      Real.sqrt 2 * ((Finset.univ.filter fun i => x i = some false).card : ℝ) := by
  rw [Finset.sum_congr rfl (fun i _ => f_split (x i)), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]

lemma all_none {n : ℕ} (x : Fin (n+1) → A) (h : ∑ i, f (x i) = 0) : x = fun _ => none := by
  rw [sum_eq] at h
  generalize ha : (Finset.univ.filter fun i => x i = some true).card = a at h
  generalize hb : (Finset.univ.filter fun i => x i = some false).card = b at h
  have hb0 : b = 0 := by
    by_contra hb'
    have hbpos : (b : ℝ) ≠ 0 := by exact_mod_cast hb'
    have hs : Real.sqrt 2 = (((a : ℚ) / b : ℚ) : ℝ) := by
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two.ne_rat _ hs
  have ha0 : a = 0 := by
    rw [hb0] at h
    simp at h
    exact_mod_cast h
  rw [ha0] at ha
  rw [hb0] at hb
  funext i
  have h1 := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp ha) (Finset.mem_univ i)
  have h2 := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hb) (Finset.mem_univ i)
  revert h1 h2
  generalize x i = y
  rcases y with _ | _ | _ <;> simp

lemma shell_eq (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : shell n δ = {fun _ => none} := by
  ext x
  simp only [shell, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    apply all_none
    have hn : (0 : ℝ) < n + 1 := by positivity
    simp only [mean] at h1 h2
    rw [Finset.sum_neg_distrib] at h2
    have e1 : 0 ≤ ∑ i, f (x i) := by
      have := mul_nonneg h1 hn.le
      rwa [div_mul_cancel₀ _ hn.ne'] at this
    have e2 : 0 ≤ -∑ i, f (x i) := by
      have := mul_nonneg h2 hn.le
      rwa [div_mul_cancel₀ _ hn.ne'] at this
    linarith
  · rintro rfl
    simp [mean, f, hδ.le]

end OMA.S_mo_430375

open OMA.S_mo_430375 in
theorem OMA.solution : type_of% @OMA.S_mo_430375.main := by
  have h3 : ∀ n δ, 0 < δ → mass n δ = 0 := by
    intro n δ hδ
    simp [mass, shell_eq n δ hδ]
  refine ⟨shell_eq, ?_, h3, ?_, ?_⟩
  · set t : ℝ := Real.log (Real.sqrt 2) / (1 + Real.sqrt 2) with ht
    have hs : 0 < 1 + Real.sqrt 2 := by positivity
    have hkey : Real.exp t = Real.sqrt 2 * Real.exp (t * -Real.sqrt 2) := by
      have e : t = Real.log (Real.sqrt 2) + t * -Real.sqrt 2 := by
        rw [ht]; field_simp; ring
      conv_lhs => rw [e]
      rw [Real.exp_add, Real.exp_log (by positivity)]
    have h1 : (∑ a : A, p t a * f a) = 0 := by
      simp only [p, Fintype.sum_option, Fintype.sum_bool, f]
      rw [mul_one, hkey]
      ring
    refine ⟨t, h1, ?_⟩
    simp only [mul_neg, Finset.sum_neg_distrib, h1, neg_zero]
  · refine ⟨fun _ => 0, fun δ hδ => ?_, tendsto_const_nhds⟩
    have : (fun n => mass n δ) = fun _ => 0 := funext fun n => h3 n δ hδ
    rw [this]
    exact tendsto_const_nhds
  · intro t
    exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
