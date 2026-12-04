import OMAStatements.S_mo_100254

open OMA.S_mo_100254

namespace OMA.X_mo_100254

noncomputable def p0 (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

theorem p0_pos (n : ℕ) : 0 < p0 n := by unfold p0; positivity

theorem p0_sum : HasSum p0 1 := by
  have := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
  have e : (fun i : ℕ => (1 / 2 : ℝ) * (1 / 2) ^ i) = p0 := by
    funext n; unfold p0; rw [pow_succ]; ring
  rw [e, show (1 / 2 : ℝ) * 2 = 1 by norm_num] at this
  exact this

theorem p0_mean : HasSum (fun n : ℕ => -(n : ℝ) * p0 n) (-1) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
  have := (h.mul_left (-1 / 2 : ℝ))
  have e : (fun i : ℕ => (-1 / 2 : ℝ) * (i * (1 / 2) ^ i)) = fun n : ℕ => -(n : ℝ) * p0 n := by
    funext n; unfold p0; rw [pow_succ]; ring
  rw [e, show (-1 / 2 : ℝ) * (1 / 2 / (1 - 1 / 2) ^ 2) = -1 by norm_num] at this
  exact this

noncomputable def pN (N : ℕ) (n : ℕ) : ℝ := (1 / 2) * p0 n + (1 / 2) * (if n = N then 1 else 0)

theorem pN_law (N : ℕ) : UnboundedLaw (pN N) (-(1 + N) / 2) := by
  refine ⟨fun n => ?_, ?_, ?_, fun M => ⟨M, le_refl _, ?_⟩⟩
  · unfold pN; have := p0_pos n; split_ifs <;> positivity
  · have h1 := p0_sum.mul_left (1 / 2)
    have h2 := (hasSum_ite_eq N (1 : ℝ)).mul_left (1 / 2)
    have := h1.add h2
    have e : (fun b => 1 / 2 * p0 b + 1 / 2 * if b = N then (1 : ℝ) else 0) = pN N := rfl
    rw [e, show (1 / 2 : ℝ) * 1 + 1 / 2 * 1 = 1 by norm_num] at this
    exact this
  · have h1 := p0_mean.mul_left (1 / 2)
    have h2 := (hasSum_ite_eq N (-(N : ℝ))).mul_left (1 / 2)
    have := h1.add h2
    have e : (fun b : ℕ => 1 / 2 * (-(b : ℝ) * p0 b) + 1 / 2 * if b = N then -(N : ℝ) else 0) =
        fun n : ℕ => -(n : ℝ) * pN N n := by
      funext n; unfold pN; split_ifs with h <;> simp [h] <;> ring
    rw [e, show (1 / 2 : ℝ) * (-1) + 1 / 2 * (-(N : ℝ)) = -(1 + N) / 2 by ring] at this
    exact this
  · unfold pN; have := p0_pos M; split_ifs <;> positivity

theorem lik_ge (N : ℕ) (w : List ℕ) :
    (1 / 2 : ℝ) ^ w.length * likelihood p0 w ≤ likelihood (pN N) w := by
  induction w with
  | nil => simp [likelihood]
  | cons a w ih =>
    simp only [likelihood, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    have ha : (1 / 2 : ℝ) * p0 a ≤ pN N a := by
      unfold pN; split_ifs <;> norm_num
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ w.length * (w.map p0).prod := by
      apply mul_nonneg (by positivity)
      apply List.prod_nonneg
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact (p0_pos b).le
    calc (1 / 2 : ℝ) ^ (w.length + 1) * (p0 a * (w.map p0).prod)
        = ((1 / 2) * p0 a) * ((1 / 2 : ℝ) ^ w.length * (w.map p0).prod) := by ring
      _ ≤ pN N a * (w.map (pN N)).prod :=
        mul_le_mul ha ih hnn ((pN_law N).1 a)

end OMA.X_mo_100254

open OMA.X_mo_100254 in
theorem OMA.solution : type_of% @OMA.S_mo_100254.main := by
  rintro ⟨c, hc, h⟩
  have hp0 : UnboundedLaw p0 (-1) :=
    ⟨fun n => (p0_pos n).le, p0_sum, p0_mean, fun N => ⟨N, le_refl _, p0_pos N⟩⟩
  have h0 := h p0 (-1) hp0
  -- some term is positive
  obtain ⟨w0, hw0⟩ : ∃ w, 0 < c w * likelihood p0 w := by
    by_contra hne
    push Not at hne
    have hz : ∀ w, c w * likelihood p0 w = 0 := fun w =>
      le_antisymm (hne w) (mul_nonneg (hc w) (List.prod_nonneg (by
        intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact (p0_pos b).le)))
    have : HasSum (fun w => c w * likelihood p0 w) 0 := by
      simp only [hz]; exact hasSum_zero
    have := h0.unique this
    exact (Real.exp_pos (-1)).ne' this
  set δ := (1 / 2 : ℝ) ^ w0.length * (c w0 * likelihood p0 w0) with hδ
  have hδpos : 0 < δ := by positivity
  have hbound : ∀ N : ℕ, δ ≤ Real.exp (-(1 + N) / 2) := by
    intro N
    have hN := h (pN N) _ (pN_law N)
    have hnn : ∀ w, 0 ≤ c w * likelihood (pN N) w := fun w =>
      mul_nonneg (hc w) (List.prod_nonneg (by
        intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact (pN_law N).1 b))
    have hle := le_hasSum hN w0 (fun w _ => hnn w)
    calc δ = c w0 * ((1 / 2 : ℝ) ^ w0.length * likelihood p0 w0) := by rw [hδ]; ring
      _ ≤ c w0 * likelihood (pN N) w0 := mul_le_mul_of_nonneg_left (lik_ge N w0) (hc w0)
      _ ≤ _ := hle
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have h1 := hbound N
  have h2 := Real.add_one_le_exp ((1 + N) / 2)
  have h3 : Real.exp (-(1 + N) / 2) * Real.exp ((1 + N) / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hN' : 2 < N * δ := by rwa [div_lt_iff₀ hδpos] at hN
  have hE := Real.exp_pos (-(1 + N) / 2)
  nlinarith
