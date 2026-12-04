import OMAStatements.S_mo_100254
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_100254.main := by
  rintro ⟨contribution, hnonneg, hlaw⟩
  have hgeom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa only [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] using h
  have hcoef_geom : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    simpa only [show (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 by norm_num] using h
  have hlik_nonneg : ∀ (p : ℕ → ℝ), (∀ n, 0 ≤ p n) → ∀ w : List ℕ,
      0 ≤ OMA.S_mo_100254.likelihood p w := by
    intro p hp w
    unfold OMA.S_mo_100254.likelihood
    induction w with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg (hp x) ih
  let p₀ : ℕ → ℝ := fun n => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n
  have hp₀_law : OMA.S_mo_100254.UnboundedLaw p₀ (-1) := by
    refine ⟨fun n => by positivity, ?_, ?_, fun N => ⟨N, le_refl N, by positivity⟩⟩
    · simpa only [p₀, show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hgeom.mul_left (1 / 2 : ℝ)
    · have h := hcoef_geom.mul_left (-(1 / 2 : ℝ))
      have heq : (fun n : ℕ => -(1 / 2 : ℝ) * ((n : ℝ) * (1 / 2 : ℝ) ^ n)) =
          (fun n : ℕ => -(n : ℝ) * p₀ n) := by
        funext n; dsimp only [p₀]; ring
      rw [heq] at h
      simpa only [show -(1 / 2 : ℝ) * 2 = -1 by norm_num] using h
  have hpos_ex : ∃ w₀ : List ℕ, 0 < contribution w₀ := by
    by_contra h
    push Not at h
    have hzero : ∀ w, contribution w = 0 := fun w => le_antisymm (h w) (hnonneg w)
    have hsum0 := hlaw p₀ (-1) hp₀_law
    have hfun : (fun w => contribution w * OMA.S_mo_100254.likelihood p₀ w) = fun _ => 0 := by
      funext w; simp [hzero w]
    rw [hfun] at hsum0
    exact (Real.exp_pos (-1)).ne' (hsum0.unique hasSum_zero)
  obtain ⟨w₀, hw₀⟩ := hpos_ex
  have hbound_ex : ∃ M : ℕ, ∀ x ∈ w₀, x ≤ M := by
    clear hw₀
    induction w₀ with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max a M, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact le_trans (hM x hx') (le_max_right _ _)
  obtain ⟨M, hM⟩ := hbound_ex
  let q : ℝ := 1 / (2 * ((M : ℝ) + 1))
  have hq_pos : 0 < q := by positivity
  let c : ℝ := q ^ w₀.length
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := contribution w₀ * c
  have hδ_pos : 0 < δ := mul_pos hw₀ hc_pos
  let N : ℕ := max (M + 1) (Nat.ceil (4 / δ) + 1)
  have hMN : M < N := Nat.lt_of_succ_le (le_max_left _ _)
  have hN_gt : 4 / δ < (N : ℝ) := by
    have h1 : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / δ) + 1 : ℕ) ≤ N := le_max_right _ _
    have h3 : (Nat.ceil (4 / δ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  let p₁ : ℕ → ℝ := fun n => if n ≤ M then q else 0
  let p₂ : ℕ → ℝ := fun n => if n < N then 0 else (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n - N)
  let p : ℕ → ℝ := fun n => p₁ n + p₂ n
  have hp_nonneg : ∀ n, 0 ≤ p n := by
    intro n
    have h1 : 0 ≤ p₁ n := by dsimp only [p₁]; split_ifs <;> positivity
    have h2 : 0 ≤ p₂ n := by dsimp only [p₂]; split_ifs <;> positivity
    linarith
  have hp₁_sum : HasSum p₁ (1 / 2 : ℝ) := by
    have h : HasSum p₁ (∑ n ∈ Finset.range (M + 1), p₁ n) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range (M + 1)) (f := p₁) (by
        intro b hb
        simp only [Finset.mem_range, not_lt] at hb
        simp [p₁, show ¬ b ≤ M by omega])
    have hval : ∑ n ∈ Finset.range (M + 1), p₁ n = 1 / 2 := by
      have hcongr : ∑ n ∈ Finset.range (M + 1), p₁ n = ∑ _ ∈ Finset.range (M + 1), q := by
        refine Finset.sum_congr rfl fun n hn => ?_
        simp only [Finset.mem_range] at hn
        simp [p₁, show n ≤ M by omega]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [q]
      push_cast
      have hm1 : (M : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rwa [hval] at h
  have hp₂_sum : HasSum p₂ (1 / 2 : ℝ) := by
    have hshift : HasSum (fun k : ℕ => p₂ (k + N)) (1 / 2 : ℝ) := by
      have hfun : (fun k : ℕ => p₂ (k + N)) = fun k : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
        funext k
        simp only [p₂, show ¬ k + N < N by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [hfun]
      simpa only [show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] using hgeom.mul_left (1 / 4 : ℝ)
    have hiff := (hasSum_nat_add_iff (f := p₂) N).mp hshift
    have hpre : ∑ i ∈ Finset.range N, p₂ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      simp [p₂, hi]
    simpa only [hpre, add_zero] using hiff
  have hp_sum : HasSum p 1 := by
    simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using hp₁_sum.add hp₂_sum
  have hsum_neg : Summable (fun n : ℕ => -(n : ℝ) * p n) := by
    have hs1 : Summable (fun n : ℕ => -(n : ℝ) * p₁ n) := by
      refine summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun b hb => ?_
      simp only [Finset.mem_range, not_lt] at hb
      simp [p₁, show ¬ b ≤ M by omega]
    have hs2 : Summable (fun n : ℕ => -(n : ℝ) * p₂ n) := by
      rw [← summable_nat_add_iff N]
      have hfun : (fun k : ℕ => -((k + N : ℕ) : ℝ) * p₂ (k + N)) =
          fun k : ℕ => (-(1 / 4 : ℝ)) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) +
            (-((N : ℝ) / 4)) * (1 / 2 : ℝ) ^ k := by
        funext k
        simp only [p₂, show ¬ k + N < N by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add]
        ring
      rw [hfun]
      exact (hcoef_geom.summable.mul_left _).add (hgeom.summable.mul_left _)
    have hfun : (fun n : ℕ => -(n : ℝ) * p n) =
        fun n : ℕ => -(n : ℝ) * p₁ n + -(n : ℝ) * p₂ n := by
      funext n; dsimp only [p]; ring
    rw [hfun]
    exact hs1.add hs2
  let μ : ℝ := ∑' n : ℕ, -(n : ℝ) * p n
  have hμ : HasSum (fun n : ℕ => -(n : ℝ) * p n) μ := hsum_neg.hasSum
  have hp_unb : ∀ K, ∃ n ≥ K, 0 < p n := by
    intro K
    refine ⟨max K N, le_max_left _ _, ?_⟩
    have h1 : 0 ≤ p₁ (max K N) := by dsimp only [p₁]; split_ifs <;> positivity
    have h2 : 0 < p₂ (max K N) := by
      have hle : N ≤ max K N := le_max_right _ _
      simp only [p₂, show ¬ max K N < N by omega, ↓reduceIte]
      positivity
    dsimp only [p]
    linarith
  have hlaw_p : OMA.S_mo_100254.UnboundedLaw p μ := ⟨hp_nonneg, hp_sum, hμ, hp_unb⟩
  have hμ_le : μ ≤ -(N : ℝ) / 4 := by
    have hneg : HasSum (fun n : ℕ => (n : ℝ) * p n) (-μ) := by
      have h := hμ.neg
      simpa only [neg_mul, neg_neg] using h
    have hle := le_hasSum hneg N (fun j _ => mul_nonneg (Nat.cast_nonneg j) (hp_nonneg j))
    have hpN : p N = 1 / 4 := by
      have h1 : p₁ N = 0 := by simp [p₁, show ¬ N ≤ M by omega]
      have h2 : p₂ N = 1 / 4 := by simp [p₂]
      simp [p, h1, h2]
    rw [hpN] at hle
    linarith
  have hlik_eq : ∀ l : List ℕ, (∀ x ∈ l, x ≤ M) →
      OMA.S_mo_100254.likelihood p l = q ^ l.length := by
    intro l
    induction l with
    | nil => intro _; simp [OMA.S_mo_100254.likelihood]
    | cons a tl ih =>
      intro hal
      have haM : a ≤ M := hal a (List.mem_cons.mpr (Or.inl rfl))
      have haN : a < N := lt_of_le_of_lt haM hMN
      have hpa : p a = q := by simp [p, p₁, p₂, haM, haN]
      have hih := ih (fun x hx => hal x (List.mem_cons.mpr (Or.inr hx)))
      simp only [OMA.S_mo_100254.likelihood] at hih ⊢
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', hpa, hih]
  have hlik_w₀ : OMA.S_mo_100254.likelihood p w₀ = c := hlik_eq w₀ hM
  have hδ_le : δ ≤ Real.exp (-(N : ℝ) / 4) := by
    have hsum_w := hlaw p μ hlaw_p
    have hle1 := le_hasSum hsum_w w₀ (fun w _ => mul_nonneg (hnonneg w) (hlik_nonneg p hp_nonneg w))
    rw [hlik_w₀] at hle1
    exact le_trans hle1 (Real.exp_le_exp.mpr hμ_le)
  have hexp_ge : (N : ℝ) / 4 + 1 ≤ Real.exp ((N : ℝ) / 4) := Real.add_one_le_exp _
  have hprod_gt : 1 < δ * Real.exp ((N : ℝ) / 4) := by
    have h4 : 4 < δ * (N : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hN_gt
      linarith
    nlinarith
  have hexp_mul : Real.exp (-(N : ℝ) / 4) * Real.exp ((N : ℝ) / 4) = 1 := by
    rw [← Real.exp_add]
    have : -(N : ℝ) / 4 + (N : ℝ) / 4 = 0 := by ring
    rw [this, Real.exp_zero]
  have hprod_le : δ * Real.exp ((N : ℝ) / 4) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hδ_le (Real.exp_pos ((N : ℝ) / 4)).le
    linarith
  linarith
