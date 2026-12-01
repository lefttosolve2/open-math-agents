import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
/- References:
OpenAI, BooleanCubeProduct, derivative_correlations_force_additive_quadruples, 2026, https://github.com/openai/math/blob/3344da59991e/lean/OAI/Combinatorics/Progressions/Estimates/BooleanCubeProduct.lean
OpenAI, NativeSelectedCorrelators, exists_many_correlated_additive_quadruples, 2026, https://github.com/openai/math/blob/3344da59991e/lean/OAI/Combinatorics/Progressions/Estimates/NativeSelectedCorrelators.lean
-/

open scoped BigOperators

namespace Erdos142Quadruples

private lemma expect_square {I : Type*} [Fintype I] (r : I → ℝ) :
    (𝔼 i, r i) ^ 2 ≤ 𝔼 i, r i ^ 2 := by
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    have hp : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset I)) (f := r)
    rw [Finset.card_univ] at hs
    simp only [Fintype.expect_eq_sum_div_card, div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hp) hp).mpr
    calc
      _ ≤ ((Fintype.card I : ℝ) * ∑ i, r i ^ 2) * Fintype.card I :=
        mul_le_mul_of_nonneg_right hs hp.le
      _ = _ := by ring

private lemma weighted_expect_square {I : Type*} [Fintype I] (w v : I → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖𝔼 i, w i * v i‖ ^ 2 ≤ 𝔼 i, ‖v i‖ ^ 2 := by
  have h : ‖𝔼 i, w i * v i‖ ≤ 𝔼 i, ‖v i‖ :=
    (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le_expect fun i _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw i))
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (expect_square _)

private lemma star_expect {I : Type*} [Fintype I] (v : I → ℂ) :
    star (𝔼 i, v i) = 𝔼 i, star (v i) := by
  change Complex.conjCLE (𝔼 i, v i) = 𝔼 i, Complex.conjCLE (v i)
  exact map_expect (Complex.conjCLE.toLinearEquiv.toLinearMap.restrictScalars ℚ≥0)
    v Finset.univ

private lemma ofReal_expect {I : Type*} [Fintype I] (v : I → ℝ) :
    (↑(𝔼 i, v i) : ℂ) = 𝔼 i, (v i : ℂ) := by
  exact map_expect (Complex.ofRealCLM.toLinearMap.restrictScalars ℚ≥0) v Finset.univ

private lemma norm_square_cast (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = z * star z := by
  rw [Complex.sq_norm]
  exact (Complex.mul_conj z).symm

private lemma square_expect_expand {I : Type*} [Fintype I] (v : I → ℂ) :
    (↑(‖𝔼 i, v i‖ ^ 2) : ℂ) = 𝔼 i, 𝔼 j, v i * star (v j) := by
  rw [norm_square_cast, star_expect, Finset.expect_mul]
  simp_rw [Finset.mul_expect]

private lemma norm_cast_nonneg {a : ℝ} (ha : 0 ≤ a) : ‖(a : ℂ)‖ = a := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

/-- Two applications of Cauchy–Schwarz bound a weighted matrix average by its box average. -/
private lemma matrix_bound {I : Type*} [Fintype I] (K : I → I → ℂ) (f : I → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖𝔼 y, star (f y) * (𝔼 x, f x * K x y)‖ ^ 4 ≤
      ‖𝔼 q : I × I, 𝔼 y, 𝔼 z,
        (K q.1 y * star (K q.2 y)) * star (K q.1 z * star (K q.2 z))‖ := by
  let C (q : I × I) := 𝔼 y, K q.1 y * star (K q.2 y)
  let w (q : I × I) := f q.1 * star (f q.2)
  have hw (q : I × I) : ‖w q‖ ≤ 1 := by
    simp only [w, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
  have hfirst : (↑(𝔼 y, ‖𝔼 x, f x * K x y‖ ^ 2) : ℂ) = 𝔼 q, w q * C q := by
    calc
      _ = 𝔼 y, 𝔼 q : I × I, (f q.1 * K q.1 y) * star (f q.2 * K q.2 y) := by
        simp only [ofReal_expect, square_expect_expand, ← Finset.univ_product_univ,
          Finset.expect_product]
      _ = _ := by
        rw [Finset.expect_comm]
        apply Finset.expect_congr rfl
        intro q _
        simp only [w, C]
        rw [Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro y _
        simp only [star_mul]
        ring
  have h₁ := weighted_expect_square (fun y => star (f y)) (fun y => 𝔼 x, f x * K x y)
    (by simpa only [norm_star] using hf)
  have h₁' : ‖𝔼 y, star (f y) * (𝔼 x, f x * K x y)‖ ^ 2 ≤ ‖𝔼 q, w q * C q‖ := by
    rw [← hfirst, norm_cast_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
    exact h₁
  have hlast : (↑(𝔼 q, ‖C q‖ ^ 2) : ℂ) =
      𝔼 q : I × I, 𝔼 y, 𝔼 z,
        (K q.1 y * star (K q.2 y)) * star (K q.1 z * star (K q.2 z)) := by
    simp only [ofReal_expect, C, square_expect_expand]
  calc
    _ = (‖𝔼 y, star (f y) * (𝔼 x, f x * K x y)‖ ^ 2) ^ 2 := by ring
    _ ≤ ‖𝔼 q, w q * C q‖ ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁' 2
    _ ≤ 𝔼 q, ‖C q‖ ^ 2 := weighted_expect_square w C hw
    _ = _ := by
      rw [← hlast, norm_cast_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]


private noncomputable def align (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

private lemma align_norm (z : ℂ) : ‖align z‖ = 1 := by
  by_cases hz : z = 0
  · simp [align, hz]
  · have hp := norm_pos_iff.mpr hz
    simp [align, hz, hp.ne']

private lemma align_mul (z : ℂ) : align z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hz).ne'
    rw [align, if_neg hz, div_mul_eq_mul_div, mul_comm (star z) z, ← norm_square_cast,
      Complex.ofReal_pow, pow_two, mul_div_cancel_right₀ _ hc]

private noncomputable def quadValue {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G → G → ℂ) (a h k : G) : ℝ :=
  ‖𝔼 x, star (g h x) * g (h - a) (x + a) * g k x * star (g (k - a) (x + a))‖

private lemma correlation_fourth {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (g : G → G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 h, ‖𝔼 x, f x * star (f (x + h)) * star (g h x)‖) ^ 4 ≤
      𝔼 a, 𝔼 h, 𝔼 k, quadValue g a h k := by
  let c (h : G) := 𝔼 x, f x * star (f (x + h)) * star (g h x)
  let B (h x : G) := align (c h) * star (g h x)
  let K (x y : G) := B (y - x) x
  have hs : (↑(𝔼 h, ‖c h‖) : ℂ) = 𝔼 y, star (f y) * (𝔼 x, f x * K x y) := by
    calc
      _ = 𝔼 h, align (c h) * c h := by simp only [ofReal_expect, align_mul]
      _ = 𝔼 h, 𝔼 x, f x * star (f (x + h)) * B h x := by
        simp only [c, B, Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro h _
        apply Finset.expect_congr rfl
        intro x _
        ring
      _ = 𝔼 x, 𝔼 y, f x * star (f y) * K x y := by
        rw [Finset.expect_comm]
        apply Finset.expect_congr rfl
        intro x _
        apply Fintype.expect_equiv (Equiv.addLeft x)
        intro h
        simp [K, add_comm x h]
      _ = _ := by
        rw [Finset.expect_comm]
        simp only [Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro y _
        apply Finset.expect_congr rfl
        intro x _
        ring
  let P (x a h k : G) := (B h x * star (B (h - a) (x + a))) *
    star (B k x * star (B (k - a) (x + a)))
  have hbox :
      (𝔼 x, 𝔼 a, 𝔼 h, 𝔼 k, P x a h k) =
        𝔼 q : G × G, 𝔼 y, 𝔼 z,
          (K q.1 y * star (K q.2 y)) * star (K q.1 z * star (K q.2 z)) := by
    simp only [← Finset.univ_product_univ, Finset.expect_product]
    apply Finset.expect_congr rfl
    intro x _
    apply Fintype.expect_equiv (Equiv.addLeft x)
    intro a
    apply Fintype.expect_equiv (Equiv.addLeft x)
    intro h
    apply Fintype.expect_equiv (Equiv.addLeft x)
    intro k
    have hsub (t : G) : (x + t) - (x + a) = t - a := by abel
    have hbase (t : G) : (x + t) - x = t := by abel
    have htranslate (t : G) : Equiv.addLeft x t = x + t := rfl
    simp only [P, K, htranslate, hsub, hbase]
  have hp (a h k : G) : ‖𝔼 x, P x a h k‖ = quadValue g a h k := by
    let A := align (c h) * star (align (c (h - a))) *
      star (align (c k)) * align (c (k - a))
    have ha : ‖A‖ = 1 := by simp [A, align_norm]
    have he : (𝔼 x, P x a h k) = A *
        (𝔼 x, star (g h x) * g (h - a) (x + a) * g k x * star (g (k - a) (x + a))) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      simp only [A, P, B, star_mul, star_star]
      ring
    rw [he, norm_mul, ha, one_mul, quadValue]
  have hrotate : (𝔼 x, 𝔼 a, 𝔼 h, 𝔼 k, P x a h k) =
      𝔼 a, 𝔼 h, 𝔼 k, 𝔼 x, P x a h k := by
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro a _
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro h _
    rw [Finset.expect_comm]
  have hcs := matrix_bound K f hf
  rw [← hs, norm_cast_nonneg (Finset.expect_nonneg fun _ _ => norm_nonneg _),
    ← hbox, hrotate] at hcs
  refine hcs.trans ((RCLike.norm_expect_le (K := ℂ)).trans ?_)
  apply Finset.expect_le_expect
  intro a _
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  apply Finset.expect_le_expect
  intro h _
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  apply Finset.expect_le_expect
  intro k _
  exact (hp a h k).le


private lemma indicator_expect {I : Type*} [Fintype I] (S : Finset I)
    [DecidablePred (· ∈ S)] :
    (𝔼 t : I, if t ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) / Fintype.card I := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp

private lemma many_quads {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (g : G → G → ℂ) (H : Finset G) (δ : ℝ)
    (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ h x, ‖g h x‖ ≤ 1)
    (hz : ∀ h, h ∉ H → ∀ x, g h x = 0)
    (hd : δ * Fintype.card G ≤ (H.card : ℝ))
    (hr : ∀ h ∈ H, δ ≤ ‖𝔼 x, f x * star (f (x + h)) * star (g h x)‖) :
    ∃ T : Finset (G × G × G), δ ^ 8 / 2 * (Fintype.card G : ℝ) ^ 3 ≤ (T.card : ℝ) ∧
      ∀ t ∈ T, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H ∧
        δ ^ 8 / 2 ≤ quadValue g t.1 t.2.1 t.2.2 := by
  classical
  have hm : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hmean : δ ^ 2 ≤ 𝔼 h, ‖𝔼 x, f x * star (f (x + h)) * star (g h x)‖ := by
    calc
      δ ^ 2 = δ * δ := pow_two δ
      _ ≤ δ * ((H.card : ℝ) / Fintype.card G) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hm).2 hd) hδ.le
      _ = 𝔼 h, δ * (if h ∈ H then 1 else 0) := by rw [← indicator_expect, Finset.mul_expect]
      _ ≤ _ := by
        apply Finset.expect_le_expect
        intro h _
        by_cases hh : h ∈ H
        · simpa [hh] using hr h hh
        · simp [hh]
  let v (t : G × G × G) := quadValue g t.1 t.2.1 t.2.2
  have havg : δ ^ 8 ≤ 𝔼 t, v t := by
    simp only [v, ← Finset.univ_product_univ, Finset.expect_product]
    calc
      _ = (δ ^ 2) ^ 4 := by ring
      _ ≤ _ := (pow_le_pow_left₀ (sq_nonneg _) hmean 4).trans (correlation_fourth f g hf)
  have hle (t : G × G × G) : v t ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    simp only [norm_mul, norm_star]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hg _ _)
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hg _ _)
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg _ _)).trans (hg _ _)
  let b := δ ^ 8 / 2
  let T := Finset.univ.filter fun t => b ≤ v t
  have hb : 0 < b := by dsimp [b]; positivity
  have hupper : (𝔼 t, v t) ≤ b + (T.card : ℝ) / Fintype.card (G × G × G) := by
    rw [← indicator_expect T, ← Finset.expect_const (Finset.univ_nonempty :
      (Finset.univ : Finset (G × G × G)).Nonempty) b, ← Finset.expect_add_distrib]
    apply Finset.expect_le_expect
    intro t _
    by_cases ht : t ∈ T
    · simp only [if_pos ht]
      linarith [hle t]
    · simp only [if_neg ht, add_zero]
      have hn : ¬ b ≤ v t := by simpa [T] using ht
      exact (lt_of_not_ge hn).le
  have hcards : (Fintype.card (G × G × G) : ℝ) = (Fintype.card G : ℝ) ^ 3 := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    ring
  refine ⟨T, ?_, ?_⟩
  · rw [← hcards]
    apply (le_div_iff₀ (by rw [hcards]; positivity)).mp
    dsimp [b] at hupper
    linarith
  · intro t ht
    have ht' : b ≤ v t := (Finset.mem_filter.mp ht).2
    have hp : 0 < quadValue g t.1 t.2.1 t.2.2 := hb.trans_le ht'
    refine ⟨?_, ?_, ?_, ?_, ht'⟩
    · by_contra hn
      simp [quadValue, hz _ hn] at hp
    · by_contra hn
      simp [quadValue, hz _ hn] at hp
    · by_contra hn
      simp [quadValue, hz _ hn] at hp
    · by_contra hn
      simp [quadValue, hz _ hn] at hp


/-- Triangular dependence makes the contributing integer tuple unique, when it exists. -/
private lemma chart_bound {d : ℕ} (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i) ℝ)
    (b : (Fin d → ℝ) → ℝ) (hb : ∀ z, b z ∈ Set.Icc 0 1)
    (hs : ∀ z, b z ≠ 0 → ∀ i, |z i| ≤ 1 / 4) (u : ℝ) :
    ‖(↑(∑' z : Fin d → ℤ, b (fun i => (z i : ℝ) -
      MvPolynomial.aeval (Sum.elim (fun _ => u)
        (fun j => (z (j.castLE i.isLt.le) : ℝ))) (P i))) : ℂ)‖ ≤ 1 := by
  let eval (z : Fin d → ℤ) (i : Fin d) : ℝ :=
    MvPolynomial.aeval (Sum.elim (fun _ => u)
      (fun j => (z (j.castLE i.isLt.le) : ℝ))) (P i)
  let v (z : Fin d → ℤ) (i : Fin d) := (z i : ℝ) - eval z i
  change ‖(↑(∑' z, b (v z)) : ℂ)‖ ≤ 1
  have hu (z z' : Fin d → ℤ) (hz : b (v z) ≠ 0) (hz' : b (v z') ≠ 0) : z = z' := by
    have h (m : ℕ) : ∀ hm : m < d, z ⟨m, hm⟩ = z' ⟨m, hm⟩ := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm
        let i : Fin d := ⟨m, hm⟩
        have he : eval z i = eval z' i := by
          unfold eval
          apply congrArg (fun a : Unit ⊕ Fin i → ℝ => MvPolynomial.aeval a (P i))
          funext a
          cases a with
          | inl a => rfl
          | inr j =>
            change (z (j.castLE i.isLt.le) : ℝ) = (z' (j.castLE i.isLt.le) : ℝ)
            exact congrArg (fun t : ℤ => (t : ℝ)) (ih j.val j.isLt (j.isLt.trans hm))
        have hab := abs_sub (v z i) (v z' i)
        have ha := hs (v z) hz i
        have ha' := hs (v z') hz' i
        have hd : (z i : ℝ) - (z' i : ℝ) = v z i - v z' i := by
          simp only [v, he]
          ring
        by_contra hn
        have hInt : (1 : ℤ) ≤ |z i - z' i| := Int.one_le_abs (sub_ne_zero.mpr hn)
        have hReal : (1 : ℝ) ≤ |(z i : ℝ) - (z' i : ℝ)| := by exact_mod_cast hInt
        rw [hd] at hReal
        linarith
    funext i
    exact h i.val i.isLt
  by_cases hex : ∃ z, b (v z) ≠ 0
  · obtain ⟨z, hz⟩ := hex
    rw [tsum_eq_single z (fun z' hn => by
      by_contra hz'
      exact hn (hu z' z hz' hz))]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb (v z)).1]
    exact (hb (v z)).2
  · have hz (z) : b (v z) = 0 := by
      by_contra hn
      exact hex ⟨z, hn⟩
    simp [hz]

private lemma enlarge_parameter (k : ℕ) (p : ℝ) (hk : 2 ≤ k) (hp : 2 ≤ p) :
    let y := (p + k) ^ k
    let y' := (p + (↑(k + 4) : ℝ)) ^ (k + 4)
    y ≤ y' ∧ Real.exp (-y') ≤ Real.exp (-y) ^ 8 / 2 := by
  dsimp only
  let y : ℝ := (p + k) ^ k
  let y' : ℝ := (p + (↑(k + 4) : ℝ)) ^ (k + 4)
  change y ≤ y' ∧ Real.exp (-y') ≤ Real.exp (-y) ^ 8 / 2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hbase : 2 ≤ p + (k : ℝ) := by linarith
  have hy : 1 ≤ y := one_le_pow₀ (by linarith : 1 ≤ p + (k : ℝ))
  have h16 : y * 16 ≤ y' := calc
    _ ≤ y * (p + k) ^ 4 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hbase 4
      norm_num at hpow
      exact hpow
    _ = (p + k) ^ (k + 4) := by rw [pow_add]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ p + (k : ℝ))
      push_cast
      linarith
  have hexp : Real.exp (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  refine ⟨by linarith, ?_⟩
  calc
    Real.exp (-y') ≤ Real.exp (-y * 8 + -1) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-y) ^ 8 * Real.exp (-1) := by
      rw [Real.exp_add, mul_comm (-y) 8]
      exact congrArg (fun t : ℝ => t * Real.exp (-1)) (Real.exp_nat_mul (-y) 8)
    _ ≤ Real.exp (-y) ^ 8 / 2 := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)

end Erdos142Quadruples

open Erdos142Quadruples

-- Step H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1 (reductions/Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.lean)
-- Credit: @julianibarz
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1
  intro A M U Q Q' d hQ
  obtain ⟨k, hk, hq⟩ := hQ
  refine ⟨k + 4, by omega, ?_⟩
  intro n p hp f hf hm
  let y : ℝ := (p + k) ^ k
  let y' : ℝ := (p + (↑(k + 4) : ℝ)) ^ (k + 4)
  let δ := Real.exp (-y)
  obtain ⟨hyy, hδ'⟩ : y ≤ y' ∧ Real.exp (-y') ≤ δ ^ 8 / 2 :=
    enlarge_parameter k p hk hp
  obtain ⟨H, hd, hH⟩ := hq n p hp f hf hm
  let g (h x : ZMod n) : ℂ :=
    if hh : h ∈ H then Classical.choose (hH h hh) x else 0
  have hg (h : ZMod n) (hh : h ∈ H) :
      A n (d + 2) y (g h) ∧ δ ≤ ‖𝔼 x, f x * star (f (x+h)) * star (g h x)‖ := by
    have he : g h = Classical.choose (hH h hh) := by
      funext x
      exact dif_pos hh
    rw [he]
    exact Classical.choose_spec (hH h hh)
  have hz (h : ZMod n) (hh : h ∉ H) (x : ZMod n) : g h x = 0 := dif_neg hh
  have hbound (h x : ZMod n) : ‖g h x‖ ≤ 1 := by
    by_cases hh : h ∈ H
    · obtain ⟨r, w, P, b, L, hw, hws, hP, hb, hs, hL, hy, he⟩ := (hg h hh).1
      rw [he x]
      exact chart_bound P b hb hs (x.val : ℝ)
    · simp [hz h hh x]
  have hcard : Fintype.card (ZMod n) = (n : ℕ) := ZMod.card _
  obtain ⟨T, ht, hT⟩ := many_quads f g H δ (Real.exp_pos _) hf hbound hz
    (by rw [hcard]; exact hd) (fun h hh => (hg h hh).2)
  have hδle : Real.exp (-y') ≤ δ := Real.exp_le_exp.mpr (by linarith)
  refine ⟨H, g, T, (mul_le_mul_of_nonneg_right hδle (by positivity)).trans hd, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨ha, hc⟩ := hg h hh
    obtain ⟨r, w, P, b, L, hw, hws, hP, hb, hs, hL, hy, he⟩ := ha
    exact ⟨⟨r, w, P, b, L, hw, hws, hP, hb, hs, hL, hy.trans hyy, he⟩, hδle.trans hc⟩
  · rw [hcard] at ht
    exact (mul_le_mul_of_nonneg_right hδ' (by positivity)).trans ht
  · intro t ht
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hT t ht
    exact ⟨h₁, h₂, h₃, h₄, hδ'.trans h₅⟩
