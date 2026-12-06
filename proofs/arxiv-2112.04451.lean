import OMAStatements.S_arxiv_2112_04451
import Mathlib.Tactic

/-!
# Proof for arXiv 2112.04451 (The Space Lemma for martingales)

By induction on `l`, the martingale property `2 * d s = d (s ++ [false]) + d (s ++ [true])`
implies that the sum of `d (σ ++ List.ofFn τ)` over all `τ : Fin l → Bool` equals
`2 ^ l * d σ`. Since `d ≥ 0` everywhere, at most `2 ^ l / δ` extensions satisfy
`δ * d σ ≤ d (σ ++ List.ofFn τ)`. Taking `l = ⌈(k + 1) / (1 - 1 / δ)⌉₊ < 2 ^ l` yields
strictly more than `k` good extensions satisfying `d (σ ++ List.ofFn τ) < δ * d σ`.
-/

private def splitHead (l : ℕ) : (Fin (l + 1) → Bool) ≃ Bool × (Fin l → Bool) where
  toFun τ := (τ 0, fun i => τ i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv τ := by
    ext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  right_inv p := by
    ext
    · rfl
    · rfl

private lemma sum_martingale (d : List Bool → ℝ) (hm : OMA.S_arxiv_2112_04451.IsMartingale d) :
    ∀ (l : ℕ) (σ : List Bool),
      (∑ τ : Fin l → Bool, d (σ ++ List.ofFn τ)) = (2 : ℝ) ^ l * d σ := by
  intro l
  induction l with
  | zero =>
    intro σ
    simp
  | succ l ih =>
    intro σ
    have heq : (∑ τ : Fin (l + 1) → Bool, d (σ ++ List.ofFn τ)) =
        ∑ p : Bool × (Fin l → Bool), d ((σ ++ [p.1]) ++ List.ofFn p.2) := by
      refine Fintype.sum_equiv (splitHead l) _ _ ?_
      intro τ
      change d (σ ++ List.ofFn τ) = d ((σ ++ [τ 0]) ++ List.ofFn (fun i => τ i.succ))
      have hof : List.ofFn τ = τ 0 :: List.ofFn (fun i => τ i.succ) := by
        rw [List.ofFn_succ]
      rw [hof]
      simp [List.append_assoc]
    rw [heq, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [ih (σ ++ [true]), ih (σ ++ [false])]
    calc
      (2 : ℝ) ^ l * d (σ ++ [true]) + (2 : ℝ) ^ l * d (σ ++ [false])
          = (2 : ℝ) ^ l * (d (σ ++ [false]) + d (σ ++ [true])) := by ring
      _ = (2 : ℝ) ^ l * (2 * d σ) := by rw [hm.2 σ]
      _ = (2 : ℝ) ^ (l + 1) * d σ := by rw [pow_succ]; ring

/-- Proves `OMA.S_arxiv_2112_04451.main`. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04451.main := by
  intro δ k d σ hδ hk hm hpos
  let l := OMA.S_arxiv_2112_04451.len δ k
  let good : Finset (Fin l → Bool) :=
    Finset.univ.filter fun τ => d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  let bad : Finset (Fin l → Bool) :=
    Finset.univ.filter fun τ => ¬ d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ
  have hcard : good.card + bad.card = 2 ^ l := by
    have hu : good ∪ bad = Finset.univ := by
      ext τ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, good, bad]
      exact Classical.em (d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ)
    have hd : Disjoint good bad :=
      Finset.disjoint_filter.mpr fun τ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hbad_sum : (bad.card : ℝ) * ((δ : ℝ) * d σ) ≤ (2 : ℝ) ^ l * d σ := by
    calc
      (bad.card : ℝ) * ((δ : ℝ) * d σ)
          = ∑ _τ ∈ bad, ((δ : ℝ) * d σ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ bad, d (σ ++ List.ofFn τ) := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        have hmem := (Finset.mem_filter.mp hτ).2
        exact le_of_not_gt hmem
      _ ≤ ∑ τ : Fin l → Bool, d (σ ++ List.ofFn τ) :=
        Finset.sum_le_univ_sum_of_nonneg fun τ => hm.1 _
      _ = (2 : ℝ) ^ l * d σ := sum_martingale d hm l σ
  have hbad_le : (bad.card : ℝ) * (δ : ℝ) ≤ (2 : ℝ) ^ l := by
    have hle : ((bad.card : ℝ) * (δ : ℝ)) * d σ ≤ (2 : ℝ) ^ l * d σ := by
      linarith [hbad_sum]
    exact le_of_mul_le_mul_right hle hpos
  have hgood_ge : (2 : ℝ) ^ l * ((δ : ℝ) - 1) ≤ (good.card : ℝ) * (δ : ℝ) := by
    have hcardR : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ l := by exact_mod_cast hcard
    have hsub : (bad.card : ℝ) = (2 : ℝ) ^ l - (good.card : ℝ) := by linarith
    rw [hsub] at hbad_le
    linarith
  have hq : ((k : ℚ) + 1) * δ ≤ (l : ℚ) * (δ - 1) := by
    have h1d : (0 : ℚ) < 1 - 1 / δ := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hδ
    have hceil : ((k : ℚ) + 1) / (1 - 1 / δ) ≤ (l : ℚ) := Nat.le_ceil _
    have hmul : (k : ℚ) + 1 ≤ (l : ℚ) * (1 - 1 / δ) := (div_le_iff₀ h1d).mp hceil
    have hmul' := mul_le_mul_of_nonneg_right hmul (by linarith : (0 : ℚ) ≤ δ)
    have hdiv : (1 - 1 / δ) * δ = δ - 1 := by
      have hδ0 : δ ≠ 0 := by linarith
      field_simp [hδ0]
    nlinarith [hmul', hdiv]
  have hr : ((k : ℝ) + 1) * (δ : ℝ) ≤ (l : ℝ) * ((δ : ℝ) - 1) := by exact_mod_cast hq
  have hl2 : (l : ℝ) < (2 : ℝ) ^ l := by exact_mod_cast Nat.lt_two_pow_self (n := l)
  have hδR : (1 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hlt : ((k : ℝ) + 1) * (δ : ℝ) < (good.card : ℝ) * (δ : ℝ) := by
    have h1 : (l : ℝ) * ((δ : ℝ) - 1) < (2 : ℝ) ^ l * ((δ : ℝ) - 1) :=
      mul_lt_mul_of_pos_right hl2 (by linarith)
    linarith
  have hkg : (k : ℝ) + 1 < (good.card : ℝ) := lt_of_mul_lt_mul_right hlt (by linarith)
  have hk_nat : k < good.card := by exact_mod_cast (by linarith : (k : ℝ) < (good.card : ℝ))
  exact le_of_lt hk_nat
