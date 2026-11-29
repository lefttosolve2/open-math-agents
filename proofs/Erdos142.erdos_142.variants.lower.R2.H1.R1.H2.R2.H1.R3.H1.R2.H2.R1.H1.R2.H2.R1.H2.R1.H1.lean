import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H2.R1
-- Credit: @diesimones
-- H1 := ∀ (n : ℕ) (T : Finset ℕ), T ⊆ Icc 1 n →     let t := (T.card : ℝ)     let p := 2*(n : ℝ)+1     let μ := t^2/p     let C := fun d : ℕ => ((T.filter fun x => x+d∈T).card : ℝ)     2 * (∑ d ∈ Icc 1 n, (C d - μ)^2) + (t-μ)^2 =       t^2 + 2 * (∑ d ∈ Icc 1 n, (C d)^2) - t^4/p

lemma oma_pairs (n : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 n) :
    2 * ∑ d ∈ Finset.Icc 1 n, (T.filter fun x => x + d ∈ T).card = T.card * T.card - T.card := by
  classical
  set P := (T ×ˢ T).filter (fun q : ℕ × ℕ => q.1 < q.2) with hP
  have h1 : ∑ d ∈ Finset.Icc 1 n, (T.filter fun x => x + d ∈ T).card = P.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : ℕ × ℕ => q.2 - q.1) (t := Finset.Icc 1 n)
      (by
        intro q hq
        rw [Finset.mem_coe, hP, Finset.mem_filter, Finset.mem_product] at hq
        have := hT hq.1.2
        rw [Finset.mem_coe, Finset.mem_Icc]
        simp only [Finset.mem_Icc] at this
        dsimp only
        omega)]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 := (Finset.mem_Icc.mp hd).1
    apply Finset.card_bij (fun x _ => (x, x + d))
    · intro x hx
      simp only [Finset.mem_filter] at hx
      simp only [hP, Finset.mem_filter, Finset.mem_product, hx.1, hx.2, true_and]
      omega
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact h.1
    · intro q hq
      simp only [hP, Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨q.1, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨hq.1.1.1, ?_⟩
        have : q.1 + d = q.2 := by omega
        rw [this]; exact hq.1.1.2
      · ext <;> simp <;> omega
  have h2 : P.card + ((T ×ˢ T).filter (fun q : ℕ × ℕ => ¬ q.1 < q.2)).card = T.card * T.card := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_product]
  have h3 : ((T ×ˢ T).filter (fun q : ℕ × ℕ => ¬ q.1 < q.2)).card =
      ((T ×ˢ T).filter (fun q : ℕ × ℕ => q.2 < q.1)).card +
      ((T ×ˢ T).filter (fun q : ℕ × ℕ => q.1 = q.2)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext q
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h, hn⟩
        rcases lt_or_eq_of_le (not_lt.mp hn) with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'.symm⟩
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨h, by omega⟩
    · rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_filter] at h1 h2
      omega
  have h4 : ((T ×ˢ T).filter (fun q : ℕ × ℕ => q.2 < q.1)).card = P.card := by
    apply Finset.card_bij (fun q _ => q.swap)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      simp only [hP, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro q hq
      simp only [hP, Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨q.swap, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  have h5 : ((T ×ˢ T).filter (fun q : ℕ × ℕ => q.1 = q.2)).card = T.card := by
    symm
    apply Finset.card_bij (fun x _ => (x, x))
    · intro x hx
      simp [hx]
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact h.1
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨q.1, hq.1.1, ?_⟩
      ext <;> simp [hq.2]
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro n T hT
  dsimp only
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hS := oma_pairs n T hT
  have hle : T.card ≤ T.card * T.card := Nat.le_mul_self _
  have hSr : 2 * ∑ d ∈ Finset.Icc 1 n, ((T.filter fun x => x + d ∈ T).card : ℝ) =
      (T.card : ℝ) * T.card - T.card := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hS
    push_cast [Nat.cast_sub hle] at this
    linarith
  have hsq : ∀ d : ℕ, (((T.filter fun x => x + d ∈ T).card : ℝ) - (T.card : ℝ) ^ 2 / (2 * n + 1)) ^ 2 =
      ((T.filter fun x => x + d ∈ T).card : ℝ) ^ 2
        - 2 * ((T.card : ℝ) ^ 2 / (2 * n + 1)) * ((T.filter fun x => x + d ∈ T).card : ℝ)
        + ((T.card : ℝ) ^ 2 / (2 * n + 1)) ^ 2 := fun d => by ring
  simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hn : ((n + 1 - 1 : ℕ) : ℝ) = n := by simp
  rw [hn]
  field_simp
  linear_combination (-(2 : ℝ) * (T.card : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) * hSr
