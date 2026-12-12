import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R1
import Mathlib
namespace OMAProof85851H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R1.H1 := by
  intro δ hδ
  refine ⟨δ ^ 2 / 2, by positivity, ⌈2 / δ ^ 2⌉₊ + 2, ?_⟩
  intro P T hM hT
  classical
  set n := P.card with hn
  have hn2 : 2 / δ ^ 2 ≤ (n : ℝ) := by
    have h1 : 2 / δ ^ 2 ≤ (⌈2 / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 / δ ^ 2⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hM
    push_cast at h2
    linarith
  have hn2' : (2 : ℝ) ≤ n := by
    have h2 : ((⌈2 / δ ^ 2⌉₊ + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hM
    push_cast at h2
    have : (0 : ℝ) ≤ ⌈2 / δ ^ 2⌉₊ := Nat.cast_nonneg _
    linarith
  have hnpos : (0 : ℝ) < n := by linarith
  set Y := P ×ˢ P with hY
  set deg : (ℝ × ℝ) × (ℝ × ℝ) → ℕ := fun t => (P.filter (fun x => T (x, t))).card with hdeg
  set codeg : (ℝ × ℝ) × (ℝ × ℝ) → ℕ := fun c =>
    (Y.filter (fun t => T (c.1, t) ∧ T (c.2, t))).card with hcodeg
  have hid : ∑ c ∈ P ×ˢ P, codeg c = ∑ t ∈ Y, deg t ^ 2 := by
    have h1 : ∀ t, deg t ^ 2 = ((P ×ˢ P).filter (fun c => T (c.1, t) ∧ T (c.2, t))).card := by
      intro t
      show (P.filter (fun x => T (x, t))).card ^ 2 = _
      rw [sq, ← Finset.card_product,
        ← Finset.filter_product (fun x => T (x, t)) (fun x => T (x, t))]
    simp only [h1, hcodeg, Finset.card_filter]
    exact Finset.sum_comm
  have hsumdeg : ((P ×ˢ (P ×ˢ P)).filter T).card ≤ ∑ t ∈ Y, deg t := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Y)
      (fun a ha => (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2)]
    refine Finset.sum_le_sum (fun t _ => ?_)
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      have ha'' := Finset.mem_filter.mp ha'.1
      refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp ha''.1).1, ?_⟩
      have : (a.1, t) = a := Prod.ext rfl ha'.2.symm
      rw [this]; exact ha''.2
    · intro a ha b hb hab
      exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hYcard : (Y.card : ℝ) = (n : ℝ) ^ 2 := by
    rw [hY, Finset.card_product]; push_cast; ring
  have hCS : ((∑ t ∈ Y, deg t : ℕ) : ℝ) ^ 2 ≤ (Y.card : ℝ) * ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 := by
    push_cast
    exact sq_sum_le_card_mul_sum_sq
  have hS2 : δ ^ 2 * (n : ℝ) ^ 4 ≤ ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 := by
    have hE' : δ * (n : ℝ) ^ 3 ≤ ((∑ t ∈ Y, deg t : ℕ) : ℝ) :=
      hT.trans (by exact_mod_cast hsumdeg)
    have hsq : (δ * (n : ℝ) ^ 3) ^ 2 ≤ ((∑ t ∈ Y, deg t : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE' 2
    have h3 : (δ * (n : ℝ) ^ 3) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 := by
      rw [← hYcard]; exact hsq.trans hCS
    have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h4 : (n : ℝ) ^ 2 * (δ ^ 2 * (n : ℝ) ^ 4) ≤ (n : ℝ) ^ 2 * ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_left h4 hn2pos
  -- split off the diagonal
  set Soff := (P ×ˢ P).filter (fun c : (ℝ × ℝ) × (ℝ × ℝ) => c.1 ≠ c.2) with hSoff
  set Sdia := (P ×ˢ P).filter (fun c : (ℝ × ℝ) × (ℝ × ℝ) => ¬ c.1 ≠ c.2) with hSdia
  have hsplit : ∑ c ∈ P ×ˢ P, codeg c = ∑ c ∈ Soff, codeg c + ∑ c ∈ Sdia, codeg c :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hdia : ((∑ c ∈ Sdia, codeg c : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hcd : ∀ c, codeg c ≤ n * n := by
      intro c
      have := Finset.card_filter_le Y (fun t => T (c.1, t) ∧ T (c.2, t))
      rw [hY, Finset.card_product] at this; exact this
    have hSd : Sdia.card ≤ n := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro c hc; exact (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
      · intro c hc d hd h
        have e1 := not_not.mp (Finset.mem_filter.mp hc).2
        have e2 := not_not.mp (Finset.mem_filter.mp hd).2
        exact Prod.ext h (by rw [← e1, ← e2]; exact h)
    have : ∑ c ∈ Sdia, codeg c ≤ n * (n * n) :=
      (Finset.sum_le_sum (fun c _ => hcd c)).trans (by
        rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hSd)
    have h' : ((∑ c ∈ Sdia, codeg c : ℕ) : ℝ) ≤ ((n * (n * n) : ℕ) : ℝ) := by exact_mod_cast this
    have h3 : ((n * (n * n) : ℕ) : ℝ) = (n : ℝ) ^ 3 := by push_cast; ring
    linarith
  have hoff : δ ^ 2 / 2 * (n : ℝ) ^ 4 ≤ ((∑ c ∈ Soff, codeg c : ℕ) : ℝ) := by
    have e1 : ((∑ c ∈ P ×ˢ P, codeg c : ℕ) : ℝ) = ∑ t ∈ Y, ((deg t : ℕ) : ℝ) ^ 2 := by
      rw [hid]; push_cast; rfl
    have e2 : ((∑ c ∈ P ×ˢ P, codeg c : ℕ) : ℝ) =
        ((∑ c ∈ Soff, codeg c : ℕ) : ℝ) + ((∑ c ∈ Sdia, codeg c : ℕ) : ℝ) := by
      rw [hsplit]; push_cast; ring
    have e4 : (n : ℝ) ^ 3 ≤ δ ^ 2 / 2 * (n : ℝ) ^ 4 := by
      have : 2 ≤ δ ^ 2 * n := by
        have := (div_le_iff₀ (by positivity : (0:ℝ) < δ ^ 2)).mp hn2; linarith
      have h5 : (n : ℝ) ^ 3 * 2 ≤ (n : ℝ) ^ 3 * (δ ^ 2 * n) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith
    linarith
  -- pick a good off-diagonal pair
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ P, ∃ v ∈ P, u ≠ v := by
    have h1 : 1 < P.card := by
      have : (1 : ℝ) < n := by linarith
      exact_mod_cast this
    exact Finset.one_lt_card.mp h1
  have hSne : Soff.Nonempty := ⟨(u, v), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩⟩
  have hSoffc : (Soff.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : Soff.card ≤ n * n := by
      have := Finset.card_filter_le (P ×ˢ P) (fun c : (ℝ × ℝ) × (ℝ × ℝ) => c.1 ≠ c.2)
      rw [Finset.card_product] at this; exact this
    have h' : (Soff.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'; nlinarith
  have hle : ∑ c ∈ Soff, (δ ^ 2 / 2 * (n : ℝ) ^ 2) ≤ ∑ c ∈ Soff, ((codeg c : ℕ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((∑ c ∈ Soff, codeg c : ℕ) : ℝ) = ∑ c ∈ Soff, ((codeg c : ℕ) : ℝ) := by push_cast; rfl
    rw [← this]
    have : (Soff.card : ℝ) * (δ ^ 2 / 2 * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 * (δ ^ 2 / 2 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hSoffc (by positivity)
    nlinarith
  obtain ⟨c, hc, hcge⟩ := Finset.exists_le_of_sum_le hSne hle
  obtain ⟨hcP, hcne⟩ := Finset.mem_filter.mp hc
  refine ⟨c.1, (Finset.mem_product.mp hcP).1, c.2, (Finset.mem_product.mp hcP).2, hcne, ?_⟩
  exact hcge

end OMAProof85851H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R1.H1 := OMAProof85851H1.main
