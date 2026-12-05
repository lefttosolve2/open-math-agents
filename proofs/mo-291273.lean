import OMAStatements.S_mo_291273
import Mathlib

/-!
P contracts the stationary energy (Cauchy-Schwarz on each row, then stationarity), so every
Rayleigh value lies in [0, 1] and 0 ≤ gapRatio k ≤ 1 / (k + 1). The truncated supremum is then
at most the full one, and the full supremum exceeds it by at most 1 / (K + 1), the bound on the
terms with k ≥ K.
-/

open Matrix OMA.S_mo_291273 in
theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro ι _ _ P π hP hrow hπ _ hstat K
  have hcon : ∀ f : ι → ℝ, energy π (P *ᵥ f) ≤ energy π f := by
    intro f
    have hpt : ∀ i, (P *ᵥ f) i ^ 2 ≤ ∑ j, P i j * f j ^ 2 := by
      intro i
      have h : (∑ j, P i j * f j) ^ 2 ≤ (∑ j, P i j) * ∑ j, P i j * f j ^ 2 :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hP i j)
          (fun j _ => mul_nonneg (hP i j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
      rw [hrow i, one_mul] at h
      exact h
    have hswap : ∑ i, π i * ∑ j, P i j * f j ^ 2 = ∑ j, π j * f j ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hstat j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    calc energy π (P *ᵥ f) = ∑ i, π i * (P *ᵥ f) i ^ 2 := rfl
      _ ≤ ∑ i, π i * ∑ j, P i j * f j ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hπ i).le
      _ = energy π f := hswap
  have hpow : ∀ (k : ℕ) (f : ι → ℝ), energy π (P ^ k *ᵥ f) ≤ energy π f := by
    intro k
    induction k with
    | zero =>
      intro f
      exact le_of_eq (by rw [pow_zero, Matrix.one_mulVec])
    | succ n ih =>
      intro f
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      exact (ih _).trans (hcon f)
  have hen0 : ∀ f, 0 ≤ energy π f := fun f =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ i).le (sq_nonneg _)
  have hR : ∀ k, ∀ a ∈ rayleighValues P π k, 0 ≤ a ∧ a ≤ 1 := by
    rintro k a (rfl | ⟨f, _, hf1, rfl⟩)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hen0 _, (hpow k f).trans hf1.le⟩
  have h0R : ∀ k, (0 : ℝ) ∈ rayleighValues P π k := fun _ => Or.inl rfl
  have hS : ∀ k, 0 ≤ sSup (rayleighValues P π k) ∧ sSup (rayleighValues P π k) ≤ 1 := by
    intro k
    have hb : BddAbove (rayleighValues P π k) := by
      refine ⟨1, ?_⟩
      intro a ha
      exact (hR k a ha).2
    exact ⟨le_csSup hb (h0R k), csSup_le ⟨0, h0R k⟩ fun a ha => (hR k a ha).2⟩
  have hG : ∀ k : ℕ, 0 ≤ gapRatio P π k ∧ gapRatio P π k ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    unfold gapRatio
    exact ⟨div_nonneg (by linarith [(hS (k + 1)).2]) hk.le,
      div_le_div_of_nonneg_right (by linarith [(hS (k + 1)).1]) hk.le⟩
  have h1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := by
    intro k
    have hk : (0 : ℝ) ≤ k := by positivity
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hBdd : BddAbove (Set.range (gapRatio P π)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hG k).2.trans (h1 k)
  have hle : ∀ k, gapRatio P π k ≤ pseudoGap P π := fun k => le_csSup hBdd ⟨k, rfl⟩
  have hT0 : (0 : ℝ) ∈ {a : ℝ | a = 0 ∨ ∃ k < K, a = gapRatio P π k} := Or.inl rfl
  have hTbdd : BddAbove {a : ℝ | a = 0 ∨ ∃ k < K, a = gapRatio P π k} := by
    refine ⟨1, ?_⟩
    rintro a (rfl | ⟨k, _, rfl⟩)
    · exact zero_le_one
    · exact (hG k).2.trans (h1 k)
  have htr0 : 0 ≤ truncatedGap P π K := le_csSup hTbdd hT0
  refine ⟨csSup_le ⟨0, hT0⟩ ?_, csSup_le (Set.range_nonempty _) ?_⟩
  · rintro a (rfl | ⟨k, _, rfl⟩)
    · exact (hG 0).1.trans (hle 0)
    · exact hle k
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k < K
    · have h2 : gapRatio P π k ≤ truncatedGap P π K := le_csSup hTbdd (Or.inr ⟨k, hk, rfl⟩)
      have hK : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
      linarith
    · rw [not_lt] at hk
      have hkK : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        have h3 : (K : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have h4 := one_div_le_one_div_of_le (by positivity) hkK
      linarith [(hG k).2]
