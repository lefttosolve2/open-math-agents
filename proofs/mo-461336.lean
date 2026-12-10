import OMAStatements.S_mo_461336
import Mathlib

/-!
Take the diagonal law p i j = [i = j] / n and the independent law q i j = 1 / n^2.
Both have uniform marginals, hence the same probable sets and covering numbers,
while the mutual information is log n for p and 0 for q.
-/

theorem OMA.solution : type_of% @OMA.S_mo_461336.main := by
  intro n hn2
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h1 : (1 : ℝ) < n := by linarith
  have hpos : (0 : ℝ) < n := by linarith
  have hne : (n : ℝ) ≠ 0 := hpos.ne'
  obtain ⟨p, hp⟩ : ∃ p : Fin n → Fin n → ℝ, ∀ i j, p i j = if i = j then (n : ℝ)⁻¹ else 0 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin n → ℝ, ∀ i j, q i j = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ :=
    ⟨_, fun _ _ => rfl⟩
  have hconst : ∀ c : ℝ, ∑ _i : Fin n, c = n * c := by
    intro c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrp : ∀ i, OMA.S_mo_461336.row p i = (n : ℝ)⁻¹ := by
    intro i
    simp [OMA.S_mo_461336.row, hp]
  have hcp : ∀ j, OMA.S_mo_461336.col p j = (n : ℝ)⁻¹ := by
    intro j
    simp [OMA.S_mo_461336.col, hp]
  have hrq : ∀ i, OMA.S_mo_461336.row q i = (n : ℝ)⁻¹ := by
    intro i
    unfold OMA.S_mo_461336.row
    rw [Finset.sum_congr rfl (fun j _ => hq i j), hconst, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hcq : ∀ j, OMA.S_mo_461336.col q j = (n : ℝ)⁻¹ := by
    intro j
    unfold OMA.S_mo_461336.col
    rw [Finset.sum_congr rfl (fun i _ => hq i j), hconst, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hprob : ∀ δ, OMA.S_mo_461336.probable p δ = OMA.S_mo_461336.probable q δ := by
    intro δ
    simp only [OMA.S_mo_461336.probable, hcp, hcq]
  have hmp : OMA.S_mo_461336.mutualInfo p = Real.log n := by
    unfold OMA.S_mo_461336.mutualInfo
    have hterm : ∀ i : Fin n, ∑ j, p i j * Real.log (p i j /
        (OMA.S_mo_461336.row p i * OMA.S_mo_461336.col p j)) = (n : ℝ)⁻¹ * Real.log n := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [hp, if_pos rfl, hrp, hcp, div_mul_eq_div_div, div_self (inv_ne_zero hne), one_div,
          inv_inv]
      · intro j _ hji
        rw [hp, if_neg (Ne.symm hji), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [Finset.sum_congr rfl (fun i _ => hterm i), hconst, ← mul_assoc, mul_inv_cancel₀ hne,
      one_mul]
  have hmq : OMA.S_mo_461336.mutualInfo q = 0 := by
    unfold OMA.S_mo_461336.mutualInfo
    simp only [hq, hrq, hcq, div_self (mul_ne_zero (inv_ne_zero hne) (inv_ne_zero hne)),
      Real.log_one, mul_zero, Finset.sum_const_zero]
  refine ⟨p, q, fun i j => ⟨?_, ?_⟩, ?_, ?_, fun i => ⟨hrp i, hrq i⟩, fun j => ⟨hcp j, hcq j⟩,
    hprob, fun δ _ => by rw [hprob δ], hmp, hmq, ?_⟩
  · rw [hp]
    split_ifs
    · positivity
    · exact le_refl _
  · rw [hq]
    positivity
  · show ∑ i, OMA.S_mo_461336.row p i = 1
    rw [Finset.sum_congr rfl (fun i _ => hrp i), hconst, mul_inv_cancel₀ hne]
  · show ∑ i, OMA.S_mo_461336.row q i = 1
    rw [Finset.sum_congr rfl (fun i _ => hrq i), hconst, mul_inv_cancel₀ hne]
  · rw [hmp, hmq]
    exact (Real.log_pos h1).ne'
