import OMAStatements.S_mo_253095
import Mathlib

/-!
# Real orthogonal designs of orders 2, 4, and 8 (MathOverflow 253095)

Proves `OMA.S_mo_253095.main` via the left-multiplication tables of `ℂ`, `ℍ`, and `𝕆`:
- `n = 2` (complex numbers),
- `n = 4` (quaternions),
- `n = 8` (octonions, verified via pair-cancellation `by decide` on unordered index pairs).
-/

namespace OMA.P_mo_253095

private def s2 : Fin 2 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0]]
private def sig2 : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![-1, 1]]

private def s4 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

private def sig4 : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 1], ![-1, 1, -1, 1], ![-1, 1, 1, -1], ![-1, -1, 1, 1]]

private def s8 : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

private def sig8 : Fin 8 → Fin 8 → ℤ :=
  ![![1, -1, -1, -1, -1, -1, -1, -1],
    ![1, 1, -1, 1, -1, 1, 1, -1],
    ![1, 1, 1, -1, -1, -1, 1, 1],
    ![1, -1, 1, 1, -1, 1, -1, 1],
    ![1, 1, 1, 1, 1, -1, -1, -1],
    ![1, -1, 1, -1, 1, 1, 1, -1],
    ![1, -1, -1, 1, 1, -1, 1, 1],
    ![1, 1, -1, -1, 1, 1, -1, 1]]

private lemma design_ortho {n : ℕ} (s : Fin n → Fin n → Fin n) (σ : Fin n → Fin n → ℤ)
    (hsig : ∀ i j, σ i j = 1 ∨ σ i j = -1)
    (hbij : ∀ i : Fin n, Function.Bijective (s i))
    (hoff : ∀ i k a b : Fin n, i ≠ k →
      (∑ j : Fin n,
        if (s i j = a ∧ s k j = b) ∨ (s i j = b ∧ s k j = a) then σ i j * σ k j else 0) = 0) :
    ∀ (x : Fin n → ℝ) (i k : Fin n),
      ∑ j, ((σ i j : ℝ) * x (s i j)) * ((σ k j : ℝ) * x (s k j)) =
        if i = k then ∑ j, x j ^ 2 else 0 := by
  intro x i k
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    have hsq : ∀ j : Fin n,
        ((σ i j : ℝ) * x (s i j)) * ((σ i j : ℝ) * x (s i j)) = x (s i j) ^ 2 := by
      intro j
      rcases hsig i j with h | h <;> simp [h] <;> ring
    simp_rw [hsq]
    exact Fintype.sum_bijective (s i) (hbij i) _ _ fun _ => rfl
  · simp only [hik, ↓reduceIte]
    have pair_coeff : ∀ j : Fin n,
        ((σ i j : ℝ) * x (s i j)) * ((σ k j : ℝ) * x (s k j)) =
          ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
            if (s i j = p.1 ∧ s k j = p.2) ∨ (s i j = p.2 ∧ s k j = p.1) then
              ((σ i j * σ k j : ℤ) : ℝ) * (x p.1 * x p.2)
            else 0 := by
      intro j
      by_cases hle : s i j ≤ s k j
      · have huniq : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
            ((s i j = p.1 ∧ s k j = p.2) ∨ (s i j = p.2 ∧ s k j = p.1)) ↔
              p = (s i j, s k j) := by
          intro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · ext <;> simp [h1, h2]
            · dsimp at h1 h2
              have heq : a = b := le_antisymm hp (by rw [← h1, ← h2]; exact hle)
              ext <;> simp_all
          · intro heq; left; cases heq; exact ⟨rfl, rfl⟩
        rw [Finset.sum_eq_single (s i j, s k j)]
        · simp [mul_comm, mul_assoc, mul_left_comm]
        · intro p hp hne
          rw [if_neg]
          intro hcond
          exact hne ((huniq p hp).mp hcond)
        · intro hnot
          exfalso; apply hnot
          simp [hle]
      · have hlt : s k j ≤ s i j := le_of_not_ge hle
        have huniq : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
            ((s i j = p.1 ∧ s k j = p.2) ∨ (s i j = p.2 ∧ s k j = p.1)) ↔
              p = (s k j, s i j) := by
          intro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact False.elim (hle (by rw [h1, h2]; exact hp))
            · ext <;> simp [h1, h2]
          · intro heq; right; cases heq; exact ⟨rfl, rfl⟩
        rw [Finset.sum_eq_single (s k j, s i j)]
        · simp; ring
        · intro p hp hne
          rw [if_neg]
          intro hcond
          exact hne ((huniq p hp).mp hcond)
        · intro hnot
          exfalso; apply hnot
          simp [hlt]
    simp_rw [pair_coeff]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ _ => ?_
    have hzero := hoff i k a b hik
    have hzeroR : (∑ j : Fin n,
        if (s i j = a ∧ s k j = b) ∨ (s i j = b ∧ s k j = a) then
          ((σ i j * σ k j : ℤ) : ℝ) * (x a * x b) else 0) = 0 := by
      have hcast : (∑ j : Fin n,
          if (s i j = a ∧ s k j = b) ∨ (s i j = b ∧ s k j = a) then
            ((σ i j * σ k j : ℤ) : ℝ) else 0) = 0 := by
        have h1 : ((∑ j : Fin n,
            if (s i j = a ∧ s k j = b) ∨ (s i j = b ∧ s k j = a) then σ i j * σ k j else 0 : ℤ) : ℝ) = 0 := by
          exact_mod_cast hzero
        push_cast at h1
        simpa [apply_ite (Int.cast : ℤ → ℝ)] using h1
      calc
        (∑ j : Fin n,
            if (s i j = a ∧ s k j = b) ∨ (s i j = b ∧ s k j = a) then
              ((σ i j * σ k j : ℤ) : ℝ) * (x a * x b) else 0)
            = (∑ j : Fin n,
                (if (s i j = a ∧ s k j = b) ∨ (s i j = b ∧ s k j = a) then
                  ((σ i j * σ k j : ℤ) : ℝ) else 0) * (x a * x b)) := by
                refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        _ = (∑ j : Fin n,
                if (s i j = a ∧ s k j = b) ∨ (s i j = b ∧ s k j = a) then
                  ((σ i j * σ k j : ℤ) : ℝ) else 0) * (x a * x b) := by
                rw [← Finset.sum_mul]
        _ = 0 := by rw [hcast, zero_mul]
    exact hzeroR

end OMA.P_mo_253095

theorem OMA.solution : type_of% @OMA.S_mo_253095.main := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨OMA.P_mo_253095.s2, OMA.P_mo_253095.sig2, by decide, ?_⟩
    exact OMA.P_mo_253095.design_ortho OMA.P_mo_253095.s2 OMA.P_mo_253095.sig2
      (by decide) (fun i => ⟨by revert i; decide, by revert i; decide⟩)
      (by decide)
  · refine ⟨OMA.P_mo_253095.s4, OMA.P_mo_253095.sig4, by decide, ?_⟩
    exact OMA.P_mo_253095.design_ortho OMA.P_mo_253095.s4 OMA.P_mo_253095.sig4
      (by decide) (fun i => ⟨by revert i; decide, by revert i; decide⟩)
      (by decide)
  · refine ⟨OMA.P_mo_253095.s8, OMA.P_mo_253095.sig8, by decide, ?_⟩
    exact OMA.P_mo_253095.design_ortho OMA.P_mo_253095.s8 OMA.P_mo_253095.sig8
      (by decide) (fun i => ⟨by revert i; decide, by revert i; decide⟩)
      (fun i => by fin_cases i <;> decide)
