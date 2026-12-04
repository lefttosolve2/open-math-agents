import OMAStatements.S_arxiv_1801_04214

namespace OMA.P_arxiv_1801_04214

open OMA.S_arxiv_1801_04214

theorem disproof : ¬ (∀ (p ρ : ℕ) (m X Y : ℤ), p.Prime → 2 ≤ ρ → Squarefree m →
    (IsUnit (⟨1 + (p : ℤ) ^ ρ * X, (p : ℤ) ^ ρ * Y⟩ : ℤ√m) ↔
      ∃ a b : ℤ, X = (p : ℤ) ^ ρ * a ∧
        (if p = 2 then a * (1 + 2 ^ (2 * ρ - 2) * a) = m * b ^ 2
          else a * (2 + (p : ℤ) ^ (2 * ρ) * a) = m * b ^ 2))) := by
  intro h
  have h1 := h 3 2 1 0 1 (by decide) (by decide) squarefree_one
  have hrhs : ∃ a b : ℤ, (0 : ℤ) = (3 : ℤ) ^ 2 * a ∧
      (if (3 : ℕ) = 2 then a * (1 + 2 ^ (2 * 2 - 2) * a) = 1 * b ^ 2
        else a * (2 + (3 : ℤ) ^ (2 * 2) * a) = 1 * b ^ 2) :=
    ⟨0, 0, by norm_num, by norm_num⟩
  have hunit : IsUnit (⟨1 + (3 : ℤ) ^ 2 * 0, (3 : ℤ) ^ 2 * 1⟩ : ℤ√1) := h1.mpr hrhs
  rcases hunit with ⟨u, hu⟩
  have hmul : (u.val * u.inv).norm = 1 := by simp
  rw [Zsqrtd.norm_mul, hu] at hmul
  have hval : (⟨1 + (3 : ℤ) ^ 2 * 0, (3 : ℤ) ^ 2 * 1⟩ : ℤ√1).norm = -80 := by
    simp [Zsqrtd.norm]
  rw [hval] at hmul
  omega

end OMA.P_arxiv_1801_04214

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := OMA.P_arxiv_1801_04214.disproof
