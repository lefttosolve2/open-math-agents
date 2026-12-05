import OMAStatements.S_arxiv_1801_04214

open OMA.S_arxiv_1801_04214

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_04214.main) := by
  intro h
  have hiff := h 3 2 1 0 1 (by decide) (by decide) (by simpa using isUnit_one.squarefree)
  have hrhs : ∃ a b : ℤ, (0 : ℤ) = (3 : ℤ) ^ 2 * a ∧
      (if (3 : ℕ) = 2 then a * (1 + 2 ^ (2 * 2 - 2) * a) = 1 * b ^ 2
        else a * (2 + (3 : ℤ) ^ (2 * 2) * a) = 1 * b ^ 2) :=
    ⟨0, 0, by norm_num, by norm_num⟩
  have hunit : IsUnit (⟨1 + (3 : ℤ) ^ 2 * 0, (3 : ℤ) ^ 2 * 1⟩ : ℤ√(1 : ℤ)) := hiff.2 hrhs
  have hnorm : IsUnit (Zsqrtd.norm (⟨1 + (3 : ℤ) ^ 2 * 0, (3 : ℤ) ^ 2 * 1⟩ : ℤ√(1 : ℤ))) :=
    (Zsqrtd.isUnit_iff_norm_isUnit _).1 hunit
  have hval : Zsqrtd.norm (⟨1 + (3 : ℤ) ^ 2 * 0, (3 : ℤ) ^ 2 * 1⟩ : ℤ√(1 : ℤ)) = -80 := by
    norm_num [Zsqrtd.norm]
  rw [hval, Int.isUnit_iff] at hnorm
  omega
