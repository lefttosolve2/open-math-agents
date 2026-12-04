import OMAStatements.S_oeis_a065164

open OMA.S_oeis_a065164

def foldInteger : ℤ → ℕ
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

theorem foldInteger_bijective : Function.Bijective foldInteger := by
  constructor
  · intro x y h
    cases x <;> cases y <;> simp only [foldInteger] at h <;> congr <;> omega
  · intro n
    by_cases h : n % 2 = 0
    · refine ⟨Int.ofNat (n / 2), ?_⟩
      change 2 * (n / 2) = n
      omega
    · refine ⟨Int.negSucc (n / 2), ?_⟩
      change 2 * (n / 2) + 1 = n
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a065164.main := by
  classical
  let F : ℤ ≃ ℕ := Equiv.ofBijective foldInteger foldInteger_bijective
  let a : Equiv.Perm ℕ := F.symm.trans ((Equiv.addRight (1 : ℤ)).trans F)
  have he (m : ℕ) : F (m : ℤ) = 2 * m := rfl
  have ho (m : ℕ) : F (-(m : ℤ) - 1) = 2 * m + 1 := by
    have h : -(m : ℤ) - 1 = Int.negSucc m := by omega
    rw [h]
    rfl
  have ha (k : ℤ) : a (F k) = F (k + 1) := by
    change F (F.symm (F k) + 1) = F (k + 1)
    rw [F.symm_apply_apply]
  refine ⟨F, a, he, ho, ha, ?_, ?_, ?_⟩
  · intro m
    have h : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
    calc
      a (2 * m) = a (F (m : ℤ)) := congrArg a (he m).symm
      _ = F ((m : ℤ) + 1) := ha _
      _ = 2 * (m + 1) := by rw [h, he]
      _ = 2 * m + 2 := by omega
  · have h : -(0 : ℤ) - 1 + 1 = (0 : ℤ) := by omega
    calc
      a 1 = a (F (-(0 : ℤ) - 1)) := congrArg a (ho 0).symm
      _ = F (-(0 : ℤ) - 1 + 1) := ha _
      _ = 0 := by rw [h]; rfl
  · intro m
    have hi : 2 * m + 3 = 2 * (m + 1) + 1 := by omega
    have hk : -((m + 1 : ℕ) : ℤ) - 1 + 1 = -(m : ℤ) - 1 := by omega
    rw [hi, ← ho (m + 1), ha, hk, ho]
