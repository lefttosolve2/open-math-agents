import OMAStatements.S_mo_414995

namespace OMA.S_mo_414995_Proof

private theorem main_proof :
    OMA.S_mo_414995.L ⊆ OMA.S_mo_414995.L' ∧
    (∀ α : ℂ, α ∈ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L ↔
      ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * Complex.I) ∧
    (∀ α : ℂ, α ∈ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L' ↔
      ∃ m n : ℤ, α = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I) ∧
    OMA.S_mo_414995.EndSet OMA.S_mo_414995.L ≠ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L' := by
  have h1 : OMA.S_mo_414995.L ⊆ OMA.S_mo_414995.L' := by
    rintro z ⟨m, n, rfl⟩
    refine ⟨2 * m, n, ?_⟩
    push_cast
    ring
  have h2 : ∀ α : ℂ, α ∈ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L ↔
      ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * Complex.I := by
    intro α
    constructor
    · intro hα
      have h1L : (1 : ℂ) ∈ OMA.S_mo_414995.L := ⟨1, 0, by simp⟩
      obtain ⟨m, n, hmn⟩ := hα 1 h1L
      exact ⟨m, n, by simpa using hmn⟩
    · rintro ⟨m, n, rfl⟩ z ⟨a, b, rfl⟩
      refine ⟨m * a - n * b, m * b + n * a, ?_⟩
      push_cast
      linear_combination (n * b : ℂ) * Complex.I_sq
  have h3 : ∀ α : ℂ, α ∈ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L' ↔
      ∃ m n : ℤ, α = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I := by
    intro α
    constructor
    · intro hα
      have hhalf : ((1 : ℂ) / 2) ∈ OMA.S_mo_414995.L' := ⟨1, 0, by simp⟩
      obtain ⟨a, b, hab⟩ := hα ((1 : ℂ) / 2) hhalf
      have hα1 : α = (a : ℂ) + (2 * b : ℂ) * Complex.I := by
        have hmul := congrArg (· * (2 : ℂ)) hab
        linear_combination hmul
      exact ⟨a, b, by simpa [mul_assoc] using hα1⟩
    · rintro ⟨m, n, rfl⟩ z ⟨a, b, rfl⟩
      refine ⟨m * a - 4 * n * b, m * b + n * a, ?_⟩
      push_cast
      linear_combination (2 * n * b : ℂ) * Complex.I_sq
  have h4 : OMA.S_mo_414995.EndSet OMA.S_mo_414995.L ≠
      OMA.S_mo_414995.EndSet OMA.S_mo_414995.L' := by
    intro heq
    have hIL : Complex.I ∈ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L :=
      (h2 Complex.I).mpr ⟨0, 1, by simp⟩
    rw [heq] at hIL
    obtain ⟨m, n, hmn⟩ := (h3 Complex.I).mp hIL
    have him := congrArg Complex.im hmn
    simp only [Complex.I_im, Complex.add_im, Complex.intCast_im, Complex.mul_im,
      Complex.intCast_re, Complex.I_re, mul_zero, zero_add, add_zero, mul_one,
      Complex.re_ofNat, Complex.im_ofNat] at him
    have hint : (1 : ℤ) = 2 * n := by exact_mod_cast him
    omega
  exact ⟨h1, h2, h3, h4⟩

end OMA.S_mo_414995_Proof

theorem OMA.solution : type_of% @OMA.S_mo_414995.main :=
  OMA.S_mo_414995_Proof.main_proof
