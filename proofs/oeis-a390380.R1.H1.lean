import OMAReductions.R_oeis_a390380_R1

namespace OMA.P390380

def isq : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, lo, _, _ => lo
  | f + 1, lo, hi, m =>
    if hi ≤ lo + 1 then lo
    else if (lo + hi) / 2 * ((lo + hi) / 2) ≤ m then isq f ((lo + hi) / 2) hi m
    else isq f lo ((lo + hi) / 2) m

theorem chk : ∀ a < 82, ∀ b < 82, 6563 ≤ a * a + b * b →
    isq 8 0 82 (a * a + b * b - 6563) * isq 8 0 82 (a * a + b * b - 6563)
      < a * a + b * b - 6563 ∧
    a * a + b * b - 6563
      < (isq 8 0 82 (a * a + b * b - 6563) + 1) * (isq 8 0 82 (a * a + b * b - 6563) + 1) := by
  decide +kernel

theorem small (x : ℤ) (hx : x ^ 2 ≤ 6563) : x.natAbs < 82 := by
  by_contra hc
  have h1 : (82 : ℤ) ≤ x.natAbs := by exact_mod_cast not_lt.mp hc
  have h2 : (x.natAbs : ℤ) ^ 2 = x ^ 2 := Int.natAbs_sq x
  nlinarith

end OMA.P390380

theorem OMA.solution : OMA.R_oeis_a390380_R1.H1 := by
  rintro ⟨x, y, z, hx, hy, hz, h⟩
  have ha := OMA.P390380.small x hx
  have hb := OMA.P390380.small y hy
  have e : x.natAbs * x.natAbs + y.natAbs * y.natAbs = 6563 + z.natAbs * z.natAbs := by
    have h' : ((x.natAbs * x.natAbs + y.natAbs * y.natAbs : ℕ) : ℤ)
        = ((6563 + z.natAbs * z.natAbs : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natAbs_mul_self']
      linear_combination h
    exact_mod_cast h'
  obtain ⟨h1, h2⟩ := OMA.P390380.chk _ ha _ hb (by omega)
  rw [show x.natAbs * x.natAbs + y.natAbs * y.natAbs - 6563 = z.natAbs * z.natAbs by omega] at h1 h2
  generalize OMA.P390380.isq 8 0 82 (z.natAbs * z.natAbs) = r at h1 h2
  generalize z.natAbs = c at h1 h2
  rcases Nat.lt_or_ge r c with hrc | hrc
  · have : (r + 1) * (r + 1) ≤ c * c := Nat.mul_self_le_mul_self hrc
    omega
  · have : c * c ≤ r * r := Nat.mul_self_le_mul_self hrc
    omega
