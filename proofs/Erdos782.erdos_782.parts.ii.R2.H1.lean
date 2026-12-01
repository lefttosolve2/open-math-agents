import OMAReductions.R_Erdos782_erdos_782_parts_ii_R2
import Mathlib

-- Step Erdos782.erdos_782.parts.ii.R2.H1: hypothesis H1 of reduction Erdos782.erdos_782.parts.ii.R2
-- Credit: @shenxicao
-- Scale the rational cube by D^2, where D is the product of the denominators of a and all b i:
-- A = D^2 a and B i = D^2 b i are integers, B i != 0, and every cube element equals D^2 q^2 = (D q)^2,
-- a rational square that is an integer, hence an integer square (Rat.isSquare_intCast_iff).

lemma OMA.intMul782 (r : ℚ) (n : ℕ) (h : r.den ∣ n) : ∃ z : ℤ, (z : ℚ) = n * r := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨r.num * c, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_ii_R2.H1 := by
  intro h d
  obtain ⟨a, b, hb, hq⟩ := h d
  set D : ℕ := a.den * ∏ i, (b i).den with hD
  have hDpos : 0 < D := Nat.mul_pos a.den_pos (Finset.prod_pos fun i _ => (b i).den_pos)
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  obtain ⟨za, hza⟩ := OMA.intMul782 a D (Dvd.intro _ rfl)
  have hbd : ∀ i, (b i).den ∣ D := fun i =>
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun j => (b j).den) (Finset.mem_univ i)) _
  choose zb hzb using fun i => OMA.intMul782 (b i) D (hbd i)
  refine ⟨za * D, fun i => zb i * D, fun i => ?_, ?_⟩
  · intro h0
    have : (zb i : ℚ) * D = 0 := by exact_mod_cast h0
    rw [hzb i] at this
    have := mul_eq_zero.mp this
    rcases this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hDq h2
      · exact hb i h2
    · exact hDq h1
  · rintro x ⟨ε, rfl⟩
    obtain ⟨q, hq'⟩ := hq ε
    show IsSquare (za * (D : ℤ) + ∑ i ∈ ε, zb i * (D : ℤ))
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨D * q, ?_⟩
    push_cast
    rw [hza, ← Finset.sum_mul]
    simp_rw [hzb]
    rw [← Finset.mul_sum]
    have : (D : ℚ) * q * (D * q) = D * D * q ^ 2 := by ring
    rw [this, hq']
    ring
