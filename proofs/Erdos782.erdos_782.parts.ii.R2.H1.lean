import OMAReductions.R_Erdos782_erdos_782_parts_ii_R2
import Mathlib

-- Step Erdos782.erdos_782.parts.ii.R2.H1: hypothesis H1 of reduction Erdos782.erdos_782.parts.ii.R2
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos782_erdos_782_parts_ii_R2.H1
  intro h d
  obtain ⟨a, b, hb, hq⟩ := h d
  set D : ℕ := a.den * ∏ i, (b i).den with hD
  have hDpos : 0 < D := Nat.mul_pos a.den_pos (Finset.prod_pos fun i _ => (b i).den_pos)
  let f : ℚ → ℤ := fun x => ((D / x.den : ℕ) : ℤ) * x.num
  have hf : ∀ x : ℚ, x.den ∣ D → ((f x : ℤ) : ℚ) = (D : ℚ) * x := by
    intro x hx
    obtain ⟨k, hk⟩ := hx
    have hk' : D / x.den = k := by rw [hk, Nat.mul_div_cancel_left _ x.den_pos]
    simp only [f, hk']
    push_cast
    rw [hk]
    push_cast
    have := Rat.mul_den_eq_num x
    rw [← this]
    ring
  have hda : a.den ∣ D := Dvd.intro _ rfl
  have hdb : ∀ i, (b i).den ∣ D := fun i =>
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨(D : ℤ) * f a, fun i => (D : ℤ) * f (b i), ?_, ?_⟩
  · intro i
    have h1 : ((f (b i) : ℤ) : ℚ) ≠ 0 := by
      rw [hf _ (hdb i)]
      exact mul_ne_zero (by exact_mod_cast hDpos.ne') (hb i)
    have h2 : f (b i) ≠ 0 := by exact_mod_cast h1
    exact mul_ne_zero (by exact_mod_cast hDpos.ne') h2
  · rintro n ⟨ε, rfl⟩
    obtain ⟨q, hq⟩ := hq ε
    show IsSquare _
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨(D : ℚ) * q, ?_⟩
    push_cast
    rw [hf _ hda]
    simp_rw [hf _ (hdb _)]
    rw [← Finset.mul_sum]
    have : ((D : ℚ) * q) * ((D : ℚ) * q) = (D : ℚ) ^ 2 * q ^ 2 := by ring
    rw [this, hq, ← Finset.mul_sum]
    ring
