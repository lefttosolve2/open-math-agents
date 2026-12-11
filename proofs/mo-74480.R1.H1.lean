import OMAReductions.R_mo_74480_R1

/- Credit: @bigdegenenergy -/

namespace ThetaDegreeSupport

open PowerSeries
open OMA.S_mo_74480 (theta G H C3 C4)

private def InResidue (l : ℕ) (f : PowerSeries (ZMod 2)) (a : ZMod l) : Prop :=
  ∀ n : ℕ, (n : ZMod l) ≠ a → coeff n f = 0

private theorem theta_support (l : ℕ) (j : ℤ) :
    InResidue l (theta l j) ((j : ZMod l) ^ 2) := by
  intro n hn
  rw [theta, coeff_mk]
  have he : ((Finset.Icc (-(n : ℤ)) n).filter
      (fun a => a % (l : ℤ) = j % (l : ℤ) ∧ a ^ 2 = (n : ℤ))) = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨a, ha⟩
    obtain ⟨hm, hs⟩ := (Finset.mem_filter.mp ha).2
    have hc : (a : ZMod l) = (j : ZMod l) := by
      simpa only [ZMod.intCast_mod] using congrArg (fun x : ℤ => (x : ZMod l)) hm
    apply hn
    calc
      (n : ZMod l) = ((a ^ 2 : ℤ) : ZMod l) := by rw [hs, Int.cast_natCast]
      _ = (j : ZMod l) ^ 2 := by rw [Int.cast_pow, hc]
  rw [he, Finset.card_empty, Nat.cast_zero]

private theorem support_mul {l : ℕ} {f g : PowerSeries (ZMod 2)} {a b : ZMod l}
    (hf : InResidue l f a) (hg : InResidue l g b) : InResidue l (f * g) (a + b) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  by_cases ha : (p.1 : ZMod l) = a
  · have hb : (p.2 : ZMod l) ≠ b := by
      intro hb
      apply hn
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← hsum, Nat.cast_add, ha, hb]
    rw [hg _ hb, mul_zero]
  · rw [hf _ ha, zero_mul]

private theorem support_add {l : ℕ} {f g : PowerSeries (ZMod 2)} {a : ZMod l}
    (hf : InResidue l f a) (hg : InResidue l g a) : InResidue l (f + g) a := by
  intro n hn
  rw [map_add, hf n hn, hg n hn, add_zero]

private theorem support_C3 (l : ℕ) (r s t : ℤ)
    (h : (r : ZMod l)^2 + (s : ZMod l)^2 + (t : ZMod l)^2 = 0) :
    InResidue l (C3 l r s t) 0 := by
  intro n hn
  rw [C3, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hj : ((r * j : ℤ) : ZMod l)^2 + ((s * j : ℤ) : ZMod l)^2 +
      ((t * j : ℤ) : ZMod l)^2 = 0 := by
    calc
      _ = ((r : ZMod l)^2 + (s : ZMod l)^2 + (t : ZMod l)^2) * (j : ZMod l)^2 := by
        push_cast
        ring
      _ = 0 := by rw [h, zero_mul]
  exact (support_mul (support_mul (theta_support l _) (theta_support l _))
    (theta_support l _)) n (by rwa [hj])

private theorem support_C4 (l : ℕ) (r s t u : ℤ)
    (h : (r : ZMod l)^2 + (s : ZMod l)^2 + (t : ZMod l)^2 + (u : ZMod l)^2 = 0) :
    InResidue l (C4 l r s t u) 0 := by
  intro n hn
  rw [C4, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hj : ((r * j : ℤ) : ZMod l)^2 + ((s * j : ℤ) : ZMod l)^2 +
      ((t * j : ℤ) : ZMod l)^2 + ((u * j : ℤ) : ZMod l)^2 = 0 := by
    calc
      _ = ((r : ZMod l)^2 + (s : ZMod l)^2 + (t : ZMod l)^2 + (u : ZMod l)^2) *
          (j : ZMod l)^2 := by
        push_cast
        ring
      _ = 0 := by rw [h, zero_mul]
  exact (support_mul (support_mul (support_mul (theta_support l _) (theta_support l _))
    (theta_support l _)) (theta_support l _)) n (by rwa [hj])

private theorem theta_constant (l : ℕ) (a : ℤ) (ha : a % (l : ℤ) ≠ 0) :
    constantCoeff (theta l a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, theta, coeff_mk]
  simp [Finset.filter_singleton, Ne.symm ha]

private theorem C3_constant (l : ℕ) (r s t : ℤ)
    (hr : ∀ j ∈ Finset.Icc 1 ((l - 1) / 2), (r * j : ℤ) % (l : ℤ) ≠ 0) :
    constantCoeff (C3 l r s t) = 0 := by
  rw [C3, map_sum]
  exact Finset.sum_eq_zero fun j hj => by simp [theta_constant l _ (hr j hj)]

private theorem C4_constant (l : ℕ) (r s t u : ℤ)
    (hr : ∀ j ∈ Finset.Icc 1 ((l - 1) / 2), (r * j : ℤ) % (l : ℤ) ≠ 0) :
    constantCoeff (C4 l r s t u) = 0 := by
  rw [C4, map_sum]
  exact Finset.sum_eq_zero fun j hj => by simp [theta_constant l _ (hr j hj)]

private theorem coefficient_off_level (l : ℕ) (D : PowerSeries (ZMod 2))
    (hD : InResidue l D 0) (n : ℕ) (hn : ¬ l ∣ n) :
    coeff n (D ^ 2 + D) = coeff n (G l + H l) := by
  have hne : (n : ZMod l) ≠ 0 := fun hz => hn ((ZMod.natCast_eq_zero_iff n l).mp hz)
  have hm := support_mul hD hD
  rw [zero_add] at hm
  have hz : coeff n (D * D + D) = 0 := support_add hm hD n hne
  rw [pow_two, hz]
  simp [G, H, OMA.S_mo_74480.expand, coeff_mk, hn]

end ThetaDegreeSupport

open ThetaDegreeSupport in
open PowerSeries in
open OMA.S_mo_74480 (C3 C4) in
theorem OMA.solution : OMA.R_mo_74480_R1.H1 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [map_add, C4_constant, C3_constant]
    · simp
    all_goals
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      norm_num at *
      omega
  · exact coefficient_off_level 23 _ (support_add (support_C4 23 _ _ _ _ (by decide))
      (support_C3 23 _ _ _ (by decide)))
  · rw [map_add, C4_constant, C3_constant]
    · simp
    all_goals
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      norm_num at *
      omega
  · exact coefficient_off_level 31 _ (support_add (support_C4 31 _ _ _ _ (by decide))
      (support_C3 31 _ _ _ (by decide)))
  · rw [map_add, C4_constant, C3_constant]
    · simp
    all_goals
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      norm_num at *
      omega
  · exact coefficient_off_level 47 _ (support_add (support_C4 47 _ _ _ _ (by decide))
      (support_C3 47 _ _ _ (by decide)))
