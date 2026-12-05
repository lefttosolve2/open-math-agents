import OMAStatements.S_mo_120589
import Mathlib
open OMA.S_mo_120589
open Polynomial
namespace OMAAux_S_mo_120589

theorem main_aux :
    ∀ f g : ℤ[X], Irreducible f → Irreducible g → ¬ Associated f g →
      {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n}.Finite  := by
  intro f g hf hg hna
  have finc : ∀ c : ℤ, c ≠ 0 → {p : ℕ | p.Prime ∧ (p : ℤ) ∣ c}.Finite := by
    intro c hc
    refine (Set.finite_le_nat c.natAbs).subset ?_
    rintro p ⟨-, h⟩
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp h)
  have const : ∀ h : ℤ[X], Irreducible h → h.natDegree = 0 →
      ∃ c : ℤ, c ≠ 0 ∧ ∀ n : ℤ, h.eval n = c := by
    intro h hh hd
    have e := eq_C_of_natDegree_eq_zero hd
    refine ⟨h.coeff 0, ?_, ?_⟩
    · intro h0
      rw [h0, C_0] at e
      exact hh.ne_zero e
    · intro n
      conv_lhs => rw [e]
      rw [eval_C]
  have main : ∃ c : ℤ, c ≠ 0 ∧ ∀ p : ℕ, p.Prime → ∀ n : ℤ, (p : ℤ) ∣ f.eval n → (p : ℤ) ∣ g.eval n → (p : ℤ) ∣ c := by
    by_cases hdf : f.natDegree = 0
    · obtain ⟨c, hc, he⟩ := const f hf hdf
      exact ⟨c, hc, fun p _ n h1 _ => he n ▸ h1⟩
    by_cases hdg : g.natDegree = 0
    · obtain ⟨c, hc, he⟩ := const g hg hdg
      exact ⟨c, hc, fun p _ n _ h2 => he n ▸ h2⟩
    have pf : f.IsPrimitive := hf.isPrimitive hdf
    have pg : g.IsPrimitive := hg.isPrimitive hdg
    have qf : Irreducible (f.map (Int.castRingHom ℚ)) :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast pf).mp hf
    have hnd : ¬ f.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
      intro h
      have h' : f ∣ g := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g pf).mpr h
      exact hna (hf.associated_of_dvd hg h')
    obtain ⟨a, b, hab⟩ := (qf.coprime_iff_not_dvd).mpr hnd
    have clear : ∀ r : ℚ[X], ∃ d : ℤ, d ≠ 0 ∧ ∃ r' : ℤ[X], r'.map (Int.castRingHom ℚ) = C (d : ℚ) * r := by
      intro r
      obtain ⟨d, hd⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors ℤ) r
      refine ⟨(d : ℤ), nonZeroDivisors.coe_ne_zero d, IsLocalization.integerNormalization (nonZeroDivisors ℤ) r, ?_⟩
      rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, hd]
      ext k
      simp [coeff_smul, zsmul_eq_mul]
    obtain ⟨da, hda, a', ha⟩ := clear a
    obtain ⟨db, hdb, b', hb⟩ := clear b
    have eqZ : C db * a' * f + C da * b' * g = C (da * db) := by
      apply map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ha, hb, Int.coe_castRingHom, Int.cast_mul, C_mul]
      linear_combination (C (da : ℚ) * C (db : ℚ)) * hab
    refine ⟨da * db, mul_ne_zero hda hdb, fun p _ n h1 h2 => ?_⟩
    have := congrArg (eval n) eqZ
    simp only [eval_add, eval_mul, eval_C] at this
    rw [← this]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  obtain ⟨c, hc, h⟩ := main
  refine (finc c hc).subset ?_
  rintro p ⟨hp, n, h1, h2⟩
  exact ⟨hp, h p hp n h1 h2⟩
end OMAAux_S_mo_120589

theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by exact @OMAAux_S_mo_120589.main_aux
