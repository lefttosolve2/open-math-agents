import OMAStatements.S_mo_13472
import Mathlib

open NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_13472.main := by
  intro K _ _ a _ hroot n
  let N : ℕ → ℕ := fun d => (Algebra.norm ℤ (a ^ d - 1)).natAbs
  apply (Finset.range (∑ d ∈ Finset.range (n + 1), N d + 1)).finite_toSet.subset
  rintro p ⟨hp, d, hd0, hdn, hd⟩
  simp only [Finset.coe_range, Set.mem_Iio]
  have hb : a ^ d - 1 ≠ 0 := sub_ne_zero.mpr (hroot d hd0)
  have hmem : a ^ d - 1 ∈ Ideal.span {(p : 𝓞 K)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hd, map_one, sub_self]
  rw [Ideal.mem_span_singleton] at hmem
  have h1 : Algebra.norm ℤ (p : 𝓞 K) ∣ Algebra.norm ℤ (a ^ d - 1) := map_dvd _ hmem
  have hp' : ((p : ℤ) : 𝓞 K) = (p : 𝓞 K) := by simp
  rw [← hp', ← eq_intCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap] at h1
  have hpos : 0 < Module.finrank ℤ (𝓞 K) := Module.finrank_pos
  have h2 : (p : ℤ) ∣ Algebra.norm ℤ (a ^ d - 1) :=
    (dvd_pow_self _ hpos.ne').trans (by simpa using h1)
  have hne : Algebra.norm ℤ (a ^ d - 1) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb
  have h3 : p ≤ N d := by
    have := Int.natAbs_dvd_natAbs.mpr h2
    simp only [Int.natAbs_natCast] at this
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) this
  have h4 : N d ≤ ∑ d ∈ Finset.range (n + 1), N d :=
    Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  omega

