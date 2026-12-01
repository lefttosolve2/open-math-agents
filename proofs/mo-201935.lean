import OMAStatements.S_mo_201935

namespace OMA.X_mo_201935

theorem sq_eq (a b c : ℕ) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ((a : ZMod (c ^ 2)) + b) ^ 2 = 2 * (a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2)) := by
  have h0 : ((c ^ 2 : ℕ) : ZMod (c ^ 2)) = 0 := ZMod.natCast_self _
  have h1 : ((a ^ 2 + b ^ 2 : ℕ) : ZMod (c ^ 2)) = 0 := by rw [h]; exact h0
  push_cast at h1
  linear_combination h1

theorem cop_left (a b c : ℕ) (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : Nat.Coprime a b) :
    Nat.Coprime a c := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpc
  have hb2 : p ∣ b ^ 2 := by
    have e : b ^ 2 = c ^ 2 - a ^ 2 := by omega
    rw [e]
    exact Nat.dvd_sub (dvd_pow hpc two_ne_zero) (dvd_pow hpa two_ne_zero)
  have hpb := hp.dvd_of_dvd_pow hb2
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, hpb⟩) hab

theorem c_odd (a b c : ℕ) (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : Nat.Coprime a b) :
    ¬ 2 ∣ c := by
  intro hc
  have hnot : ¬ (2 ∣ a ∧ 2 ∣ b) := fun ⟨ha, hb⟩ =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two, ha, hb⟩) hab
  have h4 := congrArg (· % 4) h
  rw [Nat.add_mod, Nat.pow_mod a, Nat.pow_mod b, Nat.pow_mod c] at h4
  have hx : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hy : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hz : c % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hz2 : c % 4 = 0 ∨ c % 4 = 2 := by omega
  have hxy : ¬ (a % 4 % 2 = 0 ∧ b % 4 % 2 = 0) := by omega
  generalize a % 4 = x at *
  generalize b % 4 = y at *
  generalize c % 4 = z at *
  interval_cases x <;> interval_cases y <;> rcases hz2 with rfl | rfl <;> simp_all

theorem cop_sum (a b c : ℕ) (h : a ^ 2 + b ^ 2 = c ^ 2) (hab : Nat.Coprime a b) :
    Nat.Coprime (a + b) c := by
  have hac := cop_left a b c h hab
  have hbc := cop_left b a c (by omega) hab.symm
  have hc := c_odd a b c h hab
  apply Nat.coprime_of_dvd
  intro p hp hps hpc
  have e : (a + b) ^ 2 = c ^ 2 + 2 * a * b := by rw [← h]; ring
  have h1 : p ∣ 2 * a * b := by
    have : 2 * a * b = (a + b) ^ 2 - c ^ 2 := by omega
    rw [this]
    exact Nat.dvd_sub (dvd_pow hps two_ne_zero) (dvd_pow hpc two_ne_zero)
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
  · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3
      subst this
      exact hc hpc
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h3, hpc⟩) hac
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h2, hpc⟩) hbc

end OMA.X_mo_201935

open OMA.X_mo_201935 in
theorem OMA.solution : type_of% @OMA.S_mo_201935.main := by
  refine ⟨fun a b c h => ⟨(a : ZMod (c ^ 2)) + b, sq_eq a b c h⟩, ?_⟩
  intro a b c h hab
  have E := sq_eq a b c h
  have hA : IsUnit (a : ZMod (c ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_right 2 (cop_left a b c h hab))
  have hB : IsUnit (b : ZMod (c ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (Nat.Coprime.pow_right 2 (cop_left b a c (by omega) hab.symm))
  constructor
  · rintro ⟨x, hx⟩
    have hxu : IsUnit x := by
      have : IsUnit (x ^ 2) := by rw [hx]; exact hA.mul hB
      exact (isUnit_pow_iff two_ne_zero).mp this
    obtain ⟨u, rfl⟩ := hxu
    refine ⟨((a : ZMod (c ^ 2)) + b) * ↑u⁻¹, ?_⟩
    have hw : (u : ZMod (c ^ 2)) * ↑u⁻¹ = 1 := Units.mul_inv u
    linear_combination ((↑u⁻¹ : ZMod (c ^ 2)) ^ 2) * E - 2 * (↑u⁻¹ : ZMod (c ^ 2)) ^ 2 * hx
      + 2 * ((u : ZMod (c ^ 2)) * ↑u⁻¹ + 1) * hw
  · rintro ⟨y, hy⟩
    have hyu : IsUnit y := by
      have hS : IsUnit ((a : ZMod (c ^ 2)) + b) := by
        have := (ZMod.isUnit_iff_coprime (a + b) (c ^ 2)).mpr
          (Nat.Coprime.pow_right 2 (cop_sum a b c h hab))
        simpa using this
      have h2 : IsUnit (y ^ 2) := by
        have : IsUnit (((a : ZMod (c ^ 2)) + b) ^ 2) := hS.pow 2
        rw [E] at this
        rw [hy]
        exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left this)
      exact (isUnit_pow_iff two_ne_zero).mp h2
    obtain ⟨u, rfl⟩ := hyu
    refine ⟨((a : ZMod (c ^ 2)) + b) * ↑u⁻¹, ?_⟩
    have hw : (u : ZMod (c ^ 2)) * ↑u⁻¹ = 1 := Units.mul_inv u
    linear_combination ((↑u⁻¹ : ZMod (c ^ 2)) ^ 2) * E
      - (a : ZMod (c ^ 2)) * b * (↑u⁻¹ : ZMod (c ^ 2)) ^ 2 * hy
      + (a : ZMod (c ^ 2)) * b * ((u : ZMod (c ^ 2)) * ↑u⁻¹ + 1) * hw
