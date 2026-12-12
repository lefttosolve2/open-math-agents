import OMAStatements.S_mo_84207
import Mathlib
namespace ZetaAux84207
theorem dvd_of (x y kx ky M : ℕ) (hx : x = 2^kx * M) (hy : y = 2^ky*M) (h : kx ≤ ky) : x ∣ y := by
  subst hx hy; exact mul_dvd_mul_right (pow_dvd_pow 2 h) M

theorem key : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → (n + 1) / 2 < S.card →
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ∣ b := by
  intro n S hS hcard
  have hex : ∀ a ∈ S, ∃ k m, Odd m ∧ a = 2^k * m := fun a ha => by
    have h1 := hS ha
    simp only [Finset.mem_Icc] at h1
    exact Nat.exists_eq_two_pow_mul_odd (by omega)
  choose! k m hm hkm using hex
  have hmaps : ∀ a ∈ S, (m a - 1)/2 ∈ Finset.range ((n+1)/2) := by
    intro a ha
    have h1 := hS ha
    simp only [Finset.mem_Icc] at h1
    obtain ⟨j, hj⟩ := hm a ha
    have hle : m a ≤ a := by
      calc m a = 1 * m a := (one_mul _).symm
        _ ≤ 2^(k a) * m a := Nat.mul_le_mul_right _ Nat.one_le_two_pow
        _ = a := (hkm a ha).symm
    simp only [Finset.mem_range]
    omega
  obtain ⟨x, hxS, y, hyS, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa using hcard) hmaps
  obtain ⟨jx, hjx⟩ := hm x hxS
  obtain ⟨jy, hjy⟩ := hm y hyS
  have hmeq : m x = m y := by omega
  rcases le_total (k x) (k y) with h | h
  · exact ⟨x, hxS, y, hyS, hne, dvd_of x y (k x) (k y) (m x) (hkm x hxS) (by rw [hmeq]; exact hkm y hyS) h⟩
  · exact ⟨y, hyS, x, hxS, hne.symm, dvd_of y x (k y) (k x) (m y) (hkm y hyS)
      (by rw [← hmeq]; exact hkm x hxS) h⟩
end ZetaAux84207

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := ZetaAux84207.key
