import OMAStatements.S_mo_84207
import Mathlib

theorem m84207_oc_odd (m : ℕ) (hm : m ≠ 0) : (m / 2 ^ (m.factorization 2)) % 2 = 1 := by
  have h := Nat.coprime_ordCompl Nat.prime_two hm
  rw [Nat.coprime_two_left] at h
  exact Nat.odd_iff.mp h

theorem m84207_decomp (m : ℕ) : 2 ^ (m.factorization 2) * (m / 2 ^ (m.factorization 2)) = m :=
  Nat.ordProj_mul_ordCompl_eq_self m 2

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS hcard
  set oc : ℕ → ℕ := fun m => m / 2 ^ (m.factorization 2) with hoc
  have hmaps : ∀ m ∈ S, oc m / 2 ∈ Finset.range ((n + 1) / 2) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp (hS hm)
    have hodd := m84207_oc_odd m (by omega)
    have hle : oc m ≤ m := Nat.div_le_self _ _
    rw [Finset.mem_range]
    simp only [hoc] at hodd hle ⊢
    omega
  have hlt : (Finset.range ((n + 1) / 2)).card < S.card := by simpa using hcard
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hx0 : x ≠ 0 := by have := Finset.mem_Icc.mp (hS hx); omega
  have hy0 : y ≠ 0 := by have := Finset.mem_Icc.mp (hS hy); omega
  have hox := m84207_oc_odd x hx0
  have hoy := m84207_oc_odd y hy0
  have heq : oc x = oc y := by simp only [hoc] at hfxy ⊢; omega
  have dx := m84207_decomp x
  have dy := m84207_decomp y
  rcases le_total (x.factorization 2) (y.factorization 2) with h | h
  · refine ⟨x, hx, y, hy, hxy, ?_⟩
    rw [← dx, ← dy]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 h) (by simp only [hoc] at heq; rw [heq])
  · refine ⟨y, hy, x, hx, hxy.symm, ?_⟩
    rw [← dx, ← dy]
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 h) (by simp only [hoc] at heq; rw [heq])
