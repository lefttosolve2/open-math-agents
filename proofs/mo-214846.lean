import OMAStatements.S_mo_214846
import Mathlib
open Finset

theorem OMA.card (n d : ℕ) : ((Icc 1 n).filter (fun x ↦ d ∣ x)).card = n / d := by
  have h : Icc 1 n = Ioc 0 n := by
    ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [h]
  exact Nat.Ioc_filter_dvd_card_eq_div n d

theorem OMA.inner (n d : ℕ) :
    ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n, (if d ∣ i ∧ d ∣ j then Nat.totient d else 0)
      = Nat.totient d * (n / d) ^ 2 := by
  have this : ∀ i j : ℕ, (if d ∣ i ∧ d ∣ j then Nat.totient d else 0)
      = Nat.totient d * ((if d ∣ i then 1 else 0) * (if d ∣ j then 1 else 0)) := by
    intro i j
    by_cases h1 : d ∣ i <;> by_cases h2 : d ∣ j <;> simp [h1, h2]
  have hs : (∑ x ∈ Icc 1 n, (if d ∣ x then 1 else 0)) = n / d := by
    rw [sum_boole, OMA.card]; simp
  calc _ = ∑ i ∈ Icc 1 n, ∑ j ∈ Icc 1 n,
        Nat.totient d * ((if d ∣ i then 1 else 0) * (if d ∣ j then 1 else 0)) := by
          simp only [this]
    _ = Nat.totient d * ((∑ x ∈ Icc 1 n, (if d ∣ x then 1 else 0)) *
          (∑ x ∈ Icc 1 n, (if d ∣ x then 1 else 0))) := by
          rw [sum_mul_sum, mul_sum]
          simp_rw [mul_sum]
    _ = _ := by rw [hs, sq]
theorem OMA.key (n i j : ℕ) (hi : i ∈ Icc 1 n) :
    Nat.gcd i j = ∑ d ∈ Icc 1 n, if d ∣ i ∧ d ∣ j then Nat.totient d else 0 := by
  rw [← sum_filter]
  have hi' := mem_Icc.mp hi
  have h : (Icc 1 n).filter (fun d ↦ d ∣ i ∧ d ∣ j) = (Nat.gcd i j).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, Nat.gcd_ne_zero_left (by omega)⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      refine ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), le_trans (Nat.le_of_dvd (by omega) h1) hi'.2⟩, h1, h2⟩
  rw [h, Nat.sum_totient]


theorem OMA.solution : type_of% @OMA.S_mo_214846.main := by
  intro n
  unfold OMA.S_mo_214846.G
  rw [sum_congr rfl (fun i hi ↦ sum_congr rfl (fun j _ ↦ OMA.key n i j hi))]
  rw [sum_congr rfl (fun i _ ↦ sum_comm)]
  rw [sum_comm]
  exact sum_congr rfl (fun d _ ↦ OMA.inner n d)
