import OMAStatements.S_mse_154709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_154709.main := by
  intro G _ _ hG h3 h7
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card (G := G) 3 (by rw [hG]; norm_num)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card (G := G) 7 (by rw [hG]; norm_num)
  have hconj : ∀ x g : G, orderOf (g * x * g⁻¹) = orderOf x := fun x g => by
    have h := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
    simpa [MulAut.conj_apply] using h
  have mem3 : ∀ x : G, orderOf x = 3 → x ∈ Subgroup.zpowers a := by
    intro x hx
    have h := h3 (Subgroup.zpowers x) (Subgroup.zpowers a) (by rw [Nat.card_zpowers, hx])
      (by rw [Nat.card_zpowers, ha])
    rw [← h]
    exact Subgroup.mem_zpowers x
  have mem7 : ∀ x : G, orderOf x = 7 → x ∈ Subgroup.zpowers b := by
    intro x hx
    have h := h7 (Subgroup.zpowers x) (Subgroup.zpowers b) (by rw [Nat.card_zpowers, hx])
      (by rw [Nat.card_zpowers, hb])
    rw [← h]
    exact Subgroup.mem_zpowers x
  have hA : a * b * a⁻¹ * b⁻¹ ∈ Subgroup.zpowers a := by
    have h1 : b * a⁻¹ * b⁻¹ ∈ Subgroup.zpowers a := mem3 _ (by rw [hconj, orderOf_inv, ha])
    have h2 := (Subgroup.zpowers a).mul_mem (Subgroup.mem_zpowers a) h1
    rw [show a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) by group]
    exact h2
  have hB : a * b * a⁻¹ * b⁻¹ ∈ Subgroup.zpowers b := by
    have h1 : a * b * a⁻¹ ∈ Subgroup.zpowers b := mem7 _ (by rw [hconj, hb])
    exact (Subgroup.zpowers b).mul_mem h1 (Subgroup.inv_mem _ (Subgroup.mem_zpowers b))
  have d3 := orderOf_dvd_of_mem_zpowers hA
  have d7 := orderOf_dvd_of_mem_zpowers hB
  rw [ha] at d3
  rw [hb] at d7
  have h1 : orderOf (a * b * a⁻¹ * b⁻¹) = 1 := by
    have h := Nat.dvd_gcd d3 d7
    rw [show Nat.gcd 3 7 = 1 by norm_num, Nat.dvd_one] at h
    exact h
  have hc : a * b * a⁻¹ * b⁻¹ = 1 := orderOf_eq_one_iff.mp h1
  have hcomm : Commute a b := by
    have h2 : a * b * a⁻¹ = b := by
      rw [mul_inv_eq_one] at hc
      exact hc
    rw [mul_inv_eq_iff_eq_mul] at h2
    exact h2
  have hord : orderOf (a * b) = 21 := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; norm_num), ha, hb]
  exact isCyclic_of_orderOf_eq_card (a * b) (by rw [hord, Nat.card_eq_fintype_card, hG])
