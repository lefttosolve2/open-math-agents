import OMAStatements.S_mse_377289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_377289.main := by
  intro G _ h hs
  haveI : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 3) (by rw [h]; norm_num)
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have hc := hp.center_nontrivial
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with hb | ht
  · exact (Subgroup.nontrivial_iff_ne_bot _).1 hc hb
  · have hcomm : ∀ a b : G, a * b = b * a := fun a b =>
      Subgroup.mem_center_iff.1 (ht ▸ Subgroup.mem_top b) a
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 (by rw [h]; norm_num)
    have hn : (Subgroup.zpowers x).Normal := ⟨fun n hn g => by rw [hcomm g n, mul_inv_cancel_right]; exact hn⟩
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hn with hb | ht2
    · have hm : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
      rw [hb, Subgroup.mem_bot] at hm
      rw [hm, orderOf_one] at hx
      norm_num at hx
    · have h2 := Nat.card_zpowers x
      rw [ht2, Subgroup.card_top, hx, h] at h2
      norm_num at h2
