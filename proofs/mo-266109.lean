import OMAStatements.S_mo_266109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266109.main := by
  intro p hp I G _ _ _ P _ _ hP hquot hcop f
  letI : IsCyclic (I ⧸ P) := hquot
  have hker : P ≤ f.rangeRestrict.ker := by
    intro x hx
    obtain ⟨n, hn⟩ := hP ⟨x, hx⟩
    have hpow : (f x) ^ (p ^ n) = 1 := by
      simpa using congrArg f (congrArg Subtype.val hn)
    have hd : orderOf (f x) ∣ p ^ n := orderOf_dvd_of_pow_eq_one hpow
    have hg : orderOf (f x) ∣ Fintype.card G := orderOf_dvd_card
    have he : f x = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcop.pow_left n) hd hg)
    exact Subtype.ext he
  exact isCyclic_of_surjective (QuotientGroup.lift P f.rangeRestrict hker)
    (QuotientGroup.lift_surjective_of_surjective P f.rangeRestrict f.rangeRestrict_surjective hker)
