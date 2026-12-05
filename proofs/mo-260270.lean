import OMAStatements.S_mo_260270
import Mathlib

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := by
  intro G _ _ g
  constructor
  · rintro ⟨P, hP, hp, hg⟩
    let E : Subgroup G :=
      { carrier := {x | x ∈ P ∧ (∀ y ∈ P, Commute x y) ∧ x ^ 2 = 1}
        one_mem' := by simp
        mul_mem' := by
          rintro x y ⟨hx, hxc, hxs⟩ ⟨hy, hyc, hys⟩
          exact ⟨P.mul_mem hx hy, fun z hz => (hxc z hz).mul_left (hyc z hz),
            by rw [(hxc y hy).mul_pow, hxs, hys, mul_one]⟩
        inv_mem' := by
          rintro x ⟨hx, hxc, hxs⟩
          exact ⟨P.inv_mem hx, fun y hy => (hxc y hy).inv_left,
            by rw [inv_pow, hxs, inv_one]⟩ }
    haveI : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hP
    haveI : Nontrivial (center P) := hp.center_nontrivial
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hc := hp.to_subgroup (center P)
    obtain ⟨j, hj⟩ := hc.exists_card_eq
    have hj' : j ≠ 0 := by
      intro hzero
      exact (ne_of_gt (Finite.one_lt_card (α := center P))) (by simpa [hzero] using hj)
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := center P) 2 <|
      hj ▸ dvd_pow_self 2 hj'
    obtain ⟨hu2, hune⟩ := orderOf_eq_prime_iff.mp hu
    have huE : (u.1 : G) ∈ E := by
      refine ⟨u.1.2, ?_, ?_⟩
      · intro y hy
        have hh := (Subgroup.mem_center_iff.mp u.2 ⟨y, hy⟩).symm
        exact congrArg Subtype.val hh
      · exact congrArg (fun t : center P => (t.1 : G)) hu2
    refine ⟨E, ?_, fun x hx => hx.2.2, ?_⟩
    · intro hb
      have he : (u.1 : G) = 1 := by simpa [hb] using huE
      exact hune (Subtype.ext (Subtype.ext he))
    · apply Subgroup.mem_normalizer_fintype
      rintro x ⟨hx, hxc, hxs⟩
      have hgn := Subgroup.mem_normalizer_iff.mp hg
      refine ⟨(hgn x).mp hx, ?_, ?_⟩
      · intro y hy
        have hy' : g⁻¹ * y * g ∈ P := by
          exact (Subgroup.mem_normalizer_iff''.mp hg y).mp hy
        have hcomm := (hxc _ hy').eq
        show (g * x * g⁻¹) * y = y * (g * x * g⁻¹)
        calc
          _ = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by group
          _ = g * ((g⁻¹ * y * g) * x) * g⁻¹ := by rw [hcomm]
          _ = _ := by group
      · calc
          (g * x * g⁻¹) ^ 2 = g * (x ^ 2) * g⁻¹ := by simp [pow_two, mul_assoc]
          _ = 1 := by simp [hxs]
  · rintro ⟨E, hE, hexp, hg⟩
    exact ⟨E, hE, fun x => ⟨1, Subtype.ext (hexp x x.2)⟩, hg⟩
