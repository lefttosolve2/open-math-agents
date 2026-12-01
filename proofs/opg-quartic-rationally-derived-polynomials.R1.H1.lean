import OMAReductions.R_opg_quartic_rationally_derived_polynomials_R1
import Mathlib

open Polynomial

private lemma no_int_sol :
    ¬ ∃ n : ℕ, 0 < n ∧ ∃ A B : ℤ, A ^ 2 + A * B + B ^ 2 = 6 * (n : ℤ) ^ 2 := by
  intro hex
  classical
  let n₀ := Nat.find hex
  obtain ⟨hn₀_pos, A₀, B₀, hAB⟩ := Nat.find_spec hex
  have hAB_mod : (A₀ ^ 2 + A₀ * B₀ + B₀ ^ 2) % 2 = (6 * (n₀ : ℤ) ^ 2) % 2 :=
    congrArg (· % 2) hAB
  have hmod2 : ((A₀ % 2) * (A₀ % 2) + (A₀ % 2) * (B₀ % 2) + (B₀ % 2) * (B₀ % 2)) % 2 = 0 := by
    have hL : (A₀ ^ 2 + A₀ * B₀ + B₀ ^ 2) % 2 =
        ((A₀ % 2) * (A₀ % 2) + (A₀ % 2) * (B₀ % 2) + (B₀ % 2) * (B₀ % 2)) % 2 := by
      simp [sq, Int.add_emod, Int.mul_emod]
    have hR : (6 * (n₀ : ℤ) ^ 2) % 2 = 0 := by omega
    rw [← hL, hAB_mod, hR]
  have hAB_even : A₀ % 2 = 0 ∧ B₀ % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one A₀ with hA | hA <;>
      rcases Int.emod_two_eq_zero_or_one B₀ with hB | hB
    · exact ⟨hA, hB⟩
    · rw [hA, hB] at hmod2; norm_num at hmod2
    · rw [hA, hB] at hmod2; norm_num at hmod2
    · rw [hA, hB] at hmod2; norm_num at hmod2
  let A' : ℤ := A₀ / 2
  let B' : ℤ := B₀ / 2
  have hA₀ : A₀ = 2 * A' := by dsimp [A']; omega
  have hB₀ : B₀ = 2 * B' := by dsimp [B']; omega
  have h23 : 2 * (A' ^ 2 + A' * B' + B' ^ 2) = 3 * (n₀ : ℤ) ^ 2 := by
    rw [hA₀, hB₀] at hAB; linarith
  have hn₀_mod : n₀ % 2 = 0 := by
    have hm : (2 * (A' ^ 2 + A' * B' + B' ^ 2)) % 2 = (3 * (n₀ : ℤ) ^ 2) % 2 :=
      congrArg (· % 2) h23
    rcases Nat.mod_two_eq_zero_or_one n₀ with h0 | h1
    · exact h0
    · have hn_int : (n₀ : ℤ) % 2 = 1 := by omega
      have hR : (3 * (n₀ : ℤ) ^ 2) % 2 = 1 := by
        rw [sq, Int.mul_emod, Int.mul_emod (n₀ : ℤ), hn_int]
        norm_num
      omega
  let m : ℕ := n₀ / 2
  have hn₀_eq : n₀ = 2 * m := by dsimp [m]; omega
  have hm_pos : 0 < m := by omega
  have hm_lt : m < n₀ := by omega
  have hm_eq : A' ^ 2 + A' * B' + B' ^ 2 = 6 * (m : ℤ) ^ 2 := by
    rw [hn₀_eq] at h23
    push_cast at h23
    linarith
  exact Nat.find_min hex hm_lt ⟨hm_pos, A', B', hm_eq⟩

theorem OMA.solution : OMA.R_opg_quartic_rationally_derived_polynomials_R1.H1 := by
  rintro ⟨p, hm, hdeg, h3, _, h0, hcard, hrd⟩
  have hp0 : p ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hdeg; omega
  let S := p.roots.toFinset
  have h0_mem : (0 : ℚ) ∈ S := by
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, ← coeff_zero_eq_eval_zero, h0]
  have hS_er_card : (S.erase 0).card = 3 := by
    rw [Finset.card_erase_of_mem h0_mem]
    dsimp [S]; omega
  obtain ⟨a, b, c, _, _, _, hSer⟩ := Finset.card_eq_three.mp hS_er_card
  have hS_eq : S = insert (0 : ℚ) {a, b, c} := by
    rw [← hSer, Finset.insert_erase h0_mem]
  let qprod : ℚ[X] := X * (X - C a) * (X - C b) * (X - C c)
  have hqprod_exp : qprod =
      X ^ 4 - C (a + b + c) * X ^ 3 + C (a * b + a * c + b * c) * X ^ 2 -
        C (a * b * c) * X := by
    dsimp only [qprod]
    simp only [map_add, map_mul]
    ring
  have hp_eq_qprod : p = qprod := by
    by_contra hne
    let g := p - qprod
    have hg_ne : g ≠ 0 := sub_ne_zero.mpr hne
    have hg_deg : g.natDegree ≤ 3 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      dsimp only [g]
      rw [coeff_sub]
      rcases eq_or_lt_of_le (show 4 ≤ n by omega) with rfl | hgt
      · have hp4 : p.coeff 4 = 1 := by rw [← hdeg, ← leadingCoeff, hm.leadingCoeff]
        have hq4 : qprod.coeff 4 = 1 := by
          rw [hqprod_exp]
          simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
          norm_num
        rw [hp4, hq4, sub_self]
      · have hpn : p.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have hqn : qprod.coeff n = 0 := by
          rw [hqprod_exp]
          simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
        rw [hpn, hqn, sub_self]
    have hS_sub : S ⊆ g.roots.toFinset := by
      intro r hr
      have hr_p : p.eval r = 0 := (mem_roots hp0).mp (Multiset.mem_toFinset.mp hr)
      have hr_q : qprod.eval r = 0 := by
        rw [hS_eq] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        dsimp only [qprod]
        rcases hr with rfl | rfl | rfl | rfl <;> simp
      rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
      dsimp only [g]
      rw [eval_sub, hr_p, hr_q, sub_self]
    have hc1 : 4 ≤ g.roots.toFinset.card := hcard ▸ Finset.card_le_card hS_sub
    have hc2 : g.roots.toFinset.card ≤ g.roots.card := Multiset.toFinset_card_le _
    have hc3 : g.roots.card ≤ g.natDegree := card_roots' g
    omega
  have hc_sum : c = -(a + b) := by
    have hc3 : qprod.coeff 3 = -(a + b + c) := by
      rw [hqprod_exp]
      simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
      norm_num
    rw [hp_eq_qprod, hc3] at h3
    linarith
  have ha_ne : a ≠ 0 := by
    intro ha0
    have ha_mem : a ∈ S.erase 0 := by rw [hSer]; simp
    exact (Finset.mem_erase.mp ha_mem).1 ha0
  have hp_dep : p = X ^ 4 - C (a ^ 2 + a * b + b ^ 2) * X ^ 2 + C (a * b * (a + b)) * X := by
    rw [hp_eq_qprod]
    dsimp only [qprod]
    rw [hc_sum]
    simp only [map_add, map_neg, map_mul, map_pow]
    ring
  let S2 : ℚ := a ^ 2 + a * b + b ^ 2
  have hder2 : (derivative^[2]) p = C 2 * (C 6 * X ^ 2 - C S2) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hp_dep]
    ext n
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_C, zero_mul, zero_add, mul_one, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
      coeff_C, S2]
    rcases n with _ | _ | _ | _ | n <;> simp <;> ring
  have hder2_ne : (derivative^[2]) p ≠ 0 := by
    intro hz
    have hc2 := congrArg (fun f : ℚ[X] => f.coeff 2) hz
    rw [hder2] at hc2
    simp only [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_C] at hc2
    norm_num at hc2
  have hsp2 : ((derivative^[2]) p).Splits := hrd 2 hder2_ne
  rw [hder2] at hsp2
  have hsp2' : (C 6 * X ^ 2 - C S2).Splits :=
    Splits.of_dvd hsp2 (by rw [← hder2]; exact hder2_ne) (dvd_mul_left _ _)
  have hdeg2' : (C 6 * X ^ 2 - C S2).natDegree = 2 := by
    compute_degree!
  have hdeg2_ne : (C 6 * X ^ 2 - C S2).degree ≠ 0 := by
    rw [degree_eq_natDegree (by intro hz; rw [hz, natDegree_zero] at hdeg2'; omega), hdeg2']
    decide
  obtain ⟨u, hu⟩ := Splits.exists_eval_eq_zero hsp2' hdeg2_ne
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hu
  have hu_eq : a ^ 2 + a * b + b ^ 2 = 6 * u ^ 2 := by dsimp [S2] at hu; linarith
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0] at hu_eq
    have hsq0 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 0 := by linarith
    have hb0 : b = 0 := by nlinarith
    have ha0 : a = 0 := by rw [hb0] at hsq0; nlinarith
    exact ha_ne ha0
  let D : ℕ := a.den * b.den * u.den
  have hD_pos : 0 < D := mul_pos (mul_pos a.pos b.pos) u.pos
  have ha_den : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hb_den : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  have hu_den : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have ha_mul : a * (a.den : ℚ) = (a.num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den a]
    exact div_mul_cancel₀ _ ha_den
  have hb_mul : b * (b.den : ℚ) = (b.num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den b]
    exact div_mul_cancel₀ _ hb_den
  have hu_mul : u * (u.den : ℚ) = (u.num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den u]
    exact div_mul_cancel₀ _ hu_den
  let A : ℤ := a.num * (b.den : ℤ) * (u.den : ℤ)
  let B : ℤ := b.num * (a.den : ℤ) * (u.den : ℤ)
  let U : ℤ := u.num * (a.den : ℤ) * (b.den : ℤ)
  have hA_q : (A : ℚ) = a * (D : ℚ) := by
    dsimp [A, D]; push_cast; linear_combination (b.den : ℚ) * (u.den : ℚ) * ha_mul.symm
  have hB_q : (B : ℚ) = b * (D : ℚ) := by
    dsimp [B, D]; push_cast; linear_combination (a.den : ℚ) * (u.den : ℚ) * hb_mul.symm
  have hU_q : (U : ℚ) = u * (D : ℚ) := by
    dsimp [U, D]; push_cast; linear_combination (a.den : ℚ) * (b.den : ℚ) * hu_mul.symm
  have hABU_q : (A : ℚ) ^ 2 + (A : ℚ) * (B : ℚ) + (B : ℚ) ^ 2 = 6 * (U : ℚ) ^ 2 := by
    rw [hA_q, hB_q, hU_q]
    linear_combination (D : ℚ) ^ 2 * hu_eq
  have hABU_z : A ^ 2 + A * B + B ^ 2 = 6 * U ^ 2 := by exact_mod_cast hABU_q
  have hU_ne : U ≠ 0 := by
    intro hU0
    have : (U : ℚ) = 0 := by exact_mod_cast hU0
    rw [hU_q] at this
    exact mul_ne_zero hu_ne hD_ne this
  have hUnat_pos : 0 < U.natAbs := Int.natAbs_pos.mpr hU_ne
  have hUnat_sq : (U.natAbs : ℤ) ^ 2 = U ^ 2 := Int.natAbs_sq U
  exact no_int_sol ⟨U.natAbs, hUnat_pos, A, B, by rw [hUnat_sq]; exact hABU_z⟩
