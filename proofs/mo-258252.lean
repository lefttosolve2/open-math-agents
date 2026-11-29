import OMAStatements.S_mo_258252
import Mathlib

open OMA.S_mo_258252

lemma oddq_sq (p q : ℕ) [Fact p.Prime] [hq : Fact q.Prime] (hp3 : p % 4 = 3) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (hdvd : q ∣ p + 1) : IsSquare ((q : ℕ) : ZMod p) := by
  have hpm : ((p : ℕ) : ZMod q) = -1 := by
    have : ((p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp3
  have hqodd : q % 2 = 1 := hq.out.mod_two_eq_one_iff_ne_two.2 hq2
  rcases (by omega : q % 4 = 1 ∨ q % 4 = 3) with h | h
  · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := p) h hp2, hpm]
    exact ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 h hpq, hpm]
    intro hc
    exact (ZMod.exists_sq_eq_neg_one_iff.1 hc) h

lemma idoneal_sq (p : ℕ) [Fact p.Prime] (hdvd : 1751294199815160 ∣ p + 1) (d : ℕ) (hd : d ∈ idoneal65) :
    IsSquare ((d : ℕ) : ZMod p) := by
  have hp3 : p % 4 = 3 := by omega
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp3
  have h2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inr (by omega))
  have h3 : IsSquare (3 : ZMod p) := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 3 hp3 (by norm_num) (by omega) (by omega)
  have h5 : IsSquare (5 : ZMod p) := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 5 hp3 (by norm_num) (by omega) (by omega)
  have h7 : IsSquare (7 : ZMod p) := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 7 hp3 (by norm_num) (by omega) (by omega)
  have h11 : IsSquare (11 : ZMod p) := by
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 11 hp3 (by norm_num) (by omega) (by omega)
  have h13 : IsSquare (13 : ZMod p) := by
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 13 hp3 (by norm_num) (by omega) (by omega)
  have h17 : IsSquare (17 : ZMod p) := by
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 17 hp3 (by norm_num) (by omega) (by omega)
  have h19 : IsSquare (19 : ZMod p) := by
    have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 19 hp3 (by norm_num) (by omega) (by omega)
  have h23 : IsSquare (23 : ZMod p) := by
    have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 23 hp3 (by norm_num) (by omega) (by omega)
  have h29 : IsSquare (29 : ZMod p) := by
    have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 29 hp3 (by norm_num) (by omega) (by omega)
  have h31 : IsSquare (31 : ZMod p) := by
    have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 31 hp3 (by norm_num) (by omega) (by omega)
  have h37 : IsSquare (37 : ZMod p) := by
    have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 37 hp3 (by norm_num) (by omega) (by omega)
  have h59 : IsSquare (59 : ZMod p) := by
    have : Fact (Nat.Prime 59) := ⟨by norm_num⟩
    exact_mod_cast oddq_sq p 59 hp3 (by norm_num) (by omega) (by omega)
  simp only [idoneal65, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by simp⟩
  · rw [show ((2:ℕ):ZMod p) = (2:ZMod p) by norm_num]; exact h2
  · rw [show ((3:ℕ):ZMod p) = (3:ZMod p) by norm_num]; exact h3
  · rw [show ((4:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p) by norm_num]; exact (h2).mul h2
  · rw [show ((5:ℕ):ZMod p) = (5:ZMod p) by norm_num]; exact h5
  · rw [show ((6:ℕ):ZMod p) = (2:ZMod p)*(3:ZMod p) by norm_num]; exact (h2).mul h3
  · rw [show ((7:ℕ):ZMod p) = (7:ZMod p) by norm_num]; exact h7
  · rw [show ((8:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p) by norm_num]; exact ((h2).mul h2).mul h2
  · rw [show ((9:ℕ):ZMod p) = (3:ZMod p)*(3:ZMod p) by norm_num]; exact (h3).mul h3
  · rw [show ((10:ℕ):ZMod p) = (2:ZMod p)*(5:ZMod p) by norm_num]; exact (h2).mul h5
  · rw [show ((12:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(3:ZMod p) by norm_num]; exact ((h2).mul h2).mul h3
  · rw [show ((13:ℕ):ZMod p) = (13:ZMod p) by norm_num]; exact h13
  · rw [show ((15:ℕ):ZMod p) = (3:ZMod p)*(5:ZMod p) by norm_num]; exact (h3).mul h5
  · rw [show ((16:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(2:ZMod p) by norm_num]; exact (((h2).mul h2).mul h2).mul h2
  · rw [show ((18:ℕ):ZMod p) = (2:ZMod p)*(3:ZMod p)*(3:ZMod p) by norm_num]; exact ((h2).mul h3).mul h3
  · rw [show ((21:ℕ):ZMod p) = (3:ZMod p)*(7:ZMod p) by norm_num]; exact (h3).mul h7
  · rw [show ((22:ℕ):ZMod p) = (2:ZMod p)*(11:ZMod p) by norm_num]; exact (h2).mul h11
  · rw [show ((24:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p) by norm_num]; exact (((h2).mul h2).mul h2).mul h3
  · rw [show ((25:ℕ):ZMod p) = (5:ZMod p)*(5:ZMod p) by norm_num]; exact (h5).mul h5
  · rw [show ((28:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(7:ZMod p) by norm_num]; exact ((h2).mul h2).mul h7
  · rw [show ((30:ℕ):ZMod p) = (2:ZMod p)*(3:ZMod p)*(5:ZMod p) by norm_num]; exact ((h2).mul h3).mul h5
  · rw [show ((33:ℕ):ZMod p) = (3:ZMod p)*(11:ZMod p) by norm_num]; exact (h3).mul h11
  · rw [show ((37:ℕ):ZMod p) = (37:ZMod p) by norm_num]; exact h37
  · rw [show ((40:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(5:ZMod p) by norm_num]; exact (((h2).mul h2).mul h2).mul h5
  · rw [show ((42:ℕ):ZMod p) = (2:ZMod p)*(3:ZMod p)*(7:ZMod p) by norm_num]; exact ((h2).mul h3).mul h7
  · rw [show ((45:ℕ):ZMod p) = (3:ZMod p)*(3:ZMod p)*(5:ZMod p) by norm_num]; exact ((h3).mul h3).mul h5
  · rw [show ((48:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p) by norm_num]; exact ((((h2).mul h2).mul h2).mul h2).mul h3
  · rw [show ((57:ℕ):ZMod p) = (3:ZMod p)*(19:ZMod p) by norm_num]; exact (h3).mul h19
  · rw [show ((58:ℕ):ZMod p) = (2:ZMod p)*(29:ZMod p) by norm_num]; exact (h2).mul h29
  · rw [show ((60:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(3:ZMod p)*(5:ZMod p) by norm_num]; exact (((h2).mul h2).mul h3).mul h5
  · rw [show ((70:ℕ):ZMod p) = (2:ZMod p)*(5:ZMod p)*(7:ZMod p) by norm_num]; exact ((h2).mul h5).mul h7
  · rw [show ((72:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p)*(3:ZMod p) by norm_num]; exact ((((h2).mul h2).mul h2).mul h3).mul h3
  · rw [show ((78:ℕ):ZMod p) = (2:ZMod p)*(3:ZMod p)*(13:ZMod p) by norm_num]; exact ((h2).mul h3).mul h13
  · rw [show ((85:ℕ):ZMod p) = (5:ZMod p)*(17:ZMod p) by norm_num]; exact (h5).mul h17
  · rw [show ((88:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(11:ZMod p) by norm_num]; exact (((h2).mul h2).mul h2).mul h11
  · rw [show ((93:ℕ):ZMod p) = (3:ZMod p)*(31:ZMod p) by norm_num]; exact (h3).mul h31
  · rw [show ((102:ℕ):ZMod p) = (2:ZMod p)*(3:ZMod p)*(17:ZMod p) by norm_num]; exact ((h2).mul h3).mul h17
  · rw [show ((105:ℕ):ZMod p) = (3:ZMod p)*(5:ZMod p)*(7:ZMod p) by norm_num]; exact ((h3).mul h5).mul h7
  · rw [show ((112:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(7:ZMod p) by norm_num]; exact ((((h2).mul h2).mul h2).mul h2).mul h7
  · rw [show ((120:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p)*(5:ZMod p) by norm_num]; exact ((((h2).mul h2).mul h2).mul h3).mul h5
  · rw [show ((130:ℕ):ZMod p) = (2:ZMod p)*(5:ZMod p)*(13:ZMod p) by norm_num]; exact ((h2).mul h5).mul h13
  · rw [show ((133:ℕ):ZMod p) = (7:ZMod p)*(19:ZMod p) by norm_num]; exact (h7).mul h19
  · rw [show ((165:ℕ):ZMod p) = (3:ZMod p)*(5:ZMod p)*(11:ZMod p) by norm_num]; exact ((h3).mul h5).mul h11
  · rw [show ((168:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p)*(7:ZMod p) by norm_num]; exact ((((h2).mul h2).mul h2).mul h3).mul h7
  · rw [show ((177:ℕ):ZMod p) = (3:ZMod p)*(59:ZMod p) by norm_num]; exact (h3).mul h59
  · rw [show ((190:ℕ):ZMod p) = (2:ZMod p)*(5:ZMod p)*(19:ZMod p) by norm_num]; exact ((h2).mul h5).mul h19
  · rw [show ((210:ℕ):ZMod p) = (2:ZMod p)*(3:ZMod p)*(5:ZMod p)*(7:ZMod p) by norm_num]; exact (((h2).mul h3).mul h5).mul h7
  · rw [show ((232:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(29:ZMod p) by norm_num]; exact (((h2).mul h2).mul h2).mul h29
  · rw [show ((240:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p)*(5:ZMod p) by norm_num]; exact (((((h2).mul h2).mul h2).mul h2).mul h3).mul h5
  · rw [show ((253:ℕ):ZMod p) = (11:ZMod p)*(23:ZMod p) by norm_num]; exact (h11).mul h23
  · rw [show ((273:ℕ):ZMod p) = (3:ZMod p)*(7:ZMod p)*(13:ZMod p) by norm_num]; exact ((h3).mul h7).mul h13
  · rw [show ((280:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(5:ZMod p)*(7:ZMod p) by norm_num]; exact ((((h2).mul h2).mul h2).mul h5).mul h7
  · rw [show ((312:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p)*(13:ZMod p) by norm_num]; exact ((((h2).mul h2).mul h2).mul h3).mul h13
  · rw [show ((330:ℕ):ZMod p) = (2:ZMod p)*(3:ZMod p)*(5:ZMod p)*(11:ZMod p) by norm_num]; exact (((h2).mul h3).mul h5).mul h11
  · rw [show ((345:ℕ):ZMod p) = (3:ZMod p)*(5:ZMod p)*(23:ZMod p) by norm_num]; exact ((h3).mul h5).mul h23
  · rw [show ((357:ℕ):ZMod p) = (3:ZMod p)*(7:ZMod p)*(17:ZMod p) by norm_num]; exact ((h3).mul h7).mul h17
  · rw [show ((385:ℕ):ZMod p) = (5:ZMod p)*(7:ZMod p)*(11:ZMod p) by norm_num]; exact ((h5).mul h7).mul h11
  · rw [show ((408:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p)*(17:ZMod p) by norm_num]; exact ((((h2).mul h2).mul h2).mul h3).mul h17
  · rw [show ((462:ℕ):ZMod p) = (2:ZMod p)*(3:ZMod p)*(7:ZMod p)*(11:ZMod p) by norm_num]; exact (((h2).mul h3).mul h7).mul h11
  · rw [show ((520:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(5:ZMod p)*(13:ZMod p) by norm_num]; exact ((((h2).mul h2).mul h2).mul h5).mul h13
  · rw [show ((760:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(5:ZMod p)*(19:ZMod p) by norm_num]; exact ((((h2).mul h2).mul h2).mul h5).mul h19
  · rw [show ((840:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p)*(5:ZMod p)*(7:ZMod p) by norm_num]; exact (((((h2).mul h2).mul h2).mul h3).mul h5).mul h7
  · rw [show ((1320:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p)*(5:ZMod p)*(11:ZMod p) by norm_num]; exact (((((h2).mul h2).mul h2).mul h3).mul h5).mul h11
  · rw [show ((1365:ℕ):ZMod p) = (3:ZMod p)*(5:ZMod p)*(7:ZMod p)*(13:ZMod p) by norm_num]; exact (((h3).mul h5).mul h7).mul h13
  · rw [show ((1848:ℕ):ZMod p) = (2:ZMod p)*(2:ZMod p)*(2:ZMod p)*(3:ZMod p)*(7:ZMod p)*(11:ZMod p) by norm_num]; exact (((((h2).mul h2).mul h2).mul h3).mul h7).mul h11

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258252.main) := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hpgt, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q := 1751294199815160) (a := -1) isUnit_one.neg (N + 1848)
  have := Fact.mk hp
  have hdvd : 1751294199815160 ∣ p + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hpmod]; ring
  have hp3 : p % 4 = 3 := by omega
  obtain ⟨d, hd, x, y, hxy⟩ := hN p hp (by omega)
  have hdb : ∀ e ∈ idoneal65, 0 < e ∧ e ≤ 1848 := by decide
  obtain ⟨hd0, hd1⟩ := hdb d hd
  obtain ⟨s, hs⟩ := idoneal_sq p hdvd d hd
  have hdne : ((d : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd hd0 h
    omega
  have hsne : s ≠ 0 := by rintro rfl; simp at hs; exact hdne hs
  have key : ((x : ℤ) : ZMod p) ^ 2 + ((d : ℕ) : ZMod p) * ((y : ℤ) : ZMod p) ^ 2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hxy
    push_cast at this
    rw [ZMod.natCast_self] at this
    exact this.symm
  by_cases hy : ((y : ℤ) : ZMod p) = 0
  · rw [hy] at key
    have hx : ((x : ℤ) : ZMod p) = 0 := by simpa using key
    obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).1 hx
    obtain ⟨b, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).1 hy
    have h1 : (p : ℤ) * ((p : ℤ) * (a ^ 2 + (d : ℤ) * b ^ 2)) = (p : ℤ) * 1 := by
      rw [mul_one]; nth_rewrite 3 [hxy]; ring
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h2 := mul_left_cancel₀ hp0 h1
    have h3 : (p : ℤ) ∣ 1 := ⟨_, h2.symm⟩
    have := Int.le_of_dvd one_pos h3
    omega
  · rw [hs] at key
    have hm1 : IsSquare (-1 : ZMod p) := by
      refine ⟨(x : ZMod p) * (y : ZMod p)⁻¹ * s⁻¹, ?_⟩
      field_simp
      linear_combination -key
    exact (ZMod.exists_sq_eq_neg_one_iff.1 hm1) hp3
