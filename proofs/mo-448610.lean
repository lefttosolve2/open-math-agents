import OMAStatements.S_mo_448610
import Mathlib

namespace OMA.P448610

open OMA.S_mo_448610

lemma pm {ε : ℂ} {n : ℕ} (h : ε ^ n = 1) (m : ℕ) : ε ^ m = ε ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, h, one_pow, one_mul]

lemma geo {ε : ℂ} {n : ℕ} (h : IsPrimitiveRoot ε n) (hn : 1 < n) :
    ∑ i ∈ Finset.range n, ε ^ i = 0 := h.geom_sum_eq_zero hn

end OMA.P448610

open OMA.P448610 in
theorem OMA.solution : type_of% @OMA.S_mo_448610.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε h
    have h3 : ε ^ 3 = 1 := h.pow_eq_one
    have g := geo h (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at g ⊢
    norm_num at g ⊢
    linear_combination (ε^13 + ε^10 + 3*ε^7 + 2*ε^5 + 3*ε^4 + 2*ε^2 + 4*ε) * h3 + (4) * g
  · intro ε h
    have h5 : ε ^ 5 = 1 := h.pow_eq_one
    have g := geo h (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at g ⊢
    norm_num at g ⊢
    linear_combination (ε^59 + ε^54 + ε^49 + 2*ε^45 + ε^44 + 2*ε^40 + ε^39 + 4*ε^35 + ε^34 + ε^31 + 4*ε^30 + 3*ε^29 + 2*ε^27 + ε^26 + 4*ε^25 + 3*ε^24 + 2*ε^22 + 3*ε^21 + 4*ε^20 + 3*ε^19 + 2*ε^17 + 3*ε^16 + 6*ε^15 + 3*ε^14 + 2*ε^13 + 2*ε^12 + 4*ε^11 + 6*ε^10 + 3*ε^9 + 2*ε^8 + 2*ε^7 + 4*ε^6 + 8*ε^5 + 3*ε^4 + 4*ε^3 + 2*ε^2 + 4*ε + 8) * h5 + (4) * g
  · intro ε h
    have h7 : ε ^ 7 = 1 := h.pow_eq_one
    have g := geo h (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at g ⊢
    norm_num at g ⊢
    linear_combination (ε^137 + ε^130 + ε^123 + ε^116 + 2*ε^115 + ε^109 + 2*ε^108 + ε^102 + 2*ε^101 + 2*ε^97 + ε^95 + 2*ε^94 + ε^93 + 2*ε^90 + ε^88 + 2*ε^87 + ε^86 + 4*ε^83 + ε^81 + 2*ε^80 + ε^79 + 4*ε^76 + 2*ε^75 + ε^74 + 4*ε^73 + ε^72 + 4*ε^69 + 2*ε^68 + 3*ε^67 + 4*ε^66 + 3*ε^65 + 4*ε^62 + 4*ε^61 + 3*ε^60 + 4*ε^59 + 3*ε^58 + ε^57 + 4*ε^55 + 4*ε^54 + 3*ε^53 + 4*ε^52 + 5*ε^51 + ε^50 + 4*ε^48 + 4*ε^47 + 3*ε^46 + 6*ε^45 + 5*ε^44 + 5*ε^43 + 4*ε^41 + 4*ε^40 + 3*ε^39 + 6*ε^38 + 5*ε^37 + 5*ε^36 + 4*ε^34 + 6*ε^33 + 3*ε^32 + 6*ε^31 + 5*ε^30 + 6*ε^29 + 6*ε^27 + 6*ε^26 + 5*ε^25 + 6*ε^24 + 5*ε^23 + 6*ε^22 + 6*ε^20 + 8*ε^19 + 5*ε^18 + 6*ε^17 + 5*ε^16 + 6*ε^15 + 8*ε^13 + 8*ε^12 + 7*ε^11 + 6*ε^10 + 6*ε^9 + 6*ε^8 + 8*ε^6 + 8*ε^5 + 7*ε^4 + 8*ε^3 + 6*ε^2 + 8*ε) * h7 + (8) * g
