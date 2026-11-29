import OMAReductions.R_oeis_a086558_R1
import Mathlib

namespace OMA.Aux_oeis_a086558_R1_H2

def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then (pm a m f (e / 2)) ^ 2 % m
    else (pm a m f (e / 2)) ^ 2 % m * a % m

theorem pm_eq (a m : ℕ) : ∀ f e : ℕ, e < 2 ^ f → pm a m f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [pm]
  | succ f ih =>
    intro e he
    by_cases h0 : e = 0
    · subst h0
      simp [pm]
    · have hlt : e / 2 < 2 ^ f := by
        rw [pow_succ] at he
        omega
      have hrec := ih (e / 2) hlt
      by_cases h2 : e % 2 = 0
      · have he2 : e = 2 * (e / 2) := by omega
        have hpow : a ^ e = (a ^ (e / 2)) ^ 2 := by
          rw [← pow_mul, mul_comm]
          exact congrArg (fun t => a ^ t) he2
        simp only [pm, if_neg h0, if_pos h2, hrec]
        rw [hpow]
        exact (Nat.pow_mod _ _ _).symm
      · have he2 : e = 2 * (e / 2) + 1 := by omega
        have hpow : a ^ e = (a ^ (e / 2)) ^ 2 * a := by
          rw [← pow_mul, ← pow_succ, mul_comm]
          exact congrArg (fun t => a ^ t) he2
        simp only [pm, if_neg h0, if_neg h2, hrec]
        rw [hpow, Nat.mul_mod ((a ^ (e / 2)) ^ 2) a m, Nat.pow_mod (a ^ (e / 2)) 2 m]
        simp [Nat.mul_mod, Nat.pow_mod]

def chk (p a f : ℕ) (fs : List ℕ) : Bool :=
  decide (1 < p) && decide (p < 2 ^ f) && decide (fs.prod = p - 1) &&
    decide (pm a p f (p - 1) = 1) && fs.all (fun q => decide (pm a p f ((p - 1) / q) ≠ 1))

theorem cert (p a f : ℕ) (fs : List ℕ) (hfs : ∀ q ∈ fs, Nat.Prime q)
    (hchk : chk p a f fs = true) : Nat.Prime p := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨hp1, hpf⟩, hprod⟩, h1⟩, h2⟩ := hchk
  have hlt : ∀ e : ℕ, e ≤ p - 1 → e < 2 ^ f := fun e he => by omega
  have key : ∀ e : ℕ, e ≤ p - 1 → ((a : ZMod p) ^ e = 1 ↔ pm a p f e = 1) := by
    intro e he
    rw [pm_eq a p f e (hlt e he)]
    have h1p : (1 : ZMod p) = ((1 : ℕ) : ZMod p) := by simp
    rw [h1p, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
    rw [Nat.mod_eq_of_lt hp1]
  apply lucas_primality p (a : ZMod p)
  · exact (key (p - 1) le_rfl).mpr h1
  · intro q hq hdvd
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hfs r hr)).mp hqr
    subst hqeq
    have := h2 q hr
    intro hcon
    exact this ((key ((p - 1) / q) (Nat.div_le_self _ _)).mp hcon)

theorem all_nil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by
  intro q hq
  simp at hq

theorem all_cons {x : ℕ} {l : List ℕ} (hx : x.Prime) (hl : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ x :: l, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with h | h
  · rw [h]
    exact hx
  · exact hl q h


theorem pr_23 : Nat.Prime 23 := by norm_num
theorem pr_307 : Nat.Prime 307 := by norm_num
theorem pr_67 : Nat.Prime 67 := by norm_num
theorem pr_50021 : Nat.Prime 50021 := by norm_num
theorem pr_2 : Nat.Prime 2 := Nat.prime_two
theorem pr_11 : Nat.Prime 11 := by norm_num
theorem pr_9091 : Nat.Prime 9091 := by norm_num
theorem pr_200003 : Nat.Prime 200003 :=
  cert 200003 2 19 [2, 11, 9091] (all_cons pr_2 (all_cons pr_11 (all_cons pr_9091 all_nil))) (by decide +kernel)
theorem pr_3 : Nat.Prime 3 := by norm_num
theorem pr_157 : Nat.Prime 157 := by norm_num
theorem pr_2477 : Nat.Prime 2477 := by norm_num
theorem pr_7000003 : Nat.Prime 7000003 :=
  cert 7000003 2 24 [2, 3, 3, 157, 2477] (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_157 (all_cons pr_2477 all_nil))))) (by decide +kernel)
theorem pr_431 : Nat.Prime 431 := by norm_num
theorem pr_30011 : Nat.Prime 30011 := by norm_num
theorem pr_97 : Nat.Prime 97 := by norm_num
theorem pr_64433 : Nat.Prime 64433 := by norm_num
theorem pr_200000033 : Nat.Prime 200000033 :=
  cert 200000033 3 29 [2, 2, 2, 2, 2, 97, 64433] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_97 (all_cons pr_64433 all_nil))))))) (by decide +kernel)
theorem pr_5 : Nat.Prime 5 := by norm_num
theorem pr_550000001 : Nat.Prime 550000001 :=
  cert 550000001 7 31 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 11] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_11 all_nil)))))))))))))))) (by decide +kernel)
theorem pr_11000000021 : Nat.Prime 11000000021 :=
  cert 11000000021 2 35 [2, 2, 5, 550000001] (all_cons pr_2 (all_cons pr_2 (all_cons pr_5 (all_cons pr_550000001 all_nil)))) (by decide +kernel)
theorem pr_27337 : Nat.Prime 27337 := by norm_num
theorem pr_1312177 : Nat.Prime 1312177 :=
  cert 1312177 5 22 [2, 2, 2, 2, 3, 27337] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_27337 all_nil)))))) (by decide +kernel)
theorem pr_503875969 : Nat.Prime 503875969 :=
  cert 503875969 23 30 [2, 2, 2, 2, 2, 2, 2, 3, 1312177] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_1312177 all_nil))))))))) (by decide +kernel)
theorem pr_43 : Nat.Prime 43 := by norm_num
theorem pr_1300000000021 : Nat.Prime 1300000000021 :=
  cert 1300000000021 13 42 [2, 2, 3, 5, 43, 503875969] (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_43 (all_cons pr_503875969 all_nil)))))) (by decide +kernel)
theorem pr_73 : Nat.Prime 73 := by norm_num
theorem pr_137 : Nat.Prime 137 := by norm_num
theorem pr_101 : Nat.Prime 101 := by norm_num
theorem pr_99990001 : Nat.Prime 99990001 :=
  cert 99990001 13 28 [2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 11, 101] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_11 (all_cons pr_101 all_nil)))))))))))) (by decide +kernel)
theorem pr_2000000000003 : Nat.Prime 2000000000003 :=
  cert 2000000000003 2 42 [2, 73, 137, 99990001] (all_cons pr_2 (all_cons pr_73 (all_cons pr_137 (all_cons pr_99990001 all_nil)))) (by decide +kernel)
theorem pr_7 : Nat.Prime 7 := by norm_num
theorem pr_19 : Nat.Prime 19 := by norm_num
theorem pr_19813 : Nat.Prime 19813 := by norm_num
theorem pr_6023153 : Nat.Prime 6023153 :=
  cert 6023153 3 24 [2, 2, 2, 2, 19, 19813] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_19 (all_cons pr_19813 all_nil)))))) (by decide +kernel)
theorem pr_59 : Nat.Prime 59 := by norm_num
theorem pr_44776119403 : Nat.Prime 44776119403 :=
  cert 44776119403 5 37 [2, 3, 3, 7, 59, 6023153] (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_7 (all_cons pr_59 (all_cons pr_6023153 all_nil)))))) (by decide +kernel)
theorem pr_30000000000011 : Nat.Prime 30000000000011 :=
  cert 30000000000011 10 46 [2, 5, 67, 44776119403] (all_cons pr_2 (all_cons pr_5 (all_cons pr_67 (all_cons pr_44776119403 all_nil)))) (by decide +kernel)
theorem pr_6329 : Nat.Prime 6329 := by norm_num
theorem pr_4129 : Nat.Prime 4129 := by norm_num
theorem pr_115613 : Nat.Prime 115613 :=
  cert 115613 2 18 [2, 2, 7, 4129] (all_cons pr_2 (all_cons pr_2 (all_cons pr_7 (all_cons pr_4129 all_nil)))) (by decide +kernel)
theorem pr_17 : Nat.Prime 17 := by norm_num
theorem pr_26633 : Nat.Prime 26633 := by norm_num
theorem pr_46181623 : Nat.Prime 46181623 :=
  cert 46181623 3 27 [2, 3, 17, 17, 26633] (all_cons pr_2 (all_cons pr_3 (all_cons pr_17 (all_cons pr_17 (all_cons pr_26633 all_nil))))) (by decide +kernel)
theorem pr_10678391959799 : Nat.Prime 10678391959799 :=
  cert 10678391959799 7 45 [2, 115613, 46181623] (all_cons pr_2 (all_cons pr_115613 (all_cons pr_46181623 all_nil))) (by decide +kernel)
theorem pr_199 : Nat.Prime 199 := by norm_num
theorem pr_17000000000000009 : Nat.Prime 17000000000000009 :=
  cert 17000000000000009 3 55 [2, 2, 2, 199, 10678391959799] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_199 (all_cons pr_10678391959799 all_nil))))) (by decide +kernel)
theorem pr_353 : Nat.Prime 353 := by norm_num
theorem pr_641 : Nat.Prime 641 := by norm_num
theorem pr_449 : Nat.Prime 449 := by norm_num
theorem pr_1409 : Nat.Prime 1409 := by norm_num
theorem pr_69857 : Nat.Prime 69857 := by norm_num
theorem pr_20000000000000003 : Nat.Prime 20000000000000003 :=
  cert 20000000000000003 2 56 [2, 353, 449, 641, 1409, 69857] (all_cons pr_2 (all_cons pr_353 (all_cons pr_449 (all_cons pr_641 (all_cons pr_1409 (all_cons pr_69857 all_nil)))))) (by decide +kernel)
theorem pr_293 : Nat.Prime 293 := by norm_num
theorem pr_1201 : Nat.Prime 1201 := by norm_num
theorem pr_4931 : Nat.Prime 4931 := by norm_num
theorem pr_109 : Nat.Prime 109 := by norm_num
theorem pr_7524707 : Nat.Prime 7524707 :=
  cert 7524707 2 24 [2, 7, 109, 4931] (all_cons pr_2 (all_cons pr_7 (all_cons pr_109 (all_cons pr_4931 all_nil)))) (by decide +kernel)
theorem pr_151 : Nat.Prime 151 := by norm_num
theorem pr_6817384543 : Nat.Prime 6817384543 :=
  cert 6817384543 3 34 [2, 3, 151, 7524707] (all_cons pr_2 (all_cons pr_3 (all_cons pr_151 (all_cons pr_7524707 all_nil)))) (by decide +kernel)
theorem pr_1900000000000000009 : Nat.Prime 1900000000000000009 :=
  cert 1900000000000000009 7 62 [2, 2, 2, 3, 3, 11, 293, 1201, 6817384543] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_11 (all_cons pr_293 (all_cons pr_1201 (all_cons pr_6817384543 all_nil))))))))) (by decide +kernel)
theorem pr_66666667 : Nat.Prime 66666667 :=
  cert 66666667 3 27 [2, 3, 11, 73, 101, 137] (all_cons pr_2 (all_cons pr_3 (all_cons pr_11 (all_cons pr_73 (all_cons pr_101 (all_cons pr_137 all_nil)))))) (by decide +kernel)
theorem pr_2000000011 : Nat.Prime 2000000011 :=
  cert 2000000011 2 32 [2, 3, 5, 66666667] (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_66666667 all_nil)))) (by decide +kernel)
theorem pr_661 : Nat.Prime 661 := by norm_num
theorem pr_177676801 : Nat.Prime 177676801 :=
  cert 177676801 23 29 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 661] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_5 (all_cons pr_7 (all_cons pr_661 all_nil)))))))))))))) (by decide +kernel)
theorem pr_49038797077 : Nat.Prime 49038797077 :=
  cert 49038797077 2 37 [2, 2, 3, 23, 177676801] (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_23 (all_cons pr_177676801 all_nil))))) (by decide +kernel)
theorem pr_9337 : Nat.Prime 9337 := by norm_num
theorem pr_13 : Nat.Prime 13 := by norm_num
theorem pr_2184859 : Nat.Prime 2184859 :=
  cert 2184859 2 23 [2, 3, 3, 13, 9337] (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_13 (all_cons pr_9337 all_nil))))) (by decide +kernel)
theorem pr_30000000000000000041 : Nat.Prime 30000000000000000041 :=
  cert 30000000000000000041 3 66 [2, 2, 2, 5, 7, 2184859, 49038797077] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_5 (all_cons pr_7 (all_cons pr_2184859 (all_cons pr_49038797077 all_nil))))))) (by decide +kernel)
theorem pr_3301 : Nat.Prime 3301 := by norm_num
theorem pr_158449 : Nat.Prime 158449 :=
  cert 158449 19 19 [2, 2, 2, 2, 3, 3301] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3301 all_nil)))))) (by decide +kernel)
theorem pr_633797 : Nat.Prime 633797 :=
  cert 633797 2 21 [2, 2, 158449] (all_cons pr_2 (all_cons pr_2 (all_cons pr_158449 all_nil))) (by decide +kernel)
theorem pr_37 : Nat.Prime 37 := by norm_num
theorem pr_13788887533 : Nat.Prime 13788887533 :=
  cert 13788887533 5 35 [2, 2, 3, 7, 7, 37, 633797] (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_7 (all_cons pr_7 (all_cons pr_37 (all_cons pr_633797 all_nil))))))) (by decide +kernel)
theorem pr_83 : Nat.Prime 83 := by norm_num
theorem pr_13049 : Nat.Prime 13049 := by norm_num
theorem pr_31 : Nat.Prime 31 := by norm_num
theorem pr_201450463 : Nat.Prime 201450463 :=
  cert 201450463 3 29 [2, 3, 31, 83, 13049] (all_cons pr_2 (all_cons pr_3 (all_cons pr_31 (all_cons pr_83 (all_cons pr_13049 all_nil))))) (by decide +kernel)
theorem pr_200000000000000000089 : Nat.Prime 200000000000000000089 :=
  cert 200000000000000000089 34 69 [2, 2, 2, 3, 3, 201450463, 13788887533] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_201450463 (all_cons pr_13788887533 all_nil))))))) (by decide +kernel)
theorem pr_72073 : Nat.Prime 72073 := by norm_num
theorem pr_257 : Nat.Prime 257 := by norm_num
theorem pr_419 : Nat.Prime 419 := by norm_num
theorem pr_827 : Nat.Prime 827 := by norm_num
theorem pr_379 : Nat.Prime 379 := by norm_num
theorem pr_7087795205191 : Nat.Prime 7087795205191 :=
  cert 7087795205191 7 44 [2, 3, 5, 7, 257, 379, 419, 827] (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_7 (all_cons pr_257 (all_cons pr_379 (all_cons pr_419 (all_cons pr_827 all_nil)))))))) (by decide +kernel)
theorem pr_85053542462293 : Nat.Prime 85053542462293 :=
  cert 85053542462293 5 48 [2, 2, 3, 7087795205191] (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_7087795205191 all_nil)))) (by decide +kernel)
theorem pr_340214169849173 : Nat.Prime 340214169849173 :=
  cert 340214169849173 2 50 [2, 2, 85053542462293] (all_cons pr_2 (all_cons pr_2 (all_cons pr_85053542462293 all_nil))) (by decide +kernel)
theorem pr_23000000000000000000003 : Nat.Prime 23000000000000000000003 :=
  cert 23000000000000000000003 2 76 [2, 7, 67, 72073, 340214169849173] (all_cons pr_2 (all_cons pr_7 (all_cons pr_67 (all_cons pr_72073 (all_cons pr_340214169849173 all_nil))))) (by decide +kernel)
theorem pr_10859 : Nat.Prime 10859 := by norm_num
theorem pr_347489 : Nat.Prime 347489 :=
  cert 347489 3 20 [2, 2, 2, 2, 2, 10859] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_10859 all_nil)))))) (by decide +kernel)
theorem pr_694979 : Nat.Prime 694979 :=
  cert 694979 2 21 [2, 347489] (all_cons pr_2 (all_cons pr_347489 all_nil)) (by decide +kernel)
theorem pr_43088699 : Nat.Prime 43088699 :=
  cert 43088699 2 27 [2, 31, 694979] (all_cons pr_2 (all_cons pr_31 (all_cons pr_694979 all_nil))) (by decide +kernel)
theorem pr_103 : Nat.Prime 103 := by norm_num
theorem pr_107 : Nat.Prime 107 := by norm_num
theorem pr_131 : Nat.Prime 131 := by norm_num
theorem pr_3260591 : Nat.Prime 3260591 :=
  cert 3260591 11 23 [2, 5, 19, 131, 131] (all_cons pr_2 (all_cons pr_5 (all_cons pr_19 (all_cons pr_131 (all_cons pr_131 all_nil))))) (by decide +kernel)
theorem pr_790569415043 : Nat.Prime 790569415043 :=
  cert 790569415043 2 41 [2, 11, 103, 107, 3260591] (all_cons pr_2 (all_cons pr_11 (all_cons pr_103 (all_cons pr_107 (all_cons pr_3260591 all_nil))))) (by decide +kernel)
theorem pr_1581138830087 : Nat.Prime 1581138830087 :=
  cert 1581138830087 5 42 [2, 790569415043] (all_cons pr_2 (all_cons pr_790569415043 all_nil)) (by decide +kernel)
theorem pr_41 : Nat.Prime 41 := by norm_num
theorem pr_61 : Nat.Prime 61 := by norm_num
theorem pr_5882353 : Nat.Prime 5882353 :=
  cert 5882353 15 24 [2, 2, 2, 2, 3, 7, 7, 41, 61] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_7 (all_cons pr_7 (all_cons pr_41 (all_cons pr_61 all_nil))))))))) (by decide +kernel)
theorem pr_9999999900000001 : Nat.Prime 9999999900000001 :=
  cert 9999999900000001 7 55 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 11, 73, 101, 137] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_5 (all_cons pr_11 (all_cons pr_73 (all_cons pr_101 (all_cons pr_137 all_nil)))))))))))))))))))))) (by decide +kernel)
theorem pr_2000000000000000000000003 : Nat.Prime 2000000000000000000000003 :=
  cert 2000000000000000000000003 2 82 [2, 17, 5882353, 9999999900000001] (all_cons pr_2 (all_cons pr_17 (all_cons pr_5882353 (all_cons pr_9999999900000001 all_nil)))) (by decide +kernel)
theorem pr_2731 : Nat.Prime 2731 := by norm_num
theorem pr_622669 : Nat.Prime 622669 :=
  cert 622669 2 21 [2, 2, 3, 19, 2731] (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_19 (all_cons pr_2731 all_nil))))) (by decide +kernel)
theorem pr_173 : Nat.Prime 173 := by norm_num
theorem pr_646330423 : Nat.Prime 646330423 :=
  cert 646330423 3 31 [2, 3, 173, 622669] (all_cons pr_2 (all_cons pr_3 (all_cons pr_173 (all_cons pr_622669 all_nil)))) (by decide +kernel)
theorem pr_20000000000021 : Nat.Prime 20000000000021 :=
  cert 20000000000021 2 46 [2, 2, 5, 73, 137, 99990001] (all_cons pr_2 (all_cons pr_2 (all_cons pr_5 (all_cons pr_73 (all_cons pr_137 (all_cons pr_99990001 all_nil)))))) (by decide +kernel)
theorem pr_2423 : Nat.Prime 2423 := by norm_num
theorem pr_1822410991 : Nat.Prime 1822410991 :=
  cert 1822410991 3 32 [2, 3, 3, 5, 61, 137, 2423] (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_5 (all_cons pr_61 (all_cons pr_137 (all_cons pr_2423 all_nil))))))) (by decide +kernel)
theorem pr_193 : Nat.Prime 193 := by norm_num
theorem pr_71 : Nat.Prime 71 := by norm_num
theorem pr_11437 : Nat.Prime 11437 := by norm_num
theorem pr_1039 : Nat.Prime 1039 := by norm_num
theorem pr_277 : Nat.Prime 277 := by norm_num
theorem pr_378880611391237201 : Nat.Prime 378880611391237201 :=
  cert 378880611391237201 17 60 [2, 2, 2, 2, 3, 5, 5, 7, 71, 193, 277, 1039, 11437] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_5 (all_cons pr_7 (all_cons pr_71 (all_cons pr_193 (all_cons pr_277 (all_cons pr_1039 (all_cons pr_11437 all_nil))))))))))))) (by decide +kernel)
theorem pr_29000000000000000000000000023 : Nat.Prime 29000000000000000000000000023 :=
  cert 29000000000000000000000000023 3 96 [2, 3, 7, 1822410991, 378880611391237201] (all_cons pr_2 (all_cons pr_3 (all_cons pr_7 (all_cons pr_1822410991 (all_cons pr_378880611391237201 all_nil))))) (by decide +kernel)
theorem pr_2113511 : Nat.Prime 2113511 :=
  cert 2113511 7 23 [2, 5, 7, 109, 277] (all_cons pr_2 (all_cons pr_5 (all_cons pr_7 (all_cons pr_109 (all_cons pr_277 all_nil))))) (by decide +kernel)
theorem pr_4227023 : Nat.Prime 4227023 :=
  cert 4227023 5 24 [2, 2113511] (all_cons pr_2 (all_cons pr_2113511 all_nil)) (by decide +kernel)
theorem pr_642507497 : Nat.Prime 642507497 :=
  cert 642507497 3 31 [2, 2, 2, 19, 4227023] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_19 (all_cons pr_4227023 all_nil))))) (by decide +kernel)
theorem pr_800281 : Nat.Prime 800281 :=
  cert 800281 21 21 [2, 2, 2, 3, 3, 3, 3, 5, 13, 19] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_5 (all_cons pr_13 (all_cons pr_19 all_nil)))))))))) (by decide +kernel)
theorem pr_593 : Nat.Prime 593 := by norm_num
theorem pr_1823 : Nat.Prime 1823 := by norm_num
theorem pr_45403639 : Nat.Prime 45403639 :=
  cert 45403639 6 27 [2, 3, 7, 593, 1823] (all_cons pr_2 (all_cons pr_3 (all_cons pr_7 (all_cons pr_593 (all_cons pr_1823 all_nil))))) (by decide +kernel)
theorem pr_145342678490237 : Nat.Prime 145342678490237 :=
  cert 145342678490237 2 49 [2, 2, 800281, 45403639] (all_cons pr_2 (all_cons pr_2 (all_cons pr_800281 (all_cons pr_45403639 all_nil)))) (by decide +kernel)
theorem pr_20000000000000000000000000131 : Nat.Prime 20000000000000000000000000131 :=
  cert 20000000000000000000000000131 2 96 [2, 3, 5, 11, 11, 59, 642507497, 145342678490237] (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_11 (all_cons pr_11 (all_cons pr_59 (all_cons pr_642507497 (all_cons pr_145342678490237 all_nil)))))))) (by decide +kernel)
theorem pr_2957 : Nat.Prime 2957 := by norm_num
theorem pr_106453 : Nat.Prime 106453 :=
  cert 106453 6 18 [2, 2, 3, 3, 2957] (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_2957 all_nil))))) (by decide +kernel)
theorem pr_24061 : Nat.Prime 24061 := by norm_num
theorem pr_10245462533 : Nat.Prime 10245462533 :=
  cert 10245462533 2 35 [2, 2, 24061, 106453] (all_cons pr_2 (all_cons pr_2 (all_cons pr_24061 (all_cons pr_106453 all_nil)))) (by decide +kernel)
theorem pr_5381 : Nat.Prime 5381 := by norm_num
theorem pr_739 : Nat.Prime 739 := by norm_num
theorem pr_79 : Nat.Prime 79 := by norm_num
theorem pr_2547279793 : Nat.Prime 2547279793 :=
  cert 2547279793 5 33 [2, 2, 2, 2, 3, 3, 3, 79, 101, 739] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_79 (all_cons pr_101 (all_cons pr_739 all_nil)))))))))) (by decide +kernel)
theorem pr_234552687831667897 : Nat.Prime 234552687831667897 :=
  cert 234552687831667897 5 59 [2, 2, 2, 3, 23, 31, 5381, 2547279793] (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_23 (all_cons pr_31 (all_cons pr_5381 (all_cons pr_2547279793 all_nil)))))))) (by decide +kernel)
theorem pr_3100000000000000000000000000291 : Nat.Prime 3100000000000000000000000000291 :=
  cert 3100000000000000000000000000291 3 103 [2, 3, 5, 43, 10245462533, 234552687831667897] (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_43 (all_cons pr_10245462533 (all_cons pr_234552687831667897 all_nil)))))) (by decide +kernel)

end OMA.Aux_oeis_a086558_R1_H2

theorem OMA.solution : OMA.R_oeis_a086558_R1.H2 := by
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_23
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_307
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_67
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_50021
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_200003
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_7000003
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_431
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_30011
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_200000033
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_11000000021
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_200003
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_1300000000021
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_2000000000003
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_30000000000011
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_6329
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_17000000000000009
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_20000000000000003
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_1900000000000000009
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_2000000011
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_30000000000000000041
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_200000000000000000089
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_23000000000000000000003
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_43088699
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_1581138830087
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_2000000000000000000000003
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_646330423
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_20000000000021
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_29000000000000000000000000023
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_20000000000000000000000000131
  · exact OMA.Aux_oeis_a086558_R1_H2.pr_3100000000000000000000000000291
