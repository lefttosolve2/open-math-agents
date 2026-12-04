import OMAReductions.R_oeis_a353075_R1

-- Step oeis-a353075.R1.H1: hypothesis H1 of reduction oeis-a353075.R1
-- Credit: @Suaffeng

/-!
The certificate gives a prefix of the greedy sequence and a factorization of
its key at each step. Every smaller positive multiple of a prime factor of
that key occurs in the preceding prefix. This verifies minimality even at
steps where the chosen value is large.
-/
namespace A353075Finite
open OMA.S_oeis_a353075 OMA.R_oeis_a353075_R1

private def key (l : List ℕ) : ℕ :=
  l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)

private def eligible (l : List ℕ) (n : ℕ) : Prop :=
  0 < n ∧ n ∉ l ∧ 1 < Nat.gcd n (key l)

private instance (l : List ℕ) (n : ℕ) : Decidable (eligible l n) := by
  unfold eligible
  infer_instance

private def factorProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: fs => p ^ e * factorProduct fs

private def properPowers (p : ℕ) (b : ZMod p) : List (ℕ × ℕ) → Prop
  | [] => True
  | (q, _) :: fs => (q.Prime ∧ b ^ ((p - 1) / q) ≠ 1) ∧ properPowers p b fs

private theorem proper_of_dvd (p : ℕ) (b : ZMod p) (fs : List (ℕ × ℕ))
    (hf : properPowers p b fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ factorProduct fs) : b ^ ((p - 1) / q) ≠ 1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons f fs ih =>
    obtain ⟨r, e⟩ := f
    change (r.Prime ∧ b ^ ((p - 1) / r) ≠ 1) ∧ properPowers p b fs at hf
    change q ∣ r ^ e * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqr : q = r :=
        (Nat.prime_dvd_prime_iff_eq hq hf.1.1).mp (hq.dvd_of_dvd_pow h)
      simpa only [hqr] using hf.1.2
    · exact ih hf.2 h

private theorem primeFromFactors {p : ℕ} (b : ZMod p) (fs : List (ℕ × ℕ))
    (hprod : factorProduct fs = p - 1) (hbase : b ^ (p - 1) = 1)
    (hfs : properPowers p b fs) : p.Prime := by
  apply lucas_primality p b hbase
  intro q hq hd
  apply proper_of_dvd p b fs hfs q hq
  rwa [hprod]

private def checkedFactors (l : List ℕ) (m : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (p, _) :: fs => p.Prime ∧
      (List.range ((m - 1) / p + 1)).all (fun j => decide (j = 0 ∨ p * j ∈ l)) = true ∧
      checkedFactors l m fs

private theorem already_used (l : List ℕ) (m : ℕ) (fs : List (ℕ × ℕ))
    (hf : checkedFactors l m fs) (q k : ℕ) (hq : q.Prime)
    (hd : q ∣ factorProduct fs) (hdk : q ∣ k) (hk0 : 0 < k) (hkm : k < m) : k ∈ l := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons f fs ih =>
    obtain ⟨p, e⟩ := f
    change p.Prime ∧
      (List.range ((m - 1) / p + 1)).all (fun j => decide (j = 0 ∨ p * j ∈ l)) = true ∧
      checkedFactors l m fs at hf
    change q ∣ p ^ e * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqp : q = p :=
        (Nat.prime_dvd_prime_iff_eq hq hf.1).mp (hq.dvd_of_dvd_pow h)
      subst q
      obtain ⟨j, rfl⟩ := hdk
      have hj : j ≤ (m - 1) / p := by
        apply (Nat.le_div_iff_mul_le hf.1.pos).2
        rw [Nat.mul_comm]
        omega
      have h := List.all_eq_true.mp hf.2.1 j (List.mem_range.mpr (by omega))
      refine (of_decide_eq_true h).resolve_left ?_
      intro hj0
      simp [hj0] at hk0
    · exact ih hf.2.2 h

private theorem next_of_certificate (l : List ℕ) (m : ℕ) (fs : List (ℕ × ℕ))
    (hm : eligible l m) (hp : factorProduct fs = key l) (hf : checkedFactors l m fs) :
    next l = m := by
  unfold next
  apply IsLeast.csInf_eq
  refine ⟨hm, fun k hk => ?_⟩
  change eligible l k at hk
  by_contra! hkm
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd k (key l) ≠ 1 by have := hk.2.2; omega)
  have hdkey : q ∣ factorProduct fs := by rw [hp]; exact hd.trans (Nat.gcd_dvd_right _ _)
  have hdk : q ∣ k := hd.trans (Nat.gcd_dvd_left _ _)
  exact hk.2.1 (already_used l m fs hf q k hq hdkey hdk hk.1 hkm)

private abbrev Step := ℕ × List (ℕ × ℕ)

private def verified : List ℕ → List Step → Prop
  | _, [] => True
  | l, (m, fs) :: rows => eligible l m ∧ factorProduct fs = key l ∧
      checkedFactors l m fs ∧ verified (m :: l) rows

private theorem eval_trace (rows : List Step) (k : ℕ) (l : List ℕ)
    (he : terms k = l) (hv : verified l rows) :
    terms (k + rows.length) = (rows.map Prod.fst).reverse ++ l := by
  induction rows generalizing k l with
  | nil => simpa using he
  | cons row rows ih =>
    obtain ⟨m, fs⟩ := row
    change eligible l m ∧ factorProduct fs = key l ∧
      checkedFactors l m fs ∧ verified (m :: l) rows at hv
    have hs : terms (k + 1) = m :: l := by
      rw [terms_succ, he, next_of_certificate l m fs hv.1 hv.2.1 hv.2.2.1]
    have h := ih (k + 1) (m :: l) hs hv.2.2.2
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using h

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_541 : Nat.Prime 541 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_971 : Nat.Prime 971 := by norm_num
private theorem prime_983 : Nat.Prime 983 := by norm_num
private theorem prime_1009 : Nat.Prime 1009 := by norm_num
private theorem prime_1093 : Nat.Prime 1093 := by norm_num
private theorem prime_1151 : Nat.Prime 1151 := by norm_num
private theorem prime_1193 : Nat.Prime 1193 := by norm_num
private theorem prime_1201 : Nat.Prime 1201 := by norm_num
private theorem prime_1283 : Nat.Prime 1283 := by norm_num
private theorem prime_1301 : Nat.Prime 1301 := by norm_num
private theorem prime_1429 : Nat.Prime 1429 := by norm_num
private theorem prime_2111 : Nat.Prime 2111 := by norm_num
private theorem prime_2251 : Nat.Prime 2251 := by norm_num
private theorem prime_2311 : Nat.Prime 2311 := by norm_num
private theorem prime_2381 : Nat.Prime 2381 := by norm_num
private theorem prime_2521 : Nat.Prime 2521 := by norm_num
private theorem prime_2549 : Nat.Prime 2549 := by norm_num
private theorem prime_3067 : Nat.Prime 3067 := by norm_num
private theorem prime_3187 : Nat.Prime 3187 := by norm_num
private theorem prime_4051 : Nat.Prime 4051 := by norm_num
private theorem prime_4919 : Nat.Prime 4919 := by norm_num
private theorem prime_6311 : Nat.Prime 6311 := by norm_num
private theorem prime_6449 : Nat.Prime 6449 := by norm_num
private theorem prime_7681 : Nat.Prime 7681 := by norm_num
private theorem prime_8101 : Nat.Prime 8101 := by norm_num
private theorem prime_8269 : Nat.Prime 8269 := by norm_num
private theorem prime_9491 : Nat.Prime 9491 := by norm_num

private theorem prime_11351 : Nat.Prime 11351 := by
  refine primeFromFactors (7 : ZMod 11351) [(2, 1), (5, 2), (227, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 11351) ^ 11350 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (7 : ZMod 11351) ^ 5675 ≠ 1
      rw [show (7 : ZMod 11351) ^ 5675 = 11350 by reduce_mod_char]
      decide⟩, ⟨⟨prime_5, by
      change (7 : ZMod 11351) ^ 2270 ≠ 1
      rw [show (7 : ZMod 11351) ^ 2270 = 11156 by reduce_mod_char]
      decide⟩, ⟨⟨prime_227, by
      change (7 : ZMod 11351) ^ 50 ≠ 1
      rw [show (7 : ZMod 11351) ^ 50 = 3542 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩

private theorem prime_12097 : Nat.Prime 12097 := by
  refine primeFromFactors (5 : ZMod 12097) [(2, 6), (3, 3), (7, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 12097) ^ 12096 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (5 : ZMod 12097) ^ 6048 ≠ 1
      rw [show (5 : ZMod 12097) ^ 6048 = 12096 by reduce_mod_char]
      decide⟩, ⟨⟨prime_3, by
      change (5 : ZMod 12097) ^ 4032 ≠ 1
      rw [show (5 : ZMod 12097) ^ 4032 = 190 by reduce_mod_char]
      decide⟩, ⟨⟨prime_7, by
      change (5 : ZMod 12097) ^ 1728 ≠ 1
      rw [show (5 : ZMod 12097) ^ 1728 = 7943 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩

private theorem prime_19687 : Nat.Prime 19687 := by
  refine primeFromFactors (5 : ZMod 19687) [(2, 1), (3, 1), (17, 1), (193, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 19687) ^ 19686 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (5 : ZMod 19687) ^ 9843 ≠ 1
      rw [show (5 : ZMod 19687) ^ 9843 = 19686 by reduce_mod_char]
      decide⟩, ⟨⟨prime_3, by
      change (5 : ZMod 19687) ^ 6562 ≠ 1
      rw [show (5 : ZMod 19687) ^ 6562 = 4982 by reduce_mod_char]
      decide⟩, ⟨⟨prime_17, by
      change (5 : ZMod 19687) ^ 1158 ≠ 1
      rw [show (5 : ZMod 19687) ^ 1158 = 1046 by reduce_mod_char]
      decide⟩, ⟨⟨prime_193, by
      change (5 : ZMod 19687) ^ 102 ≠ 1
      rw [show (5 : ZMod 19687) ^ 102 = 207 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩⟩

private theorem prime_25841 : Nat.Prime 25841 := by
  refine primeFromFactors (3 : ZMod 25841) [(2, 4), (5, 1), (17, 1), (19, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 25841) ^ 25840 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (3 : ZMod 25841) ^ 12920 ≠ 1
      rw [show (3 : ZMod 25841) ^ 12920 = 25840 by reduce_mod_char]
      decide⟩, ⟨⟨prime_5, by
      change (3 : ZMod 25841) ^ 5168 ≠ 1
      rw [show (3 : ZMod 25841) ^ 5168 = 19773 by reduce_mod_char]
      decide⟩, ⟨⟨prime_17, by
      change (3 : ZMod 25841) ^ 1520 ≠ 1
      rw [show (3 : ZMod 25841) ^ 1520 = 20933 by reduce_mod_char]
      decide⟩, ⟨⟨prime_19, by
      change (3 : ZMod 25841) ^ 1360 ≠ 1
      rw [show (3 : ZMod 25841) ^ 1360 = 9662 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩⟩

private theorem prime_39443 : Nat.Prime 39443 := by
  refine primeFromFactors (2 : ZMod 39443) [(2, 1), (13, 1), (37, 1), (41, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 39443) ^ 39442 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (2 : ZMod 39443) ^ 19721 ≠ 1
      rw [show (2 : ZMod 39443) ^ 19721 = 39442 by reduce_mod_char]
      decide⟩, ⟨⟨prime_13, by
      change (2 : ZMod 39443) ^ 3034 ≠ 1
      rw [show (2 : ZMod 39443) ^ 3034 = 7531 by reduce_mod_char]
      decide⟩, ⟨⟨prime_37, by
      change (2 : ZMod 39443) ^ 1066 ≠ 1
      rw [show (2 : ZMod 39443) ^ 1066 = 7374 by reduce_mod_char]
      decide⟩, ⟨⟨prime_41, by
      change (2 : ZMod 39443) ^ 962 ≠ 1
      rw [show (2 : ZMod 39443) ^ 962 = 21102 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩⟩

private theorem prime_42841 : Nat.Prime 42841 := by
  refine primeFromFactors (23 : ZMod 42841) [(2, 3), (3, 2), (5, 1), (7, 1), (17, 1)] (by rfl) ?_ ?_
  · change (23 : ZMod 42841) ^ 42840 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (23 : ZMod 42841) ^ 21420 ≠ 1
      rw [show (23 : ZMod 42841) ^ 21420 = 42840 by reduce_mod_char]
      decide⟩, ⟨⟨prime_3, by
      change (23 : ZMod 42841) ^ 14280 ≠ 1
      rw [show (23 : ZMod 42841) ^ 14280 = 358 by reduce_mod_char]
      decide⟩, ⟨⟨prime_5, by
      change (23 : ZMod 42841) ^ 8568 ≠ 1
      rw [show (23 : ZMod 42841) ^ 8568 = 12640 by reduce_mod_char]
      decide⟩, ⟨⟨prime_7, by
      change (23 : ZMod 42841) ^ 6120 ≠ 1
      rw [show (23 : ZMod 42841) ^ 6120 = 29208 by reduce_mod_char]
      decide⟩, ⟨⟨prime_17, by
      change (23 : ZMod 42841) ^ 2520 ≠ 1
      rw [show (23 : ZMod 42841) ^ 2520 = 12661 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩⟩⟩

private theorem prime_51683 : Nat.Prime 51683 := by
  refine primeFromFactors (2 : ZMod 51683) [(2, 1), (25841, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 51683) ^ 51682 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (2 : ZMod 51683) ^ 25841 ≠ 1
      rw [show (2 : ZMod 51683) ^ 25841 = 51682 by reduce_mod_char]
      decide⟩, ⟨⟨prime_25841, by
      change (2 : ZMod 51683) ^ 2 ≠ 1
      rw [show (2 : ZMod 51683) ^ 2 = 4 by reduce_mod_char]
      decide⟩, True.intro⟩⟩

private theorem prime_76757 : Nat.Prime 76757 := by
  refine primeFromFactors (2 : ZMod 76757) [(2, 2), (31, 1), (619, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 76757) ^ 76756 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (2 : ZMod 76757) ^ 38378 ≠ 1
      rw [show (2 : ZMod 76757) ^ 38378 = 76756 by reduce_mod_char]
      decide⟩, ⟨⟨prime_31, by
      change (2 : ZMod 76757) ^ 2476 ≠ 1
      rw [show (2 : ZMod 76757) ^ 2476 = 27068 by reduce_mod_char]
      decide⟩, ⟨⟨prime_619, by
      change (2 : ZMod 76757) ^ 124 ≠ 1
      rw [show (2 : ZMod 76757) ^ 124 = 56577 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩

private theorem prime_78887 : Nat.Prime 78887 := by
  refine primeFromFactors (5 : ZMod 78887) [(2, 1), (39443, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 78887) ^ 78886 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (5 : ZMod 78887) ^ 39443 ≠ 1
      rw [show (5 : ZMod 78887) ^ 39443 = 78886 by reduce_mod_char]
      decide⟩, ⟨⟨prime_39443, by
      change (5 : ZMod 78887) ^ 2 ≠ 1
      rw [show (5 : ZMod 78887) ^ 2 = 25 by reduce_mod_char]
      decide⟩, True.intro⟩⟩

private theorem prime_128981 : Nat.Prime 128981 := by
  refine primeFromFactors (2 : ZMod 128981) [(2, 2), (5, 1), (6449, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 128981) ^ 128980 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (2 : ZMod 128981) ^ 64490 ≠ 1
      rw [show (2 : ZMod 128981) ^ 64490 = 128980 by reduce_mod_char]
      decide⟩, ⟨⟨prime_5, by
      change (2 : ZMod 128981) ^ 25796 ≠ 1
      rw [show (2 : ZMod 128981) ^ 25796 = 48111 by reduce_mod_char]
      decide⟩, ⟨⟨prime_6449, by
      change (2 : ZMod 128981) ^ 20 ≠ 1
      rw [show (2 : ZMod 128981) ^ 20 = 16728 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩

private theorem prime_404713 : Nat.Prime 404713 := by
  refine primeFromFactors (5 : ZMod 404713) [(2, 3), (3, 2), (7, 1), (11, 1), (73, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 404713) ^ 404712 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (5 : ZMod 404713) ^ 202356 ≠ 1
      rw [show (5 : ZMod 404713) ^ 202356 = 404712 by reduce_mod_char]
      decide⟩, ⟨⟨prime_3, by
      change (5 : ZMod 404713) ^ 134904 ≠ 1
      rw [show (5 : ZMod 404713) ^ 134904 = 92839 by reduce_mod_char]
      decide⟩, ⟨⟨prime_7, by
      change (5 : ZMod 404713) ^ 57816 ≠ 1
      rw [show (5 : ZMod 404713) ^ 57816 = 264813 by reduce_mod_char]
      decide⟩, ⟨⟨prime_11, by
      change (5 : ZMod 404713) ^ 36792 ≠ 1
      rw [show (5 : ZMod 404713) ^ 36792 = 133050 by reduce_mod_char]
      decide⟩, ⟨⟨prime_73, by
      change (5 : ZMod 404713) ^ 5544 ≠ 1
      rw [show (5 : ZMod 404713) ^ 5544 = 21535 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩⟩⟩

private theorem prime_413197 : Nat.Prime 413197 := by
  refine primeFromFactors (5 : ZMod 413197) [(2, 2), (3, 1), (7, 1), (4919, 1)] (by rfl) ?_ ?_
  · change (5 : ZMod 413197) ^ 413196 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (5 : ZMod 413197) ^ 206598 ≠ 1
      rw [show (5 : ZMod 413197) ^ 206598 = 413196 by reduce_mod_char]
      decide⟩, ⟨⟨prime_3, by
      change (5 : ZMod 413197) ^ 137732 ≠ 1
      rw [show (5 : ZMod 413197) ^ 137732 = 200178 by reduce_mod_char]
      decide⟩, ⟨⟨prime_7, by
      change (5 : ZMod 413197) ^ 59028 ≠ 1
      rw [show (5 : ZMod 413197) ^ 59028 = 72411 by reduce_mod_char]
      decide⟩, ⟨⟨prime_4919, by
      change (5 : ZMod 413197) ^ 84 ≠ 1
      rw [show (5 : ZMod 413197) ^ 84 = 405129 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩⟩

private theorem prime_464539 : Nat.Prime 464539 := by
  refine primeFromFactors (3 : ZMod 464539) [(2, 1), (3, 1), (139, 1), (557, 1)] (by rfl) ?_ ?_
  · change (3 : ZMod 464539) ^ 464538 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (3 : ZMod 464539) ^ 232269 ≠ 1
      rw [show (3 : ZMod 464539) ^ 232269 = 464538 by reduce_mod_char]
      decide⟩, ⟨⟨prime_3, by
      change (3 : ZMod 464539) ^ 154846 ≠ 1
      rw [show (3 : ZMod 464539) ^ 154846 = 265619 by reduce_mod_char]
      decide⟩, ⟨⟨prime_139, by
      change (3 : ZMod 464539) ^ 3342 ≠ 1
      rw [show (3 : ZMod 464539) ^ 3342 = 216555 by reduce_mod_char]
      decide⟩, ⟨⟨prime_557, by
      change (3 : ZMod 464539) ^ 834 ≠ 1
      rw [show (3 : ZMod 464539) ^ 834 = 322775 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩⟩

private theorem prime_606721 : Nat.Prime 606721 := by
  refine primeFromFactors (7 : ZMod 606721) [(2, 9), (3, 1), (5, 1), (79, 1)] (by rfl) ?_ ?_
  · change (7 : ZMod 606721) ^ 606720 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (7 : ZMod 606721) ^ 303360 ≠ 1
      rw [show (7 : ZMod 606721) ^ 303360 = 606720 by reduce_mod_char]
      decide⟩, ⟨⟨prime_3, by
      change (7 : ZMod 606721) ^ 202240 ≠ 1
      rw [show (7 : ZMod 606721) ^ 202240 = 28267 by reduce_mod_char]
      decide⟩, ⟨⟨prime_5, by
      change (7 : ZMod 606721) ^ 121344 ≠ 1
      rw [show (7 : ZMod 606721) ^ 121344 = 129660 by reduce_mod_char]
      decide⟩, ⟨⟨prime_79, by
      change (7 : ZMod 606721) ^ 7680 ≠ 1
      rw [show (7 : ZMod 606721) ^ 7680 = 392974 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩⟩

private theorem prime_1652789 : Nat.Prime 1652789 := by
  refine primeFromFactors (2 : ZMod 1652789) [(2, 2), (413197, 1)] (by rfl) ?_ ?_
  · change (2 : ZMod 1652789) ^ 1652788 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (2 : ZMod 1652789) ^ 826394 ≠ 1
      rw [show (2 : ZMod 1652789) ^ 826394 = 1652788 by reduce_mod_char]
      decide⟩, ⟨⟨prime_413197, by
      change (2 : ZMod 1652789) ^ 4 ≠ 1
      rw [show (2 : ZMod 1652789) ^ 4 = 16 by reduce_mod_char]
      decide⟩, True.intro⟩⟩

private theorem prime_1713601 : Nat.Prime 1713601 := by
  refine primeFromFactors (26 : ZMod 1713601) [(2, 6), (3, 2), (5, 2), (7, 1), (17, 1)] (by rfl) ?_ ?_
  · change (26 : ZMod 1713601) ^ 1713600 = 1
    reduce_mod_char
  · exact ⟨⟨prime_2, by
      change (26 : ZMod 1713601) ^ 856800 ≠ 1
      rw [show (26 : ZMod 1713601) ^ 856800 = 1713600 by reduce_mod_char]
      decide⟩, ⟨⟨prime_3, by
      change (26 : ZMod 1713601) ^ 571200 ≠ 1
      rw [show (26 : ZMod 1713601) ^ 571200 = 168978 by reduce_mod_char]
      decide⟩, ⟨⟨prime_5, by
      change (26 : ZMod 1713601) ^ 342720 ≠ 1
      rw [show (26 : ZMod 1713601) ^ 342720 = 1136769 by reduce_mod_char]
      decide⟩, ⟨⟨prime_7, by
      change (26 : ZMod 1713601) ^ 244800 ≠ 1
      rw [show (26 : ZMod 1713601) ^ 244800 = 340189 by reduce_mod_char]
      decide⟩, ⟨⟨prime_17, by
      change (26 : ZMod 1713601) ^ 100800 ≠ 1
      rw [show (26 : ZMod 1713601) ^ 100800 = 1286198 by reduce_mod_char]
      decide⟩, True.intro⟩⟩⟩⟩⟩

private def block0 : List Step := [
    (3, [(3, 1)]), (7, [(7, 1)]),
    (5, [(5, 2)]), (37, [(37, 1)]),
    (14, [(7, 1), (31, 1)]), (541, [(541, 1)]),
    (8101, [(8101, 1)]), (223, [(223, 1), (19687, 1)])]

private theorem block0_checked : verified [
    2, 1] block0 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_7, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_5, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_37, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_7, by decide +kernel, ⟨prime_31, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_541, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_8101, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_223, by decide +kernel, ⟨prime_19687, by decide +kernel, True.intro⟩⟩, ?_⟩
  trivial

private theorem terms8 : terms 8 = [
    223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] :=
  eval_trace block0 0 _ rfl block0_checked

private def block1 : List Step := [
    (23, [(23, 1), (78887, 1)]), (73, [(73, 2)]),
    (13, [(7, 1), (13, 1), (19, 1)]), (1009, [(1009, 1)]),
    (11, [(11, 1), (1283, 1)]), (12097, [(12097, 1)]),
    (46, [(23, 1), (6311, 1)]), (22, [(11, 1), (51683, 1)])]

private theorem block1_checked : verified [
    223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] block1 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_23, by decide +kernel, ⟨prime_78887, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_73, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_7, by decide +kernel, ⟨prime_13, by decide +kernel, ⟨prime_19, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_1009, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_11, by decide +kernel, ⟨prime_1283, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_12097, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_23, by decide +kernel, ⟨prime_6311, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_11, by decide +kernel, ⟨prime_51683, by decide +kernel, True.intro⟩⟩, ?_⟩
  trivial

private theorem terms16 : terms 16 = [
    22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101,
    541, 14, 37, 5, 7, 3, 2, 1] :=
  eval_trace block1 8 _ terms8 block1_checked

private def block2 : List Step := [
    (4, [(2, 2), (7, 1), (37, 1)]), (6, [(2, 1), (53, 1)]),
    (8, [(2, 1), (13, 1)]), (10, [(2, 1), (5, 2)]),
    (12, [(2, 1), (41, 1)]), (16, [(2, 1), (61, 1)]),
    (18, [(2, 2), (7, 2)]), (15, [(2, 1), (5, 1), (29, 1)])]

private theorem block2_checked : verified [
    22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101,
    541, 14, 37, 5, 7, 3, 2, 1] block2 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_7, by decide +kernel, ⟨prime_37, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_53, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_13, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_5, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_41, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_61, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_7, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_5, by decide +kernel, ⟨prime_29, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  trivial

private theorem terms24 : terms 24 = [
    15, 18, 16, 12, 10, 8, 6, 4, 22, 46,
    12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14,
    37, 5, 7, 3, 2, 1] :=
  eval_trace block2 16 _ terms16 block2_checked

private def block3 : List Step := [
    (9, [(3, 1), (7, 1), (13, 1)]), (21, [(3, 1), (47, 1)]),
    (24, [(3, 1), (67, 1)]), (26, [(3, 1), (13, 2)]),
    (20, [(2, 1), (313, 1)]), (28, [(2, 1), (263, 1)]),
    (30, [(2, 3), (71, 1)]), (32, [(2, 1), (421, 1)])]

private theorem block3_checked : verified [
    15, 18, 16, 12, 10, 8, 6, 4, 22, 46,
    12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14,
    37, 5, 7, 3, 2, 1] block3 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_7, by decide +kernel, ⟨prime_13, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_47, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_67, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_13, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_313, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_263, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_71, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_421, by decide +kernel, True.intro⟩⟩, ?_⟩
  trivial

private theorem terms32 : terms 32 = [
    32, 30, 28, 20, 26, 24, 21, 9, 15, 18,
    16, 12, 10, 8, 6, 4, 22, 46, 12097, 11,
    1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5,
    7, 3, 2, 1] :=
  eval_trace block3 24 _ terms24 block3_checked

private def block4 : List Step := [
    (34, [(2, 1), (13, 1), (37, 1)]), (25, [(2, 1), (5, 1), (109, 1)]),
    (859, [(859, 1)]), (35, [(7, 1), (3187, 1)]),
    (17, [(17, 1), (23, 1), (79, 1)]), (613, [(613, 1)]),
    (69, [(23, 1), (479, 1)]), (42841, [(42841, 1)])]

private theorem block4_checked : verified [
    32, 30, 28, 20, 26, 24, 21, 9, 15, 18,
    16, 12, 10, 8, 6, 4, 22, 46, 12097, 11,
    1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5,
    7, 3, 2, 1] block4 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_13, by decide +kernel, ⟨prime_37, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_5, by decide +kernel, ⟨prime_109, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_859, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_7, by decide +kernel, ⟨prime_3187, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_17, by decide +kernel, ⟨prime_23, by decide +kernel, ⟨prime_79, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_613, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_23, by decide +kernel, ⟨prime_479, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_42841, by decide +kernel, True.intro⟩, ?_⟩
  trivial

private theorem terms40 : terms 40 = [
    42841, 69, 613, 17, 35, 859, 25, 34, 32, 30,
    28, 20, 26, 24, 21, 9, 15, 18, 16, 12,
    10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13,
    73, 23, 223, 8101, 541, 14, 37, 5, 7, 3,
    2, 1] :=
  eval_trace block4 32 _ terms32 block4_checked

private def block5 : List Step := [
    (39, [(13, 1), (389, 1), (593, 1)]), (1713601, [(1713601, 1)]),
    (19, [(19, 1), (47, 1), (76757, 1)]), (92, [(23, 1), (157, 1), (9491, 1)]),
    (27, [(3, 1), (607, 1)]), (2549, [(2549, 1)]),
    (38, [(5, 1), (19, 1), (751, 1)]), (43, [(43, 1), (2311, 1)])]

private theorem block5_checked : verified [
    42841, 69, 613, 17, 35, 859, 25, 34, 32, 30,
    28, 20, 26, 24, 21, 9, 15, 18, 16, 12,
    10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13,
    73, 23, 223, 8101, 541, 14, 37, 5, 7, 3,
    2, 1] block5 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_13, by decide +kernel, ⟨prime_389, by decide +kernel, ⟨prime_593, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_1713601, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_19, by decide +kernel, ⟨prime_47, by decide +kernel, ⟨prime_76757, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_23, by decide +kernel, ⟨prime_157, by decide +kernel, ⟨prime_9491, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_607, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2549, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_5, by decide +kernel, ⟨prime_19, by decide +kernel, ⟨prime_751, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_43, by decide +kernel, ⟨prime_2311, by decide +kernel, True.intro⟩⟩, ?_⟩
  trivial

private theorem terms48 : terms 48 = [
    43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69,
    613, 17, 35, 859, 25, 34, 32, 30, 28, 20,
    26, 24, 21, 9, 15, 18, 16, 12, 10, 8,
    6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23,
    223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] :=
  eval_trace block5 40 _ terms40 block5_checked

private def block6 : List Step := [
    (33, [(11, 1), (149, 1)]), (1429, [(1429, 1)]),
    (115, [(23, 1), (2111, 1)]), (44, [(11, 2), (37, 2)]),
    (42, [(7, 1), (733, 1)]), (36, [(2, 1), (5, 2), (37, 1)]),
    (40, [(2, 1), (3, 1), (11, 1), (23, 1)]), (48, [(2, 2), (19, 2)])]

private theorem block6_checked : verified [
    43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69,
    613, 17, 35, 859, 25, 34, 32, 30, 28, 20,
    26, 24, 21, 9, 15, 18, 16, 12, 10, 8,
    6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23,
    223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] block6 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_11, by decide +kernel, ⟨prime_149, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_1429, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_23, by decide +kernel, ⟨prime_2111, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_11, by decide +kernel, ⟨prime_37, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_7, by decide +kernel, ⟨prime_733, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_5, by decide +kernel, ⟨prime_37, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_3, by decide +kernel, ⟨prime_11, by decide +kernel, ⟨prime_23, by decide +kernel, True.intro⟩⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_19, by decide +kernel, True.intro⟩⟩, ?_⟩
  trivial

private theorem terms56 : terms 56 = [
    48, 40, 36, 42, 44, 115, 1429, 33, 43, 38,
    2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17,
    35, 859, 25, 34, 32, 30, 28, 20, 26, 24,
    21, 9, 15, 18, 16, 12, 10, 8, 6, 4,
    22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101,
    541, 14, 37, 5, 7, 3, 2, 1] :=
  eval_trace block6 48 _ terms48 block6_checked

private def block7 : List Step := [
    (50, [(2, 3), (241, 1)]), (52, [(2, 1), (1201, 1)]),
    (54, [(2, 1), (1301, 1)]), (45, [(2, 1), (5, 1), (281, 1)]),
    (51, [(3, 2), (271, 1)]), (57, [(3, 1), (13, 1), (59, 1)]),
    (60, [(3, 1), (971, 1)]), (49, [(3, 1), (7, 1), (163, 1)])]

private theorem block7_checked : verified [
    48, 40, 36, 42, 44, 115, 1429, 33, 43, 38,
    2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17,
    35, 859, 25, 34, 32, 30, 28, 20, 26, 24,
    21, 9, 15, 18, 16, 12, 10, 8, 6, 4,
    22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101,
    541, 14, 37, 5, 7, 3, 2, 1] block7 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_241, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_1201, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_1301, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_5, by decide +kernel, ⟨prime_281, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_271, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_13, by decide +kernel, ⟨prime_59, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_971, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_7, by decide +kernel, ⟨prime_163, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  trivial

private theorem terms64 : terms 64 = [
    49, 60, 57, 51, 45, 54, 52, 50, 48, 40,
    36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27,
    92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859,
    25, 34, 32, 30, 28, 20, 26, 24, 21, 9,
    15, 18, 16, 12, 10, 8, 6, 4, 22, 46,
    12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14,
    37, 5, 7, 3, 2, 1] :=
  eval_trace block7 56 _ terms56 block7_checked

private def block8 : List Step := [
    (65, [(13, 1), (227, 1)]), (55, [(3, 1), (11, 1), (97, 1)]),
    (63, [(3, 1), (5, 1), (239, 1)]), (138, [(23, 1), (151, 1)]),
    (66, [(3, 1), (37, 1), (79, 1)]), (56, [(2, 2), (3, 3), (5, 1), (17, 1)]),
    (58, [(2, 1), (17, 1), (109, 1)]), (62, [(2, 1), (5, 3), (13, 1)])]

private theorem block8_checked : verified [
    49, 60, 57, 51, 45, 54, 52, 50, 48, 40,
    36, 42, 44, 115, 1429, 33, 43, 38, 2549, 27,
    92, 19, 1713601, 39, 42841, 69, 613, 17, 35, 859,
    25, 34, 32, 30, 28, 20, 26, 24, 21, 9,
    15, 18, 16, 12, 10, 8, 6, 4, 22, 46,
    12097, 11, 1009, 13, 73, 23, 223, 8101, 541, 14,
    37, 5, 7, 3, 2, 1] block8 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_13, by decide +kernel, ⟨prime_227, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_11, by decide +kernel, ⟨prime_97, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_5, by decide +kernel, ⟨prime_239, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_23, by decide +kernel, ⟨prime_151, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_37, by decide +kernel, ⟨prime_79, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_3, by decide +kernel, ⟨prime_5, by decide +kernel, ⟨prime_17, by decide +kernel, True.intro⟩⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_17, by decide +kernel, ⟨prime_109, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_5, by decide +kernel, ⟨prime_13, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  trivial

private theorem terms72 : terms 72 = [
    62, 58, 56, 66, 138, 63, 55, 65, 49, 60,
    57, 51, 45, 54, 52, 50, 48, 40, 36, 42,
    44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19,
    1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34,
    32, 30, 28, 20, 26, 24, 21, 9, 15, 18,
    16, 12, 10, 8, 6, 4, 22, 46, 12097, 11,
    1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5,
    7, 3, 2, 1] :=
  eval_trace block8 64 _ terms64 block8_checked

private def block9 : List Step := [
    (64, [(2, 4), (3, 2), (5, 2)]), (68, [(2, 1), (5, 1), (397, 1)]),
    (70, [(2, 2), (3, 2), (11, 2)]), (72, [(2, 1), (2381, 1)]),
    (74, [(2, 1), (2521, 1)]), (41, [(2, 1), (5, 1), (13, 1), (41, 1)]),
    (3067, [(3067, 1)]), (131, [(131, 1), (983, 1)])]

private theorem block9_checked : verified [
    62, 58, 56, 66, 138, 63, 55, 65, 49, 60,
    57, 51, 45, 54, 52, 50, 48, 40, 36, 42,
    44, 115, 1429, 33, 43, 38, 2549, 27, 92, 19,
    1713601, 39, 42841, 69, 613, 17, 35, 859, 25, 34,
    32, 30, 28, 20, 26, 24, 21, 9, 15, 18,
    16, 12, 10, 8, 6, 4, 22, 46, 12097, 11,
    1009, 13, 73, 23, 223, 8101, 541, 14, 37, 5,
    7, 3, 2, 1] block9 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_3, by decide +kernel, ⟨prime_5, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_5, by decide +kernel, ⟨prime_397, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_3, by decide +kernel, ⟨prime_11, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_2381, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_2521, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2, by decide +kernel, ⟨prime_5, by decide +kernel, ⟨prime_13, by decide +kernel, ⟨prime_41, by decide +kernel, True.intro⟩⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3067, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_131, by decide +kernel, ⟨prime_983, by decide +kernel, True.intro⟩⟩, ?_⟩
  trivial

private theorem terms80 : terms 80 = [
    131, 3067, 41, 74, 72, 70, 68, 64, 62, 58,
    56, 66, 138, 63, 55, 65, 49, 60, 57, 51,
    45, 54, 52, 50, 48, 40, 36, 42, 44, 115,
    1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39,
    42841, 69, 613, 17, 35, 859, 25, 34, 32, 30,
    28, 20, 26, 24, 21, 9, 15, 18, 16, 12,
    10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13,
    73, 23, 223, 8101, 541, 14, 37, 5, 7, 3,
    2, 1] :=
  eval_trace block9 72 _ terms72 block9_checked

private def block10 : List Step := [
    (404713, [(404713, 1)]), (75, [(5, 1), (23, 1), (464539, 1)]),
    (107, [(107, 1), (263, 1), (1093, 1)]), (77, [(7, 1), (1151, 1)]),
    (8269, [(8269, 1)]), (80, [(5, 1), (128981, 1)]),
    (59, [(59, 1), (11351, 1)]), (88, [(11, 1), (431, 1)])]

private theorem block10_checked : verified [
    131, 3067, 41, 74, 72, 70, 68, 64, 62, 58,
    56, 66, 138, 63, 55, 65, 49, 60, 57, 51,
    45, 54, 52, 50, 48, 40, 36, 42, 44, 115,
    1429, 33, 43, 38, 2549, 27, 92, 19, 1713601, 39,
    42841, 69, 613, 17, 35, 859, 25, 34, 32, 30,
    28, 20, 26, 24, 21, 9, 15, 18, 16, 12,
    10, 8, 6, 4, 22, 46, 12097, 11, 1009, 13,
    73, 23, 223, 8101, 541, 14, 37, 5, 7, 3,
    2, 1] block10 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_404713, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_5, by decide +kernel, ⟨prime_23, by decide +kernel, ⟨prime_464539, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_107, by decide +kernel, ⟨prime_263, by decide +kernel, ⟨prime_1093, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_7, by decide +kernel, ⟨prime_1151, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_8269, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_5, by decide +kernel, ⟨prime_128981, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_59, by decide +kernel, ⟨prime_11351, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_11, by decide +kernel, ⟨prime_431, by decide +kernel, True.intro⟩⟩, ?_⟩
  trivial

private theorem terms88 : terms 88 = [
    88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067,
    41, 74, 72, 70, 68, 64, 62, 58, 56, 66,
    138, 63, 55, 65, 49, 60, 57, 51, 45, 54,
    52, 50, 48, 40, 36, 42, 44, 115, 1429, 33,
    43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69,
    613, 17, 35, 859, 25, 34, 32, 30, 28, 20,
    26, 24, 21, 9, 15, 18, 16, 12, 10, 8,
    6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23,
    223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] :=
  eval_trace block10 80 _ terms80 block10_checked

private def block11 : List Step := [
    (161, [(23, 1), (227, 1)]), (47, [(3, 1), (47, 1), (101, 1)]),
    (7681, [(7681, 1)]), (78, [(7, 1), (13, 1), (4051, 1)]),
    (606721, [(606721, 1)]), (29, [(29, 1), (1652789, 1)]),
    (76, [(11, 1), (19, 1), (73, 1), (1193, 1)]), (2251, [(2251, 1)])]

private theorem block11_checked : verified [
    88, 59, 80, 8269, 77, 107, 75, 404713, 131, 3067,
    41, 74, 72, 70, 68, 64, 62, 58, 56, 66,
    138, 63, 55, 65, 49, 60, 57, 51, 45, 54,
    52, 50, 48, 40, 36, 42, 44, 115, 1429, 33,
    43, 38, 2549, 27, 92, 19, 1713601, 39, 42841, 69,
    613, 17, 35, 859, 25, 34, 32, 30, 28, 20,
    26, 24, 21, 9, 15, 18, 16, 12, 10, 8,
    6, 4, 22, 46, 12097, 11, 1009, 13, 73, 23,
    223, 8101, 541, 14, 37, 5, 7, 3, 2, 1] block11 := by
  refine ⟨by decide +kernel, rfl, ⟨prime_23, by decide +kernel, ⟨prime_227, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_3, by decide +kernel, ⟨prime_47, by decide +kernel, ⟨prime_101, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_7681, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_7, by decide +kernel, ⟨prime_13, by decide +kernel, ⟨prime_4051, by decide +kernel, True.intro⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_606721, by decide +kernel, True.intro⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_29, by decide +kernel, ⟨prime_1652789, by decide +kernel, True.intro⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_11, by decide +kernel, ⟨prime_19, by decide +kernel, ⟨prime_73, by decide +kernel, ⟨prime_1193, by decide +kernel, True.intro⟩⟩⟩⟩, ?_⟩
  refine ⟨by decide +kernel, rfl, ⟨prime_2251, by decide +kernel, True.intro⟩, ?_⟩
  trivial

private theorem terms96 : terms 96 = [
    2251, 76, 29, 606721, 78, 7681, 47, 161, 88, 59,
    80, 8269, 77, 107, 75, 404713, 131, 3067, 41, 74,
    72, 70, 68, 64, 62, 58, 56, 66, 138, 63,
    55, 65, 49, 60, 57, 51, 45, 54, 52, 50,
    48, 40, 36, 42, 44, 115, 1429, 33, 43, 38,
    2549, 27, 92, 19, 1713601, 39, 42841, 69, 613, 17,
    35, 859, 25, 34, 32, 30, 28, 20, 26, 24,
    21, 9, 15, 18, 16, 12, 10, 8, 6, 4,
    22, 46, 12097, 11, 1009, 13, 73, 23, 223, 8101,
    541, 14, 37, 5, 7, 3, 2, 1] :=
  eval_trace block11 88 _ terms88 block11_checked

theorem witnesses : OMA.R_oeis_a353075_R1.H1 := by
  intro m hlo hhi
  interval_cases m
  · exact ⟨1, by decide, (a_eq 1 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨2, by decide, (a_eq 2 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨3, by decide, (a_eq 3 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨19, by decide, (a_eq 19 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨5, by decide, (a_eq 5 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨20, by decide, (a_eq 20 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨4, by decide, (a_eq 4 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨21, by decide, (a_eq 21 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨27, by decide, (a_eq 27 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨22, by decide, (a_eq 22 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨15, by decide, (a_eq 15 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨23, by decide, (a_eq 23 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨13, by decide, (a_eq 13 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨7, by decide, (a_eq 7 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨26, by decide, (a_eq 26 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨24, by decide, (a_eq 24 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨39, by decide, (a_eq 39 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨25, by decide, (a_eq 25 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨45, by decide, (a_eq 45 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨31, by decide, (a_eq 31 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨28, by decide, (a_eq 28 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨18, by decide, (a_eq 18 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨11, by decide, (a_eq 11 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨29, by decide, (a_eq 29 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨36, by decide, (a_eq 36 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨30, by decide, (a_eq 30 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨47, by decide, (a_eq 47 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨32, by decide, (a_eq 32 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨96, by decide, (a_eq 96 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩
  · exact ⟨33, by decide, (a_eq 33 96 (by decide) (by decide)).trans (by rw [terms96] <;> rfl)⟩

end A353075Finite

theorem OMA.solution : OMA.R_oeis_a353075_R1.H1 := A353075Finite.witnesses
