import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
The frontier search adapts PRs #42246, #42256 and #42264. The mandatory
simple prime 5 lemma is from PR #42084. This search starts at the common
support {5, 31, 61} and tests the full odd-exponent branch.
-/

namespace OMA.P_Erdos1052_z3_e5_odd_frontier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen mersenne_bound one_le_fact3 two_le_fact3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

set_option maxHeartbeats 2400000 in
theorem must_five {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    5 ∈ P := by
  classical
  by_contra! h
  let C : Finset ℕ := {11,17,23,47}
  let B := fun p : ℕ => if p = 3 then (1 : ℚ) else if p ∈ C then
    (1+1/(p:ℚ)) * ((4*p:ℚ)/(4*p-2)) else ((p:ℚ)+1)/(p-1)
  have hb {p : ℕ} (hp : p ∈ P) : 1 + 1/(p:ℚ) ≤ B p ∧ B p ≤ ((p:ℚ)+1)/(p-1) := by
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
    simp only [B,if_neg hp3]
    split_ifs with hc
    · simp only [C,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> norm_num
    · exact ⟨one_add_le_B (hP _ hp).1.two_le,le_rfl⟩
  have h4 {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hne : B c ≠ ((c:ℚ)+1)/(c-1)) : (1+1/(c:ℚ))*B p ≤ B c := by
    have hc3 : c ≠ 3 := fun e => h3 (e ▸ hc)
    have hcC : c ∈ C := by by_contra hh; exact hne (by simp [B,hc3,hh])
    have hl : 4*c-1 ≤ p := by
      have hcc := (hP _ hc).1
      have hpp := (hP _ hp).1
      have hp2 := (hP _ hp).2
      have hdbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hcc (hP _ hc).2 hpp hp2 hd
      simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
      have hodd := hpp.eq_two_or_odd.resolve_left hp2
      obtain ⟨k,hk⟩ := hd
      rcases hcC with rfl|rfl|rfl|rfl
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 21 := by omega
        exact (by decide : ¬Nat.Prime 21) (hp' ▸ hpp)
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 33 := by omega
        exact (by decide : ¬Nat.Prime 33) (hp' ▸ hpp)
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 45 := by omega
        exact (by decide : ¬Nat.Prime 45) (hp' ▸ hpp)
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 93 := by omega
        exact (by decide : ¬Nat.Prime 93) (hp' ▸ hpp)
    have ht : 2 ≤ 4*c-1 := by have := (hP _ hc).1.two_le; omega
    have hpB := (hb hp).2.trans (B_anti ht hl)
    apply (mul_le_mul_of_nonneg_left hpB (by positivity)).trans
    simp only [B,if_neg hc3,if_pos hcC]
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
    rcases hcC with rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨L,hL,hleaf,htop⟩ := master_gen hP (prime_dvd_prime_pow Nat.prime_three)
    (by decide) E B (fun p hp => hb hp) (fun p hp c hc hd _ hne => h4 hp hc hd hne)
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hT : T ⊆ P := (Finset.filter_subset _ _).trans hL
  have hw : ∑ q ∈ T, (q+1).factorization 3 ≤ 5 := by
    have hr := budget_kernel3 hP h3 E hT
    have hne : ∏ q ∈ T, (q+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (mul_ne_zero (by positivity) hne),
      Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
      Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply] at hr
    by_contra! hlarge
    apply hr
    change 5 + 1 ≤ (2 ^ m + 1).factorization 3 + ∑ i ∈ T, (i+1).factorization 3
    omega
  let D := fun q : ℕ => if q = 11 then (((8/7)/(41/40)) : ℚ) else if q = 17 then ((12/11)/(41/40)^2) else
    if q = 23 then ((16/15)/(41/40)) else if q = 47 then ((32/31)/(41/40)) else 1
  have D1 (q : ℕ) : 1 ≤ D q := by simp only [D]; split_ifs <;> norm_num
  let W : Finset ℕ := {11,17,23,47}
  have hD : ∏ q ∈ T, D q ≤ (((8/7)/(41/40)))*(((12/11)/(41/40)^2))*(((16/15)/(41/40)))*(((32/31)/(41/40))) := by
    have heq : ∏ q ∈ T, D q = ∏ q ∈ T.filter (fun q => q ∈ W), D q := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro q hq hmiss
      have hx : q ∉ W := fun h => hmiss (Finset.mem_filter.mpr ⟨hq,h⟩)
      simp only [W,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      simp [D,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
    rw [heq]
    have hsub : T.filter (fun q => q ∈ W) ⊆ W := fun q h => (Finset.mem_filter.mp h).2
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := D) hsub
      (fun q _ => (zero_le_one.trans (D1 q))) (fun q _ _ => D1 q)
    apply hle.trans
    norm_num [W,D,Finset.prod_insert]
  have hwt : ∏ q ∈ T, B q ≤ (41/40 : ℚ)^5*((((8/7)/(41/40)))*(((12/11)/(41/40)^2))*(((16/15)/(41/40)))*(((32/31)/(41/40)))) := by
    calc
      _ ≤ ∏ q ∈ T, ((41/40 : ℚ)^((q+1).factorization 3)*D q) := by
        apply Finset.prod_le_prod
        · intro q hq
          exact (show (0:ℚ) ≤ 1+1/(q:ℚ) by positivity).trans (hb (hT hq)).1
        · intro q hq
          have hd := (Finset.mem_filter.mp hq).2
          have hqP := hT hq
          have h1 := one_le_fact3 (by omega : q+1 ≠ 0) hd
          have hw1 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) h1
          by_cases large : 81 ≤ q
          · apply ((hb hqP).2.trans (B_anti (by decide) large)).trans
            exact le_trans (by norm_num : ((81:ℚ)+1)/(81-1) ≤ (41/40)^1*1)
              (mul_le_mul hw1 (D1 q) (by norm_num) (by positivity))
          · have hp := (hP q hqP).1
            have h2 := (hP q hqP).2
            have h5 : q ≠ 5 := fun e => h (e ▸ hqP)
            have hprime (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (d : c ∣ q+1) : c = 3 :=
              Finset.mem_singleton.mp (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 d)
            have hnf5 : ¬5 ∣ q+1 := fun hd => (by decide : 5 ≠ 3) (hprime 5 (by decide) (by decide) hd)
            have hnf7 : ¬7 ∣ q+1 := fun hd => (by decide : 7 ≠ 3) (hprime 7 (by decide) (by decide) hd)
            have hcase : q=11 ∨ q=17 ∨ q=23 ∨ q=47 ∨ q=53 ∨ q=71 := by
              have : q ≤ 80 := by omega
              interval_cases q <;> first | (norm_num at hp; done) | omega
            rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl
            all_goals first
              | (apply le_trans _ (mul_le_mul_of_nonneg_right hw1 (zero_le_one.trans (D1 _))); norm_num [B,C,D]; done)
              | (apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) (two_le_fact3 (by decide) (by decide))) (zero_le_one.trans (D1 _))); norm_num [B,C,D]; done)
      _ = (41/40 : ℚ)^(∑ q ∈ T, (q+1).factorization 3) * ∏ q ∈ T, D q := by
        rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) hw) hD
        (Finset.prod_nonneg (fun q _ => zero_le_one.trans (D1 q))) (by positivity)
  have hmemb {q} (hq : q ∈ M) := hL (Finset.mem_filter.mp hq).1
  have hmer := mersenne_bound B M (fun q hq => (hP q (hmemb hq)).1)
    (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd => by
      have he := hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hd
      have := Finset.mem_singleton.mp he
      subst c
      exact (Finset.mem_filter.mp hq).2 hd))
    (fun q hq => by
      exact ⟨(show (0:ℚ) < 1+1/(q:ℚ) by positivity).trans_le (hb (hmemb hq)).1,(hb (hmemb hq)).2⟩)
    (by norm_num [B,C])
  have hmer' : ∏ q ∈ M, B q ≤ (8388608 / 5803245 : ℚ) := by
    apply hmer.trans
    norm_num [B,C]
  have hs := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) B
  change (∏ q ∈ T, B q)*(∏ q ∈ M, B q) = _ at hs
  rw [← hs] at htop
  have h2m : (1024 : ℚ) ≤ 2^m := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  have hbase : 1+1/(2:ℚ)^m ≤ 1+1/1024 := by gcongr
  have hpos : ∀ q ∈ L, 0 ≤ B q := by
    intro q hq
    exact (show (0:ℚ) ≤ 1+1/(q:ℚ) by positivity).trans (hb (hL hq)).1
  have htm := mul_le_mul hwt hmer' (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1)) (by positivity)
  have ha := mul_le_mul (mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ ((1+3^5:ℕ):ℚ) / (3^5:ℕ)))
    htm (mul_nonneg (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))
      (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))) (by positivity)
  have habs := htop.trans ha
  norm_num at habs


-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- The frontier uses explicit divisors for the composite candidates left
after trial division by the first few odd primes. -/
inductive CompositeWitnessTree where
  | empty
  | node (value divisor : ℕ) (lower upper : CompositeWitnessTree)

def CompositeWitnessTree.certifies (v : ℕ) : CompositeWitnessTree → Bool
  | .empty => false
  | .node value d lo hi =>
    if v = value then decide (1 < d ∧ d < v ∧ d ∣ v)
    else if v < value then certifies v lo
    else certifies v hi

private theorem witness_not_prime {v : ℕ} (hp : v.Prime) (table : CompositeWitnessTree) :
    CompositeWitnessTree.certifies v table = false := by
  induction table with
  | empty => rfl
  | node value d lo hi hlo hhi =>
    by_cases he : v = value
    · have hbad : ¬ (1 < d ∧ d < v ∧ d ∣ v) := by
        rintro ⟨hd1, hdv, hdiv⟩
        rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
      simp only [CompositeWitnessTree.certifies, if_pos he]
      simp [hbad]
    · by_cases hl : v < value
      · simpa [CompositeWitnessTree.certifies, he, hl] using hlo
      · simpa [CompositeWitnessTree.certifies, he, hl] using hhi

private def compositeTree0 : CompositeWitnessTree :=
  (.node 10921 67
    (.node 8083 59
    (.node 3551 53
    (.node 3481 59
    .empty
    .empty)
    .empty)
    (.node 9727 71
    (.node 8383 83
    .empty
    .empty)
    .empty))
    (.node 13303 53
    (.node 12191 73
    (.node 12031 53
    .empty
    .empty)
    .empty)
    (.node 16147 67
    .empty
    .empty)))

private def compositeTree1 : CompositeWitnessTree :=
  (.node 26023 53
    (.node 19303 97
    (.node 17617 79
    (.node 17287 59
    .empty
    .empty)
    .empty)
    (.node 24511 127
    (.node 19321 139
    .empty
    .empty)
    .empty))
    (.node 26857 107
    (.node 26623 79
    (.node 26311 83
    .empty
    .empty)
    .empty)
    (.node 32761 181
    .empty
    .empty)))

private def compositeTree2 : CompositeWitnessTree :=
  (.node 48703 113
    (.node 39547 71
    (.node 38911 167
    (.node 33043 173
    .empty
    .empty)
    .empty)
    (.node 47167 101
    (.node 47071 103
    .empty
    .empty)
    .empty))
    (.node 54463 107
    (.node 51943 127
    (.node 50887 151
    .empty
    .empty)
    .empty)
    (.node 55567 181
    .empty
    .empty)))

private def compositeTree3 : CompositeWitnessTree :=
  (.node 78943 89
    (.node 72511 59
    (.node 64723 59
    (.node 64261 179
    .empty
    .empty)
    .empty)
    (.node 75043 101
    .empty
    .empty))
    (.node 96127 97
    (.node 91451 109
    (.node 88063 83
    .empty
    .empty)
    .empty)
    (.node 98291 227
    .empty
    .empty)))

private def compositeTree4 : CompositeWitnessTree :=
  (.node 105463 263
    (.node 101791 137
    (.node 101767 149
    (.node 100423 233
    .empty
    .empty)
    .empty)
    (.node 104647 227
    (.node 104641 269
    .empty
    .empty)
    .empty))
    (.node 107431 53
    (.node 107017 103
    (.node 105631 73
    .empty
    .empty)
    .empty)
    (.node 108853 199
    .empty
    .empty)))

private def compositeTree5 : CompositeWitnessTree :=
  (.node 129343 211
    (.node 113653 89
    (.node 113401 151
    (.node 109783 311
    .empty
    .empty)
    .empty)
    (.node 123103 257
    (.node 121801 349
    .empty
    .empty)
    .empty))
    (.node 138367 179
    (.node 136141 109
    (.node 132841 71
    .empty
    .empty)
    .empty)
    (.node 140927 53
    .empty
    .empty)))

private def compositeTree6 : CompositeWitnessTree :=
  (.node 152587 53
    (.node 150361 53
    (.node 146431 127
    (.node 146371 197
    .empty
    .empty)
    .empty)
    (.node 151891 193
    (.node 150817 67
    .empty
    .empty)
    .empty))
    (.node 154177 53
    (.node 152731 163
    (.node 152687 179
    .empty
    .empty)
    .empty)
    (.node 155647 317
    .empty
    .empty)))

private def compositeTree7 : CompositeWitnessTree :=
  (.node 186943 71
    (.node 180223 229
    (.node 163201 293
    (.node 158203 281
    .empty
    .empty)
    .empty)
    (.node 182557 311
    .empty
    .empty))
    (.node 195583 131
    (.node 195067 97
    (.node 194563 53
    .empty
    .empty)
    .empty)
    (.node 195847 151
    .empty
    .empty)))

private def compositeTree8 : CompositeWitnessTree :=
  (.node 225551 283
    (.node 209113 79
    (.node 205567 199
    (.node 196607 421
    .empty
    .empty)
    .empty)
    (.node 215071 449
    (.node 214327 79
    .empty
    .empty)
    .empty))
    (.node 242917 421
    (.node 227327 59
    (.node 227287 167
    .empty
    .empty)
    .empty)
    (.node 264191 61
    .empty
    .empty)))

private def compositeTree9 : CompositeWitnessTree :=
  (.node 304783 67
    (.node 292651 311
    (.node 286207 503
    (.node 276547 97
    .empty
    .empty)
    .empty)
    (.node 296671 241
    (.node 292687 487
    .empty
    .empty)
    .empty))
    (.node 305467 251
    (.node 305317 211
    (.node 304921 73
    .empty
    .empty)
    .empty)
    (.node 308863 73
    .empty
    .empty)))

private def compositeTree10 : CompositeWitnessTree :=
  (.node 350611 67
    (.node 315901 103
    (.node 315871 73
    (.node 312877 59
    .empty
    .empty)
    .empty)
    (.node 334003 569
    (.node 320197 97
    .empty
    .empty)
    .empty))
    (.node 380467 101
    (.node 380143 97
    (.node 360403 383
    .empty
    .empty)
    .empty)
    (.node 383881 103
    .empty
    .empty)))

private def compositeTree11 : CompositeWitnessTree :=
  (.node 415033 181
    (.node 401767 383
    (.node 392191 173
    (.node 391927 349
    .empty
    .empty)
    .empty)
    (.node 407467 277
    .empty
    .empty))
    (.node 424321 211
    (.node 418567 89
    (.node 417607 179
    .empty
    .empty)
    .empty)
    (.node 427543 229
    .empty
    .empty)))

private def compositeTree12 : CompositeWitnessTree :=
  (.node 516601 359
    (.node 451091 317
    (.node 450733 167
    (.node 437911 149
    .empty
    .empty)
    .empty)
    (.node 492493 587
    (.node 454591 83
    .empty
    .empty)
    .empty))
    (.node 526333 107
    (.node 525271 61
    (.node 520441 653
    .empty
    .empty)
    .empty)
    (.node 526663 283
    .empty
    .empty)))

private def compositeTree13 : CompositeWitnessTree :=
  (.node 610663 313
    (.node 566221 137
    (.node 560011 103
    (.node 544573 227
    .empty
    .empty)
    .empty)
    (.node 585631 271
    (.node 580897 151
    .empty
    .empty)
    .empty))
    (.node 611563 283
    (.node 610927 179
    (.node 610751 149
    .empty
    .empty)
    .empty)
    (.node 616711 149
    .empty
    .empty)))

private def compositeTree14 : CompositeWitnessTree :=
  (.node 651787 269
    (.node 632767 53
    (.node 627883 131
    (.node 627863 139
    .empty
    .empty)
    .empty)
    (.node 636583 53
    (.node 632783 191
    .empty
    .empty)
    .empty))
    (.node 731701 409
    (.node 730231 61
    (.node 652807 107
    .empty
    .empty)
    .empty)
    (.node 731707 67
    .empty
    .empty)))

private def compositeTree15 : CompositeWitnessTree :=
  (.node 822271 89
    (.node 808141 229
    (.node 760663 107
    (.node 757573 131
    .empty
    .empty)
    .empty)
    (.node 814441 71
    .empty
    .empty))
    (.node 836167 71
    (.node 835231 523
    (.node 826261 79
    .empty
    .empty)
    .empty)
    (.node 845023 83
    .empty
    .empty)))

private def compositeTree16 : CompositeWitnessTree :=
  (.node 196093 157
    (.node 98303 197
    (.node 33017 137
    (.node 16543 71
    compositeTree0
    compositeTree1)
    (.node 56387 113
    compositeTree2
    compositeTree3))
    (.node 141727 239
    (.node 109477 83
    compositeTree4
    compositeTree5)
    (.node 158173 61
    compositeTree6
    compositeTree7)))
    (.node 433933 293
    (.node 309151 173
    (.node 264703 151
    compositeTree8
    compositeTree9)
    (.node 389821 457
    compositeTree10
    compositeTree11))
    (.node 617821 53
    (.node 544567 131
    compositeTree12
    compositeTree13)
    (.node 744241 751
    compositeTree14
    compositeTree15))))

private def compositeTree17 : CompositeWitnessTree :=
  (.node 902107 419
    (.node 860191 787
    (.node 859063 61
    (.node 850327 199
    .empty
    .empty)
    .empty)
    (.node 869047 379
    (.node 868981 181
    .empty
    .empty)
    .empty))
    (.node 909163 181
    (.node 907261 149
    (.node 907201 53
    .empty
    .empty)
    .empty)
    (.node 971623 401
    .empty
    .empty)))

private def compositeTree18 : CompositeWitnessTree :=
  (.node 1048511 487
    (.node 975607 311
    (.node 975487 127
    (.node 971743 881
    .empty
    .empty)
    .empty)
    (.node 1035583 137
    (.node 999121 191
    .empty
    .empty)
    .empty))
    (.node 1056767 53
    (.node 1056751 563
    (.node 1052383 59
    .empty
    .empty)
    .empty)
    (.node 1105471 151
    .empty
    .empty)))

private def compositeTree19 : CompositeWitnessTree :=
  (.node 1171327 59
    (.node 1127551 71
    (.node 1123753 199
    (.node 1106431 241
    .empty
    .empty)
    .empty)
    (.node 1160191 569
    (.node 1133617 53
    .empty
    .empty)
    .empty))
    (.node 1195903 331
    (.node 1194217 167
    (.node 1186687 523
    .empty
    .empty)
    .empty)
    (.node 1202911 211
    .empty
    .empty)))

private def compositeTree20 : CompositeWitnessTree :=
  (.node 1236607 71
    (.node 1221887 683
    (.node 1221343 67
    (.node 1221271 71
    .empty
    .empty)
    .empty)
    (.node 1223503 83
    .empty
    .empty))
    (.node 1253743 89
    (.node 1252981 163
    (.node 1243063 89
    .empty
    .empty)
    .empty)
    (.node 1265567 61
    .empty
    .empty)))

private def compositeTree21 : CompositeWitnessTree :=
  (.node 1509103 347
    (.node 1398013 173
    (.node 1336147 1013
    (.node 1310983 181
    .empty
    .empty)
    .empty)
    (.node 1501183 1103
    (.node 1491487 67
    .empty
    .empty)
    .empty))
    (.node 1559287 113
    (.node 1540093 271
    (.node 1539907 167
    .empty
    .empty)
    .empty)
    (.node 1566973 373
    .empty
    .empty)))

private def compositeTree22 : CompositeWitnessTree :=
  (.node 1703623 509
    (.node 1674367 547
    (.node 1628287 211
    (.node 1572863 71
    .empty
    .empty)
    .empty)
    (.node 1700701 89
    (.node 1690111 701
    .empty
    .empty)
    .empty))
    (.node 1800031 59
    (.node 1738111 317
    (.node 1710481 113
    .empty
    .empty)
    .empty)
    (.node 1804111 311
    .empty
    .empty)))

private def compositeTree23 : CompositeWitnessTree :=
  (.node 1818493 151
    (.node 1809151 71
    (.node 1804367 241
    (.node 1804343 1109
    .empty
    .empty)
    .empty)
    (.node 1818463 167
    (.node 1818301 541
    .empty
    .empty)
    .empty))
    (.node 1948831 257
    (.node 1928263 97
    (.node 1924717 293
    .empty
    .empty)
    .empty)
    (.node 1950847 127
    .empty
    .empty)))

private def compositeTree24 : CompositeWitnessTree :=
  (.node 2017207 797
    (.node 1969951 59
    (.node 1969663 379
    (.node 1965857 353
    .empty
    .empty)
    .empty)
    (.node 1970047 139
    .empty
    .empty))
    (.node 2104831 829
    (.node 2096767 233
    (.node 2080513 71
    .empty
    .empty)
    .empty)
    (.node 2108023 827
    .empty
    .empty)))

private def compositeTree25 : CompositeWitnessTree :=
  (.node 2323771 109
    (.node 2264887 179
    (.node 2240383 881
    (.node 2115583 197
    .empty
    .empty)
    .empty)
    (.node 2289631 839
    (.node 2289241 337
    .empty
    .empty)
    .empty))
    (.node 2443603 59
    (.node 2442751 97
    (.node 2405503 97
    .empty
    .empty)
    .empty)
    (.node 2443711 167
    .empty
    .empty)))

private def compositeTree26 : CompositeWitnessTree :=
  (.node 2607463 577
    (.node 2546023 89
    (.node 2531327 67
    (.node 2531071 89
    .empty
    .empty)
    .empty)
    (.node 2607151 59
    (.node 2549221 883
    .empty
    .empty)
    .empty))
    (.node 2786263 53
    (.node 2647423 467
    (.node 2621623 227
    .empty
    .empty)
    .empty)
    (.node 2883583 743
    .empty
    .empty)))

private def compositeTree27 : CompositeWitnessTree :=
  (.node 3046867 97
    (.node 3006463 59
    (.node 2949607 811
    (.node 2926463 241
    .empty
    .empty)
    .empty)
    (.node 3029693 859
    (.node 3014623 641
    .empty
    .empty)
    .empty))
    (.node 3133693 79
    (.node 3133687 577
    (.node 3121147 937
    .empty
    .empty)
    .empty)
    (.node 3133951 379
    .empty
    .empty)))

private def compositeTree28 : CompositeWitnessTree :=
  (.node 3346423 1733
    (.node 3231133 271
    (.node 3213823 131
    (.node 3145343 61
    .empty
    .empty)
    .empty)
    (.node 3257767 523
    .empty
    .empty))
    (.node 3400853 67
    (.node 3400783 503
    (.node 3348607 709
    .empty
    .empty)
    .empty)
    (.node 3401407 311
    .empty
    .empty)))

private def compositeTree29 : CompositeWitnessTree :=
  (.node 3513343 281
    (.node 3476191 1129
    (.node 3440587 1607
    (.node 3429247 137
    .empty
    .empty)
    .empty)
    (.node 3485893 401
    (.node 3485707 1619
    .empty
    .empty)
    .empty))
    (.node 3628831 131
    (.node 3608831 101
    (.node 3608687 67
    .empty
    .empty)
    .empty)
    (.node 3636433 97
    .empty
    .empty)))

private def compositeTree30 : CompositeWitnessTree :=
  (.node 4039201 139
    (.node 3932177 1733
    (.node 3871561 97
    (.node 3871213 1303
    .empty
    .empty)
    .empty)
    (.node 4034431 367
    (.node 3939967 53
    .empty
    .empty)
    .empty))
    (.node 4194031 79
    (.node 4160773 113
    (.node 4039933 509
    .empty
    .empty)
    .empty)
    (.node 4210903 53
    .empty
    .empty)))

private def compositeTree31 : CompositeWitnessTree :=
  (.node 4403863 443
    (.node 4388863 223
    (.node 4227071 829
    (.node 4227007 1657
    .empty
    .empty)
    .empty)
    (.node 4391143 509
    (.node 4390783 83
    .empty
    .empty)
    .empty))
    (.node 4535287 1091
    (.node 4509247 269
    (.node 4409863 257
    .empty
    .empty)
    .empty)
    (.node 4575223 89
    .empty
    .empty)))

private def compositeTree32 : CompositeWitnessTree :=
  (.node 4847837 307
    (.node 4685311 337
    (.node 4648453 587
    (.node 4640767 2069
    .empty
    .empty)
    .empty)
    (.node 4783543 59
    .empty
    .empty))
    (.node 4885087 73
    (.node 4878751 877
    (.node 4848593 239
    .empty
    .empty)
    .empty)
    (.node 4885471 101
    .empty
    .empty)))

private def compositeTree33 : CompositeWitnessTree :=
  (.node 2113277 73
    (.node 1303583 89
    (.node 1106191 59
    (.node 971647 229
    compositeTree17
    compositeTree18)
    (.node 1207711 53
    compositeTree19
    compositeTree20))
    (.node 1804223 521
    (.node 1572541 89
    compositeTree21
    compositeTree22)
    (.node 1950967 479
    compositeTree23
    compositeTree24)))
    (.node 3413551 797
    (.node 2903981 67
    (.node 2505211 199
    compositeTree25
    compositeTree26)
    (.node 3145213 761
    compositeTree27
    compositeTree28))
    (.node 4226941 83
    (.node 3637247 61
    compositeTree29
    compositeTree30)
    (.node 4640743 983
    compositeTree31
    compositeTree32))))

private def compositeTree34 : CompositeWitnessTree :=
  (.node 4949767 457
    (.node 4903621 167
    (.node 4887403 563
    (.node 4887121 1973
    .empty
    .empty)
    .empty)
    (.node 4946911 151
    (.node 4941823 439
    .empty
    .empty)
    .empty))
    (.node 5062271 167
    (.node 5023103 929
    (.node 4980697 1747
    .empty
    .empty)
    .empty)
    (.node 5062627 1847
    .empty
    .empty)))

private def compositeTree35 : CompositeWitnessTree :=
  (.node 5572381 811
    (.node 5222983 271
    (.node 5220967 103
    (.node 5213743 71
    .empty
    .empty)
    .empty)
    (.node 5335423 79
    (.node 5293471 491
    .empty
    .empty)
    .empty))
    (.node 5852543 751
    (.node 5767123 61
    (.node 5593813 1423
    .empty
    .empty)
    .empty)
    (.node 5853103 2053
    .empty
    .empty)))

private def compositeTree36 : CompositeWitnessTree :=
  (.node 6238207 107
    (.node 6093823 79
    (.node 6059387 89
    (.node 6029311 103
    .empty
    .empty)
    .empty)
    (.node 6237151 313
    (.node 6159631 1607
    .empty
    .empty)
    .empty))
    (.node 6290287 1019
    (.node 6242303 73
    (.node 6241541 829
    .empty
    .empty)
    .empty)
    (.node 6291407 1873
    .empty
    .empty)))

private def compositeTree37 : CompositeWitnessTree :=
  (.node 6760063 191
    (.node 6513151 257
    (.node 6464791 389
    (.node 6463783 353
    .empty
    .empty)
    .empty)
    (.node 6662143 71
    .empty
    .empty))
    (.node 6823087 313
    (.node 6814903 953
    (.node 6801481 1867
    .empty
    .empty)
    .empty)
    (.node 6827773 157
    .empty
    .empty)))

private def compositeTree38 : CompositeWitnessTree :=
  (.node 7216393 1367
    (.node 6950767 61
    (.node 6942973 109
    (.node 6875647 181
    .empty
    .empty)
    .empty)
    (.node 7111231 523
    (.node 6952447 73
    .empty
    .empty)
    .empty))
    (.node 7217647 59
    (.node 7217471 107
    (.node 7216511 71
    .empty
    .empty)
    .empty)
    (.node 7255543 73
    .empty
    .empty)))

private def compositeTree39 : CompositeWitnessTree :=
  (.node 7773151 71
    (.node 7273207 83
    (.node 7257631 2371
    (.node 7256761 641
    .empty
    .empty)
    .empty)
    (.node 7710697 1069
    (.node 7273471 113
    .empty
    .empty)
    .empty))
    (.node 7879903 1307
    (.node 7795327 373
    (.node 7773823 673
    .empty
    .empty)
    .empty)
    (.node 7880701 283
    .empty
    .empty)))

private def compositeTree40 : CompositeWitnessTree :=
  (.node 8452607 173
    (.node 8387551 137
    (.node 8015263 107
    (.node 7960663 227
    .empty
    .empty)
    .empty)
    (.node 8391821 257
    (.node 8387923 683
    .empty
    .empty)
    .empty))
    (.node 8837767 97
    (.node 8782303 1663
    (.node 8781823 1973
    .empty
    .empty)
    .empty)
    (.node 8851327 313
    .empty
    .empty)))

private def compositeTree41 : CompositeWitnessTree :=
  (.node 9156991 647
    (.node 9019391 227
    (.node 9017923 71
    (.node 8948903 101
    .empty
    .empty)
    .empty)
    (.node 9069901 89
    .empty
    .empty))
    (.node 9295261 631
    (.node 9295087 53
    (.node 9213901 163
    .empty
    .empty)
    .empty)
    (.node 9492487 71
    .empty
    .empty)))

private def compositeTree42 : CompositeWitnessTree :=
  (.node 9765127 71
    (.node 9676231 151
    (.node 9604603 179
    (.node 9601453 1279
    .empty
    .empty)
    .empty)
    (.node 9757567 199
    (.node 9697703 653
    .empty
    .empty)
    .empty))
    (.node 9773383 449
    (.node 9773327 79
    (.node 9772031 457
    .empty
    .empty)
    .empty)
    (.node 9773677 53
    .empty
    .empty)))

private def compositeTree43 : CompositeWitnessTree :=
  (.node 10427203 401
    (.node 9894727 181
    (.node 9818623 157
    (.node 9797527 53
    .empty
    .empty)
    .empty)
    (.node 10184407 619
    (.node 9959647 1747
    .empty
    .empty)
    .empty))
    (.node 10725151 1423
    (.node 10444087 97
    (.node 10428073 59
    .empty
    .empty)
    .empty)
    (.node 11532883 479
    .empty
    .empty)))

private def compositeTree44 : CompositeWitnessTree :=
  (.node 11907901 127
    (.node 11707291 1019
    (.node 11705783 113
    (.node 11705087 97
    .empty
    .empty)
    .empty)
    (.node 11800231 73
    (.node 11707327 89
    .empty
    .empty)
    .empty))
    (.node 12025121 113
    (.node 12023653 251
    (.node 11930887 179
    .empty
    .empty)
    .empty)
    (.node 12057151 769
    .empty
    .empty)))

private def compositeTree45 : CompositeWitnessTree :=
  (.node 12481813 557
    (.node 12119801 2551
    (.node 12072097 313
    (.node 12069373 1721
    .empty
    .empty)
    .empty)
    (.node 12187471 83
    .empty
    .empty))
    (.node 12548611 71
    (.node 12534751 113
    (.node 12534733 449
    .empty
    .empty)
    .empty)
    (.node 12581311 61
    .empty
    .empty)))

private def compositeTree46 : CompositeWitnessTree :=
  (.node 13631461 557
    (.node 13328383 653
    (.node 12930271 73
    (.node 12927583 67
    .empty
    .empty)
    .empty)
    (.node 13575607 67
    (.node 13497943 101
    .empty
    .empty)
    .empty))
    (.node 13762351 53
    (.node 13745023 173
    (.node 13716991 151
    .empty
    .empty)
    .empty)
    (.node 13794061 1061
    .empty
    .empty)))

private def compositeTree47 : CompositeWitnessTree :=
  (.node 14297341 71
    (.node 13942633 67
    (.node 13904767 61
    (.node 13903711 359
    .empty
    .empty)
    .empty)
    (.node 14222371 73
    (.node 13943581 229
    .empty
    .empty)
    .empty))
    (.node 14514341 293
    (.node 14511103 97
    (.node 14396203 1447
    .empty
    .empty)
    .empty)
    (.node 14515327 1931
    .empty
    .empty)))

private def compositeTree48 : CompositeWitnessTree :=
  (.node 16156807 2389
    (.node 15759871 541
    (.node 15758521 71
    (.node 15545983 83
    .empty
    .empty)
    .empty)
    (.node 16137727 1889
    (.node 15985951 1249
    .empty
    .empty)
    .empty))
    (.node 16646143 113
    (.node 16202623 337
    (.node 16200823 983
    .empty
    .empty)
    .empty)
    (.node 16775071 1447
    .empty
    .empty)))

private def compositeTree49 : CompositeWitnessTree :=
  (.node 17702647 1553
    (.node 16817167 317
    (.node 16777087 71
    (.node 16776103 191
    .empty
    .empty)
    .empty)
    (.node 16904191 53
    .empty
    .empty))
    (.node 17727487 457
    (.node 17727103 937
    (.node 17702911 127
    .empty
    .empty)
    .empty)
    (.node 17897783 107
    .empty
    .empty)))

private def compositeTree50 : CompositeWitnessTree :=
  (.node 9566503 541
    (.node 6857761 347
    (.node 6028207 59
    (.node 5092201 67
    compositeTree34
    compositeTree35)
    (.node 6428287 97
    compositeTree36
    compositeTree37))
    (.node 7900621 113
    (.node 7256323 229
    compositeTree38
    compositeTree39)
    (.node 8863741 881
    compositeTree40
    compositeTree41)))
    (.node 12927073 109
    (.node 11614403 1571
    (.node 9797503 71
    compositeTree42
    compositeTree43)
    (.node 12069247 1109
    compositeTree44
    compositeTree45))
    (.node 14546173 1523
    (.node 13832383 1451
    compositeTree46
    compositeTree47)
    (.node 16775167 1531
    compositeTree48
    compositeTree49))))

private def compositeTree51 : CompositeWitnessTree :=
  (.node 18732211 3581
    (.node 18037247 97
    (.node 18036973 4241
    (.node 18036223 139
    .empty
    .empty)
    .empty)
    (.node 18722887 1693
    (.node 18590527 157
    .empty
    .empty)
    .empty))
    (.node 19246321 1571
    (.node 19202173 1667
    (.node 18735103 2617
    .empty
    .empty)
    .empty)
    (.node 19246333 1259
    .empty
    .empty)))

private def compositeTree52 : CompositeWitnessTree :=
  (.node 19541887 2357
    (.node 19396963 61
    (.node 19395407 2683
    (.node 19304287 761
    .empty
    .empty)
    .empty)
    (.node 19541503 3203
    (.node 19540351 373
    .empty
    .empty)
    .empty))
    (.node 19546607 3847
    (.node 19546507 1733
    (.node 19544047 79
    .empty
    .empty)
    .empty)
    (.node 19546777 683
    .empty
    .empty)))

private def compositeTree53 : CompositeWitnessTree :=
  (.node 20217853 67
    (.node 20047711 61
    (.node 19799047 181
    (.node 19787623 139
    .empty
    .empty)
    .empty)
    (.node 20091583 1609
    (.node 20090383 113
    .empty
    .empty)
    .empty))
    (.node 20250623 79
    (.node 20248573 107
    (.node 20219977 53
    .empty
    .empty)
    .empty)
    (.node 20368807 79
    .empty
    .empty)))

private def compositeTree54 : CompositeWitnessTree :=
  (.node 21173821 127
    (.node 20888191 4283
    (.node 20883601 557
    (.node 20720443 107
    .empty
    .empty)
    .empty)
    (.node 20890921 73
    .empty
    .empty))
    (.node 21375421 563
    (.node 21369727 2551
    (.node 21173863 163
    .empty
    .empty)
    .empty)
    (.node 21450271 83
    .empty
    .empty)))

private def compositeTree55 : CompositeWitnessTree :=
  (.node 24341503 131
    (.node 23414527 101
    (.node 23068627 149
    (.node 22378183 1013
    .empty
    .empty)
    .empty)
    (.node 24112831 67
    (.node 23414591 239
    .empty
    .empty)
    .empty))
    (.node 24608767 89
    (.node 24568447 79
    (.node 24416383 59
    .empty
    .empty)
    .empty)
    (.node 24948733 941
    .empty
    .empty)))

private def compositeTree56 : CompositeWitnessTree :=
  (.node 25162751 787
    (.node 25161151 2027
    (.node 25160671 2531
    (.node 25069567 1307
    .empty
    .empty)
    .empty)
    (.node 25162727 113
    (.node 25162723 227
    .empty
    .empty)
    .empty))
    (.node 26058751 181
    (.node 25713151 83
    (.node 25165631 233
    .empty
    .empty)
    .empty)
    (.node 26076097 61
    .empty
    .empty)))

private def compositeTree57 : CompositeWitnessTree :=
  (.node 27259543 53
    (.node 27000703 157
    (.node 26968063 643
    (.node 26557477 241
    .empty
    .empty)
    .empty)
    (.node 27211727 1621
    (.node 27152407 353
    .empty
    .empty)
    .empty))
    (.node 27431647 137
    (.node 27262897 59
    (.node 27259621 4007
    .empty
    .empty)
    .empty)
    (.node 27526207 79
    .empty
    .empty)))

private def compositeTree58 : CompositeWitnessTree :=
  (.node 28103743 2111
    (.node 27809791 191
    (.node 27666607 1163
    (.node 27592273 1171
    .empty
    .empty)
    .empty)
    (.node 27885271 257
    .empty
    .empty))
    (.node 28869887 269
    (.node 28867583 3391
    (.node 28444903 59
    .empty
    .empty)
    .empty)
    (.node 28870507 61
    .empty
    .empty)))

private def compositeTree59 : CompositeWitnessTree :=
  (.node 30974623 2887
    (.node 30797791 97
    (.node 29097983 877
    (.node 28946431 1129
    .empty
    .empty)
    .empty)
    (.node 30972511 53
    (.node 30970657 2801
    .empty
    .empty)
    .empty))
    (.node 31215607 349
    (.node 31096831 5087
    (.node 31092223 1307
    .empty
    .empty)
    .empty)
    (.node 31219711 107
    .empty
    .empty)))

private def compositeTree60 : CompositeWitnessTree :=
  (.node 33062023 877
    (.node 31522807 101
    (.node 31519231 467
    (.node 31457423 131
    .empty
    .empty)
    .empty)
    (.node 32269591 103
    (.node 32060983 251
    .empty
    .empty)
    .empty))
    (.node 33546263 3803
    (.node 33304861 127
    (.node 33288223 887
    .empty
    .empty)
    .empty)
    (.node 33550207 761
    .empty
    .empty)))

private def compositeTree61 : CompositeWitnessTree :=
  (.node 33816317 257
    (.node 33677311 191
    (.node 33562883 4567
    (.node 33552383 643
    .empty
    .empty)
    .empty)
    (.node 33812447 5261
    (.node 33810383 109
    .empty
    .empty)
    .empty))
    (.node 35840767 787
    (.node 35450647 953
    (.node 35405311 617
    .empty
    .empty)
    .empty)
    (.node 35955223 2251
    .empty
    .empty)))

private def compositeTree62 : CompositeWitnessTree :=
  (.node 37187377 1823
    (.node 36634111 439
    (.node 36627967 59
    (.node 36627901 3259
    .empty
    .empty)
    .empty)
    (.node 37181047 67
    .empty
    .empty))
    (.node 37969951 257
    (.node 37480447 379
    (.node 37465633 5693
    .empty
    .empty)
    .empty)
    (.node 37971943 173
    .empty
    .empty)))

private def compositeTree63 : CompositeWitnessTree :=
  (.node 38704927 61
    (.node 38492647 61
    (.node 38488063 257
    (.node 38470051 73
    .empty
    .empty)
    .empty)
    (.node 38608567 181
    (.node 38494207 211
    .empty
    .empty)
    .empty))
    (.node 38797237 73
    (.node 38792353 151
    (.node 38705287 1381
    .empty
    .empty)
    .empty)
    (.node 39088121 269
    .empty
    .empty)))

private def compositeTree64 : CompositeWitnessTree :=
  (.node 40414393 193
    (.node 39534883 131
    (.node 39099391 67
    (.node 39094711 593
    .empty
    .empty)
    .empty)
    (.node 40083391 557
    .empty
    .empty))
    (.node 40440247 2633
    (.node 40435711 97
    (.node 40428307 599
    .empty
    .empty)
    .empty)
    (.node 40496297 1913
    .empty
    .empty)))

private def compositeTree65 : CompositeWitnessTree :=
  (.node 41779831 3529
    (.node 40737943 67
    (.node 40501247 2963
    (.node 40500727 59
    .empty
    .empty)
    .empty)
    (.node 41714303 937
    (.node 40787941 101
    .empty
    .empty)
    .empty))
    (.node 42739447 857
    (.node 42405553 61
    (.node 42346963 251
    .empty
    .empty)
    .empty)
    (.node 44736511 2731
    .empty
    .empty)))

private def compositeTree66 : CompositeWitnessTree :=
  (.node 46829567 367
    (.node 46725001 199
    (.node 46360333 4297
    (.node 46131703 1867
    .empty
    .empty)
    .empty)
    (.node 46829183 337
    .empty
    .empty))
    (.node 47825143 2213
    (.node 47641591 113
    (.node 47200927 607
    .empty
    .empty)
    .empty)
    (.node 48103423 71
    .empty
    .empty)))

private def compositeTree67 : CompositeWitnessTree :=
  (.node 28870591 103
    (.node 22075783 2543
    (.node 19549951 53
    (.node 19254127 2099
    compositeTree51
    compositeTree52)
    (.node 20369023 137
    compositeTree53
    compositeTree54))
    (.node 26309887 347
    (.node 25068541 89
    compositeTree55
    compositeTree56)
    (.node 27578833 3571
    compositeTree57
    compositeTree58)))
    (.node 38403613 157
    (.node 33552223 569
    (.node 31457417 409
    compositeTree59
    compositeTree60)
    (.node 36231751 5927
    compositeTree61
    compositeTree62))
    (.node 40500223 239
    (.node 39094567 67
    compositeTree63
    compositeTree64)
    (.node 45088423 1213
    compositeTree65
    compositeTree66))))

private def compositeTree68 : CompositeWitnessTree :=
  (.node 49283071 3659
    (.node 48288391 2069
    (.node 48234127 6451
    (.node 48195841 73
    .empty
    .empty)
    .empty)
    (.node 48472351 173
    (.node 48470423 83
    .empty
    .empty)
    .empty))
    (.node 50139007 53
    (.node 49897213 1499
    (.node 49808383 83
    .empty
    .empty)
    .empty)
    (.node 50143231 233
    .empty
    .empty)))

private def compositeTree69 : CompositeWitnessTree :=
  (.node 50331251 2707
    (.node 50323453 197
    (.node 50323423 4099
    (.node 50321407 2213
    .empty
    .empty)
    .empty)
    (.node 50325503 1201
    (.node 50325427 61
    .empty
    .empty)
    .empty))
    (.node 50331583 1289
    (.node 50331503 53
    (.node 50331263 97
    .empty
    .empty)
    .empty)
    (.node 50331647 6563
    .empty
    .empty)))

private def compositeTree70 : CompositeWitnessTree :=
  (.node 53576671 71
    (.node 53114917 1283
    (.node 52124287 359
    (.node 52114423 53
    .empty
    .empty)
    .empty)
    (.node 53533021 53
    (.node 53514751 61
    .empty
    .empty)
    .empty))
    (.node 53844481 1123
    (.node 53579521 443
    (.node 53576701 3389
    .empty
    .empty)
    .empty)
    (.node 54419251 997
    .empty
    .empty)))

private def compositeTree71 : CompositeWitnessTree :=
  (.node 55179181 1753
    (.node 54547621 1487
    (.node 54423547 59
    (.node 54423293 149
    .empty
    .empty)
    .empty)
    (.node 55157671 4993
    .empty
    .empty))
    (.node 56213503 1867
    (.node 55614847 241
    (.node 55326223 53
    .empty
    .empty)
    .empty)
    (.node 56463853 109
    .empty
    .empty)))

private def compositeTree72 : CompositeWitnessTree :=
  (.node 58062331 829
    (.node 57739007 2671
    (.node 57608723 83
    (.node 56889823 863
    .empty
    .empty)
    .empty)
    (.node 58060927 67
    (.node 57739771 239
    .empty
    .empty)
    .empty))
    (.node 58191871 383
    (.node 58188863 4289
    (.node 58185727 5233
    .empty
    .empty)
    .empty)
    (.node 58195967 197
    .empty
    .empty)))

private def compositeTree73 : CompositeWitnessTree :=
  (.node 62430847 1567
    (.node 62185471 241
    (.node 61704421 1447
    (.node 61595647 233
    .empty
    .empty)
    .empty)
    (.node 62193247 593
    (.node 62187007 109
    .empty
    .empty)
    .empty))
    (.node 62438911 229
    (.node 62434663 179
    (.node 62431231 101
    .empty
    .empty)
    .empty)
    (.node 62920867 3011
    .empty
    .empty)))

private def compositeTree74 : CompositeWitnessTree :=
  (.node 67092527 67
    (.node 66576193 61
    (.node 64638943 3517
    (.node 64550911 113
    .empty
    .empty)
    .empty)
    (.node 67092503 1279
    (.node 66609001 229
    .empty
    .empty)
    .empty))
    (.node 67104727 71
    (.node 67104671 1187
    (.node 67096573 397
    .empty
    .empty)
    .empty)
    (.node 67104761 5939
    .empty
    .empty)))

private def compositeTree75 : CompositeWitnessTree :=
  (.node 67632127 2843
    (.node 67620863 461
    (.node 67125767 5399
    (.node 67125763 73
    .empty
    .empty)
    .empty)
    (.node 67624891 6199
    .empty
    .empty))
    (.node 70796287 53
    (.node 70258303 751
    (.node 70252543 2609
    .empty
    .empty)
    .empty)
    (.node 70803001 887
    .empty
    .empty)))

private def compositeTree76 : CompositeWitnessTree :=
  (.node 72476671 103
    (.node 72148991 307
    (.node 72146323 647
    (.node 71591423 2803
    .empty
    .empty)
    .empty)
    (.node 72476407 139
    (.node 72163327 599
    .empty
    .empty)
    .empty))
    (.node 73610791 73
    (.node 72559231 71
    (.node 72551551 229
    .empty
    .empty)
    .empty)
    (.node 74252287 151
    .empty
    .empty)))

private def compositeTree77 : CompositeWitnessTree :=
  (.node 74960383 3361
    (.node 74841847 83
    (.node 74375263 8263
    (.node 74362111 61
    .empty
    .empty)
    .empty)
    (.node 74850361 137
    (.node 74842111 101
    .empty
    .empty)
    .empty))
    (.node 76545463 4987
    (.node 75943927 439
    (.node 74964991 113
    .empty
    .empty)
    .empty)
    (.node 76545901 97
    .empty
    .empty)))

private def compositeTree78 : CompositeWitnessTree :=
  (.node 77621503 4253
    (.node 77416447 5381
    (.node 77016487 3137
    (.node 76986367 163
    .empty
    .empty)
    .empty)
    (.node 77594623 61
    (.node 77480503 2399
    .empty
    .empty)
    .empty))
    (.node 78181591 3413
    (.node 78176243 8263
    (.node 78061567 317
    .empty
    .empty)
    .empty)
    (.node 78186431 73
    .empty
    .empty)))

private def compositeTree79 : CompositeWitnessTree :=
  (.node 79196191 641
    (.node 79069183 4999
    (.node 78187111 233
    (.node 78186623 59
    .empty
    .empty)
    .empty)
    (.node 79142911 79
    .empty
    .empty))
    (.node 80881663 67
    (.node 80790727 1733
    (.node 79209343 67
    .empty
    .empty)
    .empty)
    (.node 80996351 173
    .empty
    .empty)))

private def compositeTree80 : CompositeWitnessTree :=
  (.node 83428607 643
    (.node 83236561 277
    (.node 82777361 53
    (.node 81475783 919
    .empty
    .empty)
    .empty)
    (.node 83423503 859
    (.node 83247277 79
    .empty
    .empty)
    .empty))
    (.node 85775071 409
    (.node 84693883 167
    (.node 83769877 181
    .empty
    .empty)
    .empty)
    (.node 89146501 1153
    .empty
    .empty)))

private def compositeTree81 : CompositeWitnessTree :=
  (.node 90177277 113
    (.node 89511943 73
    (.node 89462101 211
    (.node 89456767 1033
    .empty
    .empty)
    .empty)
    (.node 90166441 2137
    (.node 89512693 131
    .empty
    .empty)
    .empty))
    (.node 93646831 499
    (.node 92273983 683
    (.node 92263333 149
    .empty
    .empty)
    .empty)
    (.node 93646843 223
    .empty
    .empty)))

private def compositeTree82 : CompositeWitnessTree :=
  (.node 96468991 83
    (.node 94401511 193
    (.node 93658351 9043
    (.node 93657847 2477
    .empty
    .empty)
    .empty)
    (.node 96468247 1789
    (.node 96456847 1013
    .empty
    .empty)
    .empty))
    (.node 96951853 113
    (.node 96950207 311
    (.node 96940847 89
    .empty
    .empty)
    .empty)
    (.node 96958447 67
    .empty
    .empty)))

private def compositeTree83 : CompositeWitnessTree :=
  (.node 100277887 1777
    (.node 98565391 487
    (.node 98553547 167
    (.node 97499071 8629
    .empty
    .empty)
    .empty)
    (.node 100274221 2971
    .empty
    .empty))
    (.node 100650463 4451
    (.node 100640767 67
    (.node 100401151 131
    .empty
    .empty)
    .empty)
    (.node 100650911 5821
    .empty
    .empty)))

private def compositeTree84 : CompositeWitnessTree :=
  (.node 71591231 5527
    (.node 56889487 3671
    (.node 51423871 97
    (.node 50200063 53
    compositeTree68
    compositeTree69)
    (.node 54421903 5879
    compositeTree70
    compositeTree71))
    (.node 64133983 3391
    (.node 61595353 3583
    compositeTree72
    compositeTree73)
    (.node 67121363 631
    compositeTree74
    compositeTree75)))
    (.node 81475231 443
    (.node 76975543 211
    (.node 74257153 4217
    compositeTree76
    compositeTree77)
    (.node 78186607 53
    compositeTree78
    compositeTree79))
    (.node 93649663 197
    (.node 89456701 7951
    compositeTree80
    compositeTree81)
    (.node 97062463 269
    compositeTree82
    compositeTree83))))

private def compositeTree85 : CompositeWitnessTree :=
  (.node 106249063 8237
    (.node 104248831 977
    (.node 103453183 463
    (.node 103434313 223
    .empty
    .empty)
    .empty)
    (.node 106229797 487
    (.node 105237967 449
    .empty
    .empty)
    .empty))
    (.node 108838823 61
    (.node 107065957 1877
    (.node 106594303 1873
    .empty
    .empty)
    .empty)
    (.node 108838843 4673
    .empty
    .empty)))

private def compositeTree86 : CompositeWitnessTree :=
  (.node 112072991 83
    (.node 110010367 389
    (.node 109735201 6829
    (.node 109101127 613
    .empty
    .empty)
    .empty)
    (.node 110592721 283
    (.node 110098063 313
    .empty
    .empty)
    .empty))
    (.node 114220291 1021
    (.node 113779711 53
    (.node 113767903 193
    .empty
    .empty)
    .empty)
    (.node 115177291 3257
    .empty
    .empty)))

private def compositeTree87 : CompositeWitnessTree :=
  (.node 116377727 67
    (.node 116088757 1181
    (.node 115479523 179
    (.node 115477931 107
    .empty
    .empty)
    .empty)
    (.node 116377061 887
    (.node 116124563 113
    .empty
    .empty)
    .empty))
    (.node 123882631 1283
    (.node 122222263 6653
    (.node 116383711 1213
    .empty
    .empty)
    .empty)
    (.node 123890047 89
    .empty
    .empty)))

private def compositeTree88 : CompositeWitnessTree :=
  (.node 124863601 53
    (.node 124847221 577
    (.node 124387327 883
    (.node 123903223 6827
    .empty
    .empty)
    .empty)
    (.node 124861951 4723
    .empty
    .empty))
    (.node 125574373 131
    (.node 124878847 71
    (.node 124878253 73
    .empty
    .empty)
    .empty)
    (.node 125581711 263
    .empty
    .empty)))

private def compositeTree89 : CompositeWitnessTree :=
  (.node 134216671 229
    (.node 133168897 109
    (.node 128244223 3821
    (.node 125837983 6829
    .empty
    .empty)
    .empty)
    (.node 134193151 1381
    (.node 134185003 131
    .empty
    .empty)
    .empty))
    (.node 135238783 6133
    (.node 135233023 1277
    (.node 134709247 2749
    .empty
    .empty)
    .empty)
    (.node 135241723 71
    .empty
    .empty)))

private def compositeTree90 : CompositeWitnessTree :=
  (.node 141592543 293
    (.node 135266303 127
    (.node 135265271 6101
    (.node 135249017 61
    .empty
    .empty)
    .empty)
    (.node 140516863 991
    (.node 140486383 73
    .empty
    .empty)
    .empty))
    (.node 143182463 103
    (.node 141621247 53
    (.node 141606007 3539
    .empty
    .empty)
    .empty)
    (.node 144293887 107
    .empty
    .empty)))

private def compositeTree91 : CompositeWitnessTree :=
  (.node 148503871 269
    (.node 144326647 9403
    (.node 144326563 229
    (.node 144310267 2239
    .empty
    .empty)
    .empty)
    (.node 145111753 1289
    (.node 145092097 6229
    .empty
    .empty)
    .empty))
    (.node 149683081 61
    (.node 148749511 3623
    (.node 148709887 61
    .empty
    .empty)
    .empty)
    (.node 149683711 739
    .empty
    .empty)))

private def compositeTree92 : CompositeWitnessTree :=
  (.node 155163263 4423
    (.node 153951103 829
    (.node 153941653 127
    (.node 153623263 409
    .empty
    .empty)
    .empty)
    (.node 153972703 3701
    .empty
    .empty))
    (.node 155188951 67
    (.node 155188063 157
    (.node 155170153 61
    .empty
    .empty)
    .empty)
    (.node 156121087 2683
    .empty
    .empty)))

private def compositeTree93 : CompositeWitnessTree :=
  (.node 158109157 229
    (.node 156378253 107
    (.node 156373247 317
    (.node 156372863 991
    .empty
    .empty)
    .empty)
    (.node 156760441 10061
    (.node 156396853 79
    .empty
    .empty)
    .empty))
    (.node 160333567 683
    (.node 159382297 9967
    (.node 158159383 241
    .empty
    .empty)
    .empty)
    (.node 161644543 239
    .empty
    .empty)))

private def compositeTree94 : CompositeWitnessTree :=
  (.node 165553643 191
    (.node 161985211 229
    (.node 161985191 9199
    (.node 161984597 541
    .empty
    .empty)
    .empty)
    (.node 162951541 127
    (.node 162004223 2341
    .empty
    .empty)
    .empty))
    (.node 166849783 1583
    (.node 165555167 73
    (.node 165554723 1259
    .empty
    .empty)
    .empty)
    (.node 166857727 53
    .empty
    .empty)))

private def compositeTree95 : CompositeWitnessTree :=
  (.node 178913341 617
    (.node 170957791 1571
    (.node 167119327 719
    (.node 166858751 967
    .empty
    .empty)
    .empty)
    (.node 178913311 59
    (.node 178305703 101
    .empty
    .empty)
    .empty))
    (.node 178990303 89
    (.node 178945783 113
    (.node 178913407 89
    .empty
    .empty)
    .empty)
    (.node 179010217 317
    .empty
    .empty)))

private def compositeTree96 : CompositeWitnessTree :=
  (.node 187315903 103
    (.node 186805951 127
    (.node 185836051 12433
    (.node 184548841 317
    .empty
    .empty)
    .empty)
    (.node 186901471 821
    .empty
    .empty))
    (.node 192389473 1493
    (.node 192380107 157
    (.node 190909951 227
    .empty
    .empty)
    .empty)
    (.node 192401947 223
    .empty
    .empty)))

private def compositeTree97 : CompositeWitnessTree :=
  (.node 194999551 373
    (.node 193900403 1289
    (.node 193897663 71
    (.node 193880227 1811
    .empty
    .empty)
    .empty)
    (.node 193916927 113
    (.node 193916543 73
    .empty
    .empty)
    .empty))
    (.node 199753727 109
    (.node 199752197 97
    (.node 197131723 83
    .empty
    .empty)
    .empty)
    (.node 200536201 677
    .empty
    .empty)))

private def compositeTree98 : CompositeWitnessTree :=
  (.node 206884351 379
    (.node 201301823 1319
    (.node 201300863 3089
    (.node 200572927 11813
    .empty
    .empty)
    .empty)
    (.node 206841343 109
    (.node 201326591 1223
    .empty
    .empty)
    .empty))
    (.node 208469983 811
    (.node 208056703 1499
    (.node 206906071 199
    .empty
    .empty)
    .empty)
    (.node 208497151 619
    .empty
    .empty)))

private def compositeTree99 : CompositeWitnessTree :=
  (.node 215744383 101
    (.node 214310911 1531
    (.node 213254143 59
    (.node 210501631 317
    .empty
    .empty)
    .empty)
    (.node 215366167 7817
    (.node 214318087 13963
    .empty
    .empty)
    .empty))
    (.node 217694143 83
    (.node 217677007 103
    (.node 217654607 167
    .empty
    .empty)
    .empty)
    (.node 218063863 2503
    .empty
    .empty)))

private def compositeTree100 : CompositeWitnessTree :=
  (.node 228278143 379
    (.node 224145967 101
    (.node 221182501 2113
    (.node 220020727 89
    .empty
    .empty)
    .empty)
    (.node 224829823 67
    .empty
    .empty))
    (.node 230940623 409
    (.node 230729503 4253
    (.node 230434277 269
    .empty
    .empty)
    .empty)
    (.node 230956031 59
    .empty
    .empty)))

private def compositeTree101 : CompositeWitnessTree :=
  (.node 156372847 281
    (.node 125837951 139
    (.node 115217447 2633
    (.node 108846587 7829
    compositeTree85
    compositeTree86)
    (.node 123896053 373
    compositeTree87
    compositeTree88))
    (.node 144295807 11171
    (.node 135241727 101
    compositeTree89
    compositeTree90)
    (.node 151879807 313
    compositeTree91
    compositeTree92)))
    (.node 192936511 347
    (.node 166858687 5087
    (.node 161978623 457
    compositeTree93
    compositeTree94)
    (.node 180332023 53
    compositeTree95
    compositeTree96))
    (.node 209790463 631
    (.node 200556541 331
    compositeTree97
    compositeTree98)
    (.node 218076871 1307
    compositeTree99
    compositeTree100))))

private def compositeTree102 : CompositeWitnessTree :=
  (.node 232783427 3529
    (.node 232249327 89
    (.node 232229467 251
    (.node 232216177 1297
    .empty
    .empty)
    .empty)
    (.node 232767487 10223
    (.node 232754567 109
    .empty
    .empty)
    .empty))
    (.node 247779967 101
    (.node 247761301 79
    (.node 240534001 14411
    .empty
    .empty)
    .empty)
    (.node 247787593 331
    .empty
    .empty)))

private def compositeTree103 : CompositeWitnessTree :=
  (.node 251675903 1399
    (.node 249738751 149
    (.node 249724927 1367
    (.node 249708541 983
    .empty
    .empty)
    .empty)
    (.node 251629823 67
    (.node 249756511 53
    .empty
    .empty)
    .empty))
    (.node 258555391 211
    (.node 258524341 1237
    (.node 252522481 6247
    .empty
    .empty)
    .empty)
    (.node 259213183 2503
    .empty
    .empty)))

private def compositeTree104 : CompositeWitnessTree :=
  (.node 268419071 3739
    (.node 268369967 181
    (.node 268353031 2707
    (.node 266436007 89
    .empty
    .empty)
    .empty)
    (.node 268370303 10159
    (.node 268370111 53
    .empty
    .empty)
    .empty))
    (.node 269779063 53
    (.node 268535831 14173
    (.node 268534633 10133
    .empty
    .empty)
    .empty)
    (.node 269825341 1523
    .empty
    .empty)))

private def compositeTree105 : CompositeWitnessTree :=
  (.node 274169143 7349
    (.node 270532607 83
    (.node 270499577 2647
    (.node 270450437 83
    .empty
    .empty)
    .empty)
    (.node 272060413 269
    .empty
    .empty))
    (.node 286333183 14683
    (.node 283246591 113
    (.node 281009023 1051
    .empty
    .empty)
    .empty)
    (.node 286364227 1223
    .empty
    .empty)))

private def compositeTree106 : CompositeWitnessTree :=
  (.node 299843581 89
    (.node 288653311 59
    (.node 288591871 4783
    (.node 288579583 193
    .empty
    .empty)
    .empty)
    (.node 299714647 8923
    (.node 290206141 137
    .empty
    .empty)
    .empty))
    (.node 307245703 157
    (.node 306182143 839
    (.node 306146377 14447
    .empty
    .empty)
    .empty)
    (.node 307246273 10009
    .empty
    .empty)))

private def compositeTree107 : CompositeWitnessTree :=
  (.node 312240127 2339
    (.node 309665527 2347
    (.node 309642271 53
    (.node 308065951 79
    .empty
    .empty)
    .empty)
    (.node 310302401 101
    (.node 309665791 131
    .empty
    .empty)
    .empty))
    (.node 312745687 599
    (.node 312705023 277
    (.node 312664063 223
    .empty
    .empty)
    .empty)
    (.node 312746431 607
    .empty
    .empty)))

private def compositeTree108 : CompositeWitnessTree :=
  (.node 323984383 3727
    (.node 323078143 61
    (.node 321446143 13267
    (.node 316601983 127
    .empty
    .empty)
    .empty)
    (.node 323968783 2539
    (.node 323521837 15919
    .empty
    .empty)
    .empty))
    (.node 324005887 16787
    (.node 324005881 3847
    (.node 323985407 107
    .empty
    .empty)
    .empty)
    (.node 326303743 3517
    .empty
    .empty)))

private def compositeTree109 : CompositeWitnessTree :=
  (.node 357826561 491
    (.node 338774893 149
    (.node 334246903 3389
    (.node 334238623 97
    .empty
    .empty)
    .empty)
    (.node 342006751 1777
    .empty
    .empty))
    (.node 360710143 139
    (.node 358001893 2087
    (.node 357892063 61
    .empty
    .empty)
    .empty)
    (.node 370882417 173
    .empty
    .empty)))

private def compositeTree110 : CompositeWitnessTree :=
  (.node 382857247 1217
    (.node 374635903 127
    (.node 374633341 101
    (.node 374587391 5623
    .empty
    .empty)
    .empty)
    (.node 377538817 59
    (.node 374636543 15173
    .empty
    .empty)
    .empty))
    (.node 385826647 61
    (.node 385805311 2473
    (.node 384778213 487
    .empty
    .empty)
    .empty)
    (.node 385827391 103
    .empty
    .empty)))

private def compositeTree111 : CompositeWitnessTree :=
  (.node 387827983 191
    (.node 387778471 131
    (.node 387763391 401
    (.node 385875967 263
    .empty
    .empty)
    .empty)
    (.node 387800143 8123
    (.node 387789823 373
    .empty
    .empty)
    .empty))
    (.node 389998927 1709
    (.node 389464063 1601
    (.node 387833023 409
    .empty
    .empty)
    .empty)
    (.node 390662143 7841
    .empty
    .empty)))

private def compositeTree112 : CompositeWitnessTree :=
  (.node 401111551 2269
    (.node 399434303 17597
    (.node 398934463 313
    (.node 394264063 367
    .empty
    .empty)
    .empty)
    (.node 401096671 1009
    (.node 399504407 53
    .empty
    .empty)
    .empty))
    (.node 402602491 1321
    (.node 401604607 127
    (.node 401145343 97
    .empty
    .empty)
    .empty)
    (.node 402603583 71
    .empty
    .empty)))

private def compositeTree113 : CompositeWitnessTree :=
  (.node 413737033 1693
    (.node 411336703 157
    (.node 402652391 2551
    (.node 402652031 967
    .empty
    .empty)
    .empty)
    (.node 411390943 229
    .empty
    .empty))
    (.node 413796223 6151
    (.node 413768617 67
    (.node 413743933 619
    .empty
    .empty)
    .empty)
    (.node 416841727 9437
    .empty
    .empty)))

private def compositeTree114 : CompositeWitnessTree :=
  (.node 428638207 317
    (.node 420066001 1493
    (.node 417217153 191
    (.node 417189217 3571
    .empty
    .empty)
    .empty)
    (.node 424995847 71
    (.node 424919647 163
    .empty
    .empty)
    .empty))
    (.node 435309283 389
    (.node 432012487 53
    (.node 431980543 71
    .empty
    .empty)
    .empty)
    (.node 435309311 149
    .empty
    .empty)))

private def compositeTree115 : CompositeWitnessTree :=
  (.node 438896767 131
    (.node 436934143 719
    (.node 436404511 103
    (.node 436127743 409
    .empty
    .empty)
    .empty)
    (.node 438466183 16097
    (.node 438298813 1433
    .empty
    .empty)
    .empty))
    (.node 444849151 71
    (.node 441479263 541
    (.node 438940807 4951
    .empty
    .empty)
    .empty)
    (.node 446164351 223
    .empty
    .empty)))

private def compositeTree116 : CompositeWitnessTree :=
  (.node 465508543 853
    (.node 464350591 59
    (.node 461911721 2749
    (.node 455118847 7247
    .empty
    .empty)
    .empty)
    (.node 465477631 4871
    (.node 464694751 967
    .empty
    .empty)
    .empty))
    (.node 465534847 1181
    (.node 465510467 233
    (.node 465509111 97
    .empty
    .empty)
    .empty)
    (.node 465566411 1153
    .empty
    .empty)))

private def compositeTree117 : CompositeWitnessTree :=
  (.node 503326391 19219
    (.node 499511293 199
    (.node 499454341 709
    (.node 499371391 479
    .empty
    .empty)
    .empty)
    (.node 503318687 53
    .empty
    .empty))
    (.node 517067743 67
    (.node 517017847 109
    (.node 513071617 101
    .empty
    .empty)
    .empty)
    (.node 517111807 6961
    .empty
    .empty)))

private def compositeTree118 : CompositeWitnessTree :=
  (.node 371660923 1559
    (.node 286364543 353
    (.node 266337541 131
    (.node 248741887 3931
    compositeTree102
    compositeTree103)
    (.node 270270463 163
    compositeTree104
    compositeTree105))
    (.node 313979437 1301
    (.node 307953661 10771
    compositeTree106
    compositeTree107)
    (.node 333754207 3301
    compositeTree108
    compositeTree109)))
    (.node 417067921 7331
    (.node 391184383 8819
    (.node 385872931 233
    compositeTree110
    compositeTree111)
    (.node 402604031 103
    compositeTree112
    compositeTree113))
    (.node 449705023 173
    (.node 435317551 109
    compositeTree114
    compositeTree115)
    (.node 495530527 769
    compositeTree116
    compositeTree117))))

private def compositeTree119 : CompositeWitnessTree :=
  (.node 537072203 353
    (.node 536803327 5197
    (.node 536740223 6011
    (.node 518520823 107
    .empty
    .empty)
    .empty)
    (.node 537006143 107
    (.node 536870911 233
    .empty
    .empty)
    .empty))
    (.node 540943783 109
    (.node 539655847 7057
    (.node 537358333 61
    .empty
    .empty)
    .empty)
    (.node 540966143 113
    .empty
    .empty)))

private def compositeTree120 : CompositeWitnessTree :=
  (.node 544120831 5903
    (.node 541064011 107
    (.node 541048831 97
    (.node 540999167 97
    .empty
    .empty)
    .empty)
    (.node 541064527 8233
    (.node 541064191 131
    .empty
    .empty)
    .empty))
    (.node 562835551 661
    (.node 560050807 131
    (.node 557629543 67
    .empty
    .empty)
    .empty)
    (.node 564321607 59
    .empty
    .empty)))

private def compositeTree121 : CompositeWitnessTree :=
  (.node 572729063 16561
    (.node 567210367 179
    (.node 566488861 83
    (.node 566484991 15541
    .empty
    .empty)
    .empty)
    (.node 567279487 79
    (.node 567271423 97
    .empty
    .empty)
    .empty))
    (.node 577135387 67
    (.node 577121477 269
    (.node 573525247 997
    .empty
    .empty)
    .empty)
    (.node 577241087 2287
    .empty
    .empty)))

private def compositeTree122 : CompositeWitnessTree :=
  (.node 607584253 421
    (.node 599687167 14713
    (.node 598734847 67
    (.node 594839551 73
    .empty
    .empty)
    .empty)
    (.node 607551481 389
    .empty
    .empty))
    (.node 615508573 197
    (.node 614610943 4591
    (.node 612293047 53
    .empty
    .empty)
    .empty)
    (.node 615520831 113
    .empty
    .empty)))

private def compositeTree123 : CompositeWitnessTree :=
  (.node 620680327 79
    (.node 619255981 139
    (.node 617737213 113
    (.node 615841663 1289
    .empty
    .empty)
    .empty)
    (.node 620258887 281
    (.node 620085541 3947
    .empty
    .empty)
    .empty))
    (.node 624480223 23041
    (.node 623862571 709
    (.node 621012541 89
    .empty
    .empty)
    .empty)
    (.node 624484351 97
    .empty
    .empty)))

private def compositeTree124 : CompositeWitnessTree :=
  (.node 633208831 1571
    (.node 625492991 14731
    (.node 625457773 79
    (.node 625340413 67
    .empty
    .empty)
    .empty)
    (.node 628584493 167
    (.node 625524733 9679
    .empty
    .empty)
    .empty))
    (.node 637534207 509
    (.node 637532383 419
    (.node 637417471 743
    .empty
    .empty)
    .empty)
    (.node 641334271 16477
    .empty
    .empty)))

private def compositeTree125 : CompositeWitnessTree :=
  (.node 668421601 263
    (.node 648011743 347
    (.node 648011647 14891
    (.node 648003583 79
    .empty
    .empty)
    .empty)
    (.node 652600831 71
    (.node 651806167 61
    .empty
    .empty)
    .empty))
    (.node 683831167 61
    (.node 678637681 157
    (.node 671135743 103
    .empty
    .empty)
    .empty)
    (.node 713172013 107
    .empty
    .empty)))

private def compositeTree126 : CompositeWitnessTree :=
  (.node 738106687 101
    (.node 721414783 167
    (.node 721332223 113
    (.node 716102143 5237
    .empty
    .empty)
    .empty)
    (.node 721418911 487
    .empty
    .empty))
    (.node 747600031 487
    (.node 743344207 1063
    (.node 743339903 197
    .empty
    .empty)
    .empty)
    (.node 747605503 6691
    .empty
    .empty)))

private def compositeTree127 : CompositeWitnessTree :=
  (.node 769495303 1187
    (.node 749269523 479
    (.node 749268943 79
    (.node 749197237 167
    .empty
    .empty)
    .empty)
    (.node 768604741 59
    (.node 763548637 3109
    .empty
    .empty)
    .empty))
    (.node 769652581 59
    (.node 769607791 4603
    (.node 769560823 11003
    .empty
    .empty)
    .empty)
    (.node 769654783 211
    .empty
    .empty)))

private def compositeTree128 : CompositeWitnessTree :=
  (.node 775644223 557
    (.node 771656623 233
    (.node 771227647 109
    (.node 771227551 21841
    .empty
    .empty)
    .empty)
    (.node 775601663 457
    (.node 775460747 67
    .empty
    .empty)
    .empty))
    (.node 788384767 2521
    (.node 787349503 53
    (.node 780048223 53
    .empty
    .empty)
    .empty)
    (.node 788432143 103
    .empty
    .empty)))

private def compositeTree129 : CompositeWitnessTree :=
  (.node 805125631 1493
    (.node 802225663 71
    (.node 802144807 89
    (.node 798913057 2819
    .empty
    .empty)
    .empty)
    (.node 803207683 83
    (.node 803111167 151
    .empty
    .empty)
    .empty))
    (.node 805204991 53
    (.node 805175263 5059
    (.node 805158911 109
    .empty
    .empty)
    .empty)
    (.node 805206847 1201
    .empty
    .empty)))

private def compositeTree130 : CompositeWitnessTree :=
  (.node 822781951 1669
    (.node 805305343 211
    (.node 805304783 113
    (.node 805300031 3037
    .empty
    .empty)
    .empty)
    (.node 805306367 15683
    .empty
    .empty))
    (.node 834434311 61
    (.node 833873701 1373
    (.node 832155607 89
    .empty
    .empty)
    .empty)
    (.node 841900531 233
    .empty
    .empty)))

private def compositeTree131 : CompositeWitnessTree :=
  (.node 864026623 6091
    (.node 863886511 1289
    (.node 861464671 6571
    (.node 856530943 17957
    .empty
    .empty)
    .empty)
    (.node 864024151 271
    (.node 863920327 149
    .empty
    .empty)
    .empty))
    (.node 872307487 229
    (.node 868864141 8741
    (.node 868838911 53
    .empty
    .empty)
    .empty)
    (.node 872415223 547
    .empty
    .empty)))

private def compositeTree132 : CompositeWitnessTree :=
  (.node 882576511 53
    (.node 880790527 59
    (.node 877887487 3163
    (.node 877718791 643
    .empty
    .empty)
    .empty)
    (.node 880838653 229
    .empty
    .empty))
    (.node 896583901 97
    (.node 896583871 431
    (.node 889905151 647
    .empty
    .empty)
    .empty)
    (.node 896700641 659
    .empty
    .empty)))

private def compositeTree133 : CompositeWitnessTree :=
  (.node 923823443 53
    (.node 911165911 97
    (.node 910230703 107
    (.node 904432897 569
    .empty
    .empty)
    .empty)
    (.node 923686051 4423
    (.node 921737111 313
    .empty
    .empty)
    .empty))
    (.node 923856253 5309
    (.node 923856181 337
    (.node 923824127 167
    .empty
    .empty)
    .empty)
    (.node 928864711 2267
    .empty
    .empty)))

private def compositeTree134 : CompositeWitnessTree :=
  (.node 931135483 11471
    (.node 931018223 257
    (.node 931016791 67
    (.node 928996511 61
    .empty
    .empty)
    .empty)
    (.node 931128161 349
    .empty
    .empty))
    (.node 985530367 109
    (.node 977774263 53
    (.node 957111817 67
    .empty
    .empty)
    .empty)
    (.node 991030783 233
    .empty
    .empty)))

private def compositeTree135 : CompositeWitnessTree :=
  (.node 747605941 4679
    (.node 615809023 16699
    (.node 566424031 97
    (.node 540976801 331
    compositeTree119
    compositeTree120)
    (.node 577306591 7121
    compositeTree121
    compositeTree122))
    (.node 647940767 433
    (.node 624492541 14633
    compositeTree123
    compositeTree124)
    (.node 715653247 10333
    compositeTree125
    compositeTree126)))
    (.node 841916407 27953
    (.node 788529151 1171
    (.node 771133471 109
    compositeTree127
    compositeTree128)
    (.node 805206911 7681
    compositeTree129
    compositeTree130))
    (.node 896763961 4651
    (.node 872761951 103
    compositeTree131
    compositeTree132)
    (.node 928992971 29851
    compositeTree133
    compositeTree134))))

private def compositeTree136 : CompositeWitnessTree :=
  (.node 998895613 311
    (.node 994992127 25013
    (.node 991150597 277
    (.node 991120177 12539
    .empty
    .empty)
    .empty)
    (.node 998893561 1039
    (.node 995049463 173
    .empty
    .empty)
    .empty))
    (.node 1004594893 12671
    (.node 999026047 101
    (.node 998954743 877
    .empty
    .empty)
    .empty)
    (.node 1006650311 79
    .empty
    .empty)))

private def compositeTree137 : CompositeWitnessTree :=
  (.node 1034223103 103
    (.node 1034034241 61
    (.node 1006733887 53
    (.node 1006652783 1249
    .empty
    .empty)
    .empty)
    (.node 1034221567 1567
    (.node 1034035711 59
    .empty
    .empty)
    .empty))
    (.node 1057808671 2531
    (.node 1036148863 151
    (.node 1034223583 173
    .empty
    .empty)
    .empty)
    (.node 1073412127 53
    .empty
    .empty)))

private def compositeTree138 : CompositeWitnessTree :=
  (.node 1074147343 53
    (.node 1073733631 8941
    (.node 1073676223 103
    (.node 1073545183 1483
    .empty
    .empty)
    .empty)
    (.node 1074012287 1867
    (.node 1074012223 59
    .empty
    .empty)
    .empty))
    (.node 1079301367 157
    (.node 1077665761 71
    (.node 1074716407 7027
    .empty
    .empty)
    .empty)
    (.node 1081065463 113
    .empty
    .empty)))

private def compositeTree139 : CompositeWitnessTree :=
  (.node 1115259127 263
    (.node 1082130431 163
    (.node 1082130271 947
    (.node 1082097151 3019
    .empty
    .empty)
    .empty)
    (.node 1115254561 719
    .empty
    .empty))
    (.node 1134404353 2633
    (.node 1132986367 61
    (.node 1132843741 8641
    .empty
    .empty)
    .empty)
    (.node 1134416407 4507
    .empty
    .empty)))

private def compositeTree140 : CompositeWitnessTree :=
  (.node 1154381791 3547
    (.node 1149906943 269
    (.node 1145462783 73
    (.node 1145459647 61
    .empty
    .empty)
    .empty)
    (.node 1154294263 7237
    (.node 1154270783 677
    .empty
    .empty)
    .empty))
    (.node 1159626751 1201
    (.node 1154613247 3877
    (.node 1154480707 12037
    .empty
    .empty)
    .empty)
    (.node 1160824831 127
    .empty
    .empty)))

private def compositeTree141 : CompositeWitnessTree :=
  (.node 1215168511 571
    (.node 1199220247 6361
    (.node 1188030847 1699
    (.node 1172307967 829
    .empty
    .empty)
    .empty)
    (.node 1215102463 59
    (.node 1199366143 241
    .empty
    .empty)
    .empty))
    (.node 1231467703 761
    (.node 1228914913 9277
    (.node 1224727423 359
    .empty
    .empty)
    .empty)
    (.node 1231805257 317
    .empty
    .empty)))

private def compositeTree142 : CompositeWitnessTree :=
  (.node 1250680831 809
    (.node 1242025087 61
    (.node 1241511541 67
    (.node 1241211317 15881
    .empty
    .empty)
    .empty)
    (.node 1250582503 821
    (.node 1248960511 83
    .empty
    .empty)
    .empty))
    (.node 1255162297 8237
    (.node 1251175423 263
    (.node 1250982911 647
    .empty
    .empty)
    .empty)
    (.node 1266286591 101
    .empty
    .empty)))

private def compositeTree143 : CompositeWitnessTree :=
  (.node 1331697361 521
    (.node 1295941631 97
    (.node 1293156223 977
    (.node 1285908527 181
    .empty
    .empty)
    .empty)
    (.node 1324437791 12809
    .empty
    .empty))
    (.node 1355102143 2029
    (.node 1334857723 71
    (.node 1331924311 127
    .empty
    .empty)
    .empty)
    (.node 1357349527 409
    .empty
    .empty)))

private def compositeTree144 : CompositeWitnessTree :=
  (.node 1498349311 131
    (.node 1476383347 4451
    (.node 1476214783 31883
    (.node 1443204011 3889
    .empty
    .empty)
    .empty)
    (.node 1498075211 1747
    (.node 1476383743 457
    .empty
    .empty)
    .empty))
    (.node 1527004057 593
    (.node 1498539071 79
    (.node 1498525663 89
    .empty
    .empty)
    .empty)
    (.node 1527283711 4987
    .empty
    .empty)))

private def compositeTree145 : CompositeWitnessTree :=
  (.node 1551082927 17231
    (.node 1542267007 643
    (.node 1542258181 61
    (.node 1539121663 20149
    .empty
    .empty)
    .empty)
    (.node 1543491967 61
    (.node 1543306591 2341
    .empty
    .empty)
    .empty))
    (.node 1557666043 73
    (.node 1551332863 6421
    (.node 1551287713 173
    .empty
    .empty)
    .empty)
    (.node 1559995711 6089
    .empty
    .empty)))

private def compositeTree146 : CompositeWitnessTree :=
  (.node 1598017583 307
    (.node 1597737191 151
    (.node 1596981247 67
    (.node 1576856767 103
    .empty
    .empty)
    .empty)
    (.node 1597833227 151
    (.node 1597826623 20521
    .empty
    .empty)
    .empty))
    (.node 1604571181 619
    (.node 1604386813 103
    (.node 1598026267 53
    .empty
    .empty)
    .empty)
    (.node 1606124287 157
    .empty
    .empty)))

private def compositeTree147 : CompositeWitnessTree :=
  (.node 1610414591 3929
    (.node 1610406911 163
    (.node 1610350591 839
    (.node 1610317823 1663
    .empty
    .empty)
    .empty)
    (.node 1610414587 137
    .empty
    .empty))
    (.node 1610608127 349
    (.node 1610600447 1823
    (.node 1610600423 71
    .empty
    .empty)
    .empty)
    (.node 1610609551 197
    .empty
    .empty)))

private def compositeTree148 : CompositeWitnessTree :=
  (.node 1667694463 947
    (.node 1654946143 733
    (.node 1645641721 227
    (.node 1645373161 151
    .empty
    .empty)
    .empty)
    (.node 1655248501 73
    (.node 1655074471 38651
    .empty
    .empty)
    .empty))
    (.node 1714140601 157
    (.node 1668284413 59
    (.node 1667694583 131
    .empty
    .empty)
    .empty)
    (.node 1714238887 251
    .empty
    .empty)))

private def compositeTree149 : CompositeWitnessTree :=
  (.node 1741236851 59
    (.node 1727839831 9007
    (.node 1727605783 457
    (.node 1714454527 827
    .empty
    .empty)
    .empty)
    (.node 1737677791 83
    (.node 1728049951 131
    .empty
    .empty)
    .empty))
    (.node 1741270183 97
    (.node 1741237151 22277
    (.node 1741236863 7129
    .empty
    .empty)
    .empty)
    (.node 1741518847 131
    .empty
    .empty)))

private def compositeTree150 : CompositeWitnessTree :=
  (.node 1765914613 167
    (.node 1761677311 227
    (.node 1761569023 26879
    (.node 1751220223 53
    .empty
    .empty)
    .empty)
    (.node 1765639933 53
    (.node 1765628191 89
    .empty
    .empty)
    .empty))
    (.node 1793401283 71
    (.node 1779675133 1811
    (.node 1770661807 197
    .empty
    .empty)
    .empty)
    (.node 1793527927 3119
    .empty
    .empty)))

private def compositeTree151 : CompositeWitnessTree :=
  (.node 1861853023 367
    (.node 1857402103 71
    (.node 1857076063 53
    (.node 1847717881 23767
    .empty
    .empty)
    .empty)
    (.node 1858779007 61
    .empty
    .empty))
    (.node 1862265641 223
    (.node 1862256323 5749
    (.node 1862036447 6361
    .empty
    .empty)
    .empty)
    (.node 1862266831 1783
    .empty
    .empty)))

private def compositeTree152 : CompositeWitnessTree :=
  (.node 1442663071 233
    (.node 1145456911 109
    (.node 1073480063 251
    (.node 1006652561 61
    compositeTree136
    compositeTree137)
    (.node 1081954303 71
    compositeTree138
    compositeTree139))
    (.node 1235474431 3769
    (.node 1172307943 61
    compositeTree140
    compositeTree141)
    (.node 1275068383 113
    compositeTree142
    compositeTree143)))
    (.node 1645345783 457
    (.node 1574506783 4603
    (.node 1536930943 59
    compositeTree144
    compositeTree145)
    (.node 1606216207 1319
    compositeTree146
    compositeTree147))
    (.node 1744830463 229
    (.node 1714454263 181
    compositeTree148
    compositeTree149)
    (.node 1847364097 37699
    compositeTree150
    compositeTree151))))

private def compositeTree153 : CompositeWitnessTree :=
  (.node 1998061567 137
    (.node 1982300833 641
    (.node 1982135293 1097
    (.node 1982122111 21323
    .empty
    .empty)
    .empty)
    (.node 1997725991 1567
    (.node 1989885943 103
    .empty
    .empty)
    .empty))
    (.node 2013407183 4021
    (.node 2013407177 197
    (.node 2013407167 2011
    .empty
    .empty)
    .empty)
    (.node 2056481527 109
    .empty
    .empty)))

private def compositeTree154 : CompositeWitnessTree :=
  (.node 2147213311 71
    (.node 2130702367 61
    (.node 2115617311 61
    (.node 2068447231 61
    .empty
    .empty)
    .empty)
    (.node 2147090431 7247
    (.node 2146962431 191
    .empty
    .empty)
    .empty))
    (.node 2163820543 67
    (.node 2158602751 10513
    (.node 2155347967 157
    .empty
    .empty)
    .empty)
    (.node 2163867647 2161
    .empty
    .empty)))

private def compositeTree155 : CompositeWitnessTree :=
  (.node 2265478273 677
    (.node 2164256767 353
    (.node 2163996671 1747
    (.node 2163908521 83
    .empty
    .empty)
    .empty)
    (.node 2193350077 43499
    (.node 2164260863 113
    .empty
    .empty)
    .empty))
    (.node 2265696127 109
    (.node 2265525061 8069
    (.node 2265481027 89
    .empty
    .empty)
    .empty)
    (.node 2290925563 313
    .empty
    .empty)))

private def compositeTree156 : CompositeWitnessTree :=
  (.node 2308588543 103
    (.node 2303797927 1307
    (.node 2303379703 61
    (.node 2301632383 467
    .empty
    .empty)
    .empty)
    (.node 2308541551 24421
    .empty
    .empty))
    (.node 2308763647 263
    (.node 2308701943 137
    (.node 2308634623 1291
    .empty
    .empty)
    .empty)
    (.node 2308767743 317
    .empty
    .empty)))

private def compositeTree157 : CompositeWitnessTree :=
  (.node 2379992191 229
    (.node 2376061951 2699
    (.node 2321788093 599
    (.node 2321787751 139
    .empty
    .empty)
    .empty)
    (.node 2379357823 107
    (.node 2379027631 2129
    .empty
    .empty)
    .empty))
    (.node 2449025023 347
    (.node 2430076927 883
    (.node 2391438463 73
    .empty
    .empty)
    .empty)
    (.node 2449454263 6199
    .empty
    .empty)))

private def compositeTree158 : CompositeWitnessTree :=
  (.node 2483008357 15601
    (.node 2463529213 151
    (.node 2463529183 379
    (.node 2463217663 631
    .empty
    .empty)
    .empty)
    (.node 2482424941 59
    (.node 2482095871 151
    .empty
    .empty)
    .empty))
    (.node 2587885303 83
    (.node 2567667457 45893
    (.node 2501971903 983
    .empty
    .empty)
    .empty)
    (.node 2587885567 12473
    .empty
    .empty)))

private def compositeTree159 : CompositeWitnessTree :=
  (.node 2648740333 36761
    (.node 2592079871 263
    (.node 2592076567 5923
    (.node 2592065533 27917
    .empty
    .empty)
    .empty)
    (.node 2610429823 46771
    (.node 2610402943 113
    .empty
    .empty)
    .empty))
    (.node 2669723647 36919
    (.node 2669596543 293
    (.node 2648875583 89
    .empty
    .empty)
    .empty)
    (.node 2670033661 149
    .empty
    .empty)))

private def compositeTree160 : CompositeWitnessTree :=
  (.node 2863136383 743
    (.node 2862614527 61
    (.node 2862613471 1123
    (.node 2848942303 107
    .empty
    .empty)
    .empty)
    (.node 2862616573 11393
    .empty
    .empty))
    (.node 2864405911 3923
    (.node 2864163487 1129
    (.node 2863136767 149
    .empty
    .empty)
    .empty)
    (.node 2864406133 127
    .empty
    .empty)))

private def compositeTree161 : CompositeWitnessTree :=
  (.node 2997078143 449
    (.node 2952781471 5059
    (.node 2952766783 40993
    (.node 2885675647 179
    .empty
    .empty)
    .empty)
    (.node 2952784381 2113
    (.node 2952781567 307
    .empty
    .empty)
    .empty))
    (.node 3074418967 1951
    (.node 3054559231 71
    (.node 3054307327 15451
    .empty
    .empty)
    .empty)
    (.node 3078594913 103
    .empty
    .empty)))

private def compositeTree162 : CompositeWitnessTree :=
  (.node 3144714367 73
    (.node 3086613247 3461
    (.node 3084910207 7247
    (.node 3084887053 4327
    .empty
    .empty)
    .empty)
    (.node 3102670751 103
    (.node 3102664703 14533
    .empty
    .empty)
    .empty))
    (.node 3196059583 53
    (.node 3195474383 1847
    (.node 3154091791 941
    .empty
    .empty)
    .empty)
    (.node 3204038743 3313
    .empty
    .empty)))

private def compositeTree163 : CompositeWitnessTree :=
  (.node 3221200841 691
    (.node 3220701151 79
    (.node 3220308031 953
    (.node 3212432407 5167
    .empty
    .empty)
    .empty)
    (.node 3220827391 971
    (.node 3220819933 73
    .empty
    .empty)
    .empty))
    (.node 3221225471 431
    (.node 3221218303 227
    (.node 3221200847 73
    .empty
    .empty)
    .empty)
    (.node 3290680801 53
    .empty
    .empty)))

private def compositeTree164 : CompositeWitnessTree :=
  (.node 3336148807 26683
    (.node 3328904167 211
    (.node 3310413823 17291
    (.node 3290882047 131
    .empty
    .empty)
    .empty)
    (.node 3335555401 101
    .empty
    .empty))
    (.node 3360940333 151
    (.node 3356647423 1013
    (.node 3337724671 3529
    .empty
    .empty)
    .empty)
    (.node 3367602127 37831
    .empty
    .empty)))

private def compositeTree165 : CompositeWitnessTree :=
  (.node 3455546047 163
    (.node 3451471063 691
    (.node 3428907007 359
    (.node 3428844541 113
    .empty
    .empty)
    .empty)
    (.node 3455473663 269
    (.node 3455266901 71
    .empty
    .empty)
    .empty))
    (.node 3456079303 887
    (.node 3455681311 67
    (.node 3455671423 137
    .empty
    .empty)
    .empty)
    (.node 3456096607 71
    .empty
    .empty)))

private def compositeTree166 : CompositeWitnessTree :=
  (.node 3495471127 311
    (.node 3489021847 4261
    (.node 3482755063 647
    (.node 3482474287 79
    .empty
    .empty)
    .empty)
    (.node 3489654061 59
    (.node 3489229951 61
    .empty
    .empty)
    .empty))
    (.node 3523354591 2729
    (.node 3510906961 1459
    (.node 3506390527 83
    .empty
    .empty)
    .empty)
    (.node 3530358577 229
    .empty
    .empty)))

private def compositeTree167 : CompositeWitnessTree :=
  (.node 3617731591 73
    (.node 3559350271 13613
    (.node 3541324351 58189
    (.node 3531843583 157
    .empty
    .empty)
    .empty)
    (.node 3569364991 131
    (.node 3566927863 10079
    .empty
    .empty)
    .empty))
    (.node 3715297303 239
    (.node 3695435767 13721
    (.node 3695049983 331
    .empty
    .empty)
    .empty)
    (.node 3715695901 421
    .empty
    .empty)))

private def compositeTree168 : CompositeWitnessTree :=
  (.node 3724275703 59
    (.node 3724072861 59
    (.node 3724067167 709
    (.node 3716129503 53
    .empty
    .empty)
    .empty)
    (.node 3724083743 53
    .empty
    .empty))
    (.node 3848290801 839
    (.node 3724537213 107
    (.node 3724512647 59
    .empty
    .empty)
    .empty)
    (.node 3942115327 167
    .empty
    .empty)))

private def compositeTree169 : CompositeWitnessTree :=
  (.node 2885152681 2927
    (.node 2318832127 683
    (.node 2163907231 617
    (.node 2068068487 761
    compositeTree153
    compositeTree154)
    (.node 2299790431 397
    compositeTree155
    compositeTree156))
    (.node 2588212663 1103
    (.node 2462785063 389
    compositeTree157
    compositeTree158)
    (.node 2674041343 1063
    compositeTree159
    compositeTree160)))
    (.node 3419124733 113
    (.node 3212215813 281
    (.node 3084345727 107
    compositeTree161
    compositeTree162)
    (.node 3290691583 157
    compositeTree163
    compositeTree164))
    (.node 3531749503 32141
    (.node 3482473727 97
    compositeTree165
    compositeTree166)
    (.node 3715971887 3571
    compositeTree167
    compositeTree168))))

private def compositeTree170 : CompositeWitnessTree :=
  (.node 4103824093 151
    (.node 3980263423 83
    (.node 3964479487 61
    (.node 3964270591 1621
    .empty
    .empty)
    .empty)
    (.node 3996090367 307
    (.node 3995451983 10501
    .empty
    .empty)
    .empty))
    (.node 4231234687 73
    (.node 4136862901 53
    (.node 4136142847 18427
    .empty
    .empty)
    .empty)
    (.node 4261404481 3931
    .empty
    .empty)))

private def compositeTree171 : CompositeWitnessTree :=
  (.node 4294967293 9241
    (.node 4294436863 21407
    (.node 4293924343 6803
    (.node 4293921791 1889
    .empty
    .empty)
    .empty)
    (.node 4294959103 59
    (.node 4294443007 33601
    .empty
    .empty)
    .empty))
    (.node 4316421127 59671
    (.node 4298865631 229
    (.node 4295811313 443
    .empty
    .empty)
    .empty)
    (.node 4317246697 60737
    .empty
    .empty)))

private def compositeTree172 : CompositeWitnessTree :=
  (.node 4617918427 269
    (.node 4530961867 23081
    (.node 4496144383 59
    (.node 4461036511 347
    .empty
    .empty)
    .empty)
    (.node 4617369187 181
    (.node 4530962431 64279
    .empty
    .empty)
    .empty))
    (.node 4643790847 269
    (.node 4617928703 67
    (.node 4617922831 1499
    .empty
    .empty)
    .empty)
    (.node 4644121021 11593
    .empty
    .empty)))

private def compositeTree173 : CompositeWitnessTree :=
  (.node 4860374821 73
    (.node 4752998113 9283
    (.node 4752123391 4603
    (.node 4745788393 2473
    .empty
    .empty)
    .empty)
    (.node 4797759487 12583
    .empty
    .empty))
    (.node 4898422783 1129
    (.node 4897824823 67559
    (.node 4860408823 36979
    .empty
    .empty)
    .empty)
    (.node 4898914303 71
    .empty
    .empty)))

private def compositeTree174 : CompositeWitnessTree :=
  (.node 4927059967 419
    (.node 4926439423 199
    (.node 4917562423 28031
    (.node 4915931263 431
    .empty
    .empty)
    .empty)
    (.node 4927058911 18517
    (.node 4927058431 113
    .empty
    .empty)
    .empty))
    (.node 4954629181 547
    (.node 4953855007 35747
    (.node 4927258591 61
    .empty
    .empty)
    .empty)
    (.node 4954648561 1021
    .empty
    .empty)))

private def compositeTree175 : CompositeWitnessTree :=
  (.node 5061381307 389
    (.node 4968100351 21061
    (.node 4966046167 677
    (.node 4965430783 2683
    .empty
    .empty)
    .empty)
    (.node 5023671007 659
    (.node 5001807301 61
    .empty
    .empty)
    .empty))
    (.node 5175770623 6217
    (.node 5172624823 83
    (.node 5143138303 439
    .empty
    .empty)
    .empty)
    (.node 5183635447 1301
    .empty
    .empty)))

private def compositeTree176 : CompositeWitnessTree :=
  (.node 5697884581 3529
    (.node 5327697247 461
    (.node 5297751167 281
    (.node 5184094207 457
    .empty
    .empty)
    .empty)
    (.node 5683153543 383
    (.node 5347817983 4889
    .empty
    .empty)
    .empty))
    (.node 5728789993 71
    (.node 5726273023 11351
    (.node 5726265343 73
    .empty
    .empty)
    .empty)
    (.node 5770652287 293
    .empty
    .empty)))

private def compositeTree177 : CompositeWitnessTree :=
  (.node 6108016231 83
    (.node 5946719231 373
    (.node 5905533391 2767
    (.node 5771350951 149
    .empty
    .empty)
    .empty)
    (.node 5994135551 181
    .empty
    .empty))
    (.node 6173968291 66089
    (.node 6173967871 61129
    (.node 6157226527 12619
    .empty
    .empty)
    .empty)
    (.node 6174015487 3673
    .empty
    .empty)))

private def compositeTree178 : CompositeWitnessTree :=
  (.node 6307454143 149
    (.node 6204813311 61
    (.node 6204637183 3449
    (.node 6204460543 103
    .empty
    .empty)
    .empty)
    (.node 6307078111 59
    (.node 6250594303 53197
    .empty
    .empty)
    .empty))
    (.node 6392111071 131
    (.node 6391332911 53
    (.node 6308225023 577
    .empty
    .empty)
    .empty)
    (.node 6417547231 2879
    .empty
    .empty)))

private def compositeTree179 : CompositeWitnessTree :=
  (.node 6442400023 193
    (.node 6425673343 5179
    (.node 6425655343 193
    (.node 6418321453 271
    .empty
    .empty)
    .empty)
    (.node 6441664511 30431
    (.node 6441658351 3109
    .empty
    .empty)
    .empty))
    (.node 6442450943 101
    (.node 6442438271 59
    (.node 6442400057 13789
    .empty
    .empty)
    .empty)
    (.node 6581492647 16223
    .empty
    .empty)))

private def compositeTree180 : CompositeWitnessTree :=
  (.node 6713206783 3391
    (.node 6657802783 631
    (.node 6620994007 401
    (.node 6582255583 48341
    .empty
    .empty)
    .empty)
    (.node 6671094421 103
    (.node 6670703581 839
    .empty
    .empty)
    .empty))
    (.node 6857817853 3089
    (.node 6736052047 149
    (.node 6721880653 10867
    .empty
    .empty)
    .empty)
    (.node 6892093951 107
    .empty
    .empty)))

private def compositeTree181 : CompositeWitnessTree :=
  (.node 6979268503 3313
    (.node 6950711101 2281
    (.node 6911688703 25097
    (.node 6911368063 53
    .empty
    .empty)
    .empty)
    (.node 6967855393 12659
    .empty
    .empty))
    (.node 7015458943 97
    (.node 7012781023 277
    (.node 6982095583 7741
    .empty
    .empty)
    .empty)
    (.node 7021750303 59
    .empty
    .empty)))

private def compositeTree182 : CompositeWitnessTree :=
  (.node 7117586431 821
    (.node 7062803863 373
    (.node 7062506161 30931
    (.node 7046709247 64499
    .empty
    .empty)
    .empty)
    (.node 7063668223 139
    (.node 7063499263 53
    .empty
    .empty)
    .empty))
    (.node 7328424967 79
    (.node 7303690423 107
    (.node 7119306751 36709
    .empty
    .empty)
    .empty)
    (.node 7374329491 109
    .empty
    .empty)))

private def compositeTree183 : CompositeWitnessTree :=
  (.node 7884205561 2243
    (.node 7448551423 73
    (.node 7448131967 157
    (.node 7430594623 63421
    .empty
    .empty)
    .empty)
    (.node 7884205543 2383
    (.node 7449062591 2309
    .empty
    .empty)
    .empty))
    (.node 7929351007 131
    (.node 7928481031 7873
    (.node 7884234751 317
    .empty
    .empty)
    .empty)
    (.node 7929595903 631
    .empty
    .empty)))

private def compositeTree184 : CompositeWitnessTree :=
  (.node 8262516727 103
    (.node 7991148511 53
    (.node 7990673407 809
    (.node 7989734461 15299
    .empty
    .empty)
    .empty)
    (.node 8052856687 26177
    (.node 7992208381 59
    .empty
    .empty)
    .empty))
    (.node 8397710071 59
    (.node 8294825983 173
    (.node 8272273951 157
    .empty
    .empty)
    .empty)
    (.node 8462469247 97
    .empty
    .empty)))

private def compositeTree185 : CompositeWitnessTree :=
  (.node 8589410131 13921
    (.node 8588296201 61
    (.node 8521777213 821
    (.node 8521265023 191
    .empty
    .empty)
    .empty)
    (.node 8588869633 1447
    .empty
    .empty))
    (.node 8655100543 179
    (.node 8634411007 179
    (.node 8589868927 761
    .empty
    .empty)
    .empty)
    (.node 8655634087 23209
    .empty
    .empty)))

private def compositeTree186 : CompositeWitnessTree :=
  (.node 6204331711 10979
    (.node 4915661857 587
    (.node 4352966623 83
    (.node 4293920207 40093
    compositeTree170
    compositeTree171)
    (.node 4644121087 2953
    compositeTree172
    compositeTree173))
    (.node 5183766527 46337
    (.node 4954652671 937
    compositeTree174
    compositeTree175)
    (.node 5771345791 677
    compositeTree176
    compositeTree177)))
    (.node 7023046321 397
    (.node 6582255103 7481
    (.node 6417743743 163
    compositeTree178
    compositeTree179)
    (.node 6903824383 113
    compositeTree180
    compositeTree181))
    (.node 7959936997 419
    (.node 7390099967 83
    compositeTree182
    compositeTree183)
    (.node 8521264897 3079
    compositeTree184
    compositeTree185))))

private def compositeTree187 : CompositeWitnessTree :=
  (.node 9233943643 163
    (.node 9075331261 257
    (.node 9062100247 839
    (.node 9061924111 83063
    .empty
    .empty)
    .empty)
    (.node 9163702271 1367
    (.node 9163654561 59
    .empty
    .empty)
    .empty))
    (.node 9236905471 21193
    (.node 9235857151 3851
    (.node 9234808831 83
    .empty
    .empty)
    .empty)
    (.node 9285894271 449
    .empty
    .empty)))

private def compositeTree188 : CompositeWitnessTree :=
  (.node 9594994621 9293
    (.node 9376753663 71
    (.node 9288286207 61
    (.node 9287581663 307
    .empty
    .empty)
    .empty)
    (.node 9580846591 1201
    (.node 9520553983 48299
    .empty
    .empty)
    .empty))
    (.node 9720817663 149
    (.node 9595445767 1229
    (.node 9594994687 97
    .empty
    .empty)
    .empty)
    (.node 9720823711 14071
    .empty
    .empty)))

private def compositeTree189 : CompositeWitnessTree :=
  (.node 9848137087 367
    (.node 9797816761 383
    (.node 9796100023 73
    (.node 9721347841 157
    .empty
    .empty)
    .empty)
    (.node 9831879751 89
    (.node 9797894143 277
    .empty
    .empty)
    .empty))
    (.node 9854119927 83857
    (.node 9854117887 173
    (.node 9852944383 53
    .empty
    .empty)
    .empty)
    (.node 9854124031 223
    .empty
    .empty)))

private def compositeTree190 : CompositeWitnessTree :=
  (.node 9921479863 67
    (.node 9858112063 73
    (.node 9858008893 3343
    (.node 9854517247 26489
    .empty
    .empty)
    .empty)
    (.node 9883795423 227
    .empty
    .empty))
    (.node 9932083423 59
    (.node 9932033431 1759
    (.node 9930292951 71
    .empty
    .empty)
    .empty)
    (.node 9932083453 53
    .empty
    .empty)))

private def compositeTree191 : CompositeWitnessTree :=
  (.node 10368188407 8297
    (.node 10200547327 109
    (.node 10007812063 223
    (.node 10005446623 233
    .empty
    .empty)
    .empty)
    (.node 10368187903 2833
    (.node 10259937283 157
    .empty
    .empty)
    .empty))
    (.node 10595501743 19717
    (.node 10441613311 431
    (.node 10368306271 853
    .empty
    .empty)
    .empty)
    (.node 10654538623 139
    .empty
    .empty)))

private def compositeTree192 : CompositeWitnessTree :=
  (.node 11450453983 277
    (.node 10943717503 541
    (.node 10840782361 107
    (.node 10738171903 887
    .empty
    .empty)
    .empty)
    (.node 11028976897 137
    (.node 11026999447 239
    .empty
    .empty)
    .empty))
    (.node 11457623647 149
    (.node 11452459351 173
    (.node 11450454013 139
    .empty
    .empty)
    .empty)
    (.node 11538514303 66697
    .empty
    .empty)))

private def compositeTree193 : CompositeWitnessTree :=
  (.node 11988269053 6529
    (.node 11542636543 5527
    (.node 11541299071 5647
    (.node 11540611063 58099
    .empty
    .empty)
    .empty)
    (.node 11894610703 1697
    (.node 11868148861 53
    .empty
    .empty)
    .empty))
    (.node 12313334023 739
    (.node 12312961567 79
    (.node 12218269663 3529
    .empty
    .empty)
    .empty)
    (.node 12314441311 3041
    .empty
    .empty)))

private def compositeTree194 : CompositeWitnessTree :=
  (.node 12409793287 45427
    (.node 12348007423 353
    (.node 12347899903 769
    (.node 12338088991 1063
    .empty
    .empty)
    .empty)
    (.node 12408334591 42509
    .empty
    .empty))
    (.node 12579044641 103
    (.node 12578857471 97
    (.node 12409837303 151
    .empty
    .empty)
    .empty)
    (.node 12616370167 139
    .empty
    .empty)))

private def compositeTree195 : CompositeWitnessTree :=
  (.node 12882542207 59
    (.node 12851216383 97973
    (.node 12849705151 53
    (.node 12836667391 21227
    .empty
    .empty)
    .empty)
    (.node 12882010111 109
    (.node 12851346943 569
    .empty
    .empty)
    .empty))
    (.node 12883263487 55163
    (.node 12883259383 367
    (.node 12882804223 229
    .empty
    .empty)
    .empty)
    (.node 12883309567 163
    .empty
    .empty)))

private def compositeTree196 : CompositeWitnessTree :=
  (.node 12884865023 84067
    (.node 12884800111 293
    (.node 12884800063 2837
    (.node 12883329023 1237
    .empty
    .empty)
    .empty)
    (.node 12884803367 6203
    (.node 12884800127 97
    .empty
    .empty)
    .empty))
    (.node 13164511231 59
    (.node 13162723207 11621
    (.node 12884901881 109
    .empty
    .empty)
    .empty)
    (.node 13343817727 8219
    .empty
    .empty)))

private def compositeTree197 : CompositeWitnessTree :=
  (.node 13807622431 97
    (.node 13715382271 229
    (.node 13706952703 101
    (.node 13472065903 89
    .empty
    .empty)
    .empty)
    (.node 13792817473 131
    (.node 13716357631 24821
    .empty
    .empty)
    .empty))
    (.node 13823351041 647
    (.node 13822736383 7879
    (.node 13821067607 149
    .empty
    .empty)
    .empty)
    (.node 13824386431 88747
    .empty
    .empty)))

private def compositeTree198 : CompositeWitnessTree :=
  (.node 14043500671 113
    (.node 13958536183 167
    (.node 13956087391 109
    (.node 13901422207 97
    .empty
    .empty)
    .empty)
    (.node 13958643583 421
    .empty
    .empty))
    (.node 14165297407 37139
    (.node 14125119487 331
    (.node 14121434311 71
    .empty
    .empty)
    .empty)
    (.node 14165301823 1493
    .empty
    .empty)))

private def compositeTree199 : CompositeWitnessTree :=
  (.node 14863944191 137
    (.node 14563794943 5279
    (.node 14348223391 257
    (.node 14238482431 223
    .empty
    .empty)
    .empty)
    (.node 14640478207 149
    (.node 14607380863 3023
    .empty
    .empty)
    .empty))
    (.node 15313789087 1493
    (.node 14898167807 7237
    (.node 14896268671 71
    .empty
    .empty)
    .empty)
    (.node 15768411103 2437
    .empty
    .empty)))

private def compositeTree200 : CompositeWitnessTree :=
  (.node 15983273983 5693
    (.node 15982395391 127
    (.node 15981316333 103
    (.node 15979468927 61
    .empty
    .empty)
    .empty)
    (.node 15982538647 127
    .empty
    .empty))
    (.node 16546168831 73
    (.node 16525033471 463
    (.node 16106444447 101
    .empty
    .empty)
    .empty)
    (.node 16547451607 104347
    .empty
    .empty)))

private def compositeTree201 : CompositeWitnessTree :=
  (.node 17175680831 11887
    (.node 17045517343 131
    (.node 17043554431 331
    (.node 17043505663 251
    .empty
    .empty)
    .empty)
    (.node 17175680503 71
    (.node 17045521153 61
    .empty
    .empty)
    .empty))
    (.node 17177640967 67
    (.node 17176690693 263
    (.node 17175687167 5923
    .empty
    .empty)
    .empty)
    (.node 17177673727 73
    .empty
    .empty)))

private def compositeTree202 : CompositeWitnessTree :=
  (.node 17310654511 79
    (.node 17244552991 859
    (.node 17195462527 383
    (.node 17179738111 61
    .empty
    .empty)
    .empty)
    (.node 17265684511 5591
    .empty
    .empty))
    (.node 17313554431 101
    (.node 17313554143 38543
    (.node 17311257661 431
    .empty
    .empty)
    .empty)
    (.node 17313824767 53
    .empty
    .empty)))

private def compositeTree203 : CompositeWitnessTree :=
  (.node 12784238591 149
    (.node 9991880671 1657
    (.node 9720823807 3011
    (.node 9286596607 283
    compositeTree187
    compositeTree188)
    (.node 9854489053 103
    compositeTree189
    compositeTree190))
    (.node 11540594437 59393
    (.node 10737627253 13331
    compositeTree191
    compositeTree192)
    (.node 12314452321 53
    compositeTree193
    compositeTree194)))
    (.node 14236820341 21157
    (.node 13443761311 1091
    (.node 12883329013 101
    compositeTree195
    compositeTree196)
    (.node 13824425983 19571
    compositeTree197
    compositeTree198))
    (.node 17043473143 193
    (.node 15858701941 1171
    compositeTree199
    compositeTree200)
    (.node 17179737823 59
    compositeTree201
    compositeTree202))))

private def compositeTree204 : CompositeWitnessTree :=
  (.node 18473759113 83
    (.node 18152943607 65437
    (.node 17984651263 1187
    (.node 17411865607 653
    .empty
    .empty)
    .empty)
    (.node 18471691327 103
    (.node 18428090143 73
    .empty
    .empty)
    .empty))
    (.node 18576572071 37831
    (.node 18573197311 463
    (.node 18569796457 1171
    .empty
    .empty)
    .empty)
    (.node 18754610983 10909
    .empty
    .empty)))

private def compositeTree205 : CompositeWitnessTree :=
  (.node 19706552407 241
    (.node 19441647487 3911
    (.node 19441639423 241
    (.node 19187537041 223
    .empty
    .empty)
    .empty)
    (.node 19593635077 5399
    (.node 19593321463 449
    .empty
    .empty)
    .empty))
    (.node 19818593791 251
    (.node 19818516727 89273
    (.node 19708510207 281
    .empty
    .empty)
    .empty)
    (.node 19818594247 349
    .empty
    .empty)))

private def compositeTree206 : CompositeWitnessTree :=
  (.node 20085148687 409
    (.node 20010893311 971
    (.node 19983761407 131
    (.node 19872401407 4973
    .empty
    .empty)
    .empty)
    (.node 20017998463 271
    (.node 20015624191 38327
    .empty
    .empty)
    .empty))
    (.node 20736524287 43013
    (.node 20731892107 107
    (.node 20705705983 61
    .empty
    .empty)
    .empty)
    (.node 21393342463 53
    .empty
    .empty)))

private def compositeTree207 : CompositeWitnessTree :=
  (.node 23078305303 59
    (.node 22900915711 79
    (.node 22900903933 27793
    (.node 22824925183 379
    .empty
    .empty)
    .empty)
    (.node 22908808063 97
    .empty
    .empty))
    (.node 23622139507 173
    (.node 23622133567 1987
    (.node 23078404357 557
    .empty
    .empty)
    .empty)
    (.node 24595205143 2351
    .empty
    .empty)))

private def compositeTree208 : CompositeWitnessTree :=
  (.node 25565317423 311
    (.node 24695611393 7949
    (.node 24692905981 733
    (.node 24679237663 53173
    .empty
    .empty)
    .empty)
    (.node 24722747143 26849
    (.node 24695866903 401
    .empty
    .empty)
    .empty))
    (.node 25568477177 839
    (.node 25565331647 79
    (.node 25565331641 2389
    .empty
    .empty)
    .empty)
    (.node 25670188927 461
    .empty
    .empty)))

private def compositeTree209 : CompositeWitnessTree :=
  (.node 25769601023 4241
    (.node 25766518783 89
    (.node 25765412887 277
    (.node 25702694911 29959
    .empty
    .empty)
    .empty)
    (.node 25769601007 139
    (.node 25766633471 181
    .empty
    .empty)
    .empty))
    (.node 26322310381 135617
    (.node 26322235063 96289
    (.node 25769754613 10667
    .empty
    .empty)
    .empty)
    (.node 26325446431 117353
    .empty
    .empty)))

private def compositeTree210 : CompositeWitnessTree :=
  (.node 26944131763 479
    (.node 26483305087 71
    (.node 26479138303 9377
    (.node 26330267647 67477
    .empty
    .empty)
    .empty)
    (.node 26944131223 433
    (.node 26687635423 53
    .empty
    .empty)
    .empty))
    (.node 27917072383 647
    (.node 27864000013 3229
    (.node 27645476863 53
    .empty
    .empty)
    .empty)
    (.node 28146796543 1319
    .empty
    .empty)))

private def compositeTree211 : CompositeWitnessTree :=
  (.node 28477227007 61
    (.node 28470345727 5693
    (.node 28311357313 499
    (.node 28254748597 107
    .empty
    .empty)
    .empty)
    (.node 28477145533 80683
    .empty
    .empty))
    (.node 28697678311 269
    (.node 28554919807 367
    (.node 28554518527 191
    .empty
    .empty)
    .empty)
    (.node 29725567231 71
    .empty
    .empty)))

private def compositeTree212 : CompositeWitnessTree :=
  (.node 31711964341 311
    (.node 29796269311 401
    (.node 29792527823 101
    (.node 29788750213 191
    .empty
    .empty)
    .empty)
    (.node 31536822271 137
    (.node 30788351521 107
    .empty
    .empty)
    .empty))
    (.node 33088298071 1103
    (.node 32830609633 67
    (.node 31968833023 35797
    .empty
    .empty)
    .empty)
    (.node 33089095807 1607
    .empty
    .empty)))

private def compositeTree213 : CompositeWitnessTree :=
  (.node 34359670783 33773
    (.node 34353184807 89519
    (.node 34351361663 109
    (.node 33178951711 719
    .empty
    .empty)
    .empty)
    (.node 34355412991 131
    (.node 34355281951 53
    .empty
    .empty)
    .empty))
    (.node 34622515327 100769
    (.node 34621620223 47857
    (.node 34594095103 103
    .empty
    .empty)
    .empty)
    (.node 34627649527 2791
    .empty
    .empty)))

private def compositeTree214 : CompositeWitnessTree :=
  (.node 36854075263 127
    (.node 36305887231 677
    (.node 36305608693 61
    (.node 36247652383 32233
    .empty
    .empty)
    .empty)
    (.node 36654808831 131
    (.node 36305895421 1091
    .empty
    .empty)
    .empty))
    (.node 36938867087 59
    (.node 36938116297 4591
    (.node 36860766847 139
    .empty
    .empty)
    .empty)
    (.node 36939231103 709
    .empty
    .empty)))

private def compositeTree215 : CompositeWitnessTree :=
  (.node 37513559737 337
    (.node 36946854913 997
    (.node 36943429631 101
    (.node 36943428607 307
    .empty
    .empty)
    .empty)
    (.node 37148608711 71
    .empty
    .empty))
    (.node 38363475967 673
    (.node 38363162953 653
    (.node 38016991231 337
    .empty
    .empty)
    .empty)
    (.node 38379423793 114613
    .empty
    .empty)))

private def compositeTree216 : CompositeWitnessTree :=
  (.node 39411482623 653
    (.node 39191267047 101
    (.node 39184399207 167
    (.node 38885391367 373
    .empty
    .empty)
    .empty)
    (.node 39191464447 71
    (.node 39191276983 24109
    .empty
    .empty)
    .empty))
    (.node 39417012223 383
    (.node 39416479741 4937
    (.node 39416471551 59
    .empty
    .empty)
    .empty)
    (.node 39432445951 991
    .empty
    .empty)))

private def compositeTree217 : CompositeWitnessTree :=
  (.node 39927204607 9397
    (.node 39723446143 10837
    (.node 39723444223 8627
    (.node 39637220641 59
    .empty
    .empty)
    .empty)
    (.node 39728369341 229
    (.node 39728144383 107
    .empty
    .empty)
    .empty))
    (.node 40018640383 1039
    (.node 39943778117 181
    (.node 39939446017 59
    .empty
    .empty)
    .empty)
    (.node 40170297367 53
    .empty
    .empty)))

private def compositeTree218 : CompositeWitnessTree :=
  (.node 42784661287 2027
    (.node 41469083647 73
    (.node 41362110721 71249
    (.node 40801868287 104347
    .empty
    .empty)
    .empty)
    (.node 42617118727 131
    (.node 42381732857 97
    .empty
    .empty)
    .empty))
    (.node 45471276511 131
    (.node 45459666001 347
    (.node 43363130623 17729
    .empty
    .empty)
    .empty)
    (.node 45810120703 2111
    .empty
    .empty)))

private def compositeTree219 : CompositeWitnessTree :=
  (.node 47956074241 83
    (.node 46170545401 7253
    (.node 46170533791 53
    (.node 46162509823 857
    .empty
    .empty)
    .empty)
    (.node 47953076221 80953
    .empty
    .empty))
    (.node 49257518623 59
    (.node 49248886783 2131
    (.node 49181788741 787
    .empty
    .empty)
    .empty)
    (.node 49257765247 4889
    .empty
    .empty)))

private def compositeTree220 : CompositeWitnessTree :=
  (.node 29727888383 151
    (.node 24624442657 44917
    (.node 19859380591 439
    (.node 18756779911 599
    compositeTree204
    compositeTree205)
    (.node 21681565267 113
    compositeTree206
    compositeTree207))
    (.node 26330267581 73
    (.node 25671135103 73613
    compositeTree208
    compositeTree209)
    (.node 28251736333 107
    compositeTree210
    compositeTree211)))
    (.node 38379978487 101
    (.node 35097933823 89
    (.node 33095155711 149
    compositeTree212
    compositeTree213)
    (.node 36943347421 149
    compositeTree214
    compositeTree215))
    (.node 40488196663 73
    (.node 39637188511 101
    compositeTree216
    compositeTree217)
    (.node 45830319217 79
    compositeTree218
    compositeTree219))))

private def compositeTree221 : CompositeWitnessTree :=
  (.node 50316178567 4091
    (.node 49385811967 607
    (.node 49383078463 109819
    (.node 49358563327 223
    .empty
    .empty)
    .empty)
    (.node 49633338367 182239
    (.node 49391733823 107
    .empty
    .empty)
    .empty))
    (.node 51395976703 233
    (.node 51136552031 751
    (.node 50465865727 190759
    .empty
    .empty)
    .empty)
    (.node 51528039421 36857
    .empty
    .empty)))

private def compositeTree222 : CompositeWitnessTree :=
  (.node 51539202047 73061
    (.node 51533266937 5051
    (.node 51533242363 149
    (.node 51533053951 283
    .empty
    .empty)
    .empty)
    (.node 51539202031 211
    (.node 51533266943 93893
    .empty
    .empty)
    .empty))
    (.node 51539492863 1487
    (.node 51539213567 119653
    (.node 51539213471 383
    .empty
    .empty)
    .empty)
    (.node 51539509247 211
    .empty
    .empty)))

private def compositeTree223 : CompositeWitnessTree :=
  (.node 54865430527 1291
    (.node 53881634047 210601
    (.node 53375270911 349
    (.node 52658044927 107
    .empty
    .empty)
    .empty)
    (.node 54862544887 43133
    (.node 54817771543 149
    .empty
    .empty)
    .empty))
    (.node 55293404167 27617
    (.node 55286680837 79
    (.node 55136749567 4507
    .empty
    .empty)
    .empty)
    (.node 55297281223 113
    .empty
    .empty)))

private def compositeTree224 : CompositeWitnessTree :=
  (.node 55834574821 67
    (.node 55720646143 71
    (.node 55719579647 601
    (.node 55719579263 593
    .empty
    .empty)
    .empty)
    (.node 55827679231 213589
    .empty
    .empty))
    (.node 56507992063 139
    (.node 56507982367 59
    (.node 56123671447 97
    .empty
    .empty)
    .empty)
    (.node 56953929727 487
    .empty
    .empty)))

private def compositeTree225 : CompositeWitnessTree :=
  (.node 61572652831 271
    (.node 59444756863 313
    (.node 59126800351 131
    (.node 58561912831 199
    .empty
    .empty)
    .empty)
    (.node 59592671101 151
    (.node 59579295583 167
    .empty
    .empty)
    .empty))
    (.node 64429029871 181
    (.node 63436466503 421
    (.node 63073941901 113
    .empty
    .empty)
    .empty)
    (.node 65661185503 20549
    .empty
    .empty)))

private def compositeTree226 : CompositeWitnessTree :=
  (.node 68706369631 139
    (.node 66190180351 421
    (.node 66184675327 53
    (.node 66178284511 227
    .empty
    .empty)
    .empty)
    (.node 66646175191 127
    (.node 66370154623 337
    .empty
    .empty)
    .empty))
    (.node 68984551423 643
    (.node 68719345663 20897
    (.node 68710563871 373
    .empty
    .empty)
    .empty)
    (.node 69062738047 1783
    .empty
    .empty)))

private def compositeTree227 : CompositeWitnessTree :=
  (.node 69647462431 102539
    (.node 69254118403 59
    (.node 69243676687 409
    (.node 69243610651 317
    .empty
    .empty)
    .empty)
    (.node 69256337407 137
    (.node 69254217727 127
    .empty
    .empty)
    .empty))
    (.node 72610742263 283
    (.node 71925432703 32203
    (.node 71376291967 61
    .empty
    .empty)
    .empty)
    (.node 72611773951 1999
    .empty
    .empty)))

private def compositeTree228 : CompositeWitnessTree :=
  (.node 73876373503 245527
    (.node 73594040017 233
    (.node 73309616143 9173
    (.node 73296192751 647
    .empty
    .empty)
    .empty)
    (.node 73874832673 1153
    .empty
    .empty))
    (.node 73893709831 97
    (.node 73880434687 61
    (.node 73877728303 157
    .empty
    .empty)
    .empty)
    (.node 73895247871 2711
    .empty
    .empty)))

private def compositeTree229 : CompositeWitnessTree :=
  (.node 79274369023 13841
    (.node 78824342353 11987
    (.node 78383151103 101
    (.node 77766589951 5333
    .empty
    .empty)
    .empty)
    (.node 78832992253 8641
    (.node 78824401153 503
    .empty
    .empty)
    .empty))
    (.node 79437008257 61
    (.node 79274377183 122131
    (.node 79274376991 71
    .empty
    .empty)
    .empty)
    (.node 79489605631 7193
    .empty
    .empty)))

private def compositeTree230 : CompositeWitnessTree :=
  (.node 91620245503 59
    (.node 85234237447 18223
    (.node 82946097151 673
    (.node 82933054663 857
    .empty
    .empty)
    .empty)
    (.node 86726261071 93179
    (.node 85420031491 449
    .empty
    .empty)
    .empty))
    (.node 92330522623 103
    (.node 92324843551 349
    (.node 91653231541 191
    .empty
    .empty)
    .empty)
    (.node 92341615231 53
    .empty
    .empty)))

private def compositeTree231 : CompositeWitnessTree :=
  (.node 98507141911 9857
    (.node 95906168431 4723
    (.node 94489280467 71719
    (.node 94489280383 53
    .empty
    .empty)
    .empty)
    (.node 98503692541 229
    (.node 95906168447 103
    .empty
    .empty)
    .empty))
    (.node 98705088511 739
    (.node 98704711933 653
    (.node 98515624447 2383
    .empty
    .empty)
    .empty)
    (.node 98717130751 113
    .empty
    .empty)))

private def compositeTree232 : CompositeWitnessTree :=
  (.node 100931538943 79
    (.node 100930961311 11927
    (.node 100913250301 54181
    (.node 99828643903 359
    .empty
    .empty)
    .empty)
    (.node 100930961407 109
    .empty
    .empty))
    (.node 102809970751 29959
    (.node 102791954431 173
    (.node 102680755711 3259
    .empty
    .empty)
    .empty)
    (.node 102810779647 77617
    .empty
    .empty)))

private def compositeTree233 : CompositeWitnessTree :=
  (.node 105316089511 67
    (.node 103066632127 79
    (.node 103066533887 233
    (.node 103062437887 797
    .empty
    .empty)
    .empty)
    (.node 103079215103 53
    (.node 103078404031 1531
    .empty
    .empty)
    .empty))
    (.node 106730995213 52727
    (.node 106505579281 1823
    (.node 105935904127 19507
    .empty
    .empty)
    .empty)
    (.node 106750803967 661
    .empty
    .empty)))

private def compositeTree234 : CompositeWitnessTree :=
  (.node 110581274623 191
    (.node 109731381247 273073
    (.node 109711288831 83
    (.node 107763268051 230081
    .empty
    .empty)
    .empty)
    (.node 110568540847 109
    .empty
    .empty))
    (.node 111668271103 461
    (.node 111439159291 53
    (.node 110594883583 97
    .empty
    .empty)
    .empty)
    (.node 111713518087 71261
    .empty
    .empty)))

private def compositeTree235 : CompositeWitnessTree :=
  (.node 119158591093 1913
    (.node 114790709941 349
    (.node 113322355711 6689
    (.node 113322343843 53
    .empty
    .empty)
    .empty)
    (.node 118253600767 80909
    (.node 117989271871 70373
    .empty
    .empty)
    .empty))
    (.node 126147288991 653
    (.node 123153406087 499
    (.node 119185077247 208213
    .empty
    .empty)
    .empty)
    (.node 126147289087 163
    .empty
    .empty)))

private def compositeTree236 : CompositeWitnessTree :=
  (.node 132364461727 59
    (.node 132356383231 167
    (.node 128845707007 41357
    (.node 127875334141 641
    .empty
    .empty)
    .empty)
    (.node 132356569087 139
    .empty
    .empty))
    (.node 132380557303 79
    (.node 132380244103 46811
    (.node 132369342463 79
    .empty
    .empty)
    .empty)
    (.node 136340238367 210437
    .empty
    .empty)))

private def compositeTree237 : CompositeWitnessTree :=
  (.node 75932617087 331
    (.node 57883705471 6971
    (.node 51539607527 1667
    (.node 51530825791 113
    compositeTree221
    compositeTree222)
    (.node 55297595167 2081
    compositeTree223
    compositeTree224))
    (.node 69063398407 79
    (.node 66100133887 2129
    compositeTree225
    compositeTree226)
    (.node 72611790847 61
    compositeTree227
    compositeTree228)))
    (.node 103061651551 109
    (.node 94489010131 80513
    (.node 82812397783 161411
    compositeTree229
    compositeTree230)
    (.node 98784053503 79
    compositeTree231
    compositeTree232))
    (.node 113015988223 107
    (.node 106787784127 89
    compositeTree233
    compositeTree234)
    (.node 127358991967 163
    compositeTree235
    compositeTree236))))

private def compositeTree238 : CompositeWitnessTree :=
  (.node 137437642753 89
    (.node 137421127807 619
    (.node 137405497343 97
    (.node 137405497331 151
    .empty
    .empty)
    .empty)
    (.node 137421914143 7817
    (.node 137421651967 28627
    .empty
    .empty)
    .empty))
    (.node 145223548927 503
    (.node 138490145407 2953
    (.node 137438953471 223
    .empty
    .empty)
    .empty)
    (.node 147443067391 71
    .empty
    .empty)))

private def compositeTree239 : CompositeWitnessTree :=
  (.node 151865234167 84463
    (.node 147790486903 79
    (.node 147772551461 3511
    (.node 147760873471 1091
    .empty
    .empty)
    .empty)
    (.node 148612287013 71
    (.node 148585544671 89527
    .empty
    .empty)
    .empty))
    (.node 156730170391 16139
    (.node 155541565471 89
    (.node 153453903871 409
    .empty
    .empty)
    .empty)
    (.node 156737596831 331691
    .empty
    .empty)))

private def compositeTree240 : CompositeWitnessTree :=
  (.node 158529504967 941
    (.node 157665886207 2887
    (.node 157647110143 71
    (.node 156765857791 127
    .empty
    .empty)
    .empty)
    (.node 157665918967 619
    (.node 157665918847 9377
    .empty
    .empty)
    .empty))
    (.node 158912574871 6607
    (.node 158548882567 653
    (.node 158548754173 110023
    .empty
    .empty)
    .empty)
    (.node 158913335221 367
    .empty
    .empty)))

private def compositeTree241 : CompositeWitnessTree :=
  (.node 164158916413 9173
    (.node 159757784071 181
    (.node 159708818431 9007
    (.node 158913789877 198571
    .empty
    .empty)
    .empty)
    (.node 160124993023 67
    .empty
    .empty))
    (.node 170472617983 103
    (.node 165878739043 241
    (.node 164158996543 2153
    .empty
    .empty)
    .empty)
    (.node 184649676097 99089
    .empty
    .empty)))

private def compositeTree242 : CompositeWitnessTree :=
  (.node 197007570943 2663
    (.node 191788711423 373
    (.node 188977068541 347
    (.node 184683241471 97
    .empty
    .empty)
    .empty)
    (.node 196738888831 1759
    (.node 195491790847 1801
    .empty
    .empty)
    .empty))
    (.node 197409047293 109
    (.node 197031060991 173
    (.node 197014471711 28961
    .empty
    .empty)
    .empty)
    (.node 197433713023 179
    .empty
    .empty)))

private def compositeTree243 : CompositeWitnessTree :=
  (.node 206132953087 2237
    (.node 206124482623 131
    (.node 204547817423 179
    (.node 201264714271 28547
    .empty
    .empty)
    .empty)
    (.node 206124873727 167
    (.node 206124867583 223211
    .empty
    .empty)
    .empty))
    (.node 210642140671 1213
    (.node 206156854271 103
    (.node 206156808191 1151
    .empty
    .empty)
    .empty)
    (.node 211373459893 16693
    .empty
    .empty)))

private def compositeTree244 : CompositeWitnessTree :=
  (.node 225174372223 20333
    (.node 221163603967 3259
    (.node 213501083647 211
    (.node 213461990431 21821
    .empty
    .empty)
    .empty)
    (.node 224494685791 44843
    (.node 221189128183 304961
    .empty
    .empty)
    .empty))
    (.node 226031975713 347
    (.node 226031929471 139
    (.node 225942948991 79
    .empty
    .empty)
    .empty)
    (.node 227787692113 3217
    .empty
    .empty)))

private def compositeTree245 : CompositeWitnessTree :=
  (.node 262644882943 72221
    (.node 255718326271 139
    (.node 237705734143 42293
    (.node 233718093823 223
    .empty
    .empty)
    .empty)
    (.node 255750668287 281
    .empty
    .empty))
    (.node 274827567103 677
    (.node 274810994663 7681
    (.node 264761114623 15731
    .empty
    .empty)
    .empty)
    (.node 274875736063 79
    .empty
    .empty)))

private def compositeTree246 : CompositeWitnessTree :=
  (.node 289981594621 257
    (.node 276752758783 197
    (.node 276301151743 571
    (.node 276253593631 2663
    .empty
    .empty)
    .empty)
    (.node 276991541251 107
    (.node 276980301823 58271
    .empty
    .empty)
    .empty))
    (.node 295580991487 773
    (.node 295580145823 35023
    (.node 293184771007 79
    .empty
    .empty)
    .empty)
    (.node 297171091453 128291
    .empty
    .empty)))

private def compositeTree247 : CompositeWitnessTree :=
  (.node 317486969983 1627
    (.node 315272441863 443
    (.node 313531715437 7949
    (.node 313493143423 2153
    .empty
    .empty)
    .empty)
    (.node 317097507967 73
    (.node 315459510271 1277
    .empty
    .empty)
    .empty))
    (.node 317958422527 11071
    (.node 317827579903 1439
    (.node 317788479487 15131
    .empty
    .empty)
    .empty)
    (.node 330918821887 131
    .empty
    .empty)))

private def compositeTree248 : CompositeWitnessTree :=
  (.node 383624673791 79
    (.node 369364281343 277
    (.node 369232446721 179
    (.node 366414659581 59
    .empty
    .empty)
    .empty)
    (.node 369460218263 101
    (.node 369364363903 1721
    .empty
    .empty)
    .empty))
    (.node 390981554077 406037
    (.node 390980598727 1543
    (.node 390933616981 223
    .empty
    .empty)
    .empty)
    (.node 390984630271 1237
    .empty
    .empty)))

private def compositeTree249 : CompositeWitnessTree :=
  (.node 403675578433 163
    (.node 394062497791 751
    (.node 394014770047 38047
    (.node 393523370263 113089
    .empty
    .empty)
    .empty)
    (.node 403653001207 8807
    .empty
    .empty))
    (.node 409095634847 373
    (.node 409095110653 89
    (.node 403723845247 2221
    .empty
    .empty)
    .empty)
    (.node 411243118591 59
    .empty
    .empty)))

private def compositeTree250 : CompositeWitnessTree :=
  (.node 446854072351 162709
    (.node 430121946391 647
    (.node 421284280831 1901
    (.node 412316073853 4903
    .empty
    .empty)
    .empty)
    (.node 444858177793 61
    (.node 442378268677 13291
    .empty
    .empty)
    .empty))
    (.node 476707684351 148303
    (.node 471761180353 389
    (.node 456878715967 103
    .empty
    .empty)
    .empty)
    (.node 476740308991 224131
    .empty
    .empty)))

private def compositeTree251 : CompositeWitnessTree :=
  (.node 529457347423 67
    (.node 511501328383 131
    (.node 507415041031 211
    (.node 492613624351 139
    .empty
    .empty)
    .empty)
    (.node 529453774021 9349
    (.node 511501336447 467
    .empty
    .empty)
    .empty))
    (.node 549751611391 18583
    (.node 549684510853 1451
    (.node 549655150591 18719
    .empty
    .empty)
    .empty)
    (.node 553505521663 6121
    .empty
    .empty)))

private def compositeTree252 : CompositeWitnessTree :=
  (.node 594450317311 367
    (.node 594342313777 173431
    (.node 580889739103 40357
    (.node 553960598143 67
    .empty
    .empty)
    .empty)
    (.node 594448134913 1489
    (.node 594377185663 17387
    .empty
    .empty)
    .empty))
    (.node 627063431167 18041
    (.node 614079655927 491
    (.node 607460936671 53
    .empty
    .empty)
    .empty)
    (.node 629236218823 109
    .empty
    .empty)))

private def compositeTree253 : CompositeWitnessTree :=
  (.node 635653340887 25469
    (.node 634195530271 72953
    (.node 630672326653 1291
    (.node 630672195583 107
    .empty
    .empty)
    .empty)
    (.node 635576655871 56671
    .empty
    .empty))
    (.node 732828925951 53
    (.node 727354656031 3229
    (.node 639480359191 67
    .empty
    .empty)
    .empty)
    (.node 738732261031 1543
    .empty
    .empty)))

private def compositeTree254 : CompositeWitnessTree :=
  (.node 274877120383 1511
    (.node 184682135167 1429
    (.node 156765068077 3571
    (.node 147752465191 367
    compositeTree238
    compositeTree239)
    (.node 158913335263 109
    compositeTree240
    compositeTree241))
    (.node 211825041943 97
    (.node 197543247871 2099
    compositeTree242
    compositeTree243)
    (.node 227817163537 7333
    compositeTree244
    compositeTree245)))
    (.node 412264300543 179
    (.node 366414462943 659
    (.node 313475193631 32423
    compositeTree246
    compositeTree247)
    (.node 393477777631 61
    compositeTree248
    compositeTree249))
    (.node 553959547051 370571
    (.node 492613392223 194101
    compositeTree250
    compositeTree251)
    (.node 630663675391 449
    compositeTree252
    compositeTree253))))

private def compositeTree255 : CompositeWitnessTree :=
  (.node 789637695487 70901
    (.node 781967163391 1097
    (.node 767249347583 197
    (.node 767249347453 220673
    .empty
    .empty)
    .empty)
    (.node 788120297983 89
    (.node 787987428847 59
    .empty
    .empty)
    .empty))
    (.node 790267741183 357611
    (.node 790129255423 1699
    (.node 789737111551 613
    .empty
    .empty)
    .empty)
    (.node 807447690463 401
    .empty
    .empty)))

private def compositeTree256 : CompositeWitnessTree :=
  (.node 824632147711 233
    (.node 824531877823 269
    (.node 824499494911 292661
    (.node 818190221311 149
    .empty
    .empty)
    .empty)
    (.node 824631885823 89
    (.node 824627232511 53
    .empty
    .empty)
    .empty))
    (.node 877800718303 433
    (.node 877800587263 71
    (.node 854358006583 521
    .empty
    .empty)
    .empty)
    (.node 882187993087 223
    .empty
    .empty)))

private def compositeTree257 : CompositeWitnessTree :=
  (.node 1022873305087 331
    (.node 898784043007 677
    (.node 884694466687 95189
    (.node 884654415871 311
    .empty
    .empty)
    .empty)
    (.node 985168238401 503
    (.node 898792177201 229
    .empty
    .empty)
    .empty))
    (.node 1099301914111 19427
    (.node 1090787483647 61
    (.node 1061726455807 331
    .empty
    .empty)
    .empty)
    (.node 1099371118591 1423
    .empty
    .empty)))

private def compositeTree258 : CompositeWitnessTree :=
  (.node 1227999253801 127
    (.node 1182323965951 269
    (.node 1181997287551 1321
    (.node 1177504640287 127
    .empty
    .empty)
    .empty)
    (.node 1188684357373 97613
    .empty
    .empty))
    (.node 1254120545791 383
    (.node 1253996232703 983
    (.node 1244265439231 109
    .empty
    .empty)
    .empty)
    (.node 1254126861751 491
    .empty
    .empty)))

private def compositeTree259 : CompositeWitnessTree :=
  (.node 1271307819007 61
    (.node 1268390034943 271
    (.node 1268390031871 61
    (.node 1261838040823 727241
    .empty
    .empty)
    .empty)
    (.node 1271300278111 2579
    (.node 1270997009707 6247
    .empty
    .empty)
    .empty))
    (.node 1563734467927 331
    (.node 1511828486143 149
    (.node 1323588368383 283
    .empty
    .empty)
    .empty)
    (.node 1563938521087 1811
    .empty
    .empty)))

private def compositeTree260 : CompositeWitnessTree :=
  (.node 1644972474367 571
    (.node 1588384108543 277
    (.node 1580345982847 59
    (.node 1576248487201 251
    .empty
    .empty)
    .empty)
    (.node 1644967768063 5171
    (.node 1642942398463 704303
    .empty
    .empty)
    .empty))
    (.node 1724429367007 227
    (.node 1708008669181 1511
    (.node 1694931525631 1049
    .empty
    .empty)
    .empty)
    (.node 1755702067423 67
    .empty
    .empty)))

private def compositeTree261 : CompositeWitnessTree :=
  (.node 2029660164127 181
    (.node 1892057612287 378823
    (.node 1891708641343 211663
    (.node 1769526493183 805061
    .empty
    .empty)
    .empty)
    (.node 2018356625407 90703
    (.node 1906829164543 553193
    .empty
    .empty)
    .empty))
    (.node 2117815096087 137
    (.node 2045998260223 70667
    (.node 2045596297951 38377
    .empty
    .empty)
    .empty)
    (.node 2118084877057 71
    .empty
    .empty)))

private def compositeTree262 : CompositeWitnessTree :=
  (.node 2207302738951 1051
    (.node 2199006478303 26627
    (.node 2198746431487 61
    (.node 2198740140823 24169
    .empty
    .empty)
    .empty)
    (.node 2199023255551 13367
    .empty
    .empty))
    (.node 2507801608183 67
    (.node 2364173975551 97
    (.node 2216136015871 93103
    .empty
    .empty)
    .empty)
    (.node 2542306623487 2539
    .empty
    .empty)))

private def compositeTree263 : CompositeWitnessTree :=
  (.node 3158948446207 33721
    (.node 3151949715391 53
    (.node 2931317276413 197
    (.node 2909418624127 31387
    .empty
    .empty)
    .empty)
    (.node 3152505995263 3557
    (.node 3152231547391 277
    .empty
    .empty)
    .empty))
    (.node 3415391846653 61
    (.node 3415391846623 281
    (.node 3220235428351 73
    .empty
    .empty)
    .empty)
    (.node 3416007565063 293
    .empty
    .empty)))

private def compositeTree264 : CompositeWitnessTree :=
  (.node 3805526056141 251
    (.node 3573405759487 53
    (.node 3539053051903 2441
    (.node 3440975571133 1306667
    .empty
    .empty)
    .empty)
    (.node 3747584613697 59
    (.node 3616511611423 73
    .empty
    .empty)
    .empty))
    (.node 4091216981503 16453
    (.node 4059262091263 102533
    (.node 4059254348833 251
    .empty
    .empty)
    .empty)
    (.node 4236138213121 3571
    .empty
    .empty)))

private def compositeTree265 : CompositeWitnessTree :=
  (.node 4710252180097 151
    (.node 4398012891133 4421
    (.node 4398012882943 2297
    (.node 4397509640191 503
    .empty
    .empty)
    .empty)
    (.node 4420818427903 53
    (.node 4398012956671 311
    .empty
    .empty)
    .empty))
    (.node 5045367941377 5813
    (.node 4729295863807 317771
    (.node 4729282333183 67189
    .empty
    .empty)
    .empty)
    (.node 5073560127487 863
    .empty
    .empty)))

private def compositeTree266 : CompositeWitnessTree :=
  (.node 6595996024831 1457891
    (.node 6254937871711 2207
    (.node 5863695448063 53
    (.node 5862634553311 863
    .empty
    .empty)
    .empty)
    (.node 6304993948807 659
    .empty
    .empty))
    (.node 8118508697671 1074299
    (.node 7551313841023 1531
    (.node 7149665157631 97
    .empty
    .empty)
    .empty)
    (.node 8182385191807 192601
    .empty
    .empty)))

private def compositeTree267 : CompositeWitnessTree :=
  (.node 9509477020447 131
    (.node 8796093022207 431
    (.node 8796023816191 20333
    (.node 8471325450751 7069
    .empty
    .empty)
    .empty)
    (.node 9509474859007 1297
    (.node 9455978300413 757
    .empty
    .empty)
    .empty))
    (.node 12608926189567 3067
    (.node 11727390900223 1875833
    (.node 9825274492927 107
    .empty
    .empty)
    .empty)
    (.node 12608950239103 719
    .empty
    .empty)))

private def compositeTree268 : CompositeWitnessTree :=
  (.node 15222104224567 73
    (.node 14114237088961 12853
    (.node 14044809396223 118163
    (.node 13157369775103 723263
    .empty
    .empty)
    .empty)
    (.node 14153620127743 241
    .empty
    .empty))
    (.node 20294240509951 239
    (.node 17592152489983 67
    (.node 17589832533073 958289
    .empty
    .empty)
    .empty)
    (.node 23636613791743 13997
    .empty
    .empty)))

private def compositeTree269 : CompositeWitnessTree :=
  (.node 40681813827583 59233
    (.node 33885301803007 83
    (.node 26319559589887 83
    (.node 25414145736703 34231
    .empty
    .empty)
    .empty)
    (.node 40681813704703 109
    (.node 39301097971711 2053
    .empty
    .empty)
    .empty))
    (.node 52767867551743 1889
    (.node 51676979396023 1591237
    (.node 50045800019143 199
    .empty
    .empty)
    .empty)
    (.node 52767966101503 225263
    .empty
    .empty)))

private def compositeTree270 : CompositeWitnessTree :=
  (.node 70368188432383 73523
    (.node 70355857178623 269
    (.node 67770603605983 89
    (.node 60872812232731 113
    .empty
    .empty)
    .empty)
    (.node 70359885807487 7129
    .empty
    .empty))
    (.node 211058849349631 16903
    (.node 161452115099647 32299
    (.node 140737488355327 2351
    .empty
    .empty)
    .empty)
    (.node 562949953421311 127
    .empty
    .empty)))

private def compositeTree271 : CompositeWitnessTree :=
  (.node 2542615637983 2741
    (.node 1254130449841 67
    (.node 884601257983 12959
    (.node 818087223427 139
    compositeTree255
    compositeTree256)
    (.node 1099411226623 229
    compositeTree257
    compositeTree258))
    (.node 1769513074711 59
    (.node 1576118779903 181
    compositeTree259
    compositeTree260)
    (.node 2198603795461 107
    compositeTree261
    compositeTree262)))
    (.node 8246125248511 131
    (.node 4397241073663 401
    (.node 3416017334263 40801
    compositeTree263
    compositeTree264)
    (.node 5454388930453 109
    compositeTree265
    compositeTree266))
    (.node 25268406255607 733
    (.node 12634203127807 7547
    compositeTree267
    compositeTree268)
    (.node 52767968174083 195479
    compositeTree269
    compositeTree270))))

private def compositeTree272 : CompositeWitnessTree :=
  (.node 991091743 4679
    (.node 48192901 137
    (.node 4886911 59
    (.node 845311 887
    compositeTree16
    compositeTree33)
    (.node 17998423 1619
    compositeTree50
    compositeTree67))
    (.node 230965243 103
    (.node 100651007 6761
    compositeTree84
    compositeTree101)
    (.node 518488063 1367
    compositeTree118
    compositeTree135)))
    (.node 17314084351 199
    (.node 3963943537 769
    (.node 1955555527 2683
    compositeTree152
    compositeTree169)
    (.node 8656777081 1699
    compositeTree186
    compositeTree203))
    (.node 136364168977 569
    (.node 49257809287 163
    compositeTree220
    compositeTree237)
    (.node 738732921853 78437
    compositeTree254
    compositeTree271))))

def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    CompositeWitnessTree.certifies v compositeTree272

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 5).filter (fun j => (3 ^ j * S) % 3 ^ 5 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- Select the least live candidate in one scan. Since it is least, all
remaining live candidates are strictly above it. -/
def firstLive (X Y : List ℕ) (_ : ℕ) (l : List ℕ) : Option (ℕ × List ℕ) :=
  match minOpt (l.filter fun v => !dead X Y v) with
  | none => none
  | some v => some (v, l.filter fun w => Nat.blt v w)

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

def tailFloor (N : ℕ) : ℕ :=
  max N (if 524288 ≤ N then 2147483647
    else if 131072 ≤ N then 524287
    else if 8192 ≤ N then 131071
    else if 128 ≤ N then 8191
    else if 32 ≤ N then 127
    else if 8 ≤ N then 31
    else N)

private lemma le_tailFloor (N : ℕ) : N ≤ tailFloor N := le_max_left _ _

private theorem not_prime_of_numeric_divisor {p d : ℕ} (h1 : 1 < d) (h2 : d < p)
    (hd : d ∣ p) : ¬ p.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

set_option maxRecDepth 4096 in
private theorem mersenne_small : ∀ k : Fin 31,
    let p := (2 : ℕ)^k.val - 1
    p ∈ ({3,7,31,127,8191,131071,524287} : Finset ℕ) ∨ ¬p.Prime := by
  intro k
  fin_cases k
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 15) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 63) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 255) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 511) (d := 7) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 1023) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 2047) (d := 23) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 4095) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 16383) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 32767) (d := 7) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 65535) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 262143) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 1048575) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 2097151) (d := 7) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 4194303) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 8388607) (d := 47) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 16777215) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 33554431) (d := 31) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 67108863) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 134217727) (d := 7) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 268435455) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 536870911) (d := 233) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 1073741823) (d := 3) (by decide) (by decide) (by decide))

private theorem tailFloor_le_of_mersenne {N p : ℕ} (hp : p.Prime)
    (hN : N ≤ p) (hk : ∃ k : ℕ, p+1 = 2^k) : tailFloor N ≤ p := by
  obtain ⟨k, hk⟩ := hk
  have hclass : 2147483647 ≤ p ∨
      p ∈ ({3,7,31,127,8191,131071,524287} : Finset ℕ) := by
    by_cases hlarge : 31 ≤ k
    · have hpw : (2 : ℕ)^31 ≤ 2^k := Nat.pow_le_pow_right (by decide) hlarge
      norm_num at hpw
      omega
    · have hp' := mersenne_small ⟨k, by omega⟩
      change ((2 : ℕ)^k-1) ∈ ({3,7,31,127,8191,131071,524287} : Finset ℕ) ∨
        ¬ ((2 : ℕ)^k-1).Prime at hp'
      rw [← hk, Nat.add_sub_cancel] at hp'
      exact Or.inr (hp'.resolve_right (by simpa using hp))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hclass
  unfold tailFloor
  apply max_le hN
  split_ifs <;> omega

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S) * (tailFloor N + 1))
      (2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (tailFloor N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · exact witness_not_prime hp compositeTree272

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l := by
  intro f l y r h
  unfold firstLive at h
  split at h
  · simp at h
  · rename_i v hv
    obtain ⟨hvmem, hvmin⟩ := minOpt_some _ v hv
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hvl, hvdead⟩ := List.mem_filter.mp hvmem
    have live (w : ℕ) (hw : w ∈ l) (hwd : dead X Y w = false) :
        w ∈ l.filter (fun u => !dead X Y u) :=
      List.mem_filter.mpr ⟨hw, by simp [hwd]⟩
    refine ⟨hvl, by simpa using hvdead, ?_, ?_, ?_⟩
    · intro w hw hwd
      exact hvmin w (live w hw hwd)
    · intro w hw hwd hne
      have hle := hvmin w (live w hw hwd)
      apply List.mem_filter.mpr
      refine ⟨hw, ?_⟩
      rw [Nat.blt_eq]
      omega
    · intro w hw
      exact (List.mem_filter.mp hw).1

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true := by
  intro f l _ h v hv
  unfold firstLive at h
  split at h
  · rename_i hn
    cases hd : dead X Y v with
    | true => rfl
    | false =>
      have hv' : v ∈ l.filter (fun w => !dead X Y w) :=
        List.mem_filter.mpr ⟨hv, by simp [hd]⟩
      rw [minOpt_none _ hn] at hv'
      exact (List.not_mem_nil hv').elim
  · simp at h

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ E * (tailFloor N + 1) <
      2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (tailFloor N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((tailFloor N : ℚ) + 1) / ((tailFloor N : ℚ) - 3)) < 2 := by
  have hM := le_tailFloor N
  have hNq : (5 : ℚ) ≤ N := by exact_mod_cast hN
  have hMq : (5 : ℚ) ≤ tailFloor N := by exact_mod_cast (hN.trans hM)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hN1 : (0 : ℚ) < (N : ℚ) - 1 := by linarith
  have hM3 : (0 : ℚ) < (tailFloor N : ℚ) - 3 := by linarith
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast [Nat.cast_sub (by omega : 1 ≤ N),
    Nat.cast_sub (show 3 ≤ tailFloor N by omega)] at hq
  have hfrac :
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
          (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
          (((tailFloor N : ℚ) + 1) / ((tailFloor N : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((N : ℚ) + 1) ^ E * ((tailFloor N : ℚ) + 1)) /
      ((2 : ℚ) ^ 64 * 243 * Pi * ((N : ℚ) - 1) ^ E * ((tailFloor N : ℚ) - 3)) := by
    rw [div_pow]
    field_simp [ne_of_gt hPiq, ne_of_gt hN1, ne_of_gt hM3]
    <;> ring
  rw [hfrac, div_lt_iff₀ (by positivity)]
  nlinarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X) * (tailFloor N + 1) <
    2 * 2 ^ 64 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (tailFloor N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((tailFloor N : ℚ) + 1) / ((tailFloor N : ℚ) - 3) := by
    refine tail_bound _ _ (tailFloor N) rfl (by have := le_tailFloor N; omega)
      (fun q hq => by
        have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact tailFloor_le_of_mersenne (C.hP q (hRP q hqR)).1 (hQN q (hRQ q hqR)) (hpow q hq))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((tailFloor N : ℚ) + 1) / ((tailFloor N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ tailFloor N := by exact_mod_cast (hN5.trans (le_tailFloor N))
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * ((((tailFloor N : ℕ) : ℚ) + 1) / (((tailFloor N : ℕ) : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * ((((tailFloor N : ℕ) : ℚ) + 1) / (((tailFloor N : ℕ) : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          ((((tailFloor N : ℕ) : ℚ) + 1) / (((tailFloor N : ℕ) : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            ((((tailFloor N : ℕ) : ℚ) + 1) / (((tailFloor N : ℕ) : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- Each step consumes a base-four digit. The digit determines whether to
verify a weight contradiction, advance the window, split on a candidate,
or use a previously certified state. The residual code is passed from the
inclusion branch to the exclusion branch. -/
def replay (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → ℕ → Option ℕ
  | 0, _, _, _, _, _, _, _, _ => none
  | f + 1, X, Y, N, O, S, Pi, l, code =>
    match code % 4 with
    | 0 => if upOkA Pi S || lowOkA O S Pi N then some (code / 4) else none
    | 1 =>
      match firstLive X Y (l.length + 1) l with
      | none => replay holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1)) (code / 4)
      | some _ => none
    | 2 =>
      match firstLive X Y (l.length + 1) l with
      | none => none
      | some (y, r) =>
        match replay holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) (code / 4) with
        | none => none
        | some rest => replay holes f X (y :: Y) N O S Pi r rest
    | _ => if holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N)
        then some (code / 4) else none

theorem replay_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ) (code output : ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      replay holes f X Y N O S Pi l code = some output → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [replay] at h
  | f + 1, X, Y, N, O, S, Pi, l, code, output, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold replay at h
    split at h
    · split at h
      · rename_i hstop
        rcases Bool.or_eq_true.mp hstop with hu | hl
        · exact up_kill C hs hu
        · exact low_kill C hs hl
      · simp at h
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine replay_sound C holes hh f X Y (2 * N - 1) _ _ _ _ _ _ rfl rfl rfl (by omega)
          (fun v hv _ => hv) (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · simp at h
    · split at h
      · simp at h
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        split at h
        · simp at h
        · rename_i rest hleft
          by_cases hy : y ∈ P
          · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
              unfold cands
              rw [opens_cons]
              rfl
            exact replay_sound C holes hh f (y :: X) Y y _ _ _ _ _ _
              (opens_cons y X).symm rfl rfl hy1
              (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) hleft (incl hs' hy hyX)
          · exact replay_sound C holes hh f X (y :: Y) N _ _ _ _ _ _ rfl rfl rfl hN1
              (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
              (fun v hv => hII v (hsub v hv)) h (excl hs hy)
    · split at h
      · rename_i hstop
        rw [List.any_eq_true] at hstop
        obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := hstop
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        exact hh _ _ _ hmem hs
      · simp at h

theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ)
    (N : ℕ) (code : ℕ) (hN : 1 ≤ N)
    (h : replay holes f X Y N (opens X) (succProd X) X.prod (cands X N) code = some 0) :
    St P X Y N → False :=
  replay_sound C holes hh f X Y N _ _ _ _ code 0 rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

-- Each closed subsearch is certified independently.


def x0 : List ℕ := [541, 271, 43, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y0 : List ℕ := [3847, 3181, 1663, 1117, 127, 103, 73, 67, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c0 : replay [] 1501 x0 y0 2161
    (opens x0) (succProd x0) x0.prod (cands x0 2161)
    1475991751479665690943050545367664213097627602052368708529476994439169793992286853469002531372155435845987227611976341305369976362671850453474111693714061405060506317629134652082343800273300543379644013726642827575313179948592606010438479065518788469784208420509199788818853738743607296231759576428683671476214735601041514054717187360579572493082183185836493782376803249667682677885286914068777405377845519298454117286546723959867361217743847942532923718508005699673698727308254894421852941756751675221593578879427744696736356435158325122416200874366648906286277155247436337585954655153673970445543926991920859954122202628278413386330303389465312686982206791653937859759486433836995235478015577183232215412794564724204713 = some 0 := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 2161 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c0

def x1 : List ℕ := [4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y1 : List ℕ := [3289087, 1737691, 524221, 149503, 69247, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c1 : replay [] 1501 x1 y1 4194271
    (opens x1) (succProd x1) x1.prod (cands x1 4194271)
    14515192939605805554941137894181446650906148696427081874295729979557101851113212381872765257358323628499455113359351017139360701102216265256159126979477880341235320761977010613552669247785312789018728785569632064866482744566099577295329044078941259383044052093080742858447757539118877581899800916667890357942600724865424860618612851849054883135618924431300661719302352709667398095564798067996953180873953748325546112755180096531141455891628566987509900442919612495539146638880996964187087288371564743798934202037388127216841365956654150180010003945570971168194628278293960340728032372796049362283037289904265936516732533550405258803737476516364835230600548314274695639868562 = some 0 := by
  decide +kernel

theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1 y1 4194271 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c1

def x2 : List ℕ := [210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y2 : List ℕ := [149503, 69247, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c2 : replay [(x1, y1, 4194271)] 1501 x2 y2 210943
    (opens x2) (succProd x2) x2.prod (cands x2 210943)
    45954449972749193580575232212791310044709610826420173595503934182188186034029829711282968168062636106685300711668260612348180975374746993257384901190811190341569899739757106371001930425215807012565277860337819767658082684028036776566239242908317327967972872049510763846470826123186697904228280065646241242114443357777287326077211057339779888883315008324717292010814976348248369512167854245295652787336520250257806156482385044459984065179306290242758177254704442811074150971060195201440159144986754893338624513806117193899631255718503371481729111566827232251097693205768783456044183092968136485417296556258769574714226549861779363448320658999007101349862958367304634163581938145976051386841007497355156202122914611674237560706594116111811782420692684390439757933292929968569006080953173830117089055984635954202866833843366 = some 0 := by
  decide +kernel

theorem d2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2 y2 210943 → False :=
  chunk_sound C [(x1, y1, 4194271)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d1 C) _ _ _ _ _ (by norm_num) c2

def x3 : List ℕ := [131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y3 : List ℕ := [69247, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c3 : replay [(x2, y2, 210943)] 1501 x3 y3 131071
    (opens x3) (succProd x3) x3.prod (cands x3 131071)
    254086180452720782056533310583103337128711508146391676966870540385194418930748085900666215213191290536812314869407222899843773147171352810996156377075937524895990289307155650616311845266489857328522229896055493538813690593723561298096427943089774830734640708331749552891463734245931968496967693953721563916686146586780541483491885607717040599202552351712896776221751708637016909583630159830211348150605785254300223344741622648422727138509024715218549725479036508172463720366987439895671040847653283131508228996224308079779748839104623800129277863666329775949274617536658137094690177771733871463089949421370964673763608875593353196103075231356944023962982097767664564244235931836282445709399792917922177864889085357926118447627890560959815703454775737500105738371971405904555118123745241839019275228077735146136615487785199612278881066156241337430997332172875093750466858 = some 0 := by
  decide +kernel

theorem d3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3 y3 131071 → False :=
  chunk_sound C [(x2, y2, 210943)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2 C) _ _ _ _ _ (by norm_num) c3

def x4 : List ℕ := [8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y4 : List ℕ := [4327, 823, 127, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c4 : replay [(x3, y3, 131071)] 1501 x4 y4 8191
    (opens x4) (succProd x4) x4.prod (cands x4 8191)
    7830141725477388588871966114192174903265779851822484043768473379339790119765926516654037999225690976597307061880191657546634514677776742223272451549868937971558889340029000745456442092415826332353326678005376676495300970658996490444470975845441914873912497226405603679002781346898281914894733223500172846249218033687860340867910591133231782549585278138151302358027180160874627722974137086365459633118433488562580620501366688994513435581896847563719974959076273290344999144816421704730061489286598691925596539564046322022590157171953661980635796029506642354716363108937509444992083904581156607835966734108786884620233952618677566647546833856663015796549781039667195027658787817600235123786965397020428934512235425741638153957846580908524222374370878074065737054380098881826 = some 0 := by
  decide +kernel

theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4 y4 8191 → False :=
  chunk_sound C [(x3, y3, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3 C) _ _ _ _ _ (by norm_num) c4

def x5 : List ℕ := [18541, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y5 : List ℕ := [16381, 9343, 4567, 4327, 103, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c5 : replay [] 1501 x5 y5 18541
    (opens x5) (succProd x5) x5.prod (cands x5 18541)
    3754228540594400758351013784576600942811864889531042469421284666026355406909117818655966702356090497422901646647264760119032834342279956784015339845509645756149639825170989700495939260403826675433504776604118660803885650647185424030824323919007564292065765012510922126644173073156835073944406360512720031975836179735427501117551368287841828598665957885803417434422136468982192266088759332636953354633717803577939385145663525118293736291485194704357566781404751028349245718869293496423704788541251337622319572811409104160612730121351105759265807572716049140289354266184395457011399484403581958391356115607385007801760434471827571329618257470486112931847183332973956479423250143841049665865330641598883430449448822586515645349845984352426002827960829858425082010427000893100390111922947155487061052970858134362592397243967492273797371554113587944049756841 = some 0 := by
  decide +kernel

theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 18541 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c5

def x6 : List ℕ := [73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y6 : List ℕ := [103, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c6 : replay [(x5, y5, 18541)] 1501 x6 y6 73
    (opens x6) (succProd x6) x6.prod (cands x6 73)
    6964947797353685860660393842579735574077702104211984809843741360764843038869447110916247385001820847972315962803491490653845277054409338270960448957301402314230225826288271444962752611532406402910287943069158204462703089511551739982748483001101603467023451677970455474683409938595365170739682099641200939418954518705607100597338226141652755045956961799603151100164286134973564025090173087599758855745386181711996851984527945846932060977252320390922896214594634180870209568320385636666696037022931918295497609307274479602942584401010850690246008325814240657027237312996694062948897512454331471817864608036271409818761522530783102394305888896172664272481647465945424423586939525702730097077233134066143874025846427235982151623552802555339686840080613422291558 = some 0 := by
  decide +kernel

theorem d6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6 y6 73 → False :=
  chunk_sound C [(x5, y5, 18541)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d5 C) _ _ _ _ _ (by norm_num) c6

def x7 : List ℕ := [37, 19, 17, 13, 11, 7, 5, 31, 61]
def y7 : List ℕ := [43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c7 : replay [(x6, y6, 73), (x4, y4, 8191)] 1501 x7 y7 37
    (opens x7) (succProd x7) x7.prod (cands x7 37)
    50100269618029376752639273752279930272723493375023791328067248295719830110648963038223889088633473588865985434144610973324003155442438822521636872901645939027084030916859651581250857106256493859245345389592846495079901799594456897444710587536336398253771858193513313085548841279442986082024202385060737495054169048528332908246326279208897994139680941052779927005471205112276053809219333132429469996844284340121261314377113353811187541356098640107896415009704435161780114071575755460808956040711939105305497155838147453551565720580808688035720323945170515868400682161449534459559367474591205799562793021854738946173052453827998199694430915783400954481591428968861214739270415061469788198834070195642470263627353392075606162119752893296585618989265569511043285492243872543540571655493089749287965637421914552030123425728551946015202234922 = some 0 := by
  decide +kernel

theorem d7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7 y7 37 → False :=
  chunk_sound C [(x6, y6, 73), (x4, y4, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d6 C
    · exact d4 C) _ _ _ _ _ (by norm_num) c7

def x8 : List ℕ := [13183, 8191, 127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61]
def y8 : List ℕ := [5503, 2143, 823, 607, 151, 37, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c8 : replay [] 1501 x8 y8 13183
    (opens x8) (succProd x8) x8.prod (cands x8 13183)
    2728406179825004768184103138254254922607224781911110601002220348812100460798109086745175375063766354399605077409417260393353164986565317615818734490856066831014236163268251552185600295601905056342678605048213800361144894666722463666143036339786451708484614216990874278464365085983179343168154212245898671729708803829056881962443625405070667825921248161893200511164318693416674535630948865571049474264620171575447375432417870243008093017056232134013366345411626221326052779668383654946312188283581817332464723785327535068904716950934800965054828422995699653970320210131549347459023804168176175134995727801391892539197756373687987226200064980519321658409306362135869508384485239601883174030412068933359275254384237845850708607642756501802291675708054505890620180025585932866806813787313233257745481770910286266649190 = some 0 := by
  decide +kernel

theorem d8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8 y8 13183 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c8

def x9 : List ℕ := [127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61]
def y9 : List ℕ := [37, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c9 : replay [(x8, y8, 13183)] 1501 x9 y9 127
    (opens x9) (succProd x9) x9.prod (cands x9 127)
    119656856507126734714757746130627577617752850296915921892001967144048610788473279007482637095611595201150051440445620877497810718135054811722787403003792214262942260786730926883268038473427884091840274269591492145798047485846402593566901857401729226956576448203836670955341775849648531603751557181081736328638478314399017672008474378513194717029988766775476080001138955563649915361280536927073506304255323656869658717503701181123518836763565692377887934088812734177577221883588624963959267283735520642397444288366777748820571297322510480355245921546478814083932557671655179996541819307191167073429935329016001176704078380872327102955905634320956717467467524285407857679383171464300210876281469745409654694882206870904914006372969946461934230935594553437643556910342738 = some 0 := by
  decide +kernel

theorem d9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9 y9 127 → False :=
  chunk_sound C [(x8, y8, 13183)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d8 C) _ _ _ _ _ (by norm_num) c9

def x10 : List ℕ := [67, 43, 19, 17, 13, 11, 7, 5, 31, 61]
def y10 : List ℕ := [37, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c10 : replay [(x9, y9, 127)] 1501 x10 y10 67
    (opens x10) (succProd x10) x10.prod (cands x10 67)
    2304304874936576048174246139980770446674929009044509693292465676974643202934937606603464218450023403414993065318194508322282387930557839011234128663610721919280997092058656210301630045679706652205046695902651013260771278499535992721833093956677842344613812560307774635194448553579738137961399852705145717661718880982704023567921946817215160304528911620847919283772058147217382396217071192100877582663515224362255723096886686809425974786982556095770945575625203944667661737826046606119277900996863761900783417293170776458433240025610192144181071028160961325379623768136627536173502317319195688802253424322513612944135364922225941740074795357576232682960891361045134001240371696303458006381911733592147102369683966035822917332671900360098618399752602749838013076377061006461003194 = some 0 := by
  decide +kernel

theorem d10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10 y10 67 → False :=
  chunk_sound C [(x9, y9, 127)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d9 C) _ _ _ _ _ (by norm_num) c10

def x11 : List ℕ := [1117, 191, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y11 : List ℕ := [367, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c11 : replay [] 1501 x11 y11 1117
    (opens x11) (succProd x11) x11.prod (cands x11 1117)
    829697938158652617281608632786307044274895296007359214052537013890324526764113909214926072591263544349373679204637949217732770520503574507372719108771720631380829090135708879102845384655719391805169928068272958963279841885981977605983431718282868819486682537522971938247637384701286448367867797787463393587240603010489848116172653577508408022886879775388598006359383290165864623614778095095021651003009270439990188464912842870742691028816889432238226169259176738118716890584977882860916586186859837846216778419264298916551478765650965885741909817784909458271705781739187561140881398910067205225345646005067457291286545528116014987341139140494203988777811407084491414 = some 0 := by
  decide +kernel

theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11 y11 1117 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c11

def x12 : List ℕ := [367, 257, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y12 : List ℕ := [7591, 4111, 1663, 733, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c12 : replay [] 1501 x12 y12 5857
    (opens x12) (succProd x12) x12.prod (cands x12 5857)
    5507681940565586064532009641181723825253619336353083506636239463416100433523968759028220139018587230897406461565986951177905160000434301552283023530235966284167441830225963030179028878590570565454774415684371185461468135229101557193514337521260268716030394716663535754319219094629587378210831784382922764573478678796655131482393852887559576993259213143367032759015059099212305475241988307157698649595666508173378828520346255450026293715692148490310052289629991501131159482253194462309056758787697927786210493864438350167166037193834924829685426244408473422809356257485315829321548711039914818665684383996860590485970170060157960584615916069199332962673470510402213704771279205401275241144197022365298680058230321956411935115434 = some 0 := by
  decide +kernel

theorem d12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12 y12 5857 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c12

def x13 : List ℕ := [1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y13 : List ℕ := [1048573, 1008607, 851863, 819493, 803497, 262111, 252151, 76231, 71551, 16381, 7591, 6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c13 : replay [] 1501 x13 y13 1048447
    (opens x13) (succProd x13) x13.prod (cands x13 1048447)
    21104729569317607449090725384473463357216059099460717551269303375269629634241660488242824657187515751939291727875614309416350129789179349439079243458542158624886057328812650727123589355335748770090319298622711200908308835898702243203335746208865308462098386864146029919521651852487843935266449790531099497034822499472316639752100352256458591613409619371744924519609276016228584636418355756602605142185487234121731565066655996410082149151358693688849882830278065844566529329671312867131584324615202831057523666495455260085111713991902656129586319512415573867279330071594420456296758528758542297528158212328313608955720591177336845170298240478224333415950064904355967619074029478808403207884356467540268122879772500192771614854960374340696569407018539863410335264189908069784745756232190343939865610698006285455311598118065135533005540342052761934730963608889915459680501628334588259896687621462502707865 = some 0 := by
  decide +kernel

theorem d13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13 y13 1048447 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c13

def x14 : List ℕ := [98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y14 : List ℕ := [76231, 71551, 16381, 7591, 6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c14 : replay [(x13, y13, 1048447)] 1501 x14 y14 98047
    (opens x14) (succProd x14) x14.prod (cands x14 98047)
    1086509075295035327539298403543718709463215354790030870666104909238636488335793599237201799343781551252417715864661374745452434734413666532592888641980395578203902395522466098174117222868535148822071937595771582045593227232353269390876189311166478011842148229501810974432223506056526932673640779191917139857021786076213931530166710993940953870227275775245309205083997466200108698896980528336056541477542720705805877320698505875322177790318058205310860052934283630693622531672133056181791046020744885707955439070923568358003850 = some 0 := by
  decide +kernel

theorem d14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14 y14 98047 → False :=
  chunk_sound C [(x13, y13, 1048447)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d13 C) _ _ _ _ _ (by norm_num) c14

def x15 : List ℕ := [9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y15 : List ℕ := [71551, 16381, 7591, 6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c15 : replay [(x14, y14, 98047)] 1501 x15 y15 37369
    (opens x15) (succProd x15) x15.prod (cands x15 37369)
    3521029084824035490979555055396369732942879263797337252710949287432928720960394490497904010695400356612130120204260856228334571446069140780851821902877708277312843267756753331479434441432340272801072057991808746719610275523922939952311646100818996991299137215154086479389504170393615709734199985863522054962013459577922407089276714902360994859756687182648155845820478672186687933479171821973356098808463059753455412832213942171557465085080396773015869482515147723416952029356599859349446384656710110356163759120305319796146489235371348382894870972823775997046342383488544921613860406523290723135958411162922167688302841029575809483807915183874806869358967329631905468316024712834182483157446312958347022313655133349229739126943355504381146879148987667391959968263638662362418430071374348847954060654904719338524082055721605896082028204046330112768248361 = some 0 := by
  decide +kernel

theorem d15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15 y15 37369 → False :=
  chunk_sound C [(x14, y14, 98047)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d14 C) _ _ _ _ _ (by norm_num) c15

def x16 : List ℕ := [50221, 25111, 16381, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y16 : List ℕ := [9343, 7591, 6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c16 : replay [] 1501 x16 y16 50221
    (opens x16) (succProd x16) x16.prod (cands x16 50221)
    47382501126203246508841989289744011909014035041725380292827040000908341153790509359491313314233085203559242468980019122423598656102521414681715535363250803768239026305855652705465998952044286855220292581380750301499547483958859457639401921008002763798630890215988861053998606431398564134271682289977276741757787512974570570217250399877951454147311905686535143105792284304324043700969024403326974772640798426702530622418595154746760894004353151541784876611033809433471394783917967310940049127763935606663532038929279451377347040144276766613656757394656664343768082619189677430913279671126584476436852239161352408227319336310138639636648199621942580270390687067826171270181178318458309578073888640855949679472559777500688861536335722829928123420289339352775712010045293135327932135349098547732299287070613750066596179029940514 = some 0 := by
  decide +kernel

theorem d16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16 y16 50221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c16

def x17 : List ℕ := [733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y17 : List ℕ := [6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c17 : replay [(x16, y16, 50221), (x15, y15, 37369)] 1501 x17 y17 5857
    (opens x17) (succProd x17) x17.prod (cands x17 5857)
    13416457027486847769190858171475843896405804461895365096049872789207242976073133121428696203380649621341975269525996150327195819692813853449537624238147216980958170493331258824450158071072855136911191584540198194863971745027058196755314305147385582102867401281919228907593008369932684571097954868165210334165534081469201623890206977305944897680314462347178905233176105954873116102353146315191742293715614437059442906108706059868305001626735745218412814574303064129481462141058211437119237430485895979808872301447624175529470009376071141298867287141541772652602371412775245004554785920755569528694412901792870114027069157465612181368409059035218219573466901085276568281560905497975053708900172973889936499186598830849016362189483989869005537371966636444352353400792758044836754318652975761104792327643233304053193733202572707107470914401591797066 = some 0 := by
  decide +kernel

theorem d17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17 y17 5857 → False :=
  chunk_sound C [(x16, y16, 50221), (x15, y15, 37369)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d16 C
    · exact d15 C) _ _ _ _ _ (by norm_num) c17

def x18 : List ℕ := [24481, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y18 : List ℕ := [16381, 11743, 9343, 7591, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c18 : replay [] 1501 x18 y18 24481
    (opens x18) (succProd x18) x18.prod (cands x18 24481)
    487153166983203979121247575278273843383736583778200238086659463032578968897570220768664215645122098624342014894382891968913023102648462295054783795718765936793992965616359110205195997489880497107893830521390355169554783581842167953440116818208517364157507962610825896205456016892942519615985611580261040813892337796254854612955054149348301422695850031027323870531401731337449970378536231087892827261690286238517927409907250961011254330449104612419229591181668101165276835334709630864518132244964742642233879820008179715967809423134429439567581187073327098729846802092982052303094186721954861182006869944575437218209006546530085762711333582744565350379509165618619196019593898772447509693178035085189341672944851474633255432966778407560290469538161849385274096683696416516390 = some 0 := by
  decide +kernel

theorem d18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18 y18 24481 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c18

def x19 : List ℕ := [16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y19 : List ℕ := [11743, 9343, 7591, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c19 : replay [] 1501 x19 y19 16381
    (opens x19) (succProd x19) x19.prod (cands x19 16381)
    3376876568116283247034017075930774253339399211421906236419575228765534268762930079403356609917860389555400535919083846832306344176756709155069336542671678248175380210004331214209001895003960216016661676224930519589271434068849456267959234686588731592683392714647733000406559668761225036369846556144997211060272321836858162550586190718685941931121970350177344987931373654791715684798462132116628033758840278906401779336006848591982829625640204619976086102938126791003256895897831779826290029449137464029238933897456380870715627687922864852230122771113988859167139340590451815004337172357822702198260917542486716361184208341449768474288860102021088720396476876208537824199716921227860245081252371653184824158137520362941047128548271475064742416385658459623619981340925890870062566513555042812442542432221662078559303388668050382548137935522082 = some 0 := by
  decide +kernel

theorem d19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19 y19 16381 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c19

def x20 : List ℕ := [8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y20 : List ℕ := [7591, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c20 : replay [(x19, y19, 16381), (x18, y18, 24481)] 1501 x20 y20 8191
    (opens x20) (succProd x20) x20.prod (cands x20 8191)
    765607758781661713311503220580480643387963518900760909360315158999525610145406050564062546596562241556509439744748676196340787713227932284072439422103568953599140742713192882317693370501997593616310740584447894210204772807279380820416418620803197173437288573766832457328615910575425995852995660637984767167225398829577471863925007080825371131172632412429367888751376497664437695898981374641428925105450136001670178232087837398615974653925841080676024326582315250323059094390247271873516194745514703335240310373581295558570188359428927202430724073033727512634242085912149091461884661546265681189919287091872849671187346129267321382357460536712177691531469001438962176923358020369608133981199126823654953479508361517004554124772606282800896096885103222636751105559632403164149538455111892826826702520450443166435466 = some 0 := by
  decide +kernel

theorem d20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20 y20 8191 → False :=
  chunk_sound C [(x19, y19, 16381), (x18, y18, 24481)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d19 C
    · exact d18 C) _ _ _ _ _ (by norm_num) c20

def x21 : List ℕ := [6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y21 : List ℕ := [7591, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c21 : replay [(x20, y20, 8191)] 1501 x21 y21 6121
    (opens x21) (succProd x21) x21.prod (cands x21 6121)
    23045134782955873723952231012349515826758465567016855875775935753944177115597367026046095813572751967357688414991602502234834336947091680089813310755365417641129258658305804604288776877735932978030563651103134189933974324517950225659578273375060906783211197112591571034465527846073812681345053164965450158980456922940650884226824324487037624088803636016231507299391727473641376948187261500647315395773021429552456615126428101241414210126285312576391853442881645338053238216557826779592410265469210115855933481738320818946047445002812623257662840839591120649720053316132640271111433151248054166166524683189786432880346332395671927720830399209536026862607629860613923484098176267767423691458476019076572646256657794605919807910384576174 = some 0 := by
  decide +kernel

theorem d21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21 y21 6121 → False :=
  chunk_sound C [(x20, y20, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d20 C) _ _ _ _ _ (by norm_num) c21

def x22 : List ℕ := [12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y22 : List ℕ := [11743, 5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c22 : replay [] 1501 x22 y22 12553
    (opens x22) (succProd x22) x22.prod (cands x22 12553)
    80414032371057424428897600608600018325526360952526079322202489886402432535954782499814451767713355715863867022408562665916838993665043501090169042120758935698472859333424181623208163843802447399641705100088777026116255156662999433547886498515431139486683439215169486413188377855482059724210969714505063143682255212672026571163870546585400642961942837534434076480056572411334925006597035824081543489227054274615121434657735311839422908064338028670526527679353753582528950370531143623775151085384061140199527428238992850099326124760629276395985501611509879884481816505450356920107206416563231319155416364938992273179292441191377602564096524041937287917187286341371177962191479687723108909694891789535093175041207269698020689984488967523387168360756174740291545163751829955978326749315690011585821773949815509654447666113688602213276100060387501952151453433906955590925583349490280960964259129353345314 = some 0 := by
  decide +kernel

theorem d22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22 y22 12553 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c22

def x23 : List ℕ := [11743, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y23 : List ℕ := [5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c23 : replay [] 1501 x23 y23 11743
    (opens x23) (succProd x23) x23.prod (cands x23 11743)
    38523531433653171379020278469654309793571672793845658470920823099282662407591550824782452480988658895222954156576854867469407189995637611431096854330827990517410153603732633498025387331641351495638172281218995278043059690065353183034536247952437185359195791981020792475064502438927516588089138297689333962053989160772479203256205614301860184435770173695436571837924810503895784956670763858183994961598868586995184878772701361786904606241135316575967323274 = some 0 := by
  decide +kernel

theorem d23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23 y23 11743 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c23

def x24 : List ℕ := [4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y24 : List ℕ := [4579327, 1048573, 803497, 97927, 71551, 24481, 7591, 6277, 5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c24 : replay [] 1501 x24 y24 4194271
    (opens x24) (succProd x24) x24.prod (cands x24 4194271)
    248084903938542443809282441758615927207161453962784702945334105152805473055469667261326845646524572823044746382604139325955041110516058096295780957273146837883294669727560782544820828050609400428716095508457036691397137024390070228733117182451109978198397167617237204615305316426390591894746085893650099997137411370393790557107825982821281842625669358284127241556483398629973892442864000120846933019692166047157186779868384762686526337508707776376605783146795745049402048583148003135608202527172102155866453719335834713822403490685767252543312397346955859136840312308688854198444963451348449119087444074927313287462629367457055349587539246631708324040211877681208028989259764437932243340312640746594640133089800708782744949731103504020370485202734626800737680981594931042990557412063328339356637129726582659188253169120395230775793766473928314041769620630052358822 = some 0 := by
  decide +kernel

theorem d24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24 y24 4194271 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c24

def x25 : List ℕ := [9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y25 : List ℕ := [7591, 6277, 5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c25 : replay [(x24, y24, 4194271)] 1501 x25 y25 9343
    (opens x25) (succProd x25) x25.prod (cands x25 9343)
    134727450732610001914017230435892212537428872297522298674461895961421640024725498489889984056836925710385577964978638515827619541639033737717810761600356389206338026241602569572837113854360272497188133670498049323308938065175281266519745761862219429273237430425646639231497949667077476722535729472239050192873522062016039020288015071475179126221670051196156177953565424489292952281649378961791061980765822364572777252631736371557517840355187638567826959304527156804847939341113422198472643823107148036500341007056508349196593723648052953206150994227686185300588510545505125626218395804496641759421976109096254679241166521558244316010938690041299313780135188034846697990547864280340714986758181044635582168921904678196343853521162778771361518742018752281128023448009950863765084345514 = some 0 := by
  decide +kernel

theorem d25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25 y25 9343 → False :=
  chunk_sound C [(x24, y24, 4194271)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d24 C) _ _ _ _ _ (by norm_num) c25

def x26 : List ℕ := [7591, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y26 : List ℕ := [6277, 5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c26 : replay [] 1501 x26 y26 7591
    (opens x26) (succProd x26) x26.prod (cands x26 7591)
    236846577604409805997185048213072782191038640393875843265257141993405767469271845805965916734582147937844660769570712748901621109370803780606055270081521862766142914239952581821452338998333002888270405944716281258189320277719043917147365163891467047642934839545802772883469485718358751464614593232869939306596483836265505160901257525125172073125599292492720293668798276142001148912422766690207400523380915066438414132738579201510261176914687236388260207147036290500627033643582873473520884254720693382920125007813509885585815621880014631361171931265526445693621232021369366653838383602792279410418209517427886736857969905715721601536273620175051406878748976514791144849494019247978556800438563707824866255797542816037763475638468163327542413541509573089376274207051573862014990902561017999432630610874650226275946269565254834637449022563498 = some 0 := by
  decide +kernel

theorem d26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26 y26 7591 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c26

def x27 : List ℕ := [6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y27 : List ℕ := [5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c27 : replay [(x23, y23, 11743), (x22, y22, 12553)] 1501 x27 y27 6277
    (opens x27) (succProd x27) x27.prod (cands x27 6277)
    69097539689031173391474570956844551394726232277784835183995631311827886253679313127942301108758834561690416916440590989415678606565837884401108584568862606142937212390054958666744799568848378322621231906712973535232400425696223952706389062876884750199923375561920702962376061122755721580266344264495759184125840608579133070423672315338482132972403080064690595625924651348274782330752144988748906005436887195163757336671291743665009624570252697280325885728624005131463133584082534548338887338469782939884115488003528502970 = some 0 := by
  decide +kernel

theorem d27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27 y27 6277 → False :=
  chunk_sound C [(x23, y23, 11743), (x22, y22, 12553)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d23 C
    · exact d22 C) _ _ _ _ _ (by norm_num) c27

def x28 : List ℕ := [5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y28 : List ℕ := [1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c28 : replay [(x21, y21, 6121)] 1501 x28 y28 5503
    (opens x28) (succProd x28) x28.prod (cands x28 5503)
    1222950545054382663552836360720540498801357485043344927102410215843838019712450288857862022774082843000731769566236474200199506029790091739868662663963110925233322893024572970024919688813002114016936480820109765021283964245844499120667043871752899539388536187591919175482629915522604382925506052837432163768342586444819938867961934196588952913248802800085858175643216568945736200928094708867116621854815299401450263882514496509929302940954999772462028394700134379662228946807298059136738021888854647148671433419501728487690346281859385344776189407360841651350642998360649658936493445196403873342446509341617962388466688567628687867494202276516716749426227423196789555925667081889892490769154892693531990730885290 = some 0 := by
  decide +kernel

theorem d28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28 y28 5503 → False :=
  chunk_sound C [(x21, y21, 6121)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d21 C) _ _ _ _ _ (by norm_num) c28

def x29 : List ℕ := [1663, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y29 : List ℕ := [1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c29 : replay [] 1501 x29 y29 1663
    (opens x29) (succProd x29) x29.prod (cands x29 1663)
    1757612996180572613886846309097440600045434678915872486914619878658023149058830271132523209958792879004151843333186612800711810126214873065814924427954186685062487769043756732816056507157354762175961836003431611955063092011767615011458989447800046002547203771257773437853936726640681775662500541450425925169755102845860123767232107768753301386435697801915237795390645753876148118582409710445489149017064916330912327609680795434085687783954664943781634055515901337302403715922168571965060176445485267269589224430917428471947303323521776970453342842468262080844359395887809756883279349247299243809216074262827327631051958035840444456587295619480369555831929181434424616304455003022349147607475426706295233954818409818728052228245592954908125771055679871787594 = some 0 := by
  decide +kernel

theorem d29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29 y29 1663 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c29

def x30 : List ℕ := [383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y30 : List ℕ := [733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c30 : replay [(x29, y29, 1663), (x28, y28, 5503), (x27, y27, 6277), (x26, y26, 7591), (x25, y25, 9343)] 1501 x30 y30 383
    (opens x30) (succProd x30) x30.prod (cands x30 383)
    29263969914350802547755262182403495299365021679476707406580002106768994874038790115757827566022468924158314013773634575921776647036516530160362623423372528748155191887407148475190699429258253596839839009326764711878352430702842842857063513876018664631508388627631455015618085336433239795956250885037745471671212790192849565105577343914366136102639377234924013801464737328137197128792715732793573081764626663269507706593269231816413847081528748152791533079756986817991431281984349418744311408650106823161090228514667893009961035350031048210787861472754416709833769994999581661581498316325731542036086894291690128669704485712996719362857396117540805606707167906957239195742701961020256308688860628657893463009745022174119461189994495571590769665202665222414233277033 = some 0 := by
  decide +kernel

theorem d30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30 y30 383 → False :=
  chunk_sound C [(x29, y29, 1663), (x28, y28, 5503), (x27, y27, 6277), (x26, y26, 7591), (x25, y25, 9343)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d29 C
    · exact d28 C
    · exact d27 C
    · exact d26 C
    · exact d25 C) _ _ _ _ _ (by norm_num) c30

def x31 : List ℕ := [73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y31 : List ℕ := [257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c31 : replay [(x30, y30, 383), (x17, y17, 5857)] 1501 x31 y31 145
    (opens x31) (succProd x31) x31.prod (cands x31 145)
    5125944512628631245979887572398694059522738932786141278150325211684123117737838332840729068827922431607715730498266194918190239054583227928092366598380387185689916015146089755979004810398433650895749320169142288273635410530227192363583343004860810659146667137128758584242948266499692262787062055356873514401556231433860323057262244935072302333837528671195500718889911624238521821462927209541766081000974081677069516650924906324340241433814720023765741704102324215098478290399551549828098655639486686253807667861024106698118298078221255768309213180015131170370106036152833773586600690914653641785894069028964674463450629169895356711851229544765290887197586435159950759968111948341649563699003944622629554039820112253545 = some 0 := by
  decide +kernel

theorem d31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31 y31 145 → False :=
  chunk_sound C [(x30, y30, 383), (x17, y17, 5857)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d30 C
    · exact d17 C) _ _ _ _ _ (by norm_num) c31

def x32 : List ℕ := [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y32 : List ℕ := [210943, 196583, 195071, 156971, 132071, 131071, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c32 : replay [] 1501 x32 y32 108631
    (opens x32) (succProd x32) x32.prod (cands x32 108631)
    42539487440136902778939338590556272571856546007806735703063533933846258848950374724524190836962211237177030072784059865263075303572486884665509040300946419182081735775845811687250176864685571847907016228809471182622100442157292442838009300960903866099487258545055040590112969878510331114762882356757733862923905897718057749129220621542078080212624608886454504973542509077311034906048667047137968827558151930352750862092788212874858997487866529048291917955410585 = some 0 := by
  decide +kernel

theorem d32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32 y32 108631 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c32

def x33 : List ℕ := [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y33 : List ℕ := [131071, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c33 : replay [(x32, y32, 108631)] 1501 x33 y33 108631
    (opens x33) (succProd x33) x33.prod (cands x33 108631)
    25810959005605443786121402806363228363960985049480807257762451061912197506503523989762499256305982022806530257434146188014419957828234352316867330712546045526427723815642563944675678202890536174892484251777075527707496728283499789920896258008825667700142827090156947226461130299396541303604102814682131234292704951468533562974203541292470028165176203205581595022014169468893680349252972486930690682937363021585352947826088785173331473121683021499764012557763663874635655992773917673462313493812493547266937895792313305136851321739574434314546094250513374480856967191627676011292997892647610816553078630344079386839740877504885086812580175386419902150618330263896274152767319966205502908499553256776781439228275201483586393930003794240577911979323966760244187459483431200765426632241584065700504714 = some 0 := by
  decide +kernel

theorem d33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33 y33 108631 → False :=
  chunk_sound C [(x32, y32, 108631)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d32 C) _ _ _ _ _ (by norm_num) c33

def x34 : List ℕ := [131071, 121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y34 : List ℕ := [524287, 372871, 262111, 196583, 195071, 132071, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c34 : replay [] 1501 x34 y34 524281
    (opens x34) (succProd x34) x34.prod (cands x34 524281)
    3189880749819028266167166998938363885112584620711295444097648595138454792541469636340980873764314987065868167567597893267788967342356342014339589238545067172212621883961382866739632987775723168209473581808239543280239260633546413702872991329775306353811276606679579375590324954761098631676134727788901254808003988533053130254093845536092241815047943204325756690341227749490589700399739503858180549102272192590585107077008020197087672331267078885020536044882288187539089404559188251669529086676849166864019611995667328630542467598584119612211458408139258804744027913596191865898153775768964094812221266166874058177438875151777917047839453294754596520608474266 = some 0 := by
  decide +kernel

theorem d34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34 y34 524281 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c34

def x35 : List ℕ := [121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y35 : List ℕ := [131071, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c35 : replay [] 1501 x35 y35 121951
    (opens x35) (succProd x35) x35.prod (cands x35 121951)
    74358174372337235835909960306312859685927832944546536972061466154743028535997653007099245733133630681269997489599802257528858327450488964117690259401055772477829965461111568504860221651660760355755789957958582748548996940567313208082778481427580995273659675813172803857336702699426122350028069381177956393994043349301342041705114082948845403224417367457829353016080179358517003897520105374972143474673806429582035682319846652418149307437796328814065286895094406067313403188507739401942665763188657335740831455380571787235844247112355218064105004816981597083625844423317192510469338037403623083862195930006000265632645992851599521454459730714738728977820845564269834075047031428819206309727404309003330953802 = some 0 := by
  decide +kernel

theorem d35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35 y35 121951 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c35

def x36 : List ℕ := [195071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y36 : List ℕ := [262111, 210943, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c36 : replay [] 1501 x36 y36 195071
    (opens x36) (succProd x36) x36.prod (cands x36 195071)
    17728712920691297600116022451198625237628163974436306095735951485670887818373169855475646102336094997142503897241668595857030139746735844407292093131094380652870265045002988621819351451870729528557021749286758601465761295321418293498875101043273259786123834961443555823130196658563292200504514530819562500801813368896046218536395133170801063099346422333677439457295350536220673897728691695694474398170845004171146769636477832077476291900940814914684565564099628217078272542941941786806729365077227956934549323385994540681269099378362753172805049909864680802438482765578117738225976875150686328581213357596754597572690051545550895822108261575470044177274083143008238023206080488682964087132676294811251173935070616738618480847061403958985515769671072011595669272180773382165916981850065115945587241889775818348366733979566151052564477741671947379403388165957281053044900438697 = some 0 := by
  decide +kernel

theorem d36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36 y36 195071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c36

def x37 : List ℕ := [196583, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y37 : List ℕ := [407221, 372871, 210943, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c37 : replay [] 1501 x37 y37 393165
    (opens x37) (succProd x37) x37.prod (cands x37 393165)
    483276627259183833098206404528730302729775297105784488647547595940320733142009282297163585258767730243741138043172438786144329710173396274220668023974170093881492554189924781040109229671778384486822752666448694737870625031346679430310148604443661128482779301780271980393602421636538159554530432929034304162947623597911376085947713006633761344325766431779169866238350487577327016013721162887078791300821636840589457634648684569295211321092400098905598050752109004897989596466589819745687883902031406187748320954020229898150588441054657835313273867363197620865449398564016107199883256378141331740345100894987125484708339900206205368659449006782818593025192595643796034392323148646526186950863868681762297191453289235676714757040353186854300761203215307409915774465910438 = some 0 := by
  decide +kernel

theorem d37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37 y37 393165 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c37

def x38 : List ℕ := [524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y38 : List ℕ := [8386571, 4886663, 4194271, 3145721, 2607167, 1397761, 1265657, 1048573, 786431, 780287, 524221, 451103, 407221, 372871, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c38 : replay [] 1501 x38 y38 4194289
    (opens x38) (succProd x38) x38.prod (cands x38 4194289)
    700874441359502653052590784455749045369216427795184872395746250632500894570872784763028105512989976428255119905970741827163380574327222917818372281625441669006722459478462376092841095315421161145205852827443966649711973519065884724985300347800815751467322874190100045034864873077859517850540251643271111253130337097953897998845975976666154522965039655574398394029546040007370567661379204140851044062095950782879566798095537044609081922256648896439991157084619369915596964434482707837650052325518656986897433081934737105535283067426300862673856145848607129648240252910074186001187603293220066639377533643238840005729775089591326257002729561864653591964267468932376734808128326543045353640260694994259348430646755419421838464347357645687651286035690878799917781739962686009196663025491772353670517290263515196661516905 = some 0 := by
  decide +kernel

theorem d38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38 y38 4194289 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c38

def x39 : List ℕ := [1048447, 524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y39 : List ℕ := [786431, 745741, 407221, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c39 : replay [] 1501 x39 y39 1048447
    (opens x39) (succProd x39) x39.prod (cands x39 1048447)
    159328213775999808191415217043353845233287095378876411755055613082468554198841633191485462774569962804027271307016419464765499351462402939861279639624507986970496953371222891517042391982808475317409230431217557204613376705319403940623520084568820584919200904768591696349080737355429683311109279062146998754316614697897966265831899865719647359046840611671856965517000859341885904291547927374623957807195001262380088447101964016553144651892146473037927432904401336083324353770307321748812290976273336266304524475281088641397103875151968405543642292153346391630260997729671455498568297191491277942685705486801375399089971408925428684379545770646135344759362867102127632471793764124161889308845823644430706270732733419117467875935463942305849383500008916829642223811576147573988346454077578058885043852577058 = some 0 := by
  decide +kernel

theorem d39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39 y39 1048447 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c39

def x40 : List ℕ := [524287, 407221, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y40 : List ℕ := [780287, 372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c40 : replay [] 1501 x40 y40 524287
    (opens x40) (succProd x40) x40.prod (cands x40 524287)
    4915579675669219972531003230851649965367080142455865045269456946473950416233732393204938557950447949492880014945396985941225828154140424882154442191617455760364212405433334884274883535560800748069098774713651731414845035216754019131198589356281871079140571998660735135756308699912817134369460012876395047367992323373074573001977395008743466155729926959957917667020665316618390799494857990781274182704647731316874457510266706502515324695164334289376246456293875006400156005697549840345731353363883787258952711699781688022454953257842815825025760798949989554759826707415052542060782981646601785563770748239148767360235657282656144494467908256779582059437547957632484723888007384029312846160153827986684020862740595368616797784038784136337046285194020847987674599068378037360823900113729528358244081300465735308994694487603249005720101838840492753969075902548982536183535767559330952295445057344650 = some 0 := by
  decide +kernel

theorem d40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40 y40 524287 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c40

def x41 : List ℕ := [1048573, 1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y41 : List ℕ := [786431, 780287, 451103, 407221, 372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c41 : replay [] 1501 x41 y41 1048573
    (opens x41) (succProd x41) x41.prod (cands x41 1048573)
    73460032797270399065673930853754266766179126726133529540412994439339784965142515555085673478492023581585784017350582855110393957096399555158439642913951704724427114305054634408036531033311135150679725846020472168098983379807180878938512444768431180320928574496121948005078043529218047544225777837487225322073715938258949166637304644788197388776617311144093712847875298142211338144811745395739592233985874119149620025557727581540624509776248256853874986937698357663274320456230031954770233230901689108171779037221199681382383589260037828862623060998406594040078305756176511672582543384999874376174247200395322592779934469329349087861015990230609774672759652160056489994516859579279018609604765754133390506 = some 0 := by
  decide +kernel

theorem d41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41 y41 1048573 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c41

def x42 : List ℕ := [524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y42 : List ℕ := [780287, 451103, 407221, 372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c42 : replay [(x41, y41, 1048573)] 1501 x42 y42 524287
    (opens x42) (succProd x42) x42.prod (cands x42 524287)
    3555548450568061082529163373302936116945015393528249729732391300630516619504965983137775887787809056125877188290780219486462370060675156296923104422057967939284593825802674197647326855292621789196944047914384285496526355788343300066054946665483017101636092845547786422731174407289956052118519661989767207850430734266848072071869828877685532913234725636512384335453352676901956857530580213100805791728164165692937820920090724896263834390191657697526960975917343661906250309269990821423686098921045825012881485316384141734473340797268482675827367427948014607530777182281515419119530355011817872557679276305921660689991928017668288930458752426730328889380826195137270085306885936484284610824097790752763621981467900556128842670933982357735239703013898951439579527887498785795419858875407918989242174914535981598022227760530415810855316527715854095018 = some 0 := by
  decide +kernel

theorem d42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42 y42 524287 → False :=
  chunk_sound C [(x41, y41, 1048573)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d41 C) _ _ _ _ _ (by norm_num) c42

def x43 : List ℕ := [372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y43 : List ℕ := [262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c43 : replay [(x39, y39, 1048447)] 1501 x43 y43 372871
    (opens x43) (succProd x43) x43.prod (cands x43 372871)
    156780134987626228885293699184933567582174651117815799550651495669971844013515531986852438122983479803139234704692348653946247966907712257092168823888114529890779465551682577611221540123539205931634536338209321179155369197658457374142675663957389924173240559239831382639073796334875023241820940005939891963823863751033296427905570230022992717340659332591583259980085069276284661505833636651850089351600017510898478700152936217079353281014989888710130809312981514324761249568768463764369570945577970860689417533222006505221167893879172915559398774451312163577104382484171552581185158646938583155583420497880899614227724096391306 = some 0 := by
  decide +kernel

theorem d43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43 y43 372871 → False :=
  chunk_sound C [(x39, y39, 1048447)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d39 C) _ _ _ _ _ (by norm_num) c43

def x44 : List ℕ := [262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y44 : List ℕ := [196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c44 : replay [(x38, y38, 4194289)] 1501 x44 y44 262111
    (opens x44) (succProd x44) x44.prod (cands x44 262111)
    4132809997044301552844202161700930911225099880999617674989514755142910426513996822504738950110567812967511524245927747856324116275809619704978578585614005089998555742170215427595929869441508813064508059841477591974136382324661750266958257276015779288331494513250967395410164412236339848488299676692948637579846035494486526645822409156314059628700179953064406983941518255004125680859745390793978134997060962459225198208046132928580484329712165068862276617871279093599615804819744331901292543425913513099738159557157082493809923501208569065002108515831846274999274460873184789166060180254262738154206831451260861024310256990462816861956075599597572005108823422022741315428582004507223208923682 = some 0 := by
  decide +kernel

theorem d44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44 y44 262111 → False :=
  chunk_sound C [(x38, y38, 4194289)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d38 C) _ _ _ _ _ (by norm_num) c44

def x45 : List ℕ := [524287, 524221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y45 : List ℕ := [4194271, 3145721, 1048573, 786431, 745741, 731711, 407221, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c45 : replay [] 1501 x45 y45 2097145
    (opens x45) (succProd x45) x45.prod (cands x45 2097145)
    7371668581250339205850213791170435704661370672592990795679990446979326921120531658006834830063193809674797880857083591151049909475578857410884805671944781191967615744811148669284249117124397649154634002723333118922481411626688078476499299000891074306462505596868869227310587318118397510951922004030156903553524580572089514742086872938937920172109219672041859269384142366478534314631681639686937133443485442985663109922987115443616147527794241626369529106936591444504726245879226263593733750895022966538192258361029159521201614925487236796669069451775084806538636492039857226133790343729817 = some 0 := by
  decide +kernel

theorem d45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45 y45 2097145 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c45

def x46 : List ℕ := [372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y46 : List ℕ := [524221, 407221, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c46 : replay [] 1501 x46 y46 372871
    (opens x46) (succProd x46) x46.prod (cands x46 372871)
    6569715448799268208870953572835706134331908910145408481674824604868169190438663826666911172328254915151822020974001727597852878946040726230664585435578598310797330076446704645466731451958496321492053430522670835609483732644697104907259174660169961447893415390523549013740061556193984300855656417021503187215428766716317968847811469807395895701074137477120978565049431801888874252222699147812662111126614200907554393275200595670150865510813213177230283317946507426908811701603717618565681545241197017375897767596526648460636701797112305456502842050793380752854930294075707946 = some 0 := by
  decide +kernel

theorem d46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46 y46 372871 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c46

def x47 : List ℕ := [407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y47 : List ℕ := [524221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c47 : replay [] 1501 x47 y47 407221
    (opens x47) (succProd x47) x47.prod (cands x47 407221)
    2020289362618904787003234420120141279545349106713478549796343668595469207115939991260170244299738604491658734150027558399284068174573778915181193021547917307304867221034190731920691643175867384090093538211838757022317212317300426592264074673083676614710397019428307435144858905684807481666345614347568258953118066636563205599878074097092650290831310551425797363232067961699405845724617042684914046311055834763200242537835702132988914313116543890956812066815042725283902779567191744639669231665596802800983093419849486623818554026990333227685445301873549145368054039791415158291660350634 = some 0 := by
  decide +kernel

theorem d47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47 y47 407221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c47

def x48 : List ℕ := [1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y48 : List ℕ := [907223, 786431, 780287, 731711, 451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c48 : replay [] 1501 x48 y48 1048573
    (opens x48) (succProd x48) x48.prod (cands x48 1048573)
    65557932161791505341962272705221592830098840369773371011255925705108997051774633449934843988465254751227623997436777133662171931308469125203979733198132130360673411768814719874552048839202209601785813683465414928710170585060089964780941976555201854979338881972735452819545572940882758122493353215819385763911573788085056942781344857947716125817147282735526946742472723672006674071025746758886682808999055086312734915509693159798086939317211877679620777567017547159752742012987599585424452593843248742599267125789580014520732689345002412282327545758381018142359068934524440075941544345905156421093323531463217981740375869686889803359097127144413747070890171394762308923657520623483988592358812923161313530489408771121103187083324108029957907335207636344282356491039605191014653047856532253775546493269348779069371169786975523153200348591814966978847499577987196031642 = some 0 := by
  decide +kernel

theorem d48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48 y48 1048573 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c48

def x49 : List ℕ := [524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y49 : List ℕ := [780287, 731711, 451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c49 : replay [(x48, y48, 1048573)] 1501 x49 y49 524287
    (opens x49) (succProd x49) x49.prod (cands x49 524287)
    21230117162790000402597758408847099076363442782989485438610704149757602135091160039644053118942559221808304466318689740860520564626543800208462151002592029874454930567142271155404442684058155858202580294601634305742203714217772255788488551339773710714693700743597520991857131007876103884086448548213991247808278591308003913165284574843140732216182186631723346417345710799128203888174553032957279802838887246368045011483058051367275988345523946245952078167504942347993380184625998761489283643439044850919027359942310456655572101465223224394347476259993749608408099542729685039059403414981568361583297569425848097693710817974336511231903424370692405392297775293286071397609640463952185578829889614016860808245820463674358441342025888724532397545561973247430876140832689692559592855921689182571154601896834823636415422282473360615362858613726102180410629066823163884289804344549837111505156490607601194 = some 0 := by
  decide +kernel

theorem d49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49 y49 524287 → False :=
  chunk_sound C [(x48, y48, 1048573)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d48 C) _ _ _ _ _ (by norm_num) c49

def x50 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y50 : List ℕ := [524221, 451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c50 : replay [] 1501 x50 y50 524221
    (opens x50) (succProd x50) x50.prod (cands x50 524221)
    21746601365473355675539310917429808091256157167957090936535848842626780960645110593740082564524832546355621982134973878556588811461709869943681453073077846467436357675528380076075909830071787266610537424396453645794486198420880620504123708567241111984171178392367221423990658791606660024043667214163965743382580973486498642457083663721645124240889631982139141481770673320670482484724337923981477544919229528794726324006941975028327133317655220079974092155683087466624283044669252635902027617367074338290946139103530542105066052507973265682388995189162 = some 0 := by
  decide +kernel

theorem d50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x50 y50 524221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c50

def x51 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y51 : List ℕ := [372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c51 : replay [(x50, y50, 524221), (x49, y49, 524287), (x47, y47, 407221)] 1501 x51 y51 262111
    (opens x51) (succProd x51) x51.prod (cands x51 262111)
    87194804030066498661688153285540959172689949062912164963785642795559901071890211842000905444179328942278492556433325517698611764623312856662848330510830867924610331775330814649548400867025626957918009724062303575903052468275656359115748834606735466686446267383700520307367775467123689787852147417508535571110037596458797586656439449993436129058691707248986285501340294112696401720688157735775517506149509293596143184182835175622099418636448208436490009954542161587550680204434456263051197838661429108560335086956369793487805878513253768780919371510445104999962140794194959781252450100192809058932079939507820884162201504734166250483996823748492820032031559504733289907994205908015553574486664741937468013848012392379578492529496560334094895859436886805164295167286368503367850 = some 0 := by
  decide +kernel

theorem d51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51 y51 262111 → False :=
  chunk_sound C [(x50, y50, 524221), (x49, y49, 524287), (x47, y47, 407221)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d50 C
    · exact d49 C
    · exact d47 C) _ _ _ _ _ (by norm_num) c51

def x52 : List ℕ := [407221, 372871, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y52 : List ℕ := [262111, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c52 : replay [] 1501 x52 y52 407221
    (opens x52) (succProd x52) x52.prod (cands x52 407221)
    78705956071678164488512252006880289834791909519927415324482294393622880235950538183166824703307975583576664719896810231881742398898417747086676801640384692276098524461679423448433268462719998182598491472977524564134165012857125207615427170196905598392739520944709683552418105872168830543289194653792271507057477198958273230498124849242493726318240444514300920580053243431881067376364970024487366999076891579754255834537367195505424933384619661633467514139404083737971928458990034664973360201445941278422281605465649548180672122793307456033259417194192144510253351390988310536300056287367516660733466500813761671691143372605502351938184236901451902910048080992767331865050103137975713790101452402385278647661867931301531376842712058252814892147447918146459125773548505800783754039246025756945260925850679890800091644718009671024975910948887083587929864176161996544256996840106 = some 0 := by
  decide +kernel

theorem d52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52 y52 407221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c52

def x53 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y53 : List ℕ := [372871, 262111, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c53 : replay [] 1501 x53 y53 262141
    (opens x53) (succProd x53) x53.prod (cands x53 262141)
    36338090488759586443737208068927564334277045287352379001287613976401371117132822516447372050498469449842207244797848940910778500333985413939791766504253069222687433063903143453708591243574023349219279443819134087485601065292591335160119319254750991298248830135831075277339806291641020296955234577775038735083404450213329795718242468557342425033864827211267848603750980215155731268555799553231085860194606635441085339365976058828457628709604864935170567886366092501827591221844515453343758903285367038584029740446094814496666596048079053089708250068105775218531202524251576431066722914822909672034724257076200543422161250986 = some 0 := by
  decide +kernel

theorem d53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53 y53 262141 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c53

def x54 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y54 : List ℕ := [210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c54 : replay [(x51, y51, 262111), (x46, y46, 372871), (x45, y45, 2097145)] 1501 x54 y54 262111
    (opens x54) (succProd x54) x54.prod (cands x54 262111)
    4911996609190145551122587690485371550640532997786969860162771202581150362369774769725315494020864067972582436013883180395009616899267148157627852175495549999976743730935572791794521046018121951584489448191589700154922457910901181715207371041516584454552003968789269094385822657992359710175977900431429509166743996185291053740726607429762958026831059749103557007049203351325588945949353576396943878816901112154031890427657855151684723293172797299017734439038238743253994817576131517326300003061940027762820526963254167296867272291432216117873336113288668668177810820489089779538895646156542680948012705537373595458359827674663668503526610318979689832055613554771049677114528146326478316749391049574835102066905424232349017633392048775722 = some 0 := by
  decide +kernel

theorem d54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54 y54 262111 → False :=
  chunk_sound C [(x51, y51, 262111), (x46, y46, 372871), (x45, y45, 2097145)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d51 C
    · exact d46 C
    · exact d45 C) _ _ _ _ _ (by norm_num) c54

def x55 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y55 : List ℕ := [196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c55 : replay [(x44, y44, 262111), (x43, y43, 372871), (x42, y42, 524287), (x40, y40, 524287), (x54, y54, 262111), (x53, y53, 262141), (x52, y52, 407221)] 1501 x55 y55 131071
    (opens x55) (succProd x55) x55.prod (cands x55 131071)
    562112910267423279169155852635972358287304039036234772819936381155510663141958105647374901055325133628197079028942337062335243587607576415632391754118651985771796593178875041331928395114440994981912159495553259971486788970335080444820164326945708420833538518291027582762423758142370431079800318207277374720387953927645615000478285334093254475867300056651600773206167727917751679812775050963779636085646546237452106449771469024245383674190849209516557695294633561234340891371478461664155555295997948508761715918941634639992706091675460233930608607255128915809412583871177937312369407724899151950096269371121769383571898856260862008566185552981804313657902275146390482646665057549831832965715577331323926466403537679149543762700732089461799589725382055444279133902113735630204155267981831833028129652487950141797463217759107317903011261370 = some 0 := by
  decide +kernel

theorem d55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x55 y55 131071 → False :=
  chunk_sound C [(x44, y44, 262111), (x43, y43, 372871), (x42, y42, 524287), (x40, y40, 524287), (x54, y54, 262111), (x53, y53, 262141), (x52, y52, 407221)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d44 C
    · exact d43 C
    · exact d42 C
    · exact d40 C
    · exact d54 C
    · exact d53 C
    · exact d52 C) _ _ _ _ _ (by norm_num) c55

def x56 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y56 : List ℕ := [182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c56 : replay [(x55, y55, 131071), (x37, y37, 393165), (x36, y36, 195071)] 1501 x56 y56 131071
    (opens x56) (succProd x56) x56.prod (cands x56 131071)
    1484576469442604561604444156257768298544815541657345330932082611550808986695654705077813759462314227004417126742289478560891032556967545397605274385841359322597981219052840240586132803402399184434001033091352063499391335881885241770171554106803699348477938844171632564170184099759336868365797022662578110685406948155793465608249755031489675689894651010746040685273825615274409987000201724685415862467828041132242055709957826756639881024998838366598903968328626153856308592123062839415231091016835274401110576435887245483170322946236158155514443366198995092600996119353014016404283127777315948567528673755358812970083330760078520738302043979022942087224634501450090604810722194060050224033482600499458666896734257199244907338317558757514813587975972153880515114 = some 0 := by
  decide +kernel

theorem d56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56 y56 131071 → False :=
  chunk_sound C [(x55, y55, 131071), (x37, y37, 393165), (x36, y36, 195071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d55 C
    · exact d37 C
    · exact d36 C) _ _ _ _ _ (by norm_num) c56

def x57 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y57 : List ℕ := [132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c57 : replay [(x56, y56, 131071)] 1501 x57 y57 131071
    (opens x57) (succProd x57) x57.prod (cands x57 131071)
    186793897628255163598714449069734123608823820011586725149379768006449643542743294174130576309987957472654235230753357465414970980903894257354168242589543279497340267461303650211669865162901000725764660221752897178025387755084167523313750381680394629551600644159306501088061063675136609462295272012386015204886217240764740946988692012571624471014542718734419598422778478236822438500283762515539679943261956071795121238163070001967788523593249749650868645244940658311150103647072855627076056153765071823163028576063616774094656267898628217426946604792621718080240828708680196626218652242674320961182547394932722622964623258495319812414590432875535802146373557605603011948758532101429691427853714729021649972518374187774067224875741183928181782159705177519459991286006935954415509744540488100769791625689585414168691127649985045898411563334397806792248162643131987356263156010 = some 0 := by
  decide +kernel

theorem d57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57 y57 131071 → False :=
  chunk_sound C [(x56, y56, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d56 C) _ _ _ _ _ (by norm_num) c57

def x58 : List ℕ := [210943, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y58 : List ℕ := [196583, 195071, 182927, 162947, 156971, 132071, 131071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c58 : replay [] 1501 x58 y58 210943
    (opens x58) (succProd x58) x58.prod (cands x58 210943)
    684309467487337141672397430697353784371158527642399625224102527044294242009421723868952414230293594072311849413281262786062033511628440732014599184837742389949263322975055596268373568346114270485266680397898880110780398935687243442306941052990954680757675036761928665652786972602717062384328525795819371621537579182226628914828383820036484951886615294843822814331526497773101505685545043863551556700231271676904224508530627873078098708086612809813577467897829200921730195052906147677720343256535582672348269386732256125696102834879547582770160195337742694058660497405634551050634506689095093601479761637749372384499671345640379945121443372250892259191900512000751218313809853924825942385944760956239839089373171539049069586198654257045039029094952683200108134543861866217083211463721810853743601804290576844360362 = some 0 := by
  decide +kernel

theorem d58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58 y58 210943 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c58

def x59 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y59 : List ℕ := [182927, 162947, 156971, 132071, 131071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c59 : replay [(x58, y58, 210943)] 1501 x59 y59 131041
    (opens x59) (succProd x59) x59.prod (cands x59 131041)
    308521590696075760880388634938455084320563780833335561362756883266001974108754911456208547976931064808020736383158806907054825925832529999865228723728614943009616316372593575317221388674603342818896617949183991874078307355984976986634113330083297252640587777487734912940366180066707245986360483058244093788258431356646114875796052137666062595548138981194958028729815007237483060376266468705955301465234125225515267797313899413797853791269226616183726614069366839947742259007916287473414513480409457915128550477928784063377423138274367839160271737992808023624734213066461678293549380980348134298389833795991590631904695999989424148673116545499654311854900628217967938922968402899994554056390099385533958482407072123729630815086896018843737678996929218016428316840018753009660375231602283042338193427129039881257344717173468768104037354409842725377604894744630304912580687687158895486519978 = some 0 := by
  decide +kernel

theorem d59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59 y59 131041 → False :=
  chunk_sound C [(x58, y58, 210943)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d58 C) _ _ _ _ _ (by norm_num) c59

def x60 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y60 : List ℕ := [121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c60 : replay [(x57, y57, 131071)] 1501 x60 y60 131071
    (opens x60) (succProd x60) x60.prod (cands x60 131071)
    1049832505223945916034910537491640953310251534402655636044912560343442758446106796920748720648201334298360808650966317799994656041979682515094034749806864481690547943270722100774302639181179285264984419217423508752024536092154865172243501370470414408591109959913662110020115992949350686783714668887402570203870948127837300916169004184120243730932985198580623394072739464142097592012431121816436714678517108900957025944997190872119613003376870820640076842092525024049288780595767931207944969443726671495179426246947501979587853859302426187076927030024238918038774428266879473822989928626039670582883799412730808268733198064258890487175729920107748264335066633540860493861978954604991433057156223590370091489479479775425744590917255726322984074 = some 0 := by
  decide +kernel

theorem d60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60 y60 131071 → False :=
  chunk_sound C [(x57, y57, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d57 C) _ _ _ _ _ (by norm_num) c60

def x61 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y61 : List ℕ := [121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c61 : replay [(x60, y60, 131071), (x59, y59, 131041)] 1501 x61 y61 65521
    (opens x61) (succProd x61) x61.prod (cands x61 65521)
    78287502246638894690602764478701503938357540455706072245069009928281083003560391813594637186813720111275097074135742577266877113323530561858647854458680275186053803493459427524315342740026876029913081852774854741849595048197829780605400695317463991902886833288550203190005928907257351127274910104976057674491383027134881865284585524849777979369230736650994386549143703724545225959736400596438077307161564580340281027269396593554235612972556873344059952113432968922879448354578704763996976416286056564289435210193091889853182771226144499055770328243402776942710601574440455227511677725369 = some 0 := by
  decide +kernel

theorem d61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x61 y61 65521 → False :=
  chunk_sound C [(x60, y60, 131071), (x59, y59, 131041)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d60 C
    · exact d59 C) _ _ _ _ _ (by norm_num) c61

def x62 : List ℕ := [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y62 : List ℕ := [91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c62 : replay [(x33, y33, 108631)] 1501 x62 y62 108631
    (opens x62) (succProd x62) x62.prod (cands x62 108631)
    988303988837058051909509516984761445479909257143498758669862174160730246538453267326327420567700383426059400924218074553814956572971487002927645092829268772234161096695879127431537628680674235265981627835772209673271944971666932974742415117195745098275851089086246959627857145673566837393157329341067253947160862052998892531639786220603936314226404790488650812467083134241027279214201845600103265821955136676325085230763195123977908115357929853252531721545723268896665655353708179383142588318869139432585062232075272486935921342957099360296166698323366414474 = some 0 := by
  decide +kernel

theorem d62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62 y62 108631 → False :=
  chunk_sound C [(x33, y33, 108631)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d33 C) _ _ _ _ _ (by norm_num) c62

def x63 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y63 : List ℕ := [79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c63 : replay [(x62, y62, 108631), (x61, y61, 65521), (x35, y35, 121951), (x34, y34, 524281)] 1501 x63 y63 65521
    (opens x63) (succProd x63) x63.prod (cands x63 65521)
    624073536512260562138835751015890090265047801268986025624358164644754106561054532947987296400349410188074117118290539489244182331920944182444398540187598429047085137544876383031599849581149624127804388135340139760625731553181800440450991027105942378055339394948692003580735888199001921992875627547188515730995243953056526886283322717300204162132090047909471124569973563158732136286597523114255924031878371878699146459240086557780724489607250304692161269605610280416279641752783187848583895269541129322189044698648088483835258414909591079162927309563578083939262897792583074499120775716075964183964206481062509146092066590369466804696865322476517828959090429454271568713598687750146613809302575394859973891565264770675066163343119757791629579545430597255010270277211530412648463130749382870223172543609232474108940397130 = some 0 := by
  decide +kernel

theorem d63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63 y63 65521 → False :=
  chunk_sound C [(x62, y62, 108631), (x61, y61, 65521), (x35, y35, 121951), (x34, y34, 524281)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d62 C
    · exact d61 C
    · exact d35 C
    · exact d34 C) _ _ _ _ _ (by norm_num) c63

def x64 : List ℕ := [37591, 11743, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y64 : List ℕ := [70457, 39551, 26161, 14207, 13183, 9887, 9397, 8807, 8191, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c64 : replay [] 1501 x64 y64 37591
    (opens x64) (succProd x64) x64.prod (cands x64 37591)
    144440620947174088255652543454585717761425652281902383822470424926286556432894903228764886334582682338581656535981853179581045932172560883056041148034320474017682601536116239920866842195508449326817205016912186588390983118428952457810907469592168451470777619990934685079470247853619888236368255199605062810287459768613277575184573179481754461395704153798081383663032491863298530973339571862893915663198619116086045445967004216091973791603848544043730395498968121058912928517682457804592461215392050048089922161736091927740955467684997651151152570622833394881283065625124396636383905810475610504543332011256284281034659666728095904751435028408065128973467545384701035144196221756889911471587626884728741633220327984783622646880436370552398268566859029205512546049859276011605377741442515571881 = some 0 := by
  decide +kernel

theorem d64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64 y64 37591 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c64

def x65 : List ℕ := [5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y65 : List ℕ := [9887, 9397, 8807, 8191, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c65 : replay [(x64, y64, 37591)] 1501 x65 y65 5503
    (opens x65) (succProd x65) x65.prod (cands x65 5503)
    21274476215621675949393028977863686099831241482228509444022780338173013766680064496403892340928048035674664398963581329982182337553746888259326569024567795374713281605073729103506456257533016616188718904519598871958625274333003947706232267528583759066800750869917983797365633889605134219715316589425664047328255340450835371429861571578951700093548813884958326915430093810700936444511945513038894336998097224300109262614461438867710425620969475262190724802517306067761945868237034305684136471241695065863496112170519866580181285884796102934235305580160730148616407112171881045366014027273501520379275321217837409569427647124119124282301062968144328904759178850396408149790512650576647445387293133926461986927250157501219880765991644298985238500670616013225796519082780353018141969202514729435104789409786751199815570184809707211517304345139179056849373077393921416405108123597221904981057396594545193 = some 0 := by
  decide +kernel

theorem d65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65 y65 5503 → False :=
  chunk_sound C [(x64, y64, 37591)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d64 C) _ _ _ _ _ (by norm_num) c65

def x66 : List ℕ := [5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y66 : List ℕ := [7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c66 : replay [(x63, y63, 65521), (x65, y65, 5503)] 1501 x66 y66 5503
    (opens x66) (succProd x66) x66.prod (cands x66 5503)
    3473012235953097543832075801539156663642569304943331024315556646540417904986122090032151612316335464776435491537222664614710347924243333957854951632632832393914332331774841723065238848289392385149286613862288263103011249547976596640165941768174892296386965254497239262495983593086363458514305560284743667124158983472047282444567336667422136927657002213435681237458422684184123163194212982967746841911842857361901722500017801200627226194497089552467481419592066826679723499041509327670971936563062901111209020134441908101304802614262419592444969806135361456261329411454285749231849235589175550806364674102229080143707521303844240338359616472939933217740040431905914996717099278253961274829288059748297117204504000366730 = some 0 := by
  decide +kernel

theorem d66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x66 y66 5503 → False :=
  chunk_sound C [(x63, y63, 65521), (x65, y65, 5503)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d63 C
    · exact d65 C) _ _ _ _ _ (by norm_num) c66

def x67 : List ℕ := [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y67 : List ℕ := [1209631, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c67 : replay [] 1501 x67 y67 1572607
    (opens x67) (succProd x67) x67.prod (cands x67 1572607)
    208393776060295506130327052953737473832670464150256548883469478054777396818936817598054801840880167019113450120306189222644639693304125790764262085676421910034426685681451555616051868827096835837879468438919837780470561243565733283104530440164361910214325056080855773889015410472410179758917145352196727597995783593086521211410909124474106515276747877035469311193533384979359824913014805224464874126515202719475529089478615778815355980521832254684428120919386009938445179374056483719702495972493598433864902367822156581643823311445824825958648612576081203052275884163919999337201142784452440875617470779330472556533820865463870745153485770198551462349385529189010 = some 0 := by
  decide +kernel

theorem d67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67 y67 1572607 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c67

def x68 : List ℕ := [1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y68 : List ℕ := [1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c68 : replay [] 1501 x68 y68 1048573
    (opens x68) (succProd x68) x68.prod (cands x68 1048573)
    186655598294539696635489383825951499261905695314367028742845670819992601155105080397289318547633513072749802021155923165077448447756963985010354429578576421709170582949348835741741897522622509164130872494073189145306782287214246458063873246177830701793724881832372670470544367486024248674133102773936399585981601168652126667526303551810960995531158268368836261153066054403809179239147149918583256703747048135975199911288074187703337055374456351708866508548827237554164025227451824915656278524971629866744650279782309423643286827355336645619531367936243499118066194586509493020496595848039569869450071023166987883174653556585133978591617543824064781813090847277891369190295919228608413299647209999950399306882606253199230775445603293201118190140744574699403420157460826690633748372416770065732689519035189646870639065270820573730 = some 0 := by
  decide +kernel

theorem d68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68 y68 1048573 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c68

def x69 : List ℕ := [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y69 : List ℕ := [566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c69 : replay [] 1501 x69 y69 1048447
    (opens x69) (succProd x69) x69.prod (cands x69 1048447)
    12232659910540514279496916622348420817732730439580069898281676657155309136002555882811567781397885051923803304018804400789703266750505995465391667009719576747551851908193218854855619388264714743423148708509141718389624856378408464053476189828837739328072729086402958443813754477956351788645187758335250153746592171613180647138878538985918458662532783746637842679029679163876689723504635657409411179643774403156987517915917951230040867852763717102390302000867746892229775053902472393803730149061924259461011145603873877320445309222803792914806834587424520516783777627136477857105307388026827797714362234378299731155709475184514077750655773234568468772482685230550940799575689271015263197658990724193257196325235468021488029251688069806090617308307575437314070902442104897743296462815804590581289753350397349875677162861021992199987746 = some 0 := by
  decide +kernel

theorem d69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69 y69 1048447 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c69

def x70 : List ℕ := [524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y70 : List ℕ := [504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c70 : replay [(x69, y69, 1048447), (x68, y68, 1048573), (x67, y67, 1572607)] 1501 x70 y70 524287
    (opens x70) (succProd x70) x70.prod (cands x70 524287)
    747630092412104850763448209700076337552515897914324084969867972322197788896608742526532064584680020014054686224899798382349059114399909566610390129944386471973440569384979434233666308276613864770725875313830896855742421368018561065078623928832718037027383570289416139152917566674510391263103781707800728852591995797744771400145037004234711027298410511845545678879116563781254209061080174733638225116486989484223772205547587435766862766827138928427997186738478112631679154479922173477257187807583392882310828371406546110983467679109009980258856045030097278898809199788209052353280608155879404317288286800162786234645313993606278524935873763534974552571644804635317947988213452974568613027530363985921829045716633455698702995091292144282363321160005186721242354453678445795070862961669435926336622626945658698210 = some 0 := by
  decide +kernel

theorem d70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70 y70 524287 → False :=
  chunk_sound C [(x69, y69, 1048447), (x68, y68, 1048573), (x67, y67, 1572607)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d69 C
    · exact d68 C
    · exact d67 C) _ _ _ _ _ (by norm_num) c70

def x71 : List ℕ := [210943, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y71 : List ℕ := [131071, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c71 : replay [] 1501 x71 y71 210943
    (opens x71) (succProd x71) x71.prod (cands x71 210943)
    22960660174234025017362800680682975408455808832016879079676259306979338672542189812606306368788747835775046949805689364896479195839768374905044102565322548335306293816328747053605335100693550403272101047909736320143253198984161085106323939825830922631452096330650227478640872280472754565384356816967304223094348136729660040984062828510084210799184106120882242652976018114779881738578004845614068132197650766112189879021132413067633157329090040022050630555809772103073964637770993973216334233458680380635697800522152757382063911937544850584775373875498488362 = some 0 := by
  decide +kernel

theorem d71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x71 y71 210943 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c71

def x72 : List ℕ := [131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y72 : List ℕ := [75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c72 : replay [(x70, y70, 524287)] 1501 x72 y72 131071
    (opens x72) (succProd x72) x72.prod (cands x72 131071)
    83718970186479592240440295806989979308148175530566252629781588648899791066699445803267308607530355679937319261339136137596805504043854732714220886696274836878486883938516108669302714603294217066060261543051330270727842566681515988721895754852591719515520635899285209391598063380336954696626030656613461017226753671456700235722349012510908698928532859901174491062699610824028767429634707554331217621387652459720874793690859903511091808936910480917578758928314647889672363727352078907141391603398922091666222651456463282839137847289212792013350749917164728120334250124113693650770532350749661810380023911492216241753389552077829751331965004955824019873441904848253534238335852665509706104978704634135880950048684430852696354 = some 0 := by
  decide +kernel

theorem d72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72 y72 131071 → False :=
  chunk_sound C [(x70, y70, 524287)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d70 C) _ _ _ _ _ (by norm_num) c72

def x73 : List ℕ := [8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y73 : List ℕ := [37591, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c73 : replay [] 1501 x73 y73 32761
    (opens x73) (succProd x73) x73.prod (cands x73 32761)
    235371554585107033899902462855937423028280352269010340030454723104763497995694346410627360199175453182399783553917316032050832864970319373979840994456532398777886025497918315963274870537953152348645996091677307320772712452351962140268320936284668990545806267471387280699103645946406567651110616454633347805564816029533396745055988676728132868557845366648713822104642520390984922927111011535333312231681134573830483984762003050272030287066028356983655471293824687763263801566106871353240204233824235898296458935777432487965528325379608425259203478881786079756139930084325010909025171717540529692493384209238019924093251194667994142690327709335618896655035419695476211902277396137 = some 0 := by
  decide +kernel

theorem d73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73 y73 32761 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c73

def x74 : List ℕ := [131071, 49141, 24571, 11743, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y74 : List ℕ := [210943, 121951, 37591, 26161, 13183, 9397, 8191, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c74 : replay [] 1501 x74 y74 131071
    (opens x74) (succProd x74) x74.prod (cands x74 131071)
    69248289380151663344619324899530688281855999299742780587449588901178473779919119989853979098372758655961299998516522206540280411913513922893509231282613377337660421425009807563818882349059323444491267053323972257220750935998290868993527675467914834856330245492132555978562952685237966758807019488562877745028763091317490843387644249112260784435715390541755319918089953357344294678093072591541140439452664762388084054368276480021141983674540389870852865553358180390292072941857445291738225562888657027483048101980585256006771395525902183229321549046564838897238432810633367261202952972234689846792233814918473400871471224157532104820198080149280174961260800193658875326265534968435583955278919567214003137405777809579119681718055282541398407096292659854775074950146223862394091510245112468721473959357967264955478925572241168247837671139995910499082526438461492664757013097 = some 0 := by
  decide +kernel

theorem d74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x74 y74 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c74

def x75 : List ℕ := [24571, 11743, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y75 : List ℕ := [13183, 9397, 8191, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c75 : replay [(x74, y74, 131071)] 1501 x75 y75 24571
    (opens x75) (succProd x75) x75.prod (cands x75 24571)
    56850186829210765804993483373894389695524027137294018371880970249142325316773253405992473968704811896136696099833265150787114746194522221750518325895297653481758572495925416384304030541377298753126880756270434539139011632102496105239307474106623742498855368318208389537747150750380111054006534959446343329723731087937102754329912506159799563367526546951274652496286457092566511605693734367406076095994479318412056523630138490316566265712678277886962455379947561441312524896895025268104964257610418084769203640008142802359771881135469450532329277148531146252079642930716906516276919884173054547906758951786949219325639177252644539349187185422380034853478267547652975956642846913512556322908149587234044703814331172590540202349112770537865304040790661161454398055887155726534424433093956895314668642483588363511479982130672013039804740523520246817954 = some 0 := by
  decide +kernel

theorem d75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75 y75 24571 → False :=
  chunk_sound C [(x74, y74, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d74 C) _ _ _ _ _ (by norm_num) c75

def x76 : List ℕ := [6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y76 : List ℕ := [9397, 8191, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c76 : replay [(x75, y75, 24571)] 1501 x76 y76 6143
    (opens x76) (succProd x76) x76.prod (cands x76 6143)
    93956487484676553279420571451767185072721465066157230404129712882349024683894572825421091762848210513829834580718416652645029929707133272490508478792310178239551574090134178035388209197031004242503374059814063110301413413835151749100942569850149606334266222892704051550100347792782721515914841698750435813990960401377843972739808523641178964014578916467949440954767731985487589969467468656865197757940331279302447734793221838628927057962270336059520393874156341597578569668105288287384124384186702246166030106665548154667577214745904109618760453688348211852483937738172450365415096787395971203558771751935552940686993947313859252769056677623784496538373012209812456029002263875707243056080925255117199050265336778502598218 = some 0 := by
  decide +kernel

theorem d76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76 y76 6143 → False :=
  chunk_sound C [(x75, y75, 24571)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d75 C) _ _ _ _ _ (by norm_num) c76

def x77 : List ℕ := [6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y77 : List ℕ := [8191, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c77 : replay [(x76, y76, 6143)] 1501 x77 y77 6143
    (opens x77) (succProd x77) x77.prod (cands x77 6143)
    49318869840668685903882407057947043911564613437338672072904095994616513037782310517849969180467085206820061742052412043085120540781788818991668524233872760819937054707603054080360146057331596731048513439373463528572144393965692623950565674819076169379832536197750116375878454493831965966156335017262391033929388769108411261575419745919243077740234628190686117700582541795663490685460777217229442753849799440680182498123049698437446465475289096886899610518224656955353247107894606901433353898709234717927729658077824474540174585469931395920438256445072903451719445084259783279831859751898915794272101046213794588233833072047237668057314649212099391336230574989003106443233587847207887676900537515020526730 = some 0 := by
  decide +kernel

theorem d77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77 y77 6143 → False :=
  chunk_sound C [(x76, y76, 6143)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d76 C) _ _ _ _ _ (by norm_num) c77

def x78 : List ℕ := [210943, 131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y78 : List ℕ := [56821, 26161, 16381, 13183, 11743, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c78 : replay [] 1501 x78 y78 210943
    (opens x78) (succProd x78) x78.prod (cands x78 210943)
    1197129477453506179525155207598658163500835294452006306694869457813108462508040562274296425387688653441073527698322065525328518805142553859359454731813966174237937688473829823298206442269158233258394141781663731633898252756006924828505000946475367284759601314921621174428977329268850920812877773250063394087563840871772538167031281895269982970203595027638978976680903404364208976595069856309891237222642418892397056360264693641584651320032719897655081141903709317032305110800573647098854729773613385920137480015797261787611425923765600821930 = some 0 := by
  decide +kernel

theorem d78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78 y78 210943 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c78

def x79 : List ℕ := [56821, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y79 : List ℕ := [26161, 16381, 13183, 11743, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c79 : replay [] 1501 x79 y79 56821
    (opens x79) (succProd x79) x79.prod (cands x79 56821)
    258068028648980915566499260219178747645392267912270065106018593442322163319820852948901644727276482493948354308977096380799433418324410006541683340975205056330056034669215138630653886413283536938783121629774923854067961042754087340763738578438409557613526272318101244229271806455615973679966342219751362218040456971521462957073247588395287399093415088295971828613581417019124214655065503195262144290692312491745808070751312755262736610449811714367328971447735795144273434055730957009096088591267834824593296369080523313636523239323849705481288813562103459580321354145531363410374048662683417095006564031219849503341137887207822203215541098204023273059872412420543189506087555269926637747382500041271866535010329928647575457114571611056494677840838826340506174319080137631559188959557377560365413065813104210312021141587425712790693262922430149258067622904554136201 = some 0 := by
  decide +kernel

theorem d79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x79 y79 56821 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c79

def x80 : List ℕ := [28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y80 : List ℕ := [26161, 16381, 13183, 11743, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c80 : replay [(x79, y79, 56821), (x78, y78, 210943)] 1501 x80 y80 28411
    (opens x80) (succProd x80) x80.prod (cands x80 28411)
    206819769809354960714205479577481628232824591274579146060867446897973997745252484076821395120811029292870396815037210720275254581649628711372955966119646274896636131165311194152526107682968425891611707961560963201471872714325117889547550477928218763667655603777205810747134457109833594254304077405905987548244910228527914529630428365861438378713768432379002235205914877851097026725834037973439154271817454765462964354837699617392179557213415721423663590344136462945412607603999292118092876586291780459594010194829309033885720643274650523612253326777561656310063655417356190439034981470104273469398215669057924283460907630393549115135518237784287695838264163379750035743460373829991816602301905744020506842565955443713354636783168770982648136998833057427305366071038066015612617215871841368384957236037423293974359795411822814877801167481 = some 0 := by
  decide +kernel

theorem d80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80 y80 28411 → False :=
  chunk_sound C [(x79, y79, 56821), (x78, y78, 210943)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d79 C
    · exact d78 C) _ _ _ _ _ (by norm_num) c80

def x81 : List ℕ := [8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y81 : List ℕ := [6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c81 : replay [(x80, y80, 28411)] 1501 x81 y81 8191
    (opens x81) (succProd x81) x81.prod (cands x81 8191)
    809046448224954792892643949804483662132861973643210188498400073225986835537962846363562126455096526745307883425786008859810491967617854624974147280140091987415775147110822578998251459127253753900491275154697034135171767301942147651114520427096612091003744420322151002648668216460568227787163399553091681154626893047059384069396739258244745474318924467690458928671897429537811609481889233087906598277330171611642746596213826548651119691610934371212735592070755434355229508214147836981185467538833930811081791585169112910733001389416824396060575323255249576451985901370186249540512814183479443398153840417380545865470539788028271695909913728545730816034087379015993634 = some 0 := by
  decide +kernel

theorem d81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x81 y81 8191 → False :=
  chunk_sound C [(x80, y80, 28411)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d80 C) _ _ _ _ _ (by norm_num) c81

def x82 : List ℕ := [131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y82 : List ℕ := [31459487, 23411711, 16781441, 16776191, 12482321, 11184127, 8454143, 6059903, 5852927, 4226297, 4194271, 3901951, 2097023, 2019967, 786431, 780287, 757487, 699007, 528383, 524287, 504991, 393143, 372871, 262127, 243871, 195071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c82 : replay [] 1501 x82 y82 16776961
    (opens x82) (succProd x82) x82.prod (cands x82 16776961)
    188117081119231516072716442285050696733600313001096773095242224707251069438386153270498819391391774126007818334293476176227891460618292858300577298733891185699320593425626386200257537771352286854497428268462730652955497846247652142431261921167481877669700619960041458058902500554213678563167989285087572131882548950660809927382615298368438135838834018880631946601754385989307143198241744454297841345222870005474827209673573243048797191364919120541085584684838132237740494092180291149349552564124466873834442376110855737864701495788433806027210186826598805411882023533270116882008419942479133325148630152611347917578168104279648816043702435804754242109297359351790442494011746723893101647432111716389659181441330091053514849298472461995272456056832832437233523368070485744328091965535066649641873447314138360775188158286751018 = some 0 := by
  decide +kernel

theorem d82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x82 y82 16776961 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c82

def x83 : List ℕ := [243871, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y83 : List ℕ := [195071, 131071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c83 : replay [] 1501 x83 y83 243871
    (opens x83) (succProd x83) x83.prod (cands x83 243871)
    32965624281399204354000992588754138980850226315671382376438366915464940671365187965439552202434483533782239595568196077438893095874371174392642613204618917250417032349367086358449315923117078966808582850231095223749570970012541563573890143033735005002927100066946129434709845916879949080883926876196149573646768372430735478706317022813520317492771316184480215107737280315708334765918737967956074169415311872731356947395710872033272398785227424492967151976069743332314647046510874691181034254851825800256945935298729046859545751905986265882302611599457762255308763238542109148068516865443605496700979103959202 = some 0 := by
  decide +kernel

theorem d83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83 y83 243871 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c83

def x84 : List ℕ := [16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y84 : List ℕ := [15241, 11743, 8807, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c84 : replay [(x83, y83, 243871), (x82, y82, 16776961)] 1501 x84 y84 16381
    (opens x84) (succProd x84) x84.prod (cands x84 16381)
    12719728760476381191066109452823136605676140565038367307457504735875654425166591016355623832489178021620911223925137843584662400396979616353227845450533773915765397857731419802225955635379539873245454123825247057980793989309587122239788620623157256278402037058190566036800412975525282291190258675724581323428976673267669474587484606458593264760700842589141145135321811270222119191226783128271258612095770939803588847526516917568618220935556598801607137714730859814323054117878765836936963673631361923710579472994975592334885538126872343418387418266452990482909927479092236746230150026286543315619551937876958995313383786734132952461639052366268509559276060724471672886206290197354634206777590088199160385532012549908008815218949025922972767852253722072770377823735885967832686307135796898523450457884915681182287745456330702737450121 = some 0 := by
  decide +kernel

theorem d84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x84 y84 16381 → False :=
  chunk_sound C [(x83, y83, 243871), (x82, y82, 16776961)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d83 C
    · exact d82 C) _ _ _ _ _ (by norm_num) c84

def x85 : List ℕ := [15241, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y85 : List ℕ := [11743, 8807, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c85 : replay [] 1501 x85 y85 15241
    (opens x85) (succProd x85) x85.prod (cands x85 15241)
    5578474329211858141898339784677865877453374082050273905688694193722258560165680573181546049554839550264839663814265228107993448686226092270345228789687571594629416517763823794472560418024207496864828855136268717271399912595050878767564559513789421902313120313730990172488827200929780504610788742492964991494546243478480499383614792244485447863118340010131859319249550302277006889531161397195569569809325628892239435937730957637563358161126670814398391229998434383618577567565683716392342250383738506110765660373081097409966913824793161822468533215688984436623754876755310454975215953684259511140040034042309947851597882091311673875616698984358358564499292682807742236953333471908087413456902802070298592531650570949229018734295926930 = some 0 := by
  decide +kernel

theorem d85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85 y85 15241 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c85

def x86 : List ℕ := [131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y86 : List ℕ := [404113, 262111, 37591, 35227, 16381, 9397, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c86 : replay [] 1501 x86 y86 262141
    (opens x86) (succProd x86) x86.prod (cands x86 262141)
    75306863856161329821965806310019855942722207958072574525642957896287320664879571038801950294145751201910840374060722590728737131312693687050072906081811715607550404913509485298284415666016219655748316644054626697922540031794060481552572924135494850955560105690426660035834546672666307158816896637141663596365089618909590312289970773057539768425342810024827412809433204130407464784812558783792514722491879465967714195806415519576427242052801629116090664327236100135407480935608695894007561738757148821294076189503817398875353836735703442523920370767957819297754399811111327011215730052298851422386177809258556206082370354206998946401620401411276929203526507639170432853944061613605556607506241087413163103558457393946599264033287912574364654223616378442364529131986411532166749564785135878039222766282472122500012651358500486959009314685107863159117710037625540398594429506027320920617 = some 0 := by
  decide +kernel

theorem d86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86 y86 262141 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c86

def x87 : List ℕ := [131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y87 : List ℕ := [210943, 26161, 16381, 13183, 9397, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c87 : replay [] 1501 x87 y87 131071
    (opens x87) (succProd x87) x87.prod (cands x87 131071)
    6516909046105597752460983179615097975083706189729585346638979807679695417559477760071616915088383411893231354682985828737089796000152197439875633734055898844954033449291164338005496069488324478613686694886649817819911132628092462049926376269971848833572420170321222989162477227783939339734134069931569711004910420765150590955680053817644661294850148246544005826554845570354173924591810223108698740813358898827073727070224445789519861049362238490071322555189803387294866312381808723109637867273966489522139047886630035640357831101327696812438951746565538631201743568560464669350 = some 0 := by
  decide +kernel

theorem d87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x87 y87 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c87

def x88 : List ℕ := [8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y88 : List ℕ := [26161, 16381, 13183, 9397, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c88 : replay [(x87, y87, 131071)] 1501 x88 y88 17613
    (opens x88) (succProd x88) x88.prod (cands x88 17613)
    141607886892482876968878875496990362332085047545350231256632379440905670490465298753542219399518670099238956796727933112169093095371953997935337679605460376608181040268385807195489776154409451751048653421178176306730469134846378843407196754328434470278553667900988326398689164801194733218466316907896366603111074617546829045336543854008645706662276816973096629758572811069593085401966166856994590516873794153518706139995553895885025344213252547871264049223427638383005132951575094427695931594472811543475800632582519484888200966688904844884709341077730972456771832427672541242584445249435912504204353613806539963810555888245096533037547240321348614666901972520241997453015788203129828176880297268500427455393335108512357974148743758329233387834754543501275782948789403753888788693713005161 = some 0 := by
  decide +kernel

theorem d88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x88 y88 17613 → False :=
  chunk_sound C [(x87, y87, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d87 C) _ _ _ _ _ (by norm_num) c88

def x89 : List ℕ := [11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y89 : List ℕ := [225527, 210943, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c89 : replay [] 1501 x89 y89 187873
    (opens x89) (succProd x89) x89.prod (cands x89 187873)
    36812803784007416966743330624453421236677109748762898035506244691852639244281049805713697438329355806286648159481316729909423772176288466598587102459240752567491561705557208918249074819226932107623575874922461285486367377496299843299263177320937041494275023014508069502663926848491069688316642062668285952795480681056710433638168657784933095149607373727244077766610220243072032168325119458505655781044480950144442138936940863027401760248863449830265125274536646763747675574134841608207588870184553796098915756491414300354361838495733491888409351888886626739217984176250429630043854962959620820192949372584744910093207805120237785491145033667133064723537615263208268324802497157307420003920476265203621893741294583116468605385127516574639766079716893860595938927269741015969877126701335586784954950310 = some 0 := by
  decide +kernel

theorem d89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x89 y89 187873 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c89

def x90 : List ℕ := [131071, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y90 : List ℕ := [79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c90 : replay [] 1501 x90 y90 131071
    (opens x90) (succProd x90) x90.prod (cands x90 131071)
    136505629565500223122954170896327812063970051784071413379455060810524789399334009275568960163072013110507267711313258956693680555202852398720551719173994527918908994302052631804709562188772689086421287627010780215845111349393053100181787888243338949180108156606211929243371322441708788774640941945781180972754942587233355302193046239739308204444544102140675870350208499848005453015488158435041790209099076740143794003410457568103681144858601423169496960312578957613561038825094410895348999166740126030149752011439491539139772356444046346673857938736436377037284022650282520590952221789685348023455702896157218 = some 0 := by
  decide +kernel

theorem d90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x90 y90 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c90

def x91 : List ℕ := [262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y91 : List ℕ := [504991, 316391, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c91 : replay [] 1501 x91 y91 262111
    (opens x91) (succProd x91) x91.prod (cands x91 262111)
    1758223908472134008894323529961360574113342345108754702127466457769597445588442647900256642930144184847944867358275237892802234217703219084952877313289985800356591662782960760035672750044604909162722691386039228027560994958632394515785764572008691611388558598555280952223545007434415464056338573236963651614322844960200817517915289647716696166532143475000355846012766813954820973983849814411330422424567085524183849394232861273737584451260139848809816230912112104619179780005958517607796564874127379335444699411283868343398600028703584425866691924548796475469316425086576732915059742092207956762415915264720621361075247161609821562618221007820072944106689234081728133676256417318976990528268445811234842962587344232980169417984004092754595187659524691088041 = some 0 := by
  decide +kernel

theorem d91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91 y91 262111 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c91

def x92 : List ℕ := [131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y92 : List ℕ := [225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c92 : replay [(x91, y91, 262111)] 1501 x92 y92 131071
    (opens x92) (succProd x92) x92.prod (cands x92 131071)
    55942368064293205643407355363098264322385338187987007618920166864058031602286063294108349772752564585993632639145791378188840731520023682429650531475713523268804354294719922141731108314158726175275832372308115304931623256280029853641639228962635834149709533389099562669332962867468836932103875208719306837447626280576419447817365306944144780944718637766517129150328886902251885353580170343750187880620297800976030635919350803050518813696768940493289830654709054354147816453092385348825828527516399334351214749152598346033870922626665370931479451888391162712308543362647062529476881489262962744795888730529987806158259961794296085057957814713759723152867370277589703512982354016473972686960614259554399056326769079635784727707805321616549705149082396920448790314545478143986656405376379532686035033770707336729090620071384371248443299829509343402 = some 0 := by
  decide +kernel

theorem d92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x92 y92 131071 → False :=
  chunk_sound C [(x91, y91, 262111)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d91 C) _ _ _ _ _ (by norm_num) c92

def x93 : List ℕ := [33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y93 : List ℕ := [131071, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c93 : replay [] 1501 x93 y93 66045
    (opens x93) (succProd x93) x93.prod (cands x93 66045)
    453833785967487012115039251381083645300624782727566940019843707269756262313193123046177042203217258654596908773300619920268190439747858086264033238508695988107242992876958167162347482303451105737511391077413051305387774545032538005098025464042241816779641764491017131962956863381280638048974990311593704218774531149906576372468565988458500861513810479957101738380577312228662988770992497049317709887547423977788667230233595321459248146142041805487136547278780733255890460616504600361735670133163328766676528114837573042048347364114341128214750364075752923898856361875959457727384022699662991894900175295068349391666489001800772914702722652143345753647977080417956987941182287428114737210279580931478732322508999782188654540878004603456337628889173655804788008741933609 = some 0 := by
  decide +kernel

theorem d93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93 y93 66045 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c93

def x94 : List ℕ := [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y94 : List ℕ := [79103, 66047, 53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c94 : replay [] 1501 x94 y94 75169
    (opens x94) (succProd x94) x94.prod (cands x94 75169)
    4342785875780438618823843474041637246777190693969179259180757077060324189643806786761883319369507769574034699387891949494763801429462329027286183754081800301131094085990318989595560354694404187764423297321106835185236692322301428765760876810094347912156710258952700843862927680400525992785631809826671942188726786326893188921079090271602388238723235216516042607319350879401867154842758387531159478748921255916686203235660366004089903201263775429861374612820433764488044497497170227899561419473404619149394985413579145141328727223338452992743001764481305372918284209771822593997225601669848587331846989450360693661362128755814106193544204839432129910461053979241641123525416157136016412525612919466 = some 0 := by
  decide +kernel

theorem d94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94 y94 75169 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c94

def x95 : List ℕ := [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y95 : List ℕ := [53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c95 : replay [(x94, y94, 75169)] 1501 x95 y95 37585
    (opens x95) (succProd x95) x95.prod (cands x95 37585)
    167011938664977094661576216968356351290732777100144341920659639103877900246879865462896660860470674029803464061661753451115280818110389768367242690144552989415989302975052014773075360867126931191694591491086698292030859539776294193534215547609509014679496420321202884755965559876200957965153044180823725266588891055550871542696017299931890818749047343739865426644750674336738832428571952110207989206430096087601128514661786268042977021092106811405720084682321303012805809352812482580560052463692723155478829179317814249712777227825096043609336197920573034940420120601598742959650729999075732505109765087576718290643335245171107131892038139296898506266299877335269568053993330323007146 = some 0 := by
  decide +kernel

theorem d95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x95 y95 37585 → False :=
  chunk_sound C [(x94, y94, 75169)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d94 C) _ _ _ _ _ (by norm_num) c95

def x96 : List ℕ := [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y96 : List ℕ := [39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c96 : replay [(x95, y95, 37585)] 1501 x96 y96 37585
    (opens x96) (succProd x96) x96.prod (cands x96 37585)
    264908708785365408140825685425920438312824228360559674963990049599496791726579033121766459085660807400682903564630136560061554653234553254804947503754494747236793640075889942387470476015977325402759688416756778327838817622304312682741992264312430731287403561068249057231156237511346111721100974206639631718626830854617976290454147701567868412123828261771640196723287755137672474119264107685961107511136343891693882814936914178860559926997280559505719265008697272514541785218697305759347018890079065581616064272698232728472623283670728968565171014833512539796475103910 = some 0 := by
  decide +kernel

theorem d96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x96 y96 37585 → False :=
  chunk_sound C [(x95, y95, 37585)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d95 C) _ _ _ _ _ (by norm_num) c96

def x97 : List ℕ := [33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y97 : List ℕ := [26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c97 : replay [(x93, y93, 66045)] 1501 x97 y97 33023
    (opens x97) (succProd x97) x97.prod (cands x97 33023)
    718145891168982081799230048105574595676108129190253540883434680026719646891511447498681850755938175044796866767197956952225595017023512569524994093381249822428708553774773365284020551389860766600330083690453203864807053115419263265348161763751594793412681087752572670589812358488184906334219289868254035972012757141509519717967751816496795704240716730737709219764593809211607484775230837980041485443289422337879895973911870775351909416523974687863156829142603236396852904927215692203166114740770889987068310350556882756457251813321203408046609170668624773838356479408877596485296787176914130008291362536834633938844156710525876539280063533797932762785813779527623413088909355939377724166316585 = some 0 := by
  decide +kernel

theorem d97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x97 y97 33023 → False :=
  chunk_sound C [(x93, y93, 66045)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d93 C) _ _ _ _ _ (by norm_num) c97

def x98 : List ℕ := [9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y98 : List ℕ := [13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c98 : replay [(x97, y97, 33023), (x96, y96, 37585)] 1501 x98 y98 9397
    (opens x98) (succProd x98) x98.prod (cands x98 9397)
    1317373799835876894223956957150987093460682841058198367163243175322705274922534195199683009858810183607875992961865505872243444459489119055364622694742419871500230418338183227418241541008741681723233009595594726434458896498458238748977590071765470916539941356480788106226493738637740913999083490605527900868528186540360127990967210669672322087126464271815624129901306269708155485972411360600121383563376777201681805004677547881690522733261526264038320784222185366478897855012671483399833996734079381986547858054693323940648328856917922923539441757904266906698651336959389054437910654630681570380419349074424202861947808926301112436954217564338901195294579976199091631423544170317540743710186369065450059960901592647947805781790979239604897240496978278105467229376669630557403921612566859299204690662683603557481073837179236386422671767029239763299336517107853316041795089444205443387173339299042001314954 = some 0 := by
  decide +kernel

theorem d98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x98 y98 9397 → False :=
  chunk_sound C [(x97, y97, 33023), (x96, y96, 37585)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d97 C
    · exact d96 C) _ _ _ _ _ (by norm_num) c98

def x99 : List ℕ := [9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y99 : List ℕ := [11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c99 : replay [(x98, y98, 9397), (x92, y92, 131071)] 1501 x99 y99 9397
    (opens x99) (succProd x99) x99.prod (cands x99 9397)
    106557771612518807163699116772612525676853974602985570369260714642673143110571336978915295226852895092979538051356471034102527695906193544070026244422168271968248022722911776777798365363341242954689608121040406686739930201692978452751223314316304689521963718357834443870383854016456813849273934948513784827611111595505985693891108643039439815652571714234564887285245609139128294772052799189972980414807858402688841785818959856458302382133459395381441636242473727784192239000068063264464355667187499763608953484812373468440238935651162049648118931281859795467012659551119533687168500565767024888221042302844407572294797028304010 = some 0 := by
  decide +kernel

theorem d99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x99 y99 9397 → False :=
  chunk_sound C [(x98, y98, 9397), (x92, y92, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d98 C
    · exact d92 C) _ _ _ _ _ (by norm_num) c99

def x100 : List ℕ := [262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y100 : List ℕ := [37591, 16381, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c100 : replay [] 1501 x100 y100 262111
    (opens x100) (succProd x100) x100.prod (cands x100 262111)
    14797587613438894826747484021818930845472965494071717823725616690902677183164611053991556964989332229987350545153819198830847831481723704926166951087279279896525863571701865345050354241443061741804799271927084267120138063871485315527964957845798500944873896339544176836075969549399889035745603965037190283140335134520629702642250567016281729237328011042593411003307252865378951769526178351380329107932474077527229107120433607260406507953984983893288078032963033949958103904291244719761420815804996088387317686491233596264889307746584528261114880810080990521111791680793216875041092740946318532452426873612476722315786907803781084302862137858683261144729398257297375787929776471307513326377659540025984090399534983327912382089325026568379237113350142897809591005987252718720741538155908354040757843950898715405262602410798370111939045681611078690195414524562 = some 0 := by
  decide +kernel

theorem d100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100 y100 262111 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c100

def x101 : List ℕ := [1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y101 : List ℕ := [786431, 563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c101 : replay [] 1501 x101 y101 1048573
    (opens x101) (succProd x101) x101.prod (cands x101 1048573)
    50238601626050568238288052212981234736143994210688566082419803808468605675988069792867622347780428970989567718719751102980493887811503761155983685535998702942455622035177509420847754869836229246812259429707002801949283557606119853730612605603172280075834637914282851251618852696381500940886118165706816997274431615363416933124653027236037132328346425884981495483725315173406431266610671283473140070943914202473004265395874084006043436515439525869224401167640945925091387744422302391385469668625237765436611711764357720582153905363083776819409357489189667960754656676694513765557944876090800727508399965997891883755973280191317111301764572910190318538019370 = some 0 := by
  decide +kernel

theorem d101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x101 y101 1048573 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c101

def x102 : List ℕ := [524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y102 : List ℕ := [316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c102 : replay [(x101, y101, 1048573)] 1501 x102 y102 524287
    (opens x102) (succProd x102) x102.prod (cands x102 524287)
    19282692915838931559301633323584658997283999336719412305051154812157385642417387469570401920443340358104094189371101723110113237276654440982559319717975548762263705360492759579189935685879651398963970938799435181925713050609434463192006248565095787811006375027730692932210220756242273648618903540463353867931000922751606681064851531589527875690309854061042595627393497102456813656167419336046717952161783377486918297515439584591450172077823958701860195763404580979582523524279800991905840789818124089083724345346023751046721745210783008185578755672343430603128926229498715585824882298781999029972769317389081572238107631203989262199648106115011295706024670004979035197459934174161383228398745144068108130473449168763756814515233777031707522181218680557719526716182553337442645425333517074733148498280077818269570050993302737234790986816787938301975974855439843904845981189327835252561034 = some 0 := by
  decide +kernel

theorem d102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x102 y102 524287 → False :=
  chunk_sound C [(x101, y101, 1048573)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d101 C) _ _ _ _ _ (by norm_num) c102

def x103 : List ℕ := [13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y103 : List ℕ := [37591, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c103 : replay [] 1501 x103 y103 26365
    (opens x103) (succProd x103) x103.prod (cands x103 26365)
    607919604602208999081636618487992153420794995070235915830353793069184307712346526137282291181132828121146800381440595582819817410508523865883559143049575051942175742020822777210416566919442737736490892805104955581790258544723062765024647501896632618157222005204296312986532348785038945522483417493959954111591134722908446838378088312424437307817792968682800052541134533184179858653348908058505800893916043378083780913239292275627680206304718978919753991102576412136858435684895894263543090344176809259073420952786515251167121628112590302758813575279583176644462615493854376011257574758599066032520534405765174842862044721922070650311541076563764590350111072793272691167639818296007467179972975678159266094529670745456846333463366824457645824648236936148091831250106828828537457876819442831004567974 = some 0 := by
  decide +kernel

theorem d103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103 y103 26365 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c103

def x104 : List ℕ := [33023, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y104 : List ℕ := [16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c104 : replay [] 1501 x104 y104 33023
    (opens x104) (succProd x104) x104.prod (cands x104 33023)
    12448115481213116737504622761251021073204660182855942927988209929562721114290599927129710863423791667848654773708821507047646092457675459272494213381895869829594165361810654609981557186192958602440929718009157118519771838122643394843880127369652539628671327406016017018979400206289783550507531371758677837848536045719796172378928049011517566368299628281652184330074442470374641844960649146296634543521075966521917687287032813852546815434334064084567518022461523210584718319254945984831088186976546334092624093032044722539278802706097906002696753378413729387882411410129506276833864798189389444567268465282873874330624571706787257622397604498 = some 0 := by
  decide +kernel

theorem d104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x104 y104 33023 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c104

def x105 : List ℕ := [563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y105 : List ℕ := [528383, 393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c105 : replay [] 1501 x105 y105 563663
    (opens x105) (succProd x105) x105.prod (cands x105 563663)
    5824266111829769072971357168641513692105420414340439066309598712899726783611223440568022520004861317431524976685790374899993217581860542062686983873288083747553578577668952057534040722906414783958890179140035703813417919345048161423541300185807472108213988179983562826095483808764269501744982538382846428109830524808651096579920700511935203150048401565205306687808082907509601403995711306711805287715675674700535933839868248153169883420838101311829520506598119603504605980733773523218217285172611612347021329525863539285239201939832592506595658 = some 0 := by
  decide +kernel

theorem d105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x105 y105 563663 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c105

def x106 : List ℕ := [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y106 : List ℕ := [393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c106 : replay [(x105, y105, 563663)] 1501 x106 y106 262141
    (opens x106) (succProd x106) x106.prod (cands x106 262141)
    164913038018329941251798252753050223996782255653299221695765789496086690162518149881911740177692684350659938346493913976473378139870626399698037830507755784502595432540196373414581099789839843485248539211923328442512896421360459059032400854658481450679219510918542629543379180642826786215996937084927166527676484914633164766030151634454084838485747222289206406882690187695633058408748197720659225422331008978989492464301997341455591643300296156713489892546631334642107619314262050593225059416290882825256510639555090378867907646692289268979828130691488661520487389175332834309065848979578364771575301482647674528243920593492424173993 = some 0 := by
  decide +kernel

theorem d106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106 y106 262141 → False :=
  chunk_sound C [(x105, y105, 563663)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d105 C) _ _ _ _ _ (by norm_num) c106

def x107 : List ℕ := [75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y107 : List ℕ := [79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c107 : replay [(x106, y106, 262141)] 1501 x107 y107 75181
    (opens x107) (succProd x107) x107.prod (cands x107 75181)
    1040543504932401921706857514397379495720105491181998288956684382082148409051123157968018619913164849826094685678716725778712952218159302026495417442668530450864181543428528144185940313971951234057380204445362488497414818262404406470537372345023848504596665025630067336484872433746633185554017559793302112065103521657325472134801878389522805673084582204765887670067471537270024645126354454434520843761999471054822266372653276801568367319678751971000317590799316857572818803816131953861408781959590086616491890867572141254323897523237195190977172976338556275721674998746866684824314035607874312896057113711695166183776370352198622093576619688966847429480329675111022191689568789958940537168468849454710924829573309382595918863863383616992934178638174561781386971579858232332896032753094976812566530776181706540552041982784038969955784319298667031787570821774869867417602346 = some 0 := by
  decide +kernel

theorem d107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107 y107 75181 → False :=
  chunk_sound C [(x106, y106, 262141)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d106 C) _ _ _ _ _ (by norm_num) c107

def x108 : List ℕ := [37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y108 : List ℕ := [33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c108 : replay [(x107, y107, 75181)] 1501 x108 y108 37591
    (opens x108) (succProd x108) x108.prod (cands x108 37591)
    7573964941525648000968181476717790127056230093795920848667627727404145514511939274119904799943226790884523285077213874769666466921199448277507580854851072367552299264168069923451342233699355994234611798402319348485674568618068310626765962566675665019725712876788701165723487597868615771043891601484397709083132448755104694441735779286569423777370335092235598796178009172366771870449948282292711783300974993415560385384884339290309598578343841121759726712367854980839714558749511679400995256902858485060359054386372292799794706665285372723971274304034195756507365844768618162500595474836378186 = some 0 := by
  decide +kernel

theorem d108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x108 y108 37591 → False :=
  chunk_sound C [(x107, y107, 75181)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d107 C) _ _ _ _ _ (by norm_num) c108

def x109 : List ℕ := [16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y109 : List ℕ := [14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c109 : replay [(x108, y108, 37591)] 1501 x109 y109 16381
    (opens x109) (succProd x109) x109.prod (cands x109 16381)
    532977637421174666815692472907680072210990421531880394875747081584195190250094490631774845467832585352042373611876767026408654416264264377198729488911605451422964730282495087913872301467658710522696136096576797924138431412079407205091493788127461971435993231003513434113131052006197461092148953060182006275996846366816777224958897100887380087070801219608131559164251007715135014563338143583020605512218038246773421434433499761856108081885770706201477001640178137202229561928245231133681705853595825957646562246702735091928100527558810272596116684466470038434779797451380800412733493614443100496858878452874 = some 0 := by
  decide +kernel

theorem d109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x109 y109 16381 → False :=
  chunk_sound C [(x108, y108, 37591)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d108 C) _ _ _ _ _ (by norm_num) c109

def x110 : List ℕ := [11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y110 : List ℕ := [13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c110 : replay [(x109, y109, 16381)] 1501 x110 y110 11743
    (opens x110) (succProd x110) x110.prod (cands x110 11743)
    5071206016604293461052348507998097194195211494457804854971708814047466801411173229549002051543148776577093825149540478251687696628805434204911012419318606058387340009758445514540712795223231115866813363145830757595355501047918998824112013738933854479079577197690590365982447478266442040085330093418723649934760156904347808007327181680298974447474383353344647552561639497826341393422717539106978358666517857282736875865922382294042784885171544448200878166928377623641342418853867208516386495633449995300156929943353661434041786788137943606624110447523126264582839866783371346329294434282925212857514059714607679036202798894587729203757704031582962902128480546212368657909014515269788774007866154526096740543720695360894406579792618272380639935685860447253913829560903921606345632263320138402607387263046400322518547115625811733131208346505097617380629538735724423959808949082450285881865832842 = some 0 := by
  decide +kernel

theorem d110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x110 y110 11743 → False :=
  chunk_sound C [(x109, y109, 16381)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d109 C) _ _ _ _ _ (by norm_num) c110

def x111 : List ℕ := [524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y111 : List ℕ := [504991, 56827, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c111 : replay [] 1501 x111 y111 524287
    (opens x111) (succProd x111) x111.prod (cands x111 524287)
    1328080435117983207054370285509217311360262532641041474574081389912540124402353678246076501087845781916944484664964918000006438234319912850056764825830456619397886802913930127336911697497610678653201501513410482836065758033624232795652560001351940268281682383300180905129362523316820071301814032095353762415189512001849770657316463185423210764153901048917013971482948626565930122449374380267920977599929820081978136489776451433148642476734364418247096470079640429311941791554634357309861139641047360961295713167560768418394086210586521294257210973291314120847852723988492473934767031222224002106887055672979697641764909530982495009884510235749404297536778335334768419083385017674123654631743776823719479858172681010469682672780262989208857932943440477239546818665314549854794862852652403772000109985801758929569839377531103475575316137292967824164514268366528875780922970576720651402 = some 0 := by
  decide +kernel

theorem d111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x111 y111 524287 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c111

def x112 : List ℕ := [8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y112 : List ℕ := [13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c112 : replay [(x111, y111, 524287)] 1501 x112 y112 8191
    (opens x112) (succProd x112) x112.prod (cands x112 8191)
    90195965461062955722023400247834296982351951292564674548311167267368968886096575313587610493400080563607216619445033280205072234016957925048747155430090907119947666760976685288018281814696263323478465091503968346719466822667601366009898254671904537107473050940506726445641270536058322245204294597962000580994709387954918340932578141871216494832500251135944199336214356299702952575359705187419612519568405465353256044263937888977889836481365630406808710505410267860969197001124715632451355329776191007414258925038457470011923034640911363561011938358510138060485708338104400075431198906247898311405117954485151143393247889716766337268060733234773036876028423748187753321817359960711031188204583245985996683495212174805820014936345194 = some 0 := by
  decide +kernel

theorem d112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112 y112 8191 → False :=
  chunk_sound C [(x111, y111, 524287)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d111 C) _ _ _ _ _ (by norm_num) c112

def x113 : List ℕ := [8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y113 : List ℕ := [11743, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c113 : replay [(x112, y112, 8191)] 1501 x113 y113 8191
    (opens x113) (succProd x113) x113.prod (cands x113 8191)
    2266243457683305390556635956843633935240806940214202278254871067889790074829641223613447822438810335064042698698692590175692618575423039202151595033244753923912782834722629064562092935361160269868563876401821151633326619641329673665786869492750170209677492960705445268782139930557056872515372888716695870675234294921371206523877165999609316538038716120017398930045631122092630591236757141670622184581287747921448775740121160765930606086473118325939154724430133778096326336458904270570829920877410389423298716242656992569681689543154137403836649683850765818832543938805976627138260481618620022433156165908218346637160225923110593300430181546429607630593421805774122 = some 0 := by
  decide +kernel

theorem d113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x113 y113 8191 → False :=
  chunk_sound C [(x112, y112, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d112 C) _ _ _ _ _ (by norm_num) c113

def x114 : List ℕ := [9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y114 : List ℕ := [9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c114 : replay [(x100, y100, 262111)] 1501 x114 y114 9887
    (opens x114) (succProd x114) x114.prod (cands x114 9887)
    1333455116276970082561889546968250509865870260609333285330180797646514224952375469807261174257199657658538902522173492939971522403439478633325804395515961143881554322492402022544371235538981806513953694318856658059072128531362646848224866010494467040283391440579484586748300339034525914245078392870582124715970299941036522110088051157255526391782189649308781687985539148531584365043256391608965254247329608416018805937309948995858474760277572953226493730274121153944223637957811339308808663980042228605298049557492065538138362917716757349010746655299029169268122613596755241400636515918282192560144364036031125387076808938158461658772885506671714594893915021222026274980776747130688463918873827971621529365416371446140561557967434 = some 0 := by
  decide +kernel

theorem d114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114 y114 9887 → False :=
  chunk_sound C [(x100, y100, 262111)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d100 C) _ _ _ _ _ (by norm_num) c114

def x115 : List ℕ := [9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y115 : List ℕ := [8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c115 : replay [(x99, y99, 9397), (x90, y90, 131071), (x89, y89, 187873)] 1501 x115 y115 9397
    (opens x115) (succProd x115) x115.prod (cands x115 9397)
    2042882318519100239955248183529506351505436203752774216132765176944842837618215133022027529524114022620908066242873825796267005635331822659596739825886955049172575598802099534291684865994623959970101055136323714019645003295671110629303325465254601438785614349500942003348894926009587444820910409703779568212093368362867639918143758583563238266241731985305897681923003772115130608067721350435129096391687792875269389182853881283787655582519372504927261275624919570625955211154695290325672345995968161121879505365937581112581018657021134857097455634307016460016721777707208708249336536376207213082128760910688580773197711181986 = some 0 := by
  decide +kernel

theorem d115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x115 y115 9397 → False :=
  chunk_sound C [(x99, y99, 9397), (x90, y90, 131071), (x89, y89, 187873)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d99 C
    · exact d90 C
    · exact d89 C) _ _ _ _ _ (by norm_num) c115

def x116 : List ℕ := [8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y116 : List ℕ := [7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c116 : replay [(x86, y86, 262141), (x88, y88, 17613)] 1501 x116 y116 8807
    (opens x116) (succProd x116) x116.prod (cands x116 8807)
    778925526256946822542857998654928790576301980978662646022761263554676912035948779725386558189659248852066903913822674103525662794462276413856527189220499982220524863449024298062829228773423100363976883305653485400434854433406038474038917346816081581415715908890016982744247468134158770567099745280520329227068116617908375417844987933230802521029749816516801079241655871382661690872689925791521412930682932137739322158088891918881631515318353698706796067972102700638740372524838472986806253122782460424624533275728279828700472482 = some 0 := by
  decide +kernel

theorem d116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116 y116 8807 → False :=
  chunk_sound C [(x86, y86, 262141), (x88, y88, 17613)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d86 C
    · exact d88 C) _ _ _ _ _ (by norm_num) c116

def x117 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y117 : List ℕ := [8191, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c117 : replay [] 1501 x117 y117 5857
    (opens x117) (succProd x117) x117.prod (cands x117 5857)
    2737236926461612960686399777527430591173842567701288739201871243195266380810227878231742362857964410563455550255757610250612132849024389987692163554787336271366871150155264262014089173706381728685191067854455207693830420358408429061379148852338355281332559725495478878327396259511357136990777205183896439366488005231496331633987473624020857684806696914075281418995662677081344489149852895842086317226809784972415664146903587618321935231778301457522342740807693364646012437079453019303586600196572593180779376053167766596826234744176996746170372215197229267148328821722083238972874005810584551277620486292995822782174295584872568099684363048267530728041100459826074049002445127913162030478427157899855027930604366430746942239752205078398809757626286816687216490411413244813058452017978051320333022873374522217931946 = some 0 := by
  decide +kernel

theorem d117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x117 y117 5857 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c117

def x118 : List ℕ := [7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y118 : List ℕ := [7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c118 : replay [(x85, y85, 15241), (x84, y84, 16381)] 1501 x118 y118 7621
    (opens x118) (succProd x118) x118.prod (cands x118 7621)
    69119702227015893563209851205891377712327375155461692886012661381480288920918877440113288922190941782564554826711534316995390579565831670835345726983689803054844110935490857700363848260326952486590028245886208902266151133622257732322068888650501529130997835129396813753007797662044982341375472762177301437769680173628262581695291487070859477656086136158530671501755570138583828951052374565880347827650515182595988157455768112978527585880563149945798692646304797139767203827325816927565111897540791117557651725289418291338 = some 0 := by
  decide +kernel

theorem d118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x118 y118 7621 → False :=
  chunk_sound C [(x85, y85, 15241), (x84, y84, 16381)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d85 C
    · exact d84 C) _ _ _ _ _ (by norm_num) c118

def x119 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y119 : List ℕ := [6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c119 : replay [(x118, y118, 7621), (x117, y117, 5857), (x116, y116, 8807), (x115, y115, 9397), (x114, y114, 9887), (x113, y113, 8191), (x110, y110, 11743), (x104, y104, 33023), (x103, y103, 26365), (x102, y102, 524287), (x81, y81, 8191)] 1501 x119 y119 5857
    (opens x119) (succProd x119) x119.prod (cands x119 5857)
    230538922474778753125320000272727648366500049958847978300775596793661915634385528219959010420674851443387426119490020815248474988180174540560699509759447154284810464447352906519952029837083979134137255133206470444821065385703760282861213715575244994864919296974994835285516252809891924175080155651883640613236779162311833383323603489780216559164242176745528953094563263661968741127354995618075187181014305968380095583532197267575096572993308017509903431713723341459136233120201158195638054681189615531698012886199451745867198205912615085467755656761068354960020912338024702408664771951657559607956806457280511702334291221168064402073676528333673846768781239048998410364801245758902963117473849038824150782842969248200266782033991838589429751517740081781934006362934861453949586291600300058879138046771576470227731494987348546633216312758331412747141836262182696068794 = some 0 := by
  decide +kernel

theorem d119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x119 y119 5857 → False :=
  chunk_sound C [(x118, y118, 7621), (x117, y117, 5857), (x116, y116, 8807), (x115, y115, 9397), (x114, y114, 9887), (x113, y113, 8191), (x110, y110, 11743), (x104, y104, 33023), (x103, y103, 26365), (x102, y102, 524287), (x81, y81, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d118 C
    · exact d117 C
    · exact d116 C
    · exact d115 C
    · exact d114 C
    · exact d113 C
    · exact d110 C
    · exact d104 C
    · exact d103 C
    · exact d102 C
    · exact d81 C) _ _ _ _ _ (by norm_num) c119

def x120 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y120 : List ℕ := [5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c120 : replay [(x119, y119, 5857), (x77, y77, 6143), (x73, y73, 32761), (x72, y72, 131071), (x71, y71, 210943)] 1501 x120 y120 2929
    (opens x120) (succProd x120) x120.prod (cands x120 2929)
    8152537115261368425708938967685407750040529054575028547986204874941354083288286025952036950967096222318181890653269549637042350986815080311048673534984518479216006878783822863990200243869719209609909296050400621894120728779730235903769094130257602775614958011679207805253780456123667050761826315467627709010429412265146975327999183031603607416283247227639985001881708316962880638404606174949315912213058025537490579629194583806187489260573111682889999976843797268532416788157787880327689230285701923670264765000965071133460206759757195236502932532067474999958358802433093631145637532069729059581347042789793642966042793 = some 0 := by
  decide +kernel

theorem d120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x120 y120 2929 → False :=
  chunk_sound C [(x119, y119, 5857), (x77, y77, 6143), (x73, y73, 32761), (x72, y72, 131071), (x71, y71, 210943)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d119 C
    · exact d77 C
    · exact d73 C
    · exact d72 C
    · exact d71 C) _ _ _ _ _ (by norm_num) c120

def x121 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y121 : List ℕ := [4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c121 : replay [(x120, y120, 2929), (x66, y66, 5503)] 1501 x121 y121 2929
    (opens x121) (succProd x121) x121.prod (cands x121 2929)
    2275520420265007464341759298212332053203486467410222485042396115806174436574556522232862491125079502166782797573607244235432188387491115895682183572087058475280062497775771155037627441927182210243743439771951866487329410538371119316002450912214898201346322447043074589479205315389839463946391452431153862940436160199605713163235142596185537751798726027874490291180906698506386876938003273831229794832324768686845255205460930700961068607301323768821697617050096633408434239452503286254819873943067007156037354420101530218019063567758308470552542593636963244275287109326111060420504543340564844967367193218289257487159524349202182417655879417408103908587311737221551637136690280266288821053914926421933360635820171751775213864273100675391021038955667165435915197817330745792090926676273635823247969026547830464522378 = some 0 := by
  decide +kernel

theorem d121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121 y121 2929 → False :=
  chunk_sound C [(x120, y120, 2929), (x66, y66, 5503)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d120 C
    · exact d66 C) _ _ _ _ _ (by norm_num) c121

def x122 : List ℕ := [262111, 131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y122 : List ℕ := [210943, 98047, 18793, 16381, 13183, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c122 : replay [] 1501 x122 y122 262111
    (opens x122) (succProd x122) x122.prod (cands x122 262111)
    328057722768126717227543311729604842284670763667037788006447570602010985212079005181361132785837398333726580412116687815800718165482813920242198549785119740636813031077294431333599271788654809319043281616187413226128097167717967932762582140110159084240671059794586030423299960424182580894545216256896513034862447031526714292192632095420059294430097064165207134982388913787055398581317543234128986732614025143905367319433840341044427601850872095033278049591455754947859128971935505316293204364886778769343658655482494546599266779636970494195976667126329899741071681180054563214749431025314860663993247333611053992745125065764456679319583092761692358654562696076062183236470199666055927687400199051383539234774398054852905 = some 0 := by
  decide +kernel

theorem d122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x122 y122 262111 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c122

def x123 : List ℕ := [98047, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y123 : List ℕ := [94207, 18793, 16381, 13183, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c123 : replay [] 1501 x123 y123 98047
    (opens x123) (succProd x123) x123.prod (cands x123 98047)
    103408385430142629526611251573489616448404425156562858223057238013895803011604473784041840107966703354699271793068946834764557911153319353509301371588499198876986731792621685939053829178734864074892964752923241515685156009617553324688020778304648689440150826096354137904185994177344305778575459804222237016617281577982734362938439010176181427070376783123092896453797254370916701352433144855785289115131243795520013769877435379035942342832732176735667585382069587009643720630812932208218947740741163127111975982689005508282263011358705292280357909897469169658934340576946474 = some 0 := by
  decide +kernel

theorem d123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x123 y123 98047 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c123

def x124 : List ℕ := [94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y124 : List ℕ := [18793, 16381, 13183, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c124 : replay [(x122, y122, 262111)] 1501 x124 y124 94207
    (opens x124) (succProd x124) x124.prod (cands x124 94207)
    330562536762434689508889475665728409485737300360855639011983352021087874555770493499046905309676006994130636565034167779401864978709933338669365318135379130485551726554997359755657963382081094376955913396714299706348640634720718237037970510588319451646165916445110603087273283094227523006887642111179283812295414486589698730575281532552758010693957891047844191709381629581211601943938799737752844795056848197004944875149123653929049604152359553709085127315543244334186132378100510478096109967206454426935945506944409545908800879242815087124984365332174325679982982333925499606143540552379446012487116012028322797715751656859073821724382657793438665085352424514950532824072085089095832436146888275238539967225216609968714 = some 0 := by
  decide +kernel

theorem d124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x124 y124 94207 → False :=
  chunk_sound C [(x122, y122, 262111)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d122 C) _ _ _ _ _ (by norm_num) c124

def x125 : List ℕ := [2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y125 : List ℕ := [4194271, 2025103, 1568767, 1048573, 281887, 98047, 94207, 16381, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c125 : replay [] 1501 x125 y125 2405791
    (opens x125) (succProd x125) x125.prod (cands x125 2405791)
    2941080745570395671890091408014085911576721577311214191582980124836242071856623014666295128297868104725542105677890598576552377226692990934037906043906054609603341532276381954698423601916215205075373536436471680425349599175710765751046597704894430111093038696388178678320707246242274319798782026242592350168673810498624698888846393411877952200736193330396874531345460426276564547075953696744334604370016996992652043836724599272595089078203364457838983963891843216777378466041510951949372635878280231507061041856857968308945093767052500618535613093210089282716982160466988821233423998088184393135584646967062775966881150438400806657955788143029581337078603337136275385685634271623090445249941226879541365009344355078529309876684846073676817412292689170597476556091072825629924199947013628392454628497476660103312588464595609 = some 0 := by
  decide +kernel

theorem d125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x125 y125 2405791 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c125

def x126 : List ℕ := [524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y126 : List ℕ := [281887, 98047, 94207, 16381, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c126 : replay [(x125, y125, 2405791)] 1501 x126 y126 524221
    (opens x126) (succProd x126) x126.prod (cands x126 524221)
    108168667181347069350961950800446020819596960637271404489088534293531493253824072447487942685099225931655929585810917945217030156991486709184453629134639782070834355900384980985466107303630071131256217838657277728049281090598700597554048611973252941150204862632452557551139130837797470372766530047558120230997150797340002657096248433949537231312777611063287689634839121478567906518028092712102165359962530433686210222110571948087651854011767401997703007199998947375470926570531616479530931055705150600306255818535231877032097165009447742948794041673566634520346179366375259051730716441383454876720949770234873639511171204900857498376795405781326354639750565302753383525396356948102338361505792355303044121910631100554393626155300127298157763500258545828661798 = some 0 := by
  decide +kernel

theorem d126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x126 y126 524221 → False :=
  chunk_sound C [(x125, y125, 2405791)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d125 C) _ _ _ _ _ (by norm_num) c126

def x127 : List ℕ := [75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y127 : List ℕ := [98047, 94207, 16381, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c127 : replay [(x126, y126, 524221)] 1501 x127 y127 75181
    (opens x127) (succProd x127) x127.prod (cands x127 75181)
    3496139183001938685191813985487299524366671660348757548228288239247739594280717172497112364047160974464188120398231456736025927788500081597024542101379240056485903009837271670430207276254677278645231823134018871601178799063415034733612468729731326833615726417663319945233267077113299327261448251572435960532704211744768770101529848769504848456380243309559843125441038504057220984095060002256680776514433276154716348798814500025638562104339183297652176614744246485428286892531577346219550030622753979459852921657379217461148581769854612762190863811830022616946503160407803529750488464144291584746462112650850552850592753180119982014127783528064691964933928780416131565755753460730360459282439527632591761583612260940225678188070103175617609095207880518910090104853819328769935888765019715799378724250240047953739064899213718777189460221312190634 = some 0 := by
  decide +kernel

theorem d127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x127 y127 75181 → False :=
  chunk_sound C [(x126, y126, 524221)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d126 C) _ _ _ _ _ (by norm_num) c127

def x128 : List ℕ := [4194271, 1048573, 524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y128 : List ℕ := [1674271, 1568767, 281887, 98047, 94207, 13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c128 : replay [] 1501 x128 y128 4194271
    (opens x128) (succProd x128) x128.prod (cands x128 4194271)
    183409138948146301817309389042949204865672998536233498434779072966093131750099097817290616808556657184968101237829533040787953040932125948819064406935195030964240271829437597888277806289156892013600302933566834770805398504406566212036655200922749750393871047965768163065117923993992625015687350089622439784964586151557214545281645747062401458577175357486194049245241280966747186643302501765507201895017363486024526997138246460692610567088443461199955009585828643866183974 = some 0 := by
  decide +kernel

theorem d128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x128 y128 4194271 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c128

def x129 : List ℕ := [524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y129 : List ℕ := [1048573, 281887, 98047, 94207, 13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c129 : replay [] 1501 x129 y129 1048573
    (opens x129) (succProd x129) x129.prod (cands x129 1048573)
    3745810346663933143268750823274983312617687809223847571626374581969116700780043758730154241498875162506311268897387678334525214221396957577823278723619288292682841550649724710721431689737795383223192580533765961162330811192418741085270889287119139996828766160055349272431462080174684311022682752282017576100426189974265927360783592058573846315856341076828414393468252610171804866573491347231629601764952127748472718064382535409711342133122414229697460449402951268815348963070611591170325876309002200218 = some 0 := by
  decide +kernel

theorem d129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x129 y129 1048573 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c129

def x130 : List ℕ := [131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y130 : List ℕ := [281887, 98047, 94207, 13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c130 : replay [(x129, y129, 1048573), (x128, y128, 4194271)] 1501 x130 y130 262141
    (opens x130) (succProd x130) x130.prod (cands x130 262141)
    76260449020504175321638595065307376475093976123751495426297262775155065561157332784535025163213668727726138492726182342565074651795699314175405990212978578384437719791614008087902969143323316647442531474729623215812010047635426284277641216042617877826720376003464761012394038869574158473724015436215171876533389982869155728632160647422119984781376581618592001285007712490832490600504829071344353359388011707492430773233637434548025928525950171029926132704066028730974311169822572503648179149044912156087679741628391957619450578175041436898198976159861954449378027263212457824632978813588733595672520529100652459768167503501044670335314512659344983717773682928571034198678952013508790040770716314 = some 0 := by
  decide +kernel

theorem d130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x130 y130 262141 → False :=
  chunk_sound C [(x129, y129, 1048573), (x128, y128, 4194271)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d129 C
    · exact d128 C) _ _ _ _ _ (by norm_num) c130

def x131 : List ℕ := [52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y131 : List ℕ := [94207, 13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c131 : replay [(x130, y130, 262141)] 1501 x131 y131 52321
    (opens x131) (succProd x131) x131.prod (cands x131 52321)
    4665182038613110823621187142550022089897504597294526522263559297622637855201853923195459840294364484367507803435763335332119829768487441768055351315876440130377482111688903429022823242863090865389246220863068365825890728068614808677767533030607234371681838698731226115842611339709903907718516725913008321188590899427653964216272020277465586376926020820075313406308724849012942028334546649410471618982284540931413500198506274770935522116379512731783849684024732288786313663699517264043699669944292660193109161740931123365402915520047275331255202770507075374734834015039254247382450045316572009649175531584253554587602314128913804001799338973506718186020574010523709640718013009180402547221631584339107326282 = some 0 := by
  decide +kernel

theorem d131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x131 y131 52321 → False :=
  chunk_sound C [(x130, y130, 262141)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d130 C) _ _ _ _ _ (by norm_num) c131

def x132 : List ℕ := [94207, 75181, 37591, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y132 : List ℕ := [26161, 13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c132 : replay [] 1501 x132 y132 94207
    (opens x132) (succProd x132) x132.prod (cands x132 94207)
    4798657841202217183423123006729121343564159420246916738117363446053247078751533271960351450825433339977849983239261796678213527762937684407512458812469056522084975086189100254754738822658663685206488362289001359431942774257297479912386248591238776766132471547428627067698296410255666814686813438592943967264048055428890030284401788310626046117074638341904400132993863500241075426446165303416721731116459110552973821242705125996622983581135989463231036136048479636217331211454020177325674388760889582579833405302366511697150386094000626889716900540963616486081556059285099331147944486739750362603490037872683219078019915883992148365623221431592203298058248139105018837597351855981815707152453759364997957279005030877093734749445932372319741756512896183288325520420939752194738064766924548055157662451449016597475025142625467152277105850025498186821058637217511518432583821169633093907277098 = some 0 := by
  decide +kernel

theorem d132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x132 y132 94207 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c132

def x133 : List ℕ := [26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y133 : List ℕ := [13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c133 : replay [(x131, y131, 52321)] 1501 x133 y133 26161
    (opens x133) (succProd x133) x133.prod (cands x133 26161)
    233613652973565045577397995975491225367311770188772517853482513746347776641106616192225074818737048444383502224631097389855569415132693370350688700548055945244850478379650426159833959778948406382400831972699937432414858018645137787509999864394187460997215969561020263786482234030924773945673809621570982382975602057616705360196331834186947819799598756447440232312067575269964642623202844975726856699934946247183874456490994098564074820563150342255521345833550170142121029019056008057102311935586221934522174516509199275705391557417552398616619859531885427928325941773113875805957913425262934233308580036582049519498652051691391655749081935480632007313866409677682974182075656961607849 = some 0 := by
  decide +kernel

theorem d133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x133 y133 26161 → False :=
  chunk_sound C [(x131, y131, 52321)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d131 C) _ _ _ _ _ (by norm_num) c133

def x134 : List ℕ := [13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y134 : List ℕ := [9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c134 : replay [(x127, y127, 75181)] 1501 x134 y134 13183
    (opens x134) (succProd x134) x134.prod (cands x134 13183)
    18448924489013908111567741159176468265864480282548509611168231940051908707207508208452961895930183105055494317316591742841294480075493876545982481442493661315690701977744800788042532413662460135039981561697284493218893375038603905561116641665451797290546031613386912860134330280059383258373323671348479410754311127979590159777481896169242612549087973057793395008602832563083297944772703020116938804220230356726109460041873941978813331992537034687901176738414382965209329240611963884959223961205797977804343921254457704224315180293887138299101343486157246270951410942470770840171515239485399813232847401629956945442407486372972922624617012453712039138483732604520221527255796174430702109674540042072142947854689274810483285753578549792132602480233319251308395676988757073671448923524735266007996981335830089717495270400672048799259849109497877368649332580335293182180938695930587538 = some 0 := by
  decide +kernel

theorem d134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x134 y134 13183 → False :=
  chunk_sound C [(x127, y127, 75181)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d127 C) _ _ _ _ _ (by norm_num) c134

def x135 : List ℕ := [8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y135 : List ℕ := [7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c135 : replay [(x134, y134, 13183), (x133, y133, 26161), (x132, y132, 94207), (x124, y124, 94207), (x123, y123, 98047)] 1501 x135 y135 8191
    (opens x135) (succProd x135) x135.prod (cands x135 8191)
    477913923729153646283988147648916121120656984073793479571924764367215170500268565540228249094512561353912332559729657037962935566785743244118321253449195498266791112110009599783357177476488705807458237386467802477473420617546511445406142572293399505591222774122642238031132075689920546051278288789800385408218276843928240072455045971516833982426420155835974370780443504569457458950598199051546816845413594515798629617992520143641003601887210167830158734441515386356949562344031492643250103216083359884140046495323923293163979005479037840677642957047137262281513673674088299559314994237529127645336616594780986874367249689983723259086238539141298741429716641511689535850992283986854847674956463825823402997796226120296658039200228791987573211652974740664609481196643466 = some 0 := by
  decide +kernel

theorem d135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x135 y135 8191 → False :=
  chunk_sound C [(x134, y134, 13183), (x133, y133, 26161), (x132, y132, 94207), (x124, y124, 94207), (x123, y123, 98047)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d134 C
    · exact d133 C
    · exact d132 C
    · exact d124 C
    · exact d123 C) _ _ _ _ _ (by norm_num) c135

def x136 : List ℕ := [13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y136 : List ℕ := [15823, 7621, 5503, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c136 : replay [] 1501 x136 y136 13183
    (opens x136) (succProd x136) x136.prod (cands x136 13183)
    4365713319958510048638498362016558485242027579088537715551620343526774155596336615436635133281583849655915659702723579878761785153517269511925923716272536289217743146707089085641675112882028951810357666230212538387217322711517467634951431847639954343661772071516258453901833650705355701990723993356657164545049889669053056532496292359206172961142768777748705169420121298371417620553028660354174619333229103216509759979746892521286948923169046042406006571310817235200879476947320299154434877312111595299930382137697037641954888775849980543285769503574518416179089027001507763866711964570202004864479068729579557131152593176708791494552576403576469717856548317479881140238794130728854690353614470010238136344472545430484112928671761816208500419527615423203686704800436701580699437842093542729612039647799233850817067086499538320741900899290149299668526597955778380172725826777287258 = some 0 := by
  decide +kernel

theorem d136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x136 y136 13183 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c136

def x137 : List ℕ := [15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y137 : List ℕ := [13183, 7621, 5503, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c137 : replay [] 1501 x137 y137 15823
    (opens x137) (succProd x137) x137.prod (cands x137 15823)
    17359383413526171352310822144002563321046842362227783237304545664581433693667520596893043343578645065154638156944824895591398887745919226935389030730103412057655531450074645949219345023943356526829607105592403523455908434489319511083546314154504995814867010505879375058793446522393146578272624956402847217545639489198026799666106610990975759352914580014922164235125405303838166719980521513866736291522468500259203437814217959060354097353595306595261037223041977690407893462159342029605679117462995127504912856464278294932708144575220693143463446171959323016973567821699112518738289930319155106502164144141304763276166011241123424128512335669584380594429029275624337868663132260351160801207115426152224872687897514430157656796362938853280331611915431424371513328648793934238137118718515559605209119867683889783079537403736127745381782560367712378516367373250953760291203674 = some 0 := by
  decide +kernel

theorem d137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x137 y137 15823 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c137

def x138 : List ℕ := [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y138 : List ℕ := [7621, 5503, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c138 : replay [(x136, y136, 13183), (x137, y137, 15823)] 1501 x138 y138 6113
    (opens x138) (succProd x138) x138.prod (cands x138 6113)
    82942267405301025911766844021418714410000889675134171430922972501551590764467463702717567092020536156224405401383618391394338958910770329172826447627035181768180199824268123296596466408265198280297727384062921217315251486791688094470868581157851627183025879066902109882102388627457812157912670260367136616642414487851687541463224626126409371771642939277412929116565728827884617659790255465275771757969442738337592003950542010898217675919615624120581619414687663983040396185583198720727736885685616771180203560712174508765370983087469675715967694328855866843231865116127073193649987842783317825085812303205977694230214962143674307486260546181432322677099687554980035470702614918574393922593811542878077296304052341564153672676457165319015129077229575892566009839986635374282448248368148881446979118595199107103858674322223799596959820002908919910428798658504440201705780349892026945281717929855658 = some 0 := by
  decide +kernel

theorem d138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x138 y138 6113 → False :=
  chunk_sound C [(x136, y136, 13183), (x137, y137, 15823)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d136 C
    · exact d137 C) _ _ _ _ _ (by norm_num) c138

def x139 : List ℕ := [5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y139 : List ℕ := [3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c139 : replay [(x135, y135, 8191)] 1501 x139 y139 5503
    (opens x139) (succProd x139) x139.prod (cands x139 5503)
    56759684710583290339569012486851880626215821420824194420194048649431101901731464853576139360024747559768195124623171200684986962228777094502988136348378918121461620135348589837781569111481464142550651758603963455918667268225080679053300612255097240759776719666088043250637636502483737627478730850461517422424435858100619624857961542557096271734006446064578548999182137180365220931114363208743712928816689304530797769589028250093150711169925381880092913485679408352274135270834263306732154135924323908439957840785726071523903150594960555176551024178073590740729850379983984936102401539545247301143950857494225891013219445852437452086483822499824413556036940247988124463034123970564921417017237938257658341054843549699691350195279317093772424562125763148775389013208976745944121412318524052442178137107015684159578055168702939170162986 = some 0 := by
  decide +kernel

theorem d139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x139 y139 5503 → False :=
  chunk_sound C [(x135, y135, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d135 C) _ _ _ _ _ (by norm_num) c139

def x140 : List ℕ := [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y140 : List ℕ := [5840671, 5011927, 1696951, 1460167, 1048573, 699007, 524221, 404113, 37591, 16381, 9397, 5503, 3181, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c140 : replay [] 1501 x140 y140 4194271
    (opens x140) (succProd x140) x140.prod (cands x140 4194271)
    1911823577736894910974550918343725920190640482900627530598620632520325853542125444756638748150730482873307280535530091583945040134682986031251706798627181231239328007219374430095392239200796597776094071085523817557043610539253349438533364311459793822815160105468261001701846176275366415499601471281798797539213991710821094826687894635000514984247961098072358448925559766671139659200075034381675523466564482985004783623664016107275476593146069519817199478557696865820251726734060513741367893533542294043834455924972548277877427727123363212377640647187138867138333342729006557391362222712153015141148690059560551851579236492686754737496841052679544420755880019927418992141450957333416313908087188065259128959689587363165368776886778534820520811348807522151953372999149226 = some 0 := by
  decide +kernel

theorem d140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x140 y140 4194271 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c140

def x141 : List ℕ := [524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y141 : List ℕ := [1696951, 1460167, 1048573, 699007, 524221, 404113, 37591, 16381, 9397, 5503, 3181, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c141 : replay [(x140, y140, 4194271)] 1501 x141 y141 1048573
    (opens x141) (succProd x141) x141.prod (cands x141 1048573)
    118319340208146583062853214411182960672094841907719813742467110708273564787937919899718321001643027182681819162535046844002727520362340341507076263565786986868633901701197464659353944177572588575564324282880063204723389895282130021214205881550945880097132745460488850480191525944546579254120814082983706496775913639488254365315897132073580587398754687204219302020397354010475084651990136744770239720994279082365871273683003579456644125032610553091693190944390181833851580721615285968790073098543642280694469514308539145119464670272608965792889079554783668857880232869276877175758844394318249 = some 0 := by
  decide +kernel

theorem d141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x141 y141 1048573 → False :=
  chunk_sound C [(x140, y140, 4194271)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d140 C) _ _ _ _ _ (by norm_num) c141

def x142 : List ℕ := [524221, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y142 : List ℕ := [404113, 37591, 16381, 9397, 5503, 3181, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c142 : replay [] 1501 x142 y142 524221
    (opens x142) (succProd x142) x142.prod (cands x142 524221)
    3900680774802848841795419318359723004173727472453195495750895402951168829210631905953946895362907743703068965922433285398250081301791672059303852239329750456557633430506504565656323463424500847123915187867317191128612337622443307034038747045637683673873699127261891148166009260503708667227115180704664770804738148517627362295986991874205778470479397995031322804549471012983189160320463089326491340978056257373489863685003885124390021040857082816885295570587218108695420899398623500242022886135284037824321826 = some 0 := by
  decide +kernel

theorem d142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x142 y142 524221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c142

def x143 : List ℕ := [131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y143 : List ℕ := [262111, 37591, 16381, 9397, 5503, 3181, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c143 : replay [] 1501 x143 y143 131071
    (opens x143) (succProd x143) x143.prod (cands x143 131071)
    1914949036588903368875836562126254951673978495033584294491579444386418178495771234857181777608492848943581514934627314650555550883181214735974139059005455453038508776122087628265147651106988660726710588865346948337578729543613492535982158536064385066098495235494984154808759313267391898698063500388702583480896078748617995329316379959915938775427484722331542718699854275686001704954281159338967449223656059146873879317370691172791933204025094273288317756323570815980151084746665520545161839375989826990827389055942220894970110230200309994098294183645359084750230639279482262291287818209171022855170977812093843868636230418088155907754069084085660930441279841063469507185808946105798157281357245708812469134463351098444023665641711034760753089768261307049 = some 0 := by
  decide +kernel

theorem d143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x143 y143 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c143

def x144 : List ℕ := [4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y144 : List ℕ := [3181, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c144 : replay [(x143, y143, 131071), (x142, y142, 524221), (x141, y141, 1048573)] 1501 x144 y144 4933
    (opens x144) (succProd x144) x144.prod (cands x144 4933)
    4823239867007447459004282347105994421871661072480945996279084359933359628398893271323755522422753382857438724815739170061695096068441966962843054024445891908064917926559946349351895007657879636922091423949664455741204235507986310815998662904349085253365469495117600668147958433814105699181562859922852338240146961583848797245851743737530470483598616844743401605616639969772144346689972600671185305166932406687260112211915773215186515748494075815206913192859316358385470984086975004310756080686348309680658476924285724135114465032827907549327939649023956963662825888763119965336494003977890816702481563781148848207137383970390763089272183291854527569228928354295094124659586663740578597272859621215549245695138 = some 0 := by
  decide +kernel

theorem d144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x144 y144 4933 → False :=
  chunk_sound C [(x143, y143, 131071), (x142, y142, 524221), (x141, y141, 1048573)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d143 C
    · exact d142 C
    · exact d141 C) _ _ _ _ _ (by norm_num) c144

def x145 : List ℕ := [3181, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y145 : List ℕ := [2467, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c145 : replay [] 1501 x145 y145 3181
    (opens x145) (succProd x145) x145.prod (cands x145 3181)
    210362020114490808811644407261969869073271766616056266836121376139180724147834028299771187695111955706280879136865452887076624707165453134893968060536210757563035290456409636152276575431200217439630651016350277496187331899107885146809098002790224001215517157276344242513001196072596316882275357184712050865848808618402153070196049638101672541444450941940729015950484621745131725735935608047993817342465767745841233051601234258247691422309311262901087122186222713895661320338971998851159948788985130406478942733844565758393239593367489306407844867968841784587583744780865554274312500716671232612674979652516250019406949094814560043052059297893228789920785954083733490471795216022151522883290069190551862837055759054738483610340633637173516024558495244335387966267522472399234885721644329021201441445792249622946178543979405993 = some 0 := by
  decide +kernel

theorem d145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x145 y145 3181 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c145

def x146 : List ℕ := [65983, 37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y146 : List ℕ := [16381, 9397, 887, 761, 617, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c146 : replay [] 1501 x146 y146 65983
    (opens x146) (succProd x146) x146.prod (cands x146 65983)
    18790743952759577646031446031858655847855636798363358588275007179100219569469176412489273816852518548744136923245783199366724586896380410155057082379015588301183600026169450389858001340949677363725421628416530322735625666992602994985934318796453968983514672831693376834467389580497598531763531120642654513918444021048885872265263352107034616870552494982689199771888270509386851890227218390438063849217089546685175093924164042104439481268663695479201996710838099621640456239422831155843862253035500294216846999945750496251011059930851679655299496117816853131736761981561296806853203966082722231775187318998021901654552378822699667397387586013457013198666094715546729835415536492125716200122304362972890436170 = some 0 := by
  decide +kernel

theorem d146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x146 y146 65983 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c146

def x147 : List ℕ := [1523, 1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y147 : List ℕ := [3181, 1103, 1031, 887, 761, 617, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c147 : replay [] 1501 x147 y147 3045
    (opens x147) (succProd x147) x147.prod (cands x147 3045)
    3095816249320980191958628386207384021543338943354155485202921549052260324947182282555794190543623527526885034154174210935634601686284774943114806150067917642737180022573493387623810942096257797872421752532353629748166005763258521839691314741101439319150280189645698106867334009305583578379051166446334911369139477135645620903901422835767226953645631303805977371893766049674438297866242177773109813794534697228707931496520346687976174850869315641592021293868997529464152626244323719203373480257664965992485809435055922722472567500675987309856910084911534492773319186909301840060755844693931849643152154428753152310787163680410134785330614890 = some 0 := by
  decide +kernel

theorem d147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x147 y147 3045 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c147

def x148 : List ℕ := [1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y148 : List ℕ := [1103, 1031, 887, 761, 617, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c148 : replay [(x147, y147, 3045)] 1501 x148 y148 1471
    (opens x148) (succProd x148) x148.prod (cands x148 1471)
    77390121977616150401581157243921652282985417894103018106593867813877794226634942330976206380191321616253341741564756744464607001206632064856691847470876407120321334750958785974142339822485188557705962504050067783938640791456376126834258147793881413209699262765029134869383334522830677706789737321595485208726940476777233179315120931861635988331500972743678014645440149864604939555779517743523879606072227280214431016092612355249666937096241055883903602990064488349124016908446688327278108523331364083654090226980252424501949998114556998234864065537254838127419323623543035544147183929332789061332691226065302246572479325990761986406366679939628287874434125748619828006212708037532609010719765410519626382224621118118 = some 0 := by
  decide +kernel

theorem d148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x148 y148 1471 → False :=
  chunk_sound C [(x147, y147, 3045)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d147 C) _ _ _ _ _ (by norm_num) c148

def x149 : List ℕ := [1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y149 : List ℕ := [887, 761, 617, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c149 : replay [(x146, y146, 65983)] 1501 x149 y149 1031
    (opens x149) (succProd x149) x149.prod (cands x149 1031)
    4108491621000549008220009015163311368783982067558467336914377056005114666098389757124363400641067853710901928878221817070513856296701245765968045160178308688709055047406541568466171603603944287469160444166686277785561479427688462414253476957195404765861124044134082222127003279617043543549938609787587505658504805992841092349194485663477826213997102541642472742889599488764677883088407632110289148220650201894055048653910576013172756430929524705436436807670352141563893630341747802483989463937531119866709234087206637716016112194116207703208923579771440063794627052060852572596270390850501219108114952468561175486692797019314238195671746267998594801610422282276825924479849605001323910258791062 = some 0 := by
  decide +kernel

theorem d149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x149 y149 1031 → False :=
  chunk_sound C [(x146, y146, 65983)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d146 C) _ _ _ _ _ (by norm_num) c149

def x150 : List ℕ := [127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y150 : List ℕ := [761, 617, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c150 : replay [(x149, y149, 1031), (x148, y148, 1471)] 1501 x150 y150 505
    (opens x150) (succProd x150) x150.prod (cands x150 505)
    1099879392366926405732417037273501421862050458288451403753837948680822781730721167528571501429985610823146253495163420139619900709827237495567510777643866622775278918489219926325094485770258183095600910403924827710043284638510738318471045314168506602220647108267221286592476016752005778322754844612856257985337807117810444835097572549804001269116100079192899528002657538407868314758401249500035812110920767657320775975314886511604848263353719083045586584685022597182704682253415498003452153636563394612798383557160671820335287966683415947075433117757577832526750263858884642228011104258990098400687968467198431375934346360455477921718251989857444631024527968679890554165303983585613812726114581428671155174594401988193418932691235664688705477178128406162781908968359003285916008349169469872568020888059675342390993807810883256005595370204460901772934516564669461983891366506 = some 0 := by
  decide +kernel

theorem d150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x150 y150 505 → False :=
  chunk_sound C [(x149, y149, 1031), (x148, y148, 1471)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d149 C
    · exact d148 C) _ _ _ _ _ (by norm_num) c150

def x151 : List ℕ := [617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y151 : List ℕ := [443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c151 : replay [(x144, y144, 4933), (x145, y145, 3181)] 1501 x151 y151 617
    (opens x151) (succProd x151) x151.prod (cands x151 617)
    43090660984543457855392759982125533504277262279850299778696850511697941056376930588391152155375382272267873867306947329129630067670420585164151587646773517577287583145697670585201488944261538560695070624480840387253497236217254360618113125130753514459224223426879280154594884288685635031228169204799553186868213969653919318796226332446564193427060993191541893055980728289429085170766244057786335558937435621601927560822720205092742366012369548823094714131154667697864795349705695223214065861922550193902517348884769755159393632568189595132545544344684833557289721262284079563178383606579052800043292168253652890471587991873229111345844905 = some 0 := by
  decide +kernel

theorem d151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x151 y151 617 → False :=
  chunk_sound C [(x144, y144, 4933), (x145, y145, 3181)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d144 C
    · exact d145 C) _ _ _ _ _ (by norm_num) c151

def x152 : List ℕ := [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y152 : List ℕ := [367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c152 : replay [(x139, y139, 5503), (x138, y138, 6113)] 1501 x152 y152 383
    (opens x152) (succProd x152) x152.prod (cands x152 383)
    18517633764266998428899705388946941688480156727219491592659626861238621148963969119681870582203010165757787898322219339937175612132116079233848714154334167704712449471126471849297929873134754043689563061577308492944602684506548413665267817275677138146173775451464926776566454959850208308211422646230502712967589745583810731032068990380379925840755850869312766183207623311557676298055475441948397367899630841354728397381520965230327330499117487454127340300469616338257164501524572089503094876677974309544049036820320760848787668186295905394411098282681831658687305789037791581672530290518756527733821781321049007757980376913446902270850811910137936277013057748962489866366262551864720738498498044439306540211395146027861054019669022062828015741948902581385 = some 0 := by
  decide +kernel

theorem d152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x152 y152 383 → False :=
  chunk_sound C [(x139, y139, 5503), (x138, y138, 6113)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d139 C
    · exact d138 C) _ _ _ _ _ (by norm_num) c152

def x153 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y153 : List ℕ := [257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c153 : replay [(x121, y121, 2929)] 1501 x153 y153 367
    (opens x153) (succProd x153) x153.prod (cands x153 367)
    7966706826661951461522047426988862419841014639316450172389292199619647842009359267414869445742281492284142390458400306589334401228413430503314597858033114400482415583558925346985816204052898760908792329245214707322941375657863324706157636213891398227114887076481217259453014336103608185843649443456529929908004776552874708951194235203613764110484451884524268120037192807412940232106792402362173547603875009653953900568098467659012413945615850122492182000598112788943029346337593314512699642599538713090748872151933780884332415818807859539216590765428306274560449325127964348477978493091131068609451111114895191942077808514668359466410834653510827115336091240887404996933276942978498324669409337779552076100069615476977152891054984396941601282935278136193692449224391693979904991416430390236106345282502945371799335373148706 = some 0 := by
  decide +kernel

theorem d153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x153 y153 367 → False :=
  chunk_sound C [(x121, y121, 2929)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d121 C) _ _ _ _ _ (by norm_num) c153

def x154 : List ℕ := [127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y154 : List ℕ := [73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c154 : replay [(x153, y153, 367), (x152, y152, 383), (x151, y151, 617), (x150, y150, 505)] 1501 x154 y154 127
    (opens x154) (succProd x154) x154.prod (cands x154 127)
    11476628647926035731967611557957209910900134963112096793264900051215627100533068781474771695677673992238271944427845855320455629809569593548775952797572834063959604142906906849009897578845604205578273302059304964466919101703297923833344514811271423269106059684757163436187106862295216278575627796393742577509884700686844348680731724755629139222778748981445945291547712763695262525392052279610494336134196130493639865307839293121008025406230166472105679616275397078018084504842081703105025112125375958471644162596191697803217329234571082516330267852393722756824052095237198738098026093251100585028826233696830536405150071161875270327676722940043984724769525215171379747937406217344367366562875682 = some 0 := by
  decide +kernel

theorem d154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x154 y154 127 → False :=
  chunk_sound C [(x153, y153, 367), (x152, y152, 383), (x151, y151, 617), (x150, y150, 505)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d153 C
    · exact d152 C
    · exact d151 C
    · exact d150 C) _ _ _ _ _ (by norm_num) c154

def x155 : List ℕ := [43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y155 : List ℕ := [73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c155 : replay [(x154, y154, 127)] 1501 x155 y155 43
    (opens x155) (succProd x155) x155.prod (cands x155 43)
    1114533555477824748265702201898934568163544311582396856692235609780491262706807795344474789540645399711063142907949963709982403846177859203153043332986640008720539981590702112741203549771556266273183979462036913608399769720803701144461429424137859276811634987315916861577159427052361249997142240721482599188747890557689112697148282100370437595814084752330289196222260050128101295484348268391298367577509929229040371884246933679302453924999084169621999995234124945358803201318148420822502239566811467113407875325884430074796821488936072954454736120617215216114765992742301779095518644170089739871781359249831630438957246045703385736779259718919785532970616457498466165967505322383470989572491172502862216216236578029027515458307830523366850173599928216353091019160823383114269937457278367721011403254266181766131065670090531499330186585408718305888214517246464497094306273786762985 = some 0 := by
  decide +kernel

theorem d155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x155 y155 43 → False :=
  chunk_sound C [(x154, y154, 127)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d154 C) _ _ _ _ _ (by norm_num) c155

def x156 : List ℕ := [16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y156 : List ℕ := [18301, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c156 : replay [] 1501 x156 y156 16381
    (opens x156) (succProd x156) x156.prod (cands x156 16381)
    4900683098539855278154405664006234509495707608021855476406862010625448337819293983353785885176312422666503467465286586841730868710024813095899715670871043654638464855017588512237783408094530100014986110583201949934863290602069693675705463400017886882858685952964762826962007867913513891317050942073679781319640378522554737134223592569330538720454793285111825287900640880948190462105324465997392320158552795116845461366580710225018762207430750825603313797285062011916217815308697514824759478435018495834879206717873089556487892231858175565595623952527789162718127544152779973792881223923699479446733893186826854861356231981260892415262427631625029633179426320942951611948610691113833746860077153807063429395480175208835657864512864053645051392128989964223540466940091703320461811096990899994125917143768441536928840722401485240029592910449139564850409677527381608071943467886048448518249817494 = some 0 := by
  decide +kernel

theorem d156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x156 y156 16381 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c156

def x157 : List ℕ := [262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y157 : List ℕ := [524221, 146407, 16381, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c157 : replay [] 1501 x157 y157 524221
    (opens x157) (succProd x157) x157.prod (cands x157 524221)
    12059701335810549810691091164061295968049249547710469807327863964981418703286397583005430320889986907866825134020687858612579746201965967498784777922357494394804487104744719811076600356858278768816393228652182212856187793878331330267286374204411264565883481102267201890057929810790141515503041883302701710581276631061669449567753217048074736109968394712791385011321455145805794010068318716697287518692103666357066277787808372150832291873849543098684863838115560228024074846609098713478407146214627038031259178652000908047809688424495781070271516814110563045272241453729937637897012937455811436387537678258894398867814545552590742232574150248106298757983396458 = some 0 := by
  decide +kernel

theorem d157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x157 y157 524221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c157

def x158 : List ℕ := [131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y158 : List ℕ := [16381, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c158 : replay [(x157, y157, 524221)] 1501 x158 y158 131071
    (opens x158) (succProd x158) x158.prod (cands x158 131071)
    89071734666769271731315359503523209974184930756103751143180566369662105953823925422488411386398052730986509788305094962571064508747655553827531871325503577842125322561207209408689291868887714525379860714284082530128477161485732340641378238333457874011331383751140080108099780167060502042007491026172068842037665647479100371784233293419023240029577289860302286784822292139972689093241310806751566039858663951786854710866439439737415830806850242838652937535473949341515758621790699793800770199555605585308617782673513741108218715595615034409103077348063638687277311067104593362758728284699541095342958857165959066002309877150789490280703365796173742004069174514532767939492659883741810418005305191536151247284349004617339734055048229416137901829281193447429187913649516958005942274576208322421440774687327909257595436026381669044783816097961252872657371994409671067849928186408295942516281930 = some 0 := by
  decide +kernel

theorem d158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x158 y158 131071 → False :=
  chunk_sound C [(x157, y157, 524221)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d157 C) _ _ _ _ _ (by norm_num) c158

def x159 : List ℕ := [9343, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y159 : List ℕ := [7591, 3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c159 : replay [] 1501 x159 y159 9343
    (opens x159) (succProd x159) x159.prod (cands x159 9343)
    668724144520793499463071495393680066844978978672271105351624913378774402151822660902832149592879542969932704394674848676223951791334488100740373934860317646119389543812182839875479760304535813163890750624844853968625378879448694775394367952068518587097780302670300880126079373971822319123796781031453690818776549042345235813951017203584525377546811723570489763135202843071224583999542675856710963717263029120520542969241285763300485747835223729578056881745267406224473366150428903847860281869891065828039165231721918162670180303188413846782733230702339955434332004996701208966808039258906839997653803058379979898575879768380696493929934494258370574109607917240961744290214393350100886365684735174676662831557768245665842356145136905194074785433152403485114810822869341401429774741925207521502857036867821802786 = some 0 := by
  decide +kernel

theorem d159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x159 y159 9343 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c159

def x160 : List ℕ := [9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y160 : List ℕ := [7591, 3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c160 : replay [(x159, y159, 9343), (x156, y156, 16381), (x158, y158, 131071)] 1501 x160 y160 9151
    (opens x160) (succProd x160) x160.prod (cands x160 9151)
    453157099670786352355465818060753956839221220394922597310026214844833745290902997392297522195523522400955305009098122840141752335505312109535080496099130956230260488998763789365773028801519934512959318515111843082871592771640117993463575445108712603180278636014649946229015806232937950850865693704299775137274199208288691098982956928440081921498211190424946115569066915311733400105137602721071816585997203614350534184102411043887347420865925875337522747309471818236586345958644145967032082188211170610718992312900169395414447088287075933101511793486929013551596293942981880950859794197599877510934106006683669477098696208059751597090407826960098508441530888799472943095988984448861202357897455283876725210148710164103750881485670556007955378619918138893314002384144558 = some 0 := by
  decide +kernel

theorem d160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x160 y160 9151 → False :=
  chunk_sound C [(x159, y159, 9343), (x156, y156, 16381), (x158, y158, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d159 C
    · exact d156 C
    · exact d158 C) _ _ _ _ _ (by norm_num) c160

def x161 : List ℕ := [1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y161 : List ℕ := [3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c161 : replay [(x160, y160, 9151)] 1501 x161 y161 2941
    (opens x161) (succProd x161) x161.prod (cands x161 2941)
    8526600913542186432476851197235720862997834084836260724942491885134055963208029481429114661803668548576604096946589562176427282702405006731964395690136161726051674855074352374945338664393096022419470042407478239613899846464422061937960233517434909654893895128472183744282645074754678483418668012285799481976868452548806921740327842753080570328538364845844782709740864728697212942613123991372192657749773957094858929451927617847493932714167938745386976515820360797529737282514281364467523652761503489675559450518546634697069633944994102830941849034849669715258374383417831268824865144208411508285577760499305 = some 0 := by
  decide +kernel

theorem d161 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x161 y161 2941 → False :=
  chunk_sound C [(x160, y160, 9151)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d160 C) _ _ _ _ _ (by norm_num) c161

def x162 : List ℕ := [2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y162 : List ℕ := [2287, 1663, 1471, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c162 : replay [] 1501 x162 y162 2161
    (opens x162) (succProd x162) x162.prod (cands x162 2161)
    77433046173595509630290081539045635838336293365601183888810161943904213062748275602526006032596296905956595368204023769388688154458859838404264577654529950350292424496966256493596976677638561858983283577901316341593448502632152318833060387853036939239379099858553352514192684646188582089421078022114118444967498446914540989470953634103794265547399500879170944254642109575327400275443989445189909204926825560062164820488583473814783494112033910090413864269796829146857057376724319605924258650717543021244264500729768214707524053830139444581361010606450112997940792678523029109382361046336944704033825841212344823982266174895545345300573465722424442353357892332698116972405323320487114702011533442281525725655079515821013081380367751366940195844782953715352144348544951997923927136330552391914806432213995710130530067654486457727383617295927498296307362353962898490560397542964638350152358 = some 0 := by
  decide +kernel

theorem d162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x162 y162 2161 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c162

def x163 : List ℕ := [127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y163 : List ℕ := [1663, 1471, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c163 : replay [(x162, y162, 2161)] 1501 x163 y163 1009
    (opens x163) (succProd x163) x163.prod (cands x163 1009)
    3906735227442047114876936828140999358934293326048041999915297357305421970632420067856923508661686006786827260972415913565972865353822761434696322503413042833252905083478846959125468733381336327943653376835028356610439945335868785165722596741008426316796265261916091574864609693307305444839020400697044596003698896263845577414729718218949278700816437576265916545178874460578117425603552002161087311566409853596439721788537601208539965788995370915131867421455370340445944044246156016106120571233542537381399462483113264313501806327030846674696533004432853565525111413992880866179986778776095358437005825075912177469963079664212394112406893367596309496068213536875310082003016146677316294828650496078801338225103853814179489005313795148744523504026048397270841033194138132712950798068893467316380010123019362867443508407421459474944458321307808249058667668851305 = some 0 := by
  decide +kernel

theorem d163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x163 y163 1009 → False :=
  chunk_sound C [(x162, y162, 2161)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d162 C) _ _ _ _ _ (by norm_num) c163

def x164 : List ℕ := [127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y164 : List ℕ := [1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c164 : replay [(x161, y161, 2941), (x163, y163, 1009)] 1501 x164 y164 1009
    (opens x164) (succProd x164) x164.prod (cands x164 1009)
    278129327448679092475616085275603758294317481050715007418703701517684141113619062850204064402308918183100999071808230206430957819365148963866353639131003569364531285292858917462696348700578547881027943758641320084156015602985444795551917813057376218740391657764260523526495871123248658616795666882974193542014018042887760290812264107756909404635694839387455737016788079052154801273278503202637890934962740461598673342251644183055699090482333295077084417844675024889878828386373128436213284841771886091026545288604893371520192644086286102802192358995868021225642160726107274 = some 0 := by
  decide +kernel

theorem d164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x164 y164 1009 → False :=
  chunk_sound C [(x161, y161, 2941), (x163, y163, 1009)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d161 C
    · exact d163 C) _ _ _ _ _ (by norm_num) c164

def x165 : List ℕ := [131071, 8191, 6007, 1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y165 : List ℕ := [210943, 26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c165 : replay [] 1501 x165 y165 131071
    (opens x165) (succProd x165) x165.prod (cands x165 131071)
    518692129326973679758948689356017997810770153264994221489895590214080136379057986912322662220811897327724506012184110279162073141099670976665497837994011015092710012709747512378158714925839815499095475337405664219406064625875438906056075553957850278091285884663770760354763395922299950389862447845850000099967056717393076297180200264757440362932456725730843225102899427519750990594322339616490163934570524130354284754934805375447236863019921074277924915424303390871370866175620203722627803326950032770408837461635974730413464700518785189802832057329128451909805576073980308002768832011780490790467578538 = some 0 := by
  decide +kernel

theorem d165 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x165 y165 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c165

def x166 : List ℕ := [6007, 1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y166 : List ℕ := [3253, 823, 733, 73, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c166 : replay [(x165, y165, 131071)] 1501 x166 y166 6007
    (opens x166) (succProd x166) x166.prod (cands x166 6007)
    83387954163808337410821994265338268687485797073122629292562353806912065362454595220570469400762946971811531907881522423991861214558936619889838752080324746090586871560451249640042247108764833590847447125961762923070820179044892739147063926880138382046410706808387111114354937964136362559464258273032581790429308620117570893638581105971468607712891871152632368220417060069484111763808543116032149003233165476638510320609571753617209775250106695388164796077632029880270541273502221392167374825512442528876526257956563899824747820335616152194169879628316203847332077782693430716631568175194321212814765140715004278301002078366984684999661415303143009981097498845234419213390787333736436743148004896538889430154 = some 0 := by
  decide +kernel

theorem d166 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x166 y166 6007 → False :=
  chunk_sound C [(x165, y165, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d165 C) _ _ _ _ _ (by norm_num) c166

def x167 : List ℕ := [367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y167 : List ℕ := [733, 73, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c167 : replay [(x166, y166, 6007)] 1501 x167 y167 733
    (opens x167) (succProd x167) x167.prod (cands x167 733)
    21201442326836639465428437847335038800122088854242856531366049935203340533285649976241838986640373153321317363465283493222096157697132221846649445080986459088745624331644449767907275131810888146549743275428697074328911570853983860015650177075425263460264606615808581544719111523494811773915925903960858920495511524620833920968702034318015071113754587011853818484768531433197745842455900371233363534847961003785209797157183676440677360555185580857423032682462038059497004543763681369768267021888145774337155248517409557617950343374260389977289939376387617421434135895645538887872641578521615457299704625878453289436590502727954611541784296692467197024271826615705684578813652277720478689907762062485288898107996238978173539106052675281105427051645114104399560794253086276372532162818298315626169531830428287331240310552758615704283684158154633650746988171426880374348422940473034167480877848390313546 = some 0 := by
  decide +kernel

theorem d167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x167 y167 733 → False :=
  chunk_sound C [(x166, y166, 6007)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d166 C) _ _ _ _ _ (by norm_num) c167

def x168 : List ℕ := [73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y168 : List ℕ := [43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c168 : replay [(x164, y164, 1009)] 1501 x168 y168 73
    (opens x168) (succProd x168) x168.prod (cands x168 73)
    206400839088721538345063384466955473925010489843728710602855599940994438370770153285589068751394361256382674411480550613646220942270002089520727238934715360318715093992744551828011405155218936146699367022592145867429713873698928379980654312537905631291636318699256390508316487543402649512156727394707238359581348973797478481065428968343846286316495032194878993201416409410839304711596399921952747707841614852093118631226296853159464365619401475835445699244748769582418257895175018287714 = some 0 := by
  decide +kernel

theorem d168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x168 y168 73 → False :=
  chunk_sound C [(x164, y164, 1009)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d164 C) _ _ _ _ _ (by norm_num) c168

def x169 : List ℕ := [131071, 16381, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y169 : List ℕ := [74167, 66943, 26161, 18541, 13183, 11743, 9343, 823, 733, 47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c169 : replay [] 1501 x169 y169 131071
    (opens x169) (succProd x169) x169.prod (cands x169 131071)
    17784186838050981626302640255562044014904442999094545233783283865456664618098669608903709808626491305353553415095394276299219647850717511523399780188840274440646265942563335937395351410792365323058733553621975273615584034380065913296401474283903408241347667677180047154624560133744544419368187907944799685392518125148054402969050584917339627897092032180099391562090405230191981051161819383837805097876134545588234312741491234110606387721668062672446387660811228458878860911815042874188476420173593338983341872276355516889032609692263747126260827221427501183139604737271716429986406457270569514796311752064314903802001850453291475069367003726937504395084434465875428916338952247190398281221030375887394 = some 0 := by
  decide +kernel

theorem d169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x169 y169 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c169

def x170 : List ℕ := [131071, 18541, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y170 : List ℕ := [210943, 66943, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c170 : replay [] 1501 x170 y170 131071
    (opens x170) (succProd x170) x170.prod (cands x170 131071)
    2366723068158938168035865737036851011640630832541757557784377334771044843181278023977021839525198356744592610279556279593455617803058432422088049135383384495152924018223933468546725315377979483331482993879895455894189077922958089405874910914908484018248788296363464852763208082997257911842709202082803723002658529050315745264308866280293843912840635875852025424830208322497267995730677377462367822236063248565841404398047582808190563368727290950483537215380939670111929133199768313834576135056284351050885599993342750318247952044537477874425495643640338592112357382361584380946989352942606313673309993522127351477794146830490030021112299972376238418228995314343231661382443095272429343418893018454766572070704634030937509277888443231284201916182797125755259721621924605408587436109334241617814694 = some 0 := by
  decide +kernel

theorem d170 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x170 y170 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c170

def x171 : List ℕ := [52321, 26161, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y171 : List ℕ := [18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c171 : replay [] 1501 x171 y171 52321
    (opens x171) (succProd x171) x171.prod (cands x171 52321)
    6865494398851911097055322417860345415462372775242338321431981730746856721411431673902620369387459773140405558180721394854435244106762872276607664270984828868087414086392092498914174826883631488875383039189947547100671650135661176174466067723066058005187053743733917848764806197226869388872169328438674658241213342530219461723990329150328194833001827426031859022092352169112564332261045356691008709702994068150562687080887317832945097753579804655642938264968226236203452102019360159754801509971475043607410181345308929184882446832896024988049818836742816193746488754169460175894171728017530370718539308402066157653595242991805708500964317615329744276066952603672631778937160666221608767387150147876884422942031338970251131122585865982415279302055234265746 = some 0 := by
  decide +kernel

theorem d171 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x171 y171 52321 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c171

def x172 : List ℕ := [8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y172 : List ℕ := [18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c172 : replay [(x171, y171, 52321)] 1501 x172 y172 16381
    (opens x172) (succProd x172) x172.prod (cands x172 16381)
    57896625935102698189938505797390949874553784367733411803381148312421183187324733279609061428566259504120059026502576435400786790663383154548598098789492890530604036513941578247884153295456804058644349254664979083465699583036704043102784919302535369693675015563549216750471693414331306366964897544656843403412931531832348106369928299147966431580912799264212431348772273581233987253871734717246108865027742069155778180732947518528807217462669263730445029620080125694651017325276438926914997663171914470 = some 0 := by
  decide +kernel

theorem d172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x172 y172 16381 → False :=
  chunk_sound C [(x171, y171, 52321)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d171 C) _ _ _ _ _ (by norm_num) c172

def x173 : List ℕ := [8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y173 : List ℕ := [823, 733, 47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c173 : replay [(x172, y172, 16381), (x170, y170, 131071), (x169, y169, 131071)] 1501 x173 y173 8191
    (opens x173) (succProd x173) x173.prod (cands x173 8191)
    4957694134250037729247136774214881538571469989268426682968142905157119233723206214746120585374772874260841305949597926670704789932287960409936488857239116841039058415121680833323342297606438667006000251330338807429064566689788821579745703464464822922403428971364586803722404024766250797692040204263254663063358804027229795844069738680502598993038438020545952245967611104776122440161594995072925755819873547336994371635742792319581372320941827253884855901971173062256266283296026449869738812172249292508505694322815029226800495780563184012316337011725521727452508753475513880703625430269940871518450071980943826952252093657292669149229152997020771881751494931265889293188338158758714728965158725143309521871777888806205249317836972057446084822384566161390484754978 = some 0 := by
  decide +kernel

theorem d173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x173 y173 8191 → False :=
  chunk_sound C [(x172, y172, 16381), (x170, y170, 131071), (x169, y169, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d172 C
    · exact d170 C
    · exact d169 C) _ _ _ _ _ (by norm_num) c173

def x174 : List ℕ := [103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y174 : List ℕ := [47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c174 : replay [(x173, y173, 8191)] 1501 x174 y174 103
    (opens x174) (succProd x174) x174.prod (cands x174 103)
    13989901705069230276367053023958059991429709711935566048735626045125522143975908185754848136751709581816878081901312580088512052110517831720500744780303690652125198844359391918888609591796785811232903588560336927345300355990708909505788592446096193683976645750226228845871745968687696136233796148747247784460626087464342198686225536142615860853817614672516705872033146158561589986322740242855731502631762628322522906177191858711044769243930075970696398381346270489227866528194776907710550808046921043105955094872627782056571896514961647878764616048748406699217787998470307053177793309116274644820423457379464594278495220634482389487942635537502238932474291277695038704220678158879045239578673735585376066216585926595203558029692721308720647847615528977810840613514570732867817878319631847584801768121729789107433932037893282551820818531260598938 = some 0 := by
  decide +kernel

theorem d174 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x174 y174 103 → False :=
  chunk_sound C [(x173, y173, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d173 C) _ _ _ _ _ (by norm_num) c174

def x175 : List ℕ := [43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y175 : List ℕ := [17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c175 : replay [(x155, y155, 43), (x31, y31, 145), (x12, y12, 5857), (x11, y11, 1117)] 1501 x175 y175 43
    (opens x175) (succProd x175) x175.prod (cands x175 43)
    193680217602640503604503565542635144249214759702282786510334432143248624276281355004624808870540683108982496983169228896798528198745990724704548922862101699677613901622975582300814067900554953164880543430922644183093715462177701655007845543522460437674394151394999113317049058738143857425055626214441704559648238336438666179998552458917947952679823572646968565401901042938788455074348889511421458883942232624303285434233085416992074828269995087907373153629811430552709696140032513281889032538609583476924354814646713483483217345143699208145834462080173669733945414961631267570763413297409584121562839200212047309147016447960414871541016842072049811833212586110353428190207236363261501354313519226991682949886824249214692580727625071519124356098998985764671376270692195529386929144611771859279557395784971053535491369795548929452096568425913384811399330 = some 0 := by
  decide +kernel

theorem d175 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x175 y175 43 → False :=
  chunk_sound C [(x155, y155, 43), (x31, y31, 145), (x12, y12, 5857), (x11, y11, 1117)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d155 C
    · exact d31 C
    · exact d12 C
    · exact d11 C) _ _ _ _ _ (by norm_num) c175

def x176 : List ℕ := [131071, 26161, 8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y176 : List ℕ := [94207, 52321, 16381, 13183, 9661, 1471, 823, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c176 : replay [] 1501 x176 y176 131071
    (opens x176) (succProd x176) x176.prod (cands x176 131071)
    5495137100919137092253960148893742210817211493863152622705370692907505582357293619360913886774683622031332204838968682553012296372786339609407686028163266369844152934026528538337046425021955017862171081600099168545936996755991259265649994573138546285516958150387669660344436066402948813757590329900489282444828112254369210766190273948555417380410389925659045916313133141726483299665190190375234301917192840814130972099606560985250744959535309812669853689362269516093915011833177885112369900747829054516429535880092607799368935680281149177747547067863090239377748083487010989630450516615965310937731221800386464714202328422061908630525401578818240928877138279390058441528802329256613187757887588332467789855106338 = some 0 := by
  decide +kernel

theorem d176 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x176 y176 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c176

def x177 : List ℕ := [8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y177 : List ℕ := [1471, 823, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c177 : replay [(x176, y176, 131071)] 1501 x177 y177 8191
    (opens x177) (succProd x177) x177.prod (cands x177 8191)
    9753123640439262142266027142039782866495264235528869831466781750689787807100253858226263005079436123001844796144286998491853154344529311522424323572659469070815257845246535192385044251645498415229444538456400492477114304665006757156341494931088327757406847564946961394144599244109976306296175211401046092850304269174749661625906248246220883386872259396332399176503951474246327908761535843512200730192520316326621331090319964666785028806004238249861864639153113216981110569956232929896831339656926680874853006876304311088655360076197081233842482593457551901934510608550277032517146475799191086326002421352177793685268016193440034 = some 0 := by
  decide +kernel

theorem d177 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x177 y177 8191 → False :=
  chunk_sound C [(x176, y176, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d176 C) _ _ _ _ _ (by norm_num) c177

def x178 : List ℕ := [5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y178 : List ℕ := [6007, 1471, 823, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c178 : replay [] 1501 x178 y178 5503
    (opens x178) (succProd x178) x178.prod (cands x178 5503)
    4354850105598676948747168649988952953809634842211681518363385108726134736526930655064003825663748281222091454569411368577929524478119140079823687036918080336033435862146452300481982922913341461754659616547817231158763350664834641841963814442580274813136586931255282554966376204186345889483952554634246820497867935325445793318220225916800211330959928494982030674653671311090580845895662173817975245368581962322781526025504621309899727310569319471540940006346564448220283209034618460921807815339665281106681651563019927657551018 = some 0 := by
  decide +kernel

theorem d178 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x178 y178 5503 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c178

def x179 : List ℕ := [6007, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y179 : List ℕ := [5503, 1471, 823, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c179 : replay [] 1501 x179 y179 6007
    (opens x179) (succProd x179) x179.prod (cands x179 6007)
    13449228856144825836272153290135837098286638377959805239743313841855199397034592615211196328925892120688468299283287483852572542673343613805478087036883113895000699860115605833746128220986885933230716081226044908723137975338195463304099372221979351086520580155761892064771527758925859740054195099173125185779926948960204184929840684686342260463035946245952204275651106824254311158137248465336030526670314453343961546266801215271303597063655102950070188025814198228056312055217576501213292536279699118015768362229304163079796404995846283152295972382030921465655237003927494776674001736009550691147413745398418499064160079757550818305815945214799300933320028209764773749959541106277421060284084491362493512929823322931127720117849319665909627032296210430735514634828981812510537168046980591127064782834433090140109346293169635574562995801384634538 = some 0 := by
  decide +kernel

theorem d179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x179 y179 6007 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c179

def x180 : List ℕ := [751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y180 : List ℕ := [1471, 823, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c180 : replay [(x178, y178, 5503), (x177, y177, 8191), (x179, y179, 6007)] 1501 x180 y180 751
    (opens x180) (succProd x180) x180.prod (cands x180 751)
    5752034606791086756295088011399061986383308281101689984324889147440026813755214773962346312261943401301024283931156150120852961205375753455274897584404522239122751205799565045594566696138639025404674932158369508090438021529760699015444179089715811858980506651939146828154785317421544564386531032407655099867014233227565001303999737509180152347491797777903267269693266956986497910189437657433828503419464970378525914761600828090870985210321973270971728509903862141084110151187315894705961324679806780431021661947134872856635577457466615264264350518891422503946494135454675410542493700581743618033315026093352151813032499517400434410928241143984432555353270491411777012474512592477237282391868820367347105235158598165738359918832040613 = some 0 := by
  decide +kernel

theorem d180 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x180 y180 751 → False :=
  chunk_sound C [(x178, y178, 5503), (x177, y177, 8191), (x179, y179, 6007)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d178 C
    · exact d177 C
    · exact d179 C) _ _ _ _ _ (by norm_num) c180

def x181 : List ℕ := [2161, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y181 : List ℕ := [1471, 751, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c181 : replay [] 1501 x181 y181 2161
    (opens x181) (succProd x181) x181.prod (cands x181 2161)
    126754299594656726484596981908908142588541526858466742758548474911511494058391655125040861833541374670848718568479917013996874612109557259122885636662513493969572387371820844717403590211201358297669229474721776459283221609460019808175443443061620574957210601610312803680310384812153585041967597572276032995555832817814107666587182609740725158813040321083168737912097250400837631685487369914112569064796110422962464839982088185566784568835964131082955909615764309476215926117843527841525319463029484804609627531785884764929623150774884710259718269056475886998995725572751116337582775318314351581746793612022737613037727743240051713712798106669621196842803733886028500852432404034461288694806198105922886045113269015344577412629061814012548333093755320158761 = some 0 := by
  decide +kernel

theorem d181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x181 y181 2161 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c181

def x182 : List ℕ := [1471, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y182 : List ℕ := [751, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c182 : replay [] 1501 x182 y182 1471
    (opens x182) (succProd x182) x182.prod (cands x182 1471)
    499186203967662069967941351659120850501769683936124306348983959572865294369202493697994124066615977258011849708552310049472401184778061438741451742753802078289381950884088809042092752874087523186633957839141790226072417127656305452759940404020901633707507460526921174455514673631433201999025273078231071085775027304976929686374104287768647479313173486455000414493457344770143887834973794456257066243686095671943150502324460892109686631485802193283558112139931155298065197354479745933041752487994013893476834322169409807096233808823110732321123543568581460185129121899626397377688867095642518918663330280958844654461027994367143221332578539475627041140829667170195559224383637695968144323120267205375864548553299483649213599127837029233478696840015651119719561 = some 0 := by
  decide +kernel

theorem d182 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x182 y182 1471 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c182

def x183 : List ℕ := [5503, 823, 751, 733, 607, 367, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y183 : List ℕ := [1213, 151, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c183 : replay [] 1501 x183 y183 5503
    (opens x183) (succProd x183) x183.prod (cands x183 5503)
    1372354473173356623237925159965160144748344304812144704361442658510582671563526018298460621038211554064376083766431167725217928716539485917205698616838259378721517164003450041430574659789669730274493636311071879025368697735012482303280815123336535031510993259842804920197881931060593792848627164963526439988630811504417054236884490249332496415523690975671104762602029233748478917665600542740466649491310199786761849619080177217253535630314160065370076480147364477818305101425407590906591589733575117257196041307813826085672193413452510333575496367881776424649143117766389123608359465654067106727678769237013855946677271745638041851840531221426595392576147002604582882597848439194581221382889379834087782408699849870117477157155389298343698161722278837432494569576419837314032120555597563901601969070311800708924535732266848701354181007867238419616871585252147263811213856262363632202 = some 0 := by
  decide +kernel

theorem d183 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x183 y183 5503 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c183

def x184 : List ℕ := [127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y184 : List ℕ := [151, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c184 : replay [(x183, y183, 5503)] 1501 x184 y184 127
    (opens x184) (succProd x184) x184.prod (cands x184 127)
    9940710911704750750943335120023680727964804936657095292774471909679337565258220041317255866575614033667020650388295413926028368294315664069954956674754571081739896229550408764348558854914897462986192456965923287441216020240796405023004612560826787275429514110743868594504925194249514667364376552534040218838980109874664475765726742984878706639926428721931097854635932731252433911977682783454589190872971676946861655958185087649787025361406852954139613274580041841645895480751945293459295042299277647766875018755416845043106666953000506022425716495215573520404156464696105626627984429481323324780116925731676900526376519670093168990444684347390400764990400195250051809936476797889083524017596134877753253891986117581121733494584468952693249692983714529876150884374532335752926519015474188185624318913193 = some 0 := by
  decide +kernel

theorem d184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x184 y184 127 → False :=
  chunk_sound C [(x183, y183, 5503)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d183 C) _ _ _ _ _ (by norm_num) c184

def x185 : List ℕ := [47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y185 : List ℕ := [37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c185 : replay [(x184, y184, 127), (x182, y182, 1471), (x181, y181, 2161), (x180, y180, 751)] 1501 x185 y185 47
    (opens x185) (succProd x185) x185.prod (cands x185 47)
    2392338855394583302575650845016516879157580649160559995398697177636207254272705113772602527598683751981833682830518722175966639804072801686745290997037186542672099264631021394535883697453218000908748796423067292102326373351134516410031227787213218500108289108197728444574736722423091743735305272237684848399391611301977087433830106774073065064824757428941000135695388146925110668144014298782946428526637924967616355011325655770387306722795148292589262880271083807953292527473324876267063137970279726016478446754733030397389862413533933325371225229677924624790662056099895730403218731121004433128441016118247729639351936463545213494096099401552372319930418791821784780944219260031002070247949114082042327806983741382923757942280179405635344607838953644582410430790685364817389440847253078511602089 = some 0 := by
  decide +kernel

theorem d185 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x185 y185 47 → False :=
  chunk_sound C [(x184, y184, 127), (x182, y182, 1471), (x181, y181, 2161), (x180, y180, 751)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d184 C
    · exact d182 C
    · exact d181 C
    · exact d180 C) _ _ _ _ _ (by norm_num) c185

def x186 : List ℕ := [37, 23, 19, 13, 11, 7, 5, 31, 61]
def y186 : List ℕ := [17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c186 : replay [(x175, y175, 43), (x168, y168, 73), (x167, y167, 733), (x174, y174, 103)] 1501 x186 y186 37
    (opens x186) (succProd x186) x186.prod (cands x186 37)
    1056693564876717920195596764568373216285033098410468545446959293752626550841551587653842919495283331351457105511322926308299052691768296314674052964410563444980273507265399104046601332927674803673690365116173552756393412930380850202442496259094566524866743112202735788727079138405215732523259621563537620865873929641391103836682137548244170433932133204339146021489111828704042807859937100564894743019072790592784740514414138613357808884540530965103516473181391403447513151661886317038211381556115721751653758212364071252085385779852691063554662679331880687845127323505069778086468915222488204764767508098797746948008870032232479750323991521954405836169792819754139933440754093177524165103167406 = some 0 := by
  decide +kernel

theorem d186 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x186 y186 37 → False :=
  chunk_sound C [(x175, y175, 43), (x168, y168, 73), (x167, y167, 733), (x174, y174, 103)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d175 C
    · exact d168 C
    · exact d167 C
    · exact d174 C) _ _ _ _ _ (by norm_num) c186

def x187 : List ℕ := [19, 13, 11, 7, 5, 31, 61]
def y187 : List ℕ := [23, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c187 : replay [] 1501 x187 y187 19
    (opens x187) (succProd x187) x187.prod (cands x187 19)
    2891804314821100949083628385638592991096819641220680611337137084796076155327800624743967662305943627779564044977456219873756007372400418238803952402027326756889690838225979328113759494099361829552759561910122764493472759428531193104117108593698298405458737416484621456320405675086028002986500730734215935185258002780041322085860846130310814862633335115198185515122666118328407540631632423308154988094392961425829701893171775854204805639523841238144525921066793376127267149237517140390366568442812115294472295021756373442422261601789544801217239632865228043794157106389956136082168927260704989219920795551902853530154527164214946943761908624894633 = some 0 := by
  decide +kernel

theorem d187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x187 y187 19 → False :=
  chunk_sound C [] (by simp) _ _ _ _ _ (by norm_num) c187

def x188 : List ℕ := [13, 11, 7, 5, 31, 61]
def y188 : List ℕ := [17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c188 : replay [(x187, y187, 19), (x186, y186, 37), (x185, y185, 47)] 1501 x188 y188 13
    (opens x188) (succProd x188) x188.prod (cands x188 13)
    2508241261377924412661270225937305911804859995121393851017892632717220127560942350820603234537629191593880392669056517093615604348490770579021622221762949101747090594176286399793718981879396460687427963449153485889280633638248582107653378154418679413742988105035140552176239455126540720780111591959612745348384583947395691059509668886572268726078507583930257023230420126031432883586525910616423417192430190665665598635407221178347714441301052299982603091464661986615418059107160617850863783863204624636725917880314580584847020209401241705779512232148030829225254118709290107952112389238901388081722881612725952905347136465042154 = some 0 := by
  decide +kernel

theorem d188 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x188 y188 13 → False :=
  chunk_sound C [(x187, y187, 19), (x186, y186, 37), (x185, y185, 47)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d187 C
    · exact d186 C
    · exact d185 C) _ _ _ _ _ (by norm_num) c188

def x189 : List ℕ := [13, 11, 7, 5, 31, 61]
def y189 : List ℕ := [3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c189 : replay [(x188, y188, 13), (x7, y7, 37), (x0, y0, 2161), (x10, y10, 67)] 1501 x189 y189 13
    (opens x189) (succProd x189) x189.prod (cands x189 13)
    360757507725497532095066725016981286604766264052150899734253238107433228408625163798138394966425567149796206624347043298222352623894894189167963171900133749697432479711646578530474057156733666926534606185805834624831473231573659930354262062342140333159535529919510765450711761960490896965723962703296718459685126897859627967582357904163847973863631799046800052732325813287248874990763415115494025329566756651946717573606999759257999289078844288596203357882386130669493978961645329999591985709899056468439642278200158331504135199906955011694146907905377421820411674144556188766303295697043432774110489643674 = some 0 := by
  decide +kernel

theorem d189 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x189 y189 13 → False :=
  chunk_sound C [(x188, y188, 13), (x7, y7, 37), (x0, y0, 2161), (x10, y10, 67)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d188 C
    · exact d7 C
    · exact d0 C
    · exact d10 C) _ _ _ _ _ (by norm_num) c189

def x190 : List ℕ := [11, 7, 5, 31, 61]
def y190 : List ℕ := [3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c190 : replay [(x189, y189, 13)] 1501 x190 y190 11
    (opens x190) (succProd x190) x190.prod (cands x190 11)
    733271885766179068063397674157971069680773562896114572838775089010816710673388997235579093574067491892241070834845371126582236950677776970174769091648861684101770013768426568518116598097523252865537261979291122243117087667996462694919285940251432605997573383032578219489140258564957097129185912485156273623306180490646024343215315462657330688116481848126792913423873460453896231032089218655829274491180643112260132966453247787570681663732054760952378182190262505309907374 = some 0 := by
  decide +kernel

theorem d190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x190 y190 11 → False :=
  chunk_sound C [(x189, y189, 13)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d189 C) _ _ _ _ _ (by norm_num) c190

def x191 : List ℕ := [5, 31, 61]
def y191 : List ℕ := [3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c191 : replay [(x190, y190, 11)] 1501 x191 y191 3
    (opens x191) (succProd x191) x191.prod (cands x191 3)
    55218814812211854152533148655530042469182800819496250388760616329712208354907220524317731320748229890355165044704616808780616583336202832166590478625786066792013983460747885693812079449393318898369626642446894591851785543512609056899910482340375862800208404452536916834564045883625134022263658644786962082190162339654626797177916830376868046637458569889198603951353231086870532987441642049548846400052748534486959054655356744846400682967336636924305108001494714663181232850592784542536045341161 = some 0 := by
  decide +kernel

theorem d191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x191 y191 3 → False :=
  chunk_sound C [(x190, y190, 11)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d190 C) _ _ _ _ _ (by norm_num) c191

end OMA.P_Erdos1052_z3_e5_odd_frontier

open OMA.P_Erdos1052_z3_e5_odd_frontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one three_dvd_two_pow_add_one prime_dvd_prime_pow)


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨63, fun n h hS he hlo hodd _ _ _ => ?_⟩
  exfalso
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hlo hodd
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h3m : 3 ∣ 2 ^ m + 1 := three_dvd_two_pow_add_one hodd
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have hled : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 * 3 ^ 5 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) =
          (2 ^ m + 1) * (∏ p ∈ P, (p + 1)) * (1 + 3 ^ 5) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul h3m hd).mul_right _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (3 ^ 5) 3]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by norm_num
  have e2 : (3 ^ 5 : ℕ) = 243 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      hm := hm }
  have h5P := must_five hP h3P (by omega) E
  refine d191 C ⟨fun x hx => ?_, by decide +kernel, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [x191, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [y191, List.mem_singleton] at hy
    subst y
    exact h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)
