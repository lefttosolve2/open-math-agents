import OMAStatements.S_oeis_a324863
import Mathlib

open OMA.S_oeis_a324863

private lemma primeFactorsList_eq_of {n : ℕ} {l : List ℕ}
    (hprime : ∀ p ∈ l, p.Prime) (hsorted : l.Pairwise (· ≤ ·)) (hprod : l.prod = n) :
    n.primeFactorsList = l :=
  (Nat.primeFactorsList_unique hprod hprime).symm.eq_of_pairwise'
    (Nat.primeFactorsList_sorted n).pairwise hsorted

private lemma foldl_max_ge_of_mem : ∀ (l : List ℕ) (a x : ℕ), x ∈ l → x ≤ l.foldl max a
  | [], _, _, h => nomatch h
  | y :: ys, a, x, h => by
    simp only [List.foldl_cons, List.mem_cons] at h ⊢
    rcases h with rfl | hmem
    · have hle : ∀ b : ℕ, b ≤ ys.foldl max b := by
        induction ys with
        | nil => intro b; exact le_rfl
        | cons z zs ih =>
          intro b
          simp only [List.foldl_cons]
          exact le_trans le_sup_left (ih _)
      exact le_trans le_sup_right (hle (a ⊔ x))
    · exact foldl_max_ge_of_mem ys (a ⊔ y) x hmem

private lemma list_sum_eq_toFinset_sum : ∀ (l : List ℕ), l.Nodup → l.sum = ∑ d ∈ l.toFinset, d
  | [], _ => by simp
  | a :: as, h => by
    rw [List.nodup_cons] at h
    rw [List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simp [h.1]),
      list_sum_eq_toFinset_sum as h.2]

private lemma properSum_add_self_eq_sigma {k : ℕ} (hk : 0 < k) :
    ((List.range k).filter fun d => d != 0 && k % d == 0).sum + k =
      ArithmeticFunction.sigma 1 k := by
  have hnodup : ((List.range k).filter fun d => d != 0 && k % d == 0).Nodup :=
    List.nodup_range.filter _
  have hsum : ((List.range k).filter fun d => d != 0 && k % d == 0).sum =
      ∑ d ∈ k.properDivisors, d := by
    rw [list_sum_eq_toFinset_sum _ hnodup]
    congr 1
    ext d
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne,
      ne_eq, beq_iff_eq, Nat.mem_properDivisors]
    constructor
    · rintro ⟨hlt, _, hmod⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, hlt⟩
    · rintro ⟨hdvd, hlt⟩
      refine ⟨hlt, ?_, Nat.mod_eq_zero_of_dvd hdvd⟩
      rintro rfl
      exact (ne_of_gt hk) (zero_dvd_iff.mp hdvd)
  rw [hsum, ArithmeticFunction.sigma_one_apply]
  have hdiv : k.divisors = insert k k.properDivisors := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
    constructor
    · rintro ⟨hdvd, _⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd hk hdvd) with rfl | hlt
      · left; rfl
      · right; exact ⟨hdvd, hlt⟩
    · rintro (hdk | ⟨hdvd, _⟩)
      · subst hdk; exact ⟨dvd_refl _, ne_of_gt hk⟩
      · exact ⟨hdvd, ne_of_gt hk⟩
  have hnot : k ∉ k.properDivisors := by simp [Nat.mem_properDivisors]
  rw [hdiv, Finset.sum_insert hnot]
  omega

private lemma properSum_eq_of_sigma {k s : ℕ} (hk : 0 < k)
    (hs : ArithmeticFunction.sigma 1 k = s) :
    ((List.range k).filter fun d => d != 0 && k % d == 0).sum = s - k := by
  have := properSum_add_self_eq_sigma hk
  omega

private lemma sigma_prime_pow_val {p e : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp

private lemma mask_135014 : mask 135014 = 3361 := by
  have hpf : (135014 : ℕ).primeFactorsList = [2, 11, 17, 19, 19] := by
    apply primeFactorsList_eq_of
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · decide
    · norm_num
  have henc : encodeFactors [2, 11, 17, 19, 19] = 3361 := by decide
  have hp : Nat.Prime 3361 := by norm_num
  have hsig : ArithmeticFunction.sigma 1 3361 = 3362 := by
    rw [show (3361 : ℕ) = 3361 ^ 1 by norm_num, sigma_prime_pow_val hp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hps : ((List.range 3361).filter fun d => d != 0 && 3361 % d == 0).sum = 1 := by
    rw [properSum_eq_of_sigma (by norm_num) hsig]
  unfold mask
  rw [hpf, henc]
  dsimp only
  rw [hps]
  decide

private lemma pf_1 : (1 : ℕ).primeFactorsList = [] := Nat.primeFactorsList_one

private lemma pf_11 : (11 : ℕ).primeFactorsList = [11] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; subst hp; norm_num
  · decide
  · norm_num

private lemma pf_17 : (17 : ℕ).primeFactorsList = [17] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; subst hp; norm_num
  · decide
  · norm_num

private lemma pf_19 : (19 : ℕ).primeFactorsList = [19] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; subst hp; norm_num
  · decide
  · norm_num

private lemma pf_187 : (187 : ℕ).primeFactorsList = [11, 17] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  · decide
  · norm_num

private lemma pf_209 : (209 : ℕ).primeFactorsList = [11, 19] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  · decide
  · norm_num

private lemma pf_323 : (323 : ℕ).primeFactorsList = [17, 19] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  · decide
  · norm_num

private lemma pf_361 : (361 : ℕ).primeFactorsList = [19, 19] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; subst hp; norm_num
  · decide
  · norm_num

private lemma pf_3553 : (3553 : ℕ).primeFactorsList = [11, 17, 19] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num
  · decide
  · norm_num

private lemma pf_3971 : (3971 : ℕ).primeFactorsList = [11, 19, 19] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  · decide
  · norm_num

private lemma pf_6137 : (6137 : ℕ).primeFactorsList = [17, 19, 19] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  · decide
  · norm_num

private lemma pf_67507 : (67507 : ℕ).primeFactorsList = [11, 17, 19, 19] := by
  apply primeFactorsList_eq_of
  · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num
  · decide
  · norm_num

private lemma properSum_128 : ((List.range 128).filter fun d => d != 0 && 128 % d == 0).sum = 127 := by
  have hsig : ArithmeticFunction.sigma 1 128 = 255 := by
    rw [show (128 : ℕ) = 2 ^ 7 by norm_num, sigma_prime_pow_val (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [properSum_eq_of_sigma (by norm_num) hsig]

private lemma properSum_272 : ((List.range 272).filter fun d => d != 0 && 272 % d == 0).sum = 286 := by
  have hsig : ArithmeticFunction.sigma 1 272 = 558 := by
    rw [show (272 : ℕ) = 2 ^ 4 * 17 ^ 1 by norm_num,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      sigma_prime_pow_val (by norm_num), sigma_prime_pow_val (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [properSum_eq_of_sigma (by norm_num) hsig]

private lemma properSum_320 : ((List.range 320).filter fun d => d != 0 && 320 % d == 0).sum = 442 := by
  have hsig : ArithmeticFunction.sigma 1 320 = 762 := by
    rw [show (320 : ℕ) = 2 ^ 6 * 5 ^ 1 by norm_num,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      sigma_prime_pow_val (by norm_num), sigma_prime_pow_val (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [properSum_eq_of_sigma (by norm_num) hsig]

private lemma properSum_384 : ((List.range 384).filter fun d => d != 0 && 384 % d == 0).sum = 636 := by
  have hsig : ArithmeticFunction.sigma 1 384 = 1020 := by
    rw [show (384 : ℕ) = 2 ^ 7 * 3 ^ 1 by norm_num,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      sigma_prime_pow_val (by norm_num), sigma_prime_pow_val (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [properSum_eq_of_sigma (by norm_num) hsig]

private lemma properSum_656 : ((List.range 656).filter fun d => d != 0 && 656 % d == 0).sum = 646 := by
  have hsig : ArithmeticFunction.sigma 1 656 = 1302 := by
    rw [show (656 : ℕ) = 2 ^ 4 * 41 ^ 1 by norm_num,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      sigma_prime_pow_val (by norm_num), sigma_prime_pow_val (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [properSum_eq_of_sigma (by norm_num) hsig]

private lemma properSum_784 : ((List.range 784).filter fun d => d != 0 && 784 % d == 0).sum = 983 := by
  have hsig : ArithmeticFunction.sigma 1 784 = 1767 := by
    rw [show (784 : ℕ) = 2 ^ 4 * 7 ^ 2 by norm_num,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      sigma_prime_pow_val (by norm_num), sigma_prime_pow_val (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [properSum_eq_of_sigma (by norm_num) hsig]

private lemma properSum_832 : ((List.range 832).filter fun d => d != 0 && 832 % d == 0).sum = 946 := by
  have hsig : ArithmeticFunction.sigma 1 832 = 1778 := by
    rw [show (832 : ℕ) = 2 ^ 6 * 13 ^ 1 by norm_num,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      sigma_prime_pow_val (by norm_num), sigma_prime_pow_val (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [properSum_eq_of_sigma (by norm_num) hsig]

private lemma properSum_1680 : ((List.range 1680).filter fun d => d != 0 && 1680 % d == 0).sum = 4272 := by
  have hsig : ArithmeticFunction.sigma 1 1680 = 5952 := by
    rw [show (1680 : ℕ) = 2 ^ 4 * (3 ^ 1 * (5 ^ 1 * 7 ^ 1)) by norm_num,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      sigma_prime_pow_val (by norm_num), sigma_prime_pow_val (by norm_num),
      sigma_prime_pow_val (by norm_num), sigma_prime_pow_val (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  rw [properSum_eq_of_sigma (by norm_num) hsig]

private lemma transform_67507 : transform 67507 = 6116 := by
  unfold transform divisorList
  rw [pf_67507]
  have hlist : (factorProducts [11, 17, 19, 19]).eraseDups =
      [1, 19, 361, 17, 323, 6137, 11, 209, 3971, 187, 3553, 67507] := by decide
  rw [hlist]
  have hf1 : decide (67507 / 1).primeFactorsList.Nodup = false :=
    decide_eq_false (by rw [show 67507 / 1 = 67507 by decide, pf_67507]; decide)
  have hf19 : decide (67507 / 19).primeFactorsList.Nodup = true :=
    decide_eq_true (by rw [show 67507 / 19 = 3553 by decide, pf_3553]; decide)
  have hf361 : decide (67507 / 361).primeFactorsList.Nodup = true :=
    decide_eq_true (by rw [show 67507 / 361 = 187 by decide, pf_187]; decide)
  have hf17 : decide (67507 / 17).primeFactorsList.Nodup = false :=
    decide_eq_false (by rw [show 67507 / 17 = 3971 by decide, pf_3971]; decide)
  have hf323 : decide (67507 / 323).primeFactorsList.Nodup = true :=
    decide_eq_true (by rw [show 67507 / 323 = 209 by decide, pf_209]; decide)
  have hf6137 : decide (67507 / 6137).primeFactorsList.Nodup = true :=
    decide_eq_true (by rw [show 67507 / 6137 = 11 by decide, pf_11]; decide)
  have hf11 : decide (67507 / 11).primeFactorsList.Nodup = false :=
    decide_eq_false (by rw [show 67507 / 11 = 6137 by decide, pf_6137]; decide)
  have hf209 : decide (67507 / 209).primeFactorsList.Nodup = true :=
    decide_eq_true (by rw [show 67507 / 209 = 323 by decide, pf_323]; decide)
  have hf3971 : decide (67507 / 3971).primeFactorsList.Nodup = true :=
    decide_eq_true (by rw [show 67507 / 3971 = 17 by decide, pf_17]; decide)
  have hf187 : decide (67507 / 187).primeFactorsList.Nodup = false :=
    decide_eq_false (by rw [show 67507 / 187 = 361 by decide, pf_361]; decide)
  have hf3553 : decide (67507 / 3553).primeFactorsList.Nodup = true :=
    decide_eq_true (by rw [show 67507 / 3553 = 19 by decide, pf_19]; decide)
  have hf67507 : decide (67507 / 67507).primeFactorsList.Nodup = true :=
    decide_eq_true (by rw [show 67507 / 67507 = 1 by decide, pf_1]; decide)
  simp only [List.filter_cons, List.filter_nil,
    hf1, hf19, hf361, hf17, hf323, hf6137, hf11, hf209, hf3971, hf187, hf3553, hf67507,
    Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
  have hm19 : mask 19 = 128 ||| 127 := by
    unfold mask; rw [pf_19, show encodeFactors [19] = 128 by decide]; dsimp only; rw [properSum_128]
  have hm361 : mask 361 = 384 ||| 636 := by
    unfold mask; rw [pf_361, show encodeFactors [19, 19] = 384 by decide]; dsimp only; rw [properSum_384]
  have hm323 : mask 323 = 320 ||| 442 := by
    unfold mask; rw [pf_323, show encodeFactors [17, 19] = 320 by decide]; dsimp only; rw [properSum_320]
  have hm6137 : mask 6137 = 832 ||| 946 := by
    unfold mask; rw [pf_6137, show encodeFactors [17, 19, 19] = 832 by decide]; dsimp only; rw [properSum_832]
  have hm209 : mask 209 = 272 ||| 286 := by
    unfold mask; rw [pf_209, show encodeFactors [11, 19] = 272 by decide]; dsimp only; rw [properSum_272]
  have hm3971 : mask 3971 = 784 ||| 983 := by
    unfold mask; rw [pf_3971, show encodeFactors [11, 19, 19] = 784 by decide]; dsimp only; rw [properSum_784]
  have hm3553 : mask 3553 = 656 ||| 646 := by
    unfold mask; rw [pf_3553, show encodeFactors [11, 17, 19] = 656 by decide]; dsimp only; rw [properSum_656]
  have hm67507 : mask 67507 = 1680 ||| 4272 := by
    unfold mask; rw [pf_67507, show encodeFactors [11, 17, 19, 19] = 1680 by decide]; dsimp only; rw [properSum_1680]
  rw [hm19, hm361, hm323, hm6137, hm209, hm3971, hm3553, hm67507]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a324863.main) := by
  intro h
  have hspec := h 135014 (by norm_num)
  have hlhs : bitLength (mask 135014) = 12 := by
    rw [mask_135014]
    decide
  have hpf_n : (135014 : ℕ).primeFactorsList = [2, 11, 17, 19, 19] := by
    apply primeFactorsList_eq_of
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · decide
    · norm_num
  have hmem : 67507 ∈ divisorList 135014 := by
    unfold divisorList
    rw [hpf_n]
    decide
  have hmem_map : bitLength (transform 67507) ∈
      (divisorList 135014).map (fun d => bitLength (transform d)) :=
    List.mem_map.mpr ⟨67507, hmem, rfl⟩
  have hge : bitLength (transform 67507) ≤
      ((divisorList 135014).map fun d => bitLength (transform d)).foldl max 0 :=
    foldl_max_ge_of_mem _ 0 _ hmem_map
  have hbl : bitLength (transform 67507) = 13 := by
    rw [transform_67507]
    decide
  omega
