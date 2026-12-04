import OMAReductions.R_oeis_a120299_R1

open OMA.S_oeis_a120299

private lemma all_prime_cons {a : ℕ} {l : List ℕ} (ha : a.Prime) (hl : ∀ x ∈ l, x.Prime) :
    ∀ x ∈ a :: l, x.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact ha
  · exact hl x hmem

private def certPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 29, 37, 43, 61, 97, 137, 509, 761, 863, 919, 1049, 1117, 7129, 8431, 39541, 41233, 1138979, 7440427, 11167027]

private lemma certPrimes_prime : ∀ p ∈ certPrimes, p.Prime := by
  unfold certPrimes
  repeat refine all_prime_cons (by norm_num) ?_
  intro x hx; cases hx

private def prodPE : ℕ → List (ℕ × ℕ) → ℕ
  | m, [] => m
  | m, (p, e) :: rest => prodPE (m * p ^ e) rest

private lemma dvd_prodPE_imp_le : ∀ (L : List (ℕ × ℕ)) (m P q : ℕ),
    q.Prime →
    (∀ r : ℕ, r.Prime → r ∣ m → r ≤ P) →
    (∀ pe ∈ L, pe.1.Prime ∧ pe.1 ≤ P) →
    q ∣ prodPE m L → q ≤ P := by
  intro L
  induction L with
  | nil => intro m P q hq hm _ hdvd; exact hm q hq hdvd
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    intro m P q hq hm hL hdvd
    have hp : p.Prime := (hL (p, e) (List.mem_cons_self ..)).1
    have hpP : p ≤ P := (hL (p, e) (List.mem_cons_self ..)).2
    have htl : ∀ pe ∈ tl, pe.1.Prime ∧ pe.1 ≤ P := fun pe hpe => hL pe (List.mem_cons_of_mem _ hpe)
    refine ih (m * p ^ e) P q hq ?_ htl hdvd
    intro r hr hrdvd
    rcases hr.dvd_mul.mp hrdvd with hrm | hrpe
    · exact hm r hr hrm
    · have hrp : r ∣ p := hr.dvd_of_dvd_pow hrpe
      have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      omega

private def checkGpf (m P : ℕ) (fs : List (ℕ × ℕ)) (C : List ℕ) : Bool :=
  decide (0 < m ∧ m % P = 0 ∧ prodPE 1 fs = m) && C.contains P &&
    fs.all (fun pe => C.contains pe.1 && decide (pe.1 ≤ P))

private lemma gpf_of_cert (m P : ℕ) (fs : List (ℕ × ℕ)) (C : List ℕ)
    (hC : ∀ x ∈ C, x.Prime) (h : checkGpf m P fs C = true) : gpf m = P := by
  simp only [checkGpf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  rcases h with ⟨⟨⟨hmpos, hmod, hprod⟩, hPC⟩, hfs⟩
  have hP : P.Prime := hC P hPC
  have hPmem : P ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hP, Nat.dvd_of_mod_eq_zero hmod, by omega⟩
  unfold gpf
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    have hq' := Nat.mem_primeFactors.mp hq
    rw [← hprod] at hq'
    exact dvd_prodPE_imp_le fs 1 P q hq'.1 (fun r hr hr1 => absurd hr1 hr.not_dvd_one)
      (fun pe hpe => ⟨hC pe.1 (hfs pe hpe).1, (hfs pe hpe).2⟩) hq'.2.1
  · exact Finset.le_sup (f := id) hPmem

theorem OMA.solution : OMA.R_oeis_a120299_R1.H1 := by
  intro n h2 h20
  interval_cases n
  · have hb : b 2 = 3 := by decide +kernel
    have hc : c 2 = 3 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
  · have hb : b 3 = 11 := by decide +kernel
    have hc : c 3 = 11 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
  · have hb : b 4 = 50 := by decide +kernel
    have hc : c 4 = 25 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 50 = 5 := gpf_of_cert 50 5 [(2, 1), (5, 2)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 25 = 5 := gpf_of_cert 25 5 [(5, 2)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 5 = 274 := by decide +kernel
    have hc : c 5 = 137 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 274 = 137 := gpf_of_cert 274 137 [(2, 1), (137, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 137 = 137 := gpf_of_cert 137 137 [(137, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 6 = 1764 := by decide +kernel
    have hc : c 6 = 147 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 1764 = 7 := gpf_of_cert 1764 7 [(2, 2), (3, 2), (7, 2)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 147 = 7 := gpf_of_cert 147 7 [(3, 1), (7, 2)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 7 = 13068 := by decide +kernel
    have hc : c 7 = 363 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 13068 = 11 := gpf_of_cert 13068 11 [(2, 2), (3, 3), (11, 2)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 363 = 11 := gpf_of_cert 363 11 [(3, 1), (11, 2)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 8 = 109584 := by decide +kernel
    have hc : c 8 = 761 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 109584 = 761 := gpf_of_cert 109584 761 [(2, 4), (3, 2), (761, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 761 = 761 := gpf_of_cert 761 761 [(761, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 9 = 1026576 := by decide +kernel
    have hc : c 9 = 7129 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 1026576 = 7129 := gpf_of_cert 1026576 7129 [(2, 4), (3, 2), (7129, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 7129 = 7129 := gpf_of_cert 7129 7129 [(7129, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 10 = 10628640 := by decide +kernel
    have hc : c 10 = 7381 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 10628640 = 61 := gpf_of_cert 10628640 61 [(2, 5), (3, 2), (5, 1), (11, 2), (61, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 7381 = 61 := gpf_of_cert 7381 61 [(11, 2), (61, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 11 = 120543840 := by decide +kernel
    have hc : c 11 = 83711 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 120543840 = 863 := gpf_of_cert 120543840 863 [(2, 5), (3, 2), (5, 1), (97, 1), (863, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 83711 = 863 := gpf_of_cert 83711 863 [(97, 1), (863, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 12 = 1486442880 := by decide +kernel
    have hc : c 12 = 86021 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 1486442880 = 509 := gpf_of_cert 1486442880 509 [(2, 7), (3, 3), (5, 1), (13, 2), (509, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 86021 = 509 := gpf_of_cert 86021 509 [(13, 2), (509, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 13 = 19802759040 := by decide +kernel
    have hc : c 13 = 1145993 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 19802759040 = 919 := gpf_of_cert 19802759040 919 [(2, 7), (3, 3), (5, 1), (29, 1), (43, 1), (919, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 1145993 = 919 := gpf_of_cert 1145993 919 [(29, 1), (43, 1), (919, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 14 = 283465647360 := by decide +kernel
    have hc : c 14 = 1171733 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 283465647360 = 1117 := gpf_of_cert 283465647360 1117 [(2, 8), (3, 3), (5, 1), (7, 1), (1049, 1), (1117, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 1171733 = 1117 := gpf_of_cert 1171733 1117 [(1049, 1), (1117, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 15 = 4339163001600 := by decide +kernel
    have hc : c 15 = 1195757 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 4339163001600 = 41233 := gpf_of_cert 4339163001600 41233 [(2, 8), (3, 4), (5, 2), (7, 1), (29, 1), (41233, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 1195757 = 41233 := gpf_of_cert 1195757 41233 [(29, 1), (41233, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 16 = 70734282393600 := by decide +kernel
    have hc : c 16 = 2436559 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 70734282393600 = 8431 := gpf_of_cert 70734282393600 8431 [(2, 11), (3, 4), (5, 2), (7, 1), (17, 2), (8431, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 2436559 = 8431 := gpf_of_cert 2436559 8431 [(17, 2), (8431, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 17 = 1223405590579200 := by decide +kernel
    have hc : c 17 = 42142223 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 1223405590579200 = 1138979 := gpf_of_cert 1223405590579200 1138979 [(2, 11), (3, 4), (5, 2), (7, 1), (37, 1), (1138979, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 42142223 = 1138979 := gpf_of_cert 42142223 1138979 [(37, 1), (1138979, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 18 = 22376988058521600 := by decide +kernel
    have hc : c 18 = 42822903 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 22376988058521600 = 39541 := gpf_of_cert 22376988058521600 39541 [(2, 12), (3, 7), (5, 2), (7, 1), (19, 2), (39541, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 42822903 = 39541 := gpf_of_cert 42822903 39541 [(3, 1), (19, 2), (39541, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 19 = 431565146817638400 := by decide +kernel
    have hc : c 19 = 275295799 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 431565146817638400 = 7440427 := gpf_of_cert 431565146817638400 7440427 [(2, 12), (3, 7), (5, 2), (7, 1), (37, 1), (7440427, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 275295799 = 7440427 := gpf_of_cert 275295799 7440427 [(37, 1), (7440427, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
  · have hb : b 20 = 8752948036761600000 := by decide +kernel
    have hc : c 20 = 279175675 := by norm_num [c, Finset.sum_Icc_succ_top]
    unfold a
    rw [hb, hc]
    have hg1 : gpf 8752948036761600000 = 11167027 := gpf_of_cert 8752948036761600000 11167027 [(2, 14), (3, 7), (5, 5), (7, 1), (11167027, 1)] certPrimes certPrimes_prime (by decide +kernel)
    have hg2 : gpf 279175675 = 11167027 := gpf_of_cert 279175675 11167027 [(5, 2), (11167027, 1)] certPrimes certPrimes_prime (by decide +kernel)
    rw [hg1, hg2]
