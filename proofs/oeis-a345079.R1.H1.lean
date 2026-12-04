import OMAReductions.R_oeis_a345079_R1

namespace OMA.R_oeis_a345079_R1.H1Proof

open Polynomial OMA.S_oeis_a345079

private noncomputable def polyOfList : List ℤ → ℤ[X]
  | [] => 0
  | a :: as => C a + X * polyOfList as

private def addList : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

private def scaleList (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: scaleList c xs

private def mulList : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys =>
    if x = 0 then 0 :: mulList xs ys
    else addList (scaleList x ys) (0 :: mulList xs ys)

private def expandList (p : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: as => a :: (List.replicate (p - 1) 0 ++ expandList p as)

private def allZero : List ℤ → Bool
  | [] => true
  | x :: xs => decide (x = 0) && allZero xs

private def eqPolyList : List ℤ → List ℤ → Bool
  | [], ys => allZero ys
  | xs, [] => allZero xs
  | x :: xs, y :: ys => decide (x = y) && eqPolyList xs ys

private lemma polyOfList_addList : ∀ xs ys : List ℤ,
    polyOfList (addList xs ys) = polyOfList xs + polyOfList ys
  | [], ys => by simp [addList, polyOfList]
  | x :: xs, [] => by simp [addList, polyOfList]
  | x :: xs, y :: ys => by
    simp only [addList, polyOfList, polyOfList_addList xs ys, map_add, mul_add]
    ring

private lemma polyOfList_scaleList (c : ℤ) : ∀ xs : List ℤ,
    polyOfList (scaleList c xs) = C c * polyOfList xs
  | [] => by simp [scaleList, polyOfList]
  | x :: xs => by
    simp only [scaleList, polyOfList, polyOfList_scaleList c xs, map_mul, mul_add]
    ring

private lemma polyOfList_mulList : ∀ xs ys : List ℤ,
    polyOfList (mulList xs ys) = polyOfList xs * polyOfList ys
  | [], ys => by simp [mulList, polyOfList]
  | x :: xs, ys => by
    simp only [mulList]
    split_ifs with hx
    · simp only [hx, polyOfList, polyOfList_mulList xs ys, map_zero, zero_add]
      ring
    · simp only [polyOfList_addList, polyOfList_scaleList, polyOfList,
        polyOfList_mulList xs ys, map_zero, zero_add]
      ring

private lemma polyOfList_replicate_zero_append : ∀ (k : ℕ) (ys : List ℤ),
    polyOfList (List.replicate k 0 ++ ys) = X ^ k * polyOfList ys
  | 0, ys => by simp
  | k + 1, ys => by
    simp only [List.replicate_succ, List.cons_append, polyOfList,
      polyOfList_replicate_zero_append k ys, map_zero, zero_add, pow_succ']
    ring

private lemma polyOfList_expandList {p : ℕ} (hp : 1 ≤ p) : ∀ xs : List ℤ,
    polyOfList (expandList p xs) = expand ℤ p (polyOfList xs)
  | [] => by simp [expandList, polyOfList]
  | a :: as => by
    simp only [expandList, polyOfList, polyOfList_replicate_zero_append,
      polyOfList_expandList hp as, map_add, map_mul, expand_C, expand_X]
    have hpow : X * (X ^ (p - 1) * expand ℤ p (polyOfList as)) =
        X ^ p * expand ℤ p (polyOfList as) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp]
    rw [hpow]

private lemma polyOfList_of_allZero : ∀ xs : List ℤ,
    allZero xs = true → polyOfList xs = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [polyOfList, h.1, polyOfList_of_allZero xs h.2]

private lemma polyOfList_of_eqPolyList : ∀ xs ys : List ℤ,
    eqPolyList xs ys = true → polyOfList xs = polyOfList ys
  | [], ys, h => by
    simp only [eqPolyList] at h
    simp [polyOfList, polyOfList_of_allZero ys h]
  | x :: xs, [], h => by
    simp only [eqPolyList] at h
    simpa [polyOfList] using polyOfList_of_allZero (x :: xs) h
  | x :: xs, y :: ys, h => by
    simp only [eqPolyList, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [polyOfList, h.1, polyOfList_of_eqPolyList xs ys h.2]

private lemma coeff_polyOfList : ∀ (xs : List ℤ) (k : ℕ),
    (polyOfList xs).coeff k = xs.getD k 0
  | [], k => by simp [polyOfList]
  | a :: as, 0 => by simp [polyOfList]
  | a :: as, k + 1 => by
    simp only [polyOfList, coeff_add, coeff_C_succ, zero_add, coeff_X_mul,
      coeff_polyOfList as k, List.getD_cons_succ]

private lemma cyclotomic_mul_prime_of_list {m p : ℕ} {P Q : List ℤ}
    (hp : Nat.Prime p) (hndvd : ¬ p ∣ m)
    (hQ : cyclotomic m ℤ = polyOfList Q)
    (heq : eqPolyList (mulList P Q) (expandList p Q) = true) :
    cyclotomic (m * p) ℤ = polyOfList P := by
  apply mul_right_cancel₀ (cyclotomic_ne_zero m ℤ)
  rw [← cyclotomic_expand_eq_cyclotomic_mul hp hndvd ℤ, hQ,
    ← polyOfList_mulList, ← polyOfList_expandList hp.one_le]
  exact (polyOfList_of_eqPolyList _ _ heq).symm

private lemma getD_le_of_all : ∀ (l : List ℤ) (M : ℤ),
    l.all (fun x => decide (x ≤ M)) = true → ∀ k < l.length, l.getD k 0 ≤ M
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | x :: xs, M, h, 0, _ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | x :: xs, M, h, k + 1, hk => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact getD_le_of_all xs M h.2 k (Nat.lt_of_succ_lt_succ hk)

private lemma le_getD_of_all : ∀ (l : List ℤ) (m : ℤ),
    l.all (fun x => decide (m ≤ x)) = true → ∀ k < l.length, m ≤ l.getD k 0
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | x :: xs, m, h, 0, _ => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | x :: xs, m, h, k + 1, hk => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact le_getD_of_all xs m h.2 k (Nat.lt_of_succ_lt_succ hk)

private lemma a_eq_of_polyOfList {n : ℕ} {l : List ℤ} {M m : ℤ} {iMax iMin : ℕ}
    (hcyc : cyclotomic n ℤ = polyOfList l)
    (hlen : n.totient + 1 = l.length)
    (hupper : l.all (fun x => decide (x ≤ M)) = true)
    (hlower : l.all (fun x => decide (m ≤ x)) = true)
    (hiMax : iMax < l.length) (hMax : l.getD iMax 0 = M)
    (hiMin : iMin < l.length) (hMin : l.getD iMin 0 = m) :
    a n = M - m := by
  unfold a
  have hdeg : (cyclotomic n ℤ).natDegree + 1 = l.length := by
    rw [natDegree_cyclotomic, hlen]
  have hsup : (Finset.range ((cyclotomic n ℤ).natDegree + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun k => (cyclotomic n ℤ).coeff k) = M := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ (fun k hk => ?_)
      rw [hcyc, coeff_polyOfList]
      rw [Finset.mem_range, hdeg] at hk
      exact getD_le_of_all l M hupper k hk
    · have hmem : iMax ∈ Finset.range ((cyclotomic n ℤ).natDegree + 1) := by
        rw [Finset.mem_range, hdeg]; exact hiMax
      calc M = (cyclotomic n ℤ).coeff iMax := by rw [hcyc, coeff_polyOfList, hMax]
        _ ≤ _ := Finset.le_sup' (fun k => (cyclotomic n ℤ).coeff k) hmem
  have hinf : (Finset.range ((cyclotomic n ℤ).natDegree + 1)).inf'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun k => (cyclotomic n ℤ).coeff k) = m := by
    apply le_antisymm
    · have hmem : iMin ∈ Finset.range ((cyclotomic n ℤ).natDegree + 1) := by
        rw [Finset.mem_range, hdeg]; exact hiMin
      calc _ ≤ (cyclotomic n ℤ).coeff iMin :=
            Finset.inf'_le (fun k => (cyclotomic n ℤ).coeff k) hmem
        _ = m := by rw [hcyc, coeff_polyOfList, hMin]
    · refine Finset.le_inf' _ _ (fun k hk => ?_)
      rw [hcyc, coeff_polyOfList]
      rw [Finset.mem_range, hdeg] at hk
      exact le_getD_of_all l m hlower k hk
  rw [hsup, hinf]

private def P1 : List ℤ := [-1, 1]
private def P2 : List ℤ := [1, 1]
private def P3 : List ℤ := [1, 1, 1]
private def P4 : List ℤ := [1, 0, 1]
private def P15 : List ℤ := [1, -1, 0, 1, -1, 1, 0, -1, 1]
private def P165 : List ℤ :=
  [1, 1, 1, 0, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 1, 2, 2, 1, 0,
   -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 1, 2, 2, 2, 1, 0, -1, -1, -1, -1,
   -1, -1, -1, -1, -1, 0, 1, 2, 2, 2, 1, 0, -1, -1, -1, 0, 0, 0, -1, -1,
   -1, 0, 1, 2, 2, 1, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 1, 1, 1]
private def P330 : List ℤ :=
  [1, -1, 1, 0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, -1, 2, -2, 1, 0,
   -1, 1, -1, 0, 0, 0, -1, 1, -1, 0, 1, -2, 2, -2, 1, 0, -1, 1, -1, 1,
   -1, 1, -1, 1, -1, 0, 1, -2, 2, -2, 1, 0, -1, 1, -1, 0, 0, 0, -1, 1,
   -1, 0, 1, -2, 2, -1, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, 0, 1, -1, 1]

private lemma cyc1 : cyclotomic 1 ℤ = polyOfList P1 := by
  rw [cyclotomic_one]
  simp [P1, polyOfList]
  ring

private lemma cyc2 : cyclotomic 2 ℤ = polyOfList P2 := by
  rw [cyclotomic_two]
  simp [P2, polyOfList]
  ring

private lemma cyc3 : cyclotomic 3 ℤ = polyOfList P3 := by
  rw [cyclotomic_three]
  simp [P3, polyOfList]
  ring

private lemma cyc4 : cyclotomic 4 ℤ = polyOfList P4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl,
    ← cyclotomic_expand_eq_cyclotomic Nat.prime_two dvd_rfl ℤ,
    cyc2, ← polyOfList_expandList (by decide)]
  exact polyOfList_of_eqPolyList _ _ (by decide +kernel)

private lemma cyc15 : cyclotomic 15 ℤ = polyOfList P15 := by
  rw [show (15 : ℕ) = 3 * 5 by rfl]
  exact cyclotomic_mul_prime_of_list (by decide) (by decide) cyc3 (by decide +kernel)

private lemma cyc165 : cyclotomic 165 ℤ = polyOfList P165 := by
  rw [show (165 : ℕ) = 15 * 11 by rfl]
  exact cyclotomic_mul_prime_of_list (by decide) (by decide) cyc15 (by decide +kernel)

private lemma cyc330 : cyclotomic 330 ℤ = polyOfList P330 := by
  rw [show (330 : ℕ) = 165 * 2 by rfl]
  exact cyclotomic_mul_prime_of_list Nat.prime_two (by decide) cyc165 (by decide +kernel)

private lemma tot15 : Nat.totient 15 = 8 := by
  rw [show (15 : ℕ) = 3 * 5 by rfl, Nat.totient_mul (by decide),
    Nat.totient_prime (by decide), Nat.totient_prime (by decide)]

private lemma tot165 : Nat.totient 165 = 80 := by
  rw [show (165 : ℕ) = 15 * 11 by rfl, Nat.totient_mul (by decide), tot15,
    Nat.totient_prime (by decide)]

private lemma tot330 : Nat.totient 330 = 80 := by
  rw [show (330 : ℕ) = 165 * 2 by rfl, Nat.totient_mul (by decide), tot165,
    Nat.totient_prime (by decide)]

private lemma a_two : a 2 = 0 :=
  a_eq_of_polyOfList (M := 1) (m := 1) cyc2 (by decide) (by decide) (by decide)
    (iMax := 0) (by decide) (by decide) (iMin := 0) (by decide) (by decide)

private lemma a_four : a 4 = 1 :=
  a_eq_of_polyOfList (M := 1) (m := 0) cyc4 (by decide) (by decide) (by decide)
    (iMax := 0) (by decide) (by decide) (iMin := 1) (by decide) (by decide)

private lemma a_one : a 1 = 2 := by
  rw [a_eq_of_polyOfList (M := 1) (m := -1) cyc1 (by decide) (by decide) (by decide)
    (iMax := 1) (by decide) (by decide) (iMin := 0) (by decide) (by decide)]
  norm_num

private lemma a_165 : a 165 = 3 := by
  rw [a_eq_of_polyOfList (M := 2) (m := -1) cyc165 (by rw [tot165]; rfl) (by decide) (by decide)
    (iMax := 16) (by decide) (by decide) (iMin := 5) (by decide) (by decide)]
  norm_num

private lemma a_330 : a 330 = 4 := by
  rw [a_eq_of_polyOfList (M := 2) (m := -2) cyc330 (by rw [tot330]; rfl) (by decide) (by decide)
    (iMax := 16) (by decide) (by decide) (iMin := 17) (by decide) (by decide)]
  norm_num

end OMA.R_oeis_a345079_R1.H1Proof

theorem OMA.solution : OMA.R_oeis_a345079_R1.H1 := by
  intro k hk
  interval_cases k
  · exact ⟨2, by decide, OMA.R_oeis_a345079_R1.H1Proof.a_two⟩
  · exact ⟨4, by decide, OMA.R_oeis_a345079_R1.H1Proof.a_four⟩
  · exact ⟨1, by decide, OMA.R_oeis_a345079_R1.H1Proof.a_one⟩
  · exact ⟨165, by decide, OMA.R_oeis_a345079_R1.H1Proof.a_165⟩
  · exact ⟨330, by decide, OMA.R_oeis_a345079_R1.H1Proof.a_330⟩
