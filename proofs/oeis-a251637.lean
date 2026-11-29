import OMAStatements.S_oeis_a251637

namespace OMA.Proof_oeis_a251637

open OMA.S_oeis_a251637

private lemma yellowstonePrefix_cons (n : ℕ) :
    yellowstonePrefix (n + 1) = a098550 (n + 1) :: yellowstonePrefix n := by
  simp [yellowstonePrefix, a098550]

private lemma mem_le_sum {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons, List.sum_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (ih hx).trans (Nat.le_add_left _ _)

open Classical in
private lemma prefix_invariant : ∀ n : ℕ,
    (yellowstonePrefix n).Nodup ∧
    (∀ x ∈ yellowstonePrefix n, 0 < x) ∧
    (1 ≤ n → 0 < a098550 n) ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ n → 2 ≤ a098550 m ∧ Nat.Coprime (a098550 m) (a098550 (m - 1))) := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [yellowstonePrefix], by simp [yellowstonePrefix], by omega, by intro m hm1 hm2; omega⟩
  | succ n ih =>
    rcases n with _ | _ | _ | k
    · refine ⟨by simp [yellowstonePrefix], by simp [yellowstonePrefix], ?_, ?_⟩
      · intro _; simp [a098550, yellowstonePrefix]
      · intro m hm1 hm2; omega
    · refine ⟨by simp [yellowstonePrefix], by simp [yellowstonePrefix], ?_, ?_⟩
      · intro _; simp [a098550, yellowstonePrefix]
      · intro m hm1 hm2
        obtain rfl : m = 2 := by omega
        simp [a098550, yellowstonePrefix]
    · refine ⟨by simp [yellowstonePrefix], by simp [yellowstonePrefix], ?_, ?_⟩
      · intro _; simp [a098550, yellowstonePrefix]
      · intro m hm1 hm2
        have hm23 : m = 2 ∨ m = 3 := by omega
        rcases hm23 with rfl | rfl
        · simp [a098550, yellowstonePrefix]
        · simp only [a098550, yellowstonePrefix, List.headD_cons, Nat.add_sub_cancel]
          norm_num
    · have hih_x1 := ih.2.2.2 (k + 3) (by omega) le_rfl
      have hih_x2 := ih.2.2.2 (k + 2) (by omega) (by omega)
      have hprev_eq : yellowstonePrefix (k + 3) =
          a098550 (k + 3) :: a098550 (k + 2) :: yellowstonePrefix (k + 1) := by
        rw [yellowstonePrefix_cons (k + 2), yellowstonePrefix_cons (k + 1)]
      have hex : ∃ m, eligible (yellowstonePrefix (k + 3)) m := by
        let x1 := a098550 (k + 3)
        let x2 := a098550 (k + 2)
        have hx1_ge : 2 ≤ x1 := hih_x1.1
        have hx2_ge : 2 ≤ x2 := hih_x2.1
        have hcop : Nat.Coprime x1 x2 := hih_x1.2
        let p := x2.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpx2 : p ∣ x2 := Nat.minFac_dvd x2
        have hp_ndvd : ¬ (p ∣ x1) := by
          intro hpx1
          have hpg : p ∣ Nat.gcd x1 x2 := Nat.dvd_gcd hpx1 hpx2
          rw [hcop] at hpg
          exact hp.ne_one (Nat.dvd_one.mp hpg)
        let B := (yellowstonePrefix (k + 3)).sum + x1 + 2
        obtain ⟨q, hBq, hq⟩ := Nat.exists_infinite_primes B
        refine ⟨p * q, Nat.mul_pos hp.pos hq.pos, ?_, ?_, ?_⟩
        · intro hmem
          have hle := mem_le_sum hmem
          have hp1 : 1 ≤ p := hp.pos
          have hq_le : q ≤ p * q := Nat.le_mul_of_pos_left q hp1
          omega
        · rw [hprev_eq]
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          have hpd : p ∣ Nat.gcd (p * q) x2 := Nat.dvd_gcd (dvd_mul_right p q) hpx2
          exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hpd)
        · rw [hprev_eq]
          simp only [List.getElem?_cons_zero, Option.getD_some]
          have hcp : Nat.Coprime p x1 := hp.coprime_iff_not_dvd.mpr hp_ndvd
          have hq_ndvd : ¬ (q ∣ x1) := by
            intro hqx1
            have hqle : q ≤ x1 := Nat.le_of_dvd (by omega) hqx1
            omega
          have hcq : Nat.Coprime q x1 := hq.coprime_iff_not_dvd.mpr hq_ndvd
          exact hcp.mul_left hcq
      have ha4 : a098550 (k + 4) = nextTerm (yellowstonePrefix (k + 3)) := by
        simp [a098550, yellowstonePrefix]
      have helig : eligible (yellowstonePrefix (k + 3)) (a098550 (k + 4)) := by
        rw [ha4, nextTerm, dif_pos hex]
        exact Nat.find_spec hex
      rcases helig with ⟨hpos, hnotmem, hgcd, hcop_next⟩
      rw [hprev_eq] at hcop_next
      simp only [List.getElem?_cons_zero, Option.getD_some] at hcop_next
      have hge2 : 2 ≤ a098550 (k + 4) := by
        by_contra hlt
        have h1 : a098550 (k + 4) = 1 := by omega
        rw [h1, Nat.gcd_one_left] at hgcd
        omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [yellowstonePrefix_cons (k + 3)]
        exact List.nodup_cons.mpr ⟨hnotmem, ih.1⟩
      · intro x hx
        rw [yellowstonePrefix_cons (k + 3), List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hpos
        · exact ih.2.1 x hx
      · intro _
        exact hpos
      · intro m hm1 hm2
        rcases eq_or_lt_of_le hm2 with rfl | hlt
        · refine ⟨hge2, ?_⟩
          simpa using hcop_next
        · exact ih.2.2.2 m hm1 (Nat.lt_succ_iff.mp hlt)

private lemma a098550_mem_prefix : ∀ {j n : ℕ}, 1 ≤ j → j ≤ n → a098550 j ∈ yellowstonePrefix n := by
  intro j n hj1 hjn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [yellowstonePrefix_cons]
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (Nat.lt_succ_iff.mp hlt))

lemma a098550_mapsTo : Set.MapsTo a098550 (Set.Ioi 0) (Set.Ioi 0) := by
  intro n hn
  exact (prefix_invariant n).2.2.1 (Set.mem_Ioi.mp hn)

lemma a098550_injOn : Set.InjOn a098550 (Set.Ioi 0) := by
  intro i hi j hj heq
  have hi1 : 1 ≤ i := Set.mem_Ioi.mp hi
  have hj1 : 1 ≤ j := Set.mem_Ioi.mp hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hnodup := (prefix_invariant (m + 1)).1
    rw [yellowstonePrefix_cons m, List.nodup_cons] at hnodup
    have hmem : a098550 i ∈ yellowstonePrefix m := a098550_mem_prefix hi1 (Nat.lt_succ_iff.mp hij)
    exfalso
    exact hnodup.1 (heq ▸ hmem)
  · rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hnodup := (prefix_invariant (m + 1)).1
    rw [yellowstonePrefix_cons m, List.nodup_cons] at hnodup
    have hmem : a098550 j ∈ yellowstonePrefix m := a098550_mem_prefix hj1 (Nat.lt_succ_iff.mp hji)
    exfalso
    exact hnodup.1 (heq.symm ▸ hmem)

private lemma prime_isPrime (r : ℕ) : (prime r).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (r - 1)

lemma rowsContaining_eq_image {n : ℕ} (hn : 1 ≤ n)
    (hsurj : ∃ i, 1 ≤ i ∧ a098550 i = n) :
    rowsContaining n = (fun p : ℕ => Nat.count Nat.Prime p + 1) '' (n.primeFactors : Set ℕ) := by
  ext r
  simp only [rowsContaining, Set.mem_ofPred_eq, rowValues, rowIndices, Set.mem_image,
    Finset.mem_coe, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hr1, i, ⟨hi1, hdvd⟩, rfl⟩
    refine ⟨prime r, ⟨prime_isPrime r, hdvd, by omega⟩, ?_⟩
    rw [prime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    omega
  · rintro ⟨p, ⟨hp, hdvd, _⟩, rfl⟩
    obtain ⟨i, hi1, hi⟩ := hsurj
    refine ⟨by omega, i, ⟨hi1, ?_⟩, hi⟩
    rw [prime, Nat.add_sub_cancel, Nat.nth_count hp, hi]
    exact hdvd

end OMA.Proof_oeis_a251637

open OMA.S_oeis_a251637 OMA.Proof_oeis_a251637 in
theorem OMA.solution : type_of% @OMA.S_oeis_a251637.main := by
  constructor
  · intro hbij n hn
    have hsurj : ∃ i, 1 ≤ i ∧ a098550 i = n := by
      obtain ⟨i, hi, heq⟩ := hbij.surjOn (Set.mem_Ioi.mpr hn)
      exact ⟨i, Set.mem_Ioi.mp hi, heq⟩
    rw [rowsContaining_eq_image hn hsurj]
    have hinj : Set.InjOn (fun p : ℕ => Nat.count Nat.Prime p + 1) (n.primeFactors : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 : (p₁ : ℕ).Prime := (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hp₁)).1
      have h2 : (p₂ : ℕ).Prime := (Nat.mem_primeFactors.mp (Finset.mem_coe.mp hp₂)).1
      have hcnt : Nat.count Nat.Prime p₁ = Nat.count Nat.Prime p₂ := by omega
      have hnth := congrArg (Nat.nth Nat.Prime) hcnt
      rwa [Nat.nth_count h1, Nat.nth_count h2] at hnth
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard,
      ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]
  · intro hcard
    refine ⟨a098550_mapsTo, a098550_injOn, ?_⟩
    intro n hn
    have hn1 : 1 ≤ n := Set.mem_Ioi.mp hn
    by_cases h1 : n = 1
    · subst h1
      exact ⟨1, Set.mem_Ioi.mpr (by omega), by simp [a098550, yellowstonePrefix]⟩
    · have hn2 : 1 < n := by omega
      have hpos_card : 0 < ArithmeticFunction.cardDistinctFactors n :=
        ArithmeticFunction.cardDistinctFactors_pos.mpr hn2
      have hne : (rowsContaining n).encard ≠ 0 := by
        rw [← hcard n hn1]
        exact_mod_cast hpos_card.ne'
      obtain ⟨r, hr⟩ := Set.encard_ne_zero.mp hne
      rcases hr with ⟨_, i, ⟨hi1, _⟩, heq⟩
      exact ⟨i, Set.mem_Ioi.mpr hi1, heq⟩
