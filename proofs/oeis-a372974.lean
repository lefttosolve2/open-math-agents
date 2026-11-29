import OMAStatements.S_oeis_a372974

namespace OMA.A372974Proof

open OMA.S_oeis_a372974 ArithmeticFunction

def S (L : List ℕ) : Set ℕ :=
  {k | 0 < k ∧ k ∉ L ∧ Nat.Coprime (L.getLastD 0) k ∧
    cardDistinctFactors k ≠ cardDistinctFactors (L.getLastD 0)}

theorem next_eq (L : List ℕ) : next L = sInf (S L) := rfl

theorem coprime_of_lt {v p : ℕ} (hv : 0 < v) (hp : p.Prime) (h : v < p) : Nat.Coprime v p :=
  Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
    (fun hd => by have := Nat.le_of_dvd hv hd; omega))

theorem S_nonempty (L : List ℕ) (h : 0 < L.getLastD 0) : (S L).Nonempty := by
  set v := L.getLastD 0
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (L.sum + v + 1)
  have hpL : ∀ x ∈ L, x < p := fun x hx => by
    have := List.le_sum_of_mem hx; omega
  have hcop : Nat.Coprime v p := coprime_of_lt h hp (by omega)
  by_cases hv : cardDistinctFactors v = 1
  · obtain ⟨p', hp'ge, hp'⟩ := Nat.exists_infinite_primes (p + 1)
    have hcop' : Nat.Coprime v p' := coprime_of_lt h hp' (by omega)
    refine ⟨p * p', Nat.mul_pos hp.pos hp'.pos, fun hm => ?_, Nat.Coprime.mul_right hcop hcop', ?_⟩
    · have h1 := hpL _ hm
      have : p ≤ p * p' := Nat.le_mul_of_pos_right p hp'.pos
      omega
    · rw [cardDistinctFactors_mul ((Nat.coprime_primes hp hp').mpr (by omega)),
        cardDistinctFactors_apply_prime hp, cardDistinctFactors_apply_prime hp', hv]
      norm_num
  · exact ⟨p, hp.pos, fun hm => by have := hpL _ hm; omega, hcop,
      by rw [cardDistinctFactors_apply_prime hp]; exact Ne.symm hv⟩

theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

theorem terms_succ (k : ℕ) : terms (k + 1) = terms k ++ [next (terms k)] := rfl

theorem stab (k d i : ℕ) (hi : i < k + 2) : (terms (k + d)).getD i 0 = (terms k).getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, terms_succ, List.getD_append _ _ _ _ (by rw [terms_length]; omega), ih]

theorem a_terms (k i : ℕ) (hi : i < k + 2) : (terms k).getD i 0 = a (i + 1) := by
  show (terms k).getD i 0 = (terms (i + 1)).getD (i + 1 - 1) 0
  rw [show i + 1 - 1 = i by omega]
  rcases le_total k (i + 1) with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, stab k d i hi]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, stab (i + 1) d i (by omega)]

theorem mem_terms (k x : ℕ) : x ∈ terms k ↔ ∃ i < k + 2, a (i + 1) = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [terms_length] at hi
    refine ⟨i, hi, ?_⟩
    rw [← a_terms k i hi, List.getD_eq_getElem]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, by rw [terms_length]; exact hi, ?_⟩
    rw [← a_terms k i hi, List.getD_eq_getElem]

theorem last_terms (k : ℕ) : (terms k).getLastD 0 = a (k + 2) := by
  rcases k with _ | k
  · rfl
  · rw [terms_succ, List.getLastD_concat, ← a_terms (k + 1) (k + 2) (by omega), terms_succ,
      List.getD_append_right _ _ _ _ (by rw [terms_length])]
    simp [terms_length]

theorem next_terms (k : ℕ) : next (terms k) = a (k + 3) := by
  rw [← a_terms (k + 1) (k + 2) (by omega), terms_succ,
    List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

theorem terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => intro x hx; simp [terms] at hx; omega
  | succ k ih =>
    intro x hx
    rw [terms_succ, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · have hl : 0 < (terms k).getLastD 0 := by
        rw [last_terms]
        apply ih
        rw [mem_terms]; exact ⟨k + 1, by omega, rfl⟩
      exact (Nat.sInf_mem (S_nonempty _ hl)).1

theorem a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  apply terms_pos n
  rw [mem_terms]; exact ⟨n - 1, by omega, by rw [show n - 1 + 1 = n by omega]⟩

theorem a_mem (k : ℕ) : a (k + 3) ∈ S (terms k) := by
  rw [← next_terms, next_eq]
  apply Nat.sInf_mem
  apply S_nonempty
  rw [last_terms]; exact a_pos _ (by omega)

theorem a_le (k c : ℕ) (hc : c ∈ S (terms k)) : a (k + 3) ≤ c := by
  rw [← next_terms, next_eq]; exact Nat.sInf_le hc

theorem a_one : a 1 = 1 := rfl
theorem a_two : a 2 = 2 := by
  show (terms 2).getD 1 0 = 2
  rw [stab 0 2 1 (by omega)]; rfl

theorem step (k : ℕ) : Nat.Coprime (a (k + 2)) (a (k + 3)) ∧
    cardDistinctFactors (a (k + 3)) ≠ cardDistinctFactors (a (k + 2)) := by
  have h := a_mem k
  rw [S, Set.mem_setOf_eq, last_terms] at h
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem inj (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases (by omega : j = 2 ∨ 3 ≤ j) with rfl | hj
  · obtain rfl : i = 1 := by omega
    rw [a_one, a_two]; norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    have h := (a_mem k).2.1
    intro he
    apply h
    rw [mem_terms]
    exact ⟨i - 1, by omega, by rw [show i - 1 + 1 = i by omega, he]⟩

/-- The key lemma: a positive number that never occurs is eventually never eligible. -/
theorem hint (c : ℕ) (hc : 0 < c) (hnot : ∀ n, 1 ≤ n → a n ≠ c) :
    ∃ N, ∀ k, N ≤ k →
      ¬ (Nat.Coprime (a (k + 2)) c ∧ cardDistinctFactors c ≠ cardDistinctFactors (a (k + 2))) := by
  have hfin : {i : ℕ | 1 ≤ i ∧ a i < c}.Finite := by
    apply Set.Finite.of_finite_image (f := a)
    · apply (Set.finite_Iio c).subset
      rintro _ ⟨i, hi, rfl⟩; exact hi.2
    · intro i hi j hj hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact inj i j hi.1 h hij
      · exact inj j i hj.1 h hij.symm
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M, fun k hk ⟨hcop, hom⟩ => ?_⟩
  have hS : c ∈ S (terms k) := by
    refine ⟨hc, fun hm => ?_, by rw [last_terms]; exact hcop, by rw [last_terms]; exact hom⟩
    obtain ⟨i, _, hi⟩ := (mem_terms k c).mp hm
    exact hnot (i + 1) (by omega) hi
  have hle := a_le k c hS
  have hne := hnot (k + 3) (by omega)
  have : k + 3 ∈ {i : ℕ | 1 ≤ i ∧ a i < c} := ⟨by omega, by omega⟩
  have := hM this
  omega

theorem no_common {x y p : ℕ} (hc : Nat.Coprime x y) (hp : p.Prime) (h1 : p ∣ x)
    (h2 : p ∣ y) : False := by
  have := Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right h2 hc)
  rw [Nat.coprime_self] at this
  exact hp.one_lt.ne' this

theorem primePow_of_omega_one {y : ℕ} (h : cardDistinctFactors y = 1) :
    ∃ p, p.Prime ∧ 0 < y ∧ ∀ q, q.Prime → q ∣ y → q = p := by
  rw [cardDistinctFactors_eq_one_iff] at h
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).mp h
  refine ⟨p, hp, pow_pos hp.pos e, fun q hq hd => ?_⟩
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)

theorem coprime_prime_mul {y : ℕ} (rs : List ℕ) (hr : ∀ r ∈ rs, r.Prime ∧ ¬ r ∣ y) :
    Nat.Coprime y rs.prod := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.prod_cons]
    apply Nat.Coprime.mul_right
    · have := hr r (by simp)
      exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd this.1).mpr this.2)
    · exact ih (fun r' h => hr r' (by simp [h]))

theorem omega_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    cardDistinctFactors (p * q) = 2 := by
  rw [cardDistinctFactors_mul ((Nat.coprime_primes hp hq).mpr hpq),
    cardDistinctFactors_apply_prime hp, cardDistinctFactors_apply_prime hq]

theorem omega_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) : cardDistinctFactors (p * q * r) = 3 := by
  have h1 : Nat.Coprime (p * q) r :=
    Nat.Coprime.mul ((Nat.coprime_primes hp hr).mpr hpr) ((Nat.coprime_primes hq hr).mpr hqr)
  rw [cardDistinctFactors_mul h1, omega_two hp hq hpq, cardDistinctFactors_apply_prime hr]

theorem surj (m : ℕ) (hm : 1 ≤ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra hcon
  push_neg at hcon
  have hnot : ∀ n, 1 ≤ n → a n ≠ m := hcon
  have hm1 : m ≠ 1 := fun h => hnot 1 le_rfl (by rw [a_one, h])
  have hw0 : cardDistinctFactors m ≠ 0 := by
    rw [Ne, cardDistinctFactors_eq_zero]; omega
  obtain ⟨N, hN⟩ := hint m (by omega) hnot
  set B := ∑ i ∈ Finset.range (N + 3), a i + m with hB
  -- numbers larger than B that are coprime to m with a different omega never occur
  have never : ∀ c, B < c → Nat.Coprime c m →
      cardDistinctFactors m ≠ cardDistinctFactors c → ∀ n, 1 ≤ n → a n ≠ c := by
    intro c hc hcop hom n hn he
    by_cases hnN : n < N + 3
    · have : a n ≤ ∑ i ∈ Finset.range (N + 3), a i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hnN)
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact hN k (by omega) ⟨he ▸ hcop, he ▸ hom⟩
  obtain ⟨r1, hr1ge, hr1⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨r2, hr2ge, hr2⟩ := Nat.exists_infinite_primes (r1 + 1)
  obtain ⟨r3, hr3ge, hr3⟩ := Nat.exists_infinite_primes (r2 + 1)
  have hcm : ∀ r, r.Prime → B < r → Nat.Coprime r m := fun r hr hrB =>
    (Nat.Prime.coprime_iff_not_dvd hr).mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  have hp1 := hr1.two_le
  -- the dichotomy for late terms
  have late_m : ∀ k, N ≤ k → cardDistinctFactors m ≠ cardDistinctFactors (a (k + 2)) →
      ¬ Nat.Coprime (a (k + 2)) m := fun k hk hom hcop => hN k hk ⟨hcop, hom⟩
  -- a late term with omega 1: its prime divides m or it is coprime to every product of big primes
  by_cases hw1 : cardDistinctFactors m = 1
  · -- m is a prime power q^e
    obtain ⟨q, hq, -, hqm⟩ := primePow_of_omega_one hw1
    have R_never : ∀ x y, x.Prime → y.Prime → x ≠ y → B < x → B < y → ∀ n, 1 ≤ n → a n ≠ x * y :=
      fun x y hx hy hxy hxB hyB => never (x * y)
        (lt_of_lt_of_le hxB (Nat.le_mul_of_pos_right x hy.pos))
        (Nat.Coprime.mul (hcm x hx hxB) (hcm y hy hyB))
        (by rw [omega_two hx hy hxy, hw1]; norm_num)
    obtain ⟨N12, h12⟩ := hint (r1 * r2) (Nat.mul_pos hr1.pos hr2.pos)
      (R_never r1 r2 hr1 hr2 (by omega) (by omega) (by omega))
    obtain ⟨N13, h13⟩ := hint (r1 * r3) (Nat.mul_pos hr1.pos hr3.pos)
      (R_never r1 r3 hr1 hr3 (by omega) (by omega) (by omega))
    obtain ⟨N23, h23⟩ := hint (r2 * r3) (Nat.mul_pos hr2.pos hr3.pos)
      (R_never r2 r3 hr2 hr3 (by omega) (by omega) (by omega))
    set k := N + N12 + N13 + N23
    -- one of a(k+2), a(k+3) has omega 1
    have hone : ∃ j, k ≤ j ∧ cardDistinctFactors (a (j + 2)) = 1 := by
      by_contra hno
      push_neg at hno
      have h1 := late_m k (by omega) (by rw [hw1]; exact (hno k le_rfl).symm)
      have h2 := late_m (k + 1) (by omega) (by rw [hw1]; exact (hno (k + 1) (by omega)).symm)
      obtain ⟨q1, hq1, hd1, hm1'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h1
      obtain ⟨q2, hq2, hd2, hm2'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h2
      have e1 := hqm q1 hq1 hm1'
      have e2 := hqm q2 hq2 hm2'
      subst e1; subst e2
      have hc := (step k).1
      exact no_common hc hq1 hd1 hd2
    obtain ⟨j, hj, hy⟩ := hone
    obtain ⟨p, hp, hypos, hyp⟩ := primePow_of_omega_one hy
    have hcopR : ∀ x y, x.Prime → y.Prime → p ≠ x → p ≠ y →
        Nat.Coprime (a (j + 2)) (x * y) := fun x y hx hy hpx hpy => by
      have := coprime_prime_mul (y := a (j + 2)) [x, y]
        (by
          intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨hx, fun hd => hpx (hyp _ hx hd).symm⟩
          · exact ⟨hy, fun hd => hpy (hyp _ hy hd).symm⟩)
      simpa using this
    by_cases hpa : p = r1
    · exact h23 j (by omega) ⟨hcopR r2 r3 hr2 hr3 (by omega) (by omega),
        by rw [omega_two hr2 hr3 (by omega), hy]; norm_num⟩
    · by_cases hpb : p = r2
      · exact h13 j (by omega) ⟨hcopR r1 r3 hr1 hr3 hpa (by omega),
          by rw [omega_two hr1 hr3 (by omega), hy]; norm_num⟩
      · exact h12 j (by omega) ⟨hcopR r1 r2 hr1 hr2 hpa hpb,
          by rw [omega_two hr1 hr2 (by omega), hy]; norm_num⟩
  · -- omega(m) ≥ 2
    have r1_never : ∀ n, 1 ≤ n → a n ≠ r1 :=
      never r1 (by omega) (hcm r1 hr1 (by omega))
        (by rw [cardDistinctFactors_apply_prime hr1]; exact hw1)
    obtain ⟨N1, h1⟩ := hint r1 hr1.pos r1_never
    -- a candidate R with omega not in {1, omega m}
    obtain ⟨R, hRpos, hRnever, hRom, hRcop⟩ : ∃ R : ℕ, 0 < R ∧ (∀ n, 1 ≤ n → a n ≠ R) ∧
        cardDistinctFactors R ≠ 1 ∧
        ∀ y, (∀ r, r.Prime → r ∣ y → r ≤ m) → Nat.Coprime y R := by
      have hc3 : ∀ y, (∀ r, r.Prime → r ∣ y → r ≤ m) → ∀ L : List ℕ,
          (∀ r ∈ L, r.Prime ∧ B < r) → Nat.Coprime y L.prod := by
        intro y hy L hL
        apply coprime_prime_mul
        intro r hr
        refine ⟨(hL r hr).1, fun hd => ?_⟩
        have := hy r (hL r hr).1 hd
        have := (hL r hr).2
        omega
      by_cases hw2 : cardDistinctFactors m = 2
      · refine ⟨r1 * r2 * r3, Nat.mul_pos (Nat.mul_pos hr1.pos hr2.pos) hr3.pos, ?_, ?_, ?_⟩
        · apply never
          · have : r1 ≤ r1 * r2 * r3 := by
              have := Nat.mul_pos hr2.pos hr3.pos
              calc r1 = r1 * 1 := by ring
                _ ≤ r1 * (r2 * r3) := Nat.mul_le_mul_left _ this
                _ = r1 * r2 * r3 := by ring
            omega
          · exact Nat.Coprime.mul (Nat.Coprime.mul (hcm r1 hr1 (by omega)) (hcm r2 hr2 (by omega)))
              (hcm r3 hr3 (by omega))
          · rw [omega_three hr1 hr2 hr3 (by omega) (by omega) (by omega), hw2]; norm_num
        · rw [omega_three hr1 hr2 hr3 (by omega) (by omega) (by omega)]; norm_num
        · intro y hy
          have := hc3 y hy [r1, r2, r3]
            (by
              intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ⟨hr1, by omega⟩
              · exact ⟨hr2, by omega⟩
              · exact ⟨hr3, by omega⟩)
          simpa [mul_assoc] using this
      · refine ⟨r1 * r2, Nat.mul_pos hr1.pos hr2.pos, ?_, ?_, ?_⟩
        · apply never
          · have : r1 ≤ r1 * r2 := Nat.le_mul_of_pos_right r1 hr2.pos
            omega
          · exact Nat.Coprime.mul (hcm r1 hr1 (by omega)) (hcm r2 hr2 (by omega))
          · rw [omega_two hr1 hr2 (by omega)]; exact hw2
        · rw [omega_two hr1 hr2 (by omega)]; norm_num
        · intro y hy
          have := hc3 y hy [r1, r2]
            (by
              intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨hr1, by omega⟩
              · exact ⟨hr2, by omega⟩)
          simpa using this
    obtain ⟨NR, hNR⟩ := hint R hRpos hRnever
    set k := N + N1 + NR
    have hone : ∃ j, k ≤ j ∧ cardDistinctFactors (a (j + 2)) = 1 := by
      by_contra hno
      push_neg at hno
      have d1 : r1 ∣ a (k + 2) := by
        rcases Nat.coprime_or_dvd_of_prime hr1 (a (k + 2)) with h | h
        · exact absurd ⟨Nat.coprime_comm.mp h,
            by rw [cardDistinctFactors_apply_prime hr1]; exact (hno k le_rfl).symm⟩ (h1 k (by omega))
        · exact h
      have d2 : r1 ∣ a (k + 1 + 2) := by
        rcases Nat.coprime_or_dvd_of_prime hr1 (a (k + 1 + 2)) with h | h
        · exact absurd ⟨Nat.coprime_comm.mp h,
            by rw [cardDistinctFactors_apply_prime hr1]; exact (hno (k + 1) (by omega)).symm⟩
            (h1 (k + 1) (by omega))
        · exact h
      have hc := (step k).1
      exact no_common hc hr1 d1 d2
    obtain ⟨j, hj, hy⟩ := hone
    obtain ⟨p, hp, hypos, hyp⟩ := primePow_of_omega_one hy
    have hnc := late_m j (by omega) (by rw [hy]; exact hw1)
    obtain ⟨q, hq, hqy, hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hqp := hyp q hq hqy
    subst hqp
    have hsmall : ∀ r, r.Prime → r ∣ a (j + 2) → r ≤ m := fun r hr hd => by
      rw [hyp r hr hd]; exact Nat.le_of_dvd (by omega) hqm
    exact hNR j (by omega) ⟨hRcop _ hsmall, by rw [hy]; exact hRom⟩

end OMA.A372974Proof

open OMA.S_oeis_a372974 OMA.A372974Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a372974.main := by
  refine ⟨fun n hn => a_pos n hn, fun i hi j hj hij => ?_, fun m hm => surj m hm⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact inj i j hi h hij
  · exact inj j i hj h hij.symm

-- The statement statements/oeis-a372974.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
