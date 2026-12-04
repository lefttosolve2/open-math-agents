import OMAReductions.R_oeis_a237839_R1

namespace OMA.R_oeis_a237839_R1_Proof

open OMA.S_oeis_a237839

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private def noSmallDiv : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, p => (decide (p = d) || decide (p % d ≠ 0)) && noSmallDiv ds p

private def isPrimeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && noSmallDiv smallPrimes p

private def isTwinFast (p : ℕ) : Bool :=
  isPrimeFast p && isPrimeFast (p + 2)

private lemma noSmallDiv_iff (ds : List ℕ) (p : ℕ) :
    noSmallDiv ds p = true ↔ ∀ d ∈ ds, p = d ∨ p % d ≠ 0 := by
  induction ds with
  | nil => simp [noSmallDiv]
  | cons d ds ih =>
    simp [noSmallDiv, ih]

private lemma smallPrimes_prime : ∀ d ∈ smallPrimes, d.Prime := by
  decide

private lemma mem_smallPrimes_of_prime_le : ∀ q : Fin 81, q.1.Prime → q.1 ∈ smallPrimes := by
  decide

private lemma isPrimeFast_iff {p : ℕ} (hp : p ≤ 6482) :
    p.Prime ↔ isPrimeFast p = true := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, noSmallDiv_iff]
  constructor
  · intro hprime
    refine ⟨hprime.two_le, fun d hd => ?_⟩
    by_cases hmod : p % d = 0
    · left
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hdprime : d.Prime := smallPrimes_prime d hd
      exact ((hprime.eq_one_or_self_of_dvd d hdvd).resolve_left hdprime.ne_one).symm
    · exact Or.inr hmod
  · rintro ⟨hp2, hnodiv⟩
    by_contra hnotprime
    set q := p.minFac
    have hqprime : q.Prime := Nat.minFac_prime (by omega)
    have hqsq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnotprime
    have hqle : q ≤ 80 := by nlinarith
    have hqmem : q ∈ smallPrimes := mem_smallPrimes_of_prime_le ⟨q, by omega⟩ hqprime
    have hqdvd : q ∣ p := Nat.minFac_dvd p
    have hqmod : p % q = 0 := Nat.mod_eq_zero_of_dvd hqdvd
    rcases hnodiv q hqmem with hpeq | hne
    · exact hnotprime (hpeq ▸ hqprime)
    · exact hne hqmod

private lemma isTwinFast_iff {p : ℕ} (hp : p < 6480) :
    (p.Prime ∧ (p + 2).Prime) ↔ isTwinFast p = true := by
  simp only [isTwinFast, Bool.and_eq_true, ← isPrimeFast_iff (by omega : p ≤ 6482),
    ← isPrimeFast_iff (by omega : p + 2 ≤ 6482)]

private def checkBlock : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, ls => some ls
  | fuel + 1, cur, ls =>
    if isTwinFast cur then
      match ls with
      | h :: t => if h == cur then checkBlock fuel (cur + 1) t else none
      | [] => none
    else
      checkBlock fuel (cur + 1) ls

private def checkBlocks : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, ls => ls.isEmpty
  | b + 1, bs, cur, ls =>
    match checkBlock bs cur ls with
    | some rest => checkBlocks b bs (cur + bs) rest
    | none => false

private lemma checkBlock_sound :
    ∀ (n cur : ℕ) (ls rest : List ℕ),
      checkBlock n cur ls = some rest →
      ls = (List.range' cur n).filter isTwinFast ++ rest
  | 0, _, ls, rest, h => by
    simp [checkBlock] at h
    simpa [List.range'] using h
  | n + 1, cur, ls, rest, h => by
    unfold checkBlock at h
    rw [List.range'_succ, List.filter_cons]
    cases htwin : isTwinFast cur
    · simp only [htwin, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact checkBlock_sound n (cur + 1) ls rest h
    · simp only [htwin, ↓reduceIte] at h ⊢
      cases ls with
      | nil => simp at h
      | cons a t =>
        simp only [beq_iff_eq] at h
        split at h
        · rename_i ha
          subst ha
          have ih := checkBlock_sound n (a + 1) t rest h
          simp [ih]
        · simp at h

private lemma checkBlocks_sound :
    ∀ (b bs cur : ℕ) (ls : List ℕ),
      checkBlocks b bs cur ls = true →
      ls = (List.range' cur (b * bs)).filter isTwinFast
  | 0, _, _, ls, h => by
    simp [checkBlocks, List.isEmpty_iff] at h
    simp [h]
  | b + 1, bs, cur, ls, h => by
    unfold checkBlocks at h
    cases hblk : checkBlock bs cur ls with
    | none => simp [hblk] at h
    | some rest =>
      simp only [hblk] at h
      have h1 := checkBlock_sound bs cur ls rest hblk
      have h2 := checkBlocks_sound b bs (cur + bs) rest h
      have hr : List.range' cur bs ++ List.range' (cur + bs) (b * bs) =
          List.range' cur ((b + 1) * bs) := by
        have hstep := List.range'_append (s := cur) (m := bs) (n := b * bs) (step := 1)
        simp only [one_mul] at hstep
        rw [hstep]
        congr 1
        ring
      rw [h1, h2, ← List.filter_append, hr]

private def twinsList : List ℕ :=
  [3, 5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197, 227, 239, 269, 281, 311,
   347, 419, 431, 461, 521, 569, 599, 617, 641, 659, 809, 821, 827, 857, 881, 1019, 1031, 1049,
   1061, 1091, 1151, 1229, 1277, 1289, 1301, 1319, 1427, 1451, 1481, 1487, 1607, 1619, 1667,
   1697, 1721, 1787, 1871, 1877, 1931, 1949, 1997, 2027, 2081, 2087, 2111, 2129, 2141, 2237,
   2267, 2309, 2339, 2381, 2549, 2591, 2657, 2687, 2711, 2729, 2789, 2801, 2969, 2999, 3119,
   3167, 3251, 3257, 3299, 3329, 3359, 3371, 3389, 3461, 3467, 3527, 3539, 3557, 3581, 3671,
   3767, 3821, 3851, 3917, 3929, 4001, 4019, 4049, 4091, 4127, 4157, 4217, 4229, 4241, 4259,
   4271, 4337, 4421, 4481, 4517, 4547, 4637, 4649, 4721, 4787, 4799, 4931, 4967, 5009, 5021,
   5099, 5231, 5279, 5417, 5441, 5477, 5501, 5519, 5639, 5651, 5657, 5741, 5849, 5867, 5879,
   6089, 6131, 6197, 6269, 6299, 6359, 6449]

private lemma checkBlocks_twinsList : checkBlocks 81 80 0 twinsList = true := by
  decide +kernel

private lemma twinsList_eq : twinsList = (List.range 6480).filter isTwinFast := by
  have h := checkBlocks_sound 81 80 0 twinsList checkBlocks_twinsList
  simpa [List.range_eq_range'] using h

private def countLe : ℕ → List ℕ → ℕ
  | _, [] => 0
  | x, h :: t => if h ≤ x then countLe x t + 1 else countLe x t

private lemma countLe_eq_filter_length (x : ℕ) (ls : List ℕ) :
    countLe x ls = (ls.filter (fun p => decide (p ≤ x))).length := by
  induction ls with
  | nil => rfl
  | cons h t ih =>
    simp only [countLe, List.filter_cons, decide_eq_true_eq]
    split_ifs <;> simp [ih]

private lemma countLe_le_length (x : ℕ) (ls : List ℕ) : countLe x ls ≤ ls.length := by
  rw [countLe_eq_filter_length]
  exact List.length_filter_le _ _

private lemma T_eq_countLe {x : ℕ} (hx : x < 6480) :
    T x = countLe x twinsList := by
  rw [countLe_eq_filter_length]
  have hnodup : (twinsList.filter (fun p => decide (p ≤ x))).Nodup := by
    rw [twinsList_eq]
    exact ((List.nodup_range).filter _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  unfold T
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, twinsList_eq, List.mem_range]
  constructor
  · rintro ⟨hpx, hprime⟩
    refine ⟨⟨by omega, (isTwinFast_iff (by omega)).mp hprime⟩, by omega⟩
  · rintro ⟨⟨hp6480, htwin⟩, hpx⟩
    exact ⟨by omega, (isTwinFast_iff hp6480).mpr htwin⟩

private def isSingleton (n : ℕ) : Bool :=
  n == 5 || n == 9 || n == 25 || n == 77 || n == 104

private def goodK (n k : ℕ) : Bool :=
  decide (1 ≤ k) && decide (k ≤ n) && decide (k * n < 6480) &&
    isTwinFast (countLe (k * n) twinsList)

private def checkWitnesses : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (k1, k2) :: rest =>
    goodK n k1 &&
    (isSingleton n || (decide (k1 < k2) && goodK n k2)) &&
    checkWitnesses (n + 1) rest

private def witnesses : List (ℕ × ℕ) :=
  [(3, 4), (3, 3), (2, 5), (2, 5), (2, 4), (4, 4), (3, 4), (1, 3), (1, 3), (1, 3),
   (1, 10), (1, 2), (1, 2), (2, 15), (2, 8), (2, 13), (2, 7), (7, 12), (11, 12), (6, 11),
   (6, 10), (10, 10), (10, 25), (9, 24), (5, 9), (1, 5), (1, 8), (1, 8), (1, 8), (1, 8),
   (1, 19), (1, 4), (1, 4), (1, 4), (1, 7), (1, 30), (1, 6), (6, 16), (6, 28), (6, 15),
   (6, 27), (26, 27), (3, 14), (3, 14), (3, 5), (3, 5), (5, 13), (5, 23), (5, 23), (5, 22),
   (12, 22), (21, 22), (21, 42), (21, 34), (20, 21), (11, 20), (4, 20), (4, 19), (4, 19),
   (4, 19), (4, 18), (4, 10), (4, 18), (4, 18), (17, 18), (2, 17), (2, 17), (2, 17), (2, 9),
   (2, 9), (2, 16), (16, 52), (16, 31), (15, 15), (15, 30), (15, 30), (3, 15), (3, 8),
   (3, 8), (3, 14), (3, 14), (3, 14), (3, 14), (3, 14), (3, 22), (3, 13), (13, 26), (13, 26),
   (7, 13), (7, 13), (7, 13), (25, 41), (12, 67), (12, 20), (12, 24), (12, 24), (12, 39),
   (12, 63), (12, 19), (23, 38), (62, 62)]

private lemma checkWitnesses_ok : checkWitnesses 4 witnesses = true := by
  decide +kernel

private lemma witnesses_length : witnesses.length = 101 := by
  decide +kernel

private lemma twinsList_length : twinsList.length = 150 := by
  decide +kernel

private lemma goodK_mem {n k : ℕ} (h : goodK n k = true) :
    k ∈ (Finset.Icc 1 n).filter (fun k => (T (k * n)).Prime ∧ (T (k * n) + 2).Prime) := by
  simp only [goodK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk1, hkn⟩, hknlt⟩, htwin⟩ := h
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ?_⟩
  rw [T_eq_countLe hknlt]
  have hle : countLe (k * n) twinsList < 6480 := by
    have := countLe_le_length (k * n) twinsList
    rw [twinsList_length] at this
    omega
  exact (isTwinFast_iff hle).mpr htwin

private lemma isSingleton_mem {n : ℕ} (h : isSingleton n = true) :
    n ∈ ({5, 9, 25, 77, 104} : Finset ℕ) := by
  simp only [isSingleton, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide

private lemma checkWitnesses_sound :
    ∀ (m : ℕ) (ws : List (ℕ × ℕ)),
      checkWitnesses m ws = true →
      ∀ n : ℕ, m ≤ n → n < m + ws.length →
        ∃ k1 k2, goodK n k1 = true ∧ (isSingleton n = true ∨ (k1 < k2 ∧ goodK n k2 = true))
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | m, (k1, k2) :: rest, h, n, h1, h2 => by
    simp only [checkWitnesses, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hg1, hrest2⟩, htail⟩ := h
    by_cases hnm : n = m
    · subst hnm
      exact ⟨k1, k2, hg1, hrest2⟩
    · simp only [List.length_cons] at h2
      exact checkWitnesses_sound (m + 1) rest htail n (by omega) (by omega)

end OMA.R_oeis_a237839_R1_Proof

theorem OMA.solution : OMA.R_oeis_a237839_R1.H1 := by
  intro n hn3 hn104
  have hlen : OMA.R_oeis_a237839_R1_Proof.witnesses.length = 101 :=
    OMA.R_oeis_a237839_R1_Proof.witnesses_length
  obtain ⟨k1, k2, hg1, hcase⟩ :=
    OMA.R_oeis_a237839_R1_Proof.checkWitnesses_sound 4 _
      OMA.R_oeis_a237839_R1_Proof.checkWitnesses_ok n (by omega) (by omega)
  have hk1 := OMA.R_oeis_a237839_R1_Proof.goodK_mem hg1
  constructor
  · exact Finset.card_pos.mpr ⟨k1, hk1⟩
  · intro ha1
    rcases hcase with hsing | ⟨hlt, hg2⟩
    · exact OMA.R_oeis_a237839_R1_Proof.isSingleton_mem hsing
    · have hk2 := OMA.R_oeis_a237839_R1_Proof.goodK_mem hg2
      have hsub : ({k1, k2} : Finset ℕ) ⊆
          (Finset.Icc 1 n).filter (fun k =>
            (OMA.S_oeis_a237839.T (k * n)).Prime ∧ (OMA.S_oeis_a237839.T (k * n) + 2).Prime) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hk1
        · exact hk2
      have hcard : ({k1, k2} : Finset ℕ).card ≤ OMA.S_oeis_a237839.a n := Finset.card_le_card hsub
      rw [Finset.card_pair (Nat.ne_of_lt hlt)] at hcard
      omega
