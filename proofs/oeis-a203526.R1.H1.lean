import OMAReductions.R_oeis_a203526_R1

private def ps0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
private def ps1 : List ℕ := [53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private def ps2 : List ℕ := [101, 103, 107, 109, 113, 127, 131, 137, 139, 149]
private def ps3 : List ℕ := [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
private def ps4 : List ℕ := [211, 223, 227, 229, 233]

private def primes51 : List ℕ := ps0 ++ (ps1 ++ (ps2 ++ (ps3 ++ ps4)))

private def p51 (j : ℕ) : ℕ := primes51.getD j 0

private def smallPrimes : List ℕ := ps0

private def hasDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d == 0 then true
    else hasDivFrom n fuel (d + 1)

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && !(hasDivFrom n 17 2)

private lemma hasDivFrom_true {n fuel d : ℕ} (h : hasDivFrom n fuel d = true) :
    ∃ k, d ≤ k ∧ k * k ≤ n ∧ n % k = 0 := by
  induction fuel generalizing d with
  | zero => simp [hasDivFrom] at h
  | succ fuel ih =>
    unfold hasDivFrom at h
    split_ifs at h with h1 h2
    · exact ⟨d, le_rfl, Nat.not_lt.mp h1, beq_iff_eq.mp h2⟩
    · obtain ⟨k, hk1, hk2, hk3⟩ := ih h
      exact ⟨k, by omega, hk2, hk3⟩

private lemma hasDivFrom_false {n fuel d : ℕ} (h : hasDivFrom n fuel d = false)
    (hbd : n < (d + fuel) * (d + fuel)) :
    ∀ k, d ≤ k → k * k ≤ n → n % k ≠ 0 := by
  induction fuel generalizing d with
  | zero =>
    intro k hk1 hk2
    have : (d + 0) * (d + 0) ≤ k * k := Nat.mul_le_mul hk1 hk1
    omega
  | succ fuel ih =>
    unfold hasDivFrom at h
    split_ifs at h with h1 h2
    · intro k hk1 hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · intro k hk1 hk2
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hkgt
      · simp only [beq_iff_eq] at h2
        exact h2
      · refine ih h ?_ k hkgt hk2
        rwa [show d + 1 + fuel = d + (fuel + 1) by omega]

private lemma isPrimeB_iff {n : ℕ} (hn : n < 361) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with ⟨hn2, hdf⟩
    rw [Nat.prime_def_lt']
    refine ⟨hn2, fun m hm2 hmlt hdvd => ?_⟩
    have hbd : n < (2 + 17) * (2 + 17) := by omega
    have hno := hasDivFrom_false hdf hbd
    obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      rcases lt_trichotomy q 1 with h0 | rfl | hgt
      · have : q = 0 := by omega
        subst this; simp at hq; omega
      · simp at hq; omega
      · exact hgt
    by_cases hmq : m ≤ q
    · have hmm : m * m ≤ n := by
        calc m * m ≤ m * q := Nat.mul_le_mul_left m hmq
        _ = n := hq.symm
      exact hno m hm2 hmm (Nat.mod_eq_zero_of_dvd ⟨q, hq⟩)
    · have hqm : q ≤ m := by omega
      have hqq : q * q ≤ n := by
        calc q * q ≤ m * q := Nat.mul_le_mul_right q hqm
        _ = n := hq.symm
      exact hno q hq2 hqq (Nat.mod_eq_zero_of_dvd ⟨m, by rw [hq, mul_comm]⟩)
  · intro hp
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨hp.two_le, ?_⟩
    by_contra htrue
    simp only [Bool.not_eq_false] at htrue
    obtain ⟨k, hk2, hkk, hmod⟩ := hasDivFrom_true htrue
    have hdvd : k ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have hkn : k < n := by nlinarith
    rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl <;> omega

private def countChunk : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | fuel + 1, k, [] => !(isPrimeB k) && countChunk fuel (k + 1) []
  | fuel + 1, k, p :: ps =>
    if k == p then isPrimeB k && countChunk fuel (k + 1) ps
    else !(isPrimeB k) && countChunk fuel (k + 1) (p :: ps)

private lemma countChunk_spec : ∀ fuel k c (ps : List ℕ),
    k + fuel ≤ 361 →
    countChunk fuel k ps = true →
    c = Nat.count Nat.Prime k →
    c + ps.length = Nat.count Nat.Prime (k + fuel) ∧
      ∀ j, j < ps.length →
        (ps.getD j 0).Prime ∧ Nat.count Nat.Prime (ps.getD j 0) = c + j := by
  intro fuel
  induction fuel with
  | zero =>
    intro k c ps _ h hc
    cases ps with
    | nil => simp [hc]
    | cons _ _ => simp [countChunk] at h
  | succ fuel ih =>
    intro k c ps hbd h hc
    have hk361 : k < 361 := by omega
    cases ps with
    | nil =>
      simp only [countChunk, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hnp : ¬ Nat.Prime k := fun hp => by
        have := (isPrimeB_iff hk361).mpr hp
        rw [h.1] at this
        exact Bool.false_ne_true this
      have hc' : c = Nat.count Nat.Prime (k + 1) := by
        rw [Nat.count_succ, if_neg hnp, add_zero]
        exact hc
      obtain ⟨hend, hmem⟩ := ih (k + 1) c [] (by omega) h.2 hc'
      refine ⟨?_, fun j hj => by simp at hj⟩
      rw [show k + (fuel + 1) = (k + 1) + fuel by omega]
      exact hend
    | cons p ps' =>
      unfold countChunk at h
      split_ifs at h with heq
      · have hk : k = p := beq_iff_eq.mp heq
        subst hk
        simp only [Bool.and_eq_true] at h
        have hp : Nat.Prime k := (isPrimeB_iff hk361).mp h.1
        have hc' : c + 1 = Nat.count Nat.Prime (k + 1) := by
          rw [Nat.count_succ, if_pos hp, hc]
        obtain ⟨hend, hmem⟩ := ih (k + 1) (c + 1) ps' (by omega) h.2 hc'
        refine ⟨?_, ?_⟩
        · simp only [List.length_cons]
          rw [show k + (fuel + 1) = (k + 1) + fuel by omega]
          rw [← hend]
          omega
        · intro j hj
          cases j with
          | zero => simp [List.getD, hp, hc]
          | succ j' =>
            simp only [List.length_cons] at hj
            have hrec := hmem j' (by omega)
            rw [show c + 1 + j' = c + (j' + 1) by omega] at hrec
            simpa [List.getD] using hrec
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        have hnp : ¬ Nat.Prime k := fun hp => by
          have := (isPrimeB_iff hk361).mpr hp
          rw [h.1] at this
          exact Bool.false_ne_true this
        have hc' : c = Nat.count Nat.Prime (k + 1) := by
          rw [Nat.count_succ, if_neg hnp, add_zero]
          exact hc
        obtain ⟨hend, hmem⟩ := ih (k + 1) c (p :: ps') (by omega) h.2 hc'
        refine ⟨?_, hmem⟩
        rwa [show k + (fuel + 1) = (k + 1) + fuel by omega]

private lemma chunk0_ok : countChunk 50 0 ps0 = true := by rfl
private lemma chunk1_ok : countChunk 50 50 ps1 = true := by rfl
private lemma chunk2_ok : countChunk 50 100 ps2 = true := by rfl
private lemma chunk3_ok : countChunk 50 150 ps3 = true := by rfl
private lemma chunk4_ok : countChunk 35 200 ps4 = true := by rfl

private lemma list_getD_append_right {α : Type*} (l1 l2 : List α) (d : α) (j : ℕ)
    (hj : l1.length ≤ j) : (l1 ++ l2).getD j d = l2.getD (j - l1.length) d := by
  induction l1 generalizing j with
  | nil => simp
  | cons a t ih =>
    cases j with
    | zero => simp at hj
    | succ j' =>
      simp only [List.length_cons, List.cons_append, List.getD_cons_succ] at hj ⊢
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih j' (by omega)

private lemma list_getD_append_left {α : Type*} (l1 l2 : List α) (d : α) (j : ℕ)
    (hj : j < l1.length) : (l1 ++ l2).getD j d = l1.getD j d := by
  induction l1 generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => simp [List.getD]
    | succ j' =>
      simp only [List.length_cons, List.cons_append, List.getD_cons_succ] at hj ⊢
      exact ih j' (by omega)

private lemma p51_prime_and_nth (j : ℕ) (hj : j < 51) :
    (p51 j).Prime ∧ Nat.nth Nat.Prime j = p51 j := by
  have h0 := countChunk_spec 50 0 0 ps0 (by omega) chunk0_ok (by simp [Nat.count_zero])
  have hl0 : ps0.length = 15 := rfl
  have hc50 : 15 = Nat.count Nat.Prime 50 := by simpa [hl0] using h0.1
  have h1 := countChunk_spec 50 50 15 ps1 (by omega) chunk1_ok hc50
  have hl1 : ps1.length = 10 := rfl
  have hc100 : 25 = Nat.count Nat.Prime 100 := by simpa [hl1] using h1.1
  have h2 := countChunk_spec 50 100 25 ps2 (by omega) chunk2_ok hc100
  have hl2 : ps2.length = 10 := rfl
  have hc150 : 35 = Nat.count Nat.Prime 150 := by simpa [hl2] using h2.1
  have h3 := countChunk_spec 50 150 35 ps3 (by omega) chunk3_ok hc150
  have hl3 : ps3.length = 11 := rfl
  have hc200 : 46 = Nat.count Nat.Prime 200 := by simpa [hl3] using h3.1
  have h4 := countChunk_spec 35 200 46 ps4 (by omega) chunk4_ok hc200
  have hl4 : ps4.length = 5 := rfl
  have hp_cnt : (p51 j).Prime ∧ Nat.count Nat.Prime (p51 j) = j := by
    unfold p51 primes51
    by_cases hj0 : j < 15
    · rw [list_getD_append_left ps0 (ps1 ++ (ps2 ++ (ps3 ++ ps4))) 0 j (by omega)]
      simpa using h0.2 j (by omega)
    · rw [list_getD_append_right ps0 (ps1 ++ (ps2 ++ (ps3 ++ ps4))) 0 j (by omega), hl0]
      by_cases hj1 : j - 15 < 10
      · rw [list_getD_append_left ps1 (ps2 ++ (ps3 ++ ps4)) 0 (j - 15) (by omega)]
        have := h1.2 (j - 15) (by omega)
        rwa [show 15 + (j - 15) = j by omega] at this
      · rw [list_getD_append_right ps1 (ps2 ++ (ps3 ++ ps4)) 0 (j - 15) (by omega), hl1]
        by_cases hj2 : j - 15 - 10 < 10
        · rw [list_getD_append_left ps2 (ps3 ++ ps4) 0 (j - 15 - 10) (by omega)]
          have := h2.2 (j - 15 - 10) (by omega)
          rwa [show 25 + (j - 15 - 10) = j by omega] at this
        · rw [list_getD_append_right ps2 (ps3 ++ ps4) 0 (j - 15 - 10) (by omega), hl2]
          by_cases hj3 : j - 15 - 10 - 10 < 11
          · rw [list_getD_append_left ps3 ps4 0 (j - 15 - 10 - 10) (by omega)]
            have := h3.2 (j - 15 - 10 - 10) (by omega)
            rwa [show 35 + (j - 15 - 10 - 10) = j by omega] at this
          · rw [list_getD_append_right ps3 ps4 0 (j - 15 - 10 - 10) (by omega), hl3]
            have := h4.2 (j - 15 - 10 - 10 - 11) (by omega)
            rwa [show 46 + (j - 15 - 10 - 10 - 11) = j by omega] at this
  refine ⟨hp_cnt.1, ?_⟩
  have hnth := Nat.nth_count hp_cnt.1
  rwa [hp_cnt.2] at hnth

private def vpAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, p, x =>
    if 1 < p && x != 0 && x % p == 0 then 1 + vpAux fuel p (x / p) else 0

private def vp (p x : ℕ) : ℕ := vpAux x p x

private lemma vpAux_eq_factorization {p : ℕ} (hp : p.Prime) :
    ∀ fuel x, x ≤ fuel → vpAux fuel p x = x.factorization p := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [vpAux]
  | succ fuel ih =>
    intro x hx
    unfold vpAux
    have hp1 : 1 < p := hp.one_lt
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · by_cases hdvd : p ∣ x
      · have hmod : x % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hcond : (1 < p && x != 0 && x % p == 0) = true := by
          simp [hp1, hx0, hmod]
        rw [if_pos hcond]
        have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
        have hdivlt : x / p < x := Nat.div_lt_self hxpos hp1
        have hdivle : x / p ≤ fuel := by omega
        rw [ih (x / p) hdivle]
        have hdivne : x / p ≠ 0 := by
          intro h0
          have := Nat.div_pos (Nat.le_of_dvd hxpos hdvd) hp.pos
          omega
        have hmul : p * (x / p) = x := Nat.mul_div_cancel' hdvd
        conv_rhs => rw [← hmul]
        rw [Nat.factorization_mul hp.ne_zero hdivne]
        simp [hp.factorization_self]
      · have hmod : x % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
        have hcond : ¬ ((1 < p && x != 0 && x % p == 0) = true) := by
          simp [hmod]
        rw [if_neg hcond, Nat.factorization_eq_zero_of_not_dvd hdvd]

private lemma vp_eq_factorization {p : ℕ} (hp : p.Prime) (x : ℕ) :
    vp p x = x.factorization p :=
  vpAux_eq_factorization hp x x le_rfl

private def sumUpTo (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumUpTo g n + g n

private lemma sumUpTo_eq_sum_range (g : ℕ → ℕ) (n : ℕ) :
    sumUpTo g n = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => simp [sumUpTo, ih, Finset.sum_range_succ]

private def vStep (p k : ℕ) : ℕ :=
  if 1 ≤ k then sumUpTo (fun j => if 1 ≤ j then vp p (p51 k + p51 j) else 0) k else 0

private def dStep (p i : ℕ) : ℕ :=
  sumUpTo (fun m => vp p (m + 1)) i

private def checkInc (p : ℕ) : ℕ → ℕ × ℕ × Bool
  | 0 => (vStep p 0, 0, true)
  | n + 1 =>
    let res := checkInc p n
    let vs' := res.1 + vStep p (n + 1)
    let ds' := res.2.1 + dStep p n
    (vs', ds', res.2.2 && (ds' ≤ vs'))

private lemma checkInc_mono {p a b : ℕ} (hab : a ≤ b) (hb : (checkInc p b).2.2 = true) :
    (checkInc p a).2.2 = true := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact hb
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact hb
    · simp only [checkInc, Bool.and_eq_true] at hb
      exact ih (by omega) hb.1

private lemma checkInc_fst_eq (p n : ℕ) :
    (checkInc p n).1 = sumUpTo (vStep p) (n + 1) := by
  induction n with
  | zero => simp [checkInc, sumUpTo]
  | succ n ih => simp [checkInc, sumUpTo, ih]

private lemma checkInc_snd_eq (p n : ℕ) :
    (checkInc p n).2.1 = sumUpTo (dStep p) n := by
  induction n with
  | zero => simp [checkInc, sumUpTo]
  | succ n ih => simp [checkInc, sumUpTo, ih]

private lemma all_smallPrimes_ok :
    smallPrimes.all (fun p => (checkInc p 50).2.2) = true := by
  rfl

private lemma smallPrimes_mem_iff (p : ℕ) (hp : p.Prime) (hp50 : p < 50) :
    p ∈ smallPrimes := by
  have h : isPrimeB p = true := (isPrimeB_iff (by omega)).mpr hp
  have hall : (List.range 50).all (fun k => !isPrimeB k || smallPrimes.contains k) = true := by rfl
  have hk := (List.all_eq_true.mp hall) p (List.mem_range.mpr hp50)
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hk
  rcases hk with hfalse | hmem
  · rw [h] at hfalse; cases hfalse
  · exact hmem

private lemma v_ne_zero (n : ℕ) : OMA.S_oeis_a203526.v n ≠ 0 := by
  unfold OMA.S_oeis_a203526.v OMA.S_oeis_a203526.f
  rw [Finset.prod_ne_zero_iff]
  intro k _
  rw [Finset.prod_ne_zero_iff]
  intro j _
  have hk := (Nat.prime_nth_prime k).pos
  have hj := (Nat.prime_nth_prime j).pos
  omega

private lemma d_ne_zero (n : ℕ) : OMA.S_oeis_a203526.d n ≠ 0 := by
  unfold OMA.S_oeis_a203526.d
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact Nat.factorial_ne_zero i

private lemma fac_fact {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (Nat.factorial i).factorization p = dStep p i := by
  unfold dStep
  rw [sumUpTo_eq_sum_range]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero i) (Nat.factorial_ne_zero i),
      Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_range_succ, add_comm, vp_eq_factorization hp]

private lemma d_factorization_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (OMA.S_oeis_a203526.d n).factorization p = sumUpTo (dStep p) n := by
  unfold OMA.S_oeis_a203526.d
  rw [Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero i),
    Finset.sum_apply', sumUpTo_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact fac_fact hp i

private lemma v_factorization_eq {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≤ 50) :
    (OMA.S_oeis_a203526.v n).factorization p = sumUpTo (vStep p) (n + 1) := by
  unfold OMA.S_oeis_a203526.v
  rw [Nat.factorization_prod (fun k _ => by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      unfold OMA.S_oeis_a203526.f
      have hk := (Nat.prime_nth_prime k).pos
      have hj := (Nat.prime_nth_prime j).pos
      omega),
    Finset.sum_apply', sumUpTo_eq_sum_range]
  have hIcc : Finset.Icc 1 n = (Finset.range (n + 1)).filter (fun k => 1 ≤ k) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hIcc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk50 : k ≤ 50 := by
    have := Finset.mem_range.mp hk
    omega
  unfold vStep
  split_ifs with hk1
  · rw [Nat.factorization_prod (fun j _ => by
        unfold OMA.S_oeis_a203526.f
        have hk' := (Nat.prime_nth_prime k).pos
        have hj' := (Nat.prime_nth_prime j).pos
        omega),
      Finset.sum_apply', sumUpTo_eq_sum_range]
    have hIco : Finset.Ico 1 k = (Finset.range k).filter (fun j => 1 ≤ j) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hIco, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj50 : j ≤ 50 := by
      have := Finset.mem_range.mp hj
      omega
    split_ifs with hj1
    · have hfk := (p51_prime_and_nth k (by omega)).2
      have hfj := (p51_prime_and_nth j (by omega)).2
      change (OMA.S_oeis_a203526.f k + OMA.S_oeis_a203526.f j).factorization p = _
      unfold OMA.S_oeis_a203526.f
      rw [hfk, hfj, vp_eq_factorization hp]
    · rfl
  · rfl

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n hn1 hn50
  rw [← Nat.factorization_le_iff_dvd (d_ne_zero n) (v_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · by_cases hp50 : p < 50
    · have hmem : p ∈ smallPrimes := smallPrimes_mem_iff p hp hp50
      have h50 : (checkInc p 50).2.2 = true := (List.all_eq_true.mp all_smallPrimes_ok) p hmem
      have hn : (checkInc p n).2.2 = true := checkInc_mono hn50 h50
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp only [checkInc, Bool.and_eq_true, decide_eq_true_eq] at hn
      have hle : (checkInc p m).2.1 + dStep p m ≤ (checkInc p m).1 + vStep p (m + 1) := hn.2
      rw [checkInc_snd_eq, checkInc_fst_eq] at hle
      have hdeq : (OMA.S_oeis_a203526.d (m + 1)).factorization p = sumUpTo (dStep p) m + dStep p m := by
        rw [d_factorization_eq hp (m + 1), sumUpTo]
      have hveq : (OMA.S_oeis_a203526.v (m + 1)).factorization p = sumUpTo (vStep p) (m + 1) + vStep p (m + 1) := by
        rw [v_factorization_eq hp (m + 1) hn50, sumUpTo]
      rw [hdeq, hveq]
      exact hle
    · have hge : 50 ≤ p := by omega
      have hd0 : (OMA.S_oeis_a203526.d n).factorization p = 0 := by
        unfold OMA.S_oeis_a203526.d
        rw [Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero i), Finset.sum_apply']
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi50 : i < 50 := by
          have := Finset.mem_range.mp hi
          omega
        refine Nat.factorization_eq_zero_of_not_dvd ?_
        rw [hp.dvd_factorial]
        omega
      rw [hd0]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
