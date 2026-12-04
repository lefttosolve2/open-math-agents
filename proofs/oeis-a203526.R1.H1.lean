import OMAReductions.R_oeis_a203526_R1

-- Step oeis-a203526.R1.H1: hypothesis H1 of reduction oeis-a203526.R1
-- Credit: @walterreade

open OMA.S_oeis_a203526

namespace OeisA203526H1

private def primes51 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

private def isPrime233 (n : ℕ) : Bool :=
  2 ≤ n && [2, 3, 5, 7, 11, 13].all (fun d => n ≤ d || n % d != 0)

private lemma smallPrimes_cover : ∀ q < 17, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by decide +kernel

private lemma isPrime233_iff (n : ℕ) (hn : n ≤ 233) : n.Prime ↔ isPrime233 n = true := by
  constructor
  · intro hp
    simp only [isPrime233, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hle : n ≤ d
    · left; exact hle
    · right; intro hmod
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
      · simp at hd
      · omega
  · intro h
    simp only [isPrime233, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with ⟨h2, hall⟩
    by_contra hnp
    have hq_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hq_lt : n.minFac < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hnp (heq ▸ hq_prime))
    have hq_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hq_lt17 : n.minFac < 17 := by nlinarith
    rcases hall n.minFac (smallPrimes_cover _ hq_lt17 hq_prime) with hle | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hq_dvd)

private def countP : ℕ → ℕ
  | 0 => 0
  | n + 1 => countP n + if isPrime233 n then 1 else 0

private lemma countP_eq (n : ℕ) (hn : n ≤ 234) : Nat.count Nat.Prime n = countP n := by
  induction n with
  | zero => simp [countP]
  | succ k ih =>
    rw [Nat.count_succ, countP, ih (by omega)]
    have hiff := isPrime233_iff k (by omega)
    by_cases hp : k.Prime
    · simp [hp, hiff.mp hp]
    · have hf : isPrime233 k = false := Bool.eq_false_iff.mpr (fun ht => hp (hiff.mpr ht))
      simp [hp, hf]

private def checkSeq : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, m, c, p :: ps =>
    if m == p then isPrime233 m && checkSeq fuel (m + 1) (c + 1) ps
    else !isPrime233 m && checkSeq fuel (m + 1) c (p :: ps)

private lemma checkSeq_sound (fuel m c : ℕ) (ps : List ℕ)
    (hcheck : checkSeq fuel m c ps = true) (hm : countP m = c) :
    ∀ k < ps.length,
      let p := ps.getD k 0
      p < m + fuel ∧ isPrime233 p = true ∧ countP p = c + k := by
  induction fuel generalizing m c ps with
  | zero =>
    cases ps with
    | nil => intro k hk; simp at hk
    | cons _ _ => simp [checkSeq] at hcheck
  | succ fuel ih =>
    cases ps with
    | nil => intro k hk; simp at hk
    | cons p ps =>
      simp only [checkSeq] at hcheck
      by_cases hmp : m = p
      · subst hmp
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
        rcases hcheck with ⟨hp, hrest⟩
        have hm' : countP (m + 1) = c + 1 := by simp [countP, hm, hp]
        intro k hk
        cases k with
        | zero =>
          simp only [List.getD_cons_zero, Nat.add_zero]
          exact ⟨by omega, hp, hm⟩
        | succ k' =>
          simp only [List.getD_cons_succ]
          have h := ih (m + 1) (c + 1) ps hrest hm' k' (by simpa using Nat.lt_of_succ_lt_succ hk)
          exact ⟨by omega, h.2.1, by omega⟩
      · have hbeq : (m == p) = false := beq_false_of_ne hmp
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
        rcases hcheck with ⟨hnp, hrest⟩
        have hm' : countP (m + 1) = c := by simp [countP, hm, hnp]
        intro k hk
        have h := ih (m + 1) c (p :: ps) hrest hm' k hk
        exact ⟨by omega, h.2.1, h.2.2⟩

private lemma checkSeq_primes51 : checkSeq 234 0 0 primes51 = true := by decide +kernel

private lemma f_eq (k : ℕ) (hk : k ≤ 50) : f k = primes51.getD k 0 := by
  unfold f
  have hlen : primes51.length = 51 := by decide
  have h := checkSeq_sound 234 0 0 primes51 checkSeq_primes51 rfl k (by omega)
  rcases h with ⟨hlt, hisp, hcnt⟩
  have hprime : (primes51.getD k 0).Prime := (isPrime233_iff _ (by omega)).mpr hisp
  have hcount : Nat.count Nat.Prime (primes51.getD k 0) = k := by
    rw [countP_eq _ (by omega), hcnt, Nat.zero_add]
  calc Nat.nth Nat.Prime k = Nat.nth Nat.Prime (Nat.count Nat.Prime (primes51.getD k 0)) := by rw [hcount]
    _ = primes51.getD k 0 := Nat.nth_count hprime

private def vpAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, p, x => if x % p == 0 then 1 + vpAux fuel p (x / p) else 0

private lemma vpAux_eq (p : ℕ) (hp : p.Prime) :
    ∀ fuel x : ℕ, 0 < x → x ≤ fuel → x.factorization p = vpAux fuel p x := by
  intro fuel
  induction fuel with
  | zero => intro x hx hle; omega
  | succ fuel ih =>
    intro x hx hle
    unfold vpAux
    by_cases hdvd : p ∣ x
    · have hmod : (x % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
      simp only [hmod, ↓reduceIte]
      have hdiv_pos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx hdvd) hp.pos
      have hdiv_lt : x / p < x := Nat.div_lt_self hx hp.one_lt
      have hx_eq : x = p * (x / p) := (Nat.mul_div_cancel' hdvd).symm
      have hfac : x.factorization p = 1 + (x / p).factorization p := by
        conv_lhs => rw [hx_eq]
        rw [Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply, hp.factorization_self]
      rw [hfac, ih (x / p) hdiv_pos (by omega)]
    · have hmod : (x % p == 0) = false := beq_false_of_ne (fun hm => hdvd (Nat.dvd_of_mod_eq_zero hm))
      simp only [hmod, Bool.false_eq_true, ↓reduceIte]
      exact Nat.factorization_eq_zero_of_not_dvd hdvd

private def vpFact (p i : ℕ) : ℕ :=
  ((List.range i).map (fun j => vpAux 50 p (j + 1))).sum

private lemma vp_factorial (p i : ℕ) (hp : p.Prime) (hi : i ≤ 50) :
    (Nat.factorial i).factorization p = vpFact p i := by
  unfold vpFact
  induction i with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.add_apply, ih (by omega), vpAux_eq p hp 50 (m + 1) (by omega) (by omega),
      List.range_succ, List.map_append, List.sum_append]
    simp [add_comm]

private def vdFast (p n : ℕ) : ℕ :=
  ((List.range n).map (fun i => vpFact p i)).sum

private def vvFast (p n : ℕ) : ℕ :=
  ((List.range n).map (fun k0 =>
    let k := k0 + 1
    ((List.range (k - 1)).map (fun j0 =>
      let j := j0 + 1
      vpAux 500 p (primes51.getD k 0 + primes51.getD j 0))).sum)).sum

private lemma list_sum_range (n : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, g i) = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private lemma vd_eq (p n : ℕ) (hp : p.Prime) (hn : n ≤ 50) :
    (d n).factorization p = vdFast p n := by
  unfold d vdFast
  rw [Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero i), Finsupp.finset_sum_apply]
  rw [list_sum_range]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact vp_factorial p i hp (by omega)

private lemma f_pos (k : ℕ) (hk : k ≤ 50) : 0 < primes51.getD k 0 ∧ primes51.getD k 0 ≤ 233 := by
  have h : (List.range 51).all (fun k => 0 < primes51.getD k 0 && primes51.getD k 0 ≤ 233) = true := by decide +kernel
  have hk' := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk'
  exact hk'

private lemma v_ne_zero (n : ℕ) (hn : n ≤ 50) : v n ≠ 0 := by
  unfold v
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  rw [Finset.mem_Icc] at hk
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [Finset.mem_Ico] at hj
  rw [f_eq k (by omega), f_eq j (by omega)]
  have h1 := (f_pos k (by omega)).1
  omega

private lemma d_ne_zero (n : ℕ) : d n ≠ 0 := by
  unfold d
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.factorial_ne_zero i)

private lemma vv_eq (p n : ℕ) (hp : p.Prime) (hn : n ≤ 50) :
    (v n).factorization p = vvFast p n := by
  unfold v vvFast
  rw [Nat.factorization_prod]
  · rw [Finsupp.finset_sum_apply]
    have hIcc : Finset.Icc 1 n = (Finset.range n).image (fun k0 => k0 + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega), list_sum_range]
    congr 1
    apply List.map_congr_left
    intro k0 hk0
    rw [List.mem_range] at hk0
    rw [Nat.factorization_prod]
    · rw [Finsupp.finset_sum_apply]
      have hIco : Finset.Ico 1 (k0 + 1) = (Finset.range k0).image (fun j0 => j0 + 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩; omega
      rw [hIco, Finset.sum_image (fun a _ b _ h => by omega), list_sum_range]
      simp only [Nat.add_sub_cancel]
      congr 1
      apply List.map_congr_left
      intro j0 hj0
      rw [List.mem_range] at hj0
      rw [f_eq (k0 + 1) (by omega), f_eq (j0 + 1) (by omega)]
      have h1 := f_pos (k0 + 1) (by omega)
      have h2 := f_pos (j0 + 1) (by omega)
      exact vpAux_eq p hp 500 _ (by omega) (by omega)
    · intro j hj
      rw [Finset.mem_Ico] at hj
      rw [f_eq (k0 + 1) (by omega), f_eq j (by omega)]
      have h1 := (f_pos (k0 + 1) (by omega)).1
      omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [f_eq k (by omega), f_eq j (by omega)]
    have h1 := (f_pos k (by omega)).1
    omega

private def primesLt50 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma primesLt50_cover : ∀ p < 50, p.Prime → p ∈ primesLt50 := by decide +kernel

private def checkAll : Bool :=
  (List.range 50).all (fun i =>
    let n := i + 1
    primesLt50.all (fun p => vdFast p n ≤ vvFast p n))

private lemma checkAll_ok : checkAll = true := by decide +kernel

end OeisA203526H1

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n h1 h50
  rw [← Nat.factorization_le_iff_dvd (OeisA203526H1.d_ne_zero n) (OeisA203526H1.v_ne_zero n h50)]
  intro p
  by_cases hp : p.Prime
  · by_cases hlt : p < 50
    · rw [OeisA203526H1.vd_eq p n hp h50, OeisA203526H1.vv_eq p n hp h50]
      have hall := OeisA203526H1.checkAll_ok
      unfold OeisA203526H1.checkAll at hall
      rw [List.all_eq_true] at hall
      have hn := hall (n - 1) (List.mem_range.mpr (by omega))
      dsimp only at hn
      have hneq : n - 1 + 1 = n := by omega
      rw [hneq, List.all_eq_true] at hn
      exact of_decide_eq_true (hn p (OeisA203526H1.primesLt50_cover p hlt hp))
    · have hzero : (d n).factorization p = 0 := by
        unfold d
        rw [Nat.factorization_prod (fun i _ => Nat.factorial_ne_zero i), Finsupp.finset_sum_apply]
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        have := (hp.dvd_factorial).mp hdvd
        omega
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
