import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1

-- Credit: @ptc-prover-bot
/-!
Erdos1052 R2.H2.R11.H1.R1, step H1: for the odd core 3^13, a >= 24 and at most fourteen extra primes,
the unitary balance is impossible.

Proof idea.
* Core1594323Seed.residual (from the parent R11, @jakubkrcmar) forces F = {5,7,13,17,19,103,617,398581}
  into S and leaves P = S \ F with (2^a+1) * 2^15 * prod (q+1) = 2^(a+1) * 19683 * prod q, so |P| <= 6.
* A prime r of F is not in P and divides neither 2^(a+1) nor 19683, so r does not divide q+1 for q in P.
  Hence every q in P passes the cheap filter coarse (odd, prime to 3, q+1 prime to F, no small factor).
* The balance puts prod (q+1)/q in the window [U * 2^24/(2^24+1), U), U = 19683/16384, and at a full set
  forces 2^a = 32768 N / (39366 D - 32768 N). The branch and bound chk walks the smallest element
  upward, cuts a branch when even (1+1/m)^k cannot reach the window or the product already exceeds U,
  jumps straight to the window for the last element, and at each leaf checks that the exact equation
  has no power of two solution a >= 24. chk_sound proves the search correct; chk_all runs it for
  k <= 6 in the kernel (about 5700 nodes).
-/

namespace E15Core3Pow13

/-- Primes of the forced block for the core 3^13 (each is already used once). -/
def FP : List ℕ := [5, 7, 13, 17, 19, 103, 617, 398581]

/-- Small primes used to discard composite candidates. -/
def SM : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- A cheap necessary condition for a residual prime. -/
def coarse (q : ℕ) : Bool :=
  decide (5 ≤ q) && (q % 2 == 1) && (q % 3 != 0) &&
    FP.all (fun r => (q != r) && ((q + 1) % r != 0)) &&
    SM.all (fun r => (q % r != 0) || (q == r))

theorem coarse_five {q : ℕ} (h : coarse q = true) : 5 ≤ q := by
  simp only [coarse, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

/-- Lower end of the window: 19683 * 2^24 / (16384 * (2^24 + 1)). -/
def Ln : ℕ := 19683 * 2^24
def Ld : ℕ := 16384 * (2^24 + 1)

/-- At a leaf: no a >= 24 solves 2^a * (39366*D - 32768*N) = 32768*N. -/
def leafOk (N D : ℕ) : Bool :=
  !(decide (0 < 39366 * D - 32768 * N) && (32768 * N % (39366 * D - 32768 * N) == 0) &&
    (32768 * N / (39366 * D - 32768 * N) == 2 ^ (Nat.log 2 (32768 * N / (39366 * D - 32768 * N)))) &&
    decide (24 ≤ Nat.log 2 (32768 * N / (39366 * D - 32768 * N))))

/-- Branch and bound over the smallest remaining element m. -/
def chk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, k, N, D =>
    if 19683 * D ≤ 16384 * N then true else
    match k with
    | 0 => if Ln * D ≤ Ld * N then leafOk N D else true
    | k + 1 =>
      let m' := if k = 0 then max m (16384 * N / (19683 * D - 16384 * N) + 1) else m
      if N * (m' + 1) ^ (k + 1) * Ld < Ln * D * m' ^ (k + 1) then true
      else (if coarse m' then chk fuel (m' + 1) k (N * (m' + 1)) (D * m') else true) &&
        chk fuel (m' + 1) (k + 1) N D

/-- The exact balance for the stripped residual. -/
def Bal (a N D : ℕ) : Prop := 24 ≤ a ∧ (2^a + 1) * 32768 * N = 2^(a+1) * 19683 * D

theorem bal_upper {a N D : ℕ} (h : Bal a N D) (hN : 0 < N) : 16384 * N < 19683 * D := by
  obtain ⟨_, E⟩ := h
  by_contra hc
  have hc' : 39366 * D ≤ 32768 * N := by omega
  have h1 : 2^a * (39366 * D) ≤ 2^a * (32768 * N) := Nat.mul_le_mul_left _ hc'
  have h2 : (2^a + 1) * 32768 * N = 2^a * (32768 * N) + 32768 * N := by ring
  have h3 : 2^(a+1) * 19683 * D = 2^a * (39366 * D) := by rw [pow_succ]; ring
  omega

theorem bal_lower {a N D : ℕ} (h : Bal a N D) : Ln * D ≤ Ld * N := by
  obtain ⟨ha, E⟩ := h
  have hY : 2^24 ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha
  have hx : 0 < 2^a := by positivity
  rw [pow_succ] at E
  -- 19683 * 2^a * D = 16384 * (2^a + 1) * N
  have E2 : 19683 * 2^a * D = 16384 * (2^a + 1) * N := by nlinarith
  unfold Ln Ld
  have key : (19683 * 2^24 * D) * 2^a ≤ (16384 * (2^24 + 1) * N) * 2^a := by
    calc (19683 * 2^24 * D) * 2^a = 2^24 * (19683 * 2^a * D) := by ring
      _ = 2^24 * (16384 * (2^a + 1) * N) := by rw [E2]
      _ = 16384 * N * (2^24 * 2^a + 2^24) := by ring
      _ ≤ 16384 * N * (2^24 * 2^a + 2^a) := by
          apply Nat.mul_le_mul_left; omega
      _ = (16384 * (2^24 + 1) * N) * 2^a := by ring
  exact Nat.le_of_mul_le_mul_right key hx

theorem leaf_false {a N D : ℕ} (h : Bal a N D) (hN : 0 < N) : leafOk N D = false := by
  obtain ⟨ha, E⟩ := h
  rw [pow_succ] at E
  have h1 : 2^a * (39366 * D) = 2^a * (32768 * N) + 32768 * N := by nlinarith
  have key : 2^a * (39366 * D - 32768 * N) = 32768 * N := by
    rw [Nat.mul_sub, h1, Nat.add_sub_cancel_left]
  have hd : 0 < 39366 * D - 32768 * N := by
    rcases Nat.eq_zero_or_pos (39366 * D - 32768 * N) with h0 | h0
    · rw [h0, mul_zero] at key; omega
    · exact h0
  have hmod : 32768 * N % (39366 * D - 32768 * N) = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.intro_left _ key)
  have hdiv : 32768 * N / (39366 * D - 32768 * N) = 2^a :=
    Nat.div_eq_of_eq_mul_left hd key.symm
  have hlog : Nat.log 2 (2^a) = a := Nat.log_pow (by norm_num) a
  simp only [leafOk, hdiv, hlog, hmod, hd, ha, decide_true, beq_self_eq_true, Bool.and_self,
    Bool.not_true]

theorem prod_succ_ge (P : Finset ℕ) : ∏ q ∈ P, q ≤ ∏ q ∈ P, (q + 1) :=
  Finset.prod_le_prod' (fun q _ => Nat.le_succ q)

theorem prod_crude (P : Finset ℕ) (m : ℕ) (hm : ∀ q ∈ P, m ≤ q) :
    (∏ q ∈ P, (q + 1)) * m ^ P.card ≤ (m + 1) ^ P.card * ∏ q ∈ P, q := by
  have h : ∏ q ∈ P, ((q + 1) * m) ≤ ∏ q ∈ P, ((m + 1) * q) := by
    apply Finset.prod_le_prod'
    intro q hq
    have := hm q hq
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h
  exact h

theorem chk_sound : ∀ fuel m k N D, chk fuel m k N D = true → 0 < N →
    ∀ P : Finset ℕ, P.card = k → (∀ q ∈ P, coarse q = true ∧ m ≤ q) →
    ∀ a, Bal a (N * ∏ q ∈ P, (q + 1)) (D * ∏ q ∈ P, q) → False := by
  intro fuel
  induction fuel with
  | zero => intro m k N D h; simp [chk] at h
  | succ fuel ih =>
    intro m k N D h hN P hk hP a hb
    have hPpos : 0 < ∏ q ∈ P, q :=
      Finset.prod_pos (fun q hq => by have := coarse_five (hP q hq).1; omega)
    have hNP : 0 < N * ∏ q ∈ P, (q + 1) :=
      Nat.mul_pos hN (Finset.prod_pos (fun q _ => Nat.succ_pos q))
    have hup := bal_upper hb hNP
    have hlo := bal_lower hb
    have hge := prod_succ_ge P
    by_cases hU : 19683 * D ≤ 16384 * N
    · -- the product is already too large
      have : 19683 * (D * ∏ q ∈ P, q) ≤ 16384 * (N * ∏ q ∈ P, (q + 1)) := by
        calc 19683 * (D * ∏ q ∈ P, q) = (19683 * D) * ∏ q ∈ P, q := by ring
          _ ≤ (16384 * N) * ∏ q ∈ P, q := Nat.mul_le_mul_right _ hU
          _ ≤ (16384 * N) * ∏ q ∈ P, (q + 1) := Nat.mul_le_mul_left _ hge
          _ = 16384 * (N * ∏ q ∈ P, (q + 1)) := by ring
      omega
    simp only [chk, hU, if_false] at h
    rcases k with _ | k
    · -- leaf
      rw [Finset.card_eq_zero] at hk
      subst hk
      simp only [Finset.prod_empty, mul_one] at hb hlo
      simp only [hlo, if_true] at h
      have hN' : 0 < N := hN
      rw [leaf_false hb hN'] at h
      exact Bool.false_ne_true h
    · -- the jump for a single remaining element
      set m' := (if k = 0 then max m (16384 * N / (19683 * D - 16384 * N) + 1) else m) with hm'
      have hPm' : ∀ q ∈ P, m' ≤ q := by
        intro q hq
        by_cases hk0 : k = 0
        · subst hk0
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hk
          have hxq : q = x := Finset.mem_singleton.mp hq
          subst hxq
          simp only [Finset.prod_singleton] at hup
          simp only [hm', if_pos rfl]
          refine max_le (hP q hq).2 ?_
          have hlt : 16384 * N < q * (19683 * D - 16384 * N) := by
            have h1 : 16384 * N * q + 16384 * N < 19683 * D * q := by
              have e : 16384 * (N * (q + 1)) = 16384 * N * q + 16384 * N := by ring
              have e' : 19683 * (D * q) = 19683 * D * q := by ring
              omega
            rw [Nat.mul_sub]
            have e1 : q * (19683 * D) = 19683 * D * q := by ring
            have e2 : q * (16384 * N) = 16384 * N * q := by ring
            omega
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 19683 * D - 16384 * N)).mpr hlt
          omega
        · simp only [hm', hk0, if_false]
          exact (hP q hq).2
      by_cases hC : N * (m' + 1) ^ (k + 1) * Ld < Ln * D * m' ^ (k + 1)
      · have hcr := prod_crude P m' hPm'
        rw [hk] at hcr
        have h1 : Ln * (D * ∏ q ∈ P, q) * m' ^ (k + 1) ≤
            Ld * (N * ∏ q ∈ P, (q + 1)) * m' ^ (k + 1) := Nat.mul_le_mul_right _ hlo
        have h2 : Ld * (N * ∏ q ∈ P, (q + 1)) * m' ^ (k + 1) ≤
            Ld * N * ((m' + 1) ^ (k + 1) * ∏ q ∈ P, q) := by
          calc Ld * (N * ∏ q ∈ P, (q + 1)) * m' ^ (k + 1)
              = Ld * N * ((∏ q ∈ P, (q + 1)) * m' ^ (k + 1)) := by ring
            _ ≤ Ld * N * ((m' + 1) ^ (k + 1) * ∏ q ∈ P, q) := Nat.mul_le_mul_left _ hcr
        have h3 : (N * (m' + 1) ^ (k + 1) * Ld) * ∏ q ∈ P, q <
            (Ln * D * m' ^ (k + 1)) * ∏ q ∈ P, q := Nat.mul_lt_mul_of_pos_right hC hPpos
        have e1 : Ln * (D * ∏ q ∈ P, q) * m' ^ (k + 1) = (Ln * D * m' ^ (k + 1)) * ∏ q ∈ P, q := by ring
        have e2 : Ld * N * ((m' + 1) ^ (k + 1) * ∏ q ∈ P, q) =
            (N * (m' + 1) ^ (k + 1) * Ld) * ∏ q ∈ P, q := by ring
        omega
      simp only [← hm', hC, if_false, Bool.and_eq_true] at h
      obtain ⟨hA, hB⟩ := h
      by_cases hmem : m' ∈ P
      · have hc : coarse m' = true := (hP m' hmem).1
        simp only [hc, if_true] at hA
        refine ih (m' + 1) k (N * (m' + 1)) (D * m') hA (by positivity) (P.erase m')
          (by rw [Finset.card_erase_of_mem hmem, hk]; rfl) ?_ a ?_
        · intro q hq
          obtain ⟨hne, hqP⟩ := Finset.mem_erase.mp hq
          exact ⟨(hP q hqP).1, by have := hPm' q hqP; omega⟩
        · have e1 := Finset.mul_prod_erase P (fun q => q + 1) hmem
          have e2 := Finset.mul_prod_erase P (fun q => q) hmem
          have r1 : N * (m' + 1) * ∏ q ∈ P.erase m', (q + 1) = N * ∏ q ∈ P, (q + 1) := by
            rw [← e1]; ring
          have r2 : D * m' * ∏ q ∈ P.erase m', q = D * ∏ q ∈ P, q := by
            rw [← e2]; ring
          rw [r1, r2]; exact hb
      · exact ih (m' + 1) (k + 1) N D hB hN P hk
          (fun q hq => ⟨(hP q hq).1, by
            have := hPm' q hq
            have : q ≠ m' := fun e => hmem (e ▸ hq)
            omega⟩) a hb

theorem chk_all : ∀ k ≤ 6, chk 20000 1 k 1 1 = true := by
  decide +kernel

end E15Core3Pow13

namespace E15Core3Pow13

theorem coarse_of {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3)
    (hF : ∀ r ∈ FP, q ≠ r ∧ ¬ r ∣ q + 1) : coarse q = true := by
  have hsm : ∀ r ∈ SM, ((q % r != 0) || (q == r)) = true := by
    intro r hr
    have hr1 : r ≠ 1 := by
      simp only [SM, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    by_cases h : q % r = 0
    · have := (hq.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero h)).resolve_left hr1
      simp [this]
    · simp [h]
  have hfp : ∀ r ∈ FP, ((q != r) && ((q + 1) % r != 0)) = true := by
    intro r hr
    obtain ⟨hne, hnd⟩ := hF r hr
    have : (q + 1) % r ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    simp [hne, this]
  have h5 : 5 ≤ q := by
    have := hq.two_le
    by_contra hc
    interval_cases q
    · exact h2 rfl
    · exact h3 rfl
    · norm_num at hq
  have hodd : q % 2 = 1 := by
    rcases Nat.Prime.eq_one_or_self_of_dvd hq 2 |> fun f => (Nat.mod_two_eq_zero_or_one q) with h | h
    · have := (hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
      exact absurd this.symm h2
    · exact h
  have h3' : q % 3 ≠ 0 := by
    intro h
    have := (hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
    exact h3 this.symm
  simp only [coarse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨h5, ?_⟩, ?_⟩, fun r hr => (Bool.and_eq_true _ _).mp (hfp r hr)⟩, hsm⟩
  · simp [hodd]
  · simp [h3']

/-- The unitary divisor sum of 2^a * 3^13 (as in the parent R11). -/
theorem sigma13 {a : ℕ} (ha : 0 < a) :
    (∏p∈(2^a*3^13:ℕ).primeFactors,(1+p^(2^a*3^13:ℕ).factorization p))=(2^a+1)*(1+3^13) := by
  have e2 : (2:ℕ)^a≠0 := by positivity
  have e3 : (3:ℕ)^13≠0 := by decide
  rw [Nat.primeFactors_mul e2 e3,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_three,Finset.singleton_union,
    Finset.prod_pair (by decide : (2:ℕ)≠3), Nat.factorization_mul e2 e3,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow]
  simp only [Finsupp.add_apply,Finsupp.single_apply,if_true,
    if_neg (by decide : (2:ℕ)≠3),if_neg (by decide : (3:ℕ)≠2),zero_add,add_zero]
  rw [Nat.add_comm 1 (2^a)]

end E15Core3Pow13

open E15Core3Pow13 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1.H1 := by
  intro a S
  intro b u ha hcard hp E
  have ha0 : 0 < a := by omega
  have h2 : 2 ∣ 2^a*3^13 := (dvd_pow_self 2 ha0.ne').mul_right (3^13)
  have h3 : 3 ∣ 2^a*3^13 := (dvd_pow_self 3 (by decide : 13 ≠ 0)).mul_left (2^a)
  have full : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 := fun q v =>
    ⟨(hp q v).1, by rintro rfl; exact (hp _ v).2 h2, by rintro rfl; exact (hp _ v).2 h3⟩
  have E1 : (∏q∈(2^a*3^13:ℕ).primeFactors,(1+q^(2^a*3^13:ℕ).factorization q))*(∏p∈S,(1+p)) =
      (2*(2^a*3^13))*(∏p∈S,p) := E
  rw [sigma13 ha0] at E1
  have repl : (∏p∈S,(1+p))=∏p∈S,(p+1) := Finset.prod_congr rfl fun p _ => Nat.add_comm _ _
  rw [repl] at E1
  have e : (2^a+1)*(1+3^13)*(∏p∈S,(p+1))=2^(a+1)*3^13*(∏p∈S,p) := by
    rw [E1, pow_succ]; ring
  obtain ⟨hF, hdis, hP, hnat, _, _⟩ := Core1594323Seed.residual ha0 full e
  set P := S \ ({5,7,13,17,19,103,617,398581} : Finset ℕ) with hPdef
  have hFc : ({5,7,13,17,19,103,617,398581} : Finset ℕ).card = 8 := by decide
  have hPc : P.card ≤ 6 := by
    rw [hPdef, Finset.card_sdiff_of_subset hF, hFc]; omega
  have hnot : ∀ r ∈ FP, ∀ q ∈ P, q ≠ r ∧ ¬ r ∣ q + 1 := by
    intro r hr q hq
    have hrF : r ∈ ({5,7,13,17,19,103,617,398581} : Finset ℕ) := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> decide
    have hrP : r ∉ P := fun h => (Finset.mem_sdiff.mp h).2 hrF
    have hrpr : r.Prime := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> norm_num
    have hr2 : r ≠ 2 := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hr19683 : ¬ r ∣ 19683 := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> decide
    refine ⟨fun h => hrP (h ▸ hq), fun hd => ?_⟩
    have hd1 : r ∣ (2^a+1)*2^15*(∏ q ∈ P,(q+1)) :=
      Dvd.dvd.mul_left (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hq)) _
    rw [hnat] at hd1
    rcases (Nat.prime_iff.mp hrpr).dvd_or_dvd hd1 with h | h
    · rcases (Nat.prime_iff.mp hrpr).dvd_or_dvd h with h | h
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrpr Nat.prime_two).mp (hrpr.dvd_of_dvd_pow h))
      · exact hr19683 h
    · obtain ⟨p, hpP, hdp⟩ := ((Nat.prime_iff.mp hrpr).dvd_finsetProd_iff _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hrpr (hP p hpP).1).mp hdp
      exact hrP (this ▸ hpP)
  have hco : ∀ q ∈ P, coarse q = true ∧ 1 ≤ q := by
    intro q hq
    obtain ⟨hq1, hq2, hq3, _⟩ := hP q hq
    exact ⟨coarse_of hq1 hq2 hq3 (fun r hr => hnot r hr q hq), hq1.one_lt.le⟩
  have hbal : Bal a (1 * ∏ q ∈ P, (q + 1)) (1 * ∏ q ∈ P, q) := by
    refine ⟨ha, ?_⟩
    rw [one_mul, one_mul]
    have : (2:ℕ)^15 = 32768 := by norm_num
    rw [← this]
    exact hnat
  exact chk_sound 20000 1 P.card 1 1 (chk_all P.card hPc) one_pos P rfl hco a hbal

