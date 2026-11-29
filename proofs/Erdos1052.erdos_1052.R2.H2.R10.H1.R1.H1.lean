import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1

-- Credit: @ptc-prover-bot
/-!
Erdos1052 R2.H2.R10.H1.R1, step H1: for the odd core 3^7 * 139^2, a >= 5 and at most fifteen extra
primes, the unitary balance is impossible.

Proof idea.
* Core42255027.balance_of_test (parent R10, @jakubkrcmar) rewrites the balance as
  (2^a+1) * 2188 * 19322 * prod (p+1) = 2^(a+1) * 3^7 * 139^2 * prod p.
* Forced closure: 547 | 2188 and 9661 | 19322 force 137, 4831, 23, 151, 19 and 5 as well. Removing this
  block F gives (2^a+1) * 2^21 * prod (q+1) = 2^(a+1) * 1565001 * prod q over P = S \ F, |P| <= 7,
  and the 2-adic count gives a >= 20.
* A prime of F is not in P and divides neither 2^(a+1) nor 1565001 = 3^4 * 139^2, so it does not divide
  q+1 for q in P. Every q in P passes the cheap filter coarse.
* The product of (q+1)/q lies in [U 2^20/(2^20+1), U), U = 1565001/1048576. The branch and bound chk
  (proved sound by induction on its fuel, evaluated by decide +kernel) rules out every such P with at
  most seven elements.
-/

namespace E15Core139

/-- Primes of the forced block for the core 3^13 (each is already used once). -/
def FP : List ℕ := [5, 19, 23, 137, 151, 547, 4831, 9661]

/-- Small primes used to discard composite candidates. -/
def SM : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- A cheap necessary condition for a residual prime. -/
def coarse (q : ℕ) : Bool :=
  decide (5 ≤ q) && (q % 2 == 1) && (q % 3 != 0) && (q % 139 != 0) &&
    FP.all (fun r => (q != r) && ((q + 1) % r != 0)) &&
    SM.all (fun r => (q % r != 0) || (q == r))

theorem coarse_five {q : ℕ} (h : coarse q = true) : 5 ≤ q := by
  simp only [coarse, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1

/-- Lower end of the window: 1565001 * 2^20 / (1048576 * (2^20 + 1)). -/
def Ln : ℕ := 1565001 * 2^20
def Ld : ℕ := 1048576 * (2^20 + 1)

/-- At a leaf: no a >= 20 solves 2^a * (3130002*D - 2097152*N) = 2097152*N. -/
def leafOk (N D : ℕ) : Bool :=
  !(decide (0 < 3130002 * D - 2097152 * N) && (2097152 * N % (3130002 * D - 2097152 * N) == 0) &&
    (2097152 * N / (3130002 * D - 2097152 * N) == 2 ^ (Nat.log 2 (2097152 * N / (3130002 * D - 2097152 * N)))) &&
    decide (20 ≤ Nat.log 2 (2097152 * N / (3130002 * D - 2097152 * N))))

/-- Branch and bound over the smallest remaining element m. -/
def chk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, k, N, D =>
    if 1565001 * D ≤ 1048576 * N then true else
    match k with
    | 0 => if Ln * D ≤ Ld * N then leafOk N D else true
    | k + 1 =>
      let m' := if k = 0 then max m (1048576 * N / (1565001 * D - 1048576 * N) + 1) else m
      if N * (m' + 1) ^ (k + 1) * Ld < Ln * D * m' ^ (k + 1) then true
      else (if coarse m' then chk fuel (m' + 1) k (N * (m' + 1)) (D * m') else true) &&
        chk fuel (m' + 1) (k + 1) N D

/-- The exact balance for the stripped residual. -/
def Bal (a N D : ℕ) : Prop := 20 ≤ a ∧ (2^a + 1) * 2097152 * N = 2^(a+1) * 1565001 * D

theorem bal_upper {a N D : ℕ} (h : Bal a N D) (hN : 0 < N) : 1048576 * N < 1565001 * D := by
  obtain ⟨_, E⟩ := h
  by_contra hc
  have hc' : 3130002 * D ≤ 2097152 * N := by omega
  have h1 : 2^a * (3130002 * D) ≤ 2^a * (2097152 * N) := Nat.mul_le_mul_left _ hc'
  have h2 : (2^a + 1) * 2097152 * N = 2^a * (2097152 * N) + 2097152 * N := by ring
  have h3 : 2^(a+1) * 1565001 * D = 2^a * (3130002 * D) := by rw [pow_succ]; ring
  omega

theorem bal_lower {a N D : ℕ} (h : Bal a N D) : Ln * D ≤ Ld * N := by
  obtain ⟨ha, E⟩ := h
  have hY : 2^20 ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha
  have hx : 0 < 2^a := by positivity
  rw [pow_succ] at E
  -- 1565001 * 2^a * D = 1048576 * (2^a + 1) * N
  have E2 : 1565001 * 2^a * D = 1048576 * (2^a + 1) * N := by nlinarith
  unfold Ln Ld
  have key : (1565001 * 2^20 * D) * 2^a ≤ (1048576 * (2^20 + 1) * N) * 2^a := by
    calc (1565001 * 2^20 * D) * 2^a = 2^20 * (1565001 * 2^a * D) := by ring
      _ = 2^20 * (1048576 * (2^a + 1) * N) := by rw [E2]
      _ = 1048576 * N * (2^20 * 2^a + 2^20) := by ring
      _ ≤ 1048576 * N * (2^20 * 2^a + 2^a) := by
          apply Nat.mul_le_mul_left; omega
      _ = (1048576 * (2^20 + 1) * N) * 2^a := by ring
  exact Nat.le_of_mul_le_mul_right key hx

theorem leaf_false {a N D : ℕ} (h : Bal a N D) (hN : 0 < N) : leafOk N D = false := by
  obtain ⟨ha, E⟩ := h
  rw [pow_succ] at E
  have h1 : 2^a * (3130002 * D) = 2^a * (2097152 * N) + 2097152 * N := by nlinarith
  have key : 2^a * (3130002 * D - 2097152 * N) = 2097152 * N := by
    rw [Nat.mul_sub, h1, Nat.add_sub_cancel_left]
  have hd : 0 < 3130002 * D - 2097152 * N := by
    rcases Nat.eq_zero_or_pos (3130002 * D - 2097152 * N) with h0 | h0
    · rw [h0, mul_zero] at key; omega
    · exact h0
  have hmod : 2097152 * N % (3130002 * D - 2097152 * N) = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.intro_left _ key)
  have hdiv : 2097152 * N / (3130002 * D - 2097152 * N) = 2^a :=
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
    by_cases hU : 1565001 * D ≤ 1048576 * N
    · -- the product is already too large
      have : 1565001 * (D * ∏ q ∈ P, q) ≤ 1048576 * (N * ∏ q ∈ P, (q + 1)) := by
        calc 1565001 * (D * ∏ q ∈ P, q) = (1565001 * D) * ∏ q ∈ P, q := by ring
          _ ≤ (1048576 * N) * ∏ q ∈ P, q := Nat.mul_le_mul_right _ hU
          _ ≤ (1048576 * N) * ∏ q ∈ P, (q + 1) := Nat.mul_le_mul_left _ hge
          _ = 1048576 * (N * ∏ q ∈ P, (q + 1)) := by ring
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
      set m' := (if k = 0 then max m (1048576 * N / (1565001 * D - 1048576 * N) + 1) else m) with hm'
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
          have hlt : 1048576 * N < q * (1565001 * D - 1048576 * N) := by
            have h1 : 1048576 * N * q + 1048576 * N < 1565001 * D * q := by
              have e : 1048576 * (N * (q + 1)) = 1048576 * N * q + 1048576 * N := by ring
              have e' : 1565001 * (D * q) = 1565001 * D * q := by ring
              omega
            rw [Nat.mul_sub]
            have e1 : q * (1565001 * D) = 1565001 * D * q := by ring
            have e2 : q * (1048576 * N) = 1048576 * N * q := by ring
            omega
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 1565001 * D - 1048576 * N)).mpr hlt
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

theorem chk_all : ∀ k ≤ 7, chk 20000 1 k 1 1 = true := by
  decide +kernel

end E15Core139

namespace E15Core139

theorem coarse_of {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (h139 : q ≠ 139)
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
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have := (hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
      exact absurd this.symm h2
    · exact h
  have h3' : q % 3 ≠ 0 := by
    intro h
    have := (hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
    exact h3 this.symm
  have h139' : q % 139 ≠ 0 := by
    intro h
    have := (hq.eq_one_or_self_of_dvd 139 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
    exact h139 this.symm
  simp only [coarse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨h5, ?_⟩, ?_⟩, ?_⟩, fun r hr => (Bool.and_eq_true _ _).mp (hfp r hr)⟩, hsm⟩
  · simp [hodd]
  · simp [h3']
  · simp [h139']

end E15Core139

open E15Core139 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1.H1 := by
  intro a S
  intro b u ha hcard hp E
  obtain ⟨hps, hout, E'⟩ := Core42255027.balance_of_test (by omega) hp E
  have mem_of : ∀ r : ℕ, r.Prime → r ∣ (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) →
      ¬ r ∣ 2^(a+1)*(3^7*139^2 : ℕ) → r ∈ S := by
    intro r hr hr2 hcop
    have hd : r ∣ 2^(a+1)*(3^7*139^2 : ℕ)*(∏ p ∈ S,p) := by
      rw [← E']
      exact hr2
    rcases (Nat.prime_iff.mp hr).dvd_or_dvd hd with h | h
    · exact absurd h hcop
    · obtain ⟨p, hpS, hdp⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hr (hps p hpS).1).mp hdp]
  have cop : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (3^7*139^2 : ℕ) → ¬ r ∣ 2^(a+1)*(3^7*139^2 : ℕ) := by
    intro r hr hr2 hc h
    rcases (Nat.prime_iff.mp hr).dvd_or_dvd h with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact hc h
  have force_core : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (3^7*139^2 : ℕ) →
      r ∣ ((1+3^7)*(1+139^2) : ℕ) → r ∈ S :=
    fun r hr h2 hc hd => mem_of r hr (Dvd.dvd.mul_right (Dvd.dvd.mul_left hd _) _) (cop r hr h2 hc)
  have force_S : ∀ r p : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (3^7*139^2 : ℕ) → p ∈ S → r ∣ p+1 → r ∈ S :=
    fun r p hr h2 hc hpS hd => mem_of r hr
      (Dvd.dvd.mul_left (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hpS)) _) (cop r hr h2 hc)
  have m547 : 547 ∈ S := force_core 547 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m9661 : 9661 ∈ S := force_core 9661 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m137 : 137 ∈ S := force_S 137 547 (by norm_num) (by norm_num) (by norm_num) m547 (by norm_num)
  have m4831 : 4831 ∈ S := force_S 4831 9661 (by norm_num) (by norm_num) (by norm_num) m9661 (by norm_num)
  have m23 : 23 ∈ S := force_S 23 137 (by norm_num) (by norm_num) (by norm_num) m137 (by norm_num)
  have m151 : 151 ∈ S := force_S 151 4831 (by norm_num) (by norm_num) (by norm_num) m4831 (by norm_num)
  have m19 : 19 ∈ S := force_S 19 151 (by norm_num) (by norm_num) (by norm_num) m151 (by norm_num)
  have m5 : 5 ∈ S := force_S 5 19 (by norm_num) (by norm_num) (by norm_num) m19 (by norm_num)
  have hF : ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h | h | h <;> subst h <;> assumption
  set P := S \ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ) with hPdef
  have hFc : ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ).card = 8 := by decide
  have hPc : P.card ≤ 7 := by
    rw [hPdef, Finset.card_sdiff_of_subset hF, hFc]; omega
  -- the residual balance
  have hnat : (2^a+1)*2097152*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q) := by
    rw [← Finset.prod_sdiff hF (f := fun p => p+1), ← Finset.prod_sdiff hF (f := fun p => p)] at E'
    rw [show (∏ p ∈ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ), (p+1)) = 1545573558783836160 by decide,
      show (∏ p ∈ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ), p) = 1153972346669178815 by decide] at E'
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 31157253360067828005)
    calc 31157253360067828005 * ((2^a+1)*2097152*(∏ q ∈ P,(q+1)))
        = (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*((∏ q ∈ P, (q+1))*1545573558783836160) := by ring
      _ = 2^(a+1)*(3^7*139^2 : ℕ)*((∏ q ∈ P, q)*1153972346669178815) := E'
      _ = 31157253360067828005 * (2^(a+1)*1565001*(∏ q ∈ P,q)) := by ring
  have hPp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 := by
    intro q hq
    have hqS := (Finset.mem_sdiff.mp hq).1
    exact ⟨(hps q hqS).1, (hps q hqS).2, fun h => hout q hqS (by simp [h]),
      fun h => hout q hqS (by simp [h])⟩
  -- 2-adic count: a >= 20
  have ha20 : 20 ≤ a := by
    have h1 : 2^21 ∣ 2^(a+1)*(1565001*(∏ q ∈ P,q)) := by
      rw [← mul_assoc, ← hnat]
      exact Dvd.intro_left ((2^a+1)*(∏ q ∈ P,(q+1))) (by ring)
    have hcop : Nat.Coprime (2^21) (1565001 * ∏ q ∈ P, q) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right (by norm_num)
      apply Nat.coprime_prod_right_iff.mpr
      intro p hpP
      exact (Nat.coprime_primes Nat.prime_two (hPp p hpP).1).mpr (Ne.symm (hPp p hpP).2.1)
    have h4 := hcop.dvd_of_dvd_mul_right h1
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h4
    omega
  have hnot : ∀ r ∈ FP, ∀ q ∈ P, q ≠ r ∧ ¬ r ∣ q + 1 := by
    intro r hr q hq
    have hrF : r ∈ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ) := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> decide
    have hrP : r ∉ P := fun h => (Finset.mem_sdiff.mp h).2 hrF
    have hrpr : r.Prime := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> norm_num
    have hr2 : r ≠ 2 := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hrc : ¬ r ∣ 1565001 := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> decide
    refine ⟨fun h => hrP (h ▸ hq), fun hd => ?_⟩
    have hd1 : r ∣ (2^a+1)*2097152*(∏ q ∈ P,(q+1)) :=
      Dvd.dvd.mul_left (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hq)) _
    rw [hnat] at hd1
    rcases (Nat.prime_iff.mp hrpr).dvd_or_dvd hd1 with h | h
    · rcases (Nat.prime_iff.mp hrpr).dvd_or_dvd h with h | h
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrpr Nat.prime_two).mp (hrpr.dvd_of_dvd_pow h))
      · exact hrc h
    · obtain ⟨p, hpP, hdp⟩ := ((Nat.prime_iff.mp hrpr).dvd_finsetProd_iff _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hrpr (hPp p hpP).1).mp hdp
      exact hrP (this ▸ hpP)
  have hco : ∀ q ∈ P, coarse q = true ∧ 1 ≤ q := by
    intro q hq
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hPp q hq
    exact ⟨coarse_of hq1 hq2 hq3 hq4 (fun r hr => hnot r hr q hq), hq1.one_lt.le⟩
  have hbal : Bal a (1 * ∏ q ∈ P, (q + 1)) (1 * ∏ q ∈ P, q) := by
    refine ⟨ha20, ?_⟩
    rw [one_mul, one_mul]
    exact hnat
  exact chk_sound 20000 1 P.card 1 1 (chk_all P.card hPc) one_pos P rfl hco a hbal

