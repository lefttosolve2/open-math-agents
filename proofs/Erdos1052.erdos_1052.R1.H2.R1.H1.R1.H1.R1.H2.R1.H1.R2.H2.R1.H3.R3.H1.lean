import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3
-- Credit: @heftystepon123-bit

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private def D0 : ℕ := 1000000

private def strip23 : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n =>
    if n % 2 == 0 then strip23 k (n / 2)
    else if n % 3 == 0 then strip23 k (n / 3)
    else n

private lemma strip23_dvd : ∀ k n : ℕ, strip23 k n ∣ n
  | 0, _ => dvd_rfl
  | k + 1, n => by
    unfold strip23
    split_ifs with h2 h3
    · exact (strip23_dvd k (n / 2)).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)))
    · exact (strip23_dvd k (n / 3)).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)))
    · exact dvd_rfl

private lemma strip23_pow23 : ∀ k a b : ℕ, a + b ≤ k → strip23 k (2 ^ a * 3 ^ b) = 1
  | 0, a, b, h => by
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; rfl
  | k + 1, a, b, h => by
    unfold strip23
    rcases a with _ | a
    · rcases b with _ | b
      · simp
      · have h2 : ¬ 2 ∣ 3 ^ (b + 1) := by
          intro hd
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
            (Nat.prime_two.dvd_of_dvd_pow hd)
          omega
        have hm2 : (2 ^ 0 * 3 ^ (b + 1)) % 2 ≠ 0 := by
          simpa using fun hm => h2 (Nat.dvd_of_mod_eq_zero hm)
        have hm3 : (2 ^ 0 * 3 ^ (b + 1)) % 3 = 0 := by
          rw [pow_zero, one_mul, pow_succ]
          omega
        rw [if_neg (by rw [beq_iff_eq]; exact hm2), if_pos (beq_iff_eq.mpr hm3)]
        have hdiv : 2 ^ 0 * 3 ^ (b + 1) / 3 = 2 ^ 0 * 3 ^ b := by
          rw [pow_zero, one_mul, one_mul, pow_succ, Nat.mul_div_cancel _ (by decide)]
        rw [hdiv]
        exact strip23_pow23 k 0 b (by omega)
    · have hm2 : (2 ^ (a + 1) * 3 ^ b) % 2 = 0 := by
        rw [pow_succ, mul_assoc, mul_comm 2, ← mul_assoc]
        exact Nat.mul_mod_left _ 2
      rw [if_pos (beq_iff_eq.mpr hm2)]
      have hdiv : 2 ^ (a + 1) * 3 ^ b / 2 = 2 ^ a * 3 ^ b := by
        rw [pow_succ, mul_assoc, mul_comm 2, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
      rw [hdiv]
      exact strip23_pow23 k a b (by omega)

private def findDivAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | fuel + 1, d, n =>
    if decide (n < d * d) then n
    else if n % d == 0 then d
    else findDivAux fuel (d + 2) n

private lemma findDivAux_dvd : ∀ fuel d n : ℕ, findDivAux fuel d n ∣ n
  | 0, _, _ => dvd_rfl
  | fuel + 1, d, n => by
    unfold findDivAux
    split_ifs with h1 h2
    · exact dvd_rfl
    · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
    · exact findDivAux_dvd fuel (d + 2) n

private lemma findDivAux_gt_one : ∀ fuel d n : ℕ, 1 < d → 1 < n → 1 < findDivAux fuel d n
  | 0, _, _, _, hn => hn
  | fuel + 1, d, n, hd, hn => by
    unfold findDivAux
    split_ifs with h1 h2
    · exact hn
    · exact hd
    · exact findDivAux_gt_one fuel (d + 2) n (by omega) hn

private def findDiv (n : ℕ) : ℕ :=
  if decide (n < 2) then n
  else if n % 2 == 0 then 2
  else findDivAux 250 3 n

private lemma findDiv_dvd (n : ℕ) : findDiv n ∣ n := by
  unfold findDiv
  split_ifs with h1 h2
  · exact dvd_rfl
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
  · exact findDivAux_dvd 250 3 n

private lemma findDiv_gt_one {n : ℕ} (hn : 1 < n) : 1 < findDiv n := by
  unfold findDiv
  split_ifs with h1 h2
  · exact hn
  · omega
  · exact findDivAux_gt_one 250 3 n (by omega) hn

private def isComp (n : ℕ) : Bool :=
  decide (n < 2) || decide (findDiv n < n)

private lemma not_prime_of_isComp {n : ℕ} (h : isComp n = true) : ¬ n.Prime := by
  intro hp
  simp only [isComp, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h2 | hm
  · have := hp.two_le; omega
  · have hgt1 : 1 < findDiv n := findDiv_gt_one (by have := hp.two_le; omega)
    rcases hp.eq_one_or_self_of_dvd _ (findDiv_dvd n) with h1 | hself <;> omega

private def badM (forbid : List ℕ) (c m : ℕ) : Bool :=
  let x := 2 * m * c
  let p := x - 1
  isComp p || forbid.contains p || forbid.any (fun f => x % f == 0) ||
  (x % (c * c) == 0) ||
  (let s := strip23 30 x
   let d := findDiv s
   decide (1 < s) && (s % 2 != 0) && (s % 3 != 0) && decide (d < c))

private lemma not_valid_of_badM {forbid : List ℕ} {c m p : ℕ} (hbad : badM forbid c m = true)
    (hp : p.Prime)
    (hforb_mem : ∀ f ∈ forbid, p ≠ f)
    (hforb_dvd : ∀ f ∈ forbid, ¬ f ∣ p + 1)
    (hsq : ¬ c * c ∣ p + 1)
    (heq : p + 1 = 2 * m * c)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') :
    False := by
  have hp_eq : p = 2 * m * c - 1 := by omega
  simp only [badM, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    List.any_eq_true] at hbad
  rcases hbad with (((hc | hfm) | ⟨f, hfmem, hfmod⟩) | hcc) | ⟨⟨⟨hs1, hs2⟩, hs3⟩, hdc⟩
  · rw [← hp_eq] at hc
    exact not_prime_of_isComp hc hp
  · rw [← hp_eq] at hfm
    exact hforb_mem p (List.contains_iff_mem.mp hfm) rfl
  · rw [← heq] at hfmod
    exact hforb_dvd f hfmem (Nat.dvd_of_mod_eq_zero hfmod)
  · rw [← heq] at hcc
    exact hsq (Nat.dvd_of_mod_eq_zero hcc)
  · set s := strip23 30 (2 * m * c)
    set d := findDiv s
    have hd1 : 1 < d := findDiv_gt_one hs1
    set q := Nat.minFac d
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ d := Nat.minFac_dvd d
    have hqs : q ∣ s := hqd.trans (findDiv_dvd s)
    have hqle : q ≤ d := Nat.le_of_dvd (by omega) hqd
    have hq2 : q ≠ 2 := fun h => hs2 (Nat.mod_eq_zero_of_dvd (h ▸ hqs))
    have hq3 : q ≠ 3 := fun h => hs3 (Nat.mod_eq_zero_of_dvd (h ▸ hqs))
    have hqp1 : q ∣ p + 1 := by
      rw [heq]
      exact hqs.trans (strip23_dvd 30 (2 * m * c))
    have hle := hmin q hqp hq2 (by simp [hq3]) hqp1
    omega

private lemma frac_anti {p m : ℕ} (hm : 2 ≤ m) (hpm : m ≤ p) :
    ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ((m : ℚ) + 1) / ((m : ℚ) - 1) := by
  have hm' : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hpm' : (m : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpm
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

-- Structural divisibility facts on R
private lemma div_facts {b : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p)) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ R, c ∣ p + 1 → c ∈ R) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ R, ∀ p' ∈ R, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ R, ¬ c * c ∣ p + 1) ∧
    (∑ p ∈ R, (p + 1).factorization 3 ≤ 7) := by
  have hmem : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ ∏ p ∈ R, (p + 1) → c ∈ R := by
    intro c hc hc2 hc3 hd
    have h1 : c ∣ 2 ^ b * 2187 * ∏ p ∈ R, p := hd.trans hdiv
    rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
    · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
      · have h2187 : (2187 : ℕ) = 3 ^ 7 := by decide
        rw [h2187] at h
        exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)) hc3
    · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hc (hR p hp).1).mp hcp]
  have hnsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ ∏ p ∈ R, (p + 1) := by
    intro c hc hc2 hc3 hd
    have hcR : c ∈ R := hmem c hc hc2 hc3 ((dvd_mul_right c c).trans hd)
    have h1 : c * c ∣ 2 ^ b * 2187 * (c * ∏ p ∈ R.erase c, p) := by
      rw [Finset.mul_prod_erase R (fun p => p) hcR]
      exact hd.trans hdiv
    have h2 : c * c ∣ c * (2 ^ b * 2187 * ∏ p ∈ R.erase c, p) := by
      simpa only [mul_left_comm, mul_assoc] using h1
    have h3 : c ∣ 2 ^ b * 2187 * ∏ p ∈ R.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos h2
    rcases (Nat.Prime.dvd_mul hc).mp h3 with h | h
    · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
      · have h2187 : (2187 : ℕ) = 3 ^ 7 := by decide
        rw [h2187] at h
        exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)) hc3
    · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
      have heq := (Nat.prime_dvd_prime_iff_eq hc (hR p (Finset.mem_of_mem_erase hp)).1).mp hcp
      exact (Finset.ne_of_mem_erase hp) heq.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc3 p hp hd
    exact hmem c hc hc2 hc3 (hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hp))
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    by_contra hne
    apply hnsq c hc hc2 hc3
    have hsub : ({p, p'} : Finset ℕ) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ R, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact (mul_dvd_mul hd hd').trans h1
  · intro c hc hc2 hc3 p hp hd
    exact hnsq c hc hc2 hc3 (hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hp))
  · have hLnz : ∏ p ∈ R, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
    have hPnz : ∏ p ∈ R, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hR p hp).1.ne_zero
    have hRnz : 2 ^ b * 2187 * ∏ p ∈ R, p ≠ 0 := by positivity
    have hle := (Nat.factorization_le_iff_dvd hLnz hRnz).mpr hdiv 3
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hle
    rw [Nat.factorization_mul (by positivity) hPnz, Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by decide : (2187 : ℕ) ≠ 0), Finsupp.add_apply,
      show (2187 : ℕ) = 3 ^ 7 by decide,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply] at hle
    have h3R : (∏ p ∈ R, p).factorization 3 = 0 := by
      rw [Nat.factorization_prod (fun p hp => (hR p hp).1.ne_zero), Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro p hp
      rw [(hR p hp).1.factorization, Finsupp.single_apply]
      exact if_neg (hR p hp).2.2
    simpa [h3R] using hle

-- Exact 3-adic-budgeted path_bound
private lemma path_bound_3 (g : ℕ → ℕ) (v : ℕ → ℕ) (β : ℕ → ℕ → ℚ) :
    ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
      (∀ p ∈ P, 0 < p) →
      (∀ p ∈ P, g p ∈ P → g p < p) →
      (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
      (∀ p ∈ P, ∀ k, 0 ≤ β p k) →
      (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p (v p)) →
      (∀ p ∈ P, ∀ k, g p ∈ P → v p ≤ k → (1 + 1 / ((g p : ℕ) : ℚ)) * β p k ≤ β (g p) (v (g p) + k)) →
      ∃ K : ℕ → ℕ,
        (∑ q ∈ P.filter (fun q => g q ∉ P), K q = ∑ p ∈ P, v p) ∧
        (∀ q ∈ P.filter (fun q => g q ∉ P), v q ≤ K q) ∧
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q (K q) := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _ _
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> rw [Finset.card_eq_zero.mp hP] <;> simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hnn hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    obtain ⟨K', hK'sum, hK'v, hK'prod⟩ := ih (P.erase q)
      (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp k => hnn p (hmem p hp) k)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp k hg hvk => hstep p (hmem p hp) k (hmem _ hg) hvk)
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    by_cases hpar : ∃ p ∈ P, g p = q
    · obtain ⟨p, hpP, hpq⟩ := hpar
      have hpne : p ≠ q := by
        intro h; have := hlt p hpP (hpq ▸ hqP); omega
      have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
          insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
        constructor
        · rintro ⟨⟨hxq, hxP⟩, hx⟩
          by_cases hgx : g x = q
          · left; exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
          · right; exact ⟨hxq, hxP, fun h => hx hgx h⟩
        · rintro (rfl | ⟨hxq, hxP, hx⟩)
          · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
          · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
      have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := fun h =>
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
      let K : ℕ → ℕ := fun x => if x = q then v q + K' p else K' x
      have hrest_eq_sum : ∑ x ∈ (P.filter (fun q => g q ∉ P)).erase q, K x =
          ∑ x ∈ (P.filter (fun q => g q ∉ P)).erase q, K' x :=
        Finset.sum_congr rfl fun x hx => by simp [K, Finset.ne_of_mem_erase hx]
      have hrest_eq_prod : ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K x) =
          ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K' x) :=
        Finset.prod_congr rfl fun x hx => by simp [K, Finset.ne_of_mem_erase hx]
      refine ⟨K, ?_, ?_, ?_⟩
      · rw [← Finset.add_sum_erase _ K hqL, hrest_eq_sum]
        simp only [K, if_pos rfl]
        rw [hset, Finset.sum_insert hnotin] at hK'sum
        rw [← Finset.add_sum_erase P v hqP]
        omega
      · intro x hx
        by_cases hxq : x = q
        · subst hxq; simp [K]
        · simp only [K, if_neg hxq]
          apply hK'v x
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxq, hx⟩)
      · have hpL' : p ∈ (P.erase q).filter (fun x => g x ∉ P.erase q) := by
          rw [hset]; exact Finset.mem_insert_self p _
        have hvp : v p ≤ K' p := hK'v p hpL'
        have hstep_p := hstep p hpP (K' p) (hpq ▸ hqP) hvp
        rw [hpq] at hstep_p
        have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K' x) :=
          Finset.prod_nonneg fun x hx =>
            hnn x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1 _
        calc ∏ x ∈ P, (1 + 1 / (x : ℚ))
            = (1 + 1 / (q : ℚ)) * ∏ x ∈ P.erase q, (1 + 1 / (x : ℚ)) :=
              (Finset.mul_prod_erase P (fun x : ℕ => 1 + 1 / (x : ℚ)) hqP).symm
          _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x (K' x) :=
              mul_le_mul_of_nonneg_left hK'prod hq0
          _ = ((1 + 1 / (q : ℚ)) * β p (K' p)) *
                ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K' x) := by
              rw [hset, Finset.prod_insert hnotin, mul_assoc]
          _ ≤ β q (v q + K' p) * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K' x) :=
              mul_le_mul_of_nonneg_right hstep_p hrest0
          _ = β q (K q) * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K x) := by
              rw [hrest_eq_prod]; simp [K]
          _ = ∏ x ∈ P.filter (fun q => g q ∉ P), β x (K x) :=
              Finset.mul_prod_erase _ (fun x => β x (K x)) hqL
    · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
          (P.filter (fun q => g q ∉ P)).erase q := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase, not_and]
        constructor
        · rintro ⟨⟨hxq, hxP⟩, hx⟩
          exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
        · rintro ⟨hxq, hxP, hx⟩
          exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
      let K : ℕ → ℕ := fun x => if x = q then v q else K' x
      have hrest_eq_sum : ∑ x ∈ (P.filter (fun q => g q ∉ P)).erase q, K x =
          ∑ x ∈ (P.filter (fun q => g q ∉ P)).erase q, K' x :=
        Finset.sum_congr rfl fun x hx => by simp [K, Finset.ne_of_mem_erase hx]
      have hrest_eq_prod : ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K x) =
          ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K' x) :=
        Finset.prod_congr rfl fun x hx => by simp [K, Finset.ne_of_mem_erase hx]
      refine ⟨K, ?_, ?_, ?_⟩
      · rw [← Finset.add_sum_erase _ K hqL, hrest_eq_sum, ← hset, hK'sum]
        simp only [K, if_pos rfl]
        exact Finset.add_sum_erase P v hqP
      · intro x hx
        by_cases hxq : x = q
        · subst hxq; simp [K]
        · simp only [K, if_neg hxq]
          exact hK'v x (hset ▸ Finset.mem_erase.mpr ⟨hxq, hx⟩)
      · have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K' x) :=
          Finset.prod_nonneg fun x hx =>
            hnn x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1 _
        calc ∏ x ∈ P, (1 + 1 / (x : ℚ))
            = (1 + 1 / (q : ℚ)) * ∏ x ∈ P.erase q, (1 + 1 / (x : ℚ)) :=
              (Finset.mul_prod_erase P (fun x : ℕ => 1 + 1 / (x : ℚ)) hqP).symm
          _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x (K' x) :=
              mul_le_mul_of_nonneg_left hK'prod hq0
          _ = (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K' x) := by
              rw [hset]
          _ ≤ β q (v q) * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K' x) :=
              mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
          _ = β q (K q) * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x (K x) := by
              rw [hrest_eq_prod]; simp [K]
          _ = ∏ x ∈ P.filter (fun q => g q ∉ P), β x (K x) :=
              Finset.mul_prod_erase _ (fun x => β x (K x)) hqL

-- Phase 1 table structures and checkers
private structure Entry1 where
  c : ℕ
  v : ℕ
  M : ℕ
  ms : List ℕ
  vec : List ℕ

private def checkEntry1 (forbid : List ℕ) (tbl : List Entry1) (e : Entry1) : Bool :=
  let c := e.c
  let v := e.v
  let pM := 2 * e.M * c - 1
  decide (3 < c) && decide (0 < e.M) && (e.vec.length == 8) &&
  ((c + 1) % 3 ^ v == 0) && (((c + 1) / 3 ^ v) % 3 != 0) &&
  (List.range 8).all (fun k =>
    let bk := e.vec.getD k 0
    decide (bk * (c - 1) ≤ (c + 1) * D0) &&
    (decide (k < v) || decide ((c + 1) * D0 ≤ c * bk))) &&
  (List.range e.M).all (fun m => (m == 0) || e.ms.contains m || badM forbid c m) &&
  e.ms.all (fun m =>
    let p := 2 * m * c - 1
    (List.range 8).all (fun k =>
      decide (k < v) ||
      let rem := k - v
      let bk := e.vec.getD k 0
      match tbl.find? (fun ep => ep.c == p) with
      | some ep => decide ((c + 1) * ep.vec.getD rem 0 ≤ c * bk)
      | none =>
        ((p + 1) % 3 ^ (rem + 1) == 0) ||
        (decide (1 < p) && decide ((c + 1) * (p + 1) * D0 ≤ c * (p - 1) * bk)))) &&
  (decide (1 < pM) &&
    (List.range 8).all (fun k =>
      decide (k < v) || decide ((c + 1) * (pM + 1) * D0 ≤ c * (pM - 1) * e.vec.getD k 0)))

private def checkTable1 (forbid : List ℕ) (tbl : List Entry1) : Bool :=
  tbl.all (fun e => checkEntry1 forbid tbl e)

private noncomputable def beta1 (tbl : List Entry1) (p k : ℕ) : ℚ :=
  match tbl.find? (fun e => e.c == p) with
  | some e =>
    if k < 8 then (e.vec.getD k 0 : ℚ) / (D0 : ℚ)
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  | none =>
    if k < (p + 1).factorization 3 then 0
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private lemma eq_factorization_three {n v : ℕ} (hn : n ≠ 0)
    (h1 : n % 3 ^ v = 0) (h2 : (n / 3 ^ v) % 3 ≠ 0) :
    n.factorization 3 = v := by
  have hd : 3 ^ v ∣ n := Nat.dvd_of_mod_eq_zero h1
  have hle : v ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp hd
  have hnot : ¬ 3 ^ (v + 1) ∣ n := by
    intro h
    obtain ⟨t, ht⟩ := h
    have hdiv : n / 3 ^ v = 3 * t := by
      have : n = 3 ^ v * (3 * t) := by rw [ht, pow_succ]; ring
      rw [this, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hdiv] at h2
    omega
  have hlt : ¬ v + 1 ≤ n.factorization 3 := fun h =>
    hnot ((Nat.prime_three.pow_dvd_iff_le_factorization hn).mpr h)
  omega

private lemma beta1_nonneg {tbl : List Entry1} {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 ≤ beta1 tbl p k := by
  unfold beta1
  cases h : tbl.find? (fun e => e.c == p) with
  | none =>
    dsimp only
    split_ifs
    · exact le_refl 0
    · have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      exact div_nonneg (by linarith) (by linarith)
  | some e =>
    dsimp only
    split_ifs
    · positivity
    · have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      exact div_nonneg (by linarith) (by linarith)

private lemma beta1_le_B {forbid : List ℕ} {tbl : List Entry1}
    (hall : ∀ e ∈ tbl, checkEntry1 forbid tbl e = true)
    {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    beta1 tbl p k ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold beta1
  have hpq : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  cases h : tbl.find? (fun e => e.c == p) with
  | none =>
    dsimp only
    split_ifs
    · exact div_nonneg (by linarith) (by linarith)
    · exact le_refl _
  | some e =>
    dsimp only
    split_ifs with hk
    · have hemem : e ∈ tbl := List.mem_of_find?_eq_some h
      have hec : e.c = p := by have hs := List.find?_some h; exact beq_iff_eq.mp hs
      have hce := hall e hemem
      simp only [checkEntry1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hce
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hkall⟩, _⟩, _⟩, _⟩ := hce
      have hks := List.all_eq_true.mp hkall k (List.mem_range.mpr hk)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hks
      have hhi := hks.1
      rw [hec] at hhi
      have hcast : ((e.vec.getD k 0 * (p - 1) : ℕ) : ℚ) ≤ (((p + 1) * D0 : ℕ) : ℚ) := by
        exact_mod_cast hhi
      have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] at hcast
      rw [div_le_div_iff₀ (by norm_num [D0] : (0 : ℚ) < D0) (by linarith)]
      exact hcast
    · exact le_refl _

private lemma beta1_base {forbid : List ℕ} {tbl : List Entry1}
    (hall : ∀ e ∈ tbl, checkEntry1 forbid tbl e = true)
    {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p : ℚ) ≤ beta1 tbl p ((p + 1).factorization 3) := by
  unfold beta1
  cases h : tbl.find? (fun e => e.c == p) with
  | none =>
    dsimp only
    rw [if_neg (Nat.lt_irrefl _)]
    exact one_add_le_B hp.two_le
  | some e =>
    dsimp only
    split_ifs with hk
    · have hemem : e ∈ tbl := List.mem_of_find?_eq_some h
      have hec : e.c = p := by have hs := List.find?_some h; exact beq_iff_eq.mp hs
      have hce := hall e hemem
      simp only [checkEntry1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hce
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hmod1⟩, hmod2⟩, hkall⟩, _⟩, _⟩, _⟩ := hce
      rw [hec] at hmod1 hmod2 hkall
      have hv : (p + 1).factorization 3 = e.v := eq_factorization_three (by omega) hmod1 hmod2
      have hks := List.all_eq_true.mp hkall ((p + 1).factorization 3) (List.mem_range.mpr hk)
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hks
      have hlo : (p + 1) * D0 ≤ p * e.vec.getD ((p + 1).factorization 3) 0 := by
        rcases hks.2 with hlt | hle
        · omega
        · exact hle
      have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
      have h1p : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by field_simp
      rw [h1p, div_le_div_iff₀ hpq (by norm_num [D0] : (0 : ℚ) < D0)]
      have hcast : (((p + 1) * D0 : ℕ) : ℚ) ≤ ((p * e.vec.getD ((p + 1).factorization 3) 0 : ℕ) : ℚ) := by
        exact_mod_cast hlo
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
      linarith
    · exact one_add_le_B hp.two_le

-- Check step for tbl (allowing an optional head override ov whose c has no prime divisor > 3 of c+1)
private lemma beta1_step {forbid : List ℕ} {tblChild tbl : List Entry1}
    (hchild : ∀ e ∈ tblChild, checkEntry1 forbid tblChild e = true)
    (htbl_ok : ∀ e ∈ tbl, checkEntry1 forbid tblChild e = true)
    (hfind_agree : ∀ p : ℕ, (∃ c, c.Prime ∧ 3 < c ∧ c ∣ p + 1) →
      tbl.find? (fun e => e.c == p) = tblChild.find? (fun e => e.c == p))
    {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hforb_mem : ∀ p ∈ R, ∀ f ∈ forbid, p ≠ f)
    (hforb_dvd : ∀ p ∈ R, ∀ f ∈ forbid, ¬ f ∣ p + 1)
    (hsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ R, ¬ c * c ∣ p + 1)
    {p c k : ℕ} (hp : p ∈ R) (hc : c ∈ R) (hcd : c ∣ p + 1) (hvk : (p + 1).factorization 3 ≤ k)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') :
    (1 + 1 / (c : ℚ)) * beta1 tbl p k ≤ beta1 tbl c ((c + 1).factorization 3 + k) := by
  have hcgt3 : 3 < c := by have := (hR c hc).1.two_le; have := (hR c hc).2.1; have := (hR c hc).2.2; omega
  have h2le : 2 * c ≤ p + 1 := two_mul_le (hR c hc).1 (hR c hc).2.1 (hR p hp).1 (hR p hp).2.1 hcd
  have hBstep_fallback : (1 + 1 / (c : ℚ)) * beta1 tbl p k ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
    have h0 : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
    have hpb : beta1 tbl p k ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      have hag := hfind_agree p ⟨c, (hR c hc).1, hcgt3, hcd⟩
      have heq : beta1 tbl p k = beta1 tblChild p k := by simp [beta1, hag]
      rw [heq]
      exact beta1_le_B hchild (hR p hp).1.two_le k
    exact (mul_le_mul_of_nonneg_left hpb h0).trans (B_step (hR c hc).1.two_le h2le)
  set K := (c + 1).factorization 3 + k
  by_cases hK8 : K < 8
  · cases hfind : tbl.find? (fun e => e.c == c) with
    | none =>
      have hbc : beta1 tbl c K = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
        unfold beta1; rw [hfind]; dsimp only; exact if_neg (by omega)
      rw [hbc]
      exact hBstep_fallback
    | some e =>
      have hbc : beta1 tbl c K = (e.vec.getD K 0 : ℚ) / (D0 : ℚ) := by
        unfold beta1; rw [hfind]; dsimp only; exact if_pos hK8
      rw [hbc]
      have hemem : e ∈ tbl := List.mem_of_find?_eq_some hfind
      have hec : e.c = c := by have hs := List.find?_some hfind; exact beq_iff_eq.mp hs
      have hce := htbl_ok e hemem
      simp only [checkEntry1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hce
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hMpos⟩, _⟩, hmod1⟩, hmod2⟩, _⟩, hallM⟩, hallms⟩, ⟨hpM1, htail⟩⟩ := hce
      rw [hec] at hmod1 hmod2 hallM hallms hpM1 htail
      have hv : (c + 1).factorization 3 = e.v := eq_factorization_three (by omega) hmod1 hmod2
      have h2p : 2 ∣ p + 1 := by
        rcases (hR p hp).1.eq_two_or_odd with h | h
        · exact absurd h (hR p hp).2.1
        · omega
      have hcop : Nat.Coprime 2 c :=
        (Nat.coprime_primes Nat.prime_two (hR c hc).1).mpr (Ne.symm (hR c hc).2.1)
      obtain ⟨m, hm⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2p hcd
      have hm_eq : p + 1 = 2 * m * c := by linarith
      have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero, zero_mul] at hm_eq; exact Nat.succ_ne_zero _ hm_eq
      have hcq : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (hR c hc).1.pos
      have h1c : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / (c : ℚ) := by field_simp
      by_cases hmM : m < e.M
      · have hspec := List.all_eq_true.mp hallM m (List.mem_range.mpr hmM)
        simp only [Bool.or_eq_true, beq_iff_eq] at hspec
        rcases hspec with (hm0 | hmem_ms) | hbad
        · omega
        · have hms_spec := List.all_eq_true.mp hallms m (List.contains_iff_mem.mp hmem_ms)
          have hKspec := List.all_eq_true.mp hms_spec K (List.mem_range.mpr hK8)
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hKspec
          have hp_eq : 2 * m * c - 1 = p := by omega
          have hrem : K - e.v = k := by omega
          have hnotlt : ¬ K < e.v := by omega
          have hbody := hKspec.resolve_left hnotlt
          rw [hp_eq, hrem] at hbody
          have hag := hfind_agree p ⟨c, (hR c hc).1, hcgt3, hcd⟩
          cases hpf : tblChild.find? (fun ep => ep.c == p) with
          | some ep =>
            rw [hpf] at hbody
            simp only [decide_eq_true_eq] at hbody
            have hk8 : k < 8 := by omega
            have hβp : beta1 tbl p k = (ep.vec.getD k 0 : ℚ) / (D0 : ℚ) := by
              unfold beta1; rw [hag, hpf]; dsimp only; exact if_pos hk8
            rw [hβp, h1c, div_mul_div_comm, div_le_div_iff₀ (mul_pos hcq (by norm_num [D0] : (0 : ℚ) < D0)) (by norm_num [D0] : (0 : ℚ) < D0)]
            have hcast : (((c + 1) * ep.vec.getD k 0 : ℕ) : ℚ) ≤ ((c * e.vec.getD K 0 : ℕ) : ℚ) := by
              exact_mod_cast hbody
            simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
            have hDpos : (0 : ℚ) < D0 := by norm_num [D0]
            nlinarith
          | none =>
            rw [hpf] at hbody
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
            rcases hbody with h3dvd | ⟨hp1, hineq⟩
            · exfalso
              have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)).mp
                (Nat.dvd_of_mod_eq_zero h3dvd)
              omega
            · have hβp : beta1 tbl p k = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
                unfold beta1; rw [hag, hpf]; dsimp only; exact if_neg (by omega)
              rw [hβp, h1c, div_mul_div_comm]
              have hpm1q : (0 : ℚ) < (p : ℚ) - 1 := by
                have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hR p hp).1.two_le
                linarith
              rw [div_le_div_iff₀ (mul_pos hcq hpm1q) (by norm_num [D0] : (0 : ℚ) < D0)]
              have hcast : (((c + 1) * (p + 1) * D0 : ℕ) : ℚ) ≤ ((c * (p - 1) * e.vec.getD K 0 : ℕ) : ℚ) := by
                exact_mod_cast hineq
              have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] at hcast
              linarith
        · exact absurd (not_valid_of_badM hbad (hR p hp).1 (hforb_mem p hp) (hforb_dvd p hp)
            (hsq c (hR c hc).1 (hR c hc).2.1 (hR c hc).2.2 p hp) hm_eq hmin) id
      · have hmge : e.M ≤ m := by omega
        set pM := 2 * e.M * c - 1
        have hpge : pM ≤ p := by
          have : 2 * e.M * c ≤ 2 * m * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 hmge)
          omega
        have hag := hfind_agree p ⟨c, (hR c hc).1, hcgt3, hcd⟩
        have hβp : beta1 tbl p k ≤ ((pM : ℚ) + 1) / ((pM : ℚ) - 1) := by
          have heq : beta1 tbl p k = beta1 tblChild p k := by simp [beta1, hag]
          rw [heq]
          exact (beta1_le_B hchild (hR p hp).1.two_le k).trans (frac_anti (by omega) hpge)
        have h1c_nn : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
        refine (mul_le_mul_of_nonneg_left hβp h1c_nn).trans ?_
        have hKspec := List.all_eq_true.mp htail K (List.mem_range.mpr hK8)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hKspec
        have hineq := hKspec.resolve_left (by omega)
        rw [h1c, div_mul_div_comm]
        have hpM1q : (0 : ℚ) < (pM : ℚ) - 1 := by
          have : (2 : ℚ) ≤ (pM : ℚ) := by exact_mod_cast (by omega : 2 ≤ pM)
          linarith
        rw [div_le_div_iff₀ (mul_pos hcq hpM1q) (by norm_num [D0] : (0 : ℚ) < D0)]
        have hcast : (((c + 1) * (pM + 1) * D0 : ℕ) : ℚ) ≤ ((c * (pM - 1) * e.vec.getD K 0 : ℕ) : ℚ) := by
          exact_mod_cast hineq
        have hsub : ((pM - 1 : ℕ) : ℚ) = (pM : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] at hcast
        linarith
  · have hbc : beta1 tbl c K = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      unfold beta1
      cases tbl.find? (fun e => e.c == c) with
      | none => dsimp only; exact if_neg (by omega)
      | some e => dsimp only; exact if_neg hK8
    rw [hbc]
    exact hBstep_fallback

-- Knapsack DP checker for Phase 1
private def lookupVec (tbl : List Entry1) (q : ℕ) : List ℕ :=
  match tbl.find? (fun e => e.c == q) with
  | some e => e.vec
  | none => List.replicate 8 0

private def dpStepOne (vec dp : List ℕ) (k : ℕ) : ℕ :=
  (List.range (k + 1)).foldl (fun acc ku =>
    let vku := vec.getD ku 0
    if vku == 0 then acc
    else
      let cand := (dp.getD (k - ku) 0 * vku + D0 - 1) / D0
      max acc cand) (dp.getD k 0)

private def dpStep (vec dp : List ℕ) : List ℕ :=
  (List.range 8).map (fun k => dpStepOne vec dp k)

private def dpRun (tbl : List Entry1) (leaves : List ℕ) : List ℕ :=
  leaves.foldr (fun q dp => dpStep (lookupVec tbl q) dp) (List.replicate 8 1000489)

private def checkDP (tbl : List Entry1) (leaves : List ℕ) : Bool :=
  let dp := dpRun tbl leaves
  (List.range 8).all (fun k =>
    decide (dp.getD k 0 * 1201 ^ (7 - k) * 1000 < 1601 * D0 * 1199 ^ (7 - k)))

private lemma dpStepOne_ge_self (vec dp : List ℕ) (k : ℕ) :
    dp.getD k 0 ≤ dpStepOne vec dp k := by
  unfold dpStepOne
  have aux : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl (fun acc ku =>
      let vku := vec.getD ku 0
      if vku == 0 then acc
      else max acc ((dp.getD (k - ku) 0 * vku + D0 - 1) / D0)) acc := by
    intro l
    induction l with
    | nil => intro acc; exact le_refl acc
    | cons a l ih =>
      intro acc
      simp only [List.foldl_cons]
      refine le_trans ?_ (ih _)
      split_ifs
      · exact le_refl acc
      · exact le_max_left _ _
  exact aux _ _

private lemma dpStepOne_ge_mul (vec dp : List ℕ) {k ku : ℕ} (hku : ku ≤ k)
    (hv : vec.getD ku 0 ≠ 0) :
    (dp.getD (k - ku) 0 * vec.getD ku 0 + D0 - 1) / D0 ≤ dpStepOne vec dp k := by
  unfold dpStepOne
  have hmem : ku ∈ List.range (k + 1) := List.mem_range.mpr (by omega)
  have aux : ∀ (l : List ℕ) (acc : ℕ), ku ∈ l →
      (dp.getD (k - ku) 0 * vec.getD ku 0 + D0 - 1) / D0 ≤
      l.foldl (fun acc x =>
        let vx := vec.getD x 0
        if vx == 0 then acc
        else max acc ((dp.getD (k - x) 0 * vx + D0 - 1) / D0)) acc := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a l ih =>
      intro acc h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hl
      · rw [if_neg (by intro h0; exact hv (beq_iff_eq.mp h0))]
        have hge : ∀ (l' : List ℕ) (x : ℕ), x ≤ l'.foldl (fun acc y =>
            let vy := vec.getD y 0
            if vy == 0 then acc
            else max acc ((dp.getD (k - y) 0 * vy + D0 - 1) / D0)) x := by
          intro l'
          induction l' with
          | nil => intro x; exact le_refl x
          | cons b l' ih' =>
            intro x; simp only [List.foldl_cons]
            refine le_trans ?_ (ih' _)
            split_ifs
            · exact le_refl x
            · exact le_max_left _ _
        exact (le_max_right _ _).trans (hge l _)
      · exact ih _ hl
  exact aux _ _ hmem

private lemma dpStep_getD_self (vec dp : List ℕ) {k : ℕ} (hk : k < 8) :
    dp.getD k 0 ≤ (dpStep vec dp).getD k 0 := by
  have hget : (dpStep vec dp).getD k 0 = dpStepOne vec dp k := by
    simp [dpStep, List.getD_eq_getElem?_getD, hk]
  rw [hget]
  exact dpStepOne_ge_self vec dp k

private lemma dpStep_getD_mul (vec dp : List ℕ) {kp ku : ℕ} (hsum : kp + ku < 8)
    (hv : vec.getD ku 0 ≠ 0) :
    ((dp.getD kp 0 : ℚ) / (D0 : ℚ)) * ((vec.getD ku 0 : ℚ) / (D0 : ℚ)) ≤
      ((dpStep vec dp).getD (kp + ku) 0 : ℚ) / (D0 : ℚ) := by
  have hget : (dpStep vec dp).getD (kp + ku) 0 = dpStepOne vec dp (kp + ku) := by
    simp [dpStep, List.getD_eq_getElem?_getD, hsum]
  rw [hget]
  have hnat := dpStepOne_ge_mul vec dp (k := kp + ku) (ku := ku) (by omega) hv
  rw [Nat.add_sub_cancel] at hnat
  have hDpos : (0 : ℚ) < D0 := by norm_num [D0]
  have hceil : (dp.getD kp 0 : ℚ) * (vec.getD ku 0 : ℚ) ≤
      (((dp.getD kp 0 * vec.getD ku 0 + D0 - 1) / D0 : ℕ) : ℚ) * (D0 : ℚ) := by
    have h1 : dp.getD kp 0 * vec.getD ku 0 ≤
        ((dp.getD kp 0 * vec.getD ku 0 + D0 - 1) / D0) * D0 := by
      have hmod := Nat.div_add_mod (dp.getD kp 0 * vec.getD ku 0 + D0 - 1) D0
      rw [mul_comm] at hmod
      have hlt := Nat.mod_lt (dp.getD kp 0 * vec.getD ku 0 + D0 - 1) (by decide : 0 < D0)
      have hD0 : 1 ≤ D0 := by decide
      omega
    exact_mod_cast h1
  have hle : (((dp.getD kp 0 * vec.getD ku 0 + D0 - 1) / D0 : ℕ) : ℚ) ≤
      (dpStepOne vec dp (kp + ku) : ℚ) := by exact_mod_cast hnat
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hDpos hDpos) hDpos]
  nlinarith

private lemma dp_foldr_sound (tbl : List Entry1) (K : ℕ → ℕ) :
    ∀ (leaves : List ℕ) (S : Finset ℕ),
      leaves.Nodup →
      S ⊆ leaves.toFinset →
      (∑ q ∈ S, K q < 8) →
      (∀ q ∈ S, 0 ≤ beta1 tbl q (K q)) →
      (∀ q ∈ S, beta1 tbl q (K q) ≤ ((lookupVec tbl q).getD (K q) 0 : ℚ) / (D0 : ℚ)) →
      ((1000489 : ℚ) / (D0 : ℚ)) * (∏ q ∈ S, beta1 tbl q (K q)) ≤
        ((dpRun tbl leaves).getD (∑ q ∈ S, K q) 0 : ℚ) / (D0 : ℚ) := by
  intro leaves
  induction leaves with
  | nil =>
    intro S _ hsub _ _ _
    have hS : S = ∅ := Finset.subset_empty.mp (by simpa using hsub)
    subst hS
    simp [dpRun]
  | cons a l ih =>
    intro S hnodup hsub hsum hKnn hble
    rw [List.nodup_cons] at hnodup
    obtain ⟨hanot, hlnodup⟩ := hnodup
    change ((1000489 : ℚ) / (D0 : ℚ)) * (∏ q ∈ S, beta1 tbl q (K q)) ≤
      ((dpStep (lookupVec tbl a) (dpRun tbl l)).getD (∑ q ∈ S, K q) 0 : ℚ) / (D0 : ℚ)
    by_cases haS : a ∈ S
    · set S' := S.erase a
      have hsub' : S' ⊆ l.toFinset := by
        intro x hx
        have hxS := Finset.mem_of_mem_erase hx
        have hxa := Finset.ne_of_mem_erase hx
        have := hsub hxS
        simp only [List.toFinset_cons, Finset.mem_insert] at this
        exact this.resolve_left hxa
      have hsum_eq : ∑ q ∈ S, K q = ∑ q ∈ S', K q + K a := by
        rw [add_comm]; exact (Finset.add_sum_erase S K haS).symm
      have hsum' : ∑ q ∈ S', K q < 8 := by omega
      have hih := ih S' hlnodup hsub' hsum'
        (fun q hq => hKnn q (Finset.mem_of_mem_erase hq))
        (fun q hq => hble q (Finset.mem_of_mem_erase hq))
      have hba := hble a haS
      have hprod_eq : ∏ q ∈ S, beta1 tbl q (K q) = (∏ q ∈ S', beta1 tbl q (K q)) * beta1 tbl a (K a) := by
        rw [mul_comm]; exact (Finset.mul_prod_erase S (fun q => beta1 tbl q (K q)) haS).symm
      by_cases hva0 : (lookupVec tbl a).getD (K a) 0 = 0
      · have hba0 : beta1 tbl a (K a) = 0 := by
          have hle0 : beta1 tbl a (K a) ≤ 0 := by
            rw [hva0] at hba
            simpa using hba
          linarith [hKnn a haS]
        rw [hprod_eq, hba0, mul_zero, mul_zero]
        positivity
      · rw [hprod_eq, ← mul_assoc, hsum_eq]
        have hmul := mul_le_mul hih hba (hKnn a haS) (by positivity)
        exact hmul.trans (dpStep_getD_mul (lookupVec tbl a) (dpRun tbl l) (by omega) hva0)
    · have hsub' : S ⊆ l.toFinset := by
        intro x hx
        have := hsub hx
        simp only [List.toFinset_cons, Finset.mem_insert] at this
        exact this.resolve_left (fun h => haS (h ▸ hx))
      have hih := ih S hlnodup hsub' hsum hKnn hble
      have hstep : ((dpRun tbl l).getD (∑ q ∈ S, K q) 0 : ℚ) / (D0 : ℚ) ≤
          ((dpStep (lookupVec tbl a) (dpRun tbl l)).getD (∑ q ∈ S, K q) 0 : ℚ) / (D0 : ℚ) := by
        apply div_le_div_of_nonneg_right _ (by norm_num [D0] : (0 : ℚ) ≤ D0)
        exact_mod_cast dpStep_getD_self (lookupVec tbl a) (dpRun tbl l) hsum
      exact hih.trans hstep

private def baseForbid : List ℕ := [7, 17, 19, 67, 83, 331, 661]
private def smallLeaves : List ℕ := [31, 127, 5, 11, 23, 47, 53, 71, 107, 191, 383, 431, 647, 863, 971, 1151]
private def p2Forbid : List ℕ := [3, 5, 7, 11, 17, 19, 31, 67, 83, 331, 661]

private def checkSmallLeaves : Bool :=
  (List.range 1200).all (fun q =>
    isComp q || decide (q ≤ 3) || baseForbid.contains q ||
    (strip23 20 (q + 1) != 1) || ((q + 1) % 3 != 0) || smallLeaves.contains q)

set_option maxRecDepth 25000 in
private lemma check_smallLeaves : checkSmallLeaves = true := by decide

-- Phase 2 structures and checkers
private structure Entry2 where
  c : ℕ
  M : ℕ
  ms : List ℕ
  b : ℕ

private def checkEntry2 (forbid : List ℕ) (tbl : List Entry2) (e : Entry2) : Bool :=
  let c := e.c
  let pM := 2 * e.M * c - 1
  decide (3 < c) && decide (0 < e.M) &&
  decide ((c + 1) * D0 ≤ c * e.b) &&
  decide (e.b * (c - 1) ≤ (c + 1) * D0) &&
  (List.range e.M).all (fun m => (m == 0) || e.ms.contains m || badM forbid c m) &&
  e.ms.all (fun m =>
    let p := 2 * m * c - 1
    match tbl.find? (fun ep => ep.c == p) with
    | some ep => decide ((c + 1) * ep.b ≤ c * e.b)
    | none => decide (1 < p) && decide ((c + 1) * (p + 1) * D0 ≤ c * (p - 1) * e.b)) &&
  (decide (1 < pM) && decide ((c + 1) * (pM + 1) * D0 ≤ c * (pM - 1) * e.b))

private def checkTable2 (forbid : List ℕ) (tbl : List Entry2) : Bool :=
  tbl.all (fun e => checkEntry2 forbid tbl e)

private def beta2 (tbl : List Entry2) (p : ℕ) : ℚ :=
  if p == 5 then (6 / 5 : ℚ) * (match tbl.find? (fun e => e.c == 29) with | some e => (e.b : ℚ) / (D0 : ℚ) | none => 30 / 28)
  else if p == 11 then (12 / 11 : ℚ) * (match tbl.find? (fun e => e.c == 43) with | some e => (e.b : ℚ) / (D0 : ℚ) | none => 44 / 42)
  else if p == 31 then (32 / 31 : ℚ) * (match tbl.find? (fun e => e.c == 61) with | some e => (e.b : ℚ) / (D0 : ℚ) | none => 62 / 60)
  else match tbl.find? (fun e => e.c == p) with
    | some e => (e.b : ℚ) / (D0 : ℚ)
    | none => ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def tbl1 : List Entry1 := [
  ⟨5, 1, 40, [3, 6, 8, 9, 11, 18, 23, 24, 27, 36, 39], [0, 1227820, 1244242, 1252176, 1252176, 1252176, 1252176, 1252176]⟩,
  ⟨11, 1, 40, [2, 6, 9, 12, 26, 27, 39], [0, 1116930, 1121169, 1121351, 1121351, 1121351, 1121351, 1121351]⟩,
  ⟨23, 1, 40, [3, 8, 18, 24, 32], [0, 1047929, 1054948, 1054948, 1054948, 1054948, 1054948, 1054948]⟩,
  ⟨29, 1, 40, [3, 6, 8, 9, 36], [0, 1036868, 1043480, 1043480, 1043480, 1043480, 1043480, 1043480]⟩,
  ⟨31, 0, 40, [1, 9, 12, 16, 24, 37], [1051480, 1051697, 1051697, 1051697, 1051697, 1051697, 1051697, 1051697]⟩,
  ⟨43, 0, 40, [3, 9, 12, 24], [1023852, 1027738, 1027905, 1027905, 1027905, 1027905, 1027905, 1027905]⟩,
  ⟨47, 1, 40, [3, 6, 8], [0, 1022980, 1026740, 1026740, 1026740, 1026740, 1026740, 1026740]⟩,
  ⟨53, 3, 30, [2, 3, 9, 18, 24, 27], [0, 0, 0, 1026293, 1026537, 1026537, 1026537, 1026537]⟩,
  ⟨59, 1, 30, [3, 9], [0, 1017525, 1020193, 1020193, 1020193, 1020193, 1020193, 1020193]⟩,
  ⟨61, 0, 30, [4, 9, 16, 24], [1018621, 1018831, 1018831, 1018831, 1018831, 1018831, 1018831, 1018831]⟩,
  ⟨71, 2, 30, [2, 9, 24, 27], [0, 0, 1017909, 1018869, 1018869, 1018869, 1018869, 1018869]⟩,
  ⟨79, 0, 30, [1, 4, 6, 18], [1023183, 1023457, 1023457, 1023457, 1023457, 1023457, 1023457, 1023457]⟩,
  ⟨89, 2, 30, [8, 9, 18, 24], [0, 0, 1012659, 1012659, 1012659, 1012659, 1012659, 1012659]⟩,
  ⟨107, 3, 30, [3, 6, 18], [0, 0, 0, 1009661, 1011119, 1011185, 1011185, 1011185]⟩,
  ⟨109, 0, 30, [3, 6, 18, 24], [1009484, 1010915, 1011238, 1011238, 1011238, 1011238, 1011238, 1011238]⟩,
  ⟨127, 0, 30, [3, 6, 27], [1008139, 1009365, 1009365, 1009365, 1009365, 1009365, 1009365, 1009365]⟩,
  ⟨131, 1, 30, [2, 6, 9, 24], [0, 1009803, 1010206, 1010206, 1010206, 1010206, 1010206, 1010206]⟩,
  ⟨137, 1, 30, [2, 3, 18], [0, 1010991, 1010991, 1010991, 1010991, 1010991, 1010991, 1010991]⟩,
  ⟨157, 0, 15, [1, 3, 12], [1010393, 1010663, 1010663, 1010663, 1010663, 1010663, 1010663, 1010663]⟩,
  ⟨173, 1, 15, [2, 8], [0, 1008697, 1008697, 1008697, 1008697, 1008697, 1008697, 1008697]⟩,
  ⟨179, 2, 15, [9], [0, 0, 1005962, 1005962, 1006213, 1006213, 1006213, 1006213]⟩,
  ⟨191, 1, 15, [12], [0, 1005587, 1005675, 1005675, 1005675, 1005675, 1005675, 1005675]⟩,
  ⟨197, 2, 15, [2, 3], [0, 0, 1006514, 1006781, 1006781, 1006781, 1006781, 1006781]⟩,
  ⟨211, 0, 15, [1, 6, 9], [1007287, 1007527, 1007527, 1007527, 1007527, 1007527, 1007527, 1007527]⟩,
  ⟨229, 0, 15, [1, 3, 4], [1006713, 1007300, 1007300, 1007300, 1007300, 1007300, 1007300, 1007300]⟩,
  ⟨239, 1, 15, [3, 8], [0, 1004711, 1005587, 1005587, 1005587, 1005587, 1005587, 1005587]⟩,
  ⟨257, 1, 15, [6, 8], [0, 1004380, 1004543, 1004543, 1004543, 1004543, 1004543, 1004543]⟩,
  ⟨263, 1, 15, [2, 9, 12], [0, 1005715, 1005715, 1005715, 1005715, 1005715, 1005715, 1005715]⟩,
  ⟨269, 3, 15, [3], [0, 0, 0, 1003967, 1004964, 1004964, 1004964, 1004964]⟩,
  ⟨281, 1, 15, [2, 6], [0, 1005349, 1005349, 1005349, 1005349, 1005349, 1005349, 1005349]⟩,
  ⟨283, 0, 15, [3, 12], [1003771, 1004718, 1004718, 1004718, 1004718, 1004718, 1004718, 1004718]⟩,
  ⟨313, 0, 15, [3, 4], [1003998, 1004266, 1004266, 1004266, 1004266, 1004266, 1004266, 1004266]⟩,
  ⟨317, 1, 15, [3, 6, 12], [0, 1003366, 1004211, 1004211, 1004211, 1004211, 1004211, 1004211]⟩,
  ⟨347, 1, 15, [3], [0, 1003075, 1003847, 1003847, 1003847, 1003847, 1003847, 1003847]⟩,
  ⟨353, 1, 15, [8, 9], [0, 1003189, 1003189, 1003189, 1003189, 1003189, 1003189, 1003189]⟩,
  ⟨359, 2, 15, [3, 8], [0, 0, 1003136, 1003719, 1003719, 1003719, 1003719, 1003719]⟩,
  ⟨367, 0, 15, [1, 12], [1004265, 1004550, 1004550, 1004550, 1004550, 1004550, 1004550, 1004550]⟩,
  ⟨383, 1, 15, [2, 3], [0, 1003923, 1003923, 1003923, 1003923, 1003923, 1003923, 1003923]⟩,
  ⟨389, 1, 15, [3, 9], [0, 1002743, 1003431, 1003431, 1003431, 1003431, 1003431, 1003431]⟩,
  ⟨421, 0, 15, [6, 9, 12], [1002535, 1002774, 1002774, 1002774, 1002774, 1002774, 1002774, 1002774]⟩,
  ⟨431, 3, 15, [2, 6, 9, 12], [0, 0, 0, 1003485, 1003485, 1003485, 1003485, 1003485]⟩,
  ⟨457, 0, 15, [3, 6], [1002335, 1002920, 1002920, 1002920, 1002920, 1002920, 1002920, 1002920]⟩,
  ⟨463, 0, 15, [3], [1002305, 1002883, 1002883, 1002883, 1002883, 1002883, 1002883, 1002883]⟩,
  ⟨487, 0, 15, [6], [1002191, 1002398, 1002398, 1002398, 1002398, 1002398, 1002398, 1002398]⟩,
  ⟨521, 2, 8, [2], [0, 0, 1002883, 1002883, 1002883, 1002883, 1002883, 1002883]⟩,
  ⟨523, 0, 8, [3], [1002152, 1002552, 1002552, 1002552, 1002552, 1002552, 1002552, 1002552]⟩,
  ⟨557, 2, 8, [], [0, 0, 1002021, 1002021, 1002021, 1002021, 1002021, 1002021]⟩,
  ⟨563, 1, 8, [2], [0, 1002667, 1002667, 1002667, 1002667, 1002667, 1002667, 1002667]⟩,
  ⟨571, 0, 8, [4], [1002192, 1002192, 1002192, 1002192, 1002192, 1002192, 1002192, 1002192]⟩,
  ⟨593, 3, 8, [2, 3], [0, 0, 0, 1002532, 1002532, 1002532, 1002532, 1002532]⟩,
  ⟨631, 0, 8, [], [1001784, 1001784, 1001784, 1001784, 1001784, 1001784, 1001784, 1001784]⟩,
  ⟨641, 1, 8, [6], [0, 1001756, 1001822, 1001822, 1001822, 1001822, 1001822, 1001822]⟩,
  ⟨647, 4, 8, [3], [0, 0, 0, 0, 1001740, 1002063, 1002063, 1002063]⟩,
  ⟨653, 1, 8, [3], [0, 1001724, 1002044, 1002044, 1002044, 1002044, 1002044, 1002044]⟩,
  ⟨733, 0, 8, [3], [1001536, 1001820, 1001820, 1001820, 1001820, 1001820, 1001820, 1001820]⟩,
  ⟨743, 1, 8, [2, 3], [0, 1002021, 1002021, 1002021, 1002021, 1002021, 1002021, 1002021]⟩,
  ⟨751, 0, 8, [4, 6], [1001667, 1001667, 1001667, 1001667, 1001667, 1001667, 1001667, 1001667]⟩,
  ⟨761, 1, 8, [], [0, 1001479, 1001479, 1001479, 1001479, 1001479, 1001479, 1001479]⟩,
  ⟨773, 2, 8, [3], [0, 0, 1001456, 1001727, 1001727, 1001727, 1001727, 1001727]⟩,
  ⟨787, 0, 8, [3], [1001430, 1001696, 1001696, 1001696, 1001696, 1001696, 1001696, 1001696]⟩,
  ⟨821, 1, 8, [6], [0, 1001371, 1001423, 1001423, 1001423, 1001423, 1001423, 1001423]⟩,
  ⟨827, 2, 8, [2, 6], [0, 0, 1001815, 1001815, 1001815, 1001815, 1001815, 1001815]⟩,
  ⟨857, 1, 8, [], [0, 1001313, 1001313, 1001313, 1001313, 1001313, 1001313, 1001313]⟩,
  ⟨863, 3, 8, [], [0, 0, 0, 1001304, 1001304, 1001304, 1001304, 1001304]⟩,
  ⟨971, 5, 8, [], [0, 0, 0, 0, 0, 1001159, 1001159, 1001159]⟩,
  ⟨1151, 2, 8, [2], [0, 0, 1001305, 1001305, 1001305, 1001305, 1001305, 1001305]⟩
]

private def ov29 : Entry1 := ⟨5, 1, 40, [6, 8, 9, 11, 18, 23, 24, 27, 36, 39], [0, 1227820, 1228149, 1228149, 1228149, 1228149, 1228149, 1228149]⟩
private def ov43 : Entry1 := ⟨11, 1, 40, [6, 9, 12, 26, 27, 39], [0, 1093395, 1101604, 1102043, 1102043, 1102043, 1102043, 1102043]⟩
private def ov61 : Entry1 := ⟨31, 0, 40, [9, 12, 16, 24, 37], [1034345, 1034345, 1034345, 1034345, 1034345, 1034345, 1034345, 1034345]⟩

private def tbl2 : List Entry2 := [
  ⟨23, 160, [8, 32, 47, 53, 59, 89, 113, 137], 1047779⟩,
  ⟨29, 120, [8, 41, 86, 101, 113], 1036763⟩,
  ⟨43, 160, [64, 73, 79, 139, 142], 1023583⟩,
  ⟨47, 120, [8, 71], 1022819⟩,
  ⟨61, 120, [4, 16, 97, 109], 1018613⟩,
  ⟨71, 160, [2, 89, 101, 107, 146, 149], 1017741⟩,
  ⟨127, 120, [], 1007941⟩,
  ⟨283, 50, [], 1003605⟩,
  ⟨367, 50, [1, 16], 1004121⟩,
  ⟨463, 50, [], 1002204⟩,
  ⟨487, 50, [16], 1002183⟩,
  ⟨733, 50, [], 1001392⟩,
  ⟨751, 50, [4], 1001510⟩,
  ⟨1471, 15, [], 1000726⟩,
  ⟨1951, 15, [4], 1000642⟩,
  ⟨2161, 15, [], 1000494⟩,
  ⟨2377, 15, [], 1000449⟩,
  ⟨2437, 15, [], 1000438⟩,
  ⟨2713, 15, [], 1000394⟩,
  ⟨4093, 15, [], 1000261⟩,
  ⟨5197, 15, [], 1000206⟩,
  ⟨5503, 15, [], 1000194⟩,
  ⟨5857, 15, [], 1000183⟩,
  ⟨6007, 15, [], 1000178⟩
]

private def ov283 : Entry2 := ⟨71, 160, [89, 101, 107, 146, 149], 1014246⟩
private def ov367 : Entry2 := ⟨23, 160, [32, 47, 53, 59, 89, 113, 137], 1044236⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private lemma check_tbl1 : checkTable1 baseForbid tbl1 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2000000 in
private lemma check_ov29 : checkEntry1 (29 :: baseForbid) tbl1 ov29 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2000000 in
private lemma check_ov43 : checkEntry1 (43 :: baseForbid) tbl1 ov43 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2000000 in
private lemma check_ov61 : checkEntry1 (61 :: baseForbid) tbl1 ov61 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private lemma check_tbl2 : checkTable2 p2Forbid tbl2 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2000000 in
private lemma check_ov283 : checkEntry2 (283 :: p2Forbid) tbl2 ov283 = true := by decide

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2000000 in
private lemma check_ov367 : checkEntry2 (367 :: p2Forbid) tbl2 ov367 = true := by decide

private lemma checkEntry1_mono {f : ℕ} {forbid : List ℕ} {tbl : List Entry1} {e : Entry1}
    (h : checkEntry1 forbid tbl e = true) : checkEntry1 (f :: forbid) tbl e = true := by
  have hbad : ∀ c m, badM forbid c m = true → badM (f :: forbid) c m = true := by
    intro c m hb
    simp only [badM, Bool.or_eq_true, List.contains_cons, List.any_cons] at hb ⊢
    rcases hb with (((h1 | h2) | h3) | h4) | h5
    · left; left; left; left; exact h1
    · left; left; left; right; right; exact h2
    · left; left; right; right; exact h3
    · left; right; exact h4
    · right; exact h5
  simp only [checkEntry1, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩, h8⟩, h9⟩
  rw [List.all_eq_true] at h7 ⊢
  intro m hm
  have := h7 m hm
  simp only [Bool.or_eq_true] at this ⊢
  rcases this with (ha | hb) | hc
  · left; left; exact ha
  · left; right; exact hb
  · right; exact hbad _ _ hc

private lemma checkEntry2_mono {f : ℕ} {forbid : List ℕ} {tbl : List Entry2} {e : Entry2}
    (h : checkEntry2 forbid tbl e = true) : checkEntry2 (f :: forbid) tbl e = true := by
  have hbad : ∀ c m, badM forbid c m = true → badM (f :: forbid) c m = true := by
    intro c m hb
    simp only [badM, Bool.or_eq_true, List.contains_cons, List.any_cons] at hb ⊢
    rcases hb with (((h1 | h2) | h3) | h4) | h5
    · left; left; left; left; exact h1
    · left; left; left; right; right; exact h2
    · left; left; right; right; exact h3
    · left; right; exact h4
    · right; exact h5
  simp only [checkEntry2, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩, h6⟩, h7⟩
  rw [List.all_eq_true] at h5 ⊢
  intro m hm
  have := h5 m hm
  simp only [Bool.or_eq_true] at this ⊢
  rcases this with (ha | hb) | hc
  · left; left; exact ha
  · left; right; exact hb
  · right; exact hbad _ _ hc

private lemma ratio_from_ineq {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime)
    (hineq : 1601 * (∏ p ∈ R, p) ≤ 1000 * (∏ p ∈ R, (p + 1))) :
    (1601 : ℚ) / 1000 ≤ ∏ p ∈ R, (1 + 1 / (p : ℚ)) := by
  have hPpos : (0 : ℚ) < ∏ p ∈ R, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hR p hp).pos
  have he : ∏ p ∈ R, (1 + 1 / (p : ℚ)) = (∏ p ∈ R, ((p : ℚ) + 1)) / ∏ p ∈ R, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hR p hp).pos
    field_simp
  rw [he, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 1000) hPpos]
  have hcast : ((1601 * (∏ p ∈ R, p) : ℕ) : ℚ) ≤ ((1000 * (∏ p ∈ R, (p + 1)) : ℕ) : ℚ) := by
    exact_mod_cast hineq
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hcast
  linarith

-- Phase 1 core contradiction lemma
private lemma phase1_contra {b : ℕ} {R : Finset ℕ} {forbid : List ℕ} {tblChild tbl : List Entry1}
    {leaves : List ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hRbase : ∀ p ∈ R, ∀ f ∈ baseForbid, p ≠ f)
    (hforb_mem : ∀ p ∈ R, ∀ f ∈ forbid, p ≠ f)
    (hforb_prime : ∀ f ∈ forbid, f.Prime ∧ f ≠ 2 ∧ f ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    (hineq : 1601 * (∏ p ∈ R, p) ≤ 1000 * (∏ p ∈ R, (p + 1)))
    (hchild : ∀ e ∈ tblChild, checkEntry1 forbid tblChild e = true)
    (htbl_ok : ∀ e ∈ tbl, checkEntry1 forbid tblChild e = true)
    (hfind_agree : ∀ p : ℕ, (∃ c, c.Prime ∧ 3 < c ∧ c ∣ p + 1) →
      tbl.find? (fun e => e.c == p) = tblChild.find? (fun e => e.c == p))
    (hnodup : leaves.Nodup)
    (hleaves_cover : ∀ q ∈ smallLeaves, q ∈ R → q ∈ leaves)
    (hleaves_tbl : ∀ q ∈ leaves, ∃ e, tbl.find? (fun ep => ep.c == q) = some e)
    (hdp : checkDP tbl leaves = true) :
    False := by
  obtain ⟨hmem, huniq, hsq, hv3sum⟩ := div_facts hR hdiv
  have hforb_dvd : ∀ p ∈ R, ∀ f ∈ forbid, ¬ f ∣ p + 1 := fun p hp f hf hd =>
    hforb_mem f (hmem f (hforb_prime f hf).1 (hforb_prime f hf).2.1 (hforb_prime f hf).2.2 p hp hd) f hf rfl
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hg1 : ∀ p ∈ R, g p ∈ R → g p ≠ 1 := fun p _ h h1 => by
    have := (hR _ h).1; rw [h1] at this; exact Nat.not_prime_one this
  have hgR : ∀ p ∈ R, g p ≠ 1 → g p ∈ R := fun p hp h => by
    have hc := (hg p).2.2.1 h
    exact hmem _ hc.1 hc.2.1 (fun h3 => hc.2.2 (Finset.mem_singleton.mpr h3)) p hp (hg p).1
  obtain ⟨K, hKsum, hKv, hKprod⟩ := path_bound_3 g (fun p => (p + 1).factorization 3) (beta1 tbl)
    R.card R rfl
    (fun p hp => (hR p hp).1.pos)
    (fun p hp hgp => by
      have hc := (hg p).2.2.1 (hg1 p hp hgp)
      have := two_mul_le hc.1 hc.2.1 (hR p hp).1 (hR p hp).2.1 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' hgp heq => by
      have hc := (hg p).2.2.1 (hg1 p hp hgp)
      exact huniq _ hc.1 hc.2.1 (fun h3 => hc.2.2 (Finset.mem_singleton.mpr h3)) p hp p' hp'
        (hg p).1 (heq ▸ (hg p').1))
    (fun p hp k => beta1_nonneg (hR p hp).1.two_le k)
    (fun p hp => by
      have hce_all : ∀ e ∈ tbl, checkEntry1 forbid tblChild e = true := htbl_ok
      -- Prove 1 + 1/p <= beta1 tbl p (v p) directly from htbl_ok
      unfold beta1
      cases h : tbl.find? (fun e => e.c == p) with
      | none => dsimp only; rw [if_neg (Nat.lt_irrefl _)]; exact one_add_le_B (hR p hp).1.two_le
      | some e =>
        dsimp only
        split_ifs with hk
        · have hemem := List.mem_of_find?_eq_some h
          have hec : e.c = p := by have hs := List.find?_some h; exact beq_iff_eq.mp hs
          have hce := hce_all e hemem
          simp only [checkEntry1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hce
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hmod1⟩, hmod2⟩, hkall⟩, _⟩, _⟩, _⟩ := hce
          rw [hec] at hmod1 hmod2 hkall
          have hv := eq_factorization_three (by omega : p + 1 ≠ 0) hmod1 hmod2
          have hks := List.all_eq_true.mp hkall ((p + 1).factorization 3) (List.mem_range.mpr hk)
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hks
          have hlo : (p + 1) * D0 ≤ p * e.vec.getD ((p + 1).factorization 3) 0 := by
            rcases hks.2 with hlt | hle
            · omega
            · exact hle
          have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hR p hp).1.pos
          have h1p : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by field_simp
          rw [h1p, div_le_div_iff₀ hpq (by norm_num [D0] : (0 : ℚ) < D0)]
          have hcast : (((p + 1) * D0 : ℕ) : ℚ) ≤ ((p * e.vec.getD ((p + 1).factorization 3) 0 : ℕ) : ℚ) := by
            exact_mod_cast hlo
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
          linarith
        · exact one_add_le_B (hR p hp).1.two_le)
    (fun p hp k hgp hvk => by
      have hc := (hg p).2.2.1 (hg1 p hp hgp)
      exact beta1_step hchild htbl_ok hfind_agree hR hforb_mem hforb_dvd hsq hp hgp (hg p).1 hvk (hg p).2.2.2)
  set L := R.filter (fun q => g q ∉ R)
  have hLP : L ⊆ R := Finset.filter_subset _ _
  have hLleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    obtain ⟨hqR, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h1 : g q = 1
    · exact Finset.mem_singleton.mp ((hg q).2.1 h1 c hc hc2 hcd)
    · exact absurd (hgR q hqR h1) hgq
  have hKsum7 : ∑ q ∈ L, K q ≤ 7 := hKsum.le.trans hv3sum
  -- Partition L into L_small (L ∩ leaves.toFinset), L_mtail (v3=0, not in leaves), L_3tail (v3>=1, not in leaves)
  let L_s := L.filter (fun q => q ∈ leaves.toFinset)
  let L_rest := L.filter (fun q => q ∉ leaves.toFinset)
  let L_mtail := L_rest.filter (fun q => (q + 1).factorization 3 = 0)
  let L_3tail := L_rest.filter (fun q => (q + 1).factorization 3 ≠ 0)
  have hLpart : ∏ q ∈ L, beta1 tbl q (K q) =
      (∏ q ∈ L_s, beta1 tbl q (K q)) * (∏ q ∈ L_mtail, beta1 tbl q (K q)) *
      (∏ q ∈ L_3tail, beta1 tbl q (K q)) := by
    have h1 := (Finset.prod_filter_mul_prod_filter_not L (fun q => q ∈ leaves.toFinset) (fun q => beta1 tbl q (K q))).symm
    have h2 := (Finset.prod_filter_mul_prod_filter_not L_rest (fun q => (q + 1).factorization 3 = 0) (fun q => beta1 tbl q (K q))).symm
    rw [h1, h2, mul_assoc]
  -- Bound beta1 tbl q (K q) <= (q+1)/(q-1) for all q ∈ R
  have hbleB : ∀ q ∈ R, beta1 tbl q (K q) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    unfold beta1
    have hqq : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hR q hq).1.two_le
    cases h : tbl.find? (fun e => e.c == q) with
    | none =>
      dsimp only
      split_ifs
      · exact div_nonneg (by linarith) (by linarith)
      · exact le_refl _
    | some e =>
      dsimp only
      split_ifs with hk
      · have hemem := List.mem_of_find?_eq_some h
        have hec : e.c = q := by have hs := List.find?_some h; exact beq_iff_eq.mp hs
        have hce := htbl_ok e hemem
        simp only [checkEntry1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hce
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hkall⟩, _⟩, _⟩, _⟩ := hce
        have hks := List.all_eq_true.mp hkall (K q) (List.mem_range.mpr hk)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hks
        have hhi := hks.1
        rw [hec] at hhi
        have hcast : ((e.vec.getD (K q) 0 * (q - 1) : ℕ) : ℚ) ≤ (((q + 1) * D0 : ℕ) : ℚ) := by
          exact_mod_cast hhi
        have hsub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] at hcast
        rw [div_le_div_iff₀ (by norm_num [D0] : (0 : ℚ) < D0) (by linarith)]
        exact hcast
      · exact le_refl _
  -- Bound L_mtail <= 2048/2047 <= 1000489 / D0
  have hmtail : ∏ q ∈ L_mtail, beta1 tbl q (K q) ≤ (1000489 : ℚ) / (D0 : ℚ) := by
    have hle : ∏ q ∈ L_mtail, beta1 tbl q (K q) ≤
        ∏ q ∈ L_mtail, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod
        (fun q hq => beta1_nonneg (hR q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le _)
        (fun q hq => hbleB q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
    let βm : ℕ → ℚ := fun q => if q ∈ ({3, 7, 31, 127} : Finset ℕ) then 1 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
    have hmeq : ∏ q ∈ L_mtail, (((q : ℚ) + 1) / ((q : ℚ) - 1)) = ∏ q ∈ L_mtail, βm q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqrest := (Finset.mem_filter.mp hq).1
      have hqL := (Finset.mem_filter.mp hqrest).1
      have hqR := hLP hqL
      have hqnot : q ∉ leaves.toFinset := (Finset.mem_filter.mp hqrest).2
      have hnot4 : q ∉ ({3, 7, 31, 127} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl | rfl)
        · exact (hR 3 hqR).2.2 rfl
        · exact hRbase 7 hqR 7 (by decide) rfl
        · exact hqnot (List.mem_toFinset.mpr (hleaves_cover 31 (by decide) hqR))
        · exact hqnot (List.mem_toFinset.mpr (hleaves_cover 127 (by decide) hqR))
      dsimp only [βm]
      rw [if_neg hnot4]
    have hmb := mersenne_bound βm L_mtail
      (fun q hq => (hR q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1)
      (fun q hq => by
        have hqL := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hf0 : (q + 1).factorization 3 = 0 := (Finset.mem_filter.mp hq).2
        refine two_pow_of_no_odd_prime (fun c hc hc2 hcd => ?_)
        have hc3 := hLleaf q hqL c hc hc2 hcd
        subst hc3
        have := Nat.prime_three.factorization_pos_of_dvd (by omega : q + 1 ≠ 0) hcd
        omega)
      (fun q hq => by
        have hqR := hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hp2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hR q hqR).1.two_le
        dsimp only [βm]
        split_ifs
        · exact ⟨by norm_num, by rw [le_div_iff₀ (by linarith)]; linarith⟩
        · exact ⟨div_pos (by linarith) (by linarith), le_refl _⟩)
      (by simp [βm])
    rw [hmeq] at hle
    refine (hle.trans hmb).trans ?_
    simp only [βm, Finset.mem_insert, Finset.mem_singleton]
    norm_num [D0]
  -- Bound L_3tail <= (1201/1199)^(∑_{q ∈ L_3tail} K q)
  have h3tail : ∏ q ∈ L_3tail, beta1 tbl q (K q) ≤ ((1201 : ℚ) / 1199) ^ (∑ q ∈ L_3tail, K q) := by
    have h1 : ∀ q ∈ L_3tail, beta1 tbl q (K q) ≤ ((1201 : ℚ) / 1199) ^ (K q) := by
      intro q hq
      have hqrest := (Finset.mem_filter.mp hq).1
      have hqL := (Finset.mem_filter.mp hqrest).1
      have hqR := hLP hqL
      have hqnot : q ∉ leaves.toFinset := (Finset.mem_filter.mp hqrest).2
      have hfv : (q + 1).factorization 3 ≠ 0 := (Finset.mem_filter.mp hq).2
      have hq1200 : 1200 ≤ q := by
        by_contra hlt
        have hspec := List.all_eq_true.mp check_smallLeaves q (List.mem_range.mpr (by omega))
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hspec
        have h3d : 3 ∣ q + 1 := Nat.dvd_of_factorization_pos (by omega)
        obtain ⟨k2, j3, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 3) (by omega : q + 1 ≠ 0)
          (fun c hc hc2 hcd => hLleaf q hqL c hc hc2 hcd)
        have hkj20 : k2 + j3 ≤ 20 := by
          have h2le : 2 ^ k2 ≤ q + 1 := by
            rw [hkj]; exact Nat.le_mul_of_pos_right _ (by positivity)
          have h3le : 3 ^ j3 ≤ q + 1 := by
            rw [hkj]; exact Nat.le_mul_of_pos_left _ (by positivity)
          have hk11 : k2 ≤ 11 := by
            by_contra h
            have : 2 ^ 12 ≤ 2 ^ k2 := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have hj7 : j3 ≤ 7 := by
            by_contra h
            have : 3 ^ 8 ≤ 3 ^ j3 := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          omega
        have hstrip : strip23 20 (q + 1) = 1 := by rw [hkj]; exact strip23_pow23 20 k2 j3 hkj20
        rcases hspec with ((((hc | h3) | hbf) | hst) | hm3) | hsm
        · exact not_prime_of_isComp hc (hR q hqR).1
        · have := (hR q hqR).1.two_le; have := (hR q hqR).2.1; have := (hR q hqR).2.2; omega
        · exact hRbase q hqR q (List.contains_iff_mem.mp hbf) rfl
        · exact hst hstrip
        · exact hm3 (Nat.mod_eq_zero_of_dvd h3d)
        · exact hqnot (List.mem_toFinset.mpr (hleaves_cover q (List.contains_iff_mem.mp hsm) hqR))
      have hqle : beta1 tbl q (K q) ≤ (1201 : ℚ) / 1199 := by
        have := (hbleB q hqR).trans (frac_anti (by norm_num) hq1200)
        norm_num at this ⊢
        exact this
      have hKq1 : 1 ≤ K q := by have := hKv q hqL; omega
      have hpow : (1201 : ℚ) / 1199 ≤ ((1201 : ℚ) / 1199) ^ (K q) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 1201 / 1199) hKq1
        simpa using this
      exact hqle.trans hpow
    calc ∏ q ∈ L_3tail, beta1 tbl q (K q)
        ≤ ∏ q ∈ L_3tail, ((1201 : ℚ) / 1199) ^ (K q) :=
          Finset.prod_le_prod
            (fun q hq => beta1_nonneg (hR q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le _)
            h1
      _ = ((1201 : ℚ) / 1199) ^ (∑ q ∈ L_3tail, K q) := Finset.prod_pow_eq_pow_sum _ _ _
  -- Sum bound: ∑_{L_s} K + ∑_{L_3tail} K <= ∑_L K <= 7
  have hsum_split : ∑ q ∈ L_s, K q + ∑ q ∈ L_3tail, K q ≤ 7 := by
    have hdisj : Disjoint L_s L_3tail := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).2
    have hsub : L_s ∪ L_3tail ⊆ L := Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hle := Finset.sum_le_sum_of_subset hsub (f := K)
    rw [Finset.sum_union hdisj] at hle
    omega
  set ks := ∑ q ∈ L_s, K q
  have hks8 : ks < 8 := by omega
  -- Apply dp_foldr_sound to L_s
  have hdp_bound : ((1000489 : ℚ) / (D0 : ℚ)) * (∏ q ∈ L_s, beta1 tbl q (K q)) ≤
      ((dpRun tbl leaves).getD ks 0 : ℚ) / (D0 : ℚ) := by
    refine dp_foldr_sound tbl K
      leaves L_s hnodup (fun q hq => (Finset.mem_filter.mp hq).2) hks8
      (fun q hq => beta1_nonneg (hR q (hLP (Finset.mem_filter.mp hq).1)).1.two_le _) ?_
    intro q hq
    have hqleaves : q ∈ leaves := List.mem_toFinset.mp (Finset.mem_filter.mp hq).2
    obtain ⟨e, he⟩ := hleaves_tbl q hqleaves
    have hKq8 : K q < 8 := by
      have hle : K q ≤ ks := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq
      omega
    simp only [beta1, lookupVec, he, if_pos hKq8, le_refl]
  -- Combine all bounds!
  have hLs_nn : 0 ≤ ∏ q ∈ L_s, beta1 tbl q (K q) :=
    Finset.prod_nonneg fun q hq => beta1_nonneg (hR q (hLP (Finset.mem_filter.mp hq).1)).1.two_le _
  have hLmt_nn : 0 ≤ ∏ q ∈ L_mtail, beta1 tbl q (K q) :=
    Finset.prod_nonneg fun q hq => beta1_nonneg (hR q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le _
  have hL3t_nn : 0 ≤ ∏ q ∈ L_3tail, beta1 tbl q (K q) :=
    Finset.prod_nonneg fun q hq => beta1_nonneg (hR q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le _
  have h3pow_le : ((1201 : ℚ) / 1199) ^ (∑ q ∈ L_3tail, K q) ≤ ((1201 : ℚ) / 1199) ^ (7 - ks) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hL_le : ∏ q ∈ L, beta1 tbl q (K q) ≤
      (((dpRun tbl leaves).getD ks 0 : ℚ) / (D0 : ℚ)) * ((1201 : ℚ) / 1199) ^ (7 - ks) := by
    rw [hLpart]
    have h1 : (∏ q ∈ L_s, beta1 tbl q (K q)) * (∏ q ∈ L_mtail, beta1 tbl q (K q)) ≤
        ((dpRun tbl leaves).getD ks 0 : ℚ) / (D0 : ℚ) := by
      calc (∏ q ∈ L_s, beta1 tbl q (K q)) * (∏ q ∈ L_mtail, beta1 tbl q (K q))
          ≤ (∏ q ∈ L_s, beta1 tbl q (K q)) * ((1000489 : ℚ) / (D0 : ℚ)) :=
            mul_le_mul_of_nonneg_left hmtail hLs_nn
        _ = ((1000489 : ℚ) / (D0 : ℚ)) * (∏ q ∈ L_s, beta1 tbl q (K q)) := mul_comm _ _
        _ ≤ ((dpRun tbl leaves).getD ks 0 : ℚ) / (D0 : ℚ) := hdp_bound
    exact mul_le_mul h1 (h3tail.trans h3pow_le) hL3t_nn (by positivity)
  have hdp_spec := List.all_eq_true.mp hdp ks (List.mem_range.mpr hks8)
  simp only [decide_eq_true_eq] at hdp_spec
  have hlt_1601 : (((dpRun tbl leaves).getD ks 0 : ℚ) / (D0 : ℚ)) * ((1201 : ℚ) / 1199) ^ (7 - ks) <
      (1601 : ℚ) / 1000 := by
    rw [div_pow, div_mul_div_comm,
      div_lt_div_iff₀ (mul_pos (by norm_num [D0] : (0 : ℚ) < D0) (by positivity)) (by norm_num)]
    have hcast : (((dpRun tbl leaves).getD ks 0 * 1201 ^ (7 - ks) * 1000 : ℕ) : ℚ) <
        ((1601 * D0 * 1199 ^ (7 - ks) : ℕ) : ℚ) := by exact_mod_cast hdp_spec
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    linarith
  have hrat := ratio_from_ineq (fun p hp => (hR p hp).1) hineq
  linarith

-- The 10 Phase-1 DP checks!
set_option maxRecDepth 20000 in
private lemma dp_no5 : checkDP tbl1 (smallLeaves.erase 5) = true := by decide
set_option maxRecDepth 20000 in
private lemma dp_no11 : checkDP tbl1 (smallLeaves.erase 11) = true := by decide
set_option maxRecDepth 20000 in
private lemma dp_no23 : checkDP tbl1 (smallLeaves.erase 23) = true := by decide
set_option maxRecDepth 20000 in
private lemma dp_no31 : checkDP tbl1 (smallLeaves.erase 31) = true := by decide
set_option maxRecDepth 20000 in
private lemma dp_no47 : checkDP tbl1 (smallLeaves.erase 47) = true := by decide
set_option maxRecDepth 20000 in
private lemma dp_no71 : checkDP tbl1 (smallLeaves.erase 71) = true := by decide
set_option maxRecDepth 20000 in
private lemma dp_no127 : checkDP tbl1 (smallLeaves.erase 127) = true := by decide
set_option maxRecDepth 20000 in
private lemma dp_no29 : checkDP (ov29 :: tbl1) smallLeaves = true := by decide
set_option maxRecDepth 20000 in
private lemma dp_no43 : checkDP (ov43 :: tbl1) smallLeaves = true := by decide
set_option maxRecDepth 20000 in
private lemma dp_no61 : checkDP (ov61 :: tbl1) smallLeaves = true := by decide

-- Mersenne split at 131071 for Phase 2
private lemma mersenne_small_131071 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k)
    (hlt : q < 131071) : q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hk17 : k < 17 := by
    by_contra h
    have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | exact absurd hq (not_prime_of_isComp (by decide))

private lemma no_prime_gt3_pow23 {a b c : ℕ} (hc : c.Prime) (hc3 : 3 < c) : ¬ c ∣ 2 ^ a * 3 ^ b := by
  intro hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h); omega
  · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h); omega

set_option maxHeartbeats 1200000 in
private lemma phase2_contra {b om : ℕ} {R : Finset ℕ} {ov : Entry2}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hRbase : ∀ p ∈ R, ∀ f ∈ baseForbid, p ≠ f)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    (hineq : 1601 * (∏ p ∈ R, p) ≤ 1000 * (∏ p ∈ R, (p + 1)))
    (h5R : 5 ∈ R) (h11R : 11 ∈ R) (h23R : 23 ∈ R) (h29R : 29 ∈ R) (h31R : 31 ∈ R)
    (h43R : 43 ∈ R) (h47R : 47 ∈ R) (h61R : 61 ∈ R) (h71R : 71 ∈ R) (h127R : 127 ∈ R)
    (homit_p : om.Prime ∧ om ≠ 2 ∧ om ≠ 3) (homit_not : om ∉ R)
    (hov_ok : checkEntry2 (om :: p2Forbid) tbl2 ov = true)
    (hov_leaf : ∀ c, c.Prime → 3 < c → ¬ c ∣ ov.c + 1)
    (hov_ne : ov.c ≠ 5 ∧ ov.c ≠ 11 ∧ ov.c ≠ 31 ∧ ov.c ≠ 29 ∧ ov.c ≠ 43 ∧ ov.c ≠ 61)
    (hfin : beta2 (ov :: tbl2) 31 * beta2 (ov :: tbl2) 127 * ((8192 : ℚ) / 8190) * ((131072 : ℚ) / 131068) *
      beta2 (ov :: tbl2) 5 * beta2 (ov :: tbl2) 11 * beta2 (ov :: tbl2) 23 *
      beta2 (ov :: tbl2) 47 * beta2 (ov :: tbl2) 71 < (1601 : ℚ) / 1000) :
    False := by
  obtain ⟨hmem, huniq, hsq, hv3sum⟩ := div_facts hR hdiv
  -- All 7 factors of 3 are consumed by {5, 11, 23, 29, 47, 71}!
  have hno3 : ∀ p ∈ R, p ∉ ({5, 11, 23, 29, 47, 71} : Finset ℕ) → ¬ 3 ∣ p + 1 := by
    intro p hp hpnot h3d
    let C : Finset ℕ := {5, 11, 23, 29, 47, 71}
    have hCR : insert p C ⊆ R := by
      intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset hCR (f := fun x => (x + 1).factorization 3)
    rw [Finset.sum_insert hpnot] at hle
    have hCsum : ∑ x ∈ C, (x + 1).factorization 3 = 7 := by
      have h6 : (5 + 1).factorization 3 = 1 := eq_factorization_three (by decide) (by decide) (by decide)
      have h12 : (11 + 1).factorization 3 = 1 := eq_factorization_three (by decide) (by decide) (by decide)
      have h24 : (23 + 1).factorization 3 = 1 := eq_factorization_three (by decide) (by decide) (by decide)
      have h30 : (29 + 1).factorization 3 = 1 := eq_factorization_three (by decide) (by decide) (by decide)
      have h48 : (47 + 1).factorization 3 = 1 := eq_factorization_three (by decide) (by decide) (by decide)
      have h72 : (71 + 1).factorization 3 = 2 := eq_factorization_three (by decide) (by decide) (by decide)
      dsimp only [C]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have hppos : 1 ≤ (p + 1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (by omega) h3d
    rw [hCsum] at hle
    omega
  -- Check tbl := ov :: tbl2 validity
  let tbl := ov :: tbl2
  have htbl_ok : ∀ e ∈ tbl, checkEntry2 (om :: p2Forbid) tbl2 e = true := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he2
    · exact hov_ok
    · exact checkEntry2_mono (List.all_eq_true.mp check_tbl2 e he2)
  have hfind_agree : ∀ p : ℕ, (∃ c, c.Prime ∧ 3 < c ∧ c ∣ p + 1) →
      tbl.find? (fun e => e.c == p) = tbl2.find? (fun e => e.c == p) := by
    intro p ⟨c, hcp, hc3, hcd⟩
    have hne : ov.c ≠ p := fun h => hov_leaf c hcp hc3 (h ▸ hcd)
    simp [tbl, hne]
  have hchild_ok : ∀ e ∈ tbl2, checkEntry2 (om :: p2Forbid) tbl2 e = true := fun e he =>
    checkEntry2_mono (List.all_eq_true.mp check_tbl2 e he)
  -- For any c ∈ R with c ∉ {5, 11, 31}, p ∈ R with c ∣ p + 1: p is not in om :: p2Forbid and not divisible by om :: p2Forbid
  have hforb_mem : ∀ p ∈ R, p ∉ ({5, 11, 29, 31, 43, 61} : Finset ℕ) →
      ∀ f ∈ om :: p2Forbid, p ≠ f := by
    intro p hp hp6 f hf hpf
    subst hpf
    rcases List.mem_cons.mp hf with rfl | hf2
    · exact homit_not hp
    · simp only [p2Forbid, List.mem_cons, List.not_mem_nil, or_false] at hf2
      rcases hf2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hR 3 hp).2.2 rfl
      · exact hp6 (by decide)
      · exact hRbase 7 hp 7 (by decide) rfl
      · exact hp6 (by decide)
      · exact hRbase 17 hp 17 (by decide) rfl
      · exact hRbase 19 hp 19 (by decide) rfl
      · exact hp6 (by decide)
      · exact hRbase 67 hp 67 (by decide) rfl
      · exact hRbase 83 hp 83 (by decide) rfl
      · exact hRbase 331 hp 331 (by decide) rfl
      · exact hRbase 661 hp 661 (by decide) rfl
  have hforb_dvd : ∀ p ∈ R, p ∉ ({5, 11, 23, 29, 43, 47, 61, 71} : Finset ℕ) →
      ∀ f ∈ om :: p2Forbid, ¬ f ∣ p + 1 := by
    intro p hp hp8 f hf hd
    rcases List.mem_cons.mp hf with rfl | hf2
    · exact homit_not (hmem f homit_p.1 homit_p.2.1 homit_p.2.2 p hp hd)
    · simp only [p2Forbid, List.mem_cons, List.not_mem_nil, or_false] at hf2
      rcases hf2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hno3 p hp (fun h => hp8 (by simp at h ⊢; tauto)) hd
      · have := huniq 5 (by decide) (by decide) (by decide) p hp 29 h29R hd (by decide)
        exact hp8 (by rw [this]; decide)
      · exact hRbase 7 (hmem 7 (by decide) (by decide) (by decide) p hp hd) 7 (by decide) rfl
      · have := huniq 11 (by decide) (by decide) (by decide) p hp 43 h43R hd (by decide)
        exact hp8 (by rw [this]; decide)
      · exact hRbase 17 (hmem 17 (by decide) (by decide) (by decide) p hp hd) 17 (by decide) rfl
      · exact hRbase 19 (hmem 19 (by decide) (by decide) (by decide) p hp hd) 19 (by decide) rfl
      · have := huniq 31 (by decide) (by decide) (by decide) p hp 61 h61R hd (by decide)
        exact hp8 (by rw [this]; decide)
      · exact hRbase 67 (hmem 67 (by decide) (by decide) (by decide) p hp hd) 67 (by decide) rfl
      · exact hRbase 83 (hmem 83 (by decide) (by decide) (by decide) p hp hd) 83 (by decide) rfl
      · exact hRbase 331 (hmem 331 (by norm_num) (by decide) (by decide) p hp hd) 331 (by decide) rfl
      · exact hRbase 661 (hmem 661 (by norm_num) (by decide) (by decide) p hp hd) 661 (by decide) rfl
  -- Bounds for beta2 tbl
  have hB2 : ∀ p ∈ R, 1 + 1 / (p : ℚ) ≤ beta2 tbl p ∧ beta2 tbl p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    unfold beta2
    by_cases h5 : p = 5
    · subst h5
      have h29 : tbl.find? (fun e => e.c == 29) = tbl2.find? (fun e => e.c == 29) := by
        simp [tbl, hov_ne.2.2.2.1]
      simp only [beq_iff_eq, if_true, h29]
      norm_num [tbl2, D0]
    by_cases h11 : p = 11
    · subst h11
      have h43 : tbl.find? (fun e => e.c == 43) = tbl2.find? (fun e => e.c == 43) := by
        simp [tbl, hov_ne.2.2.2.2.1]
      simp only [beq_iff_eq, show (11 : ℕ) ≠ 5 by decide, if_false, if_true, h43]
      norm_num [tbl2, D0]
    by_cases h31 : p = 31
    · subst h31
      have h61 : tbl.find? (fun e => e.c == 61) = tbl2.find? (fun e => e.c == 61) := by
        simp [tbl, hov_ne.2.2.2.2.2]
      simp only [beq_iff_eq, show (31 : ℕ) ≠ 5 by decide, show (31 : ℕ) ≠ 11 by decide, if_false, if_true, h61]
      norm_num [tbl2, D0]
    rw [if_neg (by simp [h5]), if_neg (by simp [h11]), if_neg (by simp [h31])]
    cases hf : tbl.find? (fun e => e.c == p) with
    | none => exact ⟨one_add_le_B (hR p hp).1.two_le, le_refl _⟩
    | some e =>
      have hemem := List.mem_of_find?_eq_some hf
      have hec : e.c = p := by have hs := List.find?_some hf; exact beq_iff_eq.mp hs
      have hce := htbl_ok e hemem
      simp only [checkEntry2, Bool.and_eq_true, decide_eq_true_eq] at hce
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hlo⟩, hhi⟩, _⟩, _⟩, _⟩ := hce
      rw [hec] at hlo hhi
      have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hR p hp).1.pos
      have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hR p hp).1.two_le
        linarith
      have h1p : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by field_simp
      constructor
      · rw [h1p, div_le_div_iff₀ hpq (by norm_num [D0] : (0 : ℚ) < D0)]
        have hcast : (((p + 1) * D0 : ℕ) : ℚ) ≤ ((p * e.b : ℕ) : ℚ) := by exact_mod_cast hlo
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
        linarith
      · rw [div_le_div_iff₀ (by norm_num [D0] : (0 : ℚ) < D0) hpm1]
        have hcast : ((e.b * (p - 1) : ℕ) : ℚ) ≤ (((p + 1) * D0 : ℕ) : ℚ) := by exact_mod_cast hhi
        have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
          rw [Nat.cast_sub (by have := (hR p hp).1.two_le; omega), Nat.cast_one]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] at hcast
        exact hcast
  -- Step inequality for beta2 tbl
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hg1 : ∀ p ∈ R, g p ∈ R → g p ≠ 1 := fun p _ h h1 => by
    have := (hR _ h).1; rw [h1] at this; exact Nat.not_prime_one this
  have hgR : ∀ p ∈ R, g p ≠ 1 → g p ∈ R := fun p hp h => by
    have hc := (hg p).2.2.1 h
    exact hmem _ hc.1 hc.2.1 (fun h3 => hc.2.2 (Finset.mem_singleton.mpr h3)) p hp (hg p).1
  have hstep2 : ∀ p ∈ R, g p ∈ R → (1 + 1 / ((g p : ℕ) : ℚ)) * beta2 tbl p ≤ beta2 tbl (g p) := by
    intro p hp hgp
    set c := g p
    have hcgt3 : 3 < c := by have := (hR c hgp).1.two_le; have := (hR c hgp).2.1; have := (hR c hgp).2.2; omega
    have hcd : c ∣ p + 1 := (hg p).1
    have hmin := (hg p).2.2.2
    have h2le := two_mul_le (hR c hgp).1 (hR c hgp).2.1 (hR p hp).1 (hR p hp).2.1 hcd
    by_cases h5 : c = 5
    · rw [h5] at hcd ⊢
      have hp29 : p = 29 := huniq 5 (by decide) (by decide) (by decide) p hp 29 h29R hcd (by decide)
      subst hp29
      have h29f : tbl.find? (fun e => e.c == 29) = tbl2.find? (fun e => e.c == 29) := by
        simp [tbl, hov_ne.2.2.2.1]
      unfold beta2
      simp only [beq_iff_eq, show (29 : ℕ) ≠ 5 by decide, show (29 : ℕ) ≠ 11 by decide,
        show (29 : ℕ) ≠ 31 by decide, if_false, if_true, h29f]
      norm_num [tbl2, D0]
    by_cases h11 : c = 11
    · rw [h11] at hcd ⊢
      have hp43 : p = 43 := huniq 11 (by decide) (by decide) (by decide) p hp 43 h43R hcd (by decide)
      subst hp43
      have h43f : tbl.find? (fun e => e.c == 43) = tbl2.find? (fun e => e.c == 43) := by
        simp [tbl, hov_ne.2.2.2.2.1]
      unfold beta2
      simp only [beq_iff_eq, show (43 : ℕ) ≠ 5 by decide, show (43 : ℕ) ≠ 11 by decide,
        show (43 : ℕ) ≠ 31 by decide, show (11 : ℕ) ≠ 5 by decide, if_false, if_true, h43f]
      norm_num [tbl2, D0]
    by_cases h31 : c = 31
    · rw [h31] at hcd ⊢
      have hp61 : p = 61 := huniq 31 (by decide) (by decide) (by decide) p hp 61 h61R hcd (by decide)
      subst hp61
      have h61f : tbl.find? (fun e => e.c == 61) = tbl2.find? (fun e => e.c == 61) := by
        simp [tbl, hov_ne.2.2.2.2.2]
      unfold beta2
      simp only [beq_iff_eq, show (61 : ℕ) ≠ 5 by decide, show (61 : ℕ) ≠ 11 by decide,
        show (61 : ℕ) ≠ 31 by decide, show (31 : ℕ) ≠ 5 by decide, show (31 : ℕ) ≠ 11 by decide,
        if_false, if_true, h61f]
      norm_num [tbl2, D0]
    -- Now c ∉ {5, 11, 31}, so p ∉ {5, 11, 23, 29, 43, 47, 61, 71}!
    have hpnot8 : p ∉ ({5, 11, 23, 29, 43, 47, 61, 71} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hcp := (hR c hgp).1
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact no_prime_gt3_pow23 (a := 1) (b := 1) hcp hcgt3 hcd
      · exact no_prime_gt3_pow23 (a := 2) (b := 1) hcp hcgt3 hcd
      · exact no_prime_gt3_pow23 (a := 3) (b := 1) hcp hcgt3 hcd
      · have h5c : c ≤ 5 := hmin 5 (by decide) (by decide) (by decide) (by decide)
        have hc4 : c = 4 := by omega
        exact absurd (hc4 ▸ hcp) (by decide)
      · have hd44 : c ∣ 2 ^ 2 * 11 := hcd
        rcases (Nat.Prime.dvd_mul hcp).mp hd44 with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hcp Nat.prime_two).mp (hcp.dvd_of_dvd_pow h); omega
        · exact h11 ((Nat.prime_dvd_prime_iff_eq hcp (by decide)).mp h)
      · exact no_prime_gt3_pow23 (a := 4) (b := 1) hcp hcgt3 hcd
      · have hd62 : c ∣ 2 * 31 := hcd
        rcases (Nat.Prime.dvd_mul hcp).mp hd62 with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hcp Nat.prime_two).mp h; omega
        · exact h31 ((Nat.prime_dvd_prime_iff_eq hcp (by decide)).mp h)
      · exact no_prime_gt3_pow23 (a := 3) (b := 2) hcp hcgt3 hcd
    have hpnot6 : p ∉ ({5, 11, 29, 31, 43, 61} : Finset ℕ) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpnot8 (by decide)
      · exact hpnot8 (by decide)
      · exact hpnot8 (by decide)
      · have h32 : c ∣ 32 := hcd
        have := (Nat.prime_dvd_prime_iff_eq (hR c hgp).1 Nat.prime_two).mp
          ((hR c hgp).1.dvd_of_dvd_pow (show c ∣ 2 ^ 5 from h32))
        omega
      · exact hpnot8 (by decide)
      · exact hpnot8 (by decide)
    have hβc_eq : beta2 tbl c = match tbl.find? (fun e => e.c == c) with
        | some e => (e.b : ℚ) / (D0 : ℚ) | none => ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      unfold beta2; simp [h5, h11, h31]
    have hβp_eq : beta2 tbl p = match tbl2.find? (fun e => e.c == p) with
        | some e => (e.b : ℚ) / (D0 : ℚ) | none => ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      have hp5 : p ≠ 5 := fun h => hpnot6 (by rw [h]; decide)
      have hp11 : p ≠ 11 := fun h => hpnot6 (by rw [h]; decide)
      have hp31 : p ≠ 31 := fun h => hpnot6 (by rw [h]; decide)
      unfold beta2; simp [hp5, hp11, hp31, hfind_agree p ⟨c, (hR c hgp).1, hcgt3, hcd⟩]
    rw [hβc_eq]
    cases hf : tbl.find? (fun e => e.c == c) with
    | none =>
      exact (mul_le_mul_of_nonneg_left (hB2 p hp).2 (by positivity)).trans
        (B_step (hR c hgp).1.two_le h2le)
    | some e =>
      have hemem := List.mem_of_find?_eq_some hf
      have hec : e.c = c := by have hs := List.find?_some hf; exact beq_iff_eq.mp hs
      have hce := htbl_ok e hemem
      simp only [checkEntry2, Bool.and_eq_true, decide_eq_true_eq] at hce
      obtain ⟨⟨⟨⟨⟨⟨_, hMpos⟩, _⟩, _⟩, hallM⟩, hallms⟩, ⟨hpM1, htail⟩⟩ := hce
      rw [hec] at hallM hallms hpM1 htail
      have h2p : 2 ∣ p + 1 := by
        rcases (hR p hp).1.eq_two_or_odd with h | h
        · exact absurd h (hR p hp).2.1
        · omega
      have hcop : Nat.Coprime 2 c :=
        (Nat.coprime_primes Nat.prime_two (hR c hgp).1).mpr (Ne.symm (hR c hgp).2.1)
      obtain ⟨m, hm⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2p hcd
      have hm_eq : p + 1 = 2 * m * c := by linarith
      have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero, zero_mul] at hm_eq; exact Nat.succ_ne_zero _ hm_eq
      have hcq : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (hR c hgp).1.pos
      have h1c : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / (c : ℚ) := by field_simp
      by_cases hmM : m < e.M
      · have hspec := List.all_eq_true.mp hallM m (List.mem_range.mpr hmM)
        simp only [Bool.or_eq_true, beq_iff_eq] at hspec
        rcases hspec with (hm0 | hmem_ms) | hbad
        · omega
        · have hms_spec := List.all_eq_true.mp hallms m (List.contains_iff_mem.mp hmem_ms)
          have hp_eq : 2 * m * c - 1 = p := by omega
          rw [hp_eq] at hms_spec
          rw [hβp_eq]
          cases hpf : tbl2.find? (fun ep => ep.c == p) with
          | some ep =>
            rw [hpf] at hms_spec
            simp only [decide_eq_true_eq] at hms_spec
            rw [h1c, div_mul_div_comm, div_le_div_iff₀ (mul_pos hcq (by norm_num [D0] : (0 : ℚ) < D0)) (by norm_num [D0] : (0 : ℚ) < D0)]
            have hcast : (((c + 1) * ep.b : ℕ) : ℚ) ≤ ((c * e.b : ℕ) : ℚ) := by exact_mod_cast hms_spec
            simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
            have hDpos : (0 : ℚ) < D0 := by norm_num [D0]
            nlinarith
          | none =>
            rw [hpf] at hms_spec
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hms_spec
            rw [h1c, div_mul_div_comm]
            have hpm1q : (0 : ℚ) < (p : ℚ) - 1 := by
              have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hR p hp).1.two_le
              linarith
            rw [div_le_div_iff₀ (mul_pos hcq hpm1q) (by norm_num [D0] : (0 : ℚ) < D0)]
            have hcast : (((c + 1) * (p + 1) * D0 : ℕ) : ℚ) ≤ ((c * (p - 1) * e.b : ℕ) : ℚ) := by
              exact_mod_cast hms_spec.2
            have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] at hcast
            linarith
        · exact absurd (not_valid_of_badM hbad (hR p hp).1 (hforb_mem p hp hpnot6) (hforb_dvd p hp hpnot8)
            (hsq c (hR c hgp).1 (hR c hgp).2.1 (hR c hgp).2.2 p hp) hm_eq hmin) id
      · have hmge : e.M ≤ m := by omega
        set pM := 2 * e.M * c - 1
        have hpge : pM ≤ p := by
          have : 2 * e.M * c ≤ 2 * m * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 hmge)
          omega
        have hβp : beta2 tbl p ≤ ((pM : ℚ) + 1) / ((pM : ℚ) - 1) :=
          (hB2 p hp).2.trans (frac_anti (by omega) hpge)
        refine (mul_le_mul_of_nonneg_left hβp (by positivity)).trans ?_
        rw [h1c, div_mul_div_comm]
        have hpM1q : (0 : ℚ) < (pM : ℚ) - 1 := by
          have : (2 : ℚ) ≤ (pM : ℚ) := by exact_mod_cast (by omega : 2 ≤ pM)
          linarith
        rw [div_le_div_iff₀ (mul_pos hcq hpM1q) (by norm_num [D0] : (0 : ℚ) < D0)]
        have hcast : (((c + 1) * (pM + 1) * D0 : ℕ) : ℚ) ≤ ((c * (pM - 1) * e.b : ℕ) : ℚ) := by
          exact_mod_cast htail
        have hsub : ((pM - 1 : ℕ) : ℚ) = (pM : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub] at hcast
        linarith
  -- Apply path_bound!
  have hpb := path_bound g (beta2 tbl) R.card R rfl
    (fun p hp => (hR p hp).1.pos)
    (fun p hp hgp => by
      have hc := (hg p).2.2.1 (hg1 p hp hgp)
      have := two_mul_le hc.1 hc.2.1 (hR p hp).1 (hR p hp).2.1 (hg p).1
      have := hc.1.two_le; omega)
    (fun p hp p' hp' hgp heq => by
      have hc := (hg p).2.2.1 (hg1 p hp hgp)
      exact huniq _ hc.1 hc.2.1 (fun h3 => hc.2.2 (Finset.mem_singleton.mpr h3)) p hp p' hp'
        (hg p).1 (heq ▸ (hg p').1))
    (fun p hp => (hB2 p hp).1)
    hstep2
  set L := R.filter (fun q => g q ∉ R)
  have hLP : L ⊆ R := Finset.filter_subset _ _
  have hLleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc hc2 hcd
    obtain ⟨hqR, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h1 : g q = 1
    · exact Finset.mem_singleton.mp ((hg q).2.1 h1 c hc hc2 hcd)
    · exact absurd (hgR q hqR h1) hgq
  have hβpos : ∀ q ∈ L, 0 < beta2 tbl q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB2 q (hLP hq)).1]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) (beta2 tbl)
  -- L3 ⊆ {5, 11, 23, 47, 71}
  have hL3 : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), beta2 tbl q ≤
      beta2 tbl 5 * beta2 tbl 11 * beta2 tbl 23 * beta2 tbl 47 * beta2 tbl 71 := by
    have hsub3 : L.filter (fun q => 3 ∣ q + 1) ⊆ ({5, 11, 23, 47, 71} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, h3d⟩ := Finset.mem_filter.mp hq
      have hqR := hLP hqL
      have hq6 : q ∈ ({5, 11, 23, 29, 47, 71} : Finset ℕ) := by
        by_contra hnot; exact hno3 q hqR hnot h3d
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq6 ⊢
      rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · exfalso
        have := hLleaf 29 hqL 5 (by decide) (by decide) (by decide)
        omega
      · right; right; right; left; rfl
      · right; right; right; right; rfl
    have h1 : ∀ q ∈ ({5, 11, 23, 47, 71} : Finset ℕ), 1 ≤ beta2 tbl q := by
      intro q hq
      have hqR : q ∈ R := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
      have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith [(hB2 q hqR).1]
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := beta2 tbl) hsub3
      (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (fun q hq _ => h1 q hq)
    have e : ∏ q ∈ ({5, 11, 23, 47, 71} : Finset ℕ), beta2 tbl q =
        beta2 tbl 5 * beta2 tbl 11 * beta2 tbl 23 * beta2 tbl 47 * beta2 tbl 71 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at hle
  -- L0 (Mersenne): split at 131071!
  let L0 := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hL0m : ∀ q ∈ L0, ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hqL, h3⟩ := Finset.mem_filter.mp hq
    refine two_pow_of_no_odd_prime (fun c hc hc2 hcd => ?_)
    have hc3 := hLleaf q hqL c hc hc2 hcd
    exact h3 (hc3 ▸ hcd)
  have hL0 : ∏ q ∈ L0, beta2 tbl q ≤
      beta2 tbl 31 * beta2 tbl 127 * ((8192 : ℚ) / 8190) * ((131072 : ℚ) / 131068) := by
    have hsp := Finset.prod_filter_mul_prod_filter_not L0 (fun q => q < 131071) (beta2 tbl)
    have hsmall : ∏ q ∈ L0.filter (fun q => q < 131071), beta2 tbl q ≤
        beta2 tbl 31 * beta2 tbl 127 * ((8192 : ℚ) / 8190) := by
      have hsub : L0.filter (fun q => q < 131071) ⊆ ({31, 127, 8191} : Finset ℕ) := by
        intro q hq
        obtain ⟨hq0, hlt⟩ := Finset.mem_filter.mp hq
        have hqR := hLP (Finset.mem_filter.mp hq0).1
        obtain ⟨k, hk⟩ := hL0m q hq0
        have := mersenne_small_131071 (hR q hqR).1 hk hlt
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl (hR 3 hqR).2.2
        · exact absurd rfl (hRbase 7 hqR 7 (by decide))
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      let β' : ℕ → ℚ := fun q => if q = 8191 then (8192 : ℚ) / 8190 else beta2 tbl q
      have hle1 : ∏ q ∈ L0.filter (fun q => q < 131071), beta2 tbl q ≤
          ∏ q ∈ L0.filter (fun q => q < 131071), β' q :=
        Finset.prod_le_prod
          (fun q hq => (hβpos q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).le)
          (fun q hq => by
            dsimp only [β']
            split_ifs with h8191
            · subst h8191
              have hqR := hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
              have := (hB2 8191 hqR).2
              norm_num at this ⊢; exact this
            · exact le_refl _)
      have hle2 := Finset.prod_le_prod_of_subset_of_one_le (f := β') hsub
        (fun q hq => by
          dsimp only [β']; split_ifs
          · norm_num
          · exact (hβpos q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).le)
        (fun q hq _ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl
          · have h0 : (0 : ℚ) ≤ 1 / (31 : ℚ) := by positivity
            simp only [β', show (31 : ℕ) ≠ 8191 by decide, if_false]
            linarith [(hB2 31 h31R).1]
          · have h0 : (0 : ℚ) ≤ 1 / (127 : ℚ) := by positivity
            simp only [β', show (127 : ℕ) ≠ 8191 by decide, if_false]
            linarith [(hB2 127 h127R).1]
          · simp only [β', if_pos rfl]; norm_num)
      have e : ∏ q ∈ ({31, 127, 8191} : Finset ℕ), β' q =
          beta2 tbl 31 * beta2 tbl 127 * ((8192 : ℚ) / 8190) := by
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
        simp only [β', show (31 : ℕ) ≠ 8191 by decide, show (127 : ℕ) ≠ 8191 by decide, if_false, if_true]
        ring
      exact hle1.trans (e ▸ hle2)
    have htail : ∏ q ∈ L0.filter (fun q => ¬ q < 131071), beta2 tbl q ≤ (131072 : ℚ) / 131068 := by
      have hle : ∏ q ∈ L0.filter (fun q => ¬ q < 131071), beta2 tbl q ≤
          ∏ q ∈ L0.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod
          (fun q hq => (hβpos q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).le)
          (fun q hq => (hB2 q (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).2)
      have htb := tail_bound (L0.filter (fun q => ¬ q < 131071)).card
        (L0.filter (fun q => ¬ q < 131071)) 131071 rfl (by norm_num)
        (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
        (fun q hq q' hq' hlt => by
          obtain ⟨k, hk⟩ := hL0m q (Finset.mem_filter.mp hq).1
          obtain ⟨k', hk'⟩ := hL0m q' (Finset.mem_filter.mp hq').1
          have hkk : k < k' := by
            by_contra hcon
            have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ] at this; omega)
      refine hle.trans (htb.trans ?_)
      norm_num
    rw [← hsp]
    have h31nn : 0 ≤ beta2 tbl 31 := by linarith [(hB2 31 h31R).1, (by positivity : (0 : ℚ) ≤ 1 / (31 : ℚ))]
    have h127nn : 0 ≤ beta2 tbl 127 := by linarith [(hB2 127 h127R).1, (by positivity : (0 : ℚ) ≤ 1 / (127 : ℚ))]
    exact mul_le_mul hsmall htail
      (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).le)
      (by positivity)
  have hL0nn : 0 ≤ ∏ q ∈ L0, beta2 tbl q :=
    Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hL3nn : 0 ≤ beta2 tbl 5 * beta2 tbl 11 * beta2 tbl 23 * beta2 tbl 47 * beta2 tbl 71 := by
    have h5p : 0 ≤ beta2 tbl 5 := by linarith [(hB2 5 h5R).1, (by positivity : (0 : ℚ) ≤ 1 / (5 : ℚ))]
    have h11p : 0 ≤ beta2 tbl 11 := by linarith [(hB2 11 h11R).1, (by positivity : (0 : ℚ) ≤ 1 / (11 : ℚ))]
    have h23p : 0 ≤ beta2 tbl 23 := by linarith [(hB2 23 h23R).1, (by positivity : (0 : ℚ) ≤ 1 / (23 : ℚ))]
    have h47p : 0 ≤ beta2 tbl 47 := by linarith [(hB2 47 h47R).1, (by positivity : (0 : ℚ) ≤ 1 / (47 : ℚ))]
    have h71p : 0 ≤ beta2 tbl 71 := by linarith [(hB2 71 h71R).1, (by positivity : (0 : ℚ) ≤ 1 / (71 : ℚ))]
    positivity
  have hcomb : ∏ q ∈ L, beta2 tbl q ≤
      beta2 tbl 31 * beta2 tbl 127 * ((8192 : ℚ) / 8190) * ((131072 : ℚ) / 131068) *
      beta2 tbl 5 * beta2 tbl 11 * beta2 tbl 23 * beta2 tbl 47 * beta2 tbl 71 := by
    rw [← hsplit]
    have hm := mul_le_mul hL3 hL0 hL0nn hL3nn
    linarith
  have hrat := ratio_from_ineq (fun p hp => (hR p hp).1) hineq
  linarith

private lemma fin_no283 :
    beta2 (ov283 :: tbl2) 31 * beta2 (ov283 :: tbl2) 127 * ((8192 : ℚ) / 8190) * ((131072 : ℚ) / 131068) *
      beta2 (ov283 :: tbl2) 5 * beta2 (ov283 :: tbl2) 11 * beta2 (ov283 :: tbl2) 23 *
      beta2 (ov283 :: tbl2) 47 * beta2 (ov283 :: tbl2) 71 < (1601 : ℚ) / 1000 := by
  norm_num [beta2, ov283, tbl2, D0]

private lemma fin_no367 :
    beta2 (ov367 :: tbl2) 31 * beta2 (ov367 :: tbl2) 127 * ((8192 : ℚ) / 8190) * ((131072 : ℚ) / 131068) *
      beta2 (ov367 :: tbl2) 5 * beta2 (ov367 :: tbl2) 11 * beta2 (ov367 :: tbl2) 23 *
      beta2 (ov367 :: tbl2) 47 * beta2 (ov367 :: tbl2) 71 < (1601 : ℚ) / 1000 := by
  norm_num [beta2, ov367, tbl2, D0]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3.H1 := by
  intro b R hRfull hdiv hineq
  by_cases h19 : 19 ∈ R
  · exact Or.inl h19
  right
  have hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p hp =>
    ⟨(hRfull p hp).1, (hRfull p hp).2.1, (hRfull p hp).2.2.1⟩
  have hRbase : ∀ p ∈ R, ∀ f ∈ baseForbid, p ≠ f := by
    intro p hp f hf hpf
    subst hpf
    simp only [baseForbid, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hRfull 7 hp).2.2.2 (by decide)
    · exact (hRfull 17 hp).2.2.2 (by decide)
    · exact h19 hp
    · exact (hRfull 67 hp).2.2.2 (by decide)
    · exact (hRfull 83 hp).2.2.2 (by decide)
    · exact (hRfull 331 hp).2.2.2 (by decide)
    · exact (hRfull 661 hp).2.2.2 (by decide)
  have hbase_prime : ∀ f ∈ baseForbid, f.Prime ∧ f ≠ 2 ∧ f ≠ 3 := by
    intro f hf
    simp only [baseForbid, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by decide, by decide⟩
  have htbl1_all : ∀ e ∈ tbl1, checkEntry1 baseForbid tbl1 e = true := List.all_eq_true.mp check_tbl1
  have hleaf_in : ∀ q : ℕ, checkDP tbl1 (smallLeaves.erase q) = true → q ∈ R := by
    intro q hdp
    by_contra hqnot
    exact phase1_contra hR hRbase hRbase hbase_prime hdiv hineq htbl1_all htbl1_all
      (fun _ _ => rfl) ((by decide : smallLeaves.Nodup).erase q)
      (fun x hx hxR => (List.mem_erase_of_ne (fun h : x = q => hqnot (h ▸ hxR))).mpr hx)
      (fun x hx => by
        have hxsm := List.mem_of_mem_erase hx
        have : ∀ y ∈ smallLeaves, (tbl1.find? (fun ep => ep.c == y)).isSome = true := by decide
        exact Option.isSome_iff_exists.mp (this x hxsm))
      hdp
  have h5R : 5 ∈ R := hleaf_in 5 dp_no5
  have h11R : 11 ∈ R := hleaf_in 11 dp_no11
  have h23R : 23 ∈ R := hleaf_in 23 dp_no23
  have h31R : 31 ∈ R := hleaf_in 31 dp_no31
  have h47R : 47 ∈ R := hleaf_in 47 dp_no47
  have h71R : 71 ∈ R := hleaf_in 71 dp_no71
  have h127R : 127 ∈ R := hleaf_in 127 dp_no127
  have h29R : 29 ∈ R := by
    by_contra h29not
    exact phase1_contra (forbid := 29 :: baseForbid) (tblChild := tbl1) (tbl := ov29 :: tbl1)
      (leaves := smallLeaves) hR hRbase
      (fun p hp f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact fun h => h29not (h ▸ hp)
        · exact hRbase p hp f hf')
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact ⟨by decide, by decide, by decide⟩
        · exact hbase_prime f hf')
      hdiv hineq
      (fun e he => checkEntry1_mono (htbl1_all e he))
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | he'
        · exact check_ov29
        · exact checkEntry1_mono (htbl1_all e he'))
      (fun p ⟨c, hcp, hc3, hcd⟩ => by
        have hne : (5 : ℕ) ≠ p := fun h =>
          no_prime_gt3_pow23 (a := 1) (b := 1) hcp hc3 (by simpa [← h] using hcd)
        simp [ov29, hne])
      (by decide) (fun _ hx _ => hx)
      (fun x hx => by
        have : ∀ y ∈ smallLeaves, ((ov29 :: tbl1).find? (fun ep => ep.c == y)).isSome = true := by decide
        exact Option.isSome_iff_exists.mp (this x hx))
      dp_no29
  have h43R : 43 ∈ R := by
    by_contra h43not
    exact phase1_contra (forbid := 43 :: baseForbid) (tblChild := tbl1) (tbl := ov43 :: tbl1)
      (leaves := smallLeaves) hR hRbase
      (fun p hp f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact fun h => h43not (h ▸ hp)
        · exact hRbase p hp f hf')
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact ⟨by decide, by decide, by decide⟩
        · exact hbase_prime f hf')
      hdiv hineq
      (fun e he => checkEntry1_mono (htbl1_all e he))
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | he'
        · exact check_ov43
        · exact checkEntry1_mono (htbl1_all e he'))
      (fun p ⟨c, hcp, hc3, hcd⟩ => by
        have hne : (11 : ℕ) ≠ p := fun h =>
          no_prime_gt3_pow23 (a := 2) (b := 1) hcp hc3 (by simpa [← h] using hcd)
        simp [ov43, hne])
      (by decide) (fun _ hx _ => hx)
      (fun x hx => by
        have : ∀ y ∈ smallLeaves, ((ov43 :: tbl1).find? (fun ep => ep.c == y)).isSome = true := by decide
        exact Option.isSome_iff_exists.mp (this x hx))
      dp_no43
  have h61R : 61 ∈ R := by
    by_contra h61not
    exact phase1_contra (forbid := 61 :: baseForbid) (tblChild := tbl1) (tbl := ov61 :: tbl1)
      (leaves := smallLeaves) hR hRbase
      (fun p hp f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact fun h => h61not (h ▸ hp)
        · exact hRbase p hp f hf')
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact ⟨by decide, by decide, by decide⟩
        · exact hbase_prime f hf')
      hdiv hineq
      (fun e he => checkEntry1_mono (htbl1_all e he))
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | he'
        · exact check_ov61
        · exact checkEntry1_mono (htbl1_all e he'))
      (fun p ⟨c, hcp, hc3, hcd⟩ => by
        have hne : (31 : ℕ) ≠ p := fun h =>
          no_prime_gt3_pow23 (a := 5) (b := 0) hcp hc3 (by simpa [← h] using hcd)
        simp [ov61, hne])
      (by decide) (fun _ hx _ => hx)
      (fun x hx => by
        have : ∀ y ∈ smallLeaves, ((ov61 :: tbl1).find? (fun ep => ep.c == y)).isSome = true := by decide
        exact Option.isSome_iff_exists.mp (this x hx))
      dp_no61
  have h283R : 283 ∈ R := by
    by_contra h283not
    exact phase2_contra hR hRbase hdiv hineq h5R h11R h23R h29R h31R h43R h47R h61R h71R h127R
      ⟨by norm_num, by decide, by decide⟩ h283not check_ov283
      (fun c hcp hc3 hd => no_prime_gt3_pow23 (a := 3) (b := 2) hcp hc3 (by simpa [ov283] using hd))
      (by decide) fin_no283
  have h367R : 367 ∈ R := by
    by_contra h367not
    exact phase2_contra hR hRbase hdiv hineq h5R h11R h23R h29R h31R h43R h47R h61R h71R h127R
      ⟨by norm_num, by decide, by decide⟩ h367not check_ov367
      (fun c hcp hc3 hd => no_prime_gt3_pow23 (a := 3) (b := 1) hcp hc3 (by simpa [ov367] using hd))
      (by decide) fin_no367
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
