import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R1.H1
-- Credit: @para1lel
-- The same chain estimate applies in the parallel a ≡ 5 (mod 6) branch.

/-! Each non-Mersenne q ≡ 1 (mod 3) can charge its entire weight to an odd
prime divisor p of q+1. The balance identity lets each p be charged only once.
The generic chain bound (p+1)/(p-1) improves at p ≡ 2 (mod 3), since then
q+1 ≥ 4p. We also use the gap after 13, and pass that saving back to 7. -/

open Finset

private def factor (p : ℕ) : ℚ := ((p : ℚ)+1)/p
private def budget (p : ℕ) : ℚ :=
  if p = 7 then 56/51 else if p = 13 then 52/51 else
  if p % 3 = 2 then (2*(p : ℚ))/(2*p-1) else (p : ℚ)/(p-1)
private def weight (p : ℕ) : ℚ := factor p * budget p

private lemma budget_bounds {p : ℕ} (h : 3 < p) :
    1 ≤ budget p ∧ budget p ≤ (p : ℚ)/(p-1) := by
  have hq : 3 < (p : ℚ) := by exact_mod_cast h
  have h₁ : 0 < (p : ℚ)-1 := by linarith
  have h₂ : 0 < 2*(p : ℚ)-1 := by linarith
  unfold budget
  split_ifs with h7 h13 h3
  · subst p; norm_num
  · subst p; norm_num
  · exact ⟨(one_le_div h₂).mpr (by linarith),
      (div_le_div_iff₀ h₂ h₁).mpr (by nlinarith)⟩
  · exact ⟨(one_le_div h₁).mpr (by linarith),le_rfl⟩

private lemma weight_bounds {p : ℕ} (h : 3 < p) :
    1 ≤ weight p ∧ weight p ≤ ((p : ℚ)+1)/(p-1) := by
  have hp : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hf : 1 ≤ factor p := (one_le_div hp).mpr (by linarith)
  refine ⟨one_le_mul_of_one_le_of_one_le hf (budget_bounds h).1,?_⟩
  apply (mul_le_mul_of_nonneg_left (budget_bounds h).2 (zero_le_one.trans hf)).trans
  unfold factor
  rw [div_mul_div_cancel₀ hp.ne']

private lemma charge {p q : ℕ} (hp : p.Prime) (hp₃ : 3 < p) (hq : q.Prime)
    (hq₃ : 3 < q) (hmod : q % 3 ≠ 2) (hd : p ∣ q+1) : weight q ≤ budget p := by
  obtain ⟨k,hk⟩ := hd
  have ho := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hk₂ : 2 ∣ k := by
    have hd₂ : 2 ∣ p*k := by rw [← hk]; omega
    exact (Nat.prime_two.dvd_mul.mp hd₂).resolve_left
      (fun h => (show 2 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h))
  have hk₀ : k ≠ 0 := by intro he; rw [he,mul_zero] at hk; omega
  have lo : 2*p ≤ q+1 := by
    rw [hk,mul_comm 2]
    exact Nat.mul_le_mul_left p (by omega)
  have hq' : 3 < (q : ℚ) := by exact_mod_cast hq₃
  have hp' : 3 < (p : ℚ) := by exact_mod_cast hp₃
  have pos : 0 < (q : ℚ)-1 := by linarith
  have lo' : 2*(p : ℚ) ≤ q+1 := by exact_mod_cast lo
  unfold budget
  split_ifs with h7 h13 h3
  · subst p
    by_cases h : q = 13
    · subst q; norm_num [weight,factor,budget]
    have hu : 4 ≤ k := by omega
    have hu' : 27 ≤ (q : ℚ) := by exact_mod_cast (show 27 ≤ q by omega)
    exact (weight_bounds hq₃).2.trans ((div_le_iff₀ pos).mpr (by linarith))
  · subst p
    have hu : 8 ≤ k := by
      by_contra! h
      have hc : q = 25 ∨ q = 51 ∨ q = 77 := by omega
      rcases hc with h|h|h <;> subst q <;> exact (by decide : ¬ Nat.Prime _) hq
    have hu' : 103 ≤ (q : ℚ) := by exact_mod_cast (show 103 ≤ q by omega)
    exact (weight_bounds hq₃).2.trans ((div_le_iff₀ pos).mpr (by linarith))
  · have hn : k ≠ 2 := by
      intro he
      rw [he] at hk
      have hd : 3 ∣ q := by omega
      have := (Nat.dvd_prime hq).mp hd
      omega
    have hu : 4*p ≤ q+1 := by
      rw [hk,mul_comm 4]
      exact Nat.mul_le_mul_left p (by omega)
    have hu' : 4*(p : ℚ) ≤ q+1 := by exact_mod_cast hu
    exact (weight_bounds hq₃).2.trans
      ((div_le_div_iff₀ pos (by linarith : 0 < 2*(p : ℚ)-1)).mpr (by nlinarith))
  · exact (weight_bounds hq₃).2.trans
      ((div_le_div_iff₀ pos (by linarith : 0 < (p : ℚ)-1)).mpr (by nlinarith))

private lemma exceptional {E : Finset ℕ}
    (hp : ∀ p ∈ E, 3 < p ∧ p % 3 = 2 ∧ p.Prime)
    (hv : ∑ p ∈ E, (p+1).factorization 3 = 4) (hc : E.card ≤ 2) :
    ∏ p ∈ E, weight p ≤ 48/35 := by
  by_cases h5 : 5 ∈ E
  · rw [← sum_erase_add _ _ h5] at hv
    have h51 : (5+1 : ℕ).factorization 3 = 1 := by decide +kernel
    rw [h51] at hv
    have hsize : (E.erase 5).card = 1 := by
      rw [card_erase_of_mem h5]
      have hl : (E.erase 5).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hv
        omega
      have hc' := card_pos.mpr hl
      rw [card_erase_of_mem h5] at hc'
      omega
    obtain ⟨p,he⟩ := card_eq_one.mp hsize
    have he' : p ∈ E := mem_of_mem_erase (a := 5) (by rw [he]; simp)
    rw [he,sum_singleton] at hv
    obtain ⟨hl,hm,hpr⟩ := hp p he'
    have hd := (Nat.prime_three.pow_dvd_iff_le_factorization (show p+1 ≠ 0 by omega)).mpr
      (show 3 ≤ (p+1).factorization 3 by omega)
    have ho := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
    norm_num at hd
    have hl' : 53 ≤ (p : ℚ) := by exact_mod_cast (show 53 ≤ p by omega)
    have hw : weight p ≤ 36/35 := by
      simp only [weight,factor,budget,if_neg (show p ≠ 7 by omega),if_neg (show p ≠ 13 by omega),
        if_pos hm]
      have hq : 0 < (p : ℚ) := by linarith
      rw [div_mul_div_comm, ← mul_assoc, mul_comm _ (p : ℚ), mul_div_mul_left _ _ hq.ne']
      exact (div_le_iff₀ (by linarith : 0 < 2*(p : ℚ)-1)).mpr (by linarith)
    rw [← prod_erase_mul _ _ h5, he,prod_singleton,show weight 5 = 4/3 by norm_num [weight,factor,budget]]
    linarith
  · have hw : ∀ p ∈ E, weight p ≤ 8/7 := by
      intro p h
      obtain ⟨hl,hm,hpr⟩ := hp p h
      have hne : p ≠ 5 := by rintro rfl; exact h5 h
      have ho := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
      have hl' : 11 ≤ (p : ℚ) := by exact_mod_cast (show 11 ≤ p by omega)
      simp only [weight,factor,budget,if_neg (show p ≠ 7 by omega),if_neg (show p ≠ 13 by omega),
        if_pos hm]
      have hq : 0 < (p : ℚ) := by linarith
      rw [div_mul_div_comm, ← mul_assoc, mul_comm _ (p : ℚ), mul_div_mul_left _ _ hq.ne']
      exact (div_le_iff₀ (by linarith : 0 < 2*(p : ℚ)-1)).mpr (by linarith)
    calc
      _ ≤ ∏ _p ∈ E, (8/7 : ℚ) := prod_le_prod
        (fun p h => zero_le_one.trans (weight_bounds (hp p h).1).1) hw
      _ = (8/7 : ℚ)^E.card := prod_const _
      _ ≤ (8/7 : ℚ)^2 := pow_le_pow_right₀ (by norm_num) hc
      _ ≤ (48/35 : ℚ) := by norm_num

private def Binary (p : ℕ) := ∃ k : ℕ, p+1 = 2^k

private lemma mersenne_tail (S : Finset ℕ) (k : ℕ) (hk : 9 ≤ k)
    (hu : ∀ p ∈ S, ∃ i : ℕ, p+1 = 2^i ∧ k ≤ i) :
    ∏ p ∈ S, weight p ≤ (2 : ℚ)^k/(2^k-4) := by
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    have hpow : 512 ≤ (2 : ℚ)^k := by
      exact (show (512 : ℚ) ≤ 2^9 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hk)
    rcases S.eq_empty_or_nonempty with hS|hS
    · rw [hS,prod_empty]
      exact (one_le_div (by linarith : 0 < (2 : ℚ)^k-4)).mpr (by linarith)
    let p := S.min' hS
    have hp : p ∈ S := min'_mem _ _
    obtain ⟨i,he,hki⟩ := hu p hp
    have hpow' : (2 : ℚ)^k ≤ 2^i := pow_le_pow_right₀ (by norm_num) hki
    have hpi : (p : ℚ)+1 = 2^i := by exact_mod_cast he
    have hl : 3 < p := by exact_mod_cast (show 3 < (p : ℚ) by linarith)
    have htail := ih (S.erase p) (erase_ssubset hp) (i+1) (by omega) (by
      intro q hq
      obtain ⟨hne,hm⟩ := mem_erase.mp hq
      obtain ⟨j,hj,_⟩ := hu q hm
      refine ⟨j,hj,?_⟩
      by_contra! hle
      have hpow'' := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ i by omega)
      have hpq : p ≤ q := min'_le _ _ hm
      omega)
    rw [pow_succ] at htail
    rw [← mul_prod_erase _ _ hp]
    apply (mul_le_mul (weight_bounds hl).2 htail (by
      have ht : ∀ q ∈ S.erase p, 0 ≤ weight q := fun q h =>
        zero_le_one.trans (weight_bounds (hl.trans_le (min'_le _ _ (mem_erase.mp h).2))).1
      exact prod_nonneg ht) (by
        have : 0 < (p : ℚ)-1 := by linarith
        positivity)).trans
    rw [hpi,show (p : ℚ)-1 = 2^i-2 by linarith]
    have hx : 0 < (2 : ℚ)^k-4 := by linarith
    have hy : 0 < (2 : ℚ)^i-2 := by linarith
    have hz : 0 < (2 : ℚ)^i*2-4 := by linarith
    have hv : 0 < (2 : ℚ)^i-4 := by linarith
    apply le_trans _ (show (2 : ℚ)^i/(2^i-4) ≤ 2^k/(2^k-4) from
      (div_le_div_iff₀ hv hx).mpr (by nlinarith))
    field_simp
    nlinarith [sq_nonneg ((2 : ℚ)^i)]

private lemma mersenne_bound {M : Finset ℕ} (hp : ∀ p ∈ M, 3 < p ∧ p.Prime ∧ Binary p) :
    ∏ p ∈ M, weight p ≤ 1371/1000 := by
  have small : ∀ p ∈ M, p ≤ 255 → p ∈ ({7,31,127} : Finset ℕ) := by
    intro p h hl
    obtain ⟨hg,pr,k,hk⟩ := hp p h
    have hb : k ≤ 8 := by
      by_contra! hx
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ k from hx)
      omega
    have hcases : p = 7 ∨ p = 15 ∨ p = 31 ∨ p = 63 ∨ p = 127 ∨ p = 255 := by
      interval_cases k <;> norm_num at hk <;> omega
    have h3 : ¬ 3 ∣ p := fun hd => by have := (Nat.dvd_prime pr).mp hd; omega
    simp only [mem_insert,mem_singleton]
    omega
  rw [← prod_filter_mul_prod_filter_not M (fun p => p ≤ 255)]
  have h₁ : (∏ p ∈ M with p ≤ 255, weight p) ≤ ∏ p ∈ ({7,31,127} : Finset ℕ), weight p := by
    refine prod_le_prod_of_subset_of_one_le (fun p h => small p (mem_filter.mp h).1
      (mem_filter.mp h).2) (fun p h => zero_le_one.trans
        (weight_bounds (hp p (mem_filter.mp h).1).1).1) ?_
    intro p h _
    simp only [mem_insert,mem_singleton] at h
    exact (weight_bounds (by omega : 3 < p)).1
  have h₂ := mersenne_tail (M.filter fun p => ¬p ≤ 255) 9 le_rfl (by
    intro p h
    obtain ⟨hm,hl⟩ := mem_filter.mp h
    obtain ⟨k,hk⟩ := (hp p hm).2.2
    refine ⟨k,hk,?_⟩
    by_contra! hx
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 8 from by omega)
    omega)
  apply (mul_le_mul h₁ h₂ (prod_nonneg (fun p h => zero_le_one.trans
    (weight_bounds (hp p (mem_filter.mp h).1).1).1)) (by norm_num [weight,factor,budget])).trans
  norm_num [weight,factor,budget]

/-- Every non-binary positive integer has an odd prime divisor. -/
private lemma odd_divisor (q : ℕ) (h : ¬Binary q) : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ q+1 := by
  suffices aux : ∀ n : ℕ, 0 < n → ¬(∃ k : ℕ, n = 2^k) →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n from aux (q+1) (by omega) h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h₂
    have hn₁ : n ≠ 1 := by rintro rfl; exact h₂ ⟨0,rfl⟩
    obtain ⟨p,pr,hd⟩ := Nat.exists_prime_and_dvd hn₁
    by_cases he : p = 2
    · subst p
      obtain ⟨m,rfl⟩ := hd
      obtain ⟨p,pr,hp,hm⟩ := ih m (by omega) (by omega) (by
        rintro ⟨k,hk⟩
        exact h₂ ⟨k+1,by rw [hk,pow_succ,mul_comm]⟩)
      exact ⟨p,pr,hp,dvd_mul_of_dvd_right hm _⟩
    exact ⟨p,pr,he,hd⟩

/-- Taking valuations in the balance equation shows that a prime p>3
can occur in at most one of the shifted numbers, and must itself be in P. -/
private lemma supply {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (he : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))
    {p : ℕ} (pr : p.Prime) (hl : 3 < p) :
    (∑ q ∈ P, (q+1).factorization p) ≤ if p ∈ P then 1 else 0 := by
  have h : (∏ q ∈ P, (q+1)) ∣ 2^(a+1)*243*(∏ p ∈ P, p) := by rw [← he]; exact dvd_mul_left _ _
  have nn : ∏ q ∈ P, q ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hp q hq).ne_zero
  have hs : (∏ q ∈ P, (q+1)) ≠ 0 := prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero q
  have hv := (Nat.factorization_le_iff_dvd hs
    (show 2^(a+1)*243*(∏ p ∈ P, p) ≠ 0 by positivity)).mpr h p
  have hz : ¬ p ∣ 2^(a+1)*243 := by
    rw [pr.dvd_mul,show (243:ℕ) = 3^5 by norm_num]
    intro h
    rcases h with h|h <;> have := Nat.le_of_dvd (by norm_num) (pr.dvd_of_dvd_pow h) <;> omega
  rw [Nat.factorization_mul (by positivity) nn,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hz,zero_add,
    Nat.factorization_prod (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_prod (fun q hq => (hp q hq).ne_zero),
    Finsupp.finsetSum_apply,Finsupp.finsetSum_apply] at hv
  apply hv.trans
  have ht : ∀ q ∈ P, q.factorization p = if q = p then 1 else 0 := by
    intro q hq
    rw [(hp q hq).factorization,Finsupp.single_apply]
  rw [sum_congr rfl ht]
  simp

private lemma nonroot {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (he : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))
    {S : Finset ℕ} (hs : S ⊆ P) (hS : ∀ q ∈ S, q % 3 ≠ 2 ∧ ¬Binary q) :
    (∏ q ∈ S, weight q) ≤ ∏ p ∈ P, budget p := by
  have aux : ∀ q ∈ S, ∃ p, p.Prime ∧ 3 < p ∧ p ∣ q+1 := by
    intro q hq
    obtain ⟨p,pr,h2,hd⟩ := odd_divisor q (hS q hq).2
    have hm := (hS q hq).1
    have := pr.two_le
    have h3 : p ≠ 3 := by rintro rfl; omega
    exact ⟨p,pr,by omega,hd⟩
  choose! f hf using aux
  have sup (q : ℕ) (hq : q ∈ S) := supply (fun p h => (hp p h).1) he (hf q hq).1 (hf q hq).2.1
  have pos (q : ℕ) (hq : q ∈ S) : 0 < (q+1).factorization (f q) :=
    (hf q hq).1.factorization_pos_of_dvd (by omega) (hf q hq).2.2
  have sub : S.image f ⊆ P := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    have hl := single_le_sum (f := fun t => (t+1).factorization (f q))
      (fun _ _ => Nat.zero_le _) (hs hq)
    have hu := sup q hq
    have hpq := pos q hq
    split_ifs at hu <;> first | assumption | omega
  have inj : Set.InjOn f S := by
    intro q hq r hr her
    by_contra hne
    have hl := sum_le_sum_of_subset (f := fun t : ℕ => (t+1).factorization (f q))
      (show ({q,r} : Finset ℕ) ⊆ P by
        intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl
        · exact hs hq
        · exact hs hr)
    rw [sum_pair hne] at hl
    have hu := sup q hq
    have hpq := pos q hq
    have hpr := pos r hr
    rw [← her] at hpr
    split_ifs at hu <;> omega
  calc
    _ ≤ ∏ q ∈ S, budget (f q) := prod_le_prod
      (fun q hq => zero_le_one.trans (weight_bounds (hp q (hs hq)).2).1)
      (fun q hq => charge (hf q hq).1 (hf q hq).2.1 (hp q (hs hq)).1 (hp q (hs hq)).2
        (hS q hq).1 (hf q hq).2.2)
    _ = ∏ p ∈ S.image f, budget p := (prod_image inj).symm
    _ ≤ ∏ p ∈ P, budget p := prod_le_prod_of_subset_of_one_le sub
      (fun p h => zero_le_one.trans (budget_bounds (hp p (sub h)).2).1)
      (fun p h _ => (budget_bounds (hp p h).2).1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R1.H1 := by
  classical
  intro a P _ ha hp he _ _ _ hv hc
  let Q := P.filter fun p => p % 3 ≠ 2
  have hQ : Q ⊆ P := filter_subset _ _
  have h₁ := exceptional (E := P.filter fun p => p % 3 = 2) (by
    intro p h
    obtain ⟨h,hm⟩ := mem_filter.mp h
    exact ⟨(hp p h).2.1,hm,(hp p h).1⟩) hv hc
  have h₂ := mersenne_bound (M := Q.filter Binary) (by
    intro p h
    obtain ⟨h,hb⟩ := mem_filter.mp h
    exact ⟨(hp p (hQ h)).2.1,(hp p (hQ h)).1,hb⟩)
  have h₃ := nonroot (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) he
    (S := Q.filter fun p => ¬Binary p) ((filter_subset _ _).trans hQ) (by
      intro p h
      obtain ⟨h,hb⟩ := mem_filter.mp h
      exact ⟨(mem_filter.mp h).2,hb⟩)
  have hn (T : Finset ℕ) (ht : T ⊆ P) : 0 ≤ ∏ p ∈ T, weight p :=
    prod_nonneg fun p h => zero_le_one.trans (weight_bounds (hp p (ht h)).2.1).1
  have hub : ∏ p ∈ P, weight p ≤ (48/35 : ℚ)*(1371/1000)*(∏ p ∈ P, budget p) := by
    rw [← prod_filter_mul_prod_filter_not P (fun p => p % 3 = 2)]
    change _ * (∏ p ∈ Q, weight p) ≤ _
    rw [← prod_filter_mul_prod_filter_not Q Binary, ← mul_assoc]
    exact mul_le_mul (mul_le_mul h₁ h₂ (hn _ ((filter_subset _ _).trans hQ)) (by norm_num))
      h₃ (hn _ ((filter_subset _ _).trans hQ)) (by norm_num)
  have hb : 0 < ∏ p ∈ P, budget p := prod_pos fun p h =>
    zero_lt_one.trans_le (budget_bounds (hp p h).2.1).1
  unfold weight at hub
  rw [prod_mul_distrib] at hub
  have hu := (mul_le_mul_iff_left₀ hb).mp hub
  have hprod : 0 < ∏ p ∈ P, (p : ℚ) := prod_pos fun p h => by
    exact_mod_cast (hp p h).1.pos
  have he' : ((2 : ℚ)^a+1)*256*(∏ p ∈ P, ((p : ℚ)+1)) =
      2^(a+1)*243*(∏ p ∈ P, (p : ℚ)) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) he
    push_cast at h
    exact h
  unfold factor at hu
  rw [prod_div_distrib,div_le_iff₀ hprod] at hu
  have ha' : 256 ≤ (2 : ℚ)^a := by
    exact (show (256 : ℚ) ≤ 2^8 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [pow_succ] at he'
  have hq := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((2 : ℚ)^a+1)*256)
  nlinarith only [he',hq,mul_le_mul_of_nonneg_right ha' hprod.le,hprod]
