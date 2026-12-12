import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

/- A reciprocal-sum certificate for six square components, followed by saturation at 2, 5 and 17. -/

open Finset
private def fee (few : Bool) : ℕ := if few then 1600000 else 0
private def cost (few : Bool) (p : ℕ) : ℕ :=
  if 29 ≤ p ∧ p ≠ 31 ∧ p ≠ 37 ∧ Nat.gcd p 223092870 = 1 then
    if (p*p+1)%5 = 0 ∨ (few = false ∧ p = 29) then 10000000000 / p^3 + 1
    else max (10000000000 / p^3 + 1) (10000000000 / p^2 + 1 - fee few)
  else 0

private def block (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | k+1, a => block f k a + block f k (a + 2^k)

private lemma block_eq (f : ℕ → ℕ) (k a : ℕ) :
    block f k a = ∑ i ∈ range (2^k), f (a+i) := by
  induction k generalizing a with
  | zero => simp [block]
  | succ k ih =>
    rw [block,ih,ih,pow_succ,mul_two,sum_range_add]
    simp only [Nat.add_assoc]

private lemma cost_bound (few : Bool) :
    ∑ p ∈ range 4608, cost few p + 5 * fee few ≤ 25900000 := by
  rw [show 4608 = 2^12 + (2:ℕ)^9 from rfl,sum_range_add]
  change (∑ p ∈ range (2^12), cost few p) + (∑ p ∈ range (2^9), cost few (2^12+p)) + 5 * fee few ≤ 25900000
  rw [← block_eq, ← show block (cost few) 12 0 = ∑ p ∈ range (2^12), cost few p by simpa using block_eq (cost few) 12 0]
  cases few <;> decide +kernel


private def mass (n p : ℕ) : ℚ := 1 / (p : ℚ) ^ n.factorization p
private def squares (n : ℕ) :=
  n.primeFactors.filter (fun p => 29 ≤ p ∧ p ≤ 5000 ∧ n.factorization p = 2)

private lemma spaced (S : Finset ℕ) (d b : ℕ) (hd : 0 < d) (hb : 0 < b)
    (lo : ∀ p ∈ S, b + d ≤ p) (gap : ∀ p ∈ S, ∀ q ∈ S, p < q → p + d ≤ q) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ)^2 ≤ 1 / (d * (b : ℚ)) := by
  induction S using Finset.induction_on_min generalizing b with
  | empty => simp; positivity
  | insert p S lt ih =>
    have hp := lo p (mem_insert_self p S)
    have pos : 0 < p := by omega
    have g := ih p pos (fun q hq => gap p (mem_insert_self p S) q
      (mem_insert_of_mem hq) (lt q hq))
      (fun q hq r hr => gap q (mem_insert_of_mem hq) r (mem_insert_of_mem hr))
    rw [sum_insert (fun h => (lt_irrefl p) (lt p h))]
    refine le_trans (add_le_add_right g _) ?_
    have hp' : (b : ℚ) + d ≤ p := by exact_mod_cast hp
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hp' (show (0 : ℚ) ≤ p by positivity)]

private lemma tail_bound {n : ℕ} (S : Finset ℕ)
    (big : ∀ p ∈ S, 4608 ≤ p)
    (adm : ∀ p ∈ S, 2 ≤ n.factorization p ∧ (n.factorization p = 2 → p%10 = 1 ∨ p%10 = 9)) :
    ∑ p ∈ S, mass n p ≤ 44/1000000 := by
  have sq (r : ℕ) : ∑ p ∈ S.filter (fun p => n.factorization p = 2 ∧ p%10 = r),
      mass n p ≤ 1 / (10 * (4590 : ℚ)) := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (spaced _ 10 4590 (by decide) (by decide) ?_ ?_)
    · intro p hp
      rw [mass,(mem_filter.mp hp).2.1]
    · intro p hp
      have := big p (mem_filter.mp hp).1
      omega
    · intro p hp q hq
      have h1 := (mem_filter.mp hp).2.2
      have h2 := (mem_filter.mp hq).2.2
      omega
  have cub : ∑ p ∈ S, (1 : ℚ) / (p : ℚ)^2 ≤ 1 / (1 * (4590 : ℚ)) :=
    spaced S 1 4590 (by decide) (by decide) (fun p h => by have := big p h; omega)
      (fun _ _ _ _ h => h)
  have bound : ∑ p ∈ S, mass n p ≤
      (∑ p ∈ S.filter (fun p => n.factorization p = 2 ∧ p%10 = 1), mass n p) +
      (∑ p ∈ S.filter (fun p => n.factorization p = 2 ∧ p%10 = 9), mass n p) +
      (∑ p ∈ S, (1 : ℚ) / (p : ℚ)^2) / 4600 := by
    rw [sum_filter,sum_filter,sum_div,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have h := adm p hp
    have hpos : (4608 : ℚ) ≤ p := by exact_mod_cast big p hp
    by_cases e : n.factorization p = 2
    · rcases h.2 e with hr | hr <;> norm_num [hr,e,mass] <;> positivity
    · rw [if_neg (by tauto),if_neg (by tauto),zero_add,zero_add,div_div]
      have hge : (1 : ℚ) ≤ p := by linarith
      have ht := pow_le_pow_right₀ hge (show 3 ≤ n.factorization p by omega)
      unfold mass
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show (4600:ℚ) ≤ p by linarith) (sq_nonneg (p : ℚ))]
  linarith [sq 1,sq 9]

private lemma round_up {p e : ℕ} (hp : 0 < p) :
    (1 : ℚ) / (p : ℚ)^e ≤ ((10000000000 / p^e + 1 : ℕ) : ℚ) / 10000000000 := by
  have h : 10000000000 < (10000000000 / p^e + 1) * p^e :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast h.le

private lemma prefix_cost {p n : ℕ} (few : Bool) (hp : p ∈ n.primeFactors)
    (h : 29 ≤ p ∧ p ≠ 31 ∧ p ≠ 37 ∧ Nat.gcd p 223092870 = 1)
    (hi : p < 4608) (he : 2 ≤ n.factorization p)
    (h5 : n.factorization p = 2 → (p*p+1)%5 ≠ 0)
    (h29 : few = false → n.factorization 29 ≠ 2) :
    mass n p ≤ ((cost few p : ℚ) + (if p ∈ squares n then (fee few : ℚ) else 0)) / 10000000000 := by
  have pp := (Nat.prime_of_mem_primeFactors hp).pos
  have h1 : (1 : ℚ) ≤ p := by exact_mod_cast pp
  unfold mass cost
  rw [if_pos h]
  by_cases he2 : n.factorization p = 2
  · have no : ¬ ((p*p+1)%5 = 0 ∨ (few = false ∧ p = 29)) := by
      rintro (ha|⟨hf,rfl⟩)
      · exact h5 he2 ha
      · exact h29 hf he2
    have hs : p ∈ squares n := mem_filter.mpr ⟨hp,h.1,by omega,he2⟩
    rw [if_neg no,if_pos hs,he2]
    refine (round_up pp).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact_mod_cast (show (10000000000 / p^2 + 1 : ℕ) ≤
        max (10000000000 / p^3 + 1) (10000000000 / p^2 + 1 - fee few) + fee few by omega)
  · refine le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ h1 (show 3 ≤ n.factorization p by omega))) ?_
    refine (round_up pp).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    refine le_trans ?_ (le_add_of_nonneg_right (by split <;> positivity))
    split
    · exact le_rfl
    · exact_mod_cast le_max_left _ _

private lemma prefix_bound {n : ℕ} (few : Bool) (S : Finset ℕ)
    (hi : ∀ p ∈ S, p < 4608)
    (upper : ∀ p ∈ S, mass n p ≤
      ((cost few p : ℚ) + (if p ∈ squares n then (fee few : ℚ) else 0)) / 10000000000)
    (small : few = true → (squares n).card ≤ 5) :
    ∑ p ∈ S, mass n p ≤ 259 / 100000 := by
  have hc : ∑ p ∈ S, cost few p ≤ ∑ p ∈ range 4608, cost few p :=
    sum_le_sum_of_subset (fun p hp => mem_range.mpr (hi p hp))
  have hs : (S.filter (fun p => p ∈ squares n)).card * fee few ≤ 5 * fee few := by
    cases few with
    | false => simp [fee]
    | true => exact Nat.mul_le_mul_right _ ((card_le_card (show S.filter (fun p => p ∈ squares n) ⊆
        squares n from fun p hp => (mem_filter.mp hp).2)).trans (small rfl))
  have hn := (Nat.add_le_add hc hs).trans (cost_bound few)
  refine (sum_le_sum upper).trans ?_
  rw [← sum_div,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  have hq : (∑ p ∈ S, (cost few p : ℚ)) +
      ((S.filter (fun p => p ∈ squares n)).card : ℚ) * fee few ≤ 25900000 := by exact_mod_cast hn
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

private def basic : Finset ℕ := {5,7,11,13,17,19,23,31,37}
private def fixed : Finset ℕ := insert 2 (insert 3 basic)
private def extra (n : ℕ) := n.primeFactors \ fixed

private structure Data (n : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  two : 24 ≤ n.factorization 2
  three : n.factorization 3 = 5
  simple : ∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔ p ∈ basic

private lemma fixed_sub {n : ℕ} (h : Data n) : fixed ⊆ n.primeFactors := by
  intro p hp
  refine Finsupp.mem_support_iff.mpr (show n.factorization p ≠ 0 from ?_)
  rcases mem_insert.mp hp with rfl | h'
  · have := h.two; omega
  rcases mem_insert.mp h' with rfl | h'
  · rw [h.three]; decide
  rw [((h.simple p).mpr h').2.2]; decide

private lemma extra_data {n p : ℕ} (h : Data n) (hp : p ∈ extra n) :
    (29 ≤ p ∧ p ≠ 31 ∧ p ≠ 37 ∧ Nat.gcd p 223092870 = 1) ∧ 2 ≤ n.factorization p := by
  obtain ⟨hm,out⟩ := mem_sdiff.mp hp
  obtain ⟨pr,d,nz⟩ := Nat.mem_primeFactors.mp hm
  have ge : 29 ≤ p := by
    by_contra! hlt
    have cert : ∀ x ∈ range 29, Nat.Prime x → x ∈ fixed := by decide +kernel
    exact out (cert p (mem_range.mpr hlt) pr)
  have cop : Nat.Coprime p 223092870 := by
    rw [show 223092870 = 2*3*5*7*11*13*17*19*23 by decide]
    simp only [Nat.coprime_mul_iff_right]
    repeat' first | constructor | exact (Nat.coprime_primes pr (by norm_num)).mpr (by omega)
  refine ⟨⟨ge,fun a => out (a.symm ▸ (by decide : 31 ∈ fixed)),
      fun a => out (a.symm ▸ (by decide : 37 ∈ fixed)),cop.gcd_eq_one⟩,?_⟩
  have h1 : n.factorization p ≠ 1 := fun e =>
    out (mem_insert_of_mem (mem_insert_of_mem ((h.simple p).mp ⟨pr,by omega,e⟩)))
  have := pr.factorization_pos_of_dvd nz d
  omega

private lemma balance {n : ℕ} (h : Data n) (r : ℕ) :
    (∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization r) =
    (2:ℕ).factorization r + n.factorization r := by
  have eq := congrArg (fun x : ℕ => x.factorization r) (prod_eq_two_mul h.perfect)
  rw [Nat.factorization_prod (by intro q _; positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) h.perfect.2.ne',Finsupp.add_apply] at eq
  exact eq

private lemma saturated {n p q r : ℕ} (h : Data n) (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (ne : p ≠ q) (pr : r.Prime) (nr : r ≠ 2) (e : n.factorization r = 1)
    (d : r ∣ 1 + q ^ n.factorization q) : ¬ r ∣ 1 + p ^ n.factorization p := by
  intro d'
  let f := fun t : ℕ => (1 + t ^ n.factorization t).factorization r
  have lo : 1 ≤ f p := pr.factorization_pos_of_dvd (by positivity) d'
  have lo' : 1 ≤ f q := pr.factorization_pos_of_dvd (by positivity) d
  have hq' := mem_erase.mpr ⟨ne.symm,hq⟩
  have low := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hq'
  have eq := sum_erase_add _ f hp
  have total : (∑ t ∈ n.primeFactors, f t) = 1 := by
    unfold f
    rw [balance h,e,Nat.prime_two.factorization,Finsupp.single_apply,if_neg nr.symm]
  omega

private lemma no_five {n p : ℕ} (h : Data n) (hp : p ∈ extra n) (he : n.factorization p = 2) :
    (p*p+1)%5 ≠ 0 := by
  have ne : p ≠ 19 := by have := (extra_data h hp).1.1; omega
  have h5 := ((h.simple 5).mpr (by decide)).2.2
  have h19 := ((h.simple 19).mpr (by decide)).2.2
  have hh := saturated h (mem_sdiff.mp hp).1 (fixed_sub h (by decide : 19 ∈ fixed))
    ne (by norm_num : Nat.Prime 5) (by decide) h5 (by rw [h19]; decide)
  rw [he,pow_two,add_comm,Nat.dvd_iff_mod_eq_zero] at hh
  exact hh

private lemma residue {n p : ℕ} (h : Data n) (hp : p ∈ extra n) (he : n.factorization p = 2) :
    p%10 = 1 ∨ p%10 = 9 := by
  have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have ge := (extra_data h hp).1.1
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have nd : ¬ 5 ∣ p := fun d => (show 5 ≠ p by omega)
    ((Nat.prime_dvd_prime_iff_eq (by norm_num) pr).mp d)
  rw [Nat.dvd_iff_mod_eq_zero] at nd
  have d := no_five h hp he
  rw [Nat.add_mod,Nat.mul_mod] at d
  have m : p%5 = 1 ∨ p%5 = 4 := by
    have hlt := Nat.mod_lt p (by decide : 0 < 5)
    interval_cases p%5 <;> omega
  omega

private lemma total_mass {n : ℕ} (h : Data n) (few : Bool)
    (h29 : few = false → n.factorization 29 ≠ 2)
    (small : few = true → (squares n).card ≤ 5) :
    ∑ p ∈ extra n, mass n p ≤ 2634 / 1000000 := by
  rw [← sum_filter_add_sum_filter_not (extra n) (fun p => p < 4608)]
  have pref := prefix_bound (n := n) few ((extra n).filter (fun p => p < 4608))
    (fun p hp => (mem_filter.mp hp).2) (by
      intro p hp
      obtain ⟨hm,hi⟩ := mem_filter.mp hp
      obtain ⟨data,he⟩ := extra_data h hm
      exact prefix_cost few (mem_sdiff.mp hm).1 data hi he (no_five h hm) h29) small
  have suff := tail_bound (n := n) ((extra n).filter (fun p => ¬p < 4608))
    (fun p hp => le_of_not_gt (mem_filter.mp hp).2) (by
      intro p hp
      have hm := (mem_filter.mp hp).1
      exact ⟨(extra_data h hm).2,residue h hm⟩)
  exact (add_le_add pref suff).trans (by norm_num)

private lemma reciprocal_product (f : ℕ → ℚ) (S : Finset ℕ) (nonneg : ∀ p, 0 ≤ f p) :
    (∏ p ∈ S, (1+f p)) * (1 - ∑ p ∈ S, f p) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T out ih =>
    rw [sum_insert out,prod_insert out,mul_comm (1+f p),mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg (fun q _ => by linarith [nonneg q]))) ih
    have ht : 0 ≤ ∑ q ∈ T, f q := sum_nonneg (fun q _ => nonneg q)
    nlinarith [sq_nonneg (f p),mul_nonneg (nonneg p) ht]

private lemma abundant {n : ℕ} (h : Data n) : 2634 / 1000000 < ∑ p ∈ extra n, mass n p := by
  have hv : ∏ p ∈ n.primeFactors, (1 + mass n p) = 2 := by
    apply mul_right_cancel₀ (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr h.perfect.2.ne')
    calc
      _ = (∏ p ∈ n.primeFactors, (1 + mass n p)) *
          ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
        congr 1
        exact_mod_cast Nat.prod_primeFactors_pow_factorization h.perfect.2.ne'
      _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) := by
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro p hp
        have hpos := (Nat.prime_of_mem_primeFactors hp).pos
        rw [mass,add_mul,one_mul,div_mul_cancel₀ _ (by positivity),add_comm]
      _ = _ := by exact_mod_cast prod_eq_two_mul h.perfect
  have basic_eq : ∏ p ∈ basic, (1+mass n p) = ∏ p ∈ basic, (1 + (1:ℚ) / p) := by
    apply prod_congr rfl
    intro p hp
    rw [mass,((h.simple p).mpr hp).2.2,pow_one]
  have fixed_le : ∏ p ∈ fixed, (1+mass n p) < 199473 / 100000 := by
    rw [fixed,prod_insert (by decide : 2 ∉ insert 3 basic),prod_insert (by decide : 3 ∉ basic),
      basic_eq,mass,mass,h.three]
    have h2 : (1:ℚ) / (2:ℚ) ^ n.factorization 2 ≤ 1 / (2:ℚ)^24 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h.two)
    norm_num [basic] at h2 ⊢
    linarith
  have hl := reciprocal_product (mass n) (extra n) (by intro p; unfold mass; positivity)
  by_contra! bad
  have hp : 0 < ∏ p ∈ fixed, (1 + mass n p) := prod_pos (by intro i _; unfold mass; positivity)
  have eq : (∏ p ∈ extra n, (1 + mass n p)) * ∏ p ∈ fixed, (1 + mass n p) = 2 :=
    (prod_sdiff (fixed_sub h)).trans hv
  have hu := mul_le_mul_of_nonneg_right hl hp.le
  rw [mul_right_comm,eq,one_mul] at hu
  linarith

/-- The fixed odd primes supply 21 factors of two. -/
private lemma binary {n : ℕ} (h : Data n) : (extra n).card + 20 ≤ n.factorization 2 := by
  let f := fun p : ℕ => (1+p^n.factorization p).factorization 2
  have known : ∑ p ∈ basic, f p = 19 := by
    calc
      _ = ∑ p ∈ basic, (1+p).factorization 2 := by
        apply sum_congr rfl
        intro p hp
        unfold f
        rw [((h.simple p).mpr hp).2.2,pow_one]
      _ = _ := by decide +kernel
  have fixed_lo : 21 ≤ ∑ p ∈ fixed, f p := by
    rw [fixed,sum_insert (by decide : 2 ∉ insert 3 basic),sum_insert (by decide : 3 ∉ basic),known]
    have h3 : f 3 = 2 := by unfold f; rw [h.three]; decide +kernel
    omega
  have extra_lo : (extra n).card ≤ ∑ p ∈ extra n, f p := by
    calc
      _ = ∑ _p ∈ extra n, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have pr := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
        have ge := (extra_data h hp).1.1
        have ho := pr.odd_of_ne_two (by omega)
        have := Nat.odd_iff.mp (show Odd (p^n.factorization p) from ho.pow)
        exact Nat.prime_two.factorization_pos_of_dvd (by positivity) (by omega)
  have eq : (∑ q ∈ extra n, f q) + (∑ q ∈ fixed, f q) = 1 + n.factorization 2 := by
    rw [extra,sum_sdiff (fixed_sub h)]
    unfold f
    rw [balance h,Nat.prime_two.factorization,Finsupp.single_eq_same]
  omega

private lemma follows {n p q : ℕ} (h : Data n) (hp : p ∈ n.primeFactors) (pr : q.Prime)
    (ne : q ≠ 2) (d : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  have m := dvd_prod_of_mem (fun t : ℕ => 1 + t ^ n.factorization t) hp
  rw [prod_eq_two_mul h.perfect] at m
  have dn := (pr.dvd_mul.mp (d.trans m)).resolve_left
    (fun hq => ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hq))
  exact Nat.mem_primeFactors.mpr ⟨pr,dn,h.perfect.2.ne'⟩

private lemma sq_extra {n : ℕ} (h : Data n) : squares n ⊆ extra n := by
  intro p hp
  obtain ⟨hm,hg,_,he⟩ := mem_filter.mp hp
  refine mem_sdiff.mpr ⟨hm,fun a => ?_⟩
  rcases mem_insert.mp a with rfl | a
  · omega
  rcases mem_insert.mp a with rfl | a
  · omega
  have := ((h.simple p).mpr a).2.2
  omega

/-- At exponent 28, 421 and 15790321 occupy both places outside the
six required squares. Thus 61, 1861, 1229 and 773 must all have exponent
two, contradicting saturation of the valuation at 5. -/
private lemma exclude_28 {n : ℕ} (h : Data n) (e : n.factorization 2 = 28)
    (e29 : n.factorization 29 = 2) (six : 6 ≤ (squares n).card) (d61 : 61^2 ∣ n) : False := by
  have mem2 := fixed_sub h (by decide : 2 ∈ fixed)
  have mem29 := Finsupp.mem_support_iff.mpr (show n.factorization 29 ≠ 0 by omega)
  have mem421 : 421 ∈ n.primeFactors := follows h mem29 (by norm_num) (by decide)
    (by rw [e29]; decide)
  have out421 : 421 ∉ squares n := by
    intro ha
    have e421 := (mem_filter.mp ha).2.2.2
    have e17 := ((h.simple 17).mpr (by decide)).2.2
    exact saturated h mem421 mem2 (by decide) (by norm_num : Nat.Prime 17) (by decide) e17
      (by rw [e]; decide) (by rw [e421]; decide)
  have big : 15790321 ∈ n.primeFactors := follows h mem2 (by norm_num) (by decide)
    (by rw [e]; decide)
  have out : 15790321 ∉ insert 421 (squares n) := by
    intro ha
    have hi := (mem_filter.mp ((mem_insert.mp ha).resolve_left (by decide))).2.2.1
    exact (by decide : ¬15790321 ≤ 5000) hi
  let W := insert 15790321 (insert 421 (squares n))
  have sub : W ⊆ extra n := insert_subset (mem_sdiff.mpr ⟨big,by decide⟩)
    (insert_subset (mem_sdiff.mpr ⟨mem421,by decide⟩) (sq_extra h))
  have eq : W = extra n := by
    apply eq_of_subset_of_card_le sub
    rw [show W = _ from rfl,card_insert_of_notMem out,card_insert_of_notMem out421]
    have := binary h
    omega
  have force (p : ℕ) (pm : p ∈ n.primeFactors) (pf : p ∉ fixed) (n1 : p ≠ 15790321)
      (n2 : p ≠ 421) : n.factorization p = 2 := by
    have hh : p ∈ W := eq.symm ▸ (show p ∈ extra n from mem_sdiff.mpr ⟨pm,pf⟩)
    have hh' := (mem_insert.mp hh).resolve_left n1
    exact (mem_filter.mp ((mem_insert.mp hh').resolve_left n2)).2.2.2
  have m61 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 61),
    Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) d61,h.perfect.2.ne'⟩
  have e61 := force 61 m61 (by decide) (by decide) (by decide)
  have m1861 : 1861 ∈ n.primeFactors := follows h m61 (by norm_num) (by decide)
    (by rw [e61]; decide)
  have e1861 := force 1861 m1861 (by decide) (by decide) (by decide)
  have m1229 : 1229 ∈ n.primeFactors := follows h m1861 (by norm_num) (by decide)
    (by rw [e1861]; decide)
  have e1229 := force 1229 m1229 (by decide) (by decide) (by decide)
  have m773 : 773 ∈ n.primeFactors := follows h m1229 (by norm_num) (by decide)
    (by rw [e1229]; decide)
  have e773 := force 773 m773 (by decide) (by decide) (by decide)
  exact no_five h (mem_sdiff.mpr ⟨m773,by decide⟩) e773 (by decide)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n hn ha h3 hs
  rw [← Nat.factorization_def _ Nat.prime_two] at ha ⊢
  have h : Data n := ⟨hn,ha,h3,hs⟩
  have h29 : n.factorization 29 = 2 := by
    by_contra bad
    exact (not_le.mpr (abundant h)) (total_mass h false (fun _ => bad) (by simp))
  have six : 6 ≤ (squares n).card := by
    by_contra! bad
    exact (not_le.mpr (abundant h)) (total_mass h true (by simp) (fun _ => by omega))
  refine ⟨h29,six,?_⟩
  intro d61 h4
  have lo := binary h
  have hi := card_le_card (sq_extra h)
  have ne : n.factorization 2 ≠ 28 := fun e => exclude_28 h e h29 six d61
  omega
