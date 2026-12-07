import OMAStatements.S_oeis_a379753

open OMA.S_oeis_a379753

/-- Weight of the divisor `d` of `n`: one factor per prime `p` of `n`, namely `α` if `p` divides
both `d` and `n / d`, `β` if it divides only `d`, `γ` if it does not divide `d`. -/
def OMA.W (α β γ : ℤ) (n d : ℕ) : ℤ :=
  ∏ p ∈ n.primeFactors, if p ∣ d then (if p ∣ n / d then α else β) else γ

/-- Sum of the weights of all divisors. -/
def OMA.G (α β γ : ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, OMA.W α β γ n d

/-- Number of divisors `d` with the three conditions of `cnt`, without `d < n / d`. -/
def OMA.M (n : ℕ) : ℕ :=
  (n.divisors.filter fun d =>
    1 < Nat.gcd d (n / d) ∧ ¬ (∀ p ∈ d.primeFactors, p ∣ n / d) ∧
      ¬ (∀ p ∈ (n / d).primeFactors, p ∣ d)).card


lemma OMA.W_mul_aux (α β γ : ℤ) {m n d1 d2 p : ℕ} (h : m.Coprime n) (hp : p ∈ m.primeFactors)
    (hd1 : d1 ∣ m) (hd2 : d2 ∣ n) :
    (if p ∣ d1 * d2 then (if p ∣ m * n / (d1 * d2) then α else β) else γ) =
      (if p ∣ d1 then (if p ∣ m / d1 then α else β) else γ) := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hpn : ¬ p ∣ n := fun hpn => hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h hpm hpn)
  have h2 : ¬ p ∣ d2 := fun hd => hpn (hd.trans hd2)
  have h3 : ¬ p ∣ n / d2 := fun hd => hpn (hd.trans (Nat.div_dvd_of_dvd hd2))
  rw [Nat.mul_div_mul_comm hd1 hd2]
  simp only [hpp.dvd_mul, h2, h3, or_false]

lemma OMA.W_mul (α β γ : ℤ) {m n d1 d2 : ℕ} (h : m.Coprime n) (hd1 : d1 ∣ m) (hd2 : d2 ∣ n) :
    OMA.W α β γ (m * n) (d1 * d2) = OMA.W α β γ m d1 * OMA.W α β γ n d2 := by
  unfold OMA.W
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · exact Finset.prod_congr rfl fun p hp => OMA.W_mul_aux α β γ h hp hd1 hd2
  · refine Finset.prod_congr rfl fun p hp => ?_
    have := OMA.W_mul_aux α β γ h.symm hp hd2 hd1
    rwa [mul_comm d2 d1, mul_comm n m] at this

lemma OMA.G_mul (α β γ : ℤ) {m n : ℕ} (h : m.Coprime n) (hm : 0 < m) (hn : 0 < n) :
    OMA.G α β γ (m * n) = OMA.G α β γ m * OMA.G α β γ n := by
  unfold OMA.G
  rw [Nat.Coprime.divisors_mul h, Finset.sum_map, Finset.sum_mul_sum]
  refine (Finset.sum_attach (m.divisors ×ˢ n.divisors)
    (fun x => OMA.W α β γ (m * n) (x.1 * x.2))).trans ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  exact OMA.W_mul α β γ h (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)

lemma OMA.G_pp (α β γ : ℤ) {p x : ℕ} (hp : p.Prime) (hx : 1 ≤ x) :
    OMA.G α β γ (p ^ x) = ((x : ℤ) - 1) * α + β + γ := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  unfold OMA.G OMA.W
  rw [Nat.sum_divisors_prime_pow hp, Nat.primeFactors_prime_pow (by omega) hp]
  simp only [Finset.prod_singleton]
  have key : ∀ i ∈ Finset.range (y + 2),
      (if p ∣ p ^ i then (if p ∣ p ^ (y + 1) / p ^ i then α else β) else γ) =
        (if i = 0 then γ else if i = y + 1 then β else α) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos]
    have e : ∀ k, p ∣ p ^ k ↔ k ≠ 0 := fun k =>
      ⟨fun hk h0 => by subst h0; exact hp.one_lt.ne' (Nat.dvd_one.mp (by simpa using hk)),
       fun hk => dvd_pow_self p hk⟩
    simp only [e]
    split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl key, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true, add_left_inj]
  have : ∀ i ∈ Finset.range y, (if i = y then β else α) = α := by
    intro i hi; rw [Finset.mem_range] at hi; rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl this]
  simp
  ring

lemma OMA.card_split (n : ℕ) (hn : 0 < n) (Q : ℕ → Prop) [DecidablePred Q]
    (hsymm : ∀ d ∈ n.divisors, Q d → Q (n / d)) (hne : ∀ d ∈ n.divisors, Q d → d ≠ n / d) :
    2 * (n.divisors.filter fun d => d < n / d ∧ Q d).card = (n.divisors.filter Q).card := by
  have hinv : ∀ d ∈ n.divisors, n / d ∈ n.divisors ∧ n / (n / d) = d := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    exact ⟨Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hdn, hn.ne'⟩, Nat.div_div_self hdn hn.ne'⟩
  have hswap : (n.divisors.filter fun d => n / d < d ∧ Q d).card =
      (n.divisors.filter fun d => d < n / d ∧ Q d).card := by
    apply Finset.card_nbij' (fun d => n / d) (fun d => n / d)
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd ⊢
      obtain ⟨h1, h2⟩ := hinv d hd.1
      refine ⟨h1, ?_, hsymm d hd.1 hd.2.2⟩
      rw [h2]
      exact hd.2.1
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd ⊢
      obtain ⟨h1, h2⟩ := hinv d hd.1
      refine ⟨h1, ?_, hsymm d hd.1 hd.2.2⟩
      rw [h2]
      exact hd.2.1
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd
      exact (hinv d hd.1).2
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd
      exact (hinv d hd.1).2
  have hU : n.divisors.filter Q = (n.divisors.filter fun d => d < n / d ∧ Q d) ∪
      (n.divisors.filter fun d => n / d < d ∧ Q d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hd, hq⟩
      rcases lt_or_gt_of_ne (hne d hd hq) with h | h
      · exact Or.inl ⟨hd, h, hq⟩
      · exact Or.inr ⟨hd, h, hq⟩
    · rintro (⟨hd, -, hq⟩ | ⟨hd, -, hq⟩) <;> exact ⟨hd, hq⟩
  have hD : Disjoint (n.divisors.filter fun d => d < n / d ∧ Q d)
      (n.divisors.filter fun d => n / d < d ∧ Q d) := by
    rw [Finset.disjoint_filter]
    rintro d - ⟨h1, -⟩ ⟨h2, -⟩
    omega
  rw [hU, Finset.card_union_of_disjoint hD, hswap]
  ring

lemma OMA.two_cnt (n : ℕ) (hn : 0 < n) : 2 * cnt n = OMA.M n := by
  unfold cnt OMA.M
  apply OMA.card_split n hn (fun d => 1 < Nat.gcd d (n / d) ∧
    ¬ (∀ p ∈ d.primeFactors, p ∣ n / d) ∧ ¬ (∀ p ∈ (n / d).primeFactors, p ∣ d))
  · intro d hd hq
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    simp only [Nat.div_div_self hdn hn.ne']
    exact ⟨by rw [Nat.gcd_comm]; exact hq.1, hq.2.2, hq.2.1⟩
  · intro d _ hq h
    apply hq.2.1
    intro p hp
    rw [← h]
    exact Nat.dvd_of_mem_primeFactors hp

lemma OMA.W_eq (α β γ : ℤ) (n d : ℕ) : OMA.W α β γ n d =
    α ^ ((n.primeFactors.filter fun p => p ∣ d).filter fun p => p ∣ n / d).card *
    β ^ ((n.primeFactors.filter fun p => p ∣ d).filter fun p => ¬ p ∣ n / d).card *
    γ ^ (n.primeFactors.filter fun p => ¬ p ∣ d).card := by
  unfold OMA.W
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.prod_const]

lemma OMA.M_point (n d : ℕ) (hn : 0 < n) (hd : d ∣ n) :
    (if (1 < Nat.gcd d (n / d) ∧ ¬ (∀ p ∈ d.primeFactors, p ∣ n / d) ∧
      ¬ (∀ p ∈ (n / d).primeFactors, p ∣ d)) then (1 : ℤ) else 0) =
    OMA.W 1 1 1 n d - OMA.W 1 1 0 n d - OMA.W 1 0 1 n d - OMA.W 0 1 1 n d
      + OMA.W 1 0 0 n d + OMA.W 0 1 0 n d + OMA.W 0 0 1 n d - OMA.W 0 0 0 n d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hd
    omega
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hA : 1 < Nat.gcd d (n / d) ↔
      ((n.primeFactors.filter fun p => p ∣ d).filter fun p => p ∣ n / d).card ≠ 0 := by
    rw [Finset.card_ne_zero, Finset.filter_nonempty_iff]
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · intro h
      have hnc : ¬ Nat.Coprime d (n / d) := by
        unfold Nat.Coprime
        omega
      obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      exact ⟨p, ⟨⟨hp, h1.trans hd, hn.ne'⟩, h1⟩, h2⟩
    · rintro ⟨p, ⟨⟨hp, -, -⟩, h1⟩, h2⟩
      have hg : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd h1 h2
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hd0)) hg
      have := hp.two_le
      omega
  have hT : ¬ (∀ p ∈ d.primeFactors, p ∣ n / d) ↔
      ((n.primeFactors.filter fun p => p ∣ d).filter fun p => ¬ p ∣ n / d).card ≠ 0 := by
    rw [Finset.card_ne_zero, Finset.filter_nonempty_iff]
    simp only [Finset.mem_filter, Nat.mem_primeFactors, not_forall, exists_prop]
    constructor
    · rintro ⟨p, ⟨hp, h1, -⟩, h2⟩
      exact ⟨p, ⟨⟨hp, h1.trans hd, hn.ne'⟩, h1⟩, h2⟩
    · rintro ⟨p, ⟨⟨hp, -, -⟩, h1⟩, h2⟩
      exact ⟨p, ⟨hp, h1, hd0⟩, h2⟩
  have hZ : ¬ (∀ p ∈ (n / d).primeFactors, p ∣ d) ↔
      (n.primeFactors.filter fun p => ¬ p ∣ d).card ≠ 0 := by
    rw [Finset.card_ne_zero, Finset.filter_nonempty_iff]
    simp only [Nat.mem_primeFactors, not_forall, exists_prop]
    constructor
    · rintro ⟨p, ⟨hp, h1, -⟩, h2⟩
      exact ⟨p, ⟨hp, h1.trans (Nat.div_dvd_of_dvd hd), hn.ne'⟩, h2⟩
    · rintro ⟨p, ⟨hp, h1, -⟩, h2⟩
      have h3 : p ∣ d * (n / d) := by rw [hmul]; exact h1
      exact ⟨p, ⟨hp, (hp.dvd_mul.mp h3).resolve_left h2, hq0⟩, h2⟩
  simp only [OMA.W_eq, hA, hT, hZ]
  generalize ((n.primeFactors.filter fun p => p ∣ d).filter fun p => p ∣ n / d).card = a
  generalize ((n.primeFactors.filter fun p => p ∣ d).filter fun p => ¬ p ∣ n / d).card = b
  generalize (n.primeFactors.filter fun p => ¬ p ∣ d).card = c
  obtain ha | ha := eq_or_ne a 0 <;> obtain hb | hb := eq_or_ne b 0 <;>
    obtain hc | hc := eq_or_ne c 0 <;> simp [ha, hb, hc]

lemma OMA.M_eq (n : ℕ) (hn : 0 < n) :
    (OMA.M n : ℤ) = OMA.G 1 1 1 n - OMA.G 1 1 0 n - OMA.G 1 0 1 n - OMA.G 0 1 1 n
      + OMA.G 1 0 0 n + OMA.G 0 1 0 n + OMA.G 0 0 1 n - OMA.G 0 0 0 n := by
  unfold OMA.M OMA.G
  rw [Finset.natCast_card_filter]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  exact OMA.M_point n d hn (Nat.dvd_of_mem_divisors hd)

lemma OMA.not_dvd_pow {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h : p ≠ r) (n : ℕ) :
    ¬ p ∣ r ^ n := by
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hd))

lemma OMA.not_dvd_mul {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) : ¬ p ∣ a * b := by
  intro h
  rcases (hp.dvd_mul).mp h with h | h
  · exact ha h
  · exact hb h

lemma OMA.G_pp_mul (α β γ : ℤ) {p x m : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (hm : 0 < m)
    (hpm : ¬ p ∣ m) :
    OMA.G α β γ (p ^ x * m) = (((x : ℤ) - 1) * α + β + γ) * OMA.G α β γ m := by
  rw [OMA.G_mul α β γ (Nat.Coprime.pow_left x ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm))
    (pow_pos hp.pos x) hm, OMA.G_pp α β γ hp hx]

lemma OMA.W_nonneg {α β γ : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (n d : ℕ) :
    0 ≤ OMA.W α β γ n d := by
  apply Finset.prod_nonneg
  intro p _
  split_ifs <;> assumption

lemma OMA.G_nonneg {α β γ : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (n : ℕ) :
    0 ≤ OMA.G α β γ n :=
  Finset.sum_nonneg (fun d _ => OMA.W_nonneg hα hβ hγ n d)

lemma OMA.G_mono {α β γ α' β' γ' : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hα' : α ≤ α') (hβ' : β ≤ β') (hγ' : γ ≤ γ') (n : ℕ) :
    OMA.G α β γ n ≤ OMA.G α' β' γ' n := by
  apply Finset.sum_le_sum
  intro d _
  apply Finset.prod_le_prod
  · intro p _
    split_ifs <;> assumption
  · intro p _
    split_ifs <;> assumption

lemma OMA.G_one (α β γ : ℤ) : OMA.G α β γ 1 = 1 := by
  simp [OMA.G, OMA.W]

lemma OMA.G_powerful (n : ℕ) : (∀ r : ℕ, r.Prime → r ∣ n → r ^ 2 ∣ n) → 0 < n →
    OMA.G 0 1 1 n ≤ OMA.G 1 0 1 n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p x hp hx =>
    intro h _
    have hx2 : 2 ≤ x := by
      have h2 := h p hp (dvd_pow_self p hx.ne')
      by_contra hlt
      have hx1 : x = 1 := by omega
      subst hx1
      rw [pow_one] at h2
      have := Nat.le_of_dvd hp.pos h2
      nlinarith [hp.two_le]
    rw [OMA.G_pp _ _ _ hp hx, OMA.G_pp _ _ _ hp hx]
    have : (2 : ℤ) ≤ x := by exact_mod_cast hx2
    linarith
  | zero => intro _ h; exact absurd h (lt_irrefl 0)
  | one => intro _ _; rw [OMA.G_one, OMA.G_one]
  | coprime a b ha hb hab iha ihb =>
    intro h _
    have hpa : ∀ r : ℕ, r.Prime → r ∣ a → r ^ 2 ∣ a := by
      intro r hr hra
      have h2 := h r hr (dvd_mul_of_dvd_left hra b)
      have hrb : ¬ r ∣ b := fun hrb => hr.ne_one (Nat.eq_one_of_dvd_coprimes hab hra hrb)
      exact (Nat.Coprime.pow_left 2
        ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrb)).dvd_of_dvd_mul_right h2
    have hpb : ∀ r : ℕ, r.Prime → r ∣ b → r ^ 2 ∣ b := by
      intro r hr hrb
      have h2 := h r hr (dvd_mul_of_dvd_right hrb a)
      have hra : ¬ r ∣ a := fun hra => hr.ne_one (Nat.eq_one_of_dvd_coprimes hab hra hrb)
      exact (Nat.Coprime.pow_left 2
        ((Nat.Prime.coprime_iff_not_dvd hr).mpr hra)).dvd_of_dvd_mul_left h2
    rw [OMA.G_mul _ _ _ hab (by omega) (by omega), OMA.G_mul _ _ _ hab (by omega) (by omega)]
    exact mul_le_mul (iha hpa (by omega)) (ihb hpb (by omega))
      (OMA.G_nonneg (by norm_num) (by norm_num) (by norm_num) b)
      (OMA.G_nonneg (by norm_num) (by norm_num) (by norm_num) a)

lemma OMA.cnt_le_of_M {k j : ℕ} (hk : 0 < k) (hj : 0 < j)
    (h : (OMA.M k : ℤ) ≤ OMA.M j) : cnt k ≤ cnt j := by
  have e1 := OMA.two_cnt k hk
  have e2 := OMA.two_cnt j hj
  have h' : OMA.M k ≤ OMA.M j := by exact_mod_cast h
  omega

lemma OMA.three_primes {p p' q j : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hq : q.Prime)
    (hpp' : p ≠ p') (hqp : q ≠ p) (hqp' : q ≠ p') (hj : j ≠ 0)
    (h1 : p ∣ j) (h2 : p' ∣ j) (h3 : q ∣ j) : 3 ≤ j.primeFactors.card := by
  have hsub : ({p, p', q} : Finset ℕ) ⊆ j.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [Nat.mem_primeFactors]
    rcases hr with rfl | rfl | rfl
    · exact ⟨hp, h1, hj⟩
    · exact ⟨hp', h2, hj⟩
    · exact ⟨hq, h3, hj⟩
  have hcard : ({p, p', q} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hqp'.symm
    · simp [hpp', hqp.symm]
  calc 3 = ({p, p', q} : Finset ℕ).card := hcard.symm
    _ ≤ j.primeFactors.card := Finset.card_le_card hsub

lemma OMA.not_sqfree {p j : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ j) : ¬ Squarefree j := by
  intro hsq
  have hd : p * p ∣ j := by rwa [← pow_two]
  exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hd))

lemma OMA.caseA {p p' q a b w : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hq : q.Prime)
    (hpp' : p ≠ p') (hqp : q ≠ p) (hqp' : q ≠ p') (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 2 ≤ a * b)
    (hw : 0 < w) (hpw : ¬ p ∣ w) (hp'w : ¬ p' ∣ w) (hqw : ¬ q ∣ w)
    (hpow : ∀ r : ℕ, r.Prime → r ∣ w → r ^ 2 ∣ w) (hlt : q < p * p') :
    ∃ j, j < p ^ (a + 1) * (p' ^ (b + 1) * w) ∧ InA375055 j ∧
      cnt (p ^ (a + 1) * (p' ^ (b + 1) * w)) ≤ cnt j := by
  have hpa : 0 < p ^ a := pow_pos hp.pos a
  have hpb : 0 < p' ^ b := pow_pos hp'.pos b
  have hq1 : 0 < q ^ 1 := pow_pos hq.pos 1
  have hj0 : 0 < p ^ a * (p' ^ b * (q ^ 1 * w)) :=
    Nat.mul_pos hpa (Nat.mul_pos hpb (Nat.mul_pos hq1 hw))
  have hk0 : 0 < p ^ (a + 1) * (p' ^ (b + 1) * w) :=
    Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos (pow_pos hp'.pos _) hw)
  refine ⟨p ^ a * (p' ^ b * (q ^ 1 * w)), ?_, ⟨?_, ?_⟩, ?_⟩
  · have hpos : 0 < p ^ a * p' ^ b * w := Nat.mul_pos (Nat.mul_pos hpa hpb) hw
    calc p ^ a * (p' ^ b * (q ^ 1 * w)) = q * (p ^ a * p' ^ b * w) := by ring
      _ < (p * p') * (p ^ a * p' ^ b * w) := Nat.mul_lt_mul_of_pos_right hlt hpos
      _ = p ^ (a + 1) * (p' ^ (b + 1) * w) := by ring
  · have h2 : 2 ≤ a ∨ 2 ≤ b := by
      by_contra h
      simp only [not_or, not_le] at h
      have ha1 : a = 1 := by omega
      have hb1 : b = 1 := by omega
      subst ha1 hb1
      norm_num at hab
    rcases h2 with h2 | h2
    · exact OMA.not_sqfree hp (Dvd.dvd.mul_right (pow_dvd_pow p h2) _)
    · exact OMA.not_sqfree hp' (Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow p' h2) _) _)
  · exact OMA.three_primes hp hp' hq hpp' hqp hqp' hj0.ne'
      (Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _)
      (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _) _)
      (Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self _ one_ne_zero) _) _) _)
  · apply OMA.cnt_le_of_M hk0 hj0
    rw [OMA.M_eq _ hk0, OMA.M_eq _ hj0]
    have Gk : ∀ α β γ : ℤ, OMA.G α β γ (p ^ (a + 1) * (p' ^ (b + 1) * w)) =
        ((a : ℤ) * α + β + γ) * (((b : ℤ) * α + β + γ) * OMA.G α β γ w) := by
      intro α β γ
      rw [OMA.G_pp_mul α β γ hp (by omega) (Nat.mul_pos (pow_pos hp'.pos _) hw)
          (OMA.not_dvd_mul hp (OMA.not_dvd_pow hp hp' hpp' _) hpw),
        OMA.G_pp_mul α β γ hp' (by omega) hw hp'w]
      push_cast
      ring
    have Gj : ∀ α β γ : ℤ, OMA.G α β γ (p ^ a * (p' ^ b * (q ^ 1 * w))) =
        (((a : ℤ) - 1) * α + β + γ) *
          ((((b : ℤ) - 1) * α + β + γ) * ((β + γ) * OMA.G α β γ w)) := by
      intro α β γ
      rw [OMA.G_pp_mul α β γ hp ha (Nat.mul_pos hpb (Nat.mul_pos hq1 hw))
          (OMA.not_dvd_mul hp (OMA.not_dvd_pow hp hp' hpp' _)
            (OMA.not_dvd_mul hp (OMA.not_dvd_pow hp hq hqp.symm _) hpw)),
        OMA.G_pp_mul α β γ hp' hb (Nat.mul_pos hq1 hw)
          (OMA.not_dvd_mul hp' (OMA.not_dvd_pow hp' hq hqp'.symm _) hp'w),
        OMA.G_pp_mul α β γ hq le_rfl hw hqw]
      push_cast
      ring
    simp only [Gk, Gj]
    have hA : OMA.G 1 0 0 w ≤ OMA.G 1 1 1 w :=
      OMA.G_mono (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) w
    have hB : OMA.G 1 0 0 w ≤ OMA.G 1 1 0 w :=
      OMA.G_mono (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl w
    have hE : OMA.G 0 1 1 w ≤ OMA.G 1 0 1 w := OMA.G_powerful w hpow hw
    have hB1 : 0 ≤ OMA.G 1 1 0 w := OMA.G_nonneg (by norm_num) (by norm_num) (by norm_num) w
    have hB2 : 0 ≤ OMA.G 1 0 1 w := OMA.G_nonneg (by norm_num) (by norm_num) (by norm_num) w
    have hsum : 3 ≤ a + b := by
      rcases Nat.lt_or_ge a 2 with h | h
      · have ha1 : a = 1 := by omega
        subst ha1
        omega
      · omega
    have hab' : (2 : ℤ) ≤ (a : ℤ) * b := by exact_mod_cast hab
    have hsum' : (3 : ℤ) ≤ (a : ℤ) + b := by exact_mod_cast hsum
    have t1 := mul_nonneg (sub_nonneg.mpr hab') (sub_nonneg.mpr hA)
    have t2 := mul_nonneg (sub_nonneg.mpr hsum') (add_nonneg hB1 hB2)
    nlinarith [t1, t2, hA, hB, hE, hB1, hB2]

lemma OMA.caseBodd {p m r : ℕ} (hp : p.Prime) (hp5 : 4 < p) (hm : 0 < m) (hpm : ¬ p ∣ m)
    (h2m : ¬ 2 ∣ m) (hr : r.Prime) (hrm : r ∣ m) :
    ∃ j, j < p ^ 2 * m ∧ InA375055 j ∧ cnt (p ^ 2 * m) ≤ cnt j := by
  have h2 := Nat.prime_two
  have h2p : (2 : ℕ) ≠ p := by omega
  have hrp : r ≠ p := by rintro rfl; exact hpm hrm
  have hr2 : r ≠ 2 := by rintro rfl; exact h2m hrm
  have hk0 : 0 < p ^ 2 * m := Nat.mul_pos (pow_pos hp.pos 2) hm
  have hj0 : 0 < 2 ^ 2 * (p ^ 1 * m) :=
    Nat.mul_pos (by norm_num) (Nat.mul_pos (pow_pos hp.pos 1) hm)
  refine ⟨2 ^ 2 * (p ^ 1 * m), ?_, ⟨?_, ?_⟩, ?_⟩
  · have hpos : 0 < p * m := Nat.mul_pos hp.pos hm
    calc 2 ^ 2 * (p ^ 1 * m) = 4 * (p * m) := by ring
      _ < p * (p * m) := Nat.mul_lt_mul_of_pos_right hp5 hpos
      _ = p ^ 2 * m := by ring
  · exact OMA.not_sqfree h2 (Dvd.intro _ rfl)
  · exact OMA.three_primes h2 hp hr h2p hr2 hrp hj0.ne'
      (Dvd.dvd.mul_right (dvd_pow_self _ two_ne_zero) _)
      (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self _ one_ne_zero) _) _)
      (Dvd.dvd.mul_left (Dvd.dvd.mul_left hrm _) _)
  · apply OMA.cnt_le_of_M hk0 hj0
    rw [OMA.M_eq _ hk0, OMA.M_eq _ hj0]
    have Gk : ∀ α β γ : ℤ, OMA.G α β γ (p ^ 2 * m) = (α + β + γ) * OMA.G α β γ m := by
      intro α β γ
      rw [OMA.G_pp_mul α β γ hp (by norm_num) hm hpm]
      push_cast
      ring
    have Gj : ∀ α β γ : ℤ, OMA.G α β γ (2 ^ 2 * (p ^ 1 * m)) =
        (α + β + γ) * ((β + γ) * OMA.G α β γ m) := by
      intro α β γ
      rw [OMA.G_pp_mul α β γ h2 (by norm_num) (Nat.mul_pos (pow_pos hp.pos 1) hm)
          (OMA.not_dvd_mul h2 (OMA.not_dvd_pow h2 hp h2p _) h2m),
        OMA.G_pp_mul α β γ hp le_rfl hm hpm]
      push_cast
      ring
    simp only [Gk, Gj]
    have hA : OMA.G 1 0 0 m ≤ OMA.G 1 1 1 m :=
      OMA.G_mono (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) m
    have hE : OMA.G 0 1 1 m ≤ OMA.G 1 1 1 m :=
      OMA.G_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl m
    have hC : 0 ≤ OMA.G 1 0 0 m := OMA.G_nonneg (by norm_num) (by norm_num) (by norm_num) m
    have hE0 : 0 ≤ OMA.G 0 1 1 m := OMA.G_nonneg (by norm_num) (by norm_num) (by norm_num) m
    linarith

lemma OMA.caseBeven {p w r : ℕ} (hp : p.Prime) (hp5 : 4 < p) (hw : 0 < w) (hpw : ¬ p ∣ w)
    (h2w : ¬ 2 ∣ w) (hr : r.Prime) (hrw : r ∣ w) :
    ∃ j, j < p ^ 2 * (2 ^ 2 * w) ∧ InA375055 j ∧ cnt (p ^ 2 * (2 ^ 2 * w)) ≤ cnt j := by
  have h2 := Nat.prime_two
  have hp2 : p ≠ 2 := by omega
  have hrp : r ≠ p := by rintro rfl; exact hpw hrw
  have hr2 : r ≠ 2 := by rintro rfl; exact h2w hrw
  have hk0 : 0 < p ^ 2 * (2 ^ 2 * w) :=
    Nat.mul_pos (pow_pos hp.pos 2) (Nat.mul_pos (by norm_num) hw)
  have hj0 : 0 < p ^ 1 * (2 ^ 4 * w) :=
    Nat.mul_pos (pow_pos hp.pos 1) (Nat.mul_pos (by norm_num) hw)
  refine ⟨p ^ 1 * (2 ^ 4 * w), ?_, ⟨?_, ?_⟩, ?_⟩
  · have hpos : 0 < 4 * (p * w) := Nat.mul_pos (by norm_num) (Nat.mul_pos hp.pos hw)
    calc p ^ 1 * (2 ^ 4 * w) = 4 * (4 * (p * w)) := by ring
      _ < p * (4 * (p * w)) := Nat.mul_lt_mul_of_pos_right hp5 hpos
      _ = p ^ 2 * (2 ^ 2 * w) := by ring
  · exact OMA.not_sqfree h2
      (Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 (by norm_num)) _) _)
  · exact OMA.three_primes hp h2 hr hp2 hrp hr2 hj0.ne'
      (Dvd.dvd.mul_right (dvd_pow_self _ one_ne_zero) _)
      (Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self _ (by norm_num)) _) _)
      (Dvd.dvd.mul_left (Dvd.dvd.mul_left hrw _) _)
  · apply OMA.cnt_le_of_M hk0 hj0
    rw [OMA.M_eq _ hk0, OMA.M_eq _ hj0]
    have Gk : ∀ α β γ : ℤ, OMA.G α β γ (p ^ 2 * (2 ^ 2 * w)) =
        (α + β + γ) * ((α + β + γ) * OMA.G α β γ w) := by
      intro α β γ
      rw [OMA.G_pp_mul α β γ hp (by norm_num) (Nat.mul_pos (by norm_num) hw)
          (OMA.not_dvd_mul hp (OMA.not_dvd_pow hp h2 hp2 _) hpw),
        OMA.G_pp_mul α β γ h2 (by norm_num) hw h2w]
      push_cast
      ring
    have Gj : ∀ α β γ : ℤ, OMA.G α β γ (p ^ 1 * (2 ^ 4 * w)) =
        (β + γ) * ((3 * α + β + γ) * OMA.G α β γ w) := by
      intro α β γ
      rw [OMA.G_pp_mul α β γ hp le_rfl (Nat.mul_pos (by norm_num) hw)
          (OMA.not_dvd_mul hp (OMA.not_dvd_pow hp h2 hp2 _) hpw),
        OMA.G_pp_mul α β γ h2 (by norm_num) hw h2w]
      push_cast
      ring
    simp only [Gk, Gj]
    have hA : OMA.G 1 0 0 w ≤ OMA.G 1 1 1 w :=
      OMA.G_mono (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) w
    linarith

lemma OMA.useA {p x m r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrm : r ∣ m) (hm0 : 0 < m)
    (hpm : ¬ p ∣ m) (hx2 : 2 ≤ x) (hmpow : ∀ s : ℕ, s.Prime → s ∣ m → s ^ 2 ∣ m)
    (hpmax : ∀ s : ℕ, s.Prime → s ∣ p ^ x * m → s ≤ p)
    (hgood : 3 ≤ x ∨ r ^ 3 ∣ m) :
    ∃ j, j < p ^ x * m ∧ InA375055 j ∧ cnt (p ^ x * m) ≤ cnt j := by
  have hrp : r ≠ p := by rintro rfl; exact hpm hrm
  have hr2m := hmpow r hr hrm
  obtain ⟨y, w, hrw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0.ne' r hr.ne_one
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
  have hy1 : 1 ≤ y := by
    by_contra h
    have hy0 : y = 0 := by omega
    subst hy0
    rw [pow_zero, one_mul] at hrm
    exact hrw hrm
  have hy2 : 2 ≤ y := by
    by_contra h
    have hy1' : y = 1 := by omega
    subst hy1'
    rw [pow_one, pow_two] at hr2m
    exact hrw ((Nat.mul_dvd_mul_iff_left hr.pos).mp hr2m)
  have hpw : ¬ p ∣ w := fun h => hpm (Dvd.dvd.mul_left h _)
  have hwpow : ∀ s : ℕ, s.Prime → s ∣ w → s ^ 2 ∣ w := by
    intro s hs hsw
    have hsr : s ≠ r := by rintro rfl; exact hrw hsw
    have h2 := hmpow s hs (Dvd.dvd.mul_left hsw _)
    have hc : Nat.Coprime (s ^ 2) (r ^ y) := Nat.Coprime.pow 2 y ((Nat.coprime_primes hs hr).mpr hsr)
    exact hc.dvd_of_dvd_mul_left h2
  obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hqp : q ≠ p := by omega
  have hrle : r ≤ p := hpmax r hr (Dvd.dvd.mul_left hrm _)
  have hqr : q ≠ r := by omega
  have hqw : ¬ q ∣ w := by
    intro h
    have := hpmax q hq (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _)
    omega
  have hq2p : q ≠ 2 * p := by
    intro h
    have h2q : 2 ∣ q := ⟨p, h⟩
    have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q
    have := hp.two_le
    omega
  have hlt : q < p * r := by
    have h1 : q < 2 * p := by omega
    have h2 : 2 * p ≤ p * r := by nlinarith [hr.two_le, hp.two_le]
    omega
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 1 := ⟨x - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 1 := ⟨y - 1, by omega⟩
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have hab : 2 ≤ a * b := by
    rcases hgood with h3 | h3
    · have ha2 : 2 ≤ a := by omega
      calc 2 = 2 * 1 := by norm_num
        _ ≤ a * b := Nat.mul_le_mul ha2 hb
    · have hb2 : 2 ≤ b := by
        by_contra h
        have hb1 : b = 1 := by omega
        subst hb1
        have e : r ^ 3 = r ^ (1 + 1) * r := by ring
        rw [e] at h3
        exact hrw ((Nat.mul_dvd_mul_iff_left (pow_pos hr.pos _)).mp h3)
      calc 2 = 1 * 2 := by norm_num
        _ ≤ a * b := Nat.mul_le_mul ha hb2
  exact OMA.caseA hp hr hq hrp.symm hqp hqr ha hb hab hw0 hpw hrw hqw hwpow hlt

lemma OMA.exists_smaller (k : ℕ) (hk0 : k ≠ 0) (hcard : 3 ≤ k.primeFactors.card)
    (hpow : ∀ p ∈ k.primeFactors, p ^ 2 ∣ k) :
    ∃ j, j < k ∧ InA375055 j ∧ cnt k ≤ cnt j := by
  have hne : k.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hpmem, hpmax⟩ := Finset.exists_max_image k.primeFactors id hne
  have hp := Nat.prime_of_mem_primeFactors hpmem
  have hpk := Nat.dvd_of_mem_primeFactors hpmem
  have hp5 : 4 < p := by
    by_contra h
    have hsub : k.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
      intro r hr
      have hr' := Nat.prime_of_mem_primeFactors hr
      have hle := hpmax r hr
      simp only [id] at hle
      have hr4 : r ≤ 4 := by omega
      have h2 := hr'.two_le
      interval_cases r
      · simp
      · simp
      · exact absurd hr' (by norm_num)
    have h1 := Finset.card_le_card hsub
    have h2 : ({2, 3} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨x, m, hpm, hkeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 p hp.ne_one
  subst hkeq
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk0)
  have hpmax' : ∀ s : ℕ, s.Prime → s ∣ p ^ x * m → s ≤ p := fun s hs hsk =>
    hpmax s (Nat.mem_primeFactors.mpr ⟨hs, hsk, hk0⟩)
  have hx1 : 1 ≤ x := by
    by_contra h
    have hx0 : x = 0 := by omega
    subst hx0
    rw [pow_zero, one_mul] at hpk
    exact hpm hpk
  have hx2 : 2 ≤ x := by
    have h2 : p ^ 2 ∣ p ^ x * m := hpow p hpmem
    by_contra hlt
    have hx1' : x = 1 := by omega
    subst hx1'
    rw [pow_one, pow_two] at h2
    exact hpm ((Nat.mul_dvd_mul_iff_left hp.pos).mp h2)
  have hmpow : ∀ s : ℕ, s.Prime → s ∣ m → s ^ 2 ∣ m := by
    intro s hs hsm
    have hsp : s ≠ p := by rintro rfl; exact hpm hsm
    have h2 := hpow s (Nat.mem_primeFactors.mpr ⟨hs, Dvd.dvd.mul_left hsm _, hk0⟩)
    have hc : Nat.Coprime (s ^ 2) (p ^ x) := Nat.Coprime.pow 2 x ((Nat.coprime_primes hs hp).mpr hsp)
    exact hc.dvd_of_dvd_mul_left h2
  have hmcard : 2 ≤ m.primeFactors.card := by
    have hcop : Nat.Coprime (p ^ x) m :=
      Nat.Coprime.pow_left x ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
    rw [hcop.primeFactors_mul, Nat.primeFactors_prime_pow (by omega) hp] at hcard
    have h1 := Finset.card_union_le ({p} : Finset ℕ) m.primeFactors
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨r, hrmem⟩ : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hr := Nat.prime_of_mem_primeFactors hrmem
  have hrm := Nat.dvd_of_mem_primeFactors hrmem
  by_cases hA : 3 ≤ x ∨ ∃ s : ℕ, s.Prime ∧ s ∣ m ∧ s ^ 3 ∣ m
  · rcases hA with h3 | ⟨s, hs, hsm, hs3⟩
    · exact OMA.useA hp hr hrm hm0 hpm hx2 hmpow hpmax' (Or.inl h3)
    · exact OMA.useA hp hs hsm hm0 hpm hx2 hmpow hpmax' (Or.inr hs3)
  · simp only [not_or, not_le, not_exists, not_and] at hA
    obtain ⟨hx3, hno3⟩ := hA
    have hx : x = 2 := by omega
    subst hx
    by_cases h2m : 2 ∣ m
    · have h4m := hmpow 2 Nat.prime_two h2m
      have h8m := hno3 2 Nat.prime_two h2m
      obtain ⟨t, w, h2w, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0.ne' 2 (by norm_num)
      have hw0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
      have ht : t = 2 := by
        have ht3 : t < 3 := by
          by_contra h
          exact h8m (Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _)
        have ht2 : 2 ≤ t := by
          by_contra h
          have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with rfl | rfl
          · rw [pow_zero, one_mul] at h2m
            exact h2w h2m
          · rw [pow_one, pow_two] at h4m
            exact h2w ((Nat.mul_dvd_mul_iff_left (by norm_num)).mp h4m)
        omega
      subst ht
      have hwcard : 1 ≤ w.primeFactors.card := by
        have hcop : Nat.Coprime (2 ^ 2) w :=
          Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2w)
        rw [hcop.primeFactors_mul, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
          at hmcard
        have h1 := Finset.card_union_le ({2} : Finset ℕ) w.primeFactors
        rw [Finset.card_singleton] at h1
        omega
      obtain ⟨s, hsmem⟩ : w.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      exact OMA.caseBeven hp hp5 hw0 (fun h => hpm (Dvd.dvd.mul_left h _)) h2w
        (Nat.prime_of_mem_primeFactors hsmem) (Nat.dvd_of_mem_primeFactors hsmem)
    · exact OMA.caseBodd hp hp5 hm0 hpm h2m hr hrm

theorem OMA.solution : type_of% @OMA.S_oeis_a379753.main := by
  intro k hrec
  obtain ⟨⟨hnsq, hcard⟩, hmax⟩ := hrec
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hcard
  refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hk0, hnsq, ?_⟩, ?_⟩
  · intro hpp
    obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [Nat.primeFactors_prime_pow hn.ne' hp, Finset.card_singleton] at hcard
    omega
  · rintro ⟨⟨_, hpow⟩, _⟩
    obtain ⟨j, hjk, hjA, hcnt⟩ := OMA.exists_smaller k hk0 hcard hpow
    exact absurd (hmax j hjk hjA) (not_lt.mpr hcnt)
