import OMAReductions.R_OeisA1157_conjecture_R2

-- Reduction OeisA1157.conjecture.R2.H2.R3 of step OeisA1157.conjecture.R2.H2
-- Credit: @vovakirdan

/-!
Two-prime supports, with arbitrary positive multiplicities on both sides.
The denominator-gap strategy is inspired by the preprint Zenodo 24803489
for numbers of the form p^a q. Here the second prime can have any exponent
on each side. The estimates use the lower endpoint at q and the infinite
Euler factor at the larger prime s. The q=2 case needs a stronger gap.

If a collision has different supports, each must contain at least two
primes, and one must contain at least three. The two remaining cases ask
about two against many, and many against many.
-/

namespace OMA.R_OeisA1157_conjecture_R2_H2_R3
open Finset ArithmeticFunction OMA.R_OeisA1157_conjecture_R2

lemma power_gap {q k T : ℕ} (hq : q.Prime) (hk : 2 ≤ k)
    (ht : 4 ≤ T) (div : q^k ∣ T^k - 1) :
    max q 3 * q^k ≤ T^k - 1 := by
  have two := hk
  have tp : 1 < T^k := one_lt_pow₀ (by omega) (by omega : k ≠ 0)
  have small := Nat.le_of_dvd (by omega : 0 < T^k - 1) div
  have qt : q < T := by
    by_contra! h
    have := Nat.pow_le_pow_left h k
    omega
  by_cases q2 : q = 2
  · have h4 : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) two
    have e := Nat.pow_le_pow_left (by omega : 2*q ≤ T) k
    rw [mul_pow] at e
    have := Nat.mul_le_mul_right (q^k) h4
    rw [max_eq_right (by omega : q ≤ 3)]
    have := pow_pos hq.pos k
    omega
  have q3 : 3 ≤ q := by have := hq.two_le; omega
  rw [max_eq_left q3]
  by_cases split : q ∣ T-1
  · let : Fact q.Prime := ⟨hq⟩
    have nd : ¬ q ∣ T := by
      intro h
      have e : T = T-1+1 := by omega
      exact hq.not_dvd_one ((Nat.dvd_add_right split).mp (e ▸ h))
    have val := (padicValNat_dvd_iff_le (by omega : T^k - 1 ≠ 0)).mp div
    have rise := padicValNat.pow_sub_pow (hq.odd_of_ne_two q2) (by omega : 1 < T) split nd (by omega : k ≠ 0)
    rw [one_pow] at rise
    have atLeast : 2 ≤ padicValNat q (T-1) := by
      have grow (n : ℕ) (hn : 2 ≤ n) : n < q^(n-1) := by
        induction n, hn using Nat.le_induction with
        | base => simpa using (show 2 < q from q3)
        | succ n h ih =>
          rw [show n.succ-1 = (n-1)+1 by omega, pow_succ]
          nlinarith
      have bound : padicValNat q k < k-1 := by
        by_contra! h
        have dg := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mpr h
        exact (grow k hk).not_ge (Nat.le_of_dvd (by omega) dg)
      omega
    have big := Nat.le_of_dvd (by omega : 0 < T-1)
      ((padicValNat_dvd_iff_le (by omega : T-1 ≠ 0)).mpr atLeast)
    have hlt : (q^2)^k < T^k := Nat.pow_lt_pow_left (by omega) (by omega : k ≠ 0)
    rw [← pow_mul] at hlt
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right hq.pos (by omega : k+1 ≤ 2*k)).trans (by omega)
  · let G := ∑ i ∈ range k, T^i
    have eq : G * (T-1) = T^k - 1 := geom_sum_mul_of_one_le (by omega) k
    have gd : q^k ∣ G := by
      rw [← eq] at div
      exact ((hq.coprime_iff_not_dvd.mpr split).pow_left k).dvd_of_dvd_mul_right div
    have gp : 0 < G := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at eq; omega)
    rw [← eq, Nat.mul_comm G]
    exact Nat.mul_le_mul (by omega) (Nat.le_of_dvd gp gd)

lemma consecutive_gap {q s k : ℕ} (hq : 2 ≤ q) (hs : q < s) (hk : 2 ≤ k) :
    s^k + max q 3 * (q^k+1) ≤ max q 3 * s^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := Nat.pow_le_pow_left (show q+1 ≤ s by omega) 2
    by_cases q2 : q = 2
    · subst q
      norm_num
      omega
    · have hq3 : 3 ≤ q := by omega
      rw [max_eq_left hq3]
      have hh : (q-1)*(q+1)^2 ≤ (q-1)*s^2 :=
        Nat.mul_le_mul_left (q-1) h
      obtain ⟨l, hl'⟩ := Nat.exists_eq_add_of_le hq3
      rw [hl'] at hh ⊢
      rw [show 3+l-1 = 2+l by omega] at hh
      nlinarith only [hh, Nat.zero_le l, Nat.zero_le (l^2)]
  | succ k _ ih =>
    have step : q^k*q + 1 ≤ (q^k+1)*s := by
      rw [add_mul, one_mul]
      have := Nat.mul_le_mul_left (q^k) hs.le
      omega
    have hg := Nat.mul_le_mul_left (max q 3) step
    rw [pow_succ, pow_succ]
    linarith only [hg, Nat.mul_le_mul_right s ih]

lemma numeric_gap {Q S T g : ℚ} (hq : 0 < Q) (hs : 1 < S) (ht : 1 < T)
    (hg : 0 < g) (htg : g*Q ≤ T-1) (hgs : S + g*(Q+1) ≤ g*S) :
    1 / (1 - 1/S) ≤ (1 - 1/T)*(1 + 1/Q) := by
  have pos : 0 ≤ S-Q-1 := by
    apply nonneg_of_mul_nonneg_right _ hg
    linarith
  have main : Q*S ≤ (T-1)*(S-Q-1) := by
    calc
      _ ≤ Q*(g*(S-Q-1)) := mul_le_mul_of_nonneg_left (by linarith) hq.le
      _ = g*Q*(S-Q-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htg pos
  rw [show 1 - 1/S = (S-1)/S by field_simp, one_div, inv_div]
  have sp : 0 < S-1 := by linarith
  have tp : 0 < T := by linarith
  field_simp
  linarith only [main]

-- The following four elementary lemmas are adapted from @galkatz373,
-- reductions/OeisA1157.conjecture.R2.H2.R1.lean.
private theorem ratio_eq_one_imp (k n : ℕ) (hn : 0 < n)
    (h : (sigma k n : ℚ) / (n : ℚ) ^ k = 1) : n = 1 := by
  by_contra hne
  have hsplit := Finset.sum_erase_add n.divisors (fun d => (1 : ℚ) / (d : ℚ) ^ k)
    (Nat.one_mem_divisors.mpr hn.ne')
  simp only [Nat.cast_one, one_pow, div_one] at hsplit
  rw [ratio_eq_sum k n hn, ← hsplit] at h
  have hmem : n ∈ n.divisors.erase 1 := mem_erase.mpr ⟨hne, Nat.mem_divisors_self n hn.ne'⟩
  have hterm : 1 / (n : ℚ) ^ k ≤ ∑ d ∈ n.divisors.erase 1, (1 : ℚ) / (d : ℚ) ^ k :=
    single_le_sum (f := fun d : ℕ => (1 : ℚ) / (d : ℚ) ^ k) (fun _ _ => by positivity) hmem
  have hpos : 0 < (1 : ℚ) / (n : ℚ) ^ k := by positivity
  linarith

private theorem eq_one_of_coprime_cross {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hc : n.Coprime m) (h : sigma k n * m ^ k = sigma k m * n ^ k) : n = 1 := by
  have hkp : 0 < k := by omega
  have hcp : (n ^ k).Coprime (m ^ k) :=
    (Nat.coprime_pow_left_iff hkp n (m ^ k)).mpr ((Nat.coprime_pow_right_iff hkp n m).mpr hc)
  have hd : n ^ k ∣ sigma k n * m ^ k := by rw [h]; exact dvd_mul_left _ _
  obtain ⟨a, ha⟩ := hcp.dvd_of_dvd_mul_right hd
  have hrat : (sigma k n : ℚ) / (n : ℚ) ^ k = (a : ℚ) := by
    rw [ha, Nat.cast_mul, Nat.cast_pow]; field_simp
  obtain ⟨hlo, hhi⟩ := ratio_bounds k n hk hn
  rw [hrat] at hlo hhi
  have ha₁ : 1 ≤ a := by exact_mod_cast hlo
  have ha₂ : a < 2 := by exact_mod_cast hhi
  apply ratio_eq_one_imp k n hn
  rw [hrat, show a = 1 by omega, Nat.cast_one]

private theorem ratio_lt_of_dvd_of_ne {k n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hdvd : n ∣ m) (hne : n ≠ m) :
    (sigma k n : ℚ) / (n : ℚ) ^ k < (sigma k m : ℚ) / (m : ℚ) ^ k := by
  rw [ratio_eq_sum k n hn, ratio_eq_sum k m hm]
  have hsub : n.divisors ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hdvd, hm.ne'⟩
  have hmissing : m ∉ n.divisors := fun hmem =>
    hne (Nat.dvd_antisymm hdvd (Nat.dvd_of_mem_divisors hmem))
  exact sum_lt_sum_of_subset (f := fun d : ℕ => (1 : ℚ) / (d : ℚ) ^ k)
    hsub (Nat.mem_divisors_self m hm.ne') hmissing (by positivity) (fun _ _ _ => by positivity)

private theorem not_dvd_sigma_prime_pow {k p e : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ¬ p ∣ sigma k (p ^ e) := by
  rw [sigma_apply_prime_pow hp]
  have hmod : (∑ i ∈ range (e + 1), p ^ (i * k)) % p = 1 % p := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      have hdvd : p ∣ p ^ ((e + 1) * k) := dvd_pow_self p (by positivity)
      rw [Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
  intro hd
  have h0 := Nat.mod_eq_zero_of_dvd hd
  rw [hmod, Nat.mod_eq_of_lt hp.one_lt] at h0
  omega


lemma sigma_product {p q : ℕ} (a b k : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    sigma k (p^a*q^b) = sigma k (p^a)*sigma k (q^b) :=
  isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr ne |>.pow _ _)

lemma denominator {p q m k a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (hk : 2 ≤ k) (hb : 0 < b) (missing : ¬ q ∣ m)
    (cross : sigma k (p^a*q^b) * m^k = sigma k m * (p^a*q^b)^k) :
    q^k ∣ (p^(a+1))^k - 1 := by
  have div : q^k ∣ sigma k (p^a*q^b) * m^k := by
    rw [cross]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
      (dvd_mul_of_dvd_right (dvd_pow_self q hb.ne') _) k) _
  have fact : q^k ∣ sigma k (p^a*q^b) :=
    ((hq.coprime_iff_not_dvd.mpr missing).pow k k).dvd_of_dvd_mul_right div
  rw [sigma_product _ _ _ hp hq ne] at fact
  have f : q^k ∣ sigma k (p^a) :=
    ((hq.coprime_iff_not_dvd.mpr (not_dvd_sigma_prime_pow (by omega : 1 ≤ k) hq)).pow_left k).dvd_of_dvd_mul_right fact
  have eq : sigma k (p^a) * (p^k - 1) = (p^(a+1))^k - 1 := by
    rw [sigma_apply_prime_pow hp, ← pow_mul, Nat.mul_comm (a+1) k, pow_mul]
    have hi (i : ℕ) : p^(i*k) = (p^k)^i := by rw [Nat.mul_comm, pow_mul]
    simp_rw [hi]
    exact geom_sum_mul_of_one_le (Nat.one_le_pow _ _ hp.pos) _
  rw [← eq]
  exact dvd_mul_of_dvd_left f _

lemma p_factor {p : ℕ} (hp : p.Prime) (a k : ℕ) :
    (sigma k (p^a) : ℚ) / ((p^a : ℕ) : ℚ)^k * (1 - 1/(p:ℚ)^k) =
       1 - 1/((p^(a+1) : ℕ) : ℚ)^k := by
  have hp0 : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  have hi (i : ℕ) : (p:ℚ)^(i*k) = ((p:ℚ)^k)^i := by rw [Nat.mul_comm, pow_mul]
  rw [sigma_apply_prime_pow hp, Nat.cast_sum]
  simp_rw [Nat.cast_pow, ← pow_mul, hi]
  exact geom_ratio _ (by positivity) _

lemma factorize {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) (a b k : ℕ) :
    (sigma k (p^a*q^b) : ℚ) / ((p^a*q^b : ℕ) : ℚ)^k =
      (sigma k (p^a) : ℚ) / ((p^a : ℕ) : ℚ)^k *
      ((sigma k (q^b) : ℚ) / ((q^b : ℕ) : ℚ)^k) := by
  rw [sigma_product _ _ _ hp hq ne, Nat.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

-- Lower comparison, also from @galkatz373, R1 of this step.
private theorem ratio_ge_of_dvd {k m p : ℕ} (hm : 0 < m) (hp : 1 < p) (hd : p ∣ m) :
    1 + 1 / (p : ℚ) ^ k ≤ (sigma k m : ℚ) / (m : ℚ) ^ k := by
  rw [ratio_eq_sum k m hm]
  have hsub : ({1, p} : Finset ℕ) ⊆ m.divisors := by
    intro d hd'
    simp only [mem_insert, mem_singleton] at hd'
    rcases hd' with rfl | rfl
    · exact Nat.one_mem_divisors.mpr hm.ne'
    · exact Nat.mem_divisors.mpr ⟨hd, hm.ne'⟩
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (f := fun d : ℕ => (1 : ℚ) / (d : ℚ) ^ k)
    (fun _ _ _ => by positivity)
  rw [sum_pair (by omega : 1 ≠ p)] at hsum
  simpa using hsum


lemma clear {n m k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (eq : (sigma k n : ℚ) / (n:ℚ)^k = (sigma k m : ℚ) / (m:ℚ)^k) :
    sigma k n * m^k = sigma k m * n^k := by
  exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp eq

lemma recip_small {z : ℚ} (h : 1 < z) : 1/z < 1 := (div_lt_one (by linarith)).mpr h

lemma upper_factor {s k : ℕ} (hs : s.Prime) (hk : 2 ≤ k) (d : ℕ) :
    (sigma k (s^d) : ℚ) / ((s^d : ℕ) : ℚ)^k < 1 / (1 - 1/(s:ℚ)^k) := by
  have sp : 1 < (s:ℚ) := by exact_mod_cast hs.one_lt
  have pos : 0 < 1 - 1/(s:ℚ)^k :=
    sub_pos.mpr (recip_small (one_lt_pow₀ sp (by omega : k ≠ 0)))
  rw [lt_div_iff₀ pos, p_factor hs]
  have sg := hs.pos
  exact sub_lt_self _ (by positivity)

/-- A smaller unmatched prime q already costs more than any possible
increase of the common p-factor. No order on the p-exponents is needed. -/
theorem ordered {p q s k a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hk : 2 ≤ k) (pq : p ≠ q) (ps : p ≠ s) (qs : q < s) (ha : 0 < a) (hb : 0 < b)
    (eq : (sigma k (p^a*q^b) : ℚ) / ((p^a*q^b : ℕ) : ℚ)^k =
      (sigma k (p^c*s^d) : ℚ) / ((p^c*s^d : ℕ) : ℚ)^k) : False := by
  have cp := hp.pos
  have cq := hq.pos
  have cs := hs.pos
  have miss : ¬ q ∣ p^c*s^d :=
    hq.coprime_iff_not_dvd.mp (((Nat.coprime_primes hq hp).mpr pq.symm |>.pow_right c).mul_right
      ((Nat.coprime_primes hq hs).mpr qs.ne |>.pow_right d))
  have div := denominator hp hq pq hk hb miss (clear (by positivity) (by positivity) eq)
  have ht : 4 ≤ p^(a+1) :=
    (Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos (by omega))
  have ten := power_gap hq hk ht div
  have gap := consecutive_gap hq.two_le qs hk
  have st : 1 < (s:ℚ)^k :=
    one_lt_pow₀ (by exact_mod_cast hs.one_lt) (by omega : k ≠ 0)
  have tt : 1 < ((p^(a+1) : ℕ) : ℚ)^k :=
    one_lt_pow₀ (by exact_mod_cast (show 1 < p^(a+1) by omega)) (by omega : k ≠ 0)
  have tg : ((max q 3 : ℕ) : ℚ) * (q:ℚ)^k ≤ ((p^(a+1) : ℕ) : ℚ)^k - 1 := by
    have e : max q 3 * q^k + 1 ≤ (p^(a+1))^k := by
      have := one_lt_pow₀ (show 1 < p^(a+1) by omega) (by omega : k ≠ 0)
      omega
    rw [le_sub_iff_add_le]
    exact_mod_cast e
  have gg : (s:ℚ)^k + ((max q 3 : ℕ):ℚ)*((q:ℚ)^k + 1) ≤
      ((max q 3 : ℕ):ℚ)*(s:ℚ)^k := by exact_mod_cast gap
  have key := numeric_gap (by positivity) st tt (by positivity) tg gg
  have factor := congrArg (fun z : ℚ => z * (1-1/(p:ℚ)^k)) eq
  rw [factorize hp hq pq, factorize hp hs ps, mul_right_comm, p_factor hp,
    mul_right_comm _ _ (1-1/(p:ℚ)^k), p_factor hp] at factor
  have low := ratio_ge_of_dvd (k:=k) (pow_pos cq b) hq.one_lt (dvd_pow_self q hb.ne')
  have low' := mul_le_mul_of_nonneg_left low
    (sub_nonneg.mpr (recip_small tt).le)
  have high := upper_factor hs hk d
  have small := mul_le_of_le_one_left
    (show 0 ≤ (sigma k (s^d) : ℚ) / ((s^d:ℕ):ℚ)^k by positivity)
    (sub_le_self (1:ℚ) (show 0 ≤ 1 / ((p^(c+1) : ℕ) : ℚ)^k by positivity))
  exact (small.trans_lt high).not_ge ((key.trans low').trans factor.le)

lemma at_least_two {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (ne : n ≠ m)
    (eq : (sigma k n : ℚ) / (n:ℚ)^k = (sigma k m : ℚ) / (m:ℚ)^k) :
    2 ≤ n.primeFactors.card := by
  by_contra! h
  have nd : ¬ n ∣ m := fun e => (ratio_lt_of_dvd_of_ne (k:=k) hn hm e ne).ne eq
  have pc : n.primeFactors.card = 1 := by
    by_contra nt
    have em := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp
      (show n.primeFactors.card = 0 by omega))
    exact nd (by rw [show n = 1 by omega]; exact one_dvd _)
  obtain ⟨p, ep⟩ := Finset.card_eq_one.mp pc
  have hp := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors by simp [ep])
  have prod := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [ep, Finset.prod_singleton] at prod
  have cp : n.Coprime (sigma k n) := by
    rw [prod]
    exact (hp.coprime_iff_not_dvd.mpr (not_dvd_sigma_prime_pow (by omega : 1 ≤ k) hp)).pow_left _
  have div : n^k ∣ sigma k n * m^k := by
    rw [clear hn hm eq]; exact dvd_mul_left _ _
  exact nd ((Nat.pow_dvd_pow_iff (by omega : k ≠ 0)).mp ((cp.pow_left k).dvd_of_dvd_mul_left div))

lemma pair_form {p n : ℕ} (hn : 0 < n) (mem : p ∈ n.primeFactors)
    (h : n.primeFactors.card = 2) :
    ∃ q a b : ℕ, q.Prime ∧ q ≠ p ∧ 0 < a ∧ 0 < b ∧
        n.primeFactors = {p,q} ∧ n = p^a*q^b := by
  have er : (n.primeFactors.erase p).card = 1 := by
    rw [card_erase_of_mem mem, h]
  obtain ⟨q, eq⟩ := card_eq_one.mp er
  have qm : q ∈ n.primeFactors.erase p := by simp [eq]
  obtain ⟨ne, mq⟩ := mem_erase.mp qm
  have supp : n.primeFactors = {p,q} := by rw [← eq, insert_erase mem]
  refine ⟨q, n.factorization p, n.factorization q, Nat.prime_of_mem_primeFactors mq, ne,
    Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_, supp, ?_⟩
  · rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact mem
  · rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact mq
  · have e := Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [supp, prod_pair ne.symm] at e
    exact e

/-- For every integer k ≥ 2, different prime supports in a collision
must intersect, each has size at least two and one has size at least three. -/
theorem shape {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (diff : n.primeFactors ≠ m.primeFactors)
    (eq : (sigma k n : ℚ) / (n:ℚ)^k = (sigma k m : ℚ) / (m:ℚ)^k) :
    ¬ n.Coprime m ∧ 2 ≤ n.primeFactors.card ∧ 2 ≤ m.primeFactors.card ∧
      (3 ≤ n.primeFactors.card ∨ 3 ≤ m.primeFactors.card) := by
  have ne : n ≠ m := fun e => diff (congrArg Nat.primeFactors e)
  have nn := at_least_two hk hn hm ne eq
  have mm := at_least_two hk hm hn ne.symm eq.symm
  have nc : ¬ n.Coprime m := by
    intro co
    exact ne ((eq_one_of_coprime_cross hk hn co (clear hn hm eq)).trans
      (eq_one_of_coprime_cross hk hm co.symm (clear hm hn eq.symm)).symm)
  refine ⟨nc, nn, mm, ?_⟩
  by_contra! both
  have com : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ m := by
    by_contra! no
    exact nc (Nat.coprime_of_dvd no)
  obtain ⟨p,hp,pn,pm⟩ := com
  obtain ⟨q,a,b,hq,qp,ha,hb,sn,en⟩ := pair_form hn
    (Nat.mem_primeFactors.mpr ⟨hp,pn,hn.ne'⟩) (by omega)
  obtain ⟨s,c,d,hs,sp,hc,hd,sm,em⟩ := pair_form hm
    (Nat.mem_primeFactors.mpr ⟨hp,pm,hm.ne'⟩) (by omega)
  rw [en,em] at eq
  rcases lt_trichotomy q s with lt|same|gt
  · exact ordered hp hq hs hk qp.symm sp.symm lt ha hb eq
  · exact diff (by rw [sn,sm,same])
  · exact ordered hp hs hq hk sp.symm qp.symm gt hc hd eq.symm

lemma unfract {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (h : Int.fract ((sigma k n : ℚ)/(n:ℚ)^k) = Int.fract ((sigma k m : ℚ)/(m:ℚ)^k)) :
    (sigma k n : ℚ)/(n:ℚ)^k = (sigma k m : ℚ)/(m:ℚ)^k := by
  have floor (a : ℕ) (ha : 0 < a) : ⌊(sigma k a : ℚ)/(a:ℚ)^k⌋ = 1 := by
    obtain ⟨le, lt⟩ := ratio_bounds k a hk ha
    exact Int.floor_eq_iff.mpr (by norm_num; exact ⟨le,lt⟩)
  simpa [Int.fract, floor n hn, floor m hm] using h

/-- Distinctness for two primes on each side persists after multiplying
both indices by an arbitrary shared factor coprime to both. -/
theorem two_by_two {k n m u : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (hu : 0 < u) (un : u.Coprime n) (um : u.Coprime m)
    (dn : n.primeFactors.card ≤ 2) (dm : m.primeFactors.card ≤ 2)
    (diff : n.primeFactors ≠ m.primeFactors) :
    Int.fract ((sigma k (u*n) : ℚ)/((u*n : ℕ):ℚ)^k) ≠
    Int.fract ((sigma k (u*m) : ℚ)/((u*m : ℕ):ℚ)^k) := by
  intro h
  have eq := unfract hk (Nat.mul_pos hu hn) (Nat.mul_pos hu hm) h
  have split (t : ℕ) (ht : u.Coprime t) :
      (sigma k (u*t) : ℚ)/((u*t : ℕ):ℚ)^k =
      (sigma k u : ℚ)/(u:ℚ)^k * ((sigma k t : ℚ)/(t:ℚ)^k) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ht, Nat.cast_mul, Nat.cast_mul, mul_pow,
      div_mul_div_comm]
  rw [split _ un, split _ um] at eq
  have pos := zero_lt_one.trans_le (ratio_bounds k u hk hu).1
  obtain ⟨_,_,_,many⟩ := shape hk hn hm diff (mul_left_cancel₀ pos.ne' eq)
  omega

-- Cancel common unitary prime powers first, following @galkatz373 (R1).
private theorem ordCompl_primeFactors {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (n / p ^ n.factorization p).primeFactors = n.primeFactors.erase p := by
  ext q
  simp only [Nat.mem_primeFactors, mem_erase, ne_eq]
  have hm0 : n / p ^ n.factorization p ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  constructor
  · rintro ⟨hq, hqd, -⟩
    have hne : q ≠ p := by
      rintro rfl
      have hcop := Nat.coprime_ordCompl hq hn
      exact hq.not_dvd_one (Nat.dvd_gcd dvd_rfl hqd |>.trans (by rw [hcop]))
    exact ⟨hne, hq, hqd.trans (Nat.ordCompl_dvd n p), hn⟩
  · rintro ⟨hne, hq, hqd, -⟩
    have hmul : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hcop : Nat.Coprime q (p ^ n.factorization p) :=
      ((Nat.coprime_primes hq hp).2 hne).pow_right _
    exact ⟨hq, hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hqd), hm0⟩

private theorem strip_common_unitary {r : ℕ} (hr : r.Prime) :
    ∀ total n m : ℕ, n + m = total → 0 < n → 0 < m →
      n.primeFactors ≠ m.primeFactors →
      (sigma r n : ℚ) / (n : ℚ) ^ r = (sigma r m : ℚ) / (m : ℚ) ^ r →
      ∃ n' m' : ℕ, 0 < n' ∧ 0 < m' ∧ ¬ n' ∣ m' ∧ ¬ m' ∣ n' ∧ ¬ n'.Coprime m' ∧
        n'.primeFactors ≠ m'.primeFactors ∧
        (∀ p ∈ n'.primeFactors, p ∈ m'.primeFactors → n'.factorization p ≠ m'.factorization p) ∧
        sigma r n' * m' ^ r = sigma r m' * n' ^ r := by
  intro total
  induction total using Nat.strong_induction_on with
  | h total ih =>
    intro n m htot hn hm hsupp hrat
    have hne : n ≠ m := fun h => hsupp (by rw [h])
    have hcross : sigma r n * m ^ r = sigma r m * n ^ r := by
      have hq := (div_eq_div_iff (by positivity : (n : ℚ) ^ r ≠ 0)
        (by positivity : (m : ℚ) ^ r ≠ 0)).mp hrat
      exact_mod_cast hq
    have hncop : ¬ n.Coprime m := fun hc =>
      hne ((eq_one_of_coprime_cross hr.two_le hn hc hcross).trans
        (eq_one_of_coprime_cross hr.two_le hm hc.symm hcross.symm).symm)
    have hnm : ¬ n ∣ m := fun hd => (ratio_lt_of_dvd_of_ne hn hm hd hne).ne hrat
    have hmn : ¬ m ∣ n := fun hd => (ratio_lt_of_dvd_of_ne hm hn hd hne.symm).ne hrat.symm
    by_cases hunit : ∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p
    · exact ⟨n, m, hn, hm, hnm, hmn, hncop, hsupp, hunit, hcross⟩
    · push Not at hunit
      obtain ⟨p, hpn, hpm, heq⟩ := hunit
      have hpp := Nat.prime_of_mem_primeFactors hpn
      have hpd := Nat.dvd_of_mem_primeFactors hpn
      have he1 : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn.ne' hpd
      let d := p ^ n.factorization p
      have hd1 : 1 < d := one_lt_pow₀ hpp.one_lt (by omega)
      have hd0 : 0 < d := by omega
      let a := n / d
      let b := m / d
      have ha0 : 0 < a := Nat.ordCompl_pos p hn.ne'
      have hb0 : 0 < b := by
        have : d = p ^ m.factorization p := by dsimp [d]; rw [heq]
        dsimp [b]; rw [this]; exact Nat.ordCompl_pos p hm.ne'
      have hna : d * a = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hmb : d * b = m := by
        have : d = p ^ m.factorization p := by dsimp [d]; rw [heq]
        dsimp [b]; rw [this]; exact Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hca : d.Coprime a := (Nat.coprime_ordCompl hpp hn.ne').pow_left _
      have hcb : d.Coprime b := by
        have : d = p ^ m.factorization p := by dsimp [d]; rw [heq]
        dsimp [b]; rw [this]; exact (Nat.coprime_ordCompl hpp hm.ne').pow_left _
      have hal : a < n := by nlinarith
      have hbl : b < m := by nlinarith
      have hpf_a : a.primeFactors = n.primeFactors.erase p := ordCompl_primeFactors hn.ne' hpp
      have hpf_b : b.primeFactors = m.primeFactors.erase p := by
        have : d = p ^ m.factorization p := by dsimp [d]; rw [heq]
        dsimp [b]; rw [this]; exact ordCompl_primeFactors hm.ne' hpp
      have hsupp' : a.primeFactors ≠ b.primeFactors := by
        intro heq_pf
        apply hsupp
        rw [hpf_a, hpf_b] at heq_pf
        rw [← insert_erase hpn, ← insert_erase hpm, heq_pf]
      have hrat_mul : ∀ x : ℕ, d.Coprime x →
          (sigma r (d * x) : ℚ) / ((d * x : ℕ) : ℚ) ^ r =
            ((sigma r d : ℚ) / (d : ℚ) ^ r) * ((sigma r x : ℚ) / (x : ℚ) ^ r) := by
        intro x hcx
        rw [isMultiplicative_sigma.map_mul_of_coprime hcx, Nat.cast_mul, Nat.cast_mul, mul_pow,
          div_mul_div_comm]
      have hrat' : (sigma r a : ℚ) / (a : ℚ) ^ r = (sigma r b : ℚ) / (b : ℚ) ^ r := by
        rw [← hna, ← hmb, hrat_mul a hca, hrat_mul b hcb] at hrat
        have hnz : (sigma r d : ℚ) / (d : ℚ) ^ r ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le zero_lt_one (ratio_bounds r d hr.two_le hd0).1)
        exact mul_left_cancel₀ hnz hrat
      exact ih (a + b) (by omega) a b rfl ha0 hb0 hsupp' hrat'

/-- Two remaining primes against at least three. -/
def H1 : Prop :=
  ∀ r n m : ℕ, r.Prime → 0 < n → 0 < m →
    ¬ n ∣ m → ¬ m ∣ n → ¬ n.Coprime m →
    n.primeFactors.card = 2 → 3 ≤ m.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    sigma r n * m^r ≠ sigma r m * n^r

/-- At least three remaining primes in each factorization. -/
def H2 : Prop :=
  ∀ r n m : ℕ, r.Prime → 0 < n → 0 < m →
    ¬ n ∣ m → ¬ m ∣ n → ¬ n.Coprime m →
    3 ≤ n.primeFactors.card → 3 ≤ m.primeFactors.card →
    n.primeFactors ≠ m.primeFactors →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    sigma r n * m^r ≠ sigma r m * n^r

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R2.H2 := by
  intro small big r hr n m hn hm diff fract
  obtain ⟨x, y, hx, hy, xy, yx, nc, df, sep, eq⟩ :=
    strip_common_unitary hr (n+m) n m rfl hn hm diff (unfract hr.two_le hn hm fract)
  have rat : (sigma r x : ℚ)/(x:ℚ)^r = (sigma r y : ℚ)/(y:ℚ)^r := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast eq
  obtain ⟨_, lx, ly, either⟩ := shape hr.two_le hx hy df rat
  by_cases sx : x.primeFactors.card = 2
  · exact small r x y hr hx hy xy yx nc sx (by omega) sep eq
  by_cases sy : y.primeFactors.card = 2
  · exact small r y x hr hy hx yx xy (fun co => nc co.symm) sy (by omega)
      (fun p py px => (sep p px py).symm) eq.symm
  exact big r x y hr hx hy xy yx nc (by omega) (by omega) df sep eq

end OMA.R_OeisA1157_conjecture_R2_H2_R3
