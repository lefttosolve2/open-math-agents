import OMAStatements.S_mo_338182
import Mathlib

open OMA.S_mo_338182

/-!
Every divisor below the largest prime p can be paired with its
p-multiple. Thus (p+1)g ≤ 2n. Oddness also gives 4g ≤ (p-1)^2.
Multiplication by g² now eliminates p, giving the strict cubic bound.
For the radical use all its proper multiples among the excluded
divisors. Modulo q only the divisors of the q-free part can contribute.
-/

namespace DivBounds

lemma perfect_gt_one {n : ℕ} (h : Nat.Perfect n) : 1 < n := by
  have hh := h.2
  by_contra! h'
  obtain rfl : n = 1 := by omega
  simp [Nat.Perfect] at h

lemma primeFactor {n : ℕ} (h : Nat.Perfect n) :
    greatestPrimeFactor n ∈ n.primeFactors := by
  have hs : n.primeFactors.Nonempty :=
    ⟨n.minFac, Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (perfect_gt_one h).ne', Nat.minFac_dvd n, h.2.ne'⟩⟩
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup _ hs id
  unfold greatestPrimeFactor
  rw [he]
  exact hp

lemma even_sum_divisors {n p : ℕ} (ho : Odd n) (hp : Nat.Prime p)
    (hd : p ∣ n) (hs : Squarefree n) : 2 ∣ ∑ d ∈ n.divisors, d := by
  obtain ⟨m, rfl⟩ := hd
  rw [(Nat.coprime_of_squarefree_mul hs).sum_divisors_mul]
  apply dvd_mul_of_dvd_left
  rw [hp.divisors, Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton]
  exact even_iff_two_dvd.mp ((show Odd 1 by decide).add_odd
    (ho.of_dvd_nat (dvd_mul_right p m)))

lemma not_squarefree {n : ℕ} (ho : Odd n) (h : Nat.Perfect n) : ¬ Squarefree n := by
  intro hs
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (perfect_gt_one h).ne'
  obtain ⟨m, rfl⟩ := hd
  have hm : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at h
    exact hp.not_perfect h
  obtain ⟨q, hq, hdq⟩ := Nat.exists_prime_and_dvd hm
  obtain ⟨hc, hsp, hsm⟩ := Nat.squarefree_mul_iff.mp hs
  have h₂ := mul_dvd_mul
    (even_sum_divisors (ho.of_dvd_nat (dvd_mul_right p m)) hp dvd_rfl hsp)
    (even_sum_divisors (ho.of_dvd_nat (dvd_mul_left m p)) hq hdq hsm)
  rw [← hc.sum_divisors_mul, (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h] at h₂
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr
    ((Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)) h₂))

lemma upper_bound {n b : ℕ} (h : Nat.Perfect n) (hd : b ∣ n) (hb : b < n) :
    sumBelow n b ≤ n - b := by
  have hh : insert b (n.divisors.filter (· < b)) ⊆ n.properDivisors := by
    intro d hmem
    rcases Finset.mem_insert.mp hmem with rfl | hm
    · exact Nat.mem_properDivisors.mpr ⟨hd, hb⟩
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hm
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp h₁).1, h₂.trans hb⟩
  have hh' := Finset.sum_le_sum_of_subset hh (f := id)
  rw [Finset.sum_insert (by simp)] at hh'
  change b + sumBelow n b ≤ ∑ d ∈ n.properDivisors, d at hh'
  rw [h.1] at hh'
  omega

lemma radical_lt {n : ℕ} (ho : Odd n) (h : Nat.Perfect n) :
    squarefreeRadical n < n := by
  refine lt_of_le_of_ne (Nat.le_of_dvd h.2 (Nat.prod_primeFactors_dvd n)) ?_
  intro he
  apply not_squarefree ho h
  rw [← he]
  unfold squarefreeRadical
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_)
    fun _ hp ↦ (Nat.mem_primeFactors.mp hp).1.squarefree
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
    (Nat.mem_primeFactors.mp hq).1).mpr hpq

theorem bounds :
    ∀ n : ℕ, Odd n → Nat.Perfect n →
      (1 + ∑ p ∈ n.primeFactors.filter (· < greatestPrimeFactor n), p)
          ≤ sumBelow n (greatestPrimeFactor n) ∧
      sumBelow n (greatestPrimeFactor n) ≤ n - greatestPrimeFactor n ∧
      (∑ d ∈ (squarefreeRadical n).properDivisors, d) ≤ sumBelow n (squarefreeRadical n) ∧
      sumBelow n (squarefreeRadical n) ≤ n - squarefreeRadical n := by

  intro n ho h
  obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp (primeFactor h)
  have hlt : greatestPrimeFactor n < n := by
    refine lt_of_le_of_ne (Nat.le_of_dvd h.2 hd) ?_
    intro he
    rw [he] at hp
    exact hp.not_perfect h
  refine ⟨?_, upper_bound h hd hlt, ?_,
    upper_bound h (Nat.prod_primeFactors_dvd n) (radical_lt ho h)⟩
  · have hs : insert 1 (n.primeFactors.filter (· < greatestPrimeFactor n)) ⊆
        n.divisors.filter (· < greatestPrimeFactor n) := by
      intro p hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩, hp.one_lt⟩
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp h₁).2, h₂⟩
    have hh := Finset.sum_le_sum_of_subset hs (f := id)
    rw [Finset.sum_insert (by simp [Nat.not_prime_one])] at hh
    exact hh
  · apply Finset.sum_le_sum_of_subset
    intro d hm
    obtain ⟨hd, hl⟩ := Nat.mem_properDivisors.mp hm
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd.trans (Nat.prod_primeFactors_dvd n), hn⟩, hl⟩

private lemma sum_odds (m : ℕ) : (∑ i ∈ Finset.range m, (2 * i + 1)) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The odd positive integers strictly below an odd prime p sum to ((p - 1) / 2)^2. -/
lemma odd_bound {n p : ℕ} (ho : Odd n) (hd : p ∣ n) :
    4 * sumBelow n p ≤ (p - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := ho.of_dvd_nat hd
  let f : ℕ → ℕ := fun i ↦ 2 * i + 1
  have hs : n.divisors.filter (· < 2 * m + 1) ⊆ (Finset.range m).image f := by
    intro d hm
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hm
    obtain ⟨j, rfl⟩ := ho.of_dvd_nat (Nat.mem_divisors.mp h₁).1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  have hi : Function.Injective f := by
    intro i j he
    change 2 * i + 1 = 2 * j + 1 at he
    omega
  have hh := Finset.sum_le_sum_of_subset hs (f := id)
  rw [Finset.sum_image hi.injOn] at hh
  change sumBelow n (2 * m + 1) ≤ ∑ i ∈ Finset.range m, (2 * i + 1) at hh
  rw [sum_odds] at hh
  rw [Nat.add_sub_cancel]
  nlinarith

/-- Multiplication by p injects the small divisors into the complementary divisors. -/
lemma paired_bound {n p : ℕ} (h : Nat.Perfect n) (hp : Nat.Prime p) (hd : p ∣ n) :
    (p + 1) * sumBelow n p ≤ 2 * n := by
  let s := n.divisors.filter (· < p)
  have hs : s.image (p * ·) ⊆ n.divisors := by
    intro d hm
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨he₁, he₂⟩ := Finset.mem_filter.mp he
    have hc : Nat.Coprime p e := hp.coprime_iff_not_dvd.mpr
      (fun h' ↦ he₂.not_ge (Nat.le_of_dvd (Nat.pos_of_mem_divisors he₁) h'))
    exact Nat.mem_divisors.mpr
      ⟨hc.mul_dvd_of_dvd_of_dvd hd (Nat.mem_divisors.mp he₁).1, h.2.ne'⟩
  have hdis : Disjoint (s.image (p * ·)) s := by
    refine Finset.disjoint_left.mpr ?_
    intro d hm hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp hd).2.not_ge
      (Nat.le_mul_of_pos_right p (Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1))
  have hsub := Finset.union_subset hs (show s ⊆ n.divisors from Finset.filter_subset _ _)
  have hh := Finset.sum_le_sum_of_subset hsub (f := id)
  have hi : Function.Injective (p * ·) := fun _ _ he ↦ Nat.eq_of_mul_eq_mul_left hp.pos he
  rw [Finset.sum_union hdis, Finset.sum_image hi.injOn] at hh
  simp only [id_eq, (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h] at hh
  rw [add_mul, one_mul, sumBelow, Finset.mul_sum]
  exact hh

theorem cube (n : ℕ) (ho : Odd n) (hn : Nat.Perfect n) :
    sumBelow n (greatestPrimeFactor n) ^ 3 < n ^ 2 := by
  let p := greatestPrimeFactor n
  let g := sumBelow n p
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp (primeFactor hn)
  have hu : 4 * g ≤ (p - 1) ^ 2 := odd_bound ho hd
  have hv : (p + 1) * g ≤ 2 * n := paired_bound hn hp hd
  change g ^ 3 < n ^ 2
  by_cases hz : g = 0
  · rw [hz, zero_pow (by decide : 3 ≠ 0)]
    exact pow_pos hn.2 _
  have hw : 4 * g < (p + 1) ^ 2 := hu.trans_lt (Nat.pow_lt_pow_left (by omega) (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a := 4)
  calc
    4 * g ^ 3 = (4 * g) * g ^ 2 := by ring
    _ < (p + 1) ^ 2 * g ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hw (pow_pos (Nat.pos_of_ne_zero hz) _)
    _ = ((p + 1) * g) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hv _
    _ = 4 * n ^ 2 := by ring

end DivBounds

namespace DivBounds

/-- Among proper divisors excluded by the cutoff b are all b times
the proper divisors of n / b. This retains their full contribution. -/
theorem excluded {n b : ℕ} (h : Nat.Perfect n) (hd : b ∣ n) :
    sumBelow n b + b * (∑ d ∈ (n / b).properDivisors, d) ≤ n := by
  have hb : 0 < b := Nat.pos_of_dvd_of_pos hd h.2
  have hn : b * (n / b) = n := Nat.mul_div_cancel' hd
  let a := n.divisors.filter (· < b)
  let t := (n / b).properDivisors
  have ha : a ⊆ n.properDivisors := by
    intro d hm
    obtain ⟨hd', hl⟩ := Finset.mem_filter.mp hm
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp hd').1,
      hl.trans_le (Nat.le_of_dvd h.2 hd)⟩
  have ht : t.image (b * ·) ⊆ n.properDivisors := by
    intro d hm
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨he₁, he₂⟩ := Nat.mem_properDivisors.mp he
    apply Nat.mem_properDivisors.mpr
    exact ⟨hn ▸ Nat.mul_dvd_mul_left b he₁, (Nat.mul_lt_mul_of_pos_left he₂ hb).trans_eq hn⟩
  have hdis : Disjoint a (t.image (b * ·)) := by
    apply Finset.disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨hed, hel⟩ := Nat.mem_properDivisors.mp he
    exact (Finset.mem_filter.mp h₁).2.not_ge
      (Nat.le_mul_of_pos_right b (Nat.pos_of_dvd_of_pos hed (Nat.zero_le e |>.trans_lt hel)))
  have hi : Function.Injective (b * ·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hb he
  have w := Finset.sum_le_sum_of_subset (Finset.union_subset ha ht) (f := id)
  rw [Finset.sum_union hdis, Finset.sum_image hi.injOn] at w
  simp only [id_eq, h.1] at w
  rw [Finset.mul_sum]
  exact w

end DivBounds

namespace DivBounds

/-- Strip the full q-part of n before testing whether a truncated divisor sum
has q in common with n. The threshold b stays unchanged. -/
theorem modular (n b q e : ℕ) (hq : Nat.Prime q) (hqn : q ∣ n)
    (hd : q ^ e ∣ n) (hm : ¬ q ∣ n / q ^ e) :
    q ∣ Nat.gcd (sumBelow n b) n ↔ q ∣ sumBelow (n / q ^ e) b := by
  let m := n / q ^ e
  have hm0 : m ≠ 0 := fun h ↦ hm (show q ∣ m from h.symm ▸ dvd_zero q)
  have heq : q ^ e * m = n := Nat.mul_div_cancel' hd
  have hn : n ≠ 0 := by
    rw [← heq]
    exact mul_ne_zero (pow_ne_zero _ hq.ne_zero) hm0
  let s := n.divisors.filter (· < b)
  let t := m.divisors.filter (· < b)
  have hsub : t ⊆ s := by
    intro d hd
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hd
    have hmn : m ∣ n := ⟨q ^ e, by rw [mul_comm, heq]⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h₁).1.trans hmn, hn⟩, h₂⟩
  have hdiv : q ∣ ∑ d ∈ s \ t, d := by
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hs
    by_contra hc
    have hdn : d ∣ q ^ e * m := heq.symm ▸ (Nat.mem_divisors.mp h₁).1
    have hdm : d ∣ m := ((hq.coprime_iff_not_dvd.mpr hc).symm.pow_right e).dvd_of_dvd_mul_left hdn
    exact ht (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdm, hm0⟩, h₂⟩)
  rw [Nat.dvd_gcd_iff, and_iff_left hqn]
  change q ∣ ∑ d ∈ s, d ↔ q ∣ ∑ d ∈ t, d
  rw [← Finset.sum_sdiff hsub, Nat.dvd_add_right hdiv]

end DivBounds

theorem OMA.solution : type_of% @OMA.S_mo_338182.main := by
  intro n ho hn
  obtain ⟨lg, ug, lr, ur⟩ := DivBounds.bounds n ho hn
  have hp := Nat.le_of_dvd hn.2 (Nat.mem_primeFactors.mp (DivBounds.primeFactor hn)).2.1
  have hr := DivBounds.radical_lt ho hn
  refine ⟨DivBounds.cube n ho hn, lg, Nat.le_sub_iff_add_le hp |>.mp ug, lr,
    (Nat.le_sub_iff_add_le hr.le).mp ur, DivBounds.excluded hn (Nat.prod_primeFactors_dvd n), ?_⟩
  intro b q hq hd
  exact DivBounds.modular n b q (n.factorization q) hq hd
    (Nat.ordProj_dvd n q) (Nat.not_dvd_ordCompl hq hn.2.ne')
