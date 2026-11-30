-- Adapted from lefttosolve2/open-math-agents#80244 (Apache-2.0); modified.
import OMAStatements.S_oeis_a337479
import Mathlib

namespace AbundanceCrossing

open OMA.S_oeis_a337479
private theorem primitive_below (n : ℕ) (hn : 0 < n) (hc : Cond n) :
    ∃ t : ℕ, IsTerm t ∧ t ∣ n := by
  classical
  have h : ∃ t : ℕ, 0 < t ∧ t ∣ n ∧ Cond t := ⟨n, hn, dvd_rfl, hc⟩
  refine ⟨Nat.find h, ?_, (Nat.find_spec h).2.1⟩
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.2, ?_⟩
  intro d hdiv hlt hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdiv (Nat.find_spec h).1
  exact (Nat.find_min h hlt) ⟨hdpos, dvd_trans hdiv (Nat.find_spec h).2.1, hd⟩

private theorem shift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : shift (a*b) = shift a * shift b := by
  unfold shift
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (by intro p; simp) (by intro p x y; simp [pow_add])


private theorem abundancy_strict {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) (hlt : m < n) :
    Nat.abundancyIndex m < Nat.abundancyIndex n := by
  obtain ⟨k, hk⟩ := hd
  have hm0 : m ≠ 0 := by intro h; subst m; simp at hk; exact hn hk
  have hk0 : k ≠ 0 := by intro h; subst k; simp at hk; exact hn hk
  have hk1 : 1 < k := by
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    by_contra! h
    have : k = 1 := by omega
    simp [this] at hk
    omega
  have hsub : m.divisors.image (fun x => x*k) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hn⟩
    rw [hk]
    exact mul_dvd_mul (Nat.dvd_of_mem_divisors hy) (dvd_refl k)
  have hone : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩
  have hnot : 1 ∉ m.divisors.image (fun x => x*k) := by
    simp only [Finset.mem_image, not_exists]
    intro x hx
    rcases hx with ⟨hx, he⟩
    have hxpos : 0 < x := Nat.pos_of_mem_divisors hx
    have hle : k ≤ x*k := by nlinarith
    omega
  have hsum : (∑ x ∈ m.divisors.image (fun x => x*k), x) < ∑ x ∈ n.divisors, x := by
    exact Finset.sum_lt_sum_of_subset hsub hone hnot (by decide) (by intros; omega)
  rw [Nat.abundancyIndex, Nat.abundancyIndex, hk, Nat.cast_mul, div_mul_eq_div_div_swap]
  apply div_lt_div_of_pos_right _ (by exact_mod_cast Nat.pos_of_ne_zero hm0)
  rw [lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hk0), ← Nat.cast_mul, Nat.cast_lt, Finset.sum_mul]
  have hinj : Function.Injective (fun x : ℕ => x*k) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h
  rw [Finset.sum_image hinj.injOn] at hsum
  simpa [hk] using hsum

private theorem nextPrime_prime (p : ℕ) : (nextPrime p).Prime := Nat.prime_nth_prime _

private theorem shift_pos (n : ℕ) : 0 < shift n := by
  unfold shift
  unfold Finsupp.prod
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (nextPrime_prime p).pos _

private theorem shift_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ∣ b) : shift a ∣ shift b := by
  obtain ⟨k, rfl⟩ := h
  have hk : k ≠ 0 := by intro hk; simp [hk] at hb
  rw [shift_mul (by omega) hk]
  exact dvd_mul_right _ _

private theorem shift_prime {p : ℕ} (hp : p.Prime) : shift p = nextPrime p := by
  simp [shift, hp.factorization]

private theorem shift_gt_one {n : ℕ} (hn : 1 < n) : 1 < shift n := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hdp := shift_dvd hp.pos (by omega) hpn
  rw [shift_prime hp] at hdp
  exact lt_of_lt_of_le (nextPrime_prime p).one_lt (Nat.le_of_dvd (shift_pos n) hdp)

private theorem shift_strict {d n : ℕ} (hd : 0 < d) (hn : d ∣ n) (hlt : d < n) :
    shift d < shift n := by
  obtain ⟨k, rfl⟩ := hn
  have hk : 1 < k := by
    by_contra! h
    have hk0 : k ≠ 0 := by intro h0; simp [h0] at hlt
    have : k = 1 := by omega
    simp [this] at hlt
  rw [shift_mul (by omega) (by omega)]
  nlinarith [shift_pos d, shift_gt_one hk]

lemma prime_count (p : ℕ) (hp : p.Prime) :
    Nat.primeCounting p = Nat.primeCounting' p + 1 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp]

lemma nextPrime_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : nextPrime p = nextPrime q) : p = q := by
  have hcount : Nat.primeCounting p = Nat.primeCounting q :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime) h
  have hcount' : Nat.primeCounting' p = Nat.primeCounting' q := by
    have := prime_count p hp
    have := prime_count q hq
    omega
  have hp' : Nat.nth Nat.Prime (Nat.primeCounting' p) = p := Nat.nth_count hp
  have hq' : Nat.nth Nat.Prime (Nat.primeCounting' q) = q := Nat.nth_count hq
  rw [hcount'] at hp'
  omega

lemma shift_coprime {a b : ℕ} (hab : a.Coprime b) : (shift a).Coprime (shift b) := by
  classical
  unfold shift Finsupp.prod
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  have hp' := Nat.mem_primeFactors.mp hp
  have hq' := Nat.mem_primeFactors.mp hq
  apply Nat.Coprime.pow
  apply (Nat.coprime_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).2
  intro he
  have hpq : p = q := nextPrime_inj hp'.1 hq'.1 he
  subst q
  have hc : p.Coprime p := (hab.coprime_dvd_left hp'.2.1).coprime_dvd_right hq'.2.1
  have h1 : p = 1 := by simpa [Nat.Coprime] using hc
  exact hp'.1.ne_one h1

open Filter Finset

lemma tail_diverges (B : ℕ) :
    ¬ Summable (fun n : ℕ => if B<n ∧ n.Prime then (1:ℝ)/n else 0) := by
  classical
  intro h
  apply not_summable_one_div_on_primes
  apply h.congr_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (B+1)] with n hn
  have hbn : B < n := by omega
  by_cases hp : n.Prime <;> simp [hbn, hp, Set.indicator]

lemma sum_le_product (s : Finset ℕ) :
    1 + ∑ p ∈ s, (1:ℝ)/p ≤ ∏ p ∈ s, (1 + (1:ℝ)/p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have hrec : 0 ≤ (1:ℝ)/p := by positivity
    have hsum : 0 ≤ ∑ q ∈ s, (1:ℝ)/q := Finset.sum_nonneg (by intros; positivity)
    nlinarith

theorem prime_product_unbounded (B : ℕ) (C : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, B < p ∧ p.Prime) ∧ C < ∏ p ∈ s, (1 + (1:ℝ)/p) := by
  classical
  let f : ℕ → ℝ := fun n => if B<n ∧ n.Prime then 1/n else 0
  have hn : ¬ Summable f := tail_diverges B
  have hex : ∃ N : ℕ, C < ∑ n ∈ Finset.range N, f n := by
    by_contra h
    apply hn
    apply summable_of_sum_range_le (c := C)
    · intro n; dsimp [f]; split <;> positivity
    · intro n; exact le_of_not_gt (fun hn => h ⟨n, hn⟩)
  obtain ⟨N,hN⟩ := hex
  let s := (Finset.range N).filter fun p => B<p ∧ p.Prime
  have hs : ∑ n ∈ Finset.range N, f n = ∑ p ∈ s, (1:ℝ)/p := by
    simp [s, f, Finset.sum_filter]
  refine ⟨s, ?_, ?_⟩
  · intro p hp; exact (Finset.mem_filter.mp hp).2
  · rw [hs] at hN
    have hp := sum_le_product s
    linarith

lemma product_crossing {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℝ) (R U : ℝ)
    (hR : R < 2) (hlo : ∀ x ∈ S, 1 ≤ f x) (hhi : ∀ x ∈ S, f x ≤ U)
    (hcross : 2 ≤ R * ∏ x ∈ S, f x) :
    ∃ T ⊆ S, 2 ≤ R * ∏ x ∈ T, f x ∧ R * ∏ x ∈ T, f x < 2 * U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hcross; linarith
  | @insert x S hx ih =>
    have hloS : ∀ y ∈ S, 1 ≤ f y := by
      intro y hy
      exact hlo y (Finset.mem_insert_of_mem hy)
    have hhiS : ∀ y ∈ S, f y ≤ U := by
      intro y hy
      exact hhi y (Finset.mem_insert_of_mem hy)
    have hxlo := hlo x (Finset.mem_insert_self x S)
    have hxhi := hhi x (Finset.mem_insert_self x S)
    rw [Finset.prod_insert hx] at hcross
    by_cases hs : 2 ≤ R * ∏ y ∈ S, f y
    · obtain ⟨T, hTS, hTlo, hThi⟩ := ih hloS hhiS hs
      exact ⟨T, hTS.trans (Finset.subset_insert x S), hTlo, hThi⟩
    · have hp : 0 < ∏ y ∈ S, f y := by
        apply Finset.prod_pos
        intro y hy
        have := hloS y hy
        linarith
      have hpos : 0 < R := by
        have hf : 0 < f x * ∏ y ∈ S, f y := mul_pos (by linarith) hp
        exact (mul_pos_iff_of_pos_right hf).mp (by linarith : 0 < R * (f x * ∏ y ∈ S, f y))
      refine ⟨insert x S, Finset.Subset.rfl, ?_, ?_⟩
      · simpa [Finset.prod_insert hx, mul_assoc, mul_comm, mul_left_comm] using hcross
      · rw [Finset.prod_insert hx]
        have hu : 0 < U := by linarith
        have ht : 0 ≤ R * ∏ y ∈ S, f y := mul_nonneg hpos.le hp.le
        have hle : (R * ∏ y ∈ S, f y) * f x ≤ (R * ∏ y ∈ S, f y) * U :=
          mul_le_mul_of_nonneg_left hxhi ht
        have hlt : (R * ∏ y ∈ S, f y) * U < 2 * U :=
          mul_lt_mul_of_pos_right (lt_of_not_ge hs) hu
        nlinarith

private noncomputable def ratio (n : ℕ) : ℝ := (Nat.abundancyIndex (shift n) : ℝ)

private theorem ratio_pos (n : ℕ) : 0 < ratio n := by
  have h := shift_pos n
  have h1 : 1 ∈ (shift n).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, h.ne'⟩
  have hs : 0 < ∑ d ∈ (shift n).divisors, d :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, h1, by decide⟩
  unfold ratio Nat.abundancyIndex
  push_cast
  exact div_pos (by rw [← Nat.cast_sum]; exact_mod_cast hs) (by exact_mod_cast h)

private theorem cond_iff_ratio (n : ℕ) : Cond n ↔ 2 ≤ ratio n := by
  unfold Cond ratio Nat.abundancyIndex
  rw [ArithmeticFunction.sigma_one_apply]
  push_cast
  rw [le_div_iff₀ (by exact_mod_cast shift_pos n)]
  rw [← Nat.cast_sum]
  norm_cast

private theorem ratio_lt {d n : ℕ} (hd : 0 < d) (hn : d ∣ n) (hlt : d < n) :
    ratio d < ratio n := by
  unfold ratio
  exact_mod_cast abundancy_strict (shift_pos n).ne' (shift_dvd hd (by omega) hn)
    (shift_strict hd hn hlt)

private theorem ratio_le {d n : ℕ} (hn : 0 < n) (h : d ∣ n) : ratio d ≤ ratio n := by
  have hd := Nat.pos_of_dvd_of_pos h hn
  rcases eq_or_lt_of_le (Nat.le_of_dvd hn h) with he | hl
  · simp [he]
  · exact (ratio_lt hd h hl).le

private theorem ratio_mul {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hc : d.Coprime n) :
    ratio (d*n) = ratio d * ratio n := by
  unfold ratio
  rw [shift_mul hd.ne' hn.ne']
  simp only [Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (shift_coprime hc)]
  push_cast
  ring

private noncomputable def factor (p : ℕ) : ℝ := 1 + 1 / (nextPrime p : ℝ)

private theorem ratio_prime {p : ℕ} (hp : p.Prime) : ratio p = factor p := by
  unfold ratio factor Nat.abundancyIndex
  rw [shift_prime hp, (nextPrime_prime p).divisors]
  have hq := (nextPrime_prime p).pos
  rw [Finset.sum_pair (Ne.symm (nextPrime_prime p).ne_one)]
  push_cast
  field_simp
  ring

private theorem ratio_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ratio (∏ p ∈ S, p) = ∏ p ∈ S, factor p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ratio, shift, Nat.abundancyIndex]
  | @insert a S ha ih =>
    have hp := hS a (Finset.mem_insert_self _ _)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hc : a.Coprime (∏ p ∈ S, p) := Nat.Coprime.prod_right fun p hp' =>
      (Nat.coprime_primes hp (hS' p hp')).2 (fun he => ha (he ▸ hp'))
    have hspos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS' p hp).pos
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ratio_mul hp.pos hspos hc,
      ratio_prime hp, ih hS']

private theorem exists_crossing_term
    (tail : ∀ (B : ℕ) (C : ℝ), ∃ S : Finset ℕ,
      (∀ p ∈ S, B < p ∧ p.Prime) ∧ C < ∏ p ∈ S, factor p)
    (next_gt : ∀ p, p.Prime → p < nextPrime p)
    (n : ℕ) (hn : 0 < n) (hnc : ¬ Cond n)
    (K : ℕ) : ∃ d, IsTerm d ∧ n ∣ d ∧ K < d := by
  classical
  let R := ratio n
  let Aset := insert (R/2) ((n.divisors.filter fun d => d < n).image ratio)
  have ha_ne : Aset.Nonempty := ⟨R/2, Finset.mem_insert_self _ _⟩
  let A := Aset.max' ha_ne
  have hRpos : 0 < R := ratio_pos n
  have hR : R < 2 := lt_of_not_ge (fun h => hnc ((cond_iff_ratio n).mpr h))
  have hApos : 0 < A := (by linarith : 0 < R/2).trans_le
    (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
  have hA : A < R := by
    change Aset.max' ha_ne < R
    rw [Finset.max'_lt_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]; linarith
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      have hd' := Finset.mem_filter.mp hd
      exact ratio_lt (Nat.pos_of_mem_divisors hd'.1) (Nat.dvd_of_mem_divisors hd'.1) hd'.2
  let U := (R/A + 1)/2
  have hU : 1 < U := by
    have : 1 < R/A := (lt_div_iff₀ hApos).mpr (by simpa using hA)
    dsimp [U]; linarith
  have hAU : A*U < R := by
    have he : A*U = (R+A)/2 := by dsimp [U]; field_simp
    rw [he]; linarith
  obtain ⟨M,hM⟩ := exists_nat_ge (1 / (U-1))
  let B := max (max n K) M
  obtain ⟨S,hS,hprod⟩ := tail B (2/R)
  have hlo (p : ℕ) (hp : p ∈ S) : 1 ≤ factor p := le_add_of_nonneg_right (by positivity)
  have hhi (p : ℕ) (hp : p ∈ S) : factor p ≤ U := by
    have hMp : M < nextPrime p := by
      have hp' := hS p hp
      exact (show M ≤ B by exact le_max_right _ _).trans_lt (hp'.1.trans (next_gt p hp'.2))
    have h0 : 0 < U-1 := sub_pos.mpr hU
    have hN : 0 < (nextPrime p : ℝ) := by exact_mod_cast (nextPrime_prime p).pos
    have hb : 1 / (U-1) ≤ (nextPrime p : ℝ) :=
      hM.trans (by exact_mod_cast hMp.le)
    have he := (div_le_iff₀ h0).mp hb
    have hF : 1 / (nextPrime p : ℝ) ≤ U-1 := (div_le_iff₀ hN).mpr (by nlinarith)
    unfold factor; linarith
  have hcross : 2 ≤ R * ∏ p ∈ S, factor p := by
    have := (div_lt_iff₀ hRpos).mp hprod
    nlinarith
  obtain ⟨T,hTS,hTlo,hThi⟩ := product_crossing S factor R U hR hlo hhi hcross
  let X := ∏ p ∈ T, p
  have hPrime (p : ℕ) (hp : p ∈ T) := (hS p (hTS hp)).2
  have hX : 0 < X := Finset.prod_pos fun p hp => (hPrime p hp).pos
  have hCop : n.Coprime X := Nat.Coprime.prod_right fun p hp => by
    have hp' := hS p (hTS hp)
    apply Nat.Coprime.symm
    apply hp'.2.coprime_iff_not_dvd.mpr
    intro hd
    have hpbig : n < p := (show n ≤ B by dsimp [B]; omega).trans_lt hp'.1
    exact (not_le_of_gt hpbig) (Nat.le_of_dvd hn hd)
  have hXP : ratio X = ∏ p ∈ T, factor p := ratio_prod T hPrime
  have hP : 0 < ∏ p ∈ T, factor p := by rw [← hXP]; exact ratio_pos X
  have hc : Cond (n*X) := by
    rw [cond_iff_ratio, ratio_mul hn hX hCop, hXP]
    exact hTlo
  obtain ⟨d,hd,hdvd⟩ := primitive_below (n*X) (mul_pos hn hX) hc
  have split : d.gcd n * d.gcd X = d := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hCop).mpr hdvd
  have hdpos := hd.1
  have hleft : 0 < d.gcd n := Nat.gcd_pos_of_pos_left n hdpos
  have hright : 0 < d.gcd X := Nat.gcd_pos_of_pos_left X hdpos
  have hdLeft : n ∣ d := by
    by_contra hnd
    have hlt : d.gcd n < n := by
      have hle := Nat.gcd_le_right d hn
      by_contra! h
      have he : d.gcd n = n := le_antisymm hle h
      exact hnd (he ▸ Nat.gcd_dvd_left d n)
    have hmem : ratio (d.gcd n) ∈ Aset := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d n,hn.ne'⟩,hlt⟩,rfl⟩)
    have hboundA : ratio (d.gcd n) ≤ A := Finset.le_max' _ _ hmem
    have hboundX : ratio (d.gcd X) ≤ ∏ p ∈ T, factor p := hXP ▸
      ratio_le hX (Nat.gcd_dvd_right d X)
    have hh := (cond_iff_ratio d).mp hd.2.1
    rw [← split, ratio_mul hleft hright (hCop.gcd_both d d)] at hh
    have hcomp : 2 ≤ A * ∏ p ∈ T, factor p :=
      hh.trans (mul_le_mul hboundA hboundX (ratio_pos _).le hApos.le)
    have h1 : A * (∏ p ∈ T, factor p) < R * (∏ p ∈ T, factor p) / U := by
      rw [lt_div_iff₀ (by linarith : 0 < U), mul_right_comm]
      exact mul_lt_mul_of_pos_right hAU hP
    have h2 : R * (∏ p ∈ T, factor p) / U < 2 :=
      (div_lt_iff₀ (by linarith : 0 < U)).mpr hThi
    linarith
  have hdz : d.gcd X ≠ 1 := by
    intro he
    have hv : Cond (d.gcd n) := by
      rw [he, mul_one] at split
      rw [split]
      exact hd.2.1
    have hcomp : ratio (d.gcd n) ≤ R := ratio_le hn (Nat.gcd_dvd_right d n)
    linarith [(cond_iff_ratio _).mp hv]
  obtain ⟨p,hp,hpD⟩ := Nat.exists_prime_and_dvd hdz
  have hpX : p ∣ X := hpD.trans (Nat.gcd_dvd_right d X)
  have hpT : p ∈ T := by
    by_contra hbad
    have hC : p.Coprime X := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hPrime q hq)).mpr (fun he => hbad (he ▸ hq))
    exact (hp.coprime_iff_not_dvd.mp hC) hpX
  have hpK : K < p := (show K ≤ B by dsimp [B]; omega).trans_lt (hS p (hTS hpT)).1
  have hpd : p ∣ d := hpD.trans (Nat.gcd_dvd_left d X)
  exact ⟨d, hd, hdLeft, hpK.trans_le (Nat.le_of_dvd hdpos hpd)⟩

private theorem next_gt (p : ℕ) (hp : p.Prime) : p < nextPrime p := by
  calc
    p = Nat.nth Nat.Prime p.primeCounting' := (Nat.nth_count hp).symm
    _ < nextPrime p := by
      unfold nextPrime
      rw [prime_count p hp]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)

private noncomputable def predecessor (q : ℕ) : ℕ :=
  Nat.nth Nat.Prime (q.primeCounting' - 1)

private theorem next_predecessor {q : ℕ} (hq : q.Prime) (h : 2 < q) :
    nextPrime (predecessor q) = q := by
  have hcount : 0 < q.primeCounting' := by
    by_contra! h'
    exact (not_le_of_gt h) (Nat.primeCounting'_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h'))
  unfold nextPrime predecessor
  rw [prime_count _ (Nat.prime_nth_prime _), Nat.primeCounting'_nth_eq,
    show q.primeCounting' - 1 + 1 = q.primeCounting' by omega]
  exact Nat.nth_count hq

private theorem tail_unbounded (B : ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, B < p ∧ p.Prime) ∧ C < ∏ p ∈ S, factor p := by
  classical
  obtain ⟨T,hT,hprod⟩ := prime_product_unbounded (max (nextPrime B) 2) C
  have hq (q : ℕ) (hq : q ∈ T) : nextPrime (predecessor q) = q := by
    have hq' := hT q hq
    exact next_predecessor hq'.2 ((le_max_right _ _).trans_lt hq'.1)
  have hinj : Set.InjOn predecessor (T : Set ℕ) := by
    intro p hp q hq' he
    change p ∈ T at hp
    change q ∈ T at hq'
    rw [← hq p hp, ← hq q hq', he]
  refine ⟨T.image predecessor, ?_, ?_⟩
  · intro p hp
    obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hp
    refine ⟨?_, Nat.prime_nth_prime _⟩
    by_contra! hb
    have hh : nextPrime (predecessor q) ≤ nextPrime B :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.monotone_primeCounting hb)
    rw [hq q hq'] at hh
    exact (not_le_of_gt ((le_max_left _ _).trans_lt (hT q hq').1)) hh
  · rw [Finset.prod_image hinj]
    have hEq : ∏ q ∈ T, factor (predecessor q) = ∏ q ∈ T, (1 + (1 : ℝ) / q) := by
      apply Finset.prod_congr rfl
      intro q hq'
      simp only [factor, hq q hq']
    rw [hEq]
    exact hprod

theorem finish : type_of% @OMA.S_oeis_a337479.main := by
  intro n hn
  by_cases h : ∃ t, IsTerm t ∧ t ∣ n
  · exact Or.inl h
  apply Or.inr
  apply Set.infinite_of_forall_exists_gt
  intro K
  have hnc : ¬ Cond n := fun hc => h (primitive_below n hn hc)
  obtain ⟨d,hd,hnD,hKd⟩ := exists_crossing_term tail_unbounded next_gt n hn hnc K
  exact ⟨d, ⟨hd,hnD⟩, hKd⟩

end AbundanceCrossing

theorem OMA.solution : type_of% @OMA.S_oeis_a337479.main := AbundanceCrossing.finish