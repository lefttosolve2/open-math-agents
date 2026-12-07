import OMAReductions.R_oeis_a082512_R1

-- Step oeis-a082512.R1.H2: hypothesis H2 of reduction oeis-a082512.R1
-- Credit: @zlutao663939-hub
-- H2 := ∀ B : ℕ, ∃ C : ℕ, ∀ m : ℕ,     m ^ 4 * ((Finset.range (2 ^ m)).filter fun p =>       ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ p.Prime ∧ (p + 2).Prime ∧         (p + 2 + d).Prime ∧ (p + 4 + d).Prime).card ≤ C * 2 ^ m

namespace OeisA082512H2Proof

open Classical

/-! ### 一、无平方因子数与筛集合基础性质 -/

/-- 目标四元组乘积 F d n = n (n + 2) (n + 2 + d) (n + 4 + d) -/
private def F (d n : ℕ) : ℕ :=
  n * (n + 2) * (n + 2 + d) * (n + 4 + d)

/-- 筛分合法数：无平方因子且所有素因子严格大于阈值 p₀ -/
private def Good (p₀ k : ℕ) : Prop :=
  Squarefree k ∧ ∀ q ∈ k.primeFactors, p₀ < q

/-- 筛集合：位于 [1, D] 且满足 Good p₀ 的整数集合 -/
private noncomputable def sieveSet (p₀ D : ℕ) : Finset ℕ :=
  (Finset.Icc 1 D).filter (Good p₀)

private lemma good_ne_zero {p₀ k : ℕ} (hk : Good p₀ k) : k ≠ 0 :=
  hk.1.ne_zero

private lemma good_pos {p₀ k : ℕ} (hk : Good p₀ k) : 0 < k :=
  Nat.pos_of_ne_zero (good_ne_zero hk)

private lemma good_one (p₀ : ℕ) : Good p₀ 1 :=
  ⟨squarefree_one, by simp⟩

private lemma good_of_dvd {p₀ k e : ℕ} (hk : Good p₀ k) (hed : e ∣ k) : Good p₀ e := by
  refine ⟨hk.1.squarefree_of_dvd hed, fun q hq => hk.2 q ?_⟩
  exact Nat.primeFactors_mono hed (good_ne_zero hk) hq

private lemma good_gcd {p₀ k₁ k₂ : ℕ} (h₁ : Good p₀ k₁) : Good p₀ (Nat.gcd k₁ k₂) :=
  good_of_dvd h₁ (Nat.gcd_dvd_left k₁ k₂)

private lemma good_lcm {p₀ k₁ k₂ : ℕ} (h₁ : Good p₀ k₁) (h₂ : Good p₀ k₂) :
    Good p₀ (Nat.lcm k₁ k₂) := by
  have hk1 : k₁ ≠ 0 := good_ne_zero h₁
  have hk2 : k₂ ≠ 0 := good_ne_zero h₂
  have hlcm0 : Nat.lcm k₁ k₂ ≠ 0 := Nat.lcm_ne_zero hk1 hk2
  have hsq : Squarefree (Nat.lcm k₁ k₂) := by
    rw [Nat.squarefree_iff_factorization_le_one hlcm0]
    intro p
    rw [Nat.factorization_lcm hk1 hk2]
    have h1 := (Nat.squarefree_iff_factorization_le_one hk1).mp h₁.1 p
    have h2 := (Nat.squarefree_iff_factorization_le_one hk2).mp h₂.1 p
    exact max_le h1 h2
  refine ⟨hsq, fun q hq => ?_⟩
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ Nat.lcm k₁ k₂ := Nat.dvd_of_mem_primeFactors hq
  have hpos : 0 < (Nat.lcm k₁ k₂).factorization q :=
    (hqp.dvd_iff_one_le_factorization hlcm0).mp hqdvd
  rw [Nat.factorization_lcm hk1 hk2] at hpos
  rcases lt_max_iff.mp hpos with hq1 | hq2
  · exact h₁.2 q (Nat.mem_primeFactors.mpr ⟨hqp, (hqp.dvd_iff_one_le_factorization hk1).mpr hq1, hk1⟩)
  · exact h₂.2 q (Nat.mem_primeFactors.mpr ⟨hqp, (hqp.dvd_iff_one_le_factorization hk2).mpr hq2, hk2⟩)

private lemma factorization_eq_one_of_squarefree {k q : ℕ} (hsq : Squarefree k)
    (hq : q ∈ k.primeFactors) : k.factorization q = 1 := by
  have hk0 : k ≠ 0 := hsq.ne_zero
  have hle : k.factorization q ≤ 1 := (Nat.squarefree_iff_factorization_le_one hk0).mp hsq q
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ k := Nat.dvd_of_mem_primeFactors hq
  have hge : 1 ≤ k.factorization q := (hqp.dvd_iff_one_le_factorization hk0).mp hqdvd
  omega

private lemma prod_primeFactors_eq_of_squarefree {k : ℕ} (hsq : Squarefree k) :
    ∏ q ∈ k.primeFactors, q = k := by
  have hk0 : k ≠ 0 := hsq.ne_zero
  have h := Nat.prod_factorization_pow_eq_self hk0
  rw [Finsupp.prod, Nat.support_factorization] at h
  calc
    ∏ q ∈ k.primeFactors, q = ∏ q ∈ k.primeFactors, q ^ (k.factorization q) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [factorization_eq_one_of_squarefree hsq hq, pow_one]
    _ = k := h

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod0 : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hsP q hq).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul haP.ne_zero hprod0, haP.primeFactors, ih hsP]
    ext x
    simp

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : a.Prime := hS a (Finset.mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes haP (hsP q hq)).mpr (fun heq => ha (heq ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, ih hsP⟩

/-- 无平方因子数 k 的因子集合恰好是其素因子幂集的乘积像 -/
private lemma divisors_eq_image_powerset {k : ℕ} (hsq : Squarefree k) :
    k.divisors = k.primeFactors.powerset.image (fun S => ∏ q ∈ S, q) := by
  have hk0 : k ≠ 0 := hsq.ne_zero
  ext e
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hed, _⟩
    refine ⟨e.primeFactors, Nat.primeFactors_mono hed hk0, ?_⟩
    exact prod_primeFactors_eq_of_squarefree (hsq.squarefree_of_dvd hed)
  · rintro ⟨S, hSk, rfl⟩
    refine ⟨?_, hk0⟩
    rw [← prod_primeFactors_eq_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset S k.primeFactors id hSk

private lemma prod_primes_injOn {k : ℕ} :
    Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) (k.primeFactors.powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  have h1 : ∀ q ∈ S₁, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hq)
  have h2 : ∀ q ∈ S₂, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hq)
  have hpf := congrArg Nat.primeFactors heq
  rwa [primeFactors_prod_primes h1, primeFactors_prod_primes h2] at hpf

private lemma coprime_div_of_squarefree {k e : ℕ} (hsq : Squarefree k) (hed : e ∣ k) :
    Nat.Coprime e (k / e) := by
  have hmul : e * (k / e) = k := Nat.mul_div_cancel' hed
  rw [← hmul] at hsq
  exact (Nat.squarefree_mul_iff.mp hsq).1

private lemma primeFactors_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    (a * b).primeFactors = a.primeFactors ∪ b.primeFactors ∧
    Disjoint a.primeFactors b.primeFactors := by
  refine ⟨Nat.primeFactors_mul ha hb, ?_⟩
  rw [Finset.disjoint_left]
  intro q hqa hqb
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqa
  have hq1 : q ∣ a := Nat.dvd_of_mem_primeFactors hqa
  have hq2 : q ∣ b := Nat.dvd_of_mem_primeFactors hqb
  have hqg : q ∣ Nat.gcd a b := Nat.dvd_gcd hq1 hq2
  rw [hcop.gcd_eq_one] at hqg
  exact hqp.not_dvd_one hqg

/-! ### 二、局部根数与中国剩余定理计数误差 -/

/-- 模素数 p > d + 16 时，F d r ≡ 0 (mod p) 在 [0, p) 中恰有 4 个根 -/
private lemma card_roots_prime {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hpbig : d + 16 < p) :
    ((Finset.range p).filter fun r => p ∣ F d r).card = 4 := by
  have hset :
      (Finset.range p).filter (fun r => p ∣ F d r) =
        ({0, p - 2, p - (2 + d), p - (4 + d)} : Finset ℕ) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hrp, hdvd⟩
      unfold F at hdvd
      have hcases : p ∣ r ∨ p ∣ (r + 2) ∨ p ∣ (r + 2 + d) ∨ p ∣ (r + 4 + d) := by
        rcases hp.dvd_mul.mp hdvd with h1 | h4
        · rcases hp.dvd_mul.mp h1 with h2 | h3
          · rcases hp.dvd_mul.mp h2 with h0 | h0'
            · exact Or.inl h0
            · exact Or.inr (Or.inl h0')
          · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
      rcases hcases with h0 | h1 | h2 | h3
      · obtain ⟨t, ht⟩ := h0
        have ht0 : t = 0 := by
          by_contra hne
          have : p ≤ p * t := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hne)
          omega
        rw [ht0, mul_zero] at ht
        left
        omega
      · obtain ⟨t, ht⟩ := h1
        have ht1 : t = 1 := by
          have htpos : 1 ≤ t := by
            by_contra hle
            have ht0 : t = 0 := by omega
            rw [ht0, mul_zero] at ht
            omega
          have htle : t ≤ 1 := by
            by_contra hgt
            have : 2 * p ≤ p * t := by nlinarith
            omega
          omega
        rw [ht1, mul_one] at ht
        right; left; omega
      · obtain ⟨t, ht⟩ := h2
        have ht1 : t = 1 := by
          have htpos : 1 ≤ t := by
            by_contra hle
            have ht0 : t = 0 := by omega
            rw [ht0, mul_zero] at ht
            omega
          have htle : t ≤ 1 := by
            by_contra hgt
            have : 2 * p ≤ p * t := by nlinarith
            omega
          omega
        rw [ht1, mul_one] at ht
        right; right; left; omega
      · obtain ⟨t, ht⟩ := h3
        have ht1 : t = 1 := by
          have htpos : 1 ≤ t := by
            by_contra hle
            have ht0 : t = 0 := by omega
            rw [ht0, mul_zero] at ht
            omega
          have htle : t ≤ 1 := by
            by_contra hgt
            have : 2 * p ≤ p * t := by nlinarith
            omega
          omega
        rw [ht1, mul_one] at ht
        right; right; right; omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨hp.pos, by simp [F]⟩
      · refine ⟨by omega, ?_⟩
        have h : p - 2 + 2 = p := by omega
        unfold F
        rw [h]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left p _) _) _
      · refine ⟨by omega, ?_⟩
        have h : p - (2 + d) + 2 + d = p := by omega
        unfold F
        rw [h]
        exact dvd_mul_of_dvd_left (dvd_mul_left p _) _
      · refine ⟨by omega, ?_⟩
        have h : p - (4 + d) + 4 + d = p := by omega
        unfold F
        rw [h]
        exact dvd_mul_left p _
  rw [hset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega

private lemma F_mod_eq {d k n : ℕ} : F d n % k = F d (n % k) % k := by
  unfold F
  simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]

private lemma dvd_F_iff_mod {d k n : ℕ} : k ∣ F d n ↔ k ∣ F d (n % k) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, F_mod_eq]

/-- 中国剩余定理乘性计数：对互素的正整数 a, b，模 a*b 的根数等于各自根数之积 -/
private lemma card_roots_mul_of_coprime {d a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    ((Finset.range (a * b)).filter fun r => a * b ∣ F d r).card =
      ((Finset.range a).filter fun r => a ∣ F d r).card *
      ((Finset.range b).filter fun r => b ∣ F d r).card := by
  let phi : ℕ → ℕ × ℕ := fun r => (r % a, r % b)
  have hmaps : Set.MapsTo phi (Finset.range (a * b) : Set ℕ)
      ((Finset.range a ×ˢ Finset.range b : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro r _
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, phi]
    exact ⟨Nat.mod_lt r ha, Nat.mod_lt r hb⟩
  have hinj : Set.InjOn phi (Finset.range (a * b) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hr1 : r₁ < a * b := Finset.mem_range.mp hr₁
    have hr2 : r₂ < a * b := Finset.mem_range.mp hr₂
    have haeq : r₁ % a = r₂ % a := congrArg Prod.fst heq
    have hbeq : r₁ % b = r₂ % b := congrArg Prod.snd heq
    rcases le_total r₁ r₂ with hle | hle
    · have hda : a ∣ r₂ - r₁ := (Nat.modEq_iff_dvd' hle).mp (show r₁ ≡ r₂ [MOD a] from haeq)
      have hdb : b ∣ r₂ - r₁ := (Nat.modEq_iff_dvd' hle).mp (show r₁ ≡ r₂ [MOD b] from hbeq)
      have hdab : a * b ∣ r₂ - r₁ := hcop.mul_dvd_of_dvd_of_dvd hda hdb
      have hzero : r₂ - r₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdab (by omega)
      omega
    · have hda : a ∣ r₁ - r₂ := (Nat.modEq_iff_dvd' hle).mp (show r₂ ≡ r₁ [MOD a] from haeq.symm)
      have hdb : b ∣ r₁ - r₂ := (Nat.modEq_iff_dvd' hle).mp (show r₂ ≡ r₁ [MOD b] from hbeq.symm)
      have hdab : a * b ∣ r₁ - r₂ := hcop.mul_dvd_of_dvd_of_dvd hda hdb
      have hzero : r₁ - r₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdab (by omega)
      omega
  have himg_all : (Finset.range (a * b)).image phi = Finset.range a ×ˢ Finset.range b := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      exact hmaps hr
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product,
        Finset.card_range, Finset.card_range, Finset.card_range]
  have himg_roots :
      ((Finset.range (a * b)).filter fun r => a * b ∣ F d r).image phi =
        ((Finset.range a).filter fun r => a ∣ F d r) ×ˢ
        ((Finset.range b).filter fun r => b ∣ F d r) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨r, ⟨hr, hdvd⟩, hxy⟩
      have hrx : r % a = x := congrArg Prod.fst hxy
      have hry : r % b = y := congrArg Prod.snd hxy
      have hda : a ∣ F d r := dvd_trans (dvd_mul_right a b) hdvd
      have hdb : b ∣ F d r := dvd_trans (dvd_mul_left b a) hdvd
      rw [dvd_F_iff_mod, hrx] at hda
      rw [dvd_F_iff_mod, hry] at hdb
      exact ⟨⟨hrx ▸ Nat.mod_lt r ha, hda⟩, ⟨hry ▸ Nat.mod_lt r hb, hdb⟩⟩
    · rintro ⟨⟨hxa, hda⟩, ⟨hyb, hdb⟩⟩
      have hmem : (x, y) ∈ (Finset.range (a * b)).image phi := by
        rw [himg_all]
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hxa, Finset.mem_range.mpr hyb⟩
      rcases Finset.mem_image.mp hmem with ⟨r, hr, hxy⟩
      have hrx : r % a = x := congrArg Prod.fst hxy
      have hry : r % b = y := congrArg Prod.snd hxy
      refine ⟨r, ⟨Finset.mem_range.mp hr, ?_⟩, hxy⟩
      apply hcop.mul_dvd_of_dvd_of_dvd
      · rw [dvd_F_iff_mod, hrx]; exact hda
      · rw [dvd_F_iff_mod, hry]; exact hdb
  have hinj_sub : Set.InjOn phi
      (((Finset.range (a * b)).filter fun r => a * b ∣ F d r : Finset ℕ) : Set ℕ) :=
    hinj.mono (by intro r hr; exact (Finset.mem_filter.mp hr).1)
  rw [← Finset.card_product, ← himg_roots, Finset.card_image_of_injOn hinj_sub]

/-- 对所有满足 Good (d + 16) k 的数 k，模 k 的根数恰为 4 ^ ω(k) -/
private lemma card_roots_good {d k : ℕ} (hd : 0 < d) (hk : Good (d + 16) k) :
    ((Finset.range k).filter fun r => k ∣ F d r).card = 4 ^ k.primeFactors.card := by
  suffices h : ∀ n : ℕ, ∀ k : ℕ, Good (d + 16) k → k.primeFactors.card = n →
      ((Finset.range k).filter fun r => k ∣ F d r).card = 4 ^ n by
    exact h k.primeFactors.card k hk rfl
  intro n
  induction n with
  | zero =>
    intro k hk hcard
    have hpf : k.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hk1 : k = 1 := by
      have := prod_primeFactors_eq_of_squarefree hk.1
      rw [hpf, Finset.prod_empty] at this
      exact this.symm
    subst hk1
    simp [F]
  | succ n ih =>
    intro k hk hcard
    have hne : k.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpbig : d + 16 < p := hk.2 p hp
    have hpdvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
    let k' := k / p
    have hmul : p * k' = k := Nat.mul_div_cancel' hpdvd
    have hcop : Nat.Coprime p k' := coprime_div_of_squarefree hk.1 hpdvd
    have hk' : Good (d + 16) k' := good_of_dvd hk (by rw [← hmul]; exact dvd_mul_left k' p)
    have hpf_eq : k.primeFactors = insert p k'.primeFactors := by
      rw [← hmul]
      have hdisj := (primeFactors_mul_of_coprime hpP.ne_zero (good_ne_zero hk') hcop).1
      rw [hdisj, hpP.primeFactors]
      ext x
      simp
    have hp_not : p ∉ k'.primeFactors := by
      intro hmem
      have hdvd' : p ∣ k' := Nat.dvd_of_mem_primeFactors hmem
      have hpg : p ∣ Nat.gcd p k' := Nat.dvd_gcd dvd_rfl hdvd'
      rw [hcop.gcd_eq_one] at hpg
      exact hpP.not_dvd_one hpg
    have hk'card : k'.primeFactors.card = n := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not] at hcard
      omega
    rw [← hmul, card_roots_mul_of_coprime hpP.pos (good_pos hk') hcop,
      card_roots_prime hd hpP hpbig, ih k' hk' hk'card, pow_succ']

/-- 整块区间 [0, q * k) 内满足 k ∣ F d n 的计数恰好等于 q * R(k) -/
private lemma card_div_block {d k q : ℕ} (hk : 0 < k) :
    ((Finset.range (q * k)).filter fun n => k ∣ F d n).card =
      q * ((Finset.range k).filter fun r => k ∣ F d r).card := by
  let phi : ℕ × ℕ → ℕ := fun p => k * p.1 + p.2
  have hinj : Set.InjOn phi
      ((Finset.range q ×ˢ ((Finset.range k).filter fun r => k ∣ F d r) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    have hb1 : b₁ < k := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).1
    have hb2 : b₂ < k := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).1
    dsimp [phi] at heq
    have hdiv := congrArg (fun x => x / k) heq
    have hmod := congrArg (fun x => x % k) heq
    rw [Nat.mul_add_div hk, Nat.mul_add_div hk, Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hmod
    exact Prod.ext (by omega) hmod
  have himg :
      (Finset.range q ×ˢ ((Finset.range k).filter fun r => k ∣ F d r)).image phi =
        (Finset.range (q * k)).filter fun n => k ∣ F d n := by
    ext n
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hbk, hdb⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have hle : (a + 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
        dsimp [phi]
        rw [Nat.add_mul, one_mul] at hle
        rw [mul_comm k a]
        omega
      · rw [dvd_F_iff_mod]
        dsimp [phi]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbk]
        exact hdb
    · rintro ⟨hn, hdn⟩
      refine ⟨(n / k, n % k), ⟨?_, Nat.mod_lt n hk, ?_⟩, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      · exact dvd_F_iff_mod.mp hdn
      · dsimp [phi]
        exact Nat.div_add_mod n k
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]

/-- 对任意 N 与合法筛数 k，|A_k(N) - N * 4^ω(k) / k| ≤ 4^ω(k) -/
private lemma count_div_error {d k N : ℕ} (hd : 0 < d) (hk : Good (d + 16) k) :
    |((((Finset.range N).filter fun n => k ∣ F d n).card : ℚ) -
      (N : ℚ) * ((4 : ℚ) ^ k.primeFactors.card / (k : ℚ)))| ≤
      (4 : ℚ) ^ k.primeFactors.card := by
  have hkpos : 0 < k := good_pos hk
  have hkq : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hkpos
  let R := 4 ^ k.primeFactors.card
  have hR : ((Finset.range k).filter fun r => k ∣ F d r).card = R := card_roots_good hd hk
  have hlow_nat : (N / k) * R ≤ ((Finset.range N).filter fun n => k ∣ F d n).card := by
    rw [← hR, ← card_div_block hkpos]
    refine Finset.card_le_card fun n hn => ?_
    have hnf := Finset.mem_filter.mp hn
    have hle : (N / k) * k ≤ N := by rw [mul_comm]; exact Nat.mul_div_le N k
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hnf.1) hle), hnf.2⟩
  have hhigh_nat : ((Finset.range N).filter fun n => k ∣ F d n).card ≤ (N / k + 1) * R := by
    rw [← hR, ← card_div_block hkpos]
    refine Finset.card_le_card fun n hn => ?_
    have hnf := Finset.mem_filter.mp hn
    have hlt : N < (N / k + 1) * k := by
      have := Nat.lt_mul_div_succ N hkpos
      rwa [mul_comm] at this
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hnf.1) hlt), hnf.2⟩
  have hlow : ((N / k : ℕ) : ℚ) * (R : ℚ) ≤
      (((Finset.range N).filter fun n => k ∣ F d n).card : ℚ) := by
    exact_mod_cast hlow_nat
  have hhigh : (((Finset.range N).filter fun n => k ∣ F d n).card : ℚ) ≤
      (((N / k : ℕ) : ℚ) + 1) * (R : ℚ) := by
    exact_mod_cast hhigh_nat
  have hdiv_low : ((N / k : ℕ) : ℚ) * (k : ℚ) ≤ (N : ℚ) := by
    have : (N / k) * k ≤ N := by rw [mul_comm]; exact Nat.mul_div_le N k
    exact_mod_cast this
  have hdiv_high : (N : ℚ) ≤ (((N / k : ℕ) : ℚ) + 1) * (k : ℚ) := by
    have : N ≤ (N / k + 1) * k := by
      have := Nat.lt_mul_div_succ N hkpos
      rw [mul_comm] at this
      omega
    exact_mod_cast this
  have hq_low : ((N / k : ℕ) : ℚ) ≤ (N : ℚ) / (k : ℚ) := (le_div_iff₀ hkq).mpr hdiv_low
  have hq_high : (N : ℚ) / (k : ℚ) ≤ ((N / k : ℕ) : ℚ) + 1 := (div_le_iff₀ hkq).mpr hdiv_high
  have hRnonneg : (0 : ℚ) ≤ (R : ℚ) := Nat.cast_nonneg R
  have hmain_low : ((N / k : ℕ) : ℚ) * (R : ℚ) ≤ (N : ℚ) * ((R : ℚ) / (k : ℚ)) := by
    have : (N : ℚ) * ((R : ℚ) / (k : ℚ)) = ((N : ℚ) / (k : ℚ)) * (R : ℚ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hq_low hRnonneg
  have hmain_high : (N : ℚ) * ((R : ℚ) / (k : ℚ)) ≤ (((N / k : ℕ) : ℚ) + 1) * (R : ℚ) := by
    have : (N : ℚ) * ((R : ℚ) / (k : ℚ)) = ((N : ℚ) / (k : ℚ)) * (R : ℚ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hq_high hRnonneg
  have hRcast : (R : ℚ) = (4 : ℚ) ^ k.primeFactors.card := by
    dsimp [R]; push_cast; rfl
  rw [← hRcast, abs_le]
  constructor <;> linarith

/-! ### 三、纯有理数 Selberg 上界筛法 -/

private noncomputable def hVal (k : ℕ) : ℚ :=
  (4 : ℚ) ^ k.primeFactors.card / (k : ℚ)

private noncomputable def fVal (k : ℕ) : ℚ :=
  (k : ℚ) / (4 : ℚ) ^ k.primeFactors.card

private noncomputable def gVal (k : ℕ) : ℚ :=
  ∏ q ∈ k.primeFactors, (((q : ℚ) - 4) / 4)

private noncomputable def muVal (k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k.primeFactors.card

private noncomputable def GVal (p₀ D : ℕ) : ℚ :=
  ∑ e ∈ sieveSet p₀ D, (gVal e)⁻¹

private noncomputable def yVal (p₀ D e : ℕ) : ℚ :=
  muVal e / (GVal p₀ D * gVal e)

private noncomputable def lamVal (p₀ D k : ℕ) : ℚ :=
  (muVal k / (GVal p₀ D * hVal k)) *
    ∑ e ∈ (sieveSet p₀ D).filter (fun e => k ∣ e), (gVal e)⁻¹

private lemma gVal_pos {p₀ k : ℕ} (hp₀ : 4 ≤ p₀) (hk : Good p₀ k) : 0 < gVal k := by
  unfold gVal
  refine Finset.prod_pos fun q hq => ?_
  have hlt : 4 < q := lt_of_le_of_lt hp₀ (hk.2 q hq)
  have hq4 : (4 : ℚ) < (q : ℚ) := by exact_mod_cast hlt
  linarith

private lemma hVal_pos {p₀ k : ℕ} (hk : Good p₀ k) : 0 < hVal k := by
  unfold hVal
  have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (good_pos hk)
  positivity

private lemma GVal_pos {p₀ D : ℕ} (hp₀ : 4 ≤ p₀) (hD : 1 ≤ D) : 0 < GVal p₀ D := by
  unfold GVal
  have h1 : 1 ∈ sieveSet p₀ D := by
    simp [sieveSet, hD, good_one]
  refine Finset.sum_pos' (fun e he => ?_) ⟨1, h1, ?_⟩
  · exact inv_nonneg.mpr (le_of_lt (gVal_pos hp₀ (Finset.mem_filter.mp he).2))
  · simp [gVal]

private lemma gVal_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    gVal (a * b) = gVal a * gVal b := by
  unfold gVal
  obtain ⟨hu, hd⟩ := primeFactors_mul_of_coprime ha hb hcop
  rw [hu, Finset.prod_union hd]

private lemma muVal_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    muVal (a * b) = muVal a * muVal b := by
  unfold muVal
  obtain ⟨hu, hd⟩ := primeFactors_mul_of_coprime ha hb hcop
  rw [hu, Finset.card_union_of_disjoint hd, pow_add]

private lemma hVal_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    hVal (a * b) = hVal a * hVal b := by
  unfold hVal
  obtain ⟨hu, hd⟩ := primeFactors_mul_of_coprime ha hb hcop
  rw [hu, Finset.card_union_of_disjoint hd, pow_add, Nat.cast_mul]
  ring

private lemma fVal_eq_sum_gVal {p₀ k : ℕ} (hk : Good p₀ k) :
    fVal k = ∑ e ∈ k.divisors, gVal e := by
  have hkprod : (k : ℚ) = ∏ q ∈ k.primeFactors, (q : ℚ) := by
    have h := prod_primeFactors_eq_of_squarefree hk.1
    conv_lhs => rw [← h]
    rw [Nat.cast_prod]
  have hf : fVal k = ∏ q ∈ k.primeFactors, (1 + (((q : ℚ) - 4) / 4)) := by
    unfold fVal
    rw [hkprod]
    have h4 : (4 : ℚ) ^ k.primeFactors.card = ∏ _q ∈ k.primeFactors, (4 : ℚ) := by
      simp
    rw [h4, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    ring
  rw [hf, Finset.prod_one_add, divisors_eq_image_powerset hk.1,
    Finset.sum_image prod_primes_injOn]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSp : ∀ q ∈ S, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hq)
  unfold gVal
  rw [primeFactors_prod_primes hSp]

private lemma hVal_lcm_eq {p₀ k₁ k₂ : ℕ} (h₁ : Good p₀ k₁) (h₂ : Good p₀ k₂) :
    hVal (Nat.lcm k₁ k₂) = hVal k₁ * hVal k₂ * fVal (Nat.gcd k₁ k₂) := by
  have hk1 : k₁ ≠ 0 := good_ne_zero h₁
  have hk2 : k₂ ≠ 0 := good_ne_zero h₂
  let g := Nat.gcd k₁ k₂
  have hg1 : g ∣ k₁ := Nat.gcd_dvd_left k₁ k₂
  have hg2 : g ∣ k₂ := Nat.gcd_dvd_right k₁ k₂
  have hg : Good p₀ g := good_gcd h₁
  have hg0 : g ≠ 0 := good_ne_zero hg
  let a := k₁ / g
  let b := k₂ / g
  have ha_mul : g * a = k₁ := Nat.mul_div_cancel' hg1
  have hb_mul : g * b = k₂ := Nat.mul_div_cancel' hg2
  have ha0 : a ≠ 0 := fun h => hk1 (by rw [← ha_mul, h, mul_zero])
  have hb0 : b ≠ 0 := fun h => hk2 (by rw [← hb_mul, h, mul_zero])
  have hcop_ga : Nat.Coprime g a := coprime_div_of_squarefree h₁.1 hg1
  have hcop_gb : Nat.Coprime g b := coprime_div_of_squarefree h₂.1 hg2
  have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd (good_pos hg)
  have hlcm_eq : Nat.lcm k₁ k₂ = g * a * b := by
    have hmul := Nat.gcd_mul_lcm k₁ k₂
    have hmul' : g * Nat.lcm k₁ k₂ = g * (g * a * b) := by
      calc
        g * Nat.lcm k₁ k₂ = k₁ * k₂ := hmul
        _ = (g * a) * (g * b) := by rw [ha_mul, hb_mul]
        _ = g * (g * a * b) := by ring
    exact Nat.eq_of_mul_eq_mul_left (good_pos hg) hmul'
  have hcop_gab : Nat.Coprime (g * a) b := hcop_gb.mul_left hcop_ab
  change hVal (Nat.lcm k₁ k₂) = hVal k₁ * hVal k₂ * fVal g
  rw [hlcm_eq, hVal_mul_of_coprime (mul_ne_zero hg0 ha0) hb0 hcop_gab,
    hVal_mul_of_coprime hg0 ha0 hcop_ga, ← ha_mul, ← hb_mul,
    hVal_mul_of_coprime hg0 ha0 hcop_ga, hVal_mul_of_coprime hg0 hb0 hcop_gb]
  have hgf : hVal g * fVal g = 1 := by
    unfold hVal fVal
    have h1 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
    have h2 : (4 : ℚ) ^ g.primeFactors.card ≠ 0 := by positivity
    field_simp
  calc
    hVal g * hVal a * hVal b = (hVal g * hVal a) * (hVal g * hVal b) * fVal g := by
      calc
        hVal g * hVal a * hVal b = (hVal g * fVal g) * (hVal g * hVal a * hVal b) := by
          rw [hgf, one_mul]
        _ = (hVal g * hVal a) * (hVal g * hVal b) * fVal g := by ring

/-- 无平方因子数的莫比乌斯和恒等式：∑_{t ∣ m} (-1)^ω(t) = [m = 1] -/
private lemma sum_muVal_divisors {m : ℕ} (hsq : Squarefree m) :
    ∑ t ∈ m.divisors, muVal t = if m = 1 then 1 else 0 := by
  rw [divisors_eq_image_powerset hsq, Finset.sum_image prod_primes_injOn]
  have hsum :
      ∑ S ∈ m.primeFactors.powerset, muVal (∏ q ∈ S, q) =
        ∑ S ∈ m.primeFactors.powerset, ∏ _q ∈ S, (-1 : ℚ) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSp : ∀ q ∈ S, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hq)
    unfold muVal
    rw [primeFactors_prod_primes hSp, Finset.prod_const]
  rw [hsum, ← Finset.prod_one_add]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · rw [if_neg hm1]
    have hne : m.primeFactors.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have := prod_primeFactors_eq_of_squarefree hsq
      rw [hempty, Finset.prod_empty] at this
      exact hm1 this.symm
    obtain ⟨q, hq⟩ := hne
    exact Finset.prod_eq_zero hq (by ring)

/-- 莫比乌斯反演验证：∑_{e₀ ∣ k, k ∈ D} λ(k) h(k) = y(e₀) -/
private lemma sum_lamVal_mul_hVal {p₀ D e₀ : ℕ} (_hp₀ : 4 ≤ p₀) (he₀ : e₀ ∈ sieveSet p₀ D) :
    ∑ k ∈ (sieveSet p₀ D).filter (fun k => e₀ ∣ k), lamVal p₀ D k * hVal k =
      yVal p₀ D e₀ := by
  have he₀_good : Good p₀ e₀ := (Finset.mem_filter.mp he₀).2
  have hstep1 :
      ∑ k ∈ (sieveSet p₀ D).filter (fun k => e₀ ∣ k), lamVal p₀ D k * hVal k =
        ∑ k ∈ (sieveSet p₀ D).filter (fun k => e₀ ∣ k),
          ∑ e ∈ (sieveSet p₀ D).filter (fun e => k ∣ e),
            (muVal k / (GVal p₀ D * gVal e)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_good : Good p₀ k := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
    have hhk : hVal k ≠ 0 := ne_of_gt (hVal_pos hk_good)
    unfold lamVal
    rw [mul_assoc, mul_comm (∑ e ∈ (sieveSet p₀ D).filter (fun e => k ∣ e), (gVal e)⁻¹) (hVal k),
      ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    field_simp
  rw [hstep1]
  -- 交换 k 与 e 的求和顺序
  have hswap :
      (∑ k ∈ (sieveSet p₀ D).filter (fun k => e₀ ∣ k),
        ∑ e ∈ (sieveSet p₀ D).filter (fun e => k ∣ e), (muVal k / (GVal p₀ D * gVal e))) =
      ∑ e ∈ (sieveSet p₀ D).filter (fun e => e₀ ∣ e),
        (∑ k ∈ (sieveSet p₀ D).filter (fun k => e₀ ∣ k ∧ k ∣ e), muVal k) /
          (GVal p₀ D * gVal e) := by
    have hL :
        (∑ k ∈ (sieveSet p₀ D).filter (fun k => e₀ ∣ k),
          ∑ e ∈ (sieveSet p₀ D).filter (fun e => k ∣ e), (muVal k / (GVal p₀ D * gVal e))) =
        ∑ k ∈ sieveSet p₀ D, ∑ e ∈ sieveSet p₀ D,
          if e₀ ∣ k ∧ k ∣ e then muVal k / (GVal p₀ D * gVal e) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : e₀ ∣ k
      · simp [h1, Finset.sum_filter]
      · simp [h1]
    have hR :
        (∑ e ∈ (sieveSet p₀ D).filter (fun e => e₀ ∣ e),
          (∑ k ∈ (sieveSet p₀ D).filter (fun k => e₀ ∣ k ∧ k ∣ e), muVal k) /
            (GVal p₀ D * gVal e)) =
        ∑ e ∈ sieveSet p₀ D, ∑ k ∈ sieveSet p₀ D,
          if e₀ ∣ k ∧ k ∣ e then muVal k / (GVal p₀ D * gVal e) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : e₀ ∣ e
      · rw [if_pos h1, Finset.sum_div, Finset.sum_filter]
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg]
        rintro ⟨ha, hb⟩
        exact h1 (dvd_trans ha hb)
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  -- 对每个满足 e₀ ∣ e 的 e ∈ sieveSet p₀ D，内层和恰为 [e = e₀] * muVal e₀
  have hinner : ∀ e ∈ (sieveSet p₀ D).filter (fun e => e₀ ∣ e),
      (∑ k ∈ (sieveSet p₀ D).filter (fun k => e₀ ∣ k ∧ k ∣ e), muVal k) =
        if e = e₀ then muVal e₀ else 0 := by
    intro e he
    have he_mem : e ∈ sieveSet p₀ D := (Finset.mem_filter.mp he).1
    have he_dvd : e₀ ∣ e := (Finset.mem_filter.mp he).2
    have he_good : Good p₀ e := (Finset.mem_filter.mp he_mem).2
    have he_le : e ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp he_mem).1).2
    let m := e / e₀
    have hm_mul : e₀ * m = e := Nat.mul_div_cancel' he_dvd
    have hcop_em : Nat.Coprime e₀ m := coprime_div_of_squarefree he_good.1 he_dvd
    have hm_good : Good p₀ m := good_of_dvd he_good (by rw [← hm_mul]; exact dvd_mul_left m e₀)
    have hbij :
        (sieveSet p₀ D).filter (fun k => e₀ ∣ k ∧ k ∣ e) =
          m.divisors.image (fun t => e₀ * t) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors, sieveSet, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, _⟩, _⟩, h1, h2⟩
        refine ⟨k / e₀, ⟨?_, good_ne_zero hm_good⟩, Nat.mul_div_cancel' h1⟩
        have hmulk : e₀ * (k / e₀) = k := Nat.mul_div_cancel' h1
        rw [← hmulk, ← hm_mul] at h2
        exact (Nat.mul_dvd_mul_iff_left (good_pos he₀_good)).mp h2
      · rintro ⟨t, ⟨htm, _⟩, rfl⟩
        have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_dvd_iff] at htm; exact good_ne_zero hm_good htm
        have hdvd_e : e₀ * t ∣ e := by
          rw [← hm_mul]
          exact Nat.mul_dvd_mul_left e₀ htm
        have hle_e : e₀ * t ≤ e := Nat.le_of_dvd (good_pos he_good) hdvd_e
        exact ⟨⟨⟨Nat.mul_pos (good_pos he₀_good) ht_pos, le_trans hle_e he_le⟩,
          good_of_dvd he_good hdvd_e⟩, dvd_mul_right e₀ t, hdvd_e⟩
    rw [hbij, Finset.sum_image (fun t₁ _ t₂ _ heq => Nat.eq_of_mul_eq_mul_left (good_pos he₀_good) heq)]
    have hmu :
        ∑ t ∈ m.divisors, muVal (e₀ * t) = muVal e₀ * ∑ t ∈ m.divisors, muVal t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : t ∣ m := (Nat.mem_divisors.mp ht).1
      have ht0 : t ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at htm; exact good_ne_zero hm_good htm
      have hcop_t : Nat.Coprime e₀ t := hcop_em.coprime_dvd_right htm
      exact muVal_mul_of_coprime (good_ne_zero he₀_good) ht0 hcop_t
    rw [hmu, sum_muVal_divisors hm_good.1]
    have hm1_iff : m = 1 ↔ e = e₀ := by
      constructor
      · intro h1; rw [← hm_mul, h1, mul_one]
      · intro heq; subst heq; exact Nat.div_self (good_pos he₀_good)
    by_cases h1 : e = e₀
    · rw [if_pos (hm1_iff.mpr h1), if_pos h1, mul_one]
    · rw [if_neg (mt hm1_iff.mp h1), if_neg h1, mul_zero]
  rw [Finset.sum_congr rfl fun e he => by rw [hinner e he]]
  rw [Finset.sum_eq_single e₀]
  · simp [yVal]
  · intro e _ hne
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨he₀, dvd_rfl⟩))

/-- Selberg 二次型对角化主项恒等式：Q(λ) = 1 / G -/
private lemma selberg_quad_eq {p₀ D : ℕ} (hp₀ : 4 ≤ p₀) (hD : 1 ≤ D) :
    (∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
      lamVal p₀ D k₁ * lamVal p₀ D k₂ * hVal (Nat.lcm k₁ k₂)) = (GVal p₀ D)⁻¹ := by
  have h1 :
      (∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
        lamVal p₀ D k₁ * lamVal p₀ D k₂ * hVal (Nat.lcm k₁ k₂)) =
      ∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
        ∑ e ∈ sieveSet p₀ D,
          if e ∣ k₁ ∧ e ∣ k₂ then gVal e * (lamVal p₀ D k₁ * hVal k₁) * (lamVal p₀ D k₂ * hVal k₂)
          else 0 := by
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
    have hg1 : Good p₀ k₁ := (Finset.mem_filter.mp hk₁).2
    have hg2 : Good p₀ k₂ := (Finset.mem_filter.mp hk₂).2
    have hk1_le : k₁ ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).2
    rw [hVal_lcm_eq hg1 hg2, fVal_eq_sum_gVal (good_gcd hg1)]
    have hdiv_eq :
        (Nat.gcd k₁ k₂).divisors = (sieveSet p₀ D).filter (fun e => e ∣ k₁ ∧ e ∣ k₂) := by
      ext e
      simp only [Nat.mem_divisors, Finset.mem_filter, sieveSet, Finset.mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨he1, he2⟩, _⟩
        have he_good := good_of_dvd hg1 he1
        have he_le : e ≤ k₁ := Nat.le_of_dvd (good_pos hg1) he1
        exact ⟨⟨⟨good_pos he_good, le_trans he_le hk1_le⟩, he_good⟩, he1, he2⟩
      · rintro ⟨_, he1, he2⟩
        exact ⟨⟨he1, he2⟩, good_ne_zero (good_gcd hg1)⟩
    rw [hdiv_eq, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · ring
    · ring
  rw [h1]
  have h2 :
      (∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
        ∑ e ∈ sieveSet p₀ D,
          if e ∣ k₁ ∧ e ∣ k₂ then gVal e * (lamVal p₀ D k₁ * hVal k₁) * (lamVal p₀ D k₂ * hVal k₂)
          else 0) =
      ∑ e ∈ sieveSet p₀ D, gVal e * (yVal p₀ D e) ^ 2 := by
    have hswap1 :
        (∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
          ∑ e ∈ sieveSet p₀ D,
            if e ∣ k₁ ∧ e ∣ k₂ then gVal e * (lamVal p₀ D k₁ * hVal k₁) * (lamVal p₀ D k₂ * hVal k₂)
            else 0) =
        ∑ e ∈ sieveSet p₀ D, ∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
          if e ∣ k₁ ∧ e ∣ k₂ then gVal e * (lamVal p₀ D k₁ * hVal k₁) * (lamVal p₀ D k₂ * hVal k₂)
          else 0 := by
      have hA :
          (∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D, ∑ e ∈ sieveSet p₀ D,
            if e ∣ k₁ ∧ e ∣ k₂ then gVal e * (lamVal p₀ D k₁ * hVal k₁) * (lamVal p₀ D k₂ * hVal k₂)
            else 0) =
          ∑ k₁ ∈ sieveSet p₀ D, ∑ e ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
            if e ∣ k₁ ∧ e ∣ k₂ then gVal e * (lamVal p₀ D k₁ * hVal k₁) * (lamVal p₀ D k₂ * hVal k₂)
            else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hA, Finset.sum_comm]
    rw [hswap1]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← sum_lamVal_mul_hVal hp₀ he, sq, Finset.sum_mul, Finset.mul_sum]
    have hinner_eq :
        (∑ k₁ ∈ (sieveSet p₀ D).filter (fun k => e ∣ k),
          gVal e * (lamVal p₀ D k₁ * hVal k₁ *
            ∑ k₂ ∈ (sieveSet p₀ D).filter (fun k => e ∣ k), lamVal p₀ D k₂ * hVal k₂)) =
        ∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
          if e ∣ k₁ ∧ e ∣ k₂ then gVal e * (lamVal p₀ D k₁ * hVal k₁) * (lamVal p₀ D k₂ * hVal k₂)
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      by_cases hk1 : e ∣ k₁
      · rw [if_pos hk1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases hk2 : e ∣ k₂
        · simp [hk1, hk2]; ring
        · simp [hk1, hk2]
      · rw [if_neg hk1]
        symm
        exact Finset.sum_eq_zero fun k₂ _ => by simp [hk1]
    exact hinner_eq.symm
  rw [h2]
  have hGne : GVal p₀ D ≠ 0 := ne_of_gt (GVal_pos hp₀ hD)
  have h3 :
      ∑ e ∈ sieveSet p₀ D, gVal e * (yVal p₀ D e) ^ 2 =
        (∑ e ∈ sieveSet p₀ D, (gVal e)⁻¹) / (GVal p₀ D) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e he => ?_
    have hge : gVal e ≠ 0 := ne_of_gt (gVal_pos hp₀ (Finset.mem_filter.mp he).2)
    have hmu2 : (muVal e) ^ 2 = 1 := by
      unfold muVal
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    unfold yVal
    rw [div_pow, hmu2]
    field_simp
  rw [h3]
  change GVal p₀ D / (GVal p₀ D) ^ 2 = (GVal p₀ D)⁻¹
  field_simp

private lemma lamVal_one {p₀ D : ℕ} (hp₀ : 4 ≤ p₀) (hD : 1 ≤ D) :
    lamVal p₀ D 1 = 1 := by
  unfold lamVal
  have hGne : GVal p₀ D ≠ 0 := ne_of_gt (GVal_pos hp₀ hD)
  have hfilt : (sieveSet p₀ D).filter (fun e => 1 ∣ e) = sieveSet p₀ D := by
    ext e; simp
  rw [hfilt]
  change (muVal 1 / (GVal p₀ D * hVal 1)) * GVal p₀ D = 1
  simp only [muVal, hVal, Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one, div_one]
  field_simp

/-- Selberg 权重经典有界性：对所有 k ∈ sieveSet p₀ D，|λ(k)| ≤ 1 -/
private lemma abs_lamVal_le_one {p₀ D k : ℕ} (hp₀ : 4 ≤ p₀) (hD : 1 ≤ D)
    (hk : k ∈ sieveSet p₀ D) : |lamVal p₀ D k| ≤ 1 := by
  have hk_good : Good p₀ k := (Finset.mem_filter.mp hk).2
  have hGpos : 0 < GVal p₀ D := GVal_pos hp₀ hD
  have hhpos : 0 < hVal k := hVal_pos hk_good
  have hgpos : 0 < gVal k := gVal_pos hp₀ hk_good
  let Rset : Finset ℕ := (sieveSet p₀ D).filter (fun r => Nat.Coprime r k ∧ k * r ≤ D)
  have hsum_eq :
      (∑ e ∈ (sieveSet p₀ D).filter (fun e => k ∣ e), (gVal e)⁻¹) =
        (gVal k)⁻¹ * ∑ r ∈ Rset, (gVal r)⁻¹ := by
    have hbij :
        (sieveSet p₀ D).filter (fun e => k ∣ e) = Rset.image (fun r => k * r) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, sieveSet, Finset.mem_Icc, Rset]
      constructor
      · rintro ⟨⟨⟨_, heD⟩, he_good⟩, hke⟩
        let r := e / k
        have hmul : k * r = e := Nat.mul_div_cancel' hke
        have hcop : Nat.Coprime r k := (coprime_div_of_squarefree he_good.1 hke).symm
        have hr_good : Good p₀ r := good_of_dvd he_good (by rw [← hmul]; exact dvd_mul_left r k)
        have hr_le : r ≤ D := le_trans (Nat.div_le_self e k) heD
        exact ⟨r, ⟨⟨⟨good_pos hr_good, hr_le⟩, hr_good⟩, hcop, by rwa [hmul]⟩, hmul⟩
      · rintro ⟨r, ⟨⟨⟨_, _⟩, hr_good⟩, hcop, hkrD⟩, rfl⟩
        have hkr_good : Good p₀ (k * r) := by
          have hsq : Squarefree (k * r) := (Nat.squarefree_mul hcop.symm).mpr ⟨hk_good.1, hr_good.1⟩
          refine ⟨hsq, fun q hq => ?_⟩
          rw [Nat.primeFactors_mul (good_ne_zero hk_good) (good_ne_zero hr_good)] at hq
          rcases Finset.mem_union.mp hq with hqk | hqr
          · exact hk_good.2 q hqk
          · exact hr_good.2 q hqr
        exact ⟨⟨⟨Nat.mul_pos (good_pos hk_good) (good_pos hr_good), hkrD⟩, hkr_good⟩,
          dvd_mul_right k r⟩
    rw [hbij, Finset.sum_image (fun r₁ _ r₂ _ heq => Nat.eq_of_mul_eq_mul_left (good_pos hk_good) heq),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_good : Good p₀ r := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    have hcop : Nat.Coprime k r := (Finset.mem_filter.mp hr).2.1.symm
    rw [gVal_mul_of_coprime (good_ne_zero hk_good) (good_ne_zero hr_good) hcop, mul_inv]
  have hfg : (hVal k * gVal k)⁻¹ = ∑ t ∈ k.divisors, (gVal t)⁻¹ := by
    have hfh : (hVal k)⁻¹ = fVal k := by
      unfold hVal fVal
      rw [inv_div]
    rw [mul_inv, hfh, fVal_eq_sum_gVal hk_good, Finset.sum_mul]
    have hbij_div : k.divisors.image (fun s => k / s) = k.divisors := by
      ext t
      simp only [Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨s, ⟨hsk, hk0⟩, rfl⟩
        exact ⟨Nat.div_dvd_of_dvd hsk, hk0⟩
      · rintro ⟨htk, hk0⟩
        refine ⟨k / t, ⟨Nat.div_dvd_of_dvd htk, hk0⟩, ?_⟩
        exact Nat.div_div_self htk hk0
    have hinj_div : Set.InjOn (fun s => k / s) (k.divisors : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      have h1 : s₁ ∣ k := (Nat.mem_divisors.mp hs₁).1
      have h2 : s₂ ∣ k := (Nat.mem_divisors.mp hs₂).1
      have hm1 : k / s₁ * s₁ = k := Nat.div_mul_cancel h1
      have hm2 : k / s₂ * s₂ = k := Nat.div_mul_cancel h2
      rw [heq] at hm1
      have hdpos : 0 < k / s₂ := Nat.div_pos (Nat.le_of_dvd (good_pos hk_good) h2)
        (Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at h2; exact good_ne_zero hk_good h2)
      exact Nat.eq_of_mul_eq_mul_left hdpos (hm1.trans hm2.symm)
    conv_rhs => rw [← hbij_div, Finset.sum_image hinj_div]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsk : s ∣ k := (Nat.mem_divisors.mp hs).1
    have hs_good : Good p₀ s := good_of_dvd hk_good hsk
    have hks_good : Good p₀ (k / s) := good_of_dvd hk_good (Nat.div_dvd_of_dvd hsk)
    have hcop : Nat.Coprime s (k / s) := coprime_div_of_squarefree hk_good.1 hsk
    have hmul : s * (k / s) = k := Nat.mul_div_cancel' hsk
    have hgmul : gVal k = gVal s * gVal (k / s) := by
      conv_lhs => rw [← hmul]
      exact gVal_mul_of_coprime (good_ne_zero hs_good) (good_ne_zero hks_good) hcop
    have hgs : gVal s ≠ 0 := ne_of_gt (gVal_pos hp₀ hs_good)
    have hgks : gVal (k / s) ≠ 0 := ne_of_gt (gVal_pos hp₀ hks_good)
    rw [hgmul]
    field_simp
  have hprod_le_G : (hVal k * gVal k)⁻¹ * (∑ r ∈ Rset, (gVal r)⁻¹) ≤ GVal p₀ D := by
    rw [hfg, Finset.sum_mul]
    have hprod_eq :
        (∑ t ∈ k.divisors, (gVal t)⁻¹ * ∑ r ∈ Rset, (gVal r)⁻¹) =
          ∑ p ∈ k.divisors ×ˢ Rset, (gVal (p.1 * p.2))⁻¹ := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have htk : t ∣ k := (Nat.mem_divisors.mp ht).1
      have ht_good : Good p₀ t := good_of_dvd hk_good htk
      have hr_good : Good p₀ r := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have hcop_rk : Nat.Coprime r k := (Finset.mem_filter.mp hr).2.1
      have hcop_tr : Nat.Coprime t r := (hcop_rk.coprime_dvd_right htk).symm
      rw [gVal_mul_of_coprime (good_ne_zero ht_good) (good_ne_zero hr_good) hcop_tr, mul_inv]
    rw [hprod_eq]
    have hinj_tr : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((k.divisors ×ˢ Rset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨t₁, r₁⟩ h₁ ⟨t₂, r₂⟩ h₂ heq
      dsimp only at heq
      have ht1 : t₁ ∣ k := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).1).1
      have ht2 : t₂ ∣ k := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).1).1
      have hr1 : Nat.Coprime r₁ k := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).2.1
      have hr2 : Nat.Coprime r₂ k := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).2.1
      have hg1 : Nat.gcd (t₁ * r₁) k = t₁ := by
        rw [hr1.gcd_mul_right_cancel t₁, Nat.gcd_eq_left ht1]
      have hg2 : Nat.gcd (t₂ * r₂) k = t₂ := by
        rw [hr2.gcd_mul_right_cancel t₂, Nat.gcd_eq_left ht2]
      have ht_eq : t₁ = t₂ := by rw [← hg1, ← hg2, heq]
      subst ht_eq
      have htpos : 0 < t₁ := good_pos (good_of_dvd hk_good ht1)
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left htpos heq)
    have hsub : (k.divisors ×ˢ Rset).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ sieveSet p₀ D := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨t, r⟩, htr, rfl⟩
      have htk : t ∣ k := (Nat.mem_divisors.mp (Finset.mem_product.mp htr).1).1
      have ht_good : Good p₀ t := good_of_dvd hk_good htk
      have hr_mem := Finset.mem_filter.mp (Finset.mem_product.mp htr).2
      have hr_good : Good p₀ r := (Finset.mem_filter.mp hr_mem.1).2
      have hcop_rk : Nat.Coprime r k := hr_mem.2.1
      have hkrD : k * r ≤ D := hr_mem.2.2
      have hcop_tr : Nat.Coprime t r := (hcop_rk.coprime_dvd_right htk).symm
      have htr_good : Good p₀ (t * r) := by
        refine ⟨(Nat.squarefree_mul hcop_tr).mpr ⟨ht_good.1, hr_good.1⟩, fun q hq => ?_⟩
        rw [Nat.primeFactors_mul (good_ne_zero ht_good) (good_ne_zero hr_good)] at hq
        rcases Finset.mem_union.mp hq with hqt | hqr
        · exact ht_good.2 q hqt
        · exact hr_good.2 q hqr
      have ht_le : t ≤ k := Nat.le_of_dvd (good_pos hk_good) htk
      have htr_le : t * r ≤ D := le_trans (Nat.mul_le_mul_right r ht_le) hkrD
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (good_pos ht_good) (good_pos hr_good), htr_le⟩, htr_good⟩
    calc
      ∑ p ∈ k.divisors ×ˢ Rset, (gVal (p.1 * p.2))⁻¹
          = ∑ u ∈ (k.divisors ×ˢ Rset).image (fun p : ℕ × ℕ => p.1 * p.2), (gVal u)⁻¹ :=
        (Finset.sum_image (f := fun u => (gVal u)⁻¹) hinj_tr).symm
      _ ≤ ∑ u ∈ sieveSet p₀ D, (gVal u)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ => ?_
        exact inv_nonneg.mpr (le_of_lt (gVal_pos hp₀ (Finset.mem_filter.mp hu).2))
      _ = GVal p₀ D := rfl
  have habs_mu : |muVal k| = 1 := by
    unfold muVal
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have hsum_nonneg : 0 ≤ ∑ r ∈ Rset, (gVal r)⁻¹ :=
    Finset.sum_nonneg fun r hr =>
      inv_nonneg.mpr (le_of_lt (gVal_pos hp₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2))
  unfold lamVal
  rw [hsum_eq, abs_mul, abs_div, habs_mu, abs_mul, abs_of_pos hGpos, abs_of_pos hhpos,
    abs_mul, abs_of_pos (inv_pos.mpr hgpos), abs_of_nonneg hsum_nonneg]
  have hrw :
      1 / (GVal p₀ D * hVal k) * ((gVal k)⁻¹ * ∑ r ∈ Rset, (gVal r)⁻¹) =
        ((hVal k * gVal k)⁻¹ * ∑ r ∈ Rset, (gVal r)⁻¹) / GVal p₀ D := by
    have h1 : GVal p₀ D ≠ 0 := ne_of_gt hGpos
    have h2 : hVal k ≠ 0 := ne_of_gt hhpos
    have h3 : gVal k ≠ 0 := ne_of_gt hgpos
    field_simp
  rw [hrw]
  exact (div_le_one hGpos).mpr hprod_le_G

/-- 筛数素因子个数指数上界：对所有 Good (d + 16) k，4 ^ ω(k) ≤ k -/
private lemma four_pow_omega_le {d k : ℕ} (hk : Good (d + 16) k) :
    (4 : ℚ) ^ k.primeFactors.card ≤ (k : ℚ) := by
  have hkprod : (k : ℚ) = ∏ q ∈ k.primeFactors, (q : ℚ) := by
    have h := prod_primeFactors_eq_of_squarefree hk.1
    conv_lhs => rw [← h]
    rw [Nat.cast_prod]
  rw [hkprod]
  have h4 : (4 : ℚ) ^ k.primeFactors.card = ∏ _q ∈ k.primeFactors, (4 : ℚ) := by simp
  rw [h4]
  refine Finset.prod_le_prod (fun _ _ => by norm_num) fun q hq => ?_
  have hlt : 4 ≤ q := by have := hk.2 q hq; omega
  exact_mod_cast hlt

/-- Selberg 筛法总上界：对任意固定 d > 0 与 D ≥ 1，四元组素数个数 ≤ (D+1) + N/G + D^4 -/
private lemma selberg_prime_quad_upper {d N D : ℕ} (hd : 0 < d) (hD : 1 ≤ D) :
    (((Finset.range N).filter fun p =>
      p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d).Prime ∧ (p + 4 + d).Prime).card : ℚ) ≤
      (D + 1 : ℚ) + (N : ℚ) / GVal (d + 16) D + (D : ℚ) ^ 4 := by
  let p₀ := d + 16
  have hp₀ : 4 ≤ p₀ := by dsimp [p₀]; omega
  let Pset := (Finset.range N).filter fun p =>
    p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d).Prime ∧ (p + 4 + d).Prime
  let Psmall := Pset.filter (fun p => p ≤ D)
  let Plarge := Pset.filter (fun p => D < p)
  have hPsplit : Pset.card ≤ Psmall.card + Plarge.card := by
    have hsub : Pset ⊆ Psmall ∪ Plarge := by
      intro p hp
      by_cases hle : p ≤ D
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hsmall : Psmall.card ≤ D + 1 := by
    have hsub : Psmall ⊆ Finset.range (D + 1) := by
      intro p hp
      have := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  -- 对 p ∈ Plarge，所有 > 1 的 k ∈ sieveSet p₀ D 均不整除 F d p，故内层平方和为 1
  have hlarge_one : ∀ p ∈ Plarge,
      (∑ k ∈ (sieveSet p₀ D).filter (fun k => k ∣ F d p), lamVal p₀ D k) ^ 2 = 1 := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_big : D < p := hp_mem.2
    have hpf := (Finset.mem_filter.mp hp_mem.1).2
    have hfilt : (sieveSet p₀ D).filter (fun k => k ∣ F d p) = {1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton, sieveSet, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hk1, hkD⟩, hk_good⟩, hkdvd⟩
        by_contra hne1
        obtain ⟨q, hqP, hqk⟩ := Nat.exists_prime_and_dvd hne1
        have hqle : q ≤ D := le_trans (Nat.le_of_dvd (by omega) hqk) hkD
        have hqdvd : q ∣ F d p := dvd_trans hqk hkdvd
        unfold F at hqdvd
        have hcases : q ∣ p ∨ q ∣ (p + 2) ∨ q ∣ (p + 2 + d) ∨ q ∣ (p + 4 + d) := by
          rcases hqP.dvd_mul.mp hqdvd with h1 | h4
          · rcases hqP.dvd_mul.mp h1 with h2 | h3
            · rcases hqP.dvd_mul.mp h2 with h0 | h0'
              · exact Or.inl h0
              · exact Or.inr (Or.inl h0')
            · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))
        rcases hcases with h0 | h1 | h2 | h3
        · have := (Nat.prime_dvd_prime_iff_eq hqP hpf.1).mp h0; omega
        · have := (Nat.prime_dvd_prime_iff_eq hqP hpf.2.1).mp h1; omega
        · have := (Nat.prime_dvd_prime_iff_eq hqP hpf.2.2.1).mp h2; omega
        · have := (Nat.prime_dvd_prime_iff_eq hqP hpf.2.2.2).mp h3; omega
      · rintro rfl
        exact ⟨⟨⟨le_rfl, hD⟩, good_one p₀⟩, one_dvd _⟩
    rw [hfilt, Finset.sum_singleton, lamVal_one hp₀ hD, one_pow]
  have hlarge_le :
      (Plarge.card : ℚ) ≤
        ∑ n ∈ Finset.range N,
          (∑ k ∈ (sieveSet p₀ D).filter (fun k => k ∣ F d n), lamVal p₀ D k) ^ 2 := by
    have hsub : Plarge ⊆ Finset.range N := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    calc
      (Plarge.card : ℚ) = ∑ _p ∈ Plarge, (1 : ℚ) := by simp
      _ = ∑ p ∈ Plarge,
            (∑ k ∈ (sieveSet p₀ D).filter (fun k => k ∣ F d p), lamVal p₀ D k) ^ 2 :=
        Finset.sum_congr rfl fun p hp => (hlarge_one p hp).symm
      _ ≤ ∑ n ∈ Finset.range N,
            (∑ k ∈ (sieveSet p₀ D).filter (fun k => k ∣ F d n), lamVal p₀ D k) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  -- 展开平方并交换求和顺序
  have hexpand :
      (∑ n ∈ Finset.range N,
        (∑ k ∈ (sieveSet p₀ D).filter (fun k => k ∣ F d n), lamVal p₀ D k) ^ 2) =
      ∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
        lamVal p₀ D k₁ * lamVal p₀ D k₂ *
          (((Finset.range N).filter fun n => Nat.lcm k₁ k₂ ∣ F d n).card : ℚ) := by
    have h1 :
        (∑ n ∈ Finset.range N,
          (∑ k ∈ (sieveSet p₀ D).filter (fun k => k ∣ F d n), lamVal p₀ D k) ^ 2) =
        ∑ n ∈ Finset.range N, ∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
          if Nat.lcm k₁ k₂ ∣ F d n then lamVal p₀ D k₁ * lamVal p₀ D k₂ else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sq, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      by_cases h1 : k₁ ∣ F d n
      · rw [if_pos h1, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        by_cases h2 : k₂ ∣ F d n
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun hlcm => h2 (dvd_trans (Nat.dvd_lcm_right k₁ k₂) hlcm))]
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun k₂ _ => ?_
        rw [if_neg (fun hlcm => h1 (dvd_trans (Nat.dvd_lcm_left k₁ k₂) hlcm))]
    rw [h1]
    calc
      _ = ∑ k₁ ∈ sieveSet p₀ D, ∑ n ∈ Finset.range N, ∑ k₂ ∈ sieveSet p₀ D,
            if Nat.lcm k₁ k₂ ∣ F d n then lamVal p₀ D k₁ * lamVal p₀ D k₂ else 0 := Finset.sum_comm
      _ = ∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D, ∑ n ∈ Finset.range N,
            if Nat.lcm k₁ k₂ ∣ F d n then lamVal p₀ D k₁ * lamVal p₀ D k₂ else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- 用主项 + 误差项放缩
  have hmain_err :
      (∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
        lamVal p₀ D k₁ * lamVal p₀ D k₂ *
          (((Finset.range N).filter fun n => Nat.lcm k₁ k₂ ∣ F d n).card : ℚ)) ≤
      (N : ℚ) / GVal p₀ D + (D : ℚ) ^ 4 := by
    have hsplit :
        (∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
          lamVal p₀ D k₁ * lamVal p₀ D k₂ *
            (((Finset.range N).filter fun n => Nat.lcm k₁ k₂ ∣ F d n).card : ℚ)) =
        (N : ℚ) * (∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
          lamVal p₀ D k₁ * lamVal p₀ D k₂ * hVal (Nat.lcm k₁ k₂)) +
        ∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
          lamVal p₀ D k₁ * lamVal p₀ D k₂ *
            ((((Finset.range N).filter fun n => Nat.lcm k₁ k₂ ∣ F d n).card : ℚ) -
              (N : ℚ) * hVal (Nat.lcm k₁ k₂)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      ring
    rw [hsplit, selberg_quad_eq hp₀ hD, ← div_eq_mul_inv]
    have herr_final :
        (∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
          lamVal p₀ D k₁ * lamVal p₀ D k₂ *
            ((((Finset.range N).filter fun n => Nat.lcm k₁ k₂ ∣ F d n).card : ℚ) -
              (N : ℚ) * hVal (Nat.lcm k₁ k₂))) ≤ (D : ℚ) ^ 4 := by
      have herr_term :
          (∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D,
            lamVal p₀ D k₁ * lamVal p₀ D k₂ *
              ((((Finset.range N).filter fun n => Nat.lcm k₁ k₂ ∣ F d n).card : ℚ) -
                (N : ℚ) * hVal (Nat.lcm k₁ k₂))) ≤
          ∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D, ((D : ℚ) * (D : ℚ)) := by
        refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => ?_
        have hg1 : Good p₀ k₁ := (Finset.mem_filter.mp hk₁).2
        have hg2 : Good p₀ k₂ := (Finset.mem_filter.mp hk₂).2
        have hlcm_good : Good p₀ (Nat.lcm k₁ k₂) := good_lcm hg1 hg2
        have hlam1 : |lamVal p₀ D k₁| ≤ 1 := abs_lamVal_le_one hp₀ hD hk₁
        have hlam2 : |lamVal p₀ D k₂| ≤ 1 := abs_lamVal_le_one hp₀ hD hk₂
        have herr := count_div_error (N := N) hd hlcm_good
        have hpf_sub : (Nat.lcm k₁ k₂).primeFactors ⊆ k₁.primeFactors ∪ k₂.primeFactors := by
          intro q hq
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hqdvd := Nat.dvd_of_mem_primeFactors hq
          have hpos : 0 < (Nat.lcm k₁ k₂).factorization q :=
            (hqp.dvd_iff_one_le_factorization (good_ne_zero hlcm_good)).mp hqdvd
          rw [Nat.factorization_lcm (good_ne_zero hg1) (good_ne_zero hg2)] at hpos
          rcases lt_max_iff.mp hpos with h1 | h2
          · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
              ⟨hqp, (hqp.dvd_iff_one_le_factorization (good_ne_zero hg1)).mpr h1, good_ne_zero hg1⟩)
          · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
              ⟨hqp, (hqp.dvd_iff_one_le_factorization (good_ne_zero hg2)).mpr h2, good_ne_zero hg2⟩)
        have hcard_le : (Nat.lcm k₁ k₂).primeFactors.card ≤ k₁.primeFactors.card + k₂.primeFactors.card :=
          le_trans (Finset.card_le_card hpf_sub) (Finset.card_union_le _ _)
        have h4_le :
            (4 : ℚ) ^ (Nat.lcm k₁ k₂).primeFactors.card ≤ (D : ℚ) * (D : ℚ) := by
          calc
            (4 : ℚ) ^ (Nat.lcm k₁ k₂).primeFactors.card
                ≤ (4 : ℚ) ^ (k₁.primeFactors.card + k₂.primeFactors.card) := by
                  exact pow_le_pow_right₀ (by norm_num) hcard_le
            _ = (4 : ℚ) ^ k₁.primeFactors.card * (4 : ℚ) ^ k₂.primeFactors.card := pow_add _ _ _
            _ ≤ (k₁ : ℚ) * (k₂ : ℚ) :=
              mul_le_mul (four_pow_omega_le hg1) (four_pow_omega_le hg2) (by positivity) (by positivity)
            _ ≤ (D : ℚ) * (D : ℚ) := by
              have hk1D : (k₁ : ℚ) ≤ (D : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).2
              have hk2D : (k₂ : ℚ) ≤ (D : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).2
              exact mul_le_mul hk1D hk2D (by positivity) (by positivity)
        have habs_le :
            |lamVal p₀ D k₁ * lamVal p₀ D k₂ *
              ((((Finset.range N).filter fun n => Nat.lcm k₁ k₂ ∣ F d n).card : ℚ) -
                (N : ℚ) * hVal (Nat.lcm k₁ k₂))| ≤ (D : ℚ) * (D : ℚ) := by
          rw [abs_mul, abs_mul]
          have h12 : |lamVal p₀ D k₁| * |lamVal p₀ D k₂| ≤ 1 := by
            calc
              |lamVal p₀ D k₁| * |lamVal p₀ D k₂| ≤ 1 * 1 :=
                mul_le_mul hlam1 hlam2 (abs_nonneg _) (by norm_num)
              _ = 1 := one_mul 1
          have h3 : |(((Finset.range N).filter fun n => Nat.lcm k₁ k₂ ∣ F d n).card : ℚ) -
              (N : ℚ) * hVal (Nat.lcm k₁ k₂)| ≤ (D : ℚ) * (D : ℚ) :=
            le_trans herr h4_le
          calc
            |lamVal p₀ D k₁| * |lamVal p₀ D k₂| *
                |(((Finset.range N).filter fun n => Nat.lcm k₁ k₂ ∣ F d n).card : ℚ) -
                  (N : ℚ) * hVal (Nat.lcm k₁ k₂)|
                ≤ 1 * ((D : ℚ) * (D : ℚ)) :=
                  mul_le_mul h12 h3 (abs_nonneg _) (by norm_num)
            _ = (D : ℚ) * (D : ℚ) := one_mul _
        exact le_trans (le_abs_self _) habs_le
      have hcard_sieve : ((sieveSet p₀ D).card : ℚ) ≤ (D : ℚ) := by
        have hle : (sieveSet p₀ D).card ≤ D := by
          calc
            (sieveSet p₀ D).card ≤ (Finset.Icc 1 D).card := Finset.card_filter_le _ _
            _ = D := by simp
        exact_mod_cast hle
      calc
        _ ≤ ∑ k₁ ∈ sieveSet p₀ D, ∑ k₂ ∈ sieveSet p₀ D, ((D : ℚ) * (D : ℚ)) := herr_term
        _ = ((sieveSet p₀ D).card : ℚ) * ((sieveSet p₀ D).card : ℚ) * ((D : ℚ) * (D : ℚ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (D : ℚ) * (D : ℚ) * ((D : ℚ) * (D : ℚ)) := by
          have hsq : ((sieveSet p₀ D).card : ℚ) * ((sieveSet p₀ D).card : ℚ) ≤ (D : ℚ) * (D : ℚ) :=
            mul_le_mul hcard_sieve hcard_sieve (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (D : ℚ) ^ 4 := by ring
    linarith
  have hPsplit_q : (Pset.card : ℚ) ≤ (Psmall.card : ℚ) + (Plarge.card : ℚ) := by exact_mod_cast hPsplit
  have hsmall_q : (Psmall.card : ℚ) ≤ (D + 1 : ℚ) := by exact_mod_cast hsmall
  linarith [hlarge_le, hexpand, hmain_err]

/-! ### 四、分母 G 的四次调和下界估计（纯有限求和） -/

/-- 有限几何级数上界：对整数 q ≥ 5，∑_{k=0}^L q^{-k} ≤ q / (q - 1) -/
private lemma geom_sum_le {q L : ℕ} (hq : 5 ≤ q) :
    (∑ k ∈ Finset.range (L + 1), ((q : ℚ) ^ k)⁻¹) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
  have hq1 : (1 : ℚ) < (q : ℚ) := by exact_mod_cast (show 1 < q by omega)
  have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
  have hqinv_lt : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hdiff_pos : (0 : ℚ) < 1 - (q : ℚ)⁻¹ := by linarith
  have hsum :
      (∑ k ∈ Finset.range (L + 1), ((q : ℚ) ^ k)⁻¹) * (1 - (q : ℚ)⁻¹) =
        1 - ((q : ℚ)⁻¹) ^ (L + 1) := by
    have hrw :
        (∑ k ∈ Finset.range (L + 1), ((q : ℚ) ^ k)⁻¹) =
          ∑ k ∈ Finset.range (L + 1), ((q : ℚ)⁻¹) ^ k :=
      Finset.sum_congr rfl fun k _ => (inv_pow (q : ℚ) k).symm
    rw [hrw]
    have hmul := geom_sum_mul ((q : ℚ)⁻¹) (L + 1)
    linarith
  have hle1 : (∑ k ∈ Finset.range (L + 1), ((q : ℚ) ^ k)⁻¹) * (1 - (q : ℚ)⁻¹) ≤ 1 := by
    rw [hsum]
    have hnn : (0 : ℚ) ≤ ((q : ℚ)⁻¹) ^ (L + 1) := by positivity
    linarith
  have hdiv : (∑ k ∈ Finset.range (L + 1), ((q : ℚ) ^ k)⁻¹) ≤ 1 / (1 - (q : ℚ)⁻¹) :=
    (le_div_iff₀ hdiff_pos).mpr hle1
  have heq : 1 / (1 - (q : ℚ)⁻¹) = (q : ℚ) / ((q : ℚ) - 1) := by
    have hne1 : (q : ℚ) ≠ 0 := ne_of_gt hqpos
    have hne2 : (q : ℚ) - 1 ≠ 0 := by linarith
    field_simp
  rwa [heq] at hdiv

/-- 单素数局部分解不等式：对 q ≥ 5，((q/(q-1))^4 - 1) ≤ 4 / (q - 4) -/
private lemma local_factor_ineq {q : ℕ} (hq : 5 ≤ q) :
    ((q : ℚ) / ((q : ℚ) - 1)) ^ 4 - 1 ≤ 4 / ((q : ℚ) - 4) := by
  have hq5 : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have h1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have h4 : (0 : ℚ) < (q : ℚ) - 4 := by linarith
  rw [div_pow, div_sub_one (ne_of_gt (pow_pos h1 4)), div_le_div_iff₀ (pow_pos h1 4) h4]
  have hdiff :
      4 * ((q : ℚ) - 1) ^ 4 - ((q : ℚ) ^ 4 - ((q : ℚ) - 1) ^ 4) * ((q : ℚ) - 4) =
        (q : ℚ) * (6 * (q : ℚ) ^ 2 - 4 * (q : ℚ) + 1) := by ring
  have hpos : 0 ≤ (q : ℚ) * (6 * (q : ℚ) ^ 2 - 4 * (q : ℚ) + 1) := by nlinarith
  linarith

/-- 四次方求和展开为四重笛卡尔积求和 -/
private lemma sum_pow_four {α : Type*} (S : Finset α) (f : α → ℚ) :
    (∑ a ∈ S, f a) ^ 4 =
      ∑ t ∈ S ×ˢ S ×ˢ S ×ˢ S, f t.1 * f t.2.1 * f t.2.2.1 * f t.2.2.2 := by
  have h2 : (∑ a ∈ S, f a) * (∑ b ∈ S, f b) = ∑ p ∈ S ×ˢ S, f p.1 * f p.2 := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
  have h3 : (∑ a ∈ S, f a) * (∑ p ∈ S ×ˢ S, f p.1 * f p.2) =
      ∑ p ∈ S ×ˢ S ×ˢ S, f p.1 * (f p.2.1 * f p.2.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
  have h4 : (∑ a ∈ S, f a) * (∑ p ∈ S ×ˢ S ×ˢ S, f p.1 * (f p.2.1 * f p.2.2)) =
      ∑ t ∈ S ×ˢ S ×ˢ S ×ˢ S, f t.1 * (f t.2.1 * (f t.2.2.1 * f t.2.2.2)) := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
  calc
    (∑ a ∈ S, f a) ^ 4
        = (∑ a ∈ S, f a) * ((∑ a ∈ S, f a) * ((∑ a ∈ S, f a) * (∑ a ∈ S, f a))) := by ring
    _ = ∑ t ∈ S ×ˢ S ×ˢ S ×ˢ S, f t.1 * (f t.2.1 * (f t.2.2.1 * f t.2.2.2)) := by
      rw [h2, h3, h4]
    _ = ∑ t ∈ S ×ˢ S ×ˢ S ×ˢ S, f t.1 * f t.2.1 * f t.2.2.1 * f t.2.2.2 := by
      refine Finset.sum_congr rfl fun t _ => by ring

/-- 单素数 4-元非零指数求和不超过 4 / (q - 4) -/
private lemma local_quad_exp_sum_le {q L : ℕ} (hq : 5 ≤ q) :
    (∑ v ∈ (Finset.range (L + 1) ×ˢ Finset.range (L + 1) ×ˢ
        Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter
        (fun v => 1 ≤ v.1 + v.2.1 + v.2.2.1 + v.2.2.2),
      ((q : ℚ) ^ (v.1 + v.2.1 + v.2.2.1 + v.2.2.2))⁻¹) ≤ 4 / ((q : ℚ) - 4) := by
  let R := Finset.range (L + 1)
  let Full := R ×ˢ R ×ˢ R ×ˢ R
  let Nonzero := Full.filter (fun v => 1 ≤ v.1 + v.2.1 + v.2.2.1 + v.2.2.2)
  have hfull_eq :
      ∑ v ∈ Full, ((q : ℚ) ^ (v.1 + v.2.1 + v.2.2.1 + v.2.2.2))⁻¹ =
        (∑ k ∈ R, ((q : ℚ) ^ k)⁻¹) ^ 4 := by
    rw [sum_pow_four]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [pow_add, mul_inv]
  have h0_mem : (0, 0, 0, 0) ∈ Full := by
    simp [Full, R]
  have h0_not : (0, 0, 0, 0) ∉ Nonzero := by
    simp [Nonzero]
  have hins : insert (0, 0, 0, 0) Nonzero = Full := by
    ext ⟨a, b, c, e⟩
    simp only [Finset.mem_insert, Finset.mem_filter, Nonzero, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨hmem, _⟩)
      · exact h0_mem
      · exact hmem
    · intro hmem
      by_cases hsum : 1 ≤ a + b + c + e
      · exact Or.inr ⟨hmem, hsum⟩
      · left; omega
  have hsum_split :
      (∑ v ∈ Nonzero, ((q : ℚ) ^ (v.1 + v.2.1 + v.2.2.1 + v.2.2.2))⁻¹) =
        (∑ k ∈ R, ((q : ℚ) ^ k)⁻¹) ^ 4 - 1 := by
    have := Finset.sum_insert (f := fun v : ℕ × ℕ × ℕ × ℕ =>
      ((q : ℚ) ^ (v.1 + v.2.1 + v.2.2.1 + v.2.2.2))⁻¹) h0_not
    rw [hins, hfull_eq] at this
    simp only [add_zero, pow_zero, inv_one] at this
    linarith
  rw [hsum_split]
  have hgeom : (∑ k ∈ R, ((q : ℚ) ^ k)⁻¹) ≤ (q : ℚ) / ((q : ℚ) - 1) := geom_sum_le hq
  have hnn : 0 ≤ ∑ k ∈ R, ((q : ℚ) ^ k)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  have hpow4 : (∑ k ∈ R, ((q : ℚ) ^ k)⁻¹) ^ 4 ≤ ((q : ℚ) / ((q : ℚ) - 1)) ^ 4 :=
    pow_le_pow_left₀ hnn hgeom 4
  exact le_trans (sub_le_sub_right hpow4 1) (local_factor_ineq hq)

/-- 四元组乘积的根基 rad(n) = ∏_{q ∈ n.primeFactors} q -/
private noncomputable def rad (n : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors, q

private lemma rad_good {p₀ n : ℕ} (_hn : 0 < n) (hcop : Nat.Coprime n p₀.factorial) :
    Good p₀ (rad n) := by
  have hP : ∀ q ∈ n.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  refine ⟨squarefree_prod_primes hP, fun q hq => ?_⟩
  rw [rad, primeFactors_prod_primes hP] at hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  by_contra hle
  have hqf : q ∣ p₀.factorial := Nat.dvd_factorial hqp.pos (by omega)
  have hqg : q ∣ Nat.gcd n p₀.factorial := Nat.dvd_gcd hqn hqf
  rw [hcop.gcd_eq_one] at hqg
  exact hqp.not_dvd_one hqg

private lemma rad_le {n : ℕ} (hn : 0 < n) : rad n ≤ n := by
  have hdvd : rad n ∣ n := by
    have hself := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
    rw [Finsupp.prod, Nat.support_factorization] at hself
    unfold rad
    conv_rhs => rw [← hself]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    have hge : 1 ≤ n.factorization q :=
      ((Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization (Nat.ne_of_gt hn)).mp
        (Nat.dvd_of_mem_primeFactors hq)
    exact dvd_pow_self q (by omega)
  exact Nat.le_of_dvd hn hdvd

private lemma primeFactors_rad {n : ℕ} : (rad n).primeFactors = n.primeFactors := by
  unfold rad
  exact primeFactors_prod_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)

/-- 核心下界：当 X^4 ≤ D 时，(∑_{1 ≤ a ≤ X, gcd(a, p₀!) = 1} 1/a)^4 ≤ GVal p₀ D -/
private lemma harmonic_fourth_le_GVal {p₀ D X : ℕ} (hp₀ : 5 ≤ p₀) (_hX : 1 ≤ X)
    (hXD : X ^ 4 ≤ D) :
    (∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a p₀.factorial), (a : ℚ)⁻¹) ^ 4 ≤
      GVal p₀ D := by
  let S := (Finset.Icc 1 X).filter (fun a => Nat.Coprime a p₀.factorial)
  let T := S ×ˢ S ×ˢ S ×ˢ S
  let prod4 : ℕ × ℕ × ℕ × ℕ → ℕ := fun t => t.1 * t.2.1 * t.2.2.1 * t.2.2.2
  have hpow4 :
      (∑ a ∈ S, (a : ℚ)⁻¹) ^ 4 = ∑ t ∈ T, (prod4 t : ℚ)⁻¹ := by
    rw [sum_pow_four]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [prod4]
    push_cast
    simp only [mul_inv]
  rw [hpow4]
  have hmaps : ∀ t ∈ T, rad (prod4 t) ∈ sieveSet p₀ D := by
    intro t ht
    have h1 := Finset.mem_filter.mp (Finset.mem_product.mp ht).1
    have h234 := Finset.mem_product.mp (Finset.mem_product.mp ht).2
    have h2 := Finset.mem_filter.mp h234.1
    have h34 := Finset.mem_product.mp h234.2
    have h3 := Finset.mem_filter.mp h34.1
    have h4 := Finset.mem_filter.mp h34.2
    have ha1 := Finset.mem_Icc.mp h1.1
    have ha2 := Finset.mem_Icc.mp h2.1
    have ha3 := Finset.mem_Icc.mp h3.1
    have ha4 := Finset.mem_Icc.mp h4.1
    have hpos : 0 < prod4 t := by
      dsimp [prod4]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hleD : prod4 t ≤ D := by
      calc
        prod4 t = t.1 * t.2.1 * t.2.2.1 * t.2.2.2 := rfl
        _ ≤ X * X * X * X :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha1.2 ha2.2) ha3.2) ha4.2
        _ = X ^ 4 := by ring
        _ ≤ D := hXD
    have hcop : Nat.Coprime (prod4 t) p₀.factorial :=
      ((h1.2.mul_left h2.2).mul_left h3.2).mul_left h4.2
    have hgood := rad_good hpos hcop
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨good_pos hgood, le_trans (rad_le hpos) hleD⟩, hgood⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold GVal
  refine Finset.sum_le_sum fun e he => ?_
  have he_good : Good p₀ e := (Finset.mem_filter.mp he).2
  -- 对固定 e ∈ sieveSet p₀ D，把纤维单射到各素因子上的非零 4-元指数空间
  let EqSet : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (Finset.range (D + 1) ×ˢ Finset.range (D + 1) ×ˢ
      Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
      (fun v => 1 ≤ v.1 + v.2.1 + v.2.2.1 + v.2.2.2)
  let PiBox : Finset (∀ _q : ↥e.primeFactors, ℕ × ℕ × ℕ × ℕ) :=
    Fintype.piFinset (fun _q : ↥e.primeFactors => EqSet)
  let toExp : (ℕ × ℕ × ℕ × ℕ) → (∀ _q : ↥e.primeFactors, ℕ × ℕ × ℕ × ℕ) :=
    fun t q => (t.1.factorization q.val, t.2.1.factorization q.val,
      t.2.2.1.factorization q.val, t.2.2.2.factorization q.val)
  have hfib_maps : ∀ t ∈ T.filter (fun t => rad (prod4 t) = e), toExp t ∈ PiBox := by
    intro t ht
    have htf := Finset.mem_filter.mp ht
    have hrad : rad (prod4 t) = e := htf.2
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp htf.1).1).1
    have h234 := Finset.mem_product.mp (Finset.mem_product.mp htf.1).2
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h234.1).1
    have h34 := Finset.mem_product.mp h234.2
    have h3 := Finset.mem_Icc.mp (Finset.mem_filter.mp h34.1).1
    have h4 := Finset.mem_Icc.mp (Finset.mem_filter.mp h34.2).1
    have hXD1 : X ≤ D := le_trans (Nat.le_self_pow (by omega) X) hXD
    rw [Fintype.mem_piFinset]
    intro q
    simp only [EqSet, toExp, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hfac_le : ∀ a : ℕ, 1 ≤ a → a ≤ X → a.factorization q.val < D + 1 := by
      intro a ha1 haX
      have hqp : q.val.Prime := Nat.prime_of_mem_primeFactors q.property
      have hpow_dvd : q.val ^ a.factorization q.val ∣ a := Nat.ordProj_dvd a q.val
      have hle_pow : a.factorization q.val ≤ q.val ^ a.factorization q.val :=
        le_of_lt (Nat.lt_pow_self hqp.one_lt)
      have hpow_le : q.val ^ a.factorization q.val ≤ a := Nat.le_of_dvd (by omega) hpow_dvd
      omega
    have hq_pf : q.val ∈ (prod4 t).primeFactors := by
      have hpf_eq : e.primeFactors = (prod4 t).primeFactors := by
        rw [← hrad, primeFactors_rad]
      exact hpf_eq ▸ q.property
    have hqp : q.val.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hp4_ne : prod4 t ≠ 0 := by
      dsimp [prod4]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)
    have hsum_pos : 1 ≤ (prod4 t).factorization q.val :=
      (hqp.dvd_iff_one_le_factorization hp4_ne).mp (Nat.dvd_of_mem_primeFactors hq_pf)
    have hsum_eq :
        (prod4 t).factorization q.val =
          t.1.factorization q.val + t.2.1.factorization q.val +
          t.2.2.1.factorization q.val + t.2.2.2.factorization q.val := by
      dsimp [prod4]
      rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega),
        Nat.factorization_mul (mul_ne_zero (by omega) (by omega)) (by omega),
        Nat.factorization_mul (by omega) (by omega)]
      simp
    refine ⟨⟨hfac_le t.1 h1.1 h1.2, hfac_le t.2.1 h2.1 h2.2, hfac_le t.2.2.1 h3.1 h3.2,
      hfac_le t.2.2.2 h4.1 h4.2⟩, by omega⟩
  have hfib_inj : Set.InjOn toExp ((T.filter (fun t => rad (prod4 t) = e) : Finset _) : Set _) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hrec : ∀ t ∈ T.filter (fun t => rad (prod4 t) = e),
        t.1 = ∏ q : ↥e.primeFactors, q.val ^ (toExp t q).1 ∧
        t.2.1 = ∏ q : ↥e.primeFactors, q.val ^ (toExp t q).2.1 ∧
        t.2.2.1 = ∏ q : ↥e.primeFactors, q.val ^ (toExp t q).2.2.1 ∧
        t.2.2.2 = ∏ q : ↥e.primeFactors, q.val ^ (toExp t q).2.2.2 := by
      intro t ht
      have htf := Finset.mem_filter.mp ht
      have hrad : rad (prod4 t) = e := htf.2
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp htf.1).1).1
      have h234 := Finset.mem_product.mp (Finset.mem_product.mp htf.1).2
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h234.1).1
      have h34 := Finset.mem_product.mp h234.2
      have h3 := Finset.mem_Icc.mp (Finset.mem_filter.mp h34.1).1
      have h4 := Finset.mem_Icc.mp (Finset.mem_filter.mp h34.2).1
      have hp4_ne : prod4 t ≠ 0 := by
        dsimp [prod4]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)
      have hpart : ∀ a : ℕ, a ≠ 0 → a ∣ prod4 t →
          a = ∏ q : ↥e.primeFactors, q.val ^ (a.factorization q.val) := by
        intro a ha0 hadvd
        have hsub : a.primeFactors ⊆ e.primeFactors := by
          rw [← hrad, primeFactors_rad]
          exact Nat.primeFactors_mono hadvd hp4_ne
        have hself := Nat.prod_factorization_pow_eq_self ha0
        rw [Finsupp.prod, Nat.support_factorization] at hself
        have hcoe : (∏ q : ↥e.primeFactors, q.val ^ (a.factorization q.val)) =
            ∏ q ∈ e.primeFactors, q ^ (a.factorization q) :=
          Finset.prod_coe_sort e.primeFactors (fun q => q ^ (a.factorization q))
        rw [hcoe]
        conv_lhs => rw [← hself]
        refine Finset.prod_subset hsub fun q _ hqnot => ?_
        have h0 : a.factorization q = 0 := by
          rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
        rw [h0, pow_zero]
      exact ⟨hpart t.1 (by omega) (by dsimp [prod4]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _),
        hpart t.2.1 (by omega) (by dsimp [prod4]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _),
        hpart t.2.2.1 (by omega) (by dsimp [prod4]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
        hpart t.2.2.2 (by omega) (by dsimp [prod4]; exact dvd_mul_left _ _)⟩
    have hr1 := hrec t₁ ht₁
    have hr2 := hrec t₂ ht₂
    have c1 : t₁.1 = t₂.1 := by rw [hr1.1, hr2.1, heq]
    have c2 : t₁.2.1 = t₂.2.1 := by rw [hr1.2.1, hr2.2.1, heq]
    have c3 : t₁.2.2.1 = t₂.2.2.1 := by rw [hr1.2.2.1, hr2.2.2.1, heq]
    have c4 : t₁.2.2.2 = t₂.2.2.2 := by rw [hr1.2.2.2, hr2.2.2.2, heq]
    exact Prod.ext c1 (Prod.ext c2 (Prod.ext c3 c4))
  have hval_eq : ∀ t ∈ T.filter (fun t => rad (prod4 t) = e),
      (prod4 t : ℚ)⁻¹ =
        ∏ q : ↥e.primeFactors,
          ((q.val : ℚ) ^ ((toExp t q).1 + (toExp t q).2.1 + (toExp t q).2.2.1 + (toExp t q).2.2.2))⁻¹ := by
    intro t ht
    have htf := Finset.mem_filter.mp ht
    have hrad : rad (prod4 t) = e := htf.2
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp htf.1).1).1
    have h234 := Finset.mem_product.mp (Finset.mem_product.mp htf.1).2
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h234.1).1
    have h34 := Finset.mem_product.mp h234.2
    have h3 := Finset.mem_Icc.mp (Finset.mem_filter.mp h34.1).1
    have h4 := Finset.mem_Icc.mp (Finset.mem_filter.mp h34.2).1
    have hp4_ne : prod4 t ≠ 0 := by
      dsimp [prod4]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)
    have hself := Nat.prod_factorization_pow_eq_self hp4_ne
    rw [Finsupp.prod, Nat.support_factorization] at hself
    have hpf_eq : (prod4 t).primeFactors = e.primeFactors := by rw [← hrad, primeFactors_rad]
    have hprod_nat :
        prod4 t = ∏ q : ↥e.primeFactors,
          q.val ^ ((toExp t q).1 + (toExp t q).2.1 + (toExp t q).2.2.1 + (toExp t q).2.2.2) := by
      have hcoe :
          (∏ q : ↥e.primeFactors, q.val ^ (prod4 t).factorization q.val) =
            ∏ q ∈ e.primeFactors, q ^ (prod4 t).factorization q :=
        Finset.prod_coe_sort e.primeFactors (fun q => q ^ (prod4 t).factorization q)
      rw [← hself, hpf_eq, ← hcoe]
      refine Finset.prod_congr rfl fun q _ => ?_
      congr 1
      dsimp [prod4, toExp]
      rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega),
        Nat.factorization_mul (mul_ne_zero (by omega) (by omega)) (by omega),
        Nat.factorization_mul (by omega) (by omega)]
      simp
    rw [hprod_nat, Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    push_cast; rfl
  let weight : (∀ _q : ↥e.primeFactors, ℕ × ℕ × ℕ × ℕ) → ℚ :=
    fun φ => ∏ q : ↥e.primeFactors,
      ((q.val : ℚ) ^ ((φ q).1 + (φ q).2.1 + (φ q).2.2.1 + (φ q).2.2.2))⁻¹
  have hfib_le_box :
      ∑ t ∈ T.filter (fun t => rad (prod4 t) = e), (prod4 t : ℚ)⁻¹ ≤
        ∑ φ ∈ PiBox, weight φ := by
    calc
      ∑ t ∈ T.filter (fun t => rad (prod4 t) = e), (prod4 t : ℚ)⁻¹
          = ∑ t ∈ T.filter (fun t => rad (prod4 t) = e), weight (toExp t) :=
        Finset.sum_congr rfl fun t ht => hval_eq t ht
      _ = ∑ φ ∈ (T.filter (fun t => rad (prod4 t) = e)).image toExp, weight φ :=
        (Finset.sum_image hfib_inj).symm
      _ ≤ ∑ φ ∈ PiBox, weight φ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun φ _ _ => ?_
        · intro φ hφ
          rcases Finset.mem_image.mp hφ with ⟨t, ht, rfl⟩
          exact hfib_maps t ht
        · exact Finset.prod_nonneg fun _ _ => by positivity
  have hbox_eq :
      ∑ φ ∈ PiBox, weight φ =
        ∏ q : ↥e.primeFactors,
          ∑ v ∈ EqSet, ((q.val : ℚ) ^ (v.1 + v.2.1 + v.2.2.1 + v.2.2.2))⁻¹ := by
    dsimp [PiBox, weight]
    exact (Finset.prod_univ_sum (t := fun _q : ↥e.primeFactors => EqSet)
      (f := fun (q : ↥e.primeFactors) (v : ℕ × ℕ × ℕ × ℕ) =>
        ((q.val : ℚ) ^ (v.1 + v.2.1 + v.2.2.1 + v.2.2.2))⁻¹)).symm
  have hbox_le :
      (∏ q : ↥e.primeFactors,
        ∑ v ∈ EqSet, ((q.val : ℚ) ^ (v.1 + v.2.1 + v.2.2.1 + v.2.2.2))⁻¹) ≤ (gVal e)⁻¹ := by
    unfold gVal
    rw [← Finset.prod_inv_distrib, ← Finset.prod_coe_sort e.primeFactors]
    refine Finset.prod_le_prod (fun q _ => Finset.sum_nonneg fun _ _ => by positivity) fun q _ => ?_
    have hq5 : 5 ≤ q.val := by
      have := he_good.2 q.val q.property
      omega
    have hinv : ((((q.val : ℚ) - 4) / 4))⁻¹ = 4 / ((q.val : ℚ) - 4) := by rw [inv_div]
    rw [hinv]
    exact local_quad_exp_sum_le hq5
  exact le_trans hfib_le_box (by rw [hbox_eq]; exact hbox_le)

/-! ### 五、调和级数下界与最终组装 -/

/-- 调和和下界：∑_{k=1}^{2^s} 1/k ≥ 1 + s / 2 -/
private lemma harmonic_pow2_ge (s : ℕ) :
    1 + (s : ℚ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ s), (k : ℚ)⁻¹ := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ s)) (Finset.Ioc (2 ^ s) (2 ^ (s + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Icc.mp hx1).2
      have h2 := (Finset.mem_Ioc.mp hx2).1
      omega
    have hunion :
        Finset.Icc (1 : ℕ) (2 ^ (s + 1)) =
          Finset.Icc (1 : ℕ) (2 ^ s) ∪ Finset.Ioc (2 ^ s) (2 ^ (s + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have h2s1 : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [hunion, Finset.sum_union hdisj]
    have hhalf :
        (1 : ℚ) / 2 ≤ ∑ k ∈ Finset.Ioc (2 ^ s : ℕ) (2 ^ (s + 1)), (k : ℚ)⁻¹ := by
      have hterm :
          ∀ k ∈ Finset.Ioc (2 ^ s : ℕ) (2 ^ (s + 1)),
            ((2 ^ (s + 1) : ℕ) : ℚ)⁻¹ ≤ (k : ℚ)⁻¹ := by
        intro k hk
        have hkm := Finset.mem_Ioc.mp hk
        have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by have := Nat.one_le_two_pow (n := s); omega)
        have hle : (k : ℚ) ≤ ((2 ^ (s + 1) : ℕ) : ℚ) := by exact_mod_cast hkm.2
        exact inv_anti₀ hkpos hle
      have hsum_ge := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
      have hcard : (Finset.Ioc (2 ^ s : ℕ) (2 ^ (s + 1))).card = 2 ^ s := by
        rw [Nat.card_Ioc, pow_succ]
        omega
      rw [hcard] at hsum_ge
      have heq : ((2 ^ s : ℕ) : ℚ) * ((2 ^ (s + 1) : ℕ) : ℚ)⁻¹ = 1 / 2 := by
        push_cast
        rw [pow_succ]
        have hne : (2 : ℚ) ^ s ≠ 0 := by positivity
        field_simp
      rwa [heq] at hsum_ge
    push_cast
    linarith

/-- 与 p₀! 互素的调和和下界 -/
private lemma coprime_harmonic_ge {p₀ s X : ℕ} (hX : 2 ^ (s + p₀.factorial + 1) ≤ X) :
    (s : ℚ) / (4 * (p₀.factorial : ℚ)) ≤
      ∑ a ∈ (Finset.Icc (1 : ℕ) X).filter (fun a => Nat.Coprime a p₀.factorial), (a : ℚ)⁻¹ := by
  let P₀ := p₀.factorial
  have hPpos : 1 ≤ P₀ := Nat.factorial_pos p₀
  have hPpow : P₀ ≤ 2 ^ P₀ := Nat.le_of_lt Nat.lt_two_pow_self
  let f : ℕ → ℕ := fun k => k * P₀ + 1
  have hinj : Set.InjOn f (Finset.Icc (1 : ℕ) (2 ^ s) : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    dsimp [f] at heq
    have hmul : k₁ * P₀ = k₂ * P₀ := by omega
    exact Nat.eq_of_mul_eq_mul_right hPpos hmul
  have hsub : (Finset.Icc (1 : ℕ) (2 ^ s)).image f ⊆
      (Finset.Icc (1 : ℕ) X).filter (fun a => Nat.Coprime a P₀) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
    have hkm := Finset.mem_Icc.mp hk
    have hleX : k * P₀ + 1 ≤ X := by
      have h1 : k * P₀ ≤ 2 ^ s * 2 ^ P₀ := Nat.mul_le_mul hkm.2 hPpow
      rw [← pow_add] at h1
      have h1' : k * P₀ + 1 ≤ 2 ^ (s + P₀) + 1 := Nat.add_le_add_right h1 1
      have h2 : 2 ^ (s + P₀) + 1 ≤ 2 ^ (s + P₀ + 1) := by
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := s + P₀)
        omega
      exact le_trans h1' (le_trans h2 hX)
    have hcop : Nat.Coprime (k * P₀ + 1) P₀ := by
      rw [Nat.coprime_comm]
      have h := Nat.coprime_mul_right_add_right P₀ 1 k
      simp at h ⊢
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hleX⟩, hcop⟩
  have hle_sum :
      (2 * (P₀ : ℚ))⁻¹ * (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ s), (k : ℚ)⁻¹) ≤
        ∑ a ∈ (Finset.Icc (1 : ℕ) X).filter (fun a => Nat.Coprime a P₀), (a : ℚ)⁻¹ := by
    calc
      (2 * (P₀ : ℚ))⁻¹ * (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ s), (k : ℚ)⁻¹)
          = ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ s), (2 * (P₀ : ℚ))⁻¹ * (k : ℚ)⁻¹ := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ s), (f k : ℚ)⁻¹ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hfk_le : (f k : ℚ) ≤ 2 * (P₀ : ℚ) * (k : ℚ) := by
          have : k * P₀ + 1 ≤ 2 * P₀ * k := by
            have : 1 ≤ k * P₀ := Nat.mul_pos hk1 hPpos
            nlinarith
          exact_mod_cast this
        have hfk_pos : (0 : ℚ) < (f k : ℚ) := by
          dsimp [f]; positivity
        rw [← mul_inv]
        exact inv_anti₀ hfk_pos hfk_le
      _ = ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ s)).image f, (a : ℚ)⁻¹ :=
        (Finset.sum_image (f := fun a : ℕ => (a : ℚ)⁻¹) hinj).symm
      _ ≤ ∑ a ∈ (Finset.Icc (1 : ℕ) X).filter (fun a => Nat.Coprime a P₀), (a : ℚ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hharm := harmonic_pow2_ge s
  have hPpos_q : (0 : ℚ) < (P₀ : ℚ) := Nat.cast_pos.mpr hPpos
  calc
    (s : ℚ) / (4 * (P₀ : ℚ))
        = (2 * (P₀ : ℚ))⁻¹ * ((s : ℚ) / 2) := by field_simp; ring
    _ ≤ (2 * (P₀ : ℚ))⁻¹ * (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ s), (k : ℚ)⁻¹) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := hle_sum

/-- 指数压制四次多项式：对一切自然数 m，m^4 ≤ 65536 * 2^(m / 2) -/
private lemma quartic_le_pow2_half (m : ℕ) : m ^ 4 ≤ 65536 * 2 ^ (m / 2) := by
  have hbig : ∀ k : ℕ, 16 ≤ k → (2 * k + 1) ^ 4 ≤ 2 ^ k * 256 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hstep : (2 * (k + 1) + 1) ^ 4 ≤ 2 * (2 * k + 1) ^ 4 := by
        let x := 2 * k + 1
        have hx : 33 ≤ x := by dsimp [x]; omega
        have hexp : (2 * (k + 1) + 1) ^ 4 = x ^ 4 + 8 * x ^ 3 + 24 * x ^ 2 + 32 * x + 16 := by
          dsimp [x]; ring
        have h1 : 8 * x ^ 3 + 24 * x ^ 2 + 32 * x + 16 ≤ x ^ 4 := by
          have ha : 24 * x ^ 2 ≤ x ^ 3 := by nlinarith
          have hb : 32 * x + 16 ≤ x ^ 3 := by nlinarith
          have hc : 10 * x ^ 3 ≤ x ^ 4 := by nlinarith
          linarith
        change (2 * (k + 1) + 1) ^ 4 ≤ 2 * x ^ 4
        rw [hexp]
        linarith
      calc
        (2 * (k + 1) + 1) ^ 4 ≤ 2 * (2 * k + 1) ^ 4 := hstep
        _ ≤ 2 * (2 ^ k * 256) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) * 256 := by rw [pow_succ]; ring
  by_cases hm : m < 32
  · have h1 : m ^ 4 ≤ 32 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 1 ≤ 2 ^ (m / 2) := Nat.one_le_two_pow
    have h3 : 32 ^ 4 ≤ 65536 * 16 := by decide
    by_cases hm16 : m < 16
    · have : m ^ 4 ≤ 16 ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have : 16 ^ 4 = 65536 := by decide
      nlinarith
    · have hpow : 16 ≤ 2 ^ (m / 2) := by
        have : 4 ≤ m / 2 := by omega
        calc
          16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by omega) this
      nlinarith
  · have hk : 16 ≤ m / 2 := by omega
    have hle : m ≤ 2 * (m / 2) + 1 := by omega
    calc
      m ^ 4 ≤ (2 * (m / 2) + 1) ^ 4 := Nat.pow_le_pow_left hle 4
      _ ≤ 2 ^ (m / 2) * 256 := hbig (m / 2) hk
      _ ≤ 65536 * 2 ^ (m / 2) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ (by decide)

/-- 固定步长 d > 0 的四维筛法上界 -/
private lemma single_d_bound {d : ℕ} (hd : 0 < d) :
    ∃ C : ℕ, ∀ m : ℕ,
      m ^ 4 * ((Finset.range (2 ^ m)).filter fun p =>
        p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d).Prime ∧ (p + 4 + d).Prime).card ≤ C * 2 ^ m := by
  let p₀ := d + 16
  have hp₀5 : 5 ≤ p₀ := by dsimp [p₀]; omega
  -- 抽象出 P₀ = p₀! 避免 omega 在局部上下文中展开阶乘导致超时
  generalize hP₀_eq : p₀.factorial = P₀
  have hPpos : 1 ≤ P₀ := by rw [← hP₀_eq]; exact Nat.factorial_pos p₀
  let M₀ := 64 * (P₀ + 2)
  let C := max (M₀ ^ 4) (3 * 65536 + (256 * P₀) ^ 4)
  refine ⟨C, fun m => ?_⟩
  by_cases hm : m < M₀
  · have hcard :
        ((Finset.range (2 ^ m)).filter fun p =>
          p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d).Prime ∧ (p + 4 + d).Prime).card ≤ 2 ^ m :=
      le_trans (Finset.card_filter_le _ _) (by simp)
    have hm4 : m ^ 4 ≤ C :=
      le_trans (Nat.pow_le_pow_left (le_of_lt hm) 4) (le_max_left _ _)
    exact Nat.mul_le_mul hm4 hcard
  · have hge : M₀ ≤ m := by omega
    have hge' : 64 * (P₀ + 2) ≤ m := hge
    let D := 2 ^ (m / 8)
    let X := 2 ^ (m / 32)
    have hD1 : 1 ≤ D := Nat.one_le_two_pow
    have hX1 : 1 ≤ X := Nat.one_le_two_pow
    have hXD : X ^ 4 ≤ D := by
      dsimp [X, D]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    let s := m / 32 - P₀ - 1
    have hs_ge : m / 64 ≤ s := by dsimp [s]; omega
    have hs_pos : 1 ≤ s := by dsimp [s]; omega
    have hX_ge : 2 ^ (s + p₀.factorial + 1) ≤ X := by
      rw [hP₀_eq]
      dsimp [X, s]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hG_ge : ((s : ℚ) / (4 * (P₀ : ℚ))) ^ 4 ≤ GVal p₀ D := by
      have h1 := coprime_harmonic_ge (p₀ := p₀) (s := s) (X := X) hX_ge
      rw [hP₀_eq] at h1
      have h2 := harmonic_fourth_le_GVal hp₀5 hX1 hXD
      rw [hP₀_eq] at h2
      have hnn : (0 : ℚ) ≤ (s : ℚ) / (4 * (P₀ : ℚ)) :=
        div_nonneg (Nat.cast_nonneg s) (mul_nonneg (by norm_num) (Nat.cast_nonneg P₀))
      exact le_trans (pow_le_pow_left₀ hnn h1 4) h2
    have hm_le_s : (m : ℚ) ≤ 64 * (s : ℚ) := by
      have : m ≤ 64 * s := by dsimp [s]; omega
      exact_mod_cast this
    have hPpos_q : (0 : ℚ) < (P₀ : ℚ) := Nat.cast_pos.mpr hPpos
    have hG_m : ((m : ℚ) / (256 * (P₀ : ℚ))) ^ 4 ≤ GVal p₀ D := by
      have hdiv : (m : ℚ) / (256 * (P₀ : ℚ)) ≤ (s : ℚ) / (4 * (P₀ : ℚ)) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hPpos_q) (mul_pos (by norm_num) hPpos_q)]
        nlinarith only [hm_le_s, hPpos_q]
      have hnn : (0 : ℚ) ≤ (m : ℚ) / (256 * (P₀ : ℚ)) :=
        div_nonneg (Nat.cast_nonneg m) (mul_nonneg (by norm_num) (Nat.cast_nonneg P₀))
      exact le_trans (pow_le_pow_left₀ hnn hdiv 4) hG_ge
    have hsel := selberg_prime_quad_upper (N := 2 ^ m) hd hD1
    have hm_pos_nat : 1 ≤ m := by omega
    have hmpos_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos_nat
    have hG_pos : (0 : ℚ) < ((m : ℚ) / (256 * (P₀ : ℚ))) ^ 4 :=
      pow_pos (div_pos hmpos_q (mul_pos (by norm_num) hPpos_q)) 4
    have hmain_le :
        ((2 ^ m : ℕ) : ℚ) / GVal p₀ D ≤
          ((2 ^ m : ℕ) : ℚ) * ((256 * (P₀ : ℚ)) ^ 4 / (m : ℚ) ^ 4) := by
      have hinv := inv_anti₀ hG_pos hG_m
      rw [div_eq_mul_inv]
      calc
        ((2 ^ m : ℕ) : ℚ) * (GVal p₀ D)⁻¹
            ≤ ((2 ^ m : ℕ) : ℚ) * (((m : ℚ) / (256 * (P₀ : ℚ))) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
        _ = ((2 ^ m : ℕ) : ℚ) * ((256 * (P₀ : ℚ)) ^ 4 / (m : ℚ) ^ 4) := by
          rw [div_pow, inv_div]
    have hD4_le : (D : ℚ) ^ 4 ≤ ((2 ^ (m / 2) : ℕ) : ℚ) := by
      have : D ^ 4 ≤ 2 ^ (m / 2) := by
        dsimp [D]
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    have hD1_le : (D + 1 : ℚ) ≤ 2 * ((2 ^ (m / 2) : ℕ) : ℚ) := by
      have : D + 1 ≤ 2 * 2 ^ (m / 2) := by
        have h1 : D ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 1 ≤ 2 ^ (m / 2) := Nat.one_le_two_pow
        omega
      exact_mod_cast this
    have hq_bound :
        (((Finset.range (2 ^ m)).filter fun p =>
          p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d).Prime ∧ (p + 4 + d).Prime).card : ℚ) ≤
          3 * ((2 ^ (m / 2) : ℕ) : ℚ) +
          ((2 ^ m : ℕ) : ℚ) * ((256 * (P₀ : ℚ)) ^ 4 / (m : ℚ) ^ 4) := by
      linarith only [hsel, hmain_le, hD4_le, hD1_le]
    have hm4_pos : (0 : ℚ) < (m : ℚ) ^ 4 := pow_pos hmpos_q 4
    have hmul_m4 := mul_le_mul_of_nonneg_left hq_bound (le_of_lt hm4_pos)
    have hrhs_simp :
        (m : ℚ) ^ 4 * (3 * ((2 ^ (m / 2) : ℕ) : ℚ) +
          ((2 ^ m : ℕ) : ℚ) * ((256 * (P₀ : ℚ)) ^ 4 / (m : ℚ) ^ 4)) =
        3 * ((m : ℚ) ^ 4 * ((2 ^ (m / 2) : ℕ) : ℚ)) +
          ((256 * (P₀ : ℚ)) ^ 4) * ((2 ^ m : ℕ) : ℚ) := by
      have hne : (m : ℚ) ^ 4 ≠ 0 := ne_of_gt hm4_pos
      field_simp
    rw [hrhs_simp] at hmul_m4
    have herr_q :
        (m : ℚ) ^ 4 * ((2 ^ (m / 2) : ℕ) : ℚ) ≤ 65536 * ((2 ^ m : ℕ) : ℚ) := by
      have hnat : m ^ 4 * 2 ^ (m / 2) ≤ 65536 * 2 ^ m := by
        calc
          m ^ 4 * 2 ^ (m / 2) ≤ (65536 * 2 ^ (m / 2)) * 2 ^ (m / 2) :=
            Nat.mul_le_mul_right _ (quartic_le_pow2_half m)
          _ = 65536 * (2 ^ (m / 2) * 2 ^ (m / 2)) := by ring
          _ = 65536 * 2 ^ (m / 2 + m / 2) := by rw [← pow_add]
          _ ≤ 65536 * 2 ^ m :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      exact_mod_cast hnat
    have hC_ge : (3 * 65536 + (256 * (P₀ : ℚ)) ^ 4) ≤ (C : ℚ) := by
      have : 3 * 65536 + (256 * P₀) ^ 4 ≤ C := le_max_right _ _
      exact_mod_cast this
    have hfinal_q :
        ((m ^ 4 * ((Finset.range (2 ^ m)).filter fun p =>
          p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d).Prime ∧ (p + 4 + d).Prime).card : ℕ) : ℚ) ≤
        ((C * 2 ^ m : ℕ) : ℚ) := by
      push_cast
      have h2m_nn : (0 : ℚ) ≤ (2 : ℚ) ^ m := by positivity
      calc
        (m : ℚ) ^ 4 *
            (((Finset.range (2 ^ m)).filter fun p =>
              p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d).Prime ∧ (p + 4 + d).Prime).card : ℚ)
            ≤ 3 * ((m : ℚ) ^ 4 * ((2 ^ (m / 2) : ℕ) : ℚ)) +
              (256 * (P₀ : ℚ)) ^ 4 * ((2 ^ m : ℕ) : ℚ) := hmul_m4
        _ ≤ 3 * (65536 * ((2 ^ m : ℕ) : ℚ)) + (256 * (P₀ : ℚ)) ^ 4 * ((2 ^ m : ℕ) : ℚ) := by
          linarith [herr_q]
        _ = (3 * 65536 + (256 * (P₀ : ℚ)) ^ 4) * ((2 ^ m : ℕ) : ℚ) := by ring
        _ ≤ (C : ℚ) * ((2 ^ m : ℕ) : ℚ) := by
          have : ((2 ^ m : ℕ) : ℚ) = (2 : ℚ) ^ m := by push_cast; rfl
          rw [this]
          exact mul_le_mul_of_nonneg_right hC_ge h2m_nn
        _ = (C : ℚ) * (2 : ℚ) ^ m := by push_cast; rfl
    exact_mod_cast hfinal_q

end OeisA082512H2Proof

theorem OMA.solution : OMA.R_oeis_a082512_R1.H2 := by
  classical
  intro B
  have hsingle : ∀ d ∈ Finset.Icc 1 B,
      ∃ C : ℕ, ∀ m : ℕ,
        m ^ 4 * ((Finset.range (2 ^ m)).filter fun p =>
          p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d).Prime ∧ (p + 4 + d).Prime).card ≤ C * 2 ^ m :=
    fun d hd => OeisA082512H2Proof.single_d_bound (Finset.mem_Icc.mp hd).1
  choose Cfun hCfun using hsingle
  refine ⟨∑ d ∈ (Finset.Icc 1 B).attach, Cfun d.val d.property, fun m => ?_⟩
  have hsub :
      ((Finset.range (2 ^ m)).filter fun p =>
        ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ p.Prime ∧ (p + 2).Prime ∧
          (p + 2 + d).Prime ∧ (p + 4 + d).Prime) ⊆
      (Finset.Icc 1 B).attach.biUnion fun d =>
        (Finset.range (2 ^ m)).filter fun p =>
          p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d.val).Prime ∧ (p + 4 + d.val).Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpr, d, hd0, hdB, h1, h2, h3, h4⟩
    have hdIcc : d ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hd0, hdB⟩
    exact Finset.mem_biUnion.mpr ⟨⟨d, hdIcc⟩, Finset.mem_attach _ _,
      Finset.mem_filter.mpr ⟨hpr, h1, h2, h3, h4⟩⟩
  calc
    m ^ 4 * ((Finset.range (2 ^ m)).filter fun p =>
        ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ p.Prime ∧ (p + 2).Prime ∧
          (p + 2 + d).Prime ∧ (p + 4 + d).Prime).card
        ≤ m ^ 4 * ((Finset.Icc 1 B).attach.biUnion fun d =>
            (Finset.range (2 ^ m)).filter fun p =>
              p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d.val).Prime ∧ (p + 4 + d.val).Prime).card :=
      Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ m ^ 4 * ∑ d ∈ (Finset.Icc 1 B).attach,
          ((Finset.range (2 ^ m)).filter fun p =>
            p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d.val).Prime ∧ (p + 4 + d.val).Prime).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ d ∈ (Finset.Icc 1 B).attach,
          m ^ 4 * ((Finset.range (2 ^ m)).filter fun p =>
            p.Prime ∧ (p + 2).Prime ∧ (p + 2 + d.val).Prime ∧ (p + 4 + d.val).Prime).card :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ d ∈ (Finset.Icc 1 B).attach, Cfun d.val d.property * 2 ^ m :=
      Finset.sum_le_sum fun d _ => hCfun d.val d.property m
    _ = (∑ d ∈ (Finset.Icc 1 B).attach, Cfun d.val d.property) * 2 ^ m :=
      (Finset.sum_mul _ _ _).symm
