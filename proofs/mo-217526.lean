import OMAStatements.S_mo_217526

-- Problem: Prime gap counts in short intervals
-- Upstream: formal-conjectures statements/mo-217526.lean:0 (declaration OMA.S_mo_217526.main)
-- Credit: @lettucrisp
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Topology Finset BigOperators

namespace OMA_mo217526

/-! ### Part 1: Combinatorial reduction from gaps to prime triples -/

private lemma not_prime_add_odd_of_prime_ge_four {p j : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p)
    (hj : Odd j) : ¬ (p + j).Prime := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have heven : Even (p + j) := hpodd.add_odd hj
  intro hq
  rcases hq.eq_two_or_odd with h2 | hodd
  · omega
  · exact (Nat.not_odd_iff_even.mpr heven) (Nat.odd_iff.mpr hodd)

private lemma gaps_two_eq_pairs_two (X : ℕ) (hX : 4 ≤ X) :
    OMA.S_mo_217526.gaps 2 X = OMA.S_mo_217526.pairs 2 X := by
  unfold OMA.S_mo_217526.gaps OMA.S_mo_217526.pairs OMA.S_mo_217526.cnt
  congr 1
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro ⟨hI, h1, h2, h3, _⟩; exact ⟨hI, h1, h2, h3, trivial⟩
  · intro ⟨hI, h1, h2, h3, _⟩
    refine ⟨hI, h1, h2, h3, fun j hj0 hj2 => ?_⟩
    have hj1 : j = 1 := by omega
    subst hj1
    exact not_prime_add_odd_of_prime_ge_four h2 (le_trans hX hI.1) odd_one

private lemma gaps_six_le_pairs_six (X : ℕ) :
    OMA.S_mo_217526.gaps 6 X ≤ OMA.S_mo_217526.pairs 6 X := by
  unfold OMA.S_mo_217526.gaps OMA.S_mo_217526.pairs OMA.S_mo_217526.cnt
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, trivial⟩

private def tripleSet (r X : ℕ) : Finset ℕ :=
  (Finset.Icc X (2 * X)).filter (fun p => p.Prime ∧ (p + r).Prime ∧ (p + 6).Prime)

private lemma pairs_six_sub_gaps_six_le (X : ℕ) (hX : 4 ≤ X) :
    OMA.S_mo_217526.pairs 6 X - OMA.S_mo_217526.gaps 6 X ≤
      ((tripleSet 2 X).card : ℝ) + ((tripleSet 4 X).card : ℝ) := by
  classical
  set S1 := (Finset.Icc X (2 * X)).filter (fun p => p + 6 ≤ 2 * X ∧ p.Prime ∧ (p + 6).Prime ∧ True)
  set S2 := (Finset.Icc X (2 * X)).filter (fun p =>
    p + 6 ≤ 2 * X ∧ p.Prime ∧ (p + 6).Prime ∧ ∀ j : ℕ, 0 < j → j < 6 → ¬ (p + j).Prime)
  have hp6 : OMA.S_mo_217526.pairs 6 X = (S1.card : ℝ) := by
    simp [OMA.S_mo_217526.pairs, OMA.S_mo_217526.cnt, S1]
  have hg6 : OMA.S_mo_217526.gaps 6 X = (S2.card : ℝ) := by
    simp [OMA.S_mo_217526.gaps, OMA.S_mo_217526.cnt, S2]
  rw [hp6, hg6]
  have hsub : S2 ⊆ S1 := by
    intro p hp
    simp only [S1, S2, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, trivial⟩
  have hdiff : (S1.card : ℝ) - (S2.card : ℝ) = ((S1 \ S2).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rw [hdiff]
  have hinc : S1 \ S2 ⊆ tripleSet 2 X ∪ tripleSet 4 X := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    rcases hp with ⟨hp1, hp2⟩
    simp only [S1, Finset.mem_filter] at hp1
    have hpIcc : p ∈ Finset.Icc X (2 * X) := hp1.1
    have hp_cond := hp1.2
    have hnot : ¬ ∀ j : ℕ, 0 < j → j < 6 → ¬ (p + j).Prime := by
      intro hall
      apply hp2
      simp only [S2, Finset.mem_filter]
      exact ⟨hpIcc, hp_cond.1, hp_cond.2.1, hp_cond.2.2.1, hall⟩
    push Not at hnot
    rcases hnot with ⟨j, hj0, hj6, hjprime⟩
    have hp4 : 4 ≤ p := le_trans hX (Finset.mem_Icc.mp hpIcc).1
    have hj_cases : j = 2 ∨ j = 4 := by
      by_contra hne
      have hjodd : Odd j := by
        rcases Nat.even_or_odd j with he | ho
        · rcases he with ⟨k, hk⟩
          omega
        · exact ho
      exact not_prime_add_odd_of_prime_ge_four hp_cond.2.1 hp4 hjodd hjprime
    rw [Finset.mem_union]
    rcases hj_cases with rfl | rfl
    · left; exact Finset.mem_filter.mpr ⟨hpIcc, hp_cond.2.1, hjprime, hp_cond.2.2.1⟩
    · right; exact Finset.mem_filter.mpr ⟨hpIcc, hp_cond.2.1, hjprime, hp_cond.2.2.1⟩
  have hcard : (S1 \ S2).card ≤ (tripleSet 2 X).card + (tripleSet 4 X).card :=
    le_trans (Finset.card_le_card hinc) (Finset.card_union_le _ _)
  exact_mod_cast hcard

/-! ### Part 2: Elementary arithmetic & CRT root count for `n * (n + r) * (n + 6)` -/

private lemma prime_ge_five_of_coprime_six {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6) : 5 ≤ p := by
  have h2 : p ≠ 2 := by
    intro h; subst h; norm_num at hc
  have h3 : p ≠ 3 := by
    intro h; subst h; norm_num at hc
  have h2le := hp.two_le
  by_contra hlt
  have : p = 4 := by omega
  subst this
  exact (by decide : ¬ Nat.Prime 4) hp

private lemma prod_primeFactors_eq_of_squarefree {m : ℕ} (hm : Squarefree m) :
    ∏ p ∈ m.primeFactors, p = m := by
  have hm0 : m ≠ 0 := hm.ne_zero
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
  rw [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hle : m.factorization p ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ m.factorization p := by omega
    have hpp : p * p ∣ m := by
      have : p ^ 2 ∣ m := dvd_trans (Nat.pow_dvd_pow p h2) (Nat.ordProj_dvd m p)
      simpa [sq] using this
    exact hp_prime.prime.not_isUnit (hm p hpp)
  have hge : 1 ≤ m.factorization p := hp_prime.dvd_iff_one_le_factorization hm0 |>.mp hp_dvd
  have heq : m.factorization p = 1 := by omega
  rw [heq, pow_one]

private lemma primeFactors_lcm_card_add_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors.card + (Nat.gcd a b).primeFactors.card =
      a.primeFactors.card + b.primeFactors.card := by
  have hlcm : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, Nat.lcm_ne_zero ha hb, ha, hb,
      ne_eq, not_false_eq_true, and_true]
    constructor
    · intro ⟨hp, hd⟩
      rcases (hp.dvd_mul.mp (dvd_trans hd (Nat.lcm_dvd_mul a b))) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left a b)⟩
      · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right a b)⟩
  have hgcd : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    have hg0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, hg0, ha, hb,
      ne_eq, not_false_eq_true, and_true, Nat.dvd_gcd_iff]
    tauto
  rw [hlcm, hgcd]
  exact Finset.card_union_add_card_inter _ _

private lemma squarefree_lcm_of_squarefree {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpa : ¬ p * p ∣ a := fun h => hp.prime.not_isUnit (ha p h)
  have hpb : ¬ p * p ∣ b := fun h => hp.prime.not_isUnit (hb p h)
  have h0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  have h2 : 2 ≤ (Nat.lcm a b).factorization p := by
    rw [← sq] at hpp
    exact (hp.pow_dvd_iff_le_factorization h0).mp hpp
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply] at h2
  have : 2 ≤ a.factorization p ∨ 2 ≤ b.factorization p := le_sup_iff.mp h2
  rcases this with h | h
  · exact hpa (by simpa [sq] using (hp.pow_dvd_iff_le_factorization ha.ne_zero).mpr h)
  · exact hpb (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hb.ne_zero).mpr h)

private lemma coprime_six_lcm {a b : ℕ} (ha : a.Coprime 6) (hb : b.Coprime 6) :
    (Nat.lcm a b).Coprime 6 := by
  have hm : (a * b).Coprime 6 := ha.mul_left hb
  exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul a b) hm

private lemma roots_card_prime {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : r = 2 ∨ r = 4) :
    ((Finset.range p).filter (fun a => p ∣ a * (a + r) * (a + 6))).card = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : ((Finset.range p).filter (fun a => p ∣ a * (a + r) * (a + 6))).card =
      ((Finset.univ : Finset (ZMod p)).filter
        (fun x : ZMod p => x * (x + (r : ZMod p)) * (x + (6 : ZMod p)) = 0)).card := by
    refine Finset.card_bij (fun a _ => (a : ZMod p)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hz : ((a * (a + r) * (a + 6) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr ha.2
      simpa [Nat.cast_mul, Nat.cast_add] using hz
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1
      have h2 : a₂ < p := Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ?_⟩, ZMod.natCast_zmod_val x⟩
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val] using hx.2
  rw [hcard]
  have hset : (Finset.univ : Finset (ZMod p)).filter
      (fun x : ZMod p => x * (x + (r : ZMod p)) * (x + (6 : ZMod p)) = 0) =
      ({0, -(r : ZMod p), -(6 : ZMod p)} : Finset (ZMod p)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero, add_eq_zero_iff_eq_neg]
    tauto
  rw [hset]
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have : p ≤ r := Nat.le_of_dvd (by omega) hd
    omega
  have h60 : (6 : ZMod p) ≠ 0 := by
    rw [Ne, show (6 : ZMod p) = ((6 : ℕ) : ZMod p) from rfl, ZMod.natCast_eq_zero_iff]
    intro hd
    have hp6 : p ≤ 6 := Nat.le_of_dvd (by omega) hd
    have : p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl
    · exact absurd hd (by decide)
    · exact absurd hp (by decide)
  have hr6 : (r : ZMod p) ≠ (6 : ZMod p) := by
    intro heq
    have hsub : ((6 - r : ℕ) : ZMod p) = 0 := by
      have hle : r ≤ 6 := by omega
      rw [Nat.cast_sub hle, heq]
      simp
    rw [ZMod.natCast_eq_zero_iff] at hsub
    have : p ≤ 6 - r := Nat.le_of_dvd (by omega) hsub
    omega
  have h1 : (0 : ZMod p) ≠ -(r : ZMod p) := fun h => hr0 (neg_eq_zero.mp h.symm)
  have h2 : (0 : ZMod p) ≠ -(6 : ZMod p) := fun h => h60 (neg_eq_zero.mp h.symm)
  have h3 : -(r : ZMod p) ≠ -(6 : ZMod p) := fun h => hr6 (neg_inj.mp h)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h3]
  · simp [h1, h2]

private lemma roots_card_mul {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    ((Finset.range (a * b)).filter (fun n => a * b ∣ n * (n + r) * (n + 6))).card =
      ((Finset.range a).filter (fun n => a ∣ n * (n + r) * (n + 6))).card *
      ((Finset.range b).filter (fun n => b ∣ n * (n + r) * (n + 6))).card := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let e := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun n _ => ((e (n : ZMod (a * b))).1.val, (e (n : ZMod (a * b))).2.val)) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have h1 : a ∣ n * (n + r) * (n + 6) := dvd_trans (dvd_mul_right a b) hn.2
    have h2 : b ∣ n * (n + r) * (n + 6) := dvd_trans (dvd_mul_left b a) hn.2
    have he1 : (e (n : ZMod (a * b))).1 = (n : ZMod a) := by
      simp [e, ZMod.chineseRemainder]
    have he2 : (e (n : ZMod (a * b))).2 = (n : ZMod b) := by
      simp [e, ZMod.chineseRemainder]
    refine ⟨⟨Finset.mem_range.mpr (e _).1.val_lt, ?_⟩, ⟨Finset.mem_range.mpr (e _).2.val_lt, ?_⟩⟩
    · rw [← ZMod.natCast_eq_zero_iff]
      have hz : ((n * (n + r) * (n + 6) : ℕ) : ZMod a) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
      simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, he1] using hz
    · rw [← ZMod.natCast_eq_zero_iff]
      have hz : ((n * (n + r) * (n + 6) : ℕ) : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
      simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, he2] using hz
  · intro n₁ hn₁ n₂ hn₂ heq
    have h1 : n₁ < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hn₁).1
    have h2 : n₂ < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hn₂).1
    have hp1 : (e (n₁ : ZMod (a * b))).1 = (e (n₂ : ZMod (a * b))).1 := by
      have := congrArg Prod.fst heq
      exact ZMod.val_injective a this
    have hp2 : (e (n₁ : ZMod (a * b))).2 = (e (n₂ : ZMod (a * b))).2 := by
      have := congrArg Prod.snd heq
      exact ZMod.val_injective b this
    have hpair : e (n₁ : ZMod (a * b)) = e (n₂ : ZMod (a * b)) := Prod.ext hp1 hp2
    have hcast : (n₁ : ZMod (a * b)) = (n₂ : ZMod (a * b)) := e.injective hpair
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
  · intro ⟨u, v⟩ huv
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at huv
    let z : ZMod (a * b) := e.symm ((u : ZMod a), (v : ZMod b))
    refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.val_lt, ?_⟩, ?_⟩
    · have hz1 : a ∣ z.val * (z.val + r) * (z.val + 6) := by
        rw [← ZMod.natCast_eq_zero_iff]
        have hzu : (z.val : ZMod a) = (u : ZMod a) := by
          have : (e (z.val : ZMod (a * b))).1 = (u : ZMod a) := by
            simp [z]
          simpa [e, ZMod.chineseRemainder] using this
        have hu0 : ((u * (u + r) * (u + 6) : ℕ) : ZMod a) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr huv.1.2
        simpa [Nat.cast_mul, Nat.cast_add, hzu] using hu0
      have hz2 : b ∣ z.val * (z.val + r) * (z.val + 6) := by
        rw [← ZMod.natCast_eq_zero_iff]
        have hzv : (z.val : ZMod b) = (v : ZMod b) := by
          have : (e (z.val : ZMod (a * b))).2 = (v : ZMod b) := by
            simp [z]
          simpa [e, ZMod.chineseRemainder] using this
        have hv0 : ((v * (v + r) * (v + 6) : ℕ) : ZMod b) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr huv.2.2
        simpa [Nat.cast_mul, Nat.cast_add, hzv] using hv0
      exact hcop.mul_dvd_of_dvd_of_dvd hz1 hz2
    · have hu_lt : u < a := Finset.mem_range.mp huv.1.1
      have hv_lt : v < b := Finset.mem_range.mp huv.2.1
      simp [z, ZMod.val_natCast_of_lt hu_lt, ZMod.val_natCast_of_lt hv_lt]

private lemma roots_card_eq {m r : ℕ} (hm : Squarefree m) (hcop : m.Coprime 6)
    (hr : r = 2 ∨ r = 4) :
    ((Finset.range m).filter (fun a => m ∣ a * (a + r) * (a + 6))).card =
      3 ^ m.primeFactors.card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simp
    · have hm0 : m ≠ 0 := hm.ne_zero
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      rcases hpm with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := fun h => hm0 (by simp [h])
      have hpk : p.Coprime k := by
        rw [hp.coprime_iff_not_dvd]
        intro hd
        exact hp.prime.not_isUnit (hm p (mul_dvd_mul_left p hd))
      have hk_sq : Squarefree k := hm.squarefree_of_dvd (dvd_mul_left k p)
      have hp_cop6 : p.Coprime 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_right p k) hcop
      have hk_cop6 : k.Coprime 6 := Nat.Coprime.coprime_dvd_left (dvd_mul_left k p) hcop
      have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hp hp_cop6
      have hk_lt : k < p * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
      rw [roots_card_mul hp.pos (Nat.pos_of_ne_zero hk0) hpk,
          roots_card_prime hp hp5 hr, ih k hk_lt hk_sq hk_cop6]
      have hpf : (p * k).primeFactors = insert p k.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hk0, hp.primeFactors]
        simp
      have hp_notmem : p ∉ k.primeFactors := by
        intro h
        exact (hp.coprime_iff_not_dvd.mp hpk) (Nat.dvd_of_mem_primeFactors h)
      rw [hpf, Finset.card_insert_of_notMem hp_notmem, pow_succ']

/-! ### Part 3: Counting multiples in `[X, 2X]` -/

private lemma card_mod_Ico_eq_one {m start a : ℕ} (hm : 0 < m) (ha : a < m) :
    ((Finset.Ico start (start + m)).filter (fun n => n % m = a)).card = 1 := by
  let d := (a + m - start % m) % m
  have hd_lt : d < m := Nat.mod_lt _ hm
  have hmem : start + d ∈ (Finset.Ico start (start + m)).filter (fun n => n % m = a) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left hd_lt _⟩, ?_⟩
    have hsm : start % m < m := Nat.mod_lt start hm
    have h1 : (start + d) % m = (start % m + d) % m := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hd_lt]
    rw [h1]
    have hd_mod : (start % m + (a + m - start % m) % m) % m =
        (start % m + (a + m - start % m)) % m := Nat.add_mod_mod _ _ _
    rw [hd_mod]
    have hadd : start % m + (a + m - start % m) = a + m := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  rw [Finset.card_eq_one]
  refine ⟨start + d, ?_⟩
  ext n
  simp only [Finset.mem_singleton]
  constructor
  · intro hn
    have hn' := Finset.mem_filter.mp hn
    have hn_ico := Finset.mem_Ico.mp hn'.1
    have hmem_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hmem).1
    have hmod_eq : n % m = (start + d) % m := hn'.2.trans (Finset.mem_filter.mp hmem).2.symm
    have hq_eq : n / m = (start + d) / m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : n + m ≤ start + d := by
          have h1 := Nat.div_add_mod n m
          have h2 := Nat.div_add_mod (start + d) m
          have : n / m + 1 ≤ (start + d) / m := hlt
          nlinarith
        omega
      · have : start + d + m ≤ n := by
          have h1 := Nat.div_add_mod n m
          have h2 := Nat.div_add_mod (start + d) m
          have : (start + d) / m + 1 ≤ n / m := hgt
          nlinarith
        omega
    have h1 := Nat.div_add_mod n m
    have h2 := Nat.div_add_mod (start + d) m
    have hmul : m * (n / m) = m * ((start + d) / m) := congrArg (m * ·) hq_eq
    omega
  · rintro rfl; exact hmem

private lemma card_mod_Ico_mul {m start a q : ℕ} (hm : 0 < m) (ha : a < m) :
    ((Finset.Ico start (start + q * m)).filter (fun n => n % m = a)).card = q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico start (start + (q + 1) * m) =
        Finset.Ico start (start + q * m) ∪ Finset.Ico (start + q * m) (start + q * m + m) := by
      rw [show start + (q + 1) * m = start + q * m + m by ring]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
    · rw [ih, card_mod_Ico_eq_one hm ha]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).2
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
      omega

private lemma card_mod_Icc_bounds {m X a : ℕ} (hm : 0 < m) (ha : a < m) :
    |(((Finset.Icc X (2 * X)).filter (fun n => n % m = a)).card : ℝ) -
      ((X + 1 : ℕ) : ℝ) / (m : ℝ)| ≤ 1 := by
  have hIcc : Finset.Icc X (2 * X) = Finset.Ico X (X + (X + 1)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  set q := (X + 1) / m
  set rem := (X + 1) % m
  have hdiv : X + 1 = q * m + rem := by
    rw [mul_comm q m]
    exact (Nat.div_add_mod (X + 1) m).symm
  have hrem_lt : rem < m := Nat.mod_lt (X + 1) hm
  have hsplit : Finset.Ico X (X + (X + 1)) =
      Finset.Ico X (X + q * m) ∪ Finset.Ico (X + q * m) (X + q * m + rem) := by
    rw [show X + (X + 1) = X + q * m + rem by omega]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
  have hdisj : Disjoint ((Finset.Ico X (X + q * m)).filter (fun n => n % m = a))
      ((Finset.Ico (X + q * m) (X + q * m + rem)).filter (fun n => n % m = a)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
    omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, card_mod_Ico_mul hm ha]
  have htail_le : ((Finset.Ico (X + q * m) (X + q * m + rem)).filter (fun n => n % m = a)).card ≤ 1 := by
    have hsub : Finset.Ico (X + q * m) (X + q * m + rem) ⊆ Finset.Ico (X + q * m) (X + q * m + m) :=
      Finset.Ico_subset_Ico_right (by omega)
    calc _ ≤ ((Finset.Ico (X + q * m) (X + q * m + m)).filter (fun n => n % m = a)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      _ = 1 := card_mod_Ico_eq_one hm ha
  set t := ((Finset.Ico (X + q * m) (X + q * m + rem)).filter (fun n => n % m = a)).card
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hq_le : (q : ℝ) ≤ ((X + 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast (show q * m ≤ X + 1 by omega)
  have hq_gt : ((X + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (q : ℝ) + 1 := by
    rw [div_le_iff₀ hm_pos]
    have : X + 1 ≤ (q + 1) * m := by nlinarith
    exact_mod_cast this
  have ht_le : (t : ℝ) ≤ 1 := by exact_mod_cast htail_le
  have ht_ge : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
  rw [Nat.cast_add, abs_le]
  constructor <;> linarith

private lemma count_dvd_approx {m X r : ℕ} (hm : Squarefree m) (hcop : m.Coprime 6)
    (hr : r = 2 ∨ r = 4) :
    |(((Finset.Icc X (2 * X)).filter (fun n => m ∣ n * (n + r) * (n + 6))).card : ℝ) -
      ((X + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ m.primeFactors.card / (m : ℝ))| ≤
      (3 : ℝ) ^ m.primeFactors.card := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  set R := (Finset.range m).filter (fun a => m ∣ a * (a + r) * (a + 6))
  have hpart : ((Finset.Icc X (2 * X)).filter (fun n => m ∣ n * (n + r) * (n + 6))).card =
      ∑ a ∈ R, ((Finset.Icc X (2 * X)).filter (fun n => n % m = a)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, R, Finset.mem_range]
      constructor
      · intro ⟨hnI, hndvd⟩
        refine ⟨n % m, ⟨Nat.mod_lt n hm_pos, ?_⟩, hnI, rfl⟩
        have hmod : n * (n + r) * (n + 6) ≡ (n % m) * ((n % m) + r) * ((n % m) + 6) [MOD m] :=
          ((Nat.mod_modEq n m).symm.mul ((Nat.mod_modEq n m).symm.add_right r)).mul
            ((Nat.mod_modEq n m).symm.add_right 6)
        exact (Nat.ModEq.dvd_iff hmod (dvd_refl m)).mp hndvd
      · rintro ⟨a, ⟨ha_lt, hadvd⟩, hnI, hna⟩
        refine ⟨hnI, ?_⟩
        have hmod : n * (n + r) * (n + 6) ≡ a * (a + r) * (a + 6) [MOD m] := by
          have h1 : n ≡ a [MOD m] := by rw [Nat.ModEq, hna, Nat.mod_eq_of_lt ha_lt]
          exact (h1.mul (h1.add_right r)).mul (h1.add_right 6)
        exact (Nat.ModEq.dvd_iff hmod (dvd_refl m)).mpr hadvd
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hRcard : (R.card : ℝ) = (3 : ℝ) ^ m.primeFactors.card := by
    exact_mod_cast roots_card_eq hm hcop hr
  rw [hpart, Nat.cast_sum]
  have hmain : ((X + 1 : ℕ) : ℝ) * ((3 : ℝ) ^ m.primeFactors.card / (m : ℝ)) =
      ∑ _a ∈ R, ((X + 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hRcard]
    ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ a ∈ R, ((((Finset.Icc X (2 * X)).filter (fun n => n % m = a)).card : ℝ) -
          ((X + 1 : ℕ) : ℝ) / (m : ℝ))|
      ≤ ∑ a ∈ R, |(((Finset.Icc X (2 * X)).filter (fun n => n % m = a)).card : ℝ) -
          ((X + 1 : ℕ) : ℝ) / (m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ R, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        exact card_mod_Icc_bounds hm_pos (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    _ = (3 : ℝ) ^ m.primeFactors.card := by simp [hRcard]

/-! ### Part 4: Selberg upper-bound sieve -/

private noncomputable def gFun (d : ℕ) : ℝ :=
  (3 : ℝ) ^ d.primeFactors.card / (d : ℝ)

private noncomputable def phiFun (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (((p : ℝ) - 3) / 3)

private def sieveSet (D : ℕ) : Finset ℕ :=
  (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d.Coprime 6)

private lemma mem_sieveSet_one {D : ℕ} (hD : 1 ≤ D) : 1 ∈ sieveSet D := by
  simp [sieveSet, hD]

private lemma phiFun_pos {d : ℕ} (hcop : d.Coprime 6) : 0 < phiFun d := by
  unfold phiFun
  apply Finset.prod_pos
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_cop : p.Coprime 6 := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hcop
  have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hp_prime hp_cop
  have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  linarith

private lemma gFun_pos {d : ℕ} (hd : 0 < d) : 0 < gFun d := by
  unfold gFun
  positivity

private lemma phiFun_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    phiFun (a * b) = phiFun a * phiFun b := by
  unfold phiFun
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
  rw [hcop.gcd_eq_one] at hd
  exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one hd

private lemma gFun_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gFun (Nat.lcm a b) = gFun a * gFun b / gFun (Nat.gcd a b) := by
  unfold gFun
  have hlg : (Nat.lcm a b : ℝ) * (Nat.gcd a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    have : Nat.lcm a b * Nat.gcd a b = a * b := by rw [mul_comm]; exact Nat.gcd_mul_lcm a b
    exact_mod_cast this
  have hcard := primeFactors_lcm_card_add_gcd ha hb
  have hpow : (3 : ℝ) ^ (Nat.lcm a b).primeFactors.card * (3 : ℝ) ^ (Nat.gcd a b).primeFactors.card =
      (3 : ℝ) ^ a.primeFactors.card * (3 : ℝ) ^ b.primeFactors.card := by
    rw [← pow_add, ← pow_add, hcard]
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hg' : (Nat.gcd a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_ne_zero_left ha)
  have hl' : (Nat.lcm a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero ha hb)
  have h3g : (3 : ℝ) ^ (Nat.gcd a b).primeFactors.card ≠ 0 := by positivity
  field_simp
  calc (3 : ℝ) ^ (Nat.lcm a b).primeFactors.card * (a : ℝ) * (b : ℝ) * (3 : ℝ) ^ (Nat.gcd a b).primeFactors.card
      = ((3 : ℝ) ^ (Nat.lcm a b).primeFactors.card * (3 : ℝ) ^ (Nat.gcd a b).primeFactors.card) *
          ((a : ℝ) * (b : ℝ)) := by ring
    _ = ((3 : ℝ) ^ a.primeFactors.card * (3 : ℝ) ^ b.primeFactors.card) *
          ((Nat.lcm a b : ℝ) * (Nat.gcd a b : ℝ)) := by rw [hpow, ← hlg]
    _ = (Nat.lcm a b : ℝ) * (3 : ℝ) ^ a.primeFactors.card * (3 : ℝ) ^ b.primeFactors.card *
          (Nat.gcd a b : ℝ) := by ring

private lemma sum_divisors_eq_powerset {c : ℕ} (hc : Squarefree c) (f : ℕ → ℝ) :
    ∑ k ∈ c.divisors, f k = ∑ S ∈ c.primeFactors.powerset, f (∏ p ∈ S, p) := by
  symm
  refine Finset.sum_nbij (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hc.ne_zero⟩
    rw [← prod_primeFactors_eq_of_squarefree hc]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    dsimp only at heq
    have hpf : ∀ S ⊆ c.primeFactors, (∏ p ∈ S, p).primeFactors = S := by
      intro S hS
      ext q
      have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr
        (fun p hp => (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero)
      rw [Nat.mem_primeFactors]
      constructor
      · intro ⟨hq, hd, _⟩
        obtain ⟨p, hpS, hqp⟩ := hq.prime.exists_mem_finset_dvd hd
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS hpS)
        have : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp
        rwa [this]
      · intro hqS
        exact ⟨Nat.prime_of_mem_primeFactors (hS hqS), Finset.dvd_prod_of_mem _ hqS, hne⟩
    rw [← hpf S₁ hS₁, ← hpf S₂ hS₂, heq]
  · intro k hk
    simp only [Finset.mem_coe, Nat.mem_divisors] at hk
    have hk_sq : Squarefree k := hc.squarefree_of_dvd hk.1
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_powerset]
    exact ⟨k.primeFactors, Nat.primeFactors_mono hk.1 hc.ne_zero, prod_primeFactors_eq_of_squarefree hk_sq⟩

private lemma phiFun_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    phiFun (∏ p ∈ S, p) = ∏ p ∈ S, (((p : ℝ) - 3) / 3) := by
  unfold phiFun
  congr 1
  ext q
  have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  rw [Nat.mem_primeFactors]
  constructor
  · intro ⟨hq, hd, _⟩
    obtain ⟨p, hpS, hqp⟩ := hq.prime.exists_mem_finset_dvd hd
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hqp
    rwa [this]
  · intro hqS
    exact ⟨hS q hqS, Finset.dvd_prod_of_mem _ hqS, hne⟩

private lemma sum_divisors_phiFun {c : ℕ} (hc : Squarefree c) :
    ∑ k ∈ c.divisors, phiFun k = (gFun c)⁻¹ := by
  rw [sum_divisors_eq_powerset hc]
  have h1 : ∀ S ∈ c.primeFactors.powerset,
      phiFun (∏ p ∈ S, p) = ∏ p ∈ S, (((p : ℝ) - 3) / 3) := fun S hS =>
    phiFun_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp))
  rw [Finset.sum_congr rfl h1, ← Finset.prod_one_add]
  have h2 : ∏ p ∈ c.primeFactors, (1 + ((p : ℝ) - 3) / 3) =
      ∏ p ∈ c.primeFactors, ((p : ℝ) / 3) := by
    apply Finset.prod_congr rfl
    intro p _
    ring
  rw [h2, Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
      prod_primeFactors_eq_of_squarefree hc]
  unfold gFun
  rw [inv_div]

private lemma sum_divisors_inv_phiFun {d : ℕ} (hd : Squarefree d) (hcop : d.Coprime 6) :
    ∑ r ∈ d.divisors, (phiFun r)⁻¹ = (gFun d * phiFun d)⁻¹ := by
  rw [sum_divisors_eq_powerset hd]
  have h1 : ∀ S ∈ d.primeFactors.powerset,
      (phiFun (∏ p ∈ S, p))⁻¹ = ∏ p ∈ S, (3 / ((p : ℝ) - 3)) := by
    intro S hS
    rw [phiFun_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)),
        ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p _; rw [inv_div]
  rw [Finset.sum_congr rfl h1, ← Finset.prod_one_add]
  have h2 : ∏ p ∈ d.primeFactors, (1 + 3 / ((p : ℝ) - 3)) =
      ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 3)) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six (Nat.prime_of_mem_primeFactors hp)
      (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hcop)
    have hp3 : (p : ℝ) - 3 ≠ 0 := by
      have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      linarith
    field_simp
    ring
  rw [h2]
  have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_eq_of_squarefree hd]
  have h3 : (gFun d * phiFun d)⁻¹ = ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 3)) := by
    unfold gFun phiFun
    rw [hd_prod]
    have hprod : ((3 : ℝ) ^ d.primeFactors.card / ∏ p ∈ d.primeFactors, (p : ℝ)) *
        ∏ p ∈ d.primeFactors, (((p : ℝ) - 3) / 3) =
        ∏ p ∈ d.primeFactors, (((p : ℝ) - 3) / (p : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const]
      have h3ne : (3 : ℝ) ^ d.primeFactors.card ≠ 0 := by positivity
      have hpne : (∏ p ∈ d.primeFactors, (p : ℝ)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro p hp
        exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp
    rw [hprod, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p _; rw [inv_div]
  exact h3.symm

private lemma sum_mobius_between {k m : ℕ} (hm : Squarefree m) (hkm : k ∣ m) :
    ∑ d ∈ m.divisors.filter (fun d => k ∣ d), (-1 : ℝ) ^ (m / d).primeFactors.card =
      if m = k then 1 else 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hk0 : k ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hkm
  set q := m / k
  have hkq : k * q = m := Nat.mul_div_cancel' hkm
  have hq_sq : Squarefree q := hm.squarefree_of_dvd ⟨k, by rw [mul_comm, hkq]⟩
  have hbij : ∑ d ∈ m.divisors.filter (fun d => k ∣ d), (-1 : ℝ) ^ (m / d).primeFactors.card =
      ∑ t ∈ q.divisors, (-1 : ℝ) ^ t.primeFactors.card := by
    refine Finset.sum_nbij (fun d => m / d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, hq_sq.ne_zero⟩
      rcases hd.2 with ⟨u, rfl⟩
      have hdm : k * u ∣ k * q := by rw [hkq]; exact hd.1.1
      have huq : u ∣ q := (mul_dvd_mul_iff_left hk0).mp hdm
      rw [← hkq, Nat.mul_div_mul_left q u (Nat.pos_of_ne_zero hk0)]
      exact Nat.div_dvd_of_dvd huq
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      dsimp only at heq
      have hq1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd₁.1.1
      have hq2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd₂.1.1
      have hmd1 : m / d₁ ≠ 0 := fun h => hm0 (by simpa [h] using hq1.symm)
      rw [heq] at hq1
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by rwa [← heq])) (hq1.trans hq2.symm)
    · intro t ht
      simp only [Finset.mem_coe, Nat.mem_divisors] at ht
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨m / t, ⟨⟨Nat.div_dvd_of_dvd (dvd_trans ht.1 ⟨k, by rw [mul_comm, hkq]⟩), hm0⟩, ?_⟩, ?_⟩
      · rcases ht.1 with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        have ht0 : t ≠ 0 := ne_zero_of_dvd_ne_zero hq_sq.ne_zero ⟨u, hu⟩
        have : m = t * (k * u) := by rw [← hkq, hu]; ring
        rw [this, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ht0)]
      · have htm : t ∣ m := dvd_trans ht.1 ⟨k, by rw [mul_comm, hkq]⟩
        exact Nat.div_div_self htm hm0
  rw [hbij, sum_divisors_eq_powerset hq_sq]
  have hpf : ∀ S ∈ q.primeFactors.powerset,
      (-1 : ℝ) ^ (∏ p ∈ S, p).primeFactors.card = ∏ _p ∈ S, (-1 : ℝ) := by
    intro S hS
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
    have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS' p hp).ne_zero)
    have heq : (∏ p ∈ S, p).primeFactors = S := by
      ext r
      rw [Nat.mem_primeFactors]
      constructor
      · intro ⟨hr, hd, _⟩
        obtain ⟨p, hpS, hrp⟩ := hr.prime.exists_mem_finset_dvd hd
        have : r = p := (Nat.prime_dvd_prime_iff_eq hr (hS' p hpS)).mp hrp
        rwa [this]
      · intro hrS
        exact ⟨hS' r hrS, Finset.dvd_prod_of_mem _ hrS, hne⟩
    rw [heq, Finset.prod_const]
  rw [Finset.sum_congr rfl hpf, ← Finset.prod_one_add]
  by_cases hmk : m = k
  · subst hmk
    have hq1 : q = 1 := Nat.div_self (Nat.pos_of_ne_zero hk0)
    simp [hq1]
  · rw [if_neg hmk]
    have hqne1 : q ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hkq
      exact hmk hkq.symm
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hqne1
    have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq_sq.ne_zero⟩
    exact Finset.prod_eq_zero hmem (by ring)

private lemma selberg_triple_bound {D X r : ℕ} (hD : 1 ≤ D) (hDX : D < X) (hr : r = 2 ∨ r = 4) :
    ((tripleSet r X).card : ℝ) ≤
      ((X + 1 : ℕ) : ℝ) / (∑ k ∈ sieveSet D, (phiFun k)⁻¹) + (D : ℝ) ^ 4 := by
  set 𝒟 := sieveSet D
  set G : ℝ := ∑ k ∈ 𝒟, (phiFun k)⁻¹
  have h1𝒟 : 1 ∈ 𝒟 := mem_sieveSet_one hD
  have hG_pos : 0 < G := by
    have h1pos : 0 < (phiFun 1)⁻¹ := by simp [phiFun]
    have hle : (phiFun 1)⁻¹ ≤ G :=
      Finset.single_le_sum (fun k hk => le_of_lt (inv_pos.mpr (phiFun_pos (Finset.mem_filter.mp hk).2.2))) h1𝒟
    linarith
  let y : ℕ → ℝ := fun k => (-1 : ℝ) ^ k.primeFactors.card / (phiFun k * G)
  let lam : ℕ → ℝ := fun d => (gFun d)⁻¹ *
    ∑ k ∈ 𝒟.filter (fun k => d ∣ k), (-1 : ℝ) ^ (k / d).primeFactors.card * y k
  have hlam1 : lam 1 = 1 := by
    have hg1 : gFun 1 = 1 := by simp [gFun]
    have hfilt : 𝒟.filter (fun k => 1 ∣ k) = 𝒟 := by
      ext k; simp
    simp only [lam, hg1, inv_one, one_mul, hfilt, Nat.div_one, y]
    have hterm : ∀ k ∈ 𝒟, (-1 : ℝ) ^ k.primeFactors.card *
        ((-1 : ℝ) ^ k.primeFactors.card / (phiFun k * G)) = (phiFun k)⁻¹ / G := by
      intro k _
      have hsq : (-1 : ℝ) ^ k.primeFactors.card * (-1 : ℝ) ^ k.primeFactors.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ k.primeFactors.card * ((-1 : ℝ) ^ k.primeFactors.card / (phiFun k * G))
          = ((-1 : ℝ) ^ k.primeFactors.card * (-1 : ℝ) ^ k.primeFactors.card) / (phiFun k * G) := by ring
        _ = 1 / (phiFun k * G) := by rw [hsq]
        _ = (phiFun k)⁻¹ / G := by rw [one_div, mul_inv, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hG_pos.ne']
  -- Step A: upper bound tripleSet by Selberg quadratic form
  have hquad_le : ((tripleSet r X).card : ℝ) ≤
      ∑ n ∈ Finset.Icc X (2 * X),
        (∑ d ∈ 𝒟.filter (fun d => d ∣ n * (n + r) * (n + 6)), lam d) ^ 2 := by
    have hcard_eq : ((tripleSet r X).card : ℝ) = ∑ _n ∈ tripleSet r X, (1 : ℝ) := by simp
    rw [hcard_eq]
    have hsub : tripleSet r X ⊆ Finset.Icc X (2 * X) := Finset.filter_subset _ _
    calc ∑ _n ∈ tripleSet r X, (1 : ℝ)
        = ∑ n ∈ tripleSet r X,
            (∑ d ∈ 𝒟.filter (fun d => d ∣ n * (n + r) * (n + 6)), lam d) ^ 2 := by
          apply Finset.sum_congr rfl
          intro n hn
          have hn' := Finset.mem_filter.mp hn
          have hnX : X ≤ n := (Finset.mem_Icc.mp hn'.1).1
          have hfilt_eq : 𝒟.filter (fun d => d ∣ n * (n + r) * (n + 6)) = {1} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro ⟨hd𝒟, hddvd⟩
              by_contra hd1
              obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
              have hpD : p ≤ D := le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hd𝒟).1).1 hpd)
                (Finset.mem_Icc.mp (Finset.mem_filter.mp hd𝒟).1).2
              have hpdvd : p ∣ n * (n + r) * (n + 6) := dvd_trans hpd hddvd
              rcases hp.dvd_mul.mp hpdvd with h12 | h3
              · rcases hp.dvd_mul.mp h12 with h1 | h2
                · have := (Nat.prime_dvd_prime_iff_eq hp hn'.2.1).mp h1; omega
                · have := (Nat.prime_dvd_prime_iff_eq hp hn'.2.2.1).mp h2; omega
              · have := (Nat.prime_dvd_prime_iff_eq hp hn'.2.2.2).mp h3; omega
            · rintro rfl
              exact ⟨h1𝒟, one_dvd _⟩
          rw [hfilt_eq, Finset.sum_singleton, hlam1, one_pow]
      _ ≤ ∑ n ∈ Finset.Icc X (2 * X),
            (∑ d ∈ 𝒟.filter (fun d => d ∣ n * (n + r) * (n + 6)), lam d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  -- Step B: expand the square and swap sums
  have hexpand : ∑ n ∈ Finset.Icc X (2 * X),
        (∑ d ∈ 𝒟.filter (fun d => d ∣ n * (n + r) * (n + 6)), lam d) ^ 2 =
      ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ *
        (((Finset.Icc X (2 * X)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (n + r) * (n + 6))).card : ℝ) := by
    have hinner : ∀ n ∈ Finset.Icc X (2 * X),
        (∑ d ∈ 𝒟.filter (fun d => d ∣ n * (n + r) * (n + 6)), lam d) ^ 2 =
        ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, if Nat.lcm d₁ d₂ ∣ n * (n + r) * (n + 6) then lam d₁ * lam d₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul_sum]
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d₁ _
      by_cases h1 : d₁ ∣ n * (n + r) * (n + 6)
      · rw [if_pos h1]
        apply Finset.sum_congr rfl
        intro d₂ _
        by_cases h2 : d₂ ∣ n * (n + r) * (n + 6)
        · simp [h2, Nat.lcm_dvd h1 h2]
        · have hnot : ¬ Nat.lcm d₁ d₂ ∣ n * (n + r) * (n + 6) :=
            fun h => h2 (dvd_trans (Nat.dvd_lcm_right d₁ d₂) h)
          simp [h2, hnot]
      · rw [if_neg h1]
        symm
        apply Finset.sum_eq_zero
        intro d₂ _
        have hnot : ¬ Nat.lcm d₁ d₂ ∣ n * (n + r) * (n + 6) :=
          fun h => h1 (dvd_trans (Nat.dvd_lcm_left d₁ d₂) h)
        simp [hnot]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d₂ _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step C: separate main term and error term
  have hmain_err : ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ *
        (((Finset.Icc X (2 * X)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (n + r) * (n + 6))).card : ℝ) ≤
      ((X + 1 : ℕ) : ℝ) * (∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * gFun (Nat.lcm d₁ d₂)) +
      ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, |lam d₁| * |lam d₂| * (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d₁ hd₁
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d₂ hd₂
    have hsq1 := (Finset.mem_filter.mp hd₁).2.1
    have hsq2 := (Finset.mem_filter.mp hd₂).2.1
    have hc1 := (Finset.mem_filter.mp hd₁).2.2
    have hc2 := (Finset.mem_filter.mp hd₂).2.2
    have happrox := count_dvd_approx (X := X) (squarefree_lcm_of_squarefree hsq1 hsq2)
      (coprime_six_lcm hc1 hc2) hr
    set N := (((Finset.Icc X (2 * X)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (n + r) * (n + 6))).card : ℝ)
    set M := ((X + 1 : ℕ) : ℝ) * gFun (Nat.lcm d₁ d₂)
    set E := (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card
    have hdiff : |lam d₁ * lam d₂ * (N - M)| ≤ |lam d₁| * |lam d₂| * E := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left happrox (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hle := (abs_le.mp hdiff).2
    linarith
  -- Step D: diagonalize the main quadratic form
  have hdiag_y : ∀ k ∈ 𝒟, ∑ d ∈ 𝒟.filter (fun d => k ∣ d), lam d * gFun d = y k := by
    intro k hk
    have hrewrite : ∀ d ∈ 𝒟.filter (fun d => k ∣ d),
        lam d * gFun d = ∑ m ∈ 𝒟.filter (fun m => d ∣ m), (-1 : ℝ) ^ (m / d).primeFactors.card * y m := by
      intro d hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
      have hgne : gFun d ≠ 0 := (gFun_pos hdpos).ne'
      simp only [lam]
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hgne, one_mul]
    rw [Finset.sum_congr rfl hrewrite]
    have hswap : ∑ d ∈ 𝒟.filter (fun d => k ∣ d),
          ∑ m ∈ 𝒟.filter (fun m => d ∣ m), (-1 : ℝ) ^ (m / d).primeFactors.card * y m =
        ∑ m ∈ 𝒟.filter (fun m => k ∣ m),
          (∑ d ∈ m.divisors.filter (fun d => k ∣ d), (-1 : ℝ) ^ (m / d).primeFactors.card) * y m := by
      trans ∑ d ∈ 𝒟.filter (fun d => k ∣ d),
          ∑ m ∈ 𝒟.filter (fun m => k ∣ m), if d ∣ m then (-1 : ℝ) ^ (m / d).primeFactors.card * y m else 0
      · apply Finset.sum_congr rfl
        intro d hd
        rw [← Finset.sum_filter]
        congr 1
        ext m
        simp only [Finset.mem_filter]
        have hkd := (Finset.mem_filter.mp hd).2
        constructor
        · intro ⟨hm, hdm⟩; exact ⟨⟨hm, dvd_trans hkd hdm⟩, hdm⟩
        · intro ⟨⟨hm, _⟩, hdm⟩; exact ⟨hm, hdm⟩
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.sum_mul, ← Finset.sum_filter]
        congr 1
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        have hm𝒟 := (Finset.mem_filter.mp hm).1
        have hmIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm𝒟).1
        have hm_sq := (Finset.mem_filter.mp hm𝒟).2.1
        have hm_cop := (Finset.mem_filter.mp hm𝒟).2.2
        constructor
        · rintro ⟨⟨_, hkd⟩, hdm⟩
          exact ⟨⟨hdm, hm_sq.ne_zero⟩, hkd⟩
        · rintro ⟨⟨hdm, _⟩, hkd⟩
          have hdpos : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm_sq.ne_zero hdm)
          have hdle : d ≤ D := le_trans (Nat.le_of_dvd (by omega) hdm) hmIcc.2
          have hd𝒟 : d ∈ 𝒟 := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩, hm_sq.squarefree_of_dvd hdm,
             Nat.Coprime.coprime_dvd_left hdm hm_cop⟩
          exact ⟨⟨hd𝒟, hkd⟩, hdm⟩
    rw [hswap]
    have heval : ∀ m ∈ 𝒟.filter (fun m => k ∣ m),
        (∑ d ∈ m.divisors.filter (fun d => k ∣ d), (-1 : ℝ) ^ (m / d).primeFactors.card) * y m =
        if m = k then y k else 0 := by
      intro m hm
      rw [sum_mobius_between (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2.1 (Finset.mem_filter.mp hm).2]
      split_ifs with h
      · subst h; ring
      · ring
    rw [Finset.sum_congr rfl heval, Finset.sum_ite_eq']
    simp [hk]
  have hmain_val : ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * gFun (Nat.lcm d₁ d₂) = G⁻¹ := by
    have hrew : ∀ d₁ ∈ 𝒟, ∀ d₂ ∈ 𝒟,
        lam d₁ * lam d₂ * gFun (Nat.lcm d₁ d₂) =
        ∑ k ∈ (Nat.gcd d₁ d₂).divisors, phiFun k * (lam d₁ * gFun d₁) * (lam d₂ * gFun d₂) := by
      intro d₁ hd₁ d₂ hd₂
      have h1 := (Finset.mem_filter.mp hd₁).2.1
      have h2 := (Finset.mem_filter.mp hd₂).2.1
      have hgcd_sq : Squarefree (Nat.gcd d₁ d₂) := h1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
      rw [gFun_lcm h1.ne_zero h2.ne_zero, div_eq_mul_inv, ← sum_divisors_phiFun hgcd_sq,
          Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hstep1 : ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * gFun (Nat.lcm d₁ d₂) =
        ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, ∑ k ∈ 𝒟,
          if k ∣ d₁ ∧ k ∣ d₂ then phiFun k * (lam d₁ * gFun d₁) * (lam d₂ * gFun d₂) else 0 := by
      apply Finset.sum_congr rfl
      intro d₁ hd₁
      apply Finset.sum_congr rfl
      intro d₂ hd₂
      rw [hrew d₁ hd₁ d₂ hd₂, ← Finset.sum_filter]
      congr 1
      ext k
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      have hd1Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1
      have hd1_sq := (Finset.mem_filter.mp hd₁).2.1
      have hd1_cop := (Finset.mem_filter.mp hd₁).2.2
      constructor
      · rintro ⟨⟨hk1, hk2⟩, _⟩
        have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd1_sq.ne_zero hk1)
        have hkle : k ≤ D := le_trans (Nat.le_of_dvd (by omega) hk1) hd1Icc.2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkpos, hkle⟩,
          hd1_sq.squarefree_of_dvd hk1, Nat.Coprime.coprime_dvd_left hk1 hd1_cop⟩, hk1, hk2⟩
      · rintro ⟨_, hk1, hk2⟩
        exact ⟨⟨hk1, hk2⟩, Nat.gcd_ne_zero_left hd1_sq.ne_zero⟩
    rw [hstep1]
    trans ∑ k ∈ 𝒟, phiFun k * (∑ d₁ ∈ 𝒟.filter (fun d => k ∣ d), lam d₁ * gFun d₁) *
        (∑ d₂ ∈ 𝒟.filter (fun d => k ∣ d), lam d₂ * gFun d₂)
    · trans ∑ d₁ ∈ 𝒟, ∑ k ∈ 𝒟, ∑ d₂ ∈ 𝒟,
          if k ∣ d₁ ∧ k ∣ d₂ then phiFun k * (lam d₁ * gFun d₁) * (lam d₂ * gFun d₂) else 0
      · apply Finset.sum_congr rfl; intro d₁ _; exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        have hrhs : phiFun k * (∑ d₁ ∈ 𝒟.filter (fun d => k ∣ d), lam d₁ * gFun d₁) *
            (∑ d₂ ∈ 𝒟.filter (fun d => k ∣ d), lam d₂ * gFun d₂) =
            ∑ d₁ ∈ 𝒟.filter (fun d => k ∣ d), ∑ d₂ ∈ 𝒟.filter (fun d => k ∣ d),
              phiFun k * (lam d₁ * gFun d₁) * (lam d₂ * gFun d₂) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hrhs]
        simp only [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d₁ _
        by_cases h1 : k ∣ d₁
        · rw [if_pos h1]
          apply Finset.sum_congr rfl
          intro d₂ _
          by_cases h2 : k ∣ d₂ <;> simp [h1, h2]
        · rw [if_neg h1]
          apply Finset.sum_eq_zero
          intro d₂ _
          simp [h1]
    · have hcongr : ∀ k ∈ 𝒟, phiFun k * (∑ d₁ ∈ 𝒟.filter (fun d => k ∣ d), lam d₁ * gFun d₁) *
          (∑ d₂ ∈ 𝒟.filter (fun d => k ∣ d), lam d₂ * gFun d₂) = (phiFun k)⁻¹ / G ^ 2 := by
        intro k hk
        rw [hdiag_y k hk]
        simp only [y]
        have hpne : phiFun k ≠ 0 := (phiFun_pos (Finset.mem_filter.mp hk).2.2).ne'
        have hsq : (-1 : ℝ) ^ k.primeFactors.card * (-1 : ℝ) ^ k.primeFactors.card = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hGne : G ≠ 0 := hG_pos.ne'
        field_simp
        nlinarith [hsq]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_div]
      change G / G ^ 2 = G⁻¹
      have hGne : G ≠ 0 := hG_pos.ne'
      field_simp
  -- Step E: |lam d| ≤ 1 for all d ∈ 𝒟
  have hlam_le : ∀ d ∈ 𝒟, |lam d| ≤ 1 := by
    intro d hd
    have hdIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hd_sq := (Finset.mem_filter.mp hd).2.1
    have hd_cop := (Finset.mem_filter.mp hd).2.2
    have hd_pos : 0 < d := hdIcc.1
    set Q := 𝒟.filter (fun q => q ≤ D / d ∧ d.Coprime q)
    have hlam_eq : lam d = (-1 : ℝ) ^ d.primeFactors.card / (gFun d * phiFun d * G) *
        ∑ q ∈ Q, (phiFun q)⁻¹ := by
      simp only [lam]
      have hbij : ∑ k ∈ 𝒟.filter (fun k => d ∣ k), (-1 : ℝ) ^ (k / d).primeFactors.card * y k =
          (-1 : ℝ) ^ d.primeFactors.card / (phiFun d * G) * ∑ q ∈ Q, (phiFun q)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun k => k / d) ?_ ?_ ?_ ?_
        · intro k hk
          have hk𝒟 := (Finset.mem_filter.mp hk).1
          have hdk := (Finset.mem_filter.mp hk).2
          have hkIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk𝒟).1
          have hk_sq := (Finset.mem_filter.mp hk𝒟).2.1
          have hk_cop := (Finset.mem_filter.mp hk𝒟).2.2
          have hkd : d * (k / d) = k := Nat.mul_div_cancel' hdk
          have hq_sq : Squarefree (k / d) := hk_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdk)
          have hq_cop6 : (k / d).Coprime 6 := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdk) hk_cop
          have hq_pos : 1 ≤ k / d := Nat.pos_of_ne_zero hq_sq.ne_zero
          have hq_le : k / d ≤ D / d := Nat.div_le_div_right hkIcc.2
          have hq_leD : k / d ≤ D := le_trans hq_le (Nat.div_le_self D d)
          have hdq_cop : d.Coprime (k / d) := by
            by_contra hnc
            rw [Nat.Coprime] at hnc
            obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
            have hpp : p * p ∣ k := by
              rw [← hkd]
              exact mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_left _ _))
                (dvd_trans hpg (Nat.gcd_dvd_right _ _))
            exact hp.prime.not_isUnit (hk_sq p hpp)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pos, hq_leD⟩,
            hq_sq, hq_cop6⟩, hq_le, hdq_cop⟩
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' hk₁.2
          have h2 := Nat.mul_div_cancel' hk₂.2
          rw [← h1, ← h2, heq]
        · intro q hq
          simp only [Finset.mem_coe] at hq
          have hq𝒟 := (Finset.mem_filter.mp hq).1
          have hqle := (Finset.mem_filter.mp hq).2.1
          have hdq := (Finset.mem_filter.mp hq).2.2
          have hqIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hq𝒟).1
          have hq_sq := (Finset.mem_filter.mp hq𝒟).2.1
          have hq_cop6 := (Finset.mem_filter.mp hq𝒟).2.2
          have hmul_le : d * q ≤ D := le_trans (Nat.mul_le_mul_left d hqle) (Nat.mul_div_le D d)
          have hmul_pos : 1 ≤ d * q := Nat.mul_pos hd_pos hqIcc.1
          have hmul_sq : Squarefree (d * q) := (Nat.squarefree_mul hdq).mpr ⟨hd_sq, hq_sq⟩
          have hmul_cop6 : (d * q).Coprime 6 := hd_cop.mul_left hq_cop6
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter]
          refine ⟨d * q, ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩, hmul_sq, hmul_cop6⟩, dvd_mul_right d q⟩,
            Nat.mul_div_cancel_left q hd_pos⟩
        · intro k hk
          have hk𝒟 := (Finset.mem_filter.mp hk).1
          have hdk := (Finset.mem_filter.mp hk).2
          have hk_sq := (Finset.mem_filter.mp hk𝒟).2.1
          have hkd : d * (k / d) = k := Nat.mul_div_cancel' hdk
          have hq0 : k / d ≠ 0 := (hk_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdk)).ne_zero
          have hdq : d.Coprime (k / d) := by
            by_contra hnc
            rw [Nat.Coprime] at hnc
            obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
            have hpp : p * p ∣ k := by
              rw [← hkd]
              exact mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_left _ _))
                (dvd_trans hpg (Nat.gcd_dvd_right _ _))
            exact hp.prime.not_isUnit (hk_sq p hpp)
          have hdisj : Disjoint d.primeFactors (k / d).primeFactors := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            have : p ∣ Nat.gcd d (k / d) := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h2)
            rw [hdq.gcd_eq_one] at this
            exact (Nat.prime_of_mem_primeFactors h1).not_dvd_one this
          have hcard : k.primeFactors.card = d.primeFactors.card + (k / d).primeFactors.card := by
            conv_lhs => rw [← hkd]
            rw [Nat.primeFactors_mul hd_sq.ne_zero hq0, Finset.card_union_of_disjoint hdisj]
          have hphi : phiFun k = phiFun d * phiFun (k / d) := by
            conv_lhs => rw [← hkd]
            exact phiFun_mul hd_sq.ne_zero hq0 hdq
          have hsq1 : (-1 : ℝ) ^ (k / d).primeFactors.card * (-1 : ℝ) ^ (k / d).primeFactors.card = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          simp only [y]
          rw [hcard, pow_add, hphi]
          have hpd : phiFun d ≠ 0 := (phiFun_pos hd_cop).ne'
          have hpq : phiFun (k / d) ≠ 0 := (phiFun_pos (Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdk) (Finset.mem_filter.mp hk𝒟).2.2)).ne'
          have hGne : G ≠ 0 := hG_pos.ne'
          field_simp
          nlinarith [hsq1]
      rw [hbij]
      ring
    -- Lower bound G via r * q ∈ 𝒟 for r ∣ d and q ∈ Q
    have hprod_le_G : (∑ r ∈ d.divisors, (phiFun r)⁻¹) * (∑ q ∈ Q, (phiFun q)⁻¹) ≤ G := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      calc ∑ x ∈ d.divisors ×ˢ Q, (phiFun x.1)⁻¹ * (phiFun x.2)⁻¹
          = ∑ x ∈ d.divisors ×ˢ Q, (phiFun (x.1 * x.2))⁻¹ := by
            apply Finset.sum_congr rfl
            intro ⟨r, q⟩ hxq
            rw [Finset.mem_product, Nat.mem_divisors] at hxq
            have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hd_sq.ne_zero hxq.1.1
            have hq0 : q ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hxq.2).1).2.1.ne_zero
            have hrq : r.Coprime q := Nat.Coprime.coprime_dvd_left hxq.1.1 (Finset.mem_filter.mp hxq.2).2.2
            rw [phiFun_mul hr0 hq0 hrq, mul_inv]
        _ ≤ ∑ m ∈ 𝒟, (phiFun m)⁻¹ := by
            have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ↑(d.divisors ×ˢ Q) := by
              intro ⟨r₁, q₁⟩ h₁ ⟨r₂, q₂⟩ h₂ heq
              rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
              dsimp only at heq
              have hr1 : r₁ ∣ d := h₁.1.1
              have hr2 : r₂ ∣ d := h₂.1.1
              have hq1 : d.Coprime q₁ := (Finset.mem_filter.mp h₁.2).2.2
              have hq2 : d.Coprime q₂ := (Finset.mem_filter.mp h₂.2).2.2
              have hg1 : Nat.gcd (r₁ * q₁) d = r₁ := by
                rw [Nat.gcd_comm, mul_comm, hq1.symm.gcd_mul_left_cancel_right, Nat.gcd_comm, Nat.gcd_eq_left hr1]
              have hg2 : Nat.gcd (r₂ * q₂) d = r₂ := by
                rw [Nat.gcd_comm, mul_comm, hq2.symm.gcd_mul_left_cancel_right, Nat.gcd_comm, Nat.gcd_eq_left hr2]
              have hr_eq : r₁ = r₂ := by rw [← hg1, heq, hg2]
              have hr1_pos : 0 < r₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_sq.ne_zero hr1)
              have hq_eq : q₁ = q₂ := Nat.eq_of_mul_eq_mul_left hr1_pos (by simpa [hr_eq] using heq)
              exact Prod.ext hr_eq hq_eq
            rw [← Finset.sum_image (f := fun m => (phiFun m)⁻¹) hinj]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm
              rcases Finset.mem_image.mp hm with ⟨⟨r, q⟩, hxq, rfl⟩
              rw [Finset.mem_product, Nat.mem_divisors] at hxq
              have hr_le : r ≤ d := Nat.le_of_dvd hd_pos hxq.1.1
              have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_sq.ne_zero hxq.1.1)
              have hq𝒟 := (Finset.mem_filter.mp hxq.2).1
              have hq_le : q ≤ D / d := (Finset.mem_filter.mp hxq.2).2.1
              have hdq := (Finset.mem_filter.mp hxq.2).2.2
              have hq_pos : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq𝒟).1).1
              have hmul_le : r * q ≤ D := le_trans (Nat.mul_le_mul_right q hr_le)
                (le_trans (Nat.mul_le_mul_left d hq_le) (Nat.mul_div_le D d))
              have hr_sq : Squarefree r := hd_sq.squarefree_of_dvd hxq.1.1
              have hq_sq : Squarefree q := (Finset.mem_filter.mp hq𝒟).2.1
              have hrq : r.Coprime q := Nat.Coprime.coprime_dvd_left hxq.1.1 hdq
              have hr_cop6 : r.Coprime 6 := Nat.Coprime.coprime_dvd_left hxq.1.1 hd_cop
              have hq_cop6 : q.Coprime 6 := (Finset.mem_filter.mp hq𝒟).2.2
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr_pos hq_pos, hmul_le⟩,
                (Nat.squarefree_mul hrq).mpr ⟨hr_sq, hq_sq⟩, hr_cop6.mul_left hq_cop6⟩
            · intro m hm _
              exact le_of_lt (inv_pos.mpr (phiFun_pos (Finset.mem_filter.mp hm).2.2))
    rw [sum_divisors_inv_phiFun hd_sq hd_cop] at hprod_le_G
    have hdenom_pos : 0 < gFun d * phiFun d * G :=
      mul_pos (mul_pos (gFun_pos hd_pos) (phiFun_pos hd_cop)) hG_pos
    have hQ_nn : 0 ≤ ∑ q ∈ Q, (phiFun q)⁻¹ :=
      Finset.sum_nonneg (fun q hq => le_of_lt (inv_pos.mpr (phiFun_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2)))
    rw [hlam_eq, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hdenom_pos,
        abs_of_nonneg hQ_nn, one_div, inv_mul_le_iff₀ hdenom_pos, mul_one]
    have hgp_pos : 0 < gFun d * phiFun d := mul_pos (gFun_pos hd_pos) (phiFun_pos hd_cop)
    rw [inv_mul_le_iff₀ hgp_pos] at hprod_le_G
    exact hprod_le_G
  -- Step F: error term ≤ D^4
  have herr_le : ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟,
        |lam d₁| * |lam d₂| * (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card ≤ (D : ℝ) ^ 4 := by
    have h3_le : ∀ d ∈ 𝒟, (3 : ℝ) ^ d.primeFactors.card ≤ (D : ℝ) := by
      intro d hd
      have hd_sq := (Finset.mem_filter.mp hd).2.1
      have hd_cop := (Finset.mem_filter.mp hd).2.2
      have hd_le : d ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, prod_primeFactors_eq_of_squarefree hd_sq]
      have hprod : (3 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by
        rw [hd_prod, ← Finset.prod_const]
        apply Finset.prod_le_prod (fun _ _ => by norm_num)
        intro p hp
        have hp5 := prime_ge_five_of_coprime_six (Nat.prime_of_mem_primeFactors hp)
          (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hd_cop)
        have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        linarith
      exact le_trans hprod (by exact_mod_cast hd_le)
    have hcard_le : (𝒟.card : ℝ) ≤ (D : ℝ) := by
      have : 𝒟.card ≤ (Finset.Icc 1 D).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at this
      have : 𝒟.card ≤ D := by omega
      exact_mod_cast this
    calc ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, |lam d₁| * |lam d₂| * (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card
        ≤ ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, (1 : ℝ) * 1 * ((D : ℝ) * (D : ℝ)) := by
          apply Finset.sum_le_sum
          intro d₁ hd₁
          apply Finset.sum_le_sum
          intro d₂ hd₂
          have h1 := (Finset.mem_filter.mp hd₁).2.1.ne_zero
          have h2 := (Finset.mem_filter.mp hd₂).2.1.ne_zero
          have hlcm_card : (Nat.lcm d₁ d₂).primeFactors.card ≤ d₁.primeFactors.card + d₂.primeFactors.card := by
            have := primeFactors_lcm_card_add_gcd h1 h2; omega
          have h3lcm : (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card ≤ (D : ℝ) * (D : ℝ) := by
            calc (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card
                ≤ (3 : ℝ) ^ (d₁.primeFactors.card + d₂.primeFactors.card) :=
                  pow_le_pow_right₀ (by norm_num) hlcm_card
              _ = (3 : ℝ) ^ d₁.primeFactors.card * (3 : ℝ) ^ d₂.primeFactors.card := pow_add _ _ _
              _ ≤ (D : ℝ) * (D : ℝ) := mul_le_mul (h3_le d₁ hd₁) (h3_le d₂ hd₂) (by positivity) (Nat.cast_nonneg _)
          exact mul_le_mul (mul_le_mul (hlam_le d₁ hd₁) (hlam_le d₂ hd₂) (abs_nonneg _) zero_le_one)
            h3lcm (by positivity) (by norm_num)
      _ = (𝒟.card : ℝ) * (𝒟.card : ℝ) * ((D : ℝ) * (D : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (D : ℝ) * (D : ℝ) * ((D : ℝ) * (D : ℝ)) := by
          gcongr
      _ = (D : ℝ) ^ 4 := by ring
  -- Combine all steps
  calc ((tripleSet r X).card : ℝ)
      ≤ ∑ n ∈ Finset.Icc X (2 * X),
          (∑ d ∈ 𝒟.filter (fun d => d ∣ n * (n + r) * (n + 6)), lam d) ^ 2 := hquad_le
    _ = ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ *
          (((Finset.Icc X (2 * X)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (n + r) * (n + 6))).card : ℝ) := hexpand
    _ ≤ ((X + 1 : ℕ) : ℝ) * (∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, lam d₁ * lam d₂ * gFun (Nat.lcm d₁ d₂)) +
        ∑ d₁ ∈ 𝒟, ∑ d₂ ∈ 𝒟, |lam d₁| * |lam d₂| * (3 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card := hmain_err
    _ ≤ ((X + 1 : ℕ) : ℝ) * G⁻¹ + (D : ℝ) ^ 4 := by
        rw [hmain_val]
        linarith
    _ = ((X + 1 : ℕ) : ℝ) / G + (D : ℝ) ^ 4 := by rw [div_eq_mul_inv]

/-! ### Part 5: Elementary lower bound `G(m^3) ≥ (1/216) * (log (m/6 + 1))^3` -/

private def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma factorization_le_self_of_pos (a p : ℕ) : a.factorization p ≤ a := by
  by_cases h0 : a.factorization p = 0
  · omega
  · have ha0 : a ≠ 0 := by intro h; subst h; simp at h0
    have hpm : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr h0
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have h1 : a.factorization p < 2 ^ a.factorization p := Nat.lt_two_pow_self
    have h2 : 2 ^ a.factorization p ≤ p ^ a.factorization p := Nat.pow_le_pow_left hp.two_le _
    have h3 : p ^ a.factorization p ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (Nat.ordProj_dvd a p)
    omega

private lemma primeFactors_rad (n : ℕ) : (rad n).primeFactors = n.primeFactors := by
  unfold rad
  ext q
  have hne : (∏ p ∈ n.primeFactors, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [Nat.mem_primeFactors]
  constructor
  · intro ⟨hq, hd, _⟩
    obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd hd
    have : q = p := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hp)).mp hqp
    rwa [this]
  · intro hq
    exact ⟨Nat.prime_of_mem_primeFactors hq, Finset.dvd_prod_of_mem _ hq, hne⟩

private lemma rad_mem_sieveSet {a b c m : ℕ} (ha : a ∈ (Finset.Icc 1 m).filter (fun x => x.Coprime 6))
    (hb : b ∈ (Finset.Icc 1 m).filter (fun x => x.Coprime 6))
    (hc : c ∈ (Finset.Icc 1 m).filter (fun x => x.Coprime 6)) :
    rad (a * b * c) ∈ sieveSet (m ^ 3) := by
  have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
  have hcI := Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1
  have hprod_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos haI.1 hbI.1) hcI.1
  have hprod_le : a * b * c ≤ m ^ 3 := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul haI.2 hbI.2) hcI.2
  have hrad_dvd : rad (a * b * c) ∣ a * b * c := by
    unfold rad
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hprod_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have h1 : 1 ≤ (a * b * c).factorization p :=
      (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hprod_pos.ne' |>.mp
        (Nat.dvd_of_mem_primeFactors hp)
    simpa [pow_one] using Nat.pow_dvd_pow p h1
  have hrad_pos : 1 ≤ rad (a * b * c) :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hprod_pos.ne' hrad_dvd)
  have hrad_le : rad (a * b * c) ≤ m ^ 3 := le_trans (Nat.le_of_dvd hprod_pos hrad_dvd) hprod_le
  have hrad_sq : Squarefree (rad (a * b * c)) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    unfold rad at hpp
    have hnd : ¬ p * p ∣ ∏ q ∈ (a * b * c).primeFactors, q := by
      intro hd
      by_cases hmem : p ∈ (a * b * c).primeFactors
      · rw [← Finset.mul_prod_erase _ _ hmem] at hd
        have hd2 : p ∣ ∏ q ∈ (a * b * c).primeFactors.erase p, q :=
          (mul_dvd_mul_iff_left hp.ne_zero).mp hd
        obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hd2
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
        exact (Finset.ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq).symm
      · have hd1 : p ∣ ∏ q ∈ (a * b * c).primeFactors, q := dvd_trans (dvd_mul_right p p) hd
        obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hd1
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        exact hmem (((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq).symm ▸ hq)
    exact hnd hpp
  have hcop : (a * b * c).Coprime 6 :=
    ((Finset.mem_filter.mp ha).2.mul_left (Finset.mem_filter.mp hb).2).mul_left (Finset.mem_filter.mp hc).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad_pos, hrad_le⟩, hrad_sq,
    Nat.Coprime.coprime_dvd_left hrad_dvd hcop⟩

private lemma prime_cube_geom_le {p E : ℕ} [NeZero E] (hp5 : 5 ≤ p) :
    ∑ t ∈ ((Finset.univ : Finset (Fin E × Fin E × Fin E)).erase (0, 0, 0)),
      ((p : ℝ) ^ (t.1.val + t.2.1.val + t.2.2.val))⁻¹ ≤ 3 / ((p : ℝ) - 3) := by
  have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have h0mem : ((0 : Fin E), (0 : Fin E), (0 : Fin E)) ∈
      (Finset.univ : Finset (Fin E × Fin E × Fin E)) := Finset.mem_univ _
  have hsum_erase : ∑ t ∈ ((Finset.univ : Finset (Fin E × Fin E × Fin E)).erase (0, 0, 0)),
        ((p : ℝ) ^ (t.1.val + t.2.1.val + t.2.2.val))⁻¹ =
      (∑ t : Fin E × Fin E × Fin E, ((p : ℝ) ^ (t.1.val + t.2.1.val + t.2.2.val))⁻¹) - 1 := by
    have := Finset.add_sum_erase (Finset.univ : Finset (Fin E × Fin E × Fin E))
      (fun t : Fin E × Fin E × Fin E => ((p : ℝ) ^ (t.1.val + t.2.1.val + t.2.2.val))⁻¹) h0mem
    simp only [Fin.val_zero, add_zero, pow_zero, inv_one] at this
    linarith
  rw [hsum_erase]
  have hcube : ∑ t : Fin E × Fin E × Fin E, ((p : ℝ) ^ (t.1.val + t.2.1.val + t.2.2.val))⁻¹ =
      (∑ i ∈ Finset.range E, ((p : ℝ)⁻¹) ^ i) ^ 3 := by
    have h1 : ∀ t : Fin E × Fin E × Fin E,
        ((p : ℝ) ^ (t.1.val + t.2.1.val + t.2.2.val))⁻¹ =
        ((p : ℝ)⁻¹) ^ t.1.val * (((p : ℝ)⁻¹) ^ t.2.1.val * ((p : ℝ)⁻¹) ^ t.2.2.val) := by
      intro t; rw [pow_add, pow_add, mul_inv, mul_inv, inv_pow, inv_pow, inv_pow]; ring
    simp_rw [h1, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
    ring
  rw [hcube]
  have hgeom : ∑ i ∈ Finset.range E, ((p : ℝ)⁻¹) ^ i ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [geom_sum_eq (by
      have : (1 : ℝ) < (p : ℝ) := by linarith
      exact (inv_lt_one_of_one_lt₀ this).ne)]
    have h1 : (1 : ℝ) - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      field_simp
    rw [show (((p : ℝ)⁻¹) ^ E - 1) / ((p : ℝ)⁻¹ - 1) = (1 - ((p : ℝ)⁻¹) ^ E) / (1 - (p : ℝ)⁻¹) by
      rw [← neg_div_neg_eq]; ring_nf]
    rw [h1, div_div_eq_mul_div, mul_comm]
    have hpow_nn : (0 : ℝ) ≤ ((p : ℝ)⁻¹) ^ E := by positivity
    have hpm1 : 0 < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff_of_pos_right hpm1]
    nlinarith
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range E, ((p : ℝ)⁻¹) ^ i :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  calc (∑ i ∈ Finset.range E, ((p : ℝ)⁻¹) ^ i) ^ 3 - 1
      ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 - 1 := by
        gcongr
    _ ≤ 3 / ((p : ℝ) - 3) := by
        have hpm1 : 0 < (p : ℝ) - 1 := by linarith
        have hpm3 : 0 < (p : ℝ) - 3 := by linarith
        rw [div_pow, sub_le_iff_le_add, div_le_iff₀ (pow_pos hpm1 3)]
        have hmul : (3 / ((p : ℝ) - 3) + 1) * ((p : ℝ) - 1) ^ 3 =
            ((p : ℝ) * ((p : ℝ) - 1) ^ 3) / ((p : ℝ) - 3) := by
          field_simp; ring
        rw [hmul, le_div_iff₀ hpm3]
        nlinarith

private lemma primeFactors_div_ordProj {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) :
    (a / p ^ a.factorization p).primeFactors = a.primeFactors.erase p := by
  have hdiv : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
  have hq0 : a / p ^ a.factorization p ≠ 0 :=
    fun h => ha (by have := Nat.mul_div_cancel' hdiv; rw [h, mul_zero] at this; exact this.symm)
  have hndvd : ¬ p ∣ a / p ^ a.factorization p := Nat.not_dvd_ordCompl hp ha
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_erase, ha, hq0, ne_eq, not_false_eq_true, and_true]
  constructor
  · intro ⟨hq, hqd⟩
    refine ⟨fun h => hndvd (h ▸ hqd), hq, dvd_trans hqd (Nat.div_dvd_of_dvd hdiv)⟩
  · intro ⟨hqp, hq, hqa⟩
    refine ⟨hq, ?_⟩
    have hcop : q.Coprime (p ^ a.factorization p) :=
      (hq.coprime_iff_not_dvd.mpr (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd))).pow_right _
    have hmul : p ^ a.factorization p * (a / p ^ a.factorization p) = a := Nat.mul_div_cancel' hdiv
    rw [← hmul] at hqa
    exact hcop.dvd_of_dvd_mul_left hqa

private lemma fiber_sum_primeFactors_le (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) :
    ∑ x ∈ ((Finset.Icc 1 m).filter (fun x => x.Coprime 6) ×ˢ
        ((Finset.Icc 1 m).filter (fun x => x.Coprime 6) ×ˢ
         (Finset.Icc 1 m).filter (fun x => x.Coprime 6))).filter
        (fun x => (x.1 * x.2.1 * x.2.2).primeFactors = S),
      ((x.1 : ℝ) * x.2.1 * x.2.2)⁻¹ ≤ ∏ p ∈ S, (3 / ((p : ℝ) - 3)) := by
  set A := (Finset.Icc 1 m).filter (fun x => x.Coprime 6)
  set T := A ×ˢ (A ×ˢ A)
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : T.filter (fun x => (x.1 * x.2.1 * x.2.2).primeFactors = ∅) ⊆ {(1, 1, 1)} := by
      intro ⟨a, b, c⟩ hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_singleton]
      have hxT := hx.1
      rw [Finset.mem_product, Finset.mem_product] at hxT
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxT.1).1).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxT.2.1).1).1
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxT.2.2).1).1
      have hprod1 : a * b * c = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hmem : p ∈ (a * b * c).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hpd, by positivity⟩
        rw [hx.2] at hmem
        exact Finset.notMem_empty p hmem
      have hab : a * b = 1 := (mul_eq_one.mp hprod1).1
      have hc : c = 1 := (mul_eq_one.mp hprod1).2
      have ha : a = 1 := (mul_eq_one.mp hab).1
      have hb : b = 1 := (mul_eq_one.mp hab).2
      simp [ha, hb, hc]
    calc ∑ x ∈ T.filter (fun x => (x.1 * x.2.1 * x.2.2).primeFactors = ∅),
            ((x.1 : ℝ) * x.2.1 * x.2.2)⁻¹
        ≤ ∑ x ∈ ({(1, 1, 1)} : Finset (ℕ × ℕ × ℕ)), ((x.1 : ℝ) * x.2.1 * x.2.2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have hp_prime : p.Prime := (hS p (Finset.mem_insert_self p S)).1
    have hp5 : 5 ≤ p := (hS p (Finset.mem_insert_self p S)).2
    have hS' : ∀ q ∈ S, q.Prime ∧ 5 ≤ q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set E := m + 1
    have : NeZero E := ⟨Nat.succ_ne_zero m⟩
    set S_E : Finset (Fin E × Fin E × Fin E) :=
      (Finset.univ : Finset (Fin E × Fin E × Fin E)).erase (0, 0, 0)
    set F_ins := T.filter (fun x => (x.1 * x.2.1 * x.2.2).primeFactors = insert p S)
    set F_S := T.filter (fun x => (x.1 * x.2.1 * x.2.2).primeFactors = S)
    let ψ : (ℕ × ℕ × ℕ) → (Fin E × Fin E × Fin E) × (ℕ × ℕ × ℕ) := fun x =>
      ((⟨x.1.factorization p % E, Nat.mod_lt _ (Nat.succ_pos m)⟩,
        ⟨x.2.1.factorization p % E, Nat.mod_lt _ (Nat.succ_pos m)⟩,
        ⟨x.2.2.factorization p % E, Nat.mod_lt _ (Nat.succ_pos m)⟩),
       (x.1 / p ^ x.1.factorization p,
        x.2.1 / p ^ x.2.1.factorization p,
        x.2.2 / p ^ x.2.2.factorization p))
    have hfac_lt : ∀ a ∈ A, a.factorization p < E := by
      intro a ha
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have hle := factorization_le_self_of_pos a p
      omega
    have hmaps : ∀ x ∈ F_ins, ψ x ∈ S_E ×ˢ F_S := by
      intro ⟨a, b, c⟩ hx
      rw [Finset.mem_filter] at hx
      have hxT := hx.1
      rw [Finset.mem_product, Finset.mem_product] at hxT
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp hxT.1).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hxT.2.1).1
      have hcI := Finset.mem_Icc.mp (Finset.mem_filter.mp hxT.2.2).1
      dsimp only at haI hbI hcI
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hc0 : c ≠ 0 := by omega
      have hprod0 : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb0) hc0
      rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h0
        have hpmem : p ∈ (a * b * c).primeFactors := hx.2.symm ▸ Finset.mem_insert_self p S
        have hpos : 1 ≤ (a * b * c).factorization p :=
          hp_prime.dvd_iff_one_le_factorization hprod0 |>.mp (Nat.dvd_of_mem_primeFactors hpmem)
        rw [Nat.factorization_mul (mul_ne_zero ha0 hb0) hc0, Nat.factorization_mul ha0 hb0] at hpos
        simp only [Finsupp.add_apply] at hpos
        have hf1 : a.factorization p = 0 := by
          have := congrArg (fun t => t.1.val) h0
          simpa [ψ, Nat.mod_eq_of_lt (hfac_lt a hxT.1)] using this
        have hf2 : b.factorization p = 0 := by
          have := congrArg (fun t => t.2.1.val) h0
          simpa [ψ, Nat.mod_eq_of_lt (hfac_lt b hxT.2.1)] using this
        have hf3 : c.factorization p = 0 := by
          have := congrArg (fun t => t.2.2.val) h0
          simpa [ψ, Nat.mod_eq_of_lt (hfac_lt c hxT.2.2)] using this
        omega
      · rw [Finset.mem_filter]
        have hdivA : ∀ u ∈ A, u / p ^ u.factorization p ∈ A := by
          intro u hu
          have huI := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
          have hu_cop := (Finset.mem_filter.mp hu).2
          have hd : p ^ u.factorization p ∣ u := Nat.ordProj_dvd u p
          have hq0 : u / p ^ u.factorization p ≠ 0 := fun h => by
            have := Nat.mul_div_cancel' hd; rw [h, mul_zero] at this; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨Nat.pos_of_ne_zero hq0, le_trans (Nat.div_le_self u _) huI.2⟩,
            Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hd) hu_cop⟩
        refine ⟨Finset.mem_product.mpr ⟨hdivA a hxT.1,
          Finset.mem_product.mpr ⟨hdivA b hxT.2.1, hdivA c hxT.2.2⟩⟩, ?_⟩
        have ha' : p ^ a.factorization p * (a / p ^ a.factorization p) = a := Nat.mul_div_cancel' (Nat.ordProj_dvd a p)
        have hb' : p ^ b.factorization p * (b / p ^ b.factorization p) = b := Nat.mul_div_cancel' (Nat.ordProj_dvd b p)
        have hc' : p ^ c.factorization p * (c / p ^ c.factorization p) = c := Nat.mul_div_cancel' (Nat.ordProj_dvd c p)
        have hmul_eq : (a / p ^ a.factorization p) * (b / p ^ b.factorization p) * (c / p ^ c.factorization p) =
            (a * b * c) / p ^ (a * b * c).factorization p := by
          have he : (a * b * c).factorization p = a.factorization p + b.factorization p + c.factorization p := by
            rw [Nat.factorization_mul (mul_ne_zero ha0 hb0) hc0, Nat.factorization_mul ha0 hb0]
            simp [Finsupp.add_apply]
          rw [he]
          have hpow_pos : 0 < p ^ (a.factorization p + b.factorization p + c.factorization p) := by positivity
          apply Nat.eq_of_mul_eq_mul_left hpow_pos
          have hrhs : p ^ (a.factorization p + b.factorization p + c.factorization p) *
              ((a * b * c) / p ^ (a.factorization p + b.factorization p + c.factorization p)) = a * b * c :=
            Nat.mul_div_cancel' (by rw [← he]; exact Nat.ordProj_dvd (a * b * c) p)
          rw [hrhs]
          calc p ^ (a.factorization p + b.factorization p + c.factorization p) *
                ((a / p ^ a.factorization p) * (b / p ^ b.factorization p) * (c / p ^ c.factorization p))
              = (p ^ a.factorization p * (a / p ^ a.factorization p)) *
                (p ^ b.factorization p * (b / p ^ b.factorization p)) *
                (p ^ c.factorization p * (c / p ^ c.factorization p)) := by rw [pow_add, pow_add]; ring
            _ = a * b * c := by rw [ha', hb', hc']
        dsimp only [ψ]
        rw [hmul_eq, primeFactors_div_ordProj hprod0 hp_prime, hx.2, Finset.erase_insert hpS]
    have hinj : Set.InjOn ψ ↑F_ins := by
      intro x hx y hy heq
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hxT := hx.1; have hyT := hy.1
      rw [Finset.mem_product, Finset.mem_product] at hxT hyT
      dsimp only [ψ] at heq
      have hf1 : x.1.factorization p = y.1.factorization p := by
        have := congrArg (fun t => t.1.1.val) heq
        simpa [Nat.mod_eq_of_lt (hfac_lt _ hxT.1), Nat.mod_eq_of_lt (hfac_lt _ hyT.1)] using this
      have hf2 : x.2.1.factorization p = y.2.1.factorization p := by
        have := congrArg (fun t => t.1.2.1.val) heq
        simpa [Nat.mod_eq_of_lt (hfac_lt _ hxT.2.1), Nat.mod_eq_of_lt (hfac_lt _ hyT.2.1)] using this
      have hf3 : x.2.2.factorization p = y.2.2.factorization p := by
        have := congrArg (fun t => t.1.2.2.val) heq
        simpa [Nat.mod_eq_of_lt (hfac_lt _ hxT.2.2), Nat.mod_eq_of_lt (hfac_lt _ hyT.2.2)] using this
      have hq1 : x.1 / p ^ x.1.factorization p = y.1 / p ^ y.1.factorization p :=
        congrArg (fun t => t.2.1) heq
      have hq2 : x.2.1 / p ^ x.2.1.factorization p = y.2.1 / p ^ y.2.1.factorization p :=
        congrArg (fun t => t.2.2.1) heq
      have hq3 : x.2.2 / p ^ x.2.2.factorization p = y.2.2 / p ^ y.2.2.factorization p :=
        congrArg (fun t => t.2.2.2) heq
      have h1 : x.1 = y.1 := by
        rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p), ← Nat.mul_div_cancel' (Nat.ordProj_dvd y.1 p), hq1, hf1]
      have h2 : x.2.1 = y.2.1 := by
        rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd x.2.1 p), ← Nat.mul_div_cancel' (Nat.ordProj_dvd y.2.1 p), hq2, hf2]
      have h3 : x.2.2 = y.2.2 := by
        rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd x.2.2 p), ← Nat.mul_div_cancel' (Nat.ordProj_dvd y.2.2 p), hq3, hf3]
      exact Prod.ext h1 (Prod.ext h2 h3)
    have hval : ∀ x ∈ F_ins, ((x.1 : ℝ) * x.2.1 * x.2.2)⁻¹ =
        ((p : ℝ) ^ ((ψ x).1.1.val + (ψ x).1.2.1.val + (ψ x).1.2.2.val))⁻¹ *
        (((ψ x).2.1 : ℝ) * (ψ x).2.2.1 * (ψ x).2.2.2)⁻¹ := by
      intro x hx
      have hxT := (Finset.mem_filter.mp hx).1
      rw [Finset.mem_product, Finset.mem_product] at hxT
      dsimp only [ψ]
      rw [Nat.mod_eq_of_lt (hfac_lt _ hxT.1), Nat.mod_eq_of_lt (hfac_lt _ hxT.2.1),
          Nat.mod_eq_of_lt (hfac_lt _ hxT.2.2)]
      have h1 : (x.1 : ℝ) = (p : ℝ) ^ x.1.factorization p * ((x.1 / p ^ x.1.factorization p : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)).symm
      have h2 : (x.2.1 : ℝ) = (p : ℝ) ^ x.2.1.factorization p * ((x.2.1 / p ^ x.2.1.factorization p : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd x.2.1 p)).symm
      have h3 : (x.2.2 : ℝ) = (p : ℝ) ^ x.2.2.factorization p * ((x.2.2 / p ^ x.2.2.factorization p : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd x.2.2 p)).symm
      rw [h1, h2, h3, pow_add, pow_add, ← mul_inv]
      congr 1
      ring
    rw [Finset.prod_insert hpS]
    calc ∑ x ∈ F_ins, ((x.1 : ℝ) * x.2.1 * x.2.2)⁻¹
        = ∑ x ∈ F_ins, ((p : ℝ) ^ ((ψ x).1.1.val + (ψ x).1.2.1.val + (ψ x).1.2.2.val))⁻¹ *
            (((ψ x).2.1 : ℝ) * (ψ x).2.2.1 * (ψ x).2.2.2)⁻¹ := Finset.sum_congr rfl hval
      _ = ∑ z ∈ F_ins.image ψ, ((p : ℝ) ^ (z.1.1.val + z.1.2.1.val + z.1.2.2.val))⁻¹ *
            ((z.2.1 : ℝ) * z.2.2.1 * z.2.2.2)⁻¹ :=
          (Finset.sum_image (f := fun z : (Fin E × Fin E × Fin E) × (ℕ × ℕ × ℕ) =>
            ((p : ℝ) ^ (z.1.1.val + z.1.2.1.val + z.1.2.2.val))⁻¹ *
            ((z.2.1 : ℝ) * z.2.2.1 * z.2.2.2)⁻¹) hinj).symm
      _ ≤ ∑ z ∈ S_E ×ˢ F_S, ((p : ℝ) ^ (z.1.1.val + z.1.2.1.val + z.1.2.2.val))⁻¹ *
            ((z.2.1 : ℝ) * z.2.2.1 * z.2.2.2)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro z hz
            rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
            exact hmaps x hx
          · intro _ _ _; positivity
      _ = (∑ t ∈ S_E, ((p : ℝ) ^ (t.1.val + t.2.1.val + t.2.2.val))⁻¹) *
            (∑ y ∈ F_S, ((y.1 : ℝ) * y.2.1 * y.2.2)⁻¹) := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ (3 / ((p : ℝ) - 3)) * ∏ q ∈ S, (3 / ((q : ℝ) - 3)) := by
          have hp_r : (5 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp5
          exact mul_le_mul (prime_cube_geom_le hp5) (ih hS')
            (Finset.sum_nonneg (fun _ _ => by positivity))
            (div_nonneg (by norm_num) (by linarith))

private lemma fiber_sum_le (m k : ℕ) (hk_cop : k.Coprime 6) :
    ∑ x ∈ ((Finset.Icc 1 m).filter (fun x => x.Coprime 6) ×ˢ
        ((Finset.Icc 1 m).filter (fun x => x.Coprime 6) ×ˢ
         (Finset.Icc 1 m).filter (fun x => x.Coprime 6))).filter
        (fun x => rad (x.1 * x.2.1 * x.2.2) = k),
      ((x.1 : ℝ) * x.2.1 * x.2.2)⁻¹ ≤ (phiFun k)⁻¹ := by
  have hS : ∀ p ∈ k.primeFactors, p.Prime ∧ 5 ≤ p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,
     prime_ge_five_of_coprime_six (Nat.prime_of_mem_primeFactors hp)
       (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hk_cop)⟩
  have hsub : ((Finset.Icc 1 m).filter (fun x => x.Coprime 6) ×ˢ
        ((Finset.Icc 1 m).filter (fun x => x.Coprime 6) ×ˢ
         (Finset.Icc 1 m).filter (fun x => x.Coprime 6))).filter
        (fun x => rad (x.1 * x.2.1 * x.2.2) = k) ⊆
      ((Finset.Icc 1 m).filter (fun x => x.Coprime 6) ×ˢ
        ((Finset.Icc 1 m).filter (fun x => x.Coprime 6) ×ˢ
         (Finset.Icc 1 m).filter (fun x => x.Coprime 6))).filter
        (fun x => (x.1 * x.2.1 * x.2.2).primeFactors = k.primeFactors) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, by rw [← hx.2, primeFactors_rad]⟩
  calc _ ≤ ∑ x ∈ ((Finset.Icc 1 m).filter (fun x => x.Coprime 6) ×ˢ
            ((Finset.Icc 1 m).filter (fun x => x.Coprime 6) ×ˢ
             (Finset.Icc 1 m).filter (fun x => x.Coprime 6))).filter
            (fun x => (x.1 * x.2.1 * x.2.2).primeFactors = k.primeFactors),
          ((x.1 : ℝ) * x.2.1 * x.2.2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∏ p ∈ k.primeFactors, (3 / ((p : ℝ) - 3)) := fiber_sum_primeFactors_le m k.primeFactors hS
    _ = (phiFun k)⁻¹ := by
        unfold phiFun
        rw [← Finset.prod_inv_distrib]
        apply Finset.prod_congr rfl
        intro p _; rw [inv_div]

private lemma sieve_G_ge_cube_sum (m : ℕ) :
    (∑ a ∈ (Finset.Icc 1 m).filter (fun x => x.Coprime 6), (a : ℝ)⁻¹) ^ 3 ≤
      ∑ k ∈ sieveSet (m ^ 3), (phiFun k)⁻¹ := by
  set A := (Finset.Icc 1 m).filter (fun x => x.Coprime 6)
  set T := A ×ˢ (A ×ˢ A)
  have hcube : (∑ a ∈ A, (a : ℝ)⁻¹) ^ 3 =
      ∑ x ∈ T, ((x.1 : ℝ) * x.2.1 * x.2.2)⁻¹ := by
    rw [pow_three, Finset.sum_mul]
    simp only [Finset.mul_sum, Finset.sum_mul, T, Finset.sum_product, mul_inv]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    ring
  rw [hcube]
  have hmaps : ∀ x ∈ T, rad (x.1 * x.2.1 * x.2.2) ∈ sieveSet (m ^ 3) := by
    intro ⟨a, b, c⟩ hx
    rw [Finset.mem_product, Finset.mem_product] at hx
    exact rad_mem_sieveSet hx.1 hx.2.1 hx.2.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro k hk
  exact fiber_sum_le m k (Finset.mem_filter.mp hk).2.2

private lemma harmonic_coprime_six_ge (m : ℕ) :
    (1 / 6 : ℝ) * Real.log ((m / 6 : ℕ) + 1 : ℝ) ≤
      ∑ a ∈ (Finset.Icc 1 m).filter (fun x => x.Coprime 6), (a : ℝ)⁻¹ := by
  set K := m / 6
  set A := (Finset.Icc 1 m).filter (fun x => x.Coprime 6)
  have hlog : Real.log ((K : ℝ) + 1) ≤ ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹ := by
    have htel : ∑ j ∈ Finset.range K, (Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1)) =
        Real.log ((K : ℝ) + 1) := by
      have h := Finset.sum_range_sub (fun j : ℕ => Real.log ((j : ℝ) + 1)) K
      simp only [Nat.cast_zero, zero_add, Real.log_one, sub_zero] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring_nf
    rw [← htel]
    apply Finset.sum_le_sum
    intro j _
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    rw [← Real.log_div hj2.ne' hj1.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hj2 hj1)
    have heq : ((j : ℝ) + 2) / ((j : ℝ) + 1) - 1 = ((j : ℝ) + 1)⁻¹ := by
      field_simp; ring
    linarith
  have hinj : Set.InjOn (fun j : ℕ => 6 * j + 1) ↑(Finset.range K) := by
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    omega
  have hsub : (Finset.range K).image (fun j => 6 * j + 1) ⊆ A := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    have hjK : j < K := Finset.mem_range.mp hj
    have hle : 6 * j + 1 ≤ m := by
      have : 6 * (j + 1) ≤ 6 * K := Nat.mul_le_mul_left 6 hjK
      have : 6 * K ≤ m := Nat.mul_div_le m 6
      omega
    have hcop : (6 * j + 1).Coprime 6 := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, show 6 * j + 1 = 1 + 6 * j by omega]
      simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hcop⟩
  calc (1 / 6 : ℝ) * Real.log ((K : ℝ) + 1)
      ≤ (1 / 6 : ℝ) * ∑ j ∈ Finset.range K, ((j : ℝ) + 1)⁻¹ := by
        gcongr
    _ = ∑ j ∈ Finset.range K, (6 * ((j : ℝ) + 1))⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_inv]; ring
    _ ≤ ∑ j ∈ Finset.range K, (((6 * j + 1 : ℕ) : ℝ))⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        apply inv_anti₀ (by positivity)
        push_cast; linarith
    _ = ∑ a ∈ (Finset.range K).image (fun j : ℕ => 6 * j + 1), (a : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun a : ℕ => (a : ℝ)⁻¹) hinj).symm
    _ ≤ ∑ a ∈ A, (a : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-! ### Part 6: Asymptotic `tripleSet r X / scale X → 0` and main theorem -/

private lemma tendsto_triple_div_scale (r : ℕ) (hr : r = 2 ∨ r = 4) :
    Tendsto (fun X : ℕ => ((tripleSet r X).card : ℝ) / OMA.S_mo_217526.scale X) atTop (𝓝 0) := by
  have hbound : ∀ᶠ X : ℕ in atTop,
      0 ≤ ((tripleSet r X).card : ℝ) / OMA.S_mo_217526.scale X ∧
      ((tripleSet r X).card : ℝ) / OMA.S_mo_217526.scale X ≤
        11664000 / Real.log (X : ℝ) + 400 / (X : ℝ) ^ ((1 : ℝ) / 10) := by
    filter_upwards [Filter.eventually_ge_atTop (10 ^ 30 : ℕ)] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by
      have : (10 ^ 30 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hX_ge : (10 ^ 30 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
    have hscale_pos : 0 < OMA.S_mo_217526.scale X := by
      unfold OMA.S_mo_217526.scale; positivity
    refine ⟨div_nonneg (Nat.cast_nonneg _) hscale_pos.le, ?_⟩
    set m : ℕ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 15))
    have hm_le_rpow : (m : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 15) := Nat.floor_le (by positivity)
    have hrpow_lt : (X : ℝ) ^ ((1 : ℝ) / 15) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hrpow_ge100 : (100 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 15) := by
      have h100 : (100 : ℝ) = ((10 ^ 30 : ℝ)) ^ ((1 : ℝ) / 15) := by
        rw [show (10 ^ 30 : ℝ) = (100 : ℝ) ^ (15 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h100]
      exact Real.rpow_le_rpow (by positivity) hX_ge (by norm_num)
    have hm_ge12 : 12 ≤ m := by
      have : (99 : ℝ) < (m : ℝ) := by linarith
      have : 99 < m := by exact_mod_cast this
      omega
    have hm_pos : 1 ≤ m := by omega
    set D := m ^ 3
    have hD_pos : 1 ≤ D := Nat.one_le_pow 3 m hm_pos
    have hD_le_rpow : (D : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := by
      have hDm : (D : ℝ) = (m : ℝ) ^ (3 : ℕ) := by simp [D]
      rw [hDm]
      calc (m : ℝ) ^ (3 : ℕ)
          ≤ ((X : ℝ) ^ ((1 : ℝ) / 15)) ^ (3 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le_rpow 3
        _ = (X : ℝ) ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hDX : D < X := by
      have hX15 : (X : ℝ) ^ ((1 : ℝ) / 5) < (X : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (X : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      have : (D : ℝ) < (X : ℝ) := lt_of_le_of_lt hD_le_rpow hX15
      exact_mod_cast this
    -- Lower bound on G(D)
    have hG_ge : (1 / 216 : ℝ) * (Real.log ((m / 6 : ℕ) + 1 : ℝ)) ^ 3 ≤
        ∑ k ∈ sieveSet D, (phiFun k)⁻¹ := by
      have h1 := harmonic_coprime_six_ge m
      have harg1 : (1 : ℝ) ≤ ((m / 6 : ℕ) + 1 : ℝ) := by
        have : (0 : ℝ) ≤ ((m / 6 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hlog_nn : 0 ≤ Real.log ((m / 6 : ℕ) + 1 : ℝ) := Real.log_nonneg harg1
      calc (1 / 216 : ℝ) * (Real.log ((m / 6 : ℕ) + 1 : ℝ)) ^ 3
          = ((1 / 6 : ℝ) * Real.log ((m / 6 : ℕ) + 1 : ℝ)) ^ 3 := by ring
        _ ≤ (∑ a ∈ (Finset.Icc 1 m).filter (fun x => x.Coprime 6), (a : ℝ)⁻¹) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1 3
        _ ≤ ∑ k ∈ sieveSet D, (phiFun k)⁻¹ := sieve_G_ge_cube_sum m
    -- Lower bound on log(m/6 + 1) ≥ (1/30) * log X
    have hlog_m : (1 / 30 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((m / 6 : ℕ) + 1 : ℝ) := by
      have harg : (X : ℝ) ^ ((1 : ℝ) / 30) ≤ ((m / 6 : ℕ) + 1 : ℝ) := by
        have hm6 : (m : ℝ) / 6 ≤ ((m / 6 : ℕ) + 1 : ℝ) := by
          have : m < 6 * (m / 6 + 1) := by omega
          have : (m : ℝ) < 6 * ((m / 6 : ℕ) + 1 : ℝ) := by exact_mod_cast this
          linarith
        have hstep1 : (X : ℝ) ^ ((1 : ℝ) / 30) * 10 ≤ (X : ℝ) ^ ((1 : ℝ) / 15) := by
          have h10 : (10 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 30) := by
            have : (10 : ℝ) = ((10 ^ 30 : ℝ)) ^ ((1 : ℝ) / 30) := by
              rw [show (10 ^ 30 : ℝ) = (10 : ℝ) ^ (30 : ℕ) by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]
              norm_num
            rw [this]
            exact Real.rpow_le_rpow (by positivity) hX_ge (by norm_num)
          calc (X : ℝ) ^ ((1 : ℝ) / 30) * 10
              ≤ (X : ℝ) ^ ((1 : ℝ) / 30) * (X : ℝ) ^ ((1 : ℝ) / 30) := by gcongr
            _ = (X : ℝ) ^ ((1 : ℝ) / 30 + (1 : ℝ) / 30) := (Real.rpow_add hX_pos _ _).symm
            _ = (X : ℝ) ^ ((1 : ℝ) / 15) := by norm_num
        linarith
      calc (1 / 30 : ℝ) * Real.log (X : ℝ)
          = Real.log ((X : ℝ) ^ ((1 : ℝ) / 30)) := (Real.log_rpow hX_pos _).symm
        _ ≤ Real.log ((m / 6 : ℕ) + 1 : ℝ) := Real.log_le_log (by positivity) harg
    have hG_ge_log : (1 / 5832000 : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ ∑ k ∈ sieveSet D, (phiFun k)⁻¹ := by
      calc (1 / 5832000 : ℝ) * (Real.log (X : ℝ)) ^ 3
          = (1 / 216 : ℝ) * ((1 / 30 : ℝ) * Real.log (X : ℝ)) ^ 3 := by ring
        _ ≤ (1 / 216 : ℝ) * (Real.log ((m / 6 : ℕ) + 1 : ℝ)) ^ 3 := by gcongr
        _ ≤ ∑ k ∈ sieveSet D, (phiFun k)⁻¹ := hG_ge
    -- Combine with Selberg bound
    have hselb := selberg_triple_bound (X := X) hD_pos hDX hr
    have hG_pos' : 0 < ∑ k ∈ sieveSet D, (phiFun k)⁻¹ := lt_of_lt_of_le (by positivity) hG_ge_log
    have hterm1 : ((X + 1 : ℕ) : ℝ) / (∑ k ∈ sieveSet D, (phiFun k)⁻¹) / OMA.S_mo_217526.scale X ≤
        11664000 / Real.log (X : ℝ) := by
      have hX1 : ((X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by push_cast; linarith
      have hinv : (∑ k ∈ sieveSet D, (phiFun k)⁻¹)⁻¹ ≤ 5832000 / (Real.log (X : ℝ)) ^ 3 := by
        rw [inv_le_iff_one_le_mul₀ hG_pos']
        have : (1 : ℝ) = (5832000 / (Real.log (X : ℝ)) ^ 3) * ((1 / 5832000 : ℝ) * (Real.log (X : ℝ)) ^ 3) := by
          field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left hG_ge_log (by positivity)
      unfold OMA.S_mo_217526.scale
      calc ((X + 1 : ℕ) : ℝ) / (∑ k ∈ sieveSet D, (phiFun k)⁻¹) / ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)
          = (((X + 1 : ℕ) : ℝ) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 2 * (∑ k ∈ sieveSet D, (phiFun k)⁻¹)⁻¹ := by
            rw [div_div_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
        _ ≤ 2 * (Real.log (X : ℝ)) ^ 2 * (5832000 / (Real.log (X : ℝ)) ^ 3) := by
            have hdiv2 : ((X + 1 : ℕ) : ℝ) / (X : ℝ) ≤ 2 := (div_le_iff₀ hX_pos).mpr hX1
            gcongr
        _ = 11664000 / Real.log (X : ℝ) := by
            field_simp; ring
    have hterm2 : (D : ℝ) ^ 4 / OMA.S_mo_217526.scale X ≤ 400 / (X : ℝ) ^ ((1 : ℝ) / 10) := by
      have hD4 : (D : ℝ) ^ 4 ≤ (X : ℝ) ^ ((4 : ℝ) / 5) := by
        calc (D : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_rpow 4
          _ = (X : ℝ) ^ ((4 : ℝ) / 5) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      have hlog_le : Real.log (X : ℝ) ≤ 20 * (X : ℝ) ^ ((1 : ℝ) / 20) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < (X : ℝ) ^ ((1 : ℝ) / 20) by positivity)
        rw [Real.log_rpow hX_pos] at h
        linarith
      have hlog2 : (Real.log (X : ℝ)) ^ 2 ≤ 400 * (X : ℝ) ^ ((1 : ℝ) / 10) := by
        calc (Real.log (X : ℝ)) ^ 2
            ≤ (20 * (X : ℝ) ^ ((1 : ℝ) / 20)) ^ 2 := pow_le_pow_left₀ hlogX_pos.le hlog_le 2
          _ = 400 * ((X : ℝ) ^ ((1 : ℝ) / 20)) ^ (2 : ℕ) := by ring
          _ = 400 * (X : ℝ) ^ ((1 : ℝ) / 10) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      unfold OMA.S_mo_217526.scale
      rw [div_div_eq_mul_div]
      calc (D : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 2 / (X : ℝ)
          ≤ (X : ℝ) ^ ((4 : ℝ) / 5) * (400 * (X : ℝ) ^ ((1 : ℝ) / 10)) / (X : ℝ) := by gcongr
        _ = 400 / (X : ℝ) ^ ((1 : ℝ) / 10) := by
            have hmul : (X : ℝ) ^ ((4 : ℝ) / 5) * (X : ℝ) ^ ((1 : ℝ) / 10) * (X : ℝ) ^ ((1 : ℝ) / 10) = (X : ℝ) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
              norm_num
            have hX10 : (X : ℝ) ^ ((1 : ℝ) / 10) ≠ 0 := by positivity
            rw [div_eq_div_iff hX_pos.ne' hX10]
            linarith
    calc ((tripleSet r X).card : ℝ) / OMA.S_mo_217526.scale X
        ≤ (((X + 1 : ℕ) : ℝ) / (∑ k ∈ sieveSet D, (phiFun k)⁻¹) + (D : ℝ) ^ 4) / OMA.S_mo_217526.scale X :=
          div_le_div_of_nonneg_right hselb hscale_pos.le
      _ = ((X + 1 : ℕ) : ℝ) / (∑ k ∈ sieveSet D, (phiFun k)⁻¹) / OMA.S_mo_217526.scale X +
          (D : ℝ) ^ 4 / OMA.S_mo_217526.scale X := add_div _ _ _
      _ ≤ 11664000 / Real.log (X : ℝ) + 400 / (X : ℝ) ^ ((1 : ℝ) / 10) := add_le_add hterm1 hterm2
  -- Show RHS → 0
  have ht1 : Tendsto (fun X : ℕ => (11664000 : ℝ) / Real.log (X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht2 : Tendsto (fun X : ℕ => (400 : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 10)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)).comp tendsto_natCast_atTop_atTop)
  have ht_rhs : Tendsto (fun X : ℕ => 11664000 / Real.log (X : ℝ) + 400 / (X : ℝ) ^ ((1 : ℝ) / 10))
      atTop (𝓝 0) := by
    simpa using ht1.add ht2
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) ht_rhs

end OMA_mo217526

theorem OMA.solution : type_of% @OMA.S_mo_217526.main := by
  intro A hA hp2 hp6
  have hg2 : Tendsto (fun X => OMA.S_mo_217526.gaps 2 X / OMA.S_mo_217526.scale X) atTop (𝓝 A) := by
    refine hp2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with X hX
    rw [OMA_mo217526.gaps_two_eq_pairs_two X hX]
  have hdiff : Tendsto (fun X => (OMA.S_mo_217526.pairs 6 X - OMA.S_mo_217526.gaps 6 X) /
      OMA.S_mo_217526.scale X) atTop (𝓝 0) := by
    have ht2 := OMA_mo217526.tendsto_triple_div_scale 2 (Or.inl rfl)
    have ht4 := OMA_mo217526.tendsto_triple_div_scale 4 (Or.inr rfl)
    have ht_sum : Tendsto (fun X : ℕ =>
        ((OMA_mo217526.tripleSet 2 X).card : ℝ) / OMA.S_mo_217526.scale X +
        ((OMA_mo217526.tripleSet 4 X).card : ℝ) / OMA.S_mo_217526.scale X) atTop (𝓝 0) := by
      simpa using ht2.add ht4
    refine squeeze_zero' ?_ ?_ ht_sum
    · filter_upwards [Filter.eventually_ge_atTop 4] with X hX
      have hscale : 0 < OMA.S_mo_217526.scale X := by
        unfold OMA.S_mo_217526.scale
        have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
        have hlog : 0 < Real.log (X : ℝ) := Real.log_pos hX1
        positivity
      exact div_nonneg (sub_nonneg.mpr (OMA_mo217526.gaps_six_le_pairs_six X)) hscale.le
    · filter_upwards [Filter.eventually_ge_atTop 4] with X hX
      have hscale : 0 < OMA.S_mo_217526.scale X := by
        unfold OMA.S_mo_217526.scale
        have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
        have hlog : 0 < Real.log (X : ℝ) := Real.log_pos hX1
        positivity
      rw [← add_div]
      exact div_le_div_of_nonneg_right (OMA_mo217526.pairs_six_sub_gaps_six_le X hX) hscale.le
  have hg6 : Tendsto (fun X => OMA.S_mo_217526.gaps 6 X / OMA.S_mo_217526.scale X) atTop (𝓝 (2 * A)) := by
    have hsub := hp6.sub hdiff
    simp only [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards with X
    ring
  have hquot : Tendsto (fun X =>
      (OMA.S_mo_217526.gaps 6 X / OMA.S_mo_217526.scale X) /
      (OMA.S_mo_217526.gaps 2 X / OMA.S_mo_217526.scale X)) atTop (𝓝 ((2 * A) / A)) :=
    hg6.div hg2 hA.ne'
  rw [mul_div_cancel_right₀ 2 hA.ne'] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 4] with X hX
  have hscale_ne : OMA.S_mo_217526.scale X ≠ 0 := by
    unfold OMA.S_mo_217526.scale
    have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    have hlog : 0 < Real.log (X : ℝ) := Real.log_pos hX1
    positivity
  exact div_div_div_cancel_right₀ hscale_ne _ _
