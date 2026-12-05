import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1

-- Step Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R2.H1.R1.H2.R1.H1.R1
-- Credit: @edwardlee23

/-!
Write P O_K as the product of the primes Q over P, with relNorm Q = P^(f Q). Since the relative norm
of P O_K is P^[K:F] = P^2, the f Q counted with multiplicity sum to 2, which leaves three cases:
one prime with f = 2 (inert), one prime with f = 1 and multiplicity 2 (ramified), two primes with
f = 1 (split). Every ideal of relative norm P^e is the product of its prime factors, all over P,
so such ideals correspond to multisets of primes over P with weighted size e; counting these gives
1 or 0 by the parity of e, 1, and e + 1, which is 1 + chi + ... + chi^e for chi = -1, 0, 1.
-/


namespace OMA.HeckeLocal

section multisets
variable {α : Type*} [DecidableEq α]

lemma sum_map_const {s : Multiset α} {Q : α} (g : α → ℕ) (h : ∀ x ∈ s, x = Q) :
    (s.map g).sum = Multiset.card s * g Q := by
  have hs : s = Multiset.replicate (Multiset.card s) Q := Multiset.eq_replicate.mpr ⟨rfl, h⟩
  rw [hs, Multiset.map_replicate, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]

lemma count_single (Q : α) (g : α → ℕ) (hc : 0 < g Q) (e : ℕ) :
    Nat.card {s : Multiset α // (∀ x ∈ s, x = Q) ∧ (s.map g).sum = e} =
      if g Q ∣ e then 1 else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨Multiset.replicate n Q, fun x hx =>
      Multiset.eq_of_mem_replicate hx, ?_⟩, ?_⟩
    · rw [sum_map_const g (fun x hx => Multiset.eq_of_mem_replicate hx), Multiset.card_replicate,
        mul_comm]
    · rintro ⟨s, hs, hsum⟩
      rw [sum_map_const g hs, mul_comm] at hsum
      have hn : Multiset.card s = n := Nat.eq_of_mul_eq_mul_left hc hsum
      exact Subtype.ext (Multiset.eq_replicate.mpr ⟨hn, hs⟩)
  · refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨s, hs, hsum⟩ => h ?_⟩)
    rw [sum_map_const g hs] at hsum
    exact ⟨Multiset.card s, by rw [← hsum, mul_comm]⟩

lemma count_pair (Q1 Q2 : α) (hne : Q1 ≠ Q2) (g : α → ℕ) (h1 : g Q1 = 1) (h2 : g Q2 = 1)
    (e : ℕ) :
    Nat.card {s : Multiset α // (∀ x ∈ s, x = Q1 ∨ x = Q2) ∧ (s.map g).sum = e} = e + 1 := by
  have hcard : ∀ s : Multiset α, (∀ x ∈ s, x = Q1 ∨ x = Q2) →
      (s.map g).sum = Multiset.card s := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
          ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)]
        rcases hs a (Multiset.mem_cons_self a s) with rfl | rfl
        · rw [h1]; ring
        · rw [h2]; ring
  have split : ∀ s : Multiset α, (∀ x ∈ s, x = Q1 ∨ x = Q2) →
      s = Multiset.replicate (Multiset.count Q1 s) Q1 +
        Multiset.replicate (Multiset.card s - Multiset.count Q1 s) Q2 := by
    intro s hs
    have e1 : s.filter (· = Q1) = Multiset.replicate (Multiset.count Q1 s) Q1 := by
      rw [Multiset.filter_eq']
    have e2 : s.filter (fun x => ¬ x = Q1) =
        Multiset.replicate (Multiset.card s - Multiset.count Q1 s) Q2 := by
      refine Multiset.eq_replicate.mpr ⟨?_, ?_⟩
      · have := congrArg Multiset.card (Multiset.filter_add_not (· = Q1) s)
        rw [Multiset.card_add, e1, Multiset.card_replicate] at this
        omega
      · intro b hb
        obtain ⟨hbs, hb1⟩ := Multiset.mem_filter.mp hb
        exact (hs b hbs).resolve_left hb1
    rw [← e1, ← e2, Multiset.filter_add_not]
  refine (Nat.card_congr ?_).trans (Nat.card_fin (e + 1))
  exact {
    toFun := fun s => ⟨Multiset.count Q1 s.1, by
      have := Multiset.count_le_card Q1 s.1
      have h := hcard s.1 s.2.1
      rw [s.2.2] at h
      omega⟩
    invFun := fun a => ⟨Multiset.replicate a.1 Q1 + Multiset.replicate (e - a.1) Q2, by
      constructor
      · intro x hx
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact Or.inl (Multiset.eq_of_mem_replicate hx)
        · exact Or.inr (Multiset.eq_of_mem_replicate hx)
      · rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.map_replicate,
          Multiset.sum_replicate, Multiset.sum_replicate, h1, h2, smul_eq_mul, smul_eq_mul]
        have := a.2
        omega⟩
    left_inv := by
      rintro ⟨s, hs, hsum⟩
      apply Subtype.ext
      simp only
      have hc := hcard s hs
      rw [hsum] at hc
      conv_rhs => rw [split s hs]
      rw [← hc]
    right_inv := by
      rintro ⟨a, ha⟩
      apply Fin.ext
      simp only [Multiset.count_add, Multiset.count_replicate_self]
      rw [Multiset.count_replicate, if_neg (Ne.symm hne)]
      simp }

lemma alt_sum (e : ℕ) :
    ∑ k ∈ Finset.range (e + 1), (-1 : ℤ) ^ k = if 2 ∣ e then 1 else 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : 2 ∣ e
      · have h' : ¬ 2 ∣ e + 1 := by omega
        rw [if_pos h, if_neg h', pow_succ, (even_iff_two_dvd.mpr h).neg_one_pow]
        ring
      · have h' : 2 ∣ e + 1 := by omega
        have ho : Odd e := Nat.odd_iff.mpr (by omega)
        rw [if_neg h, if_pos h', pow_succ, ho.neg_one_pow]
        ring

end multisets

section localpart
open Ideal UniqueFactorizationMonoid
variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] [Module.Free ℤ R] [Module.Free ℤ S]
  [Module.Finite ℤ R] [Module.Finite ℤ S] [CharZero R] [CharZero S]
  [PerfectField (FractionRing R)]

omit [Module.Free ℤ R] [Module.Free ℤ S] [Module.Finite ℤ R] [Module.Finite ℤ S] [CharZero R]
  [CharZero S] [IsDedekindDomain R] [IsDedekindDomain S] [Module.Finite R S] [Module.IsTorsionFree R S]
  [PerfectField (FractionRing R)] [Algebra R S] in
lemma prod_map_pow {M β : Type*} [CommMonoid M] (m : Multiset β) (g : β → ℕ) (a : M) :
    (m.map (fun x => a ^ g x)).prod = a ^ (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons b m ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.map_cons,
      Multiset.sum_cons, pow_add]

theorem local_count (hd : Module.finrank R S = 2) (P : Ideal R) (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (e : ℕ) :
    (Nat.card {I : Ideal S // relNorm R I = P ^ e} : ℤ) =
      ∑ k ∈ Finset.range (e + 1),
        ((Nat.card {Q : Ideal S // Q ∈ P.primesOver S ∧ relNorm R Q = P} : ℤ) - 1) ^ k := by
  classical
  haveI hPm : P.IsMaximal := hP.isMaximal hP0
  have hPp : Prime P := Ideal.prime_of_isPrime hP0 hP
  set fs := normalizedFactors (Ideal.map (algebraMap R S) P) with hfs
  have hmap0 : Ideal.map (algebraMap R S) P ≠ ⊥ := by
    rwa [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective R S)]
  have hover : ∀ Q : Ideal S, Q.IsPrime → P ≤ Q.under R → Q.under R = P := fun Q hQ hle =>
    (hPm.eq_of_le (Ideal.IsPrime.under R Q).ne_top hle).symm
  have memfs : ∀ Q : Ideal S, Q ∈ fs ↔ Q.IsPrime ∧ Q.under R = P := by
    intro Q
    rw [hfs, Ideal.mem_normalizedFactors_iff hmap0]
    constructor
    · rintro ⟨hQ, hle⟩
      refine ⟨hQ, hover Q hQ ?_⟩
      rw [Ideal.under_def]
      exact Ideal.map_le_iff_le_comap.mp hle
    · rintro ⟨hQ, hu⟩
      refine ⟨hQ, ?_⟩
      rw [← hu, Ideal.under_def]
      exact Ideal.map_comap_le
  have memPO : ∀ Q : Ideal S, Q ∈ P.primesOver S ↔ Q ∈ fs := by
    intro Q
    rw [memfs]
    constructor
    · rintro ⟨hQ, hl⟩
      exact ⟨hQ, ((Ideal.liesOver_iff Q P).mp hl).symm⟩
    · rintro ⟨hQ, hu⟩
      exact ⟨hQ, (Ideal.liesOver_iff Q P).mpr hu.symm⟩

  have expo : ∀ Q ∈ fs, ∃ f : ℕ, 0 < f ∧ relNorm R Q = P ^ f := by
    intro Q hQ
    have hQp : Prime Q := prime_of_normalized_factor Q hQ
    obtain ⟨hQi, hu⟩ := (memfs Q).mp hQ
    obtain ⟨f, hf, -⟩ := OMA.HeckeChar.relNorm_prime (R := R) Q hQi hQp.ne_zero
    rw [hu] at hf
    refine ⟨f, Nat.pos_of_ne_zero fun h0 => ?_, hf⟩
    rw [h0, pow_zero, Ideal.one_eq_top] at hf
    exact hQi.ne_top (OMA.HeckeChar.relNorm_eq_top_iff'.mp hf)
  choose! f hf0 hf using expo
  have hsum2 : (fs.map f).sum = 2 := by
    have h1 := Ideal.relNorm_algebraMap S P
    rw [hd, ← Ideal.prod_normalizedFactors_eq_self hmap0, map_multiset_prod, ← hfs,
      Multiset.map_congr rfl (fun Q hQ => hf Q hQ), prod_map_pow] at h1
    exact OMA.HeckeChar.pow_inj hPp h1
  have relprod : ∀ s : Multiset (Ideal S), (∀ x ∈ s, x ∈ fs) →
      relNorm R s.prod = P ^ (s.map f).sum := by
    intro s hs
    rw [map_multiset_prod, Multiset.map_congr rfl (fun Q hQ => hf Q (hs Q hQ)), prod_map_pow]
  have infs : ∀ I : Ideal S, relNorm R I = P ^ e → ∀ x ∈ normalizedFactors I, x ∈ fs := by
    intro I hI x hx
    have hxp : Prime x := prime_of_normalized_factor x hx
    have hxi : x.IsPrime := Ideal.isPrime_of_prime hxp
    obtain ⟨g, hg, hpu⟩ := OMA.HeckeChar.relNorm_prime (R := R) x hxi hxp.ne_zero
    have hdv : relNorm R x ∣ P ^ e := hI ▸ map_dvd (relNorm R) (dvd_of_mem_normalizedFactors hx)
    have hg0 : g ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Ideal.one_eq_top] at hg
      exact hxi.ne_top (OMA.HeckeChar.relNorm_eq_top_iff'.mp hg)
    rw [hg] at hdv
    have h1 : x.under R ∣ P := hpu.dvd_of_dvd_pow ((dvd_pow_self _ hg0).trans hdv)
    exact (memfs x).mpr ⟨hxi, hover x hxi (Ideal.le_of_dvd h1)⟩
  have fiber : Nat.card {I : Ideal S // relNorm R I = P ^ e} =
      Nat.card {s : Multiset (Ideal S) // (∀ x ∈ s, x ∈ fs) ∧ (s.map f).sum = e} := by
    have ne0 : ∀ I : Ideal S, relNorm R I = P ^ e → I ≠ ⊥ := by
      intro I hI h0
      rw [h0, Ideal.relNorm_bot] at hI
      exact pow_ne_zero e hPp.ne_zero hI.symm
    have sumI : ∀ I : Ideal S, (hI : relNorm R I = P ^ e) →
        ((normalizedFactors I).map f).sum = e := by
      intro I hI
      have h := relprod (normalizedFactors I) (infs I hI)
      rw [Ideal.prod_normalizedFactors_eq_self (ne0 I hI), hI] at h
      exact (OMA.HeckeChar.pow_inj hPp h).symm
    exact Nat.card_congr {
      toFun := fun I => ⟨normalizedFactors I.1, infs I.1 I.2, sumI I.1 I.2⟩
      invFun := fun s => ⟨s.1.prod, by rw [relprod s.1 s.2.1, s.2.2]⟩
      left_inv := fun I => Subtype.ext (Ideal.prod_normalizedFactors_eq_self (ne0 I.1 I.2))
      right_inv := fun s => Subtype.ext (normalizedFactors_prod_of_prime fun p hp =>
        prime_of_normalized_factor p (s.2.1 p hp)) }
  have chi : Nat.card {Q : Ideal S // Q ∈ P.primesOver S ∧ relNorm R Q = P} =
      (fs.toFinset.filter (fun Q => f Q = 1)).card := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun Q => ?_)
    rw [Finset.mem_filter, Multiset.mem_toFinset, memPO]
    constructor
    · rintro ⟨hQ, hn⟩
      refine ⟨hQ, ?_⟩
      rw [hf Q hQ] at hn
      exact OMA.HeckeChar.pow_inj hPp (hn.trans (pow_one P).symm)
    · rintro ⟨hQ, h1⟩
      exact ⟨hQ, by rw [hf Q hQ, h1, pow_one]⟩
  rw [fiber, chi]
  have hcard : Multiset.card fs ≤ 2 := by
    have h := Multiset.sum_map_le_sum_map (s := fs) (fun _ => 1) f (fun Q hQ => hf0 Q hQ)
    simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at h
    omega
  have hne : Multiset.card fs ≠ 0 := by
    intro h
    rw [Multiset.card_eq_zero.mp h] at hsum2
    simp at hsum2
  interval_cases hc : Multiset.card fs
  · exact absurd rfl hne
  · obtain ⟨Q, hQ⟩ := Multiset.card_eq_one.mp hc
    rw [hQ] at hsum2
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at hsum2
    have e1 : Nat.card {s : Multiset (Ideal S) // (∀ x ∈ s, x ∈ fs) ∧ (s.map f).sum = e} =
        if f Q ∣ e then 1 else 0 := by
      rw [← OMA.HeckeLocal.count_single Q f (by omega) e]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
      simp [hQ]
    rw [e1, hsum2, hQ]
    simp only [Multiset.toFinset_singleton, Finset.filter_singleton, hsum2]
    norm_num
    by_cases h : 2 ∣ e <;> simp [h, Nat.even_add_one, even_iff_two_dvd] <;> omega
  · obtain ⟨Q1, Q2, hQ⟩ := Multiset.card_eq_two.mp hc
    rw [hQ] at hsum2
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton] at hsum2
    have p1 : 0 < f Q1 := hf0 Q1 (by rw [hQ]; simp)
    have p2 : 0 < f Q2 := hf0 Q2 (by rw [hQ]; simp)
    have h1 : f Q1 = 1 := by omega
    have h2 : f Q2 = 1 := by omega
    by_cases hq : Q1 = Q2
    · subst hq
      have e1 : Nat.card {s : Multiset (Ideal S) // (∀ x ∈ s, x ∈ fs) ∧ (s.map f).sum = e} =
          if f Q1 ∣ e then 1 else 0 := by
        rw [← OMA.HeckeLocal.count_single Q1 f (by omega) e]
        refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
        simp [hQ]
      rw [e1, h1, hQ]
      simp only [Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
        Finset.insert_eq_of_mem (Finset.mem_singleton_self Q1), Finset.filter_singleton, h1]
      simp
    · have e1 : Nat.card {s : Multiset (Ideal S) // (∀ x ∈ s, x ∈ fs) ∧ (s.map f).sum = e} =
          e + 1 := by
        rw [← OMA.HeckeLocal.count_pair Q1 Q2 hq f h1 h2 e]
        refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
        simp [hQ]
      rw [e1, hQ]
      simp only [Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
        Finset.filter_insert, Finset.filter_singleton, h1, h2, if_true, Finset.card_pair hq]
      simp

end localpart

end OMA.HeckeLocal

open NumberField in
theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro K _ _ _ F P hP hP0 e
  exact OMA.HeckeLocal.local_count (R := 𝓞 F) (S := 𝓞 K)
    ((IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K).symm.trans
      (Algebra.IsQuadraticExtension.finrank_eq_two F K)) P hP hP0 e
