import FormalConjectures.ErdosProblems.«821»

open Finset
open Nat (totient)

private lemma ff (n : ℕ) (hn : 0 < n) : {m : ℕ | totient m = n}.Finite := by
  refine (Set.finite_Iic (n * ∏ i ∈ Icc 1 (n + 1), i)).subset fun m hm => ?_
  simp only [Set.mem_ofPred_eq] at hm
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  have hsub : m.primeFactors ⊆ Icc 1 (n + 1) := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime hpp, hm] at h1
    have := Nat.le_of_dvd hn h1; have := hpp.two_le; simp only [mem_Icc]; omega
  have h1 : ∏ p ∈ m.primeFactors, p ≤ ∏ i ∈ Icc 1 (n + 1), i :=
    prod_le_prod_of_subset_of_one_le' hsub fun i hi _ => by simp only [mem_Icc] at hi; omega
  have h2 : 1 ≤ ∏ p ∈ m.primeFactors, (p - 1) := one_le_prod' fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have key := Nat.totient_mul_prod_primeFactors m
  rw [hm] at key
  show m ≤ _
  exact ((Nat.le_mul_of_pos_right m h2).trans_eq key.symm).trans (Nat.mul_le_mul_left n h1)

private lemma tpp (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hap := hS a (mem_insert_self a S)
    rw [prod_insert ha, prod_insert ha, Nat.totient_mul (Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hap (hS' q hq)).2 fun e => ha (e ▸ hq)), Nat.totient_prime hap, ih hS']

private lemma tmd {D E : ℕ} (hE : E ≠ 0) (h : E ∣ D) : totient (D * E) = E * totient D := by
  have he := Nat.totient_gcd_mul_totient_mul D E
  rw [Nat.gcd_eq_right h] at he
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.2 (Nat.pos_of_ne_zero hE)) (he.trans (by ring))

private lemma ep (B : ℕ) : ∀ k, ∃ P : Finset ℕ, #P = k ∧
    (∀ p ∈ P, p.Prime ∧ B < p ∧ 2 < p) ∧ ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1
  | 0 => ⟨∅, by simp, by simp, by simp⟩
  | k + 1 => by
    obtain ⟨P, hc, hP, hd⟩ := ep B k
    set M := ∏ p ∈ P, p with hM
    have hcop : Nat.Coprime 2 M := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes Nat.prime_two (hP p hp).1).2 (by have := (hP p hp).2.2; omega)
    have : NeZero M := ⟨prod_ne_zero_iff.2 fun p hp => (hP p hp).1.ne_zero⟩
    obtain ⟨r, hr, hrp, hreq⟩ :=
      Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime 2 M).2 hcop) (B + P.sup id + 2)
    have hMdvd : M ∣ r - 2 := (Nat.modEq_iff_dvd' (by omega)).1 ((ZMod.natCast_eq_natCast_iff r 2 M).1 hreq).symm
    have hle : ∀ q ∈ P, q < r := fun q hq => by have : q ≤ P.sup id := le_sup (f := id) hq; omega
    have hrP : r ∉ P := fun h => lt_irrefl r (hle r h)
    refine ⟨insert r P, by rw [card_insert_of_notMem hrP, hc], fun p hp => ?_, fun p hp q hq => ?_⟩
    · rcases mem_insert.1 hp with rfl | hp
      · exact ⟨hrp, by omega, by omega⟩
      · exact hP p hp
    · rcases mem_insert.1 hp with hpr | hp'
      · subst hpr; intro hdv
        have : 2 < q ∧ q ≤ p := by
          rcases mem_insert.1 hq with rfl | hq
          · exact ⟨by omega, le_rfl⟩
          · exact ⟨(hP q hq).2.2, (hle q hq).le⟩
        have := Nat.le_of_dvd (by omega) hdv; omega
      · rcases mem_insert.1 hq with hqr | hq'
        · subst hqr; intro hdv
          have h3 : p ∣ (q - 1) - (q - 2) := Nat.dvd_sub hdv (dvd_trans (dvd_prod_of_mem (fun x => x) hp') hMdvd)
          rw [show (q - 1) - (q - 2) = 1 by omega] at h3
          exact (hP p hp').1.one_lt.ne' (Nat.dvd_one.1 h3)
        · exact hd p hp' q hq'

private lemma el (k B : ℕ) (hk : 1 ≤ k) : ∃ n, B < n ∧ 2 ^ k ≤ Erdos821.g n := by
  obtain ⟨P, hc, hP, hd⟩ := ep (B + 1) k
  set D := ∏ p ∈ P, (p - 1) with hD
  have hD0 : D ≠ 0 := prod_ne_zero_iff.2 fun p hp => by have := (hP p hp).2.2; omega
  have hφD : 0 < totient D := Nat.totient_pos.2 (Nat.pos_of_ne_zero hD0)
  set n := D * totient D with hn
  let f (S : Finset ℕ) := D * (∏ p ∈ P \ S, (p - 1)) * ∏ p ∈ S, p
  have hnd : ∀ S ⊆ P, ∀ p ∈ P, ¬ p ∣ D * ∏ q ∈ P \ S, (q - 1) := fun S _ p hp hdv => by
    have hpp := (hP p hp).1
    rcases (Nat.Prime.dvd_mul hpp).1 hdv with h | h
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 h; exact hd p hp q hq hpq
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 h; exact hd p hp q (mem_sdiff.1 hq).1 hpq
  have hφf : ∀ S ⊆ P, totient (f S) = n := fun S hS => by
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hP p (hS hp)).1
    set E := ∏ p ∈ P \ S, (p - 1) with hE
    have hE0 : E ≠ 0 := prod_ne_zero_iff.2 fun p hp => by have := (hP p (mem_sdiff.1 hp).1).2.2; omega
    have hcop : Nat.Coprime (D * E) (∏ p ∈ S, p) := (Nat.Coprime.prod_left fun p hp =>
      (Nat.Prime.coprime_iff_not_dvd (hSp p hp)).2 (hnd S hS p (hS hp))).symm
    show totient (D * E * ∏ p ∈ S, p) = n
    have hsp : E * ∏ p ∈ S, (p - 1) = D := by rw [hE, hD]; exact prod_sdiff hS
    rw [Nat.totient_mul hcop, tpp S hSp, tmd hE0 (prod_dvd_prod_of_subset _ _ _ sdiff_subset), hn]
    calc E * totient D * ∏ p ∈ S, (p - 1) = (E * ∏ p ∈ S, (p - 1)) * totient D := by ring
      _ = D * totient D := by rw [hsp]
  have hinj : Set.InjOn f (P.powerset : Set (Finset ℕ)) := fun S hS T hT hST => by
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hT
    have hmem : ∀ U ⊆ P, ∀ p ∈ P, (p ∈ U ↔ p ∣ f U) := fun U hU p hp =>
      ⟨fun hpU => Dvd.dvd.mul_left (dvd_prod_of_mem _ hpU) _, fun hdv => by
        have hpp := (hP p hp).1
        rcases (Nat.Prime.dvd_mul hpp).1 hdv with h | h
        · exact absurd h (hnd U hU p hp)
        · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 h
          rwa [(Nat.prime_dvd_prime_iff_eq hpp (hP q (hU hq)).1).1 hpq]⟩
    ext p
    by_cases hp : p ∈ P
    · rw [hmem S hS p hp, hmem T hT p hp, hST]
    · exact ⟨fun h => absurd (hS h) hp, fun h => absurd (hT h) hp⟩
  refine ⟨n, ?_, ?_⟩
  · obtain ⟨p, hp⟩ : P.Nonempty := by rw [← card_pos, hc]; omega
    have h1 : p - 1 ≤ D := by rw [hD]; exact single_le_prod' (f := (· - 1)) (fun q hq => by have := (hP q hq).2.2; omega) hp
    have := (hP p hp).2.1
    have := Nat.le_mul_of_pos_right D hφD; omega
  · have hsub : ((P.powerset.image f : Finset ℕ) : Set ℕ) ⊆ {m : ℕ | totient m = n} := fun m hm => by
      simp only [coe_image, Set.mem_image, mem_coe, mem_powerset] at hm
      obtain ⟨S, hS, rfl⟩ := hm; exact hφf S hS
    have := Set.ncard_le_ncard hsub (ff n (Nat.mul_pos (Nat.pos_of_ne_zero hD0) hφD))
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, card_powerset, hc] at this

theorem OMA.solution : type_of% @Erdos821.erdos_821.variants.pillai := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt y (one_lt_two : (1 : ℝ) < 2)
  have hfreq : ∃ᶠ n in Filter.atTop, (((2 : ℕ) ^ (k + 1) : ℕ) : EReal) ≤ (Erdos821.g n : EReal) :=
    Filter.frequently_atTop.2 fun a => by
      obtain ⟨n, hn, hg⟩ := el (k + 1) a (by omega); exact ⟨n, hn.le, by exact_mod_cast hg⟩
  refine lt_of_lt_of_le ?_ (Filter.le_limsup_of_frequently_le hfreq)
  have hk' : y < ((2 ^ (k + 1) : ℕ) : ℝ) := by
    push_cast; exact hk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [show ((2 ^ (k + 1) : ℕ) : EReal) = (((2 ^ (k + 1) : ℕ) : ℝ) : EReal) by norm_cast]
  exact EReal.coe_lt_coe_iff.2 hk'
