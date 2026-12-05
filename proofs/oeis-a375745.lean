import OMAStatements.S_oeis_a375745
import Mathlib

-- Proof of OEIS A375745 (Clavijo 2024 conjecture on reduced discriminant of cyclotomic polynomials).
-- Credit: thanks to @NOELOO6 for the desk note on p-power blocks and Chebyshev inequality.

namespace OMA_A375745

open Polynomial
open OMA.S_oeis_a375745

private noncomputable def localFactor (n p : ℕ) (i : Fin n.totient) : ℕ :=
  if i.val < n.totient / (p - 1) then p ^ (n.factorization p - 1) else p ^ (n.factorization p)

private noncomputable def smithVec (n : ℕ) (i : Fin n.totient) : ℕ :=
  ∏ p ∈ n.primeFactors, localFactor n p i

private lemma localFactor_pos {n p : ℕ} (hp : p ∈ n.primeFactors) (i : Fin n.totient) :
    0 < localFactor n p i := by
  have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
  unfold localFactor; split_ifs <;> exact pow_pos hp'.pos _

private lemma smithVec_pos (n : ℕ) (i : Fin n.totient) : 0 < smithVec n i :=
  Finset.prod_pos fun p hp => localFactor_pos hp i

private lemma localFactor_dvd_mono {n p : ℕ} (hp : p ∈ n.primeFactors) {i j : Fin n.totient}
    (hij : i ≤ j) : localFactor n p i ∣ localFactor n p j := by
  unfold localFactor
  have hfac : 1 ≤ n.factorization p := by
    have h1 := Nat.mem_primeFactors.mp hp
    exact (Nat.Prime.dvd_iff_one_le_factorization h1.1 h1.2.2).mp h1.2.1
  split_ifs with h1 h2 h2
  · exact dvd_refl _
  · exact pow_dvd_pow p (by omega)
  · exfalso; exact h1 (lt_of_le_of_lt hij h2)
  · exact dvd_refl _

private lemma smithVec_dvd_mono (n : ℕ) {i j : Fin n.totient} (hij : i ≤ j) :
    smithVec n i ∣ smithVec n j :=
  Finset.prod_dvd_prod_of_dvd _ _ fun p hp => localFactor_dvd_mono hp hij

private lemma localFactor_mono {n p : ℕ} (hp : p ∈ n.primeFactors) : Monotone (localFactor n p) :=
  fun _ j hij => Nat.le_of_dvd (localFactor_pos hp j) (localFactor_dvd_mono hp hij)

private lemma prime_sub_one_dvd_totient {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (p - 1) ∣ n.totient := by
  have h := Nat.mem_primeFactors.mp hp
  have h2 : p.totient ∣ n.totient := Nat.totient_dvd_of_dvd h.2.1
  rwa [Nat.totient_prime h.1] at h2

private lemma sum_localFactor {n p : ℕ} (_hn : 1 ≤ n) (hp : p ∈ n.primeFactors) :
    ∑ i : Fin n.totient, localFactor n p i = n.totient * (p ^ (n.factorization p)).totient := by
  have h := Nat.mem_primeFactors.mp hp
  have hprime : p.Prime := h.1
  have hfac : 1 ≤ n.factorization p :=
    (Nat.Prime.dvd_iff_one_le_factorization hprime h.2.2).mp h.2.1
  set D := n.totient; set c := D / (p - 1)
  have hdvd : (p - 1) ∣ D := prime_sub_one_dvd_totient hp
  have hD : c * (p - 1) = D := Nat.div_mul_cancel hdvd
  have hc_le : c ≤ D := Nat.div_le_self D (p - 1)
  have hsplit : ∑ i : Fin D, localFactor n p i =
      (Finset.univ.filter (fun i : Fin D => i.val < c)).card * p ^ (n.factorization p - 1) +
      (Finset.univ.filter (fun i : Fin D => ¬ i.val < c)).card * p ^ (n.factorization p) := by
    unfold localFactor
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hcard1 : (Finset.univ.filter (fun i : Fin D => i.val < c)).card = c := by
    have : (Finset.univ.filter (fun i : Fin D => i.val < c)).image Fin.val = Finset.range c := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨_, hi, h⟩ => h ▸ hi, fun hk => ⟨⟨k, lt_of_lt_of_le hk hc_le⟩, hk, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
  have hcard2 : (Finset.univ.filter (fun i : Fin D => ¬ i.val < c)).card = D - c := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D)))
      (p := fun i : Fin D => i.val < c)
    rw [hcard1, Finset.card_fin] at hsum; omega
  change ∑ i : Fin D, localFactor n p i = D * (p ^ (n.factorization p)).totient
  rw [hsplit, hcard1, hcard2, Nat.totient_prime_pow hprime (by omega)]
  have hpe : p ^ n.factorization p = p ^ (n.factorization p - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hfac]
  rw [hpe]
  have hp2 : 2 ≤ p := hprime.two_le
  have hDc : D - c = c * (p - 2) := by zify [hc_le, hp2, show 1 ≤ p by omega] at hD ⊢; nlinarith
  rw [hDc]
  set q := p ^ (n.factorization p - 1)
  zify [hp2, show 1 ≤ p by omega] at hD ⊢
  rw [← hD]; ring

private lemma chebyshev_two_id {D : ℕ} (f g : Fin D → ℕ) :
    ∑ i : Fin D, ∑ j : Fin D, ((f i : ℤ) - (f j : ℤ)) * ((g i : ℤ) - (g j : ℤ)) =
      2 * ((D : ℤ) * ∑ i : Fin D, (f i : ℤ) * (g i : ℤ) -
        (∑ i : Fin D, (f i : ℤ)) * (∑ i : Fin D, (g i : ℤ))) := by
  have h1 : ∀ i : Fin D, ∑ j : Fin D, ((f i : ℤ) - (f j : ℤ)) * ((g i : ℤ) - (g j : ℤ)) =
      (D : ℤ) * ((f i : ℤ) * (g i : ℤ)) - (f i : ℤ) * (∑ j : Fin D, (g j : ℤ)) -
      (∑ j : Fin D, (f j : ℤ)) * (g i : ℤ) + ∑ j : Fin D, (f j : ℤ) * (g j : ℤ) := by
    intro i
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma chebyshev_two {D : ℕ} (f g : Fin D → ℕ) (hf : Monotone f) (hg : Monotone g) :
    (∑ i : Fin D, f i) * (∑ i : Fin D, g i) ≤ D * ∑ i : Fin D, f i * g i := by
  have hZ : (0 : ℤ) ≤ ∑ i : Fin D, ∑ j : Fin D, ((f i : ℤ) - (f j : ℤ)) * ((g i : ℤ) - (g j : ℤ)) := by
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _
    rcases le_total i j with hij | hji
    · have := Nat.cast_le (α := ℤ).mpr (hf hij); have := Nat.cast_le (α := ℤ).mpr (hg hij); nlinarith
    · have := Nat.cast_le (α := ℤ).mpr (hf hji); have := Nat.cast_le (α := ℤ).mpr (hg hji); nlinarith
  rw [chebyshev_two_id] at hZ
  zify; linarith

private lemma chebyshev_two_strict {D : ℕ} (f g : Fin D → ℕ) (hf : Monotone f) (hg : Monotone g)
    {i₀ j₀ : Fin D} (hf_lt : f i₀ < f j₀) (hg_lt : g i₀ < g j₀) :
    (∑ i : Fin D, f i) * (∑ i : Fin D, g i) < D * ∑ i : Fin D, f i * g i := by
  have hterm : ∀ i j : Fin D, 0 ≤ ((f i : ℤ) - (f j : ℤ)) * ((g i : ℤ) - (g j : ℤ)) := by
    intro i j; rcases le_total i j with hij | hji
    · have := Nat.cast_le (α := ℤ).mpr (hf hij); have := Nat.cast_le (α := ℤ).mpr (hg hij); nlinarith
    · have := Nat.cast_le (α := ℤ).mpr (hf hji); have := Nat.cast_le (α := ℤ).mpr (hg hji); nlinarith
  have hpos : (0 : ℤ) < ((f i₀ : ℤ) - (f j₀ : ℤ)) * ((g i₀ : ℤ) - (g j₀ : ℤ)) := by
    have := Nat.cast_lt (α := ℤ).mpr hf_lt; have := Nat.cast_lt (α := ℤ).mpr hg_lt; nlinarith
  have hsum_pos : (0 : ℤ) < ∑ i : Fin D, ∑ j : Fin D, ((f i : ℤ) - (f j : ℤ)) * ((g i : ℤ) - (g j : ℤ)) :=
    lt_of_lt_of_le (lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hterm i₀ j) (Finset.mem_univ j₀)))
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hterm i j) (Finset.mem_univ i₀))
  rw [chebyshev_two_id] at hsum_pos
  zify; linarith

private lemma chebyshev_prod_mul {D : ℕ} (S : Finset ℕ) (F : ℕ → Fin D → ℕ)
    (hmono : ∀ p ∈ S, Monotone (F p)) :
    D * ∏ p ∈ S, (∑ i : Fin D, F p i) ≤ D ^ S.card * ∑ i : Fin D, ∏ p ∈ S, F p i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, pow_succ]
    have hm_p := hmono p (Finset.mem_insert_self p s)
    have hm_s : ∀ q ∈ s, Monotone (F q) := fun q hq => hmono q (Finset.mem_insert_of_mem hq)
    have h2 := chebyshev_two (F p) (fun i => ∏ q ∈ s, F q i) hm_p
      (fun _ _ hij => Finset.prod_le_prod' fun q hq => hm_s q hq hij)
    have hprod_eq : ∀ i, F p i * ∏ q ∈ s, F q i = ∏ q ∈ insert p s, F q i :=
      fun i => (Finset.prod_insert (f := fun q => F q i) hp).symm
    simp_rw [hprod_eq] at h2
    calc D * ((∑ i, F p i) * ∏ q ∈ s, ∑ i, F q i)
        = (∑ i, F p i) * (D * ∏ q ∈ s, ∑ i, F q i) := by ring
      _ ≤ (∑ i, F p i) * (D ^ s.card * ∑ i, ∏ q ∈ s, F q i) := Nat.mul_le_mul_left _ (ih hm_s)
      _ = D ^ s.card * ((∑ i, F p i) * (∑ i, ∏ q ∈ s, F q i)) := by ring
      _ ≤ D ^ s.card * (D * ∑ i, ∏ q ∈ insert p s, F q i) := Nat.mul_le_mul_left _ h2
      _ = D ^ s.card * D * ∑ i, ∏ q ∈ insert p s, F q i := by ring

private lemma totient_eq_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    n.totient = ∏ p ∈ n.primeFactors, (p ^ n.factorization p).totient := by
  have h1 : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (Nat.prod_factorization_pow_eq_self (by omega)).symm
  conv_lhs => rw [h1]
  have hgen : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime) →
      (∏ p ∈ s, p ^ n.factorization p).totient = ∏ p ∈ s, (p ^ n.factorization p).totient := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert p s hp ih =>
      intro hpr
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hcop : Nat.Coprime (p ^ n.factorization p) (∏ q ∈ s, q ^ n.factorization q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hne : p ≠ q := fun h => hp (h ▸ hq)
        exact ((Nat.coprime_primes (hpr p (Finset.mem_insert_self p s))
          (hpr q (Finset.mem_insert_of_mem hq))).mpr hne).pow _ _
      rw [Nat.totient_mul hcop, ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))]
  exact hgen n.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)

private lemma sum_smithVec_ge {n : ℕ} (hn : 1 ≤ n) :
    n.totient ^ 2 ≤ ∑ i : Fin n.totient, smithVec n i := by
  set D := n.totient
  have hD : 0 < D := Nat.totient_pos.mpr (by omega)
  have hcheb := chebyshev_prod_mul n.primeFactors (localFactor n) (fun p hp => localFactor_mono hp)
  have hprod : ∏ p ∈ n.primeFactors, ∑ i : Fin D, localFactor n p i = D ^ n.primeFactors.card * D := by
    calc ∏ p ∈ n.primeFactors, ∑ i : Fin D, localFactor n p i
        = ∏ p ∈ n.primeFactors, (D * (p ^ n.factorization p).totient) :=
            Finset.prod_congr rfl fun p hp => sum_localFactor hn hp
      _ = (∏ _p ∈ n.primeFactors, D) * (∏ p ∈ n.primeFactors, (p ^ n.factorization p).totient) :=
            Finset.prod_mul_distrib
      _ = D ^ n.primeFactors.card * D := by rw [Finset.prod_const, ← totient_eq_prod_primeFactors hn]
  rw [hprod] at hcheb
  have hle : D ^ n.primeFactors.card * D ^ 2 ≤ D ^ n.primeFactors.card * ∑ i : Fin D, smithVec n i := by
    unfold smithVec
    calc D ^ n.primeFactors.card * D ^ 2 = D * (D ^ n.primeFactors.card * D) := by ring
      _ ≤ D ^ n.primeFactors.card * ∑ i : Fin D, ∏ p ∈ n.primeFactors, localFactor n p i := hcheb
  exact Nat.le_of_mul_le_mul_left hle (pow_pos hD _)

private lemma sum_smithVec_gt_iff {n : ℕ} (hn : 1 ≤ n) :
    n.totient ^ 2 < ∑ i : Fin n.totient, smithVec n i ↔
      2 ≤ (n.primeFactors.filter (· ≠ 2)).card := by
  set D := n.totient
  have hD : 0 < D := Nat.totient_pos.mpr (by omega)
  set oddP := n.primeFactors.filter (· ≠ 2)
  have h2const : ∀ i : Fin D, 2 ∈ n.primeFactors → localFactor n 2 i = 2 ^ (n.factorization 2 - 1) := by
    intro i _; unfold localFactor; simp [i.isLt]
  constructor
  · intro hlt; by_contra hle; push Not at hle
    have heq : ∑ i : Fin D, smithVec n i = D ^ 2 := by
      have hsplit : n.primeFactors = (n.primeFactors.filter (· = 2)) ∪ oddP := by
        ext p; simp only [oddP, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (n.primeFactors.filter (· = 2)) oddP := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [oddP, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : oddP.card ≤ 1) with h0 | h1
      · have hemp : oddP = ∅ := Finset.card_eq_zero.mp h0
        have hpf : n.primeFactors ⊆ {2} := by
          intro p hp; by_contra hp2
          have : p ∈ oddP := Finset.mem_filter.mpr ⟨hp, by simpa using hp2⟩
          rw [hemp] at this; exact Finset.notMem_empty p this
        have hconst : ∀ i : Fin D, smithVec n i = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
          intro i; unfold smithVec; apply Finset.prod_congr rfl; intro p hp
          have hp2 : p = 2 := Finset.mem_singleton.mp (hpf hp)
          subst hp2; exact h2const i hp
        have htot_eq : D = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
          dsimp only [D]; rw [totient_eq_prod_primeFactors hn]; apply Finset.prod_congr rfl; intro p hp
          have hp2 : p = 2 := Finset.mem_singleton.mp (hpf hp); subst hp2
          have hfac : 1 ≤ n.factorization 2 :=
            (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp (Nat.mem_primeFactors.mp hp).2.1
          rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
        simp_rw [hconst, ← htot_eq, Finset.sum_const, Finset.card_fin, smul_eq_mul, sq]
      · rcases Finset.card_eq_one.mp h1 with ⟨q, hq_eq⟩
        have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp (hq_eq ▸ Finset.mem_singleton_self q)).1
        have hprod_sv : ∀ i : Fin D, smithVec n i =
            (∏ p ∈ n.primeFactors.filter (· = 2), p ^ (n.factorization p - 1)) * localFactor n q i := by
          intro i; unfold smithVec
          conv_lhs => rw [hsplit, Finset.prod_union hdisj, hq_eq, Finset.prod_singleton]
          congr 1; apply Finset.prod_congr rfl; intro p hp
          have hp2 : p = 2 := (Finset.mem_filter.mp hp).2
          subst hp2; exact h2const i (Finset.mem_filter.mp hp).1
        simp_rw [hprod_sv, ← Finset.mul_sum]
        rw [show ∑ i : Fin D, localFactor n q i = D * (q ^ n.factorization q).totient from sum_localFactor hn hq_mem]
        have htot_split : D = (∏ p ∈ n.primeFactors.filter (· = 2), p ^ (n.factorization p - 1)) *
            (q ^ n.factorization q).totient := by
          dsimp only [D]; rw [totient_eq_prod_primeFactors hn]
          conv_lhs => rw [hsplit, Finset.prod_union hdisj, hq_eq, Finset.prod_singleton]
          congr 1; apply Finset.prod_congr rfl; intro p hp
          have hp2 : p = 2 := (Finset.mem_filter.mp hp).2; subst hp2
          have hfac : 1 ≤ n.factorization 2 :=
            (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp
              (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
          rw [Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
        calc (∏ p ∈ n.primeFactors.filter (· = 2), p ^ (n.factorization p - 1)) *
              (D * (q ^ n.factorization q).totient)
            = D * ((∏ p ∈ n.primeFactors.filter (· = 2), p ^ (n.factorization p - 1)) *
              (q ^ n.factorization q).totient) := by ring
          _ = D * D := by rw [← htot_split]
          _ = D ^ 2 := by ring
    dsimp only [D] at heq; omega
  · intro hge2
    rcases Finset.one_lt_card.mp (by omega : 1 < oddP.card) with ⟨p, hp_odd, q, hq_odd, hpq⟩
    have hp : p ∈ n.primeFactors := (Finset.mem_filter.mp hp_odd).1
    have hq : q ∈ n.primeFactors := (Finset.mem_filter.mp hq_odd).1
    have hp_ne2 : p ≠ 2 := (Finset.mem_filter.mp hp_odd).2
    have hq_ne2 : q ≠ 2 := (Finset.mem_filter.mp hq_odd).2
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    set s := (n.primeFactors.erase p).erase q
    have hq_in : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
    have hpf_eq : n.primeFactors = insert p (insert q s) := by
      rw [Finset.insert_erase hq_in, Finset.insert_erase hp]
    have hp_not : p ∉ insert q s := by simp only [s, Finset.mem_insert, Finset.mem_erase]; tauto
    have hq_not : q ∉ s := by simp [s]
    have hD_ge2 : 2 ≤ D := by
      have hdvd := prime_sub_one_dvd_totient hp
      have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
      have hle := Nat.le_of_dvd hD hdvd; omega
    set i0 : Fin D := ⟨0, hD⟩; set j0 : Fin D := ⟨D - 1, by omega⟩
    have hstrict_f : ∀ r ∈ n.primeFactors, r ≠ 2 → localFactor n r i0 < localFactor n r j0 := by
      intro r hr hr2
      have hrp : r.Prime := (Nat.mem_primeFactors.mp hr).1
      have hr3 : 3 ≤ r := by have := hrp.two_le; omega
      have hfac : 1 ≤ n.factorization r :=
        (Nat.Prime.dvd_iff_one_le_factorization hrp (Nat.mem_primeFactors.mp hr).2.2).mp
          (Nat.mem_primeFactors.mp hr).2.1
      have hdvd := prime_sub_one_dvd_totient hr
      have hc_pos : 0 < D / (r - 1) := Nat.div_pos (Nat.le_of_dvd hD hdvd) (by omega)
      have hc_lt : D / (r - 1) ≤ D - 1 := by
        have hmul : (D / (r - 1)) * (r - 1) = D := Nat.div_mul_cancel hdvd
        have : 2 * (D / (r - 1)) ≤ D := calc
          2 * (D / (r - 1)) ≤ (r - 1) * (D / (r - 1)) := Nat.mul_le_mul_right _ (by omega)
          _ = D := by rw [mul_comm, hmul]
        omega
      dsimp only [localFactor, i0, j0]
      have h0lt : 0 < n.totient / (r - 1) := hc_pos
      have hnotlt : ¬ (D - 1 < n.totient / (r - 1)) := by dsimp only [D] at hc_lt ⊢; omega
      rw [if_pos h0lt, if_neg hnotlt]
      calc r ^ (n.factorization r - 1) < r ^ (n.factorization r - 1) * r :=
            lt_mul_of_one_lt_right (pow_pos hrp.pos _) hrp.one_lt
        _ = r ^ n.factorization r := by rw [← pow_succ, Nat.sub_add_cancel hfac]
    set G : Fin D → ℕ := fun i => ∏ r ∈ insert q s, localFactor n r i
    have hG_mono : Monotone G := fun i j hij =>
      Finset.prod_le_prod' fun r hr => localFactor_mono (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hr) hij
    have hG_lt : G i0 < G j0 := by
      change (∏ r ∈ insert q s, localFactor n r i0) < ∏ r ∈ insert q s, localFactor n r j0
      rw [Finset.prod_insert hq_not, Finset.prod_insert hq_not]
      have hs_le : ∏ r ∈ s, localFactor n r i0 ≤ ∏ r ∈ s, localFactor n r j0 :=
        Finset.prod_le_prod' fun r hr =>
          localFactor_mono (by rw [hpf_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)) (by simp [i0, j0])
      have hs_pos : 0 < ∏ r ∈ s, localFactor n r j0 :=
        Finset.prod_pos fun r hr =>
          localFactor_pos (by rw [hpf_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)) j0
      calc localFactor n q i0 * ∏ r ∈ s, localFactor n r i0
          ≤ localFactor n q i0 * ∏ r ∈ s, localFactor n r j0 := Nat.mul_le_mul_left _ hs_le
        _ < localFactor n q j0 * ∏ r ∈ s, localFactor n r j0 := Nat.mul_lt_mul_of_pos_right (hstrict_f q hq hq_ne2) hs_pos
    have h2strict := chebyshev_two_strict (localFactor n p) G (localFactor_mono hp) hG_mono
      (hstrict_f p hp hp_ne2) hG_lt
    have hcheb_tail := chebyshev_prod_mul (insert q s) (localFactor n)
      (fun r hr => localFactor_mono (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hr))
    have hprod_all : ∏ r ∈ n.primeFactors, ∑ i : Fin D, localFactor n r i = D ^ n.primeFactors.card * D := by
      calc ∏ r ∈ n.primeFactors, ∑ i : Fin D, localFactor n r i
          = ∏ r ∈ n.primeFactors, (D * (r ^ n.factorization r).totient) :=
              Finset.prod_congr rfl fun r hr => sum_localFactor hn hr
        _ = (∏ _r ∈ n.primeFactors, D) * (∏ r ∈ n.primeFactors, (r ^ n.factorization r).totient) :=
              Finset.prod_mul_distrib
        _ = D ^ n.primeFactors.card * D := by rw [Finset.prod_const, ← totient_eq_prod_primeFactors hn]
    have hcard_eq : n.primeFactors.card = (insert q s).card + 1 := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not]
    have hcomb : ∀ i, localFactor n p i * G i = smithVec n i := fun i => by
      unfold smithVec G; rw [hpf_eq, Finset.prod_insert (f := fun r => localFactor n r i) hp_not]
    simp_rw [hcomb] at h2strict
    have hchain : D ^ n.primeFactors.card * D ^ 2 < D ^ n.primeFactors.card * ∑ i : Fin D, smithVec n i := by
      calc D ^ n.primeFactors.card * D ^ 2
          = D * (D ^ n.primeFactors.card * D) := by ring
        _ = D * ∏ r ∈ n.primeFactors, ∑ i : Fin D, localFactor n r i := by rw [← hprod_all]
        _ = (∑ i : Fin D, localFactor n p i) * (D * ∏ r ∈ insert q s, ∑ i : Fin D, localFactor n r i) := by
              rw [hpf_eq, Finset.prod_insert hp_not]; ring
        _ ≤ (∑ i : Fin D, localFactor n p i) * (D ^ (insert q s).card * ∑ i : Fin D, G i) :=
              Nat.mul_le_mul_left _ hcheb_tail
        _ = D ^ (insert q s).card * ((∑ i : Fin D, localFactor n p i) * (∑ i : Fin D, G i)) := by ring
        _ < D ^ (insert q s).card * (D * ∑ i : Fin D, smithVec n i) :=
              Nat.mul_lt_mul_of_pos_left h2strict (pow_pos hD _)
        _ = D ^ n.primeFactors.card * ∑ i : Fin D, smithVec n i := by rw [hcard_eq, pow_succ]; ring
    exact Nat.lt_of_mul_lt_mul_left hchain

-- ============================================================
-- SECTION 2: Cyclotomic Sparsity Theorem
-- ============================================================

private lemma support_card_comp_X_pow {p : ℤ[X]} {t : ℕ} (ht : 0 < t) :
    (p.comp (X ^ t)).support.card = p.support.card := by
  have hcomp : p.comp (X ^ t) = Polynomial.expand ℤ t p := by rw [Polynomial.expand_eq_comp_X_pow]
  rw [hcomp]
  have hsupp : (Polynomial.expand ℤ t p).support = p.support.image (t * ·) := by
    ext k; simp only [Polynomial.mem_support_iff, Finset.mem_image]
    rw [Polynomial.coeff_expand ht]
    constructor
    · intro hk; split_ifs at hk with hd
      · exact ⟨k / t, hk, Nat.mul_div_cancel' hd⟩
      · exact absurd rfl hk
    · rintro ⟨m, hm, rfl⟩
      rw [if_pos (dvd_mul_right t m), Nat.mul_div_cancel_left m ht]; exact hm
  rw [hsupp, Finset.card_image_of_injective _ (mul_right_injective₀ ht.ne')]

private lemma coeff_comp_neg_X (p : ℤ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℤ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    have hneg : (-1 : ℤ[X]) ^ n = C ((-1 : ℤ) ^ n) := by rw [map_pow, map_neg, map_one]
    rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul, neg_eq_neg_one_mul, mul_pow, hneg,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h; simp; ring
    · simp [h, Ne.symm h]

private lemma support_card_comp_neg_X (p : ℤ[X]) :
    (p.comp (-X)).support.card = p.support.card := by
  have hsupp : (p.comp (-X)).support = p.support := by
    ext k
    simp only [Polynomial.mem_support_iff, coeff_comp_neg_X, ne_eq, mul_eq_zero,
      pow_eq_zero_iff', neg_eq_zero, one_ne_zero, false_and, false_or]
  rw [hsupp]

private lemma cyclotomic_two_mul_of_odd {m : ℕ} (hm : 1 < m) (hodd : Odd m) :
    cyclotomic (2 * m) ℤ = (cyclotomic m ℤ).comp (-X) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm_pos : 0 < m := by omega
    have h2m_pos : 0 < 2 * m := by omega
    have hprod1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ
    have hprod2 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one h2m_pos ℤ
    have hdivs : (2 * m).divisors = m.divisors ∪ m.divisors.image (2 * ·) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hd, _⟩
        by_cases h2d : 2 ∣ d
        · right; rcases h2d with ⟨e, rfl⟩
          exact ⟨e, ⟨(mul_dvd_mul_iff_left (by norm_num)).mp hd, hm_pos.ne'⟩, rfl⟩
        · left
          exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.dvd_of_dvd_mul_left hd, hm_pos.ne'⟩
      · rintro (⟨hd, _⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hd 2, h2m_pos.ne'⟩
        · exact ⟨mul_dvd_mul_left 2 he, h2m_pos.ne'⟩
    have hdisj : Disjoint m.divisors (m.divisors.image (2 * ·)) := by
      rw [Finset.disjoint_left]; intro d hd1 hd2; rw [Finset.mem_image] at hd2
      rcases hd2 with ⟨e, _, rfl⟩
      have h2m : 2 ∣ m := dvd_trans (dvd_mul_right 2 e) (Nat.mem_divisors.mp hd1).1
      rcases hodd with ⟨k, rfl⟩; omega
    rw [hdivs, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => by omega), hprod1] at hprod2
    have hfact : X ^ (2 * m) - (1 : ℤ[X]) = (X ^ m - 1) * (X ^ m + 1) := by rw [pow_mul]; ring
    rw [hfact] at hprod2
    have hxm_ne : (X ^ m - 1 : ℤ[X]) ≠ 0 := by
      intro h0; have := congr_arg (fun p => p.eval 0) h0; simp [hm_pos.ne'] at this
    have hprod_even : ∏ d ∈ m.divisors, cyclotomic (2 * d) ℤ = X ^ m + 1 :=
      mul_left_cancel₀ hxm_ne hprod2
    have hneg : ∏ d ∈ m.divisors, (cyclotomic d ℤ).comp (-X) = -(X ^ m + 1) := by
      have hc := congr_arg (fun p : ℤ[X] => p.comp (-X)) hprod1
      rw [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.pow_comp,
          Polynomial.X_comp, Polynomial.one_comp] at hc
      rw [hc, hodd.neg_pow]; ring
    have h1mem : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm_pos.ne'
    rw [← Finset.mul_prod_erase _ _ h1mem, Polynomial.cyclotomic_two] at hprod_even
    rw [← Finset.mul_prod_erase _ _ h1mem, Polynomial.cyclotomic_one,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp] at hneg
    have hneg' : (X + 1 : ℤ[X]) * ∏ d ∈ m.divisors.erase 1, (cyclotomic d ℤ).comp (-X) = X ^ m + 1 := by
      have : -((X + 1 : ℤ[X]) * ∏ d ∈ m.divisors.erase 1, (cyclotomic d ℤ).comp (-X)) = -(X ^ m + 1) := by
        rw [← hneg]; ring
      exact neg_inj.mp this
    have hx1_ne : (X + 1 : ℤ[X]) ≠ 0 := by
      intro h0; have := congr_arg (fun p => p.eval 0) h0; simp at this
    have heq : ∏ d ∈ m.divisors.erase 1, cyclotomic (2 * d) ℤ =
        ∏ d ∈ m.divisors.erase 1, (cyclotomic d ℤ).comp (-X) :=
      mul_left_cancel₀ hx1_ne (hprod_even.trans hneg'.symm)
    have hmmem : m ∈ m.divisors.erase 1 := Finset.mem_erase.mpr ⟨hm.ne', Nat.mem_divisors_self m hm_pos.ne'⟩
    rw [← Finset.mul_prod_erase _ _ hmmem, ← Finset.mul_prod_erase _ _ hmmem] at heq
    have hrest : ∏ d ∈ (m.divisors.erase 1).erase m, cyclotomic (2 * d) ℤ =
        ∏ d ∈ (m.divisors.erase 1).erase m, (cyclotomic d ℤ).comp (-X) := by
      apply Finset.prod_congr rfl; intro d hd
      have hd1 : d ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
      have hdm : d ≠ m := (Finset.mem_erase.mp hd).1
      have hdvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm_pos
      have hd_lt : d < m := lt_of_le_of_ne (Nat.le_of_dvd hm_pos hdvd) hdm
      exact ih d hd_lt (by omega) (hodd.of_dvd_nat hdvd)
    rw [hrest] at heq
    have hrest_ne : ∏ d ∈ (m.divisors.erase 1).erase m, (cyclotomic d ℤ).comp (-X) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro d _ h0
      have := congr_arg (fun p : ℤ[X] => p.comp (-X)) h0
      simp [Polynomial.comp_assoc, Polynomial.cyclotomic_ne_zero] at this
    exact mul_right_cancel₀ hrest_ne heq

private lemma cyclotomic_mul_prime_dvd_comp {m p : ℕ} (hp : p.Prime) (hdvd : p ∣ m) :
    cyclotomic (m * p) ℤ = (cyclotomic m ℤ).comp (X ^ p) := by
  rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.cyclotomic_expand_eq_cyclotomic hp hdvd]

private lemma cyclotomic_mul_prime_not_dvd_comp {m p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    cyclotomic (m * p) ℤ * cyclotomic m ℤ = (cyclotomic m ℤ).comp (X ^ p) := by
  rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hndvd]

private lemma cyclotomic_coeff_one_sqfree_odd {m : ℕ} (hm : 1 < m) (hsq : Squarefree m) (hodd : Odd m) :
    (cyclotomic m ℤ).coeff 1 ≠ 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hp := Nat.minFac_prime hm.ne'
    set p := m.minFac
    rcases Nat.minFac_dvd m with ⟨k, hk⟩
    have hp_odd : p ≠ 2 := by
      intro h2; have : 2 ∣ m := h2 ▸ ⟨k, hk⟩; rcases hodd with ⟨t, rfl⟩; omega
    have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hk1 : k = 1
    · subst hk1; rw [mul_one] at hk; rw [hk]
      have : Fact p.Prime := ⟨hp⟩
      rw [Polynomial.cyclotomic_prime, Polynomial.finsetSum_coeff]
      simp [Polynomial.coeff_X_pow, show 1 < m.minFac by omega]
    · have hk_pos : 0 < k := by rcases Nat.eq_zero_or_pos k with rfl | hpos <;> omega
      have hk_gt1 : 1 < k := by omega
      have hndvd : ¬ p ∣ k := by
        intro hpk; exact hp.not_isUnit (hsq p (by rw [hk]; exact mul_dvd_mul_left p hpk))
      have hk_lt : k < m := by rw [hk]; exact lt_mul_of_one_lt_left hk_pos hp.one_lt
      have hih := ih k hk_lt hk_gt1 (hsq.squarefree_of_dvd ⟨p, by rw [hk, mul_comm]⟩)
        (hodd.of_dvd_nat ⟨p, by rw [hk, mul_comm]⟩)
      have hrel := cyclotomic_mul_prime_not_dvd_comp hp hndvd
      rw [mul_comm k p, ← hk] at hrel
      have hc1 := congr_arg (fun q : ℤ[X] => q.coeff 1) hrel
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton] at hc1
      have hrhs : ((cyclotomic k ℤ).comp (X ^ p)).coeff 1 = 0 := by
        rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand hp.pos]
        split_ifs with hd
        · exfalso; have := Nat.le_of_dvd (by norm_num) hd; omega
        · rfl
      rw [hrhs, Polynomial.cyclotomic_coeff_zero ℤ hm, Polynomial.cyclotomic_coeff_zero ℤ hk_gt1] at hc1
      intro h0; rw [h0] at hc1; simp only [one_mul, zero_mul, add_zero] at hc1; exact hih hc1

private lemma cyclotomic_gap_le {m q : ℕ} (hm : 1 < m) (hq : q.Prime) (hndvd : ¬ q ∣ m)
    {a b : ℕ} (ha : a ∈ (cyclotomic (m * q) ℤ).support) (hb : b ∈ (cyclotomic (m * q) ℤ).support)
    (hab : a < b) (hgap : ∀ c, a < c → c < b → c ∉ (cyclotomic (m * q) ℤ).support) :
    b - a ≤ m.totient := by
  by_contra hgt; push Not at hgt
  set F := cyclotomic (m * q) ℤ; set G := cyclotomic m ℤ
  have hrel : F * G = G.comp (X ^ q) := cyclotomic_mul_prime_not_dvd_comp hq hndvd
  have hGdeg : G.natDegree = m.totient := Polynomial.natDegree_cyclotomic m ℤ
  have hFdeg : F.natDegree = (m * q).totient := Polynomial.natDegree_cyclotomic (m * q) ℤ
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
  have hmq_tot : (m * q).totient = m.totient * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hq]
  set P : ℤ[X] := ∑ j ∈ F.support.filter (· ≤ a), C (F.coeff j) * X ^ j
  set Q : ℤ[X] := ∑ j ∈ F.support.filter (b ≤ ·), C (F.coeff j) * X ^ j
  have hP_c : ∀ k, P.coeff k = if k ≤ a then F.coeff k else 0 := by
    intro k
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_filter, Polynomial.mem_support_iff]
    by_cases hka : k ≤ a
    · by_cases hfk : F.coeff k = 0 <;> simp [hka, hfk]
    · simp [hka]
  have hQ_c : ∀ k, Q.coeff k = if b ≤ k then F.coeff k else 0 := by
    intro k
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_filter, Polynomial.mem_support_iff]
    by_cases hbk : b ≤ k
    · by_cases hfk : F.coeff k = 0 <;> simp [hbk, hfk]
    · simp [hbk]
  have hFPQ : F = P + Q := by
    ext k; rw [Polynomial.coeff_add, hP_c, hQ_c]
    by_cases hka : k ≤ a
    · simp [hka, show ¬ b ≤ k by omega]
    · by_cases hbk : b ≤ k
      · simp [hka, hbk]
      · simp only [hka, hbk, ↓reduceIte, add_zero]
        by_contra hne
        exact hgap k (by omega) (by omega) (Polynomial.mem_support_iff.mpr hne)
  have hP_coeff : ∀ u, b ≤ u → (P * G).coeff u = 0 := by
    intro u hu; rw [Polynomial.coeff_mul]; apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij; have hij' : i + j = u := by simpa using hij
    by_cases hi : i ≤ a
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := G) (by rw [hGdeg]; omega), mul_zero]
    · rw [hP_c i, if_neg hi, zero_mul]
  have hQ_coeff : ∀ u, u < b → (Q * G).coeff u = 0 := by
    intro u hu; rw [Polynomial.coeff_mul]; apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij; have hij' : i + j = u := by simpa using hij
    rw [hQ_c i, if_neg (by omega), zero_mul]
  set H : ℤ[X] := ∑ j ∈ G.support.filter (fun j => j * q < b), C (G.coeff j) * X ^ j
  have hH_c : ∀ k, H.coeff k = if k * q < b then G.coeff k else 0 := by
    intro k
    simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_filter, Polynomial.mem_support_iff]
    by_cases hk : k * q < b
    · by_cases hgk : G.coeff k = 0 <;> simp [hk, hgk]
    · simp [hk]
  have hPG_eq : P * G = H.comp (X ^ q) := by
    ext u
    have hsum : (P * G).coeff u + (Q * G).coeff u = (G.comp (X ^ q)).coeff u := by
      rw [← Polynomial.coeff_add, ← add_mul, ← hFPQ, hrel]
    rw [← Polynomial.expand_eq_comp_X_pow] at hsum ⊢
    by_cases hub : u < b
    · rw [hQ_coeff u hub, add_zero] at hsum
      rw [hsum, Polynomial.coeff_expand hq.pos, Polynomial.coeff_expand hq.pos]
      split_ifs with hqd
      · rw [hH_c, if_pos (by rw [Nat.div_mul_cancel hqd]; exact hub)]
      · rfl
    · push Not at hub
      rw [hP_coeff u hub, Polynomial.coeff_expand hq.pos]; symm
      split_ifs with hqd
      · rw [hH_c, if_neg (by rw [Nat.div_mul_cancel hqd]; omega)]
      · rfl
  have hH_ne : H ≠ 0 := by
    intro h0; have hc0 : H.coeff 0 = 0 := by rw [h0]; simp
    rw [hH_c, if_pos (by omega), Polynomial.cyclotomic_coeff_zero ℤ hm] at hc0; omega
  have hb_le : b ≤ m.totient * (q - 1) := by
    rw [← hmq_tot, ← hFdeg]; exact Polynomial.le_natDegree_of_mem_supp b hb
  have hH_deg : H.natDegree < m.totient := by
    have hcoeff_ne : H.coeff H.natDegree ≠ 0 :=
      Polynomial.mem_support_iff.mp (Polynomial.natDegree_mem_support_of_nonzero hH_ne)
    rw [hH_c] at hcoeff_ne
    split_ifs at hcoeff_ne with hlt
    · have htot_pos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
      have hq1 : m.totient * (q - 1) < m.totient * q :=
        Nat.mul_lt_mul_of_pos_left (by have := hq.two_le; omega) htot_pos
      exact Nat.lt_of_mul_lt_mul_right (by omega : H.natDegree * q < m.totient * q)
    · exact absurd rfl hcoeff_ne
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  have hζq : IsPrimitiveRoot (ζ ^ q) m := hζ.pow_of_coprime q hcop.symm
  have hGζ : Polynomial.aeval ζ G = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic (by omega)
  have hHζq : Polynomial.aeval (ζ ^ q) (H.map (Int.castRingHom ℚ)) = 0 := by
    have h1 := congr_arg (Polynomial.aeval ζ) hPG_eq
    rw [map_mul, hGζ, mul_zero, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X] at h1
    have hmap : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hmap, ← Polynomial.aeval_def]
    exact h1.symm
  have hdvd : minpoly ℚ (ζ ^ q) ∣ H.map (Int.castRingHom ℚ) := minpoly.dvd ℚ (ζ ^ q) hHζq
  rw [(Polynomial.cyclotomic_eq_minpoly_rat hζq (by omega)).symm] at hdvd
  have hHrat_ne : H.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h0; apply hH_ne; ext k
    have := congr_arg (fun p => p.coeff k) h0; simp at this; exact this
  have hle := Polynomial.natDegree_le_of_dvd hdvd hHrat_ne
  rw [Polynomial.natDegree_cyclotomic] at hle
  have hmap_le : (H.map (Int.castRingHom ℚ)).natDegree ≤ H.natDegree := Polynomial.natDegree_map_le
  omega

private lemma support_card_gt_of_odd_sqfree_composite {m q : ℕ}
    (hm : 1 < m) (hsq : Squarefree m) (hodd : Odd m) (hq : q.Prime) (hq_odd : Odd q) (hndvd : ¬ q ∣ m) :
    q < (cyclotomic (m * q) ℤ).support.card := by
  set F := cyclotomic (m * q) ℤ; set S := F.support
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
  have hmq_sq : Squarefree (m * q) := (Nat.squarefree_mul hcop).mpr ⟨hsq, hq.squarefree⟩
  have hmq_odd : Odd (m * q) := hodd.mul hq_odd
  have hmq_gt1 : 1 < m * q := by nlinarith [hq.two_le]
  have h0_mem : 0 ∈ S := Polynomial.mem_support_iff.mpr (by rw [Polynomial.cyclotomic_coeff_zero ℤ hmq_gt1]; norm_num)
  have h1_mem : 1 ∈ S := Polynomial.mem_support_iff.mpr (cyclotomic_coeff_one_sqfree_odd hmq_gt1 hmq_sq hmq_odd)
  have htop_mem : F.natDegree ∈ S := Polynomial.natDegree_mem_support_of_nonzero (Polynomial.cyclotomic_ne_zero _ ℤ)
  have hdeg : F.natDegree = m.totient * (q - 1) := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_mul hcop, Nat.totient_prime hq]
  have hmtot_ge2 : 2 ≤ m.totient := by
    have hp := Nat.minFac_prime hm.ne'
    have hp_odd : m.minFac ≠ 2 := by
      intro h2; have : 2 ∣ m := h2 ▸ Nat.minFac_dvd m; rcases hodd with ⟨k, rfl⟩; omega
    have hp3 : 3 ≤ m.minFac := by have := hp.two_le; omega
    have hdvd : (m.minFac - 1) ∣ m.totient := by
      have := Nat.totient_dvd_of_dvd (Nat.minFac_dvd m); rwa [Nat.totient_prime hp] at this
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd; omega
  have hbound : ∀ k ∈ S, 1 ≤ k → k ≤ 1 + ((S.filter (fun x => 1 ≤ x ∧ x ≤ k)).card - 1) * m.totient := by
    intro k hk hk1
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hkeq1 : k = 1
      · subst hkeq1; omega
      · set prev := S.filter (fun x => 1 ≤ x ∧ x < k)
        have hprev_ne : prev.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1_mem, le_refl 1, by omega⟩⟩
        set a := prev.max' hprev_ne
        have ha_mem_prev : a ∈ prev := Finset.max'_mem prev hprev_ne
        have ha_S : a ∈ S := (Finset.mem_filter.mp ha_mem_prev).1
        have ha_ge1 : 1 ≤ a := (Finset.mem_filter.mp ha_mem_prev).2.1
        have ha_lt : a < k := (Finset.mem_filter.mp ha_mem_prev).2.2
        have hgap : ∀ c, a < c → c < k → c ∉ S := by
          intro c hac hck hcS
          have := Finset.le_max' prev c (Finset.mem_filter.mpr ⟨hcS, by omega, hck⟩); omega
        have hdiff : k - a ≤ m.totient := cyclotomic_gap_le hm hq hndvd ha_S hk ha_lt hgap
        have hih := ih a ha_lt ha_S ha_ge1
        have hsub : insert k (S.filter (fun x => 1 ≤ x ∧ x ≤ a)) ⊆ S.filter (fun x => 1 ≤ x ∧ x ≤ k) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨hk, hk1, le_refl _⟩
          · have hx'' := Finset.mem_filter.mp hx'
            exact Finset.mem_filter.mpr ⟨hx''.1, hx''.2.1, by omega⟩
        have hk_not : k ∉ S.filter (fun x => 1 ≤ x ∧ x ≤ a) := by simp only [Finset.mem_filter]; omega
        have hcard_lt : (S.filter (fun x => 1 ≤ x ∧ x ≤ a)).card + 1 ≤
            (S.filter (fun x => 1 ≤ x ∧ x ≤ k)).card := by
          rw [← Finset.card_insert_of_notMem hk_not]; exact Finset.card_le_card hsub
        have ha_card_pos : 1 ≤ (S.filter (fun x => 1 ≤ x ∧ x ≤ a)).card :=
          Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨h1_mem, le_refl 1, ha_ge1⟩⟩
        have hmul : ((S.filter (fun x => 1 ≤ x ∧ x ≤ a)).card - 1) * m.totient + m.totient ≤
            ((S.filter (fun x => 1 ≤ x ∧ x ≤ k)).card - 1) * m.totient := by
          have : (S.filter (fun x => 1 ≤ x ∧ x ≤ a)).card - 1 + 1 ≤
              (S.filter (fun x => 1 ≤ x ∧ x ≤ k)).card - 1 := by omega
          calc ((S.filter (fun x => 1 ≤ x ∧ x ≤ a)).card - 1) * m.totient + m.totient
              = ((S.filter (fun x => 1 ≤ x ∧ x ≤ a)).card - 1 + 1) * m.totient := by ring
            _ ≤ ((S.filter (fun x => 1 ≤ x ∧ x ≤ k)).card - 1) * m.totient := Nat.mul_le_mul_right _ this
        omega
  have htop_ge1 : 1 ≤ F.natDegree := by
    rw [hdeg]
    have hq1 : 1 ≤ q - 1 := by have := hq.two_le; omega
    exact Nat.mul_pos (Nat.totient_pos.mpr (by omega)) hq1
  have hb := hbound F.natDegree htop_mem htop_ge1
  have h0_not : 0 ∉ S.filter (fun x => 1 ≤ x ∧ x ≤ F.natDegree) := by simp
  have hsub0 : insert 0 (S.filter (fun x => 1 ≤ x ∧ x ≤ F.natDegree)) ⊆ S := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h0_mem
    · exact (Finset.mem_filter.mp hx').1
  have hcard_le : (S.filter (fun x => 1 ≤ x ∧ x ≤ F.natDegree)).card + 1 ≤ S.card := by
    rw [← Finset.card_insert_of_notMem h0_not]; exact Finset.card_le_card hsub0
  rw [hdeg] at hb
  have hScard_ge2 : 2 ≤ S.card := by
    have : ({0, 1} : Finset ℕ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact le_trans (by decide) (Finset.card_le_card this)
  have h1 : (S.filter (fun x => 1 ≤ x ∧ x ≤ F.natDegree)).card - 1 ≤ S.card - 2 := by omega
  rw [hdeg] at h1
  have h2 : m.totient * (q - 1) ≤ 1 + (S.card - 2) * m.totient :=
    le_trans hb (Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) 1)
  have h3 : m.totient * (q - 1) < (S.card - 1) * m.totient := by
    have : 1 + (S.card - 2) * m.totient < m.totient + (S.card - 2) * m.totient := by omega
    have h4 : m.totient + (S.card - 2) * m.totient = (S.card - 1) * m.totient := by
      have : 1 + (S.card - 2) = S.card - 1 := by omega
      calc m.totient + (S.card - 2) * m.totient = (1 + (S.card - 2)) * m.totient := by ring
        _ = (S.card - 1) * m.totient := by rw [this]
    omega
  rw [mul_comm] at h3
  have hq1 : q - 1 < S.card - 1 := Nat.lt_of_mul_lt_mul_right h3
  omega

private lemma support_card_cyclotomic_eq_odd_sqfree {n : ℕ} (hn : 2 ≤ n) :
    let k := ∏ p ∈ n.primeFactors.filter (· ≠ 2), p
    (cyclotomic n ℤ).support.card = if k = 1 then 2 else (cyclotomic k ℤ).support.card := by
  intro k
  have hred : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (∀ p, p.Prime → p ∣ b → p ∣ a) →
      (cyclotomic (a * b) ℤ).support.card = (cyclotomic a ℤ).support.card := by
    intro a b; induction b using Nat.strong_induction_on with
    | h b ih =>
      intro ha hb hsub
      by_cases hb1 : b = 1
      · subst hb1; simp
      · have hp := Nat.minFac_prime hb1; set p := b.minFac
        rcases Nat.minFac_dvd b with ⟨c, hc⟩
        have hc_pos : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with rfl | hpos <;> omega
        have hc_lt : c < b := by rw [hc]; exact lt_mul_of_one_lt_left hc_pos hp.one_lt
        have hpac : p ∣ a * c := dvd_mul_of_dvd_left (hsub p hp ⟨c, hc⟩) c
        rw [show a * b = (a * c) * p by rw [hc]; ring, cyclotomic_mul_prime_dvd_comp hp hpac,
          support_card_comp_X_pow hp.pos]
        exact ih c hc_lt ha hc_pos (fun q hq hqc => hsub q hq (by rw [hc]; exact dvd_mul_of_dvd_right hqc p))
  set rad := ∏ p ∈ n.primeFactors, p
  have hrad_dvd : rad ∣ n := Finset.prod_primes_dvd _ (fun p hp => (Nat.mem_primeFactors.mp hp).1.prime)
    (fun p hp => (Nat.mem_primeFactors.mp hp).2.1)
  have hrad_pos : 1 ≤ rad := Finset.one_le_prod' fun p hp => (Nat.mem_primeFactors.mp hp).1.one_le
  rcases hrad_dvd with ⟨t, ht⟩
  have ht_pos : 1 ≤ t := by rcases Nat.eq_zero_or_pos t with rfl | hpos <;> omega
  have ht_sub : ∀ p, p.Prime → p ∣ t → p ∣ rad := fun p hp hpt =>
    Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, by rw [ht]; exact dvd_mul_of_dvd_right hpt rad, by omega⟩)
  rw [ht, hred rad t hrad_pos ht_pos ht_sub]
  by_cases h2mem : 2 ∈ n.primeFactors
  · have hrad_eq : rad = 2 * k := by
      have hsplit : n.primeFactors = insert 2 (n.primeFactors.filter (· ≠ 2)) := by
        ext p; simp only [Finset.mem_insert, Finset.mem_filter]; constructor
        · intro hp; by_cases h : p = 2 <;> simp [h, hp]
        · rintro (rfl | ⟨hp, _⟩); exact h2mem; exact hp
      unfold rad k; conv_lhs => rw [hsplit, Finset.prod_insert (by simp)]
    rw [hrad_eq]
    by_cases hk1 : k = 1
    · rw [if_pos hk1, hk1, mul_one, Polynomial.cyclotomic_two]
      have hsupp : (X + 1 : ℤ[X]).support = {0, 1} := by
        ext m; simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_X,
          Polynomial.coeff_one, Finset.mem_insert, Finset.mem_singleton]
        rcases m with _ | _ | m <;> simp
      rw [hsupp]; decide
    · rw [if_neg hk1]
      have hk_pos : 1 ≤ k := Finset.one_le_prod' fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.one_le
      have hk_odd : Odd k := by
        rw [Nat.odd_iff]
        have hnd : ¬ 2 ∣ k := by
          intro h2k
          rcases (Nat.Prime.prime Nat.prime_two).dvd_finset_prod_iff _ |>.mp h2k with ⟨p, hp, h2p⟩
          have hp_pr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
          exact (Finset.mem_filter.mp hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h2p).symm
        omega
      rw [cyclotomic_two_mul_of_odd (by omega) hk_odd, support_card_comp_neg_X]
  · have hrad_eq : rad = k := by
      have hset : n.primeFactors = n.primeFactors.filter (· ≠ 2) := by
        ext p; simp only [Finset.mem_filter, iff_self_and]; intro hp h2; subst h2; exact h2mem hp
      unfold rad k; rw [← hset]
    have hk_ne1 : k ≠ 1 := by
      intro hk1; rw [hk1] at hrad_eq
      rcases Nat.nonempty_primeFactors.mpr (by omega : 1 < n) with ⟨p, hp⟩
      have hp_le : p ≤ rad := Nat.le_of_dvd hrad_pos (Finset.dvd_prod_of_mem _ hp)
      have := (Nat.mem_primeFactors.mp hp).1.two_le; omega
    rw [if_neg hk_ne1, hrad_eq]

private lemma max_prime_lt_support_card_iff {n : ℕ} (hn : 2 ≤ n) :
    n.primeFactors.sup id < (cyclotomic n ℤ).support.card ↔
      2 ≤ (n.primeFactors.filter (· ≠ 2)).card := by
  set oddP := n.primeFactors.filter (· ≠ 2); set k := ∏ p ∈ oddP, p
  have hsc := support_card_cyclotomic_eq_odd_sqfree hn
  change (cyclotomic n ℤ).support.card = if k = 1 then 2 else (cyclotomic k ℤ).support.card at hsc
  rw [hsc]
  by_cases hge2 : 2 ≤ oddP.card
  · simp only [hge2, iff_true]
    have hk_ne1 : k ≠ 1 := by
      rcases Finset.card_pos.mp (by omega : 0 < oddP.card) with ⟨p, hp⟩
      have hp_pr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
      have h1 : 1 ≤ k := Finset.one_le_prod' fun r hr => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1.one_le
      have hle := Nat.le_of_dvd h1 (Finset.dvd_prod_of_mem _ hp)
      have := hp_pr.two_le; omega
    rw [if_neg hk_ne1]
    have hodd_ne : oddP.Nonempty := Finset.card_pos.mp (by omega)
    set q := oddP.max' hodd_ne
    have hq_oddP : q ∈ oddP := Finset.max'_mem oddP hodd_ne
    have hq_pf : q ∈ n.primeFactors := (Finset.mem_filter.mp hq_oddP).1
    have hq_pr : q.Prime := (Nat.mem_primeFactors.mp hq_pf).1
    have hq_odd : Odd q := hq_pr.odd_of_ne_two (Finset.mem_filter.mp hq_oddP).2
    have hsup_eq : n.primeFactors.sup id = q := le_antisymm (Finset.sup_le fun p hp => by
      by_cases hp2 : p = 2
      · subst hp2; exact hq_pr.two_le
      · exact Finset.le_max' oddP p (Finset.mem_filter.mpr ⟨hp, hp2⟩)) (Finset.le_sup (f := id) hq_pf)
    rw [hsup_eq]
    set m := ∏ p ∈ oddP.erase q, p
    rw [show k = m * q by unfold k m; rw [← Finset.prod_erase_mul _ _ hq_oddP]]
    have hm_gt1 : 1 < m := by
      have hcard : 1 ≤ (oddP.erase q).card := by rw [Finset.card_erase_of_mem hq_oddP]; omega
      rcases Finset.card_pos.mp hcard with ⟨p, hp⟩
      have hp_pr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1).1
      have hm_pos : 0 < m := Finset.prod_pos fun r hr =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).1).1.pos
      have := Nat.le_of_dvd hm_pos (Finset.dvd_prod_of_mem _ hp)
      have := hp_pr.two_le; omega
    have hm_sq : Squarefree m := by
      have : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert p s hp ih =>
          intro hpr; rw [Finset.prod_insert hp]
          have hpp := hpr p (Finset.mem_insert_self p s)
          have hcop : Nat.Coprime p (∏ r ∈ s, r) :=
            Nat.Coprime.prod_right fun r hr =>
              (Nat.coprime_primes hpp (hpr r (Finset.mem_insert_of_mem hr))).mpr (fun h => hp (h ▸ hr))
          exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih (fun r hr => hpr r (Finset.mem_insert_of_mem hr))⟩
      exact this _ fun r hr => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).1).1
    have hm_odd : Odd m := by
      have : ∀ s : Finset ℕ, (∀ p ∈ s, Odd p) → Odd (∏ p ∈ s, p) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; exact odd_one
        | insert p s hp ih =>
          intro ho; rw [Finset.prod_insert hp]
          exact (ho p (Finset.mem_insert_self p s)).mul (ih fun r hr => ho r (Finset.mem_insert_of_mem hr))
      exact this _ fun r hr =>
        ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).1).1).odd_of_ne_two
          (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
    have hndvd : ¬ q ∣ m := by
      intro hqm
      rcases (Nat.Prime.prime hq_pr).dvd_finset_prod_iff _ |>.mp hqm with ⟨r, hr, hqr⟩
      have hr_pr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).1).1
      exact (Finset.mem_erase.mp hr).1 ((Nat.prime_dvd_prime_iff_eq hq_pr hr_pr).mp hqr).symm
    exact support_card_gt_of_odd_sqfree_composite hm_gt1 hm_sq hm_odd hq_pr hq_odd hndvd
  · simp only [hge2, iff_false, not_lt]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : oddP.card ≤ 1) with h0 | h1
    · have hemp : oddP = ∅ := Finset.card_eq_zero.mp h0
      have hk1 : k = 1 := by unfold k; rw [hemp]; simp
      rw [if_pos hk1]
      rcases Nat.nonempty_primeFactors.mpr (by omega : 1 < n) with ⟨p, hp⟩
      have hp2 : p = 2 := by
        by_contra hne2
        have : p ∈ oddP := Finset.mem_filter.mpr ⟨hp, hne2⟩
        rw [hemp] at this; exact Finset.notMem_empty p this
      subst hp2; exact Finset.le_sup (f := id) hp
    · rcases Finset.card_eq_one.mp h1 with ⟨p, hp_eq⟩
      have hp_oddP : p ∈ oddP := hp_eq ▸ Finset.mem_singleton_self p
      have hp_pf : p ∈ n.primeFactors := (Finset.mem_filter.mp hp_oddP).1
      have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
      have hk_eq : k = p := by unfold k; rw [hp_eq, Finset.prod_singleton]
      rw [hk_eq, if_neg hp_pr.ne_one]
      have : Fact p.Prime := ⟨hp_pr⟩
      rw [Polynomial.cyclotomic_prime]
      have hsupp : (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i).support = Finset.range p := by
        ext m; simp [Polynomial.mem_support_iff, Finset.mem_range]
      rw [hsupp, Finset.card_range]; exact Finset.le_sup (f := id) hp_pf

-- ============================================================
-- SECTION 3: Unimodular Equivalence & 2x2 Coprime Diagonal Swap
-- ============================================================

private lemma matrix_reindex_comp {α β γ : Type*} (e₁ : α ≃ β) (e₂ : β ≃ γ) (M : Matrix α α ℤ) :
    Matrix.reindex e₂ e₂ (Matrix.reindex e₁ e₁ M) = Matrix.reindex (e₁.trans e₂) (e₁.trans e₂) M := by
  ext i j; simp

private def UnimodEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℤ) : Prop :=
  ∃ U V : Matrix ι ι ℤ, IsUnit U.det ∧ IsUnit V.det ∧ U * M * V = N

private lemma UnimodEquiv.refl {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    UnimodEquiv M M := ⟨1, 1, by simp, by simp, by simp⟩

private lemma UnimodEquiv.trans {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C : Matrix ι ι ℤ}
    (h1 : UnimodEquiv A B) (h2 : UnimodEquiv B C) : UnimodEquiv A C := by
  rcases h1 with ⟨U1, V1, hU1, hV1, hAB⟩
  rcases h2 with ⟨U2, V2, hU2, hV2, hBC⟩
  refine ⟨U2 * U1, V1 * V2, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact hU2.mul hU1
  · rw [Matrix.det_mul]; exact hV1.mul hV2
  · rw [← hBC, ← hAB]; simp only [Matrix.mul_assoc]

private lemma matrix_reindex_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A B : Matrix ι ι ℤ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm (fun k => A (e.symm i) k * B k (e.symm j))).symm

private lemma UnimodEquiv.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {M N : Matrix ι ι ℤ} (h : UnimodEquiv M N) :
    UnimodEquiv (Matrix.reindex e e M) (Matrix.reindex e e N) := by
  rcases h with ⟨U, V, hU, hV, hMN⟩
  refine ⟨Matrix.reindex e e U, Matrix.reindex e e V, ?_, ?_, ?_⟩
  · rwa [Matrix.det_reindex_self]
  · rwa [Matrix.det_reindex_self]
  · rw [← matrix_reindex_mul, ← matrix_reindex_mul, hMN]

private lemma UnimodEquiv.kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M₁ N₁ : Matrix ι ι ℤ} {M₂ N₂ : Matrix κ κ ℤ}
    (h1 : UnimodEquiv M₁ N₁) (h2 : UnimodEquiv M₂ N₂) :
    UnimodEquiv (Matrix.kroneckerMap (· * ·) M₁ M₂) (Matrix.kroneckerMap (· * ·) N₁ N₂) := by
  rcases h1 with ⟨U1, V1, hU1, hV1, hMN1⟩
  rcases h2 with ⟨U2, V2, hU2, hV2, hMN2⟩
  refine ⟨Matrix.kroneckerMap (· * ·) U1 U2, Matrix.kroneckerMap (· * ·) V1 V2, ?_, ?_, ?_⟩
  · rw [Matrix.det_kronecker]; exact (hU1.pow _).mul (hU2.pow _)
  · rw [Matrix.det_kronecker]; exact (hV1.pow _).mul (hV2.pow _)
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hMN1, hMN2]

private lemma isUnit_det_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℤ} (h : A * B = 1) : IsUnit A.det :=
  isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩

private lemma isUnit_of_pow_eq_one' {R : Type*} [CommRing R] {x : R} {k : ℕ}
    (h : x ^ k = 1) (hk : 1 ≤ k) : IsUnit x :=
  isUnit_iff_exists_inv.mpr ⟨x ^ (k - 1), by rw [← pow_succ', Nat.sub_add_cancel hk, h]⟩

private lemma unimodEquiv_diag_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d d' : ι → ℕ) {i j : ι} (hij : i ≠ j)
    {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ∣ a₂) (hb : b₁ ∣ b₂) (hcop : Nat.Coprime a₂ b₂)
    (hdi : d i = a₁ * b₂) (hdj : d j = a₂ * b₁)
    (hdi' : d' i = a₁ * b₁) (hdj' : d' j = a₂ * b₂)
    (hother : ∀ k, k ≠ i → k ≠ j → d' k = d k) :
    UnimodEquiv (Matrix.diagonal fun k => (d k : ℤ)) (Matrix.diagonal fun k => (d' k : ℤ)) := by
  rcases ha with ⟨α, hα⟩; rcases hb with ⟨β, hβ⟩
  have hcop_ab : Nat.Coprime α β :=
    (hcop.coprime_dvd_left ⟨a₁, by rw [hα, mul_comm]⟩).coprime_dvd_right ⟨b₁, by rw [hβ, mul_comm]⟩
  have hbez := Nat.gcd_eq_gcd_ab β α
  rw [hcop_ab.symm.gcd_eq_one] at hbez
  set x : ℤ := Nat.gcdA β α; set y : ℤ := Nat.gcdB β α
  have hxy : x * (β : ℤ) + y * (α : ℤ) = 1 := by
    have : (1 : ℤ) = (β : ℤ) * x + (α : ℤ) * y := by simpa [x, y] using hbez
    linarith
  let U : Matrix ι ι ℤ := Matrix.of fun r c =>
    if r = i then (if c = i then x else if c = j then y else 0)
    else if r = j then (if c = i then -(α : ℤ) else if c = j then (β : ℤ) else 0)
    else if r = c then 1 else 0
  let Uinv : Matrix ι ι ℤ := Matrix.of fun r c =>
    if r = i then (if c = i then (β : ℤ) else if c = j then -y else 0)
    else if r = j then (if c = i then (α : ℤ) else if c = j then x else 0)
    else if r = c then 1 else 0
  let V : Matrix ι ι ℤ := Matrix.of fun r c =>
    if r = i then (if c = i then 1 else if c = j then -y * (α : ℤ) else 0)
    else if r = j then (if c = i then 1 else if c = j then x * (β : ℤ) else 0)
    else if r = c then 1 else 0
  let Vinv : Matrix ι ι ℤ := Matrix.of fun r c =>
    if r = i then (if c = i then x * (β : ℤ) else if c = j then y * (α : ℤ) else 0)
    else if r = j then (if c = i then -1 else if c = j then 1 else 0)
    else if r = c then 1 else 0
  have hsum2 : ∀ (f : ι → ℤ), (∀ k, k ≠ i → k ≠ j → f k = 0) → ∑ k : ι, f k = f i + f j := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) (fun k _ hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; exact hf k hk.1 hk.2),
      Finset.sum_pair hij]
  have hUU : U * Uinv = 1 := by
    ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hri : r = i
    · rw [hri, hsum2 _ (fun k hki hkj => by simp [U, hki, hkj])]
      by_cases hci : c = i
      · rw [hci]; simp [U, Uinv, hij, hij.symm]; linear_combination hxy
      · by_cases hcj : c = j
        · rw [hcj]; simp [U, Uinv, hij, hij.symm]; ring
        · simp [U, Uinv, hij, hij.symm, hci, hcj, Ne.symm hci]
    · by_cases hrj : r = j
      · rw [hrj, hsum2 _ (fun k hki hkj => by simp [U, hij.symm, hki, hkj])]
        by_cases hci : c = i
        · rw [hci]; simp [U, Uinv, hij, hij.symm]; ring
        · by_cases hcj : c = j
          · rw [hcj]; simp [U, Uinv, hij, hij.symm]; linear_combination hxy
          · simp [U, Uinv, hij, hij.symm, hci, hcj, Ne.symm hcj]
      · rw [Finset.sum_eq_single r]
        · simp [U, Uinv, hri, hrj]
        · intro k _ hkr; simp [U, hri, hrj, Ne.symm hkr]
        · intro h; exact absurd (Finset.mem_univ r) h
  have hVV : V * Vinv = 1 := by
    ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hri : r = i
    · rw [hri, hsum2 _ (fun k hki hkj => by simp [V, hki, hkj])]
      by_cases hci : c = i
      · rw [hci]; simp [V, Vinv, hij, hij.symm]; linear_combination hxy
      · by_cases hcj : c = j
        · rw [hcj]; simp [V, Vinv, hij, hij.symm]
        · simp [V, Vinv, hij, hij.symm, hci, hcj, Ne.symm hci]
    · by_cases hrj : r = j
      · rw [hrj, hsum2 _ (fun k hki hkj => by simp [V, hij.symm, hki, hkj])]
        by_cases hci : c = i
        · rw [hci]; simp [V, Vinv, hij, hij.symm]
        · by_cases hcj : c = j
          · rw [hcj]; simp [V, Vinv, hij, hij.symm]; linear_combination hxy
          · simp [V, Vinv, hij, hij.symm, hci, hcj, Ne.symm hcj]
      · rw [Finset.sum_eq_single r]
        · simp [V, Vinv, hri, hrj]
        · intro k _ hkr; simp [V, hri, hrj, Ne.symm hkr]
        · intro h; exact absurd (Finset.mem_univ r) h
  refine ⟨U, V, isUnit_det_of_mul_eq_one hUU, isUnit_det_of_mul_eq_one hVV, ?_⟩
  ext r c; rw [Matrix.mul_apply, Matrix.diagonal_apply]; simp_rw [Matrix.mul_diagonal]
  by_cases hri : r = i
  · rw [hri, hsum2 _ (fun k hki hkj => by simp [U, hki, hkj])]
    by_cases hci : c = i
    · rw [hci]; simp [U, V, hij, hij.symm, hdi, hdj, hdi', hα, hβ]; push_cast
      linear_combination (a₁ : ℤ) * (b₁ : ℤ) * hxy
    · by_cases hcj : c = j
      · rw [hcj]; simp [U, V, hij, hij.symm, hdi, hdj, hα, hβ]; push_cast; ring
      · simp [U, V, hij, hij.symm, hci, hcj, Ne.symm hci]
  · by_cases hrj : r = j
    · rw [hrj, hsum2 _ (fun k hki hkj => by simp [U, hij.symm, hki, hkj])]
      by_cases hci : c = i
      · rw [hci]; simp [U, V, hij, hij.symm, hdi, hdj, hα, hβ]; push_cast; ring
      · by_cases hcj : c = j
        · rw [hcj]; simp [U, V, hij, hij.symm, hdi, hdj, hdj', hα, hβ]; push_cast
          linear_combination (a₁ : ℤ) * (b₁ : ℤ) * (α : ℤ) * (β : ℤ) * hxy
        · simp [U, V, hij, hij.symm, hci, hcj, Ne.symm hcj]
    · rw [Finset.sum_eq_single r]
      · simp [U, V, hri, hrj]; split_ifs with hrc
        · rw [hother r hri hrj, hrc]
        · rfl
      · intro k _ hkr; simp [U, hri, hrj, Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ r) h

private lemma unimodEquiv_diag_mul_sort {N : ℕ} (u v : Fin N → ℕ)
    (hu : ∀ i j : Fin N, i ≤ j → u i ∣ u j)
    (hv : ∀ i j : Fin N, i ≤ j → v i ∣ v j)
    (hcop : ∀ i j : Fin N, Nat.Coprime (u i) (v j))
    (σ : Equiv.Perm (Fin N)) :
    UnimodEquiv
      (Matrix.diagonal fun i : Fin N => ((u i * v (σ i) : ℕ) : ℤ))
      (Matrix.diagonal fun i : Fin N => ((u i * v i : ℕ) : ℤ)) := by
  let invCount : Equiv.Perm (Fin N) → ℕ := fun τ =>
    ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2 ∧ τ p.2 < τ p.1)).card
  suffices h : ∀ m (τ : Equiv.Perm (Fin N)), invCount τ = m →
      UnimodEquiv
        (Matrix.diagonal fun i : Fin N => ((u i * v (τ i) : ℕ) : ℤ))
        (Matrix.diagonal fun i : Fin N => ((u i * v i : ℕ) : ℤ)) from h (invCount σ) σ rfl
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro τ hτ
    by_cases hm0 : m = 0
    · have hmono : Monotone τ := by
        intro i j hij; by_contra hlt; push Not at hlt
        have hlt_ij : i < j := lt_of_le_of_ne hij (fun h => by subst h; exact lt_irrefl _ hlt)
        have hpos : 0 < invCount τ := Finset.card_pos.mpr ⟨(i, j), by simp [hlt_ij, hlt]⟩
        omega
      have hτ_id : τ = 1 := by
        have hstrict : StrictMono τ := hmono.strictMono_of_injective τ.injective
        ext i; change (τ i).val = i.val
        have hle : ∀ k : Fin N, k.val ≤ (τ k).val := by
          intro k
          have : (Finset.Iio k).image τ ⊆ Finset.Iio (τ k) := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            exact Finset.mem_Iio.mpr (hstrict (Finset.mem_Iio.mp hy))
          have hc := Finset.card_le_card this
          rw [Finset.card_image_of_injective _ τ.injective, Fin.card_Iio, Fin.card_Iio] at hc; exact hc
        have hge : ∀ k : Fin N, (τ k).val ≤ k.val := by
          intro k
          have : (Finset.Ioi k).image τ ⊆ Finset.Ioi (τ k) := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            exact Finset.mem_Ioi.mpr (hstrict (Finset.mem_Ioi.mp hy))
          have hc := Finset.card_le_card this
          rw [Finset.card_image_of_injective _ τ.injective, Fin.card_Ioi, Fin.card_Ioi] at hc; omega
        exact le_antisymm (hge i) (hle i)
      subst hτ_id; exact UnimodEquiv.refl _
    · have hex : ∃ k : ℕ, ∃ hk : k + 1 < N, τ ⟨k + 1, hk⟩ < τ ⟨k, by omega⟩ := by
        by_contra hno; push Not at hno
        have hmono : ∀ a b : Fin N, a ≤ b → τ a ≤ τ b := by
          intro a b hab
          have hstep : ∀ d : ℕ, ∀ (ha : a.val + d < N), τ a ≤ τ ⟨a.val + d, ha⟩ := by
            intro d; induction d with
            | zero => intro _; simp
            | succ d ihd => intro hd; exact le_trans (ihd (by omega)) (hno (a.val + d) hd)
          have hb := hstep (b.val - a.val) (by omega)
          have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin N) = b := by ext; dsimp; omega
          rwa [heq] at hb
        rcases Finset.card_pos.mp (by omega : 0 < invCount τ) with ⟨⟨i, j⟩, hij⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
        exact not_lt_of_ge (hmono i j (le_of_lt hij.1)) hij.2
      rcases hex with ⟨k, hk, hinv_k⟩
      set i : Fin N := ⟨k, by omega⟩; set j : Fin N := ⟨k + 1, hk⟩
      have hij_lt : i < j := by show k < k + 1; omega
      have hij_ne : i ≠ j := ne_of_lt hij_lt
      set τ' : Equiv.Perm (Fin N) := τ * Equiv.swap i j
      have hswap_step : UnimodEquiv
          (Matrix.diagonal fun r : Fin N => ((u r * v (τ r) : ℕ) : ℤ))
          (Matrix.diagonal fun r : Fin N => ((u r * v (τ' r) : ℕ) : ℤ)) := by
        apply unimodEquiv_diag_swap _ _ hij_ne (hu i j (le_of_lt hij_lt))
          (hv (τ j) (τ i) (le_of_lt hinv_k)) (hcop j (τ i)) rfl rfl
        · simp [τ', Equiv.swap_apply_left]
        · simp [τ', Equiv.swap_apply_right]
        · intro r hri hrj; simp [τ', Equiv.swap_apply_of_ne_of_ne hri hrj]
      have hlt_inv : invCount τ' < invCount τ := by
        let S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2 ∧ τ p.2 < τ p.1)
        let S' := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2 ∧ τ' p.2 < τ' p.1)
        let f : Fin N × Fin N → Fin N × Fin N := fun p => (Equiv.swap i j p.1, Equiv.swap i j p.2)
        have hf_inj : Function.Injective f := fun p q hpq =>
          Prod.ext ((Equiv.swap i j).injective (congr_arg Prod.fst hpq))
            ((Equiv.swap i j).injective (congr_arg Prod.snd hpq))
        have hf_sub : S'.image f ⊆ S.erase (i, j) := by
          intro q hq; rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hab
          have hab_ne : (a, b) ≠ (i, j) := by
            rintro ⟨rfl, rfl⟩
            have h1 : τ' j < τ' i := hab.2
            simp only [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
            exact lt_asymm hinv_k h1
          have hord : Equiv.swap i j a < Equiv.swap i j b := by
            have hab_lt : a.val < b.val := hab.1
            by_cases hai : a = i
            · subst hai
              have hbj : b ≠ j := fun h => hab_ne (by rw [h])
              have hi_val : i.val = k := rfl
              have hb_gt : k + 1 < b.val := by have : b.val ≠ k + 1 := fun h => hbj (Fin.ext h); omega
              simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab.1) hbj]
              show k + 1 < b.val; omega
            · by_cases haj : a = j
              · subst haj
                have hb_gt : k + 1 < b.val := hab.1
                have hbi : b ≠ i := fun h => by subst h; omega
                simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi (ne_of_gt hab.1)]
                show k < b.val; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
                by_cases hbi : b = i
                · subst hbi; have ha_lt : a.val < k := hab.1
                  simp [Equiv.swap_apply_left]; show a.val < k + 1; omega
                · by_cases hbj : b = j
                  · subst hbj; have hj_val : j.val = k + 1 := rfl
                    have ha_lt : a.val < k := by have : a.val ≠ k := fun h => hai (Fin.ext h); omega
                    simp [Equiv.swap_apply_right]; show a.val < k; omega
                  · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]; exact hab.1
          have hval : τ (Equiv.swap i j b) < τ (Equiv.swap i j a) := by simpa [τ'] using hab.2
          have hne_ij : f (a, b) ≠ (i, j) := by
            intro h
            have ha_j : a = j := (Equiv.swap i j).injective (by simpa using congr_arg Prod.fst h)
            have hb_i : b = i := (Equiv.swap i j).injective (by simpa using congr_arg Prod.snd h)
            subst ha_j; subst hb_i; exact lt_asymm hij_lt hab.1
          exact Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord, hval⟩⟩
        have hmem_ij : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_lt, hinv_k⟩
        have hc := Finset.card_le_card hf_sub
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_erase_of_mem hmem_ij] at hc
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨(i, j), hmem_ij⟩
        change S'.card < S.card; omega
      exact hswap_step.trans (ih (invCount τ') (by omega) τ' rfl)

-- ============================================================
-- SECTION 4: Cyclotomic Derivative Matrix & Prime-Power Case
-- ============================================================

private lemma derivativeMatrix_eq_toMatrix (n : ℕ) (hn : 1 ≤ n) :
    let f := cyclotomic n ℤ
    let hmon := Polynomial.cyclotomic.monic n ℤ
    let pb := AdjoinRoot.powerBasis' hmon
    let e : Fin pb.dim ≃ Fin f.natDegree := finCongr (AdjoinRoot.powerBasis'_dim hmon)
    derivativeMatrix f =
      Matrix.reindex e e (LinearMap.toMatrix pb.basis pb.basis
        (LinearMap.mulLeft ℤ (AdjoinRoot.mk f f.derivative))) := by
  intro f hmon pb e
  have hdeg_pos : 0 < f.natDegree := by
    rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.mpr (by omega)
  have hrepr : ∀ (g : ℤ[X]) (k : Fin pb.dim),
      pb.basis.repr (AdjoinRoot.mk f g) k = (g.modByMonic f).coeff k.val := by
    intro g k
    set r := g.modByMonic f
    have hmk : AdjoinRoot.mk f g = AdjoinRoot.mk f r := by
      have hdiv := Polynomial.modByMonic_add_div g f
      have := congr_arg (AdjoinRoot.mk f) hdiv
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at this
      exact this.symm
    have hpoly : r = ∑ m : Fin pb.dim, C (r.coeff m.val) * X ^ m.val := by
      rw [Fin.sum_univ_eq_sum_range (fun m => C (r.coeff m) * X ^ m) pb.dim,
        AdjoinRoot.powerBasis'_dim hmon]
      by_cases hr0 : r = 0
      · rw [hr0]; simp
      · have h := Polynomial.as_sum_range' r f.natDegree (Polynomial.natDegree_modByMonic_lt g hmon (by
          intro h1; have := congr_arg Polynomial.natDegree h1; simp at this; omega))
        have hmon_eq : ∀ (i : ℕ) (c : ℤ), Polynomial.monomial i c = C c * X ^ i := by
          intro i c; ext k
          by_cases hk : k = i
          · subst hk; simp [Polynomial.coeff_C_mul]
          · simp [Polynomial.coeff_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk, Ne.symm hk]
        simpa only [hmon_eq] using h
    have hsum : AdjoinRoot.mk f r = ∑ m : Fin pb.dim, r.coeff m.val • pb.basis m := by
      conv_lhs => rw [hpoly]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro m _
      rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, PowerBasis.basis_eq_pow,
        AdjoinRoot.powerBasis'_gen, Algebra.smul_def]
      rfl
    rw [hmk, hsum, map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ext i j
  simp only [derivativeMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  have hb : pb.basis (e.symm j) = AdjoinRoot.mk f (X ^ j.val) := by
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X, ← map_pow]; rfl
  rw [hb, ← map_mul, mul_comm f.derivative, hrepr]; rfl

private lemma unimodEquiv_of_linearEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℤ M₁]
    [AddCommGroup M₂] [Module ℤ M₂]
    (e : M₁ ≃ₗ[ℤ] M₂) (b₁ : Module.Basis ι ℤ M₁) (b₂ : Module.Basis κ ℤ M₂) (eι : ι ≃ κ)
    (φ₁ : M₁ →ₗ[ℤ] M₁) (φ₂ : M₂ →ₗ[ℤ] M₂) (hcomm : ∀ x, e (φ₁ x) = φ₂ (e x)) :
    UnimodEquiv (LinearMap.toMatrix b₁ b₁ φ₁)
      (Matrix.reindex eι.symm eι.symm (LinearMap.toMatrix b₂ b₂ φ₂)) := by
  let b₂' : Module.Basis ι ℤ M₁ := (b₂.reindex eι.symm).map e.symm
  let P : Matrix ι ι ℤ := LinearMap.toMatrix b₁ b₂' LinearMap.id
  let Pinv : Matrix ι ι ℤ := LinearMap.toMatrix b₂' b₁ LinearMap.id
  have hPP : P * Pinv = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hPinvP : Pinv * P = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  refine ⟨P, Pinv, isUnit_det_of_mul_eq_one hPP, isUnit_det_of_mul_eq_one hPinvP, ?_⟩
  have hmul : P * LinearMap.toMatrix b₁ b₁ φ₁ * Pinv = LinearMap.toMatrix b₂' b₂' φ₁ := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.comp_id]
  rw [hmul]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
    b₂', Module.Basis.map_apply, Module.Basis.reindex_apply, Module.Basis.map_repr,
    LinearEquiv.symm_symm, Equiv.symm_symm, LinearEquiv.trans_apply]
  rw [hcomm, e.apply_symm_apply, Module.Basis.repr_reindex_apply]
  simp

private lemma unimodEquiv_mulLeft_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (b : Module.Basis ι ℤ R) (u : Rˣ) (a : R) :
    UnimodEquiv
      (LinearMap.toMatrix b b (LinearMap.mulLeft ℤ a))
      (LinearMap.toMatrix b b (LinearMap.mulLeft ℤ ((u : R) * a))) := by
  let U := LinearMap.toMatrix b b (LinearMap.mulLeft ℤ (u : R))
  let Uinv := LinearMap.toMatrix b b (LinearMap.mulLeft ℤ ((u⁻¹ : Rˣ) : R))
  have hUU : U * Uinv = 1 := by
    rw [← LinearMap.toMatrix_comp]
    have hcomp : LinearMap.mulLeft ℤ (u : R) ∘ₗ LinearMap.mulLeft ℤ ((u⁻¹ : Rˣ) : R) = LinearMap.id := by
      ext x; simp [← mul_assoc]
    rw [hcomp, LinearMap.toMatrix_id]
  refine ⟨U, 1, isUnit_det_of_mul_eq_one hUU, by simp, ?_⟩
  rw [Matrix.mul_one, ← LinearMap.toMatrix_comp]
  congr 1; ext x; simp

private lemma prime_pow_derivative_identity {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    let f := cyclotomic (p ^ e) ℤ
    let q := p ^ (e - 1)
    let ζ : AdjoinRoot f := AdjoinRoot.root f
    ζ ^ (p * q) = 1 ∧
    ((ζ ^ q - 1) * (ζ * AdjoinRoot.mk f f.derivative) = ((p ^ e : ℕ) : AdjoinRoot f)) ∧
    (ζ * AdjoinRoot.mk f f.derivative =
      (q : ℤ) • (- ∑ k ∈ Finset.range (p - 1), ((p - 1 - k : ℕ) : ℤ) • (ζ ^ q) ^ k)) := by
  intro f q ζ
  have heq : e = (e - 1) + 1 := by omega
  have hgeom : f = ∑ k ∈ Finset.range p, (X ^ q) ^ k := by
    dsimp only [f, q]; conv_lhs => rw [heq]
    exact Polynomial.cyclotomic_prime_pow_eq_geom_sum hp
  have hmul : f * (X ^ q - 1) = X ^ (p * q) - 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have h1 := Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p (e - 1)
    dsimp only [f, q]; conv_lhs => rw [heq]
    rw [mul_comm p (p ^ (e - 1)), ← pow_succ]; exact h1
  have hζ_pow : ζ ^ (p * q) = 1 := by
    have h0 := congr_arg (AdjoinRoot.mk f) hmul
    rw [map_mul, AdjoinRoot.mk_self, zero_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h0
    exact sub_eq_zero.mp h0.symm
  have hsum0 : ∑ k ∈ Finset.range p, (ζ ^ q) ^ k = 0 := by
    have h0 := congr_arg (AdjoinRoot.mk f) hgeom
    rw [AdjoinRoot.mk_self, map_sum] at h0
    simpa [AdjoinRoot.mk_X] using h0.symm
  have hXderiv : X * f.derivative =
      (q : ℤ) • ∑ k ∈ Finset.range p, (k : ℤ) • (X ^ q) ^ k := by
    rw [hgeom, map_sum, Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [← pow_mul, Polynomial.derivative_X_pow]
    rcases k with _ | k
    · simp
    · have hpos : 1 ≤ q * (k + 1) := Nat.mul_pos (pow_pos hp.pos _) (Nat.succ_pos k)
      have hpow : X ^ (q * (k + 1) - 1) * (X : ℤ[X]) = X ^ (q * (k + 1)) := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [C_eq_natCast, mul_comm (X : ℤ[X]), mul_assoc, hpow, pow_mul]
      simp only [zsmul_eq_mul]; push_cast; ring
  set g : AdjoinRoot f := ∑ k ∈ Finset.range p, (k : ℤ) • (ζ ^ q) ^ k
  have hζderiv : ζ * AdjoinRoot.mk f f.derivative = (q : ℤ) • g := by
    have h1 := congr_arg (AdjoinRoot.mk f) hXderiv
    rw [map_mul, AdjoinRoot.mk_X, map_zsmul, map_sum] at h1
    simpa [g, AdjoinRoot.mk_X] using h1
  have htele : (ζ ^ q - 1) * g = (p : AdjoinRoot f) := by
    have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
    have h1 : (ζ ^ q - 1) * g =
        ∑ k ∈ Finset.range p, (k : ℤ) • (ζ ^ q) ^ (k + 1) -
        ∑ k ∈ Finset.range p, (k : ℤ) • (ζ ^ q) ^ k := by
      rw [sub_mul, one_mul, Finset.mul_sum]; congr 1
      apply Finset.sum_congr rfl; intro k _; rw [mul_smul_comm, pow_succ']
    have h2 : ∑ k ∈ Finset.range p, (k : ℤ) • (ζ ^ q) ^ (k + 1) =
        ((p - 1 : ℕ) : ℤ) • (ζ ^ q) ^ p +
        ∑ k ∈ Finset.range (p - 1), (k : ℤ) • (ζ ^ q) ^ (k + 1) := by
      conv_lhs => rw [hp1]
      rw [Finset.sum_range_succ, add_comm, ← hp1]
    have h3 : ∑ k ∈ Finset.range p, (k : ℤ) • (ζ ^ q) ^ k =
        ∑ k ∈ Finset.range (p - 1), ((k + 1 : ℕ) : ℤ) • (ζ ^ q) ^ (k + 1) := by
      conv_lhs => rw [hp1]
      rw [Finset.sum_range_succ']; simp
    have h4 : ∑ k ∈ Finset.range (p - 1), (k : ℤ) • (ζ ^ q) ^ (k + 1) -
        ∑ k ∈ Finset.range (p - 1), ((k + 1 : ℕ) : ℤ) • (ζ ^ q) ^ (k + 1) =
        - ∑ k ∈ Finset.range (p - 1), (ζ ^ q) ^ (k + 1) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _
      push_cast; rw [add_smul, one_smul]; abel
    have h5 : ∑ k ∈ Finset.range (p - 1), (ζ ^ q) ^ (k + 1) = -1 := by
      rw [hp1, Finset.sum_range_succ'] at hsum0
      simp only [pow_zero] at hsum0
      exact eq_neg_of_add_eq_zero_left hsum0
    have hζqp : (ζ ^ q) ^ p = 1 := by rw [← pow_mul, mul_comm q p, hζ_pow]
    rw [h1, h2, h3, add_sub_assoc, h4, h5, hζqp]
    simp only [zsmul_eq_mul, mul_one, Int.cast_natCast]
    rw [Nat.cast_sub hp.one_le]; simp
  have hg_alt : g = - ∑ k ∈ Finset.range (p - 1), ((p - 1 - k : ℕ) : ℤ) • (ζ ^ q) ^ k := by
    have hp1 : p = (p - 1) + 1 := by have := hp.two_le; omega
    have hlast : (ζ ^ q) ^ (p - 1) = - ∑ k ∈ Finset.range (p - 1), (ζ ^ q) ^ k := by
      rw [hp1, Finset.sum_range_succ] at hsum0
      exact eq_neg_of_add_eq_zero_right hsum0
    unfold g; conv_lhs => rw [hp1]
    rw [Finset.sum_range_succ, hlast, smul_neg, Finset.smul_sum, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k hk
    have hkle : k ≤ p - 1 := le_of_lt (Finset.mem_range.mp hk)
    simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_sub hkle]
    push_cast; ring
  refine ⟨hζ_pow, ?_, ?_⟩
  · rw [hζderiv, mul_smul_comm, htele]
    simp only [zsmul_eq_mul, Int.cast_natCast]
    rw [← Nat.cast_mul]; congr 1
    calc q * p = p ^ (e - 1) * p := rfl
      _ = p ^ ((e - 1) + 1) := (pow_succ _ _).symm
      _ = p ^ e := by rw [← heq]
  · rw [hζderiv, hg_alt]

private lemma unimodEquiv_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    let f := cyclotomic (p ^ e) ℤ
    let e_deg : Fin f.natDegree ≃ Fin (p ^ e).totient := finCongr (Polynomial.natDegree_cyclotomic _ ℤ)
    UnimodEquiv (Matrix.reindex e_deg e_deg (derivativeMatrix f))
      (Matrix.diagonal fun i : Fin (p ^ e).totient => (smithVec (p ^ e) i : ℤ)) := by
  intro f e_deg
  have hmon := Polynomial.cyclotomic.monic (p ^ e) ℤ
  set pb := AdjoinRoot.powerBasis' hmon
  set ζ := AdjoinRoot.root f
  set q := p ^ (e - 1); set m := p - 1
  have hm_pos : 0 < m := by have := hp.two_le; omega
  have hq_pos : 0 < q := pow_pos hp.pos _
  have htot : (p ^ e).totient = m * q := by rw [Nat.totient_prime_pow hp he, mul_comm]
  have hid := prime_pow_derivative_identity hp he
  have hζ_unit : IsUnit ζ := isUnit_of_pow_eq_one' hid.1 (Nat.mul_pos hp.pos hq_pos)
  rcases hζ_unit with ⟨uζ, huζ⟩
  have hdm := derivativeMatrix_eq_toMatrix (p ^ e) (Nat.one_le_pow e p hp.pos)
  set e1 : Fin pb.dim ≃ Fin (p ^ e).totient :=
    (finCongr (AdjoinRoot.powerBasis'_dim hmon)).trans e_deg
  have hstep1 : UnimodEquiv (Matrix.reindex e_deg e_deg (derivativeMatrix f))
      (Matrix.reindex e1 e1 (LinearMap.toMatrix pb.basis pb.basis
        (LinearMap.mulLeft ℤ (ζ * AdjoinRoot.mk f f.derivative)))) := by
    rw [hdm, matrix_reindex_comp]
    have hmul := unimodEquiv_mulLeft_unit pb.basis uζ (AdjoinRoot.mk f f.derivative)
    rw [huζ] at hmul; exact hmul.reindex e1
  set eProd : Fin m × Fin q ≃ Fin (p ^ e).totient := finProdFinEquiv.trans (finCongr htot.symm)
  set M : Matrix (Fin m × Fin q) (Fin m × Fin q) ℤ :=
    Matrix.reindex (e1.trans eProd.symm) (e1.trans eProd.symm)
      (LinearMap.toMatrix pb.basis pb.basis (LinearMap.mulLeft ℤ (ζ * AdjoinRoot.mk f f.derivative)))
  let P_dom : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    if i = j then 1 else if i.val + 1 = j.val then -1 else 0
  let P_dom_inv : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => if i.val ≤ j.val then 1 else 0
  have hPdom : P_dom * P_dom_inv = 1 := by
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hik : i.val + 1 < m
    · set i1 : Fin m := ⟨i.val + 1, hik⟩
      have hne : i ≠ i1 := by intro h; have := congr_arg Fin.val h; dsimp [i1] at this; omega
      have hsub : ∀ j ∈ (Finset.univ : Finset (Fin m)), j ∉ ({i, i1} : Finset (Fin m)) →
          P_dom i j * P_dom_inv j k = 0 := by
        intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [P_dom, Ne.symm hj.1, show i.val + 1 ≠ j.val from fun h => hj.2 (Fin.ext h.symm)]
      rw [← Finset.sum_subset (Finset.subset_univ {i, i1}) hsub, Finset.sum_pair hne]
      simp only [P_dom, P_dom_inv, Matrix.of_apply, ↓reduceIte, hne, show i.val + 1 = i1.val from rfl]
      by_cases h1 : i.val ≤ k.val <;> by_cases h2 : i.val + 1 ≤ k.val
      · simp [i1, h1, h2, show i ≠ k from fun h => by subst h; omega]
      · simp [i1, h1, h2, Fin.ext (by omega : i.val = k.val)]
      · omega
      · simp [i1, h1, h2, show i ≠ k from fun h => by subst h; omega]
    · rw [Finset.sum_eq_single i]
      · simp only [P_dom, P_dom_inv, Matrix.of_apply, ↓reduceIte]
        by_cases h1 : i.val ≤ k.val
        · simp [h1, Fin.ext (by omega : i.val = k.val)]
        · simp [h1, show i ≠ k from fun h => by subst h; omega]
      · intro j _ hji; simp [P_dom, hji.symm, show i.val + 1 ≠ j.val by omega]
      · intro h; exact absurd (Finset.mem_univ i) h
  let last : Fin m := ⟨m - 1, by omega⟩
  let P_cod : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    if j.val = 0 then -((m - i.val : ℕ) : ℤ) else if i.val + 1 = j.val then 1 else 0
  let P_cod_inv : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    if i.val = 0 then (if j = last then -1 else 0)
    else (if j.val + 1 = i.val then 1 else 0) + (if j = last then -((m - i.val + 1 : ℕ) : ℤ) else 0)
  have hPcod : P_cod_inv * P_cod = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi0 : i.val = 0
    · rw [Finset.sum_eq_single last]
      · simp only [P_cod_inv, P_cod, Matrix.of_apply, hi0, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · simp [hj0, Fin.ext (by omega : i.val = j.val), last, show m - (m - 1) = 1 by omega]
        · simp [hj0, show i ≠ j from fun h => by subst h; exact hj0 hi0, show last.val + 1 ≠ j.val by dsimp [last]; omega]
      · intro k _ hkl; simp [P_cod_inv, hi0, hkl]
      · intro h; exact absurd (Finset.mem_univ last) h
    · set iPrev : Fin m := ⟨i.val - 1, by omega⟩
      have hne_pl : iPrev ≠ last := by intro h; have := congr_arg Fin.val h; dsimp [iPrev, last] at this; omega
      have hsub : ∀ k ∈ (Finset.univ : Finset (Fin m)), k ∉ ({iPrev, last} : Finset (Fin m)) →
          P_cod_inv i k * P_cod k j = 0 := by
        intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [P_cod_inv, hi0, show k.val + 1 ≠ i.val from fun h => hk.1 (Fin.ext (by dsimp [iPrev]; omega)), hk.2]
      rw [← Finset.sum_subset (Finset.subset_univ {iPrev, last}) hsub, Finset.sum_pair hne_pl]
      have hlast_ne : last.val + 1 ≠ i.val := by dsimp [last]; omega
      simp only [P_cod_inv, P_cod, Matrix.of_apply, hi0, ↓reduceIte, hne_pl, hlast_ne,
        show iPrev.val + 1 = i.val by dsimp [iPrev]; omega, add_zero, zero_add]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte, show i ≠ j from fun h => by subst h; exact hi0 hj0]
        rw [show m - iPrev.val = m - i.val + 1 by dsimp [iPrev]; omega,
          show m - last.val = 1 by dsimp [last]; omega]; ring
      · simp only [hj0, ↓reduceIte, show last.val + 1 ≠ j.val by dsimp [last]; omega, mul_zero, add_zero, one_mul]
        by_cases hij : i = j
        · subst hij; simp [iPrev, show i.val - 1 + 1 = i.val by omega]
        · simp [hij, show i.val ≠ j.val from fun h => hij (Fin.ext h),
            show iPrev.val + 1 ≠ j.val from fun h => hij (Fin.ext (by dsimp [iPrev] at h; omega))]
  let U := Matrix.kroneckerMap (· * ·) P_cod_inv (1 : Matrix (Fin q) (Fin q) ℤ)
  let V := Matrix.kroneckerMap (· * ·) P_dom (1 : Matrix (Fin q) (Fin q) ℤ)
  let Dmat : Matrix (Fin m × Fin q) (Fin m × Fin q) ℤ :=
    Matrix.diagonal fun p_idx => if p_idx.1.val = 0 then (q : ℤ) else ((p * q : ℕ) : ℤ)
  have hU_unit : IsUnit U.det := by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]; exact (isUnit_det_of_mul_eq_one hPcod).pow _
  have hV_unit : IsUnit V.det := by
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]; exact (isUnit_det_of_mul_eq_one hPdom).pow _
  have hMV : M * V = Matrix.kroneckerMap (· * ·) P_cod (1 : Matrix (Fin q) (Fin q) ℤ) * Dmat := by
    set b := pb.basis.reindex (e1.trans eProd.symm)
    have hM_eq : M = LinearMap.toMatrix b b (LinearMap.mulLeft ℤ (ζ * AdjoinRoot.mk f f.derivative)) := by
      ext x y
      simp only [M, b, Matrix.reindex_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply,
        Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
    have hb_val : ∀ (j : Fin m) (r : Fin q), b (j, r) = (ζ ^ q) ^ j.val * ζ ^ r.val := by
      intro j r
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
        PowerBasis.basis_eq_pow]
      have hidx : (e1.symm (eProd (j, r))).val = j.val * q + r.val := by
        simp [e1, eProd, e_deg, finProdFinEquiv]; ring
      rw [hidx, mul_comm j.val q, pow_add, pow_mul]
      dsimp only [pb, ζ]; rw [AdjoinRoot.powerBasis'_gen]
    rw [hM_eq]; ext ⟨i, s⟩ ⟨j, r⟩
    have hcol : ∀ (col : Fin m × Fin q),
        ∑ x : Fin m × Fin q, (LinearMap.toMatrix b b (LinearMap.mulLeft ℤ (ζ * AdjoinRoot.mk f f.derivative)) * V) x col • b x =
        ∑ x : Fin m × Fin q, (Matrix.kroneckerMap (· * ·) P_cod (1 : Matrix (Fin q) (Fin q) ℤ) * Dmat) x col • b x := by
      rintro ⟨j0, r0⟩
      have hLHS : ∑ x : Fin m × Fin q,
            (LinearMap.toMatrix b b (LinearMap.mulLeft ℤ (ζ * AdjoinRoot.mk f f.derivative)) * V) x (j0, r0) • b x =
          (ζ * AdjoinRoot.mk f f.derivative) * (∑ y : Fin m × Fin q, V y (j0, r0) • b y) := by
        rw [Finset.mul_sum]
        have hstep : ∀ y, (ζ * AdjoinRoot.mk f f.derivative) * (V y (j0, r0) • b y) =
            ∑ x, (LinearMap.toMatrix b b (LinearMap.mulLeft ℤ (ζ * AdjoinRoot.mk f f.derivative)) x y * V y (j0, r0)) • b x := by
          intro y; rw [mul_smul_comm]
          have hrep := b.sum_repr ((ζ * AdjoinRoot.mk f f.derivative) * b y)
          rw [← hrep, Finset.smul_sum]; apply Finset.sum_congr rfl; intro x _
          rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, smul_smul, mul_comm]
        simp_rw [hstep]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]; rfl
      rw [hLHS]
      have hVsum : ∑ y : Fin m × Fin q, V y (j0, r0) • b y =
          if j0.val = 0 then ζ ^ r0.val
          else ((ζ ^ q) ^ j0.val - (ζ ^ q) ^ (j0.val - 1)) * ζ ^ r0.val := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ j1 : Fin m, ∑ r1 : Fin q, V (j1, r1) (j0, r0) • b (j1, r1) =
            P_dom j1 j0 • b (j1, r0) := by
          intro j1; rw [Finset.sum_eq_single r0]
          · simp [V]
          · intro r1 _ hr1; simp [V, hr1]
          · intro h; exact absurd (Finset.mem_univ r0) h
        simp_rw [hinner]
        by_cases hj0 : j0.val = 0
        · rw [if_pos hj0, Finset.sum_eq_single j0]
          · simp [P_dom, hb_val, hj0]
          · intro j1 _ hj1; simp [P_dom, hj1, hj0]
          · intro h; exact absurd (Finset.mem_univ j0) h
        · rw [if_neg hj0]
          set jPrev : Fin m := ⟨j0.val - 1, by omega⟩
          have hne : j0 ≠ jPrev := by intro h; have := congr_arg Fin.val h; dsimp [jPrev] at this; omega
          have hsub : ∀ j1 ∈ (Finset.univ : Finset (Fin m)), j1 ∉ ({j0, jPrev} : Finset (Fin m)) →
              P_dom j1 j0 • b (j1, r0) = 0 := by
            intro j1 _ hj1; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj1
            simp [P_dom, hj1.1, show j1.val + 1 ≠ j0.val from fun h => hj1.2 (Fin.ext (by dsimp [jPrev]; omega))]
          rw [← Finset.sum_subset (Finset.subset_univ {j0, jPrev}) hsub, Finset.sum_pair hne]
          simp [P_dom, hne.symm, show jPrev.val + 1 = j0.val by dsimp [jPrev]; omega, hb_val, jPrev, sub_mul, sub_eq_add_neg]; ring
      have hRHS : ∑ x : Fin m × Fin q,
            (Matrix.kroneckerMap (· * ·) P_cod (1 : Matrix (Fin q) (Fin q) ℤ) * Dmat) x (j0, r0) • b x =
          if j0.val = 0 then (q : ℤ) • (- ∑ k ∈ Finset.range m, ((m - k : ℕ) : ℤ) • (ζ ^ q) ^ k) * ζ ^ r0.val
          else ((p * q : ℕ) : ℤ) • ((ζ ^ q) ^ (j0.val - 1) * ζ ^ r0.val) := by
        dsimp only [Dmat]; simp_rw [Matrix.mul_diagonal]; rw [Fintype.sum_prod_type]
        have hinner : ∀ i1 : Fin m, ∑ s1 : Fin q,
            (Matrix.kroneckerMap (· * ·) P_cod (1 : Matrix (Fin q) (Fin q) ℤ) (i1, s1) (j0, r0) *
              (if j0.val = 0 then (q : ℤ) else ((p * q : ℕ) : ℤ))) • b (i1, s1) =
            (P_cod i1 j0 * (if j0.val = 0 then (q : ℤ) else ((p * q : ℕ) : ℤ))) • b (i1, r0) := by
          intro i1; rw [Finset.sum_eq_single r0]
          · simp
          · intro s1 _ hs1; simp [hs1]
          · intro h; exact absurd (Finset.mem_univ r0) h
        simp_rw [hinner]
        by_cases hj0 : j0.val = 0
        · rw [if_pos hj0]; simp only [P_cod, Matrix.of_apply, hj0, ↓reduceIte, hb_val]
          rw [Fin.sum_univ_eq_sum_range (fun k => (-((m - k : ℕ) : ℤ) * (q : ℤ)) • ((ζ ^ q) ^ k * ζ ^ r0.val)) m]
          rw [smul_mul_assoc, neg_mul, smul_neg, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro k _
          simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_natCast]; ring
        · rw [if_neg hj0]
          set jPrev : Fin m := ⟨j0.val - 1, by omega⟩
          rw [Finset.sum_eq_single jPrev]
          · simp [P_cod, hj0, jPrev, show j0.val - 1 + 1 = j0.val by omega, hb_val]
          · intro i1 _ hi1
            simp [P_cod, hj0, show i1.val + 1 ≠ j0.val from fun h => hi1 (Fin.ext (by dsimp [jPrev]; omega))]
          · intro h; exact absurd (Finset.mem_univ jPrev) h
      rw [hVsum, hRHS]
      by_cases hj0 : j0.val = 0
      · rw [if_pos hj0, if_pos hj0, hid.2.2]
      · rw [if_neg hj0, if_neg hj0]
        have hfac : (ζ ^ q) ^ j0.val - (ζ ^ q) ^ (j0.val - 1) = (ζ ^ q - 1) * (ζ ^ q) ^ (j0.val - 1) := by
          have h1 : (ζ ^ q) ^ j0.val = (ζ ^ q) * (ζ ^ q) ^ (j0.val - 1) := by
            conv_lhs => rw [show j0.val = (j0.val - 1) + 1 by omega]
            rw [pow_succ']
          rw [h1]; ring
        rw [hfac]
        have hpe_nat : p ^ e = p * q := by
          dsimp only [q]; conv_lhs => rw [show e = (e - 1) + 1 by omega]
          rw [pow_succ, mul_comm]
        have hpe_eq : ((p ^ e : ℕ) : AdjoinRoot f) = ((p * q : ℕ) : AdjoinRoot f) := by
          rw [hpe_nat]
        calc (ζ * AdjoinRoot.mk f f.derivative) * (((ζ ^ q - 1) * (ζ ^ q) ^ (j0.val - 1)) * ζ ^ r0.val)
            = ((ζ ^ q - 1) * (ζ * AdjoinRoot.mk f f.derivative)) * ((ζ ^ q) ^ (j0.val - 1) * ζ ^ r0.val) := by ring
          _ = ((p ^ e : ℕ) : AdjoinRoot f) * ((ζ ^ q) ^ (j0.val - 1) * ζ ^ r0.val) := by rw [hid.2.1]
          _ = ((p * q : ℕ) : ℤ) • ((ζ ^ q) ^ (j0.val - 1) * ζ ^ r0.val) := by
                rw [hpe_eq, zsmul_eq_mul, Int.cast_natCast]
    have hEq := congr_arg (fun z => b.repr z (i, s)) (hcol (j, r))
    simpa only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hEq
  have hUMV : U * M * V = Dmat := by
    rw [Matrix.mul_assoc, hMV, ← Matrix.mul_assoc]
    have hUU : U * Matrix.kroneckerMap (· * ·) P_cod (1 : Matrix (Fin q) (Fin q) ℤ) = 1 := by
      dsimp only [U]; rw [← Matrix.mul_kronecker_mul, hPcod, Matrix.mul_one, Matrix.one_kronecker_one]
    rw [hUU, Matrix.one_mul]
  have hstep2' : UnimodEquiv (Matrix.reindex eProd eProd M) (Matrix.reindex eProd eProd Dmat) :=
    UnimodEquiv.reindex eProd ⟨U, V, hU_unit, hV_unit, hUMV⟩
  have hM_back : Matrix.reindex eProd eProd M =
      Matrix.reindex e1 e1 (LinearMap.toMatrix pb.basis pb.basis
        (LinearMap.mulLeft ℤ (ζ * AdjoinRoot.mk f f.derivative))) := by
    dsimp only [M]; rw [matrix_reindex_comp]; ext i j; simp
  have hDmat_eq : Matrix.reindex eProd eProd Dmat =
      Matrix.diagonal fun i : Fin (p ^ e).totient => (smithVec (p ^ e) i : ℤ) := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Dmat, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hpf : (p ^ e).primeFactors = {p} := (Nat.primeFactors_pow p (by omega)).trans hp.primeFactors
      have hfac : (p ^ e).factorization p = e := by rw [Nat.factorization_pow]; simp [hp.factorization_self]
      have hdiv : (p ^ e).totient / (p - 1) = q := by rw [htot, mul_comm, Nat.mul_div_cancel _ hm_pos]
      have hfst : (eProd.symm i).1.val = i.val / q := by simp [eProd, finProdFinEquiv]
      unfold smithVec localFactor; rw [hpf, Finset.prod_singleton, hfac, hdiv, hfst]
      have hiff : i.val / q = 0 ↔ i.val < q := Nat.div_eq_zero_iff.trans (by simp [hq_pos.ne'])
      by_cases hlt : i.val < q
      · rw [if_pos (hiff.mpr hlt), if_pos hlt]
      · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
        have hpe_nat : p ^ e = p * q := by
          dsimp only [q]; conv_lhs => rw [show e = (e - 1) + 1 by omega]
          rw [pow_succ, mul_comm]
        rw [hpe_nat]
    · simp [hij, show eProd.symm i ≠ eProd.symm j from fun h => hij (eProd.symm.injective h)]
  rw [hM_back, hDmat_eq] at hstep2'
  exact hstep1.trans hstep2'

-- ============================================================
-- SECTION 5: Coprime Tensor Product & Derivative Factorization
-- ============================================================

private lemma cyclotomic_dvd_comp_X_pow (a b : ℕ) (hb : 1 ≤ b) :
    cyclotomic (a * b) ℤ ∣ (cyclotomic a ℤ).comp (X ^ b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb1 : b = 1
    · subst hb1; simp
    · have hp := Nat.minFac_prime hb1; set p := b.minFac
      rcases Nat.minFac_dvd b with ⟨c, hc⟩
      have hc_pos : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with rfl | hpos <;> omega
      have hc_lt : c < b := by rw [hc]; exact lt_mul_of_one_lt_left hc_pos hp.one_lt
      rcases ih c hc_lt hc_pos with ⟨W, hW⟩
      have hcomp_eq : (cyclotomic a ℤ).comp (X ^ b) = ((cyclotomic a ℤ).comp (X ^ c)).comp (X ^ p) := by
        rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, hc, mul_comm]
      rw [hcomp_eq, hW, Polynomial.mul_comp, show a * b = (a * c) * p by rw [hc]; ring]
      by_cases hpd : p ∣ a * c
      · rw [← cyclotomic_mul_prime_dvd_comp hp hpd]; exact dvd_mul_right _ _
      · rw [← cyclotomic_mul_prime_not_dvd_comp hp hpd]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma cyclotomic_expand_prime_pow_mul {p e b : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hndvd : ¬ p ∣ b) :
    (cyclotomic b ℤ).comp (X ^ (p ^ e)) =
      cyclotomic (p ^ e * b) ℤ * (cyclotomic b ℤ).comp (X ^ (p ^ (e - 1))) := by
  have heq : e = (e - 1) + 1 := by omega
  set k := e - 1
  have h1 : (cyclotomic b ℤ).comp (X ^ p) = cyclotomic (b * p) ℤ * cyclotomic b ℤ :=
    (cyclotomic_mul_prime_not_dvd_comp hp hndvd).symm
  have hstep : ∀ t : ℕ, cyclotomic (b * p ^ (t + 1)) ℤ = (cyclotomic (b * p) ℤ).comp (X ^ (p ^ t)) := by
    intro t; induction t with
    | zero => simp
    | succ t iht =>
      have : b * p ^ (t + 2) = (b * p ^ (t + 1)) * p := by ring
      rw [this, cyclotomic_mul_prime_dvd_comp hp (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) b),
        iht, Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, pow_succ']
  have hcomp := congr_arg (fun q : ℤ[X] => q.comp (X ^ (p ^ k))) h1
  rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
    Polynomial.mul_comp, ← hstep k, ← pow_succ, ← heq, mul_comm b (p ^ e)] at hcomp
  exact hcomp

private lemma adjoinRoot_cyclotomic_isDomain {n : ℕ} (hn : 1 ≤ n) :
    IsDomain (AdjoinRoot (cyclotomic n ℤ)) := by
  have hirr : Irreducible (cyclotomic n ℤ) := Polynomial.cyclotomic.irreducible (by omega)
  have hprime : Prime (cyclotomic n ℤ) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have : (Ideal.span ({cyclotomic n ℤ} : Set ℤ[X])).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  exact Ideal.Quotient.isDomain (Ideal.span {cyclotomic n ℤ})

private lemma adjoinRoot_root_pow_eq_one {n : ℕ} (hn : 1 ≤ n) :
    (AdjoinRoot.root (cyclotomic n ℤ)) ^ n = 1 := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) ℤ
  have hdvd : cyclotomic n ℤ ∣ X ^ n - 1 := by
    rw [← hprod]; exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n (by omega))
  rcases hdvd with ⟨W, hW⟩
  have h0 := congr_arg (AdjoinRoot.mk (cyclotomic n ℤ)) hW
  rw [map_mul, AdjoinRoot.mk_self, zero_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h0
  exact sub_eq_zero.mp h0

private lemma aeval_cyclotomic_pow_eq_zero {a b : ℕ} (hb : 1 ≤ b) :
    Polynomial.aeval ((AdjoinRoot.root (cyclotomic (a * b) ℤ)) ^ b) (cyclotomic a ℤ) = 0 := by
  rcases cyclotomic_dvd_comp_X_pow a b hb with ⟨W, hW⟩
  have h1 : Polynomial.aeval ((AdjoinRoot.root (cyclotomic (a * b) ℤ)) ^ b) (cyclotomic a ℤ) =
      AdjoinRoot.mk (cyclotomic (a * b) ℤ) ((cyclotomic a ℤ).comp (X ^ b)) := by
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
  rw [h1, hW, map_mul, AdjoinRoot.mk_self, zero_mul]

private lemma adjoinRoot_cyclotomic_tensor_equiv {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    let Ra := AdjoinRoot (cyclotomic a ℤ)
    let Rb := AdjoinRoot (cyclotomic b ℤ)
    let Rab := AdjoinRoot (cyclotomic (a * b) ℤ)
    let fa : Ra →ₐ[ℤ] Rab := AdjoinRoot.liftAlgHom (cyclotomic a ℤ) (Algebra.ofId ℤ Rab)
      ((AdjoinRoot.root (cyclotomic (a * b) ℤ)) ^ b)
      (by exact aeval_cyclotomic_pow_eq_zero hb)
    let fb : Rb →ₐ[ℤ] Rab := AdjoinRoot.liftAlgHom (cyclotomic b ℤ) (Algebra.ofId ℤ Rab)
      ((AdjoinRoot.root (cyclotomic (a * b) ℤ)) ^ a)
      (by
        have h := aeval_cyclotomic_pow_eq_zero (a := b) (b := a) ha
        rw [mul_comm b a] at h; exact h)
    Function.Bijective (Algebra.TensorProduct.lift fa fb (fun _ _ => Commute.all _ _)) := by
  intro Ra Rb Rab fa fb
  set Ψ : TensorProduct ℤ Ra Rb →ₐ[ℤ] Rab := Algebra.TensorProduct.lift fa fb (fun _ _ => Commute.all _ _)
  have hsurj : Function.Surjective Ψ := by
    set ζa : Ra := AdjoinRoot.root (cyclotomic a ℤ)
    set ζb : Rb := AdjoinRoot.root (cyclotomic b ℤ)
    set ζab : Rab := AdjoinRoot.root (cyclotomic (a * b) ℤ)
    rcases isUnit_of_pow_eq_one' (adjoinRoot_root_pow_eq_one ha) ha with ⟨ua, hua⟩
    rcases isUnit_of_pow_eq_one' (adjoinRoot_root_pow_eq_one hb) hb with ⟨ub, hub⟩
    rcases isUnit_of_pow_eq_one' (adjoinRoot_root_pow_eq_one (Nat.mul_pos ha hb)) (Nat.mul_pos ha hb) with ⟨uab, huab⟩
    have hbez := Nat.gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one] at hbez
    set u : ℤ := Nat.gcdA a b; set v : ℤ := Nat.gcdB a b
    have huv : (a : ℤ) * u + (b : ℤ) * v = 1 := by simpa [u, v] using hbez.symm
    let U1 : (TensorProduct ℤ Ra Rb)ˣ :=
      Units.map (Algebra.TensorProduct.includeLeft : Ra →ₐ[ℤ] TensorProduct ℤ Ra Rb).toMonoidHom ua
    let U2 : (TensorProduct ℤ Ra Rb)ˣ :=
      Units.map (Algebra.TensorProduct.includeRight : Rb →ₐ[ℤ] TensorProduct ℤ Ra Rb).toMonoidHom ub
    let t : TensorProduct ℤ Ra Rb := ((U1 ^ v * U2 ^ u : (TensorProduct ℤ Ra Rb)ˣ) : TensorProduct ℤ Ra Rb)
    have hΨt : Ψ t = ζab := by
      have h1 : Units.map Ψ.toMonoidHom U1 = uab ^ b := by
        ext; change Ψ (TensorProduct.tmul ℤ (ua : Ra) 1) = (uab : Rab) ^ b
        simp only [Ψ, Algebra.TensorProduct.lift_tmul, map_one, mul_one, hua, huab, fa]
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
      have h2 : Units.map Ψ.toMonoidHom U2 = uab ^ a := by
        ext; change Ψ (TensorProduct.tmul ℤ 1 (ub : Rb)) = (uab : Rab) ^ a
        simp only [Ψ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, hub, huab, fb]
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
      have h3 : Units.map Ψ.toMonoidHom (U1 ^ v * U2 ^ u) = uab := by
        rw [map_mul, map_zpow, map_zpow, h1, h2, ← zpow_natCast, ← zpow_natCast,
          ← zpow_mul, ← zpow_mul, ← zpow_add, add_comm, huv, zpow_one]
      have h4 : Ψ t = (uab : Rab) := congr_arg (fun x : Rabˣ => (x : Rab)) h3
      exact h4.trans huab
    intro y; refine AdjoinRoot.induction_on (cyclotomic (a * b) ℤ) y ?_
    intro P; refine ⟨Polynomial.aeval t P, ?_⟩
    rw [← Polynomial.aeval_algHom_apply, hΨt, AdjoinRoot.aeval_eq]
  have hinj : Function.Injective Ψ := by
    have hma := Polynomial.cyclotomic.monic a ℤ
    have hmb := Polynomial.cyclotomic.monic b ℤ
    have hmab := Polynomial.cyclotomic.monic (a * b) ℤ
    let pba := AdjoinRoot.powerBasis' hma
    let pbb := AdjoinRoot.powerBasis' hmb
    let pbab := AdjoinRoot.powerBasis' hmab
    let ea : Fin pba.dim ≃ Fin a.totient :=
      (finCongr (AdjoinRoot.powerBasis'_dim hma)).trans (finCongr (Polynomial.natDegree_cyclotomic a ℤ))
    let eb : Fin pbb.dim ≃ Fin b.totient :=
      (finCongr (AdjoinRoot.powerBasis'_dim hmb)).trans (finCongr (Polynomial.natDegree_cyclotomic b ℤ))
    let eab : Fin pbab.dim ≃ Fin (a * b).totient :=
      (finCongr (AdjoinRoot.powerBasis'_dim hmab)).trans (finCongr (Polynomial.natDegree_cyclotomic (a * b) ℤ))
    let Bten : Module.Basis (Fin a.totient × Fin b.totient) ℤ (TensorProduct ℤ Ra Rb) :=
      (pba.basis.reindex ea).tensorProduct (pbb.basis.reindex eb)
    let Bab : Module.Basis (Fin (a * b).totient) ℤ Rab := pbab.basis.reindex eab
    let eidx : Fin a.totient × Fin b.totient ≃ Fin (a * b).totient :=
      finProdFinEquiv.trans (finCongr (Nat.totient_mul hcop).symm)
    let φ : Rab ≃ₗ[ℤ] TensorProduct ℤ Ra Rb := Bab.equiv Bten eidx.symm
    have hfin : Module.Finite ℤ (TensorProduct ℤ Ra Rb) := Module.Finite.of_basis Bten
    have hsurj' : Function.Surjective (φ.toLinearMap.comp Ψ.toLinearMap) := φ.surjective.comp hsurj
    have hinj' : Function.Injective (φ.toLinearMap.comp Ψ.toLinearMap) :=
      @OrzechProperty.injective_of_surjective_endomorphism ℤ _ _ _ _ _ hfin _ hsurj'
    exact Function.Injective.of_comp (f := φ) hinj'
  exact ⟨hinj, hsurj⟩

private lemma toMatrix_tensorProduct_map {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M₁ M₂ : Type*} [CommRing M₁] [Algebra ℤ M₁]
    [CommRing M₂] [Algebra ℤ M₂]
    (b₁ : Module.Basis ι ℤ M₁) (b₂ : Module.Basis κ ℤ M₂)
    (φ₁ : M₁ →ₗ[ℤ] M₁) (φ₂ : M₂ →ₗ[ℤ] M₂) :
    LinearMap.toMatrix (b₁.tensorProduct b₂) (b₁.tensorProduct b₂) (TensorProduct.map φ₁ φ₂) =
      Matrix.kroneckerMap (· * ·) (LinearMap.toMatrix b₁ b₁ φ₁) (LinearMap.toMatrix b₂ b₂ φ₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, Matrix.kroneckerMap_apply]
  ring

private lemma derivative_factorization_prime_pow_mul {p e b : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hb : 1 ≤ b) (hndvd : ¬ p ∣ b) :
    let a := p ^ e
    let Ra := AdjoinRoot (cyclotomic a ℤ)
    let Rb := AdjoinRoot (cyclotomic b ℤ)
    let Rab := AdjoinRoot (cyclotomic (a * b) ℤ)
    let fa : Ra →ₐ[ℤ] Rab := AdjoinRoot.liftAlgHom (cyclotomic a ℤ) (Algebra.ofId ℤ Rab)
      ((AdjoinRoot.root (cyclotomic (a * b) ℤ)) ^ b) (by exact aeval_cyclotomic_pow_eq_zero hb)
    let fb : Rb →ₐ[ℤ] Rab := AdjoinRoot.liftAlgHom (cyclotomic b ℤ) (Algebra.ofId ℤ Rab)
      ((AdjoinRoot.root (cyclotomic (a * b) ℤ)) ^ a)
      (by have h := aeval_cyclotomic_pow_eq_zero (a := b) (b := a) (Nat.one_le_pow e p hp.pos)
          rw [mul_comm b a] at h; exact h)
    ∃ u : Rabˣ,
      AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative =
        (u : Rab) * fa (AdjoinRoot.mk (cyclotomic a ℤ) (cyclotomic a ℤ).derivative) *
          fb (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative) := by
  intro a Ra Rb Rab fa fb
  have ha : 1 ≤ a := Nat.one_le_pow e p hp.pos
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  haveI : IsDomain Rab := adjoinRoot_cyclotomic_isDomain hab
  set q := p ^ (e - 1)
  set ζ : Rab := AdjoinRoot.root (cyclotomic (a * b) ℤ)
  have h_exp := cyclotomic_expand_prime_pow_mul hp he hndvd
  have h_diff := congr_arg Polynomial.derivative h_exp
  rw [Polynomial.derivative_comp, Polynomial.derivative_X_pow, Polynomial.derivative_mul] at h_diff
  have h_mk := congr_arg (AdjoinRoot.mk (cyclotomic (p ^ e * b) ℤ)) h_diff
  rw [map_mul, map_add, map_mul, map_mul, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero,
    map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X] at h_mk
  change ((p ^ e : ℕ) : Rab) * ζ ^ (p ^ e - 1) *
      AdjoinRoot.mk (cyclotomic (a * b) ℤ) ((cyclotomic b ℤ).derivative.comp (X ^ a)) =
    AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative *
      AdjoinRoot.mk (cyclotomic (a * b) ℤ) ((cyclotomic b ℤ).comp (X ^ q)) at h_mk
  have hfb_deriv : AdjoinRoot.mk (cyclotomic (a * b) ℤ) ((cyclotomic b ℤ).derivative.comp (X ^ a)) =
      fb (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative) := by
    have hfb_mk : fb (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative) =
        Polynomial.aeval (ζ ^ a) (cyclotomic b ℤ).derivative :=
      AdjoinRoot.liftAlgHom_mk _ _ _ _ _
    rw [hfb_mk, ← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
  have hmk_b : AdjoinRoot.mk (cyclotomic (a * b) ℤ) ((cyclotomic b ℤ).comp (X ^ q)) =
      Polynomial.aeval (ζ ^ q) (cyclotomic b ℤ) := by
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
  rw [hfb_deriv, hmk_b] at h_mk
  have hpp := (prime_pow_derivative_identity hp he).2.1
  have hpp_fa := congr_arg fa hpp
  have hfa_root : fa (AdjoinRoot.root (cyclotomic (p ^ e) ℤ)) = ζ ^ b :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  rw [map_mul, map_sub, map_pow, map_one, map_mul, map_natCast, hfa_root] at hpp_fa
  have hpow_swap : (ζ ^ b) ^ q = (ζ ^ q) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm b q]
  rw [hpow_swap] at hpp_fa
  have hprod_b := congr_arg (Polynomial.aeval (ζ ^ q)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hb ℤ)
  rw [map_prod, map_sub, map_pow, Polynomial.aeval_X, map_one,
    ← Finset.mul_prod_erase _ _ (Nat.mem_divisors_self b (by omega))] at hprod_b
  set P_units : Rab := ∏ d ∈ b.divisors.erase b, Polynomial.aeval (ζ ^ q) (cyclotomic d ℤ)
  have ha_eq : ((a : ℕ) : Rab) = Polynomial.aeval (ζ ^ q) (cyclotomic b ℤ) *
      (P_units * ζ ^ b * fa (AdjoinRoot.mk (cyclotomic a ℤ) (cyclotomic a ℤ).derivative)) := by
    rw [← hpp_fa, ← hprod_b]; ring
  have hcomb : Polynomial.aeval (ζ ^ q) (cyclotomic b ℤ) *
      AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative =
      Polynomial.aeval (ζ ^ q) (cyclotomic b ℤ) *
      (ζ ^ (a - 1) * ζ ^ b * P_units *
        fa (AdjoinRoot.mk (cyclotomic a ℤ) (cyclotomic a ℤ).derivative) *
        fb (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative)) := by
    change ((a : ℕ) : Rab) * ζ ^ (a - 1) * fb (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative) =
      AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative *
        Polynomial.aeval (ζ ^ q) (cyclotomic b ℤ) at h_mk
    rw [ha_eq] at h_mk
    linear_combination -h_mk
  have hne0 : Polynomial.aeval (ζ ^ q) (cyclotomic b ℤ) ≠ 0 := by
    intro h0
    have hzb : (ζ ^ q) ^ b = 1 := by
      have : (ζ ^ q) ^ b - 1 = 0 := by rw [← hprod_b, h0, zero_mul]
      exact sub_eq_zero.mp this
    set ζC : ℂ := Complex.exp (2 * Real.pi * Complex.I / (a * b : ℕ))
    have hζC : IsPrimitiveRoot ζC (a * b) := Complex.isPrimitiveRoot_exp (a * b) (by omega)
    let toC : Rab →ₐ[ℤ] ℂ := AdjoinRoot.liftAlgHom (cyclotomic (a * b) ℤ) (Algebra.ofId ℤ ℂ) ζC (by
      rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hζC.isRoot_cyclotomic hab)
    have hC1 : ζC ^ (q * b) = 1 := by
      have := congr_arg toC hzb
      rw [map_pow, map_pow, AdjoinRoot.liftAlgHom_root, map_one, ← pow_mul] at this; exact this
    have hdvd := hζC.dvd_of_pow_eq_one (q * b) hC1
    have hle := Nat.le_of_dvd (Nat.mul_pos (pow_pos hp.pos _) hb) hdvd
    have hq_lt : q < a := by
      dsimp only [q, a]
      conv_rhs => rw [show e = (e - 1) + 1 by omega]
      rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos hp.pos _) hp.one_lt
    have hlt_mul : q * b < a * b := Nat.mul_lt_mul_of_pos_right hq_lt hb
    exact absurd hle (not_le_of_gt hlt_mul)
  have hcancel : AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative =
      (ζ ^ (a - 1) * ζ ^ b * P_units) *
        fa (AdjoinRoot.mk (cyclotomic a ℤ) (cyclotomic a ℤ).derivative) *
        fb (AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative) :=
    mul_left_cancel₀ hne0 hcomb
  have hζ_unit : IsUnit ζ := isUnit_of_pow_eq_one' (adjoinRoot_root_pow_eq_one hab) hab
  have hP_unit : IsUnit P_units := by
    have hprod_unit : ∀ (s : Finset ℕ) (g : ℕ → Rab), (∀ d ∈ s, IsUnit (g d)) → IsUnit (∏ d ∈ s, g d) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert d s hd ih =>
        intro h; rw [Finset.prod_insert hd]
        exact (h d (Finset.mem_insert_self d s)).mul (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
    apply hprod_unit
    intro d hd
    have hdb : d ∣ b := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
    have hd_ne : d ≠ b := (Finset.mem_erase.mp hd).1
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdb hb
    set c := b / d
    have hdc : d * c = b := Nat.mul_div_cancel' hdb
    have hc_gt1 : 1 < c := by
      have hc_pos : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd hb hdb) hd_pos
      by_contra hle; have hc1 : c = 1 := by omega
      rw [hc1, mul_one] at hdc; exact hd_ne hdc
    set r := p * c
    have hab_eq : a * b = r * (q * d) := by
      dsimp only [a, q, r]
      conv_lhs => rw [show e = (e - 1) + 1 by omega]
      rw [pow_succ, ← hdc]; ring
    have hr_eval0 : Polynomial.aeval (ζ ^ (q * d)) (cyclotomic r ℤ) = 0 := by
      have h : ∀ m : ℕ, m = r * (q * d) →
          Polynomial.aeval ((AdjoinRoot.root (cyclotomic m ℤ)) ^ (q * d)) (cyclotomic r ℤ) = 0 := by
        rintro _ rfl
        exact aeval_cyclotomic_pow_eq_zero (a := r) (b := q * d) (Nat.mul_pos (pow_pos hp.pos _) hd_pos)
      exact h (a * b) hab_eq
    have hr_not_pp : ∀ {s : ℕ}, s.Prime → ∀ k : ℕ, s ^ k ≠ r := by
      intro s hs k hsk
      have hpeqs : p = s := (Nat.prime_dvd_prime_iff_eq hp hs).mp
        (hp.dvd_of_dvd_pow (by rw [hsk]; exact dvd_mul_right p c))
      set t := c.minFac
      have ht : t.Prime := Nat.minFac_prime (by omega)
      have htc : t ∣ c := Nat.minFac_dvd c
      have hteqs : t = s := (Nat.prime_dvd_prime_iff_eq ht hs).mp
        (ht.dvd_of_dvd_pow (by rw [hsk]; exact dvd_mul_of_dvd_right htc p))
      exact hndvd (by rw [← hdc, hpeqs, ← hteqs]; exact dvd_mul_of_dvd_right htc d)
    have h_ev1 : (cyclotomic r ℤ).eval 1 = 1 := Polynomial.eval_one_cyclotomic_not_prime_pow hr_not_pp
    have h_dvd1 : (X - 1 : ℤ[X]) ∣ cyclotomic r ℤ - 1 := by
      rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot,
        Polynomial.eval_sub, h_ev1, Polynomial.eval_one, sub_self]
    rcases h_dvd1 with ⟨W, hW⟩
    have hW_eval := congr_arg (Polynomial.aeval (ζ ^ (q * d))) hW
    rw [map_sub, hr_eval0, map_one, zero_sub, map_mul, map_sub, Polynomial.aeval_X, map_one] at hW_eval
    have hunit_pow : IsUnit (ζ ^ (q * d) - 1) :=
      isUnit_iff_exists_inv.mpr ⟨-Polynomial.aeval (ζ ^ (q * d)) W, by linear_combination hW_eval⟩
    have hd_dvd : cyclotomic d ℤ ∣ X ^ d - 1 := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self d (by omega))
    rcases hd_dvd with ⟨V, hV⟩
    have hV_eval := congr_arg (Polynomial.aeval (ζ ^ q)) hV
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, ← pow_mul, map_mul] at hV_eval
    exact isUnit_of_dvd_unit ⟨Polynomial.aeval (ζ ^ q) V, hV_eval⟩ hunit_pow
  rcases ((hζ_unit.pow _).mul (hζ_unit.pow _)).mul hP_unit with ⟨u, hu⟩
  exact ⟨u, by rw [hu, hcancel]⟩

-- ============================================================
-- SECTION 6: Main Induction & Final Theorem
-- ============================================================

private lemma unimodEquiv_derivativeMatrix_congr {m n : ℕ} (h : m = n)
    (hm : UnimodEquiv
      (Matrix.reindex (finCongr (Polynomial.natDegree_cyclotomic m ℤ))
        (finCongr (Polynomial.natDegree_cyclotomic m ℤ)) (derivativeMatrix (cyclotomic m ℤ)))
      (Matrix.diagonal fun i : Fin m.totient => (smithVec m i : ℤ))) :
    UnimodEquiv
      (Matrix.reindex (finCongr (Polynomial.natDegree_cyclotomic n ℤ))
        (finCongr (Polynomial.natDegree_cyclotomic n ℤ)) (derivativeMatrix (cyclotomic n ℤ)))
      (Matrix.diagonal fun i : Fin n.totient => (smithVec n i : ℤ)) := by
  subst h; exact hm

private lemma unimodEquiv_derivativeMatrix : ∀ n : ℕ, 1 ≤ n →
    let f := cyclotomic n ℤ
    let e_deg : Fin f.natDegree ≃ Fin n.totient := finCongr (Polynomial.natDegree_cyclotomic n ℤ)
    UnimodEquiv (Matrix.reindex e_deg e_deg (derivativeMatrix f))
      (Matrix.diagonal fun i : Fin n.totient => (smithVec n i : ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn f e_deg
    by_cases hn1 : n = 1
    · subst hn1
      have hf1 : cyclotomic 1 ℤ = X - 1 := Polynomial.cyclotomic_one ℤ
      have hgoal : Matrix.reindex e_deg e_deg (derivativeMatrix (cyclotomic 1 ℤ)) =
          Matrix.diagonal fun i : Fin (1 : ℕ).totient => (smithVec 1 i : ℤ) := by
        ext i j
        have hi : i = 0 := Fin.ext (by
          have hlt : i.val < 1 := by simpa [Nat.totient_one] using i.isLt
          simp only [Fin.val_zero]; omega)
        have hj : j = 0 := Fin.ext (by
          have hlt : j.val < 1 := by simpa [Nat.totient_one] using j.isLt
          simp only [Fin.val_zero]; omega)
        subst hi; subst hj
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, derivativeMatrix, Matrix.diagonal_apply,
          ↓reduceIte, smithVec, Nat.primeFactors_one, Finset.prod_empty, Nat.cast_one]
        have h0 : (e_deg.symm 0).val = 0 := rfl
        rw [h0, pow_zero, one_mul, hf1]
        have hd : (X - 1 : ℤ[X]).derivative = 1 := by simp
        have hmod1 : (1 : ℤ[X]).modByMonic (X - 1) = 1 :=
          (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_sub_C 1)).mpr
            (by rw [Polynomial.degree_one, Polynomial.degree_X_sub_C]; decide)
        rw [hd, hmod1]
        simp
      rw [hgoal]; exact UnimodEquiv.refl _
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1
      set p := n.minFac
      set e := n.factorization p
      have he : 1 ≤ e := (Nat.Prime.dvd_iff_one_le_factorization hp (by omega)).mp (Nat.minFac_dvd n)
      set a := p ^ e
      have ha_dvd : a ∣ n := Nat.ordProj_dvd n p
      set b := n / a
      have hab_eq : a * b = n := Nat.mul_div_cancel' ha_dvd
      have ha_pos : 1 ≤ a := Nat.one_le_pow e p hp.pos
      have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos
      have hndvd : ¬ p ∣ b := by
        intro hpb
        have h1 : p ^ (e + 1) ∣ n := by rw [pow_succ, ← hab_eq]; exact mul_dvd_mul_left a hpb
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
        omega
      have hcop : Nat.Coprime a b := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
      by_cases hb1 : b = 1
      · have hna : p ^ e = n := by rw [← hab_eq, hb1, mul_one]
        exact unimodEquiv_derivativeMatrix_congr hna (unimodEquiv_prime_pow hp he)
      · have hb_lt : b < n := by
          have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt (by omega)
          rw [← hab_eq]; exact lt_mul_of_one_lt_left hb_pos ha_gt1
        refine unimodEquiv_derivativeMatrix_congr hab_eq ?_
        have hIHa := unimodEquiv_prime_pow hp he
        have hIHb := ih b hb_lt hb_pos
        set Ra := AdjoinRoot (cyclotomic a ℤ)
        set Rb := AdjoinRoot (cyclotomic b ℤ)
        set Rab := AdjoinRoot (cyclotomic (a * b) ℤ)
        let fa : Ra →ₐ[ℤ] Rab := AdjoinRoot.liftAlgHom (cyclotomic a ℤ) (Algebra.ofId ℤ Rab)
          ((AdjoinRoot.root (cyclotomic (a * b) ℤ)) ^ b) (by exact aeval_cyclotomic_pow_eq_zero hb_pos)
        let fb : Rb →ₐ[ℤ] Rab := AdjoinRoot.liftAlgHom (cyclotomic b ℤ) (Algebra.ofId ℤ Rab)
          ((AdjoinRoot.root (cyclotomic (a * b) ℤ)) ^ a)
          (by have h := aeval_cyclotomic_pow_eq_zero (a := b) (b := a) ha_pos
              rw [mul_comm b a] at h; exact h)
        let Ψ : TensorProduct ℤ Ra Rb ≃ₐ[ℤ] Rab :=
          AlgEquiv.ofBijective (Algebra.TensorProduct.lift fa fb (fun _ _ => Commute.all _ _))
            (adjoinRoot_cyclotomic_tensor_equiv ha_pos hb_pos hcop)
        rcases derivative_factorization_prime_pow_mul hp he hb_pos hndvd with ⟨u, hu⟩
        have hma := Polynomial.cyclotomic.monic a ℤ
        have hmb := Polynomial.cyclotomic.monic b ℤ
        have hmab := Polynomial.cyclotomic.monic (a * b) ℤ
        let pba := AdjoinRoot.powerBasis' hma
        let pbb := AdjoinRoot.powerBasis' hmb
        let pbab := AdjoinRoot.powerBasis' hmab
        let ea : Fin pba.dim ≃ Fin a.totient :=
          (finCongr (AdjoinRoot.powerBasis'_dim hma)).trans (finCongr (Polynomial.natDegree_cyclotomic a ℤ))
        let eb : Fin pbb.dim ≃ Fin b.totient :=
          (finCongr (AdjoinRoot.powerBasis'_dim hmb)).trans (finCongr (Polynomial.natDegree_cyclotomic b ℤ))
        let e_deg_ab : Fin (cyclotomic (a * b) ℤ).natDegree ≃ Fin (a * b).totient :=
          finCongr (Polynomial.natDegree_cyclotomic (a * b) ℤ)
        let eab : Fin pbab.dim ≃ Fin (a * b).totient :=
          (finCongr (AdjoinRoot.powerBasis'_dim hmab)).trans e_deg_ab
        let Ba : Module.Basis (Fin a.totient) ℤ Ra := pba.basis.reindex ea
        let Bb : Module.Basis (Fin b.totient) ℤ Rb := pbb.basis.reindex eb
        let Bab : Module.Basis (Fin (a * b).totient) ℤ Rab := pbab.basis.reindex eab
        let e1 : Fin a.totient × Fin b.totient ≃ Fin (a * b).totient :=
          finProdFinEquiv.trans (finCongr (Nat.totient_mul hcop).symm)
        let e2 : Fin a.totient × Fin b.totient ≃ Fin (a * b).totient :=
          (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by rw [Nat.totient_mul hcop, mul_comm])))
        set da : Ra := AdjoinRoot.mk (cyclotomic a ℤ) (cyclotomic a ℤ).derivative
        set db : Rb := AdjoinRoot.mk (cyclotomic b ℤ) (cyclotomic b ℤ).derivative
        set dab : Rab := AdjoinRoot.mk (cyclotomic (a * b) ℤ) (cyclotomic (a * b) ℤ).derivative
        have hdm_ab : Matrix.reindex e_deg_ab e_deg_ab (derivativeMatrix (cyclotomic (a * b) ℤ)) =
            LinearMap.toMatrix Bab Bab (LinearMap.mulLeft ℤ dab) := by
          rw [derivativeMatrix_eq_toMatrix (a * b) (Nat.mul_pos ha_pos hb_pos), matrix_reindex_comp]
          ext i j
          simp only [Bab, eab, e_deg_ab, Matrix.reindex_apply, Matrix.submatrix_apply,
            LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]; rfl
        have hdm_a : Matrix.reindex (finCongr (Polynomial.natDegree_cyclotomic a ℤ))
            (finCongr (Polynomial.natDegree_cyclotomic a ℤ)) (derivativeMatrix (cyclotomic a ℤ)) =
            LinearMap.toMatrix Ba Ba (LinearMap.mulLeft ℤ da) := by
          rw [derivativeMatrix_eq_toMatrix a ha_pos, matrix_reindex_comp]
          ext i j
          simp only [Ba, ea, Matrix.reindex_apply, Matrix.submatrix_apply,
            LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]; rfl
        have hdm_b : Matrix.reindex (finCongr (Polynomial.natDegree_cyclotomic b ℤ))
            (finCongr (Polynomial.natDegree_cyclotomic b ℤ)) (derivativeMatrix (cyclotomic b ℤ)) =
            LinearMap.toMatrix Bb Bb (LinearMap.mulLeft ℤ db) := by
          rw [derivativeMatrix_eq_toMatrix b hb_pos, matrix_reindex_comp]
          ext i j
          simp only [Bb, eb, Matrix.reindex_apply, Matrix.submatrix_apply,
            LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]; rfl
        change UnimodEquiv (Matrix.reindex (finCongr (Polynomial.natDegree_cyclotomic a ℤ))
            (finCongr (Polynomial.natDegree_cyclotomic a ℤ)) (derivativeMatrix (cyclotomic a ℤ)))
            (Matrix.diagonal fun i : Fin a.totient => (smithVec a i : ℤ)) at hIHa
        dsimp only at hIHb
        change dab = (u : Rab) * fa da * fb db at hu
        rw [hdm_ab]
        rw [hdm_a] at hIHa
        rw [hdm_b] at hIHb
        have hstep_u : UnimodEquiv (LinearMap.toMatrix Bab Bab (LinearMap.mulLeft ℤ dab))
            (LinearMap.toMatrix Bab Bab (LinearMap.mulLeft ℤ (fa da * fb db))) := by
          have h := unimodEquiv_mulLeft_unit Bab u⁻¹ dab
          have hu' : ((u⁻¹ : Rabˣ) : Rab) * dab = fa da * fb db := by
            rw [hu, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
          rwa [hu'] at h
        have hcomm : ∀ x : Rab,
            Ψ.symm.toLinearEquiv (LinearMap.mulLeft ℤ (fa da * fb db) x) =
              TensorProduct.map (LinearMap.mulLeft ℤ da) (LinearMap.mulLeft ℤ db) (Ψ.symm.toLinearEquiv x) := by
          intro x; apply Ψ.injective
          have hgen : ∀ t : TensorProduct ℤ Ra Rb,
              fa da * fb db * Ψ t = Ψ (TensorProduct.map (LinearMap.mulLeft ℤ da) (LinearMap.mulLeft ℤ db) t) := by
            intro t; induction t using TensorProduct.induction_on with
            | zero => simp
            | tmul r s =>
              simp only [TensorProduct.map_tmul, LinearMap.mulLeft_apply]
              change fa da * fb db * (fa r * fb s) = fa (da * r) * fb (db * s)
              rw [map_mul, map_mul]; ring
            | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add]
          simpa [LinearMap.mulLeft_apply, mul_assoc] using hgen (Ψ.symm x)
        have hstep_conj := unimodEquiv_of_linearEquiv Ψ.symm.toLinearEquiv Bab (Ba.tensorProduct Bb) e1.symm
          (LinearMap.mulLeft ℤ (fa da * fb db))
          (TensorProduct.map (LinearMap.mulLeft ℤ da) (LinearMap.mulLeft ℤ db)) hcomm
        rw [Equiv.symm_symm, toMatrix_tensorProduct_map] at hstep_conj
        have hstep_kron : UnimodEquiv
            (Matrix.reindex e1 e1 (Matrix.kroneckerMap (· * ·)
              (LinearMap.toMatrix Ba Ba (LinearMap.mulLeft ℤ da))
              (LinearMap.toMatrix Bb Bb (LinearMap.mulLeft ℤ db))))
            (Matrix.reindex e1 e1 (Matrix.diagonal fun p_idx : Fin a.totient × Fin b.totient =>
              (smithVec a p_idx.1 : ℤ) * (smithVec b p_idx.2 : ℤ))) := by
          have hk := hIHa.kronecker hIHb
          rw [Matrix.diagonal_kronecker_diagonal] at hk
          exact hk.reindex e1
        have hDa_pos : 0 < a.totient := Nat.totient_pos.mpr ha_pos
        have hDb_pos : 0 < b.totient := Nat.totient_pos.mpr hb_pos
        have htot_ab : (a * b).totient = a.totient * b.totient := Nat.totient_mul hcop
        let u_fn : Fin (a * b).totient → ℕ := fun k =>
          smithVec a ⟨k.val / b.totient, Nat.div_lt_of_lt_mul (by rw [mul_comm b.totient a.totient]; exact htot_ab ▸ k.isLt)⟩
        let v_fn : Fin (a * b).totient → ℕ := fun k =>
          smithVec b ⟨k.val / a.totient, Nat.div_lt_of_lt_mul (htot_ab ▸ k.isLt)⟩
        let σ : Equiv.Perm (Fin (a * b).totient) := e1.symm.trans e2
        have hdiag_match : Matrix.reindex e1 e1 (Matrix.diagonal fun p_idx : Fin a.totient × Fin b.totient =>
            (smithVec a p_idx.1 : ℤ) * (smithVec b p_idx.2 : ℤ)) =
            Matrix.diagonal fun k : Fin (a * b).totient => ((u_fn k * v_fn (σ k) : ℕ) : ℤ) := by
          ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, Nat.cast_mul]
            have h1 : (e1.symm i).1.val = i.val / b.totient := by simp [e1, finProdFinEquiv]
            have h2 : (σ i).val / a.totient = (e1.symm i).2.val := by
              have hσ : (σ i).val = a.totient * (e1.symm i).2.val + (e1.symm i).1.val := by
                simp [σ, e2, finProdFinEquiv]; ring
              rw [hσ, Nat.mul_add_div hDa_pos, Nat.div_eq_of_lt (e1.symm i).1.isLt, add_zero]
            have hu_eq : u_fn i = smithVec a (e1.symm i).1 := congr_arg (smithVec a) (Fin.ext h1.symm)
            have hv_eq : v_fn (σ i) = smithVec b (e1.symm i).2 := congr_arg (smithVec b) (Fin.ext h2)
            rw [hu_eq, hv_eq]
          · simp [hij, show e1.symm i ≠ e1.symm j from fun h => hij (e1.symm.injective h)]
        have hu_dvd : ∀ i j : Fin (a * b).totient, i ≤ j → u_fn i ∣ u_fn j := fun i j hij =>
          smithVec_dvd_mono a (Nat.div_le_div_right hij)
        have hv_dvd : ∀ i j : Fin (a * b).totient, i ≤ j → v_fn i ∣ v_fn j := fun i j hij =>
          smithVec_dvd_mono b (Nat.div_le_div_right hij)
        have huv_cop : ∀ i j : Fin (a * b).totient, Nat.Coprime (u_fn i) (v_fn j) := by
          intro i j; dsimp only [u_fn, v_fn, smithVec]
          apply Nat.Coprime.prod_left; intro r hr
          apply Nat.Coprime.prod_right; intro s hs
          have hrp := (Nat.mem_primeFactors.mp hr).1
          have hsp := (Nat.mem_primeFactors.mp hs).1
          have hne : r ≠ s := by
            intro heq; subst heq
            exact hrp.not_isUnit (isUnit_iff_eq_one.mpr (Nat.eq_one_of_dvd_coprimes hcop
              (Nat.mem_primeFactors.mp hr).2.1 (Nat.mem_primeFactors.mp hs).2.1))
          unfold localFactor
          split_ifs <;> exact ((Nat.coprime_primes hrp hsp).mpr hne).pow _ _
        have hstep_sort := unimodEquiv_diag_mul_sort u_fn v_fn hu_dvd hv_dvd huv_cop σ
        have huv_eq_sv : (fun k : Fin (a * b).totient => ((u_fn k * v_fn k : ℕ) : ℤ)) =
            (fun k : Fin (a * b).totient => (smithVec (a * b) k : ℤ)) := by
          ext k; congr 1
          have ha_ne0 : a ≠ 0 := by omega
          have hb_ne0 : b ≠ 0 := by omega
          have hpf_ab : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
            Nat.primeFactors_mul ha_ne0 hb_ne0
          have hdisj : Disjoint a.primeFactors b.primeFactors := by
            rw [Finset.disjoint_left]; intro r hra hrb
            exact (Nat.mem_primeFactors.mp hra).1.not_isUnit (isUnit_iff_eq_one.mpr (Nat.eq_one_of_dvd_coprimes hcop
              (Nat.mem_primeFactors.mp hra).2.1 (Nat.mem_primeFactors.mp hrb).2.1))
          dsimp only [u_fn, v_fn, smithVec]
          rw [hpf_ab, Finset.prod_union hdisj]
          congr 1
          · apply Finset.prod_congr rfl; intro r hr
            have hfac_eq : (a * b).factorization r = a.factorization r := by
              rw [Nat.factorization_mul ha_ne0 hb_ne0, Finsupp.add_apply]
              have h0 : b.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hrb =>
                (Nat.mem_primeFactors.mp hr).1.not_isUnit (isUnit_iff_eq_one.mpr
                  (Nat.eq_one_of_dvd_coprimes hcop (Nat.mem_primeFactors.mp hr).2.1 hrb)))
              omega
            have hdvd_r : (r - 1) ∣ a.totient := prime_sub_one_dvd_totient hr
            have hiff : k.val / b.totient < a.totient / (r - 1) ↔ k.val < (a * b).totient / (r - 1) := by
              have hdiv_eq : (a * b).totient / (r - 1) = (a.totient / (r - 1)) * b.totient := by
                rw [htot_ab, Nat.div_mul_right_comm hdvd_r]
              rw [hdiv_eq, Nat.div_lt_iff_lt_mul hDb_pos]
            unfold localFactor; rw [hfac_eq]
            by_cases h : k.val < (a * b).totient / (r - 1)
            · rw [if_pos (hiff.mpr h), if_pos h]
            · rw [if_neg (mt hiff.mp h), if_neg h]
          · apply Finset.prod_congr rfl; intro r hr
            have hfac_eq : (a * b).factorization r = b.factorization r := by
              rw [Nat.factorization_mul ha_ne0 hb_ne0, Finsupp.add_apply]
              have h0 : a.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hra =>
                (Nat.mem_primeFactors.mp hr).1.not_isUnit (isUnit_iff_eq_one.mpr
                  (Nat.eq_one_of_dvd_coprimes hcop hra (Nat.mem_primeFactors.mp hr).2.1)))
              omega
            have hdvd_r : (r - 1) ∣ b.totient := prime_sub_one_dvd_totient hr
            have hiff : k.val / a.totient < b.totient / (r - 1) ↔ k.val < (a * b).totient / (r - 1) := by
              have hdiv_eq : (a * b).totient / (r - 1) = (b.totient / (r - 1)) * a.totient := by
                rw [htot_ab, mul_comm, Nat.div_mul_right_comm hdvd_r]
              rw [hdiv_eq, Nat.div_lt_iff_lt_mul hDa_pos]
            unfold localFactor; rw [hfac_eq]
            by_cases h : k.val < (a * b).totient / (r - 1)
            · rw [if_pos (hiff.mpr h), if_pos h]
            · rw [if_neg (mt hiff.mp h), if_neg h]
        rw [hdiag_match] at hstep_kron
        rw [huv_eq_sv] at hstep_sort
        exact (hstep_u.trans hstep_conj).trans (hstep_kron.trans hstep_sort)

end OMA_A375745

theorem OMA.solution : type_of% @OMA.S_oeis_a375745.main := by
  intro n hn f
  let e_deg : Fin f.natDegree ≃ Fin n.totient := finCongr (Polynomial.natDegree_cyclotomic n ℤ)
  refine ⟨fun i => OMA_A375745.smithVec n (e_deg i), ?_, ?_, ?_⟩
  · refine ⟨fun i => OMA_A375745.smithVec_pos n (e_deg i),
      fun i j hij => OMA_A375745.smithVec_dvd_mono n hij, ?_⟩
    have h := (OMA_A375745.unimodEquiv_derivativeMatrix n hn).reindex e_deg.symm
    rcases h with ⟨U, V, hU, hV, hEq⟩
    refine ⟨U, V, hU, hV, ?_⟩
    have hM : Matrix.reindex e_deg.symm e_deg.symm (Matrix.reindex e_deg e_deg (OMA.S_oeis_a375745.derivativeMatrix f)) =
        OMA.S_oeis_a375745.derivativeMatrix f := by
      ext i j; simp
    have hD : Matrix.reindex e_deg.symm e_deg.symm
        (Matrix.diagonal fun i : Fin n.totient => (OMA_A375745.smithVec n i : ℤ)) =
        Matrix.diagonal fun i : Fin f.natDegree => (OMA_A375745.smithVec n (e_deg i) : ℤ) := by
      ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.symm_symm]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show e_deg i ≠ e_deg j from fun h => hij (e_deg.injective h)]
    rwa [hM, hD] at hEq
  · rw [Equiv.sum_comp e_deg (OMA_A375745.smithVec n)]
    exact OMA_A375745.sum_smithVec_ge hn
  · intro hn2
    rw [Equiv.sum_comp e_deg (OMA_A375745.smithVec n)]
    exact (OMA_A375745.sum_smithVec_gt_iff hn).trans (OMA_A375745.max_prime_lt_support_card_iff hn2).symm
