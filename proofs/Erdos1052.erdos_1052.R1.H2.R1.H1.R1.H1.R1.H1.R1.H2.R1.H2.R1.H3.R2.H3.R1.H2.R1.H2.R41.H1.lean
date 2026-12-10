import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1_H2_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2.H3.R1.H2.R1.H2.R41.H1: Frei's lemma on unitary perfect numbers prime to 3.
-- Credit: @journeyseeker29-dotcom (Nk/Dk majorization and the lemma frei). The balance equation prod_eq_two_mul
-- (adammcarter's) is cited from the root reduction Erdos1052.erdos_1052.R1, an imported ancestor of this step.
-- Idea: odd prime powers q of n are distinct, = 1 mod 6, so the j-th smallest is >= 7 + 6j; with
-- k <= a + 1 of them, prod (1 + 1/q) <= prod_{i<a+1} (8+6i)/(7+6i) < 2^(a+1)/(2^a+1) for 1 <= a <= 48.

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

namespace OMA.JsFrei

/-- Numerators and denominators of `∏_{i<k} (1 + 1 / (7 + 6 i))`. -/
def Nk (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (8 + 6 * i)
def Dk (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (7 + 6 * i)

lemma Dk_pos (k : ℕ) : 0 < Dk k := Finset.prod_pos fun i _ => by omega

-- A set of numbers `≡ 1 (mod 6)`, all `≥ 7` and `< m`, has at most `(m - 7) / 6` elements.
lemma card_le_of_mod6 (s : Finset ℕ) (m : ℕ) (hs : ∀ x ∈ s, x % 6 = 1 ∧ 7 ≤ x ∧ x < m)
    (hm : m % 6 = 1) (hm7 : 7 ≤ m) : 7 + 6 * s.card ≤ m := by
  have hsub : s ⊆ (Finset.range ((m - 7) / 6)).image (fun i => 7 + 6 * i) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hs x hx
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨(x - 7) / 6, by omega, by omega⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hc
  omega

-- Majorization: the `j`-th smallest element is at least `7 + 6 j`, and `1 + 1/x` decreases.
lemma major (s : Finset ℕ) : (∀ x ∈ s, x % 6 = 1 ∧ 7 ≤ x) →
    (∏ x ∈ s, (1 + x)) * Dk s.card ≤ Nk s.card * ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => intro _; simp [Nk, Dk]
  | insert m s hlt ih =>
    intro hs
    have hms : m ∉ s := fun h => lt_irrefl m (hlt m h)
    have hm := hs m (Finset.mem_insert_self m s)
    have hs' : ∀ x ∈ s, x % 6 = 1 ∧ 7 ≤ x := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have ih' := ih hs'
    have hcard := card_le_of_mod6 s m
      (fun x hx => ⟨(hs' x hx).1, (hs' x hx).2, hlt x hx⟩) hm.1 hm.2
    rw [Finset.prod_insert hms, Finset.prod_insert hms, Finset.card_insert_of_notMem hms]
    simp only [Nk, Dk, Finset.prod_range_succ] at ih' ⊢
    have key : (1 + m) * (7 + 6 * s.card) ≤ (8 + 6 * s.card) * m := by nlinarith
    calc (1 + m) * (∏ x ∈ s, (1 + x)) *
          ((∏ i ∈ Finset.range s.card, (7 + 6 * i)) * (7 + 6 * s.card))
        = ((∏ x ∈ s, (1 + x)) * ∏ i ∈ Finset.range s.card, (7 + 6 * i)) *
            ((1 + m) * (7 + 6 * s.card)) := by ring
      _ ≤ ((∏ i ∈ Finset.range s.card, (8 + 6 * i)) * ∏ x ∈ s, x) *
            ((8 + 6 * s.card) * m) := Nat.mul_le_mul ih' key
      _ = _ := by ring

lemma mono (k j : ℕ) (h : k ≤ j) : Nk k * Dk j ≤ Nk j * Dk k := by
  induction j, h using Nat.le_induction with
  | base => exact le_refl _
  | succ j _ ih =>
    have e1 : Nk (j + 1) = Nk j * (8 + 6 * j) := by simp [Nk, Finset.prod_range_succ]
    have e2 : Dk (j + 1) = Dk j * (7 + 6 * j) := by simp [Dk, Finset.prod_range_succ]
    rw [e1, e2]
    calc Nk k * (Dk j * (7 + 6 * j)) = (Nk k * Dk j) * (7 + 6 * j) := by ring
      _ ≤ (Nk j * Dk k) * (8 + 6 * j) := Nat.mul_le_mul ih (by omega)
      _ = _ := by ring

lemma finite_check (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 48) :
    Nk (a + 1) * (1 + 2 ^ a) < 2 ^ (a + 1) * Dk (a + 1) := by
  interval_cases a <;> simp [Nk, Dk, Finset.prod_range_succ]

-- Frei: a unitary perfect number prime to 3 has an even 2-adic exponent a ≥ 50, and all its odd
-- prime powers are ≡ 1 (mod 3).
theorem frei (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n) :
    Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbal := prod_eq_two_mul hn
  have hpa : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [hpa]
  have h3' : ∀ m, 3 ∣ 2 * m → 3 ∣ n → False := fun _ _ h => h3 h
  have hdvd3 : ∀ x, x ∣ 2 * n → 3 ∣ x → False := by
    intro x hx h3x
    exact h3 ((Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 3 2)) (h3x.trans hx))
  -- odd prime powers: odd, ≡ 1 (mod 3), hence ≡ 1 (mod 6) and ≥ 7
  have hq : ∀ p ∈ n.primeFactors, p ≠ 2 →
      p ^ n.factorization p % 2 = 1 ∧ p ^ n.factorization p % 3 = 1 := by
    intro p hp hp2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    refine ⟨Nat.odd_iff.mp hodd, ?_⟩
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpn
    have hne0 : (p ^ n.factorization p) % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ p := (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp this).symm
    have hne2 : (p ^ n.factorization p) % 3 ≠ 2 := by
      intro h2
      have hd : 1 + p ^ n.factorization p ∣ 2 * n := by
        rw [← hbal]; exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
      exact hdvd3 _ hd (by omega)
    omega
  have hq67 : ∀ p ∈ n.primeFactors, p ≠ 2 →
      p ^ n.factorization p % 6 = 1 ∧ 7 ≤ p ^ n.factorization p := by
    intro p hp hp2
    obtain ⟨h2, h3⟩ := hq p hp hp2
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he : n.factorization p ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)).ne'
    have hge : p ≤ p ^ n.factorization p := Nat.le_self_pow he p
    have := hpp.two_le
    omega
  -- the odd part, as a set of values
  set O := n.primeFactors.erase 2 with hO
  have hOmem : ∀ p ∈ O, p ∈ n.primeFactors ∧ p ≠ 2 := fun p hp =>
    ⟨Finset.mem_of_mem_erase hp, Finset.ne_of_mem_erase hp⟩
  have hinj : ∀ x ∈ O, ∀ y ∈ O, x ^ n.factorization x = y ^ n.factorization y → x = y := by
    intro x hx y hy hxy
    have hxp := Nat.prime_of_mem_primeFactors (hOmem x hx).1
    have hyp := Nat.prime_of_mem_primeFactors (hOmem y hy).1
    have he : n.factorization x ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hxp hn0 (Nat.dvd_of_mem_primeFactors (hOmem x hx).1)).ne'
    have hd : x ∣ y ^ n.factorization y := hxy ▸ dvd_pow_self x he
    exact (Nat.prime_dvd_prime_iff_eq hxp hyp).mp (hxp.dvd_of_dvd_pow hd)
  set X := ∏ p ∈ O, (1 + p ^ n.factorization p) with hX
  set Y := ∏ p ∈ O, p ^ n.factorization p with hY
  set k := O.card with hk
  have hmaj : X * Dk k ≤ Nk k * Y := by
    have h := major (O.image fun p => p ^ n.factorization p) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact hq67 p (hOmem p hp).1 (hOmem p hp).2)
    rw [Finset.prod_image hinj, Finset.prod_image hinj, Finset.card_image_of_injOn hinj] at h
    exact h
  have hYodd : Y % 2 = 1 := by
    rw [hY, Finset.prod_nat_mod, Finset.prod_congr rfl (fun p hp => (hq p (hOmem p hp).1 (hOmem p hp).2).1)]
    simp
  have hYpos : 0 < Y := by omega
  have h2k : 2 ^ k ∣ X := by
    have : ∏ p ∈ O, 2 ∣ X := Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => by
      have := (hq p (hOmem p hp).1 (hOmem p hp).2).1
      exact Nat.dvd_of_mod_eq_zero (by omega))
    simpa [Finset.prod_const] using this
  have hn_eq : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    have := Nat.factorization_prod_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this.symm
  have hcop : Nat.Coprime (2 ^ k) Y :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  by_cases h2 : 2 ∈ n.primeFactors
  · -- a ≥ 1
    obtain ⟨a, ha⟩ : ∃ a, a = n.factorization 2 := ⟨_, rfl⟩
    rw [← ha]
    have hbal' : (1 + 2 ^ a) * X = 2 ^ (a + 1) * Y := by
      have e1 := Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) h2
      have e2 := Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) h2
      rw [← hO, ← ha] at e1 e2
      rw [pow_succ, show (1 + 2 ^ a) * X = 2 * n from by rw [← hbal, ← e1]]
      rw [hn_eq, ← e2]; ring
    have hka : k ≤ a + 1 := by
      have hXd : X ∣ 2 ^ (a + 1) * Y := ⟨1 + 2 ^ a, by rw [← hbal']; ring⟩
      have := hcop.dvd_of_dvd_mul_right (h2k.trans hXd)
      exact (pow_dvd_pow_iff two_ne_zero (by simp)).mp this
    have heven : Even a := by
      by_contra hodd
      obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hodd
      have hd : 1 + 2 ^ a ∣ 2 * n := by
        rw [← hbal, ha]; exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2
      apply hdvd3 _ hd
      have h4 : 4 ^ b % 3 = 1 := by rw [Nat.pow_mod]; simp
      have : 2 ^ a = 2 * 4 ^ b := by rw [hb, pow_succ, pow_mul]; norm_num; ring
      omega
    refine ⟨heven, ?_, fun p hp hp2 => (hq p hp hp2).2⟩
    by_contra hlt
    push_neg at hlt
    have ha1 : 1 ≤ a := ha ▸ (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0
      (Nat.dvd_of_mem_primeFactors h2))
    have ha48 : a ≤ 48 := by
      obtain ⟨c, hc⟩ := heven
      omega
    have hchain : (2 ^ (a + 1) * Dk (a + 1)) * (Y * Dk k) ≤
        (Nk (a + 1) * (1 + 2 ^ a)) * (Y * Dk k) := by
      calc (2 ^ (a + 1) * Dk (a + 1)) * (Y * Dk k)
          = (2 ^ (a + 1) * Y) * Dk k * Dk (a + 1) := by ring
        _ = (1 + 2 ^ a) * (X * Dk k) * Dk (a + 1) := by rw [← hbal']; ring
        _ ≤ (1 + 2 ^ a) * (Nk k * Y) * Dk (a + 1) := by gcongr
        _ = (1 + 2 ^ a) * Y * (Nk k * Dk (a + 1)) := by ring
        _ ≤ (1 + 2 ^ a) * Y * (Nk (a + 1) * Dk k) := Nat.mul_le_mul_left _ (mono k (a + 1) hka)
        _ = _ := by ring
    have hle := Nat.le_of_mul_le_mul_right hchain (Nat.mul_pos hYpos (Dk_pos k))
    have := finite_check a ha1 ha48
    omega
  · -- n odd: impossible
    exfalso
    have hOeq : O = n.primeFactors := Finset.erase_eq_of_notMem h2
    have hbal0 : X = 2 * Y := by
      rw [hX, hY, hOeq, hbal]
      exact congrArg (2 * ·) hn_eq
    have hk1 : k ≤ 1 := by
      have hXd : X ∣ 2 ^ 1 * Y := by rw [hbal0, pow_one]
      have := hcop.dvd_of_dvd_mul_right (h2k.trans hXd)
      exact (pow_dvd_pow_iff two_ne_zero (by simp)).mp this
    have h := hmaj
    rw [hbal0] at h
    have h' : (2 * Dk k) * Y ≤ Nk k * Y := by nlinarith
    have h'' := Nat.le_of_mul_le_mul_right h' hYpos
    interval_cases k <;> simp [Nk, Dk] at h''

end OMA.JsFrei

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1_H2_R1_H2_R41.H1 := by
  intro n hn h3
  exact OMA.JsFrei.frei n hn h3
