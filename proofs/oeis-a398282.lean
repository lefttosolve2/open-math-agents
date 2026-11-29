import OMAStatements.S_oeis_a398282
import Mathlib

namespace OMA.S_oeis_a398282

open Nat

lemma unitsCRT {m n : ℕ} (h : m.Coprime n) :
    Nonempty ((ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ) :=
  ⟨(Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits⟩

lemma units_prime_cyc {q n : ℕ} (hq : q.Prime) (hc : q - 1 = n) :
    Nonempty ((ZMod q)ˣ ≃* Multiplicative (ZMod n)) := by
  have := Fact.mk hq
  have := ZMod.isCyclic_units_prime hq
  have hcard : Nat.card (ZMod q)ˣ = n := by rw [Nat.card_eq_fintype_card, ZMod.card_units, hc]
  have e := (zmodCyclicMulEquiv (G := (ZMod q)ˣ) inferInstance).symm
  rw [hcard] at e
  exact ⟨e⟩

lemma units_prime_split {q a b : ℕ} (hq : q.Prime) (hab : a.Coprime b) (hc : q - 1 = a * b) :
    Nonempty ((ZMod q)ˣ ≃* Multiplicative (ZMod a) × Multiplicative (ZMod b)) := by
  obtain ⟨e⟩ := units_prime_cyc hq hc
  exact ⟨e.trans ((ZMod.chineseRemainder hab).toAddEquiv.toMultiplicative.trans
    (MulEquiv.prodMultiplicative _ _))⟩

lemma pair_of_odd (N n : ℕ) (hn : Odd n) (hφ : φ n = N) : ∃ m n' : ℕ, m ≠ n' ∧ φ m = N ∧
    φ n' = N ∧ Nonempty ((ZMod m)ˣ ≃* (ZMod n')ˣ) := by
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.2 hn
  refine ⟨n, 2 * n, ?_, hφ, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hn; omega
  · rw [Nat.totient_mul hcop, hφ]; simp
  · obtain ⟨e⟩ := unitsCRT hcop
    exact ⟨(e.trans MulEquiv.uniqueProd).symm⟩

lemma fermatT (k : ℕ) (hk : k ≤ 5) :
    ∀ s < 2 ^ k, ∃ T, Odd T ∧ 0 < T ∧ T < 2 ^ (2 ^ k) ∧ φ T = 2 ^ s := by
  induction k with
  | zero =>
    intro s hs
    refine ⟨1, odd_one, one_pos, by norm_num, ?_⟩
    simp at hs; simp [hs]
  | succ k ih =>
    intro s hs
    have hf : (2 ^ (2 ^ k) + 1).Prime := by
      have : k < 5 := by omega
      interval_cases k <;> norm_num
    have hN : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
      rw [pow_succ, pow_mul, sq]
    have hpos : 0 < 2 ^ (2 ^ k) := by positivity
    by_cases hlt : s < 2 ^ k
    · obtain ⟨T, hTo, hT0, hTl, hTφ⟩ := ih (by omega) s hlt
      exact ⟨T, hTo, hT0, by rw [hN]; nlinarith, hTφ⟩
    · have hs' : s - 2 ^ k < 2 ^ k := by rw [pow_succ] at hs; omega
      obtain ⟨T, hTo, hT0, hTl, hTφ⟩ := ih (by omega) (s - 2 ^ k) hs'
      have hodd : Odd (2 ^ (2 ^ k) + 1) :=
        Even.add_one (Nat.even_pow.2 ⟨even_two, by positivity⟩)
      refine ⟨T * (2 ^ (2 ^ k) + 1), hTo.mul hodd, by positivity, ?_, ?_⟩
      · rw [hN]; nlinarith
      · have hcop : T.Coprime (2 ^ (2 ^ k) + 1) :=
          Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hf).2
            (fun h => by have := Nat.le_of_dvd hT0 h; omega))
        rw [Nat.totient_mul hcop, hTφ, Nat.totient_prime hf, Nat.add_sub_cancel, ← pow_add]
        congr 1; omega

lemma odd_sol (p ℓ t r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓt : ℓ - 1 = p * 2 ^ t) (htr : t ≤ r) (hr : r < 32) :
    ∃ n, Odd n ∧ φ n = p * 2 ^ r := by
  obtain ⟨T, hTo, hT0, -, hTφ⟩ := fermatT 5 le_rfl (r - t) (by norm_num; omega)
  have hndvd : ¬ ℓ ∣ T := by
    intro h
    have h1 := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime hℓ, hℓt, hTφ] at h1
    have : p ∣ 2 ^ (r - t) := (Dvd.intro _ rfl).trans h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this))
  have hcop : ℓ.Coprime T := (Nat.Prime.coprime_iff_not_dvd hℓ).2 hndvd
  have hℓodd : Odd ℓ := by
    refine hℓ.odd_of_ne_two ?_
    rintro rfl
    have := Nat.eq_one_of_mul_eq_one_right hℓt.symm
    exact hp.one_lt.ne' this
  refine ⟨ℓ * T, hℓodd.mul hTo, ?_⟩
  rw [Nat.totient_mul hcop, Nat.totient_prime hℓ, hℓt, hTφ, mul_assoc, ← pow_add]
  congr 2; omega

lemma prime_dvd_totient {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : p ∣ φ m) :
    (∃ ℓ, ℓ.Prime ∧ ℓ ∣ m ∧ p ∣ ℓ - 1) ∨ p ^ 2 ∣ m := by
  rw [Nat.totient_eq_prod_factorization hm, Finsupp.prod] at h
  obtain ⟨ℓ, hmem, hdvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
  rw [Nat.support_factorization] at hmem
  have hℓ : ℓ.Prime := Nat.prime_of_mem_primeFactors hmem
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
  · right
    have hk : m.factorization ℓ - 1 ≠ 0 := by
      intro h0; rw [h0, pow_zero] at h1; exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
    have hpl : p = ℓ := (Nat.prime_dvd_prime_iff_eq hp hℓ).1 (hp.dvd_of_dvd_pow h1)
    subst hpl
    exact (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd m p)
  · left; exact ⟨ℓ, hℓ, Nat.dvd_of_mem_primeFactors hmem, h1⟩

lemma four_pow_mod (c : ℕ) : 4 ^ c % 3 = 1 := by
  rw [Nat.pow_mod]; norm_num

lemma not_mod3 (p c : ℕ) (hp : p.Prime) (hc : 1 ≤ c) (hq : (p * 4 ^ c + 1).Prime) :
    p % 3 ≠ 2 := by
  intro h
  have h1 : (p * 4 ^ c) % 3 = 2 := by rw [Nat.mul_mod, h, four_pow_mod]
  have h3 : 3 ∣ p * 4 ^ c + 1 := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h3
  have h4 : 4 ≤ 4 ^ c := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ c := Nat.pow_le_pow_right (by norm_num) hc
  have := hp.two_le
  nlinarith

lemma gen (p x y r : ℕ) (hp : p.Prime) (hp3 : p % 3 ≠ 2) (hF : (2 ^ x + 1).Prime)
    (hG : (2 ^ y + 1).Prime) (hxy : x ≠ y) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hx : x ≤ 16)
    (hy : y ≤ 16) (hqF : (p * 2 ^ x + 1).Prime) (hqG : (p * 2 ^ y + 1).Prime) (hr : 0 < r)
    (hm : ∃ m : ℕ, φ m = p * 2 ^ r) :
    ∃ m n : ℕ, m ≠ n ∧ φ m = p * 2 ^ r ∧ φ n = p * 2 ^ r ∧
      Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  have hp2 : p ≠ 2 := by rintro rfl; exact hp3 rfl
  by_cases hr32 : r < 32
  · suffices h : ∃ n, Odd n ∧ φ n = p * 2 ^ r by
      obtain ⟨n, hn, hφ⟩ := h; exact pair_of_odd _ n hn hφ
    obtain ⟨m, hm⟩ := hm
    have hm0 : m ≠ 0 := by
      rintro rfl; simp at hm; exact hp.ne_zero hm
    have hpd : p ∣ φ m := hm ▸ Dvd.intro _ rfl
    rcases prime_dvd_totient hp hm0 hpd with ⟨ℓ, hℓ, hℓm, hpℓ⟩ | hsq
    · obtain ⟨d, hd⟩ := hpℓ
      have h1 := Nat.totient_dvd_of_dvd hℓm
      rw [Nat.totient_prime hℓ, hd, hm] at h1
      have h2 : d ∣ 2 ^ r := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
      obtain ⟨t, htr, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
      exact odd_sol p ℓ t r hp hp2 hℓ hd htr hr32
    · have h1 := Nat.totient_dvd_of_dvd hsq
      rw [Nat.totient_prime_pow hp (by norm_num), hm, pow_one] at h1
      have h2 : p - 1 ∣ 2 ^ r := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
      obtain ⟨t, htr, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
      have hp' : p = 2 ^ t + 1 := by have := hp.two_le; omega
      have h3 : p = 3 := by
        rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exfalso; apply hp3
          rw [hp', ← two_mul, pow_mul]; norm_num [Nat.add_mod, four_pow_mod]
        · have : 3 ∣ p := by
            have h4 := four_pow_mod k
            rw [hp', pow_succ, pow_mul]; norm_num; omega
          exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 this).symm
      subst h3
      exact odd_sol 3 7 1 r hp hp2 (by norm_num) (by norm_num) (by omega) hr32
  · obtain ⟨a, ha, ha1⟩ : ∃ a, r + 1 = a + x + y ∧ 1 ≤ a := ⟨r + 1 - x - y, by omega, by omega⟩
    have hp3' : 3 ≤ p := by have := hp.two_le; omega
    have hcp2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
    have hoddF : Odd (2 ^ x + 1) := Even.add_one (Nat.even_pow.2 ⟨even_two, by omega⟩)
    have hoddG : Odd (2 ^ y + 1) := Even.add_one (Nat.even_pow.2 ⟨even_two, by omega⟩)
    have hoddqF : Odd (p * 2 ^ x + 1) :=
      Even.add_one ((Nat.even_pow.2 ⟨even_two, by omega⟩).mul_left p)
    have hoddqG : Odd (p * 2 ^ y + 1) :=
      Even.add_one ((Nat.even_pow.2 ⟨even_two, by omega⟩).mul_left p)
    have hne : ∀ u v : ℕ, p * 2 ^ u + 1 ≠ 2 ^ v + 1 := by
      intro u v h
      have : p ∣ 2 ^ v := ⟨2 ^ u, by omega⟩
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this))
    have c1 : Nat.Coprime (2 ^ a) ((p * 2 ^ x + 1) * (2 ^ y + 1)) :=
      Nat.Coprime.pow_left a (Nat.coprime_two_left.2 (hoddqF.mul hoddG))
    have c2 : Nat.Coprime (2 ^ a) ((p * 2 ^ y + 1) * (2 ^ x + 1)) :=
      Nat.Coprime.pow_left a (Nat.coprime_two_left.2 (hoddqG.mul hoddF))
    have c3 : Nat.Coprime (p * 2 ^ x + 1) (2 ^ y + 1) :=
      (Nat.coprime_primes hqF hG).2 (hne x y)
    have c4 : Nat.Coprime (p * 2 ^ y + 1) (2 ^ x + 1) :=
      (Nat.coprime_primes hqG hF).2 (hne y x)
    have hφ : ∀ u v : ℕ, u + v = x + y → (p * 2 ^ u + 1).Prime → (2 ^ v + 1).Prime →
        Nat.Coprime (2 ^ a) ((p * 2 ^ u + 1) * (2 ^ v + 1)) →
        Nat.Coprime (p * 2 ^ u + 1) (2 ^ v + 1) →
        φ (2 ^ a * ((p * 2 ^ u + 1) * (2 ^ v + 1))) = p * 2 ^ r := by
      intro u v huv h1 h2 h3 h4
      rw [Nat.totient_mul h3, Nat.totient_mul h4, Nat.totient_prime h1, Nat.totient_prime h2,
        Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [show r = (a - 1) + u + v by omega, pow_add, pow_add]
      ring
    refine ⟨2 ^ a * ((p * 2 ^ x + 1) * (2 ^ y + 1)), 2 ^ a * ((p * 2 ^ y + 1) * (2 ^ x + 1)),
      ?_, hφ x y rfl hqF hG c1 c3, hφ y x (by omega) hqG hF c2 c4, ?_⟩
    · intro h
      have h' := Nat.eq_of_mul_eq_mul_left (by positivity) h
      have hXY : 2 ^ x ≠ 2 ^ y := fun h => hxy (Nat.pow_right_injective le_rfl h)
      rcases Nat.lt_or_gt_of_ne hXY with h5 | h5 <;> nlinarith
    · obtain ⟨e1⟩ := unitsCRT c1
      obtain ⟨e2⟩ := unitsCRT c2
      obtain ⟨e3⟩ := unitsCRT c3
      obtain ⟨e4⟩ := unitsCRT c4
      obtain ⟨sqF⟩ := units_prime_split hqF (hcp2.pow_right x) (Nat.add_sub_cancel _ _)
      obtain ⟨sqG⟩ := units_prime_split hqG (hcp2.pow_right y) (Nat.add_sub_cancel _ _)
      obtain ⟨sF⟩ := units_prime_cyc hF (Nat.add_sub_cancel _ _)
      obtain ⟨sG⟩ := units_prime_cyc hG (Nat.add_sub_cancel _ _)
      have core := (sqF.prodCongr sG).trans ((MulEquiv.prodAssoc.trans
        ((MulEquiv.refl _).prodCongr MulEquiv.prodComm)).trans MulEquiv.prodAssoc.symm) |>.trans
        (sqG.prodCongr sF).symm
      exact ⟨e1.trans (((MulEquiv.refl _).prodCongr (e3.trans (core.trans e4.symm))).trans e2.symm)⟩

lemma full_claim : ∀ (p F G : ℕ), p.Prime → SmallFermatPrime F →
    SmallFermatPrime G → F ≠ G → (p * (F - 1) + 1).Prime →
    (p * (G - 1) + 1).Prime → ∀ (r : ℕ), 0 < r →
    (∃ m : ℕ, Nat.totient m = p * 2 ^ r) →
    ∃ m n : ℕ, m ≠ n ∧ Nat.totient m = p * 2 ^ r ∧
      Nat.totient n = p * 2 ^ r ∧ Nonempty ((ZMod m)ˣ ≃* (ZMod n)ˣ) := by
  intro p F G hp hF hG hFG hqF hqG r hr hm
  obtain ⟨hFp, i, rfl, hFle⟩ := hF
  obtain ⟨hGp, j, rfl, hGle⟩ := hG
  have hb : ∀ k, 2 ^ (2 ^ k) + 1 ≤ 65537 → k ≤ 4 := by
    intro k hk
    by_contra h
    have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (2 ^ 5) ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) h1
    norm_num at h2; omega
  have hi := hb i hFle
  have hj := hb j hGle
  simp only [Nat.add_sub_cancel] at hqF hqG
  have h16 : ∀ k, k ≤ 4 → 2 ^ k ≤ 16 := fun k hk =>
    (Nat.pow_le_pow_right (by norm_num) hk).trans (by norm_num)
  have h4 : ∀ k, 1 ≤ k → 2 ^ (2 ^ k) = 4 ^ (2 ^ (k - 1)) := by
    intro k hk
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    congr 2; omega
  have hij : i ≠ j := by rintro rfl; exact hFG rfl
  have hp3 : p % 3 ≠ 2 := by
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · exact not_mod3 p (2 ^ (j - 1)) hp Nat.one_le_two_pow (h4 j (by omega) ▸ hqG)
    · exact not_mod3 p (2 ^ (i - 1)) hp Nat.one_le_two_pow (h4 i hi0 ▸ hqF)
  exact gen p (2 ^ i) (2 ^ j) r hp hp3 hFp hGp (fun h => hFG (by rw [h])) Nat.one_le_two_pow
    Nat.one_le_two_pow (h16 i hi) (h16 j hj) hqF hqG hr hm

end OMA.S_oeis_a398282

theorem OMA.solution : type_of% @OMA.S_oeis_a398282.main := OMA.S_oeis_a398282.full_claim
