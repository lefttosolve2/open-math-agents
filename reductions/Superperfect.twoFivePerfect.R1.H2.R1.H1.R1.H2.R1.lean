import OMAReductions.R_Superperfect_twoFivePerfect_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! A two-prime intermediate divisor sum forces the outer exponent to be three. -/

namespace OMA.R_Superperfect_twoFivePerfect_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction ArithmeticFunction.sigma


private lemma geom_blocks (p d m : ℕ) :
    (∑ i ∈ Finset.range (d*m), (p)^i) = (∑ i ∈ Finset.range (d), (p)^i) * (∑ i ∈ Finset.range (m), (p^d)^i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, Nat.mul_add, ← ih,
      Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, pow_mul, Nat.mul_comm]

private lemma geom_dvd (p : ℕ) {d m : ℕ} (h : d ∣ m) :
    (∑ i ∈ Finset.range (d), (p)^i) ∣ (∑ i ∈ Finset.range (m), (p)^i) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨_, geom_blocks p d k⟩

private lemma geom_double (p d : ℕ) :
    (∑ i ∈ Finset.range (2*d), (p)^i) = (1+p^d) * (∑ i ∈ Finset.range (d), (p)^i) := by
  rw [Nat.mul_comm, geom_blocks, geom_sum_two, Nat.mul_comm, Nat.add_comm]

private lemma geom_even_factor (p k : ℕ) :
    (∑ i ∈ Finset.range (2*k), (p)^i) = (p+1) * (∑ i ∈ Finset.range (k), (p^2)^i) := by
  rw [geom_blocks, geom_sum_two]

private lemma sigma_cancel_five {p e u c : ℕ} (pp : p.Prime)
    (hfive : 5 ∣ p+1) (hc : (p+1)*c ∣ (∑ i ∈ Finset.range (e+1), (p)^i)) :
    c ∣ (σ 1 (p^e)/5)*σ 1 u := by
  obtain ⟨b, hb⟩ := hfive
  obtain ⟨k, hk⟩ := hc
  rw [sigma_one_apply_prime_pow pp, hk, hb]
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
  exact ⟨b*k*σ 1 u, by ring⟩

private lemma intermediate_positive_even {p e u : ℕ} (pp : p.Prime) (hu : u ≠ 0)
    (hres : (p : ZMod 5) = 4) (hev : 2 ∣ e+1) :
    let n := (σ 1 (p^e)/5)*σ 1 u
    0 < n ∧ 2 ∣ n ∧ 5 ∣ p+1 ∧ Odd p := by
  dsimp only
  have hfive : 5 ∣ p+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hres]
    decide
  have hpodd := pp.odd_of_ne_two (by
    rintro rfl
    exact (by decide : (2 : ZMod 5) ≠ 4) hres)
  have htwo : 2 ∣ p+1 := by
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hten : 10 ∣ p+1 := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd htwo hfive
  obtain ⟨w, hw⟩ := hev
  have hd10 : 10 ∣ σ 1 (p^e) := by
    rw [sigma_one_apply_prime_pow pp, hw, geom_even_factor]
    exact hten.trans (dvd_mul_right _ _)
  have hd5 : 5 ∣ σ 1 (p^e) := (by decide : 5 ∣ 10).trans hd10
  let n := (σ 1 (p^e)/5)*σ 1 u
  have h5 : 5*n = σ 1 (p^e)*σ 1 u := by
    dsimp [n]
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd5]
  have hpos : 0 < 5*n := by
    rw [h5]
    exact Nat.mul_pos (sigma_pos 1 _ (pow_ne_zero _ pp.ne_zero)) (sigma_pos 1 _ hu)
  have hn2 : 2 ∣ 5*n := by
    rw [h5]
    exact dvd_mul_of_dvd_left ((by decide : 2 ∣ 10).trans hd10) _
  exact ⟨by change 0 < n; omega, by change 2 ∣ n; omega, hfive, hpodd⟩

private lemma odd_prime_divisor {a : ℕ} (ha : 1 < a) (ho : Odd a) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a ∧ r ≠ 2 := by
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  refine ⟨r, hr, hd, ?_⟩
  rintro rfl
  obtain ⟨j, hj⟩ := ho
  omega

private lemma opposite_primes_ne {r s x : ℕ} (hx : 0 < x) (hr : r.Prime) (hr2 : r ≠ 2)
    (hminus : r ∣ x-1) (hplus : s ∣ x+1) : r ≠ s := by
  rintro rfl
  have hd : r ∣ (x+1)-(x-1) := Nat.dvd_sub hplus hminus
  rw [show x+1-(x-1) = 2 by omega] at hd
  exact hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp hd).symm

private lemma three_primes {n r s : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n)
    (hr : r.Prime) (hs : s.Prime) (hr2 : r ≠ 2) (hs2 : s ≠ 2) (hrs : r ≠ s)
    (hrn : r ∣ n) (hsn : s ∣ n) :
    3 ≤ n.primeFactors.card := by
  have hsub : ({2,r,s} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨hs, hsn, hn⟩
  simpa [hr2.symm, hs2.symm, hrs] using Finset.card_le_card hsub

private lemma geom_gt_one {p d : ℕ} (hp : 0 < p) (hd : 1 < d) :
    1 < (∑ i ∈ Finset.range (d), (p)^i) := by
  have h := Finset.sum_le_sum_of_subset (f := fun i : ℕ => p^i)
    (Finset.range_subset_range.mpr (show 2 ≤ d by omega))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  omega

private lemma geom_odd {p d : ℕ} (hp : Odd p) (hd : Odd d) : Odd ((∑ i ∈ Finset.range (d), (p)^i)) := by
  have hz : (p : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hp
    rw [hk]
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide]
  have hcast : (((∑ i ∈ Finset.range (d), (p)^i) : ℕ) : ZMod 2) = (d : ZMod 2) := by
    push_cast
    simp [hz]
  apply Nat.odd_iff.mpr
  have hc : ¬ 2 ∣ (∑ i ∈ Finset.range (d), (p)^i) := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [hcast] at hh
    obtain ⟨k, hk⟩ := hd
    have := (ZMod.natCast_eq_zero_iff _ _).mp hh
    omega
  omega

private lemma odd_power_plus_one (p k : ℕ) (hp : 1 ≤ p) :
    p^(2*k+1)+1 = (p+1)*(1+(p-1)*p*(∑ i ∈ Finset.range (k), (p^2)^i)) := by
  have h := geom_sum_mul ((p : ℤ)^2) k
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hp]
  rw [pow_succ, pow_mul]
  nlinarith only [congrArg (fun x : ℤ => x*(p : ℤ)) h]

private lemma odd_half_square_plus_one {p : ℕ} (hp : 2 < p) (ho : Odd p) :
    ∃ a : ℕ, p^2+1 = 2*a ∧ 1 < a ∧ Odd a := by
  obtain ⟨t, ht⟩ := ho
  refine ⟨2*(t^2+t)+1, ?_, ?_, ⟨t^2+t, rfl⟩⟩
  · rw [ht]
    ring
  · have : 0 < t := by omega
    nlinarith

private lemma three_of_odd_divisor {p e u d : ℕ} (pp : p.Prime)
    (hp : 2 < p) (hpodd : Odd p) (h5 : 5 ∣ p+1)
    (hd : 2*d ∣ e+1) (hdo : Odd d) (hd1 : 1 < d) :
    let n := (σ 1 (p^e)/5)*σ 1 u
    0 < n → 2 ∣ n → 3 ≤ n.primeFactors.card := by
  intro n hn h2
  obtain ⟨k, hk⟩ := hdo
  let A := (∑ i ∈ Finset.range (d), (p)^i)
  let B := 1+(p-1)*p*(∑ i ∈ Finset.range (k), (p^2)^i)
  have hB : p^d+1 = (p+1)*B := by
    rw [hk]
    exact odd_power_plus_one p k (by omega)
  have hAgt : 1 < A := geom_gt_one (by omega) hd1
  have hAo : Odd A := geom_odd hpodd ⟨k, hk⟩
  have hk' : 1 ≤ k := by omega
  have hgeom : 0 < (∑ i ∈ Finset.range (k), (p^2)^i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [geom_sum_succ']
    have hpow : 0 < (p^2)^j := pow_pos (pow_pos (by omega) _) _
    omega
  have hBgt : 1 < B := by
    dsimp [B]
    have : 0 < (p-1)*p*(∑ i ∈ Finset.range (k), (p^2)^i) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hgeom
    omega
  have hBo : Odd B := by
    have he : 2 ∣ p-1 := by
      obtain ⟨j, hj⟩ := hpodd
      omega
    obtain ⟨j, hj⟩ := he
    exact ⟨j*p*(∑ i ∈ Finset.range (k), (p^2)^i), by dsimp [B]; rw [hj]; ring⟩
  obtain ⟨r, hr, hrA, hr2⟩ := odd_prime_divisor hAgt hAo
  obtain ⟨s, hs, hsB, hs2⟩ := odd_prime_divisor hBgt hBo
  have hminus : r ∣ p^d-1 := by
    rw [← geom_sum_mul_of_one_le (show 1 ≤ p by omega) d]
    exact dvd_mul_of_dvd_left hrA _
  have hplus : s ∣ p^d+1 := by
    rw [hB]
    exact dvd_mul_of_dvd_right hsB _
  have hrs := opposite_primes_ne (pow_pos (by omega) d) hr hr2 hminus hplus
  have hab : A*B ∣ n := by
    apply sigma_cancel_five pp h5
    have hg : (∑ i ∈ Finset.range (2*d), (p)^i) = (p+1)*(A*B) := by
      rw [geom_double, Nat.add_comm 1, hB]
      dsimp [A]
      ring
    rw [← hg]
    exact geom_dvd p hd
  exact three_primes hn.ne' h2 hr hs hr2 hs2 hrs
    ((dvd_mul_of_dvd_left hrA _).trans hab) ((dvd_mul_of_dvd_right hsB _).trans hab)

private lemma geom_four (p : ℕ) : (∑ i ∈ Finset.range (4), (p)^i) = (p+1)*(p^2+1) := by
  rw [show (4 : ℕ) = 2*2 by decide, geom_even_factor, geom_sum_two]

private lemma geom_eight (p : ℕ) : (∑ i ∈ Finset.range (8), (p)^i) = (p+1)*((p^2+1)*(p^4+1)) := by
  rw [show (8 : ℕ) = 2*4 by decide, geom_double, geom_four]
  ring

private lemma three_of_eight {p e u : ℕ} (pp : p.Prime)
    (hp : 2 < p) (hpodd : Odd p) (h5 : 5 ∣ p+1) (he : 8 ∣ e+1) :
    let n := (σ 1 (p^e)/5)*σ 1 u
    0 < n → 2 ∣ n → 3 ≤ n.primeFactors.card := by
  intro n hn h2
  obtain ⟨a, ha, ha1, hao⟩ := odd_half_square_plus_one hp hpodd
  have hp2 : 2 < p^2 := by nlinarith
  obtain ⟨b, hb, hb1, hbo⟩ := odd_half_square_plus_one hp2 hpodd.pow
  obtain ⟨r, hr, hra, hr2⟩ := odd_prime_divisor ha1 hao
  obtain ⟨s, hs, hsb, hs2⟩ := odd_prime_divisor hb1 hbo
  have hrp : r ∣ p^2+1 := by rw [ha]; exact dvd_mul_of_dvd_right hra _
  have hsp : s ∣ p^4+1 := by
    rw [show p^4 = (p^2)^2 by rw [← pow_mul], hb]
    exact dvd_mul_of_dvd_right hsb _
  have hminus : p^4-1 = (p^2+1)*(p^2-1) := by
    have hp2' : 1 ≤ p^2 := by omega
    have hp4 : 1 ≤ p^4 := Nat.succ_le_of_lt (pow_pos (by omega) _)
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub hp2', Nat.cast_sub hp4]
    ring
  have hrs := opposite_primes_ne (pow_pos (by omega) 4) hr hr2
    (by rw [hminus]; exact dvd_mul_of_dvd_left hrp _) hsp
  have hd : (p^2+1)*(p^4+1) ∣ n := by
    apply sigma_cancel_five pp h5
    rw [← geom_eight]
    exact geom_dvd p he
  exact three_primes hn.ne' h2 hr hs hr2 hs2 hrs
    ((dvd_mul_of_dvd_left hrp _).trans hd) ((dvd_mul_of_dvd_right hsp _).trans hd)

private lemma at_least_two_of_four {p e u : ℕ} (pp : p.Prime)
    (hp : 2 < p) (hpodd : Odd p) (h5 : 5 ∣ p+1) (he : 4 ∣ e+1) :
    let n := (σ 1 (p^e)/5)*σ 1 u
    0 < n → 2 ∣ n → 2 ≤ n.primeFactors.card := by
  intro n hn h2
  obtain ⟨a, ha, ha1, hao⟩ := odd_half_square_plus_one hp hpodd
  obtain ⟨r, hr, hra, hr2⟩ := odd_prime_divisor ha1 hao
  have hrp : r ∣ p^2+1 := by rw [ha]; exact dvd_mul_of_dvd_right hra _
  have hdn : p^2+1 ∣ n := by
    apply sigma_cancel_five pp h5
    rw [← geom_four]
    exact geom_dvd p he
  have hsub : ({2,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr, hrp.trans hdn, hn.ne'⟩
  simpa [hr2.symm] using Finset.card_le_card hsub

/-- With e at least three, the only possible two-prime intermediate occurs at e = 3. -/
theorem intermediate_shape {p e u : ℕ} (pp : p.Prime) (hu : 0 < u) (hres : (p : ZMod 5) = 4)
    (he : 3 ≤ e) (hev : 2 ∣ e+1) :
    let n := (σ 1 (p^e)/5)*σ 1 u
    (e = 3 ∧ n.primeFactors.card = 2) ∨ 3 ≤ n.primeFactors.card := by
  intro n
  obtain ⟨hn, h2, h5, hpo⟩ := intermediate_positive_even pp hu.ne' hres hev
  have hp : 2 < p := by
    have := pp.two_le
    have := Nat.odd_iff.mp hpo
    omega
  obtain ⟨w, hw⟩ := hev
  by_cases hwo : Odd w
  · exact Or.inr (three_of_odd_divisor pp hp hpo h5 (show 2*w ∣ e+1 from ⟨1, by omega⟩)
      hwo (by omega) hn h2)
  have hwe : 2 ∣ w := by rw [Nat.odd_iff] at hwo; omega
  obtain ⟨m, hm⟩ := hwe
  have hE : e+1 = 4*m := by omega
  by_cases hmo : Odd m
  · by_cases hm1 : m = 1
    · have h4 : 4 ∣ e+1 := ⟨m, hE⟩
      have hc := at_least_two_of_four pp hp hpo h5 h4 hn h2
      by_cases hcard : n.primeFactors.card = 2
      · exact Or.inl ⟨by omega, hcard⟩
      · exact Or.inr (by change 2 ≤ n.primeFactors.card at hc; omega)
    · exact Or.inr (three_of_odd_divisor pp hp hpo h5 (show 2*m ∣ e+1 from ⟨2, by omega⟩)
        hmo (by omega) hn h2)
  · have hme : 2 ∣ m := by rw [Nat.odd_iff] at hmo; omega
    obtain ⟨j, hj⟩ := hme
    exact Or.inr (three_of_eight pp hp hpo h5 ⟨j, by omega⟩ hn h2)

private lemma eq_pow_of_prime_factors {m q : ℕ} (hm : m ≠ 0)
    (hsub : m.primeFactors ⊆ {q}) : m = q^m.factorization q := by
  calc
    m = ∏ s ∈ m.primeFactors, s^m.factorization s := Nat.prod_primeFactors_pow_factorization hm
    _ = ∏ s ∈ ({q} : Finset ℕ), s^m.factorization s := by
      apply Finset.prod_subset hsub
      intro s _ hs
      have hz : m.factorization s = 0 := Finsupp.notMem_support_iff.mp (by simpa using hs)
      simp [hz]
    _ = _ := by simp

private lemma mod_four_of_odd_prime_dvd_square_add_one {p r : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ p^2+1) : r ≡ 1 [MOD 4] := by
  let : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod r) :=
    ⟨(p : ZMod r), by simpa only [pow_two] using (eq_neg_of_add_eq_zero_left hz).symm⟩
  have hmod : r % 4 ≠ 3 := by simpa [ZMod.card] using FiniteField.isSquare_neg_one_iff.mp hsq
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  change r % 4 = 1 % 4
  have hlt := Nat.mod_lt r (by decide : 0 < 4)
  have hrem : r % 4 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd r (by decide : 2 ∣ 4)]
    exact hodd
  omega

private lemma odd_cofactor_of_two_prime_support {n u r : ℕ} (hu : 0 < u)
    (hrmod : r ≡ 1 [MOD 4]) (hsupport : n.primeFactors = {2,r})
    (hn : n ≠ 0) (hσ : σ 1 u ∣ n) : Odd u := by
  apply Nat.odd_iff.mpr
  by_contra! h
  have htwo : 2 ∣ u := by omega
  let k := u.factorization 2
  have hk : 0 < k :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      simpa using (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hu.ne'⟩)))
  let a := σ 1 (2^k)
  have ha : 0 < a := sigma_pos 1 _ (pow_ne_zero k (by decide))
  have had : a ∣ n := by
    apply Dvd.dvd.trans _ hσ
    have hfac := Nat.ordProj_mul_ordCompl_eq_self u 2
    rw [← hfac, isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_ordCompl Nat.prime_two hu.ne').pow_left k)]
    exact dvd_mul_right _ _
  have hA : a+1 = 2^(k+1) := by
    dsimp [a]
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (k+1)
  have h4 : 4 ∣ 2^(k+1) :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mpr (by omega : 2 ≤ k+1)
  have hrem : a % 4 = 3 := by omega
  have hsup : a.primeFactors ⊆ {r} := by
    intro s hs
    have hsn := Nat.primeFactors_mono had hn hs
    rw [hsupport] at hsn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsn ⊢
    rcases hsn with rfl | rfl
    · have hd := (Nat.mem_primeFactors.mp hs).2.1
      omega
    · rfl
  have hap := eq_pow_of_prime_factors ha.ne' hsup
  have heq := hrmod.pow (a.factorization r)
  rw [← hap, one_pow] at heq
  change a % 4 = 1 % 4 at heq
  omega

/-- At exponent three with two primes, p+1 is five times a power of two and the cofactor is odd. -/
theorem exponent_three_cofactor_shape {p u : ℕ} (pp : p.Prime) (hu : 0 < u) (hres : (p : ZMod 5) = 4) :
    let n := (σ 1 (p^3)/5)*σ 1 u
    n.primeFactors.card = 2 → (∃ a : ℕ, p+1 = 5*2^a) ∧ Odd u := by
  intro n hcard
  obtain ⟨hn, h2, h5, hpo⟩ := intermediate_positive_even (e := 3) pp hu.ne' hres (by decide)
  have hp : 2 < p := by
    have := pp.two_le
    have := Nat.odd_iff.mp hpo
    omega
  obtain ⟨a, ha, ha1, hao⟩ := odd_half_square_plus_one hp hpo
  obtain ⟨r, hr, hra, hr2⟩ := odd_prime_divisor ha1 hao
  have hrp : r ∣ p^2+1 := by rw [ha]; exact dvd_mul_of_dvd_right hra _
  obtain ⟨b, hb⟩ := h5
  have hbn : n = b*(p^2+1)*σ 1 u := by
    change (σ 1 (p^3)/5)*σ 1 u = _
    rw [sigma_one_apply_prime_pow pp, geom_four, hb, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
  have hbd : b ∣ n := ⟨_, by rw [hbn, Nat.mul_assoc]⟩
  have hrd : r ∣ n := by
    rw [hbn]
    exact (dvd_mul_of_dvd_right hrp b).trans (dvd_mul_right _ _)
  have hsub : ({2,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr, hrd, hn.ne'⟩
  have hns : ({2,r} : Finset ℕ) = n.primeFactors :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; simp [hr2.symm])
  have hrb : ¬ r ∣ b := by
    intro hd
    have hrp1 : r ∣ p+1 := by rw [hb]; exact dvd_mul_of_dvd_right hd 5
    have hminus : p^2-1 = (p+1)*(p-1) := by
      have hp2 : 1 ≤ p^2 := Nat.succ_le_of_lt (pow_pos (by omega) _)
      apply Int.ofNat_inj.mp
      push_cast [Nat.cast_sub hp2, Nat.cast_sub (show 1 ≤ p by omega)]
      ring
    have hrdiff : r ∣ p^2-1 := by rw [hminus]; exact dvd_mul_of_dvd_left hrp1 _
    exact (opposite_primes_ne (pow_pos (by omega) 2) hr hr2 hrdiff hrp) rfl
  have hbs : b.primeFactors ⊆ {2} := by
    intro s hs
    obtain ⟨hsprime, hd, _⟩ := Nat.mem_primeFactors.mp hs
    have hmem : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hsprime, hd.trans hbd, hn.ne'⟩
    rw [← hns] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl
    · rfl
    · exact (hrb hd).elim
  have hb0 : b ≠ 0 := by
    rintro rfl
    omega
  have hbp := eq_pow_of_prime_factors hb0 hbs
  have hodd := odd_cofactor_of_two_prime_support hu
    (mod_four_of_odd_prime_dvd_square_add_one hr hr2 hrp) hns.symm hn.ne'
    (show σ 1 u ∣ n from dvd_mul_left _ _)
  exact ⟨⟨_, hb.trans (congrArg (5*·) hbp)⟩, hodd⟩

theorem card_le_exponent_of_all_local {p e u n : ℕ} (pp : p.Prime) (hcop : p.Coprime u)
    (hn : n ≠ 0) (hall : ∀ q ∈ n.primeFactors, p ∣ σ 1 (q ^ n.factorization q))
    (heq : σ 1 n = p^e*u) : n.primeFactors.card ≤ e := by
  have hprod : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = σ 1 n := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    exact Finset.prod_congr rfl fun q hq => by
      rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
      simp
  have hd := Finset.prod_dvd_prod_of_dvd (fun _ => p) (fun q => σ 1 (q ^ n.factorization q)) hall
  rw [Finset.prod_const, hprod, heq] at hd
  exact (Nat.pow_dvd_pow_iff_le_right pp.one_lt).mp
    ((hcop.pow_left _).dvd_of_dvd_mul_right hd)

/-- The two-prime case has e = 3, and p+1 is five times a power of two. -/
def H1 : Prop :=
  ∀ p u : ℕ, p.Prime → p.Coprime u → 0 < u → (p : ZMod 5) = 4 →
    (∃ a : ℕ, p+1 = 5*2^a) → Odd u →
    let n := (σ 1 (p^3)/5)*σ 1 u
    n.primeFactors.card = 2 →
    (∀ q ∈ n.primeFactors, p ∣ σ 1 (q^n.factorization q)) →
    (σ 1 u : ZMod p) * ∏ q ∈ n.primeFactors, (q : ZMod p) = 5 →
    σ 1 n ≠ p^3*u

/-- The intermediate contains at least three distinct primes and at most e. -/
def H2 : Prop :=
  ∀ p e u : ℕ, p.Prime → p.Coprime u → 0 < u → (p : ZMod 5) = 4 → 3 ≤ e → 2 ∣ e+1 →
    let n := (σ 1 (p^e)/5)*σ 1 u
    3 ≤ n.primeFactors.card → n.primeFactors.card ≤ e →
    (∀ q ∈ n.primeFactors, p ∣ σ 1 (q^n.factorization q)) →
    (σ 1 u : ZMod p) * ∏ q ∈ n.primeFactors, (q : ZMod p) = 5 →
    σ 1 n ≠ p^e*u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H2_R1_H1_R1.H2 := by
  intro hsmall hlarge p e u pp hcop hu hres he hev _ n hall hrad heq
  rcases intermediate_shape pp hu hres he hev with ⟨rfl, hcard⟩ | hcard
  · obtain ⟨hpform, huodd⟩ := exponent_three_cofactor_shape pp hu hres hcard
    exact hsmall p u pp hcop hu hres hpform huodd hcard hall hrad heq
  · obtain ⟨hn, _, _, _⟩ := intermediate_positive_even pp hu.ne' hres hev
    have hcap := card_le_exponent_of_all_local pp hcop hn.ne' hall heq
    exact hlarge p e u pp hcop hu hres he hev hcard hcap hall hrad heq

end OMA.R_Superperfect_twoFivePerfect_R1_H2_R1_H1_R1_H2_R1
