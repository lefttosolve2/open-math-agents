import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/-! Verified simple-final-prime coverage for the Erdős 470 reduction. -/



namespace OMA.C2Lift
open Finset ArithmeticFunction

def Rep (n : ℕ) (x : ℤ) : Prop := ∃ s ⊆ n.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
def PS (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)

/-- The interval certificate in exactly the shape of the leaf hypothesis. -/
structure Cert (n : ℕ) (L g : ℤ) : Prop where
  hL : 1 ≤ L
  hg : 1 ≤ g
  size : (2*g+1)*(2*L+8*g+8) ≤ PS n
  central : ∀ y : ℤ, L ≤ y → y ≤ PS n - L → Rep n y
  gap : ∀ k : ℤ, 0 ≤ k → k < PS n → ∃ i : ℤ, Rep n i ∧ k-g < i ∧ i ≤ k

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

theorem rep_compl {n : ℕ} {x : ℤ} (h : Rep n x) : Rep n (PS n - x) := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨n.properDivisors \ s, sdiff_subset, ?_⟩
  have := sum_sdiff hs (f := fun d : ℕ => (d : ℤ))
  unfold PS
  linarith

theorem ps_eq (n : ℕ) : PS n = (sigma 1 n : ℤ) - n := by
  unfold PS
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  push_cast
  ring

theorem sigma_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p^(k+1)) = 1 + p * sigma 1 (p^k) := by
  have h1 : ∑ i ∈ range (k+1+1), p^i = ∑ i ∈ range (k+1), p^(i+1) + p^0 :=
    Finset.sum_range_succ' _ _
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, h1, Finset.mul_sum, pow_zero,
    add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem ps_succ {a p : ℕ} (hp : p.Prime) (cop : a.Coprime p) (j : ℕ) :
    PS (a * p^(j+1)) = a + PS a + p * PS (a * p^j) := by
  rw [ps_eq, ps_eq, ps_eq,
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right _),
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right _), sigma_pow_succ hp]
  push_cast
  ring

theorem rep_layers {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (cop : a.Coprime p) (j : ℕ)
    {i y : ℤ} (hi : Rep (a * p^j) i) (hy : Rep a y) :
    Rep (a * p^(j+1)) (y + p * i) ∧ Rep (a * p^(j+1)) (a + y + p * i) := by
  classical
  obtain ⟨sA, hA, rfl⟩ := hi
  obtain ⟨sB, hB, rfl⟩ := hy
  have hpp := hp.pos
  have ndvd : ¬ p ∣ a := fun h => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes cop.symm (dvd_refl p) h |>.symm ▸ rfl)
  have eqn : a * p^(j+1) = p * (a * p^j) := by ring
  have one_lt : 1 < p^(j+1) := Nat.one_lt_pow (Nat.succ_ne_zero j) hp.one_lt
  set t := sB ∪ sA.image (fun d => p * d) with ht
  have disj : Disjoint sB (sA.image (fun d => p * d)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hd'
    exact ndvd ((dvd_mul_right p d').trans (Nat.mem_properDivisors.mp (hB hd)).1)
  have tsub : t ⊆ (a * p^(j+1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hB h)
      exact Nat.mem_properDivisors.mpr ⟨h1.mul_right _, lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right _ (by omega))⟩
    · obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hA hd')
      rw [eqn]
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ h1, Nat.mul_lt_mul_of_pos_left h2 hpp⟩
  have tsum : (∑ d ∈ t, (d : ℤ)) = (∑ d ∈ sB, (d : ℤ)) + p * ∑ d ∈ sA, (d : ℤ) := by
    rw [ht, Finset.sum_union disj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hpp h),
      Finset.mul_sum]
    congr 1
  refine ⟨⟨t, tsub, tsum⟩, ⟨insert a t, ?_, ?_⟩⟩
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | h
    · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by nlinarith⟩
    · exact tsub h
  · have anot : a ∉ t := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (lt_irrefl _) (Nat.mem_properDivisors.mp (hB h)).2
      · obtain ⟨d', _, hd⟩ := Finset.mem_image.mp h
        exact ndvd ⟨d', hd.symm⟩
    rw [Finset.sum_insert anot, tsum]
    ring

theorem rep_mono {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (cop : a.Coprime p) (j : ℕ)
    {y : ℤ} (hy : Rep a y) : Rep (a * p^(j+1)) y := by
  have h0 : Rep (a * p^j) 0 := ⟨∅, Finset.empty_subset _, by simp⟩
  simpa using (rep_layers ha hp cop j h0 hy).1

/-- The certificate with the same `(L, g)` passes to every power of a coprime prime. -/
theorem cert_mul_prime_pow {a p : ℕ} (ha : 0 < a) (hp : p.Prime) (cop : a.Coprime p)
    {L g : ℤ} (c : Cert a L g) (wide : (p : ℤ) * g ≤ PS a - 2*L + 1)
    (overlap : (a : ℤ) + 2*L ≤ PS a + p * PS a + 1) (e : ℕ) :
    Cert (a * p^e) L g ∧ PS a ≤ PS (a * p^e) := by
  have hL := c.hL
  have hg := c.hg
  have hsz := c.size
  have hpos : (0 : ℤ) < (2*g+1)*(2*L+8*g+8) := mul_pos (by linarith) (by linarith)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hPbig : L + g ≤ PS a := by nlinarith
  induction e with
  | zero => simpa using c
  | succ j ih =>
    obtain ⟨cj, hmono⟩ := ih
    have hps := ps_succ hp cop j
    have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
    have hT : PS a ≤ PS (a * p^(j+1)) := by nlinarith
    have endA : Rep (a * p^j) (PS (a * p^j)) := ⟨_, Finset.Subset.refl _, rfl⟩
    have ov : (a : ℤ) + 2*L ≤ PS a + p * PS (a * p^j) + 1 := by nlinarith
    have cen := middle_next (A := {x | Rep (a * p^j) x}) (B := {x | Rep a x})
      (C := {x | Rep (a * p^(j+1)) x}) hp0 wide ov endA
      (fun k h0 h1 => cj.gap k h0 h1) (fun y h1 h2 => c.central y h1 h2)
      (fun i hi y hy => rep_layers ha hp cop j hi hy)
    refine ⟨⟨hL, hg, le_trans hsz hT, ?_, ?_⟩, hT⟩
    · intro y h1 h2
      exact cen y h1 (by rw [hps] at h2; linarith)
    · intro k h0 h1
      by_cases hk : k < L
      · obtain ⟨i, hi, h⟩ := c.gap k h0 (by linarith)
        exact ⟨i, rep_mono ha hp cop j hi, h⟩
      by_cases hk2 : k ≤ PS (a * p^(j+1)) - L
      · exact ⟨k, cen k (by linarith) (by rw [hps] at hk2; linarith), by linarith, le_refl _⟩
      · obtain ⟨i, hi, h3, h4⟩ := c.gap (PS (a * p^(j+1)) - k + g - 1) (by linarith) (by linarith)
        exact ⟨PS (a * p^(j+1)) - i, rep_compl (rep_mono ha hp cop j hi), by linarith, by linarith⟩


theorem half_mul_prime_pow {a p : ℕ} (hp : p.Prime) (cop : a.Coprime p)
    (half : (a : ℤ) ≤ 2 * PS a) (e : ℕ) : ((a * p^e : ℕ) : ℤ) ≤ 2 * PS (a * p^e) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  induction e with
  | zero => simpa using half
  | succ j ih =>
    rw [ps_succ hp cop j]
    have e1 : ((a * p^(j+1) : ℕ) : ℤ) = p * ((a * p^j : ℕ) : ℤ) := by push_cast; ring
    rw [e1]
    nlinarith

/-- Iterated lift: the certificate on `a` passes to `a * u` for every coprime `u` whose primes
are odd and small against the certified width. -/
theorem cert_mul_coprime {L g : ℤ} (u : ℕ) :
    ∀ a : ℕ, 0 < a → Cert a L g → (a : ℤ) ≤ 2 * PS a → a.Coprime u → u ≠ 0 →
      (∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2*L + 1) →
      Cert (a * u) L g ∧ PS a ≤ PS (a * u) ∧ ((a * u : ℕ) : ℤ) ≤ 2 * PS (a * u) := by
  induction u using Nat.recOnPrimeCoprime with
  | zero => intro a _ _ _ _ h; exact absurd rfl h
  | prime_pow p n hp =>
    intro a ha c half cop _ hu
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using ⟨c, half⟩
    have cop' : a.Coprime p := (Nat.coprime_pow_right_iff hn a p).mp cop
    have hmem : p ∈ (p^n).primeFactors := by
      rw [Nat.primeFactors_prime_pow hn.ne' hp]; exact Finset.mem_singleton_self p
    obtain ⟨h3, hw⟩ := hu p hmem
    have h3' : (3 : ℤ) ≤ p := by exact_mod_cast h3
    have hL := c.hL
    have hg := c.hg
    have hsz := c.size
    have hPbig : L + g ≤ PS a := by nlinarith
    have ov : (a : ℤ) + 2*L ≤ PS a + p * PS a + 1 := by nlinarith
    obtain ⟨c', hm⟩ := cert_mul_prime_pow ha hp cop' c hw ov n
    exact ⟨c', hm, half_mul_prime_pow hp cop' half n⟩
  | coprime m n hm hn hmn ihm ihn =>
    intro a ha c half cop _ hu
    have copm : a.Coprime m := Nat.Coprime.coprime_mul_right_right (by simpa [mul_comm] using cop)
    have copn : a.Coprime n := Nat.Coprime.coprime_mul_left_right cop
    have m0 : m ≠ 0 := by omega
    have n0 : n ≠ 0 := by omega
    have pf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors := Nat.primeFactors_mul m0 n0
    obtain ⟨c1, hP1, half1⟩ := ihm a ha c half copm m0
      (fun p hp => hu p (by rw [pf]; exact Finset.mem_union_left _ hp))
    obtain ⟨c2, hP2, half2⟩ := ihn (a * m) (Nat.mul_pos ha (by omega)) c1 half1
      (Nat.Coprime.mul_left copn hmn) n0
      (fun p hp => by
        obtain ⟨h3, hw⟩ := hu p (by rw [pf]; exact Finset.mem_union_right _ hp)
        exact ⟨h3, by linarith⟩)
    rw [← mul_assoc]
    exact ⟨c2, le_trans hP1 hP2, half2⟩

/-- What the leaf hypotheses on `b = a * u` say at the prefix `a`: the excess is a bad value
of `a`. `noInterval`, `missing`, `divides` are the leaf hypotheses with `b = a * u`. -/
theorem bad_at_prefix {a u : ℕ} {L g E : ℤ} (ha : 0 < a) (c : Cert a L g)
    (half : (a : ℤ) ≤ 2 * PS a) (cop : a.Coprime u) (hu0 : u ≠ 0)
    (hu : ∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2*L + 1)
    (noInterval : Cert (a * u) L g →
      E < L ∧ ((Nat.gcd (sigma 1 (a * u)) (2 * (a * u)) : ℕ) : ℤ) < L)
    (missing : ¬ ∃ s ⊆ (a * u).divisors, (∑ d ∈ s, (d : ℤ)) = E)
    (divides : ((Nat.gcd (sigma 1 (a * u)) (2 * (a * u)) : ℕ) : ℤ) ∣ E) :
    E < L ∧ ((Nat.gcd (sigma 1 a) (2 * a) : ℕ) : ℤ) ∣ E ∧
      ((Nat.gcd (sigma 1 a) (2 * a) : ℕ) : ℤ) < L ∧
      ¬ ∃ s ⊆ a.divisors, (∑ d ∈ s, (d : ℤ)) = E := by
  obtain ⟨hE, hG⟩ := noInterval (cert_mul_coprime u a ha c half cop hu0 hu).1
  have hdvd : Nat.gcd (sigma 1 a) (2 * a) ∣ Nat.gcd (sigma 1 (a * u)) (2 * (a * u)) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cop]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _))
      ((Nat.gcd_dvd_right _ _).trans ⟨u, by ring⟩)
  have hpos : 0 < Nat.gcd (sigma 1 (a * u)) (2 * (a * u)) :=
    Nat.gcd_pos_of_pos_right _ (by positivity)
  refine ⟨hE, (Int.natCast_dvd_natCast.mpr hdvd).trans divides, ?_, ?_⟩
  · have : ((Nat.gcd (sigma 1 a) (2 * a) : ℕ) : ℤ) ≤ (Nat.gcd (sigma 1 (a * u)) (2 * (a * u)) : ℕ) := by
      exact_mod_cast Nat.le_of_dvd hpos hdvd
    linarith
  · rintro ⟨s, hs, hsum⟩
    exact missing ⟨s, hs.trans (Nat.divisors_subset_of_dvd (by positivity) (dvd_mul_right a u)), hsum⟩


theorem bridge_core {a u m B p : ℕ} {L g : ℤ} (i : ℕ) (hg : 0 ≤ g)
    (hp : p ∈ u.primeFactors) (hodd : Odd (a * u * m))
    (hlt : a * p^(i+1) < a * (B+1)^(i+1))
    (hB : (B : ℤ) * g ≤ PS a - 2*L + 1) :
    3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2*L + 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdu := Nat.dvd_of_mem_primeFactors hp
  constructor
  · have h2 := hpr.two_le
    rcases Nat.lt_or_ge 2 p with h | h
    · omega
    · have : p = 2 := by omega
      subst this
      obtain ⟨c, hc⟩ : 2 ∣ a * u * m := (hdu.mul_left a).mul_right m
      have := Nat.odd_iff.mp hodd
      omega
  · have h1 : p^(i+1) < (B+1)^(i+1) := Nat.lt_of_mul_lt_mul_left hlt
    have h2 : p < B + 1 := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) h1
    have h3 : (p : ℤ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp h2
    nlinarith

/-- Repeated leaf: `n = a * u * q^k`, `k ≥ 2`, primes of `u` below `q`. One cube cutoff on the
frozen prefix `a` gives the width condition for every prime of `u`. -/
theorem repeated_bridge {a u q k B : ℕ} {L g : ℤ} (hg : 0 ≤ g) (hk : 2 ≤ k)
    (hq : ∀ p ∈ u.primeFactors, p < q) (hn : a * u * q^k < 10^21)
    (hodd : Odd (a * u * q^k)) (cut : 10^21 ≤ a * (B+1)^3)
    (hB : (B : ℤ) * g ≤ PS a - 2*L + 1) :
    ∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2*L + 1 := by
  intro p hp
  refine bridge_core 2 hg hp hodd ?_ hB
  have hpq := hq p hp
  have hpu : p ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => by subst h; simp at hp))
    (Nat.dvd_of_mem_primeFactors hp)
  have hpow : q^2 ≤ q^k := Nat.pow_le_pow_right (by omega) hk
  have h1 : a * p * q^2 ≤ a * u * q^k := Nat.mul_le_mul (Nat.mul_le_mul_left a hpu) hpow
  have h2 : p^3 ≤ p * q^2 := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left p (Nat.pow_le_pow_left hpq.le 2)
  have h3 : a * p^3 ≤ a * p * q^2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left a h2
  exact lt_of_le_of_lt (h3.trans h1) (lt_of_lt_of_le hn cut)

/-- Simple leaf: `n = a * u * q`, primes of `u` below `q`, square cutoff. -/
theorem simple_bridge {a u q B : ℕ} {L g : ℤ} (hg : 0 ≤ g)
    (hq : ∀ p ∈ u.primeFactors, p < q) (hn : a * u * q < 10^21)
    (hodd : Odd (a * u * q)) (cut : 10^21 ≤ a * (B+1)^2)
    (hB : (B : ℤ) * g ≤ PS a - 2*L + 1) :
    ∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2*L + 1 := by
  intro p hp
  refine bridge_core 1 hg hp hodd ?_ hB
  have hpq := hq p hp
  have hpu : p ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => by subst h; simp at hp))
    (Nat.dvd_of_mem_primeFactors hp)
  have h1 : a * p * q ≤ a * u * q := Nat.mul_le_mul (Nat.mul_le_mul_left a hpu) le_rfl
  have h2 : p^2 ≤ p * q := by
    rw [pow_two]; exact Nat.mul_le_mul_left p hpq.le
  have h3 : a * p^2 ≤ a * p * q := by rw [mul_assoc]; exact Nat.mul_le_mul_left a h2
  exact lt_of_le_of_lt (h3.trans h1) (lt_of_lt_of_le hn cut)

end OMA.C2Lift


namespace OMA.Codex470Interval

structure Interval where
  lo : ℕ
  hi : ℕ
  deriving Repr

def Reach (weights : List ℕ) (n : ℕ) : Prop :=
  ∃ selected : List ℕ, selected.Sublist weights ∧ selected.sum = n

def Covered (weights : List ℕ) (r : Interval) : Prop :=
  ∀ n, r.lo ≤ n → n ≤ r.hi → Reach weights n

def shift (d : ℕ) (r : Interval) : Interval := ⟨r.lo + d, r.hi + d⟩

def mergeRanges : ℕ → List Interval → List Interval → List Interval
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | fuel + 1, r :: rs, s :: ss =>
      if r.lo ≤ s.lo then r :: mergeRanges fuel rs (s :: ss)
      else s :: mergeRanges fuel (r :: rs) ss

theorem mem_mergeRanges {fuel : ℕ} {a b : List Interval} {r : Interval}
    (h : r ∈ mergeRanges fuel a b) : r ∈ a ∨ r ∈ b := by
  induction fuel generalizing a b with
  | zero => exact List.mem_append.mp h
  | succ fuel ih =>
      cases a with
      | nil => exact Or.inr h
      | cons x xs =>
          cases b with
          | nil => exact Or.inl h
          | cons y ys =>
              by_cases order : x.lo ≤ y.lo
              · simp only [mergeRanges, if_pos order, List.mem_cons] at h
                rcases h with rfl | h
                · simp
                · exact (ih h).imp (fun h ↦ by simp [h]) id
              · simp only [mergeRanges, if_neg order, List.mem_cons] at h
                rcases h with rfl | h
                · simp
                · exact (ih h).imp id (fun h ↦ by simp [h])

def coalesce (r : Interval) : List Interval → List Interval
  | [] => [r]
  | s :: rest =>
      if r.lo ≤ s.hi + 1 ∧ s.lo ≤ r.hi + 1 then
        coalesce ⟨min r.lo s.lo, max r.hi s.hi⟩ rest
      else r :: coalesce s rest

theorem covered_coalesce {weights : List ℕ} {r : Interval} {ranges : List Interval}
    (hr : Covered weights r) (hs : ∀ s ∈ ranges, Covered weights s) :
    ∀ s ∈ coalesce r ranges, Covered weights s := by
  induction ranges generalizing r with
  | nil =>
      intro s h
      simp [coalesce] at h
      exact h ▸ hr
  | cons s rest ih =>
      have hhead : Covered weights s := hs s (by simp)
      have htail : ∀ t ∈ rest, Covered weights t := fun t ht ↦ hs t (by simp [ht])
      intro t ht
      by_cases overlap : r.lo ≤ s.hi + 1 ∧ s.lo ≤ r.hi + 1
      · simp only [coalesce, if_pos overlap] at ht
        apply ih _ htail t ht
        intro n hlo hhi
        change min r.lo s.lo ≤ n at hlo
        change n ≤ max r.hi s.hi at hhi
        by_cases inside : r.lo ≤ n ∧ n ≤ r.hi
        · exact hr n inside.1 inside.2
        · exact hhead n (by omega) (by omega)
      · simp only [coalesce, if_neg overlap, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hr
        · exact ih hhead htail t ht

theorem covered_cons {weights : List ℕ} {r : Interval} (d : ℕ)
    (hr : Covered weights r) : Covered (d :: weights) r := by
  intro n lo hi
  obtain ⟨s, hsub, hsum⟩ := hr n lo hi
  exact ⟨s, hsub.cons d, hsum⟩

theorem covered_shift_cons {weights : List ℕ} {r : Interval} (d : ℕ)
    (hr : Covered weights r) : Covered (d :: weights) (shift d r) := by
  intro n lo hi
  change r.lo + d ≤ n at lo
  change n ≤ r.hi + d at hi
  obtain ⟨s, hsub, hsum⟩ := hr (n - d) (by omega) (by omega)
  exact ⟨d :: s, hsub.cons_cons d, by simp only [List.sum_cons, hsum]; omega⟩

def addShifts (d : ℕ) (source : List Interval) : List Interval :=
  match mergeRanges (2 * source.length) source (source.map (shift d)) with
  | [] => []
  | r :: rest => coalesce r rest

theorem covered_addShifts {weights : List ℕ} {source : List Interval} (d : ℕ)
    (hs : ∀ r ∈ source, Covered weights r) :
    ∀ r ∈ addShifts d source, Covered (d :: weights) r := by
  have covered : ∀ r ∈ mergeRanges (2 * source.length) source (source.map (shift d)),
      Covered (d :: weights) r := by
    intro r hr
    rcases mem_mergeRanges hr with h | h
    · exact covered_cons d (hs r h)
    · obtain ⟨s, hm, rfl⟩ := List.mem_map.mp h
      exact covered_shift_cons d (hs s hm)
  unfold addShifts
  cases h : mergeRanges (2 * source.length) source (source.map (shift d)) with
  | nil => simp
  | cons r rest =>
      rw [h] at covered
      exact covered_coalesce (covered _ (by simp)) (fun s hs' ↦ covered s (by simp [hs']))

/-- Merge intervals for sums of distinct entries. Supply the largest weights first. -/
def attainable : List ℕ → List Interval
  | [] => [⟨0, 0⟩]
  | d :: rest => addShifts d (attainable rest)

theorem attainable_covered (weights : List ℕ) :
    ∀ r ∈ attainable weights, Covered weights r := by
  induction weights with
  | nil =>
      intro r hr n hlo hhi
      have h : r = ⟨0, 0⟩ := by simpa [attainable] using hr
      subst r
      change n ≤ 0 at hhi
      exact ⟨[], .slnil, by simp; omega⟩
  | cons d rest ih =>
      exact covered_addShifts d ih

/-- Check that the covered intervals bridge the gaps from the current endpoint to total. -/
def gapOK (g total : ℕ) : ℕ → List Interval → Bool
  | previous, [] => decide (total ≤ previous)
  | previous, r :: rest =>
      decide (r.lo ≤ r.hi ∧ r.lo ≤ previous + g) &&
        gapOK g total (max previous r.hi) rest

theorem gapOK_sound {weights : List ℕ} {g total : ℕ} {ranges : List Interval}
    (hg : 1 ≤ g) (hr : ∀ r ∈ ranges, Covered weights r) {previous k : ℕ}
    (hP : previous ≤ k) (hK : k < total) (prev : Reach weights previous)
    (checked : gapOK g total previous ranges = true) :
    ∃ j, Reach weights j ∧ j ≤ k ∧ k < j + g := by
  induction ranges generalizing previous with
  | nil =>
      simp only [gapOK, decide_eq_true_eq] at checked
      omega
  | cons r rest ih =>
      simp only [gapOK, Bool.and_eq_true, decide_eq_true_eq] at checked
      by_cases hlo : k < r.lo
      · exact ⟨previous, prev, hP, by have := checked.1.2; omega⟩
      have hc : Covered weights r := hr r (by simp)
      by_cases hhi : k ≤ r.hi
      · exact ⟨k, hc k (by omega) hhi, le_rfl, by omega⟩
      have hm : Reach weights (max previous r.hi) := by
        rcases le_total previous r.hi with h | h
        · rw [max_eq_right h]
          exact hc _ checked.1.1 le_rfl
        · rwa [max_eq_left h]
      exact ih (fun s hs ↦ hr s (by simp [hs])) (by omega) hm checked.2

def contains (ranges : List Interval) (lo hi : ℕ) : Bool :=
  ranges.any fun r ↦ decide (r.lo ≤ lo ∧ hi ≤ r.hi)

theorem contains_sound {weights : List ℕ} {ranges : List Interval} {lo hi : ℕ}
    (hr : ∀ r ∈ ranges, Covered weights r) (h : contains ranges lo hi = true) :
    ∀ n, lo ≤ n → n ≤ hi → Reach weights n := by
  obtain ⟨r, hm, hb⟩ := List.any_eq_true.mp h
  have hbound : r.lo ≤ lo ∧ hi ≤ r.hi := of_decide_eq_true hb
  exact fun n hn hn' ↦ hr r hm n (hbound.1.trans hn) (hn'.trans hbound.2)

def boundedMask (keep : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: rest =>
      let bits := boundedMask keep rest
      (bits ||| (bits <<< d)) &&& ((1 <<< keep) - 1)

theorem boundedMask_sound {keep n : ℕ} {weights : List ℕ}
    (h : (boundedMask keep weights).testBit n = true) : Reach weights n := by
  induction weights generalizing n with
  | nil =>
      have hn : n = 0 := by simpa [boundedMask, Nat.testBit_one_eq_true_iff_self_eq_zero] using h
      exact ⟨[], .slnil, by simp [hn]⟩
  | cons d rest ih =>
      simp only [boundedMask, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true,
        Bool.or_eq_true, Nat.testBit_shiftLeft, decide_eq_true_eq] at h
      rcases h.1 with h | ⟨hd, h⟩
      · obtain ⟨xs, hs, hx⟩ := ih h
        exact ⟨xs, hs.cons d, hx⟩
      · obtain ⟨xs, hs, hx⟩ := ih h
        exact ⟨d :: xs, hs.cons_cons d, by simp only [List.sum_cons, hx]; omega⟩

def checkCert (weights : List ℕ) (L g : ℕ) : Bool :=
  let total := weights.sum
  let ranges := attainable weights
  decide (1 ≤ L ∧ 1 ≤ g ∧ (2 * g + 1) * (2 * L + 8 * g + 8) ≤ total) &&
    contains ranges L (total - L) && gapOK g total 0 ranges

structure Checked (weights : List ℕ) (L g : ℕ) : Prop where
  hL : 1 ≤ L
  hg : 1 ≤ g
  size : (2 * g + 1) * (2 * L + 8 * g + 8) ≤ weights.sum
  central : ∀ n, L ≤ n → n ≤ weights.sum - L → Reach weights n
  gap : ∀ k, k < weights.sum → ∃ j, Reach weights j ∧ j ≤ k ∧ k < j + g

theorem checkCert_sound {weights : List ℕ} {L g : ℕ}
    (h : checkCert weights L g = true) : Checked weights L g := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hL, hg, hsize⟩, hcentral⟩, hgap⟩
  exact ⟨hL, hg, hsize, contains_sound (attainable_covered weights) hcentral,
    fun k hk ↦ gapOK_sound hg (attainable_covered weights) (Nat.zero_le k) hk
      ⟨[], List.nil_sublist _, rfl⟩ hgap⟩

def certificateMargins (weights : List ℕ) : Option (ℕ × ℕ) := do
  let ranges := attainable weights
  let total := weights.sum
  let middle ← ranges.find? (fun r ↦ decide (r.lo ≤ total / 2 ∧ (total + 1) / 2 ≤ r.hi))
  let L := max 1 (max middle.lo (total - middle.hi))
  let g := (ranges.foldl (fun (previous, gap) r ↦
    (max previous r.hi, max gap (r.lo - previous))) (0, 1)).2
  if (2 * g + 1) * (2 * L + 8 * g + 8) ≤ total then some (L, g) else none

open scoped Pointwise in
def factorDivisors : List (ℕ × ℕ) → Finset ℕ
  | [] => {1}
  | (p, e) :: rest => ((Finset.range (e + 1)).image (p ^ ·)) * factorDivisors rest

def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * factorValue rest

theorem factorValue_ne_zero {factors : List (ℕ × ℕ)}
    (prime : ∀ f ∈ factors, f.1.Prime) : factorValue factors ≠ 0 := by
  induction factors with
  | nil => decide
  | cons f rest ih =>
      rcases f with ⟨p, e⟩
      exact mul_ne_zero (pow_ne_zero _ (prime (p, e) (by simp)).ne_zero)
        (ih fun f hf ↦ prime f (by simp [hf]))

open scoped Pointwise in
theorem factorDivisors_correct {factors : List (ℕ × ℕ)}
    (prime : ∀ f ∈ factors, f.1.Prime) :
    factorDivisors factors = (factorValue factors).divisors := by
  induction factors with
  | nil => simp [factorDivisors, factorValue]
  | cons f rest ih =>
      rcases f with ⟨p, e⟩
      have hp : p.Prime := prime (p, e) (by simp)
      simp only [factorValue, factorDivisors, Nat.divisors_mul,
        ih (fun f hf ↦ prime f (by simp [hf])), Nat.divisors_prime_pow hp]
      rw [Finset.map_eq_image]
      rfl

def divisorList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
      let tail := divisorList rest
      (List.range (e + 1)).flatMap fun i ↦ tail.map (p ^ i * ·)

def divisorsUpTo : List (ℕ × ℕ) → ℕ → List ℕ
  | [], limit => if limit = 0 then [] else [1]
  | (p, e) :: rest, limit =>
      (List.range (e + 1)).flatMap fun i ↦
        let value := p ^ i
        if value = 0 ∨ limit < value then []
        else (divisorsUpTo rest (limit / value)).map (value * ·)

theorem divisorList_pos {factors : List (ℕ × ℕ)} {d : ℕ}
    (positive : ∀ f ∈ factors, 0 < f.1) (hd : d ∈ divisorList factors) : 0 < d := by
  induction factors generalizing d with
  | nil =>
      simp [divisorList] at hd
      omega
  | cons f rest ih =>
      rcases f with ⟨p, e⟩
      simp only [divisorList, List.mem_flatMap, List.mem_range, List.mem_map] at hd
      obtain ⟨i, _, z, hz, rfl⟩ := hd
      exact Nat.mul_pos (pow_pos (positive (p, e) (by simp)) i)
        (ih (fun f hf ↦ positive f (by simp [hf])) hz)

theorem mem_divisorsUpTo {factors : List (ℕ × ℕ)} {limit d : ℕ}
    (positive : ∀ f ∈ factors, 0 < f.1) :
    d ∈ divisorsUpTo factors limit ↔ d ∈ divisorList factors ∧ d ≤ limit := by
  induction factors generalizing limit d with
  | nil =>
      by_cases h : limit = 0 <;> simp [divisorsUpTo, divisorList, h] <;> omega
  | cons f rest ih =>
      rcases f with ⟨p, e⟩
      have hp : 0 < p := positive (p, e) (by simp)
      have tail : ∀ f ∈ rest, 0 < f.1 := fun f hf ↦ positive f (by simp [hf])
      simp only [divisorsUpTo, divisorList, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨i, hi, hd⟩
        have hpow : 0 < p ^ i := pow_pos hp _
        have hle : p ^ i ≤ limit := by
          by_contra hn
          simp [show limit < p ^ i by omega] at hd
        simp only [hpow.ne', not_lt_of_ge hle, or_false, if_false, List.mem_map] at hd
        obtain ⟨z, hz, rfl⟩ := hd
        obtain ⟨hz, hz'⟩ := (ih tail).mp hz
        exact ⟨⟨i, hi, z, hz, rfl⟩, by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hpow).mp hz'⟩
      · rintro ⟨⟨i, hi, z, hz, rfl⟩, hfit⟩
        have hpow : 0 < p ^ i := pow_pos hp _
        have hle : p ^ i ≤ limit := by
          have := Nat.mul_le_mul_left (p ^ i) (divisorList_pos tail hz)
          simpa using this.trans hfit
        refine ⟨i, hi, ?_⟩
        simp only [hpow.ne', not_lt_of_ge hle, or_false, if_false, List.mem_map]
        exact ⟨z, (ih tail).mpr ⟨hz, (Nat.le_div_iff_mul_le hpow).mpr (by rwa [Nat.mul_comm])⟩, rfl⟩

open scoped Pointwise in
theorem mem_divisorList {factors : List (ℕ × ℕ)} {d : ℕ} :
    d ∈ divisorList factors ↔ d ∈ factorDivisors factors := by
  induction factors generalizing d with
  | nil => simp [divisorList, factorDivisors]
  | cons f rest ih =>
      rcases f with ⟨p, e⟩
      simp only [divisorList, factorDivisors, List.mem_flatMap, List.mem_range,
        List.mem_map, Finset.mem_mul, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, z, hz, rfl⟩
        exact ⟨p ^ i, ⟨i, hi, rfl⟩, z, ih.mp hz, rfl⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, z, hz, rfl⟩
        exact ⟨i, hi, z, ih.mpr hz, rfl⟩

def mergeDescending : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if y ≤ x then x :: mergeDescending fuel xs (y :: ys)
    else y :: mergeDescending fuel (x :: xs) ys

theorem mem_mergeDescending {d : ℕ} (fuel : ℕ) (xs ys : List ℕ) :
    d ∈ mergeDescending fuel xs ys ↔ d ∈ xs ∨ d ∈ ys := by
  induction fuel generalizing xs ys with
  | zero => simp [mergeDescending]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeDescending]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeDescending]
      | cons y ys =>
        by_cases h : y ≤ x <;>
          simp [mergeDescending, h, ih, or_assoc, or_left_comm]

theorem pairwise_mergeDescending {fuel : ℕ} {xs ys : List ℕ}
    (h : xs.length + ys.length ≤ fuel) (hx : xs.Pairwise (· ≥ ·))
    (hy : ys.Pairwise (· ≥ ·)) : (mergeDescending fuel xs ys).Pairwise (· ≥ ·) := by
  induction fuel generalizing xs ys with
  | zero =>
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hys : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hxs, hys, mergeDescending]
  | succ fuel ih =>
    cases xs with
    | nil => simpa [mergeDescending] using hy
    | cons x xs =>
      cases ys with
      | nil => simpa [mergeDescending] using hx
      | cons y ys =>
        obtain ⟨hxl, hxt⟩ := List.pairwise_cons.mp hx
        obtain ⟨hyl, hyt⟩ := List.pairwise_cons.mp hy
        simp only [List.length_cons] at h
        by_cases hxy : y ≤ x
        · rw [mergeDescending, if_pos hxy, List.pairwise_cons]
          refine ⟨?_, ih (by simp only [List.length_cons]; omega) hxt hy⟩
          intro d hd
          rcases (mem_mergeDescending _ _ _).mp hd with hdx | hdy
          · exact hxl d hdx
          · rcases List.mem_cons.mp hdy with rfl | hm
            · exact hxy
            · exact (hyl d hm).trans hxy
        · rw [mergeDescending, if_neg hxy, List.pairwise_cons]
          refine ⟨?_, ih (by simp only [List.length_cons]; omega) hx hyt⟩
          intro d hd
          rcases (mem_mergeDescending _ _ _).mp hd with hdx | hdy
          · rcases List.mem_cons.mp hdx with rfl | hm
            · omega
            · exact (hxl d hm).trans (by omega)
          · exact hyl d hdy

def sortDescending : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | fuel + 1, xs =>
    if xs.length ≤ 1 then xs
    else
      let mid := xs.length / 2
      let left := sortDescending fuel (xs.take mid)
      let right := sortDescending fuel (xs.drop mid)
      mergeDescending (left.length + right.length) left right

theorem mem_sortDescending {d : ℕ} (fuel : ℕ) (xs : List ℕ) :
    d ∈ sortDescending fuel xs ↔ d ∈ xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : xs.length ≤ 1
    · simp [sortDescending, h]
    · simp only [sortDescending, if_neg h, mem_mergeDescending, ih, ← List.mem_append,
        List.take_append_drop]

theorem pairwise_sortDescending {fuel : ℕ} {xs : List ℕ} (h : xs.length ≤ fuel) :
    (sortDescending fuel xs).Pairwise (· ≥ ·) := by
  induction fuel generalizing xs with
  | zero =>
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [sortDescending, hxs]
  | succ fuel ih =>
    by_cases hh : xs.length ≤ 1
    · rw [sortDescending, if_pos hh]
      cases xs with
      | nil => simp
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons y ys => simp at hh
    · rw [sortDescending, if_neg hh]
      apply pairwise_mergeDescending le_rfl
      · apply ih
        rw [List.length_take]
        omega
      · apply ih
        rw [List.length_drop]
        omega

def adjacentUnique : List ℕ → List ℕ
  | x :: y :: xs =>
    if x = y then adjacentUnique (y :: xs) else x :: adjacentUnique (y :: xs)
  | xs => xs

@[simp] theorem mem_adjacentUnique {x : ℕ} (xs : List ℕ) :
    x ∈ adjacentUnique xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      by_cases h : a = b
      · simp [adjacentUnique, h, ih]
      · simp [adjacentUnique, h, ih]

theorem nodup_adjacentUnique (xs : List ℕ) (h : xs.Pairwise (· ≥ ·)) :
    (adjacentUnique xs).Nodup := by
  induction xs with
  | nil => simp [adjacentUnique]
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjacentUnique]
    | cons y ys =>
      by_cases he : x = y
      · rw [adjacentUnique, if_pos he]
        exact ih (List.pairwise_cons.mp h).2
      · rw [adjacentUnique, if_neg he, List.nodup_cons]
        refine ⟨?_, ih (List.pairwise_cons.mp h).2⟩
        intro hx
        have hm := (mem_adjacentUnique _).mp hx
        have hy := (List.pairwise_cons.mp h).1 y (by simp)
        rcases List.mem_cons.mp hm with hxy | hxs
        · exact he hxy
        · have hle := (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 x hxs
          exact he (Nat.le_antisymm hle hy)

/-- Descending sort with duplicates removed in one linear pass after merging. -/
def sortedUnique (xs : List ℕ) : List ℕ :=
  adjacentUnique (sortDescending xs.length xs)

@[simp] theorem mem_sortedUnique {d : ℕ} (xs : List ℕ) :
    d ∈ sortedUnique xs ↔ d ∈ xs := by simp [sortedUnique, mem_sortDescending]

theorem nodup_sortedUnique (xs : List ℕ) : (sortedUnique xs).Nodup :=
  nodup_adjacentUnique _ (pairwise_sortDescending le_rfl)

/-- Generate proper divisors from the given exponents using kernel-reducible list operations. -/
def weightsOf (factors : List (ℕ × ℕ)) : List ℕ :=
  sortedUnique ((divisorList factors).filter (· != factorValue factors))

theorem weightsOf_nodup (factors : List (ℕ × ℕ)) : (weightsOf factors).Nodup :=
  nodup_sortedUnique _

theorem weightsOf_correct {factors : List (ℕ × ℕ)}
    (prime : ∀ f ∈ factors, f.1.Prime) :
    (weightsOf factors).toFinset = (factorValue factors).properDivisors := by
  have he : (factorDivisors factors).erase (factorValue factors) =
      (factorValue factors).properDivisors := by
    rw [factorDivisors_correct prime, ← Nat.insert_self_properDivisors (factorValue_ne_zero prime),
      Finset.erase_insert Nat.self_notMem_properDivisors]
  rw [← he]
  ext d
  simp only [weightsOf, List.mem_toFinset, mem_sortedUnique,
    List.mem_filter, bne_iff_ne, mem_divisorList, Finset.mem_erase, and_comm]

theorem reach_toFinset {weights : List ℕ} {value : ℕ} (hw : weights.Nodup)
    (h : Reach weights value) :
    ∃ s ⊆ weights.toFinset, ∑ d ∈ s, d = value := by
  obtain ⟨selected, hsub, hsum⟩ := h
  refine ⟨selected.toFinset, ?_, ?_⟩
  · intro d hd
    exact List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hd))
  · change ∑ d ∈ selected.toFinset, id d = value
    rw [List.sum_toFinset _ (hsub.nodup hw), List.map_id]
    exact hsum

theorem weightsOf_sum {factors : List (ℕ × ℕ)}
    (prime : ∀ f ∈ factors, f.1.Prime) :
    (weightsOf factors).sum = ∑ d ∈ (factorValue factors).properDivisors, d := by
  rw [← weightsOf_correct prime]
  change _ = ∑ d ∈ (weightsOf factors).toFinset, id d
  rw [List.sum_toFinset _ (weightsOf_nodup factors), List.map_id]

theorem reach_weightsOf {factors : List (ℕ × ℕ)} {n : ℕ}
    (prime : ∀ f ∈ factors, f.1.Prime) (h : Reach (weightsOf factors) n) :
    ∃ s ⊆ (factorValue factors).properDivisors, (∑ d ∈ s, (d : ℤ)) = n := by
  obtain ⟨s, hs, hn⟩ := reach_toFinset (weightsOf_nodup factors) h
  exact ⟨s, by simpa only [weightsOf_correct prime] using hs, by
    rw [← Nat.cast_sum, hn]⟩

def weightsUpTo (factors : List (ℕ × ℕ)) (limit : ℕ) : List ℕ :=
  sortedUnique (divisorsUpTo factors limit)

theorem reach_weightsUpTo {factors : List (ℕ × ℕ)} {limit n : ℕ}
    (prime : ∀ f ∈ factors, f.1.Prime) (h : Reach (weightsUpTo factors limit) n) :
    ∃ s ⊆ (factorValue factors).divisors, ∑ d ∈ s, d = n := by
  have hnd : (weightsUpTo factors limit).Nodup :=
    nodup_sortedUnique _
  obtain ⟨s, hs, hn⟩ := reach_toFinset hnd h
  refine ⟨s, ?_, hn⟩
  intro d hd
  have hw := List.mem_toFinset.mp (hs hd)
  simp only [weightsUpTo, mem_sortedUnique] at hw
  have hm := ((mem_divisorsUpTo (fun f hf ↦ (prime f hf).pos)).mp hw).1
  rwa [← factorDivisors_correct prime, ← mem_divisorList]

theorem contains_properDivisors_sound {factors : List (ℕ × ℕ)} {e : ℕ}
    (prime : ∀ f ∈ factors, f.1.Prime)
    (h : contains (attainable ((weightsOf factors).filter (· ≤ e))) e e = true) :
    ∃ s ⊆ (factorValue factors).properDivisors.filter (· ≤ e), ∑ d ∈ s, d = e := by
  have sub : ((weightsOf factors).filter (· ≤ e)).Sublist (weightsOf factors) :=
    List.filter_sublist
  obtain ⟨s, hs, hsum⟩ := reach_toFinset (sub.nodup (weightsOf_nodup factors))
    (contains_sound (attainable_covered _) h e le_rfl le_rfl)
  refine ⟨s, ?_, hsum⟩
  intro d hd
  obtain ⟨hm, hle⟩ := List.mem_filter.mp (List.mem_toFinset.mp (hs hd))
  exact Finset.mem_filter.mpr ⟨by rwa [← weightsOf_correct prime, List.mem_toFinset],
    of_decide_eq_true hle⟩

def seed (factors : List (ℕ × ℕ)) : Option (ℕ × ℕ) := do
  let weights := weightsOf factors
  let (L, g) ← certificateMargins weights
  if checkCert weights L g then some (L, g) else none

theorem seed_sound {factors : List (ℕ × ℕ)} {L g : ℕ} (h : seed factors = some (L, g)) :
    Checked (weightsOf factors) L g := by
  unfold seed at h
  cases hmargin : certificateMargins (weightsOf factors) with
  | none => simp [hmargin] at h
  | some pair =>
      rcases pair with ⟨a, b⟩
      by_cases hc : checkCert (weightsOf factors) a b
      · simp [hmargin, hc] at h
        exact h.1 ▸ h.2 ▸ checkCert_sound hc
      · simp [hmargin, hc] at h

end OMA.Codex470Interval


namespace OMA.Codex470Interval

theorem checked_lift {factors : List (ℕ × ℕ)} {L g : ℕ}
    (prime : ∀ f ∈ factors, f.1.Prime) (h : Checked (weightsOf factors) L g) :
    C2Lift.Cert (factorValue factors) L g := by
  have total : (↑(weightsOf factors).sum : ℤ) = C2Lift.PS (factorValue factors) := by
    rw [weightsOf_sum prime, Nat.cast_sum]
    rfl
  have hm : L ≤ (weightsOf factors).sum := by
    calc
      L ≤ 2 * L + 8 * g + 8 := by omega
      _ ≤ (2 * g + 1) * (2 * L + 8 * g + 8) := by
        simp
      _ ≤ _ := h.size
  refine ⟨by exact_mod_cast h.hL, by exact_mod_cast h.hg, ?_, ?_, ?_⟩
  · rw [← total]
    exact_mod_cast h.size
  · intro y hlo hhi
    have hnonneg : 0 ≤ y := by have := h.hL; omega
    have hy : (↑y.toNat : ℤ) = y := Int.toNat_of_nonneg hnonneg
    have hnlo : L ≤ y.toNat := by omega
    have hnhi : y.toNat ≤ (weightsOf factors).sum - L := by omega
    rw [← hy]
    exact reach_weightsOf prime (h.central _ hnlo hnhi)
  · intro k hlo hhi
    have hk : (↑k.toNat : ℤ) = k := Int.toNat_of_nonneg hlo
    have hb : k.toNat < (weightsOf factors).sum := by omega
    obtain ⟨i, hi, hi_le, hi_lt⟩ := h.gap _ hb
    exact ⟨i, reach_weightsOf prime hi, by omega, by omega⟩

theorem seed_lift {factors : List (ℕ × ℕ)} {L g : ℕ}
    (prime : ∀ f ∈ factors, f.1.Prime) (h : seed factors = some (L, g)) :
    C2Lift.Cert (factorValue factors) L g :=
  checked_lift prime (seed_sound h)

end OMA.Codex470Interval


namespace OMA.Codex470Interval

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: rest =>
      let mask := subsetMask rest
      mask ||| (mask <<< d)

theorem reach_of_testBit {weights : List ℕ} {n : ℕ}
    (h : (subsetMask weights).testBit n = true) : Reach weights n := by
  induction weights generalizing n with
  | nil =>
      have hn : n = 0 := by simpa [subsetMask, Nat.testBit_one_eq_true_iff_self_eq_zero] using h
      exact ⟨[], .slnil, by simp [hn]⟩
  | cons d rest ih =>
      simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨hd, hn⟩
      · obtain ⟨xs, hs, hx⟩ := ih h
        exact ⟨xs, hs.cons d, hx⟩
      · obtain ⟨xs, hs, hx⟩ := ih hn
        exact ⟨d :: xs, hs.cons_cons d, by simp only [List.sum_cons, hx]; omega⟩

-- The bit range check follows the interval checker in codex-terra's Eleven-v3.lean.
def checkBitsRange (bits lo hi : ℕ) : Bool :=
  let width := hi - lo + 1
  let mask := (1 <<< width) - 1
  ((bits >>> lo) &&& mask) == mask

theorem testBit_of_checkBitsRange {bits lo hi n : ℕ}
    (h : checkBitsRange bits lo hi = true) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    bits.testBit n = true := by
  simp only [checkBitsRange, beq_iff_eq] at h
  have hb := congrArg (fun k ↦ k.testBit (n - lo)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at hb
  have hlt : n - lo < hi - lo + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at hb
  rwa [show lo + (n - lo) = n by omega] at hb

def smear (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | g + 1 => smear bits g ||| (bits <<< g)

theorem testBit_of_smear {bits n g : ℕ} (h : (smear bits g).testBit n = true) :
    ∃ i, i ≤ n ∧ i < g ∧ bits.testBit (n - i) = true := by
  induction g with
  | zero => simp [smear] at h
  | succ g ih =>
      simp only [smear, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨hle, hbit⟩
      · obtain ⟨i, hle, hlt, hbit⟩ := ih h
        exact ⟨i, hle, hlt.trans (Nat.lt_succ_self _), hbit⟩
      · exact ⟨g, hle, Nat.lt_succ_self _, hbit⟩

structure Coverage (weights : List ℕ) (L g : ℕ) : Prop where
  central : ∀ n, L ≤ n → n ≤ weights.sum - L → Reach weights n
  gap : ∀ k, k < weights.sum → ∃ j, Reach weights j ∧ j ≤ k ∧ k < j + g

theorem coverage_cons {weights : List ℕ} {d L g : ℕ} (hL : 1 ≤ L)
    (width : 2 * L + d ≤ weights.sum + 1) (cov : Coverage weights L g) :
    Coverage (d :: weights) L g := by
  have shiftReach {n : ℕ} (h : Reach weights n) : Reach (d :: weights) (d + n) := by
    obtain ⟨xs, hs, hx⟩ := h
    exact ⟨d :: xs, hs.cons_cons d, by simp [hx]⟩
  have oldReach {n : ℕ} (h : Reach weights n) : Reach (d :: weights) n := by
    obtain ⟨xs, hs, hx⟩ := h
    exact ⟨xs, hs.cons d, hx⟩
  constructor
  · intro n hnlo hnhi
    simp only [List.sum_cons] at hnhi
    by_cases old : n ≤ weights.sum - L
    · exact oldReach (cov.central n hnlo old)
    · have hx := shiftReach (cov.central (n - d) (by omega) (by omega))
      rwa [show d + (n - d) = n by omega] at hx
  · intro k hk
    simp only [List.sum_cons] at hk
    by_cases old : k < weights.sum
    · obtain ⟨j, hj, hlo, hhi⟩ := cov.gap k old
      exact ⟨j, oldReach hj, hlo, hhi⟩
    · obtain ⟨j, hj, hlo, hhi⟩ := cov.gap (k - d) (by omega)
      exact ⟨d + j, shiftReach hj, by omega, by omega⟩

def greedy (L S : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest => decide (2 * L + d ≤ S + 1) && greedy L (d + S) rest

theorem greedy_sound {weights rest : List ℕ} {L g : ℕ} (hL : 1 ≤ L)
    (cov : Coverage weights L g) (h : greedy L weights.sum rest = true) :
    Coverage (rest.reverse ++ weights) L g := by
  induction rest generalizing weights with
  | nil => exact cov
  | cons d rest ih =>
      simp only [greedy, Bool.and_eq_true, decide_eq_true_eq] at h
      have hg := ih (coverage_cons hL h.1 cov) h.2
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hg

def checkFast (weights : List ℕ) (L g seedLength : ℕ) : Bool :=
  let ascending := weights.reverse
  let seed := (ascending.take seedLength).reverse
  let rest := ascending.drop seedLength
  let bits := subsetMask seed
  decide (1 ≤ L ∧ 1 ≤ g ∧ 2 * L ≤ seed.sum ∧ seed.sum ≤ 65536 ∧
    (2 * g + 1) * (2 * L + 8 * g + 8) ≤ weights.sum) &&
    checkBitsRange bits L (seed.sum - L) &&
    checkBitsRange (smear bits g) 0 (seed.sum - 1) && greedy L seed.sum rest

theorem checkFast_sound {weights : List ℕ} {L g seedLength : ℕ}
    (h : checkFast weights L g seedLength = true) : Checked weights L g := by
  simp only [checkFast, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hL, hg, _, _, hsize⟩, hmiddle⟩, hgap⟩, hgreedy⟩
  set seed := (weights.reverse.take seedLength).reverse with hseed
  set rest := weights.reverse.drop seedLength with hrest
  have base : Coverage seed L g := by
    constructor
    · intro n hn hn'
      exact reach_of_testBit (testBit_of_checkBitsRange hmiddle hn hn')
    · intro k hk
      have hb := testBit_of_checkBitsRange hgap (Nat.zero_le k) (show k ≤ seed.sum - 1 by omega)
      obtain ⟨i, hi, hi', hbit⟩ := testBit_of_smear hb
      exact ⟨k - i, reach_of_testBit hbit, by omega, by omega⟩
  have cover := greedy_sound hL base hgreedy
  have hsum : rest.reverse ++ seed = weights := by
    rw [hseed, hrest, ← List.reverse_append, List.take_append_drop, List.reverse_reverse]
  rw [hsum] at cover
  exact ⟨hL, hg, hsize, cover.central, cover.gap⟩

end OMA.Codex470Interval


namespace OMA.Codex470Repeated

open Codex470Interval (attainable contains factorValue weightsOf weightsUpTo)

structure Power where
  prime : ℕ
  exponent : ℕ
  value : ℕ
  sigma : ℕ
  deriving Repr, Inhabited, DecidableEq

def Power.first (p : ℕ) : Power := ⟨p, 1, p, p + 1⟩

def Power.raise (f : Power) : Power :=
  let value := f.value * f.prime
  ⟨f.prime, f.exponent + 1, value, f.sigma + value⟩

def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geometric p e + p ^ (e + 1)

def Power.ofExponent (p e : ℕ) : Power := ⟨p, e, p ^ e, geometric p e⟩

theorem Power.first_eq (p : ℕ) : Power.first p = Power.ofExponent p 1 := by
  simp [Power.first, Power.ofExponent, geometric, Nat.add_comm]

theorem Power.raise_eq (p e : ℕ) : (Power.ofExponent p e).raise = Power.ofExponent p (e + 1) := by
  rfl

structure Core where
  value : ℕ
  sigma : ℕ
  powers : List Power
  deriving Repr, DecidableEq

def Core.start : Core := ⟨3, 4, [Power.first 3]⟩
def Core.largest (a : Core) : ℕ := a.powers.head!.prime
def Core.factors (a : Core) : List (ℕ × ℕ) := a.powers.map fun f ↦ (f.prime, f.exponent)
def Core.properSum (a : Core) : ℕ := a.sigma - a.value
def Core.deficit (a : Core) : ℕ := 2 * a.value - a.sigma

def Core.extend (a : Core) (p : ℕ) : Core :=
  ⟨a.value * p, a.sigma * (p + 1), Power.first p :: a.powers⟩

def Core.raise (a : Core) : Core :=
  match a.powers with
  | [] => a
  | f :: rest => ⟨a.value * f.prime, a.sigma / f.sigma * f.raise.sigma, f.raise :: rest⟩

structure Power.Valid (f : Power) : Prop where
  prime : f.prime.Prime
  odd : Odd f.prime
  positiveExponent : 0 < f.exponent
  value_eq : f.value = f.prime ^ f.exponent
  sigma_eq : f.sigma = geometric f.prime f.exponent

theorem Power.valid_first {p : ℕ} (hp : p.Prime) (hood : Odd p) : (Power.first p).Valid := by
  exact ⟨hp, hood, Nat.one_pos, by simp [Power.first], by simp [Power.first, geometric, Nat.add_comm]⟩

theorem Power.Valid.raise {f : Power} (h : f.Valid) : f.raise.Valid := by
  exact ⟨h.prime, h.odd, Nat.succ_pos _, by simp [Power.raise, h.value_eq, pow_succ],
    by simp [Power.raise, geometric, h.sigma_eq, h.value_eq, pow_succ]⟩

theorem geometric_pos (p e : ℕ) : 0 < geometric p e := by
  induction e with
  | zero => exact Nat.one_pos
  | succ e ih => simp only [geometric]; omega

theorem Power.Valid.sigma_pos {f : Power} (h : f.Valid) : 0 < f.sigma :=
  h.sigma_eq ▸ geometric_pos f.prime f.exponent

structure Core.Valid (a : Core) : Prop where
  nonempty : a.powers ≠ []
  ordered : (a.powers.map Power.prime).Pairwise (· > ·)
  validPowers : ∀ f ∈ a.powers, f.Valid
  value_eq : a.value = (a.powers.map Power.value).prod
  sigma_eq : a.sigma = (a.powers.map Power.sigma).prod

theorem Core.start_valid : Core.start.Valid := by
  refine ⟨by decide, by simp [Core.start], ?_, by decide, by decide⟩
  intro f hf
  simp [Core.start] at hf
  subst f
  exact Power.valid_first (by decide) (by decide)

theorem Core.Valid.extend {a : Core} (h : a.Valid) {p : ℕ}
    (hp : p.Prime) (hood : Odd p) (hgt : ∀ f ∈ a.powers, f.prime < p) : (a.extend p).Valid := by
  refine ⟨by simp [Core.extend], ?_, ?_, ?_, ?_⟩
  · simp only [Core.extend, List.map_cons, List.pairwise_cons]
    exact ⟨fun q hq ↦ by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      exact hgt f hf, h.ordered⟩
  · intro f hf
    simp only [Core.extend, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact Power.valid_first hp hood
    · exact h.validPowers f hf
  · simp [Core.extend, Power.first, h.value_eq, Nat.mul_comm]
  · simp [Core.extend, Power.first, h.sigma_eq, Nat.mul_comm]

theorem Core.Valid.raise {a : Core} (h : a.Valid) : a.raise.Valid := by
  rcases h with ⟨hn, ho, hvalid, hv, hs⟩
  cases hf : a.powers with
  | nil => exact (hn hf).elim
  | cons f rest =>
      have hF : f.Valid := hvalid f (by simp [hf])
      rw [hf] at ho hv hs
      simp only [Core.raise, hf]
      refine ⟨by simp, ho, ?_, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hF.raise
        · exact hvalid t (by simp [hf, ht])
      · simp only [hv, List.map_cons, List.prod_cons, Power.raise]
        ring
      · simp only [hs, List.map_cons, List.prod_cons, Nat.mul_div_cancel_left _ hF.sigma_pos]
        ring

theorem Core.Valid.factorValue_eq {a : Core} (h : a.Valid) : a.value = factorValue a.factors := by
  rw [h.value_eq, Core.factors]
  have aux : ∀ fs : List Power, (∀ f ∈ fs, f.Valid) →
      (fs.map Power.value).prod = factorValue (fs.map fun f ↦ (f.prime, f.exponent)) := by
    intro fs hp
    induction fs with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.map_cons, List.prod_cons, factorValue]
        rw [(hp f (by simp)).value_eq, ih (fun t ht ↦ hp t (by simp [ht]))]
  exact aux _ h.validPowers

theorem Core.Valid.factorPrimes {a : Core} (h : a.Valid) : ∀ f ∈ a.factors, f.1.Prime := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  exact (h.validPowers p hp).prime

open ArithmeticFunction in
theorem geometric_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : geometric p e = sigma 1 (p ^ e) := by
  simp only [sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
      rw [geometric, ih]
      exact (Finset.sum_range_succ (fun k : ℕ ↦ p ^ k) (e + 1)).symm

open ArithmeticFunction in
theorem powerProducts {fs : List Power} (ordered : (fs.map Power.prime).Pairwise (· > ·))
    (valid : ∀ f ∈ fs, f.Valid) :
    let n := (fs.map Power.value).prod
    0 < n ∧ n.primeFactors = (fs.map Power.prime).toFinset ∧ sigma 1 n = (fs.map Power.sigma).prod := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
      have hf := valid f (by simp)
      have hrest := ih (List.pairwise_cons.mp ordered).2 (fun t ht ↦ valid t (by simp [ht]))
      let n := (rest.map Power.value).prod
      have htail : f.prime ∉ n.primeFactors := by
        rw [hrest.2.1]
        intro hm
        have hfgt := (List.pairwise_cons.mp ordered).1 _ (List.mem_toFinset.mp hm)
        omega
      have hcop : f.value.Coprime n := by
        rw [hf.value_eq]
        apply Nat.Coprime.pow_left
        apply hf.prime.coprime_iff_not_dvd.mpr
        intro hd
        exact htail (Nat.mem_primeFactors.mpr ⟨hf.prime, hd, hrest.1.ne'⟩)
      have hpos : 0 < f.value := by rw [hf.value_eq]; exact pow_pos hf.prime.pos _
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons]
      change 0 < f.value * n ∧ (f.value * n).primeFactors = _ ∧ _
      refine ⟨Nat.mul_pos hpos hrest.1, ?_, ?_⟩
      · rw [Nat.primeFactors_mul hpos.ne' hrest.1.ne', hrest.2.1, hf.value_eq,
          Nat.primeFactors_prime_pow hf.positiveExponent.ne' hf.prime, Finset.singleton_union]
      · rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hrest.2.2, hf.sigma_eq,
          hf.value_eq, geometric_eq_sigma hf.prime]

theorem Core.Valid.value_pos {a : Core} (h : a.Valid) : 0 < a.value := by
  rw [h.value_eq]
  exact (powerProducts h.ordered h.validPowers).1

open ArithmeticFunction in
theorem Core.Valid.sigma_actual {a : Core} (h : a.Valid) : a.sigma = ArithmeticFunction.sigma 1 a.value := by
  rw [h.value_eq, h.sigma_eq]
  exact (powerProducts h.ordered h.validPowers).2.2.symm

theorem Core.Valid.support {a : Core} (h : a.Valid) : a.value.primeFactors.card = a.powers.length := by
  rw [h.value_eq, (powerProducts h.ordered h.validPowers).2.1, List.toFinset_card_of_nodup]
  · exact List.length_map _
  · exact h.ordered.imp fun hlt ↦ ne_of_gt hlt

theorem Core.Valid.primeFactors {a : Core} (h : a.Valid) :
    a.value.primeFactors = (a.powers.map Power.prime).toFinset := by
  rw [h.value_eq]
  exact (powerProducts h.ordered h.validPowers).2.1

theorem Core.Valid.le_largest {a : Core} (h : a.Valid) {f : Power} (hf : f ∈ a.powers) :
    f.prime ≤ a.largest := by
  cases he : a.powers with
  | nil => exact (h.nonempty he).elim
  | cons t rest =>
      rw [he] at hf
      have ho := h.ordered
      simp only [he, List.map_cons, List.pairwise_cons] at ho
      simp only [Core.largest, he, List.head!_cons]
      rcases List.mem_cons.mp hf with rfl | hf
      · exact le_rfl
      · exact (ho.1 _ (List.mem_map.mpr ⟨f, hf, rfl⟩)).le

theorem Core.Valid.coprime_larger {a : Core} (h : a.Valid) {p : ℕ}
    (hp : p.Prime) (hlt : a.largest < p) : a.value.Coprime p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  have hm : p ∈ a.value.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, h.value_pos.ne'⟩
  rw [h.primeFactors] at hm
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  exact (not_lt_of_ge (h.le_largest hf)) hlt

theorem Core.Valid.properSum_eq {a : Core} (h : a.Valid) : (a.properSum : ℤ) = C2Lift.PS a.value := by
  have hσ : a.value ≤ a.sigma := by
    rw [h.sigma_actual, ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ ↦ d) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors_self a.value h.value_pos.ne')
  unfold Core.properSum
  rw [Nat.cast_sub hσ, h.sigma_actual, C2Lift.ps_eq]

structure Margins where
  margin : ℕ
  gap : ℕ
  deriving Repr, DecidableEq

abbrev SeedData := Core → Option Margins

def Margins.Stable (c : Margins) (a : Core) : Prop :=
  ∀ e : ℕ, C2Lift.Cert (a.value * a.largest ^ e) c.margin c.gap

theorem Margins.Stable.cert {a : Core} {c : Margins} (h : c.Stable a) :
    C2Lift.Cert a.value c.margin c.gap := by simpa using h 0

theorem Margins.Stable.raise {a : Core} {c : Margins} (valid : a.Valid) (h : c.Stable a) :
    c.Stable a.raise := by
  intro e
  cases he : a.powers with
  | nil => exact (valid.nonempty he).elim
  | cons f rest =>
      have hc := h (e + 1)
      simp only [Core.raise, Core.largest, he, List.head!_cons, Power.raise, pow_succ] at hc ⊢
      rwa [mul_assoc, mul_comm f.prime] 

def trial (n d : ℕ) : ℕ → Bool
  | 0 => n.minFac == n
  | fuel + 1 =>
      if n < d * d then true
      else if n % d = 0 then false
      else trial n (d + 2) fuel

theorem minFac_odd {n : ℕ} (hn : 3 ≤ n) (hood : n % 2 = 1) : n.minFac % 2 = 1 := by
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hn2 : ¬2 ∣ n := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  exact Nat.odd_iff.mp (hm.odd_of_ne_two (fun h ↦ hn2 (h ▸ Nat.minFac_dvd n)))

theorem trial_eq_prime {n d : ℕ} (hn : 3 ≤ n) (hood : n % 2 = 1) (hd : 3 ≤ d)
    (hodd : d % 2 = 1) (hle : d ≤ n.minFac) (fuel : ℕ) : trial n d fuel = true ↔ n.Prime := by
  induction fuel generalizing d with
  | zero => simp [trial, Nat.prime_def_minFac, show 2 ≤ n by omega]
  | succ fuel ih =>
      by_cases ht : n < d * d
      · have hp : n.Prime := by
          by_contra hp
          have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hp
          have h := Nat.pow_le_pow_left hle 2
          rw [pow_two, pow_two] at h
          rw [pow_two] at hsq
          omega
        simp [trial, ht, hp]
      · by_cases hm : n % d = 0
        · have hp : ¬n.Prime := by
            intro hp
            rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with he | he
            · omega
            · have hn' : n * 1 < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
              rw [Nat.mul_one] at hn'
              exact ht (he ▸ hn')
          simp [trial, ht, hm, hp]
        · have hne : d ≠ n.minFac := by
            intro he
            exact hm (Nat.mod_eq_zero_of_dvd (he ▸ Nat.minFac_dvd n))
          have hodd' := minFac_odd hn hood
          simpa only [trial, if_neg ht, if_neg hm] using
            ih (by omega) (by omega) (by omega : d + 2 ≤ n.minFac)

def trialPrime (p : ℕ) : Bool :=
  if p = 2 then true else if p < 3 ∨ p % 2 = 0 then false else trial p 3 8192

theorem trialPrime_eq_true {p : ℕ} : trialPrime p = true ↔ p.Prime := by
  by_cases h2 : p = 2
  · subst p
    simp [trialPrime, Nat.prime_two]
  by_cases hd : p < 3 ∨ p % 2 = 0
  · have hn : ¬p.Prime := by
      intro hp
      have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
      have := hp.two_le
      omega
    simp [trialPrime, h2, hd, hn]
  · have hp3 : 3 ≤ p := by omega
    have hodd : p % 2 = 1 := by omega
    have hpmin := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
    have hm := minFac_odd hp3 hodd
    simpa only [trialPrime, if_neg h2, if_neg hd] using
      trial_eq_prime hp3 hodd (by decide : 3 ≤ 3) (by decide : 3 % 2 = 1) (by omega : 3 ≤ p.minFac) 8192

private def primeBlock : ℕ → ℕ
  | 0 => 0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
  | 1 => 0x8028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a008280
  | 2 => 0x820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020
  | 3 => 0x28008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a2800002022020800882002880000020002802000020880
  | 4 => 0x820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a200082280008008
  | 5 => 0x8028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000
  | 6 => 0x808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a0000020080080
  | 7 => 0x800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a000280200280200080000002088202008288002080200
  | 8 => 0x208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000
  | 9 => 0x8008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a2000020002800820
  | 10 => 0x220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a002000288082088
  | 11 => 0x220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200
  | 12 => 0x20020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a2000000880020800002002
  | 13 => 0x8a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a088002
  | 14 => 0x8020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820
  | 15 => 0x20020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a0020080802000800080022000020820080880080020020080822002
  | 16 => 0x20228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a000280080088000000208202080002008000002082200000288002082208000000
  | 17 => 0x800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00
  | 18 => 0x820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a2000802002000022080882
  | 19 => 0xa00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a082
  | 20 => 0x8828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008
  | 21 => 0x8020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a2000
  | 22 => 0x200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a008
  | 23 => 0x800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20
  | 24 => 0x208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a0080002002000080882000020020082002000880020002000002002080820800800000080800800020000
  | 25 => 0x208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a
  | 26 => 0x8000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208
  | 27 => 0x20a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a0002000020
  | 28 => 0x800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a202000000080002002000208200202000008088080008200002208002200008008280000208008082008000
  | 29 => 0x208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000
  | 30 => 0x20028a00000800800008820208000800008200008020800008a00800228000020220200000000000000000228808000020000220828008000000208808228020808800000220a20000828808000a00000008028020800800820008200000008208000020220800008000200200a0082802802002020800002020082000000080
  | 31 => 0x20000000a20800208000000020800200200a08000808220a00000228000008820800800800000a00208028020000220a08820020008a00208a00000000220800220000200800a08020008000a00000a00008020820208a08000028000208008020200820000000000008000808020008028000000200008200000a000080
  | _ => 0

private def validPrimeBlock (b : ℕ) : Bool :=
  (List.range 1024).all fun k ↦
    (primeBlock b).testBit k == trialPrime (1024 * b + k)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem validPrimeBlock_of_lt {b : ℕ} (hb : b < 32) :
    validPrimeBlock b = true := by
  interval_cases b <;> decide +kernel

def prime (p : ℕ) : Bool :=
  if p < 32768 then (primeBlock (p / 1024)).testBit (p % 1024) else trialPrime p

theorem prime_eq_true {p : ℕ} : prime p = true ↔ p.Prime := by
  by_cases hp : p < 32768
  · have hb : p / 1024 < 32 := by omega
    have hm : p % 1024 ∈ List.range 1024 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hcheck := List.all_eq_true.mp (validPrimeBlock_of_lt hb) _ hm
    have hnorm : 1024 * (p / 1024) + p % 1024 = p := by omega
    have hresult : (primeBlock (p / 1024)).testBit (p % 1024) = trialPrime p := by
      simpa only [beq_iff_eq, hnorm, validPrimeBlock] using hcheck
    rw [prime, if_pos hp, hresult, trialPrime_eq_true]
  · rw [prime, if_neg hp, trialPrime_eq_true]

def nextOddPrime (candidate : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 => if prime candidate then some candidate else nextOddPrime (candidate + 2) fuel

def nextPrime (p : ℕ) : Option ℕ := nextOddPrime (p + 2) 4096

theorem nextOddPrime_bounds {lo fuel p : ℕ} (h : nextOddPrime lo fuel = some p) :
    p.Prime ∧ lo ≤ p ∧ p % 2 = lo % 2 ∧
      ∀ q, q.Prime → lo ≤ q → q % 2 = lo % 2 → p ≤ q := by
  induction fuel generalizing lo with
  | zero => simp [nextOddPrime] at h
  | succ fuel ih =>
      by_cases hl : prime lo = true
      · simp [nextOddPrime, hl] at h
        subst p
        exact ⟨prime_eq_true.mp hl, le_rfl, rfl, fun _ _ hq _ ↦ hq⟩
      · simp [nextOddPrime, hl] at h
        obtain ⟨hp, hle, hmod, hmin⟩ := ih h
        refine ⟨hp, by omega, by omega, ?_⟩
        intro q hq hlo hqmod
        have hne : q ≠ lo := by
          intro he
          subst q
          exact hl (prime_eq_true.mpr hq)
        exact hmin q hq (by omega) (by omega)

theorem nextPrime_bounds {p q : ℕ} (h : nextPrime p = some q) :
    q.Prime ∧ p + 2 ≤ q ∧ q % 2 = p % 2 ∧
      ∀ r, r.Prime → p + 2 ≤ r → r % 2 = p % 2 → q ≤ r := by
  obtain ⟨hq, hlo, hmod, hmin⟩ := nextOddPrime_bounds h
  refine ⟨hq, hlo, by omega, ?_⟩
  exact fun r hr hrl hm ↦ hmin r hr hrl (by omega)

/-- The longest feasible initial sequence of consecutive odd primes, reserving the last twice. -/
def floorPrimes (budget p : ℕ) : ℕ → Option (List ℕ)
  | 0 => none
  | fuel + 1 =>
      if p ^ 2 > budget then some []
      else match nextPrime p with
        | none => none
        | some q => (floorPrimes (budget / p) q fuel).map (p :: ·)

def sizeFloor (xs : List ℕ) : ℕ := xs.prod * xs.getLastD 1

theorem sizeFloor_cons {x y : ℕ} {xs : List ℕ} :
    sizeFloor (x :: y :: xs) = x * sizeFloor (y :: xs) := by
  simp [sizeFloor, Nat.mul_assoc]

theorem first_sq_le_sizeFloor {x : ℕ} {xs : List ℕ}
    (hpair : (x :: xs).Pairwise (· < ·)) (hx : 0 < x) : x ^ 2 ≤ sizeFloor (x :: xs) := by
  cases xs with
  | nil => simp [sizeFloor, pow_two]
  | cons y ys =>
      have hxprod : 1 ≤ (y :: ys).prod := by
        apply Nat.one_le_of_lt (List.prod_pos _)
        intro r hr
        have := (List.pairwise_cons.mp hpair).1 r hr
        omega
      have hlast : x ≤ (y :: ys).getLastD 1 := by
        have hm : (y :: ys).getLastD 1 ∈ y :: ys := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
          simp
        exact ((List.pairwise_cons.mp hpair).1 _ hm).le
      rw [pow_two, sizeFloor_cons]
      apply Nat.mul_le_mul_left _
      exact hlast.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- Inclusion of the lower prime sequence for an actual sorted support. -/
theorem floorPrimes_align {fuel budget p : ℕ} {actual lows : List ℕ}
    (hp : 2 ≤ p) (hpair : actual.Pairwise (· < ·))
    (hactual : ∀ q ∈ actual, q.Prime ∧ p ≤ q ∧ q % 2 = p % 2)
    (hsize : sizeFloor actual ≤ budget) (h : floorPrimes budget p fuel = some lows) :
    ∃ front rest, lows = front ++ rest ∧ List.Forall₂ (· ≤ ·) front actual := by
  induction fuel generalizing budget p actual lows with
  | zero => simp [floorPrimes] at h
  | succ fuel ih =>
      cases actual with
      | nil => exact ⟨[], lows, rfl, .nil⟩
      | cons x xs =>
          have hpx := (hactual x (by simp)).2.1
          have hpfit : p ^ 2 ≤ budget :=
            (Nat.pow_le_pow_left hpx 2).trans ((first_sq_le_sizeFloor hpair (by omega)).trans hsize)
          rw [floorPrimes, if_neg (not_lt_of_ge hpfit)] at h
          cases hnext : nextPrime p with
          | none => simp [hnext] at h
          | some q =>
              have hq := nextPrime_bounds hnext
              simp only [hnext] at h
              cases hrec : floorPrimes (budget / p) q fuel with
              | none => simp [hrec] at h
              | some more =>
                  simp only [hrec, Option.map_some, Option.some.injEq] at h
                  subst lows
                  cases xs with
                  | nil => exact ⟨[p], more, rfl, .cons hpx .nil⟩
                  | cons y ys =>
                      have hordered := List.pairwise_cons.mp hpair
                      have htail : ∀ r ∈ y :: ys, r.Prime ∧ q ≤ r ∧ r % 2 = q % 2 := by
                        intro r hr
                        have h := hactual r (by simp [hr])
                        have hlt := hordered.1 r hr
                        have hx := (hactual x (by simp)).2.2
                        exact ⟨h.1, hq.2.2.2 r h.1 (by omega) h.2.2, h.2.2.trans hq.2.2.1.symm⟩
                      have hfit : sizeFloor (y :: ys) ≤ budget / p := by
                        apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
                        rw [sizeFloor_cons] at hsize
                        rw [mul_comm]
                        exact (Nat.mul_le_mul_right _ hpx).trans hsize
                      obtain ⟨front, rest, he, hall⟩ :=
                        ih hq.1.two_le hordered.2 htail hfit hrec
                      exact ⟨p :: front, rest, by simp only [he, List.cons_append], .cons hpx hall⟩

def mayBeAbundant (budget sigma value p support : ℕ) : Option Bool := do
  let lows ← floorPrimes budget p 46
  return decide (6 ≤ support + lows.length ∧ 2 * value * (lows.map (· - 1)).prod < sigma * lows.prod)

theorem floorPrimes_two_le {budget p fuel : ℕ} {lows : List ℕ}
    (hp : 2 ≤ p) (h : floorPrimes budget p fuel = some lows) : ∀ q ∈ lows, 2 ≤ q := by
  induction fuel generalizing budget p lows with
  | zero => simp [floorPrimes] at h
  | succ fuel ih =>
      rw [floorPrimes] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst lows
        intro q hq
        cases hq
      · cases hn : nextPrime p with
        | none => simp [hn] at h
        | some q =>
            simp only [hn] at h
            cases hr : floorPrimes (budget / p) q fuel with
            | none => simp [hr] at h
            | some rest =>
                simp only [hr, Option.map_some, Option.some.injEq] at h
                subst lows
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hp
                · exact ih (nextPrime_bounds hn).1.two_le hr x hx

private theorem pred_prod_pos {xs : List ℕ} (h : ∀ x ∈ xs, 2 ≤ x) :
    0 < (xs.map (· - 1)).prod := by
  apply List.prod_pos
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have := h x hx
  omega

private theorem pred_prod_le (xs : List ℕ) : (xs.map (· - 1)).prod ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

-- This product comparison is from codex-terra's Eleven-v3.lean.
private theorem cross_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs)
    (hb : ∀ b ∈ bs, 2 ≤ b) :
    qs.prod * (bs.map (· - 1)).prod ≤ bs.prod * (qs.map (· - 1)).prod := by
  induction h with
  | nil => simp
  | @cons b q bs qs hbq _ ih =>
      simp only [List.prod_cons, List.map_cons]
      have hb2 : 2 ≤ b := hb b (by simp)
      have hstep : q * (b - 1) ≤ b * (q - 1) := by
        zify [show 1 ≤ b by omega, show 1 ≤ q by omega]
        nlinarith
      have hih := ih (fun x hx => hb x (by simp [hx]))
      calc
        _ = (q * (b - 1)) * (qs.prod * (bs.map (· - 1)).prod) := by ring
        _ ≤ (b * (q - 1)) * (bs.prod * (qs.map (· - 1)).prod) := Nat.mul_le_mul hstep hih
        _ = _ := by ring

theorem mayBeAbundant_sound {budget sigma value p support : ℕ} {actual : List ℕ} {answer : Bool}
    (hp : 2 ≤ p) (hpair : actual.Pairwise (· < ·))
    (hactual : ∀ q ∈ actual, q.Prime ∧ p ≤ q ∧ q % 2 = p % 2)
    (hsize : sizeFloor actual ≤ budget) (hsup : 6 ≤ support + actual.length)
    (hratio : 2 * value * (actual.map (· - 1)).prod < sigma * actual.prod)
    (h : mayBeAbundant budget sigma value p support = some answer) : answer = true := by
  cases hl : floorPrimes budget p 46 with
  | none => simp [mayBeAbundant, hl] at h
  | some lows =>
      obtain ⟨front, rest, rfl, hfront⟩ := floorPrimes_align hp hpair hactual hsize hl
      have h2 := floorPrimes_two_le hp hl
      have h2front : ∀ x ∈ front, 2 ≤ x := fun x hx ↦ h2 x (List.mem_append_left _ hx)
      have h2rest : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦ h2 x (List.mem_append_right _ hx)
      have hden := pred_prod_pos (fun q hq ↦ (hactual q hq).1.two_le)
      have hfden := pred_prod_pos h2front
      have hrden := pred_prod_pos h2rest
      have hcross := cross_le_of_forall2 hfront h2front
      have hf : 2 * value * (front.map (· - 1)).prod < sigma * front.prod := by
        apply (Nat.mul_lt_mul_right hden).mp
        calc
          _ = (2 * value * (actual.map (· - 1)).prod) * (front.map (· - 1)).prod := by ring
          _ < (sigma * actual.prod) * (front.map (· - 1)).prod :=
            Nat.mul_lt_mul_of_pos_right hratio hfden
          _ ≤ (sigma * front.prod) * (actual.map (· - 1)).prod := by
            rw [mul_assoc, mul_assoc]
            exact Nat.mul_le_mul_left sigma hcross
      have hr := pred_prod_le rest
      have hRatio : 2 * value * ((front ++ rest).map (· - 1)).prod < sigma * (front ++ rest).prod := by
        simp only [List.map_append, List.prod_append]
        calc
          _ = (2 * value * (front.map (· - 1)).prod) * (rest.map (· - 1)).prod := by ring
          _ < (sigma * front.prod) * (rest.map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right hf hrden
          _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hr
      have hLen : 6 ≤ support + (front ++ rest).length := by
        have := hfront.length_eq
        simp only [List.length_append]
        omega
      rw [mayBeAbundant, hl] at h
      have hb := decide_eq_true (⟨hLen, hRatio⟩ : 6 ≤ support + (front ++ rest).length ∧
        2 * value * ((front ++ rest).map (· - 1)).prod < sigma * (front ++ rest).prod)
      change some (decide _) = some answer at h
      exact (Option.some.inj h).symm.trans hb

def liftAt (a : Core) (c : Margins) (p : ℕ) : Bool :=
  let total := a.properSum
  decide (p * c.gap + 2 * c.margin ≤ total + 1 ∧
    a.deficit + 2 * c.margin ≤ p * total + 1)

theorem liftAt_sound {a : Core} {c : Margins} {p : ℕ} (valid : a.Valid)
    (hdef : a.sigma < 2 * a.value) (hp : p.Prime) (hlt : a.largest < p)
    (hc : C2Lift.Cert a.value c.margin c.gap) (h : liftAt a c p = true) : c.Stable (a.extend p) := by
  intro e
  obtain ⟨hw, ho⟩ := of_decide_eq_true h
  have hPS := valid.properSum_eq
  have hD : (a.deficit : ℤ) = (a.value : ℤ) - C2Lift.PS a.value := by
    unfold Core.deficit
    rw [Nat.cast_sub hdef.le, Nat.cast_mul, Nat.cast_ofNat, C2Lift.ps_eq, valid.sigma_actual]
    ring
  have hw' : (p : ℤ) * c.gap ≤ C2Lift.PS a.value - 2 * c.margin + 1 := by
    have h := (show (↑(p * c.gap + 2 * c.margin) : ℤ) ≤ ↑(a.properSum + 1) by exact_mod_cast hw)
    push_cast at h
    omega
  have ho' : (a.value : ℤ) + 2 * c.margin ≤ C2Lift.PS a.value + p * C2Lift.PS a.value + 1 := by
    have h := (show (↑(a.deficit + 2 * c.margin) : ℤ) ≤ ↑(p * a.properSum + 1) by exact_mod_cast ho)
    push_cast at h
    rw [hD, hPS] at h
    omega
  have hlift := (C2Lift.cert_mul_prime_pow valid.value_pos hp (valid.coprime_larger hp hlt)
    hc hw' ho' (e + 1)).1
  have heq : (a.extend p).value * (a.extend p).largest ^ e = a.value * p ^ (e + 1) := by
    simp only [Core.extend, Core.largest, List.head!_cons, Power.first, pow_succ]
    ring
  rwa [heq]

def firstNonlifting (total : ℕ) (c : Margins) : ℕ :=
  (total + 1 - 2 * c.margin) / c.gap + 1

def liftsAll (a : Core) (c : Margins) (budget : ℕ) : Bool :=
  decide (a.value ≤ 2 * a.properSum ∧
    a.deficit + 2 * c.margin ≤ 3 * a.properSum + 1 ∧
    budget < (firstNonlifting a.properSum c) ^ 3)

theorem liftAll_bound {a : Core} {c : Margins} {cap : ℕ} (ha : 0 < a.value)
    (hcap : 0 < cap) (hw : 2 * c.margin ≤ a.properSum + 1)
    (h : liftsAll a c ((cap - 1) / a.value) = true) :
    let B := firstNonlifting a.properSum c - 1
    a.value ≤ 2 * a.properSum ∧ cap ≤ a.value * (B + 1) ^ 3 ∧
      B * c.gap + 2 * c.margin ≤ a.properSum + 1 := by
  have ⟨hbase, _, hbudget⟩ := of_decide_eq_true h
  refine ⟨hbase, ?_, ?_⟩
  · have hb := (Nat.div_lt_iff_lt_mul ha).mp hbudget
    simp only [firstNonlifting, Nat.add_sub_cancel] at hb ⊢
    rw [Nat.mul_comm]
    omega
  · have hb := Nat.div_mul_le_self (a.properSum + 1 - 2 * c.margin) c.gap
    simp only [firstNonlifting, Nat.add_sub_cancel]
    omega

def smallTargets (a : Core) (c : Margins) : Option (List ℕ) :=
  let common := a.sigma.gcd (2 * a.value)
  if common ≥ c.margin then some []
  else if c.margin > 65536 then none
  else
    let weights := weightsUpTo a.factors (c.margin - 1)
    let bits := Codex470Interval.subsetMask weights
    let indices := List.range ((c.margin - 1) / common)
    some (indices.filterMap fun k ↦
      let e := (k + 1) * common
      if (a.sigma % 4 != 0 || e % 4 == 2) && !(bits.testBit e) then some e else none)

theorem smallTargets_cover {a : Core} {c : Margins} {es : List ℕ} {e : ℕ}
    (hValue : a.value = factorValue a.factors) (prime : ∀ f ∈ a.factors, f.1.Prime)
    (he : 0 < e) (hmargin : e < c.margin) (hdvd : a.sigma.gcd (2 * a.value) ∣ e)
    (hparity : a.sigma % 4 = 0 → e % 4 = 2)
    (hMissing : ¬∃ s ⊆ a.value.divisors, ∑ d ∈ s, d = e)
    (h : smallTargets a c = some es) : e ∈ es := by
  set common := a.sigma.gcd (2 * a.value) with hcommon
  have hc : 0 < common := by
    by_contra! hzero
    have hh : common = 0 := by omega
    rw [hh, zero_dvd_iff] at hdvd
    omega
  have hlt : common < c.margin := (Nat.le_of_dvd he hdvd).trans_lt hmargin
  have hlarge : ¬65536 < c.margin := by
    intro hl
    simp [smallTargets, ← hcommon, not_le.mpr hlt, hl] at h
  have htest : (Codex470Interval.subsetMask (weightsUpTo a.factors (c.margin - 1))).testBit e = false := by
    apply Bool.eq_false_iff.mpr
    intro hr
    have := Codex470Interval.reach_weightsUpTo prime
      (Codex470Interval.reach_of_testBit hr)
    exact hMissing (hValue ▸ this)
  have hpar : (a.sigma % 4 != 0 || e % 4 == 2) = true := by
    by_cases h4 : a.sigma % 4 = 0
    · simp [h4, hparity h4]
    · simp [h4]
  obtain ⟨k, hk⟩ := hdvd
  have hkPos : 0 < k := by
    by_contra! hh
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hkProd : (k - 1 + 1) * common = e := by
    rw [Nat.sub_add_cancel hkPos, Nat.mul_comm, ← hk]
  have hkBound : k - 1 < (c.margin - 1) / common := by
    have hle : (k - 1 + 1) ≤ (c.margin - 1) / common := by
      apply (Nat.le_div_iff_mul_le hc).mpr
      rw [hkProd]
      omega
    omega
  have hd : a.sigma.gcd (2 * a.value) = common := rfl
  simp only [smallTargets, hd, not_le.mpr hlt, if_false, hlarge, Option.some.injEq] at h
  rw [← h]
  exact List.mem_filterMap.mpr ⟨k - 1, List.mem_range.mpr hkBound, by simp [hkProd, hpar, htest]⟩

def minSuffix (least : ℕ) : ℕ → Bool → ℕ
  | 0, _ => 1
  | 1, _ => least ^ 2
  | k + 2, square => (if square then least ^ 2 else least) * minSuffix (least + 2) (k + 1) square

/-- An odd suffix is `2*y+1`. If sigma of the suffix has parity epsilon,
the fixed excess gives `4*a*y ≡ epsilon*sigma(a) - 2*a - e` modulo `2*sigma(a)`. -/
def oddCongruenceWith (a : Core) (g step : ℕ) (bez : ℤ) (e epsilon lo hi : ℕ) : Bool :=
  let rhs : ℤ := (epsilon : ℤ) * a.sigma - 2 * a.value - e
  if g == 0 then true
  else if rhs % g != 0 then false
  else
    let yLo := lo / 2
    let yHi := (hi - 1) / 2
    let delta := (bez * (rhs / g) - yLo) % step
    decide ((yLo : ℤ) + delta ≤ yHi)

def oddCongruencePossible (a : Core) (e epsilon lo hi : ℕ) : Bool :=
  let modulus := 2 * a.sigma
  let coefficient := 4 * a.value
  let g := coefficient.gcd modulus
  oddCongruenceWith a g (modulus / g) (coefficient.gcdA modulus) e epsilon lo hi

theorem modEq_of_linear {a m : ℕ} {y rhs : ℤ} (hg : a.gcd m ≠ 0)
    (h : (m : ℤ) ∣ a * y - rhs) :
    (a.gcd m : ℤ) ∣ rhs ∧
      (y ≡ Nat.gcdA a m * (rhs / (a.gcd m : ℤ)) [ZMOD ((m / a.gcd m : ℕ) : ℤ)]) := by
  let g := a.gcd m
  have ha : (g : ℤ) ∣ a := by exact_mod_cast Nat.gcd_dvd_left a m
  have hm : (g : ℤ) ∣ m := by exact_mod_cast Nat.gcd_dvd_right a m
  have hr : (g : ℤ) ∣ rhs := by
    have := dvd_sub (dvd_mul_of_dvd_left ha y) (hm.trans h)
    rw [show rhs = (a : ℤ) * y - (a * y - rhs) by ring]
    exact this
  refine ⟨hr, Int.modEq_of_dvd ?_⟩
  obtain ⟨t, ht⟩ := h
  have hbez := Nat.gcd_eq_gcd_ab (x := a) (y := m)
  have hd : (g : ℤ) * (rhs / (g : ℤ)) = rhs := Int.mul_ediv_cancel' hr
  have hdm : (g : ℤ) * ((m / g : ℕ) : ℤ) = m := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right a m)
  refine ⟨-(Nat.gcdA a m * t + Nat.gcdB a m * y), ?_⟩
  apply mul_left_cancel₀ (show (g : ℤ) ≠ 0 by exact_mod_cast hg)
  calc
    (g : ℤ) * (Nat.gcdA a m * (rhs / (g : ℤ)) - y) =
        Nat.gcdA a m * rhs - g * y := by rw [mul_sub, ← mul_left_comm, hd]
    _ = m * -(Nat.gcdA a m * t + Nat.gcdB a m * y) := by
        change (g : ℤ) = (a : ℤ) * Nat.gcdA a m + m * Nat.gcdB a m at hbez
        rw [hbez]
        linear_combination -Nat.gcdA a m * ht
    _ = _ := by rw [← mul_assoc, hdm]

theorem oddCongruencePossible_sound {a : Core} {e epsilon lo hi x : ℕ}
    (odd : Odd x) (lower : lo ≤ x) (upper : x ≤ hi)
    (h : (2 * (a.sigma : ℤ)) ∣ 2 * (a.value : ℤ) * x + e - epsilon * a.sigma) :
    oddCongruencePossible a e epsilon lo hi = true := by
  obtain ⟨y, hy⟩ := odd
  set m := 2 * a.sigma
  set c := 4 * a.value
  set rhs : ℤ := (epsilon : ℤ) * a.sigma - 2 * a.value - e
  have hc : (m : ℤ) ∣ c * (y : ℤ) - rhs := by
    convert h using 1
    · simp [m]
    · rw [hy]
      dsimp [c, rhs]
      ring
  unfold oddCongruencePossible oddCongruenceWith
  change (if c.gcd m == 0 then true else if rhs % c.gcd m != 0 then false else
    decide ((↑(lo / 2) : ℤ) + (c.gcdA m * (rhs / c.gcd m) - (lo / 2 : ℕ)) %
      (m / c.gcd m : ℕ) ≤ ((hi - 1) / 2 : ℕ))) = true
  by_cases hg : c.gcd m = 0
  · simp [hg]
  obtain ⟨hdiv, hmod⟩ := modEq_of_linear hg hc
  have hr := Int.emod_eq_zero_of_dvd hdiv
  simp only [beq_iff_eq, hg, if_false, hr, bne_self_eq_false, Bool.false_eq_true,
    decide_eq_true_eq]
  have hlo : lo / 2 ≤ y := by omega
  have hhi : y ≤ (hi - 1) / 2 := by omega
  rw [← hmod.sub_right (↑(lo / 2) : ℤ)]
  have hnonneg : 0 ≤ (y : ℤ) - (lo / 2 : ℕ) := by omega
  let step : ℤ := ↑(m / c.gcd m)
  have hs : 0 ≤ step := Int.natCast_nonneg _
  have hD := Int.ediv_nonneg hnonneg hs
  have hM := mul_nonneg hs hD
  have hrem := Int.emod_add_mul_ediv ((y : ℤ) - (lo / 2 : ℕ)) step
  have hc : ((y : ℤ) - (lo / 2 : ℕ)) % step ≤ (y : ℤ) - (lo / 2 : ℕ) := by
    linarith only [hM, hrem]
  calc
    _ ≤ (↑(lo / 2) : ℤ) + ((y : ℤ) - (lo / 2 : ℕ)) := add_le_add_right hc _
    _ = y := by ring
    _ ≤ _ := by exact_mod_cast hhi


end OMA.Codex470Repeated





namespace OMA.Codex470Simple

open Finset ArithmeticFunction
open Codex470Repeated (Core Power Margins prime prime_eq_true geometric)
open Codex470Interval (attainable contains factorValue weightsUpTo)

abbrev limit : ℕ := 10 ^ 21

def Excess (b q : ℕ) : ℤ := (sigma 1 (b * q) : ℤ) - 2 * (b * q : ℕ)

structure Target (b q e : ℕ) : Prop where
  core : 1 < b
  primeQ : q.Prime
  q3 : 3 ≤ q
  coprime : b.Coprime q
  largest : ∀ p ∈ b.primeFactors, p < q
  size : b * q < limit
  odd : Odd (b * q)
  abundant : (b * q).Abundant
  primitive : ∀ d ∈ (b * q).properDivisors, d.Deficient
  three : 3 ∣ b
  supports : 4 ≤ b.primeFactors.card
  positive : 0 < e
  excess_eq : sigma 1 (b * q) = 2 * (b * q) + e
  missing : ¬ ∃ s ⊆ b.divisors, ∑ d ∈ s, d = e
  divides : (sigma 1 b).gcd (2 * b) ∣ e
  noInterval : ∀ {L g : ℤ}, C2Lift.Cert b L g → 2 ≤ (b : ℤ) - C2Lift.PS b →
    (e : ℤ) < L ∧ ((sigma 1 b).gcd (2 * b) : ℤ) < L

theorem deficient_sigma_lt {m : ℕ} (h : m.Deficient) : sigma 1 m < 2 * m := by
  unfold Nat.Deficient at h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

theorem Target.deficient {b q e : ℕ} (h : Target b q e) : sigma 1 b < 2 * b := by
  apply deficient_sigma_lt
  apply h.primitive
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right b q, by
      simpa using Nat.mul_lt_mul_of_pos_left h.primeQ.one_lt (by have := h.core; omega)⟩

theorem Target.odd_q {b q e : ℕ} (h : Target b q e) : Odd q := by
  rcases h.primeQ.eq_two_or_odd with h2 | ho
  · exact ((Nat.not_even_iff_odd.mpr h.odd) (even_iff_two_dvd.mpr
      (h2 ▸ dvd_mul_left q b))).elim
  · exact Nat.odd_iff.mpr ho

theorem Target.odd_b {b q e : ℕ} (h : Target b q e) : Odd b := by
  rw [Nat.odd_iff]
  have hb := Nat.odd_iff.mp h.odd
  have hq := Nat.odd_iff.mp h.odd_q
  simpa [Nat.mul_mod, hq] using hb

theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have hs : sigma 1 (p ^ 1) = p + 1 := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    omega
  simpa only [pow_one] using hs

theorem Target.excess_linear {b q e : ℕ} (h : Target b q e) :
    (2 * b - sigma 1 b) * q + e = sigma 1 b := by
  have hs := isMultiplicative_sigma.map_mul_of_coprime (f := sigma 1) h.coprime
  have hq := sigma_prime h.primeQ
  rw [hq, h.excess_eq] at hs
  have hd : 2 * b - sigma 1 b + sigma 1 b = 2 * b := by have := h.deficient; omega
  have hh := congrArg (fun x : ℕ ↦ x * q) hd
  nlinarith only [hs, hh]

theorem Target.excess_mod_four {b q e : ℕ} (h : Target b q e)
    (hs : 2 ∣ sigma 1 b) : e % 4 = 2 := by
  have hsq := sigma_prime h.primeQ
  have hq : 2 ∣ sigma 1 q := by
    rw [hsq]
    obtain ⟨i, hi⟩ := h.odd_q
    exact ⟨i + 1, by omega⟩
  have hd : 4 ∣ sigma 1 (b * q) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime h.coprime]
    simpa using mul_dvd_mul hs hq
  obtain ⟨k, hk⟩ := h.odd
  obtain ⟨d, hds⟩ := hd
  have he := h.excess_eq
  omega

def nextOdd (n : ℕ) : ℕ := n + (n + 1) % 2

theorem nextOdd_le_of_odd {n q : ℕ} (hle : n ≤ q) (ho : Odd q) : nextOdd n ≤ q := by
  obtain ⟨k, hk⟩ := ho
  unfold nextOdd
  omega

theorem nextOdd_mod (n : ℕ) : nextOdd n % 2 = 1 := by unfold nextOdd; omega

def checkOddBand (test : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => decide (hi < lo)
  | fuel + 1, lo =>
      if hi < lo then true else test lo && checkOddBand test hi fuel (lo + 2)

theorem checkOddBand_capture {test : ℕ → Bool} {fuel lo hi q : ℕ}
    (h : checkOddBand test hi fuel lo = true) (hlo : lo ≤ q) (hhi : q ≤ hi)
    (hpar : q % 2 = lo % 2) : test q = true := by
  induction fuel generalizing lo with
  | zero => simp [checkOddBand, show ¬ hi < lo by omega] at h
  | succ fuel ih =>
      simp only [checkOddBand, not_lt_of_ge (hlo.trans hhi), if_false, Bool.and_eq_true] at h
      by_cases hq : q = lo
      · simpa only [hq] using h.1
      · exact ih h.2 (by omega) (by omega)

def reducedSigma (a : Core) (f : Power) : ℕ :=
  a.sigma / f.sigma * (f.sigma - f.value)

def primitiveFloor (a : Core) : ℕ :=
  a.powers.foldl (fun bound f ↦
    max bound (reducedSigma a f / (2 * (a.value / f.prime) - reducedSigma a f) + 1)) 0

private theorem foldl_max_le {α : Type*} {xs : List α} {f : α → ℕ} {u q : ℕ}
    (hu : u ≤ q) (hf : ∀ x ∈ xs, f x ≤ q) :
    xs.foldl (fun v x ↦ max v (f x)) u ≤ q := by
  induction xs generalizing u with
  | nil => exact hu
  | cons x xs ih =>
    exact ih (max_le hu (hf x (by simp))) (fun y hy ↦ hf y (by simp [hy]))

theorem Target.primitive_floor {a : Core} {q e : ℕ} (h : Target a.value q e)
    (hfac : ∀ f ∈ a.powers, f.prime.Prime ∧ f.prime ∣ a.value ∧
      sigma 1 (a.value / f.prime) = reducedSigma a f) : primitiveFloor a ≤ q := by
  apply foldl_max_le (Nat.zero_le _)
  intro f hf
  obtain ⟨hp, hpd, hs⟩ := hfac f hf
  let d := a.value / f.prime
  let S := reducedSigma a f
  have hd : d ∣ a.value := Nat.div_dvd_of_dvd hpd
  have hd0 : 0 < d := by
    have ha : 0 < a.value := by have := h.core; omega
    have hm : 0 < d * f.prime := by simpa only [d, Nat.div_mul_cancel hpd] using ha
    exact Nat.pos_of_ne_zero (by intro h; simp [h] at hm)
  have hdl : d < a.value := by
    apply Nat.div_lt_self (by have := h.core; omega) hp.one_lt
  have hmem : d * q ∈ (a.value * q).properDivisors := Nat.mem_properDivisors.mpr
    ⟨mul_dvd_mul hd dvd_rfl, Nat.mul_lt_mul_of_pos_right hdl h.primeQ.pos⟩
  have hdmem : d ∈ (a.value * q).properDivisors := Nat.mem_properDivisors.mpr
    ⟨hd.trans (dvd_mul_right _ _),
      hdl.trans_le (Nat.le_mul_of_pos_right _ h.primeQ.pos)⟩
  have hdc : d.Coprime q := h.coprime.coprime_dvd_left hd
  have hsigma := isMultiplicative_sigma.map_mul_of_coprime (f := sigma 1) hdc
  have hsq := sigma_prime h.primeQ
  have hdef := deficient_sigma_lt (h.primitive (d * q) hmem)
  have hdef0 : S < 2 * d := by simpa only [d, S, hs] using deficient_sigma_lt (h.primitive d hdmem)
  have hs' : sigma 1 d = S := hs
  rw [hsigma, hs', hsq] at hdef
  have hD : 0 < 2 * d - S := by omega
  have hdq : S < (2 * d - S) * q := by
    have hx : 2 * d - S + S = 2 * d := by omega
    have he := congrArg (fun n : ℕ ↦ n * q) hx
    nlinarith only [he, hdef]
  have hquo := (Nat.div_lt_iff_lt_mul hD).mpr (by simpa only [mul_comm] using hdq)
  exact hquo

def checkFinalAt (a : Core) (q : ℕ) : Bool :=
  let e := a.sigma - a.deficit * q
  e % (a.sigma.gcd (2 * a.value)) != 0 ||
    !prime q ||
    contains (attainable (weightsUpTo a.factors e)) e e

theorem checkFinalAt_false {a : Core} {q e : ℕ} (h : Target a.value q e)
    (hsigma : a.sigma = sigma 1 a.value) (hvalue : a.value = factorValue a.factors)
    (hprime : ∀ f ∈ a.factors, f.1.Prime) (hok : checkFinalAt a q = true) : False := by
  have hE : a.sigma - a.deficit * q = e := by
    unfold Core.deficit
    rw [hsigma]
    have he := h.excess_linear
    omega
  have hG : e % (a.sigma.gcd (2 * a.value)) = 0 := by
    rw [hsigma]
    exact Nat.mod_eq_zero_of_dvd h.divides
  have hC : contains (attainable (weightsUpTo a.factors e)) e e = true := by
    simpa [checkFinalAt, hE, hG, prime_eq_true.mpr h.primeQ] using hok
  have hreach := Codex470Interval.contains_sound
    (Codex470Interval.attainable_covered _) hC e le_rfl le_rfl
  exact h.missing (by rw [hvalue]; exact Codex470Interval.reach_weightsUpTo hprime hreach)

def checkSimpleAtMargin (a : Core) (budget : ℕ) (margin : Option ℕ) : Bool :=
  let hi := min budget ((a.sigma - 1) / a.deficit)
  let lo := max (a.largest + 1) (margin.elim 0 (fun L ↦ (a.sigma - L) / a.deficit + 1))
  if hi < nextOdd lo then true
  else checkOddBand (checkFinalAt a) hi 4096 (nextOdd (max lo (primitiveFloor a)))

theorem checkSimpleAtMargin_false {a : Core} {q e budget : ℕ} {margin : Option ℕ}
    (h : Target a.value q e) (hbudget : q ≤ budget) (hlargest : a.largest < q)
    (hsigma : a.sigma = sigma 1 a.value) (hvalue : a.value = factorValue a.factors)
    (hprime : ∀ f ∈ a.factors, f.1.Prime)
    (hfac : ∀ f ∈ a.powers, f.prime.Prime ∧ f.prime ∣ a.value ∧
      sigma 1 (a.value / f.prime) = reducedSigma a f)
    (hmargin : ∀ L, margin = some L → e < L)
    (hcheck : checkSimpleAtMargin a budget margin = true) : False := by
  have hD : 0 < a.deficit := by
    unfold Core.deficit
    rw [hsigma]
    have := h.deficient
    omega
  have hE : a.deficit * q + e = a.sigma := by
    simpa only [Core.deficit, hsigma] using h.excess_linear
  let hi := min budget ((a.sigma - 1) / a.deficit)
  let lo := max (a.largest + 1) (margin.elim 0 (fun L ↦ (a.sigma - L) / a.deficit + 1))
  have hhi : q ≤ hi := by
    apply le_min hbudget
    apply (Nat.le_div_iff_mul_le hD).mpr
    have := h.positive
    rw [mul_comm]
    omega
  have hlo : lo ≤ q := by
    apply max_le (by omega)
    cases margin with
    | none => exact Nat.zero_le _
    | some L =>
      change (a.sigma - L) / a.deficit + 1 ≤ q
      have hEL := hmargin L rfl
      have hlt : a.sigma - L < q * a.deficit := by
        rw [mul_comm]
        have hq := h.q3
        have hpos := Nat.mul_pos hD (by omega : 0 < q)
        omega
      have hdiv := (Nat.div_lt_iff_lt_mul hD).mpr hlt
      omega
  have hodd := h.odd_q
  have hLoOdd := nextOdd_le_of_odd hlo hodd
  have hscan : checkOddBand (checkFinalAt a) hi 4096 (nextOdd (max lo (primitiveFloor a))) =
      true := by
    change (if hi < nextOdd lo then true else _) = true at hcheck
    rwa [if_neg (not_lt_of_ge (hLoOdd.trans hhi))] at hcheck
  have hstart := nextOdd_le_of_odd (max_le hlo (h.primitive_floor hfac)) hodd
  have hpar : q % 2 = nextOdd (max lo (primitiveFloor a)) % 2 := by
    rw [nextOdd_mod]
    exact Nat.odd_iff.mp hodd
  exact checkFinalAt_false h hsigma hvalue hprime (checkOddBand_capture hscan hstart hhi hpar)

def checkCore (a : Core) (cert : Option Margins) (budget : ℕ) : Bool :=
  if a.powers.length < 4 then true
  else match cert with
  | some c =>
    if 2 ≤ a.deficit then
      decide (c.margin ≤ a.sigma.gcd (2 * a.value)) ||
        checkSimpleAtMargin a budget (some c.margin)
    else checkSimpleAtMargin a budget none
  | none => checkSimpleAtMargin a budget none

theorem checkCore_false {a : Core} {cert : Option Margins} {q e budget : ℕ}
    (h : Target a.value q e) (hbudget : q ≤ budget) (hlargest : a.largest < q)
    (hplen : 4 ≤ a.powers.length) (hsigma : a.sigma = sigma 1 a.value)
    (hvalue : a.value = factorValue a.factors) (hprime : ∀ f ∈ a.factors, f.1.Prime)
    (hfac : ∀ f ∈ a.powers, f.prime.Prime ∧ f.prime ∣ a.value ∧
      sigma 1 (a.value / f.prime) = reducedSigma a f)
    (hcert : ∀ c, cert = some c → C2Lift.Cert a.value c.margin c.gap)
    (hcheck : checkCore a cert budget = true) : False := by
  have terminal (L : Option ℕ) := checkSimpleAtMargin_false
    (margin := L) h hbudget hlargest hsigma hvalue hprime hfac
  cases cert with
  | none =>
    exact terminal none (fun _ hh ↦ by contradiction)
      (by simpa [checkCore, not_lt_of_ge hplen] using hcheck)
  | some c =>
    by_cases hD : 2 ≤ a.deficit
    · have hdi : 2 ≤ (a.value : ℤ) - C2Lift.PS a.value := by
        rw [C2Lift.ps_eq]
        simp only [Core.deficit, hsigma] at hD
        have := h.deficient
        omega
      obtain ⟨hE, hg⟩ := h.noInterval (hcert c rfl) hdi
      have hgc : ¬c.margin ≤ a.sigma.gcd (2 * a.value) := by rw [hsigma]; omega
      have hc : checkSimpleAtMargin a budget (some c.margin) = true := by
        simpa [checkCore, not_lt_of_ge hplen, hD, hgc] using hcheck
      apply terminal (some c.margin) _ hc
      intro L he
      rw [Option.some.inj he] at hE
      exact_mod_cast hE
    · exact terminal none (fun _ hh ↦ by contradiction)
        (by simpa [checkCore, not_lt_of_ge hplen, hD] using hcheck)

/-- Remove one copy of a prime from a valid core and update its divisor sum. -/
theorem valid_primitive_data {a : Core} (h : a.Valid) (f : Power) (hf : f ∈ a.powers) :
    f.prime.Prime ∧ f.prime ∣ a.value ∧
      sigma 1 (a.value / f.prime) = reducedSigma a f := by
  classical
  let rest := a.powers.erase f
  have hsub : rest.Sublist a.powers := List.erase_sublist
  have hperm : a.powers.Perm (f :: rest) := List.perm_cons_erase hf
  have hF := h.validPowers f hf
  have horder := h.ordered.sublist (hsub.map Power.prime)
  have hr := Codex470Repeated.powerProducts horder (fun t ht ↦ h.validPowers t (hsub.subset ht))
  let z := (rest.map Power.value).prod
  let Sz := (rest.map Power.sigma).prod
  change 0 < z ∧ z.primeFactors = (rest.map Power.prime).toFinset ∧ sigma 1 z = Sz at hr
  have hv : a.value = f.value * z := h.value_eq.trans (List.Perm.prod_eq (hperm.map Power.value))
  have hs : a.sigma = f.sigma * Sz := h.sigma_eq.trans (List.Perm.prod_eq (hperm.map Power.sigma))
  obtain ⟨k, hk⟩ : ∃ k, f.exponent = k + 1 :=
    ⟨f.exponent - 1, (Nat.sub_add_cancel hF.positiveExponent).symm⟩
  have hf_pow : f.value = f.prime * f.prime ^ k := by rw [hF.value_eq, hk, pow_succ']
  have hd : f.prime ∣ a.value := by
    rw [hv, hf_pow]
    exact (dvd_mul_right f.prime _).trans (dvd_mul_right _ _)
  have hf_sigma : f.sigma - f.value = geometric f.prime k := by
    rw [hF.sigma_eq, hk, geometric, hF.value_eq, hk]
    omega
  have hN : (a.powers.map Power.prime).Nodup := h.ordered.imp (fun hlt ↦ ne_of_gt hlt)
  have hnew := (hperm.map Power.prime).nodup_iff.mp hN
  have hnmem : f.prime ∉ z.primeFactors := by
    rw [hr.2.1, List.mem_toFinset]
    exact (List.nodup_cons.mp hnew).1
  have hc : (f.prime ^ k).Coprime z := by
    apply Nat.Coprime.pow_left
    apply hF.prime.coprime_iff_not_dvd.mpr
    intro hdiv
    exact hnmem (Nat.mem_primeFactors.mpr ⟨hF.prime, hdiv, hr.1.ne'⟩)
  refine ⟨hF.prime, hd, ?_⟩
  have hquot : a.value / f.prime = f.prime ^ k * z := by
    rw [hv, hf_pow, mul_assoc, Nat.mul_div_cancel_left _ hF.prime.pos]
  rw [hquot, isMultiplicative_sigma.map_mul_of_coprime hc, hr.2.2,
    ← Codex470Repeated.geometric_eq_sigma hF.prime]
  unfold reducedSigma
  rw [hs, Nat.mul_div_cancel_left _ hF.sigma_pos, hf_sigma, mul_comm]

theorem valid_checkCore_false {a : Core} {cert : Option Margins} {q e budget : ℕ}
    (ha : a.Valid) (h : Target a.value q e) (hbudget : q ≤ budget)
    (hcert : ∀ c, cert = some c → C2Lift.Cert a.value c.margin c.gap)
    (hcheck : checkCore a cert budget = true) : False := by
  have hhead : a.largest ∈ a.value.primeFactors := by
    have hr := Codex470Repeated.powerProducts ha.ordered ha.validPowers
    rw [ha.value_eq, hr.2.1, List.mem_toFinset]
    cases he : a.powers with
    | nil => exact (ha.nonempty he).elim
    | cons f fs => simp [Core.largest, he]
  have hl := h.largest a.largest hhead
  have hn : 4 ≤ a.powers.length := by
    rw [← ha.support]
    exact h.supports
  exact checkCore_false h hbudget hl hn ha.sigma_actual ha.factorValue_eq ha.factorPrimes
    (valid_primitive_data ha) hcert hcheck

end OMA.Codex470Simple


namespace OMA.Codex470Simple

def bezoutAux : ℕ → ℕ → ℕ → ℤ → ℤ → Option ℤ
  | _, 0, _, _, s' => some s'
  | 0, _ + 1, _, _, _ => none
  | fuel + 1, r + 1, r', s, s' =>
    let q := r' / (r + 1)
    bezoutAux fuel (r' % (r + 1)) (r + 1) (s' - q * s) s

theorem bezoutAux_correct {fuel r r' : ℕ} {s s' a : ℤ}
    (h : bezoutAux fuel r r' s s' = some a) (t t' : ℤ) :
    (Nat.xgcdAux r s t r' s' t').2.1 = a := by
  induction fuel generalizing r r' s s' t t' with
  | zero =>
    cases r with
    | zero => simpa [bezoutAux, Nat.xgcd_zero_left] using h
    | succ r => simp [bezoutAux] at h
  | succ fuel ih =>
    cases r with
    | zero => simpa [bezoutAux, Nat.xgcd_zero_left] using h
    | succ r =>
      rw [Nat.xgcdAux_rec (Nat.succ_pos r)]
      exact ih h _ _

def fastBezout (a m : ℕ) : Option ℤ := bezoutAux 160 a m 1 0

theorem fastBezout_eq {a m : ℕ} {x : ℤ} (h : fastBezout a m = some x) :
    a.gcdA m = x := bezoutAux_correct h 0 1

end OMA.Codex470Simple


namespace OMA.Codex470Simple

open Finset ArithmeticFunction
open Codex470Repeated (Core Power Margins firstNonlifting smallTargets smallTargets_cover
  oddCongruenceWith oddCongruencePossible oddCongruencePossible_sound)
open C2Lift (Cert PS cert_mul_prime_pow)

theorem three_proper_mass {a : ℕ} (ha : 0 < a) (h3 : 3 ∣ a) : (a : ℤ) ≤ 3 * PS a := by
  obtain ⟨k, hk⟩ := h3
  have hk0 : 0 < k := by omega
  have hmem : k ∈ a.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨3, by omega⟩, by omega⟩
  have hsum : (k : ℤ) ≤ PS a :=
    Finset.single_le_sum (fun d _ ↦ Int.natCast_nonneg d) hmem
  have hkz : (a : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hk
  linarith

theorem margin_twice_le {a : ℕ} {L g : ℤ} (c : Cert a L g) : 2 * L ≤ PS a := by
  have hmul : 2 * L + 8 * g + 8 ≤ (2 * g + 1) * (2 * L + 8 * g + 8) := by
    exact le_mul_of_one_le_left (by have := c.hL; have := c.hg; omega)
      (by have := c.hg; omega)
  have hsz := c.size
  have hg := c.hg
  linarith

/-- Divisibility by three supplies the overlap at each coprime extension. -/
theorem cert_mul_coprime_of_three {L g : ℤ} (u : ℕ) :
    ∀ a : ℕ, 0 < a → 3 ∣ a → Cert a L g → a.Coprime u → u ≠ 0 →
      (∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2 * L + 1) →
      Cert (a * u) L g ∧ PS a ≤ PS (a * u) := by
  induction u using Nat.recOnPrimeCoprime with
  | zero => intro a _ _ _ _ h; exact (h rfl).elim
  | prime_pow p n hp =>
    intro a ha h3 c cop _ hu
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using c
    have hcop : a.Coprime p := (Nat.coprime_pow_right_iff hn a p).mp cop
    have hmem : p ∈ (p ^ n).primeFactors := by
      rw [Nat.primeFactors_prime_pow hn.ne' hp]
      exact Finset.mem_singleton_self p
    obtain ⟨h3p, hwide⟩ := hu p hmem
    have h3z : (3 : ℤ) ≤ p := by exact_mod_cast h3p
    have hma := three_proper_mass ha h3
    have hL := margin_twice_le c
    have hP : 0 ≤ PS a := by have := c.hL; omega
    have hmul := mul_le_mul_of_nonneg_right h3z hP
    have hover : (a : ℤ) + 2 * L ≤ PS a + p * PS a + 1 := by linarith
    exact cert_mul_prime_pow ha hp hcop c hwide hover n
  | coprime m n hm hn hmn ihm ihn =>
    intro a ha h3 c cop _ hu
    have hcopm : a.Coprime m := Nat.Coprime.coprime_mul_right_right
      (by simpa [mul_comm] using cop)
    have hcopn : a.Coprime n := Nat.Coprime.coprime_mul_left_right cop
    have m0 : m ≠ 0 := by omega
    have n0 : n ≠ 0 := by omega
    have hpfs := Nat.primeFactors_mul m0 n0
    obtain ⟨c1, hP1⟩ := ihm a ha h3 c hcopm m0
      (fun p hp ↦ hu p (by rw [hpfs]; exact Finset.mem_union_left _ hp))
    obtain ⟨c2, hP2⟩ := ihn (a * m) (Nat.mul_pos ha (by omega))
      (dvd_mul_of_dvd_left h3 m) c1 (Nat.Coprime.mul_left hcopn hmn) n0
      (fun p hp ↦ by
        obtain ⟨h3p, hwide⟩ := hu p (by rw [hpfs]; exact Finset.mem_union_right _ hp)
        exact ⟨h3p, by linarith⟩)
    rw [← mul_assoc]
    exact ⟨c2, le_trans hP1 hP2⟩

theorem core_proper_sum {a : Core} (ha : a.Valid) : (a.properSum : ℤ) = PS a.value := by
  have hs : a.value ≤ sigma 1 a.value := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (fun d _ ↦ Nat.zero_le d) (Nat.mem_divisors.mpr
      ⟨dvd_rfl, ha.value_pos.ne'⟩)
  rw [Core.properSum, ha.sigma_actual, Int.natCast_sub hs, C2Lift.ps_eq]

theorem prefix_common_dvd {a u : ℕ} (hc : a.Coprime u) :
    (sigma 1 a).gcd (2 * a) ∣ (sigma 1 (a * u)).gcd (2 * (a * u)) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _))
    ((Nat.gcd_dvd_right _ _).trans ⟨u, by ring⟩)

theorem Target.deficit_ge_two_at_prefix {a u q e : ℕ} (h : Target (a * u) q e)
    (hc : a.Coprime u) (hg : 2 ≤ (sigma 1 a).gcd (2 * a)) :
    2 ≤ ((a * u : ℕ) : ℤ) - PS (a * u) := by
  have hG := prefix_common_dvd hc
  have hd : (sigma 1 a).gcd (2 * a) ∣ 2 * (a * u) - sigma 1 (a * u) :=
    Nat.dvd_sub (hG.trans (Nat.gcd_dvd_right _ _)) (hG.trans (Nat.gcd_dvd_left _ _))
  have hdef := h.deficient
  have hpos : 0 < 2 * (a * u) - sigma 1 (a * u) := by omega
  have hge := hg.trans (Nat.le_of_dvd hpos hd)
  rw [C2Lift.ps_eq]
  omega

theorem Target.bad_from_width {a u q e : ℕ} {L g : ℤ} (h : Target (a * u) q e)
    (ha : 0 < a) (h3 : 3 ∣ a) (hc : a.Coprime u) (c : Cert a L g)
    (hg : 2 ≤ (sigma 1 a).gcd (2 * a))
    (hwidth : ∀ p ∈ u.primeFactors, 3 ≤ p ∧ (p : ℤ) * g ≤ PS a - 2 * L + 1) :
    (e : ℤ) < L ∧ (sigma 1 a).gcd (2 * a) ∣ e ∧
      ¬ ∃ s ⊆ a.divisors, ∑ d ∈ s, d = e := by
  have hu : u ≠ 0 := by intro h0; rw [h0, mul_zero] at h; have := h.core; omega
  have cb := (cert_mul_coprime_of_three u a ha h3 c hc hu hwidth).1
  have hE := (h.noInterval cb (h.deficit_ge_two_at_prefix hc hg)).1
  refine ⟨hE, (prefix_common_dvd hc).trans h.divides, ?_⟩
  rintro ⟨s, hs, he⟩
  exact h.missing ⟨s, hs.trans (Nat.divisors_subset_of_dvd (Nat.mul_ne_zero ha.ne' hu)
    (dvd_mul_right a u)), he⟩

theorem Target.coprime_suffix_congruence {a u q e : ℕ} (h : Target (a * u) q e)
    (hc : a.Coprime u) : (2 * sigma 1 a) ∣ 2 * a * (u * q) + e := by
  have huc : u.Coprime q := h.coprime.coprime_dvd_left (dvd_mul_left u a)
  have hac : a.Coprime q := h.coprime.coprime_dvd_left (dvd_mul_right a u)
  have hmul := isMultiplicative_sigma.map_mul_of_coprime (f := sigma 1) (hc.mul_right hac)
  have hright := isMultiplicative_sigma.map_mul_of_coprime (f := sigma 1) huc
  have hqs := sigma_prime h.primeQ
  obtain ⟨k, hk⟩ := h.odd_q
  have he := h.excess_eq
  rw [mul_assoc, hmul, hright, hqs] at he
  refine ⟨sigma 1 u * (k + 1), ?_⟩
  have heq : q + 1 = 2 * (k + 1) := by omega
  rw [heq] at he
  linear_combination -he

def allLaterLift (a : Core) (c : Margins) (budget : ℕ) : Bool :=
  decide (2 ≤ a.sigma.gcd (2 * a.value) ∧ budget < (firstNonlifting a.properSum c) ^ 2)

theorem Target.bad_of_all_later_lift {a : Core} {u q e : ℕ} {c : Margins}
    (h : Target (a.value * u) q e) (ha : a.Valid) (h3 : 3 ∣ a.value)
    (hc : a.value.Coprime u) (cert : Cert a.value c.margin c.gap)
    (hcheck : allLaterLift a c ((limit - 1) / a.value) = true) :
    e < c.margin ∧ a.sigma.gcd (2 * a.value) ∣ e ∧
      ¬ ∃ s ⊆ a.value.divisors, ∑ d ∈ s, d = e := by
  simp only [allLaterLift, decide_eq_true_eq] at hcheck
  obtain ⟨hG, hsize⟩ := hcheck
  let B := (a.properSum + 1 - 2 * c.margin) / c.gap
  have hcut : limit ≤ a.value * (B + 1) ^ 2 := by
    change (limit - 1) / a.value < (B + 1) ^ 2 at hsize
    have hm := (Nat.div_lt_iff_lt_mul ha.value_pos).mp
      (show (limit - 1) / a.value < (B + 1) ^ 2 from hsize)
    rw [mul_comm]
    omega
  have htwice : 2 * c.margin ≤ a.properSum := by
    have hh := margin_twice_le cert
    rw [← core_proper_sum ha] at hh
    exact_mod_cast hh
  have hmul : B * c.gap ≤ a.properSum + 1 - 2 * c.margin := Nat.div_mul_le_self _ _
  have hwidth : (B : ℤ) * c.gap ≤ PS a.value - 2 * c.margin + 1 := by
    rw [← core_proper_sum ha]
    zify [show 2 * c.margin ≤ a.properSum + 1 by omega] at hmul
    linarith
  have hu : u ≠ 0 := by
    intro hh
    have hn := h.core
    rw [hh, mul_zero] at hn
    omega
  have hlt : ∀ p ∈ u.primeFactors, p < q := by
    intro p hp
    have hpd := (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left u a.value)
    exact h.largest p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, hpd, Nat.mul_ne_zero ha.value_pos.ne' hu⟩)
  have hnon : (0 : ℤ) ≤ c.gap := Int.natCast_nonneg _
  have hprimewide := C2Lift.simple_bridge hnon hlt h.size h.odd hcut hwidth
  rw [ha.sigma_actual] at hG
  obtain ⟨hE, hdiv, hm⟩ := h.bad_from_width ha.value_pos h3 hc cert hG hprimewide
  rw [ha.sigma_actual]
  exact ⟨by exact_mod_cast hE, hdiv, hm⟩

def suffixClosed (a : Core) (lo hi : ℕ) (targets : Option (List ℕ)) : Bool :=
  if hi < lo then true
  else match targets with
  | none => false
  | some [] => true
  | some es =>
    let coefficient := 4 * a.value
    let modulus := 2 * a.sigma
    let g := coefficient.gcd modulus
    let step := modulus / g
    if step ≤ (hi - 1) / 2 + 1 - lo / 2 then
      es.all fun e ↦ g != 0 && ((-2 * (a.value : ℤ) - e) % g != 0)
    else
      match fastBezout coefficient modulus with
      | none => false
      | some bez => es.all fun e ↦ !oddCongruenceWith a g step bez e 0 lo hi

theorem suffixClosed_false {a : Core} {lo hi u q e : ℕ} {es : List ℕ}
    (ha : a.Valid) (h : Target (a.value * u) q e) (hcop : a.value.Coprime u)
    (hlo : lo ≤ u * q) (hhi : u * q ≤ hi) (hmem : e ∈ es)
    (hcheck : suffixClosed a lo hi (some es) = true) : False := by
  have hdiv := h.coprime_suffix_congruence hcop
  have hs : (2 * (a.sigma : ℤ)) ∣ 2 * (a.value : ℤ) * (u * q : ℕ) + e - (0 : ℕ) * a.sigma := by
    rw [ha.sigma_actual]
    push_cast
    simp only [zero_mul, sub_zero]
    exact_mod_cast hdiv
  have hodd : Odd (u * q) := by
    have hproduct := Nat.odd_iff.mp h.odd
    have hz : a.value * u * q = a.value * (u * q) := by ring
    rw [hz, Nat.mul_mod] at hproduct
    rw [Nat.odd_iff]
    have h1 := Nat.mod_lt (u * q) (by decide : 0 < 2)
    by_contra! h0
    have hm : (u * q) % 2 = 0 := by omega
    simp [hm] at hproduct
  have hpossible := oddCongruencePossible_sound hodd hlo hhi hs
  cases es with
  | nil => simp at hmem
  | cons x xs =>
    let c := 4 * a.value
    let m := 2 * a.sigma
    let g := c.gcd m
    let step := m / g
    simp only [suffixClosed, not_lt.mpr (hlo.trans hhi), if_false] at hcheck
    by_cases hstep : step ≤ (hi - 1) / 2 + 1 - lo / 2
    · change (if step ≤ _ then _ else _) = true at hcheck
      rw [if_pos hstep] at hcheck
      have hf := List.all_eq_true.mp hcheck e hmem
      simp only [Bool.and_eq_true, bne_iff_ne] at hf
      have hpossible : oddCongruenceWith a g step (c.gcdA m) e 0 lo hi = true := hpossible
      have hnz : g ≠ 0 := hf.1
      have hrem : (((0 : ℕ) : ℤ) * a.sigma - 2 * a.value - e) % g ≠ 0 := by
        simpa only [Nat.cast_zero, zero_mul, zero_sub, neg_mul] using hf.2
      simp only [oddCongruenceWith, beq_iff_eq, hnz, if_false, bne_iff_ne] at hpossible
      rw [if_pos hrem] at hpossible
      contradiction
    · change (if step ≤ _ then _ else _) = true at hcheck
      rw [if_neg hstep] at hcheck
      change (match fastBezout c m with
        | none => false
        | some bez => (x :: xs).all fun e ↦ !oddCongruenceWith a g step bez e 0 lo hi) = true at hcheck
      cases hbez : fastBezout c m with
      | none => simp [hbez] at hcheck
      | some bez =>
        simp only [hbez] at hcheck
        have hnot := List.all_eq_true.mp hcheck e hmem
        change oddCongruenceWith a g step (c.gcdA m) e 0 lo hi = true at hpossible
        rw [fastBezout_eq hbez] at hpossible
        simp [hpossible] at hnot

end OMA.Codex470Simple


namespace OMA.Codex470Envelope

open Codex470Repeated (nextPrime nextPrime_bounds)

/-- Beyond the small-prime range, odd integers are valid lower bounds for distinct odd primes. -/
def envelopeNext (p : ℕ) : Option ℕ :=
  if p < 541 then nextPrime p else some (p + 2)

theorem envelopeNext_bounds {p q : ℕ} (h : envelopeNext p = some q) :
    2 ≤ q ∧ p + 2 ≤ q ∧ q % 2 = p % 2 ∧
      ∀ r, r.Prime → p + 2 ≤ r → r % 2 = p % 2 → q ≤ r := by
  by_cases hp : p < 541
  · have h' : nextPrime p = some q := by simpa [envelopeNext, hp] using h
    obtain ⟨hq, hle, hmod, hmin⟩ := nextPrime_bounds h'
    exact ⟨hq.two_le, hle, hmod, hmin⟩
  · simp [envelopeNext, hp] at h
    subst q
    exact ⟨by omega, le_rfl, by omega, fun _ _ hle _ ↦ hle⟩

def sizeFloor (reserve : ℕ) (xs : List ℕ) : ℕ := xs.prod * (xs.getLastD 1) ^ reserve

theorem sizeFloor_cons {reserve x y : ℕ} {xs : List ℕ} :
    sizeFloor reserve (x :: y :: xs) = x * sizeFloor reserve (y :: xs) := by
  simp [sizeFloor, Nat.mul_assoc]

theorem first_pow_le_sizeFloor {reserve x : ℕ} {xs : List ℕ}
    (hpair : (x :: xs).Pairwise (· < ·)) (hx : 0 < x) :
    x ^ (reserve + 1) ≤ sizeFloor reserve (x :: xs) := by
  cases xs with
  | nil => simp [sizeFloor, pow_succ']
  | cons y ys =>
      have hxprod : 1 ≤ (y :: ys).prod := by
        apply Nat.one_le_of_lt (List.prod_pos _)
        intro r hr
        have := (List.pairwise_cons.mp hpair).1 r hr
        omega
      have hlast : x ≤ (y :: ys).getLastD 1 := by
        have hm : (y :: ys).getLastD 1 ∈ y :: ys := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
          simp
        exact ((List.pairwise_cons.mp hpair).1 _ hm).le
      rw [pow_succ', sizeFloor_cons, sizeFloor]
      apply Nat.mul_le_mul_left
      have hp := Nat.pow_le_pow_left hlast reserve
      exact hp.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- The maximal possible list of lower bounds. The last prime consumes `reserve` extra copies. -/
def floorPrimes (reserve budget p : ℕ) : ℕ → Option (List ℕ)
  | 0 => none
  | fuel + 1 =>
      if p ^ (reserve + 1) > budget then some [] else
      match envelopeNext p with
      | none => none
      | some q => (floorPrimes reserve (budget / p) q fuel).map (p :: ·)

theorem floorPrimes_align {reserve fuel budget p : ℕ} {actual lows : List ℕ}
    (hp : 2 ≤ p) (hpair : actual.Pairwise (· < ·))
    (hactual : ∀ q ∈ actual, q.Prime ∧ p ≤ q ∧ q % 2 = p % 2)
    (hsize : sizeFloor reserve actual ≤ budget) (h : floorPrimes reserve budget p fuel = some lows) :
    ∃ front rest, lows = front ++ rest ∧ List.Forall₂ (· ≤ ·) front actual := by
  induction fuel generalizing budget p actual lows with
  | zero => simp [floorPrimes] at h
  | succ fuel ih =>
      cases actual with
      | nil => exact ⟨[], lows, rfl, .nil⟩
      | cons x xs =>
          have hpx := (hactual x (by simp)).2.1
          have hpfit : p ^ (reserve + 1) ≤ budget :=
            (Nat.pow_le_pow_left hpx _).trans ((first_pow_le_sizeFloor hpair (by omega)).trans hsize)
          rw [floorPrimes, if_neg (not_lt_of_ge hpfit)] at h
          cases hnext : envelopeNext p with
          | none => simp [hnext] at h
          | some q =>
              have hq := envelopeNext_bounds hnext
              simp only [hnext] at h
              cases hrec : floorPrimes reserve (budget / p) q fuel with
              | none => simp [hrec] at h
              | some more =>
                  simp only [hrec, Option.map_some, Option.some.injEq] at h
                  subst lows
                  cases xs with
                  | nil => exact ⟨[p], more, rfl, .cons hpx .nil⟩
                  | cons y ys =>
                      have hordered := List.pairwise_cons.mp hpair
                      have htail : ∀ r ∈ y :: ys, r.Prime ∧ q ≤ r ∧ r % 2 = q % 2 := by
                        intro r hr
                        have h := hactual r (by simp [hr])
                        have hlt := hordered.1 r hr
                        have hx := (hactual x (by simp)).2.2
                        exact ⟨h.1, hq.2.2.2 r h.1 (by omega) h.2.2, h.2.2.trans hq.2.2.1.symm⟩
                      have hfit : sizeFloor reserve (y :: ys) ≤ budget / p := by
                        apply (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr
                        rw [sizeFloor_cons] at hsize
                        rw [mul_comm]
                        exact (Nat.mul_le_mul_right _ hpx).trans hsize
                      obtain ⟨front, rest, he, hall⟩ :=
                        ih hq.1 hordered.2 htail hfit hrec
                      exact ⟨p :: front, rest, by simp only [he, List.cons_append], .cons hpx hall⟩

def mayBeAbundant (reserve required budget sigma value p support : ℕ) : Option Bool := do
  let lows ← floorPrimes reserve budget p 46
  return decide (required ≤ support + lows.length ∧ 2 * value * (lows.map (· - 1)).prod < sigma * lows.prod)

theorem floorPrimes_two_le {reserve budget p fuel : ℕ} {lows : List ℕ}
    (hp : 2 ≤ p) (h : floorPrimes reserve budget p fuel = some lows) : ∀ q ∈ lows, 2 ≤ q := by
  induction fuel generalizing budget p lows with
  | zero => simp [floorPrimes] at h
  | succ fuel ih =>
      rw [floorPrimes] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst lows
        intro q hq
        cases hq
      · cases hn : envelopeNext p with
        | none => simp [hn] at h
        | some q =>
            simp only [hn] at h
            cases hr : floorPrimes reserve (budget / p) q fuel with
            | none => simp [hr] at h
            | some rest =>
                simp only [hr, Option.map_some, Option.some.injEq] at h
                subst lows
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hp
                · exact ih (envelopeNext_bounds hn).1 hr x hx

private theorem pred_prod_pos {xs : List ℕ} (h : ∀ x ∈ xs, 2 ≤ x) :
    0 < (xs.map (· - 1)).prod := by
  apply List.prod_pos
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have := h x hx
  omega

private theorem pred_prod_le (xs : List ℕ) : (xs.map (· - 1)).prod ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih

-- This product comparison is from codex-terra's Eleven-v3.lean.
private theorem cross_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs)
    (hb : ∀ b ∈ bs, 2 ≤ b) :
    qs.prod * (bs.map (· - 1)).prod ≤ bs.prod * (qs.map (· - 1)).prod := by
  induction h with
  | nil => simp
  | @cons b q bs qs hbq _ ih =>
      simp only [List.prod_cons, List.map_cons]
      have hb2 : 2 ≤ b := hb b (by simp)
      have hstep : q * (b - 1) ≤ b * (q - 1) := by
        zify [show 1 ≤ b by omega, show 1 ≤ q by omega]
        nlinarith
      have hih := ih (fun x hx => hb x (by simp [hx]))
      calc
        _ = (q * (b - 1)) * (qs.prod * (bs.map (· - 1)).prod) := by ring
        _ ≤ (b * (q - 1)) * (bs.prod * (qs.map (· - 1)).prod) := Nat.mul_le_mul hstep hih
        _ = _ := by ring

theorem mayBeAbundant_sound {reserve required budget sigma value p support : ℕ} {actual : List ℕ} {answer : Bool}
    (hp : 2 ≤ p) (hpair : actual.Pairwise (· < ·))
    (hactual : ∀ q ∈ actual, q.Prime ∧ p ≤ q ∧ q % 2 = p % 2)
    (hsize : sizeFloor reserve actual ≤ budget) (hsup : required ≤ support + actual.length)
    (hratio : 2 * value * (actual.map (· - 1)).prod < sigma * actual.prod)
    (h : mayBeAbundant reserve required budget sigma value p support = some answer) : answer = true := by
  cases hl : floorPrimes reserve budget p 46 with
  | none => simp [mayBeAbundant, hl] at h
  | some lows =>
      obtain ⟨front, rest, rfl, hfront⟩ := floorPrimes_align hp hpair hactual hsize hl
      have h2 := floorPrimes_two_le hp hl
      have h2front : ∀ x ∈ front, 2 ≤ x := fun x hx ↦ h2 x (List.mem_append_left _ hx)
      have h2rest : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦ h2 x (List.mem_append_right _ hx)
      have hden := pred_prod_pos (fun q hq ↦ (hactual q hq).1.two_le)
      have hfden := pred_prod_pos h2front
      have hrden := pred_prod_pos h2rest
      have hcross := cross_le_of_forall2 hfront h2front
      have hf : 2 * value * (front.map (· - 1)).prod < sigma * front.prod := by
        apply (Nat.mul_lt_mul_right hden).mp
        calc
          _ = (2 * value * (actual.map (· - 1)).prod) * (front.map (· - 1)).prod := by ring
          _ < (sigma * actual.prod) * (front.map (· - 1)).prod :=
            Nat.mul_lt_mul_of_pos_right hratio hfden
          _ ≤ (sigma * front.prod) * (actual.map (· - 1)).prod := by
            rw [mul_assoc, mul_assoc]
            exact Nat.mul_le_mul_left sigma hcross
      have hr := pred_prod_le rest
      have hRatio : 2 * value * ((front ++ rest).map (· - 1)).prod < sigma * (front ++ rest).prod := by
        simp only [List.map_append, List.prod_append]
        calc
          _ = (2 * value * (front.map (· - 1)).prod) * (rest.map (· - 1)).prod := by ring
          _ < (sigma * front.prod) * (rest.map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right hf hrden
          _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hr
      have hLen : required ≤ support + (front ++ rest).length := by
        have := hfront.length_eq
        simp only [List.length_append]
        omega
      rw [mayBeAbundant, hl] at h
      have hb := decide_eq_true (⟨hLen, hRatio⟩ : required ≤ support + (front ++ rest).length ∧
        2 * value * ((front ++ rest).map (· - 1)).prod < sigma * (front ++ rest).prod)
      change some (decide _) = some answer at h
      exact (Option.some.inj h).symm.trans hb

end OMA.Codex470Envelope


namespace OMA.Codex470Simple

open ArithmeticFunction Finset
open Codex470Repeated (Core Power Margins geometric geometric_eq_sigma)
open C2Lift (Cert PS)

/-- A coprime remaining support, recorded in increasing order. -/
structure Remainder (a : Core) (b : ℕ) (ps : List ℕ) (f : ℕ → ℕ) : Prop where
  three : 3 ∣ a.value
  ordered : ps.Pairwise (· < ·)
  primes : ∀ p ∈ ps, p.Prime ∧ Odd p ∧ a.largest < p ∧ 1 ≤ f p
  split : b = a.value * (ps.map fun p ↦ p ^ f p).prod
  support : 4 ≤ a.powers.length + ps.length

def Core.addPower (a : Core) (p : Power) : Core :=
  ⟨a.value * p.value, a.sigma * p.sigma, p :: a.powers⟩

theorem addPower_valid {a : Core} {p : Power} (ha : a.Valid) (hp : p.Valid)
    (hlt : a.largest < p.prime) : (Core.addPower a p).Valid := by
  refine ⟨by simp [Core.addPower], ?_, ?_, ?_, ?_⟩
  · simp only [Core.addPower, List.map_cons, List.pairwise_cons]
    refine ⟨?_, ha.ordered⟩
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact (ha.le_largest ht).trans_lt hlt
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hp
    · exact ha.validPowers r hr
  · simp only [Core.addPower, List.map_cons, List.prod_cons]
    rw [ha.value_eq, mul_comm]
  · simp only [Core.addPower, List.map_cons, List.prod_cons]
    rw [ha.sigma_eq, mul_comm]

theorem ofExponent_valid {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e) :
    (Power.ofExponent p e).Valid := ⟨hp, ho, he, rfl, rfl⟩

theorem addPower_value (a : Core) (p e : ℕ) :
    (Core.addPower a (Power.ofExponent p e)).value = a.value * p ^ e := rfl

theorem addPower_largest (a : Core) (p e : ℕ) :
    (Core.addPower a (Power.ofExponent p e)).largest = p := rfl

theorem Remainder.next {a : Core} {b p : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b (p :: ps) f) :
    Remainder (Core.addPower a (Power.ofExponent p (f p))) b ps f := by
  refine ⟨dvd_mul_of_dvd_left h.three _, (List.pairwise_cons.mp h.ordered).2, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqP, hqOdd, _, hqExp⟩ := h.primes q (by simp [hq])
    exact ⟨hqP, hqOdd, (List.pairwise_cons.mp h.ordered).1 q hq, hqExp⟩
  · simpa only [addPower_value, List.map_cons, List.prod_cons, mul_assoc] using h.split
  · have hs := h.support
    simp only [Core.addPower, List.length_cons] at hs ⊢
    omega

theorem Remainder.core_dvd {a : Core} {b : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) : a.value ∣ b :=
  h.split ▸ dvd_mul_right _ _

theorem Remainder.prime_dvd {a : Core} {b p : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) (hm : p ∈ ps) : p ∣ b := by
  have hp : p ^ f p ∈ ps.map (fun r ↦ r ^ f r) := List.mem_map.mpr ⟨p, hm, rfl⟩
  have hd := (dvd_pow_self p (by have := (h.primes p hm).2.2.2; omega)).trans (List.dvd_prod hp)
  exact hd.trans (h.split ▸ dvd_mul_left _ _)

theorem Remainder.prime_below_q {a : Core} {b p q e : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) (t : Target b q e) (hm : p ∈ ps) : p < q :=
  t.largest p (Nat.mem_primeFactors.mpr
    ⟨(h.primes p hm).1, h.prime_dvd hm, by have := t.core; omega⟩)

theorem Remainder.tail_pos {a : Core} {b : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) : 0 < (ps.map fun p ↦ p ^ f p).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact pow_pos (h.primes p hp).1.pos _

theorem Remainder.coprime {a : Core} {b : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) (ha : a.Valid) : a.value.Coprime (ps.map fun p ↦ p ^ f p).prod := by
  have step : ∀ x ∈ ps, a.value.Coprime (x ^ f x) := by
    intro p hp
    have hp' := h.primes p hp
    exact (ha.coprime_larger hp'.1 hp'.2.2.1).pow_right _
  clear h
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    have h3 := step p (by simp)
    have ht : ∀ x ∈ ps, a.value.Coprime (x ^ f x) := fun x hx ↦ step x (by simp [hx])
    exact h3.mul_right (ih ht)

theorem Remainder.deficient {a : Core} {b q e : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) (t : Target b q e) (ha : a.Valid) :
    a.sigma < 2 * a.value := by
  rw [ha.sigma_actual]
  apply deficient_sigma_lt
  apply t.primitive
  have hab := Nat.le_of_dvd (by have := t.core; omega) h.core_dvd
  have hbq : b < b * q := by
    simpa using Nat.mul_lt_mul_of_pos_left t.primeQ.one_lt (by have := t.core; omega)
  exact Nat.mem_properDivisors.mpr
    ⟨h.core_dvd.trans (dvd_mul_right _ _), hab.trans_lt hbq⟩

theorem Remainder.largest_below_q {a : Core} {b q e : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) (t : Target b q e) (ha : a.Valid) : a.largest < q := by
  apply t.largest
  have hmem : a.largest ∈ a.value.primeFactors := by
    rw [ha.primeFactors, List.mem_toFinset]
    cases he : a.powers with
    | nil => exact (ha.nonempty he).elim
    | cons p ps => simp [Core.largest, he]
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hmem,
    (Nat.dvd_of_mem_primeFactors hmem).trans h.core_dvd, by have := t.core; omega⟩

theorem Remainder.budget {a : Core} {b q e : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) (t : Target b q e) (ha : a.Valid) :
    (ps.map fun p ↦ p ^ f p).prod * q ≤ (limit - 1) / a.value := by
  apply (Nat.le_div_iff_mul_le ha.value_pos).mpr
  have heq : (ps.map fun p ↦ p ^ f p).prod * q * a.value = b * q := by rw [h.split]; ring
  rw [heq]
  have := t.size
  omega

def oddFloor (least : ℕ) : ℕ → ℕ
  | 0 => 1
  | count + 1 => least * oddFloor (least + 2) count

theorem oddFloor_le_prod {ps : List ℕ} {least count : ℕ}
    (hpw : ps.Pairwise (· < ·)) (hpar : ∀ p ∈ ps, Odd p ∧ least ≤ p)
    (hs : Odd least) (hlen : count ≤ ps.length) :
    oddFloor least count ≤ ps.prod := by
  induction count generalizing least ps with
  | zero =>
    apply Nat.one_le_of_lt (List.prod_pos _)
    intro p hp
    obtain ⟨k, hk⟩ := (hpar p hp).1
    omega
  | succ count ih =>
    cases ps with
    | nil => simp at hlen
    | cons p ps =>
      have hp := hpar p (by simp)
      have hpo := (List.pairwise_cons.mp hpw).1
      have htail : ∀ r ∈ ps, Odd r ∧ least + 2 ≤ r := by
        intro r hr
        obtain ⟨hrOdd, _⟩ := hpar r (by simp [hr])
        have hptr := hpo r hr
        obtain ⟨i, hi⟩ := hp.1
        obtain ⟨j, hj⟩ := hrOdd
        exact ⟨⟨j, hj⟩, by omega⟩
      have hs' : Odd (least + 2) := by
        obtain ⟨i, hi⟩ := hs
        exact ⟨i+1, by omega⟩
      exact Nat.mul_le_mul hp.2 (ih (List.pairwise_cons.mp hpw).2 htail hs' (by simpa using hlen))

theorem product_le_powerProduct {ps : List ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ ps, 1 ≤ f p) : ps.prod ≤ (ps.map fun p ↦ p ^ f p).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact Nat.mul_le_mul (Nat.le_self_pow (by have := h p (by simp); omega) p)
      (ih (fun r hr ↦ h r (by simp [hr])))

theorem Remainder.suffix_floor {a : Core} {b q e least : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) (t : Target b q e) (hmore : ps ≠ [])
    (hodd : Odd least) (hlo : ∀ p ∈ ps, least ≤ p) :
    oddFloor least (max 2 (5 - a.powers.length)) ≤ (ps.map fun p ↦ p ^ f p).prod * q := by
  have hq : least ≤ q := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hmore
    exact (hlo p hp).trans (h.prime_below_q t hp).le
  have hlen : max 2 (5 - a.powers.length) ≤ (ps ++ [q]).length := by
    have hm : 0 < ps.length := by cases ps <;> simp_all
    have := h.support
    simp only [List.length_append, List.length_singleton]
    omega
  have hpw : (ps ++ [q]).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨h.ordered, by simp, ?_⟩
    intro p hp r hr
    have he : r = q := by simpa using hr
    subst r
    exact h.prime_below_q t hp
  have hor : ∀ p ∈ ps ++ [q], Odd p ∧ least ≤ p := by
    intro p hp
    rcases List.mem_append.mp hp with hh | hh
    · exact ⟨(h.primes p hh).2.1, hlo p hh⟩
    · have he : p = q := by simpa using hh
      subst p
      exact ⟨t.odd_q, hq⟩
  apply (oddFloor_le_prod hpw hor hodd hlen).trans
  rw [List.prod_append, List.prod_singleton]
  exact Nat.mul_le_mul_right q (product_le_powerProduct fun p hp ↦ (h.primes p hp).2.2.2)

end OMA.Codex470Simple


namespace OMA.Codex470Simple

open Finset ArithmeticFunction
open Codex470Repeated (Core Power)

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le
    omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

lemma sigma_mul_prod_pred_lt (m : ℕ) (hm : 2 ≤ m) :
    sigma 1 m * ∏ p ∈ m.primeFactors, (p - 1) < m * ∏ p ∈ m.primeFactors, p := by
  have hm0 : m ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hsig_prod : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
    conv_lhs => rw [← hfac]
    apply sigma_prod_coprime
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  rw [hsig_prod]
  conv_rhs => arg 1; rw [← hfac]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  apply Finset.prod_lt_prod_of_nonempty
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hsig_pos : 0 < sigma 1 (p ^ m.factorization p) := by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
        (pow_pos hp'.pos _)) ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hp'.ne_zero)⟩
    exact Nat.mul_pos hsig_pos (by have := hp'.two_le; omega)
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 := sigma_prime_pow_mul_pred_add_one hp' (m.factorization p)
    rw [pow_succ] at h1
    omega
  · exact hne



lemma prod_map_eq_finset_prod_of_nodup {l : List ℕ} {g : ℕ → ℕ} (hnd : l.Nodup) :
    (l.map g).prod = ∏ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hna), ih hnd']

lemma prime_dvd_map_pow_prod {r : ℕ} (hr : r.Prime) {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, x.Prime) → r ∣ (l.map (fun x => x ^ f x)).prod → r ∈ l
  | [], _, h => by simp at h; exact (hr.ne_one h).elim
  | a :: as, hpr, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hr.dvd_mul.mp h with h1 | h2
    · have ha := hpr a (by simp)
      have heq := (Nat.prime_dvd_prime_iff_eq hr ha).mp (hr.dvd_of_dvd_pow h1)
      simp [heq]
    · exact List.mem_cons_of_mem a (prime_dvd_map_pow_prod hr (fun x hx => hpr x (by simp [hx])) h2)

lemma list_prod_le_pow_prod {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x ∧ 1 ≤ f x) → l.prod ≤ (l.map (fun x => x ^ f x)).prod
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.prod_cons, List.map_cons]
    have ⟨ha1, haf⟩ := h a (by simp)
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) a)
      (list_prod_le_pow_prod (fun x hx => h x (by simp [hx])))


lemma coprime_list_prod_right {w : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, Nat.Coprime w x) → Nat.Coprime w l.prod
  | [], _ => Nat.coprime_one_right w
  | a :: as, h =>
    Nat.Coprime.mul_right (h a (by simp)) (coprime_list_prod_right (fun x hx => h x (by simp [hx])))

lemma abundancy_bound_split {n w : ℕ} {rem : List ℕ} {f : ℕ → ℕ}
    (ha : n.Abundant)
    (hw_pos : 0 < w)
    (hrem_pw : rem.Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ 1 ≤ f p)
    (hrem_nd : ∀ p ∈ rem, ¬ p ∣ w)
    (hrem_ne : rem ≠ [])
    (hn_eq : n = w * (rem.map (fun p => p ^ f p)).prod) :
    2 * w * (rem.map (· - 1)).prod < sigma 1 w * rem.prod := by
  set tail := (rem.map (fun p => p ^ f p)).prod
  have htail_ge2 : 2 ≤ tail := by
    cases rem with
    | nil => contradiction
    | cons p rs =>
      simp only [tail, List.map_cons, List.prod_cons]
      have ⟨hp, hfp⟩ := hrem_pr p (by simp)
      have h1 : 2 ≤ p ^ f p := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have h2 : 1 ≤ (rs.map (fun x => x ^ f x)).prod :=
        Nat.one_le_of_lt (List.prod_pos fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          exact pow_pos (hrem_pr r (by simp [hr])).1.pos _)
      exact le_trans (by omega : 2 ≤ p ^ f p * 1) (Nat.mul_le_mul_left _ h2)
  have hcop : Nat.Coprime w tail := by
    apply coprime_list_prod_right
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact ((hrem_pr r hr).1.coprime_iff_not_dvd.mpr (hrem_nd r hr)).symm.pow_right _
  have hpf_tail : tail.primeFactors = rem.toFinset := by
    ext r
    simp only [Nat.mem_primeFactors, ne_eq, show tail ≠ 0 by omega, not_false_eq_true,
      and_true, List.mem_toFinset]
    constructor
    · rintro ⟨hr, hrt⟩
      exact prime_dvd_map_pow_prod hr (fun x hx => (hrem_pr x hx).1) hrt
    · intro hr
      have ⟨hrp, hrf⟩ := hrem_pr r hr
      have hmem : r ^ f r ∈ rem.map (fun x => x ^ f x) := List.mem_map.mpr ⟨r, hr, rfl⟩
      exact ⟨hrp, (dvd_pow_self r (by omega)).trans (List.dvd_prod hmem)⟩
  have hnd : rem.Nodup := hrem_pw.imp Nat.ne_of_lt
  have hprod_pf : ∏ r ∈ tail.primeFactors, r = rem.prod := by
    have h1 := prod_map_eq_finset_prod_of_nodup hnd (g := fun r => r)
    simpa [hpf_tail] using h1.symm
  have hpred_pf : ∏ r ∈ tail.primeFactors, (r - 1) = (rem.map (· - 1)).prod := by
    rw [hpf_tail, ← prod_map_eq_finset_prod_of_nodup hnd]
  have hsig_lt := sigma_mul_prod_pred_lt tail htail_ge2
  rw [hprod_pf, hpred_pf] at hsig_lt
  have hsn : sigma 1 n = sigma 1 w * sigma 1 tail := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hab : 2 * w * tail < sigma 1 w * sigma 1 tail := by
    have h1 := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply, hsn, hn_eq] at h1
    linarith
  have hden_pos : 0 < (rem.map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := (hrem_pr r hr).1.two_le; omega
  have hsw_pos : 0 < sigma 1 w := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hw_pos)
      ⟨1, Nat.one_mem_divisors.mpr hw_pos.ne'⟩
  have h1 : 2 * w * tail * (rem.map (· - 1)).prod < sigma 1 w * (tail * rem.prod) := by
    calc 2 * w * tail * (rem.map (· - 1)).prod
        < (sigma 1 w * sigma 1 tail) * (rem.map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right hab hden_pos
      _ = sigma 1 w * (sigma 1 tail * (rem.map (· - 1)).prod) := by ring
      _ < sigma 1 w * (tail * rem.prod) := Nat.mul_lt_mul_of_pos_left hsig_lt hsw_pos
  have htail_pos : 0 < tail := by omega
  exact (Nat.mul_lt_mul_left htail_pos).mp (by linarith)



def attachFinalExponent (f : ℕ → ℕ) (q p : ℕ) : ℕ := if p = q then 1 else f p

theorem Remainder.envelope_true {a : Core} {b q e least : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) (t : Target b q e) (ha : a.Valid) (hp2 : 2 ≤ least)
    (hodd : Odd least) (hmore : ps ≠ []) (hlo : ∀ p ∈ ps, least ≤ p) {answer : Bool}
    (hcheck : Codex470Envelope.mayBeAbundant 0 5 ((limit - 1) / a.value) a.sigma a.value
      least a.powers.length = some answer) : answer = true := by
  have hq : least ≤ q := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hmore
    exact (hlo p hp).trans (h.prime_below_q t hp).le
  have hpw : (ps ++ [q]).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨h.ordered, by simp, ?_⟩
    intro p hp r hr
    have he : r = q := by simpa using hr
    subst r
    exact h.prime_below_q t hp
  have hlow : ∀ p ∈ ps ++ [q], p.Prime ∧ least ≤ p ∧ p % 2 = least % 2 := by
    intro p hp
    rcases List.mem_append.mp hp with hh | hh
    · have hpr := h.primes p hh
      exact ⟨hpr.1, hlo p hh, (Nat.odd_iff.mp hpr.2.1).trans (Nat.odd_iff.mp hodd).symm⟩
    · have he : p = q := by simpa using hh
      subst p
      exact ⟨t.primeQ, hq, (Nat.odd_iff.mp t.odd_q).trans (Nat.odd_iff.mp hodd).symm⟩
  have hsize : Codex470Envelope.sizeFloor 0 (ps ++ [q]) ≤ (limit - 1) / a.value := by
    simp only [Codex470Envelope.sizeFloor, pow_zero, mul_one, List.prod_append, List.prod_singleton]
    exact (Nat.mul_le_mul_right _ (product_le_powerProduct (fun p hp ↦ (h.primes p hp).2.2.2))).trans
      (h.budget t ha)
  have hsupp : 5 ≤ a.powers.length + (ps ++ [q]).length := by
    simp only [List.length_append, List.length_singleton]
    have := h.support
    omega
  let g := attachFinalExponent f q
  have hpr : ∀ p ∈ ps ++ [q], p.Prime ∧ 1 ≤ g p := by
    intro x hx
    refine ⟨(hlow x hx).1, ?_⟩
    rcases List.mem_append.mp hx with hm | hm
    · have hne := (h.prime_below_q t hm).ne
      simpa [g, attachFinalExponent, hne] using (h.primes x hm).2.2.2
    · have he : x = q := by simpa using hm
      subst x
      simp [g, attachFinalExponent]
  have hnd : ∀ p ∈ ps ++ [q], ¬ p ∣ a.value := by
    intro p hp
    rcases List.mem_append.mp hp with hh | hh
    · have hpr := h.primes p hh
      exact hpr.1.coprime_iff_not_dvd.mp (ha.coprime_larger hpr.1 hpr.2.2.1).symm
    · have he : p = q := by simpa using hh
      subst p
      exact t.primeQ.coprime_iff_not_dvd.mp (t.coprime.coprime_dvd_left h.core_dvd).symm
  have hmap : (ps.map fun p ↦ p ^ g p) = ps.map fun p ↦ p ^ f p := by
    apply List.map_congr_left
    intro p hp
    simp [g, attachFinalExponent, (h.prime_below_q t hp).ne]
  have hsplit : b * q = a.value * ((ps ++ [q]).map fun p ↦ p ^ g p).prod := by
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, hmap, h.split]
    simp [g, attachFinalExponent, mul_assoc]
  have hratio := abundancy_bound_split t.abundant ha.value_pos hpw hpr hnd (by simp) hsplit
  rw [← ha.sigma_actual] at hratio
  exact Codex470Envelope.mayBeAbundant_sound hp2 hpw hlow hsize hsupp hratio hcheck

end OMA.Codex470Simple


namespace OMA.Codex470Simple

open Codex470Repeated (Core modEq_of_linear)

def trialDivisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def weaklyRough (least x : ℕ) : Bool :=
  trialDivisors.all fun d ↦ decide (least ≤ d ∨ x % d ≠ 0)

theorem weaklyRough_of_primeFactors {least x : ℕ} (hx : x ≠ 0)
    (h : ∀ p ∈ x.primeFactors, least ≤ p) : weaklyRough least x = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  by_contra! hbad
  obtain ⟨hp, hdiv⟩ := hbad
  have h2 : 2 ≤ d := by
    have hlist : trialDivisors.all (fun a ↦ decide (2 ≤ a)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hlist d hd)
  obtain ⟨p, hprime, hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hpx := hpd.trans (Nat.dvd_of_mod_eq_zero hdiv)
  exact (not_le_of_gt hp) ((h p (Nat.mem_primeFactors.mpr ⟨hprime, hpx, hx⟩)).trans (Nat.le_of_dvd (by omega) hpd))

def oddProgressionPossible (accept : ℕ → Bool) (a : Core) (g step : ℕ) (bez : ℤ)
    (e lo hi : ℕ) : Bool :=
  let rhs : ℤ := -2 * a.value - e
  if g == 0 then true
  else if rhs % g != 0 then false
  else
    let yLo := lo / 2
    let yHi := (hi - 1) / 2
    let first := (yLo : ℤ) + (bez * (rhs / g) - yLo) % step
    if (yHi : ℤ) < first then false
    else
      let additional := (yHi - first.toNat) / step
      if step = 0 ∨ 16 ≤ additional then true
      else (List.range (additional + 1)).any fun k ↦ accept (2 * (first.toNat + k * step) + 1)

theorem oddProgressionPossible_sound {accept : ℕ → Bool} {a : Core} {e lo hi x : ℕ}
    (hodd : Odd x) (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hdvd : (2 * (a.sigma : ℤ)) ∣ 2 * (a.value : ℤ) * x + e) (hacc : accept x = true) :
    let c := 4 * a.value
    let m := 2 * a.sigma
    let g := c.gcd m
    oddProgressionPossible accept a g (m / g) (c.gcdA m) e lo hi = true := by
  obtain ⟨y, hy⟩ := hodd
  let c := 4 * a.value
  let m := 2 * a.sigma
  let g := c.gcd m
  let step := m / g
  let rhs : ℤ := -2 * a.value - e
  let yl := lo / 2
  let yh := (hi - 1) / 2
  let first := (yl : ℤ) + (c.gcdA m * (rhs / g) - yl) % step
  have hyl : yl ≤ y := by omega
  have hyh : y ≤ yh := by omega
  have hd : (m : ℤ) ∣ c * (y : ℤ) - rhs := by
    rw [hy] at hdvd
    convert hdvd using 1
    · simp [m]
    · dsimp [c, rhs]
      ring
  by_cases hg : g = 0
  · change oddProgressionPossible accept a g step (c.gcdA m) e lo hi = true
    simp [oddProgressionPossible, hg]
  obtain ⟨hrhs, hmod⟩ := modEq_of_linear hg hd
  have hrhs0 : rhs % g = 0 := Int.emod_eq_zero_of_dvd hrhs
  let k := ((y : ℤ) - yl) / step
  have hk : 0 ≤ k := Int.ediv_nonneg (by omega) (Int.natCast_nonneg _)
  have hdecomp : first + (step : ℤ) * k = y := by
    have hdelta := hmod.sub_right (yl : ℤ)
    have hdiv := Int.emod_add_mul_ediv ((y : ℤ) - yl) (step : ℤ)
    change ((y : ℤ) - yl) % step = (c.gcdA m * (rhs / g) - yl) % step at hdelta
    rw [hdelta] at hdiv
    dsimp [first, k]
    omega
  have hfle : first ≤ (yh : ℤ) := by
    have hkstep := mul_nonneg (Int.natCast_nonneg step) hk
    omega
  change oddProgressionPossible accept a g step (c.gcdA m) e lo hi = true
  simp only [oddProgressionPossible, show (-2 * (a.value : ℤ) - e) = rhs from rfl,
    beq_iff_eq, hg, if_false, hrhs0, bne_self_eq_false, Bool.false_eq_true]
  change (if (yh : ℤ) < first then false else _) = true
  rw [if_neg (not_lt.mpr hfle)]
  change (if step = 0 ∨ 16 ≤ (yh - first.toNat) / step then true else
    (List.range ((yh - first.toNat) / step + 1)).any
      (fun j ↦ accept (2 * (first.toNat + j * step) + 1))) = true
  by_cases hguard : step = 0 ∨ 16 ≤ (yh - first.toNat) / step
  · rw [if_pos hguard]
  have hstep : 0 < step := Nat.pos_of_ne_zero (fun h ↦ hguard (Or.inl h))
  have hf0 : 0 ≤ first := add_nonneg (Int.natCast_nonneg yl)
    (Int.emod_nonneg _ (by exact_mod_cast hstep.ne'))
  have heq : first.toNat + k.toNat * step = y := by
    have hcast : (first.toNat : ℤ) + (k.toNat : ℤ) * step = y := by
      rw [Int.toNat_of_nonneg hf0, Int.toNat_of_nonneg hk, mul_comm]
      exact hdecomp
    exact_mod_cast hcast
  have hkbound : k.toNat ≤ (yh - first.toNat) / step :=
    (Nat.le_div_iff_mul_le hstep).mpr (by omega)
  rw [if_neg hguard]
  apply List.any_eq_true.mpr
  refine ⟨k.toNat, List.mem_range.mpr (Nat.lt_succ_of_le hkbound), ?_⟩
  rw [heq, ← hy]
  exact hacc

end OMA.Codex470Simple

namespace OMA.Codex470Simple

open ArithmeticFunction
open Codex470Repeated (Core)

def suffixClosedRough (a : Core) (least lo hi : ℕ) (targets : Option (List ℕ)) : Bool :=
  if hi < lo then true
  else match targets with
  | none => false
  | some [] => true
  | some es =>
    let coefficient := 4 * a.value
    let modulus := 2 * a.sigma
    let g := coefficient.gcd modulus
    let step := modulus / g
    match fastBezout coefficient modulus with
    | none => false
    | some bez => es.all fun e ↦ !oddProgressionPossible (weaklyRough least) a g step bez e lo hi

theorem Remainder.suffixRough_of_le {a : Core} {b q e least : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) (t : Target b q e)
    (hne : ps ≠ []) (hlo : ∀ p ∈ ps, least ≤ p) :
    weaklyRough least ((ps.map fun p ↦ p ^ f p).prod * q) = true := by
  have hql : least ≤ q := by
    cases ps with
    | nil => exact (hne rfl).elim
    | cons p ps => exact (hlo p (by simp)).trans (h.prime_below_q t (by simp)).le
  apply weaklyRough_of_primeFactors (Nat.mul_ne_zero h.tail_pos.ne' t.primeQ.ne_zero)
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rcases hpp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with hdiv | hdiv
  · exact hlo p (prime_dvd_map_pow_prod (f := f) hpp (fun r hr ↦ (h.primes r hr).1) hdiv)
  · rwa [(Nat.prime_dvd_prime_iff_eq hpp t.primeQ).mp hdiv]

theorem suffixClosedRough_false {a : Core} {b q e least lo hi : ℕ}
    {ps : List ℕ} {f : ℕ → ℕ} {es : List ℕ}
    (ha : a.Valid) (h : Remainder a b ps f) (t : Target b q e)
    (hne : ps ≠ []) (hrough : ∀ p ∈ ps, least ≤ p)
    (hlo : lo ≤ (ps.map fun p ↦ p ^ f p).prod * q)
    (hhi : (ps.map fun p ↦ p ^ f p).prod * q ≤ hi)
    (hmem : e ∈ es)
    (hcheck : suffixClosedRough a least lo hi (some es) = true) : False := by
  let u := (ps.map fun p ↦ p ^ f p).prod
  have ht : Target (a.value * u) q e := by rwa [← h.split]
  have hD := ht.coprime_suffix_congruence (h.coprime ha)
  have hdvd : (2 * (a.sigma : ℤ)) ∣ 2 * (a.value : ℤ) * (u * q : ℕ) + e := by
    rw [ha.sigma_actual]
    exact_mod_cast hD
  have hodd : Odd (u * q) := by
    have ho := Nat.odd_iff.mp ht.odd
    rw [mul_assoc, Nat.mul_mod] at ho
    rw [Nat.odd_iff]
    by_contra! h
    have hx := Nat.mod_lt (u * q) (show 0 < 2 by decide)
    simp [show (u * q) % 2 = 0 by omega] at ho
  have hp := oddProgressionPossible_sound hodd hlo hhi hdvd (h.suffixRough_of_le t hne hrough)
  cases es with
  | nil => simp at hmem
  | cons x xs =>
    simp only [suffixClosedRough, not_lt.mpr (hlo.trans hhi), if_false] at hcheck
    let c := 4 * a.value
    let m := 2 * a.sigma
    let g := c.gcd m
    let step := m / g
    change (match fastBezout c m with
      | none => false
      | some bez => (x :: xs).all fun e ↦
          !oddProgressionPossible (weaklyRough least) a g step bez e lo hi) = true at hcheck
    cases hbez : fastBezout c m with
    | none => simp [hbez] at hcheck
    | some bez =>
      simp only [hbez] at hcheck
      have hno := List.all_eq_true.mp hcheck e hmem
      change oddProgressionPossible (weaklyRough least) a g step (c.gcdA m) e lo hi = true at hp
      rw [fastBezout_eq hbez] at hp
      simp [hp] at hno

end OMA.Codex470Simple


namespace OMA.Codex470Simple

open ArithmeticFunction
open Codex470Repeated (Core)
open C2Lift (Cert)

def knownTerminal (a : Core) (budget excess : ℕ) : Bool :=
  let q := (a.sigma - excess) / a.deficit
  (a.sigma - excess) % a.deficit != 0 ||
    decide (q ≤ a.largest ∨ budget < q ∨ q % 2 = 0 ∨ q < primitiveFloor a) ||
    checkFinalAt a q

theorem knownTerminal_false {a : Core} {budget q e : ℕ}
    (ha : a.Valid) (t : Target a.value q e) (hbudget : q ≤ budget)
    (hcheck : knownTerminal a budget e = true) : False := by
  have hdef : 0 < a.deficit := by
    unfold Core.deficit
    rw [ha.sigma_actual]
    have := t.deficient
    omega
  have hE : a.deficit * q + e = a.sigma := by
    simpa [Core.deficit, ha.sigma_actual] using t.excess_linear
  have hs : a.sigma - e = q * a.deficit := by rw [mul_comm]; omega
  have hq : (a.sigma - e) / a.deficit = q := by
    rw [hs, Nat.mul_div_cancel _ hdef]
  have hmod : (a.sigma - e) % a.deficit = 0 := by
    rw [hs, Nat.mul_mod_left]
  have hhead : a.largest ∈ a.value.primeFactors := by
    have hr := Codex470Repeated.powerProducts ha.ordered ha.validPowers
    rw [ha.value_eq, hr.2.1, List.mem_toFinset]
    cases he : a.powers with
    | nil => exact (ha.nonempty he).elim
    | cons f fs => simp [Core.largest, he]
  have hLargest := t.largest _ hhead
  have hprimitive := t.primitive_floor (valid_primitive_data ha)
  have hodd := Nat.odd_iff.mp t.odd_q
  have hfinal : checkFinalAt a q = true := by
    simp only [knownTerminal, hq, hmod, bne_self_eq_false, not_le.mpr hLargest,
      not_lt.mpr hbudget, hodd, Nat.one_ne_zero, not_lt.mpr hprimitive, or_self,
      decide_false, Bool.false_or] at hcheck
    exact hcheck
  exact checkFinalAt_false t ha.sigma_actual ha.factorValue_eq ha.factorPrimes hfinal

def checkCoreKnown (a : Core) (cert : Option Codex470Repeated.Margins) (budget : ℕ)
    (targets : Option (List ℕ)) : Bool :=
  if a.powers.length < 4 then true
  else targets.any (·.all (knownTerminal a budget)) || checkCore a cert budget

theorem checkCoreKnown_false {a : Core} {cert : Option Codex470Repeated.Margins}
    {budget q e : ℕ} {targets : Option (List ℕ)}
    (ha : a.Valid) (t : Target a.value q e) (hbudget : q ≤ budget)
    (hc : ∀ c, cert = some c → Cert a.value c.margin c.gap) (hm : ∀ es, targets = some es → e ∈ es)
    (hcheck : checkCoreKnown a cert budget targets = true) : False := by
  have hs := t.supports
  rw [ha.support] at hs
  simp only [checkCoreKnown, not_lt.mpr hs, if_false, Bool.or_eq_true] at hcheck
  rcases hcheck with h | h
  · cases ht : targets with
    | none => simp [ht] at h
    | some es =>
      simp only [ht, Option.any_some] at h
      exact knownTerminal_false ha t hbudget (List.all_eq_true.mp h e (hm _ ht))
  · exact valid_checkCore_false ha t hbudget hc h

end OMA.Codex470Simple


namespace OMA.Codex470Simple

open ArithmeticFunction Finset
open Codex470Repeated (Core Power Margins firstNonlifting smallTargets smallTargets_cover)
open C2Lift (Cert PS)

def through (a : Core) (c : Margins) : ℕ := firstNonlifting a.properSum c - 1

def nextProperSum (a : Core) (p : ℕ) : ℕ := a.value + (p + 1) * a.properSum

def bandReady (a : Core) (p budget : ℕ) (c : Margins) : Bool :=
  decide (2 ≤ a.sigma.gcd (2 * a.value) ∧ p ≤ through a c ∧
    budget / p < (firstNonlifting (nextProperSum a p) c) ^ 2) &&
    suffixClosed a (oddFloor p (max 2 (5 - a.powers.length))) budget (smallTargets a c)

theorem properSum_mono {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) (h : a ∣ b) : PS a ≤ PS b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans h, hlt.trans_le (Nat.le_of_dvd hb h)⟩
  · intro d hd hd'
    exact Int.natCast_nonneg d

theorem nextProperSum_le {a : Core} {p r er : ℕ}
    (ha : a.Valid) (hr : r.Prime) (hrgt : a.largest < r) (hpr : p ≤ r) (he : 1 ≤ er) :
    (nextProperSum a p : ℤ) ≤ PS (a.value * r ^ er) := by
  have hsum := C2Lift.ps_succ hr (ha.coprime_larger hr hrgt) 0
  simp only [pow_zero, mul_one, pow_one, zero_add] at hsum
  have hmul : a.value * r ∣ a.value * r ^ er :=
    Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by omega))
  have hgrow := properSum_mono (Nat.mul_pos ha.value_pos hr.pos)
    (Nat.mul_pos ha.value_pos (pow_pos hr.pos _)) hmul
  have hP : 0 ≤ PS a.value := by rw [← core_proper_sum ha]; exact Int.natCast_nonneg _
  have hcmp : (p : ℤ) ≤ r := by exact_mod_cast hpr
  have hmul' := mul_le_mul_of_nonneg_right hcmp hP
  simp only [nextProperSum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, core_proper_sum ha]
  linarith

theorem through_wide {a : Core} {p : ℕ} {c : Margins} (ha : a.Valid)
    (hcert : Cert a.value c.margin c.gap) (hp : p ≤ through a c) :
    (p : ℤ) * c.gap ≤ PS a.value - 2 * c.margin + 1 := by
  have hg : 0 < c.gap := by have := hcert.hg; omega
  have h2L : 2 * c.margin ≤ a.properSum := by
    have h := margin_twice_le hcert
    rw [← core_proper_sum ha] at h
    exact_mod_cast h
  have hdiv : p ≤ (a.properSum + 1 - 2 * c.margin) / c.gap := by
    simpa [through, firstNonlifting] using hp
  have hmul := (Nat.le_div_iff_mul_le hg).mp hdiv
  rw [← core_proper_sum ha]
  zify [show 2 * c.margin ≤ a.properSum + 1 by omega] at hmul
  linarith

theorem Remainder.band_false {a : Core} {b q e r p : ℕ} {ps : List ℕ} {f : ℕ → ℕ} {c : Margins}
    (ha : a.Valid) (h : Remainder a b (r :: ps) f) (t : Target b q e)
    (hcert : Cert a.value c.margin c.gap) (hp : Odd p) (hp3 : 3 ≤ p) (hpr : p ≤ r)
    (hrWidth : r ≤ through a c)
    (hcheck : bandReady a p ((limit - 1) / a.value) c = true) : False := by
  simp only [bandReady, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hg, _, hcut⟩, hclosed⟩ := hcheck
  let a' := Core.addPower a (Power.ofExponent r (f r))
  have hr := h.primes r (by simp)
  have ha' : a'.Valid := addPower_valid ha (ofExponent_valid hr.1 hr.2.1
    (by have := hr.2.2.2; omega)) hr.2.2.1
  have hn : Remainder a' b ps f := h.next
  have hthird := three_proper_mass ha.value_pos h.three
  have htwice := margin_twice_le hcert
  have hP : 0 ≤ PS a.value := by have := hcert.hL; omega
  have hr3 : (3 : ℤ) ≤ r := by exact_mod_cast hp3.trans hpr
  have hmul := mul_le_mul_of_nonneg_right hr3 hP
  have hOverlap : (a.value : ℤ) + 2 * c.margin ≤ PS a.value + r * PS a.value + 1 := by
    linarith
  have c' : Cert a'.value c.margin c.gap :=
    (C2Lift.cert_mul_prime_pow ha.value_pos hr.1 (ha.coprime_larger hr.1 hr.2.2.1)
      hcert (through_wide ha hcert hrWidth) hOverlap (f r)).1
  let B := (nextProperSum a p + 1 - 2 * c.margin) / c.gap
  have hPs := nextProperSum_le ha hr.1 hr.2.2.1 hpr hr.2.2.2
  change (nextProperSum a p : ℤ) ≤ PS a'.value at hPs
  have hBW : (B : ℤ) * c.gap ≤ PS a'.value - 2 * c.margin + 1 := by
    have h2L : 2 * c.margin ≤ nextProperSum a p + 1 := by
      have h3 : 2 * c.margin ≤ a.properSum := by
        rw [← core_proper_sum ha] at htwice
        exact_mod_cast htwice
      have h4 := Nat.le_mul_of_pos_left a.properSum (by omega : 0 < p + 1)
      unfold nextProperSum
      omega
    have hmul : B * c.gap ≤ nextProperSum a p + 1 - 2 * c.margin := Nat.div_mul_le_self _ _
    zify [h2L] at hmul
    linarith
  have hCut' : limit ≤ a'.value * (B + 1) ^ 2 := by
    change ((limit - 1) / a.value) / p < (B + 1) ^ 2 at hcut
    have hb := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mp hcut
    have hb' := (Nat.div_lt_iff_lt_mul ha.value_pos).mp hb
    have hmass : a.value * p ≤ a'.value := by
      exact Nat.mul_le_mul_left _ (hpr.trans (Nat.le_self_pow (by have := hr.2.2.2; omega) r))
    have h := Nat.mul_le_mul_right ((B + 1) ^ 2) hmass
    have h' : limit - 1 < a.value * p * (B + 1) ^ 2 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hb'
    omega
  let u := (ps.map fun p ↦ p ^ f p).prod
  have hlo : ∀ z ∈ u.primeFactors, z < q := by
    intro z hz
    have hmem := Nat.prime_of_mem_primeFactors hz
    have hdz := Nat.dvd_of_mem_primeFactors hz
    have hm := prime_dvd_map_pow_prod (f := f) hmem
      (fun s hs ↦ (hn.primes s hs).1) hdz
    exact hn.prime_below_q t hm
  have ht : Target (a'.value * u) q e := by rwa [← hn.split]
  have hW := C2Lift.simple_bridge (Int.natCast_nonneg c.gap) hlo ht.size ht.odd hCut' hBW
  have cfull : Cert b c.margin c.gap := by
    rw [hn.split]
    exact (cert_mul_coprime_of_three u _ ha'.value_pos hn.three c' (hn.coprime ha')
      (Nat.ne_of_gt hn.tail_pos) hW).1
  let u0 := ((r :: ps).map fun p ↦ p ^ f p).prod
  have ht0 : Target (a.value * u0) q e := by rwa [← h.split]
  have hcop0 := h.coprime ha
  have hGe : 2 ≤ (sigma 1 a.value).gcd (2 * a.value) := by simpa only [ha.sigma_actual] using hg
  have hD : 2 ≤ (b : ℤ) - PS b := by
    rw [h.split]
    exact ht0.deficit_ge_two_at_prefix hcop0 hGe
  have hE := (t.noInterval cfull hD).1
  have hEd : e < c.margin := by exact_mod_cast hE
  have hdvd : a.sigma.gcd (2 * a.value) ∣ e := by
    rw [ha.sigma_actual]
    exact (prefix_common_dvd hcop0).trans ht0.divides
  have hMissing : ¬ ∃ s ⊆ a.value.divisors, ∑ d ∈ s, d = e := by
    rintro ⟨s, hSs, hSe⟩
    exact t.missing ⟨s, hSs.trans (Nat.divisors_subset_of_dvd
      (by have := t.core; omega) h.core_dvd), hSe⟩
  have hPar : a.sigma % 4 = 0 → e % 4 = 2 := by
    intro hsg
    apply t.excess_mod_four
    have hsd : 2 ∣ sigma 1 a.value := by
      rw [← ha.sigma_actual, Nat.dvd_iff_mod_eq_zero]
      omega
    rw [h.split, isMultiplicative_sigma.map_mul_of_coprime hcop0]
    exact dvd_mul_of_dvd_left hsd _
  have hlow : ∀ s ∈ r :: ps, p ≤ s := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hpr
    · exact hpr.trans ((List.pairwise_cons.mp h.ordered).1 s hs).le
  have hmin := h.suffix_floor t (List.cons_ne_nil _ _) hp hlow
  have hmax := h.budget t ha
  cases he : smallTargets a c with
  | none => simp [suffixClosed, not_lt.mpr (hmin.trans hmax), he] at hclosed
  | some es =>
    have hm := smallTargets_cover ha.factorValue_eq ha.factorPrimes t.positive hEd hdvd hPar hMissing he
    exact suffixClosed_false ha ht0 hcop0 hmin hmax hm (he ▸ hclosed)

end OMA.Codex470Simple


namespace OMA.Codex470Simple

open ArithmeticFunction Finset
open Codex470Repeated (Core Power Margins geometric nextPrime nextPrime_bounds firstNonlifting
  smallTargets smallTargets_cover)
open Codex470Interval (weightsOf checkFast checkFast_sound checkCert checkCert_sound checked_lift)
open C2Lift (Cert PS)

abbrev Hints := Core → Option (Margins × ℕ)

def chooseCertificate (hints : Hints) (a : Core) (inherited : Option Margins) : Option Margins :=
  match inherited with
  | some c => some c
  | none => do
    let (c, seedLength) ← hints a
    let weights := weightsOf a.factors
    if checkFast weights c.margin c.gap seedLength then
      some c
    else none

theorem chooseCertificate_sound {hints : Hints} {a : Core} {inherited : Option Margins}
    (ha : a.Valid) (hi : ∀ c, inherited = some c → Cert a.value c.margin c.gap)
    {c : Margins} (h : chooseCertificate hints a inherited = some c) :
    Cert a.value c.margin c.gap := by
  cases inherited with
  | some u =>
    have he : u = c := by simpa [chooseCertificate] using h
    subst c
    exact hi u rfl
  | none =>
    cases hh : hints a with
    | none => simp [chooseCertificate, hh] at h
    | some data =>
      obtain ⟨u, k⟩ := data
      have hxs : checkFast (weightsOf a.factors) u.margin u.gap k = true ∧ u = c := by
        simpa [chooseCertificate, hh, Option.bind, Option.some.injEq] using h
      obtain ⟨hcheck, rfl⟩ := hxs
      have hc := checkFast_sound hcheck
      rw [ha.factorValue_eq]
      exact checked_lift ha.factorPrimes hc

def transferCertificate (a : Core) (p : ℕ) (current : Option Margins) : Option Margins :=
  current.filter fun c ↦ decide (p < firstNonlifting a.properSum c)

theorem transferCertificate_sound {a : Core} {p e : ℕ} {current : Option Margins}
    (ha : a.Valid) (h3 : 3 ∣ a.value) (hp : p.Prime) (ho : Odd p) (hlt : a.largest < p)
    (hc : ∀ c, current = some c → Cert a.value c.margin c.gap)
    {c' : Margins} (h : transferCertificate a p current = some c') :
    Cert (Core.addPower a (Power.ofExponent p e)).value c'.margin c'.gap := by
  cases current with
  | none => simp [transferCertificate] at h
  | some c =>
    have hpfit : p < firstNonlifting a.properSum c := by
      by_contra hh
      simp [transferCertificate, Option.filter, hh] at h
    have he : c = c' := by simpa [transferCertificate, Option.filter, hpfit] using h
    subst c'
    have valid := hc c rfl
    have hg : 0 < c.gap := by
      have hgz := valid.hg
      omega
    have hfit : p * c.gap ≤ a.properSum + 1 - 2 * c.margin := by
      have hle : p ≤ (a.properSum + 1 - 2 * c.margin) / c.gap := by
        unfold firstNonlifting at hpfit
        omega
      exact (Nat.le_div_iff_mul_le hg).mp hle
    have htwice : 2 * c.margin ≤ a.properSum := by
      have hmb := margin_twice_le valid
      rw [← core_proper_sum ha] at hmb
      exact_mod_cast hmb
    have hw : (p : ℤ) * c.gap ≤ PS a.value - 2 * c.margin + 1 := by
      rw [← core_proper_sum ha]
      zify [show 2 * c.margin ≤ a.properSum + 1 by omega] at hfit
      linarith
    have hp3 : (3 : ℤ) ≤ p := by
      have hp2 := hp.two_le
      obtain ⟨k, hk⟩ := ho
      omega
    have hmass := three_proper_mass ha.value_pos h3
    have hpS : 0 ≤ PS a.value := by have := valid.hL; omega
    have hh := mul_le_mul_of_nonneg_right hp3 hpS
    have hL := margin_twice_le valid
    have hOverlap : (a.value : ℤ) + 2 * c.margin ≤ PS a.value + p * PS a.value + 1 := by
      linarith
    rw [addPower_value]
    exact (C2Lift.cert_mul_prime_pow ha.value_pos hp (ha.coprime_larger hp hlt)
      valid hw hOverlap e).1

def Covers (candidates : Option (List ℕ)) (e : ℕ) : Prop :=
  ∀ es, candidates = some es → e ∈ es

def mergeTargets (old fresh : Option (List ℕ)) : Option (List ℕ) :=
  match old, fresh with
  | none, _ => fresh
  | some _, none => old
  | some es, some fs => some (fs.filter es.contains)

theorem covers_merge {old fresh : Option (List ℕ)} {e : ℕ}
    (ho : Covers old e) (hf : Covers fresh e) : Covers (mergeTargets old fresh) e := by
  cases old with
  | none => simpa only [mergeTargets] using hf
  | some es =>
    cases fresh with
    | none => simpa only [mergeTargets] using ho
    | some fs =>
      intro xs hxs
      simp only [mergeTargets, Option.some.injEq] at hxs
      subst xs
      exact List.mem_filter.mpr ⟨hf _ rfl, List.contains_iff_mem.mpr (ho _ rfl)⟩

def narrowTargets (a : Core) (targets : Option (List ℕ)) : Option (List ℕ) :=
  targets.map (·.filter fun e ↦ e % (a.sigma.gcd (2 * a.value)) == 0)

theorem Remainder.narrowCovers {a : Core} {b q e : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    {targets : Option (List ℕ)} (ha : a.Valid) (h : Remainder a b ps f) (t : Target b q e)
    (ht : Covers targets e) : Covers (narrowTargets a targets) e := by
  have hd := prefix_common_dvd (h.coprime ha)
  rw [← h.split, ← ha.sigma_actual] at hd
  have he : a.sigma.gcd (2 * a.value) ∣ e := hd.trans t.divides
  cases targets with
  | none =>
    intro xs hxs
    simp [narrowTargets] at hxs
  | some es =>
    intro xs hxs
    simp only [narrowTargets, Option.map_some, Option.some.injEq] at hxs
    subst xs
    exact List.mem_filter.mpr ⟨ht _ rfl, by simpa [Nat.dvd_iff_mod_eq_zero] using he⟩

def liftTargets (a : Core) (cert : Option Margins) (budget : ℕ) : Option (List ℕ) := do
  let c ← cert
  if allLaterLift a c budget then smallTargets a c else none

theorem Remainder.liftCovers {a : Core} {b q e : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    {cert : Option Margins} (h : Remainder a b ps f) (ha : a.Valid) (t : Target b q e)
    (hc : ∀ c, cert = some c → Cert a.value c.margin c.gap) :
    Covers (liftTargets a cert ((limit - 1) / a.value)) e := by
  intro es hes
  cases he : cert with
  | none => simp [liftTargets, he] at hes
  | some c =>
    cases hL : allLaterLift a c ((limit - 1) / a.value) with
    | false => simp [liftTargets, he, hL] at hes
    | true =>
      have htargets : smallTargets a c = some es := by
        simpa [liftTargets, he, hL] using hes
      let u := (ps.map fun p ↦ p ^ f p).prod
      have hta : Target (a.value * u) q e := by rwa [← h.split]
      have hcop := h.coprime ha
      obtain ⟨he, hd, hm⟩ := hta.bad_of_all_later_lift ha h.three hcop (hc c he) hL
      have hq4 : a.sigma % 4 = 0 → e % 4 = 2 := by
        intro hsg
        apply t.excess_mod_four
        have hsd : 2 ∣ sigma 1 a.value := by
          rw [← ha.sigma_actual, Nat.dvd_iff_mod_eq_zero]
          omega
        rw [h.split, isMultiplicative_sigma.map_mul_of_coprime hcop]
        exact dvd_mul_of_dvd_left hsd _
      exact smallTargets_cover ha.factorValue_eq ha.factorPrimes t.positive he hd hq4 hm htargets

theorem Remainder.targetsClosed_false {a : Core} {b q e least : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    {targets : Option (List ℕ)} (h : Remainder a b ps f) (ha : a.Valid) (t : Target b q e)
    (hne : ps ≠ []) (ho : Odd least) (hlo : ∀ p ∈ ps, least ≤ p) (ht : Covers targets e)
    (hclosed : suffixClosedRough a least (oddFloor least (max 2 (5 - a.powers.length)))
      ((limit - 1) / a.value) targets = true) : False := by
  have hLower := h.suffix_floor t hne ho hlo
  have hUpper := h.budget t ha
  cases he : targets with
  | none => simp [suffixClosedRough, not_lt.mpr (hLower.trans hUpper), he] at hclosed
  | some es =>
    exact suffixClosedRough_false ha h t hne hlo hLower hUpper (ht _ he) (he ▸ hclosed)

def scanPowers (test : Core → Bool) (a : Core) (budget : ℕ) : ℕ → Power → Bool
  | 0, f => decide (budget < f.prime * f.value)
  | fuel + 1, f =>
      if budget < f.prime * f.value then true
      else test (Core.addPower a f) && scanPowers test a budget fuel f.raise

theorem scanPowers_capture {test : Core → Bool} {a : Core} {budget fuel p k e : ℕ}
    (hp : p.Prime) (hke : k ≤ e) (hkfuel : e < k + fuel)
    (hfit : p * p ^ e ≤ budget)
    (hcheck : scanPowers test a budget fuel (Power.ofExponent p k) = true) :
    test (Core.addPower a (Power.ofExponent p e)) = true := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    have hle : p * p ^ k ≤ budget :=
      (Nat.mul_le_mul_left p (Nat.pow_le_pow_right hp.pos hke)).trans hfit
    simp only [scanPowers, Power.ofExponent, not_lt.mpr hle, if_false, Bool.and_eq_true] at hcheck
    by_cases hke' : k = e
    · simpa only [Power.ofExponent, hke'] using hcheck.1
    · have hc : scanPowers test a budget fuel (Power.ofExponent p (k + 1)) = true := by
        rw [← Codex470Repeated.Power.raise_eq]
        exact hcheck.2
      exact ih (by omega) (by omega) hc

def bandCutoff (a : Core) (p budget : ℕ) (cert : Option Margins) : Option ℕ :=
  (cert.filter (bandReady a p budget)).map (through a)

def lastOdd (n : ℕ) : ℕ := n - (n + 1) % 2

theorem lastOdd_bounds {n : ℕ} (hn : 1 ≤ n) :
    Odd (lastOdd n) ∧ lastOdd n ≤ n ∧ n ≤ lastOdd n + 1 := by
  unfold lastOdd
  rw [Nat.odd_iff]
  omega

def scanPrimes (test : ℕ → Core → Option Margins → Bool) (a : Core) (budget : ℕ)
    (cert : Option Margins) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p =>
      if budget < p ^ 2 then true
      else match bandCutoff a p budget cert with
      | some bound =>
        if budget < bound ^ 2 then true
        else match nextPrime (lastOdd bound) with
        | none => false
        | some next => scanPrimes test a budget cert fuel next
      | none =>
        match Codex470Envelope.mayBeAbundant 0 5 budget a.sigma a.value p a.powers.length with
        | none => false
        | some false => true
        | some true =>
          let inherited := transferCertificate a p cert
          scanPowers (test p · inherited) a budget 44 (Power.first p) &&
            match nextPrime p with
            | none => false
            | some next => scanPrimes test a budget cert fuel next

abbrev ReplayCut := Core → Option Margins → Option (List ℕ) → Bool

def visitUsing (hints : Hints) (cut : ReplayCut) : ℕ → Core → Option Margins → Option (List ℕ) → Bool
  | 0, _, _, _ => false
  | fuel + 1, a, inherited, targets =>
      if cut a inherited targets then true
      else if 2 * a.value ≤ a.sigma || a.value ≥ limit then true
      else
        let narrowed := narrowTargets a targets
        if narrowed.any List.isEmpty then true
        else
          let budget := (limit - 1) / a.value
          let cert := chooseCertificate hints a inherited
          checkCoreKnown a cert budget narrowed &&
            match nextPrime a.largest with
            | none => false
            | some next =>
              let combined := mergeTargets narrowed (liftTargets a cert budget)
              suffixClosedRough a next (oddFloor next (max 2 (5 - a.powers.length))) budget combined ||
                scanPrimes (fun _ child newCert ↦ visitUsing hints cut fuel child newCert combined)
                  a budget cert 65536 next

def visit (hints : Hints) : ℕ → Core → Option Margins → Option (List ℕ) → Bool :=
  visitUsing hints (fun _ _ _ ↦ false)

theorem powerExponent_lt_45 {r e : ℕ} (hr : 3 ≤ r) (hsize : r ^ e < limit) : e < 45 := by
  by_contra! h
  have h3 : (3 : ℕ) ^ 45 ≤ r ^ 45 := Nat.pow_le_pow_left hr _
  have he : r ^ 45 ≤ r ^ e := Nat.pow_le_pow_right (by omega) h
  have hh : limit ≤ (3 : ℕ) ^ 45 := by decide
  exact (not_lt_of_ge (hh.trans (h3.trans he))) hsize

theorem scanPrimes_capture {a : Core} {b q e r p fuel : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    {test : ℕ → Core → Option Margins → Bool} {cert : Option Margins}
    (ha : a.Valid) (h : Remainder a b (r :: ps) f) (t : Target b q e)
    (hp2 : 2 ≤ p) (hodd : Odd p) (hpr : p ≤ r)
    (hvalid : ∀ c, cert = some c → Cert a.value c.margin c.gap)
    (hcheck : scanPrimes test a ((limit - 1) / a.value) cert fuel p = true) :
    test r (Core.addPower a (Power.ofExponent r (f r))) (transferCertificate a r cert) = true := by
  have hr := h.primes r (by simp)
  have hq := h.prime_below_q (p := r) t (by simp)
  let budget := (limit - 1) / a.value
  have hfit : r * r ^ f r ≤ budget := by
    have hb := h.budget t ha
    simp only [List.map_cons, List.prod_cons] at hb
    have ht : 0 < (ps.map fun p ↦ p ^ f p).prod := h.next.tail_pos
    calc
      _ ≤ q * r ^ f r := Nat.mul_le_mul_right _ hq.le
      _ ≤ q * (r ^ f r * (ps.map fun p ↦ p ^ f p).prod) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ht)
      _ ≤ budget := by simpa only [mul_comm q] using hb
  have hr3 : 3 ≤ r := by
    have ht := hr.1.two_le
    obtain ⟨i, hi⟩ := hr.2.1
    omega
  have hexp : f r < 45 := by
    apply powerExponent_lt_45 hr3
    have hpow := (Nat.le_mul_of_pos_left (r ^ f r) hr.1.pos).trans hfit
    have hlim : budget ≤ limit - 1 := Nat.div_le_self _ _
    exact (hpow.trans hlim).trans_lt (by decide : limit - 1 < limit)
  induction fuel generalizing p with
  | zero => simp [scanPrimes] at hcheck
  | succ fuel ih =>
    have hpfit : p ^ 2 ≤ budget := by
      rw [pow_two]
      exact (Nat.mul_le_mul hpr (hpr.trans (Nat.le_self_pow (by have := hr.2.2.2; omega) r))).trans hfit
    have hlow : ∀ z ∈ r :: ps, p ≤ z := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hpr
      · exact hpr.trans ((List.pairwise_cons.mp h.ordered).1 s hs).le
    change scanPrimes test a budget cert (fuel + 1) p = true at hcheck
    rw [scanPrimes, if_neg (not_lt_of_ge hpfit)] at hcheck
    cases hcut : bandCutoff a p budget cert with
    | none =>
      simp only [hcut] at hcheck
      cases hen : Codex470Envelope.mayBeAbundant 0 5 budget a.sigma a.value p a.powers.length with
      | none => simp [hen] at hcheck
      | some ans =>
        have hans := h.envelope_true t ha hp2 hodd (List.cons_ne_nil _ _) hlow hen
        subst ans
        simp only [hen, Bool.and_eq_true] at hcheck
        by_cases he : p = r
        · subst p
          have hpowers := hcheck.1
          rw [Codex470Repeated.Power.first_eq] at hpowers
          exact scanPowers_capture hr.1 hr.2.2.2 (by omega) hfit hpowers
        · cases hn : nextPrime p with
          | none => simp [hn] at hcheck
          | some s =>
            have hs := nextPrime_bounds hn
            have hrlo : p + 2 ≤ r := by
              obtain ⟨u, hu⟩ := hodd
              obtain ⟨v, hv⟩ := hr.2.1
              omega
            have hmod : r % 2 = p % 2 := (Nat.odd_iff.mp hr.2.1).trans (Nat.odd_iff.mp hodd).symm
            have hsodd : Odd s := Nat.odd_iff.mpr (hs.2.2.1.trans (Nat.odd_iff.mp hodd))
            have hsle : s ≤ r := hs.2.2.2 r hr.1 hrlo hmod
            exact ih hs.1.two_le hsodd hsle (by simpa only [hn] using hcheck.2)
    | some bound =>
      obtain ⟨c, hc, hready, rfl⟩ :
          ∃ c, cert = some c ∧ bandReady a p budget c = true ∧ through a c = bound := by
        cases hc : cert with
        | none => simp [bandCutoff, hc] at hcut
        | some c =>
          cases hr : bandReady a p budget c with
          | false => simp [bandCutoff, hc, hr] at hcut
          | true =>
            refine ⟨c, rfl, hr, ?_⟩
            simpa [bandCutoff, hc, hr] using hcut
      have hp3 : 3 ≤ p := by
        obtain ⟨k, hk⟩ := hodd
        omega
      have hrgt : through a c < r := by
        by_contra! hle
        exact h.band_false ha t (hvalid c hc) hodd hp3 hpr hle hready
      have hbound : p ≤ through a c := by
        simp only [bandReady, Bool.and_eq_true, decide_eq_true_eq] at hready
        exact hready.1.2.1
      have hrfit : r ^ 2 ≤ budget := by
        rw [pow_two]
        exact (Nat.mul_le_mul_left r (Nat.le_self_pow (by have := hr.2.2.2; omega) r)).trans hfit
      have hpow : (through a c) ^ 2 ≤ budget :=
        (Nat.pow_le_pow_left hrgt.le _).trans hrfit
      simp only [hcut, not_lt.mpr hpow, if_false] at hcheck
      let last := lastOdd (through a c)
      have hlast := lastOdd_bounds (show 1 ≤ through a c by omega)
      cases hn : nextPrime last with
      | none =>
        change (match nextPrime last with
          | none => false
          | some next => scanPrimes test a budget cert fuel next) = true at hcheck
        simp only [hn, Bool.false_eq_true] at hcheck
      | some s =>
        have hs := nextPrime_bounds hn
        have hrlo : last + 2 ≤ r := by
          obtain ⟨u, hu⟩ := hlast.1
          obtain ⟨v, hv⟩ := hr.2.1
          dsimp [last] at hu ⊢
          omega
        have hmod : r % 2 = last % 2 :=
          (Nat.odd_iff.mp hr.2.1).trans (Nat.odd_iff.mp hlast.1).symm
        have hsodd : Odd s := Nat.odd_iff.mpr (hs.2.2.1.trans (Nat.odd_iff.mp hlast.1))
        have hsle : s ≤ r := hs.2.2.2 r hr.1 hrlo hmod
        exact ih hs.1.two_le hsodd hsle (by simpa only [show lastOdd (through a c) = last from rfl, hn] using hcheck)

def SimpleReplaySound (a : Core) (inherited : Option Margins) (targets : Option (List ℕ)) : Prop :=
  ∀ {b q e : ℕ} {ps : List ℕ} {f : ℕ → ℕ}, a.Valid → Remainder a b ps f → Target b q e →
    (∀ c, inherited = some c → Cert a.value c.margin c.gap) → Covers targets e → False

theorem visitUsing_false {hints : Hints} {cut : ReplayCut} {a : Core} {inherited : Option Margins}
    {b q e fuel : ℕ} {ps : List ℕ} {f : ℕ → ℕ} {targets : Option (List ℕ)}
    (cutSound : ∀ a inherited targets, cut a inherited targets = true →
      SimpleReplaySound a inherited targets)
    (ha : a.Valid) (h : Remainder a b ps f) (t : Target b q e)
    (hfuel : ps.length < fuel)
    (hinherited : ∀ c, inherited = some c → Cert a.value c.margin c.gap)
    (htargets : Covers targets e) (hcheck : visitUsing hints cut fuel a inherited targets = true) : False := by
  induction fuel generalizing a inherited ps targets with
  | zero => omega
  | succ fuel ih =>
    by_cases hskip : cut a inherited targets = true
    · exact cutSound a inherited targets hskip ha h t hinherited htargets
    let budget := (limit - 1) / a.value
    let cert := chooseCertificate hints a inherited
    have hc : ∀ c, cert = some c → Cert a.value c.margin c.gap :=
      fun _ hh ↦ chooseCertificate_sound ha hinherited hh
    have hdef := h.deficient t ha
    have ham : a.value ≤ b := Nat.le_of_dvd (by have := t.core; omega) h.core_dvd
    have hlim : a.value < limit := ham.trans_lt
      ((Nat.le_mul_of_pos_right b t.primeQ.pos).trans_lt t.size)
    let narrowed := narrowTargets a targets
    have hnarrow := h.narrowCovers ha t htargets
    have hnonempty : narrowed.any List.isEmpty = false := by
      cases hn : narrowed with
      | none => rfl
      | some xs =>
        have hm := hnarrow xs hn
        cases xs with
        | nil => simp at hm
        | cons x xs => rfl
    have hcut0 : cut a inherited targets = false := Bool.eq_false_iff.mpr hskip
    simp only [visitUsing, hcut0, not_le.mpr hdef, not_le.mpr hlim, decide_false, Bool.false_or,
      Bool.false_eq_true, if_false, show (narrowTargets a targets).any List.isEmpty = false from hnonempty,
      Bool.and_eq_true] at hcheck
    change checkCoreKnown a cert budget narrowed = true ∧ _ at hcheck
    obtain ⟨hterminal, hbranch⟩ := hcheck
    cases ps with
    | nil =>
      have he : b = a.value := by simpa using h.split
      subst b
      have hbudget : q ≤ budget := by simpa using h.budget t ha
      exact checkCoreKnown_false ha t hbudget hc hnarrow hterminal
    | cons r ps =>
      cases hn : nextPrime a.largest with
      | none => simp [hn] at hbranch
      | some next =>
        have hnext := nextPrime_bounds hn
        have hr := h.primes r (by simp)
        have halodd : Odd a.largest := by
          cases hal : a.powers with
          | nil => exact (ha.nonempty hal).elim
          | cons p rest =>
            simpa [Core.largest, hal] using (ha.validPowers p (by simp [hal])).odd
        have hnextOdd : Odd next :=
          Nat.odd_iff.mpr (hnext.2.2.1.trans (Nat.odd_iff.mp halodd))
        have hrlo : a.largest + 2 ≤ r := by
          obtain ⟨i, hi⟩ := halodd
          obtain ⟨j, hj⟩ := hr.2.1
          have := hr.2.2.1
          omega
        have hrle : next ≤ r :=
          hnext.2.2.2 r hr.1 hrlo ((Nat.odd_iff.mp hr.2.1).trans (Nat.odd_iff.mp halodd).symm)
        let combined := mergeTargets narrowed (liftTargets a cert budget)
        have hcombined : Covers combined e := covers_merge hnarrow (h.liftCovers ha t hc)
        let test := fun (_ : ℕ) (child : Core) (c : Option Margins) ↦ visitUsing hints cut fuel child c combined
        have hm : (suffixClosedRough a next (oddFloor next (max 2 (5 - a.powers.length))) budget combined ||
            scanPrimes test a budget cert 65536 next) = true := by
          simpa only [hn] using hbranch
        simp only [Bool.or_eq_true] at hm
        rcases hm with hclose | hscan
        · have hall : ∀ p ∈ r :: ps, next ≤ p := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hs
            · exact hrle
            · exact hrle.trans ((List.pairwise_cons.mp h.ordered).1 s hs).le
          exact h.targetsClosed_false ha t (List.cons_ne_nil _ _) hnextOdd hall hcombined hclose
        · have hp := scanPrimes_capture ha h t hnext.1.two_le hnextOdd hrle hc hscan
          have hpow := ofExponent_valid (e := f r) hr.1 hr.2.1 (by have := hr.2.2.2; omega)
          have hnxt := addPower_valid ha hpow hr.2.2.1
          refine ih hnxt h.next (by simp at hfuel ⊢; omega) ?_ hcombined hp
          intro c hcer
          exact transferCertificate_sound ha h.three hr.1 hr.2.1 hr.2.2.1 hc hcer

theorem visit_false {hints : Hints} {a : Core} {inherited : Option Margins}
    {b q e fuel : ℕ} {ps : List ℕ} {f : ℕ → ℕ} {targets : Option (List ℕ)}
    (ha : a.Valid) (h : Remainder a b ps f) (t : Target b q e) (hfuel : ps.length < fuel)
    (hinherited : ∀ c, inherited = some c → Cert a.value c.margin c.gap)
    (htargets : Covers targets e) (hcheck : visit hints fuel a inherited targets = true) : False :=
  visitUsing_false (fun _ _ _ hcut ↦ by contradiction) ha h t hfuel hinherited htargets hcheck

end OMA.Codex470Simple


namespace OMA.Codex470Simple

open ArithmeticFunction Finset
open Codex470Repeated (Core Power geometric)

def threeCore (e : ℕ) : Core := ⟨3 ^ e, geometric 3 e, [Power.ofExponent 3 e]⟩

theorem threeCore_valid {e : ℕ} (he : 0 < e) : (threeCore e).Valid := by
  refine ⟨by simp [threeCore], by simp [threeCore], ?_, by simp [threeCore, Power.ofExponent],
    by simp [threeCore, Power.ofExponent]⟩
  intro f hf
  simp only [threeCore, List.mem_singleton] at hf
  subst f
  exact ofExponent_valid (by decide) (by decide) he

theorem Target.initial_remainder {b q e : ℕ} (t : Target b q e) :
    ∃ ps : List ℕ, Remainder (threeCore (b.factorization 3)) b ps b.factorization ∧
      0 < b.factorization 3 ∧ b.factorization 3 < 45 := by
  let L := b.primeFactors.sort (· ≤ ·)
  have hb0 : b ≠ 0 := by have := t.core; omega
  have h3 : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, t.three, hb0⟩
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hL : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and hnd).imp (fun {a b} hh ↦ lt_of_le_of_ne hh.1 hh.2)
  have hmem : ∀ p, p ∈ L ↔ p ∈ b.primeFactors := fun p ↦ Finset.mem_sort (a := p) _
  have hfp : ∀ p ∈ L, p.Prime ∧ Odd p ∧ 3 ≤ p ∧ 1 ≤ b.factorization p := by
    intro p hp
    have hh := (hmem p).mp hp
    have hd := Nat.dvd_of_mem_primeFactors hh
    have hpr := Nat.prime_of_mem_primeFactors hh
    have ho : Odd p := by
      apply hpr.odd_of_ne_two
      intro he
      rw [he] at hd
      exact (Nat.not_even_iff_odd.mpr t.odd_b) (even_iff_two_dvd.mpr hd)
    have hp2 := hpr.two_le
    refine ⟨hpr, ho, ?_, (hpr.dvd_iff_one_le_factorization hb0).mp hd⟩
    obtain ⟨i, hi⟩ := ho
    omega
  have hs : ∃ ps : List ℕ, L = 3 :: ps := by
    have hm := (hmem 3).mpr h3
    cases he : L with
    | nil => simp [he] at hm
    | cons p ps =>
      obtain ⟨hp, hpO, hp3, _⟩ := hfp p (by simp [he])
      rw [he] at hm hL
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨ps, rfl⟩
      · have := (List.pairwise_cons.mp hL).1 3 hm
        omega
  obtain ⟨ps, hps⟩ := hs
  have hepos : 0 < b.factorization 3 := (hfp 3 (by simp [hps])).2.2.2
  have hthree : 3 ∣ (threeCore (b.factorization 3)).value :=
    dvd_pow_self 3 (by omega)
  have hprod := Nat.prod_factorization_pow_eq_self hb0
  have hfin : L.toFinset = b.primeFactors := by ext p; simp only [List.mem_toFinset, hmem]
  rw [Finsupp.prod, Nat.support_factorization, ← hfin,
    ← prod_map_eq_finset_prod_of_nodup hnd, hps, List.map_cons, List.prod_cons] at hprod
  have hsz : 3 ^ b.factorization 3 < limit := by
    have hd := Nat.ordProj_dvd b 3
    have hb : 0 < b := by have := t.core; omega
    exact (Nat.le_of_dvd hb hd).trans_lt ((Nat.le_mul_of_pos_right b t.primeQ.pos).trans_lt t.size)
  refine ⟨ps, ⟨hthree, (List.pairwise_cons.mp (hps ▸ hL)).2, ?_, ?_, ?_⟩,
    hepos, powerExponent_lt_45 (by decide) hsz⟩
  · intro p hp
    obtain ⟨hr, ho, _, hf⟩ := hfp p (by rw [hps]; exact List.mem_cons_of_mem _ hp)
    exact ⟨hr, ho, (List.pairwise_cons.mp (hps ▸ hL)).1 p hp, hf⟩
  · simpa only [threeCore] using hprod.symm
  · have hl := Finset.length_sort (s := b.primeFactors) (r := (· ≤ ·))
    change L.length = b.primeFactors.card at hl
    rw [hps, List.length_cons] at hl
    simpa [threeCore, Nat.add_comm] using (show 4 ≤ ps.length + 1 by rw [hl]; exact t.supports)

theorem minPrimeProduct {ps : List ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ ps, 3 ≤ p ∧ 1 ≤ f p) : 3 ^ ps.length ≤ (ps.map fun p ↦ p ^ f p).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (hp.1.trans (Nat.le_self_pow (by omega) p))
      (ih (fun r hr ↦ h r (by simp [hr])))

theorem Remainder.fuel_ok {a : Core} {b q e : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Remainder a b ps f) (ha : a.Valid) (t : Target b q e) : ps.length < 45 := by
  apply powerExponent_lt_45 (r := 3) (by decide)
  have hlo : 3 ^ ps.length ≤ (ps.map fun p ↦ p ^ f p).prod := by
    apply minPrimeProduct
    intro p hp
    have hpr := h.primes p hp
    refine ⟨?_, hpr.2.2.2⟩
    have := hpr.1.two_le
    obtain ⟨i, hi⟩ := hpr.2.1
    omega
  have hnb : (ps.map fun p ↦ p ^ f p).prod ≤ b := by
    rw [h.split]
    exact Nat.le_mul_of_pos_left _ ha.value_pos
  exact (hlo.trans hnb).trans_lt ((Nat.le_mul_of_pos_right b t.primeQ.pos).trans_lt t.size)

def checkRoot (hints : Hints) : Bool :=
  (List.range 44).all fun e ↦ visit hints 45 (threeCore (e + 1)) none none

theorem target_false_of_checkRoot {b q e : ℕ} {hints : Hints} (t : Target b q e)
    (hcheck : checkRoot hints = true) : False := by
  obtain ⟨ps, hs, he, hle⟩ := t.initial_remainder
  have hv := threeCore_valid he
  have hi : b.factorization 3 - 1 ∈ List.range 44 := List.mem_range.mpr (by omega)
  have hr := List.all_eq_true.mp hcheck (b.factorization 3 - 1) hi
  rw [Nat.sub_add_cancel he] at hr
  exact visit_false hv hs t (hs.fuel_ok hv t) (fun _ h ↦ by contradiction) (fun _ h ↦ by contradiction) hr

end OMA.Codex470Simple

namespace OMA.Codex470Simple
open Finset ArithmeticFunction

/-- The hypotheses of the simple-final-prime leaf give a `Target`. -/
theorem target_of_leaf (b q : ℕ) (bp : 1 < b) (hp : q.Prime) (q3 : 3 ≤ q) (cop : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q)
    (size : b*q < 10^21) (odd : Odd (b*q)) (abundant : (b*q).Abundant)
    (primitive : ∀ d ∈ (b*q).properDivisors, d.Deficient) (three : 3 ∣ b*q)
    (covered : ¬ ((b*q).primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x)))
    (missing : ¬ ∃ s ⊆ b.divisors,
      (∑ d ∈ s, (d : ℤ)) = (sigma 1 (b*q) : ℤ) - 2*((b*q : ℕ) : ℤ))
    (divides : ((Nat.gcd (sigma 1 b) (2*b) : ℕ) : ℤ) ∣ (sigma 1 (b*q) : ℤ) - 2*((b*q : ℕ) : ℤ))
    (positive : 0 < (sigma 1 (b*q) : ℤ) - 2*((b*q : ℕ) : ℤ))
    (noInterval : ∀ L g : ℤ, 1 ≤ L → 1 ≤ g →
      (2*g+1)*(2*L+8*g+8) ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) →
      2 ≤ (b : ℤ) - (∑ d ∈ b.properDivisors, (d : ℤ)) →
      (∀ y : ℤ, L ≤ y → y ≤ (∑ d ∈ b.properDivisors, (d : ℤ)) - L →
        ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = y) →
      (∀ k : ℤ, 0 ≤ k → k < (∑ d ∈ b.properDivisors, (d : ℤ)) →
        ∃ i : ℤ, (∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ k-g < i ∧ i ≤ k) →
      (sigma 1 (b*q) : ℤ) - 2*((b*q : ℕ) : ℤ) < L ∧ ((Nat.gcd (sigma 1 b) (2*b) : ℕ) : ℤ) < L) :
    ∃ e : ℕ, Target b q e := by
  set E : ℤ := (sigma 1 (b*q) : ℤ) - 2*((b*q : ℕ) : ℤ) with hE
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = E := ⟨E.toNat, Int.toNat_of_nonneg positive.le⟩
  have b0 : b ≠ 0 := by omega
  have three_b : 3 ∣ b := by
    rcases (Nat.prime_three.dvd_mul).mp three with h | h
    · exact h
    · have q_eq : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
      obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
      have plt := largest p (Nat.mem_primeFactors.mpr ⟨pp, pd, b0⟩)
      have p2 : p = 2 := by have := pp.two_le; omega
      subst p2
      obtain ⟨c, hc⟩ := pd.mul_right q
      have := Nat.odd_iff.mp odd
      omega
  have card : (b*q).primeFactors.card = b.primeFactors.card + 1 := by
    rw [Nat.Coprime.primeFactors_mul cop, Finset.card_union_of_disjoint cop.disjoint_primeFactors,
      hp.primeFactors, Finset.card_singleton]
  refine ⟨e, ⟨bp, hp, q3, cop, largest, size, odd, abundant, primitive, three_b, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have := not_or.mp covered |>.1
    omega
  · have : (0 : ℤ) < e := by rw [he]; exact positive
    exact_mod_cast this
  · have : (sigma 1 (b*q) : ℤ) = 2 * ((b*q : ℕ) : ℤ) + e := by rw [he, hE]; ring
    exact_mod_cast this
  · rintro ⟨s, hs, hsum⟩
    refine missing ⟨s, hs, ?_⟩
    rw [← he, ← hsum]
    push_cast
    rfl
  · exact Int.natCast_dvd_natCast.mp (by rw [he]; exact divides)
  · intro L g c h2
    have := noInterval L g c.hL c.hg c.size h2 c.central c.gap
    rw [he]
    exact this

end OMA.Codex470Simple

namespace OMA.Codex470Simple

theorem leaf_of_checkRoot {hints : Hints} (hcheck : checkRoot hints = true) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1.H2 := by
  intro b q bp hp q3 cop largest
  dsimp only
  intro size odd abundant primitive three covered missing divides positive noInterval
  obtain ⟨e, he⟩ := target_of_leaf b q bp hp q3 cop largest size odd abundant primitive three
    covered missing divides positive noInterval
  exact (target_false_of_checkRoot he hcheck).elim

end OMA.Codex470Simple

namespace OMA.Codex470Simple

open Codex470Repeated (Core Power)

def checkSmallPrime (hints : Hints) (e p : ℕ) : Bool :=
  (List.range 44).all fun k ↦
    visit hints 44 (Core.addPower (threeCore e) (Power.ofExponent p (k + 1))) none none

def checkLargePrimes (hints : Hints) (e : ℕ) : Bool :=
  let a := threeCore e
  scanPrimes (fun _ child c ↦ visit hints 44 child c none) a ((limit - 1) / a.value) none 65536 11

def checkRootSplit (hints : Hints) : Bool :=
  (List.range 44).all fun e ↦
    checkSmallPrime hints (e + 1) 5 && checkSmallPrime hints (e + 1) 7 &&
      checkLargePrimes hints (e + 1)

theorem target_false_of_checkRootSplit {b q e : ℕ} {hints : Hints} (t : Target b q e)
    (hc : checkRootSplit hints = true) : False := by
  obtain ⟨ps, hs, hepos, helim⟩ := t.initial_remainder
  obtain ⟨r, rs, rfl⟩ : ∃ r rs, ps = r :: rs := by
    cases ps with
    | nil =>
      have hcount := hs.support
      simp [threeCore] at hcount
    | cons r rs => exact ⟨r, rs, rfl⟩
  let j := b.factorization 3
  let f := b.factorization
  let a := threeCore j
  have ha : a.Valid := threeCore_valid hepos
  have hex := List.all_eq_true.mp hc (j - 1) (List.mem_range.mpr (by dsimp [j]; omega))
  rw [Nat.sub_add_cancel hepos] at hex
  simp only [Bool.and_eq_true] at hex
  have hr := hs.primes r (by simp)
  have hpreq : a.largest = 3 := rfl
  have hrgt : 3 < r := hpreq ▸ hr.2.2.1
  have hfreq : f r < 45 := by
    apply powerExponent_lt_45 (r := r) (by omega)
    have hpow := Nat.ordProj_dvd b r
    have hbp : 0 < b := by have := t.core; omega
    exact (Nat.le_of_dvd hbp hpow).trans_lt
      ((Nat.le_mul_of_pos_right b t.primeQ.pos).trans_lt t.size)
  have he : 1 ≤ f r := hr.2.2.2
  have hcap : f r - 1 ∈ List.range 44 := List.mem_range.mpr (by omega)
  have hnext : (Core.addPower a (Power.ofExponent r (f r))).Valid :=
    addPower_valid ha (ofExponent_valid hr.1 hr.2.1 he) hr.2.2.1
  have hrest : rs.length < 44 := by
    have h := hs.fuel_ok ha t
    simp only [List.length_cons] at h
    omega
  have hv : visit hints 44 (Core.addPower a (Power.ofExponent r (f r))) none none = true := by
    by_cases h5 : r = 5
    · have h5true := hex.1.1
      unfold checkSmallPrime at h5true
      have h5c := List.all_eq_true.mp h5true (f r - 1) hcap
      rw [Nat.sub_add_cancel he] at h5c
      simpa only [h5] using h5c
    by_cases h7 : r = 7
    · have h7true := hex.1.2
      unfold checkSmallPrime at h7true
      have h7c := List.all_eq_true.mp h7true (f r - 1) hcap
      rw [Nat.sub_add_cancel he] at h7c
      simpa only [h7] using h7c
    have hr11 : 11 ≤ r := by
      by_contra! hr11
      have hodd := Nat.odd_iff.mp hr.2.1
      have h9 : r = 9 := by omega
      exact (show ¬ Nat.Prime 9 by decide) (h9 ▸ hr.1)
    have ht := hex.2
    unfold checkLargePrimes at ht
    exact scanPrimes_capture ha hs t (p := 11) (test := fun _ child c ↦ visit hints 44 child c none)
      (by decide) (by decide) hr11 (fun _ h ↦ by contradiction) ht
  exact visit_false hnext hs.next t hrest (fun _ h ↦ by contradiction)
    (fun _ h ↦ by contradiction) hv

theorem leaf_of_checkRootSplit {hints : Hints} (hc : checkRootSplit hints = true) :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1.H2 := by
  intro b q bp hp q3 cop largest
  dsimp only
  intro size odd abundant primitive three covered missing divides positive noInterval
  obtain ⟨e, he⟩ := target_of_leaf b q bp hp q3 cop largest size odd abundant primitive three
    covered missing divides positive noInterval
  exact (target_false_of_checkRootSplit he hc).elim

end OMA.Codex470Simple

namespace OMA.Codex470Simple

open Codex470Repeated (Core Margins)

structure CertifiedSimpleShard where
  core : Core
  inherited : Option Margins
  targets : Option (List ℕ)
  sound : SimpleReplaySound core inherited targets

def cutAtSimpleShard (find : ℕ → Option CertifiedSimpleShard) : ReplayCut := fun a c targets ↦
  (find a.value).any fun entry ↦ decide
    (entry.core = a ∧ entry.inherited = c ∧ entry.targets = targets)

theorem cutAtSimpleShard_sound {find : ℕ → Option CertifiedSimpleShard} {a : Core}
    {inherited : Option Margins} {targets : Option (List ℕ)}
    (h : cutAtSimpleShard find a inherited targets = true) :
    SimpleReplaySound a inherited targets := by
  cases hfind : find a.value with
  | none => simp [cutAtSimpleShard, hfind] at h
  | some entry =>
    have hkey : entry.core = a ∧ entry.inherited = inherited ∧ entry.targets = targets := by
      simpa [cutAtSimpleShard, hfind] using h
    rw [← hkey.1, ← hkey.2.1, ← hkey.2.2]
    intro b q e ps f valid remainder target kept cover
    exact entry.sound valid remainder target kept cover

theorem simpleReplaySound_of_check {hints : Hints} {find : ℕ → Option CertifiedSimpleShard}
    {a : Core} {inherited : Option Margins} {targets : Option (List ℕ)}
    (h : visitUsing hints (cutAtSimpleShard find) 45 a inherited targets = true) :
    SimpleReplaySound a inherited targets := by
  intro b q e ps f valid remainder target kept cover
  exact visitUsing_false (fun _ _ _ hc ↦ cutAtSimpleShard_sound hc)
    valid remainder target (remainder.fuel_ok valid target) kept cover h

end OMA.Codex470Simple

namespace OMA.Codex470Simple

open Codex470Repeated (Core Margins)

private def mixHintKey (x salt : Nat) : Nat :=
  let base := 2 ^ 64
  let z := ((Nat.xor (x % base) (x / base)) + salt * 0x9e3779b97f4a7c15) % base
  let z := (Nat.xor z (z >>> 30) * 0xbf58476d1ce4e5b9) % base
  let z := (Nat.xor z (z >>> 27) * 0x94d049bb133111eb) % base
  Nat.xor z (z >>> 31)

private def packedHintWord (a : Array Nat) (width i : Nat) : Nat :=
  (a[i / 512]?.getD 0 >>> (width * (i % 512))) % (2 ^ width)

private def packedHintDisplacements : Array Nat := #[
  0x8700240011001e00250051005f005f004600250001005e00040040002200250005000300050020005e001200100012002d00080009001e001000020011000c0000000c000b000d00010001001300000002000300040001000600910003002c000a0001000600010014000300000002006f000f000100240035006d000100010004000f0002000200200004003a007e0067001a000d00220001001f00380004001b0069000100070002000500c50002007f001c002800040002001200b4000e004200da0002002b00040004000900090010006e0004000e000600020005000200080010000e00660003001e007d0003000e000200090000000a0063004500100006002200040003000b0004001c005d0004003e00950006001400050005000500030008000200140004000000340001003c0004000100020001000a0001002b004c0002001400010002000000010008000800100001000300040006002400050008000500010004000b0001000500010001002f000d0017006b00010004013f00090012000c0003000300010001006000000002002d0021000100010002000700230011004b000a0001000100010006002f0002000f000100010002001e0001000500280014000c0006000100120012001d0001004e001b002e008c0008000500030001001a00020005000200020014000200010002000300030002000a00070005006500030001004b00010005002c00070004002e0006000100030003004800030016000900090003000100310026000100040001001b00160005000000010000000e000b000b00760002002700020026002d000200010003001f000a000b0014000b00010012000100740002000400280031000100010002000200a0000b00020005002000170024004d002b000500190055004d0008006700030001000900040005001f00fd0000003d00040024009f006f00010006001c002800010002002c0005001600090013000201040002004a00010005000a00040022001b000200b9001b002e00010042002100150004001a0008005900100001002f000800040002001100750034002c000f0047001100050024000e001a00040011000e0033006900050019000200110001000e0001001d00e70006000d0031000100430009002e001b00010006004d001a000100380001001b001d000100010047000600520002002c0067002f000f0093005b00110008007000210009000600020003000d000200340043001d000a006e00060001002e004300040002000a00480015006c0037000800030075000500070054000e0008000e0003003e00030006008100010001001300500000000200010003001b001b0008000200150021005f00050024000200230036000b001b00050021000100020061000b000b0012007600340033,
  0x1e000b0007002c0015001100010019000b003000010001000400210028000b0022000200010002001700c8000d002100060005000c0013003a00430008000100010013000100910023000c001d0002001a0002001900130004002d00160011000d0008000200650012000100010004007f0002003b00030019000600010009000f0001001a001d0002001e00120006001c00130009000e00050005005000010003000200150001000200050007003d0026002300080008003b0009001c004d002f001d000d0003002b0001001f003c00260049000100010001001400020002000700060004004100070002005f00120001005f0002003e0001001a0023001d001f000800040004002900060001000a0001000300020047000b000500030016000b00020124009a003c009a000c000600470012001a000100ad00010009000100010010002a000d001d0001001c003a00090012000b001f0002003a0006000e000100130015005900300013000f000f000a000c00010003003c00290005006600040002002c0005001f00a0000300110025002b0014002700000004001100ec0003001d00100035000100070012001f000100dd00020024000600030003000700140001001900070003000e0002005d001a000400150002000000010077002a005c0007002e000800050016001100060013000c0001001300020004001d00720002000100500039002e002400030008000d0018000900100016000a002000150007001900060027006b000100540008005d00070014000c000100080002000f001f0015006e0006000900380008001c0002000d00350015001b00120004004b001e0014000200010051000b0005007300060007004500030001000c0001000f00080025000800030059002b003b0003001700100001000d000900050040001a011d0001000c00280033000200410007000600130002001d00050001000e002f000100440005000200040001002c000d0018001a001400010004007a0012001c0055000300410003002b000900070014001200070001000000010000003e000200050001000a001700630001000c0023000100030106001c000e000200410037000c003900030011006a0050000d000a00050006002a000a001000070067000c00390019000c003700060001000a007600100002002f0001000a000d00ba0014000a000f00010054002f0001000b0016004600530012000800200004000c000e000e006d0022004f0006002500840009001b00040003000f0001003b0006000d001b0001002500020003000100090001001b000400190001001900220010000d00a000080001000200090014000d0002000c0001002b005f00010002000a005d007c003900170011000b0003001900030041001f006000430004001600140007,
  0x200bc001d0004001c002f004d000300140022000a000200040001001c0001002a0008001100420002000b0014002a007c0004001700010007005d0043000d00680008006b0000000200030042000100010061000d000400e7001a0002007e0020000900070005003f0000008800840017005a002f0022000f007000020036000300040081002c0005000c001d0008002c000200010001000700080004002b000200ae00020007000100690002000c00040047003400000089000d001500f2003d003e002500020006002400010002003600100006001a000d003400020006003300010006006f00050027000900020033002c000200020028001f000200280006000100010001000d0019003d0002002500630051000c0045004e005c0003002c00030112001500010028001200420001001600030009003800180006009e002200090002000e00650002000200010004002a0023000c0008001a000400850001001b001a001600020005005500040007002c00020030001a00030000000800200004000100020030001800d60005001100c900080006002a003a00040006000600040004000800020017002200040041008e000100020008000200af00040014005c0006000600010002002d0002002000050004001e000e004b000100770009004600010081000400010051000e00020005001e001100960017000500070004000700450008002600380002000300860009000e002a001500050047002600010002004f008d0002001100060001000200030009000200020002000800010001001c00140001004300010013000100040009000400010019001e0001003400e200190002002c0001001d001d0073000300020008001e00030001000100020008009b0067001b00050068000200210001000b00030008000400010008000a0014000500130004000200040002000900090006000700200022000500240026000600230001000000070001007e0061000e001a003400030003005d0001000100100003001400150027001600010001000f005200020009001e0014000200050085003100010002001400090042000b00000006001a003600530003000c005c008a0001000300130003002700020074000100040039000b00010016009600680006005e00230005000500010005001f00010041003000120007000200060001001b0025000a0045000f0013002000010011000500620010000c000300050004001a00070047000800140003002e0001000300060008008b001e000400010049001600060002000300090002005c002400380035000a000c005a0001000100070008004e000b0001000500050006001200010012000300010007000200fc00020009000400090037000200030007000200180002003c0002000f001d004b001f,
  0x20005001100170061002c00010166002a0082004d0067000a007600b500160003000300120006000f0081000100020003004b00800006000400150003000300030002000e00c7003000160007001d00010001005c00000077003a001e00390006000d00230003003600030009002d002d000a0056000d0004003200240004000300570004000800020097000600740007000100880001001d008a000a000600ac00010001003b0018003f006c00410053003900040052000f0016007c002c0018002c00d500070026015400120015000200400003000b0003000e000900260002006f0003000b000200460014000300130003000200670040000a00590063000100050032000800370057003e00bc0012003c0002001d00070031000200dd000300000001002b0002007100340006008a000f003200070001013d000e00c60011001c0046004e00180046000100080009000a0027000800020009009900010005003c001e002e000600340013003000030015000a000b0072002a00c900010001002a00410033001f00030002000600030005000100c40014005400310032000100020001000e000800020002000f00030008003700220008000e0020000500060017001f0064004d004f000e0000000a000a000600020039000d0008000d0002000300070047000c000600050001004100080006000500030002000a00ee0006000900b100100006000200030003001e00030004001500080012000a00a3001e0006000200710001000200840093011100010003000100620003001c0005000c0008002300010001000a003400190049002100010013000800140065000b001b006c00020017000a002a003d002b000c0004001b00080052002a00010002000800440019000100820001001a0004002000060004003f00050001003700010012001d000200530002000c0090002500130005000100010005001300b0001500030002005300020016000d00090044000300580020000100020080001600150014001600040016003a0021000d002200890006000c00260003002b003a00230016000c0062004001290028007800030043000d004a003900460001001e00010001004f008b000800150002000600080001001b0011002d00100013008000030011002000c5001a008d000c0009003a000d00220009000400c00021000500360002001a0001003d00030001000f002f001a00270073000200280001003b00140002003600100001000f001c0024002b000300130002009100020010005d0002000400060003000400230007006200060002000600060091001d00050005001f0009000e001e000c00b4002900030004001b000400ed007e0013011a002f000c000800250001000b0058001d00140013002200700001003d001000010001000a,
  0x24000200140028004d0005003a000c003b001a0001006d002e00010008000a003800110001000a003000080018000d0002006300a30019000400df000600dd00880009000600260009003900110016006a001e00030010001800040021001800f30006004200080002000100020003000a0012002f000f00010001000c001e001800080003000500030014000600030013003e0013000b00020021000f0003000100060010000700b70044004500240072001f00020003000b000900180128007a0017000c003b0005000300230001005d000a000b000d004900080000001600160005009500030015005e00030011000d0000000500040008000100200015003000480012007d0012000200110014001b000100020002004600000002000b00370007003500050010001e007b001400590036000e0039008d001a000700030032000300150072002b0004000200090079008600450006002000510008002e001000a00017006c0002002500190031001b0001014100040006000a0012003300010001003f0002004e000200020002000a002c000f00290007003d000100230063000e005800150002000500070010000700080007002c00540003000400390004000a000300020008000700090046003a00010001000c0004000b0001001e00010034002b009700bd0006000700310001001b0064000900060003000100060004000d0009001000440072007e000b00010057001f000100be003e000000030003007000280022003800020008000100130007006f0001001e00a7000200010008000c00010007002300440010000e003c000600150005000000180002000100a7000a0022002e0081002c003d001b00330001007e00470001005900280009007e001700160028002a000100060005000100080060000c00230001000300340004002a0005000200040029001200050021007200200000000100590033000000030024001000010005001b00040051000000050014004a000100180005000b00010001001c00240001006000a7000e00880007001b00150002002700260039002b000500020011000500020003000d0040001f00350010000000260018005a0007000200120004001e016600310001000400080022000e000900350001000401350005000300f0002b0003001a00270001001f00110000000a00030001000d0019008100030001002e004f00010010003000070010004e00c1000300030006002400830001007a000300140001000500290012000500310002000c001e005f00040004000b0015000101a2000e001700d1000c0017007400ab00460054006a0003002c0001000400750005003d005d00030001000f00310008000100130006003f00010002001500080025001100840026001a006600890020004c000f0002,
  0x9001600400013001c00240003000600040000000e00920011000e00140007020f000600670003003301080007000e0002001800040007003300010040001b000d00020002001500010029003300190001001b000a000c00130031001b002b000c00000013003d00210001001600030077000100190001005f0159001c00010008000c00480027000b001a003b000000120006000100200003000200500001000c0000000500310001006a00170046000700e8000400090002007a0011000100050009005000040002000d0008002200010088005e00010038000b00110063001200030021000700100009001000ea008d0003002c001200030000010f0094000100320005002300090006000901c7000500ec001a001700780007000b002800540007006100010001005100e6006200010098004a008b0003000b000b002300030001000b00070012007800030001002f000300170084001e0012003900020007001b0016001400ba001a0024000700080003000c000d000b002c0015000b0009000100bc0012001d0001001e0001000200010001004500ad0003000a00030008002f0002000700010001006e00310005007200000065000802580051004f0008001800090005000e001400010002010a0012000100050010000e00f60063000800f600220001000300f20029001c000100010006000700020063000b001d000200110028002600820001005100e8000c0016009d004f000600130017001e0001003a0001000b000200490001001200010005000500190008002200690017008e004a0003000a001f00150001000c00380003002f00200018001e0021003c0046001500010001000200040008002c00070009000e00390002000f0002001000010002002e00030002000b0001000200010002000600230008000100170014000e0004000b0001007c0002007700460001001a007d001900010001002e000d0001003900d9001a00b200010035006200340018001100250003006300120005007b002d00160019000b00240061000f000400010047000d002a00200034001f0033008000000010003d0035001800150016000d0009000a006400330006003e007300380033001b0011000200790091005100080048005100350014006000170019003d0002000f0001000200180005000c0003002e001100920002004f003e000a000100b6000100590002001d001d0002000a0009007d00010029000400140000002c000a000300040008000c000e001d000400000004000d000400010002000d000e00c60018000a001c00060036004e000c0047000d0005000f00060004007a00070118000c010000030007003b0009009b007d000f005f0011000100b1001900020008000c002a0012000600020054000c00070001001f000500170027,
  0x6f000800010002007e0125000e0008000d00040016000900a5000a000c0060001c0007002f000a00ce00240002003f00080052006c0001002a00a4004d000e000400110002001300140048000100140042002300380002000800c40006000200980010002b005900070012004c0058001e0096003e000a002f0004003b000900960001006000040048001d0017000300bf00100066000c0084001f0002002b00060002008f00230004000e000d000f000f00250004002200750005000300300003001900a000020002006100a40001001800bf00030012006200030043009d000d00030042000400920053000800400016002d00010031001100030051009f00060003002500010001000f000a000300e90009000e00b50009000d000200130023000c00300030000100c0000200020009000600a3003a00b7000c003c0004000f004500060011000e00020057000100010000002a0059001e000500010062003c00950087009000040049000400030037001a00020008000100990002002e00ca00080007000800090005010d006e00080002000b00ee0051000300000000002e002f00310002000000110001000100ca0002000e000100120001006100730001003a0042000f003b00d60025000100af003c000800c7000400050027000200ee0017000d0004001f0005000400f70057000d000f00240001001f001c00630022002300020005000b000f00a3001100180011002c00130057000a0004000600080001000d00090002001a000f0003001f00460013003d0005002b000200b3003e000200480025009f001300b2008b0026001a0014000500480001001800010008000d00030008000a001c00a9000b000900c900620071007900260016000200010061000200500001004a000c00090002001200030015001a002200020030001d00210041001000020002000100110051000600a5003700050006000a000c0001000600190068000c001b00030072004100020037002200260013001d000600020001000100290004001701490006009900620062003f000c000b0013000200790007000e00c300070001000f0008000b0097001d00580052000a0002001d0003003a00020059000200160002000d0033000f000400020009001d0000005e003600020068000a0006002900c60175004600d2007200c500020019001200a7000b0001001500010001003e001f0023002800030081009800090001002700090021001300040007013b0008001b000800380057000b007f0012001000bb0015000300010001001700570003002600130020001b00230001008e0007000400010003008400090037002600010005003b000f000500110005000800010040000200020005000b000c0019001e001c005b0034000200c60008001d000600010068,
  0x40055000a00050007001d0044001400ce00330000002600050012000b003c007a001a00c4003700010007004c000400020060004c0042001b00850006000b00150012009700200002001900010049000d00c4000100130002003c0000001a00040007005a00a40039003e0002000600370002002e00b90003000e001f011800dd0004000500020002000b00020002000a0002007d002400020009000600870002003300090006000a0004000300e3004800030001000100010024002800020019000100e0001a0014001d0055000b001800080029001200a1003f0002000e00160002005d0005003800170002004f00010008000f00280066009a000d002500020002000b00010002001d001b002e00840026000200550074003b0002009d000302420001000100130047004300020016000100050017005000040013007c001b0002000c0004000201330004000600050025000e003b000101d70019015b001a001e00040040010000170017000d00170049000600010098000100330056000d00040006006600300003000b0079000200020003000e0004000900cf00e802050042000e0001002e00260005000200010034000f01150011000900500013002f0006000e000c001300010001000100020030000b009b0017001c0005000100160078001c000b0018000e000a0005001c00000002011f00ad000400150045002500010108005b008600060001000800510034001300660002001b0028003b009d000c00130000008001020052000f002c001b00020004000b000e009e0110000b0006002d000101240015000f0005000300720083006a00350003002b0099000f0146001b0002007d002000270064003e0051000a00030033000900010052000f001b000400060000000e000e001a001b005f0029000200a4000f001700a90078000b000000c0000201a800000004000c00070005016f0152000201db014c0002006d00080107000b00de002300bd0002001600050001007d000a001d0033000100090001008d002e00040076000800030017009b00c100150001000b00db00f300060014004c002200010001000300830003001901c6009a007c006d0006001800050180001501050006004e00190004002c0011000e0007000201060016008a0004000c004f004d006000030027000200cf00010017005e001e00070013001d00120002002f000100040004000800400001005c0021003800050002001a00040009006b0005001b005a000d003600010039000d0085002a0003000500c6001000480034005800490000002f000c003200380035002f000c000b002600de000200560004000c001100400004007400fa00130006002800e8007e002a00090039004300f60005000a0011003d000200000005000100600001002f00310033,
  0x1001000040001002d000500090001000d009300040019005b007800040016003001590055001f00420092004f00380082007e000b0099000200050001000f0009000000020097000d00440005000200050051009000900037009b0059001f0012000f000b0002000e0001004e000d00020015003100120009004b0001008200150011000e000e0064004a001000040013001000030024007400100002000200050006001700eb000800710015000100010023000b000300010055003f000700010001000d0086005000050008008d003d0017000b003c000c0003002800ee00070001000200210008000e000600100020005000010002004700060015000200050182004d000f0002001c00110019005c0005005100380001000600010001000600790009001c003e007d0001000a00dc000600cc000200070005005f00090067002f0013000201cc0023001c001f00130019000100020034000d0122002600180005001d004c0015003800170001002d0003002e0005002a000200270002000000250005001b00020011001e009400ab0029003f009500250018001e009e0008000700010006000200030132000200290187002b0008000c0066001e0099004a00020016003100f4002a001b0001006900b6000b009f002100110002000100530007002e00aa0008001a0068001600a4000b00ba000b00b9008400d4000a00060029007000040042001000340007004c0008000d0005000d008c000b001d0019002a0013006500020002000100120013000b000100040004000b000a008c0043000f000100010046000100130001001d000500020001003000050066000a000c0009000201390008003e0057000000150001000b00c50093008300900005000f00c60005001e000b00b30004000a0021005b0004000f00bb01c800ac002200070016000e0008014e00820025000100b7002200b300170041000100250001002700010002001400280069007f00730006000300460002000f002b00080008000b02ba00aa002202860020002b000100240013000f001b002f00ca00880011000f00c70010002a011f009c00060019003f00f100310002001900ff000a0024002000e400040008002a00d500bf00010013000400820002000400060002013500010020001300a401b100030008002a0002000100070001000000090046000d000101590009009800110021006100120002000b000b001200020003002d000600990070003d00ce0011000c00130044006100f5001f0001000200f501020001000400120004003400270006008500df0027006a002700030008001000230004002900130003004f0030001a00a50012008a003a000d000600000018004001640003014f00480015000b000c01cc000a00010001003d001e000f000400030012,
  0x500150032001600030043010900d3000e0000003d0010000f001b000c00040005000200620014000b002200030002000e000200b40006001f000c00020002002a000300070033000f0001000400050001000100b2000b0069000200ad002a000800570016002a0001025c0056000d000400730011008c0011000c001c00770093000100b900290084006c00c6000e0090002c003f000100010005000a00120068000500b1000b00040005001b0022000400270008000200290016000a0062000400080041001b0003000800510001000a001a000d0077005b00240209015800dc000800010028003000000002000e0063000c003b00c4012b0003006a0135001a000f00060004003500a10013000f00030024011d00b0017c00a4001200040080002a000500090037012400120010002f000a002200c6000e01f6000100e500050002000e003000010020001a002400a1001e000900060000004800a50135000300020050002900010040007b00030169000e004d018d001700430088000f00060006001d000100270003002100020010000100010040019a0001000d0013006a0040000100110001001c0081001f000000580002006501fd01440017007f00fc0056003900170004002b0001000c000300310007005500d10071002f00350001004d008100130002003600060002003200430031001f000302800001003c00000035000200480001001300170007009a000c0034002800170011001c001000010001017c000b00030001000500430023001e00060126000100a4008c000600840057007200430009002b0003001300730002000d00270004001f009300590015000300130005005e0019000201ea002400080022001a002b0008000a003800790002000a0019000100030015006f00a100b2002e001700130001004c0050000f001e000d006300b60007000101eb008e00090021000600010003000100930035000c00b90034000e00040002004c003800470003003400430002009800010059003800040002022f0001001900350081000900a4000b008c00010005000800ba0004001a004e00030018004a000400530042000000040028002b015400040003006b000200a70003000c00040053005f004b000300060002002200c70119006e00270015000c0021014c000c003200160004000100dd008f002300230123009b00e20002000200a3000b000a000500bd001200010003004d00830034002300020146002d0011007a0001000b001b000500090023007d003c0001016200dc0014003f000600330001000400060003004b001100d300100001004b0045000e0000008000a20007016300e20001000d005b0003015d00010007000d0002005200800002004301d00021001400010077001a000e0016000200f4000b00030042,
  0x174001b0088004901060001003d0002001700080001002100020002001d00100014001400030082002c0024001f01fe000d000f00010095007e00460003015000450006000700750001013c00020095009400100159000100010044000200020007001600030006001d0015001500010000000a00270087000a0021001c002a000800750004000a001f0003000700090018017b010d00010002008c0001011e002b0001000f008d00140020001f000200f900030010008c0035000f0017009f0013001a000b015d009b000200030018001a0032001e000d004f014700570045001600140013000400030002000500ed0003000c002c003f004b001300010141000f002b002a0003000200300011006c000700510004000400000000002800460002001600580004000d0091000a001c0002001200650008011900040005000400f3000800160001000800010015000d003b000e01070042000900d10005000000150098000d002a001c00220026001b00e6005600b1008b014f000a000600010013002000920122007a00920159002e0003004f000a006b00690027000200b6000200b300b900010008008f00770007003e0001001e0006006800060001007f002e000d000900bc00cf0027005100050002000900950006000b010b0009002e00370040000400c6001600010056000200170001002200050005004d0002000400050029000600040015007a004a00e1001700020007000c000701ba000600010004004d001600380001000100cd007f00380000006b000c0010006f001000a3001000040207000100050007001700260065000100650012000300010007011500070029018e000500320002000d0013000300060063000c000a00a600000089002e0094000b00010007000c00470005004a009601700005000100000027001a002800020027011a00010005005800020012001e00af002c002600d6000a00020001003b00080006000200060190003d00d8016d0006006a000700c700070076009600040017000100af00010003001f007d0036000200010004002b006700080121000e006f0020002101600003002c00580020000b002400220001009b004c002300c6000500040012000500100076000d00b400b30013000601480001000300a4000000a50173002e00030080000f009400010003002400010002002d00870005009300770001008500c70088004000c300150002000e01170109003100070003000b008b00300051000700270001001a00020003007c003b00000015004c004f000a001c001e000900070013004b002b00ca001a000c000a001200190015001d0007000700b100190020002d011d0004000b000b0001002e000300010003005800c0004f004500790004006500b20042007c0003018a000b006600570067,
  0x150017004600fa003300e6000c0018000b001600250110000b0011002e009300010084007a006800420007004e000a000300c1006400370006002301c2002e001d004902420028006f001900290026000b000100350199000400060166019f000100200002000e000800730000010300160032005c010500770005000a01830004001f0001001a005c0002010f00ed002d002300020003001a00ac0036005b002100ae00830002000900a80002001b0095002e00dc000100640008000101090021003d029a0082000200000017000d00780050000100270001007e000200090048000200730011012000010008000b0080004f0005007d01f1000200030028002900210017001d0151000a000a0021005002cf00dd000200460061048e0020001d01340003004b001a015300430016003700300124000c01530035004700430039000e0205000900bc00080007002d009c0001001c007f0171000e008b0051015f001800a500340020004900a70087002900100074002b0074000a008500aa000a000d0005000001130005005c000400220005002700020011000200a001c3004100190000001a00040041000b000e0019008400910004000f020a00020165005a002200680002000300010096004200180017002100020099001c0002000400140040000400230009000800220028001000100001005c00f30102000d0022000a006b009700e7008a009d001e0004004b00040022000400080026000100d30198000200a7002f0002001801230036009a00740013001e00010026001a01120001000700010009007f00aa001400560001001a0015011800020039002b02290083002c000500530005000400820091006802db0064000800480008008e002b002c0002002c000800160009000900a0000300060006000600280002000300330142000b020300190004001500020007000100610008000300010023006b0217003501e8002900150001006a0004001000450004015e001c0009000a0002009b00010030002f006f001c000300d9003000280025001d0013008100d3001a0001000b000401cb0033001800c5003600a300aa0002015201b00006000d00550035002000040003001600150014000600030002001800720211000000da001600a80001000100040010001e000700c8006d000a003d0007003b0003001000ed0024001a003c0097008d005b0002000b00c8001a00020177002a00060086001f0010003800040022000b0006000700080003007c00460009002d000500c10001000400760017000b00070074004b000100b60040000a0065000d00520001000600010004016700010030000502570003000300b1001700ac008600ca01af00fa000b001200370017000900360023000b007f0018007b001f0036000f00f500070002,
  0x170000003600060007000a02ac013a003e00a20057000b005100040018007f017500c40049002e000a000b012b0048000100070025000e001c000000010014006d00100220000501470016008400170071001c03cf00240004001301a40054007a004300d101bb0001001000020032000b0016000b000600df001a02ee0086009000030001006800c1000500940298000b00e0000b000b00a70004000200c300590006001300ff008c0002002d00020003005b00c40001000700480079016c00140005000100160208003100010098003d002c00940050002a005d00820016000b00e8000500270005002a0009000100310162000b0001000200a40013005a001f001001a700060000000b00120002005100060098003b0042000d01cf000100060027004d005300050006003d00580053002c0026007c004800270074000400310017015b004d00000230000b0009000b00160045000e01050008001b000a0002000601600001005700840014004500240073000200b901200032007300eb015101f800290001002a016800160108003300090002001900030362011f001e01a00002003600350001061f0033000c016b0025000400080008000f00750059011200950028002203a100f9002200a80001000400300074000e002f000e0001010e0362001b00020006003000660072003c0009000400130156020700130005001a007800060031001c0009032b005c00030126000b000d0002001a0008000100b200c90082013d00f40002000100ad009c0002000500100147001e00d40029000e0007008e003100490060000c000e01a7006600120016002100820038000e0042000600090030000900430001006601bd003a000200080123000600760032004d01010004003a0033000500080049005e0007000401e0001600020070014d019c000200890010001a00f4013e006b01af000100060029001800bf000900c700c500df0149002e000e001700600017004f00b700820148002b001000070004013e0008000c0031001700260019002b010f000f0011001c0001000500020001008f004000010004000f002300010005000700dd000e00f30004001b0002000c0062002c005e00030022000f000900310004001e0148007d00190021001f002e0003011c000100560016005801a00125002c0077007100060032006b000601ba00d8000301a10016004c009c0010002500320004004b000200830000002100d30011009c000a0099000b006e0026000700a3005500030033007c000300c801750000001d007a00710090009f00050082002200cb000f00540083001f0001011600a100010027002200970001000101b5006d0039017e0018000d0028002600a9000800800022000100010002000900400029003a0001007d0015001f006202fe,
  0x2a0001000500a0000200330019003200290017003c01610005001e008d01e200dd0006001600000003001700460000000100070009002802170002000000050018000e0005005200d800120051007d0037002e00da00330069001f009000b500e100110000000600000021000e0086002800ef00030039003f006f001f000200790046000c0001008b00210001003302520087002300430006001100d400da01590081000a001c003200190004002b002d021e000100470075004000110016003500740016000a0012002600550019004200910026001c0000008b005c0001000f009f0007014801ce000300590004010d00880058000601230007000800f8009500a90167000d0001003f018300020013000100d400340276000c00090001005c0164002f00bf00ae0001001500110028002b003f000200c40001001600310038002f009d017f004100070133001f00860019000500b000010027003a000c0005007800430057000200850005000800730004005c001e0051004f0026002f000a002200020001008f001e0001000f00a400030002004f015d003a000100e3001600010003002a006400e60001000e01ce000d0006002b00070019004300130043000b004d0034005c00040034004e000f009a004e009500670003006b01d6013a00070023002e000000ed0107006e00630005001800060133001c008e0061001001d601390008008e001400050031001500a4000b003b0012013f00b2000200ab006301b1002b002a004301590008008200bd00cb0458001e0065007a004f002a001a00460277000a0005001a0027000400400020008f001200010005002d00c1002304420018006700d600960002009200310017000400fc00160001000d000a00510371000300d90070001d0142001f00400096000c007b000800270009002200c30007011c0073009a016001120016000b0009000c00010109000c0001003e0014000400220035001701440001006700bf00930009010c0121001600090033000000dd003b000300760003006700ca00170091000100cc00f6000300020021003d002a0051000d007e0039003b005b003a0003000d002e0007003400050003001600020004000100c80000000200540168001300070003007f00080042000a001800350040008c01f8005e000600050005006e002500010003000201c40028001e002b000400180006000301b500050036000800560004000800b6001500bd0053027200030098000d00010046000100140051003d02d50026000700910064004d001e008101a500b6000700190039000b00bf000a000a00010193008b02260081000001e40001000a00010002000f0015001402b000ac00040185000900ba00c1003e009e00300002003b002501430031000100300008009e00140019,
  0x1001e008500a2000a00180051000100030126006c013d0054003100060004001100f60032000400000021022000e70045001a00050000000100350020000200020005003301bc0019029b0071003700800184006d000100af006600bf00a5009300a3003e00570005000b00500148000a000d01d100010003002f0035000d001002e2007c003c010b001a00ce000e001a00840003003a003d01b1000600020072003e000b00010162002b000500010018000103810097000e0001000b00040003008800000037000300ae05640003003400210028000100370060004900480247003a0004002f00be008d0006000800400217009b002500ef015e00a10037006e01770003017a0147000200fd002a000c005600570004001500130008006e000f0071000100ef00060037006a0027001201b4000c00030001001e0001000300050058027b0019004000170022000c03b2000600e200090059002c0082031600060104014a0025012f00bd0054014c0002003900e40001001200090044011f0007003d0053000f000301690015000200050040000400dc000500c8005c0006002c01b70008000a0005000d006000a100000034008d000b0022013300090017000c011101320025004a00b4003000240016000b020f003902220003007e01df002b00030000000400b000e300000032010000060005005b0019004c0000016d0010001b00b6001a006c00780001001f005e005d004002a5001d0020000500af01220013003000bd003a0028023d001201290003000200060000013200160095005c0011003c0002008600060015000101e10189000b0015000e000e0019014600d4000c00130050000200bd000700010011003101f20026000d00040005000100090001002e000b00020003000d0005000f0001010901d40004000e0041014800010003004a0008008c000000370087003e001c000900020020004d000f002000310009000b00020002000300ee000b00af0001004b02af00a9003f006b0012000b005c002d000000030004033f000b000a01ce001d00c80039009b002e033b00e1005b005b00050056010d0007000900260002005e000d00020049001b00010003001201be0002001b00120005001d000403cb000a00260005001e00e6000b0001002c000400240048021d0004000f00030292003000ba00960003005100070007011600010022000500090002005f0014010100f100c1007f0017003e00340012000800f50195040301880030000e001e0003000b0013000f001400010081000700060049000900470004002000010001000f0188000d004b001300b8001400040052003c0098000500090022000300060140003800080076005d0055000300020058000c00020013001f0016002f003d0016001000230006006500290105,
  0x8802c1015400c100ec000000910001014301560074004200de0047000b007d0025000100e004c6018e01ad000f000c004e000e0027000d014d0003002203f6000900020003003e00fa006701850026000800c1022900b800c60001000802ac00fb00170041000900160005000402e8000b0006001d000b00ec05690015001b0098002d004102c8003000090007001800b9001b000e013e00a100020246001000160001000e005600050114001a00ad0268002d00190063000f000200c8014500ad00240026002703b300d50004000502f101190040000700a6003800140001001000050020016a0048001900140014002c00530007003700a30031000d0007001d0029015a0013001f005e00b5001c001f0192000202150037000f048c0040008d0003000800ec01090005003d028b006900df00490093006b000a000000250002012a0017000700020020039b004b00cf0012016f003200050002008800150003000c029102660025000800030002002b00260007001b000b004a0002005a005b02e000490064036b0001008a001300010113015c0069001a00c200f3000100040060008600030004001f003c0012000400010004000101e40066000100050001000100020015004d00990010002e0126012501cb0093000e00fa010c006300040068003200980001001b00100039000200f900b5002a027e00030002021c0005000200c5003d000d01ca00880090000101ae00e701f40083008f008401400283004102240138004b00ad000600010189000300c7005100220003032e00c802bc001f00050071008d000501c500b4002c005b000900a6007400090001000e0008007a00080122004c00b6006601f7002e000f011701a6000100060006016701a900090033007b0298010c0012000101d00050000300540006004f000402410018001800020066002200050003002d0009005b0321000d00a600a8002101b3011800010062000100570009002d00560004000700080001000100070004013c0866010600040027002200e9000d0001012d0035008b001b00a5000f0081000f0001000400090080004600da004a000c005c00720003001f00b3000100b0020300000097007b01fe0003003a0058000f011e0018000101a0018500180015003600b7000800140004005101fe00030032001700220096004a001300250008019c00370121006000040008005f000f0000033a0022011400820260008700aa0037008300d200e80003000501b3000f00020003006c000c0055002401b70004001200550041004600020032007c000c0012001d005400080159006300010001000b000d000800050056000e00cf001b00d3005900180058002100070002000c000101a4000200bf00020000005500c000000001004a003c02bf00460049005a001a
]
private def packedHintSlots : Array Nat := #[
  0x101d32aa5ee6a4efbabde0626e1be5c624b81057185d0324b45319b9500001707036c2c11c584bb24e216019d6059c00994e9e702be1cdf9681a02aa62178ce01e06fcb2c4903e48c1300000680415658b1ca72c3b1802b4821026c5a07838cb17ec20689ce0573e1950167ecea1c807b412ef3154d56a25c19380a730e2307037d6a8ac667c062cc6f144e0089220b7a694040000042801065faa82d3a069d43dd790202c701f4e07b962f606b380695c08781921f05454589c0086c0c2f40024e0e2c97c0b9c000001d81607226b29c0ec00e68fed4c11b192a721419a553d403f086fad94fe87019ce06b8074b0218001f24912992a2500f181e0e98b0b83fb690fb27019c0800000e6035fa702fce02b8a2bc08bccd7d7c12db1c0a806d907013ce0111c00000070703b8e05b1c05b381347009ce0240c2552c5ac6c80000358c20d524ce01c258934962a602da82d00000171c03115df22d000000289a12350e34b9403ded06d2416986116243a5f0db3476ccc041c8e00e9c08200df657a180d68d86d010bf802b18b1311c0930024e5f544cb478a2df6828a700ac00ba49ef20c9ac57935dabd9c04b84fc00063411bf8c20302a00003ae1dcb122b5168fe702c218b28fda91e0f2e5f2c13000004c381da48b6003849c03669e0000264047d8452b1166e0ef209148810f6402b4700e824d6845f80112c32618e0170450000162309200d079819016898567a8e018825862c49058a8c9e7bc4a1338198d9760e0549c0f20eaea06940db949bb47380f55685ce000000da0163c58b14e00f0584c3803400488e000b374b035fa3a558081506f8562da2e0de64dc2bbd320354a0d4f8b026974882b17c589a0c4a252ce5047c62d16dc30d8985b184ac6c34069b71626f6c85e2a7ccb00984b541a69a7021e92ff84cfe38053301d0b1000006a802420681000ff5089d2d0161bfa005399c081003ae4c0580d50808eb0c85e4cd5c74c51c0dd3811c7033a808000015143e658854de0b4118c1a96021c381f8b2b2bf077c61ffb0e0740ae141501c040406108163c81bc3a0540d4e3e95e5e2bc0000000005701088145f60b4b40bce8099b380d41a3bce0081c017788442b8743400962fb6bd22069a064f5b91a22c4e61fe7193c024dca035422bbe00d251d30b1697c288d0b03500768952d858b2ce049806fe3801c7010dfaad81adda7f48703a0b11080800001aa0051ce06c8157f618d20fda00e49196c608aacc25eddeba85874380000030ce02b0a3882c4f2f5d58b174b10c0145166bd5808000008603f24043881d8d1ebfd1848e2d2e8610b81067235de58ae8b008045293807a58a440d4501afb15da42d148e02652e000010ad3fe0e066810268c4a238a900d108106438178098e0009b8e8652c1a4702b8e01b1c03017400000041dca91600000f406bc46126166ac1ba482251403d4c80680d15ae2f1ce02000ebf0c84408d800d518e4fd3815857b1e1900000923814858b60082b0a2ea3783470395354715ec70b0bc38c9862080711538144eab44e00c05f7838045343b0e00e20e762c0b02b080521b9626404be82a7f0b13fbc02d3806c04240fe0581afa082c8701941c9d1c02d3314457af8af34962100353c58800001b06fcd1683c0427c12a60e94e2bde806aac3d269c0ec1c6c01bdc474ad297e8840667004071b7bab,
  0xeb381f638f39d84d9c0f7381da59c58e010810f906e6404204429b1c0e00e28ee6301e126477493818c58995ddaf81a312e05a06988de4b9c7ef020000000c6200000032c508700fccf499c0e103875279b02c4c9c0588b55a58bf8e0528153b380de099788080000a5a93802ed74e06cb35641850a58bf8e63b162d03805e1bf980d051c000000ea7013069b3037e61841a7000cde689a46e168080fc78f62f0499d0e550309c442c69bc54381241c78860790252b145d06f2c954541c002381e762e71e409960a1055ead3ed0807f1224807f7670265e76e1c093015fa1c674b149962c416800003dcb1421c0420766a05485907b8359e6042c7021ce07b83f555c7c858a70085a8f1f92c412702a80d711c0fb2bc0000299c1653b55a1688f3b09cd6b81c0670b706308b40c828c2ab0024e702b861281c07530d747005ce03281004683e458bb0e000000fd281c040281a271b44fb0820000380c480000000002d251ec08000005f380e458baa375443bbb0473a2e948b15615e807764408d44871601af338cda703e0045d1e7ff3f2b2488a8d9ea008e304b3a701500800000f007e000027dfe5a98b0d6dff670084380182aa4372ca097ac12e60405599db204171e8669a3c300efa58858e0271c0888fdaa2d121af21259ba3872f30ca81f9d0bc039474e7017c43978c22c2c4d2b59dc152f0c2ab054a4bc354de7c21e2385d7331820e0130084f1c92a29cc0b169393140f44ae778437bc11d4403442005f018380a8762c400001783bba933f73ee4811564881f9c06b878e2060f9c3e2072cc169467038474d19c09f29a7e073b457581e2f70165e70174af3a9c0590391810770d06f8234879abe35150e05b8b4c6381b40700000730089204ba0289e80aa5810030119206b58b1591c9e29f2e4f2cb48cb6808940788c2b8c0e0000006c0e46c7013c7c7d06e422c5163f58c0d04bdd370218c308bc1b220d19b3516e7010cf46e04b62020ae70204e04012ddc201e2069b4080000023020662d1b4009186800000c2018ec5a461bccc15dba0211c04674f06b381c45788555774d3de055b6464cc5a7a9c0fb2ca222108c91638b49b2c10e07f0c61510106c1745001c703bf001a85025ee70398e02b9c0eb03ae018710e02f285c704ac270168085c86f7d2bd8e02101ef430173430cfc70311a9ff162eb2c4f206bb0e04081570381b4096b5b7a88b4bb08ab270035e036162a20e35a28d6233fe02e82a390c07e202c4b0a33e66db42824c562c03fdf169f067c000028b8963153bc65b2436a09c0000017c7c9201fd2162f8380fcf8e6c1b260ba91011f47020278751194a2c51680c0000112e0db380904a9d0e000000f70e2c27021da75b097be1c8c42979c5a0f01521381b4700b437febb6745ca9e2bff061491c000001b436a00d1c1162442b58e043d05a3995eaa035ca2d17ce0048d30000016702e8ff96822f30023070080e0628405b01c8e3080000529c0243800000096cce61fb1d3818806b40b15d9620438134701b85a789af412c582edbdc01aca7f0495577617c46169010331c90277f59da71835c73801e288e01805825ec380dcf95b192f71c0ba169c22eb5404438100000124488600a969d95230d0c5890c150c8b4fc1690c118a0cf00162cc2c5a270244e00f989372c49c0414ce0491c00220cfe29cf0e003007,
  0x2203404114c461c3871730e21aeff780d228ae49380fadfd94b1280b47e1a6423aad0e0260b447a92266bd8448fc83b9100e322d0cc1faf0094a14c00003281ecc1c0ca97efa2d075d1800007e97ca65a000003c9623a0176258a50e0159c0a862f6c054e4d7ad01a010e3093299057658c24f00e622d3b49ca001f1c381b835b48084340cce3805070000b137162933816c070280adc1c0672c4b33d6348040ce2cf2c5200da28de689c006381ba700a066000001b0a83611798716706ef1380d811654b16201a370e2482d0f0e048823311d000002b48d2c07198a2d7b5daf864a2162730344206cf8e0500356404ce27b1e02e30836e789f7c0ee6c61779c0933813a068b8449e122272c460702c8e0251c0a502ae80d8cc05d7841411898006204e06903b95027ba2d3e469cf830f5169083241c1b3401ab317bf02bb7cc5e9008a2017b55a2b408379c06a3c4ae7efcc5d0000000000ea700c8b17899700001368441057ced4ed63808405f71bf8c0074d380aa0688c3ee5829172505c21668320d9c09a61bee701ea2b514d8f60b0d47023452801604300209570a41e0b0107b045710e1301b7c84b00000b61822c5f1803bda380527038462870c49c3308058334d1c49845791f2a7025c1dfabce9da5ac2cbfd82c6c160192c4ea19b914b9a8051d083b8041d4e05c5468003ed44cca4b1308c21ca133a7015808600a3135b44e5cbc0af4d06f00000d520d800769807cb0b1dc02050b16c845c2379de02078a8000008504c242d39c1dd80254c37848464240aec162bd3802628b2c22db9c01d32c1a115d8e06001add3800e00658193238fdc792c4005c01fc2bb71c3a60000194217896213a236a702f4b13e1626307eba2f3b0e05d9c0ff255ac0435c18fd9572c0b10257bc85150c191e168670c1e0c698a5b46690b27000582900231b1682a01c1c618c9c04f62f4c2154ce05f980bd10a28069e00d54d27fe1456a00748128729c8d3816c326e03d12a64882bc6625b801b518fef814464085d00d0c366000015a79f5c91261c0903814070128e0580e97002f567000000448351717b1a1d770614a1c0f72c50245978e835808fd00fb4701dd008c96a56010b8214ccddd58252c3b3bced40000790a73f146582d27c04411c0aa380b41c79d959515e6202128700229adb801c935b4870000005e8153f3809e0211698211c0fe21a9e1be014a93969cf38108309b45d4504bb03fc7258ad4e01493477317f527b2ec5b2162707773e701f004640a200001e248eb43896c95c13818e58b8ce00b130602002801fa0fe6d875fd790647bab8e035962dd6fe9e0d000003483c00001fc38f822aee007ea37962a1c98807a0a009003ba701093dd05319a077571093c12b00d31f17fc4459380830801d62b108ce4a4e062b575c380f206b1d4ed38c22403482702f0e01b962ee2edaa7036c20d13ddd206324703f1b288bb2ce200d658ae8e05d9c0dc2c5ca30b8ce077160171a6926a2cce05283100001144930941d11d61d08a0604048b14b86fee2c40205cfc61361c09438122f424c16258b4788dd9c0fe10234a00d00001f606be4e053509af1721658b180d5294f971681a582d437db1c0000005e70044b144162204210c09ba8041901ae167ad0703941db90b4d6255fc01c240d3209dc1381782d2ac370f0b6930559a313105a5f15e,
  0x2a28ea8702f8e036990c70359829064e01c045682c16a211f0e0318109b30446e7c105a25962bb41cb280f380d4a9c0410393c0ffe0e018055b9381e06bcb4e056084e16b3187001ce01f962262e8c470014af6a38ed42c5ca28efce0244d10138a187023aa780000287100000120e04b831e92c5c02d1fc1b8a9006d15cf204098084f10e1235c4c589410ec00758a8c65e19adc42d49980b2b5684a800005335c583807e3381a34359627b063f4068000060008b453708ae71c3894bc2413800c5892892a383f01420d400588042a8b42e360d81b80000148256902a12b532c0d4c0b4976446a58ae0de531c0762fdde340000031801eb0de0000204e05b03bf022c96e084d4e630c2450200858af408279c000001e13735c5a149c02b23ad62b8885a241a6014a17a5a3489110864bc01444041c5e06d010db0155858bc2b06306fc1380e6022a23b899c0b22c4407016033399c0f42016202345ff52160bb0de007009ce07d3780e8f532069b4802ebb54538188588f186000005002b5a0cce420071c01a3812e351fce05f0103b1b7e20d43c20fc085361f15000408c4e4826bc2c50a17b00b1159c0d03819f462300e4b0a47a22094700341dac03b581698820ad8b1608a28c0df2c0ee5448871c02800ed8628245a7e8b42f15eea7012cc4d501a6e1744a36658b0280a27b40dc6cf034e04634df420198019b0b1b348d7814b7a042092a800008a245e322f04b13683b524bd562d17a718486f368eeda0ed24e05c83bd42443e701ec1dce83b6704a362d27c11b289d6100e3e118a025bf12a552bc0a115845a0000075002ca08a24e0650012e380ae70138b1000009d0e342106101b1b9c01c381d63086452ac81a00000802140000401c00a0f738b46c0b12111f8c1680000128be7f06fc10215e7016003948c2c0380f802728575c808ce0d066701e0378303fac2b0000025c12a11c0f01603ae9cea65c2bacdb020000013253b59c09482f7e70250614903b550ac5a4645ce0701c0a142a4e30b285a058b4072c006018e0e05c875ec076b8701f48824867407f5e41bc580d00000610217a5885071544da06380840688057f73906b3cb72702e4e06d0e35a035a61d5f8e02a81a211d93e289c40d00000842c5dc0410ce0678b4553810418608e06632bf783cb611c4051d5810c894aaa309a0518000000001e42e32c51869625f37070583bc37d400884340a62d04ce045be7bc1ef5e70128e0399c0602209c75a043dfab1efaa687437a28de598076d077563fa51987d1c09a381d070179f12887a11381f42d3b4e00b8087619216068d0b16b810a638000001a85d600401138000003a0e04b86ff6049a202b54067e453ae00f7a3f5942c3115b4b55b101d7e01d319c0c2146b8eaa902280000fd0d0ce2b80000358701d00e7a040009e1d263a6051cc63cfc91031100a2c5fa0c505f0273c11a381160eebca853841e13513cedeb8e0661c0773802e09b1ce051239155c20000230528000055024705839dca7c00f1e380722e1104d538400c3803e700008f739c011380ae0945011af995a9169ee702ae7c760c2a31bdf606a78e0188067d15964069a0129215e4707e46217805a1e1c0b43800000368e01882f000004c0076e90e2962000008e289acb170001cc381a4589a451264b8bb381262814830ff98678014c40428026b7841,
  0x942e15630ac96f8781cf8380d630b60083381a8916970cd9a4e04b10d70039004c130e02386452376e80433c12aa8104a003081dc000000000ad1c6d47000000478f2cc26c080ed3418ea9bc501c81a06a3ce052160c51846a703f8e07a045882c4880579a68618085d04c7d580000048801473809240288e01e162e42033645a8c15789c02e020a858a9c95250c2d1109107038a7446162af38010254dc0d5e1586d3810e058e8b173808e610bc270244679f1c054035d1342cc80108016c1052470038e0310170000000001e8af6e9c0b938116893e812aa80a74380b47001c913e08539a1c4a041c4e0548c4ec1684ae0d3c6131351bf18470730a887cfd427d0fef6703b00e2b1c0420332870050134e03f6f6467a1066c45f68101938072b60f05a4a8b8d93d712583e8e0238a26f5440000238b13a8de8012f98701c4e0729c07198daa58950e06882ac22bc841038012bd1c0d31b6b67cc701b358c242381b4066b5e20503b650d116a4b28984a1c0e6178180abb6c33b9b71e9e908e4cc84b6d123196caa20b0ba6f880345f081c40439837f103bc708200002b4e07c987ff8e7c822538e0000005d06c02005bce0458fd2a3ce00002d4046a1222d7dafc702048f2506f960fe62cb5b8b113b06223803830b5c616f8104f61bce70328e000000b50d17c34ca8e1ef1bc922c40270020e07801afd11212703584ca91c05164e984cbe022dd010aa07e7c56aede8ad960b60d1c002a14b10fd4c582c43406918e05e010d18ae772db70b13c0109a108fcc0f70b100000782808270010af6a1190c1920a6927dbc4c88548458e458974e00d07a5831a1430adc356f119d62c55a06aa27379058f6110621a13c1d9484a3a38004700180ad4cfa6f3808804308a1dd1c08f04bfe0ef086de3d46de3803a70329c990122d73800eec01011819c0066ab7a0fc8a05449c000000f42b82c4ae481ca52ea62d83d45a1189500001980ef78038281ac924466b97f0047100a35381c26f2280aebce82a3808a58b2c0cb90b456168000016480149c0db381b6d10d0c749996de020dd44d9851609c00b02d6c30970b6891c03314ea0f4f6037e09c0b1380dc1ff68512d036100397206820e0228a45a1a93a701e4e06788b961a6502312c37f18c2b138026464500f6a1c0eb00382589505a631c030002df4e301ec80000c03808c58856b8068a34f00bae5813a2c260a1082c53c21410b1721c04d40d5e588488072198e904342701c451488c233854620fda0e07f1c0256e61417454699a1c02517488f8b8c03de826bb076cc2d36c08361628738000000a05a0a92a873a8c828f145a699988a2c5007024987382e2a02c55458a60b14f2e0cd0211c069d41db001ab8034ca701dcb10101a043018256860e07c8728638000001b81ded87bde08a80702785180000b52c7de7021052428964c076a430bdcaf31acadc381667024046dd9bf8e350be7037411ec18f4f3816c1c8600f988e2930103e0ec50b11184100000545883000fb3bb20741e670000000b2cc0b381401bc8421ba0e9ac15d562d11df7c54f700001f2702f8b1000001f380c406a7c37c91c0112134e702503788100223b2f6308b5e8638417a378042bbd80d000007802b8c192560c500081a16800001cc1b9203b0238094702543b9b1222408b332f4281e800005f38140096a8e00b0b4,
  0x1e70170623691aee3801c0ec000008130b2936967008051299345a380b27000000248c36c8e0472ee60e001010131848470270dad89c000000b4069a4e0370b4913beb44f9cc05f790d4d0202401ffc081101a26003925890061343be3106a1058afce0571c0f8380000020cb11a44b1410ae2701bce06f546372c19c58b58dce91c0c59db371f778e07e83f5a3819a70056296203f41168040738073831c0820dd7c8a694fd408895300e98fe2005a079afa90350e042d061749624a2c468703bc5a5f3e7ca83284343c8522d1c0dc2684f1798e7e469c0000017e08c0000111c0c53810c08e5cb00e807741a73c7025c181583674380f45c7140f4f12ac6a1fbc0ed1891ad1080a2c5560b04800ff028d6380be30bfaafe403b930030e107b4b15386f3e24400001dc1d831c0fa381ae096f8083607186168f021c65c000000000015c2a44c0d4ab1f64381947007d7ee64e3e63817a0c6f47e870056100e9ee9a0101e28d3c43481c5796874bf1621f7ba00001febb8a8a265184f8068f8512606f873c6542880000480967002a480716caf511c04301080579d842b1807d00926e038ae9500000f10345025a2437a545e00000926f244867b01a040e22c6ad64083a9db081a11adc800002189ae21688a58ac491518ecc03818a006e820250deb163e2270374615c0a23b212fc0fc74076b81c72380f64d1b4e0169f9d7834690413c38a20770206ea23110437f40014004a70f2e00e014afec302a25436b461681622b034661da80e03986ff8014c001dd4610001a273812a1840c03d708b2a0466c2d22cb0439cdc0771e2e84b416a883b523801c702cc4af4962e420066579ac5a474f6e0034b02e8ac611d1601508bd83090c84c806fc42c5e02d1845a1b83b8892ddccb000007301afb002740413632e91c000001ea58b3cb113810c4a122a70179a501962e80346e58b3c5153a50a56fe0870000004a930048dccc288243da60b4899c3e23f2740d78808dc381163a50071263c000001f82177689cf9c0e68a3c45b89e6ad00856b002f4464601b0644bf33800625af49c9281510015381ff500580000ad185b428b98e06a3e8be2fa80040941b4d0c900000e430a940d121c0900df9056068344b9c0800389f1ef48e03206f50381e40054e6c54010de2c1780da9ce0651e13c232985c5dc80391c07a3127e310081db9817e004c2c30aac45ff96000001d858a08dfaca415e122da74d3800980351f0352c70398de6801cb301eb8589ccb032407828c13cd1e48083485c852c4946f12000fd9c06d43cf22d06d14790c2a6020ac100746100000e23618e581cc00ee8a5d32c14201f8403bc91a660de000029022eecebc600e9e70341ce3c9db7600c9c703989e3f9c057185ecf8d0003e603bed8f7e47013012a703c7504b94588f0e06681ac1169b4216203d7187fa5174c8589d8e03186f640dfea02b78b17c92217011c6703200af39825c3c6e67010a30f80b40b381081bcbce040b610498c90702f4e06b9c0ca00332701b06e3102331380ec3a99c0d3b1c03e2c45125e743bd51608c3819e489420fc91197b169b94c1fce02fb3b082541262fbc0fa8010ba12bbe2bba8e0560d30b0771a203841b684ccc10a9c02bc6c0d00c0c00000ec4d14db687806553818c4e745403f575ec17a8611424b04705b000015307e700aa592a,
  0x3d244b840000003a00130915d26d754b11c8c28316812702b4b10000000001280977c1180000470df90700e4083781a811853eed6d4de0f962e5193d53be900b80000ee245900dba284c18107a1520000310b00b0c2300119e2d204986b9c0f8380540415c080a9c0e338190f7bac38b3960b52b20000294387495e1e04400003009500000d9255cc7020299d01c08208c5602c24b16f895113814006b94e0019c0c5381ce77a20e023162b06d7380d82051000004481c8258b9cc0c516281010866a5bcd7ad0aea77a7de28fcc0866907000012c4c3cc91149c0c9b124858278129287f31077b204004617483b8c2c09801dc4e0541c0f103400001e800800000e380bc1bffc42950072416c9c06368b1758856d0ffa430be064881621008aa27035c087201a3d0cdb401f50e0399c08e381321077ce002806d538010f87b8b3ee1624e08a32fb35ded0286f84a6af900e0a73f3836002e0a001994e0140a99d67d2e702b01aea001fa2c4500ee70b10000049380ce2bd38e042545cd07eec4d3481dbf83604380067001c03a5810ce381f41bf440e791c0411d51258158d6a18a2c638000002cce070962000002e540a4082d8ae41659a006b52321c02a7f944387032ce0028b41d381e470154882b8d3872c4d657800000d1a5512c0f139f6857868ba101fc66311c03680000051cee901440de360750b020a818735efbec0b35381f670278156993386381e305938b10889d62245762e2b0f10000067542020c40000589c0453803070378047210b990581160cf63b7c06fa401ff038d642c2381a893796c098e8e0200253c3811c70000002a01ac704600002840380000bf0381e700d01fdd8b4c42c5f3440d01abf815697a5942e9f8e0791c08e168d658948e07b0b4911d26e06b6c0af29c08a06c00002940c9b025cd0103a056d0576c0713a02a200ef180d000007706bf432fa4e02e1ab8e7b078700f8045096250380a8703a447399c0553807670000005f9c0fb03478db2da1d981621710f220aaeddd800003b2c56609b8a78990b4a23818c216480d2902a03380302627037e88b4e81163a02d4839030c4c035f58e7fbce0029ecdf8fa0a23540e0190251b0201058955dd3707acf77eac25710d8c81c063381a80967ddc18001512bcccd821861418e33a0548805510e0470b40108a86702e00816025ad1a634100000055840fb6bf3a701253f20068df6e74658850de273d75300e3c70000003c06b2712daa01ffc71a0001952c5fc700d05a6346fcf776fc30858615e08714254ec10000000e9c0f202bf070056509c00b4104aace38a0e0649628d2c57a2c5500d121afc307f64696e838800005b0e81c34e4c25e21928a096c81c0b0a680000a9381c42a24ce05c9c0ec1845c2bf3484ff031a02c100d02a8e0758a263169d8700bc3d1101a6126fb22d700ad770c20f00ab4702a057059c0c7169f6026b0e02b0d2e3154682854ce02d1c0a59974c70366631d825933808a589bce04d18f660d09204084047e4ab9e3800048b48e0590311c79bb4702a14eb09622805afc6b8f0e06a41404aecd20542042ca896a10c6b25898471c981abf38186308b4cc3e4d45303400002f8e01303b443817e2d219f4b0162981a8a0352c8129700b000011857884f1ef416d30021317a00448d008ea038e47024aa8f19c006188ae70219fc00221,
  0x823808e6f0bce05b8a6ba1413030aa4a055afd3e3815cddf264abe1c07b2c128072a0e05e9c0980d23a38e24e07a88951020a058afce04c9c0a43812c30b243761c4b00001600966ce05380bb6021306fc249a774def80358e1f95c72299c0c9046fd39778517a40e3302baae76e0e015356602c5f61bf009fefa117f5b0a60ed9ce0718a08205576703f403f58c9c12c40000000007b036b8184934b05a0076b52fc0167202adc51618b45c6f202494d4e01d81aa01890228dd80ab3c0db60d1e202e88e0491c0f3046502d234034b130070e8f4458a8e044d0364034f21c7c4e01783f543805a30ebcb04601c27034f470048e061010fd0dc367000000439620d047cea2d945a03807d8380d104c20616501ae638162703dc0d309e467168e67039e0da881a821d2ce4a9e000faaca26146720429046d4b33b5380f8703e4e02c962441b61458a5400d80a2d816800001a469c881000001234a1540b80000c53816801e6871e83baeb02150702d8e01c81a661853458b145600000622c400003b0037486e5d00f34116dc336c4af651a66a7032e445f10d3a380f87036a1f800008e3819512ee4e03e4ff431dd9270068617dbd620ace72467dc0acd1624b0df8228de813050b5b802a5719ed471c18aa4e25b0532418008083f20144a2072fcaf0a9c0040df101a3a44b0000059873bc61c60e075939a73802248ab47ef7d0c50380a82454c0d5b9c0fa020280c7285a720c3bb097942d00000080fe6d7e4820d86c572e1c0e86d33c05418b1141c08d38112b280000298d08a4343c07024de659c01815cc52d938378203b4310b094d5142356b1d000000000026a75e8102304f74700bc13280b4a715c0c45d6cb55b1c0bb0355c702fcb13e884047ebce0efe064ed162c91fac8700f4152f007b01684e0400ce07f1c06811e9a0421ce00000044022f27029c16a301c9b00c1e1a0382000010002cd9004298e02303fdb2326226800001208500000803921934f89c0fb2c5a40ef4dbf8fb19320361a074316c8f3bfbc15cd0702145a579c0c00e964022502087058b66b552c45cc1e3201afb4c526701cc083e8c47386340043e4e07f1c0c696232022f83f971620604c6a0423c24c886f403818a34c680d751c09b1518002fec5a1a271280357a642b0b10c02618381c63e1640d00000b10b7f95062403ffc677c010c458b70e4cf0230e0de34350e844ecceb440217a50105014b008453dc0237afc1dc79c0000013f22a5c3ef0801f688ebe040768c2b8d29e034140b3714e829c07a0776d2c770085d32930381d6309a0340980181b1e7c309c8af0d03b1b2812c9f930680c15de03813601ff8e0391c04c0e9cc58b5ce02f1c0f91691270094610238c3e3776001d8018f08074f0478cf8f2c8f3b178a5381407017a833686da33804c6f39c37a19c0f7011e67033437830dcbc035b806901f1ce9c000000445894a47f31c065005900434ce06245c5107abc09450008e51b190343200708bd4f02d98062986c8d00ba7810f10c31a701058b0201524a67e209b6ce03c2a13d02be8f96dce00a9988106cc00ed241167015173805c70280615faf105381f00abe0b13e836d1380d8cf9f824f1810801d37c700d0092b01a823f0922d17ce014908c32c5baf13618db78a1682607c702d25d0c89af502adf59ad8e0751c0c732dc80fa3461061c0,
  0xd3144e4350e00d191bc100614b2707834561c00d016b606a0c12b099aec380a0193fe7af0810d0380260423c950d001fd01120071599f88162f8034e204099a7f8842ca021362d38dd11d010653f32a63800002689a00001ea112140c9a031b3077480694448cb9c04715ce84cc080824801452c4b070000007c2fdca381245880437d781ab32e31804050e055097d63819e00694b17d1c900000000021811f799e073289a5efe8b006140669dc620c5d268f081a5d35e00003d85173071fb381ae1c42ce074bc95417456d48bcb6fd84dcf0ea18f3b208d5207a5302082f7cbcb106b47bd168540ef8005b98100000076573b0e07196233486ec703ac333a025d9076383c400007b810f902a5e06d10e0309c0bd174980dcca84ea1c0752c582702600839122ce04beef5800002daeb82381121bd4861279c01200342701a857519c047ae35c01d64e07600110848c86f2d8b11b1c0cc02a201a0302c2292aeb38046055b1c6d600f49381af5429ccd71841992c4b2701b83201023af1353270188e0579c01838084700fcde1cbc78c7606c30aa4b14e97ab9189e841eb00d4381036852573a214e0128450c062073425c6abd1c0c80207058aec57629c0cb3814a41e60e07a13096146f27fc243eca91aac3805e51d7022978a448a39b6589a8515e83109380360c24c4b5e02501381ca293b40d4e01aaa03c000009e7017015420d16c76628378c9c00b8e3e20c24ce069841973815c701da11a60081c0e31a701301b568c4cfac54e48a50058d87f000006858860b100000f20730a07d342c6002d0b23400003bc4b0000069804000037d0527810e4381cadacf40d57162980def0324787f32119ae3805858884e0228c45a02b6a069c0e073108320796c224bcd39a036b93813c0b11ce05b92a292c57006bd8c6c283b6304d220ef65809899a430020a0400000109d5c5189782f48c44a6d6d3e021601bc24044ebdfb70b1b6701acb10c82f3f7087605c5057381608e61e3a467881f80000a30e246311426cdc8b480a125cc45c01d8384000000a0702dc71e6960b204b024d964e0608b4a038000002743fce90a0206400001dce028420000012606910b16a007232c400000e4d7e38bd49093d11c69c041a8a4b33812a06964b100000d803e0a2260e7800000c4381b6578d0b100000140346a2b36811f98c23094e0e77fbc3d731c07f0dee20d4000022bac7b04daa45958a68000063381da2d2d1673601a1e035043092c039e823532c44e1880000182fba506a00000b400b49622e36ff42baac1b6b38f740dfda19074e0571bcafaf18625dfce07143c000018c4aa0c0a8d8101d381121bda8bd138c200001ca58804e049826617c16ef1080af7f162000773e70334e05d877b11eb10579a80d054579002170702b848d89c0e53812202168e0710ae6b3814408f686a3a1c054381e07021c95401bc63021473df10af7987f9da0162701b8e03d9c094381d44c2a09a2206f961492c02124e0319c0dc380587003e328abbbbd2c484578b80d168a9320ff3011a90954202580380a01ddda44c29c08d1920c703342312c5b56380fa702a0b14a866e107912097885a0c0b4792c4c6703d44a9b8162e189d077c0000364b0ab0d31270094e0000003d1a7ba7300c5a12007cb1ff3270374e029080bb3799858ab8b00a1c0bb2c4d0700d064ef960,
  0x3a035887000000720c27532f371ac6c017b096d5184ec066c0e04d364362b0f4702c45a281c0d77cd86ea64820f28010000160a4518e05b0b40b38184e75d853570b4f1381802b9b8e030461d003530c9fe4e505962a51a68e02cf080f503b593812807118e063962e72c4000000000628b17a38074fa768b07a1f11805dd457b44394515ecc188dc2d29011929c0a70e720580e40e6a1198e2c56658948e030036cc2116458bf8e0338081a18400001380d000007c381b002bc268b7801c67e04a2f6b400800009c682da0946452499c0bb1b6560224c04f18087b0104e85c00005303bd87496001d5a49710c26c02b2a16d62548929dec0145070280b000000cea49e07023c5fe1006a402bc206a749ca8007940b7f0feed003b907266786bc579601fec844412c4d236400005a47c9d380120429cd39f1c00e0344010764206798eba0a8607013c4b550a2b638124d9170b15d06f0000000002a8980d88bcc0eee13abea37df3571d380e6029b44b4e02a5f5f19006b3c228b07fcf15c4a7000000081d0706b9e6702c41df03194f020bb0b8d01b7b8d3dc0e400002600aa79c02b3802a064fc020e1098a380e7433d04ab93e09502000003c8e0069c0fa33fec6f00000000008c035ba0299cc9a21c0fd02ee8373f805b84f731380043fa28f72b8a29479a423098062441a51a380000032051419026c381f40c1c41b6e8a5353812011540de7e00a841685001ca00d299624b02020700cc043c01a381415e30b0c043802db3a42181f8082b989c08215d925792ce0429c05d24b5c1c5bcdc83036f321e000026080641fd3906264703a0e0240350038116388fce02a8b43c1b6fb2025cde4cb198f077542f774e02f9c02f380df44b443a81ad300000cc02854b14b9626638f14330f8af751406e020960633025d00c377034a5285300bf89c08e94258702a81db533ed90e3cf381bc69fc83f2431c1e116c8e000000a203552040e8081b8461e021b8589cce000000752c40a097f0e03c007200fed6700a01f8000033381040ef0c0aa811e1a0101e1bd3ce06e15ec22b51e5d43c046a162a72bdf42a6c80ae69c0ad3515147cd4a0bc499bf753d67023ce00698b8132c9a2e934e0171604b03832702081dc69c0f20b027143c0518cc8c00000841c4f437fb162e9379b222df0e01e81a041026401fb1e7908351875e2525ab0e0488b464380a606c59b2b481d77076a4401f5ee941c0e7380ae022cce01f04538381280407861091c09d0bf4c0ed50ea8ecbf4c380280aa14e0500a4eb01196703bd9a32527113815b0e2180d6a1c0a1313127036a16021c01f02e4a28990b00681cdf381dc0ec000072962162c5ac0d94c4e800003f75ed45798091029c03238000003404fdd81a837f09a28288e04f03b6004af029958e021cb35b38020acdf83fe0026b29ca04e680000461c0ca11bcc1be9c615a5837745400000b0de7b8e300001547033805770c2c72c5747019a978e8b491381942ebe0115d02a702afd630b60575204270159e6569b8e0019628a0033e1055cb1131dd843803a2d1212eb52035765dca023b0162e01abc3801228aace0230ad477047806aece0779c0d804bdc62dc4086b87f150100e07b44118f56dcd0775e8b5c00d5e1c0342c40c0efcc0d56999f602e3476104610000800001f038b6811ea8ae5a07f4c325c4e5f848c,
  0x7b1687c03a980d448a8c0020de040d4e0460a22903e0e3f94968030a44c00dba02b6ce00b8d3a4a00e412f59c5aa4963b002e602198e07d81ac316ad230aace003077a7381c05c188e06a188cf380e60405800a9285096c3400431469bb836655231038c5a7d96ad48208b1a702a545609c071407681fed4e018b340e144146448c42a31c0d10e21e020a42c1103bfd003fc2d0d8e01537e3d6358e01ed8e0179a3162c4da181d437849c0c03808244178136881a2c0020008ca8617f9c000001aa70140e0519c0f3010b670171544d17c166ca200ddfc06291c0e33814270035dd6c810000018efbc700e6223bdb0ff7303c0000308c25f1d2d0701e8e000000a93817e0403871100b4bb0b04e4a95837e8841f1378561bf0843de1c0061a7641ffb0514b9c0f502fc4f8e00de76962562c43070350621e8b4f706dfe04050cde81c0c316856021a299851bc00001987000c1dec010233791a05774b1311c0c37caa72aed47d6c1df943813052f400d36022b92c580160b0e000000dd381327009034629c01506d5a38bda6ea79c06338088701aa04659c0322c400001a03fce0c95a11318443b45a6a8a423082ca4b59c1dbc95af100f3e01d505a40b351f381aa703a0087a1c0000018c7000000759c039032a42a7cc911b1d45f0822e58190132f81a00000f877e74e00e010df1691e005187c3c0081ca4eb219a80b1161c03a12d0e30bdc610000000001006300000179c0ac92a0000064612c960fe3677c701d48b508150f2c5dc401489fe1162f537800000a8af3313cac046543080000651bced380000005416a386f913e15c962780ab4010710038a3133442d61c0130351c25ec5bda50a323381f921a30b034960f68025cc98ac0858be9751a74045be037f49bc631bcfa700b0e03e036e5380801bf9ce0740c4e0254000037a4c2b845a22bd8606cccb02e9624e011261bc74e030936e50ff7e700a4df6f962cf10a1806a34724a1c0296db620f64c3436810e7316ba70000003bbcdb93d8fb626a00f9780c60080840fe08e052afe522446270190e0390d7000016c2d3ecd5f616200001461a1624aed8011a38058a300000159c02508248589cc37e6826e204d8630800006b8773895f2c700a1f17f0c2000014009bcc54211c07622d5258950e052b00593a7ac703e8b110176ce2c54228a3dae70451e33804c702080d721c0fc88bcd2a0180817010702bd4e0eeac5a2a1c0d0275180ee445a7f1c0e72d18a702b073a7982f916878325b4e04b12adf146f2041c0e0591c0dd557523099c7ed101c562c5b0582bc00989c04806f5e5880469eb836ed38000000f824148a5ba38108f980812d690010306e4004c4e02a9c0d62037e70099b1e81ffd49301858af8511683bd00deca06b90e00e1c0b603582fef20e01e962343800c1bd040d5a83f9a200820f880080000004020ea2d044e02f162990351e06b6c1dc51c04f94e3c700481f928d41503f561162820c787a336e68801db003f915e69245607002c13248358518424700d25900000847da2830be06244962e7380667034844cc8082f38040021e05e9200ab9184e6f1d5c616f97b1b079ca702fce8e09c0dd7342a0c71c04449c00e200d00e2c4e05716237381d204215f28000020380824000000614d38b0324e5881c22fa87fa33810830b4c05770101c00dea877f05a098a1,
  0xb10ac9806a00ac1903ba90812667e10082a9c02386284099d00d118409400200003ba923983b5d2c5643081258a98425f381d27a8ace030825d500214310b4e0680a6e3449485889022af9bccd092cc30bd0de42bad1a02a7021730e02ba04232c5c80405d8dc286fe13805058b3ce01b81a43721343100004260ae2c0fbd8163ac5a348313238000003b4e05e1c07b2c49458b380ac7845c43808402874b1710827c2c508cf4e84280000000003e5a148e007554842c40000088b17b82b803814c66220577906f123781638cdce0571bcea0c8022d218610e010a704ba22d179bf838c21b0cdbc442d82063c497e2559601d888c950256502adc072843abb02517380000005ce051119123819258b7d05971c04a3801636ce8b12f835ab3800430800002c8b4bb380067035256d5b16000006a042d071b1b7fb010b694a6bcb15e0150c7c3e6588145a453dd273648d30d994ace162720e2b26f2bc37800003711db2401e44c678771d8f01616c741a791b2151695858a19ce4c9629602ba40d9c4da14001163803e5995008648804c52bae489c80d3181062015d01fcec870f88b9581cb4172acaf4c162a37418a799c042459c0bc2c48a06b905a00000401859c65588c5b538c392c4a8702c0bdc7010a73802035038e0000c3413811a0f596091501aab7b0000026ce02c927026206c06a60b02d35fb9034aa403a0af07807fb816f4bf6b89a2e0d4347ec7a6f02c020000093211ec57becb168010f1381ec309a003edb5aed38132701c5eb6606999380d62d0c0e0120c2b72c518d3b2869a780889020a81fe7ce03a35f597d7ba70300047916244077560f0c8e07a8c9c30f60a578e4b1011bdd53816c11550099f823a5184ee1bea45080000dc7e618043b8d1f0c297c016a2830000045001dc1f2c4d7980086a8104338000003800d0e06800000421dc41b6710b442255ac700340d4a1c0b6034040693c00a80b4704578070120e0490f29e8681ed2ec9cd5789f0000094041f4e04d9c09e169ec70334e0789c0fa04762700b9f94c0156030e4c3792c0d26007c70027802e58de389bc7f380fe7035426cfb138517ed4701bc36a588587380c058b80e05b962852c494635e4050aa56e0381922d318721301a0000046589ec37619628e4b61e70174e06ec3f7414b32ea31425f40ec8609ad008e28619b8105106c6070048e00280a30381940d02857e0010ef71d944018818febc45716800000400d160ae0402a1a6f3b4b11a411f51f1f605e06555902671381fed0b140a8b0bdbe12d22700594536008d4235012aa7c2223962563800000280f700000f838000002ecf49b3dfe12bd2858800003b84100000000000c4b3785c8f92230a77e40d6f8ba0fa2b421fef8b1521f2513811a068d170ba526fc184f133530e0649c03f15d7ef4ffc6100000000007c702497ecb0c232381b872c045a799c0ac1458c58ae022940e3a13805630820e0599c006833a63595ce00c810ac2c0150ed08e046001ee3810a006ec0d4e9c02900386589840d3b2ff05381582d071f6ff4140f5887258b4ce01a95ea43805c0feec05a89629a3e252f1084e03e99fb72c51a63cbc6980000b60212a701c834000007402000002c051cdbb6b2189cf5087dce53023a116800002c4e0241c03103e76650225d7d8440d123f07015043be8c28c8fb6a312109a1a162,
  0x402c5e4700c01df20b4a50c8f0898000047934610809e0487979a99c0e60637270368e06a83ee80f4a2ee138e05e9bd2738000000a513c3a975e2c5be1c5f05a3d86f000008657b0ca6d81c00000164b22fc61079c07d1c6ce589adacdf0b4b61692402df43fe801527381887000000548c26e52462434000033340ec03482701b855000006818576162505d728c2c208bcabd340807a0ae0738000002f40d3c81005a5842393acb1000009d0168d17d4844e59de5e1693e054841b4e38d7100ef21bdf97080000a00e2a602e60e010162e80d18870298b17730500000e8115d42716007000008880cf23a9c9c05e75c00003bcb13b9c03515cfb448c403c0acb6c07ef61e9fc886806f768aada08d0c24791c02b3802c560306156826b31854a018a0e042bbfe914974703e8e0058afb43f6aa700c4e04881a512c48e70114ac191c05889c3e41a4c91e88e3b01a870402b5fba69627a381e0068ec5a33ab0fb1690cebc78082e9c000000e034ee41fd5198bd0df745a241bb279bc3b168ba043c4575c83b17381480680000340015d05852a086000a580b000013c069d8614301c79868cef34181db08c9f0169a228f88081d83bd32c524701f10100000b28838afca9cb11207add2014a0703008111c0b0185e935a38a74d01776020de700cc0fdd3d924015e68c608342e122cd04ce07e160e02e840c2020624c3e0af17810240817c70330e02b0b47186f52020cce00a88f73976c2312a545ed8c29506b62d3000007f058d93816c02040e018806392cb2e70050dc80000b30773c08184ac130102a0fe54589c400dec564e6a7dc7038000ad9c000001a4104e0e00f80626237faf1d9ddfda916f52c0b857909f65d001a630a0000054e03d0b4c32bc74702bc5a4bbc40e02ff604280e07f83d370e2e67007ce02b80891661fc0ef48610000088168d8703aa456a810f578b2e08e2ce0470d3290357a06b6418fc958c91b3747030037da3e4fb95bc630924e059085b8381c67028ce05f23c9f14038178185a7f9c03f184cc58858b1382242310a332857ce98d962501c6420ff90e04201a3f2c5781feb4e04d03fc72c5d14218000d31c07710b043a68400cf808a22c0ce7015ce012900e01e2105880000039c0bc08bde703480d6035b000009c22c98080b9c01038000000841d93bc8da06630309928c6a12296082fe400c58651ca4f58d7d802800001706fc392b84489fc1d91174ac68dea4a90857e08baec04ab62d3fe5e4f0482e8700c70000000000068381a20aa1071911c09107f8206ec0e0761e52a04a545ebc8e03337f3f03406f082c0e0a885b807e380ee068a80000e006a6410ee05a5c1e1fe10e4037b2ce03f0ccbf0e3702d3d8e03315e543815e703f8ce2b0c2463808428ac8b10000044381d05149c6100006db374227025c5a1eb0ee43812f4c4b85a1d071957a15c2896e4d901c0d0002a847290b1678b4320163a16960e06103659255f4069d4b11d07f2f00da406a802c451c09a9ea4a34c40b1360fe80185e0588857a000000a244d2351f8e0019628977d9135074d34245c6b06c24703546de71c0a1381b414218e0568bab9184c828b067757b19072c54e041e4034e8b4d306fa019bc0b35a9c03054c187020c42ba0268f1686e1fec80d032ce703474efd79420980b4001698470388134d448fd381568b968e05c83b,
  0x2c12806b20b15a01040002e87a13cb17a160ea1692ad0698ce4c9c679245c80c4753e93934000000000189615a06f26254fa0f2fce075085743d4be185b80fbf9c0710342408e3852c00364602aec116e5da9d16204261e258a30e07a835c417f44e4eac61341c0ea381ec2244438bf13d0772f1401e145a079c0f9149167008883ac81aa62c56234cf4c5ee9c021381922d0781ab3001a33805c70338953d9c028058d80235c5a240b4a80215a702f81334962940deba70279d541015ac381386a2b48ccb1c00304ac41be3cdea21c0293cc28e5c00004d9c0a9032aa700d0bc6b1c0f40f7c206b6c1dfc06b840abc8703e0e05f1bcc425502d862405e38ae8c8716904c00004a9c059381cc0fc91267dc406b3817402ef400cb01ceb04c520729022ca9c00a6b1fc1dc0c05b19c04f211b7326084e9e37e5e15d720ee18effa810e418534701200d24962af38056589ae611c9c0f3185caf8c0000191c0911445222c181335025427e43070350b4128fc712c4b670154e06a8103f38000000301de20262d2bc1a701a8e003ae9000007af49502000000b33814a02e48b11d9434a06e000000000701c0bf0202c1ca9c00ea15ae54f82c0d938e00c810fc2c402308806bdf834440207827a94379e1cc4f2bc3c7025c0814071ad54de430868e02c02a010de78040c0af24962460110457840082a1623a74c0ae9a20e0671c000001074554876c70267a188fe040cc095521b54810120216c51528713438182056cc8f7c1620000158700ec18c89c0d900f3a589c546bb875421fcb248c6c38a5010790fe1e0fe70085dd20f3053e046a4a612516015381c2a65f9ecff873523813837800007a529ac150e875adce07a06ff5342000000000528089e07f9a215f41d8b81009381102d00000458a277381ca2597ce0450a8042450a70230b140089000002c02128d546972a9169c00ee2412e016200001661a010038000003061e82ba6c64d5080680110e3095869f68b412034080f4dc5a541c07e0978870000003b0b4c82c40000274ed6d166bb184662d1e008791c06738158580fce01181a71322640dadc0e7201a6b38cca582dc08280c25a0d0fe58bfce0671620c15c00003b4da2f95623381da01fb0e03802dff010433d19873058d389380594c6d038c61c0991a6f819268681a8085d901824002820d30b4af1c80000300018000000000000038d888000050015a07fb741fdd06f153802801ca022ef3bb102d01a7005c0d029695175332f42406165012b9176fced4b000b3825180db0c58324910b02af32c5aad31f4e04801052034d02889403bb51beb3815a703b8a6fe9c09d3815a040b8e022d3300001a8cf690500c808d02c4132699020efa95df2c5da701b8382c81a363809c703c80a8b8a11f3743a05edcb100000c31556936da812e61c01b0357c701e5fc3a1c01706b121f670af30015cf381c857864c07300aff1a64258b34e077a78ef5974058a405a21ce5d506bd030aacb1239c0c6380842d2e43ed40b4e119d1001cf069bc9c0b80351a2d0000018805ac038f6cfeb4b00586fd309ba0407ec0e2d007a704b0c701ba1f309620c380102a040e05f845bd1413e0d53c4c2c96272262de2d0d4e0741c006034844377c574f810df380d070000004aa67cc2c5940d4c06480000bb021121700491201b41e02098a2204085dad5,
  0xbe82c2c5896cad6c991fe380bae4cc03f93962ca8541d5a1a4b15c0db8410b5e2964474c0962ca12d8e703c4854bb601c381aaff5d42c361fb000014b5ba8062509c0112c5fe702600d01001a073f88701a8af7a03f803be601fc5c42e519e2e379b21c048e0320587409568582a80e3d01a7112d2801a3078ac8b44115f2e032301ded0361a731a8700785a1d37ae90219206ac85a483929c003fa6d194e00c39496020a80680ce03411000001f4019ac05429c07b06b3e2bb4c0547d6ee38a692041101309162f02c41005cd00d0344a3f2128e57aa40d3a023a102aac6349962a39c0912bdd47039001050aece054527026ce0083574204a330eefc1f370a6732bd827016de3fc99d5812db216e94c6fa1c00000182162dcb16e81cf40ee00001d9ecd50212f2e014096c01d281620000032703ec0e420088126f12578e03400000486841612f6192ff4eb7f65c441f59ce02d1c06e0deb42d0b8369a99f267e086b9a8ce0080a2e92c5a8703b4b1270c2981691e08da81a0c9c0682bc540aee412d7c3c532c4200698c5a700bab904a6c64080616e8fda558b5602a089a353f4d91503470090911481a2e1440000000006a9c0bd04bcecf1a9bf7a9626603a1057ba45a70a85f736b4828d09622706fc7135ce7015ea0adcb0ee02a240ee0032151c03006b1e4ab21727fbda300fa4e115ad95f580a9b502220ef9c0d2bcd221034c030acc915d2fe000019336678041d9c02c16460702885b0396f48380bb4489c5a00071ec37888565fce0604772002514589324e0000095313806c83403ee017a37318a61d10912e1c00b38154701d8616501c000011e214b8e07b8957a53ade11e44e00a00ca77e518b5ed9924a01b6f06c2602e50e00000000000a804314e020026d90214c5c5a0080802000000dc0d2cc1372025680351848b6c13179c0df07fb8aa458032700b0000000001400e69823c23803a7013c599b1fc072442d28580e03613f81024b006b9004618bd8a00f9c70286bf4d8c203021ac488b4e0381c09d633102166c5a238d0b46fa8e0733c134181a000001e581f41f800003a380405889c452d0356d2bd880c670e0608370a1027c6f068bee42426a0215c0110018d79c07a0fe7658af864e212da615f2ce0df8d196023280debc29cc8e0028454a01000002616e80000ac3809a58ba9f31f9c091381d870126393612232254e406800002d9c0026f1ec2d1ec3868962a1035487024ce05616217034c670000e0049623d0de5630afc18b416284776045a354b1319c071020b4160485c891c0a3381680c6c4c3d40a2a40834e4c3940d4b995ee8336a890906100000681c87e0d760e0130015c02b922d240209fc47e20206c58ac4e01501014034f0c498c0d439bc5d436000031004351c0061c92c58800002f9c0b508ada114a81fe5808000001c07210e0299608210bfc7028901430a5000011045a387ed70a82000260105886481889c90629e041e45a00000c83809d5955c5a5d81a45380907025ccb04162d60107470100e0248c2d3021ba05c10042e03f56020c3012a4e00b960000012427ae56f431c000381c248afce05e8b4702c58670045d0f41c08b38118fcfb062280b49515e64018f43898801d61448c0dfb0212788bc2169c8021640a831c0e3361501bdc80d2416247a3a5f373dd09b59c0a70144e700b05d4414f,
  0x8202bbe12d59e6f70352078f3811434e06ebcced02180589b4e020c45ae380000014d878080400000000014042b735e3a0ea2806bf8f93b00800000c005d48b13f162bd19c5458881fa8a1c0ef381c51f47cb058bba1917400000541fc79c0087d632022f8e035d96b2380a06f06003f80079b380c6701dc803d994922f674392a8b15f9c04577a84ede7cd97e86fff0215e36470e0201c0011693e06bc40e650c24415e7628a50e01107f42168dee8854cd000005c380c53b97400e61c0683809e7027812b71c0092c40e58c0000041c00538000002d895658082a1854c458969e819c011381ec0fd70b15dca4d906bbe05458b1051ac5a3ee00000a036e2122a000c00588b8e024aed54168000025eb552801340b00c588ad3dd79bbae12c6d1fc880a8b4e0000002457a4c1e3a9c085791bee777416be1c02d6f63608f001ecb008592c4a238d44e03b068170828258be40e5d806b9861ec1c5f878d083b0000102403ec03e1c52911449e041bde9b69c0c9034a01c5a078c60854f268862d37c4ef99100a3813412e0c44ec012fd02e5458a800d47a18c20540e53400005115e1d2c400003d8525a9624c1487c5ff74ca5096006014b61bdd40bc00ae021500e702dc44da9c0fd7c75a6f399d4299c0fb782000024cd300000d738034702b0517016266185a22b854378000081036c470098382a9bc191699c3fcac201f962312114870198e016c5e1e0c7ae2d3ace039c28a300404700f4af1aae846255a07951cb17047fe522da65a1f4574d162e2380c87016c3420801b12b5c405400000e91a86381dc103ae84784756f2c516da03018951cd35021887003c1f98962733d52e06808b1678da293809229020044f8b4be380da224e148c201a000014e0436800800009638182701dce04f8ba343e504124a80d390c2327c522c4cac25d42061b54ef65790ce0200858c380c8007346f0b31e6506aa81d28ccea4065772c40000298e01c1c09c3805a10340e057ba9230b1e00d8a4e063001ec380e6742cc16e715e383800000120b024845ee1741a7037842000000b3809657aedd59b8c2e012c5abc3c062550b46d4eb44198a59f301928a00f3280d9000df81700174321fc048b631c06f169e8e3854e0698a21c1c73630970e0799c0b5a6e2406af0610a0af9c6c0d926c80207cd7a770b9bc0ef480bc5bb3ab1db64702182274026e6148c01bf2c00ef81a723804c08fc4802695e1d2c4000024666e8bc64a021e66bc6861458fed502a4e1a000002903565a627210bb4e0230a0380fe3258b0c2c620b40e411a058b7c0cd603b7406c000019cdf33cc3fb71330f04e80080000042c53c70000006a9f9182c4b20eec9bb761c03a7d22e703b4de3a8a28406d38588ace0360ba00000d0349ece05f4e60623b326f07804339c0a602bb07001dece781bfb5495b288d04d0a34ebc1402404200e0671cad5010ca34d694e4d8c2730c0727001804361c0b90702054d2c0a89008283805e70208e03e041877c07c58bac37be9c087245e42924c5d00000ab22cd4ca674e015017d4380aa700b4675d0c27c38000002e869f3808032d0f156910081981a1306a72700ec79341c0b3380080f85e8bf403b943806c344b880798a32738082701cce029008ae08a38056e4fca50b4d00dfb05fc0000361c02315f08f0a30e0378a30f021fc01b5a5ea201a,
  0xcf0345c006601d8d8c352381fc1d628e02f3dd69347b8488341e338266114912153783217b613f9745657a505a400b4fd5e792703a4e047189353b380041860f109fea60de1a70014617201a900037670164b03e96265077caaa3b80d418b43437910701f8b12392224380b066878e0078778e0345821038802184b333819c215b4084d16a5a770b22b8206b9a9402b04d705880000130b436168582e104e07d807238627a1dc445a2292a04034c023bbc5a0b806d50623aee835dd231c0d1381961148ce0262f4f7168fc38d30117a041083816ea746818a181a8502fc02b958e0059c000001c8702a8e04f04bd0381c4055781f000005d380e8701000d53040142e3bef00918076830db184c0007e0b16fb8e2d011c034000003d1dfec1f000001f051579193438000001dcda811c077311611dd040471962a57801a309c8b0469c06d021ced1db8b03a8c22a07eba7005407641c0e2380da700ec6100000890102e4abc0b14390d0d380c2296a40d3e010af0140000120620841000000520ddc896ff0d9e72c5b87011c3680000ba0d0bc3b6a8611c0265203598308700d2c1c0813788806a5c5a1795e07381663a66a4db60a40a381733b23832ed83b957a1a83097c2c4e0419720e1cfae24c1280c2e438086f049452074b622076081d7b2798a1c09c1855630a64e0449c0d60e39a48861eb5401aee2c5d26f09c6121071a4b15fe0202cbb7e1c6341b600002785a040b499015bc072b40b9e07d7825790b6e280d2e1dfde2207202af4e52f81a00000e21fda83e408c2790dea0700dce000000272c09c4007804091c00e146fe7016d4caf01000001af43ff405b1522bb4c9e8042e145631c0630dfea6c25437ac9628136b32c7384b419acaaa3814d32b80b04a960e0020141bc00e03d81034a3b7e45b288b140a20e3305a701fc8058162610dfe870278e00e162b1083be2d3ec03bc810a2079db236e8e04d9c091351e20714088678231b2c40c0572cb1658372002f4030a680d459c0790118c31efce00000094034b8162e40863ba6000015c7021c0d00071e02f80000070627c9c0233805270128af541c0ea3818812fc4082ea9200001b0703d4e050bb62b2c43c5a1cc804c8d09f2c5007001408220153a7fcfa9f31cb10c01c00000d658138e0760649202114a46c40e10116767fc00002140d5f9c00000088701fe9b460e300381d80f80000328b403380a15e654e0151c0420148803fa0887003b3b035e87009c613517ab42200751a34e03c1c09f146dc005d0612c9c07b6ea5070230b1690107f0ff9070130e03f962e515c2404050fce00db7f00f9470170e01280bef038e848a1c0e529e2f93817e1064ce01980892018e838ce0e0309c09700f1e702fc03dd81ade9a0605897ec5000005e14800001dc5a408a59708a5c21278b131810e9020a4700c8e0119d1c32656238e605a5d861e904d82702702da9397930b0ae19878040ebda0d3801006be008059c0ab05b4e7037e209e0a2c7964e830b64620b808772bc5e01f3c189e10085381ea2f394b1549c03f085447036cd3729622d2c42a0d93ce07c00100000301be740fe79c02b1688070250365c00618168de30b88b0681b7db381b62d0580d0c81a013818834c84af563ab503809c04278150fc4c3b02176701999e0caddc06d9385797822ff1c09c7591d47fe55091826,
  0xee08f90cfdc16229063780edb4248000000000be1d5480307cd6050dffe01fa822cf9c0ad380c070060e03a845dd79e00003c003ce840c9232fc703cc11e1906bc0eb8e700705100000b602b5a701c400e2823bb168a6004000067ca6fa0840000040b14c314ac12cd406aee2ee90e3000014a7035469d645f9c0761e502663b7682a00001442ba7a0e7581aa73801a0714c42d3962f09169c7000442e69c01d185de5c6fc50479c00c011220569623a607f09381021141d99c98104d73e5c2f688e06f9c0e92c09131a78e051085fc02000002d4e05c156f502e8670309aa239c0bd0f4127035c0d068108f2b4a60425020e29300000044020c41fa98b46406f7c70368b15c86fde3558009bb000d8025d01169c1b6a8152abaf1c3815e6ce0c5200000d81682630ae40805036a80b000001b406871c0aa0fa8c04138e028882a92c45e611545d358107b24474112382c7780a3206b087013cad02109541a334589680099ba3100df1d059d0ad0ac1d000000004df838889c000000a430ae0326b9c0938269ae65d0040c86f6f38000002e01dec9c000000222887854c01c02c379022ebdc698601a27003b6702e4a7579c083380704f9a4fdaf0c4851683e1a19cb15a8340000000000f00d4a123000008c7005037dd14b0570652063debe800002d2d11e702c4b45b116bd381524aaf4c88506f3b0340a7003ce054818ff381f20438c612503f142c4e0b5344e04c01af953a5c6c5e00d7d041483802e70324083f1c08203b9a2d0000007810612c53e1fcfd116883b432459805c5c5a3583b86149ee7004ddaa39c04214878308081ded0c20000160466e81aec010e37942e022205a173210c076c7040668bfa81c6805400312ec91531c016676ee3f824b10012abe021fe700341dba8b4851bd362bae0e05e0106037d1670175750000058a617445a5ce011385fb269e80ed04e04e3e9d1011ca5880a3ec681b962bce4006a4af18808260541c1eebc5777d226e9f41adce24e0429c069930fe700f444e70dbd9035a8005d864c2b5e254c2a82d0b88c91bd8452f14206b4c0300000f3021a33ae90e00b1c0bf20282126905a038100b335fa0ec281280000aa1a7ae005e4e019b3ba1380e870228b14e801000000000290e02c06f153ba401c3b4b15b871a62c50a0280000584e3b6aa9161087963898d38f015ce30a2c4b79815fcb06f864ea803ac9e282035f27d6ba7e9d996283818a675245a61045ad60621265a25aa48239da6dd805cc8b1220ba000019a68e345a5793f7e82036e3879e400000e778f763085022f9010b406ae0313f862378b4d338108703c8b13f8e3490e9b20579c9a399c0042c452dbe942e06962d00637a58a4cb15c962bb200cc06afde8b30459788f08dcaa05a620b45392b7c105206a5a09a8c0f5a070280e050826cc3810c2926a4148d189f07f8d13b546a0181cb4381943a6e40550962b777800003298cdd3e2a594f55420a652e50108718464114a8034917e46639d8006b051000002f78bbe074b4b10901a82184c870294e0301c0340dfcc700ac03000003e8a97602138084ab7e1e4fe445c498e49002daa3809e1c47c044192a000017e701a8e04f810950180628d780402025192f3e40eee4cdef8b4322e86e040000028a106e38034421b005989c0cc0d5cc5010c52478106b034c2bfc6a30958c2,
  0x7e07680040501d8c80d080549ef118ce0203106aa666e04020e01e01abf9848c94561f4581c01f12f687706020e89c077168e06043800cf8ae83092ca5e1b0ad5981cac2cad01068aa3a88b44a7816e578241194386dd381f4813ec614a900d04d7c51413ce063010a8380000001c39189c000001dd39a00150000051011107006c5a270b490380fc0428ce00d49dd93807030a001b209c0bd08a743e028e0181c000001b53a3e8e0731628577e9410220e06482d0a380cc70150b1381c0b606da6258d8390f0af0f8ab562bec408722e1e31855008f98e04ab7eaa36f72005ece07b2fdb23805270030e0151c05e3811801cf8e0000007e3816812d0c5700000f7011e2067c8e48981a1c201c6479f4516b90dd6046f41a28cb1511604624e646ecb4087ac121c24eda1be48e01e01c383816c16000005d1c0f800fbc6f3d005d7896d01680a215b86156026808637900744e07c1994f380e07011ce01f064000000000228515695eb31680401d805153922b9035ac48b2a745b8c2564a156589c4203400a023817aa1ac88b0000067380fc1c75ac027122ea381ae07e11235c1c0840214b1c5645707b2d782454a86b50b100000ad168200541c4c5a0c5472c5f2703100d1e0b49e380ac5880000239104c2feae1022c617036a273166744080e07e95ef02c5f401ea8b15f0b4c37d91a56218e05280b6531a46364b037b30c2c83bdf62d19c37b60108f381601bc900ab60b47e16996488b47e839c04a06d7244e5a5d33a56a406f46e5834157b826a11855405400001b81aa81849645ab405f9babec0d1da09bc408539812d380e2c8924083b8a3961d3de0958c085116234168f222f2020879c0e2380de2d024345186f1b038627021ce01f866842cc0205d9413748fc512bdee30b4005048451d10acd19e6c803c010cc1a6b424370572d808793814335f7409488ba1d07f113e14c7c4c807ff381df205d40af2810901c9087002181959c038381b801d8437fe187811928e90270b11d95e780211d218ac37f41c0940de88cd9a81d919c00000000001d51e3bbe0b7a97367a49861771c063035ac094988829b6984189fa0564cb12e00b000012d3af50b105162000017a534383b800000106de8297a8e39c9c06f081241bc8852de9c017112463a4d607990722b3817ede7d4e00d9c079147dcda9a400f6a5e8c380ce703380d3681aa181b5a2d0d8205a9628007b1ef09c000e78c2a5381406ea403469c573f020305892a539b49e3c282000010c36cf826c102066070b8cf2b0a83201000003c4984c16e1e38128c6e2c9a799c026169e8700fc0ae21c0361695e0415ce074162a40359616045965d001e61110c79150d0868c2236499801fc5f43b9c0b62c45ce64f5f354001f1aee00000000077d72e702a46588b811d29c03c3809a7ad3818ed9c036381787026438a4110b208ab00f00000578085e3800457a5412b898e1410ada70145dafe3e68938134588e0082e28c131685e040f0eb879600e0f43670000006d18b426426a400d223609c0170146230a585a6346b81015c47027095198732f1a99e0565005c3367c002ccc700c4eaf01c06c10a802d378793303f8f15c82043e0d6411c98e3805a0a960e0241500704c00000e8e02c801190353e70204e029916e62c4de069cd010000000001647020c0d180a2c1380942d010e025035,
  0xae7502c58b7c0afd81a000002c0ec2d6aef83600000774cf6c03ab01a0a380262d3700846096f7380d4703445a779624b380bc70388e0013fd7f038aeed4000017100710fe3858974e05b023341a38eb567ce04d9c07916944070e108891c0483808a58b604a9c04c8f381d470000000c1c09a3813000440b7f31c01f3806658a78e07f3642e00f0e115c883f0bbf45148ac5819c4b251167a0ea0000329cbb50c27819fd52436a8d87096386f1ae25788e06a162c1184041bdf4de1b83bb0010a61ebb40e319c0881c40000345cd4c8875b5d76e30a48af119c0ae0211c34d98236f83b8b381b248b4dbc4e3b81e1b7883a47c00859c03d168fe1a120614bd6c410ff9a07d2c0a80000b80472a06a48e04101086081e8700541dd101a9002af49b504069d919aa18492f9b50e01b9c000000783513980b48c27c027f470240d470854de1d320701983dbe008e534c7c3098042c91c08d09d9871e387e7b010ff84996006e4f0bd810f22734e7004c0d350de55380c2ff124b02e86e8006f3058ae8b0200109102016588812bec86d15020000015c64b10c298020a258974e00e81a200109130260082e162591842a25758e0089bc0e076622bc0000531c0011c94a7016457970400e1e2d62bb101d831c0db2bd841980000131c0f90390c46474e03c11663380c80ee4c00efd87c7380421bee8340d9c0e71c858580805a6e8e8b11695a3936069c21c04f8e58270238b10a87aca2c4a470000004e962000010a7036d4596015472c55c107748f7701a0a169166870013254b49ca7ec8703d0e53f3b39415dae70078119e81a813026d17dece0713e5ad0205400480b14f0a26c7884e214c00d7516244381f0ed6c00e7328e6f380fc7d7e9d917026551889a580e0b028bbe00000447033842b0845472c40401eb4e02f81300001661174c03c2116db38084f869cdea4046145f1e806af032003fd900ee5430af44ea99c0d83a6c27012032011c0ef0c26a20d9c368ac24bd2450e071980d549c0593813c102988b490ac5f003060549ce6e35007e06e36700985c7d4f7a50e314701322bcf15e841a6f406988e01b9c0953405411a9c085103f1274f4a04080535a162ca2c5fa703029cf482c001768e0eeb8e04e875000011c589b805238620e10a861c8b8de29001387f1dc70049bf58812732c454701c0617b00a60380acdc334217899900000d67011c8cd1038ce18576766b0955700800000fa0423418d8825cf7afee6f285087c8042f0115e7019cb1398102b3806030adc0e5e162b7169467003ce01c9c0fc380b27a348b1748b40a313fc30a90e0201c01d0340000009c8edccd7c12d340420aa13e140fd058f2703dc20979c0c50b1ae02390b12b8154420011620000000000553720000094e07392a4e149c801e88611d864ed3787209b7cf2820b4c03dce402ef0b16e0701a06dd6e294438b4045c5a0c000000000238a48c3816e01eec040c8b4942c4cc58b3ce0008dbe00210e2d394e0549c0581852609a18e0498e4810203c0c128056c1c03f14120e448c3ac71c01e0116806441cc68035da2b400001bce04f068fe035b47008c057c9c05b0e392c39c22ab1015ae0ea22106c0614f1c0369b9161f74032f9962a52561c700b40d392dfcc0105e2915cb14581a300dfe5216040beb020510359606a70e01e0109a316e0562a4e0671c0,
  0xc5140e23086c5a221629c38146701aa3a1b8257b0257a701d0e00603d3d38126af780af4384b35174187007c3e2292ac23819c2d22c1dcd9c0de0086a70250044f159c0145fa588105a44017f03810e68809923e8c25101048aee340ad99c09a13169459a4e0769ac86b34ec4d070b06787d069254809928575a162610dcac9700000218389e2c45865800002280b173818a700d6295c916c4a11ec02d34e0439c08d2bdba05fe8b0108db00001522bafc0fa880bcc3805058841eb3abc00e0830a02b0ce0649c02503420582480464cb1f61166c5880ce05f0b40e3800000120608000005047682d3e41bfb825b63812e70000004684974168387018004028c25f3806658a6c117d8a23a193a866838e03311079305660407c7138008fe8cfa47010050313cadc380db5f230e04120af5683ce7021cb12dc77c7034ea70115ce3b9c0030df7c703905436010131d3ce7004c5a148b9ad011266dee054cf0237c0117b53194e0471c0e53800123f54e025048f3035a0702ec0850350cc109853174d96278ae33021cc2d05ce047010a53787a67ff0b105807b7027fc72208e02503b9f169ac688f9ee41aef6904ab64f00000759306e07e6a702c4b15c03668153ac43768e49883f493809a043f8b133162063880000068e00b1aa050eb08701540804be8db3809458984ac079c08e380286f18c11c11209a078691e9e084f28a0291c8c205db00507815ce03438703f01f080080e2c5fa2d3109500000161101a0697858f592240021400c7226b4b035fb3666e1bcf4691f87fd9381a2f7b849518bc4b40e29802bb803d60ba1e017ea62400002d81784381021bfc0801f0dbe82018333d9404611c02d381ae581aa023a0b4b0077ea7018c02a81c00804bde309e09cca160e83810e7002caf5701a4d83a3e7000000381c0293794858bb80d2284bc3014247021004710713492420c0cb8c5f28a2791fd18701f809608c28a0622c702d4b14801a4b2c12e703d06184837c738094004599a4901a290206456861abac8a8662c4a02d1d454ff1c08338062fa1f000ce86409080aa0688c9179010a1346d0e9f20521b007a72c564e98d437b7253eb0100e37800001e8080806b7a068fc37ab0086e1c574703a80433085870901258994b1419c02c381b2115b096d69c02f0106e2fddc134bb811f011f870000005e82578038000012c0d7e8250c076000019c0d1f0223a3787a05c5042fb1bc74629f27005c18f71c07746000000f1e813b5b19381f829ef4b1070b4bb2340400400006595e406d6e417da40d0900848380863423c5a0a8e9b62c4c20fe7c045b9c0ac3804cb0fadf1a6826203c4ba702b811c89ac951693829150c40f8411e2c5dc1dc89886a50111039e26f131e0a95159810b8605611407981a961a61070260e028916000007cd39109e3f1c0ca2bc1c2d128040d0c24f1477801eb45a438840e039d604394c8ff8b4ed00ff468fa85a008663322c047010880621457a011dc63f4546c21626002ac2289343c0d9c00b22af027554e03f840ce380c070000007010e5c381702d2ecb17e9c01c08cda7016851069276d0777858094041001aea09166005b4e03f1c018245b458b85376039d859b478069429b631c0e7899fc589c0038d4349810ae41a17ce0590a3d2380c41bf9069951c0b43807006834e07603b0f1c7703e93071ac15e,
  0x5a6dd5a03dd8725383bb72c4b604358e03b81f862b6b50600000559c0000002c01bb0b1841c0772c5b6007c0e013071072341c7022c379880b2e380b630ae18b769c05c782c20680000550d32816934589c48d1e03b510388800678b07b808a0039e24980000320459c0c52c458b8de409c0000df8e08dc4e00c0e90a0100120400e003808c53fac47003c00ee1a5a4380f6db00000339c0c1021c852f2008729c0c0169621700000641796d035ee312d4af1e1c0042b0a740f58dbec95e777194a70021a76f9b35d2559e3a5303d689c0dc2c5d40640000461c0651a7c6701fce0421c0a408a9407034b0051c08427068701700d178b470380fa701d4b03bb3e933814130dd80afe1c04d381c670244510a00884068d606adc00cd03500000a44889ce00a1c000001de2d10437d41c059145922d138b108c3a0000000000d05a52396032c5f606a34611707b7b112d6702acb113810c02bc000036c3fb61c03708a824aa707d088b4663815c7039437110a36a3ebde06b48573a8b4b238000001d805cf1c0e301134700e97caa9c08002b047003051170718a7ac2a004c441000002b068c228000006b891fb039c28027dd07585832380724df68e05a83e1c076aea3140e003162c30c3dc2d365cf5cbd300000c870000002b9990e2930458b980800000cd33f54459245a6103b06270ce79494e073031000019434f54af55589e000fe42d555d28000000728e356000002b15e54010c4703e40d4fbd92da98f94aad5d9000006b24548589f0e02acb6e2235fa703fc0e6881ce73803c488d991578711b0de50be7c445e09bf1c59512042888c9200700000862d3e8ac301c3da021be06fbe5dbe1c00000142701bcf2800009e20ef62b9801d92962d20358e4404c5a660716e08bec56b946a509c01e380fe0ece8a0321c000001da72f94af7f9bc9b381862dbb06de49c08a2c5c811400005d1c07b36941489d00d30817663814c04000000195e930119a0683e557e9c0be38198700104bc64bd00000dc1c6b0e0511c09e1d538109404cb50a0743802c105d80d53013b93810a58a48e07e071be381221219e3b830dced773c40722610921c07f221127015274f63d9c2168be288345c6f9c0db2c19412dc822f29c03c0f50e588f4feee83bc69ed3800538b14981ce92c5de7007db3a29c0f9010a873514af16010da158761bc58740c548b5003ae0989c0d4a012131f6ef620980ae7cc112169023082804591c0b00c82a562803b0f960390756b20e50059ab6c1738000000428025bdfba077622ea98e0359bcd70d03230b28e03c12ac200e4a0fc489558041249f8000000000001626408dfa701b81d9f81aaa95142043243a0bc64efa8c9470104de241620f3808e0555416308454872a00003600d1d88bac0d1ac70108af00000ce3f80000080e034235be3781e0ed48e02f81ba03ff342a44813520685d04de870368bdae122ad00de8589a0e03602d5931388dad38e07e9623c10ad20fd1ce0170a4000017c02908e0109c0352c452703281f5e026a909584098318e800006d3e29c18408b165162116dcfe6f01a13e8960033a4ca08cb89b3c45f0704bb6700000004885223806801db8044780811380901152105953a283268fa6c9d81db4868dd2710670324e010962de75f45028194db104000000e8703a4e0459c0930216a054b40d2988b,
  0x417a3380ed1c08361c0bb16820588418e75962c00df76589f400f20a9eb3816270058e02186bf21af600210400fb972e5380c07006c8b6f01a652c46f1ab14af739c0d82c5fa291bce0719c0100388a38c00003b8a8103815c77a08b1549c0ad2c45e5a5b4b1271c05d2ce6409a901db081ea10c8a048a640d00000d11925658ad4e0598ae230111e70390e02913e116d10e097e01fdd9bcf7380a4276f05a7f02d6602aac311905a2481a19707d346110c14083b6900f1406a522ca8b72061840a700dd5092807be2c4000019dd13a962d8324107012c524612200000c2702207125962f114578588342073509f40112004cc8bca8810786c94c213381d8dbc3e12c58854dcc71e6108332c40058b54de7943847010661fe0663f60264b020d22d3dc950a2385c184fe1beb422b89c0200218c06a98c78803f23185485898d01fc880b036aa257a340380000e308298b92e4042fc416d10ab40238c041c8b4e21e5ae06a6ce02c81a6015e00000f0b1071100410d3c70000004e0aee800fba52c70a75481c901883258b68e00903b3e07212495ec448b162b290972041501649be42503400003c0cca30a7de380b42d3f05a381196e6c02006a3c12b60267c2c01e30800000081c0000168040c80d00000e900fccca63cb17f05f020479c0427d889008bba077220068ce04b0c2ca70c000008c612b97d29021fa1067c0d0a1fbd1380e002000006d058630117a797469b60810fb15f94066e1ddaf01061381991e1f003111c09f38088700a4616e0269e0215e7002cc62180800001607030cc33d1bfbb335601cc7c00b51c0590213e49ee4e02f9c02a380a809800005d454a90df67176008bc90d2a00777c0414c516c8587e1a7102d345d78381a9d130b001e5ce0000009218448ebc5ce0458101538120057e4e034160c5020621c7dc37b2910ad0768258800001503f382c5404d0f00d27807e41b28a58af4d2499c04b1e1fe06a08af27010c7a36a4054e442d88b497011d206b744ef39af2c25494703a4617a0e90e034200d8bc321b34ee32018000551e6fa9c0570341a29471663a0ba98034b82d00000319c074068747037c5a00000f617ade0a5e40800000083812406f51fbe595e6e168d2702f5ec7b9c0103819002224d3b3962951433d48b7647ed9c076381b02d3f16a3fb86bf381d07032c0d398b41f7776066930087f1c08506b801f6a1ac1e9c04815dc6ca14400e1150187580000058b1219c0361681c2b98c8b4d13c741a65c0419c03800001b328aa00568de4792b9b07bf67017c1da816200000ee702e042e28f365380ea700f00d6500759381d0351a825969c07f1524e58800007a83e950d000002ec4d31116a51042270194e000000e303e0a10000000f9ee3f29a420eca46a0a8084c3801206aec094b0859f9f6e20231c724900a370205e01cc882b89c005021ce589a8721a9bc070345a13500916e850cc021b4040c9eb0f01a481a70259f305a7e8105e8e3da1a2d803e19bcd10ff860fc00002a0c2241511a0dfe40d0db9d260c1a00414805a6160c30766c703986100000a9202041ebcdbcdcb256197a0028900e047afb0000f7a1bf75a78c1c0442c4000011420a5162181846c402e8e0729c0c00c430702d40e02877ad3807afe40474820b40514622a109a7051815bb03400002a40861826257ea363090995aaa8d,
  0x7d381a8588e4e05a1bc72220ba1a05869e81abcb0477a702dc952a1c0afa3d7efb0cc8000000af02ab4098b4e877801b319362ac060af4c8b475380ba0566e956e01a02010e4701c838b60a25d2541e7014003ac87f573a7c8114ccc5af808e2082667008caf139c0d535f480aa985a6d1c000000b612f19e98dd401630ea42d1f0e03b1c07c003b88ffac03cf0b4fc035ef3f000006514b9935df42d3a8e07183c00001ee05670de00000a72bcf81a220250000099080f604389f49f0a99638090289a837e14d100001d0701e05a0d8b44b38192a731563449c0b30549858b59fe00000ae67b394771ce0328080238000001522c0a83ffa330b964e2c86e7d7edc155d0703c87ea3160842c178e3494e0711b2281844034d3c083d9c08c2c51e5355420a1964263788217cc41568008f9035ce1bcd659dd96200001671d0541df607d0f02af234df41f9c86ee70960e0415ce0501c0f4401a84581012fa06fe046f6c309b4985c07f66380ae09b9ce07d12b9436aa670344e0548b4d318458701bc3d26b467303400000985a20c205f378a02a000007616231380965880080539c0633803e702f845c3bc4353806406b704efd8656d2c45a46330b14f9c036381f42766837c43198f03e5aca8c066b20089995d24043940e6c987e41b3e66f15c0500000460214cbeb985180000412328c70030e0641c0dd032c27023061382924f38018703cc0d5f162ce0635443718303b825e7034a417d440827823812c55a700acbdf48180308c222e8e4e0594415f04b564215ce04e0ae063814e0eed4e03c01a4a2c5cc2e4b4b14083bd4672c20542ce05e00764975742d3d8e0000002f381c2f1168573407dd2276c86f15c0a87889c1380acff070b15d096f6034ea217508fd803b822c4d6343dc22c38c2eda138057840e0230725f1924204104378c9c0d6017aa703045a00000b900ca42b8000077050200a80027c54e030848973819a1bcf0b1769625e104a3126ac617403b00001ea17048129945ff62ef2e583a400d895eda02bfc701d442a8179c63800c669483d4b1c02740ffc30812831f9c0fb0774c23fdc5a54010572009d2ea1925a381a901689a70110b16b885b400e8a34db02580b20af078ac36fc8e02308587068ce041e4b163d223b06ee90282417dad1f0a0db920efa4e00cb64a50fbd6dbaf4300e0ae3b9b6780c03c129b325e429a0000260e073877ee038dc701345a3c0c226380c60ec9837ea495ce066e40edf4e039cc0bf03514069c405024fa5d046000027c11ea8a2bc0349c57a6c5a1d919112c5e41be04e0570c21b2c40000238e0174ce50245ac288100334960fa06d20f4e1c0458871d117d7a45abcb104001e1021c0054740d121c01938000002440599808000007ed7834e00b1620001124f819cb125085c01c7b206a0095258d30e034721bd9ce0018155561a25367780844162fe6448a06a85f0451c025381e4701100d4c9c07c1a4a8159a42c601c05d02000001a408178173b6666e378a820550109b381c6fb6f03bba909ed04a6e0064c5a158b49a3063e4031ce047162443813a703ec00e51c000001d47007c8466095d41441efc800548181003168af55a54e0070c25e021be4cf381fd283b1c169dc1ae8c37d7b3c40232d41159444e64f58c3806c2d329e985826ca082f022400002d8c232381b8702241de81c0,
  0x210fb3270318e07e3ce0455a5829ff01de001a550f4da79d540ad880a1a0208070209d4cd807bd2c4de1165c37a1d371f380c6023248cf99600a184fe7020c51a61c0c097bf61bccc046a962ac7b0721fce05a63a546338120021a4de1d99ef02c4f41b400006203b2d0df522a11c1fd6c7d7126682056685a4f9c00202fe61b61a3ae38899a3810a1c40000149c0680343020d61c32d962d22c4fc30af40603162ae38056bef09b9f01c06e380fa5e0b81dc7858827dbb929d687f0a8a5ee1680a61ab8663281a57381be76c18b05980bd8678e61215861769bcfb9106c08c48083b0017e0036206bace0398265c169b80ee04d9cd8a22c380a20697dc1c10a24732a5e0da581df61c0893807adaa106100015e37d75c11510748a8250538068054e0083745d5c04ca6bec7414d63bf200def63ae08e0123975814c54055143ff000ab377000000380b800006679cbe58a14e05887f2a4211658a54967a1c0941a73406800002b0083f3807e7038ce02e007960b0940644064f60a28b04c1e7010096849c0849b00000104e0781c0e90114e442f5e6aa1c044381f230b398ae90239c169f40055ce0660bc922c5f236504e03712a863807e101341b0b9c0573236848a9ce03c8b4d22d200001bc617d86f7c381121bdcc1de10089f035301c418f2a089cdf0321e020f40a8000000001fc6baf404df162ee08d5006ab02db3d59e32c4dc0226852161c0223f9140edb84d4400100001f8700b43400000330779e4d1c4bc1d9c0070d1fe58bac506f810b08f1de70250613f4735906eec3ca4434310231969c0000195dd7500847381f8700940d171933e2448273380e001900443810064875910d1c0c60de72006380d078105207fbe6ddf00d820e3c10027609718e017080323815c28ef81b80000610ded60439c050381a4d3d36a06964128c9c0f33805c30800002410d500da5a2d00000109c05b0e30470270e00000050381ba217e1e357962248dd260ee40e0011c08c782cebe5e4489e162991692870195d2aa01aec184c502c6457040108b15f073d040d534162dd3818e58995e7f9a0041034d20eca46100000000016630ab4af2c9005964a70069bc5a6f04139381ba1ff58e016962280203070394573452df2078ae1bebcfa9e968a30fe2c9c7dc1b2a03b69244ba1be9800ac1c0b22c4def8e9803259622477bbe1c6dcaf7581091168ea2d339ca8000076381ec58a4812b908969184000031ce46802600000962d2ace0238d4d107ec670278d7800000f169100407008489c072379ca701d042f5962a1380a6a673e5234b10839046852fc0e05e9c06f3810e2da58081f8b40c8f45857b14fc739c0e60d1a070049a83902d307b3de6797c11969c060381fc23978e07d1c5762c456050f0eee88bd6d296b9264d02c1d1001f010781beac13509c0e6365fa06b6903138c900001a42d0ecb12ac711f021822e800e00107be3380f634c1c1a7501a673814e70094e0520d3730833e04310612a180f1381a0700209e1f9c0b5166d4fe38c9100000a70212459448e05c0013102a8124844570117e840dc4630d898f4f162d9381467023a507a110330e3ca703d00d26868933802e6f35599cc81a152c452489a8d7450415d380f602c99cfec9c077394621bd0c8ab986f2d381625e4dce0043b2943814e0da9451800005c38158703fc61c9825,
  0xbc5e08c023188f5fb5bdc168d6043b837fc03f000004a7032c52ad1b97d0f5b605400007fc652e782b402cf0e0004e1693809a70328680000067366b428d44e02987710077387029cd15a1c0ca3c90c588ac51741341c340d22d374b168840bf232d526c3403c296f60034421be1298b39195b30be470000002acc33f05a000000000509622504afed833a4dad9c02538104701983730cd7ac7eb1a7020ce06c198ca3817a0544037800003f25a0a589c822e3130b25bf20068a0341083f4a02e1a1d2123dff8712b3817c701a85740353ee1b6c144af0038000000000f527a78ced59c0f7021ea1154091540c206014ce700f18e8787f3922000000261d3696202010265e990f3ae03bc3146ab4900000408100000000001249fe50b42e7cf7e588a0f43701ac30b1180222aa1314f78d2c58a0f06c8cca940992c41c699a80bfc8238e1a7ec22e6c30332de161493e701607be31c096381920c770b17783b921a9ea072468efab346c2c572700000074407383813a1bdd4de069c0d70806060f2c1b800001d3780000000002f0a2b08e4322d1d0180596200001109a330ac800085e38168d5388da740013b1f43206ac5a800000b82c5c804165c60785bf707f7211600e06d0c2708f5761f7a01dc01f0662448c2d000002fd469b10a76703ece030162710fed6c7c300d0000049220382b7ace07d81adf380b645a28b15281f1a04af201bb05a1e1c0727b200000000001b820e021d0107d8b1011c0c1380362f5b03b830e9cf732c006a91ef458850c50fb64d95c91689620f0b19c02e35d9df0753e168ee0abdce0754b70000112588f85a129602d14818479bce059120967fc000034851b98a34838030703a4612e962b00c1260ef945d9c1c0610dffca6d4018cc0d06908be87000000758e3b32d14840058611d962ce020ae7fc080b80000391750a5883054be325e13812e28fc0e017347cb77e9606ab462931c001381545808c00e5026e37e41ae61ec0a299c0005386804111e2c389a8d12dfa0d2a4a9ba8a431380a600758e00e1627e7c8ae400d8425e01014062a8700fc615481a473810c00695afad8820a014820040837ef0db5b2c09622f884b329c07d3801a3f769b36181c261c9047037c61000004f3c83e4d3c06112885c89b4281f54003991701306c7e215c9d7129c00a3809c70114b1104bab419250701d438b18b1871844a01dc0e02a8b477144aa1fee40600000592c4dc703566c9b03c1d0ea425002813000001f0203a34bee222895a8312b961bff44298871ec3810870398e0590c20a7577870310135e1c0a906f8a2248037bd01ac97f60000240dc118f8202c45c703faa70780864079547016c3baa162ed7dcb21bc0000611a76222d5a0b530135c1625b0ff24294f451009704706ae870318af148d39938058288d834538c2709661cea5ac13580b4000009f1933cb44e1625a3ceb21bc0000340c2c499dc030924251d015930de8c1fc705e9c008b61512a0aac430e283f2d380c0103a5d92b8fd251690858bc400958b4b662b16069d8e076bc78312b8c30db4b132ad241174b0041d526c5010c40df1134000002195e737e944700785a000000f3809c06bb8911e06cac16914702c4221f07106035fa70370b11e026b1034b600740e03b48e0a0778c702c5ec8e9250f3e400002ccb15137145b141a38fe80800000,
  0x122c8820202011db8c26c16934588c4e01800736010da58af852a4cfdab3814e05640e0338a2662c4fc38d60055900409386c615abc035c83b0000046ee2d003e200100001b9027300e399c057971d619060b12207fc3146e002db8439295e3304a3a12d8c08511c0390200c0111c0d00000800264280af5d7be122ae1681c1efcc0d2791e00001891b618e02e1c0db168906596ce02d53c88380c430a04b10000004aa8000038d39f3962000014e4a800006a9c0440761c702b85a1e916b52e306703e84a020b40e9c71e06800004786f0215d84e3bb8b10683b7d1a8800f4f8347880af42c5b070348de1f95e1a2c154580a0c4b79c055003ac0aa88084b8c4df38190042b17dbf0bef22546a1a27c5a448d41d088182164d89dc8c2b28e69a2d3f0379e162c51844a2ba98613381cd900e90588dc0835825d1378d602024613895ea8034561c4d4202601a4802a7817000005e9c0ac0766e34f2022dc8a07d3ac226f1e4e04ac9f4208d664d04c1df08678b380d270180517283f79158d601e140d44d0cfc381c2701ac00dd81a592bcb8041a8e01d064b8381d601f14518315edd3811e1927ce031122a40d1a26f0f438a281013380e21c4500fe8c5af31ac9c1cec8d7399c02d82a9e05644046983f4828995298d0e03d0a58a0efdeebf0442d9116242452e07298087f03b4f3814a58b78e02d1607908c646a400004b58800001c6485b05a4b006059820000258e03d04800000711d50ce07883bc40c21870398b1709c09404bc2023780d610a2f3380c230d50d09f95e867855ebfc000028caedd077f6256f404169c06c0342c01c88e9661100000018215cc510c1cfd32c4c8c6eb436810b4000008e57be4e021a2e3c380fa7036ce04bc18eb0351c02e745037808dd3800000214e0058083536bb2a1158e02607fc138038700946128019d138030069f8e079be34c08c52068605a0e162240545a22e2c5a248361f380f43403c42f90b469381f46a6a05a0b0b46974d7858b98b11e9bd6314596703f93e14b0bcf16aa74c23cde3395a735305805558e070808ac146da043f5ea8000030380a207144e0021c04f0342c06bdce08c92aa81686ad769c91769c0f5380aa0432811bf03f2e02ab258108613d03b3910a7e01dc4e0262c1eb7fc20700d4b1641163d02a261bd88b02081ba50826810b898234810533804a15b105a628aedf8ae1e46b086980000dc2c556107c00fe30b42f20ec8f567848a330f5c2c188f4a080d2d085cf38112094941699008b00342a30be4e0421bc2f34c767003ce011085ab2f64601e8843f20cde40217e2be80715803bbb14772702381aec849800348c34ef82c62d5c44021b74de748cb0068e91926404158576a03fe81b62a488f0157a962b00350e701c8086895eed04d6430b2e033783fa81bcee7009992b69c085381c0700952f0a0c4a58e1de0682c4640010321686230afda100000b202016700ecb1201c0db12ae0c0d40e06a810873801270124420201a937ec08117348b02962e224414703a842c08b44b02b7e588100378815e02c4e35c3c1d3f38c9dc786a40fe485a248019132272309485a01877693812f478285a0f841d2021a4a00cd61141c0e81c75c70074e05c9c07ea47881bc9c5a059c0391840000054e000000560b10c1ffcce0502f8253819648b8cb12d962c912da801ff4e02a84a,
  0x7c3b22a61a18af220543c76bc851c3038b00070e076f206a84b0729c06a874fa1a184e038007f80df8e038cda9f1bf53a023a401ef8b122119c23819a700804269962793dc0f01c10ed8000064611da70110917502593380b8308306280000e702048215b0e0251d6ec3334e0574ce04abe8761fa58f1000005a1c05d2c58f2036d055cc833704c7e7022cde1281aa92d1b73eb8c515b3277500e000038464f706809847ef027a80d5687d30288722a0b8624d00606380381c718e03187f00000fe2d2bc0ade4d222381fa309e00d538107f1a68b02ab442dcbf7b907ab0702b4b443396e80ffc01f43826ec50d39722ca58ad461713ca8d2c44052e4c08420b4c1034286b18c42c28089a7df5608af803718cfba2445e6f0b403c21c0701753808ea40d6d8010000068071b888129629838038ec8a016349c056169b8326f8e01d16201185f801cfc1df6015e03800000255cb4419eb8380d4069c8b107962b8145b84a80000640c4760216270340e03f840681889e2d298e00803fdc2c4041dc5842f10b4c6035440198291ef8ba931a738700dc0d1f0010f0f7d2700a80d1f9c0b708b9e7006438f01348f381b62bb38f77c2e0b6380b4144e0e0160a2531688e38ddce005817c208b2070204e0788081500c7a58910e0618c2841854258e002068bc3cb014f670078de302d37c2c0e004000e03481a0411108227c0912a1b5c82c0bc0d128e0509c02003400003cc5a2397cb20de4c2d168e0738b4e971800003c8b16e801483807c056e0e02f0dbca38024701b8b16d96278016a82e4608cc40e9240b19802f4c136801a1d2bdc07000000171c0ae1d220703ec6175c04ad3814c1f60837f703b2f1a0b2700eabea383bd809000001100cc90b4743089133f68400a836e03810c62cb80d678e36b168cade0a8d25503bc72c492467b4b01b81a4b04a2202d6c4843399293453c7001c0818162223808057812650f9000000140043600d231c0a716878104981839d19b51a04810710e0428b4c610ad2701085402026063818c30bc06154026960de067034851d28babc025ea7002474c48d3e17cc5c702ed9d8d1c0f4976742928836c00bfc01a0da01ee0e41d9c05604a6f42c00000e00b1e9417e58934574e806e1169344672ce067806083805e0692850561c0b9168207009ce052134982c50a2953a8cb51955f1a538055d0e06f80600001e82b36ce0410251804a32589449a7d006143815a042ec15638070e0385e700bce0011c08a02bf02165c0ab3810620664a018e616e805fdc369fa0ec000025992ec18730290e80ae4162688b60000330917e3ff5c7436658ab454e11c01d07f4a700d610369c0fc020000007c64961c074034000022186d181ae210afa068c480500c26518400002501b00000ac380bc07401ec27c33a40352a70308084383bdf035f009670de5d9621e07cdc703503d6a962d0378827012c038f28a0c87c7c0101ce03a8cff707fe00fd54e027010c702a65090b800fc1c0ae0807cea0003f889c0c7381a006954096d845de08248701440bacd036d0028801ef008420452d2559658afce0148aedc29da27020c80280c2000017cef6c9ad2f9afde0def657834e01b88507381f44abbce07d9ee1216bca1bc0000521c075381f802ea0e0248018199b761c44c046f03fc8381820994455ced95b13809a7010a9b090a2,
  0xc8035ec05400006d162ca076ac0072c033d098ad2e76045890b176389ce002c0c8b840d5ac45d83818c029e418f982d0000000003d01d9e9c000001e2703d437838e9c12c53aef92e9d1d82695184000010ce05612d000012b3d654d9468a78012a0d47000ee10bf032381a87022c25bb9c0db03554703d004130b4832c4ae1d20c5a500a22038110f501005da040533809c57b98059c444a738000001a491358b47436b1e107b4956dd333e3802625d840825a9b31381184e53837cd89932201007024c5780000060de00003445a4216294380026a1f85a0f96214b0c1a041500d4a1c0ef3807a04048e00181e000003c2d1b1d44c1c0000000410230b037cfaaf062247017800c989500001b434cb967ec0691d2458527624e01f0b4c621c4e45a9820078250030704588000076ac40d03470bc298b1701082a5edd629e8ce066318ae3134a45b64cb8583bc710ad248c2811b3162ca1689e20afa9d959af00000de02b8437b781a0c0df30e1fa0b100000f03814a703580bba109311475411639c184122c5034882d0c8040730fd500e44f991837b20b400000d8f1f6ce00000000000d434c0000661c0fd161507039412800008f2c1867a8924dd80776a7ba800efe0e0579c024a76000004c5a5501d960208e056007494962f86b8ccf9860e02a810ad0346a702908b7a0b455381243a5604b0c9169052e0470124e060015b80f9c91192803299717c2c15c068201e1b010423808c702f837e40416801600002385a008771104cf45891804290f08e380560db68b1490b4ad7c7d828dc8e0570961606d681fd28086ebb5b20212058b91731a01a151ccfe1bd14e0789629d1fad406a28e04101088207a470178e001023472c542d2daa3580000013790a53464e02b1c0e706c281c400000e87fc5381a601dac37b3bca3d3800000095db00000413811a1bfa8724ac276e038661a2a04fd90108806e3e04360c8374cb5e062baf9b48af3219bba034182ba68dc6d8ba1e268a22ba14616e1c0051840000318014781a0000032216208caa9c091021f123400004b81cba38000001b5d1d9010b408293322940800000a105b061bcd20cc89c0711927e1840000481c0b73803b49e1ebc778c24316824bc180b11d15e00000c42a4c195b01c0256818c041268a3b040b604dec1c81c0d000000e2448c5c39451088b4e738016ee0e0e02599c643800e70000004a162722bd8c0c78c37db9c0ca9ca981c366be5c1c000001100732c128d922b9a6d9cc7a4c0096bca4c3801c30800005e9c00c02a7a7005008289c01f2440000309f78b010462d08a0f308032fac27f168ea1bf922c81bc6103816c442a837a796000000f60ab18e02882ff6021c45783c229402daf8a008e9e10b10c1c019381dab40ac0d203839da02382d2364fd3871b638000002f0e05584858380ba70130e0020104c00f2006bc4e01f01f11380a228f78b10fcc0ba1840000194e0638b400000a238eac00d21c0bf08a000036cb110101fa380ac06b240472040da31a6e30a15d8799c000000b80c78ce0509c0000009e70350a7349c01c9554044355afb89c0f203478701341f8b1c0e0345762889cde1396244021eb155741e3c162270f79e1a0b45a3f8baaf8835004232411f010010212670218914a81aac1694a702b9af6481885949b2bb35e602e810d10c8c258af439d69c0,
  0x912c5c2043601ba817b8715c8a0049c3f8f80ad71481870000001127f90872c206b9c0d7e509a95c95028c2c38c03e2a02c5c670328e0309624f0deae7017037e8810e73c59c00780e0368baf72804c0b40000459b4860e1c67014c040b8687a5954e2d144b10693bb08ec746f2c8b169c411f2bd866f320e05d03ff82c4f21bf58c3a12123a186e230c0000559c0dc2544ce8f383be901a72381d04a8240d529229a1b20630cc403e6971931125a06b0caf71010b204c6e663880a80000f134704cadace0719c099034662937c51191b600000d4102dcb1244e23c281960404c1ff29c08900c841bcec3400000a52c4ce70284e008095bd08b5ca943ce06f1c04c380f4727a23dc09c0139edaa040aea73b962a5014000022ce3b09c07c046f0702f00d3d9c0b20de00105548d368af133c9ba703f8e044bf3130978e10a89c1b583f572c4f0e87c80abf01a15080d805f09e40788b512e1ec10038de411650f02ca270000005119f51010cc106f803ad9620e03534701a8e0619c0b5865b655828e000000000005e06a300bff8b43a15f9e58920e0630a7330d060702c9799d8859a03400702e425f50b4fe2bd2a703841305967b724eb48af8d62998a2132c4601bcb411d400889408120047ce005808dc6c9ea0209084ed9bcae608fe1155012a2ce7fd22086702208cdb8a4a72c4768e6e8e0121c018380094b400003d1163706ab2040e01dfa3af5c2c0046ca140f8e353642bd922d2440da98077f245aa019381e5a0d46c0c3d657a2491a39bc6a15ee2700c048a79c0c802a000024def8f129bb7976e042483afab4da104cc22e2a4b15c9c0570200000064e0799f95a2c5a40d9745a76cfee53812e0edc480278537f02882069885d518c29c112fe02391ebda010c422c64719a45a080b44aa445a61c54e004160db18508097e05e9303b00000cefa1c0a200000d304d52703a41bdf96248034f62d09800a4314e22c4d44aaf4044e8a04515e54057004b4a9c01b787aa01da5d11f01013076c4290f4c4869c0c008d39117448cfa12238175ad378d85a1f1c02b3805408ff0e0589c0aa59fa20d75a333a1005106c0000048e06e01a60002e604f980d7781a573f982700640401846e955092115b4d300000ef15d367008051b32a58702f963f690be8001a1e0c8192f800002296235381765880000608c301076163080000000005e9b96a3098c97958c28195c7c70301f7470c28b38000001f01dfb00bd23c8a8072ec12e31c00306e000031c1dd31408869cbe04189fa988177c38006f5c8a499e80ac504c4cc97ac42e48106d5f0dc0222ce0143ee178fcf804f24083006f211845e707d0514b808d221230701143ec1d7ea32014a749dc31b60dbf500f10006a431ca85bf10e87670370e05201af30347e08d4dde2781052381a8308d05a17100ac1b7ac28800006ac6e9922c681e87437841c0b60df4670328e4fc0c400001a0fab00e00d0717136800000240d339c0f43932e041d8c4828100e381802d220e0348018968f127022ce016962f400f48069785a32882770035e569701180000c20205848abc0e2981701381a402194129e07f3e011ae0ef11c6161c0e6021d2069ba4f9683d591451670190e0790b4953802e2b9105a339c0000003e489c0e0009c0ad1e4841e8d015329bf572d1a67016cb1420c9823813a28a298054826,
  0x1ce27f7c05c29c0040596e09a8c00d91c07a2720000219c7df9c05f5f15c309805a0103bd307f4070074e000000fd691e41bd58e04a9c00122caa70000e073176f3b189c004205a1e8c9b30205e0411404318379e3817c2e80000c11344638000002180857119dd380e8ec88812fc9bc25082440436898739d1d6168000036c0a800003638052068d81872001937d9ca700b4510b9c04108a0000130327381ae32c4f00696802668075604eac0a8000022c92f41647c700d4426880814381342bc5ce02ea8d697e1e1149e434c0826ce2c51c70134e02c8baef2c5ac702dc3fdac86cc714927026262ff1c0111846e0078847021c09d184582135c518102a00001e62d3c87ee48d098015746765803de80b8e035b428bd1de0812d78144520218ce0141891c0e32031209c1ddd78721a1e4214e4046f045ca08a5c15b54e0450b4122e1d6700544b00000620c18c3132cf0580172a37fe0703883265001420e610fbd5c1dd5996296780000248e00f1d0590200818f703d439c0cc3b200001504299588ea381fa01fe461509c0870342c056f038e4160643803ef3ba1f0f317480380cc3c520e07d845c72c48c0eec96d25871923806458ba8347e07a000001058268e020bca620200a5895c12a48a25012c0c06b3ab67b43f00000044b5f46d9016205002000026ce00f916003814af67081df008e9200800002e00d46ba5db943be2beb0081381ae11d3e761588e05980a471083c2955c08112a06c2c5a6703c8295f025000004e057e4cd80000d12d0261a2b80d288f14c3813a042a40d3291642112b048800003c8103738130703b8e0584afb9380b030b24e04201a8c1c6f0019da52b181a0000046b8c3404789bc5091554023900510c98c3a133270044e0009629b046200edf10080000413815e4038c08151bc7b380da3c52dcc5b12a47381fcbd000000700e97368522a7d020ac808d3201da192c237a1036602c5541c63000ab1343607e927376869b08bf54082ee2baba38fe9c00000030097a871e6812ffa016ef7ae00ac2801fb5dc625f9dcb441134191a6e607e95ecfe817542b0f201ec4086781074a73a50caf532be0ae6c3808c701c0af2c140c698eca054ccb1650d2826f42c28880b02e1c00704aed49ee0de500ae5160400c50440d471bc5b1a7386e10c37d61c027077c0005c4e05b07de823a22619480d44007a004d54a37783a8787a1515e94589ec615b84b0800278700dcb100000ee3813816571f76780bc900c1870290527d01afc381066f280e06a4ad8d244e405c62bfb88a4af0c92e0721c615483300000ba83cf4ac6a033cc03502a53c8082689a8d381a006abc576f03b7f380fa0a928f221910320fe660b794b10f823f803562007fc2339339ac0ffc458aece03d1c0fe11d923cd38e05107b63033c6562981d9086844020101bf906226a06a6184361c47a689d0265702b88508119f733fed300f1a701e0e0131c04a2c58c7028c5a72919a914600000d8164303184174a410708b11190057271327002cb1411c0f93720000384e0118b43f2c59f22f2803c91c03f4218b4c6be82c08c275693cc1a788617f9c0a17b85946a1c0d80000b936504726005a370088538190701ed79cf0237f04db201cc01ffb1198504bfe70394ccf2960000003c70000003215be7144b62eb2403938aecd0de1a70230d5bd1c0,
  0xa23801a5880000398362d3179127b34b173b893138032578b9e0b89c0ba3811c68c8ce0181968638066da395d1ca1c0381104a70304e01201ab3015d0e7f70e01f03deb22c82700241ed89629f261d630848e000000b604d224a7487f33c5a650dffa700446a471c00f04d94702c8445803b90380fc30b05c76193cdf1514102d446141025ae79fe80b650af548a8093808470224b82c9c0156b600003d272b6015b0245ca4f28012cc15e70144d00205c91000000907f091d99c1dc9896571d36611680e03e15ef525bb809400007497ca32c4000039800e6023f3035db5f5345a444340602e1a01b14043f801290203b29200137283ded254e46a9894b3b0178402046514cce01d1980d3807070020038c9c0cb035886f01cda80000952c4200d838051a9625c381ce217740865ca23a035a258bb4340000064394caf1a0469920b95f381463a65ccb840362d081c4cf621c30c07dc0271640d4e46a2780df81889c702e28efc9c0f97ad980ff65b808d7b3032c3806a30e43f01ce0320880dc00004f0a9c5380a01c7907f8b87fef2455e0683c6f53962c002110580a0e0581c0883805c324745623007c306f76043b94e1c2e6e92bcf6719cc95210a9561537cd6100228a8b4ab1691e58ad1ddb21c07b38000002540800000b59e52a70154e00000003696ec0683837be1c0333818e005c63ea3962783813804035f60033682169ae12db4b43c962307418c070244713807e106d8c58904b07a0a7000000458820e06c1c003200da20b381b000007a5e1c211918914b0b4452bc4f38514e04d01a82144ae615a400979c0ac95a1c0b0e40367c8426a3f165e9ae13dc1c0381c7ac26015d49716257046e80ec488f0000080245425133ce0550109c2c47a043300a96040f3221546d72c0d2480b00000ca0042dbc571c04903562041e842f9054011a1e8701280d739c03f313ca70050af24c621b2338c1038ce01fbf7490da410dc00004d960751a6ce023941d9b07b6c8e8b40c725245283bd3020042d07df17e15830381346980000421c00a6ada02d0ec2c341222a79d840698c012c8106902af2069781aa01c0239004a1a208697a83f06184c00d50808299c0e20027a0220000b683b68380fc1a014b1009c01f2c53a01758e05c9c01961dd2099e0b12e026d785d6c65aac0818812990347e1ff8c44da1bc7366b166f3dc2c129c000001d258a94156681a6c380cc6d725ecfb9629d021e20414403e93b8a4380fef0c9045ce9ec0d0140000350e00a1c0e34affedfe781db10231c381c206a44e027a1684010826608a88b7be1423819c30b9def5d9bc7a2c5220dcdce0750c53a29d7a2d32404698852f2c46cbe19c45f781a3838111393aa8f4e81a00000f2701183ead9c07438050ffb9da3ba810bf00c50ef66ce03611c740393401eb8e0408a4000006458b98de7b960b1331d230b3002541628016802700444f8e1c0000018c1fdd8e07f06fd802f1a09b740aa7162ef116b057a993da81c0123800d14914e059960ef27014126e8e03b0a8b90e26658b2c1b7b864e6244c21bf896410962a93804402864b1000000106cb62b9cc083a316a82c5ac703cc00b9008fe3787446430e07115e563eb4812f18c5541c00000000003a0e07f8b4af0c29a0a8ec22bc0065b1d0e2390cce0718afa33808c7002c03f681a2c10e44589c40d00000,
  0xc938166702e8b15f38c7e0e35e700886d8c1bf800fb5a579345a420b4b26c9d959494ad5f007f5380360d824b444825ae2c5bce580000430c27d169d2700169a0000095020be83380e02701a563813270268622101a90380c40da6e20d71c05c7c4ee58b480d5d1c0691988070080b110815a138186fa92008520a8a50623a05af0228e1620a185d408dece0605433cb090c09a00e06a01a4073bc0700c40d710a4ce5e17a041c0e0458fb563800000000007dc91913806e70000000282adf1694a7031c7c001c0252c5245bf7c807d9f4ff035887b8dc3206a01ee1ee000001c038b20d7c255d67028484c206f230d1c60da05a239396e62b00000000001c001e6380eea0098804b9c0b62c5c270020b15a8c97e011920facc521b09f62381367013411b69c07b0d1ce2ea80e0149c0ec0e32830bec5a0b0105313f220abe400d711a1679f0870220e0760b49207fdc7034ce02e8f41a11cd07025800d792a85380cf045d4e0000003d0358a911e9ae6b1c06238094111bd17e402b6729d546f3a80e0588400001e4701b45a65922cc2c58e70350c38a1c0b407eb0eb1180d0000000000cb5a482632a01a00001982d2a000e290d261693a48bfcb129160a12040821474e0139626e2c55c34fa8e00e8821a020842d0dcb17505cb614778701a80af900b000000000032a3f512a000010058b0842eb0a2968e99a0dbe8e047c93649db87071ec5a13017c11b6293ebc0fb10868941691e4265c0d8000086038f206b2404030a292185c2802cc05800003d3807c70375b9cc01aec08fae7000000624b4c81127246510e04e127010037805630b1171d55700f5e3255cb14e885cd1d3ae70178b07b4130738190700bc1fa90197b78a685794cb423190b806310801e8b11a0ae02381aa6a534e03d9c0b51bc78702ec7c391c0572115067a68084815a0b2bcec0406c5a0b1198a302000028dc0061c0e73e4982d2928968868733814605e94e06401aeea77a670350e0128b4c77e1ca7022ce07e026d2380d8041e003c584b3f802ec7036cb10306f735923a0724ce03080886034512ccece0071006275f8a0fd9ce065808903806870098615d9c0e214492589d09fff80e10381427034ce055162000010a701b026c2071533815634cf217a2c31b2020a21be880d199b37f2c47c70228e0213cace168722d000001c0649422df46580cfded807c33811e04000003b3f4e800cce28cd871a83fe0e015d527f14649503b77381c52e9ec50f50a801381f828df6711c1c0ed02802068000023100c510ab4424c0e02607504010b47017042cc008593f02a100adade706f572c5dc2d3f05a291df95312b2700a813001c0a538146faeece07701ad7933ec702346ce2085eb1846870184e00a1b5000007658a840d2a9c000001a27000957dd8b4000002c04028807c1c0dc144ea2d379be3d4df413805a292c804719c0b01c9540078ce0771c0b5380f712f88e03d029892c03e06978e00308bc5255620423c61094621102edc00748e0738685e0394888024137c8d6bc10ae628968e0299228004c6c1fc9cb1451c00f0769802000000d801f2317507d434de0000038201f82d1f803ef336dc1c72658a6c087101af70cb067016c04551661f749227661e4f528071849ecc58aed2d6f1c000001d2702d4e04406f1d3810f367b00d3109a19380aa70094119007a,
  0x9684c0000118af5bbcf10035c26388c33969c00620020442b037b0807c98e88e6f1c8cf9f008fb15c000016c7880000ab14430dc8181b9c0b08d3804c70094c5bd010d86be4c5da28b12e1c01a2fd7c0d6e81dfc12200380aeee978053a9c05d002d919fd5ea09031407d3d20401580a19621607fa205ede6d528018e8b21830800002c12240021722d15400fd825a19be3c4a9c005fe9c09837800003140551cb076245f60c91c0bb996351109ed39a705a640b4000002a8180000519c0fba8b8c0a87cde5005702192ca007b40e124754d93d3e58060af7488cca0800e0700000289b03d0820658a540330001ee015ee290ccb05f0584a020e210a2862239c0f0731ac701e40535c36820036206b64af029c021034446260069e1160603bbd00ec00004102b363818a6a23c748b0122d29af002f505a690e315380322b8a85a649c0a031800000e874d406d7375cac700f0b06b9620b14d422d134e0449c000001221bea8086d39f0e08a2c2b91400a9045911b800002d80d38010600764915c10617e1c0a011334d10d4087680182148b816c70cb87815cf18418702dcdd6c9c0e82e05c5808c612f0ff5b4080c2b9899c0aaf088380803128c0545962c62c40000094e02e0065e9afc228b08624c0b482380020b5b20f731bc9c379342d09474ca01ab026dce057423a368a23a22000003ccf9c68754b162e4041f0e05001cab2c54a701f1f5579c0e33802cda35c1280000e7380a8054f0080b311f20542aec8d00d0caf8972c53a7036c51329c05678ad8700a5f4a50bf4f0fac8099800d79d44478b64a6f252777281fde0a5da01d84e00f1c0faa64c000489efce1ad860e24070060e01f0b4b80d11e0f4ac232103140077a2327402145ce13c3803a7020c03b10417d12d74bb400005381aeb380c07016c4d2606f9d3813f21a740d1a801078ce5a62a6037ae1c00b02000001a97c70440e10df8058925805c1c0a617bd2107b5f68000005381f40ec0000368413a16826703905a2e81af92c1b006aac132b125e02fff006a188cc5068ba233a0054102441d30dc035d2662e0af000001e1680e1c7c45a638364a0764c4c2580d00000c582182700588819058f50ded021698323b4b3d0381b47023c208f83b0400f84581cdd486962af3802608f65ecd19624a0767209524b05640abf378000027cdae41c048015407014cb105d2b3f035a4702780d2d46f00001ce701a43964891580208f02da818df9c04e1695c172b6155e162eb080c87000000329880d3815011400006c037860fe48eed1504e0bca512c5327000000170c4362c5e2142a17e4d825026d16474455ec68130ef80242581e4e01a1c0750765250308916f9c04b6784c11400001604226034c04dd181ae5189b32c5de589d498368c2580deea022fa56eb0ae5c6fed870208e000922b40defc0225e76ad96293140c437a205a0c8c22b00bf4bea800d4b9c0449e5d304f5c23c14b53e1a9721165000f70107b0e3bc0ec659f19478d810b4a6a5ace05a162ab381567005837d1807f710a1a110300d139c050011d8588f67ef59c0393182070084e01f9446975e3a1d400000606fb90359e098400ae19bb26026b43500000769622800e0e07c2cb104a1398034ca34c9dae32007d50e2e40d51ce0329c0f63818670a98b10000016381d070204b1123dd000000737b904469007,
  0x7670000c80f16202090e00a99c37ce0c22a055566bf703fb5962c0381d430aa8e079868af381f20ec89f97a9b56a381a07016c524b0850f021e4289fe6e3e162e12b14001c78e009807f338e3c095cce074875d910bd058ac4565d1c0ff116d0184fd72498197b04c9e5893813481c03d035f02d018805f3190a381ee70064e07e0a54d15df40ffc00d4e81a170352834c000000000b86440000039d559010a92c5085890c5a5e0104a381dc4c3240d4b9c09010b9c1fcf8b11c9628518956994941dd18af0b185a0fe34c564c9c0423812e7007057581c0b2380484882ce032007d63819c055ace057815390176c06874e05b2f0810c6ca2932c9fb09c09d2c55e0432809c51e55c021167039820ff81a25185e04018c46159c0d1011bb0e2e451e49c062016acf755100510104637826702a92a6c8c2232685e36c0000664c8f419db458b840aa81acd52c40a06954b105397e30203c0fed8e012b030d245589f9e8b1158170038000003c1c4981623802047040a804341c0f83819003e61e3dbc4886378806fde83ad59c0c80555c05438613f0a2992c49c34bc8e018962d17de2006b946142071b33817833b8c1dc49b1ac7391c703300421008a9111b606a098c5995ed1381186f004e04e9c0b30de5406b14038f962612444e703b4a6e086ff903502703543d27808d203492488a8e04e3a6d402e7a5787c1d80000043808a703d83feb4747f0217408c363c498103310b4101ea40d2a9719c27c84703b8af3381067034401befdd3d941a3138198116ece0139c072113dc22c0000229c06f2de00002f851188370738106b99e8222a0c2b02b15b442b1c427162162c46006bb4519081adf381fc041b0de2180a77b172a057f422a32475a004981a190b12c0a57803fce09aace05896200000e858a0095151c07515ce429108e03c023bd7b326702680fb48230e038d8042640290ace8416902700ec5a168014315d240c6f0953e8344a152820fd58e03883b7603ff602a5400d0885a6002bc0ab04e047001f402b047031442048a2ee3819470000002c96f7a3803e2bbe8e025100c11595e3536008419c0fd2c0960429d78f985c67034562e8da63f83343a00ed6057f883bf810cb1308430b58e066010ec003965887e1a098b42a076f4069c8e0470b42b0fe7c45a2c8b740e8a22c5ca0fc00002f533f5307b8701245a4e0063a2445eed5180a8d162e02886465de821690c253380a01a3cc692a8104d22152ebed042908c2e259a842d2e80fc31cc91380aa0c38cb108118003817c22b1ce03411b907817a5d2ecde573f200000feccf645a271593893d6101d9ccfcf96200000a800414e07e9c0f20ff101e95c008b0647b0ecf8700a8e03531f4b016e822fc0038cb9d2b079ee701d820ca162930e20000358e0139c07d3819c701c4af090712321a1c70001743201500000d27003c0e23806ec288ce2e8100d52162671e9387b8e8e05301070343f606a5837eb010af8658858a901fb284588787d4097f405de03f16381f8701bce0241c08100e3406ac403c09c01661028308a8e0691c0660347e70324612fd0cce8330a56114b1070a80246d3e1060255e00080c185f936400007b3aa6f2c5ac703ac5a7f9bc3a0e22e580e40842b5da2380a62d084b80001a1636ec2217600858823e3035347022698238b4fe3786657a08b40709e,
  0x4a380fa0d868de001c0f23feb005c501178cfa5c6b5485787898d115ee02c59026b6801b6810610de2c05fcc6480000e00b7cc700d85a090c25b0342c2143c3ff88d397379d825e38dfa3b0a7e380ae1bdf4128201911378bc05660e04f92a6636c000020c044b0a0ff2c54e403803def13b29380ae1070c08549c05f02182624f40c8000023776702d0365a583bfa117400002900af08c486021824ab797dd48234b3814e01d94e03f810102454a70000006281542a192c703785d00000d2010a8582ac2286808223818a2d1a022c610dc502a00002945a5516001002e105b500342b6c4b6c82856a409530c6ea21452e71cf40d0c8d32d01518186f41d9a8410e0764457aa49a41160000017201f2808438c5c50206209584e04b03d00001b600400002d81ac830fd85fcb09a439c040232000035442979c00000000000f022730c2fc380b82d1dce02f0c4cd082000031c690f962f70d178210000077bfdbe00e2858b3c4280000450037f38ba4e000962862c57628d2187228ac1e3810e58b14b13c83b15380bf1b2140d768a4c8381f07007008520e37d06f3d015fc1892036b380c902126400cb00834a78422d00000560b4f26a79a04df8e048b9b4b3810e7e68ce0400b4462c59c0721ce03b9c0eb381341f0c8204e1c0202c4c806a88e0451c0e2381d470060b15783f731452c3e0980d54810d80112a05c5c5a5f47249034645898822a9ce2ca150fe055d4e0000007c38024dc6e61a6abb2152c58e581bc00b583ba004600000b46f230fd7a98daab8c1ce04c191150ef68581b4131500728a1b5e040e4e0353b036380000007837f90a30612dfc7008438a5040a34649c702a81355868a36315c1bd900d1a9c0f107be9236502dc60710e381e6562fc5a341f68d2c4c7430c4dbd8071ba38184d862411a18088f380e802cd451059c0de07f9421400000515b000000c2998450179c00000000002a4086e8b8680d07d54c000007162be2c5845880e56f080e8210a6e193200d548d3642c4680effe9692810e7168e8163ec4c0603b00000fa5d99cb15dc64db254fe08ce4e0790150000044703e41a9d9166d3e3b02673ce0260c2eb0defb3aa60af3d06f150766a01d843d67974d060ce7343b437eb9c0cc202e08327e238a06f4b9c6baf4c56254a8c2437a7e870188b10a83519168407003022721475b06a6a0da4c0aafc8962826102940000121c00a0345058b89e084913000006a1022c0d4cc411f8b036588a8044e016bf15ddc403714d01008118d9b08bf50e06723d762c5d010678e01652d7f0359604254e01b0aeae00f08589c80d2e1606b2561c70154694286673a4b2eb13e8095181aea1844e041c0c89732a24381a8dfe24e06c0a0e9158bc12cc27d000006115c9a0ed7442851c0109ffdd3656c5a00000e10214b388a520638319a04661050d8e02e9626aa805a2d3181d9b83f1a380a432400002d31c68500cc0961837d01c0eb37858e3a8822bc08481ac7a0f1c8592b71c068381381862052241c0730d1680978c1df90a400000000038811ac010bc1a6000039430db815811ed860234c16f59c0f23352009800001f1c07b381826f338e0181c0bd003642d088e0391c05d0e9022d138e0099c08a0341e7000000451c02d380be04138e015810652c400001640d1e3c5832c5707045884c59c0ac2c55e071b8e0779c0,
  0x4e0556a08f900d61826fc3809657b5437938b4e3077ef0071ce03a8a1a197abec34580fa79c04502b0a30b2c61000003502a000001cb13e915fa0f600000b184b99c012192373d6a0b1751c001188660963074281c0742c5ce701940580000d3169322a560625c83600001a2005d0af2219c8406d02ef8cdee80000482c49c0551cb100000979184470284081315e8f15ddc562200a9e80a4d3804c67c00e00c0d4b6003c2464d8ca040067d587221bc900d248e950144280407df0b90017d0ef5c70254d35b9bca2750ea5388c0d00000733818a36ee8b1730bdfe01190fe109e6e196232381789632c5752831a4188d036ff85a6a0372f2c4fa7038231e495bd0380425020c510b8106438fe62bb5c08710b4da3801e06bc4d5cf47ea038000000e81fd1cc2a0002380707861779c0842c558702dcb16c0b87f5adc230bdc22d09c00202a5e701fce00686f0c3507a703585c3c026ac0350d518000032162150158ef1c205a5e0c92138178701fc05f181a6c0df167efecb1219c00000070583501a3d1c000143424580000439c01b1420e283c03ffe34055380641b7f8119e1c0980ff24005f1fa5e0c22b1a7480298808068c293035c4703a8e02137fe4200000003c42c73ced2380fe2b33c2a6900be02c44e005f8b0669c01e021e058a4469261bc922e8ac58a74e02583bb3038601f9525f1f0414802b988a5c956c49c05d192a0004dce03a1c0372413a701b05a328108415c0d5ee682024815547b334703490b6380df000cca004a8008213556381ee1f4780d131c0492c5c0dfca464ef9227916972069e437f682550245e20da7ce005d39077a9d470000000d8195f380fc043e4af00000f3381d8043ec802520525021d4442bc0d5480e0c381c870178363703b0000174e400000311c06a003a657ae41fcd1c0d802aec104080808162159a4e06f0f284d7930280ea6830a58d7ab04b52381b008ecce07a162460216e58b5e5691962a43ec920402451469c0291938c1be6c57551c6c93806a58838e009a129faaece021e41db9830d4185627026c897983bc63987e022e09e743869216972094f59139cebab04b6401860e0068d38038000000f5c49a1a8fd380a041d86655507deb12c18049b0204612d492c518758203fdb1c0000002601c0000758b4f5145c07009c61608c2a4381161bd1052aa86f0000000002e8cbd99d0330340c2ea30059c4ba0c02b92069340468035c700cda2151c03d5823ea145d058abc0d1c9c03715d7e0d800000f8755f2c4b42d244af1db89ff9d184069f4e00096200001e03a48c337f815840356e2eb10af011c01b8c8f6005042377110e09b8d47030cd3ba9624f9e4b6ed6b81fce80cb106b0ebac0000000686c8b1340552c0853127000007a09bb0915d82665245303395cb14481a1538034069f4e0138c3513806c381d40d091c03d89062546b412a4007ab03450727641b75965ac7496857b903f8f01f533817870388040481a39033a4702b804511c0ab0213a2ff6c52349c0ba3cfdc58a5c1da69c0b3381ba58ad5a5f595ef12c56830b8813248df000004070190e013041c21505e5893212f1045bf232a52e100e04701c5426e0000000002b001661fbea700c4a3518b48529adc58a70b1478379e0ff684d3cc0d4a0416d02a70535d4b03f00f990d1faf40f4e01b11083351624b67ce000c85,
  0xd710ac49b7f00459162870828670398034c83b1b900dc703a8b1781c08a02a9abb91453800001b03454069940a8c9c0fe3121268139ecc39c0fe076b2589b0b13081a09081032e254b1160823a003760400000289c04a8a288701f4ec3d993eb40aae700a03fdecdc8688c7070000006d9225407b2c4e324c56d1621f16892097f8b17e0122066372280fce02203bcb381de70084e05d1bca5378492bf145a200085d381a400400000d9c05e38000003f0165801a752c478104881de3826a1003b8702b00581885600025a2167ce02f045302c49470014b121ba95e98691426fc0d59810571445a6b3ec1f1b9c0908c82e701793d799c6d6381822d104082a005e0380b608a3dee1651a8e3e27a702c4080c1c0db07702700800589cf100001de70010806395e9d0de0000238e000000bc8b8380de94b01c1c0040df38208a8182ac62e23792c191e444e98109a2451401d985d0292245abc1057a9c1b00000ae8f5daf73f88ca19c0e11697a74f514e489c02a014c94a3980d099988c72fa61fe84514988be01843a01df995de260cf380963f0882bb881a9b179e8c30ece033b3b2f36c000036949d2a8c3417e8c703ccaf260b4f61b828703e42c43034dd1845a589241de68ae73057f038f8442c59c032380fa0d6a8e05416281261c8f894451ad0102f0117809aa037e80f1ac380840c4acb1161c0f3319780680000148104c0823a054900318136fd3799c6ff68e0551bc9b15ed00c4a0273fc04243806030b1ce00000014290ac5895c8b460c2870d1ee45684b02381561594082d000001d07350047227014008363f8839f00e2bdfc056b0c47923ca40680000520b4de1446c702bc1281aea9020ec2703985a4b8365300e7e700a8e0428c80402a62dbf84122a1bca03540e63c8426ff87d7933c0270170e07601a40381d42159cde2a8089b034bc2d374e0249c0d62c59658bf0e07095e7f379e85880000050a5397d3ce505ac2c051c0c8380f658820e04c80829034be5627c0d43a8de7368502d3fc51981c06c039b258be8615582500001caf99f82100000e02c4d6702a818cacbca6380c2c4929c1f49c00a60242589c841690aed18c9d6700280389d254f3800e0b6c4980d8268e03334701d01b5d9521a1857e1bf3e788c9c004148d258854e0759c0296aaaa70000002eb73051428804ff4e07092a0014eca0fdb8c933815d91a81a58ab037e4b429708c9b43c6c16a4c083091fd27030e2480000d53813e2ebcc083d020b2010c60b648ac721601613f64309725a7d50ea32f136b791c0d5b07f0f0e26aeef8d532e9603e2c03030aa4e00e015ea10be012ffce000000f3381826dc000000000aa380ba1be20b11c02500001286a23061148a4cd1a7ba041a012d1008493819e3080000080064a0020000120083b0a4a902e7c08de0b14e810dc045e730b1ce0189c080516000007464a40ea000017ee80fce0000006300a581c6640d2a9c0d72c56008fc40d7c18f322c492055d06124810df07dc8f4fb000e01c03878e763a504e066071b81858670020e0189c02e1bc842d278e02a058c438102bd328544f1c040380a004000003e8b44a3818c1fe4c3d391c035025322d6f942be40a6c2c1bc70040e0249c08e380d45881c0d10162fa2545470260e0188669604acc30a0e20d751e232c4da66004e05d8dbf3633c66f308047ad34,
  0x9c3c62070080505486fa613ad470094e07f81fff1bc8e1ee5817241c0927a67c58bd0e04495bd5059dc70048b16b2ce4c021146b478914b158ca83442459cce07d823400d122fb81812d5162ff38184041d8e020527602359e0c6fce04b1c09418ff47015c5a63b8cff270a20566803a13406407e00001d24af616269a89771a2e809921401d02e0000378570000000000d4b1a48af641c0640de000039c2c19162c4379505c04c0d2bb3b8f06400000ec208a162bd3816c04130e000000e82c47a7004c9800000000018c2d0d5aff386fd81897438c60b135085fd201d667b24b17f875850de5a069ca41800002d407f20ee3cb131808cb02b2e01ec4b021816781446229314b1288c206378407021469b6962d01d374023a40d690017438562701acd000ce59d01152ef91857acbfc5c135401ca445f890d9c42202e0e16598281c000000c28f901e1c19a949039ee700040f9e92ae4289a4054c063791c0f604b52656d469fd15e722c5b4700e85a00000392c0f225a64182b87acb18636701a8229b0076f15f4c0d4c0e07c8b4c9185dcbe3191beb81c000008470000007e1c0d20dfb270198202301c061682c700740e6b53c8016898702b9d04e0cea22c1ed185308d0c9c0846070410698612b008b9081610c8000048127cc6f542d90d86a000007c66c4abc20c214938566380000000000521eac508ae6703e4b1340b4458e97a5a02c155d82a72380c022fbce00000051381c60fd025c6d0d0ac69308291ec37a90c34b456fe579985a11966e677b545d80000281c06e03860582e0090481a6604d7e5882e83a69c010380ba2d1cd83710c9dc773667021837a1bba3e7d4867000000000002e71254700e037b2008ba0cdeadb144e000000512556cf9438e037962c69ae4c20fe461f29adfa08034007080adc9622a380b658bac3a9b82a000008a70131d0000003e0160c1307cb12c83f4104ce63080000161c0653368a1bc08e5d79c04f22da01fd958af016222381586f2428e05001d810b3266f2dbd9d81adb0e23c702900d77836ab0473e08c4e4db48088104a2a61c445c4a8b42904a0e465cc500d8ab260dea60ee057c7a1254b2c58a04100e0490b44a76b0294998b1598c26c011246262409ad801dd174ce215bc2c063cbe30b96848160e04acbb881fa534a0b46380000f275d8a703e469cc9c0000012a11370b90337b661844c0d2c6150d1c000000f070109642f35927381b64c000002417f8802158589a680d6927a4381f070394e053168770de000019ce04e0821a3804210128b1619ce781740e70080b1052ff701686634e0ce02891ada1698c7654c616000ae9381227011448571c066168842d22c8822962270356c096e0fc9883b460149e37110b15001c00000ef172a0034f9c0000010e1bd1025090d01b011161033ec4b49c00600e4e214a4e02815e3e14b1ab13600bca1622314518069140d7b9c01f378467020d7a5e1c06b07fae09800003e81a0e1516e3f53044900c297786c458a8cc5d93e08e4fdce7032000fa9c0463800000270e03c8840b758a2701a474ca006b20835d6432403c38369c04be083000006d1bf432c1fa022d45a4e05408077c4702406dfcb70cb2b1900430c2033a06b8063062d004b11a9c0f8039460ed88952da29ca14416e32a8087701afe81b1687f70e05832fe276d4006bfce000000,
  0x6650e8e1b52c0e681c009251682930042611c0bc1426269f75e2b60a2f3381d2701a00d00000c3380267031437c90b43f3121ed90000064bb7d007ed2863380e05cdf0d2c5827031011919623e1848e702dc3ffe01c310f60a8fe5ddd449c05ea097e018a8e01a007a60ff882a3f8201486f0b2d86270130d23f8ec513814201800000b8ea8963608703f81da6864eb149a6e98026deab3ef604be40985c61599c05d08a42040540aa89c04314590701e8e05a887c38fc90ee6e89a7c1c0000007f292383880000a30df1e703e40d04807ff096f4316601d8c174da2447630aec1ab48c44b273c07027cb16e8e33e381b65d23c1dca524b23818e588e9e830b57e310bd2f229811f60a25b6d8be6136442cc04202570420c5980080000290343ea282c1ff89c089381d628ce58fb71015293c900daace00603fbb0109a47b51dad8218ec0203c023585a4d841a70340c3532a8e3906f571840c400e000ff9c02c380fc098e804379622318588702ac3fac02cd307d5a0b68804031c8c10021070298de5b3f85112cc709205e6e41c0433807e17474b1118173f02ba804250615abc61f03342589f4082052754381c421dec1aba071000005e58224e06a15eef9684a683bc5a6b01c123811e29c000009162d226718069bc1f9e8de0e18400000e408549c01e168ee0c6d036888a08d31594d73788c80015ff15c6c069d0b4c79c0ea3813006824b02f36f1d66cd12433daf6986eca014cc289a003a484509168902d06444ff1c08e2e5240ecda75c80874e096f62894822d7815323800000350189b008de3802430b940a80000f00345201dac547f056702e43a3517a28a0159f92bc782bb705a6b99a617b2bc31d500d418a4b43816410bb40d4a03b3e3816628d606f619c0ed233d806b787c2f83bfe019b0ee19004503dfa10ff96054a94496b24de034987001ce0050b4a33802ad38205a7f9c03906ca8e50e0e05f8232207e42701241534811d32c5cce03d408570c9580cbd82d3c5571d21b123789c0422c910906dd2077c87010c9a0f158232f6a0702e061211c0e52449070000005f0b45e380a4cd8400d4e9c0b49cc64703d4b15f0c2fe735b67027c612ca135505548025c412e1934913801e041601d810b4fc1699c7e264778000000001d6c0138e0281f60817400003e5451c9c0f444d1220b05a0ce448e0011fa588ac080b836d79ba02701b8e0434e4892d0f230a8cca880b42b0213c05c10e0119c05210ba6041f8b1280411b39ede703c80eb03b8ab3d00e06b5db1b481a00000c4f4dc8e0169c01e71d140e35ccd51a6da806c0c0dbdce06c1c0000007a117e0043081a933807a39340e6c4962ff0350a340ac0d139c08a213aaa46a825b60076703580043380817025ae380ae30bd4a06684b65380522d00000441c0e103e76224043d00000410c9d754764e01cb5cb907d446f1e05500008fe18500703b0bd85807f11893a135a81b2701abf034b004378008f962812bc000012ce0481c0dc14f0c05c8672e09620000030700e89c4180aca70600000f203ef9e8eb5df70702f4d7558b6412bdca2d3e00ac0006403808c1e89c62410108a6a7a20985d9a338109918400002667e43930300760e702ed6dde885f13589c6f334e02e8fe00000d422c6103af8158715fa60de9457768b4021898a0ece18b16cb04d077e46f000002f06f,
  0x1e2b484402b45a631c08b00fba01ca48faf0014100e3b2c0ec1d854d6d507ad005d2880048aff249280232ec86f6025a8a4ac670c18b13b00a35120385ccc471b21c0ca10bca7024a83379c022381ec701cd0500000e01fcfa58894e0433cb7c0c2767005057000008110a3f131e4e00a008483817e70048af441c04e2bc6a0208c5cb70010c37716215e43ab69971d2c55e28800001e81ae50156c5a0000049a50880028a09b3a4e45168a701054702ce7bac1bcc370154560000056817ce076281fe18e06a162a61440a700340d5b166140ef50290869c909c0ad92342580885880000f42c018042d0b058c7ba8185ea5889c08192998802e7c31080e01a1c0085259a70325ae520086220e2e28ab8adea826e20817858b446492010b703542700f05a2a1d0e71b2b6b35a83b000002e02004583e219e59620f08bca48bf46e441c0a3077ce700e069ce9c0d22d0ca0405de33a986c82bc44324b4e052010252c42aa0a805a6115a16021c61f2dc047dbb9962d3861bf3491430b4751858a700211a55960c303574040dc1da03c96f03442666400d00000f4a2f0a34f1de480000f31694a1fe2c37dd096f604bfc06a2000b8d0f780d092bff60b12303b49186267010c324c0e3080b14e006aa99de1f79715cc66dc70de0206f00000ca724428322001c308ba0703c80ffa01a8e047dc28954e06b90959002c703690c4b79623337d7a400981b41a62aa02056d0a8018c84877022c6e702700d0a825c43810c020c05757989fa15ca60d54c5a1b8a4453804038d71ac50820a23802e7580000491c0f600f786f000006e9c07c0f5ea023d48d39813582c44470200446f960490116601cd00fc6001d03805f13c6ce01c82a561682a0ec746113840a62551648960b15b16232380000006057290a0c7504a8ef7f4e0181627338000003a0428a1c0c61a1502be3ce0759c07a0f622351d0e064045240d0c42880000560fae56d1f40ec542e1e017107a1c27002025f00416901a54c3e14e0770013618306809ac8cd600fe30d31438d1ce02a885103819058b5e6f9d1624b168b00bcbea0a0810b2380c82800808188588d6ac921bc0000679c0000012c190c514f597cee011e6098d4086ed77ae02000000cc00b995e212c4e4e681069e98016b3810a0707cde300a30f168ee46a282280000453811a701b0b15f1ad301056e701d80300162ce38082289983926c7bb200e3034ec400800008205b3e7030496fb010520b726f2b385a0fcea652c47c0432451b13c65807c7233914b06f015594a78048b2c22dc9c0d00764a004785a4499f3d1681a2a0c400950152e1174670188e04389d4f2c448f8c80087d81031021592faa4e03c01c616bed0600b0131a962571495c401b0c4f21c02f782c021744b10615eaf3804005734e03b1c0930b1fa5883e818c83f2f3803c2fecc420d806493813a0543ce0000000b01144dd0a4e0791c059381327007c38d3831c43130258968952f08554380b60716092f8042ac0321e28000002b4967a18416308000019cabdd38064068e8e0281c0f76570a1d578228f1cb4512c0a1fca8c9e9425dd039fa379e86119150d62e2047000c02d286d17380e410070e07e9c04e04c281f73cb1209c02a3801e701081dc7808980106e7000000581c07530f48627397c1a9c0ea413761bc54b1578156d014b8bc2b40d39810,
  0x72992ea703a0b112819c42c4d9480808b6382200001b070144b1019629d0101202c8411818687816990700c0b114962a9082b02d13c5a0eb64a80df564888cb10b83800000c87029c616d017b7034c0588340d698d3800df02483585a7000892381d8c80383297962d176c8a1209c9100000a69d48870008803dcb800000fe2bb201deb06f7f0160000008e00c025f8020500fccc69a39c0400389458b8db5d48104c3087009806836b87a492c400001c8e000000616d19e0687857861c03c7ada27021430b0810440b1d67000000680dc0000000003dc20980c200000742e8e8b1499c0d6378e82d144de0e1c037019c44025c0d748a2000015e309a4e04901c1a2b19a41cc4e07ac92a1380e25a00000329c0fb380a02905650bc1c000000426ac241b0000002347521078ce000000b12c51a32fdc2a23aa88d035a7061385a1503ddf02b30402115b4083b150df88309ecb4149c0be0176a58bf01d80000b56a740701bde5701aea46c3961fde05a00000cb192be702d0614b8b4f60773d37ad8e05d0c2d83813e043449545035b4381e4588b4080812d07587f638ff4e0151c005003620fe8caf2c1bc322bc0000350e079815492bcd20d73208e69c070381267a1403ae885852185681063c2c6981f19016000036008121c04415d8836fc805a20a27832262d90a0e04e8420008bbe703c8f38000005692b8071cc0d464039904df87a75ddfe0242ba1305e45970e0728c288185f805708085883599157ba2d3fc719f0fef0060081bd5c5a56036eb2c50c0fd44e04c4cf6503426041a8e02918bee52bb46ebd88b749c0af27348702a01dc08ec000017870241d4aa95a4c6008e03000007e0c2961684468f0e29070359b1d3c870000004b0ae00000000028838fb064ae380d6702201354934a91c8b4512e8e07e1c078008cefe74c12f603f773187e021dc1dc88954a38056a413468358aef53802c70160e0309c097381981b5d995ed9c00404c3404040b300000020de52702e4e00791aa82c128588000073261726b788094140826801d19199a0200000173bb30145320540000280b42b5ffbc1040000238d3f155a0000244b1701c0ee38000000c4e036202742c4846f010e04791e193807a2e800005003c0b02ac8099ae5dbe042fd2c46070000005583b76381e22178c91169ba00001227018c981101a9a03f5d33b805a000007209712043e461311c057381d8703081d900c37e168681bf6c5a3e180ca2c108288a45d4a884a503570f24000000000920099670300e05c0b4b53467c021a896f59c0ca02000001e005b68080305d8ad0a19de1a866ce5ff240c40d9c80162c01d36a85064e000000653819e01ed844800001338176f59466e5f82d772c55810534cf059c047083ba0aa05edf0bc4d13816a17c589c9d8b4211a7100483c616cd18621a9241c330e04f017a024e1870384e02b9c099380a404376854a15e6f1444cfa1740fadb1c2308aea2d0f4916486f7d1752a70060e025d2191381fc1c5c8e03b0b4e93fd3a703a4e0779626185e667034664813de64381c4e9240039c9c01e6ae2e217fc15491c09a0ea0000310e01f1c0de3800000048e0110a2593817a20b29ca3d03f1a2b1c2702e279339c0c71b7601c7d80d661c0e63804c70075d6e2922900de4c34fd8379081f2908d4a0214438f58b4000005e6f2c091388b4,
  0x1a255e610086c9e13d3bd2c4d80412cb0390410b2c000001941b3f86e103804c700785a619c0c53ea2c58ad811800009740cae6a000006e0315f04b69013b00d321c0b32c48a703e644ed9c07d6a60000144c4921c08b380581dfbce03139dc22bca2f1058e0289a6122c42a1155c58809225563fd61f328b41d1c092381ca04110040ebb200001042d2b8e050037ad0d04457804e0228ac312b09070008e0218ba5d77c00000d852618cbdd1887c12e59252d9c09f06200001101de003f0504cf60681438f51600424b6706818e006bdc75801d609470544cb7d8e01518701380807962862c4c625d34053a9c030021c4cdaa4e01c162375ff3657841c39b8b4552c4b408f50371e025822c4f6700a22a909c01c145a002102320a1c90000040298b4150c46b55381fe0ef5c3400000cb034622d3800d579624502bd20d264e05e9c0a0008b514bb41b493f800001cc28c74e03f0c58d3810673794341d1c08810ab80ab8434221c00000190068b4b3500010000094703ad9461b653d3ddf269fc8e0700b42f0df461bcd05a610a5fe8bcea054440e66098f0381e87020218b308d9b381b21bd3c8712c22a8003e81900051581c08b380fe9a4e8083f001b31698e58970ad3b8a2bd1682a56268e0271c034077a6cc84812dfd6402381ce38c000018160d238006720344380000320145a478000054064dd02074fcfe84c640c2a30d176588200d75ba5a30350470348b17d9c034b1ba4095b820fd86f691d2dcde1f80d000003a3803825580615503b2b14536ed2f80a9c96284034cc7d978561a07f880e200001f80d5308515021be513f8e013185333811e0edf8e074162fe939ba0ed04e0721c084054000023c0546123d7379900207c021e00144380f94cedc0d233eccc0d046ed410b16e07b6192e4c56bb850618ffc000ee00941851719c0e20618406a402c419bc5e1855514d80e0123efb302060896483426807fd168121be8c3df30565b18502ae9305a68089cb380b8f3628e03580a573813e06ad861709c0d238182068f04fee28db582a3e488844c62162ab6919706bd11b3886bbb5880458aa10a23841682454401800004e81a70607c90c4c8b1250105e0557a0965068050c4911bc9470048e03a068ad1841d340f420b90ba133640e58bc091013325d00f06702f2ab7d071627886c0193d6911aa0000004c10000006fba6947b0c26cc0c0a811c0834a75070194e01d4c9a20963e7ee94e0438b4960de8e0716ce03437f7ca49946f2e5d0fb8343b15ea04d30c3f80000570353601800007e2806e0213230afcde6c0af832c48eb326ce05e9c0882b2f15b4fab06882509210941c4c80807be4899fbe658b9864a78b4dd381fab53e40d5d9c000001801b9dde46a1c0a7381e8028dce01488551279703433c5a2ab3a27348ea57964e04717be702048588740834b16cd10800000a8f2ae86f000005800506618f339fd38000002385a308c4bd021dd25c34b14f9c0c63819c05c7ce01b81aaa169442ba1ce01f8fd6304ace01a34680e962ef2c5fe700a56a4c085dd380ae588f0e0501ba507a8b07030461400105e54d7001d8462469bcae11794c8fd40d310b4405c8b45ca145a3f364760e2da58930614181cc02c4fa02000005a9c0960472a2d20408259c0a7014be4410ec7268109c14800002bce03f1c0000000c5f9a046628c2,
  0xf70356c30eec7180000240541022765eb8d025fe06df2702e45ac50a20000000002ec087c96800001fa70330f37b8250706a1810751ae1a8a44207f0c1cc2c67be0febf2c50c06938e0118850f0f8bf4e40842f4817183800a08c00002a8a85f0474e30b46084a075ab22dfa2a00000019626869792023e030fc1c0957f75607090370000017aaa00001dc03be1c03a3300000204081ec1f863810a1baf0ce3d1c008038c337518b1001c81d3804ef90108d5f03e487e64c401740d091c0de0892e0eff4911514e88380b61de34af1b9c0090027c57920d31e0014e0e22c99b402132807fe150527028c64930c2d4169c42d140e05486f712c55c4c00000100350000000000ec20891c05111e5658a0cb0748d3f62c000000405d71807142c4bcc2588e06b9c0bb2bdde702a5ae6696281169bc25800007d82564a784b01eb8caee026ce380c2ade7ce0362fc1d8d6ec1778c082b960b61685605508e02e0b42684048627c837b153dd2184fe5681cb11942641021e4029040d0d01a5e0df7e1061869f68a42a82c76890d85a54001267dda6702041dfb01a18380682450e66fa1c0a7254341bdf0e0221c08f145fc1e6b0de7416204381402d11c008000079076a8703a4af4e8d44f381ba7033c22a79c0057c2ce33e54e0340b52308a580eeac06000002d0355006b3c038d1c03e38042700943bf9162885944e068000057854252c1ba246f21380000a8136b81c4d8e04550df8381c0022e0e03a9c0d807fce042f4915280a00000aa28b0ce026af285380f465c5681511c0c00d1cadfaf0b170134c691bf2b64c0af754bde57589070180610d8af9925498216f40d159c0e73815207eacb1269c02b2c51470360e000000f8097f20052a3fa081ce63810870174e07b06f6e3134c3418ce00e8b49c169de6dac8e04a42f291bd3e60e8c1b680c2ef039a0215c4e02e89fe9147664a97c37e9826772d144e72e43ede1c0de035521f51861581c0c038154703e4e02e81cc9580e8f1264e000000811842e04104e06602acf011e80fe4c6271017af2c50630ad820351c0cf381087020ce05800a00001b030b008b4b00b5d04400003f096bc162d31688e0ec11df0000030184000023c1b0f9c0100ffa35a35469858c21d3b40000154cb7b9407e010a8700288b700049f04b99011289157aecd3193fc703e842ca06f9d380d40f234b88992a573814c7024c0af4013313808e48a8ce047162e60a8fe055dc071d1312b22c3a700540871b65e51a6120ed4052389c000000482d35c5a00000312442a701d822e181a5ca4c1e7f594e05e1c0420de0000018e016007b1169820d9b0e1e495ad824b5e581f4e05986f526886270209185d4480000028dbface0768b48a381c80fc8c0868962f0849582d0001ff9374d838106296080e64962da3818e0eda404601c09c24472282487d4dd5b9a0382c0ffe439c131fba003853133000913bd6f3800000130b110162d0309840947cb058162b7709c67195c2c021c0972a6440c4b1c4b91c000001baeb288b14c010db1c374043f004788752d380e01098c6152518a606a00000ecb10e95f322c5d238c00000000020184ae06a78e000000b383208589d8e0689621622da029374ecae010c32466418430e04a9627c9e4202eb50bd9604bd802a7e2e824128c958df12b12392c8020018bc58aece4014812a1436,
  0x52011ce58a7820429084114134cdd02002f962e80f48805de034790b46d0d0a405594b1129c0394d74ead520e05101a63381ee04204369f3bb152c07c06850899792d9d3804a0fc0000221c0b704d4a2a000007a1c018035e6e88d4b17e3412436b6907bd0130000048046ca7024df44581a042b566e9878e0728083c1b95e042bc209eb444007c6e702e05d101bc330214c34e8ab1e41c05a3812cfda9c118000007035d0c388cfb001c739011ae700d81dfa8106307e000002412c09c07d38126581b106fb100b304d9e01eecb10f8663e380822b804675ec304b06c3c069585a66041ed38000002b4e05a807eb3813670288ca35caa707d9c058b98de7d01af93811803080e03d8b4ce3812e70000001981ae93130258ac0e0000c2868e344588000017116c00468cf7db0881f962735aae74f0999e12041cb32c38d850dd95b07fa91d2ae0720c5a79013100110670338e066015b71493302cd4044600aa30fb58703d4e0090080d2c4805cf20e02b815893800a099049aa1162503819c7032ce000000e5016a01d618d8821680000128eb218e000000fb015e8b3b20af03010822e38e58b9c1b22889e3381d6bdf4c116f810160ae7070148e0171c08f07f44f9664379590d4782e910c4e27f109627407b7c04145d3c1801f3906040561474800006007e722d1bd92b799edf0204270378e01e826396b6987011418cf9c032380b8aa1546176008aa79f9e02000007a962e2a489004000007e0765833e1c0dd94b03801fd7640ce021cd4bb703bde0e6753f7b0e0428e49f0074c489983fc58c9de00b7248b141acf010b13c62802244046d81049035d87000844310d330380ee5886ce043082312c57c701b4e05d3ce9d381700d80000000007c38070400a84d283af000000000360081c9c02e26dc670355ae4206e37035fc43714b1329c0c71d2e83080000190e4b7141420ef281fef39d702c57e5898ce00901a84378ca01d8ce01307af13806228aa8b15d007f03759a701e0258b1c0540396812fa0561e8232a08bbe0fc000016ca84f04d86295fc42abbbe932c5660fce99274bb2f71a7441fb3cb0681c08e046aace444480fd747e14597386000d3d06f9551684c64e8911a0367b0975236f7c0ab69a1840ee000000000378b4d11c7ae1080c045d9eca11fa2e703b81dd5071200205879400003f010966311cee800006888767055e27012005a09dcff0352e06a3ce0249bca218b6604110e049962c21859cfb298b119815f071d9a01a380600000ba732a479c00006e823610219ad1000001c962263800c58b3c1dd783f000003c1ca7112083be960b1b44885467149c0205c8b21b6de278b9c02d1879206a24e00f085fe1927e7024c04629c04303568759d8b01b303ba3815a0884ce06f8c25b0340000000001eccea51854a700345a040010c281be0400ac47a01af404720de3c81d80000d33818a1a140e02c1c0431533a589f4e000000151bc0000070e0690c298073182121030401c035185467ef14eac483f6338172701cd492a06f0304b8a62fe0b1198c2fd2d2aa30a34b16f116b60347c214f4389e1dc0015d886f19071b800a4b3804e2d214e68000053184d00dbec511c0a7490205658aa4e0000006c021b670000002301a23381800ef70953e8739b168e40ffb28edf844371059a70399d7211622e10a6258bbce01a9c0,
  0x430100000215b45c1c0ea18534b2f50e00383f80380e458b1c1e3b0402d25adc77500b1334ee00000a0bf5a488744dfcf700f0006c5dd109c3697a91002820543d9629d1b718e8e60af489c0957deb61159ce0009c0930df661639871a28b4c638044538b5a34c8010902aac192a9ccfd03bdd16c7248b65b4a30b44c00ff82baa9d431807f422c4c3a478e04d81a5d19d1606bd5cd3c95eab08b001c7e1e866939752c4db22400000b04149381c6702ae4cb697faa2c44a0ed54e043d46c202ef4f70b8438f0c206381a8020000001004010160e3c2a41d979c0320829d61e8e3309022e205516007f404771c0000014845a38611f06d650dfd470310b1110452704abe17e78b4ef8afde3810323ea443580159f380c80992442809c057b148438f35b9b79bc8d81a100998837861c010381b804c34e0378265c232572ef5033268c26a035f60a974e06983699363467028c5a7a049e92d126f66e40e5b9ac2e233dc7543a1e4603b5679aac2168800834a3ae1a8d828afce07b4cf712c020e20ec25f3006ae0765c7000c83a31627b4b8e01f41ce04c1c09439d2662628e06a8017b0fa8870124e00a8451902098006701ef70c21e18cbd2d44400eebb4e6380000027a63599b321992801062c03d481c00001aa70208e0169ee9b2c0de7006802818b4832c44052901dbb3cad7f381700ed9a3e0983b1c3809e21570e04d160990202830e0042198857f1686332a5c6dc3804270b800967fc547c0487b00c6c1bc91bf80000972c4180406837dc0c2d33806804300686884086381020680188000003638190702ec53dc9bcb006a9ca7cb8e059c07f58072070292852e0af2301694700a8e07b512aa1c6a51759c63873bb944fdd2549d4083a0176d06a000002c1db9801a95eb05163ec2c521c0192bc3470301c90b81a1010ad2ee8380d689c01b113027039405ab1c0e2002700061cf5089c0fa381bc700a4b4258083d00e44063be0e0000011381ba58b640a86015042c556043480ad28b498035b0c280005e406f5ca84b458b1ec45b0ae1015d9e702c800c807f0000148041e008421c02e314a2589a803bf8649f3802e98400005fc2c86380a62d570e0378afaa169225792a4eb31c0e10d0a137c7ce00b06d0646642b5d54b17e9c089380b1336fc306d07f843510ecb82842951c0e6035325cb58c533854050114604374008000060051e67001c5a1287ca86d978669915843913d138a7a0200000005021b381140207a6e03962da2333048ab8de3d9624b00f5c2d234b10701a29381d341000002a007f5011f458a240d6686fd60a8d20d174e07815e0d3806a069187c3e0b4d6a2fb015132af091c0dd914c8700dc3f8c8c2312bc0000268e02a8c2830c8ba0fc0000388082d0c800672f849889c0d603447043f4e00789670380aa2815c0855071da93ed604140e060010aa381ea06a34b1499c0af185cc160180d00000c704d1c702280b861c027186f458a1c14c90fafc346b87024c1de09c0c50b04c700b05d4781a00001b270041c0fa95e2b168000034cb1359c0710115d3ed70e03c2537520e645811003bc9c05406af0034c80d34bd3e257e0a791e417158c2428543004068e019085000003a005b074f812a9c0df1e10738e7790014718444290e40d4920238193120d400004a162cd0216c06b8003b196205035fc589140800000,
  0xd338000000e4e03e0d0000000000034b13c9c02e1853e2d134046f036d938064700d0e010c442c1a65a28868082c9c0360b70a0438400b89c0470b108c4cfc61239c06155bba7ff14b5c81bcc904ce22d0285a1f9c0803806e28cd0e05c8107f245ba02cc00e6a045763810a7014842f291cfe3801a0985004761fc00001a258adc5a1401a9638000003fc8b79877682c54e2822418e1039b51938602224b146010501880000100a3970d26606ce3119a40429836d702fb4040085a7c9c051380a52b6a04ce88a23a381581b8780425115c32c4ca10ab0e02f0a323175b0040880080000ea04b50703a0ffc51f6120e2727010888519c0d83811402b4889929c0822d0426f055ac001620000000003100aad4a4ee14612288e4e04796c9e04b145880000400b43b233a0161b0204e8a2b9a3080019a05a3d1c03b1752030b30748781ac338172703f4fe37b136c64ed00df14e04481c2d0c9a0072904b1e010f1220b115800004f001db3810e70125e3a00b4fa8ae22703c4e026808188eeb8132d0330801a500347a6f2313f00aceefa0962b98e00806810a7379880696ce0f690147061b870a4ce04c80bcc26816fcda4545c1c0292441c2953a770fb838108ac406a8dc4891bb732c59c70076678000000001e8e47681d8083cad1690c70144e0250c34a71842703ac6840c07c21a61ec0dbc748d996b33800e02ee894219c0c110a044aa04611b0b4093805536c0000489c0000003e07c60e000000b51087c07d480e39122f23902c041643e5dc6c962d0c805f90ca611c003169320fc108c9f1c0fb0347e7002c1b8c9c06a1849ea86dc516d1a547a3678054b05a510d32502be67003c6100000993805c6b63ce022089a700f0870334e04b952061698c7032c0d688a27246930702e251661c060920747034c0d358b49d035621c1ac081b162070fe22f6520e0428b46e04b00702e0c96d9c0000000000288e07b1c32301628589a45a15036ce088a870350b2bd810fc40ae62d1746700000fa1693e701f09b5b01ac800fd458184ebb6810131682af5364e0458ba3d10d740ffc1e6fbbbd000013c30fa8e04e064f62c4384405d50ee8729b381701bfbc8ca12f459380f8701292167836580c44470050e0791c0b738058703280cb2810942c51203d64e03b8276b3802e041cce0039c0e50200a069468dd2b4598021906f11ce02604b5d076000022c570c801651d39002360e0161c062380ce1be7c68c8810d13810058ac4577c351000010812db03477001600e5f6eec041d91d12e738106a06cce03e0966e0c86e21d50612c9c0be19c840236ce0000002904dbe34764c4f09c0210100000100e0653e91511e1858838495a81738145342d070e0549c04d1a68e6094ce0771c0cf8dd3e2d34cb1419c0ba268f20ed2026f8841b53810a1e8e803f78107c3818018f785a018b47a90c480a92c984e81a6e2c5f62012420569c0908b6000029011e181a763803a70265e20801f2c1845006aa808531628e110040efe8b13681900001f458b50e04a041857be000033c084502cef38110614e223ce1c0de01112435e8e06b92a43054bcc58c8265f1c09a34c86700ea132098bfb02097251880b2c873ee5a11c2bb109c838e2c9148fa32b3cb14210b382c400002cc22ed806e738156195a0cf8383bc304c1c05d7419098aec5380a6659103fb784b,
  0xb1c6967008403f4010342c4d02825cde7d068ba0834a022bcaf5a815791534e48b58e020962c7010367024cb0690c283245f00a95c08374420000166700f40e589c0f1074d82919091440718d4f8e5173bdada60307400aa00e26c1b8e9c04316972684c9e2658150d9f7282888417f58b400001bc0edf0e00998718380cd44858e0479c073380d3462385a2784566002e89f1500d29ba74354ce65b0e0e0180088e38108043dce019841469a070702dce0749c0183810441e7c040a1c0d1020a21149c51999c055011df4aa6e5eda9c000000686b1d8e02b1c0a638046702a501483846345a766f37c4115010000013c57b5003dcaa1120ecf809484e0520c285035c81c570e00387c342bdfe06800000a9df735b86411b8ce2411c082168e0099faa43e1625404c2834d5cb13d8b4bc380534ba4ce066815ef2c1a6700dc9a59cf1021084043d5230aad34b715ef47037ce01d3abfb6df9e70188154901ab2926000000000390c224175e22f754501803f5d11b22094c4d58d0c2cd380ce700a80d7501ac416ac206ab0e0709e246147d622e58e000000386c6246259d3a169c009380002d2049576010d1184001dc9857551c08d8408c58a884aee92acf04758701ece0400dbdf1689e037a403fd20da02c01619064e0571c099381f05889c46279dd8f04ccc193700d968e3d625b06325748b5a015a4034a2511a0b169017b10b60000000001c1c0dc2c0d0291f81a8d0bf29034d47027a1000000532c5681a185a1c48b46d185305a220e00c1c06d2c1967011008658c2672c56c6b104155d90eb4380e2072f85fb49c0c5143042d2b0b10406f173805735aacdb9e9c0f614e7e4ab5c7260364ce2c57457a6c61158351125556e1bd40fb20b48b523b4280580e3f15ede10b9a703adeb30b326038000002ece0751c0ef381c40d4c21796817290770425920046200b16a011845a58ad630b4a57ea000025ce04901a0f3260000328802d11600001dc225a03f80000e70dff6701620cc01c0a303556703b40aec9c04504cba70010084b80400000ea28ad8046ec502610a7646a6cb17a4d6ce2bc2830b8ce03783b11381d20d87c6172085f4381fc09aca14800000000140702dc2080000371868401cb8b06485bc8034700402a620c007e70dde4700ac0800000b515d9a041680824041433816205f1025d0001f207678701ea461c8a43f66ef473f505a5a0dcb57f60000000004e03b46380f90f86822c081a4d04a3c2901c1dbe8c26c381a0340600d4b9c00000056216306124d1884381ce366ec37f68064f0020c58a3d22000006e381a6700f8e0730419a04c2e702ec622b04b2c381ec06a3422e881a000003e703288c8601ad178f0501b194e168100000012f1e4c00bb9c0a87f1b21dc00005686ff3039ac06af8fcc4ad723795ec0ff1dce649c01d13ebe1193862268070e29ac42b2cc44819c0c6189e8005b89500000b00df562cba8080e08dca037247009018a113c153817a1153a2449960e07767630960e01d162708257270000006512522169bc0ab605a0d1088c606146f00a18470106a15dc697de088670b4b1200b416145ec974a3dd1450a2b8c808168de7103902095380b3b815fc144d42d00000439c0332c468703ca5c7a8364266ffa70170c5bb03e58380ac01ff0044b0253437958015fcb000000ec034d14deacced54aa,
  0x6f3803a055fc1df24f78499af634fe8c4a61c0640349c58b34de48d2492799d21c4a837841c0000009c58888e03b066d4169c40d800007fc145c0822258b04af2c1c0b838128069ae1b43187510dbf62a311bae49c00c12dda1c4c034f807dbaa880000130b12983b9e1a78c004206165801b815d1609988f2964e0df6c0bc82408e06a01a2e74000001645a1b85b8f035cf0fca0055407d75a560000390e0421101918516588d862659c9de3ea6c06b2c817e00554116d25884803e31c0d30340e231185a528c2bf379b81ccb042e302a55021081a044080086fb0a08e8288e8e02f00aeb35e241bf8461148b4072c5ec1022c331c9c01652a8838e24e053907ee10a0000334083c9c04f76d5802351d3ab9c04c38000000d0e0729c03e1698e05ca0cb06962280355258800001b9c073380c8023cc5a7d14015034c858b20322f9627215f2a701a80b53962000011b302888ec101a0a2c1865a0bcb14896295169b62a6ed7b4d9c0462bc3e7001ce05d8460e0343270260166715edc8578e041440abb0d3130393430ab08df78c2142371201e345a7e96255168223a4f25e800006c0b000001dc05250c2331a7146f30c917ed19da3812006bc0fd990a39c03452702bce058bbee37a7183110ce0032e2022c510095ce668fce54ba54c0700f0de7d359c3aa29846a84031b010c48c9107021461490a5f9686000024467d881a0d7e530588a0a6c20e53a46d6a6a18c51f01c0e002a301bfe45a1d00800000e406920b11f1c0f18c51c579d4b00d0c268020971d2c000dbb2b340d1bc09774e07c323400347217ea8b0724be4a00200000f413293b5a3381fa06b6c03a788b70381fa0ed0c130000000001ca58250de149c0230552470170236e8e900001f670080e056031052c85238d4414cc8133007734053ec3f859c0013975c58b2c61339c0f616880700a40d790b4bd3809a70280b1660e911011d4467403f9b8acaa082d601f8d4af232e433803002258e00e8c2a80b1445d2325ef903bf907e7670240e07f144f722dc20ef184b379c7db75874702f9f9eb19b921696a0642c1328810000001c09764e014d4725898847036822bc9221b72cee2d198225783bdc3810245b8c637996f9f7830e2246caf071e7bd832bc180c2a5f100178186b600778d4371c00d1a8e8ba5841f229bc3c04a643fb6c74a103b6306eae58a74ac3dcc15500fe836e880d000002f8dc000007c1fd09c0390113e4035406c0877bb0ca5e48eacec918d2c340c20690000033096ab0fb7a7026c5a671c0380830202d4869c19c0a03805870315b53f0102a6d86c48ae837ea0363d168dd22e30e03b8d34a2c1182bc9d8cba9c0ee2c482703a41b74c6b2e2bc720ee680d178f8542554e3f714e06e1c07b14400002507a509c0cf280000024c705c18b8303792309fd0609a03542c4ec097fce040810b13790658be6411c158d302bfa1a3983e109c08f28200002d41f80000d32c000000a4546b8316f1699070000e8690104d68bd071c0000659c077083365e0b493a98bae92e1b058800004d08baa0de7008c0000119c032380c028ab48007077c8b0fe406b50e06c9c0112c1521bcd0130d16293380fc70230e01701ab418582043bc3beb1c063378d82d049f01086ffe381781f4ac884893aaa16800000b4e02d962c01a0dcce21cb14982af49066ee150c6ccf801,
  0xc4208b2700d0ce000004a187586a650e025bf4fb0fe54f5a80b13689646080fc7033c0a92ad4bf3817c02f2012de01528380600ef5413468b4acae354582845a16810300344e701800f099c05f0b0d80ed08e053875022e7ba028445a191c09d3790c2d000005417124034b4041e83a9715b4438181120004af4841700a1f204010e02992209174842ffe49c1ac920d035620ec481df81c01637931495dcb07f1c0c0713868f0345a539c0b934c886f399dc4b95bf315f703a400006c01c8575016056006a3311eb3a602a1609ce05c0150000120589801dfa1c04f082ba700fce07850cb2035e61deace01c8a0ea2c5aa702380afa06f000007e28218e07a3a6fd169d206a5857361c02e94bac589425e5d16000000d006b75e0e80bfa4021a0e0e3e6180000b4380c22bd0871e98238786ec62d3e8611ac13043818e2bf9ce00b922c2015c244becb1111c000001322d000004a845510ef4041c00007715e3d185282a61c6486801fa0de661c5b40d001c08f381aa100906d800004e9ca0e701e05a000009312c340561c5ed2c3dfb04600002cc1d889c0ae380b0022e9cdd606fb519c4670148e00c0c2ec10bea106fce07e361622d54c7028864ce9c0400034c702341b698a200001e8258f8e2fd9c0e49e96058879b2970c2920a0d658bb804fc8fec607602391a000d142ef8a3fa057a34e0559c059380ba703c4b05203f640895a22c1012ed9c0219e2e8583141b75162d46190a1bfd41fc108ba169b6e7025446631c0000018070134ad161622118506004d825b885850020647010a3ce50011a9ea0000359e2f517b452453c06b3837bf962b32c0581c4f4515d0104d38028702b8e00916201035021ea49b8049c0b20767d4f0ba1bdb9c027034045896400d681ad4010343f928e06d83c740de925a2dcaf529c0a300cdcdac0cb00f1c0b0a95903084408348b4053803801a90e0489c000001e8309d8b134140101087a58924e043031a8169d2701c4e013af8e607e6006a24e0008ba2a1697c04080b130807143164a0a9a40a8514b293448e2d88ce054001bf08a48701c422fa22bca145e53af940d1133e000342870084e04187f5308ac044338b171010c30547433d4c39581eeee2c0aa3080000549c0e0a26e2040d0b10c937e338106116c83eac0a3622c55ea7000005286f330cde8293ec7ef3015234d0280074000c7039000006c00501b7c19687f06ac222770b1760713e8832a0414ce05c1c03508b946bb60617306fb32452657aa844c62022580ad22d19a3a641c0cf18428288000043962f8381b6288e0e0051c070020e4020d4e0349d5811d352069a8b00c9c0b50973e2eaace00201a000008a06be861f49c0390241c042f6a7800001208ae470314b1000006b1458270008b877579400151658bc011ddd7c3b1691a30a34074806473020f857bcc00fa1c086003d2102441dc81c0517d3d4460000037968a502b900db20617e1c0000000000094086c9c032184586bcf00490015fa5c25a6e1e050ee1d5f215da8091a01dbf842692bc845c2005d0b84b060340c098ec88138d3760207428b680367cdcbb268301d5fc2000000482c48c58189fc1583b20185c8115c85a76075000000000124128000044390e6701a4c5ac04165982ba043e05a539c03402a000026422c1cdd8422c18e96bc37c681abc04a000029408499c0,
  0x17a5880000759620a3810a152c02780000fb1850a04394b12601a580dee858928b15008b21245b401dd4053f0ec5b2c5bf2ff3152ac81a95381f870254575480b072b54a02b6c05e61c0ac034a2a395869e7826a52c0da06a90e503960000016c91ea00a901c06a3815870394b1601c03a0340000038eb72807663819ed9e9ccfe0045d90df48097ec00f187086278141f4940aa585bb416874701385a298b42f716c240280e0251c0a23814e08cc4246a1c05d0361a701f8e02e010437d348b9d48e000000f33812070248512e9686438120589e05a63962cd38092403680d3b99b9b0359a70000004814e00001aa0077411e29103c1b2c000400004492700000c24886c34489c06c38114069bc00c40602217b187072c0a800009801188660e10128b1400001502332ce02792a1772974733d8e0631c0000011cd78c82b630106d380ae0732a001f03b666d8be7037ab1031bc96212be703782280000a7021925a0000031010bb2b45444c10e0701c0f7380fe0405c0fd98a4860201c702e008279c0a536ba2217f483d78ae1800ede701b0047f1c02300e7d3da840811010b3017be700e0fe8a9ea350340c70144e05a9743a2540021090e05e962a70201a58b82374f97b0203401460c0b62616200001800d61411fe96286254227010c0d741c0b12c52a020000d000009d38000003440d3480bc974df0c5408615e1626838140678b0e07f1626115d3d096a0eef20a7a1735c40206c2200000b62bc02aff30e0403dd491681aeb06051250b4133381833e481d95864ab2007a4ffb8084200a2a05482703581b80000e922ce87013ce05b162ed381cc07c3825f919eda3819857a941fe7007000018c4d1d469ff861e23815660ecc3789845083805e10b5cd9bf927413037c30b890abc9c06982cde700045d5510063185e86233408348c244003ff4c2241f8d0c030735112ccc803e381a490214a5387ce07b95e2f1697258b5025f9010843802c58a00919f0107824582e9174cd0000015a43de2118c5a311c07e8ede05811484448076f13ff00965805481e2c302faad85dc5d4b001e701000000185730168822267e12e88e073916d52e28f39a2c4b87b26ad99b1a6b000006a807e11a60000110b11b1c0f8a08000025437e73501faa150023cce06e83684a5b3070068b14f0b42604bb8489004efc9609714b02c109c008a0105e1847a7007844aa110f4184e6da3d4af10c4fe22c4201823051ab0c2c838174068c8b15f8c4330210a2d3041ffc0857a0349a02081df3d001702c410701c4e07783fef3173e32400002b86fd91921d23ed520bd9c0d33807a401c85a6c0257f0df302d1288f568012c24aba3246caf1c8b336020fe3a7005a7c0a993034e0f596647b59e9bd235ba01e2c087480aa62008458b780874b9ce56eca070360613d0a23515ffa04388b92a03774381c458aa00cb807100000a0703fce01b0d42a04d482a150e07a1bc0202ff81bd2c2c62810af68e24f363037a70495e00f0e10338039717f463802c01e9c5a43807262c5beda1e0b15d8fd017e4d0e8fe0e02f95a763807a041b08b2037ecd38004e0f4822911c0120f4142585ce00000068083c27003cf96d01007185321bc0000029c08a10a267016c0d00000d5189a60c4fc61731084d15348b3d20522801cc904aa6353d0de729c0fd380d0054cc00a7011,
  0xc30b91c30a00e0059609c2c48c1bf980d40ba2640771a116808cf886f682ced6703ece06f1bc2600e18288641ada8d3bf04b7c11744e0471c0b30ea027355c08491c0981fbe4d0308b136bf8ef88bba702040c800006438000002d88b3c1624311699059180d020aecc0df0cb4681412d0d0587c74c7028403e3825e42c16e589344cdb02d3615f147038cad7f9c0d41a640fd624039f8c4ad0dab253c00006e9c0ae380f206b8a81c18682e08936041e40da14e9010216e31214649d83b0a58f84702bce076810182c486098081b480bac13c5b8588000039d2f8c2c4e406ac0041b1c022600e606b1908ff8af692bca6467a44ac90b4a9380844ecf800e50c9e22c4600405293e39c01119cd20417800a80686e0fa5858a2438a808843381ae1a12ce07e100f76d920006a8379615e342c5d60d464e0194d1042e1eaf56b85a700377d3819a700b803de8b4c21695e70380e00a0a4259f68c4c13c08499c00903ef8e440000000009c38056701f019c01081b121c01de7478bd3b71f0c83ca363403f29c0e21840000102784b19646020f2f9818e0588b4a32544c48b3c2dee0c4000009206bd40d1a0a0392889a702b400910ae941699ab9640b14f81c9b2c40000199971d0d3652542607d466550162247e49402260e05f885072393606964c0239623c03216c302505df089423814e30bd4611c812c902a8e56270e0650414130b2e1ac9c5c40900953815e1f51857479c05b1440000058ec5a99ea11a72c70390bea49c0f42c4f45797434360269469e3a8fba8e032801c7381025e7d0b329134323810a26af4478e8684304c8a30b080d728b8e790c0e70324b1548103e7e7e0040d4f26518b5c02f6858134e030922601224e1b474be80000292c42411624c89e9c0c525468021608b7f888580203309a14b10a013d220f7a2995c4899826520031c02a5c133207f542e2d6700806105962d4062160427433361f6a23814001c4405699c0f83a8620407d30ff95e65169785d6c043ab006da020dc1ded85a04010d038000000ad5f399c0b0141e0466bce04b90827054887033622af1602711ffe5836a61a38019b1d33800400004813385381ee5891c083783622947a869c20e055962fe821561c4000000000d2a13ca62a422026bd90000052588bcd4bd12225015a0700e0da7dbe05a1680f08ae842d704698380fa6547c08478a2540ceee6f000005e0a2ab035ec943291c4703655380ca7016ce0258251100dc605ebc0d19b1e5d152e8f2ba595ff8103803f80096081fe91c0d4380186f340347207155389640575c082886f7e380febcd045a150c4d8150ce068785d140c294078e43f548e05a0b43c201a12fef07d5105bf03799c702f4e01381a25380bc0403c8b2209a600200000030e0341c08a579a07f011b2311c0ef16834005dce0170015b966847027ce042010273584f234b5f8701c0a89637e48b544280000fa1c7442b978ecb4871560c9de702e4044a8b411380fec54fc25df1c031380d81993ce05ab106538124fd515f0068c2d21fdf234c58b100000083816c35362271f8c41b38044488c81287bbd48034660420e09d51c00015cd64c250080f008b42011a58865c7000002139e3606b88340f010f50eb641a00000500492b381706f0f037f9cd53b22c94043c62e0e357392603a06bd8133515e9e0350c16efceb7b87a,
  0x520a8ee2d3345d5c9c0b808a3009425afd99c04a380ae5886403c60d3c012a4a2d10a9e093c497169e8312f815a807f603819e04020042ebba921d2f6700c41d93026873ecfe27e842c2480eed2894c6f30e517f0988e05b82308902360bd8711a76c021ace01855dce7d0122d154e5519c0547af8c28aac5a000000000038f8178bcc33c64e326486f1f81fa41c04a381360200000729c0741443270000001b8057b38124032e8b14d83b00000a40abd45a02162b23813c70000006796250380764007842f78b40108a327024452c89c000001d430944e017807a0380e5328fce06a0c4781689c703785a4a1fabc3816a700a861000000d64d361bdb200c181a223819070224b144035f802a6c700a4d7e748fbb0140e30800001a806bf184da0561442b51c0b600334700000000000717cf047013461ea9601322cf2117143be4810ad381eeda3cc2292868741692030b6c61658a65c18874069bcdae10663e98cf20dae66589962ad15e2870000007f9c04a5c45e5e32025a71b45e082d85e90ddc890dc9b2c4f65896c3470b9a810039e7011dceda83b137643878c8c5a2b8084138000001e0b15c085b4380a605068e027baf540efc4f540ce0551c0d8168fe703c40e611c04a1a9580417c79db15a9e18524023de1f7a9c0f532c1a1fdb43780000e3080f28222c03968ae4f380e43f4f80d768265e92808701ec0808820c61c86a07308e03481a120022c34390e07500800001327033c11b21c09e15d2e702b8042201a4c044500680000000005c410422a65c13000005b16800003c85a2c962c11681e57b34e03c119f680ff80697062109c00407e0c70018e016808783c03c7011086e10f1ca0fe107028803bd162040c46458b8c57028c4872c5fa098182c15c749f020c27006413400b4c5233e458940008e8afce211862d2f8dcf501a7d34446042f40d4992a14381541525cb15f998162b4badff8953120c212184a6289fcd600000e23731c25ad5849783672185830910c0d32483000000543800007d0c2590771e3086025e506fc01c818580c01d941c038011642f7d008cd9c0f67265609b4cb10201a7b3804a702b0b10084be41697e579ba9a2811a00000a83180000331c00c79a0000000002d8102053a4608398801219ab81460e700d45a000000e3805079c9cb14808502380747012857000001b73b5a00730b10a382e83805c70358b0200fc4b1c61858948e0320f1046979c70218e045b5ac513f80f01805a621c0ad01f36ed244e0551c0d806a082d08ce05a0154f2c42258000006906f19621bc70084b14f017fb10894702f452fc158db17126069fc084d03b00000d47036c5a5701a00001ce09bccb1558c414035b463520b044054770c8f401c24617b8163a035d2589bce00ed7b2510a22745a40d49068fd33c0830c2857bf10026381ec703d4e773023816f9340fd9c622c80aef221b028a5c169616257185d434efc08219c0799183e7020c0800000dfa1d6a06860e00d8320a047b6dfe3c3fc69c0fc034df0e2f8fffa8b4da296de04184fbdb116fb569dd1e8d1bc4d0f89438024610d0b1000004e84cae048ace0640884f15dec28398e01e957700825c1d616595e07ddc7a79c097d5d08a89db4a6698700323880000ad0efa43089a22ee83f6a2b1394a424429b9ac9c380fc213b0af028583a3819a7eb683fb08a2,
  0xa9381a2703d8673c962bf2c4e870370e0769736c847080543c53bc87548ad6ba58a9dfd4e15a821c50699785eca41c0db381b812fb66b4b01abf381f002220e0361c08d3229628ecc526082504422f837914080d9625a058002d13a1a5b0e4000004e28870e0188b4de00306589684600000150802e103281b0e0713606afed7748e06b01700000e658974e02f8969c192762a5608cb7815a40621206a402100085fa7ac7c02158d3759c06b02bdeeb214e3bea8c8b3805afd070e0000008a37f18f8f2230b89c09e6a610561f5f280000ce2c51a702c4e06a99ad81694443a40083a1c0a00103a7003c956aac6a38835e7022442c18b45e70506fa68037b487a7f2c028427a40379825e4831180691cb0690c2db381ec1930061488400406c5270000004f86f1f1844802bc238ca8666e02bc658bc443928319b2c4920409020f90751e38066341d891c016287096601ddd4e07b3cd519365470260e07583f25034527000000528b4722c476701fa78123bd393805409844e0398e39c381d838c1869ecc7a91135995493008481c0a0035d04c298e4fa0b9121844870144e01b15e4c2c42488c000057962763812421250e05e9c0177a0464b6d07c3806e87148dcb09d851869bc3400fda58aacb10c0b4f90344c10130084995e7c0de0000300e0649c0cd2c4c806844e03a01ae20348047a5ce05f9c05095b542343538a0122b1381923734c043392d1f07f803097042e60b4ac002d402eb05a549228e06af80eecc0d100e33a1698239f90e0230857e00e3e006381d8b812392880216354e0000000a2c4d25bd1ce00303f33381401d578e01c1f64438074029ece0339c06c381dc57be4e06d5118d1685028eec04183ed221a11ee16c4130b81a413800c12c00006689e96081a8041b002b2b01ea1c6829216408361c093168d42174de53c1151688a00003cc574ac243a381b0700389161b642c38000001ec083f1107a794440d6d5afef1c024380826f12948ba9c0cf1b7326800000131c08c010fe0fcfce070162c20c5f070000000000086315e2702401db69c0fb7759c112e9a3cc528230545c5a3a40826968eba7ac2701f58fdbced0f08bf84c3bd5043082fd2c4a80580000061c0d8631b435090085781a13076fc70294309e9c04e03466e5aa4e0059c01a11cfa0eda8fc4f962962c52030a707e79058dd200d270185aafa9c02102430068400800000460b0bca3850135d8b498038000007ce0791c09806d1e7021c5a060586b2b400003ec1c46959bd10b547b20dee9f8b4ee00256068b00e699c060035eee72ee4e3a960b663c540228c511901a27054d621621d9cb9668ba2a6a703e0e04d0b44e7819a703984a80000bc0c8e8187dddf670e268047420ef10e0129c077313d801f406cbe096f3381607021c613283b190faef005e80d12b16a0380a0406c0e00f06671380466f1202080000872c1a0043fde4d59c0db169b0702340a800004670800001ece022109960deb81ff829215cfc3c7889c01800000000049021486e5fc1a8b83bb8890de70184b147864742c03458b6c45d287fd338c70632685d6b9c0b53800000000005409eb51b32001c01f6799c05514814115040429034641d4f00fea057fe8b47618544e1539e01d420000002c2d3680845810e30373857bb4e03b86fca021f258be4b17886f9d0556c056842078162,
  0x8c380182d31518e6162102c1fc0cff4e0318c27c46e4e08c00006e82503044ac0f53c031400880316427028469d80088b01000002fddb7b810053819602280819c006ab12ce6efee415400c2ce9ba8a70384698e8b4180df1a0ffec610d03bad00e00000ccbf741c06d02106702ace072b25e6381ee70000004324d5c010dc1bcd8e05281a442c4d84aaac0d178a8ae381527a1d4e008015863806a08cd4e056010273804c702108b0f81a0000092589b4e03587593380a2097a01abc410ef07ece70010b14d960873811828db4e078035a80205c60f8c5fc983e000008201d4c428d840751458c700d8e9dc86fc2185761174400fc1c0ab3803446bcde526040f70345cf42f203411c0b83ca6670310e0054d9e808a9a28838616188968863ca38ea00d6d86fb806fc0588ac5a30d6f8115f4f4a8fc37e442c702c57a588c0b1280b4b818400001c9efe00e34e0768c06a2de1a28150d032e6dc15861799c072116b6700bc0af0162bd381da5897003d18ba6e1d3fe0efb81a7785c1912eb234804e032064e6380ae701a88164841eb034161ff800d264797721fb8012fc6daa9c09dad4cd201345d3f896fd021d20ed2864cf1c0f42c400702cc0d1f8029632cd611790084e0018c21ba036d981fea0fdbc3817870278031d0968338192040c4e0794fca86a6ca06728b14a0a3000009891198b1000008e01484289300500000c206eea70210e032808fb3816e565e8f6fb34a892c5ae58af0507a9a8e5380bc38cbec8001662f799c807178e01587f390209afab5ce06f07c403b3d45611c6106025482fcf48057034391620e3811a5796ce0399c0d80fb2805684082103698a1e68701cc2c7b9c0d70efb2216b88cdf1c0892c1907034061499629b74bb40a9ecda80000560eba2c5e543ec91c0ff077ab07b088f2c1c0df0358e41acd77182ec2a2c10630b780e0c162400775426150e0031c07e1849e28bf0087c00abf235ca7036862560a8a90d108cff56ca741004c2c48020a30133503fb7232f6676c0b100000931a918e5ea822a0bca4a169b058bd4e071810480df8858b88e011064a9542aa06968e04790396168d270274b11c1c000001ad397385a39841a303552f2b7641eb841a907600003a666e51c0061183a04278e0601c099380420073c804003dbe020782d3dce03d00874931fa30a38e0640a8412c4722020c2f0387a42185e8702a4b1781c039168000000000131c0190dfac703545a2c096e899b2a06bd40cde1c0a569dd821629b78082504169ee30ab5ec068c2cd381ce7024091409c07c71b1e1a272c5e280831021f4702a0b1491c05f18574702180d3b9226282b967003c62ce83ba03800000120b1421899d913a8700a69a0e984b8082bc021f825be81afc168b4152b0b10f810e5014f82d0000077130ba2832334bc109b282c61034000008c0aeb8b4df2c55e0ee94515e1c01512220068ad30c28c9e93810807020e01b96273035ea569c9e85681abc12e0270395e65e44f15329c42167dc4b7c555a38084f12aa40669c06e0104c1c4d837d8815a3380260682008628a21b03486a5c8412a5038221689e068d0d900000e67c99c15860a5ec83b5b002a8700785a7f9c06fac7f3535fc043b036383c45804d0803469c0b93800e70000003c8fd093802a1ee6810b715ada950980ec3ce000000856f0420fcdce06c2ea,
  0xf425452069897d14adc3e380fa06b11f01e9228f15e1c70345f978023973f7b6604c4b4608c20f32ffa58ac4082c86f820580a391941fa39c0bd3803e63941dc499c0b8380b621598e01b9bc000016c06a1c00f69c0700546870098734e1c026639e670080e012cf43b06abe7007c1d8104b532445457924b15b9c010039d621d04ab768a4c1011125333c086b010a3002c2254b8e001bf77b077d00415cc8c00b4d51697470084af629c0386c9a270140e0000008c002ecf0c30e00683ed40bfd4701906105b44553806070070e00d9c075a3d403aa800d11120000005a040b60ef51c017046c899b2c3ddb808fc0380a0061cb10b01095081e40aad015128ba7f379a00d4bce033d5dd413d287001c0fc49c0fc2100604030d5bb1c02d06de230a24b1428a0157d28c055b088450d39c2970f35d64038600a2d02f9a58b682000000431884858b061544514d1380662f7e01ace03b121a60000114c8c51c05908a0c1e984e071810520ff46702c8e02917b8238094d4d34fabb81abf05a4e06888e01016292381242d1cc617502507380c09a83c1ab90106c381a458a4444fd06b9f0e2000007ce07c8b45123b3e70085e88d810310fd987005c50b2825382c0b019358e05a0c2e20df30192d80d4b82306062a0702f412ef962f5304fcbde40e007415dc3804e700dc03bb8c2453d5165a488b1000001f6febd08832b5219c0963814e70050953c00b3282c8e0ac98b10e343402c53e582542c2e9ba3a08bcc702b0207f9d0423126058b043a8000038184bf1e4183a00000992c4280099e392e03be8380d4006780d16cebc1381b416c845a2a01069010ea02f68f209162a8841747013cbcb91c000000c554d91f880d7b2f12a125880000230a2753bac61ff00c4da1e2000015467a4853da8c4a1921c2700000021162df011d8701069fd181a1020f841bdd0e02195e370de8204228e04720e490154eb758c6dfa86fde2127a6bdd008120bdcd168e46bf8d9e379620000108109a4165400b00000cc71ea80e4101c8038058054398165b6beb381c205494087e9101f36b0e589ea737501ae17cb6c216e8e07f1c0db7992717a68af7182a11381f42e86a2c670491d1847c70000002f962559ac7c0691451e89bc882c5f6beca4b14702df16eb6a0dae8e07d962640b83456a12907b8b43007798700000012810cb7630747c10cf000009700f4a702705063077000000e055cce06c1c0360178436d6dc28fbec281680000024e02900e531842315bdc04b1962773817e1be04615f122e11458223150e0409c02d062000026036ae8a934a4eb6efb3033429c05578b20489ccb16205b402d00a0417437f59c01a380000030ce040810c0381f257ab822ad10033381480d8a4e05001a1c081f12c6a042de04b703803c043780acc92a941693ea1c00005f92200000062d3c6c3de0e9dd011741bf38743b0ba1f010e8bcb881afe9c0eb18e042bae050158416a0d000002981b5b03fa9184b0703f064ff91abe381306f2149573162fe07f9604518e05784a3d081240075422d915acd2443202194e04e0d3ad22cfe702ce31fb116e60345270175eb2a100e607974443481da70085a1fec60f8200ba403b08915db3f81411fc836b302188041741d800002f31d2e4ab241fde919453020000258e07d9c04f5fea2007acb06e32fac2812e700ac91650c2,
  0x97344a64551c37441e95804dce6598069b9084100219280e84b16e3ed91381d870088458c168000017c1873ce0379a39f003cc700a0e05c0b485380fe069b4e02c1c0933801aa67d0613f1629c3818470000006b8106308acc700482daf0ba0c04be1486643f98162f106aa4255dcc2dbb916587ffe1bc0000221629a04dbc0b7fde09a9c0b3381dc2a218059704b060ff48068000055a08473813818400002503b0d12a564a8fe7a000006d10b7c914b8de6a08e000018c703f40bd49ded32c4cc040000024064430df2c1eb6864e455b3f0855a70028e07d4dced49778588ce5d0d233ec174880c764e03381aa9380c005c266fad1c0a4169c0042a0ff2405b1210b04c7c1c36df837066a7b6d61c4a87e3e6c5381d60fccce06981fd1021da70270519501761380ea116840e210b407380c458a39c75c19ce16179e589e4e00000007380d80d8c80475bc1635ad1e1bdacb1501bb7c169232b7b000c90a2dc380e02a61545091c0c600e12115cc20618b400000841be58b1601c05c31770097280bb101535021c870205f26e1c036381d80ed9812a201a5e184c24821022f11c0500e32c7035c1b7f94d3b0c834004a008000006e08a6830b40e0399625b3806714e3c954d0a34a03592041e000d69c0513802806a4a2db30856263410e457c61000009c03846040645a4c92a1c234e92027068a9815931682301024561c96233020907036830d654b4f020f6569d8bd981c00000098fd52ce54c15e2b07f6c043196a7483cd5014b870189f7a31445c1851830aa8e0148132220138177c1b1f34df143787c1dfbdea4a8011607754071fc1fd58109c14bb270040042ac64f8034c73db7c5a3c9c0be06cf640000002c1008d735e49f1188b00000450ffd2005d0514a9c0bb600361a21c61408100d48818701e4e000000392c434560201314968630d90805cc037cd07e8da5e9e0ec1412ad01a8000f5110d4ce04d9628a034e22d1499b80000b327e680419a583c01ac424522700d21c2581a00000760483c0848085d83816a1104005db9c060244ae58b1094aa9c09238144191b0e0020af3f6592c700fdec951558051b90022606139889560df982be50e022160b4076587031461451c0df06b9e70389d7e10d891380be700586200000290351209a80e0000000000150458b8af488b4070fe0aafcfce0551c019083fa703300d801c000000a4098b891348086618484042b8081b815ba003ec443bc085d808f272e00003242c7b1c006084c200562246c86fc40e33e703b4032198b00000d409b605a4d1c0ff00fae308e0e07e962af16800000481dc73443f0828a2d120e06f8b4443816438ea8b16fa5b363809a106ac0ad68b4a11a72efe954e01f4f4000008a5785a00a59c0864d552703d81aa08b4ea2c47a90dc9ff9d913470348a216c03bd09c06d378ca2e9dc6141967b02c4ce09a14de74064130036807fa809ab0a0f20df5e139c8e0629c00383a023f9b8ac07078bf1c74c12f6805b58af7f2c1982d2581dd38155604bd602950e01216220002a619a68388a8c2cf3faf270150e06406f5b2f8a428f167fa9876731121a401a0e05884063268000003ce026008ea01620214f80d41ac2f21691a0dbc057978108d05a0459848428c1629f3ad96043b8e0062f66f7300edf010e0730108a1a92271ecc3ef19bc920face2d0d0e002064,
  0xf306c584037ec724801b83800c28f74e000000aa6a9d93b0e0b17703b1f02abe700b491681c0000019a7007c0836c235d380c0be26437a51c0e109a460427800b70d4833801a1bc1057b981ce652f4c0434e90da8688a761ea70304523682c990114038fe0012e0640000044214946a7f86e930df54309a81dc6856231613021494e04f01aac01172805dc04609c0d3a798e04070e03d1e81e2b73c3094d89d29c0cb381ba04180570c3000e3811270288e02b81ad418445202600d52817a315dfe1bca45e983f8ca24ae20da0e279942eb216800002b20b550018210a2a01e14466e8850e381ee0ee6c5929007b919394029c8e0560267e0357145a40410b010970fe1629cd40e3b001140c96a109345a3d427830824c5881013284805f1858a105b4564d8b4b8748522d2e4c8300a4982c56870218e0571c0582c008c3068b12d0e9692c5ce5881091eb13e000009e2d140e05399886378261be7cb1721c0f3169462147c08688c9bc8cbcc289e4efaf81a720204f0fbf4611a03b000008a08e841dc65221a06bb408a80569e885960200000051d319162462c4071041c4a44085ac2c52cce00000481b6c361f1e1bfd8953f08525038d670120e055b6b75060e81c68d68a281a8611388215a5bd2e0015500e00002b4af498105003498021d4e00e845e93113c28cf8de020b4d1020d0029484fb71c000001ee700300800000f0174ba279980800000350779c30a4c084d01ad88704630bb4e0069c0df380f27035c71aa09ae2077e42d05805611c08b093ee0fec442a1cd3e116312588404d79a24eb169500efd4e042a79172334c020e074e80b4e1077ba589a051f596015035e04881c9869919a922c1c2d0b8b145085193819a38eace025160703803a58a18de4016288020fa70000006a0b8353c8a431144b16881a000000a1be28e051900b90359e58bb0574a801c20de86095705a460b4df38ed67034c1da4071702c4d07017c1fe41c03615ffa0069c44959c04d03480488e837be81a970b19eda31904b50b4a2010941bcec95180b43987a6605801defcd11f31851a0d800001100147380fe31978519dc20f5381e4579d44c5e9c09a08a0e4abac058b1c0f3169783098c0ba90a33c380b4023a85125015e315dc657aa84aa048f9f14408e3be800cfbb55f04ac4005064db31c09110f547018184654899a381b45c0d90acb9c07f3819e70060e05c0844575e5008f4c16ec9688b10890107bce0018e4ef2c47470000006c9c0942c40c7039842c32a12d0de682d091dbd11c0aa38e3e58a806db49bcbc0930c06bf437ee04bc71699c34c5034331a1f616800002d022b6162163f352dba6003000000f020e65a3d0e000000182c4885a01dc30280100001c202ec80155b4aac380c2b53dc05189c09f2f7e01bdf0e0360c93b1896c9d80000073f50c2c5ee1f0a20936807b43801c703100baa01001035fc70200e05bbb6c70b76a043150b70008c333000000d8e0571c0f4077e60a9e4e03347b64002ea06be4b1450b4622c4bc5886ac35c00176035bc702dc7e75cf4fd9be1428b4c5c0d017b95db3a0e130af501c02c2d16405d1811ce130ea6c78008ea09809a1300000a20da44b14c468d6381ba04008614a1c03700e6070091270d1629a0c9996086c3b234033b109a62a4000038807dc3811228e985a179fefd0825a60638e07b045,
  0x611840a58b945a3b9c0dc169182bb505c9196207381d4588e042bf0b46394ecc2d2282c148c2c62c44857901e6751c054024e0018dc12a74c82116956057e0e070995a22bc2f5b1d4de221c0a52531c701cc0d0403be40215e70064b17b82abc9c242056c4726d224db02a88069d4e05481066047462d19903a21c0a3381da40000000381a7738146f6000007581af002b4271e18c02e9c7103819d342206d8000aeb0f7be588a8e0629c00708db61fda01b8c86c0606bf0308a005188b4b3aa84448888e000815e338120095f8e0701c0e623cc61a39ce016c5e3104640308f4b17b8a43b2c4dafaafc20911e9db38176702dde57581c4638130700e484000000c020ae06bdce00e8c2e405acc2fc00006c8c2740caf01ed3864b3ad3c515cc2eafe0e03b162b108e78702c8e0241c0122c40240040de2a00a3e70c960fec00800000090ae36703f18b5e95ed106e810c424345d81065020305eb38e03c8166fa75b27001c0539026000019258bace0481224f380ca4aabc0400000f1381c6be000006f0b4450c800000e23a5a81a6904c5e588ac5156098e52c0647002c02829b74d076701e7b44b000ba1204c720285ce074425b507800002543ac89c08836a50043d8042e9cba01840c5808c4a800000104a7658adc13271c06f411027033c0d5615a2920000003f9ab9d962710203c1fc3c045397357020262d370b142a0ca10ee8205565ad531c09f0feaf1316df227962f93817858a2000bec54833117e06a805a7e3c9919434a70235fede83b5f016740063d7bb91c0a33817601c4c0a9f9008523a5657a1cf97e20bc5020444abdce0468c2f78d2e6426003d51c84be0d09c503c9867a3a33f789a658a28118f3fea10206c28281f188001ae3811802f10083ad91c824c2258bfc1977d8800000793802073be0c2350df62581841880000d6038e282474e02abef4f2c4920ef080a80000b738184e5c0c37c81c0ef6f448040000000000631a7be29030c17806f1580c0258a4c0d231627a98600001a8c4ec1c0000001828638e05887b9c3782206b24e0091c0ee0de72700ec78481c0db50f9c1bcd8207a9c0ff0deb2289840a9f4d23b2c14ac80201bdec5e7f0835a05698e00114b1304b04c36b0e007826d80102a4c3fc5a57bffe5130502d1185a210a38342660e6de0de0000067021a206bec11af84be002ee002fb0b1221c0a4381ba115b8e06bcf7f438138bd1c0d0571de0000048700d8517c0c21812dda09878040c8bd000015830861ea5a1c0f6970501bf19a2f4123c82bc061f478b143015410778206bf64f56008f607794319e26e000004b379d01a3f4e0230011f03444589dca7631c0e706cea06884e8a30107022d0a70211cee9962dd245580c69051471c0149b19e588c0e03a962153bfac7024cb12ebb54b0117658830082f0baf10799c057f4b2a0b8461584540f000003e9c0f3168380a865ce7f130fc0defcc57b8059c0c2a838158700002b418176838064702c8b10c2fc7410b8c7012800cdb3cd824e2a0695c1daa9c0c438110069d44200000a4020dc702709b3d9c0b0220022380000271623e029587665c5a4f1c08e1a74206b780d3a810750e3ce1be5e38cf1b9c116874702ed9ccb122cc7a6dce7c0000474771801568702ecb1158c95c254921a3e4af2c0c3d42c40a0420c81ab8353f381044a9f06113041,
  0x5e380e62d3685a680258f020bc290445779b294607f420567c4b62010fc7cd9458800002b01af7352762d0680093007f407f5458874b10883b000005e702e241c4c0f7f0d6ca70180085b1c0dd34e0000000003e9c05e2c44d43e480d068a01c2bdd2701d8e02a9c0c50c88258be264d403ea00775e579d809dc9c0237ecec0a6287212b73820df46701dc4ae30b4232c59a4aa4ce000000a8081446d0c1eb7309ed617a0530284804201095055f801face05d8100038154e366ce0354b9000016e7000000102f1c836c000029c1a1c50a0c0b09870242907a02e933d9d2097622085023ec25ac0560dccd000000a020c8701c41ebd0686d07f5270098e0000002602adac6bc85a311f61a1a8940692c12d09c06b708ba2d37195a89c03915d0009810b16006fba2c430701c45bef06266168b006944b1759c02a0167001d281184001937b33e57a506a1486f5c38eaa561fc51cebf27276ff8701bc4acf041f92c400000641ecb08b043806e232c8b16a9c0383805a12eb4081581a7c31298ba0d5f9681c0bc10aba38c50b1389c0b11842622fc400fe871f93786612f56858615e0b6f69a209dc55508447335e9008b3c542e9c03815dc25e3c405278c2603818802e34b129962cd380a2701b0184bb6b59819b6700d4e03e9c0f9385e0e7fe442271587f02136700d8e2cc9c01d1c814117200d658c29910b3a702ec18958c2b1376a27020096f48857f322722d368b15a1c0a1819f870000002200ae107e947028422bc9c0491697c21744e0688b49a3816070144afea022b012e5a58b6c687d005270de000031443d29c00f2bdaa58a680cc70368c0f40000068e061025af38041488a16933bc79108284370e583fb86ed6169ee006086dbd81a94123f62d1b825f59622a002821f49c0ba881bba04dbe0d1c01b21815e12c46c2d2ace03e8aebc380f62d0fc08701bce9046cc216b0b11d03bcf0e29663864166e0158f2c55058ac4b12b81066002007024c61139c0f208394580dc1de79c0fb12d7c2baf820dc162f638128119fce071bd04308abc05cf45a0000017184b006ac0a0229605004ac869b040d249c000001920ecdc71800005b15cacf288c118101a6ba720000008eb4795edf003006c8a4085acb30c2c430041f81b0d8c2e168fb40de387e8185bd1380f270060e05816200001720fc4852058b49f38000000f01d898d3f402b7628120b13b01a00000b0390ddad001c0ea3817318214b15e008bb85c000037cd32c960cb0a97910b44e0358015db137e58bb16e440b4a702b1a190980d55965280777821e40b1171c0ce15df44016c511c9629c116d40f6d02c4a03b6c081920aacce07b1d3de2c5da02a76749786f809025a4c25242dc023c9381c632510613e8368538656282384aea1c05f035920437837ea4858c04a5270000006d8c2840770e702744ede8d0e19c9ea05440e07d001d1381424c204e01b8407c38006455b451728c2b76fcc2702087ec29a3b52c5021ec7dce731c03f145ae308f8e0460c20e0357802c000023bbc77380a22cb105a4a8c2c02c50a5897422a2025f5795a8104000021008aa244420ee94b178158ca37a0000000006f922ee201b8e708248ca16218185d6040d0229f1c0ee0207a1ca485a5c29c6b1684a5f3c4e041062af2c4d131f68034a82646381fa1e8953fea9c0a70ea1604328e380000,
  0x60380d870145fdf8a9c2d3588a511d8e00a0233e7e9106f348084c810da9c5051ec00005d12ac6381a00229c5a4901aad90da01fd640d6081a0c1863011b6c040a0d4570763405fc45a0ad1ed8345f012c0000388a7170930a09a72294f04146494b8701e422b41c06538020700000047008753801c05f529fd201fd43817cf588826e4860e3381ea58ac0612a889000019075c000005980dd0ea66702e037ea989d12a3a60efd40ac313cf113bc03f7765407017d7380a66ec000055277f5380e21a610e0140b4b193c640194445bd962b336e1c703a01dad804c732200001003d781099c2c4e4309addc74919c2076f625a74ddb08b4e4148bc70000000002d00000e458800005e9c0000009e6486de5619c057015f202b74e05b8a4152c42202030082b9c0000003c56b405482058fa076d72b5d0e0270c2dc37c000017614b9072e177aa4701123722b68862c5a07003ce02604ba170c3c021187499162e0600aa103808d5b896df0df6a701a4134d9c0220200000278080e81a00001b0054705a638b4ef99148b9cb06d80000400761a01cf8e05f1c0812c428686d4a9cb82aae1133e63374082e07f400101c1e9b9146b8851e0218470199ef213d7aa15d787004820a18686a0df4415bf8e079503c24167c109204056cde2f2c5b125574b1488c35d3806e400d8bea6007760020428b4a6a7b8085503500069f11c8011628021ee1879805239bc22380fc700b442f21f6202cc9c2d150e074844d904aea0055a484d8b4752327c0293442890c4000003a58a4c69bc9809f379887027c2df69623d07734023d0511c919ff0216458a665a5603b2b380000008c4280000e72c506115fc69a607266145a24889c6120b075138008006b0083a9c0aca2f20588241dfe0a096380ccf9c20e036162182fa81532b0085d8b4083f8c07029ce02606fd017a544000c5a2d1c0c892102620c04fcc00be407e826f3d1f7ddafb0d011467019c71dd18d8e2c00e589200e2f01c1b02ab60c7196df980b920207e58bb0429bceda202b1a042dce04405879b0d787030c0d49896c0381a46f00ea15605fb80de000033cb14001ada0207e34fb80aad007702c4dc58ba8b1510456b06a77577f036ed9c0e40464ca3300fbf19a8a37bfac1d4ae88ff010c80cc1e58b7008759c0a83818009b0c42c80d31b04d627021ccb0c588582bd0a1de2c6d99b008b1fd9870190de681c0c00106a1bc58b05337b9102b22364b8e0568a5632c4067006e98749c079117dc06a48e05c0746710a261bd7003940b44fa17b670114b1161c07d3816825a7c956e03fe33802e08cc491000006e0472e01e9804668d3450823a042862da19c05a054720f7acceaa81acc11cf670074035d015000000000350617619b27381d82d14ce0181c07f1ce6a488f0e05d162593814858b2837ad1c02f381ac2d0480b80000b22bd8a70294e0638bfa7376000005c0853b4e73017b48547c57099c023234000028005a9a1ce21688a34d900d00000000019470240e07b01c21233681be240e41879a21680000340e0331efe5381f44c5f8e02b8a5c030f3e70120e2a297e4b06b82702200c9f8a2dc011f270114346147d861895841c4837bb81cb9391501bc000000000fc7f68a10acc1ebe00126046320697403d981532021ca5bc782c540104f081ac043f80d3fb20d27813e668940860960,
  0x1c641e14e06a01f7c08bd470178e020be8136c0f41bd4ce07d1a0389131c3a4bc0e469c0d6326c0f47943fab008523800000344b15a0662206be22d290e07d82600001b870000004425a5338124287f442d09b557a36de113c8a5d4010b707762700220991810760195204000000a138373814c16e740d781c03a68912006e42c6f815b418bf07017a7f52808ca170862d33ce05286fb6380fa2d1a8e0610ffaf05ee6703fd672628ca3988e0315386122224b5381e601eb80b88a979879b886f3cc5a778d4837712c701847b9f8b4690769658b28e000000352c41e58a882280000460760858ae037ce8c20d1699a108e4e058d4e1a076e52563411e806fc60352b456ac204e9c0832452a66114038b1c0732c44d0cac412aa9c00b2c44e0b44008091c0e7381f61fe70040906d0a1c614403f40d679c07c380907023c5a4903401349b6588fc1280000781c7362e65992b710025380260566ce05d085412c4a84c3dc00a4004ab08c90cb64de49e8c2df30bf41bdd4081d810961132019380e005908430ee3400778081c0744b1c8d2d445441319c0d0381e0100d8523c962a12c5d24023815161226c8a0ac005ac0d049c07f148653a8084280000e404aac0fd3408299c0ce378caf478a816b1c05538098700b048338a22076a0408c90e0688ba00001ba09400003983b022336e2d250e01a130cc002dc70044bf800000f01000003a8af2a07b2c184f00c698e025962950764431654e01fbff2b0637270360e02ccd6e2380000029c082c8c91b38112390fce000a04e7381e2068880389162490c9ba04204e07d96200000be1fd181b191c09c035180732467000007e01546082e41deb26f90959b006a4000d93c063378522804cc5e806f9e0f5b44aa34e06e8107e380de700a646169c0fb38042e88946a368953a17bc876cee922b162fe0d0b47003c5100000cb04cb40d1253fe41c0683813037838955d8c2d833bbc0574862010de000005000454b130962ac7b31cee900510a9622e2bc804de91b17a82665010fe6a191c6bd1bcdb79422702d086a981af2381d6700a4b01187a812276a0b1d8e0000004b015e07010c0ad186fb515e60e2688982d49145082f058a64e07283bbc2c0594a4ace07e0b4f46e1a609af0e03f1c004016a8588b43fca0859b3801c255e0b140bea6a034362b8d45a3b208eb0cc0e70074516f00c931840e30960718c077a700e4cdd2c8084115e431843c2bbac5a2501c05014fe46606b3ce0c20238118658ec5a418aef0537047011820ce8d3971697c01f5c5a0907bd52c59206b8045e21c0791d2d82b9d41dcb085c32c43a560a119229624f9e0de2d21ce0791c08c1125402f240fee087000017a02f782e320b4bd86f5ad0c00004181544380f01a16ce0309dc39233581379c32f385b2d00ce8702b472d0810116b8de2d1405a00000c83811c043d0e0561c0db014687017ce0024d0e13813e65af8087115e5400ef22d15de0fe03d66020320400042a62cd90020ba4aa8c51c2096dd0c8146a2b0611b539c40e2000020ce0bd036e90110c701dde8478e92b2c5fc52f94e072841ab381ec58b14de211c0c9149ee2d350326c0a23d3502e700dcde5a1d39935000001808f0000020093ee0576837e812200001620f9fcb11783f00000e458a0518879c0d32c0d0589bc1010338ba04bc0dc81ce01900a,
  0x4d380b4068000036100b602bfb2e3b0155a025b91484e70140e05001bd023d282d3b803869ab5e2c44a2bc5c09790a2fd168f8703a101708451e0b068072a89577810736b4a6fc00000769609102030560901dc28b4b8247d4700d004149c0060839457a7c087e4eb4f2c53458a1d4ed9962fe38130700b40af1962a9010227032ce0390ff055eb2201c1020f491f000011242410b14981a0d3e20ed719d467501c5b33294ea7e4622c18ed108a00003188040a499b378d869cf40c8e871ef381c6309d8b1459c0a7381a870318428201a31008ca021845a10807330962257ba1f460caeb138000000a0de7c03f00000fa70000007d9cf8524dce1050401688fe68381e66ee4e797a9c0332c5e2d0e280846b71db0774e58328b12a077e50111a64eddc639962e810a00003cce06f807f73803c32519bc1a962522ecb470078573e8d34b380c434d8a5f359c03402f9a702dcacf09c0680108734c4a771c8011a38126310b0258599f7c0c93c58a3016babd63d932765800000331c0d010bf204034b00abb35c532584c00000389c0252c4a8ac4a4e05401a068083604360e012880362c5b858a1204951bc2e0970c0d380e04381ace381e8290c6177d960170029a58becb4714349327fa808da0119f880e7034c05888ce058c6e2f0fff02815c0bfd4816f34b001ff9dd5b10b4c5770f0702c0e012023fe06ad122820e0708c2c301188efa580afb9c079117600fcd1e398bae9538150588681e00000a51d3668fe257a441c0963803c2d1f406db8c22d38136702cdb18512d49185fa12c0000428baf51498c3d934611e0070586cfa701c40e2836b93381bc5a2e0b1725790000000003d0e0578a37a38062f7fbc0ace9620000122589185cbd9bcc50d3da01b0cb1700c2ca2720000210977cb04439e6c762d2dd1cc9600831f38702cc0d6408b000009a1143ce00e1c0500df626b4000024b244e6bf2f0be8051518a2529fa96370000000000af21be2700a4e00c970ad168fc02338e0413fe7c38156701e45a011fc1f1c69e2159c560496265035b81be304b1ca3a000016e2d19c5a171c0da380d22d124e0119b5930fe9006a68e066b47282c56a058f01ae09c03a3802a069741db60e37202024702f5dbce017ecb15b82d0840e75962f077704043ac0afc0a8820dfba2f66061379c0a30358c1879045ac8268438088163dc22c31c0d8021c84de88e0691c0590d0003092198a286e4507c8ef4e74b14601ad010abe703c0130696200001580ec04fb7c913eca0800000000034858cb8e3900ed60042c95eaf011f002cd0e03e0ae9f233020dba1a0cb01766380f117e9400f1846e101f2c7033808458dbd6010f42d144e0088109822d1a0557c57359c0d100d1a6ffe8080a06dce01e00002ace04989a9802122ffa0c086006f2401000003985a7b870193818806baa20ce8108803eca588c0b171ae1ec07cf4f57280500000787907606800005518bf73808869520e0289620e1850a042280d5b8d3c707186f28744c5c88b2415d96217e40d77960ba2c524700b0d2a007d44381247e5dc5a7b80109081262d3ad8f999c0b310ba270378b4791b9642c5de30874e07490068667707011400a69622c038493e0705a00000ba1746a05d0851bc00f6f23c3631004805e9913f7422a2179ca26b02218148aa0949011c4823381bdc6042b9c777168,
  0x3507e5ee72180531c2ab438e6a12f8a7cc61c05706cbe02800001f0234e2c43c3081ce05eb111b20e6470050b04a03bb6380f809858e024343f0011d8a9ac1a9d1010e12bca80f6a8518b8a4f93801a0ec34e0129c00c04c8e7001020ad9c00c7321a2a740041040459381c86c61838cf3cfab1fd94e02c800e09621890c587009cb14112ad002a871bb14e0679624a1b86a70060e05c83bcd9d70e45a24053f34c6a200661bd24129c0083f3802e96a2cb135806703168c40ced495b001537e43e80b640d698b473b0e4e2d08c9b9e1c00000000000686166940306739609a583fe79c0bb2734e01dbc3879116212c47518644044689f727942a2b950e0081b2ab38180390e5f0ef9c06f54cc0bf710b2ed1c01d08f50673d4e02c0490f23386054fce05000aeb3817e701f0b7b51c01c38106701f45a0216046020c741bb850849c0b310062703ece03707bf307eac0111c098b1c00c3808a70098e02b9d94a3815c0fd48e0179c0e80776a0419217209c0051c44e055bce07c9c0b23813e0d89c38821c0ed2457c2d2680862377de702b406a90133983f00aac1941f240e1ace460254c258b9caf540a2f80599a068dce0141c057380000007051c4085bc0fee47018086a71c0ca21d7ef060664ee50a9220e74581d66e6d900f4185be0049ce00b81a722c1385889c0d0000088380b47005013551628938116069d80e80000d815d104ab64b17101c622c53006ad45af4c82ab279f2f90d452619c0a8adf3e702bc1f80000a02c4d6023f4e0700b491a46304abb4611c115e630e1832488e3f2031ea98e47371a233fb81a9f323de2938c08309c0252c5ca5917cb10e9620e381f27018c42a48b48938030700880a1f047822c44c703c0f48b1c0c12c5ac58b9c1c269c0dc1499634c623eb59375731896043d805380ba4007f604e000003a01934077c14b8b0e049871a8380fc580b1976808535076191849844b919f8a00f12703c5b94183773380747000ceaa70b400001b2d39d4082981a633851c1bce8d6261c052894824a9128dc98bd582c01b29d90e00ebc115380ee882b43a0616276020b670000003795ea13241206b940a840b4a015c64042483add806690356e2a12c00f002af32c1a0255b40e57830d10df7a301e83780000832bcd0d5da4615d8269f2c4661b61887721621e10b8207000006b9c03c16800002511da59c0543810405ee1ec920b474381b22e964e07c007d23819c0057442b8008c03807c0ef7940800005c380e20ff7c00aa8ad9c00238042300d22a1902b0ef4eb141fb7a993a20104670070698a040741457a10358bc80000b8150ae095169500000b8168702891cb173b09721680f4e0b461128aef70817e58168202980a701c7d81600c00fecd6830b1a470398341f11e93381de3f24011aa9c003169ec068c808270452203400002c5dca68a41a381b80eda4169f91a8b381307015042ea8ba807336e58a083bca82589b1df2583681ed0008f50d0d62d2fc37f604b311c908180000078b68ea00370f5389ce21810ab39a7e0aaacb10a9c0ab74c00001b4e053ada0d0632a12c44e03081f7f3807e006b8080e9c00fb1420224347b218d30508c2af4c9c4d0000096381960410d960e010a20341821e3ce03e9a62f047200dba05a73885883805206850eecb1c0b29a69830dd4189b8bf3f17000003186f7603b,
  0xf81445a702aa774a15f32035de702cce042b47ff381a83e000000e9c0ae0deea2d168612f896f5a987a09974bd80000bf146154da880d638c229380b270011732280b000017009838e5a001a4b8205848b7405ac51e0c0c8ee700001f62cc21a17558ce604e06806fe838192700c9fefa9c0263816870218e016801d53685a70369944c8ae9d169c058a38087881ae5380f136608af2c9623e04d5e703dc5a618c2482bc042e9b01db09c0b42c1deba66c1d8f8b4fb0030509f4445c69c0fd621e205400006f0bc93228e091ea05a363bc6d0d084098c8e000162201f85c274d4b130007b43475e7017031c0c4187034a0308e0987e01aa4381d206808e02400d26035d8309c8e0650c231185fa34f54b112162fd1484a4034042bd001666004c0eff629f803f00000a22b9240abf1c05579e366bc30bdcf9bc008dfa40074c1281cd62218400003d0570b3b14d1d2786f144015b0b4d23510403ba00b1f1629a21a803243e5ec785ffa0350258a5c0547026cf04ce248884de399985007e68ea021f2921c09d245067034037ce9c0b6168000011ce0189b4b5010b20152c0d0050c782220000255853b0b43620ce00ff64133482200001821154437d79c0862c4000016c0549040aa034fcd4374af4b987a1169e825bfce02eaa8d92c51806be43252922e63814e459b051051c04e0d10257800058a8c22e07696700981b701c06a38080588e05a000004b0342402fd80d5181ad50092c254acf28f0de37985b830800002fafb67035f4069e803ac09d4f1939c2bfe000839c0980632c7019612a1825b71c46e440ac205603bafb2f5030bc22dafa6700000840400000770b4b5062460c400001d9165c2bccc1bc603a8802368077cc1ff44b1769c0d138044f87cc20e21c06a15d9058328e02ea0ee407fd0703a40d37867767b200001f457a70a2630ff6c103f04fe2845420de7c7030837d7025231693070284e0631b55010b6c21790b07388b320e2b2fd594dad981af10475605400000c95e9b0155412cf43efd86f757f1720429803e201200001647037ce02612ac406d5421440e04d81a5c3819e0438619a5962d097b2c4551c0919808c400e00003285a1716215896527025a0aeb1c0ed3812a099106100000db381aa0fc000002158ea8d7d01059c04720b45838182589481b459857508af201ee832ba3d33838004029e837c59c0b7032c2020901dcdc88a408a0a7006c3ff1960c938188a4be4e00e8087800c52588c4988a0356004a4cc65c88cc894d463810a06a881f9d1c0242c4b0701b03d2486f26380562d0a80d3b8aa800903028f94506e2043f0bf940ec780aa443b4c0340000130b10000024193912cb6ce0488063e1173058b49b11d9c09d26016700dd478201a20083dc7d3f41800000379c414700a4e068815010e8d0d1fe613af04500000ab0eeb0b06e0fd5f381ee068540869001f31a600002b811588299198c3c70304200cd02ea0c93efebb842971c027af4e27001c040000060380947000000631a8f52c5c87006005838a266011e430a5ce077962093808c1bc88db828b45b7b800000c8e05c1c7d8035b2216960d700def22c5c82d0000073c11a5380f267a9c03ea8bd9d2c13222f040d211c0883814234ee80f98810212016661a98de431c0c3378fa581683e5283ef4380ea65a46082003b392c5d8c7fa472271c0,
  0xdb096b42b8dc5a4b0362c59df42d314e0139c0420350e0698080609c03187ad0055d005ca9c0991a6aa703e0e079896e32bd282d24050c0023cb051a8040f58200000f73804e7cac00d3a1c0502b5967002c5a5c9c000000f70bde8e037122a52440e01eb4b15d9c029a25ce0400000298b45f3e96e020f808665575b0b0320229c04759c07d12f982d2f4e04e0688307e7418d1c521184074169045e7e816220c23c2c4e4702f1d34d8c04f2c41065000005e845cd03568701e437f61c0b60692e701b87eca03f101680000104e03f183da3815e589040a80000562c53a65add6aa89c096380ca291e0322295e0a1b6ce0680deb9e1c0458029c58aa48e6181c000ff3c30bbce06d162748e41e01e300a998b452040ac27778d60e889550213669a849680000260dff65881c060e0a2278b3ee6234cb1449c00c200a2021c45a59836fc062000005ce0548b45e0a0b2701c8f280000000000a01ebc3780000e407f8870374b033008a91845e702080431810e5381de06908687f8ba811441032474b14b01ae51a192443cd9e00000b038000003a69f3817fb70772ae28640866801f53818e589aa1f1b1bf6f0461ed68800ad581c71010621601c039a162706130430bd8e0249c09f62c00001adeb991c0d4076920fc0000099c04a0d079013cc1af98c4e707efe7034ce023b9960082c87715034310c286021f0040926f0f9c011035e606acc613f06ff0035ac588be06f49c0d9380407000000060e35e1858a00630b45882678014674a480e000000090116c09bc01e5c8a24c021a20ab28e00f8c2d6a315670310e00c0c2870210c115ed46c49c0c299d282152c6e12b89f10460000340a0358af290204f54c0000031c082380eb41accde26074538923c62e30e00c07d901857a1a0380e6b9c0bf38000003de9fa61c053380da06b0c013181ac9016d670358d44ea13031694c58200e00b807f9416e545774f9ca8d0569efee46768db94143f30ebf62d18491479bcf96a18e1c660af7b81a43010c40fc4861620c2010e25a588000049010dd03464701d84b7c13093035824263871b6806d0a0fda01914de2d1c0b9a923e1fda22f7b87fce0154a5888d3571007090393e702c8e0419914e3c8bcf1d6057d911920381b270088e01e9c056047cc2d3c851db0b4c7034522d1ccb17c045f10fb6808c3c8d318750f08b5e588dce04b0aec21449a70260e05d840700343abbf24eca2cf83d0777c70295c1b8071000013c70054e062826781868058abe856203b432c5b22d2fcc48a1c0991d3107013ce0699190e035521bda8137f810da2327c700003897801340da3628c0000081c0011b66a06bf8e0521c0992c504041ace06915aa700392589dc0d4c9c0fb020ac02bc4e0542ac3c36afe020400d4d162d71691867d54e02a0b4892c58c120e0b124160b1169020b30c50e59bf1b381de2d3b01fb49a571035a0734c8d62f8b4a6a293c70114d9af9c05c1930af8268980e1c0b0168d06f250e04501a91168621c345824b0c2a807ff20d444de601c0a106f4e2a00c88491c05d10b4e703787e860542c091e65a000004b264ed1c6acf3400007f0e9f7034f401ebce06e815db2694c58b6869b7036b62c5902163037e29c01d33b806267891c88ae8403eca19800006e0c90a200fa04344051d1f0e9381243fa7ce01606d000015ad9a80c5ca0c9,
  0x3105748d76cb06d985880000601c046951de06b805a5c4b6f5039520fe414f000006a0e96e489720eca0b42497018ea6dc4d2d825f32b400001423568119fa020911164804259c0603804c703180d1b0a26206046214ac0e1e1c04438000002488c8f0b49f02a82701d85107810be2c4e2ed46ce01a9c0ba7414a09a08e06080aba00fce1de443bebc135d2c4c2094c07183b6a0000000000085ade3d35604bbc1bc0673659c0303800000248810695ec138000000f28f2e3a611010d42d00000649a9d20b9e73e9ac616e823220028263cf044d8907802cd1630e48691603bab16856106400d148c286380087017dd7d88179400e0000024af000008917ef425769b40000026381ae58920e0769c0443802806800006501a89378de0eeb01fe78b46f71308020384280000000007a09bbdc8d01c00606e806f1ec0d1703bc709702703b03d6b962ef083660d770e0170b46300c36599580bf10665f0ca6c702a8b11411abb00c00002c4e03fc01f50029406a140ac2085a30153c70238b13c8b4502554a094000805808f90032c30854e00780ab2189ca0233874e04b6cf03fbc70062c0f81c0011bd38099d8c2788ba5c04ad616140ad489e00000092589c4e05d88522a31ea06a1483ca1c0e93810806a4c25e61c0649e256187057ad18415f1c6206f2f004250c270331f43097c86801c0797c9b4043c48021960e001fbc702ace0760b43b380fc2bd6c0380272d55e55e1d55c2b791c08600efc71fcc57f1826571fd0801e745afb8c31a077f270360e074513502c51c57b9cde30c59541b8000027852f31c0ef380a27003cb100000182c52e7020e378503f63381420dc680d951c0000013030b9069851b52c2341622f40e04397a450359870050e07d80600001a07a82c0d623fa75335dc700a80d2302532350784c0dc0d03100d438000002218de8841453809a28994b0539c0000009238d7c613b8c2806026a2d2d471c58aed5244b60412c3bf82a15b00338e7374e045808a30d17a2094061209c0c130e701db9e259f9f6bf0200c613100d0f017ed0346a702c013380104d3814070200fe000000a3802e448a21145162f20dea81bf141898a022e0fe853bcac046b9c0a62c5ee2b8000061008073805e107e4512d86f94002d202744e018922db380c0dac000044b3cc83811c2a20c64b49626e00e84f480000460a8c53819070078e9f79c04508b6028c107600000d9388662a6e0506a16241380bc58a380d54962aa0ffb42b8b1fd37bd37d04c267000d8380000bc0db5a06ab16712898e745da877f3c42668a2100ffe658a1c086b02f797755c08fd0e0621bc73380103a831d6d08b4ae1b7cc6d468b13d588f405b547016c03ec4a72ea2f1028c000001025ec096c47000000759c00000062e62e85a169c0a1169d270388e0233e3522c5e8582ee3d58162042c49606b019536058d238114f98386dad9c09e0de000019838aaa6430380d07000000561c01320fa470328573d1c0311885ae31dcb1359bc1895a925c7441e5385f502c594702a42c0f849eaa0d4a30be8e07a189a50201ecf580e051873370de4e488b8e07184bea035473c000001583b7f185fe0fc0012e99c0741881006d1ce0000003077a502d0000070885733d800001c81553962f41a8cf6275a1dc01c00e79788701046de183b862c4001bef8e004801,
  0x851686a2bac9ee478d3fc0395470214131d0034e08012703480ab5071fd5e06262eda45251c0d72c57e58bb8b16c1c0b517b769b28c1350808c8168164a944b1071c0b22c4cc7002ce062058e60344f426b011b1007000019e1bc5851671c0ca380c07032818de00a9e3818062f543465b77b8213a870164804584689212867a70c4fe31c0a9169b05f3301dfb12a960ff683ebb8af4880100001347035c36fdd7a880628081e3def1180fd438034b1d003d8b0de9d1f1ba068b9e300000000012e072180bc00c9381b8401dc8ce04811b090115a02148e026ad8190216606cd480093c95b3819411a20c44696222380353cd2020ff162d908a424402c37711c0ac04be01a2d8ed129c0091cdac30824b11b0d4d03810a2d25c250288510034fe16075dc583d855027a6701c8e7bc9c0c5380487000000198156e322bd2235a8abe85b931faa6703441dd18b4d906a6458b2cd2fa83f73245b670014e0369c08238140103d00874010b28a0c02d09c616c5159c010600403013448101e671300c7a40d36c317115c6ae59c0b11b81a4f0819e103645d440150d9bd482fc94086b8d437b308c702b501608075a16970703b420f4b386d9fa2623800007ca9dc108510309a803a79c03102a3a58a8ce06703b922103e0280000691c0a4381d07000caf35162280e5ce043d03fe8962ce035c4023081ff881c604bc1430bf4461a0426a1685662c1dce939e7e8448282d2d80b800007a3986a7016d8fda1624e14eca05544e076b6e7f38000000bce0590b4a3380d030ad8e0010c29f98f04703a83bc20d394184fa0189c576b92a2b06a42700f4e010bf1000013a30c3ce03581a09380f87017a818297cfe010c50ec725a821c0dc079462e80000250b6c31e2b0f8088e03f80133380e655f4243b093e4a2d1701edbce0069c0e7380a0042b442873f2000000a703743885007e802d146dd9d9d66815792554c402981df99c0bf3806960a6ce0230117f0102a0568c5180000953806c7022ce06a9c0290efcce7800006b48ed160724702fce00e0b4e60214858800002d03baa0115e193fcb1024979b1850e01fc00d538ab372c5f806b4c615403f83020963090e3e3d4da838251845bdc92be91000001c02b80000000005002a0e588f1593a1c00000000000585a09321c401d7a08d1ce0050088a3808c703f40e6e81071380d858a5ca01d1c06514770d65c9b5251c0ca00298702fe356d8c2942c502ee0000051160431d5dc2170c5043840c703438701ace044900f90d0ac589e0e0589c0a500fc62d384008181b228909229e3871f70b4bb3812a0ff7601ff096c307ecc06a5cb34d01ab038d38295429b1a02586380c42a0a408108108d3813605da80969822e51680000111e9193922a0ea662eb60e000000000006a589b4840092a4707706040d474900102b8055c4aa683a80000c2020c4ec9ace0301c0d53800000391c36795e0a1c43cc30282c179623c0dfca589acfb02026b03805a1c5581ba6875ab244e470050e00c292b5185d8122c00d1783fb92c4c803fd09f3e3624d30bcea7298e05b3a6d103506703b891101c07e06a5907f2cb130001ca381d41bcb41e90962aa3818c0ed0e6aee071d31858408c58b14c0b48673400003c8e078318531441c70350612358ef274d7f0ed6dd657cc9c40b088326ea9fdc0e3ad1a00000334e038815,
  0xc9a53a2d000006083f00001a4239b4e074470640347c30a44e0189c0970ff9a0fdeccfe01c0e215ec41bff0b15686fb21e58c702a8e034d6e683797006ac07200015fa4196e70368b15c0e9000005a094000043085ed38112325304a44916cb07722042d0b1691c0ad04616703c9e1851bc310773a702fc0d7b203ed53a187015822a386f0000000001906a678e49c0387116ca60e32162c822d4454a44b116125d403824589f4621200800000fa115bc084501510381e458bc4610286ff898e20099d40d57010ac034301d5ecb01d1c0080df4409878cc32b53610200000219f4ae06e5b9efec06b74118b0e58202b740d658210f12dd407f1e7013c08510b4eb08abe700700461166656dcd43500000518c2817816a040d0215f80af2380902ea804b4203b8f8a2e050040e0729c0793814e6f0a811d89c07db0e2670118e00a2a3079097c01c3982830c307204fc58b8159528b4f1a5aa6700c4912081ae72c44470318b14586f000007409a90e0010b44cafeaa6f250a04881ad93815e0d8a232aa041639bfe628000006f1c00a2c51070308af610b4072c50a05430071ec5519034ca3516442e881a5d3811a02d7091261c0b4380e5272867a95bacad3817070208de421a6791bc8a70284129f87ff691f4c6f1b422f481500000ba701b4e0151c35d1848e6f281da008ba00000584a8a43fd2012548810c06a141b0601abd318fc7037ce0301c0a9020c0580bd38311c0793812e01fa8b10b0260305aac069f8b00000041232ec588000000344ec3064811558af239163d1b9d870000006f06f6804d3111284b1630414804bcc0570c0d01071d63818834cd00848008fb0e2420d4300d3a0644c378be7007408568774876d6c703445110d21ee00df2068598a7087f0a079be2d18ce03b82fe80039038f440e071622438160099a4e0171c099380b470028544e023a8380f33e5041d89b9e00001c806ad4af6a1c0eb1685f2d8b83d809ba000003470110050f108b635c00003480448150df9d5d41a094e036961a80766e0ddf4e00737afa15cae06f14e000000fd046e2ca714082c962d13819830bfcde23a57ed08a28581d032d30aeed00ebce5d8c0529341f504600001d8044288535054ee7006a7c649a27a3813028ba8ede686d2c0de520fe1cde210198f380240406ce0689c070169ca701dce01e83b0c89fa41d030e029045c138000002f4e06d864037a45337ef83a88c741638000002512e829195024a0000379dd5512230358ca2f608b1590aeea955ea701ac03f5162923800000340b142c34b302b00583b4af1338300000873d4300fd58c4fc076940940000000000d02a58f74a56c9a0873d0022c02a001df7c834715ce25356c1db584043185c430bf0d6a89629f64f9c7020c0d5b823351491e71fcc5a3f908310e5520fa0c912a86bdd092df0b288008481a9e245fc702b823460956d380313a0d8b1739c00107d8a193f01dee2e7c52c00000089a94c162b9010bc007a437b916274330000039437fc405ce38030702101fd81c0ce0c21c4d20ce0778b40c9938e701d8b165835506b6aa42719650000034381f60227cbef6c5812245be6607c055a066d915c8c1f4c0e0000001704b50703ace0540ae6410ad42bf64ad0fa5e70381be58bc898359190000008fb5f086b401ae515dd810ec8e480000ff00c500fc000077bc4,
  0xc5174e630abc7d621620000000000000054008d03810c7032ce06383700000b403bd43fcac31cc379fa1ddec0bbc0108004d5a06b2cb117922f7a1c767006c612130b00000570b5c4e07a9c0650d06219274c13d835d37688e7039cb11d9226600c74ec9e24f91baa87169731d174bf000004e381341bed4b4c28b4a39f75e07390e07007f4c0818638fc83fa88073a14992700601b3d0acdf37e00001bce039c863b321e676400006932231097340971106168105c147721bfbce036470b9435547030c0a800004c00dfe0c4c80d719c019380000036037c3885b87b350702c8b11543d7f381020962df7e79c0ff1689d077e461161bc37030fe043cc25d50a4000005605d2803fb0d3e538176041880d3a9ee760551e2d138b0081c0193808828d1ce0000000315e067dca0b159075fe169d406bba165f9610402e446f1788ccf0b4866639470000005d160a92c42414eb83881ba1000015670270c4dc8013223e0a2d000001502c000015a3096408284d9f2381ae70248e00000062078e8478f042ad81c6702b26e75fce0391c08f1441c056f0ccd51625f2bc0a216885a590d339381801bf65b5cf001890ebc028821ae5c015a2035ac4c8f0e03b1221b015a6d65b069afbe66e0470c06a485a5ab374f1b90c580880a800002a1685a466289c8f01060380362d3b00d6711a0b3807a7008c0d751c0000009041ff008340b4551a5c470054326c81a613130a7024a25a18b4d73804c6f0b85a768ae000012c459e8e02d36dfd244286907ce0111c01738094004b08d050b4b215d8e702fc11a0017d51c8987036d29c8573ea0028ceb3c8503f86e6c035aa1bc3dbef98085b3808830b7402711c080381961ddc4e015cb0c53804430800204883b2f38094308d40d411c0dd2bc60e87b8e05c435905e6d2293e8b1659c0c5a12a27032ce03140ebe03a00000f4130f81ab19823a0406c0d29162ac381c0068d0dd1e9c0790200000024e02e1c084381814f278e0404acab6c0824c2b05a3d81abc19240701d000ea1c0a63802e04000003f12a280343a261b48ee2815f702aac160640ff81c0cd7b9192ce327ec21c03307cd01169ce0048d3b50340000320e07f089aa380572c0445a4e3f6ff342d458a243325ca23e848367002ce000000030205e30944b1718064700f9b3b49c084c03f7823d2e041140d579c02a004f628ffc536aca1fd0b6a9076545a163b5a72454628a7486931c0242c49270110c8488b4e50de081c4a45a1b9624207eda57934e0109c0b90204c4439c3bb71c0cc2c0be068f8e609ce5fd16910f5796b0803b38e185ae700c45a750967e0da82701d0d47c1165502000001880e5f86fbc0a908073a005b8b298402ba49be7ce000000da03f34e8bd8e06a962f8a360838e9c0d00884ba38108107ec5a200a2bf10ab41bc60e04701c27184941be0c188c46187168c0702a4de710d393200ae040000021040c90216815a8c03a707a8702a800056851179c0bf097ee700dce0558b4212bd58d9514614801a58336f61a2dce0528c90c758be5eee4e05a162eb01076069be8f95962
]
private def packedHintDictionary : Array Nat := #[
  0x1106027f0883013f0441809f4220c04f81106027b0883013d0441809e4220c04f0110602770883013b0441809d4220c04e811060273888301398441809c8220c04e211040271088301380400809be220c04de1106026e088301368441809b0220c04d61106026a0883013484418099c220c04cc110602650883013204418098c220c04c4110602610883013004418097c220c04bc1106025d0883012e04418096c220c04b4110602590883012c04418095c220c04ac110602550883012a04418094c220c04a4110602510883012803c140940220c049e1106024e08830126844180930220c0494110602490883012404418091c220c048d1106024608830122844180910260c0486110602430883012104418090426080481110602400883011f8441808f8220c047b1106023d0883011e0441808e8220c0472110602380883011b8441808d8220c046a11060234088301198441808c8220c04621106023008830117c441808bc220c045c1106022c088301158441808a8220c0452110602280883011384418089a220c044c1106022508830111844180888220c0442110602200883010f844180874220c0438110602198883010c84418085c220c042c110602150883010a04418084c220c04241106021108830108444180840220c041e1106020d08830105844180828220c04101106020708830102844180810220c040611060201088301000441807f8220c03fa110601fb088300fc0441807d8220c03ea110601f2088300f84441807b41e0603d8110301c1878180e0c400c0682200402e110060147880300a24401804f6200802771004013a070300910381804381c0c01dc000600ed068400720380c034e1a0601a7100600cf068300678302002ca180c015c0c06009f8783004f83414027a1e0c013b0c05009d8782004e43c08026e1a0601330d06008e86030047440180236180c01150c0600870682804103c0c01f81e0600fa0c03007d0601803e43c0c01f01a0600f80c08007a0603003b4301801ca1e0600e30d030071860400364302801ae180a00d10c050067878180338300c019c180a00cc0c0200620606002e830140172160e00b30b0600588603002c044140160180a00b00d0300578601002b8340c014c160a00a50b0800520601002882c100140180a009c0b05004e06818026830080130160e00970d03004b0586002542c14012a2e0a00930c05004985828024c2c100126160600930b0400490585002342c0c0118161400890c0300440581802203c14010e160a00870c04004385820021c2c18010c161400840b08004185838020c281c01061804007f0b06003f0581801f02c0800f8160e007b0b04003d8503001e02c1800ee160a00770a05003b8582001dc2c0800ee160c00740b05003a0503001cc2c1400e6160c00720a0600390503001bc281800dc1406006e0b0600368581001b42c1400d8140a006c0b0200360582801ac281400d6160c006a0a0600350503001a4281800d0160600680a0800338581801942c1400c8160600640b05003185028018c281800c4140c00600a06002f050200178301000ba1408005d0a06002e05018016c2c1800b4140a005a0b03002d050180168281800b2160a00590a05002c8581801642c0800b2140c00580a02002c05030015c281400ae160600570a03002b850300158280c00ac160400560a02002b050300150241800a8140400540a06002984830014c281400a6160c00520a060029058100148281800a2140c00500a050028050180140280800a0120c004f0b05002785028013c280c009e140a004e0a02002705028013428200098120c004c0a05002605030012c281400961604004a0a0600240501001202c08008e140c00460a0300230485001142418008a140a00450903002285830011028180088120c00440a03002205010011024280086121000430a06002184830010c24180084160a00420a05002104828010828180082120c00410a040020850300100241400801410003f0b06001f8502800fc2414007e1406003f0a06001f0483000f0280c00781206003c0906001d8502800ec241400761406003b0903001d0503000e424180072140600390b02001c8501000e424080072140c00380906001c0482800e02c0c0070140600380903001c0483000dc2414006e120600370a06001b0483000d8280c006c140800340904001a0483000cc24140066120800330b0700190483800c824180064120a0032090400190501800c8240c006416120031080900188501800c42814006012040030090500178481800bc200c005e1404002f090200178483000b8280c005c1206002e080300170403000b4240c005a1006002d090600160481800b0240800581004002c090700158403800ac240c00561006002b090200158404800a8241c0054100e002a090600150482800a82010005412040029080200148403800a01c1c0050120c0028080600140482800a020080050101000270807001385028009c2414004e100a00270b02001385010009c2408004e1004002709080013040300094240c004a100600250902001284010009428140048120a00240805001204820009020100048120400240805001184810008c200800460e0e00200906001004830007c240c003e1006001f0805000f0382800782008003a100c001c0904000e040200070200c00380e06001c0705000d84818006c200c00360e06001b0802000d83810006c241400340e0a001a0802000d038280064240c0030100600180707000b84010005c1c0c00280e0a00130903000984018004c1c0c00260c06001307060009048100048200800240e040012090300080401800401c0c00200e0c000f070200078381000381c10001a0e04000c0602000603810002c1c0c000e0a0600070c02000182810000c1008000600000000,
  0x1506083b0a83041d0541820e42a0c1070150608370a83041b0541820d42a0c1068150608330a8304190541820c42a0c10601506082f0a8304170541820b42a0c10581506082b0a8304150541820a42a0c1050150608270a8304130541820942a0c1048150608230a8304110541820842a0c10401506081f0a83040f0541820742a0c10381506081b0a83040d0541820642a0c1030150608178a83040b8541820582a0c102a150608140a8304098541820482a0c1022150608100a8304078541820382a0c101a1506080c0a8304058541820282a0c1012150608080a8304038541820182a0c100a150608040a8304018541820082a0c1002150608000a8303ff854181ff82a0c0ffa150607fc0a8303fd854181fe82a0c0ff2150607f80a8303fb854181fd82a0c0fea150607f40a8303f9854181fc82a0c0fe2150607f00a8303f7854181fb82a0c0fda150607ec0a8303f5854181fa82a0c0fd2150607e80a8303f3854181f982a0c0fca150607e40a8303f1854181f882a0c0fc2150607e00a8303ef854181f782a0c0fba150607dc0a8303ed854181f682a0c0fb2150607d80a8303eb854181f582a0c0faa150607d40a8303e9854181f482a0c0fa2150607d00a8303e7854181f382a0c0f9a150607cc0a8303e5854181f242a0c0f90150607c70a8303e3054181f142a0c0f88150607c30a8303e1054181f042a0c0f80150607bf0a8303df054181ef62a0c0f7a150607bc0a8303dd854181ee82a0c0f73150607b90a8303dc054181edc2a0c0f6c150607b50a8303da054181ecc2a0c0f64150607b10a8303d8054181ebc2a0c0f5c150607ad0a8303d6054181eac2a0c0f54150607a70a8303d3054181e942a0c0f48150607a30a8303d1454181e882a0c0f42150607a00a8303cf854181e782a0c0f3a1506079b0a8303cd054181e642a0c0f30150607970a8303cb054181e542a0c0f26150607920a8303c8854181e422a0c0f201506078f0a8303c7054181e342a0c0f181506078a0a8303c4854181e202a0c0f0e150607860a8303c2854181e102a0c0f07150607830a8303c1054181e042a0c0f001506077f0a8303bf054181df42a0c0ef81506077b0a8303bd054181de42a0c0eee150607760a8303ba854181dd02a0c0ee6150607710a8303b8054181dbc2a0c0edc1506076d0a8303b5854181da82a0c0ed0150607660a8303b2854181d902a0c0ec6150607620a8303b0854181d802a0c0ebf1506075f0a8303ae854181d702a0c0eb61506075a0a8303ac854181d602a0c0eae150607560a8303aa854181d502a0c0ea6150607520a8303a8854181d402a0c0e9e1506074e0a8303a6854181d302a0c0e961506074a0a8303a4854181d202a0c0e8e150607460a8303a2054181d0c2a0c0e821506073f8a83039f854181cf82a0c0e7a1506073c0a83039d854181ce82a0c0e72150607380a83039b854181cd82a0c0e6a150607330a830399454181cc82a0c0e601506072f0a830397054181cb42a0c0e581506072b0a830395054181ca62a0c0e52150607280a830393054181c942a0c0e46150607208a830390054181c7c2a0c0e3c1506071d0a83038e054181c6c2a0c0e34150607190a83038b854181c542a0c0e28150607120a830388854181c382a0c0e1a1506070c0a830385854181c282a0c0e13150607090a830384054181c1c2a0c0e0c150607050a830381854181c082a0c0dfe150606fc8a83037e054181bec2a0c0df4150606f80a83037b054181bce2a0c0de6150606f00a830376850181bb42a0c0dd4150606e90a830373054181b8c2a0c0dbc150606db0a830369050181a20280c0cda1404048389830210c48181046240c081e120604078903020204418100a240c0802130603f4890301f4c48180f64220c076c120603b4088301d7c4c180eb2220c0759110403ab088301ce844180e6a220c073311060399088301ca844180e4e220c072311060390088301c5c44180e24220c070d10060384000301c2044180dfe220c06fa1106037b888301bd444180de6220c06db1106036d088301b5844180d84220c06bb1106035b888301ad044180d64220c06af11060356888301aac44180d54220c06a711060353098301a9444180d4a220c069911060341088301a0444180cfe220c067d110603378883019b044180cd4220c06671106033288830198c44180ca2260c064b110603258883018c844180c5e260c06271106031208830183044180c0c220c0602110603000883017f844180bf8220c05fa110602fc0883017d844180be8220c05f2110602f70883017a844180bd0220c05e6110602f208830178844180bc0220c05de110602ee08830176844180bb0220c05d6110602ea08830174844180ba0220c05ce110602e608830172844180b90220c05c6110602e208830170844180b80220c05bc110602dd0883016e044180b6c220c05b4110602d90883016c044180b5c220c05ac110602d50883016a044180b4c220c05a4110602d108830168044180b3c220c059c110602cd08830166044180b2c220c0594110602c908830163844180b18220c058a110602c408830161844180b08220c0582110602c00883015f844180af8220c057a110602bb0883015d044180ae4220c0570110602b70883015b044180ad4220c0568110602b308830159044180ac4220c0560110602af08830157044180ab0220c0556110602aa08830154844180aa0260c054f110402a788830153844180a98220c054a110602a408830151844180a88220c0542110602a00883014f844180a78220c053a1106029c0883014d044180a64220c0530110602970883014a844180a50220c05261106029208830148844180a40220c051c1106028d08830146044180a2c220c05141106028908830144044180a1c220c050a1106028408830141044180a04220c0500,
  0xb8306a145c1834e62e0c197717060c588b83061a4500830782e0c180f14020bff8b8305dfc54182ef82a0c176d15060bb50a8305d8454182ebc2e0c175b15060bad8a8305d2454182e7a2a0c171315060b838a8305bbc54182dc62a0c16e015060b658a8305ae454182d5a2a0c16aa15060b4d8b83057cc5c182bc22e0c158714020aa98b83054fc5c1827f62e0c13c5170609d08b8304df4541826cc2a0c1360150609ad0a8304d58541826a82a0c1350150609a70a8304d28541826902a0c1344150609a10a8304cf8541826782a0c13381506099b0a8304cc8541826602a0c132e150609960a8304ca8541826502a0c1326150609920a8304c88541826402a0c131e1506098e0a8304c68541826302a0c13161506098a0a8304c48541826202a0c130e150609860a8304c28541826102a0c1306150609820a8304c08541825fc2a0c12fc1506097d0a8304be0541825ec2a0c12f4150609790a8304bc0541825dc2e0c12ed150609760a8304ba8541825d02a0c12e6150609720a8304b88541825c02a0c12de1506096e0a8304b68541825b02a0c12d61506096a0a8304b48541825a02a0c12ce150609660a8304b28541825902a0c12c6150609620a8304b08541825802a0c12be1506095e0a8304ae8541825702a0c12b61506095a0a8304ac8541825602a0c12ae150609560a8304aa8541825502a0c12a6150609520a8304a88541825402a0c129e1506094e0a8304a68541825302a0c12961506094a0a8304a48541825202a0c128e150609460a8304a28541825102a0c1286150609420a8304a08541825002a0c127e1506093e0a83049e8541824f02a0c12761506093a0a83049c8541824e02a0c126e150609360a83049a8541824d02a0c1266150609320a8304988541824c02a0c125e1506092e0a8304968541824b02a0c12561506092a0a8304948541824a02a0c124e150609260a8304928541824902a0c1246150609220a8304908541824802a0c123e1506091e0a83048e8541824702a0c12361506091a0a83048c8541824602a0c122e150609160a83048a8541824502a0c1226150609120a8304888541824402a0c121e1506090e0a8304868541824302a0c12161506090a0a8304848541824202a0c120e150609060a8304828541824102a0c1206150609020a8304808541824002a0411ff150608ff0a83047f0541823f42a0c11f8150608fb0a83047d0541823e42a0c11f0150608f70a83047b0541823d42a0c11e8150608f30a8304790541823c42a0c11e0150608ef0a8304770541823b42a0c11d8150608eb8a8304758541823a82a0c11d2150608e80a8304738541823982a0c11ca150608e40a8304718541823882a0c11c2150608e00a83046f8541823782a0c11ba150608dc0a83046d8541823682a0c11b2150608d80a83046b8541823582a0c11aa150608d40a8304698541823482a0c11a2150608d00a8304678541823382a0c119a150608cc0a8304658541823282a0c1192150608c80a8304638541823182a0c118a150608c40a8304618541823082a0c1182150608c00a83045f8541822f82a0c117a150608bc0a83045d8541822e82a0c1172150608b80a83045b8541822d82a0c116a150608b40a8304598541822c82a0c1162150608b00a8304578541822b82a0c115a150608ac0a8304558541822a82a0c1152150608a80a8304538541822982a0c114a150608a40a8304518541822882a0c1142150608a00a83044f85418227a2a0c113c1506089d0a83044e05418226c2a0c1134150608990a83044c05418225c2a0c112c150608950a83044a05418224c2a0c1124150608910a83044805418223c2a0c111c1506088d0a83044605418222c2a0c1114150608890a83044405418221c2a0c110c150608850a83044205418220e2a0c1106150608820a8304408541822002a0c10fe1506087e0a83043e8541821f02a0c10f61506087a8a83043d0541821e42a0c10f0150608770a83043b0541821d42a0c10e8150608730a8304390541821c42a0c10e01506086f0a8304370541821b62a0c10da1506086c0a8304358541821a82a0c10d2150608680a8304338541821982a0c10ca150608648a83043205418218c2a0c10c4150608610a83043005418217c2a0c10bc1506085d0a83042e05418216e2a0c10b61506085a0a83042c8541821602a0c10ae150608568a83042b0541821542a0c10a8150608530a8304290541821442a0c10a01506084f0a8304270541821342a0c10981506084b0a8304250541821242a0c1090150608470a8304230541821142a0c1088150608430a8304210541821042a0c10801506083f0a83041f0541820f42a0c1078
]

def packedHints : Hints := fun a ↦
  let b := a.value
  let bucket := mixHintKey b 0 % 8192
  let salt := packedHintWord packedHintDisplacements 16 bucket
  if salt = 0 then none else
    let slot := mixHintKey b salt % 35800
    let code := packedHintWord packedHintSlots 19 slot
    let i := code % 2048
    if i = 0 || code / 2048 != mixHintKey b 65537 % 256 then none
    else
      let w := packedHintWord packedHintDictionary 33 i
      some (⟨w % 131072, (w / 131072) % 256⟩, w / 33554432)

end OMA.Codex470Simple


namespace OMA.Codex470Simple

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent27 : PLift (visit packedHints 45 (threeCore 27) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent28 : PLift (visit packedHints 45 (threeCore 28) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent29 : PLift (visit packedHints 45 (threeCore 29) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent30 : PLift (visit packedHints 45 (threeCore 30) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent31 : PLift (visit packedHints 45 (threeCore 31) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent32 : PLift (visit packedHints 45 (threeCore 32) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent33 : PLift (visit packedHints 45 (threeCore 33) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent34 : PLift (visit packedHints 45 (threeCore 34) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent35 : PLift (visit packedHints 45 (threeCore 35) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent36 : PLift (visit packedHints 45 (threeCore 36) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent37 : PLift (visit packedHints 45 (threeCore 37) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent38 : PLift (visit packedHints 45 (threeCore 38) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent39 : PLift (visit packedHints 45 (threeCore 39) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent40 : PLift (visit packedHints 45 (threeCore 40) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent41 : PLift (visit packedHints 45 (threeCore 41) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent42 : PLift (visit packedHints 45 (threeCore 42) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent43 : PLift (visit packedHints 45 (threeCore 43) none none = true) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def highExponent44 : PLift (visit packedHints 45 (threeCore 44) none none = true) :=
  ⟨by decide +kernel⟩

private theorem checkedHighExponent (v : ℕ) (hlo : 27 ≤ v) (hhi : v ≤ 44) :
    visit packedHints 45 (threeCore v) none none = true := by
  interval_cases v
  · exact highExponent27.down
  · exact highExponent28.down
  · exact highExponent29.down
  · exact highExponent30.down
  · exact highExponent31.down
  · exact highExponent32.down
  · exact highExponent33.down
  · exact highExponent34.down
  · exact highExponent35.down
  · exact highExponent36.down
  · exact highExponent37.down
  · exact highExponent38.down
  · exact highExponent39.down
  · exact highExponent40.down
  · exact highExponent41.down
  · exact highExponent42.down
  · exact highExponent43.down
  · exact highExponent44.down

/-- The simple-final-prime hypotheses are impossible for a cofactor divisible by `3^27`. -/
theorem noTarget_of_highExponent {b q e : ℕ} (target : Target b q e)
    (hlo : 27 ≤ b.factorization 3) : False := by
  obtain ⟨ps, remainder, he, hm⟩ := target.initial_remainder
  have valid := threeCore_valid he
  exact visit_false (hints := packedHints) (inherited := none) (targets := none)
    valid remainder target (remainder.fuel_ok valid target)
    (fun _ h ↦ by contradiction) (fun _ h ↦ by contradiction)
    (checkedHighExponent _ hlo (by omega))

open Finset ArithmeticFunction

/-- The simple-final-prime leaf for cofactors with 3-adic exponent at least 27. -/
theorem highExponent :
  ∀ b q : ℕ, 27 ≤ b.factorization 3 → 1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E := by
  intro b q hex bp hp q3 cop largest
  dsimp only
  intro size odd abundant primitive three covered missing divides positive noInterval
  obtain ⟨e, he⟩ := target_of_leaf b q bp hp q3 cop largest size odd abundant primitive three
    covered missing divides positive noInterval
  exact (noTarget_of_highExponent he hex).elim

end OMA.Codex470Simple

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1.H4 := by
  exact OMA.Codex470Simple.highExponent
