import OMAReductions.R_Erdos699_erdos_699_R1
import Mathlib

-- Credit: @billylubanski

/-!
# Rigidity of large prime powers in a shifted interval

If the common prime does not exist and a power P divides n-r, its residue
u = j mod P must satisfy u ≤ r (provided P > i and its base is at least i).
A single P with P² > (i-1)n gives a reduced fraction e/d = (j-u)/(n-r)
with d²(i-1) < n. For every other offset s, a prime power Q > d max(r,s)
forces exactly the same fraction, hence d divides n-s. The remaining eligible large
prime powers must therefore occur in a single residue class of offsets.
-/

namespace OMA.R_Erdos699_erdos_699_R1_H2_R4

/-- The interval without a large prime power. -/
def H1 : Prop :=
  ∀ n i j : ℕ, 3 ≤ i → i < j → 2*j ≤ n → n ≤ j^2 → 3*i < 2*j →
    (∀ r p a : ℕ, r < i → p.Prime → i ≤ p → i < p^a → p^a ∣ n-r →
      (p^a)^2 ≤ (i-1)*n) →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- The short-denominator case only needs intervals whose off-class
prime powers obey the indicated linear bound. -/
def H2 : Prop :=
  ∀ n i r u d e : ℕ, 3 ≤ i → r < i → u ≤ r → 0 < e → 2*e ≤ d →
    d.Coprime e → d ∣ n-r → d^2 * (i-1) < n →
    (∀ s q b : ℕ, s < i → ¬ d ∣ n-s → q.Prime → i ≤ q → i < q^b →
      q^b ∣ n-s → q^b ≤ d * max r s) →
    let j := (n-r)/d*e+u
    i < j → 2*j ≤ n → n ≤ j^2 → 3*i < 2*j →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

lemma rigidity {n j r s u v d e Q : ℕ}
    (hu : u ≤ r) (hv : v ≤ s) (hr : r ≤ n) (hs : s ≤ n)
    (huj : u ≤ j) (hvj : v ≤ j) (he : e ≤ d) (hcop : d.Coprime e)
    (hline : d * (j-u) = e * (n-r))
    (hN : Q ∣ n-s) (hJ : Q ∣ j-v)
    (hQ : d * max r s < Q) : d ∣ n-s := by
  let A := (d-e)*u + e*(s-v)
  let B := (d-e)*v + e*(r-u)
  have bound (x y : ℕ) (hx : x ≤ max r s) (hy : y ≤ max r s) :
      (d-e)*x + e*y < Q := by
    calc
      _ ≤ (d-e)*max r s + e*max r s :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)
      _ = d * max r s := by rw [← add_mul, Nat.sub_add_cancel he]
      _ < Q := hQ
  have ha : A < Q := bound u (s-v) (hu.trans (le_max_left _ _))
    ((Nat.sub_le _ _).trans (le_max_right _ _))
  have hb : B < Q := bound v (r-u) (hv.trans (le_max_right _ _))
    ((Nat.sub_le _ _).trans (le_max_left _ _))
  have eq : A + e*(n-s) = B + d*(j-v) := by
    dsimp [A, B]
    zify [hu, hv, hr, hs, huj, hvj, he] at hline ⊢
    linarith
  have hm : A ≡ B [MOD Q] := by
    have hn : e*(n-s) ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hN _)
    have hj : d*(j-v) ≡ 0 [MOD Q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hJ _)
    have hzero : e*(n-s) ≡ d*(j-v) [MOD Q] := hn.trans hj.symm
    exact Nat.ModEq.add_right_cancel hzero (by rw [eq])
  rw [hm.eq_of_lt_of_lt ha hb] at eq
  apply hcop.dvd_of_dvd_mul_left
  rw [Nat.add_left_cancel eq]
  exact dvd_mul_right _ _

lemma denominator {k t P n r i : ℕ} (ht : 0 < t) (hkt : 2*t ≤ k)
    (hn : n = k*P + r) (hbig : (i-1)*n < P^2) :
    ∃ d e g : ℕ, 0 < e ∧ 2*e ≤ d ∧ d.Coprime e ∧ d^2 * (i-1) < n ∧
      k = d*g ∧ t = e*g := by
  let g := k.gcd t
  let d := k/g
  let e := t/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t (by omega)
  have hk : d*g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he : e*g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have ed : 2*e ≤ d := Nat.le_of_mul_le_mul_right (by rw [mul_assoc, he, hk]; exact hkt) hg
  have ep : 0 < e := by
    by_contra! hz
    have : e = 0 := by omega
    rw [this, zero_mul] at he
    omega
  refine ⟨d,e,g,ep,ed,Nat.coprime_div_gcd_div_gcd hg,?_,hk.symm,he.symm⟩
  have dk : d ≤ k := by
    calc
      d = d*1 := (mul_one _).symm
      _ ≤ d*g := Nat.mul_le_mul_left _ hg
      _ = k := hk
  have dn : d*P ≤ n := (Nat.mul_le_mul_right _ dk).trans (by omega)
  have dp : 0 < d := by omega
  have aux : d * (i-1) < P := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le P)
    calc
      d * (i-1) * P = (i-1)*(d*P) := by ring
      _ ≤ (i-1)*n := Nat.mul_le_mul_left _ dn
      _ < P*P := by rwa [← pow_two]
  calc
    d^2 * (i-1) = d*(d*(i-1)) := by ring
    _ < d*P := Nat.mul_lt_mul_of_pos_left aux dp
    _ ≤ n := dn

-- The carry conversion follows @rickmanelius, Erdos699.erdos_699.R1.H2.R1.
lemma carry_of_dvd {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) (hd : p ∣ n.choose k) :
    ∃ a, 0 < a ∧ n % p ^ a < k % p ^ a := by
  have hpos : 0 < (n.choose k).factorization p :=
    hp.factorization_pos_of_dvd (Nat.choose_pos hkn).ne' hd
  rw [Nat.factorization_choose hp hkn (Nat.lt_succ_self _)] at hpos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_Ico] at ha
  obtain ⟨⟨ha1, -⟩, hcarry⟩ := ha
  refine ⟨a, ha1, ?_⟩
  have hq : 0 < p ^ a := pow_pos hp.pos a
  have h1 := Nat.mod_lt k hq
  have h2 := Nat.mod_lt (n - k) hq
  have hsum : n % p ^ a = (k % p ^ a + (n - k) % p ^ a) % p ^ a := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hkn]
  have hsub : (k % p ^ a + (n - k) % p ^ a) % p ^ a = k % p ^ a + (n - k) % p ^ a - p ^ a := by
    rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt (by omega)]
  omega
theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1.H2 := by
  intro small aligned n i j hi hij hj hn hf
  by_contra no
  have none : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
    rintro ⟨p,hp,hpi,hg⟩
    obtain ⟨a,ha,ha'⟩ := carry_of_dvd hp (by omega : i ≤ n) (hg.trans (Nat.gcd_dvd_left _ _))
    obtain ⟨b,hb,hb'⟩ := carry_of_dvd hp (by omega : j ≤ n) (hg.trans (Nat.gcd_dvd_right _ _))
    exact no ⟨p,a,b,hp,hpi,ha,hb,ha',hb'⟩
  have smallResidue (r p a : ℕ) (hr : r < i) (hp : p.Prime) (hpi : i ≤ p)
      (hP : i < p^a) (hd : p^a ∣ n-r) : j % p^a ≤ r := by
    have ha : 0 < a := by
      by_contra! h
      rw [show a = 0 by omega, pow_zero] at hP
      omega
    have hm : n % p^a = r :=
      (show n % p^a = r % p^a from
        ((Nat.modEq_iff_dvd' (show r ≤ n by omega)).mpr hd).symm).trans
          (Nat.mod_eq_of_lt (by omega))
    by_contra! h
    exact no ⟨p, a, a, hp, hpi, ha, ha, by rwa [hm, Nat.mod_eq_of_lt hP], by rwa [hm]⟩
  by_cases allSmall : ∀ r p a : ℕ, r < i → p.Prime → i ≤ p → i < p^a → p^a ∣ n-r →
      (p^a)^2 ≤ (i-1)*n
  · exact none (small n i j hi hij (by omega) hn hf allSmall)
  push Not at allSmall
  obtain ⟨r,p,a,hr,hp,hpi,hP,hdiv,hbig⟩ := allSmall
  let P := p^a
  let u := j % P
  let t := j / P
  let k := (n-r)/P
  have hu : u ≤ r := smallResidue r p a hr hp hpi hP hdiv
  have hrow : n = k*P+r := by
    have h : k*P = n-r := Nat.div_mul_cancel hdiv
    omega
  have hcol : j = t*P+u := (Nat.div_add_mod' j P).symm
  have ht : 0 < t := by
    by_contra! ht
    rw [show t = 0 from Nat.eq_zero_of_le_zero ht, zero_mul] at hcol
    omega
  have hkt : 2*t ≤ k := by
    by_contra! h
    have lower := Nat.mul_le_mul_right P (show k+1 ≤ 2*t by omega)
    rw [add_mul, one_mul, mul_assoc] at lower
    have hP' : i < P := hP
    omega
  obtain ⟨d,e,g,he,hed,hcop,hshort,hkg,htg⟩ := denominator ht hkt hrow hbig
  have hg : 0 < d := by omega
  have hr' : n-r = d*(g*P) := by
    rw [← mul_assoc, ← hkg]
    omega
  have hu' : j-u = e*(g*P) := by
    rw [← mul_assoc, ← htg]
    omega
  have hline : d*(j-u) = e*(n-r) := by rw [hu', hr']; ring
  have off : ∀ s q b : ℕ, s < i → ¬ d ∣ n-s → q.Prime → i ≤ q → i < q^b →
      q^b ∣ n-s → q^b ≤ d * max r s := by
    intro s q b hs hds hq hiq hQ hqs
    have hv := smallResidue s q b hs hq hiq hQ hqs
    by_contra! large
    have hdj : q^b ∣ j - j % q^b :=
      (Nat.modEq_iff_dvd' (Nat.mod_le j _)).mp (Nat.mod_modEq _ _)
    exact hds (rigidity hu hv (by omega) (by omega) (by omega) (by omega) (by omega)
      hcop hline hqs hdj large)
  have hvalue : (n-r)/d*e+u = j := by
    rw [hr', Nat.mul_div_cancel_left _ hg, mul_comm (g*P) e, ← hu']
    omega
  have answer := aligned n i r u d e hi hr hu he hed hcop ⟨_,hr'⟩ hshort off
  dsimp only at answer
  rw [hvalue] at answer
  exact none (answer hij (by omega) hn hf)

end OMA.R_Erdos699_erdos_699_R1_H2_R4
