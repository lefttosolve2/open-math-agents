import OMAReductions.R_OeisA245211_conjecture_R1_H1_R2
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
For an odd square, write its prime exponents as 2m. If the valuations of m+1 are
all equal to h, every divisor-count factor is congruent to 2·2^h−1 modulo 4·2^h.
This residue squares to one. The valuation of the product plus one cannot be the
sum of the local valuations, as the fixed-point identity would require.
The weighted-product and even-input lemmas are from the project's R2.H4.R4
reduction; its descendant R2.H4.R4.H2.R1.H2.R1 proves the local valuation identity.
Source: https://oeis.org/A245211
-/

namespace OMA.R_OeisA245211_conjecture_R1_H1_R2_H1_R1
open Finset

private def T (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d * d.divisors.card

private def W (p e : ℕ) : ℕ := ∑ j ∈ Finset.range (e + 1), p ^ j * (j + 1)

private def tauMulId : ArithmeticFunction ℕ := ⟨fun n => n * n.divisors.card, by simp⟩

private lemma tauMulId_apply (n : ℕ) : tauMulId n = n * n.divisors.card := rfl

private lemma tauMulId_mult : tauMulId.IsMultiplicative := by
  refine ⟨by simp [tauMulId_apply], ?_⟩
  intro m n h
  simp only [tauMulId_apply, Nat.Coprime.card_divisors_mul h]
  ring

private lemma T_eq_conv (n : ℕ) : T n = (ArithmeticFunction.zeta * tauMulId) n := by
  rw [T, ArithmeticFunction.zeta_mul_apply]
  rfl

private theorem T_mul_coprime (m n : ℕ) (h : m.Coprime n) : T (m * n) = T m * T n := by
  rw [T_eq_conv, T_eq_conv, T_eq_conv,
    (ArithmeticFunction.isMultiplicative_zeta.mul tauMulId_mult).map_mul_of_coprime h]

private theorem T_prime_pow (p k : ℕ) (hp : p.Prime) : T (p ^ k) = W p k := by
  rw [T, W, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.divisors_prime_pow hp, Finset.card_map]
  simp

private theorem T_eq_a_add (n : ℕ) (hn : 0 < n) :
    T n = OeisA245211.a n + n * n.divisors.card := by
  unfold T OeisA245211.a
  conv_lhs => rw [← Nat.insert_self_properDivisors hn.ne']
  rw [Finset.sum_insert Nat.self_notMem_properDivisors]
  exact Nat.add_comm _ _

private theorem T_prod (s : Finset ℕ) (f : ℕ → ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (f a).Coprime (f b)) :
    T (s.prod f) = s.prod (fun a => T (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : (f a).Coprime (s.prod f) :=
      Nat.Coprime.prod_right (fun b hb => hcop a (Finset.mem_insert_self a s) b
        (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb)))
    rw [T_mul_coprime (f a) (s.prod f) hc]
    congr 1
    exact ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy) hxy)

private theorem card_prod (s : Finset ℕ) (f : ℕ → ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (f a).Coprime (f b)) :
    (s.prod f).divisors.card = s.prod (fun a => (f a).divisors.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : (f a).Coprime (s.prod f) :=
      Nat.Coprime.prod_right (fun b hb => hcop a (Finset.mem_insert_self a s) b
        (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb)))
    rw [hc.card_divisors_mul]
    congr 1
    exact ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy) hxy)

/-- The master identity: at a fixed point, `∏_{p ∣ n} W p e_p = n * (τ n + 1)`. -/
private theorem master_prod (n : ℕ) (hn : 0 < n) (hfix : OeisA245211.a n = n) :
    (∏ p ∈ n.primeFactors, W p (n.factorization p)) = n * (n.divisors.card + 1) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hcop : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, a ≠ b →
      (a ^ n.factorization a).Coprime (b ^ n.factorization b) := by
    intro a ha b hb hab
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _
  have hprod : n.primeFactors.prod (fun p => p ^ n.factorization p) = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hT : T n = ∏ p ∈ n.primeFactors, W p (n.factorization p) := by
    conv_lhs => rw [← hprod]
    rw [T_prod _ _ hcop]
    exact Finset.prod_congr rfl fun p hp =>
      T_prime_pow p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
  have hτ : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    conv_lhs => rw [← hprod]
    rw [card_prod _ _ hcop]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), Finset.card_map,
        Finset.card_range]
  rw [← hT, T_eq_a_add n hn, hfix, hτ]
  ring

private theorem W_pos (p e : ℕ) : 0 < W p e := by
  apply Finset.sum_pos'
  · intro j _; positivity
  · exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩

private theorem v2_prod_finset (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, f p ≠ 0) :
    padicValNat 2 (∏ p ∈ s, f p) = ∑ p ∈ s, padicValNat 2 (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have h2 : (∏ p ∈ s, f p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul h1 h2,
      ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]

private theorem evenpp_two_le_card_divisors {d : ℕ} (h0 : d ≠ 0) (h1 : d ≠ 1) :
    2 ≤ d.divisors.card := by
  have hone : 1 ∈ d.divisors := Nat.one_mem_divisors.mpr h0
  have hne : d.divisors.card ≠ 1 := fun hc => h1 ((Nat.divisors_card_eq_one_iff d).mp hc)
  have hpos : 0 < d.divisors.card := Finset.card_pos.mpr ⟨1, hone⟩
  omega

private theorem evenpp_a_gt_of_even (n : ℕ) (hn : 0 < n) (he : 2 ∣ n) (h4 : 4 ≤ n) :
    n < OeisA245211.a n := by
  have hdvd : n / 2 ∣ n := Nat.div_dvd_of_dvd he
  have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
  have hmem : n / 2 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hmem1 : 1 ∈ n.properDivisors := (Nat.one_mem_properDivisors_iff_one_lt).mpr (by omega)
  have hd0 : n / 2 ≠ 0 := by
    have := Nat.div_mul_cancel he; omega
  have hd1 : n / 2 ≠ 1 := by
    have := Nat.div_mul_cancel he; omega
  have hne1 : (1 : ℕ) ≠ n / 2 := by omega
  have hsub : ({1, n / 2} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => Nat.zero_le (x * x.divisors.card))
  rw [show (∑ x ∈ ({1, n / 2} : Finset ℕ), x * x.divisors.card)
      = 1 + (n / 2) * (n / 2).divisors.card by
    rw [sum_insert (by simp [hne1]), sum_singleton]
    simp] at hsum
  have h2 : 2 ≤ (n / 2).divisors.card := evenpp_two_le_card_divisors hd0 hd1
  have hle : 2 * (n / 2) ≤ (n / 2) * (n / 2).divisors.card := by
    calc 2 * (n / 2) = (n / 2) * 2 := by ring
      _ ≤ (n / 2) * (n / 2).divisors.card := Nat.mul_le_mul_left _ h2
  have hx : 2 * (n / 2) = n := by
    have := Nat.div_mul_cancel he; omega
  unfold OeisA245211.a
  omega

private def pairedSum (p n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (p^2)^i * (p + 2*i*(p+1))

private theorem paired_sum_weighted (p m : ℕ) :
    pairedSum p (m+1) = p * ∑ j ∈ Finset.range (2*m+1), p^j * (j+1) := by
  induction m with
  | zero => simp [pairedSum]
  | succ m ih =>
    have hfirst : p * p^(2*m+1) = (p^2)^(m+1) := by
      rw [mul_comm, ← pow_succ, ← pow_mul]
      congr 1
    have hsecond : p * p^(2*m+2) = (p^2)^(m+1)*p := by
      rw [show 2*m+2 = (2*m+1)+1 by omega, pow_succ, ← mul_assoc, hfirst]
    have hPair : (p^2)^(m+1)*(p + 2*(m+1)*(p+1)) =
        p * (p^(2*m+1)*(2*m+2) + p^(2*m+2)*(2*m+3)) := by
      conv_rhs => rw [mul_add]
      rw [← mul_assoc p (p^(2*m+1)), ← mul_assoc p (p^(2*m+2)), hfirst, hsecond]
      ring
    calc
      pairedSum p (m+1+1) = pairedSum p (m+1) + (p^2)^(m+1) * (p + 2*(m+1)*(p+1)) := by
        exact Finset.sum_range_succ _ _
      _ = p * ∑ j ∈ Finset.range (2*(m+1)+1), p^j * (j+1) := by
        rw [ih, hPair]
        conv_rhs =>
          rw [show 2*(m+1)+1 = ((2*m+1)+1)+1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        rw [show (2*m+1)+1+1 = 2*m+3 by omega, show (2*m+1)+1 = 2*m+2 by omega]
        ring

private theorem paired_sum_double (p n : ℕ) :
    pairedSum p (2*n) = (1 + (p^2)^n) * pairedSum p n +
      2*n*(p+1)*(p^2)^n * ∑ j ∈ Finset.range n, (p^2)^j := by
  rw [show 2*n = n+n by omega, pairedSum, Finset.sum_range_add]
  have hpart :
      (∑ j ∈ Finset.range n, (p^2)^(n+j) * (p + 2*(n+j)*(p+1))) =
        (p^2)^n * pairedSum p n + 2*n*(p+1)*(p^2)^n * ∑ j ∈ Finset.range n, (p^2)^j := by
    calc
      _ = ∑ j ∈ Finset.range n, ((p^2)^n * ((p^2)^j * (p + 2*j*(p+1))) +
          (2*n*(p+1)*(p^2)^n) * (p^2)^j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, pairedSum]
  rw [hpart]
  change pairedSum p n + ((p^2)^n * pairedSum p n + _) = _
  ring

private theorem odd_square_congr {p : ℕ} (hp : Odd p) : p^2 ≡ 1 [MOD 4] := by
  have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp hp
    omega
  rw [Nat.ModEq, pow_two, Nat.mul_mod p p 4]
  rcases hpmod with h | h <;> norm_num [h]

private theorem paired_sum_mod_two {p : ℕ} (hp : Odd p) (n : ℕ) :
    pairedSum p n ≡ p * n [MOD 2] := by
  have hp1 : p ≡ 1 [MOD 2] := by
    simpa [Nat.ModEq] using Nat.odd_iff.mp hp
  induction n with
  | zero => simp [pairedSum, Nat.ModEq]
  | succ n ih =>
    rw [pairedSum, Finset.sum_range_succ, ← pairedSum]
    conv_rhs => rw [Nat.mul_succ]
    apply ih.add
    have hpow : (p^2)^n ≡ 1 [MOD 2] := by simpa using (hp1.pow 2).pow n
    have ht : p + 2*n*(p+1) ≡ p [MOD 2] := by
      rw [show 2*n*(p+1) = 2*(n*(p+1)) by ring, Nat.ModEq]
      omega
    simpa only [one_mul] using hpow.mul ht

private theorem paired_sum_mod_pow {p : ℕ} (hp : Odd p) (k n : ℕ) :
    pairedSum p (2^k*n) ≡ p*(2^k*n) [MOD 2^(k+1)] := by
  induction k with
  | zero => simpa using paired_sum_mod_two hp n
  | succ k ih =>
    let N := 2^k*n
    have hN : 2^k ∣ p*N := by
      refine ⟨p*n, ?_⟩
      dsimp [N]
      ring
    have hdiv : 2^k ∣ pairedSum p N :=
      (ih.dvd_iff (by rw [pow_succ]; exact dvd_mul_right _ _)).mpr hN
    have hm : (2 : ℕ)^(k+2) = 4*2^k := by
      rw [pow_add]
      ring
    have hq : 1 + (p^2)^N ≡ 2 [MOD 4] := by
      simpa using (show (1 : ℕ) ≡ 1 [MOD 4] from .rfl).add
        (by simpa using (odd_square_congr hp).pow N : (p^2)^N ≡ 1 [MOD 4])
    have hmove : (1 + (p^2)^N)*pairedSum p N ≡ 2*pairedSum p N [MOD 2^(k+2)] := by
      obtain ⟨a, ha⟩ := hdiv
      rw [ha, hm]
      simpa only [mul_assoc] using (hq.mul_right' (2^k)).mul_right a
    have herr : 2*N*(p+1)*(p^2)^N * (∑ j ∈ Finset.range N, (p^2)^j) ≡
        0 [MOD 2^(k+2)] := by
      obtain ⟨u, hu⟩ := hp
      apply Nat.modEq_zero_iff_dvd.mpr
      refine ⟨n*(u+1)*(p^2)^N * (∑ j ∈ Finset.range N, (p^2)^j), ?_⟩
      rw [hm, show p+1 = 2*(u+1) by omega]
      change 2*(2^k*n)*(2*(u+1))*(p^2)^N * _ = _
      ring
    have hLift : 2*pairedSum p N ≡ 2*(p*N) [MOD 2^(k+2)] := by
      rw [show (2 : ℕ)^(k+2) = 2*2^(k+1) by rw [show k+2=k+1+1 by omega, pow_succ']]
      exact ih.mul_left' 2
    have hinput : 2^(k+1)*n = 2*N := by dsimp [N]; rw [pow_succ']; ring
    change pairedSum p (2^(k+1)*n) ≡ p*(2^(k+1)*n) [MOD 2^(k+2)]
    rw [hinput, paired_sum_double]
    simpa only [add_zero, mul_left_comm p 2 N] using (hmove.add herr).trans hLift

/-- The valuation of the even-degree weighted sum depends only on the degree. -/
private theorem weighted_even_v2 {p : ℕ} (hp : Odd p) (m : ℕ) :
    padicValNat 2 (∑ j ∈ Finset.range (2*m+1), p^j*(j+1)) =
      padicValNat 2 (m+1) := by
  let k := padicValNat 2 (m+1)
  have hk : 2^k ∣ m+1 :=
    (padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mpr le_rfl
  obtain ⟨u, hu⟩ := hk
  let W := ∑ j ∈ Finset.range (2*m+1), p^j*(j+1)
  have hW : W ≠ 0 := (W_pos p (2*m)).ne'
  have he := paired_sum_mod_pow hp k u
  rw [← hu, paired_sum_weighted] at he
  have hcop : ((2 : ℕ)^(k+1)).Coprime p :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr hp.not_two_dvd_nat).pow_left _
  have hmod : W ≡ m+1 [MOD 2^(k+1)] :=
    Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one he
  have hlow : k ≤ padicValNat 2 W :=
    (padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) hW).mp
      ((hmod.dvd_iff (by rw [pow_succ]; exact dvd_mul_right _ _)).mpr
        ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mpr le_rfl))
  have hupper : ¬ k+1 ≤ padicValNat 2 W := by
    intro ht
    have hd := (hmod.dvd_iff dvd_rfl).mp
      ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) hW).mpr ht)
    exact Nat.not_succ_le_self k
      ((padicValNat_dvd_iff_le_of_ne_one (p := 2) (by decide) (Nat.succ_ne_zero m)).mp hd)
  have hle : padicValNat 2 W ≤ k :=
    Nat.le_of_not_gt (fun h => hupper (Nat.succ_le_of_lt h))
  exact le_antisymm hle hlow

private theorem odd_part (x k : ℕ) (hx : 0 < x) (val : padicValNat 2 x=k) :
    ∃ u : ℕ, x=2^k*(2*u+1) := by
  have base : 2^k ∣ x := (padicValNat_dvd_iff_le_of_ne_one (by decide : 2≠1) hx.ne').mpr val.ge
  obtain ⟨v,hv⟩ := base
  have parity : v%2=1 := by
    by_contra! bad
    have half : 2 ∣ v := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨w,hw⟩ := half
    have mult : 2^(k+1) ∣ x := ⟨w,by rw [hv,hw,pow_succ]; ring⟩
    have impossible := (padicValNat_dvd_iff_le_of_ne_one (by decide : 2≠1) hx.ne').mp mult
    omega
  exact ⟨v/2,by rw [hv,show 2*(v/2)+1=v by omega]⟩

private theorem factor_residue {m d u : ℕ} (pos : 0<d) (factor : m+1=d*(2*u+1)) :
    2*m+1 ≡ 2*d-1 [MOD 4*d] := by
  have expanded : 2*m+2=u*(4*d)+2*d := by nlinarith only [factor]
  have eq : 2*m+1=(2*d-1)+u*(4*d) := by omega
  simp [Nat.ModEq,eq]

private theorem square_residue (d : ℕ) (hd : 0<d) :
    (2*d-1)^2 ≡ 1 [MOD 4*d] := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have cut : 2*(c+1)-1=2*c+1 := by omega
  have eq : (2*(c+1)-1)^2=1+c*(4*(c+1)) := by rw [cut];ring
  simp [Nat.ModEq,eq]

private theorem power_residues {a M : ℕ} (square : a^2 ≡ 1 [MOD M]) (k : ℕ) :
    a^k ≡ 1 [MOD M] ∨ a^k ≡ a [MOD M] := by
  induction k with
  | zero => left; rw [pow_zero]
  | succ k ih =>
    rw [pow_succ]
    rcases ih with one | other
    · right
      simpa only [one_mul] using one.mul (Nat.ModEq.refl a)
    · left
      exact (other.mul (Nat.ModEq.refl a)).trans (by simpa only [pow_two] using square)

private theorem product_residue {ι : Type*} (s : Finset ι) (m : ι → ℕ) (a M : ℕ)
    (factors : ∀ p ∈ s, 2*m p+1 ≡ a [MOD M]) :
    (∏ p ∈ s, (2*m p+1)) ≡ a^s.card [MOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp,Finset.card_insert_of_notMem hp,pow_succ']
    exact (factors p (by simp)).mul (ih (fun q hq => factors q (by simp [hq])))

theorem uniform_twos_impossible {ι : Type*} (s : Finset ι) (m : ι → ℕ) (h : ℕ)
    (uniform : ∀ p ∈ s, padicValNat 2 (m p+1)=h) :
    padicValNat 2 ((∏ p ∈ s, (2*m p+1))+1) ≠ s.card*h := by
  classical
  intro matching
  let d := 2^h
  have hd : 0<d := Nat.pow_pos (by decide : 0<2)
  let T := ∏ p ∈ s, (2*m p+1)
  change padicValNat 2 (T+1)=s.card*h at matching
  have congr : T ≡ (2*d-1)^s.card [MOD 4*d] := by
    apply product_residue
    intro p hp
    obtain ⟨u,hu⟩ := odd_part (m p+1) h (Nat.succ_pos _) (uniform p hp)
    exact factor_residue hd hu
  have tau_odd : T%2=1 := by
    have c := product_residue s m 1 2 (by intro p hp; change (2*m p+1)%2=1%2; omega)
    simpa [T,Nat.ModEq] using c
  have nonzero : T+1≠0 := Nat.succ_ne_zero _
  have positive : 1 ≤ padicValNat 2 (T+1) := by
    apply (padicValNat_dvd_iff_le_of_ne_one (by decide : 2≠1) nonzero).mp
    rw [pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have product_pos : 0 < s.card*h := by omega
  have hpos : 0 < h := by
    cases h with
    | zero => simp at product_pos
    | succ _ => omega
  have cardpos : 0 < s.card := by
    by_contra! z
    rw [show s.card=0 by omega,zero_mul] at product_pos
    omega
  have square := square_residue d hd
  by_cases single : s.card=1
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp single
    have same := uniform p (by simp [hp])
    have tau : T+1=2*(m p+1) := by simp [T,hp]; omega
    rw [tau,padicValNat.mul (by decide) (Nat.succ_ne_zero _),single,one_mul,same] at matching
    norm_num at matching
  by_cases pair : s.card=2
  · rw [pair] at congr matching
    have c := congr.trans square
    have cm : T ≡ 1 [MOD 4] := c.of_dvd (dvd_mul_right 4 d)
    have c2 := cm.add (Nat.ModEq.refl 1)
    have div4 : 4 ∣ T+1 := by
      change 2^2 ∣ T+1
      apply (padicValNat_dvd_iff_le_of_ne_one (by decide : 2≠1) nonzero).mpr
      omega
    have bad := c2.symm.trans (Nat.modEq_zero_iff_dvd.mpr div4)
    exact (by decide : ¬2 ≡ 0 [MOD 4]) bad
  have count : 3 ≤ s.card := by omega
  have total : h+2 ≤ s.card*h := by nlinarith [Nat.mul_le_mul_right h count]
  have mult : 2^(h+2) ∣ T+1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : 2≠1) nonzero).mpr (matching.symm ▸ total)
  have modzero : T+1 ≡ 0 [MOD 4*d] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    simpa [d,pow_add,Nat.mul_comm] using mult
  have rule {b : ℕ} (bound : T ≡ b [MOD 4*d]) (between : b+1 < 4*d) : False := by
    have bad := (bound.add (Nat.ModEq.refl 1)).symm.trans modzero
    have le := Nat.le_of_dvd (Nat.succ_pos b) (Nat.modEq_zero_iff_dvd.mp bad)
    omega
  rcases power_residues square s.card with one | other
  · exact rule (congr.trans one) (by omega)
  · exact rule (congr.trans other) (by omega)

private theorem even_not_fixed (n : ℕ) (pos : 0<n) (even : 2 ∣ n) : OeisA245211.a n ≠ n := by
  by_cases large : 4 ≤ n
  · exact (evenpp_a_gt_of_even n pos even large).ne'
  · have small : n=2 := by omega
    subst n
    rw [OeisA245211.a_2]
    decide

/-- No fixed point has only even exponents with one common 2-adic valuation of e/2+1. -/
theorem exclude_uniform_even (n : ℕ) (pos : 0<n) (h : ℕ)
    (can : ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p)
    (same : ∀ p ∈ n.primeFactors, padicValNat 2 (n.factorization p/2+1)=h) :
    OeisA245211.a n ≠ n := by
  by_cases even : 2 ∣ n
  · exact even_not_fixed n pos even
  intro fixed
  let m (p : ℕ) := n.factorization p/2
  have shape (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p=2*m p := by
    dsimp [m]
    have := can p hp
    omega
  have prime_odd (p : ℕ) (hp : p ∈ n.primeFactors) : Odd p := by
    apply (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
    intro eq
    exact even (eq ▸ Nat.dvd_of_mem_primeFactors hp)
  have local_value (p : ℕ) (hp : p ∈ n.primeFactors) :
      padicValNat 2 (W p (n.factorization p))=h := by
    rw [shape p hp]
    exact (weighted_even_v2 (prime_odd p hp) (m p)).trans (same p hp)
  have count : n.divisors.card = ∏ p ∈ n.primeFactors, (2*m p+1) :=
    (Nat.card_divisors pos.ne').trans (Finset.prod_congr rfl (fun p hp => by rw [shape p hp]))
  have moment := congrArg (padicValNat 2) (master_prod n pos fixed)
  rw [v2_prod_finset _ _ (fun p hp => (W_pos p _).ne'),padicValNat.mul pos.ne' (Nat.succ_ne_zero _),
      padicValNat.eq_zero_of_not_dvd even,zero_add] at moment
  have valuation : padicValNat 2 ((∏ p ∈ n.primeFactors, (2*m p+1))+1)=n.primeFactors.card*h := by
    rw [←count,←moment]
    calc
      _ = ∑ _p ∈ n.primeFactors, h := Finset.sum_congr rfl local_value
      _ = _ := by simp
  exact uniform_twos_impossible n.primeFactors m h same valuation

/-- This includes every positive even power of every squarefree positive integer. -/
theorem squarefree_even_power (b k : ℕ) (pos : 0<b) (free : Squarefree b) :
    OeisA245211.a (b^(2*k)) ≠ b^(2*k) := by
  have shape (p : ℕ) (hp : p∈(b^(2*k)).primeFactors) : (b^(2*k)).factorization p=2*k := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have divides := prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.factorization_pow,Finsupp.smul_apply,Nat.factorization_eq_one_of_squarefree free prime divides]
    simp
  apply exclude_uniform_even (b^(2*k)) (Nat.pow_pos pos) (padicValNat 2 (k+1))
  · intro p hp
    rw [shape p hp]
    exact dvd_mul_right 2 k
  · intro p hp
    rw [shape p hp,show 2*k/2=k by omega]

/-- Every positive fourth power is excluded, even if its base has repeated prime factors. -/
theorem no_fourth_power (b : ℕ) (pos : 0<b) : OeisA245211.a (b^4) ≠ b^4 := by
  have shape (p : ℕ) : (b^4).factorization p=4*b.factorization p := by
    simp [Nat.factorization_pow,Finsupp.smul_apply]
  apply exclude_uniform_even (b^4) (Nat.pow_pos pos) 0
  · intro p _
    rw [shape]
    omega
  · intro p _
    rw [shape]
    apply padicValNat.eq_zero_of_not_dvd
    omega

/-- Any square fixed point would require two prime exponents with different local valuations. -/
theorem distinct_local_valuations {n : ℕ} (pos : 0<n) (fixed : OeisA245211.a n=n)
    (all : ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) :
    ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors,
      padicValNat 2 (n.factorization p/2+1) ≠ padicValNat 2 (n.factorization q/2+1) := by
  classical
  by_contra! constant
  by_cases empty : n.primeFactors=∅
  · exact exclude_uniform_even n pos 0 all (by intro p hp; simp [empty] at hp) fixed
  · obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    exact exclude_uniform_even n pos _ all (fun q hq => constant q hq p hp) fixed

def H1 : Prop := ∀ n : ℕ, 0 < n →
  (∃ h : ℕ, ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p ∧ padicValNat 2 (n.factorization p/2+1)=h) →
  OeisA245211.a n ≠ n

theorem H1_holds : H1 := by
  intro n pos uniform
  obtain ⟨h,parts⟩ := uniform
  exact exclude_uniform_even n pos h (fun p hp => (parts p hp).1) (fun p hp => (parts p hp).2)

/-- The remaining cases are odd powerful numbers that pass the earlier exponent sieve
and have either an odd exponent or different local valuations. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (∀ q : ℕ, q.Prime → q ∣ n → q^2 ∣ n) →
  (∀ r ℓ : ℕ, r.Prime → r ∣ n → ℓ.Prime → 2 < ℓ →
      (¬ ℓ*(ℓ-1) ∣ n.factorization r+1) ∧
      (ℓ ∣ n.factorization r+1 → (r : ZMod ℓ)^(n.factorization r+1) ≠ 1)) →
  (¬∃ h : ℕ, ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p ∧ padicValNat 2 (n.factorization p/2+1)=h) →
  OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H1_R2.H1 := by
  intro hu hr n pos powerful sieve
  by_cases even : 2 ∣ n
  · exact even_not_fixed n pos even
  have odd : Odd n := Nat.odd_iff.mpr (by rw [Nat.dvd_iff_mod_eq_zero] at even; omega)
  by_cases unif : ∃ h : ℕ, ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p ∧
      padicValNat 2 (n.factorization p/2+1)=h
  · exact hu n pos unif
  · exact hr n pos odd powerful sieve unif

end OMA.R_OeisA245211_conjecture_R1_H1_R2_H1_R1
