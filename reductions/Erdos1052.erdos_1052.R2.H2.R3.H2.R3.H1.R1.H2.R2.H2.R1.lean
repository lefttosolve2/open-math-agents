import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R2

/-!
A bounded terminal simple prime in the fixed-core unitary perfect equation.

Distinct simple prime shifts cannot supply the same simple prime. Select
one simple recipient for each shift that has one, and sum the reciprocal
contraction. Terminal shifts have odd part dividing the fixed core, which
bounds their reciprocal tail by a geometric sum.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R2_H2_R1

open Finset
open scoped BigOperators

private theorem simple_odd {b p : ℕ} (hb : 2 ∣ b)
    (hp : p.Prime) (hsep : ¬ p ∣ b) : Odd p :=
  hp.odd_of_ne_two (fun h => hsep (h ▸ hb))

private theorem squarefree_product {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun q hq r hr hne => ?_)
    (fun q hq => (hS q hq).squarefree)
  change IsRelPrime q r
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hS q hq) (hS r hr)).mpr hne

/-- A simple prime can receive a factor from at most one simple-prime shift. -/
private theorem unique_donor {a c u q p r : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2^a*c)
    (bal : u*(∏ t ∈ S, (1+t)) = (2*(2^a*c))*(∏ t ∈ S, t))
    (hq : q ∈ S) (hp : p ∈ S) (hr : r ∈ S)
    (hqp : q ∣ p+1) (hqr : q ∣ r+1) : p = r := by
  by_contra hne
  have hsub : ({p,r} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hp
    · exact hr
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1+t) hsub
  rw [Finset.prod_pair hne] at hprod
  have hd : q^2 ∣ u*(∏ t ∈ S, (1+t)) := by
    rw [pow_two]
    have hdiv : q*q ∣ (1+p)*(1+r) := by simpa only [Nat.add_comm] using Nat.mul_dvd_mul hqp hqr
    exact dvd_mul_of_dvd_right (hdiv.trans hprod) _
  rw [bal] at hd
  have hprime := (hS q hq).1
  have hq2 : q ≠ 2 := fun h => (hS q hq).2
    (h ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hc : Nat.Coprime q (2*(2^a*c)) := by
    apply hprime.coprime_iff_not_dvd.mpr
    intro h
    rcases hprime.dvd_mul.mp h with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h)
    · exact (hS q hq).2 h
  have hsq := squarefree_product (fun t ht => (hS t ht).1)
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq q hprime)
    (by simpa only [pow_two] using (hc.pow_left 2).dvd_of_dvd_mul_left hd)

/-- The odd part of a terminal shift divides the fixed odd core. -/
private theorem terminal_core {a c u p : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime)
    (bal : u*(∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S, q))
    (hp : p ∈ S) (hterm : ∀ q ∈ S, ¬ q ∣ p+1) :
    0 < ordCompl[2] (p+1) ∧ ordCompl[2] (p+1) ∣ c := by
  let d := ordCompl[2] (p+1)
  have hd : 0 < d := Nat.ordCompl_pos 2 (by omega)
  have hsplit : 2 ^ (p+1).factorization 2 * d = p+1 := by
    rw [mul_comm]
    exact Nat.div_mul_cancel (Nat.ordProj_dvd _ _)
  have hdShift : d ∣ p+1 := ⟨_, by rw [← hsplit, mul_comm]⟩
  have hprod : d ∣ (2*(2^a*c))*(∏ q ∈ S, q) := by
    rw [← bal]
    have hpdiv : p+1 ∣ ∏ q ∈ S, (1+q) := by
      simpa only [Nat.add_comm p 1] using dvd_prod_of_mem (fun q => 1+q) hp
    exact (hdShift.trans hpdiv).mul_left _
  have hcS : d.Coprime (∏ q ∈ S, q) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    exact ((hS q hq).coprime_iff_not_dvd.mpr
      (fun h => hterm q hq (h.trans hdShift))).symm
  have hcp : d.Coprime (2^(a+1)) := by
    exact (Nat.coprime_ordCompl Nat.prime_two (by omega : p+1 ≠ 0)).symm.pow_right _
  have hdc : d ∣ 2^(a+1)*c := by
    simpa only [pow_succ', mul_assoc] using hcS.dvd_of_dvd_mul_right hprod
  exact ⟨hd,hcp.dvd_of_dvd_mul_left hdc⟩

/-- With unique supply, the total reciprocal weight is at most three times
the reciprocal weight of the terminal simple primes. -/
theorem terminal_weight {a c u : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : u*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)) :
    ∑ p ∈ S, (1 : ℝ)/(p+1) ≤
      3 * ∑ p ∈ S.filter (fun p => ∀ q ∈ S, ¬ q ∣ p+1), (1 : ℝ)/(p+1) := by
  classical
  let terminal := S.filter (fun p => ∀ q ∈ S, ¬ q ∣ p+1)
  let internal := S.filter (fun p => ∃ q ∈ S, q ∣ p+1)
  let w (p : ℕ) : ℝ := 1/(p+1:ℝ)
  have two : 2 ∣ 2^a*c := (dvd_pow_self 2 ha.ne').mul_right _
  have exists_child : ∀ p : internal, ∃ q ∈ S, q ∣ p.val+1 :=
    fun p => (mem_filter.mp p.property).2
  choose child hchild hdvd using exists_child
  have child_inj : Function.Injective child := by
    intro p r eq
    apply Subtype.ext
    exact unique_donor ha hS bal (hchild p)
      (mem_filter.mp p.property).1 (mem_filter.mp r.property).1 (hdvd p) (eq ▸ hdvd r)
  have contract (p : internal) : w p.val ≤ (2/3:ℝ)*w (child p) := by
    have hq0 : child p ≠ 2 := fun e => (hS (child p) (hchild p)).2 (e ▸ two)
    have hq : 3 ≤ child p := by have hh := (hS (child p) (hchild p)).1.two_le; omega
    have hpodd := simple_odd two (hS _ (mem_filter.mp p.property).1).1
      (hS _ (mem_filter.mp p.property).1).2
    have hqo := simple_odd two (hS _ (hchild p)).1 (hS _ (hchild p)).2
    obtain ⟨t, ht⟩ := hdvd p
    have h2t : 2 ≤ t := by
      have ht0 : t ≠ 0 := by rintro rfl; simp at ht
      by_contra! hh
      have ht1 : t = 1 := by omega
      obtain ⟨m, hm⟩ := hpodd
      obtain ⟨l, hl⟩ := hqo
      simp [ht1,hm,hl] at ht
      omega
    have lower : 2*child p ≤ p.val+1 := calc
      _ = child p*2 := Nat.mul_comm _ _
      _ ≤ child p*t := Nat.mul_le_mul_left _ h2t
      _ = _ := ht.symm
    have lower' : (2:ℝ)*(child p : ℝ) ≤ (p.val : ℝ)+1 := by exact_mod_cast lower
    have hq' : (3:ℝ) ≤ (child p : ℝ) := by exact_mod_cast hq
    have step : (1:ℝ)/(2*(child p : ℝ)) ≤ (2/3)/((child p : ℝ)+1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [hq']
    calc
      w p.val ≤ (1:ℝ)/(2*(child p : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) lower'
      _ ≤ (2/3)*w (child p) := by
        simpa only [w, div_eq_mul_inv, one_mul] using step
  have hsum : (∑ p ∈ internal, w p) ≤ (2/3:ℝ) * ∑ p ∈ S, w p := by
    rw [← Finset.sum_attach internal]
    calc
      _ ≤ ∑ p ∈ internal.attach, (2/3:ℝ)*w (child p) := sum_le_sum fun p _ => contract p
      _ = (2/3:ℝ) * ∑ q ∈ internal.attach.image child, w q := by
        rw [Finset.mul_sum, Finset.sum_image (fun a _ b _ h => child_inj h)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (by
          intro q hq
          obtain ⟨p, _, rfl⟩ := mem_image.mp hq
          exact hchild p) (fun q _ _ => by dsimp [w]; positivity)) (by norm_num)
  have hpartition : (∑ p ∈ internal, w p) + (∑ p ∈ terminal, w p) = ∑ p ∈ S, w p := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := S) (p := fun p => ∃ q ∈ S, q ∣ p+1)]
    simp [internal, terminal, not_exists, not_and]
  change (∑ p ∈ S, w p) ≤ 3 * ∑ p ∈ terminal, w p
  linarith only [hpartition,hsum]

/-- If all terminal shifts have two-adic order greater than E, their total
reciprocal weight is at most c / 2^E. -/
private theorem terminal_tail {c E : ℕ} {T : Finset ℕ} (hc : 0 < c)
    (hD : ∀ p ∈ T, ordCompl[2] (p+1) ∣ c)
    (hlarge : ∀ p ∈ T, E < (p+1).factorization 2) :
    ∑ p ∈ T, (1:ℝ)/(p+1) ≤ (c:ℝ)/2^E := by
  classical
  let key (p : ℕ) : ℕ × ℕ :=
    (ordCompl[2] (p+1), (p+1).factorization 2 - (E+1))
  let J := T.image key
  let I := J.image Prod.snd
  let g (j : ℕ) : ℝ := (1/(2:ℝ)^E) / 2 / (2:ℝ)^j
  have eqn (p : ℕ) : ordCompl[2] (p+1) * 2^(p+1).factorization 2 = p+1 :=
    Nat.div_mul_cancel (Nat.ordProj_dvd _ _)
  have inj : Set.InjOn key T := by
    intro p hp q hq he
    have first := congrArg Prod.fst he
    have second := congrArg Prod.snd he
    change ordCompl[2] (p+1) = ordCompl[2] (q+1) at first
    change (p+1).factorization 2 - (E+1) = (q+1).factorization 2 - (E+1) at second
    have hexp : (p+1).factorization 2 = (q+1).factorization 2 := by
      have hpe := hlarge p hp
      have hqe := hlarge q hq
      omega
    have hsame := eqn p
    rw [first,hexp,eqn q] at hsame
    omega
  have small_weight (p : ℕ) (hp : p ∈ T) : (1:ℝ)/(p+1) ≤ g (key p).2 := by
    have hpow : (2:ℕ)^(p+1).factorization 2 ≤ p+1 :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    have hpow' : (2:ℝ)^(p+1).factorization 2 ≤ (p:ℝ)+1 := by exact_mod_cast hpow
    have e : (2:ℝ)^(p+1).factorization 2 = (2:ℝ)^E * 2 * (2:ℝ)^((key p).2) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      have h := hlarge p hp
      change (p+1).factorization 2 = E+1+((p+1).factorization 2-(E+1))
      omega
    calc
      _ ≤ 1/((2:ℝ)^(p+1).factorization 2) :=
        one_div_le_one_div_of_le (by positivity) hpow'
      _ = g (key p).2 := by rw [e]; unfold g; ring
  have hsub : J ⊆ Icc 1 c ×ˢ I := by
    intro pair hpJ
    have hi : pair ∈ T.image key := hpJ
    obtain ⟨p,hpT,heq⟩ := mem_image.mp hi
    have hI : pair.2 ∈ I := mem_image.mpr ⟨pair,hpJ,rfl⟩
    refine mem_product.mpr ⟨?_,hI⟩
    rw [← heq]
    exact mem_Icc.mpr ⟨Nat.ordCompl_pos 2 (by omega), Nat.le_of_dvd hc (hD p hpT)⟩
  have geometric : HasSum g (1/(2:ℝ)^E) := hasSum_geometric_two' _
  have hsum : ∑ j ∈ I, g j ≤ 1/(2:ℝ)^E := by
    rw [← geometric.tsum_eq]
    exact geometric.summable.sum_le_tsum _ (fun j _ => by unfold g; positivity)
  calc
    _ ≤ ∑ p ∈ T, g (key p).2 := sum_le_sum small_weight
    _ = ∑ pair ∈ J, g pair.2 := by
      exact (Finset.sum_image (f := fun pair : ℕ × ℕ => g pair.2) inj).symm
    _ ≤ ∑ pair ∈ Icc 1 c ×ˢ I, g pair.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold g; positivity)
    _ = (c:ℝ)*∑ j ∈ I, g j := by rw [sum_product]; simp [nsmul_eq_mul]
    _ ≤ (c:ℝ)*(1/(2:ℝ)^E) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

-- The numerator split follows the earlier fixed-core valuation proof.
private theorem split_numerator {a c : ℕ} (ha : a ≠ 0) (hc : Odd c) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) =
      (1+2^a)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hc0 : c ≠ 0 := by
    obtain ⟨d, hd⟩ := hc
    omega
  have hcn : ¬ 2 ∣ c := by
    rintro ⟨d, hd⟩
    obtain ⟨e, he⟩ := hc
    omega
  have hnot : 2 ∉ c.primeFactors := fun h => hcn (Nat.dvd_of_mem_primeFactors h)
  have hpow : 2^a ≠ 0 := by positivity
  have h2 : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hcn, add_zero]
  have hpval {p : ℕ} (hp : p ∈ c.primeFactors) :
      (2^a*c).factorization p = c.factorization p := by
    have hne : p ≠ 2 := fun h => hnot (h ▸ hp)
    have hd : ¬ p ∣ 2^a := by
      intro h
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact hne ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp (hp'.dvd_of_dvd_pow h))
    rw [Nat.factorization_mul hpow hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd, zero_add]
  rw [Nat.primeFactors_mul hpow hc0, Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hnot, h2]
  congr 1
  exact Finset.prod_congr rfl (fun p hp => by rw [hpval hp])

private theorem ratio_le_one (p : ℕ) : (p : ℝ)/(p+1) ≤ 1 :=
  (div_le_one (by positivity)).mpr (by linarith)

private theorem reciprocalProduct_le_one (S : Finset ℕ) :
    (∏ p ∈ S, (p : ℝ)/(p+1)) ≤ 1 :=
  prod_le_one (fun p _ => by positivity) (fun p _ => ratio_le_one p)

private theorem deficit_le_sum (S : Finset ℕ) :
    1 - (∏ p ∈ S, (p : ℝ)/(p+1)) ≤ ∑ p ∈ S, (1 : ℝ)/(p+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hle := reciprocalProduct_le_one S
    have hmul := mul_le_mul_of_nonneg_right (ratio_le_one p) (sub_nonneg.mpr hle)
    simp only [one_mul] at hmul
    have hdef : 1 - (p : ℝ)/(p+1) = 1/(p+1) := by
      field_simp
      ring
    rw [prod_insert hp, sum_insert hp, ← hdef]
    linarith only [ih,hmul]

private theorem normalized {c a C : ℕ} {S : Finset ℕ}
    (h : (1+2^a)*C*(∏ p ∈ S,(1+p)) = (2*(2^a*c))*(∏ p ∈ S,p)) :
    ((2*c : ℕ) : ℝ)*(∏ p ∈ S, (p : ℝ)/(p+1)) = (C:ℝ)*(1+1/(2^a:ℝ)) := by
  have he := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast at he
  have hsum : (∏ p ∈ S, (1+(p : ℝ))) = ∏ p ∈ S, ((p : ℝ)+1) :=
    prod_congr rfl (fun p _ => add_comm 1 (p : ℝ))
  rw [hsum] at he
  have hp : 0 < ∏ p ∈ S, ((p : ℝ)+1) := prod_pos (fun p _ => by positivity)
  rw [Finset.prod_div_distrib]
  push_cast
  field_simp
  linear_combination -he

private theorem deficit_lower {C N D : ℕ} {S : Finset ℕ}
    (hC : 0 < C) (hN : 0 < N) (hD : 2*N ≤ D)
    (hbal : (N:ℝ)*(∏ p ∈ S, (p:ℝ)/(p+1)) = (C:ℝ)*(1+1/(D:ℝ))) :
    (1:ℝ)/(2*N) ≤ ∑ p ∈ S, (1:ℝ)/(p+1) := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hD' : (0:ℝ) < D := by exact_mod_cast (show 0<D by omega)
  have hC_lt : (C:ℝ) < N := calc
    _ < (C:ℝ)*(1+1/(D:ℝ)) := by
      rw [mul_add,mul_one]
      exact lt_add_of_pos_right _ (by positivity)
    _ = (N:ℝ)*(∏ p ∈ S, (p:ℝ)/(p+1)) := hbal.symm
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (reciprocalProduct_le_one S) hN'.le
  have hInt : C+1 ≤ N := by exact_mod_cast hC_lt
  have hC_next : (C:ℝ)+1 ≤ N := by exact_mod_cast hInt
  have hH : (N:ℝ)/(D:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hD').mpr
    have hh : (2:ℝ)*(N:ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have small : (C:ℝ)/(D:ℝ) ≤ (N:ℝ)/(D:ℝ) :=
    div_le_div_of_nonneg_right hC_lt.le hD'.le
  have gap : (1/2:ℝ) ≤ (N:ℝ)*(1-(∏ p ∈ S, (p:ℝ)/(p+1))) := by
    rw [mul_sub,mul_one,hbal,mul_add,mul_one,←mul_div_assoc,mul_one]
    linarith only [hC_next,hH,small]
  have lower : (1:ℝ)/(2*N) ≤ 1-(∏ p ∈ S, (p:ℝ)/(p+1)) := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [gap]
  exact lower.trans (deficit_le_sum S)

/-- The normalized deficit forces a terminal prime with bounded two-adic
shift order and odd shift factor dividing the fixed core. -/
theorem exists_bounded_terminal {a c E : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0 < a)
    (hbig : 4*c ≤ 2^a) (hE : 16*c^2 < 2^E)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*(∏ p ∈ S, (1+p)) =
      (2*(2^a*c))*(∏ p ∈ S, p)) :
    ∃ p ∈ S, (∀ q ∈ S, ¬ q ∣ p+1) ∧ ∃ e ≤ E, ∃ d : ℕ, d ∣ c ∧ 0 < d ∧ p+1=2^e*d := by
  classical
  let T := S.filter (fun p => ∀ q ∈ S, ¬ q ∣ p+1)
  let C := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hc0 : 0 < c := by obtain ⟨d,hd⟩ := hc; omega
  have hC : 0 < C := prod_pos (fun p _ => by omega)
  have hD : 2*(2*c) ≤ 2^a := by omega
  have hweight := terminal_weight ha hS bal
  have hmod : (1+2^a)*C*(∏ p ∈ S,(1+p)) = (2*(2^a*c))*(∏ p ∈ S,p) := by
    simpa only [split_numerator ha.ne' hc] using bal
  have he := normalized hmod
  have defe := deficit_lower hC (by omega : 0 < 2*c) hD
    (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using he)
  have hsmall : ∑ p ∈ T, (1:ℝ)/(p+1) ≤ (c:ℝ)/2^E → False := by
    intro htail
    have cap : (3:ℝ)*((c:ℝ)/2^E) < 1/(2*((2*c : ℕ):ℝ)) := by
      rw [← mul_div_assoc]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      have hE' : (16:ℝ)*(c:ℝ)^2 < (2:ℝ)^E := by exact_mod_cast hE
      push_cast
      nlinarith only [hE',sq_nonneg (c:ℝ)]
    exact (not_lt_of_ge defe) (hweight.trans_lt ((mul_le_mul_of_nonneg_left htail (by norm_num)).trans_lt cap))
  by_contra! bad
  have core_div (p : ℕ) (hp : p ∈ T) :
      0 < ordCompl[2] (p+1) ∧ ordCompl[2] (p+1) ∣ c := by
    obtain ⟨hpS,hpt⟩ := mem_filter.mp hp
    exact terminal_core (fun q hq => (hS q hq).1) bal hpS hpt
  have large (p : ℕ) (hp : p ∈ T) : E < (p+1).factorization 2 := by
    by_contra! he
    obtain ⟨hpS,hpt⟩ := mem_filter.mp hp
    obtain ⟨hp0,hpd⟩ := core_div p hp
    exact bad p hpS hpt _ he _ hpd hp0 (by
      rw [mul_comm]
      exact (Nat.div_mul_cancel (Nat.ordProj_dvd _ _)).symm)
  exact hsmall (terminal_tail hc0 (fun p hp => (core_div p hp).2) large)

/-- Fixed-core finiteness when there is a bounded terminal prime with a single
power of two as its shift. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (∃ p ∈ S, (∀ q ∈ S, ¬ q ∣ p+1) ∧
        ∃ e ≤ Nat.log 2 (16*c^2)+1, p+1=2^e) → a ≤ A

/-- Fixed-core finiteness when there is a bounded terminal prime whose shift
has a nontrivial odd divisor in the fixed core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (∃ p ∈ S, (∀ q ∈ S, ¬ q ∣ p+1) ∧
        ∃ e ≤ Nat.log 2 (16*c^2)+1, ∃ d : ℕ, 1 < d ∧ d ∣ c ∧ p+1=2^e*d) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R2.H2 := by
  intro h1 h2 c hc hcf
  obtain ⟨A, hA⟩ := h1 c hc hcf
  obtain ⟨B, hB⟩ := h2 c hc hcf
  refine ⟨max (4*c) (max A B), ?_⟩
  intro a S
  dsimp only
  intro ha hsize hsub hS bal
  by_cases large : 4*c ≤ 2^a
  · have hexp := Nat.lt_pow_succ_log_self (b:=2) (by decide) (16*c^2)
    obtain ⟨p,hp,terminal,e,he,d,hd,hpos,eq⟩ :=
      exists_bounded_terminal hc (by omega) large hexp hS bal
    by_cases hd1 : d=1
    · have ha' := hA a S ha hsize hsub hS bal
          ⟨p,hp,terminal,e,he,by simpa [hd1] using eq⟩
      omega
    · have ha' := hB a S ha hsize hsub hS bal
          ⟨p,hp,terminal,e,he,d,by omega,hd,eq⟩
      omega
  · have small : a < 2^a := Nat.lt_pow_self (by decide)
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R2_H2_R1
