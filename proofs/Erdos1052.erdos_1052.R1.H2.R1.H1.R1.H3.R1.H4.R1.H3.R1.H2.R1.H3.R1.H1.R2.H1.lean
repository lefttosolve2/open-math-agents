import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H3.R1.H1.R2.H1
-- Credit: @para1lel

open Finset Erdos1052FermatFour
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
  (mem_S_of_mod3_two simple_src_65537)

private def term (n q : ℕ) := 1+q^n.factorization q

private lemma balance {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r ≠ 2) :
    ∑ q ∈ n.primeFactors, (term n q).factorization r = n.factorization r := by
  have h : (∏ q ∈ n.primeFactors, term n q) = 2*n := prod_eq_two_mul hn
  have hv := congrArg (fun m : ℕ => m.factorization r) h
  rw [Nat.factorization_prod (by intro q _; unfold term; positivity),Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_apply,if_neg (Ne.symm hr),zero_add] at hv
  exact hv

private lemma source_mod {n q : ℕ} (h3 : ¬3 ∣ n)
    (he : ∀ p ∈ n.primeFactors, p%3 = 2 → n.factorization p%2 = 0)
    (hq : q ∈ n.primeFactors) : q^n.factorization q % 3 = 1 := by
  have h : ¬3 ∣ q := fun d => h3 (d.trans (Nat.dvd_of_mem_primeFactors hq))
  by_cases m : q%3 = 2
  · exact pmod_two_even m (he q hq m)
  · exact pmod_one (by omega)

private lemma base_mod_three {x e : ℕ} (h : x^e%3 = 1) (ho : Odd e) : x%3 = 1 := by
  have nz : ¬3 ∣ x := fun d => by
    have := Nat.mod_eq_zero_of_dvd (dvd_pow d ho.pos.ne')
    omega
  have ne : x%3 ≠ 2 := fun m => by
    have := pmod_two_odd m (Nat.odd_iff.mp ho)
    omega
  omega

/-- Stripping one factor of 65537 from the exponent preserves the residue
of the power modulo both 3 and 65537. The primitive prime for this step
therefore contributes to the specified set of repeated primes. -/
private lemma new_prime {q e : ℕ} (hm : q^e%3 = 1) (hs : 65537 ∣ 1+q^e) (hd : 65537 ∣ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r%3 = 2 ∧ 65537 ∣ r-1 ∧ r ∣ 1+q^e := by
  obtain ⟨k,hk⟩ := hd
  have hpow : q^e = (q^k)^65537 := by rw [← pow_mul,hk,Nat.mul_comm k]
  rw [hpow] at hm hs ⊢
  have mod3 := base_mod_three hm (by decide)
  let : Fact (Nat.Prime 65537) := ⟨fermat_four_prime⟩
  have seed : 65537 ∣ q^k+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    rw [Nat.cast_add,Nat.cast_pow,ZMod.pow_card] at eq
    rw [Nat.cast_add,add_comm]
    exact eq
  obtain ⟨r,hr,ne,m,d,_,link⟩ := Erdos1052AnySeedAmplification.primitive_prime
    mod3 fermat_four_prime (by decide) (by decide) seed 0
  exact ⟨r,hr,ne,m,by simpa only [zero_add,pow_one] using link,
    by simpa only [zero_add,pow_one,Nat.add_comm] using d⟩

/-- In a number congruent to -1 modulo 3 the two odd multiplicities at
2 and 65537 cannot account for the sign on their own. -/
private lemma third_prime {m : ℕ} (hm : m%3 = 2) (h2 : Odd (m.factorization 2))
    (hf : Odd (m.factorization 65537)) :
    ∃ r ∈ m.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r%3 = 2 ∧ Odd (m.factorization r) := by
  let f := fun p : ℕ => p^m.factorization p
  have nz : m ≠ 0 := by omega
  have h2m := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos h2.pos.ne',nz⟩
  have hfm := Nat.mem_primeFactors.mpr ⟨fermat_four_prime,Nat.dvd_of_factorization_pos hf.pos.ne',nz⟩
  let T := (m.primeFactors.erase 2).erase 65537
  by_contra! bad
  have ht : T.prod f ≡ 1 [MOD 3] := by
    rw [← prod_const_one (s := T) (M := ℕ)]
    apply Nat.ModEq.prod
    intro r h
    obtain ⟨ne,hm'⟩ := mem_erase.mp h
    obtain ⟨n2,hr⟩ := mem_erase.mp hm'
    have nd : ¬ 3 ∣ r := fun d => by
      have := d.trans (Nat.dvd_of_mem_primeFactors hr)
      omega
    by_cases m2 : r%3 = 2
    · exact pmod_two_even m2 (Nat.not_odd_iff.mp (bad r hr n2 ne m2))
    · exact pmod_one (by omega)
  have he : m = f 2 * (f 65537 * T.prod f) := by
    rw [show f 65537 * T.prod f = (m.primeFactors.erase 2).prod f from
      mul_prod_erase _ _ (mem_erase.mpr ⟨by decide,hfm⟩),mul_prod_erase _ _ h2m]
    exact Nat.prod_primeFactors_pow_factorization nz
  have h2' : f 2 ≡ 2 [MOD 3] := pmod_two_odd (by decide) (Nat.odd_iff.mp h2)
  have hf' : f 65537 ≡ 2 [MOD 3] := pmod_two_odd (by decide) (Nat.odd_iff.mp hf)
  have hc : m % 3 = 1 := by
    rw [he]
    exact h2'.mul (hf'.mul ht)
  omega

private lemma odd_source {n r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r ≠ 2)
    (he : n.factorization r % 2 = 0) (hp : p ∈ n.primeFactors)
    (ho : Odd ((term n p).factorization r)) :
    ∃ q ∈ n.primeFactors.erase p, Odd ((term n q).factorization r) := by
  by_contra! h
  have ev := even_sum (s := n.primeFactors.erase p) (fun q => (term n q).factorization r)
    (fun q hq => Nat.not_odd_iff_even.mp (h q hq))
  have eq := sum_erase_add _ (fun q => (term n q).factorization r) hp
  rw [balance hn hr] at eq
  have := Nat.even_iff.mp ev
  have := Nat.odd_iff.mp ho
  omega

private lemma base_mod_four {q e : ℕ} (odd : Odd q)
    (hv : Even ((1+q^e).factorization 2)) : Odd e ∧ q%4 = 3 := by
  have two : 2 ∣ 1+q^e := by
    have := Nat.odd_iff.mp (show Odd (q^e) from odd.pow)
    omega
  have pos := Nat.prime_two.factorization_pos_of_dvd (by positivity) two
  have four := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+q^e ≠ 0)).mpr
    (show 2 ≤ (1+q^e).factorization 2 by have := Nat.even_iff.mp hv; omega)
  have mod4 : q^e%4 = 3 := by omega
  have m := Nat.odd_iff.mp odd
  have m4 : q%4 = 3 := by
    by_contra h
    rw [Nat.pow_mod,show q%4 = 1 by omega,one_pow] at mod4
    exact (by decide : (1:ℕ)%4 ≠ 3) mod4
  refine ⟨?_,m4⟩
  by_contra h
  obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp h
  rw [hj,← two_mul,pow_mul,Nat.pow_mod,show q^2%4 = 1 by rw [Nat.pow_mod,m4],one_pow] at mod4
  exact (by decide : (1:ℕ)%4 ≠ 3) mod4

private lemma combine_residues {q : ℕ} (m : q%393222 = 262147) (m4 : q%4 = 3) :
    q%786444 = 262147 := by
  have h : q ≡ 262147 [MOD 393222] := m
  have h' : q ≡ 262147 [MOD 196611*4] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 196611 4)).mp
      ⟨h.of_dvd (by decide),m4⟩
  exact h'

/-- Even valuation at two forces the prime power to be 3 modulo 4. The
Fermat prime supplier order then drops to the first power. -/
private lemma special {n q : ℕ} (hq : q ∈ n.primeFactors) (ne : q ≠ 2)
    (hs : 65537 ∣ term n q) (h3 : q^n.factorization q%3 = 1)
    (hv : Even ((term n q).factorization 2)) :
    Odd (n.factorization q) ∧ q%786444 = 262147 := by
  have odd := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two ne
  obtain ⟨oe,m4⟩ := base_mod_four (e := n.factorization q) odd hv
  have pos : 0 < n.factorization q := fact_pos hq
  obtain ⟨t,_,k,_,hk,hd⟩ := fermat_four_supplier_order (q := q) pos.ne' hs
  have ht : t = 0 := by
    by_contra h
    have d : 2 ∣ n.factorization q := by rw [hk]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 h) k
    exact (Nat.not_even_iff_odd.mpr oe) (even_iff_two_dvd.mpr d)
  rw [ht,pow_zero,pow_one,Nat.add_comm] at hd
  have q3 := base_mod_three h3 oe
  exact ⟨oe,combine_residues (simple_src_65537 (Nat.odd_iff.mp odd) q3 hd).1 m4⟩

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R2.H1 := by
  intro n hn S hs h3 he h2 hf hseed C L W
  have mem (r : ℕ) (h : r ∈ S) : r ∈ n.primeFactors := by
    obtain ⟨pr,_,d⟩ := (hs r).mp h
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_pow_dvd (by decide : 1 ≤ 2) d,hn.2.ne'⟩
  have src (q r : ℕ) (hq : q ∈ n.primeFactors) (pr : r.Prime) (ne : r ≠ 2)
      (m : r%3 = 2) (d : r ∣ C q) : r ∈ S :=
    mem_S_of_mod3_two hn.2.ne' hs he pr ne m
      (dvd_of_dvd_two_mul (cop2 pr ne) (dvd_two_mul_of_src hn hq d))
  have block (r : ℕ) (ne : r ≠ 2) :
      ∑ q ∈ n.primeFactors.erase 2, (C q).factorization r = n.factorization r - (C 2).factorization r := by
    have eq := sum_erase_add _ (fun q => (term n q).factorization r) h2
    rw [balance hn ne] at eq
    exact Nat.eq_sub_of_add_eq eq
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨s,_,d⟩ := mem_filter.mp hr
    have hp := (hs r).mp s
    refine mem_sdiff.mpr ⟨mem r s,fun h => ?_⟩
    have d' := (mem_filter.mp h).2.1
    have h1 : r ≡ 1 [MOD 65537] := ((Nat.modEq_iff_dvd' hp.1.one_lt.le).mpr d).symm
    have hh : C r ≡ 2 [MOD 65537] := by
      have eq := (h1.pow (n.factorization r)).add_left 1
      rw [one_pow] at eq
      exact eq
    exact (by decide : 0 ≠ 2%65537) ((Nat.mod_eq_zero_of_dvd d').symm.trans hh)
  · calc
      L.card = ∑ _q ∈ L, 1 := by simp
      _ ≤ ∑ q ∈ L, ∑ r ∈ W, (C q).factorization r := by
        apply sum_le_sum
        intro q h
        obtain ⟨h,hs',hd⟩ := mem_filter.mp h
        have hq := (mem_erase.mp h).2
        obtain ⟨r,pr,ne,m,link,d⟩ := new_prime (source_mod h3 he hq) hs' hd
        have wr : r ∈ W := mem_filter.mpr ⟨src q r hq pr ne m d,m,link⟩
        exact le_trans (pr.factorization_pos_of_dvd (by positivity) d)
          (single_le_sum (f := fun r => (C q).factorization r) (fun _ _ => Nat.zero_le _) wr)
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro r hr
        rw [← block r ((hs r).mp (mem_filter.mp hr).1).2.1]
        exact sum_le_sum_of_subset (filter_subset _ _)
  · have seed : (term n 2).factorization 65537 = 1 := by
      rw [Nat.factorization_def _ fermat_four_prime,term,fact2_eq,Nat.add_comm]
      exact hseed
    obtain ⟨q,hq,odd⟩ := odd_source hn (by decide : 65537 ≠ 2) (he _ (mem _ hf) (by decide)) h2
      (by rw [seed]; decide)
    obtain ⟨ne,hpn⟩ := mem_erase.mp hq
    have m := source_mod h3 he hpn
    by_cases h : Even ((term n q).factorization 2)
    · exact Or.inl ⟨q,hq,odd,h,special hpn ne (Nat.dvd_of_factorization_pos odd.pos.ne') m h⟩
    have hm : term n q%3 = 2 := by unfold term; omega
    obtain ⟨r,hr,ne',nf,mr,o⟩ := third_prime hm (Nat.not_even_iff_odd.mp h) odd
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hr
    have s := src q r hpn pr ne' mr div
    refine Or.inr ⟨q,hq,odd,r,s,nf,mr,o,?_,odd_source hn ne' (he r (mem r s) mr) hpn o⟩
    have hb := block r ne'
    have lo := single_le_sum (f := fun q => (C q).factorization r) (fun _ _ => Nat.zero_le _) hq
    rw [hb] at lo
    exact Nat.lt_of_sub_pos (lt_of_lt_of_le o.pos lo)
