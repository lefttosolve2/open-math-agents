import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R1

/-!
An exponent-one odd prime divides at most one successor among the local
simple primes. Counting these divisibilities bounds branching vertices by
leaves. Mersenne primes and successors divisible by a repeated odd prime
account for all leaves and for the composite cofactors that do not branch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    (P.filter (fun p => ordCompl[2] (p+1) = 1)).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    (P.filter (fun p => ∃ q ∈ S, q ∣ p+1)).card ≤ A

-- Edge count adapted from the exponent-five branch.
theorem branching_le_terminal {P : Finset ℕ} (C : ℕ → Finset ℕ)
    (sub : ∀p∈P, C p⊆P)
    (owned : ∀r, ∀p∈P, ∀q∈P, r∈C p → r∈C q → p=q) :
    (P.filter (fun p => 2≤(C p).card)).card ≤ (P.filter (fun p => (C p).card=0)).card := by
  classical
  have dis : (P : Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro r h1 h2
    exact ne (owned r p hp q hq h1 h2)
  have cover : P.biUnion C ⊆ P := by
    intro r hr
    obtain ⟨p,hp,hd⟩ := mem_biUnion.mp hr
    exact sub p hp hd
  have edges := card_le_card cover
  rw [card_biUnion dis] at edges
  have count := sum_le_sum (s:=P)
    (f:=fun p => 1 + (if 2≤(C p).card then 1 else 0 : ℕ))
    (g:=fun p => (C p).card + (if (C p).card=0 then 1 else 0 : ℕ))
    (fun p _ => by split_ifs <;> omega)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id] at count
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R1.H1 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A+B+B, ?_⟩
  intro n hn ns S spec large prod four three ext
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
  let M := P.filter (fun p => ordCompl[2] (p+1) = 1)
  let E := P.filter (fun p => ∃ q ∈ S, q ∣ p+1)
  let C (p : ℕ) := P.filter (fun q => q ∣ p+1)
  have ma : M.card ≤ A := ha n hn ns S spec large prod four three ext
  have eb : E.card ≤ B := hb n hn ns S spec large prod four three ext
  have avail {p : ℕ} (hp : p ∈ P) : p+1 ∣ 2*n := by
    obtain ⟨mem, _, he, _⟩ := mem_filter.mp hp
    have h := dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) mem
    simpa only [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one,
      Nat.add_comm 1 p] using h
  have child {p q : ℕ} (hp : p ∈ P) (pe : p ∉ E) (hq : q.Prime) (odd : q ≠ 2)
      (dv : q ∣ p+1) : q ∈ C p := by
    have cop := (Nat.coprime_primes hq Nat.prime_two).mpr odd
    have dn := cop.dvd_of_dvd_mul_left (dv.trans (avail hp))
    have pos := hq.factorization_pos_of_dvd hn.2.ne' dn
    have lt : ¬ 2 ≤ n.factorization q := fun le => pe (mem_filter.mpr ⟨hp,q,
      (spec q).mpr ⟨hq,odd,(hq.pow_dvd_iff_le_factorization hn.2.ne').mpr le⟩,dv⟩)
    have qp := Nat.le_of_dvd (Nat.succ_pos p) dv
    have po := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).odd_of_ne_two
      (mem_filter.mp hp).2.1)
    have qo := Nat.odd_iff.mp (hq.odd_of_ne_two odd)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,dn,hn.2.ne'⟩,
      odd,by omega,(show q ≤ p by omega).trans (mem_filter.mp hp).2.2.2⟩,dv⟩
  have edges := branching_le_terminal (P := P) C (fun _ _ => filter_subset _ _) (by
    intro q p hp r hr hqp hqr
    obtain ⟨hq,d1⟩ := mem_filter.mp hqp
    have d2 := (mem_filter.mp hqr).2
    obtain ⟨qm,q2,qe,_⟩ := mem_filter.mp hq
    have prime := Nat.prime_of_mem_primeFactors qm
    by_contra ne
    have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (mem_filter.mp hp).1
      · exact (mem_filter.mp hr).1
    have h := prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1+t^n.factorization t) sub
    rw [prod_pair ne, (mem_filter.mp hp).2.2.1, (mem_filter.mp hr).2.2.1, pow_one, pow_one,
      OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at h
    have dvd : q^2 ∣ 2*n := by
      rw [pow_two]
      exact (Nat.mul_dvd_mul d1 d2).trans (by simpa only [Nat.add_comm 1] using h)
    have cop := (Nat.coprime_primes prime Nat.prime_two).mpr q2
    have le := (prime.pow_dvd_iff_le_factorization hn.2.ne').mp ((cop.pow_left 2).dvd_of_dvd_mul_left dvd)
    omega)
  have leaves : P.filter (fun p => (C p).card=0) ⊆ M ∪ E := by
    intro p hp
    obtain ⟨pm,zero⟩ := mem_filter.mp hp
    by_cases pe : p ∈ E
    · exact mem_union_right _ pe
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨pm,?_⟩
    by_contra ne
    let b := ordCompl[2] (p+1)
    let q := b.minFac
    have qp : q.Prime := Nat.minFac_prime ne
    have qb : q ∣ b := Nat.minFac_dvd _
    have odd : q ≠ 2 := by
      intro eq
      have two : 2 ∣ b := eq ▸ qb
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : p+1 ≠ 0) two
    have positive := card_pos.mpr ⟨q,child pm pe qp odd (qb.trans (Nat.ordCompl_dvd _ _))⟩
    omega
  apply le_trans _ (Nat.add_le_add_right ((edges.trans (card_le_card leaves)).trans
    ((card_union_le M E).trans (Nat.add_le_add ma eb))) B)
  apply le_trans _ ((card_union_le (P.filter (fun p => 2 ≤ (C p).card)) E).trans
    (Nat.add_le_add_left eb _))
  apply card_le_card
  intro p hp
  obtain ⟨pm,residue,composite,dn⟩ := mem_filter.mp hp
  by_cases pe : p ∈ E
  · exact mem_union_right _ pe
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨pm,?_⟩
  let d := (p+1)/2
  have lo := (Nat.prime_of_mem_primeFactors (mem_filter.mp pm).1).two_le
  have d1 : d ≠ 1 := by dsimp [d]; omega
  have twice : p+1 = 2*d := by dsimp [d]; omega
  have odd : ¬ 2 ∣ d := by dsimp [d]; omega
  have dp : d ∣ p+1 := ⟨2,by omega⟩
  let q := d.minFac
  have qp : q.Prime := Nat.minFac_prime d1
  obtain ⟨k,hk⟩ := Nat.minFac_dvd d
  change d = q*k at hk
  have k1 : k ≠ 1 := by
    intro eq
    have same : d = q := by simpa only [eq,mul_one] using hk
    apply composite
    change d.Prime
    rw [same]
    exact qp
  let r := k.minFac
  have rp : r.Prime := Nat.minFac_prime k1
  have rk : r ∣ k := Nat.minFac_dvd _
  have rd : r ∣ d := hk ▸ dvd_mul_of_dvd_right rk _
  have qd : q ∣ d := Nat.minFac_dvd _
  have cm {s : ℕ} (sp : s.Prime) (sd : s ∣ d) : s ∈ C p :=
    child pm pe sp (fun e => odd (e ▸ sd)) (sd.trans dp)
  apply one_lt_card.mpr
  refine ⟨q,cm qp qd,r,cm rp rd,?_⟩
  intro eq
  have sq : q^2 ∣ d := by rw [hk,pow_two]; exact Nat.mul_dvd_mul_left q (eq ▸ rk)
  exact pe (mem_filter.mpr ⟨pm,q,(spec q).mpr ⟨qp,fun e => odd (e ▸ qd),sq.trans dn⟩,qd.trans dp⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R1_H1_R1
