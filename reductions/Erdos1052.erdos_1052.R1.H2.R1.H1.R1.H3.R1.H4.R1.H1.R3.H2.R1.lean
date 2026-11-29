import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R3.H2
-- Credit: @Nutcasey

/-!
# Two odd contributions to one repeated recipient

The exact dyadic charge balance and the odd prime count make `E` odd. A nonseed
prime with odd excess has an even valuation at two on its shifted component.
That component is two modulo three, so some odd prime congruent to two modulo
three has odd valuation in it. The recipient is repeated and has even total
valuation in the unitary balance. A second component therefore supplies an odd
valuation. The residual bounds distinguish an odd contribution from the binary
seed and a second odd shifted contribution when the seed's contribution is even.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3.Erdos1052Supply
  (seed_complement_weighted_balance_mod_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3.UnitaryParity
  (odd_power_valuation)

private theorem odd_term {α : Type*} {S : Finset α} {f : α → ℕ}
    (h : (∑ p∈S,f p)%2=1) : ∃ p∈S, f p%2=1 := by
  classical
  have co : ¬ Even (S.filter fun p => Odd (f p)).card := by
    intro he
    have hEven := Nat.even_iff.mp ((Finset.even_sum_iff_even_card_odd f).mpr he)
    omega
  have nonempty : (S.filter fun p => Odd (f p)).Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.card_empty] at co
    exact co (by simp)
  obtain ⟨p,hp⟩ := nonempty
  obtain ⟨m,op⟩ := Finset.mem_filter.mp hp
  exact ⟨p,m,Nat.odd_iff.mp op⟩

private theorem odd_mod_three_factor {m : ℕ} (hmod : m%3=2)
    (v2 : m.factorization 2%2=0) :
    ∃ r∈m.primeFactors, r≠2 ∧ r%3=2 ∧ m.factorization r%2=1 := by
  by_contra! no
  have hm : m≠0 := by omega
  have bad : (m : ZMod 3) = 1 := by
    calc
      _ = ((∏ p∈m.primeFactors,p^m.factorization p : ℕ) : ZMod 3) := by
        rw [prod_primeFactors_pow_self hm]
      _ = ∏ p∈m.primeFactors,(p : ZMod 3)^m.factorization p := by simp
      _ = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        have p0 : p%3≠0 := by
          intro hz
          have hd := (Nat.dvd_iff_mod_eq_zero.mpr hz).trans (Nat.dvd_of_mem_primeFactors hp)
          omega
        by_cases mod : p%3=1
        · have h1 : (p : ZMod 3)=1 := by
            exact_mod_cast (ZMod.natCast_eq_natCast_iff p 1 3).mpr (by change p%3=1; exact mod)
          rw [h1,one_pow]
        · have p2 : p%3=2 := by omega
          have val : m.factorization p%2=0 := by
            by_cases eq : p=2
            · simpa [eq] using v2
            · have := no p hp eq p2
              omega
          have hn : (p : ZMod 3)=-1 := by
            have h2 : (p : ZMod 3) = ((2 : ℕ) : ZMod 3) :=
              (ZMod.natCast_eq_natCast_iff p 2 3).mpr (by change p%3=2; exact p2)
            exact h2.trans (by decide)
          rw [hn,(Nat.even_iff.mpr val).neg_one_pow]
  have h2 : (m : ZMod 3) = ((2 : ℕ) : ZMod 3) :=
    (ZMod.natCast_eq_natCast_iff m 2 3).mpr (by change m%3=2; exact hmod)
  exact (by decide : ((2 : ℕ) : ZMod 3)≠1) (h2.symm.trans bad)

private theorem valuation_sum {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (r2 : r≠2) :
    (∑ p∈n.primeFactors,(1+p^n.factorization p).factorization r) = n.factorization r := by
  have h := congrArg (fun x : ℕ => x.factorization r) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne', Finsupp.add_apply] at h
  simpa [Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm r2] using h

private theorem shifted_source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (p12 : p%12=7) (eodd : n.factorization p%2=1)
    (charge : padicValNat 2 (p+1)%2=0) :
    ∃ r∈n.primeFactors, r≠2 ∧ r%3=2 ∧ (1+p^n.factorization p).factorization r%2=1 := by
  let m := 1+p^n.factorization p
  have pm : p ≡ 1 [MOD 3] := by change p%3=1; omega
  have mm : m%3=2 := by
    have h := (pm.pow (n.factorization p)).add_left 1
    change m%3 = (1+1^n.factorization p)%3 at h
    simpa using h
  have m2 : m.factorization 2%2=0 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    dsimp [m]
    rw [add_comm 1, odd_power_valuation (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr eodd)]
    exact charge
  obtain ⟨r,rm,r2,r3,hodd⟩ := odd_mod_three_factor mm m2
  have div := (Nat.dvd_of_mem_primeFactors rm).trans
    (Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) hp)
  rw [prod_eq_two_mul hn] at div
  have rp := Nat.prime_of_mem_primeFactors rm
  have dv := (rp.dvd_mul.mp div).resolve_left (fun d => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d))
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨rp,dv,hn.2.ne'⟩,r2,r3,hodd⟩

private theorem other_odd_supplier {n r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (r2 : r≠2) (hp : p∈n.primeFactors)
    (rEven : n.factorization r%2=0) (hpOdd : (1+p^n.factorization p).factorization r%2=1) :
    ∃ t∈n.primeFactors, t≠p ∧ t≠r ∧ (1+t^n.factorization t).factorization r%2=1 := by
  let load (x : ℕ) := (1+x^n.factorization x).factorization r
  have hsum := valuation_sum hn r2
  change (∑ x∈n.primeFactors,load x) = n.factorization r at hsum
  have hcut := Finset.sum_erase_add _ load hp
  have hval : load p%2=1 := hpOdd
  have hodd : (∑ x∈n.primeFactors.erase p,load x)%2=1 := by omega
  obtain ⟨t,tm,tOdd⟩ := odd_term hodd
  obtain ⟨tne,tn⟩ := Finset.mem_erase.mp tm
  have neR : t≠r := by
    intro he
    subst t
    have vd : r ∣ 1+r^n.factorization r := Nat.dvd_of_factorization_pos (by dsimp [load] at tOdd; omega)
    have power : r ∣ r^n.factorization r :=
      dvd_pow_self _ (rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors tn)).ne'
    apply rp.not_dvd_one
    have sub := Nat.dvd_sub vd power
    rwa [Nat.add_sub_cancel] at sub
  exact ⟨t,tn,tne,neR,tOdd⟩

/-- An odd valuation charge leads to a repeated prime receiving a second odd contribution. -/
private theorem paired_supply {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (h3 : ¬3∣n)
    (hparity : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=0)
    (ha : Even (n.factorization 2)) (ha0 : 0<n.factorization 2)
    (hcount : n.primeFactors.card%2=1) :
    let Q := n.primeFactors.erase 2 \ n.primeFactors.filter (fun t => t≠2 ∧ t∣2^n.factorization 2+1)
    ∃ p∈Q, p%12=7 ∧ n.factorization p%2=1 ∧ padicValNat 2 (p+1)%2=0 ∧
      ∃ r∈S, r%3=2 ∧ (1+p^n.factorization p).factorization r%2=1 ∧
        ((2^n.factorization 2+1).factorization r%2=1 ∨
          ∃ t∈n.primeFactors, t≠2 ∧ t≠p ∧ t≠r ∧ (1+t^n.factorization t).factorization r%2=1) := by
  intro Q
  let P := n.primeFactors.filter (fun t => t≠2 ∧ t∣2^n.factorization 2+1)
  let F := Q.filter (fun p => p%12=7 ∧ n.factorization p%2=1)
  let val (p : ℕ) := padicValNat 2 (p+1)-1
  have psub : P ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨h, he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨he.1,h⟩
  have hpcard : Q.card+P.card=(n.primeFactors.erase 2).card := Finset.card_sdiff_add_card_eq_card psub
  have m2 : 2∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos ha0.ne',hn.2.ne'⟩
  have hc2 := Finset.card_erase_of_mem m2
  have hbalance := seed_complement_weighted_balance_mod_two hn h3 hparity ha ha0
  change n.factorization 2+1=P.card+(Q.card+∑ p∈F,val p) at hbalance
  have hE : (∑ p∈F,val p)%2=1 := by
    have hEven := Nat.even_iff.mp ha
    have hpos := Finset.card_pos.mpr ⟨2,m2⟩
    omega
  obtain ⟨p,pF,pVal⟩ := odd_term hE
  obtain ⟨pQ,p12,podd⟩ := Finset.mem_filter.mp pF
  have pc : padicValNat 2 (p+1)%2=0 := by dsimp [val] at pVal; omega
  have pm := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp pQ).1
  obtain ⟨r,rm,r2,r3,rodd⟩ := shifted_source hn pm p12 podd pc
  have rp := Nat.prime_of_mem_primeFactors rm
  have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rm)
  have re := hparity r rm r3
  have rS := (hS r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  obtain ⟨t,tm,tp,tr,todd⟩ := other_odd_supplier hn rp r2 pm re rodd
  refine ⟨p,pQ,p12,podd,pc,r,rS,r3,rodd,?_⟩
  by_cases h2 : t=2
  · left
    simpa only [h2,add_comm 1] using todd
  · right
    exact ⟨t,tm,h2,tp,tr,todd⟩

/-- The recipient also gets an odd contribution from the binary seed. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    let Q := (n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1);
    let E := ∑ p ∈ Q.filter (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1), (padicValNat 2 (p + 1) - 1);
    2 ≤ Q.card → Q.card < E →
    (∃ p∈Q, p%12=7 ∧ n.factorization p%2=1 ∧ padicValNat 2 (p+1)%2=0 ∧
      ∃ r∈S, r%3=2 ∧ (1+p^n.factorization p).factorization r%2=1 ∧
        (2^n.factorization 2+1).factorization r%2=1) → E ≤ K

/-- The seed has even contribution and a second odd shift supplies the recipient. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    let Q := (n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1);
    let E := ∑ p ∈ Q.filter (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1), (padicValNat 2 (p + 1) - 1);
    2 ≤ Q.card → Q.card < E →
    (∃ p∈Q, p%12=7 ∧ n.factorization p%2=1 ∧ padicValNat 2 (p+1)%2=0 ∧
      ∃ r∈S, r%3=2 ∧ (1+p^n.factorization p).factorization r%2=1 ∧
        (2^n.factorization 2+1).factorization r%2=0 ∧
        ∃ t∈n.primeFactors, t≠2 ∧ t≠p ∧ t≠r ∧ (1+t^n.factorization t).factorization r%2=1) → E ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3.H2 := by
  intro h₁ h₂
  obtain ⟨k₁, seedBound⟩ := h₁
  obtain ⟨k₂, shiftBound⟩ := h₂
  refine ⟨max k₁ k₂, ?_⟩
  intro n hn S hS hcard hcap three a2 a125 simple parity hasRoot count receivers a4 five
  dsimp only
  intro hQ hE
  have aeq := Nat.factorization_def n Nat.prime_two
  have ha : Even (n.factorization 2) := Nat.even_iff.mpr (by rw [aeq]; exact a2)
  have ha0 : 0 < n.factorization 2 := by omega
  obtain ⟨p,pQ,p12,pe,pc,r,rS,r3,hp,rSource⟩ := paired_supply hn hS three parity ha ha0 count
  by_cases seed : (2^n.factorization 2+1).factorization r%2=1
  · have bound := seedBound n hn S hS hcard hcap three a2 a125 simple parity hasRoot count receivers a4 five
      hQ hE ⟨p,pQ,p12,pe,pc,r,rS,r3,hp,seed⟩
    exact bound.trans (le_max_left _ _)
  · have seedEven : (2^n.factorization 2+1).factorization r%2=0 := by omega
    have bound := shiftBound n hn S hS hcard hcap three a2 a125 simple parity hasRoot count receivers a4 five
      hQ hE ⟨p,pQ,p12,pe,pc,r,rS,r3,hp,seedEven,rSource.resolve_left seed⟩
    exact bound.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3_H2_R1
