import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R3
import Mathlib

/-! Both quadratic chords must contain different primes whose residue groups
support the input index. One digit is necessary and sufficient to identify
the ordinary base among the exact local roots at either marked prime. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R3_H2_R1

def H1 : Prop := ∀ U V r:ℕ, 0<U → 0<V → U.Coprime V → 3≤r → ¬3∣U+V →
    let N := U^3+V^3
    let c := Nat.nthRoot r N
    let P := U^2+2*U*V+4*V^2
    let Q := 4*U^2+2*U*V+V^2
    (∃ q∈N.primeFactors, ¬r∣N.factorization q ∧
       (∀ k≤N.factorization q, 0^r ≡ N [MOD q^k]) ∧
       (∀ a:ℕ, ¬a^r ≡ N [MOD q^(N.factorization q+1)]) ∧
       (∀ _hp:Fact q.Prime, ¬∃ z:ℤ_[q], (N:ℤ_[q])=z^r)) ∨
    (2≤P.primeFactors.card ∧ 2≤Q.primeFactors.card ∧ ∀ p:ℕ, p.Prime → 5≤p → p∣r → ∃ q s:ℕ, q.Prime ∧ s.Prime ∧ 5≤q ∧ (5 ≤ s) ∧ q≠s ∧ q∣P ∧ s∣Q ∧ ¬q∣N ∧ ¬s∣N ∧ 6*p∣q-1 ∧ 6*p∣s-1 ∧
    (∀ (_hq:Fact q.Prime) (_hs:Fact s.Prime), orderOf ((U:ZMod q)/(2*(V:ZMod q)))=3 ∧ orderOf ((V:ZMod s)/(2*(U:ZMod s)))=3) ∧ ∀ t∈[q,s], ∀ (_ht:Fact t.Prime) (k:ℕ), 0<k ↔
    ∀ z:ℤ_[t], z^r=(N:ℤ_[t]) → PadicInt.toZModPow k z=(c:ZMod (t^k)) → z=(c:ℤ_[t]))

def H2 : Prop := ∀ a b i j r : ℕ,
  let N := a^i+b^j
  let c := Nat.nthRoot r N
  0<a → 0<b → 0<c → a.Coprime b →
  (i=4 ∨ (i.Prime∧Odd i)) → (j=4 ∨ (j.Prime∧Odd j)) →
  (r=4 ∨ (r.Prime∧Odd r)) → i<j →
  (a.Coprime c∧b.Coprime c) → (2 ≤ c∧2 ≤ max a b) →
  ((j=4 → i=3)∧(i=4 → j.Prime∧5≤j)) →
  ((Even a∧Odd b∧Odd c) ∨ (Odd a∧Even b∧Odd c) ∨ (Odd a∧Odd b∧Even c)) →
  (Even c → (i=4 → b%8=7)∧(j=4 → a%8=7)∧(Odd i → Odd j → 8∣a+b)) →
  (r=4 → (Even a → Odd j → b%8=1)∧(Even b → Odd i → a%8=1)) →
  (∀ p ∈ N.primeFactors, p≤7 → r ∣ N.factorization p) →
  (∀ U V:ℕ, a^i=U^3 → b^j=V^3 → ¬3∣U+V → (U+V).primeFactors.card+2≤N.primeFactors.card ∧
  (∃ s∈N.primeFactors, ∃ q∈N.primeFactors, s≠q∧¬s∣U+V∧¬q∣U+V∧3∣s-1∧3∣q-1) ∧
  (N.primeFactors.card≤3 → ∃ ℓ t p:ℕ, ℓ.Prime∧ℓ≠3∧0<t∧U+V=ℓ^t∧p.Prime∧5≤p∧(r=p ∨ r=2*p)) ∧
  (∀ p:ℕ, p.Prime → 5≤p → p∣r → ∃ (z:QuadraticAlgebra ℤ (-1) (-1)) (u v:ℕ),
  U+V=u^p∧N=(u*v)^p∧z.norm=(v:ℤ)∧2*(z^p).re-(z^p).im=(u:ℤ)^p ∧
  (let F:ℤ := (u:ℤ)^2-(2*z.re-z.im)*u+v
   (¬p∣v → ∃ (d:ℕ) (w:QuadraticAlgebra ℤ (-1) (-1)), F=(d:ℤ)^p∧w^p=u-z∧w.norm=(d:ℤ)∧0<w.norm∧w.norm<z.norm∧(w^p).im= -z.im) ∧
   (p∣v → ∃ d:ℕ, F=(p:ℤ)^(p-1)*(d:ℤ)^p∧F.natAbs.factorization p+1=p*v.factorization p)))) →
  (∀ U V:ℕ, a^i=U^3 → b^j=V^3 → ¬3∣U+V → let P := U^2+2*U*V+4*V^2
  let Q := 4*U^2+2*U*V+V^2
  ¬P.Prime∧¬Q.Prime∧2≤P.primeFactors.card∧2≤Q.primeFactors.card∧∀ p:ℕ, p.Prime → 5≤p → p∣r →
  (∀ s b:ℕ, s.Prime → (P=s^b ∨ Q=s^b) → s=p∧p%3=1) ∧
  ∃ u D E:ℕ,
  U+V=u^p∧34≤D∧34≤E∧D∣P∧E∣Q∧D<P∧E<Q∧D<4*u^2∧E<4*u^2∧D.gcd E∣7 ∧
  ∃ q s:ℕ, q.Prime∧s.Prime∧5≤q∧(5 ≤ s)∧q≠s∧q∣P∧s∣Q∧¬q∣N∧¬s∣N∧6*p∣q-1∧6*p∣s-1 ∧
  (∀ (_hq:Fact q.Prime) (_hs:Fact s.Prime), orderOf ((U:ZMod q)/(2*(V:ZMod q)))=3∧orderOf ((V:ZMod s)/(2*(U:ZMod s)))=3)∧∀ t∈[q,s], ∀ (_ht:Fact t.Prime) (k:ℕ), 0<k ↔
  ∀ z:ℤ_[t], z^r=(N:ℤ_[t]) → PadicInt.toZModPow k z=(c:ZMod (t^k)) → z=(c:ℤ_[t])) →
  ∃ p ∈ N.primeFactors, 7<p∧¬r ∣ N.factorization p

theorem residual_iff (signature : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R3.H2 := by
  classical
  constructor
  · intro residual a b i j r
    dsimp only
    intro ha hb hc co hi hj hr ij cp size ord parity mc mr small prior window
    by_contra absent
    apply absent
    refine residual a b i j r ha hb hc co hi hj hr ij cp size ord parity mc mr small prior ?_
    intro U V au bv nr
    have rg : 3≤r := by
      rcases hr with h|⟨prime,m,hm⟩
      · omega
      · have := prime.two_le
        omega
    have cop := (co.pow_left i).pow_right j
    rw [au,bv,Nat.coprime_pow_left_iff (by decide : 0<3),Nat.coprime_pow_right_iff (by decide : 0<3)] at cop
    have mark := signature U V r (OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R3.cube_pos ha au) (OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R3.cube_pos hb bv) cop rg nr
    dsimp only at mark
    rw [←au,←bv] at mark
    rcases mark with ⟨q,hit,bad,_⟩|ok
    · have high : 7<q := by by_contra! lo; exact bad (small q hit lo)
      exact (absent ⟨q,hit,high,bad⟩).elim
    · obtain ⟨left,right,old⟩ := window U V au bv nr
      obtain ⟨twoP,twoQ,witness⟩ := ok
      refine ⟨left,right,twoP,twoQ,?_⟩
      intro p pp pg pr
      obtain ⟨expo,either,both,u,d,e,lin,dl,el,dp,eq',dlt,elt,dh,eh,g,_⟩ := old p pp pg pr
      exact ⟨expo,u,d,e,lin,dl,el,dp,eq',dlt,elt,dh,eh,g,witness p pp pg pr⟩
  · intro residual a b i j r
    dsimp only
    intro ha hb hc co hi hj hr ij cp size ord parity mc mr small prior stronger
    apply residual a b i j r ha hb hc co hi hj hr ij cp size ord parity mc mr small prior
    intro U V au bv nr
    obtain ⟨left,right,twoP,twoQ,mark⟩ := stronger U V au bv nr
    refine ⟨left,right,?_⟩
    intro p pp pg pr
    obtain ⟨expo,u,d,e,lin,dl,el,dp,eq',dlt,elt,dh,eh,g,
       q,s,qq,ss,qg,sg,qs,qP,sQ,qn,sn,markq,marks',orders,_⟩ := mark p pp pg pr
    have three : 3∣6*p := dvd_mul_of_dvd_left (by decide : 3∣6) p
    exact ⟨expo,Or.inl twoP,fun _ => ⟨twoP,twoQ⟩,u,d,e,lin,dl,el,dp,eq',dlt,elt,dh,eh,g,
       q,s,qq,ss,qg,sg,qs,qP,sQ,qn,sn,three.trans markq,three.trans marks',orders⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R3.H2 := fun sig => (residual_iff sig).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R3_H2_R1
