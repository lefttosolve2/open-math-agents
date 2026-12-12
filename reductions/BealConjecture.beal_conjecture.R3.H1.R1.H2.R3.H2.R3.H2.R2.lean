import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3
import Mathlib

/-! A primitive unramified cubic candidate must satisfy the following
cofactor identities, including the case of a prime dividing the norm. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R2

def H1 : Prop := ∀ U V r:ℕ, 0<U → 0<V → U.Coprime V → 3≤r → ¬3∣U+V →
    let N := U^3+V^3
    (∃ q∈N.primeFactors, ¬r∣N.factorization q ∧
       (∀ k≤N.factorization q, 0^r ≡ N [MOD q^k]) ∧
       (∀ a:ℕ, ¬a^r ≡ N [MOD q^(N.factorization q+1)]) ∧
       (∀ _hp:Fact q.Prime, ¬∃ z:ℤ_[q], (N:ℤ_[q])=z^r)) ∨ (∀ p:ℕ, p.Prime → 5≤p → p∣r → ∃ (z:QuadraticAlgebra ℤ (-1) (-1)) (u v:ℕ),
    U+V=u^p ∧ N=(u*v)^p ∧ z.norm=(v:ℤ) ∧ 2*(z^p).re-(z^p).im=(u:ℤ)^p ∧
    (let T := 2*z.re-z.im
     let F := (u:ℤ)^2-T*u+v
     (∀ ℓ t:ℕ, ℓ.Prime → U+V=ℓ^t → (T=1 ∨ T= -1) ∧ 0<2*(u:ℤ)-T ∧ ∀ h:ℕ, 3≤h → Odd h → ∀ a:ℕ, 2*(u:ℤ)-T≠(a:ℤ)^h) ∧
     (¬p∣v → ∃ (d:ℕ) (w h:QuadraticAlgebra ℤ (-1) (-1)), F=(d:ℤ)^p ∧ w^p=u-z ∧ w.norm=(d:ℤ) ∧ 1<w.norm ∧ w.norm<z.norm ∧ (w^p).im= -z.im ∧
        star z=w*h ∧ h^p=∑ i∈Finset.range p,(u:QuadraticAlgebra ℤ (-1) (-1))^i*z^(p-1-i) ∧ 1<h.norm ∧ w.norm.natAbs.Coprime h.norm.natAbs ∧ w.norm.natAbs*h.norm.natAbs=v ∧ IsRelPrime w h ∧
        (v.primeFactors.card=2 → ∃ s q:ℕ, s.Prime ∧ q.Prime ∧ s≠q ∧ w.norm.natAbs=s^(v.factorization s) ∧ h.norm.natAbs=q^(v.factorization q))) ∧
     (p∣v → ∃ (d:ℕ) (π w:QuadraticAlgebra ℤ (-1) (-1)), F=(p:ℤ)^(p-1)*(d:ℤ)^p ∧ F.natAbs.factorization p+1=p*v.factorization p ∧
        π.norm=(p:ℤ) ∧ π∣u-z ∧ w^p=π*(u-z) ∧ 0<d ∧ w.norm=(p:ℤ)*d ∧ 0<w.norm ∧ w.norm<z.norm ∧ 3∣p-1 ∧ Prime π ∧ π*star π=p)))

def H2 : Prop := ∀ a b i j r : ℕ,
    let N := a^i+b^j
    let c := Nat.nthRoot r N
    0<a → 0<b → 0<c → a.Coprime b →
    (i=4 ∨ (i.Prime ∧ Odd i)) → (j=4 ∨ (j.Prime ∧ Odd j)) →
    (r=4 ∨ (r.Prime ∧ Odd r)) → i<j →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((j=4 → i=3) ∧ (i=4 → j.Prime ∧ 5≤j)) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even c → (i=4 → b%8=7) ∧ (j=4 → a%8=7) ∧ (Odd i → Odd j → 8∣a+b)) →
    (r=4 → (Even a → Odd j → b%8=1) ∧ (Even b → Odd i → a%8=1)) →
    (∀ p ∈ N.primeFactors, p≤7 → r ∣ N.factorization p) →
    (∀ U V:ℕ, a^i=U^3 → b^j=V^3 → ¬3∣U+V → (U+V).primeFactors.card+2≤N.primeFactors.card ∧
    (∃ s∈N.primeFactors, ∃ q∈N.primeFactors, s≠q ∧ ¬s∣U+V ∧ ¬q∣U+V ∧ 3∣s-1 ∧ 3∣q-1) ∧
    (N.primeFactors.card≤3 → ∃ ℓ t p:ℕ, ℓ.Prime ∧ ℓ≠3 ∧ 0<t ∧ U+V=ℓ^t ∧ p.Prime ∧ 5≤p ∧ (r=p ∨ r=2*p)) ∧
    (∀ p:ℕ, p.Prime → 5≤p → p∣r → ∃ (z:QuadraticAlgebra ℤ (-1) (-1)) (u v:ℕ),
    U+V=u^p ∧ N=(u*v)^p ∧ z.norm=(v:ℤ) ∧ 2*(z^p).re-(z^p).im=(u:ℤ)^p ∧
    (let T := 2*z.re-z.im
     let F := (u:ℤ)^2-T*u+v
     (∀ ℓ t:ℕ, ℓ.Prime → U+V=ℓ^t → (T=1 ∨ T= -1) ∧ 0<2*(u:ℤ)-T ∧ ∀ h:ℕ, 3≤h → Odd h → ∀ a:ℕ, 2*(u:ℤ)-T≠(a:ℤ)^h) ∧
     (¬p∣v → ∃ (d:ℕ) (w h:QuadraticAlgebra ℤ (-1) (-1)), F=(d:ℤ)^p ∧ w^p=u-z ∧ w.norm=(d:ℤ) ∧ 1<w.norm ∧ w.norm<z.norm ∧ (w^p).im= -z.im ∧
        star z=w*h ∧ h^p=∑ i∈Finset.range p,(u:QuadraticAlgebra ℤ (-1) (-1))^i*z^(p-1-i) ∧ 1<h.norm ∧ w.norm.natAbs.Coprime h.norm.natAbs ∧ w.norm.natAbs*h.norm.natAbs=v ∧ IsRelPrime w h ∧
        (v.primeFactors.card=2 → ∃ s q:ℕ, s.Prime ∧ q.Prime ∧ s≠q ∧ w.norm.natAbs=s^(v.factorization s) ∧ h.norm.natAbs=q^(v.factorization q))) ∧
     (p∣v → ∃ (d:ℕ) (π w:QuadraticAlgebra ℤ (-1) (-1)), F=(p:ℤ)^(p-1)*(d:ℤ)^p ∧ F.natAbs.factorization p+1=p*v.factorization p ∧
        π.norm=(p:ℤ) ∧ π∣u-z ∧ w^p=π*(u-z) ∧ 0<d ∧ w.norm=(p:ℤ)*d ∧ 0<w.norm ∧ w.norm<z.norm ∧ 3∣p-1 ∧ Prime π ∧ π*star π=p)))) →
    ∃ p ∈ N.primeFactors, 7<p ∧ ¬r ∣ N.factorization p

theorem cube_pos {x i U:ℕ} (xp : 0<x) (eq : x^i=U^3) : 0<U := by
  have pos := Nat.pow_pos xp (n:=i)
  rw [eq] at pos
  by_contra! hz
  simp [Nat.le_zero.mp hz] at pos

theorem residual_iff (signature : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3.H2 := by
  classical
  constructor
  · intro residual a b i j r
    dsimp only
    intro ha hb hc co hi hj hr ij cp size ord parity mc mr small prior
    by_contra absent
    apply absent
    refine residual a b i j r ha hb hc co hi hj hr ij cp size ord parity mc mr small ?_
    intro U V au bv nr
    obtain ⟨budget,pair,exps,_⟩ := prior U V au bv nr
    refine ⟨budget,pair,exps,?_⟩
    have rg : 3≤r := by
      rcases hr with h|⟨prime,m,hm⟩
      · omega
      · have := prime.two_le
        omega
    have cop := (co.pow_left i).pow_right j
    rw [au,bv,Nat.coprime_pow_left_iff (by decide : 0<3),Nat.coprime_pow_right_iff (by decide : 0<3)] at cop
    have mark := signature U V r (cube_pos ha au) (cube_pos hb bv) cop rg nr
    dsimp only at mark
    rw [←au,←bv] at mark
    rcases mark with ⟨q,hit,bad,_⟩|ok
    · have high : 7<q := by by_contra! lo; exact bad (small q hit lo)
      exact (absent ⟨q,hit,high,bad⟩).elim
    · exact ok
  · intro residual a b i j r
    dsimp only
    intro ha hb hc co hi hj hr ij cp size ord parity mc mr small strong
    apply residual a b i j r ha hb hc co hi hj hr ij cp size ord parity mc mr small
    intro U V au bv nr
    obtain ⟨budget,pair,exps,layer⟩ := strong U V au bv nr
    refine ⟨budget,pair,exps,?_⟩
    intro p pp pg pr
    obtain ⟨z,u,v,lin,total,zn,tz,_,good,bad⟩ := layer p pp pg pr
    refine ⟨z,u,v,lin,total,zn,tz,?_,?_⟩
    · intro nv
      obtain ⟨d,w,_,fd,wp,wn,pos,drop,im,_⟩ := good nv
      exact ⟨d,w,fd,wp,wn,by omega,drop,im⟩
    · intro pv
      obtain ⟨d,_,_,fd,order,_⟩ := bad pv
      exact ⟨d,fd,order⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3.H2 := fun signature => (residual_iff signature).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R3_H2_R2
