import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! An output with two prime divisors forces its linear and cyclotomic
factors into specific prime powers, including the ramification at the index. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ U V C d k : ℕ, 0<U → 0<V → U.Coprime V → d.Prime → Odd d →
    3≤d → 3≤k → U^d+V^d=C^k → C.primeFactors.card=2 → let L:=U+V
    let g:=L.gcd d
    ∃p q a b:ℕ,p.Prime ∧ q.Prime ∧ p≠q ∧ 0<a ∧ 0<b ∧ C=p^a*q^b ∧ L*g=p^(k*a) ∧ (U^d+V^d)/L=g*q^(k*b) ∧ 2*d∣q-1

def H2 : Prop := ∀ X Y Z i j r:ℕ,
  let m (s k:ℕ):=∃w : ZMod (s^2), (s : ZMod (s^2)) = w^k
  let M (a b c:ℕ):=∃ t : ℕ,t < (X*Y*Z)^2∧t^a ≡ X [MOD X^2]∧t^b ≡ Y [MOD Y^2]∧t^c ≡ Z [MOD Z^2]
  let cut (u v:ℕ):=¬(M u u v∨M u v u∨M v u u)
  let all (f:ℕ→ℕ→ℕ→Prop):=f X Y Z∧f X Z Y∧f Y Z X
  let ord (U V W:ℕ):=∀p k:ℕ,p.Prime→5≤p→m U (p^(k+1))→m V (p^(k+1)) →
    ∃q:ℕ,q.Prime∧q∣W∧2*p^(k+1)∣q-1
  let cub (U V W:ℕ):=m U 3→m V 3→m W 5→W.Coprime 15∧(42427811839^5≤W∧26001250^3∣U*V)∧Odd W∧((W:ZMod 125)^4=1∧(625^3∣U∨625^3∣V))∧(∀q:ℕ,q.Prime→q∣W→25∣q^4-1) ∧
    ∃p q s:ℕ,p.Prime∧q.Prime∧s.Prime∧p∣W∧q∣W∧s∣W∧p≠q∧p≠s∧q≠s∧(75∣p-1∨75∣p+1)∧75∣q-1∧3∣s-1
  let S:=(X*Y).primeFactors.erase 2
  let R:=∏p∈S,p
  let norm (k:ℕ):=k=4∨(k.Prime∧Odd k)
  let unit (k:ℕ):=m Z 2∨(k.Prime∧r.Prime∧k≠2∧r≠2∧(min k r=3∨min k r=5∨min k r=7))
  let chord (U V k:ℕ):=m U 3→m Z 3→¬m V 4∧¬∃q n:ℕ,q.Prime∧Nat.nthRoot k V=q^n
  let cell (U:ℕ):=m U 3∨m U 4
  0<X→0<Y→X.Coprime Y→X+Y=Z→(∀d k U V C:ℕ,3≤d→Odd d→3≤k→X=U^d→Y=V^d→Z=C^k→let n:=C.primeFactors.card; n≤2→d.Prime∧(n=2→let L:=U+V
    let g:=L.gcd d
    ∃p q a b:ℕ,p.Prime∧q.Prime∧p≠q∧0<a∧0<b∧C=p^a*q^b∧L*g=p^(k*a)∧(U^d+V^d)/L=g*q^(k*b)∧2*d∣q-1))→(∀ d k U V C : ℕ,1<d→Odd d→Squarefree d→3≤k→X=U^d→Y=V^d→Z=C^k →
    let L := U+V
    let g := L.gcd d
    (∏ p ∈ L.primeFactors, p)^(k-1) ∣ L∧¬Squarefree L ∧
    ∃ w t : ℕ,L=g^(k-1)*w^k∧Z=L*(g*t^k)∧C=g*w*t∧L.Coprime t)→norm i→norm j→norm r→i<j→M i j r→7^7 * (∏ p ∈ (X*Y*Z).primeFactors, p)^12 < 3^3 * 4^4 * Z^11 →
  (X=1→¬unit j)→(Y=1→¬unit i)→chord X Y j→chord Y X i→¬(cell X∧cell Y∧cell Z) →
  cut 5 2→cut 4 5→cut 4 7→¬M 5 5 5→¬M 7 7 7→(M 5 5 2→¬5∣Z)→all cub →
  (m X 3→m Y 3→∀ c n:ℕ,3≤n→Z=c^n→3*n≤(∏q∈c.primeFactors,q)+1) →
  ((X≠Y→ ord X Y Z)∧ord X Z Y∧ord Y Z X) →
  (m X 2→m Y 2→∀n:ℕ,2≤n→m Z n→ArithmeticFunction.cardFactors n≤S.card ∧
    (if Odd n then 4 else 2)*n≤R+1∧(Odd n→n.primeFactors.card≤8 →
      n.divisors.card-1≤S.card∧(∏d∈n.divisors.erase 1,(4*d-1))≤R))→False

theorem residual_iff (splitTwo : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  constructor <;> intro h X Y Z i j r <;> dsimp only <;> intro hx hy co sum
  · intro primeMark
    refine h X Y Z i j r hx hy co sum ?_
    intro d k U V C dg od kg xu yv zc
    dsimp only
    intro small
    have dp := primeMark d k U V C dg od kg xu yv zc small
    refine ⟨dp, fun pair => ?_⟩
    subst X
    subst Y
    subst Z
    have up : 0<U := by
      by_contra! hz
      simp [Nat.le_zero.mp hz, zero_pow od.pos.ne'] at hx
    have vp : 0<V := by
      by_contra! hz
      simp [Nat.le_zero.mp hz, zero_pow od.pos.ne'] at hy
    have uv : U.Coprime V := by
      simpa only [Nat.coprime_pow_left_iff od.pos,Nat.coprime_pow_right_iff od.pos] using co
    exact splitTwo U V C d k up vp uv dp od dg kg sum pair
  · intro jointMark
    refine h X Y Z i j r hx hy co sum ?_
    intro d k U V C dg od kg xu yv zc small
    exact (jointMark d k U V C dg od kg xu yv zc small).1

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := fun splitTwo => (residual_iff splitTwo).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
