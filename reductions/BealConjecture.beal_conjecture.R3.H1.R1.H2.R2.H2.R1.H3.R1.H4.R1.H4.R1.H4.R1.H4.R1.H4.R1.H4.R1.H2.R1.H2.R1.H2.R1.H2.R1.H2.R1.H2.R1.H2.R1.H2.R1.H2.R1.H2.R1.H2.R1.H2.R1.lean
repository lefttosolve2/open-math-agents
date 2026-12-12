import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Each odd prime factor of a common exponent, counted with multiplicity,
forces an additional prime divisor of the base on the opposite chord. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop := ∀ x z b d r : ℕ, 0<x → x<z → z.Coprime x → Odd d → 0<r →
    x^d+b^r=z^d → (z-x).primeFactors.card+cardFactors d≤b.primeFactors.card

def H2 : Prop := ∀ X Y Z i j r:ℕ,
  let ω (n:ℕ):=n.primeFactors.card
  let m (s k:ℕ):=∃w : ZMod (s^2), (s : ZMod (s^2)) = w^k
  let M (a b c:ℕ):=∃ t:ℕ,t < (X*Y*Z)^2∧t^a ≡ X [MOD X^2]∧t^b ≡ Y [MOD Y^2]∧t^c ≡ Z [MOD Z^2]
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
  0<X→0<Y→X.Coprime Y→X+Y=Z→(∀u∈[X,Y],∀x z d:ℕ,Odd d→u=x^d→Z=z^d→ω (z-x)+cardFactors d≤ω (Z-u))→(∀d k U V C:ℕ,3≤d→Odd d→3≤k→X=U^d→Y=V^d→Z=C^k→let n:=ω C; n≤2→d.Prime∧(n=2→let L:=U+V
    let g:=L.gcd d
    ∃p q a b:ℕ,p.Prime∧q.Prime∧p≠q∧0<a∧0<b∧C=p^a*q^b∧L*g=p^(k*a)∧(U^d+V^d)/L=g*q^(k*b)∧2*d∣q-1))→(∀ d k U V C:ℕ,1<d→Odd d→Squarefree d→3≤k→X=U^d→Y=V^d→Z=C^k →
    let L := U+V
    let g := L.gcd d
    (∏ p∈L.primeFactors, p)^(k-1) ∣ L∧¬Squarefree L ∧
    ∃ w t:ℕ,L=g^(k-1)*w^k∧Z=L*(g*t^k)∧C=g*w*t∧L.Coprime t)→norm i→norm j→norm r→i<j→M i j r→7^7*(∏ p∈(X*Y*Z).primeFactors, p)^12 < 3^3*4^4*Z^11 →
  (X=1→¬unit j)→(Y=1→¬unit i)→chord X Y j→chord Y X i→¬(cell X∧cell Y∧cell Z) →
  cut 5 2→cut 4 5→cut 4 7→¬M 5 5 5→¬M 7 7 7→(M 5 5 2→¬5∣Z)→all cub →
  (m X 3→m Y 3→∀ c n:ℕ,3≤n→Z=c^n→3*n≤(∏q∈c.primeFactors,q)+1) →
  ((X≠Y→ ord X Y Z)∧ord X Z Y∧ord Y Z X) →
  (m X 2→m Y 2→∀n:ℕ,2≤n→m Z n→cardFactors n≤S.card ∧
    (if Odd n then 4 else 2)*n≤R+1∧(Odd n→ω n≤8 →
      n.divisors.card-1≤S.card∧(∏d∈n.divisors.erase 1,(4*d-1))≤R))→False

theorem coordinate (bound : H1) {u v Z : ℕ} (hu : 0<u) (hv : 0<v)
    (co : u.Coprime v) (sum : u+v=Z) (x z d : ℕ) (odd : Odd d)
    (xu : u=x^d) (zz : Z=z^d) :
    (z-x).primeFactors.card+cardFactors d≤(Z-u).primeFactors.card := by
  have hx : 0<x := by
    by_contra! hz
    simp [Nat.le_zero.mp hz,zero_pow odd.pos.ne'] at xu
    omega
  have xz : x<z := by
    by_contra! ge
    have := Nat.pow_le_pow_left ge d
    omega
  have cop : Z.Coprime u := sum ▸ (Nat.coprime_self_add_right.mpr co).symm
  rw [zz,xu,Nat.coprime_pow_left_iff odd.pos,Nat.coprime_pow_right_iff odd.pos] at cop
  have he : x^d+v^1=z^d := by simpa only [pow_one,←xu,←zz] using sum
  simpa only [show Z-u=v by omega] using bound x z v d 1 hx xz cop odd (by decide) he

theorem residual_iff (bound : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  constructor <;> intro h X Y Z i j r <;> dsimp only <;> intro hx hy co sum
  · refine h X Y Z i j r hx hy co sum ?_
    intro u mem x z d odd xu zz
    rcases (by simpa using mem : u=X ∨ u=Y) with rfl|rfl
    · exact coordinate bound hx hy co sum x z d odd xu zz
    · exact coordinate bound hy hx co.symm ((Nat.add_comm _ _).trans sum) x z d odd xu zz
  · intro _
    exact h X Y Z i j r hx hy co sum

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := fun bound => (residual_iff bound).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
