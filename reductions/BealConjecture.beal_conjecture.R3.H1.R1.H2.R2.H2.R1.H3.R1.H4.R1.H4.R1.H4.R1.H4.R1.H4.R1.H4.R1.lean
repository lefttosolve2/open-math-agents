import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop := ∀ x y z:ℤ, x≠0 → y≠0 → z≠0 → IsCoprime x y → x^5+y^5≠z^2

def H2 : Prop := ∀ X Y Z i j r:ℕ,
    let m (s k:ℕ):=∃a:ℕ,s=a^k
    let M (a b c:ℕ):=m X a ∧ m Y b ∧ m Z c
    let cut (u v:ℕ):=¬(M u u v ∨ M u v u ∨ M v u u)
    let all (f:ℕ→ℕ→ℕ→Prop):=f X Y Z ∧ f X Z Y ∧ f Y Z X
    let ord (U V W:ℕ):=∀p k:ℕ,p.Prime → 5≤p → m U (p^(k+1)) → m V (p^(k+1)) →
      ∃q:ℕ,q.Prime ∧ q∣W ∧ 2*p^(k+1)∣q-1
    let cub (U V W:ℕ):=m U 3 → m V 3 → m W 5 → W.Coprime 15 ∧ 16584743^5≤W ∧
      ∃p q s:ℕ,p.Prime ∧ q.Prime ∧ s.Prime ∧ p∣W ∧ q∣W ∧ s∣W ∧ p≠q ∧ p≠s ∧ q≠s ∧ (75∣p-1 ∨ 75∣p+1) ∧ 75∣q-1 ∧ 3∣s-1
    let S:=(X*Y).primeFactors.erase 2
    let R:=∏p∈S,p
    let norm (k:ℕ):=k=4 ∨ (k.Prime ∧ Odd k)
    let unit (k:ℕ):=m Z 2 ∨ (k.Prime ∧ r.Prime ∧ k≠2 ∧ r≠2 ∧ (min k r=3 ∨ min k r=5 ∨ min k r=7))
    let chord (U V k:ℕ):=m U 3 → m Z 3 → ¬m V 4 ∧ ¬∃q n:ℕ,q.Prime ∧ Nat.nthRoot k V=q^n
    let cell (U:ℕ):=m U 3 ∨ m U 4
    0<X → 0<Y → X.Coprime Y → X+Y=Z → norm i → norm j → norm r → i<j → M i j r →
    (X=1 → ¬unit j) → (Y=1 → ¬unit i) → chord X Y j → chord Y X i → ¬(cell X ∧ cell Y ∧ cell Z) →
    cut 5 2 → cut 4 5 → cut 4 7 → ¬M 5 5 5 → ¬M 7 7 7 → (M 5 5 2 → ¬5∣Z) → all cub →
    (m X 3 → m Y 3 → ∀ c n:ℕ,3≤n → Z=c^n → 3*n≤(∏q∈c.primeFactors,q)+1) →
    ((X≠Y → ord X Y Z) ∧ ord X Z Y ∧ ord Y Z X) →
    (m X 2 → m Y 2 → ∀n:ℕ,2≤n → m Z n → ArithmeticFunction.cardFactors n≤S.card ∧
      (if Odd n then 4 else 2)*n≤R+1 ∧ (Odd n → n.primeFactors.card≤8 →
        n.divisors.card-1≤S.card ∧ (∏d∈n.divisors.erase 1,(4*d-1))≤R)) → False

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro square residual X Y Z i j r
  dsimp only
  intro hx hy co sum ni nj nr ij m ux uy cx cy cells old5 old7 fifth seventh vsq cub lin ord con
  apply residual X Y Z i j r hx hy co sum ni nj nr ij m ux uy cx cy cells _ old5 old7 fifth seventh vsq cub lin ord con
  have hz:0<Z:=sum ▸ add_pos hx hy
  have cxz:X.Coprime Z:=by simpa [←sum] using co
  have cyz:Y.Coprime Z:=by simpa [←sum,add_comm X Y] using co.symm
  have pos {a d:ℕ} (v:0<a^d) (n:d≠0) : (a:ℤ)≠0 := by
    exact_mod_cast (show a≠0 by rintro rfl; simp [n] at v)
  have cp {a b i j:ℕ} (c:(a^i).Coprime (b^j)) (e:0 < i) (f:0 < j) : IsCoprime (a:ℤ) (b:ℤ) := by
    rw [Nat.coprime_pow_left_iff e,Nat.coprime_pow_right_iff f] at c
    exact c.cast
  rintro (h|h|h)
  · rcases h with ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    exact square a b c (pos hx (by decide)) (pos hy (by decide)) (pos hz (by decide))
      (cp co (by decide) (by decide)) (by exact_mod_cast sum)
  · rcases h with ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    have e:(a:ℤ)^5+(b:ℤ)^2=(c:ℤ)^5 := by exact_mod_cast sum
    exact square c (-a) b (pos hz (by decide)) (neg_ne_zero.mpr (pos hx (by decide))) (pos hy (by decide))
      (cp cxz.symm (by decide) (by decide)).neg_right (by linear_combination -e)
  · rcases h with ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    have e:(a:ℤ)^2+(b:ℤ)^5=(c:ℤ)^5 := by exact_mod_cast sum
    exact square c (-b) a (pos hz (by decide)) (neg_ne_zero.mpr (pos hy (by decide))) (pos hx (by decide))
      (cp cyz.symm (by decide) (by decide)).neg_right (by linear_combination -e)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
