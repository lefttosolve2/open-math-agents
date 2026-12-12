import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop := ∀a b c:ℕ, 0<a → 0<b → a.Coprime b →
    (a^7+b^7≠c^7) ∧ (0<c → b^4+c^7≠a^4)

def H2 : Prop := ∀a b c n:ℕ, 0<a → 0<b → a.Coprime b → 2≤n →
    a^2+b^2=c^n → Odd n → n.primeFactors.card≤8 →
    let S:=(a*b).primeFactors.erase 2
    n.divisors.card-1≤S.card ∧ (∏ d∈n.divisors.erase 1, (4*d-1))≤∏p∈S,p

def H3 : Prop := ∀x y:ℤ, ∀z:ℕ, x≠0 → y≠0 → 0<z → IsCoprime x y →
    x^3+y^3=(z:ℤ)^5 → 16584743≤z

def H4 : Prop := ∀ X Y Z i j r:ℕ,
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
    cut 4 5 → cut 4 7 → ¬M 5 5 5 → ¬M 7 7 7 → (M 5 5 2 → ¬5∣Z) → all cub →
    (m X 3 → m Y 3 → ∀ c n:ℕ,3≤n → Z=c^n → 3*n≤(∏q∈c.primeFactors,q)+1) →
    ((X≠Y → ord X Y Z) ∧ ord X Z Y ∧ ord Y Z X) →
    (m X 2 → m Y 2 → ∀n:ℕ,2≤n → m Z n → ArithmeticFunction.cardFactors n≤S.card ∧
      (if Odd n then 4 else 2)*n≤R+1 ∧ (Odd n → n.primeFactors.card≤8 →
        n.divisors.card-1≤S.card ∧ (∏d∈n.divisors.erase 1,(4*d-1))≤R)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro seven con conductor residual X Y Z i j r
  dsimp only
  intro hx hy co sum ni nj nr ij mx my mz ux uy cx cy cell fifth cub ord sq low
  have hz : 0<Z := sum ▸ add_pos hx hy
  have cxz : X.Coprime Z := by simpa [←sum] using co
  have cyz : Y.Coprime Z := by simpa [←sum,add_comm X Y] using co.symm
  have pos {t d:ℕ} (v:0<t^d) (d0:d≠0) : 0<t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h,d0] at v
  have prim {a b i j:ℕ} (c:(a^i).Coprime (b^j)) (e:0 < i) (f:0 < j) : a.Coprime b := by
    rwa [Nat.coprime_pow_left_iff e,Nat.coprime_pow_right_iff f] at c
  have power_bound {x y:ℤ} {z:ℕ} (xn:x≠0) (yn:y≠0) (zp:0<z) (cp:IsCoprime x y) (eq:x^3+y^3=(z:ℤ)^5) :
      (16584743:ℕ)^5≤z^5 := Nat.pow_le_pow_left (conductor x y z xn yn zp cp eq) _
  apply residual X Y Z i j r hx hy co sum ni nj nr ij ⟨mx,my,mz⟩ ux uy cx cy cell
  · exact fun h => h.elim fifth.2.1 (fun z => z.elim fifth.2.2.1 fifth.2.2.2.1)
  · rintro (h|h|h)
    · exact low.1 h
    · rcases h with ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
      exact (seven c a b (pos hz (by decide)) (pos hx (by decide)) (prim cxz.symm (by decide) (by decide))).2 (pos hy (by decide)) sum
    · rcases h with ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
      exact (seven c b a (pos hz (by decide)) (pos hy (by decide)) (prim cyz.symm (by decide) (by decide))).2 (pos hx (by decide)) ((add_comm ..).trans sum)
  · exact fifth.1
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    exact (seven a b c (pos hx (by decide)) (pos hy (by decide)) (prim co (by decide) (by decide))).1 sum
  · exact fun h => fifth.2.2.2.2 h.1 h.2.1 h.2.2
  · constructor
    · rintro A B C; refine ⟨cub.1 A B C,?_,low.2.1 A B C⟩
      rcases A with ⟨a,rfl⟩; rcases B with ⟨b,rfl⟩; rcases C with ⟨c,rfl⟩
      apply power_bound (x:=(a:ℤ)) (y:=(b:ℤ)) (by exact_mod_cast (pos hx (by decide)).ne')
        (by exact_mod_cast (pos hy (by decide)).ne') (pos hz (by decide)) ((prim co (by decide) (by decide)).cast (R:=ℤ))
      exact_mod_cast sum
    constructor
    · rintro A C B; refine ⟨cub.2.1 A B C,?_,low.2.2.1 A B C⟩
      rcases A with ⟨a,rfl⟩; rcases B with ⟨b,rfl⟩; rcases C with ⟨c,rfl⟩
      apply power_bound (x:=(c:ℤ)) (y:=-(a:ℤ)) (by exact_mod_cast (pos hz (by decide)).ne')
        (neg_ne_zero.mpr (by exact_mod_cast (pos hx (by decide)).ne')) (pos hy (by decide))
        ((prim cxz.symm (by decide) (by decide)).cast (R:=ℤ)).neg_right
      have e : (a:ℤ)^3+(b:ℤ)^5=(c:ℤ)^3 := by exact_mod_cast sum
      linear_combination -e
    · rintro B C A; refine ⟨cub.2.2.1 A B C,?_,low.2.2.2 A B C⟩
      rcases A with ⟨a,rfl⟩; rcases B with ⟨b,rfl⟩; rcases C with ⟨c,rfl⟩
      apply power_bound (x:=(c:ℤ)) (y:=-(b:ℤ)) (by exact_mod_cast (pos hz (by decide)).ne')
        (neg_ne_zero.mpr (by exact_mod_cast (pos hy (by decide)).ne')) (pos hx (by decide))
        ((prim cyz.symm (by decide) (by decide)).cast (R:=ℤ)).neg_right
      have e : (a:ℤ)^5+(b:ℤ)^3=(c:ℤ)^3 := by exact_mod_cast sum
      linear_combination -e
  · exact cub.2.2.2
  · exact ord
  · intro A B n n2 C
    obtain ⟨s,t⟩:=sq A B n n2 C
    refine ⟨s,t,?_⟩
    rcases A with ⟨a,rfl⟩; rcases B with ⟨b,rfl⟩; rcases C with ⟨c,rfl⟩
    intro odd hi
    simpa [←mul_pow,Nat.primeFactors_pow] using
      con a b c n (pos hx (by decide)) (pos hy (by decide)) (prim co (by decide) (by decide)) n2 sum odd hi

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
