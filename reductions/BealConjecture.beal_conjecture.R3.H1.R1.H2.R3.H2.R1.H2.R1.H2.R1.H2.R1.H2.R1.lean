import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The only perfect power on the primitive cubic ray with linear factor
a power of three is nine, arising at the unordered pair one and two. -/
namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := (∀ U V t C r : ℕ, 0<U → 0<V → U.Coprime V → U+V=3^t → 2≤r →
    (U^3+V^3=C^r ↔ t=1 ∧ r=2 ∧ C=3 ∧ ((U=1 ∧ V=2) ∨ (U=2 ∧ V=1)))) ∧
    (∀ U V C r p t M : ℕ, 0<U → 0<V → U.Coprime V → 1≤t → U+V=3^t*M → 0<r →
      U^3+V^3=C^r → p.Prime → 5≤p → p∣r → (3*(3^(t-1))^2)^(p-1)<4^p*M^2)

def H2 : Prop := ∀ a b i j r : ℕ,
  let N := a^i+b^j
  let c := Nat.nthRoot r N
  0<a → 0<b → 0<c → a.Coprime b →
  (∀ U V t W : ℕ, a^i=U^3 → b^j=V^3 → U+V=3^t → (2≤t → N≠3*(U+V)*W^2) ∧ (∀k:ℕ,2≤k → N=W^k → t=1 ∧ k=2 ∧ W=3)) →
  (∀ T∈[a^i,b^j], ∀ x z d p q : ℕ, 0<d → p.Prime → q.Prime → Odd p → p<q → p*q∣d →
    T=x^d → N=z^d → 3≤(N-T).primeFactors.card) →
  (∀ U V C d k : ℕ, Odd d → 3≤d → 3≤k → a^i=U^d → b^j=V^d → N=C^k →
  (U+V).primeFactors.card+d.primeFactorsList.length≤C.primeFactors.card ∧ (d=3 → ∀t M p:ℕ,1≤t → U+V=3^t*M → p.Prime → 5≤p → p∣k → (3*(3^(t-1))^2)^(p-1)<4^p*M^2) ∧ (d.Prime → 8∣U+V → ¬d∣U+V → Even k → d ≡ 1 [MOD 8]) ∧
  (d.Prime → C.primeFactors.card=2 → d∣U+V →
    ∃ q a b : ℕ, q.Prime ∧ d≠q ∧ 0<a ∧ 0<b ∧ C=d^a*q^b ∧ U+V=d^(k*a-1) ∧ 2*d∣q-1 ∧ (d=3 → Odd k ∧ Odd b) ∧
      U^(d-1) ≡ q^(k*b) [MOD U+V] ∧ V^(d-1) ≡ q^(k*b) [MOD U+V] ∧
      (∀ h : ℕ, h≤k*a-1 → h≤padicValNat d (q-1)+padicValNat d (k*b) →
        U^(d-1) ≡ 1 [MOD d^h] ∧ V^(d-1) ≡ 1 [MOD d^h]) ∧
      ((d∣k*b ∨ d^2∣q-1) → U^(d-1) ≡ 1 [MOD d^2] ∧ V^(d-1) ≡ 1 [MOD d^2]) ∧ (let s := padicValNat d (q-1)
  let H := (d-1)*a
  let M := d^((k*a-1)-(s+padicValNat d k))
  let F (T : ℕ) := T^(d-1)
  s*b<H ∧ (¬d∣k → ¬d^2∣q-1 → H ≤ s*M) ∧ ∀ T∈[U,V],
    (F T-1)/d ≡ k*b*((q-1)/d) [MOD d] ∧
    (¬d∣k → ¬d^2∣q-1 → ∀ j : ℕ, (F T-1)/d ≡ k*j*((q-1)/d) [MOD d] → j ≡ b [MOD d]) ∧
    ∀ j : ℕ, (q^(k*j) ≡ F T [MOD U+V] ↔ j ≡ b [MOD M]) ∧
      (H ≤ s*M → s*j<H → (q^(k*j) ≡ F T [MOD U+V] ↔ j=b))))) →
  (i=4 ∨ (i.Prime ∧ Odd i)) → (j=4 ∨ (j.Prime ∧ Odd j)) →
  (r=4 ∨ (r.Prime ∧ Odd r)) → i<j →
  (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
  ((j=4 → i=3) ∧ (i=4 → j.Prime ∧ 5≤j)) →
  ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
  (Even c → (i=4 → b%8=7) ∧ (j=4 → a%8=7) ∧ (Odd i → Odd j → 8∣a+b)) →
  (r=4 → (Even a → Odd j → b%8=1) ∧ (Even b → Odd i → a%8=1)) →
  (∀ p ∈ N.primeFactors, p≤7 → r ∣ N.factorization p) →
  ∃ p ∈ N.primeFactors, 7<p ∧ ¬r ∣ N.factorization p

theorem classify (exclude : ∀ U V t C r : ℕ, 0<U → 0<V → U.Coprime V →
    2≤t → U+V=3^t → 2≤r → U^3+V^3≠C^r)
    (growth : ∀ U V C r p t M : ℕ, 0<U → 0<V → U.Coprime V → 1≤t → U+V=3^t*M → 0<r →
      U^3+V^3=C^r → p.Prime → 5≤p → p∣r → (3*(3^(t-1))^2)^(p-1)<4^p*M^2) : H1 := by
  refine ⟨?_,growth⟩
  intro U V t C r up vp co lf rg
  constructor
  · intro eq
    have small : t<2 := by
      by_contra! large
      exact exclude U V t C r up vp co large lf rg eq
    have first : t=1 := by
      by_contra h
      have z : t=0 := by omega
      simp [z] at lf
      omega
    have three : U+V=3 := by simpa [first] using lf
    have pair : (U=1 ∧ V=2) ∨ (U=2 ∧ V=1) := by omega
    have nine : 9=C^r := by
      rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at eq <;> exact eq
    have f : (9:ℕ).factorization 3=2 := by
      rw [show (9:ℕ)=3^2 by decide,Nat.factorization_pow_self Nat.prime_three]
    have dv : r ∣ 2 := by
      rw [←f,nine,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact dvd_mul_right _ _
    have rr : r=2 := by have := Nat.le_of_dvd (by decide : 0<2) dv; omega
    have cc : C=3 := Nat.pow_left_injective (by decide : (2:ℕ)≠0) (by simpa [rr] using nine.symm)
    exact ⟨first,rr,cc,pair⟩
  · rintro ⟨rfl,rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> decide

theorem root_pos {u U i d : ℕ} (hu : 0<u) (hd : 0<d) (eq : u^i=U^d) : 0<U := by
  have h := Nat.pow_pos hu (n:=i)
  rw [eq] at h
  by_contra! hz
  simp [Nat.le_zero.mp hz,zero_pow hd.ne'] at h

theorem residual_iff (classification : H1) : H2 ↔ OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  constructor <;> intro h x y i j r <;> dsimp only <;> intro hx hy hc co cubic
  · intro mixed mark
    refine h x y i j r hx hy hc co ?_ mixed ?_
    · intro U V t W xu yv lf
      refine ⟨fun tg => cubic U V t W xu yv tg lf,?_⟩
      intro k kg eq
      have uv := (co.pow_left i).pow_right j
      rw [xu,yv,Nat.coprime_pow_left_iff (by decide : 0<3),Nat.coprime_pow_right_iff (by decide : 0<3)] at uv
      obtain ⟨one,two,three,_⟩ := (classification.1 U V t W k (root_pos hx (by decide) xu)
        (root_pos hy (by decide) yv) uv lf kg).mp (by simpa only [xu,yv] using eq)
      exact ⟨one,two,three⟩
    · intro U V C d k od dg kg xu yv eq
      obtain ⟨support,tail⟩ := mark U V C d k od dg kg xu yv eq
      refine ⟨support,?_,tail⟩
      rintro rfl t M p tg lf pp pg pk
      have uv := (co.pow_left i).pow_right j
      rw [xu,yv,Nat.coprime_pow_left_iff od.pos,Nat.coprime_pow_right_iff od.pos] at uv
      exact classification.2 U V C k p t M (root_pos hx od.pos xu) (root_pos hy od.pos yv)
        uv tg lf (by omega) (by simpa only [xu,yv] using eq) pp pg pk
  · intro mixed mark
    refine h x y i j r hx hy hc co ?_ mixed ?_
    · intro U V t W xu yv tg lf
      exact (cubic U V t W xu yv lf).1 tg
    · intro U V C d k od dg kg xu yv eq
      obtain ⟨support,_,tail⟩ := mark U V C d k od dg kg xu yv eq
      exact ⟨support,tail⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := fun classification => (residual_iff classification).mp

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
