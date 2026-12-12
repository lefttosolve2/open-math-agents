import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

def H1 : Prop := ∀a b c:ℕ, 0<a → 0<b → a.Coprime b → a^4+b^4≠c^7

def H2 : Prop := ∀x y:ℤ, ∀z:ℕ, x≠0 → y≠0 → 0<z → IsCoprime x y → x^3+y^3=(z:ℤ)^5 →
    ∃p q s:ℕ, p.Prime ∧ q.Prime ∧ s.Prime ∧ p∣z ∧ q∣z ∧ s∣z ∧
      p≠q ∧ p≠s ∧ q≠s ∧ (75∣p-1 ∨ 75∣p+1) ∧ 75∣q-1 ∧ 3∣s-1

theorem mark_support (h:H2) {x y:ℤ} {z:ℕ} (xn:x≠0) (yn:y≠0) (zp:0<z)
    (cp:IsCoprime x y) (eq:x^3+y^3=(z:ℤ)^5) :
    ∃p q s:ℕ, p.Prime ∧ q.Prime ∧ s.Prime ∧ p∣z^5 ∧ q∣z^5 ∧ s∣z^5 ∧
      p≠q ∧ p≠s ∧ q≠s ∧ (75∣p-1 ∨ 75∣p+1) ∧ 75∣q-1 ∧ 3∣s-1 := by
  obtain ⟨p,q,s,pp,qq,ss,pz,qz,sz,rest⟩ := h x y z xn yn zp cp eq
  exact ⟨p,q,s,pp,qq,ss,dvd_pow pz (by decide),dvd_pow qz (by decide),dvd_pow sz (by decide),rest⟩

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro quart three X Y Z
  dsimp only
  intro hx hy co sum
  have hz : 0<Z := sum ▸ add_pos hx hy
  have cx : X.Coprime Z := by simpa [←sum] using co
  have cy : Y.Coprime Z := by simpa [←sum,add_comm X Y] using co.symm
  have pos {t d:ℕ} (v:0<t^d) (d0:d≠0) : 0<t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h,d0] at v
  have prim {a b i j:ℕ} (c:(a^i).Coprime (b^j)) (e:0 < i) (f:0 < j) : a.Coprime b := by
    rwa [Nat.coprime_pow_left_iff e,Nat.coprime_pow_right_iff f] at c
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    exact quart a b c (pos hx (by decide)) (pos hy (by decide)) (prim co (by decide) (by decide)) sum
  · rintro ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    apply mark_support (x:=(a:ℤ)) (y:=(b:ℤ)) three
      (by exact_mod_cast (pos hx (by decide)).ne') (by exact_mod_cast (pos hy (by decide)).ne') (pos hz (by decide))
      ((prim co (by decide) (by decide)).cast (R:=ℤ))
    exact_mod_cast sum
  · rintro ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    have he : (a:ℤ)^3+(b:ℤ)^5=(c:ℤ)^3 := by exact_mod_cast sum
    exact mark_support (x:=(c:ℤ)) (y:=-(a:ℤ)) three
      (by exact_mod_cast (pos hz (by decide)).ne') (neg_ne_zero.mpr (by exact_mod_cast (pos hx (by decide)).ne'))
      (pos hy (by decide)) ((prim cx.symm (by decide) (by decide)).cast (R:=ℤ)).neg_right (by linear_combination -he)
  · rintro ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    have he : (a:ℤ)^5+(b:ℤ)^3=(c:ℤ)^3 := by exact_mod_cast sum
    exact mark_support (x:=(c:ℤ)) (y:=-(b:ℤ)) three
      (by exact_mod_cast (pos hz (by decide)).ne') (neg_ne_zero.mpr (by exact_mod_cast (pos hy (by decide)).ne'))
      (pos hx (by decide)) ((prim cy.symm (by decide) (by decide)).cast (R:=ℤ)).neg_right (by linear_combination -he)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
