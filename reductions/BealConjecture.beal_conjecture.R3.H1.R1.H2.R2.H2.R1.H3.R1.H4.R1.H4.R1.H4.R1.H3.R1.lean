import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1

def H1 : Prop := ∀ x y z : ℤ, IsCoprime x y → z≠0 → x^3+y^3=z^5 → z.natAbs.Coprime 15

def H2 : Prop := ∀ x y c n : ℕ, 0<x → 0<y → 0<c → x.Coprime y → 3≤n →
    x^3+y^3=c^n → 3*n≤(∏ q∈c.primeFactors, q)+1

theorem base_coprime {a b k l : ℕ} (h : (a^k).Coprime (b^l)) (hk : 0<k) (hl : 0<l) :
    a.Coprime b := by rwa [Nat.coprime_pow_left_iff hk,Nat.coprime_pow_right_iff hl] at h

theorem pos_root {a k : ℕ} (p : 0<a^k) (nk : k≠0) : 0<a := by
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h,nk] at p

theorem five_gap {a b c : ℕ} (primitive : H1) (co : a.Coprime c) (bp : 0<b)
    (eq : a^3+b^5=c^3) : (b^5).Coprime 15 := by
  have ci : IsCoprime (c:ℤ) (-(a:ℤ)) := (co.symm.cast (R:=ℤ)).neg_right
  have hi : (a:ℤ)^3+(b:ℤ)^5=(c:ℤ)^3 := by exact_mod_cast eq
  have bound := primitive c (-(a:ℤ)) b ci (by exact_mod_cast bp.ne') (by linear_combination -hi)
  exact (show b.Coprime 15 by simpa using bound).pow_left 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro fifth bound X Y Z
  dsimp only
  intro hx hy co sum
  have hz : 0<Z := sum ▸ add_pos hx hy
  have xz : X.Coprime Z := by simpa [←sum] using co
  have yz : Y.Coprime Z := by simpa [←sum,add_comm X Y] using co.symm
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    have cp := (base_coprime co (by decide) (by decide)).cast (R:=ℤ)
    have pos := (pos_root hz (by decide)).ne'
    have got := fifth a b c cp (by exact_mod_cast pos) (by exact_mod_cast sum)
    exact (show c.Coprime 15 by simpa using got).pow_left 5
  · rintro ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    exact five_gap fifth (base_coprime xz (by decide) (by decide)) (pos_root hy (by decide)) sum
  · rintro ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    exact five_gap fifth (base_coprime yz (by decide) (by decide)) (pos_root hx (by decide)) ((add_comm ..).trans sum)
  · rintro ⟨a,rfl⟩ ⟨b,rfl⟩ c n n3 rfl
    exact bound a b c n (pos_root hx (by decide)) (pos_root hy (by decide)) (pos_root hz (by omega))
      (base_coprime co (by decide) (by decide)) n3 sum

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1
