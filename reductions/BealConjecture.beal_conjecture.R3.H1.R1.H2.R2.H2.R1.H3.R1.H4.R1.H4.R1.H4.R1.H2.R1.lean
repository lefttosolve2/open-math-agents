import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1

def H1 : Prop := FermatLastTheoremFor 5

def H2 : Prop := ∀ x y z : ℕ, 0<x → 0<y → 0<z → x.Coprime y →
    x^4+y^4≠z^5 ∧ x^4+z^5≠y^4

def H3 : Prop := ∀ x y z : ℤ, IsCoprime x y → (5:ℤ)∣x+y → z≠0 → x^5+y^5≠z^2

theorem pos_root {a k : ℕ} (p : 0<a^k) (nk : k≠0) : 0<a := by
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h,nk] at p

theorem base_coprime {a b k l : ℕ} (h : (a^k).Coprime (b^l)) (hk : 0<k) (hl : 0<l) :
    a.Coprime b := by rwa [Nat.coprime_pow_left_iff hk,Nat.coprime_pow_right_iff hl] at h

theorem fifth_sum_sq {a b c : ℕ} (five : H3) (co : a.Coprime b) (cp : 0<c)
    (eq : a^5+b^5=c^2) (dv : 5∣c^2) : False := by
  have h : (a:ZMod 5)^5+(b:ZMod 5)^5=0 := by
    rw [←Nat.cast_pow,←Nat.cast_pow,←Nat.cast_add,eq]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have hh := (by decide : ∀ a b : ZMod 5, a^5+b^5=0 → a+b=0) a b h
  have intr : (5:ℤ)∣(a:ℤ)+b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact hh)
  exact five a b c (co.cast (R:=ℤ)) intr (by exact_mod_cast cp.ne') (by exact_mod_cast eq)

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro flt quart fifth X Y Z
  dsimp only
  intro hx hy co sum
  have hz : 0<Z := sum ▸ add_pos hx hy
  have xz : X.Coprime Z := by simpa [←sum] using co
  have yz : Y.Coprime Z := by simpa [←sum,add_comm X Y] using co.symm
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    exact flt a b c (pos_root hx (by decide)).ne' (pos_root hy (by decide)).ne' (pos_root hz (by decide)).ne' sum
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    exact (quart a b c (pos_root hx (by decide)) (pos_root hy (by decide)) (pos_root hz (by decide))
      (base_coprime co (by decide) (by decide))).1 sum
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    exact (quart a c b (pos_root hx (by decide)) (pos_root hz (by decide)) (pos_root hy (by decide))
      (base_coprime xz (by decide) (by decide))).2 sum
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
    exact (quart b c a (pos_root hy (by decide)) (pos_root hz (by decide)) (pos_root hx (by decide))
      (base_coprime yz (by decide) (by decide))).2 ((add_comm ..).trans sum)
  · rintro ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ d
    exact fifth_sum_sq fifth (base_coprime co (by decide) (by decide)) (pos_root hz (by decide)) sum d

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1
