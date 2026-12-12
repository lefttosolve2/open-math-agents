import OMAReductions.R_oeis_a392667_R1_H2_R1

namespace A392667ResidueBound

open OMA.S_oeis_a392667

private def folded (d : ℕ) (x : ℤ) : ℤ :=
  min (x % (d : ℤ)) ((d : ℤ)-1-x % (d : ℤ))

private theorem folded_nonneg {d : ℕ} (hd : 0 < d) (x : ℤ) : 0 ≤ folded d x := by
  have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
  have h0 := Int.emod_nonneg x (ne_of_gt hd')
  have hd := Int.emod_lt_of_pos x hd'
  exact le_min h0 (by omega)

private theorem folded_bound {d : ℕ} (hd : 0 < d) (x : ℤ) :
    (folded d x).toNat < (d+1)/2 := by
  have h0 := folded_nonneg hd x
  have hleft := min_le_left (x % (d : ℤ)) ((d : ℤ)-1-x % (d : ℤ))
  have hright := min_le_right (x % (d : ℤ)) ((d : ℤ)-1-x % (d : ℤ))
  change folded d x ≤ _ at hleft hright
  omega

private theorem folded_value (d : ℕ) (x : ℤ) :
    x*(x+1) ≡ folded d x*(folded d x+1) [ZMOD (d : ℤ)] := by
  let r := x % (d : ℤ)
  let s := (d : ℤ)-1-r
  have hr : x ≡ r [ZMOD (d : ℤ)] := (Int.mod_modEq x d).symm
  have hp : x*(x+1) ≡ r*(r+1) [ZMOD (d : ℤ)] := hr.mul (hr.add (Int.ModEq.refl 1))
  have hs : s ≡ -1-r [ZMOD (d : ℤ)] := by
    change (d : ℤ)-1-r ≡ -1-r [ZMOD (d : ℤ)]
    rw [show (d : ℤ)-1-r = (-1-r)+(d : ℤ)*1 by ring, Int.add_modulus_mul_modEq_iff]
  have hf : s*(s+1) ≡ r*(r+1) [ZMOD (d : ℤ)] := by
    have h := hs.mul (hs.add (Int.ModEq.refl 1))
    rwa [show (-1-r)*(-1-r+1) = r*(r+1) by ring] at h
  change x*(x+1) ≡ min r s*(min r s+1) [ZMOD (d : ℤ)]
  rcases le_total r s with h | h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]
    exact hp.trans hf.symm

private theorem folded_collision {d : ℕ} (hd : 0 < d) {i j : ℕ}
    (h : (folded d (tau i-1)).toNat = (folded d (tau j-1)).toNat) :
    c i ≡ c j [ZMOD (d : ℤ)] := by
  have hi := folded_nonneg hd (tau i-1)
  have hj := folded_nonneg hd (tau j-1)
  have he : folded d (tau i-1) = folded d (tau j-1) := by omega
  have hci (k : ℕ) : c k = (tau k-1)*(tau k-1+1) := by unfold c; ring
  rw [hci i, hci j]
  exact (folded_value d _).trans (he ▸ (folded_value d _).symm)

theorem solution : OMA.R_oeis_a392667_R1_H2_R1.H1 := by
  intro n d e hd he hc h
  let r (m : ℕ) (i : Fin n) := folded m (tau (i.val+1)-1)
  let f (i : Fin n) : Fin ((d+1)/2) × Fin ((e+1)/2) :=
    (⟨(r d i).toNat, folded_bound hd _⟩, ⟨(r e i).toNat, folded_bound he _⟩)
  have inj : Function.Injective f := by
    intro i j hij
    have hD : (r d i).toNat = (r d j).toNat := congrArg (fun p => p.1.val) hij
    have hE : (r e i).toNat = (r e j).toNat := congrArg (fun p => p.2.val) hij
    have hC : (d : ℤ).natAbs.Coprime (e : ℤ).natAbs := by simpa using hc
    have hm : c (i.val+1) ≡ c (j.val+1) [ZMOD (d*e : ℕ)] := by
      rw [Nat.cast_mul]
      exact (Int.modEq_and_modEq_iff_modEq_mul hC).mp
        ⟨folded_collision hd hD, folded_collision he hE⟩
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hl | he | hg
    · exact (h.2 _ _ (by omega) (by omega) (by have := j.isLt; omega) hm).elim
    · exact he
    · exact (h.2 _ _ (by omega) (by omega) (by have := i.isLt; omega) hm.symm).elim
  simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_le_of_injective f inj

end A392667ResidueBound

theorem OMA.solution : OMA.R_oeis_a392667_R1_H2_R1.H1 :=
  A392667ResidueBound.solution
