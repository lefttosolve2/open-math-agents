import OMAReductions.R_arxiv_2506_03620_R1

/-!
# Carry in the two-generator Popoviciu formula

Credit: @tyagishubham177
-/

open OMA.S_arxiv_2506_03620

theorem OMA.solution : OMA.R_arxiv_2506_03620_R1.H1 := by
  intro a b ha hb h n hn
  let u := Nat.chineseRemainder h n 0
  let v := Nat.chineseRemainder h 0 n
  have hu : u.val < a * b := Nat.chineseRemainder_lt_mul h n 0 ha.ne' hb.ne'
  have hv : v.val < a * b := Nat.chineseRemainder_lt_mul h 0 n ha.ne' hb.ne'
  have hz : u.val + v.val ≡ n [MOD a * b] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul h).mp
    constructor
    · simpa only [add_zero] using u.property.1.add v.property.1
    · simpa only [zero_add] using u.property.2.add v.property.2
  change (n ∈ T a b → u.val + v.val = n) ∧ (n ∉ T a b → u.val + v.val = n + a * b)
  constructor
  · rintro ⟨x, y, he⟩
    have hx : a * x ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a x)
    have hy : b * y ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right b y)
    have hy' : b * y ≡ n [MOD a] := by
      rw [he]
      simpa only [zero_add] using hx.symm.add (Nat.ModEq.refl (b * y))
    have hx' : a * x ≡ n [MOD b] := by
      rw [he]
      simpa only [add_zero] using (Nat.ModEq.refl (a * x)).add hy.symm
    have hyu : b * y = u.val :=
      (Nat.chineseRemainder_modEq_unique h hy' hy).eq_of_lt_of_lt (by omega) hu
    have hxv : a * x = v.val :=
      (Nat.chineseRemainder_modEq_unique h hx hx').eq_of_lt_of_lt (by omega) hv
    omega
  · intro bad
    have hgt : n < u.val + v.val := by
      by_contra! le
      have he := hz.eq_of_lt_of_lt (lt_of_le_of_lt le hn) hn
      obtain ⟨x, hx⟩ := Nat.modEq_zero_iff_dvd.mp v.property.1
      obtain ⟨y, hy⟩ := Nat.modEq_zero_iff_dvd.mp u.property.2
      exact bad ⟨x, y, by omega⟩
    have hlo := hz.symm.add_le_of_lt hgt
    have he : u.val + v.val ≡ n + a * b [MOD a * b] :=
      hz.trans Nat.add_modEq_right.symm
    exact le_antisymm (he.le_of_lt_add (by omega)) hlo
