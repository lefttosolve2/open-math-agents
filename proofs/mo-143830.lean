import OMAStatements.S_mo_143830
import Mathlib

-- mo-143830: norm-one elements of Z[sqrt 2] have even sqrt 2 coefficient, and those form a
-- proper subring; in Z[sqrt 3] the unit 2 + sqrt 3 already gives sqrt 3.

namespace OMA.P_mo_143830

def evenIm : Subring (ℤ√2) where
  carrier := {z | 2 ∣ z.im}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Zsqrtd.im_mul] at *
    exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left ha _)
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Zsqrtd.im_add] at *
    exact dvd_add ha hb
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Zsqrtd.im_neg] at *
    exact (dvd_neg).mpr ha

lemma norm_one_even (z : ℤ√2) (h : Zsqrtd.norm z = 1) : 2 ∣ z.im := by
  rw [Zsqrtd.norm_def] at h
  have h' : z.re * z.re - 2 * z.im * z.im = 1 := by linarith
  have hr : z.re % 8 = 1 ∨ z.re % 8 = 3 ∨ z.re % 8 = 5 ∨ z.re % 8 = 7 ∨ z.re % 8 = 0 ∨
      z.re % 8 = 2 ∨ z.re % 8 = 4 ∨ z.re % 8 = 6 := by omega
  have hi : z.im % 4 = 0 ∨ z.im % 4 = 1 ∨ z.im % 4 = 2 ∨ z.im % 4 = 3 := by omega
  have key : (z.re * z.re - 2 * z.im * z.im) % 8 = 1 := by rw [h']; norm_num
  rcases hi with hi | hi | hi | hi
  · omega
  · exfalso
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;>
    · have := key
      rw [Int.sub_emod, Int.mul_emod, Int.mul_emod (2 * z.im), Int.mul_emod 2 z.im] at this
      have e : z.im % 8 = 1 ∨ z.im % 8 = 5 := by omega
      rcases e with e | e <;> rw [hr, e] at this <;> norm_num at this
  · omega
  · exfalso
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;>
    · have := key
      rw [Int.sub_emod, Int.mul_emod, Int.mul_emod (2 * z.im), Int.mul_emod 2 z.im] at this
      have e : z.im % 8 = 3 ∨ z.im % 8 = 7 := by omega
      rcases e with e | e <;> rw [hr, e] at this <;> norm_num at this

end OMA.P_mo_143830

theorem OMA.solution : type_of% @OMA.S_mo_143830.main := by
  constructor
  · intro htop
    have hle : Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} ≤ OMA.P_mo_143830.evenIm :=
      Subring.closure_le.mpr (by intro z hz; exact OMA.P_mo_143830.norm_one_even z hz)
    rw [htop] at hle
    have : (Zsqrtd.sqrtd : ℤ√2) ∈ OMA.P_mo_143830.evenIm := hle (Subring.mem_top _)
    change (2 : ℤ) ∣ (Zsqrtd.sqrtd : ℤ√2).im at this
    simp at this
  · rw [eq_top_iff]
    intro z _
    set R := Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1}
    have hu : (⟨2, 1⟩ : ℤ√3) ∈ R := Subring.subset_closure (by
      simp [Zsqrtd.norm_def])
    have hs : (Zsqrtd.sqrtd : ℤ√3) ∈ R := by
      have e : (Zsqrtd.sqrtd : ℤ√3) = (⟨2, 1⟩ : ℤ√3) - 2 := by
        ext <;> simp
      rw [e]
      exact R.sub_mem hu (natCast_mem R 2)
    have e : z = (z.re : ℤ√3) + (z.im : ℤ√3) * Zsqrtd.sqrtd := by
      ext <;> simp
    rw [e]
    exact R.add_mem (intCast_mem R _) (R.mul_mem (intCast_mem R _) hs)
