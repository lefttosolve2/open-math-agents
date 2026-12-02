import OMAStatements.S_mo_143830
import Mathlib

namespace OMA.S_mo_143830

private def evenImSubring : Subring (ℤ√2) where
  carrier := {z : ℤ√2 | Even z.im}
  mul_mem' := by
    rintro x y ⟨k, hk⟩ ⟨m, hm⟩
    change Even (x.re * y.im + x.im * y.re)
    refine ⟨x.re * m + k * y.re, ?_⟩
    rw [hk, hm]; ring
  one_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨m, hm⟩
    change Even (x.im + y.im)
    exact ⟨k + m, by rw [hk, hm]; ring⟩
  zero_mem' := ⟨0, rfl⟩
  neg_mem' := by
    rintro x ⟨k, hk⟩
    change Even (-x.im)
    exact ⟨-k, by rw [hk]; ring⟩

private lemma norm_one_even_im {z : ℤ√2} (hz : Zsqrtd.norm z = 1) : Even z.im := by
  have h : z.re * z.re - 2 * z.im * z.im = 1 := by
    simpa [Zsqrtd.norm, mul_assoc] using hz
  rcases Int.even_or_odd z.im with hev | ⟨m, hm⟩
  · exact hev
  · exfalso
    rcases Int.even_or_odd z.re with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h4 : z.re * z.re - 2 * z.im * z.im = 4 * (k * k - 2 * m * m - 2 * m) - 2 := by
        rw [hk, hm]; ring
      omega
    · have h4 : z.re * z.re - 2 * z.im * z.im = 4 * (k * k + k - 2 * m * m - 2 * m) - 1 := by
        rw [hk, hm]; ring
      omega

private theorem main_proof :
    Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} ≠ ⊤ ∧
      Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} = ⊤ := by
  constructor
  · intro htop
    have hle : Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} ≤ evenImSubring := by
      rw [Subring.closure_le]
      intro z hz
      exact norm_one_even_im hz
    have hmem : (⟨0, 1⟩ : ℤ√2) ∈ evenImSubring := hle (by rw [htop]; trivial)
    rcases hmem with ⟨k, hk⟩
    change (1 : ℤ) = k + k at hk
    omega
  · rw [eq_top_iff]
    intro z _
    set S := Subring.closure {w : ℤ√3 | Zsqrtd.norm w = 1}
    have hgen : (⟨2, 1⟩ : ℤ√3) ∈ S := by
      apply Subring.subset_closure
      change (2 : ℤ) * 2 - 3 * (1 * 1) = 1
      norm_num
    have h1 : (1 : ℤ√3) ∈ S := S.one_mem
    have hsqrt : (⟨0, 1⟩ : ℤ√3) ∈ S := by
      have heq : (⟨0, 1⟩ : ℤ√3) = ⟨2, 1⟩ - (1 + 1) := by ext <;> norm_num
      rw [heq]
      exact S.sub_mem hgen (S.add_mem h1 h1)
    have hdecomp : z = (z.re : ℤ√3) + (z.im : ℤ√3) * ⟨0, 1⟩ := by
      ext
      · simp
      · simp
    rw [hdecomp]
    exact S.add_mem (intCast_mem S z.re) (S.mul_mem (intCast_mem S z.im) hsqrt)

end OMA.S_mo_143830

theorem OMA.solution : type_of% @OMA.S_mo_143830.main := OMA.S_mo_143830.main_proof
