import OMAReductions.R_mo_244828_R1
import Mathlib

-- Credit: @wqty123

namespace OMA.Mo244828H1

open OMA.S_mo_244828
open scoped Matrix

private theorem zmod2_eq_zero_or_one (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def flipAt {ι : Type*} [DecidableEq ι] (j : ι) (b : ι → Bit) : ι → Bit :=
  Function.update b j (b j + 1)

private theorem flipAt_involutive {ι : Type*} [DecidableEq ι] (j : ι) (b : ι → Bit) :
    flipAt j (flipAt j b) = b := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [flipAt, CharTwo.add_cancel_right]
  · simp [flipAt, hk]

private theorem signBit_add_one (x : Bit) : signBit (x + 1) = - signBit x := by
  rcases zmod2_eq_zero_or_one x with hx | hx
  · subst hx
    have hz : ((0 : Bit) + 1) ≠ 0 := by decide +kernel
    simp [signBit, hz]
  · subst hx
    have hz : ((1 : Bit) + 1) = 0 := by decide +kernel
    simp [signBit, hz]

private theorem flipAt_ne {ι : Type*} [DecidableEq ι] (j : ι) (b : ι → Bit) :
    flipAt j b ≠ b := by
  intro h
  have hj := congrFun h j
  simp [flipAt] at hj

private theorem dot_flipAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Bit) (j : ι) (b : ι → Bit) :
    (∑ i, v i * flipAt j b i) = (∑ i, v i * b i) + v j := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have herase : (∑ x ∈ Finset.univ.erase j, v x * flipAt j b x) =
      ∑ x ∈ Finset.univ.erase j, v x * b x := by
    apply Finset.sum_congr rfl
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [flipAt, hij]
  rw [herase]
  simp [flipAt]
  ring

private theorem orthogonal_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Bit) :
    (∑ b : ι → Bit, signBit (∑ i, v i * b i)) =
      if v = 0 then (Fintype.card (ι → Bit) : ℝ) else 0 := by
  by_cases hv : v = 0
  · simp [hv, signBit]
  · rw [if_neg hv]
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hnone
      apply hv
      ext j
      by_contra hj
      exact hnone ⟨j, hj⟩
    have hvj : v j = 1 := by
      rcases zmod2_eq_zero_or_one (v j) with h0 | h1
      · exact (hj h0).elim
      · exact h1
    let f : (ι → Bit) → ℝ := fun b => signBit (∑ i, v i * b i)
    apply Finset.sum_ninvolution (s := Finset.univ) (f := f) (fun b => flipAt j b)
    · intro b
      have hdot : (∑ i, v i * flipAt j b i) = (∑ i, v i * b i) + 1 := by
        rw [dot_flipAt v j b, hvj]
      have hs := signBit_add_one (∑ i, v i * b i)
      rw [← hdot] at hs
      change f b + f (flipAt j b) = 0
      dsimp [f]
      rw [hs]
      ring
    · intro b _
      exact flipAt_ne j b
    · intro b
      exact Finset.mem_univ _
    · intro b
      exact flipAt_involutive j b

theorem solution_type : ∀ (t : ℕ) (h : History t),
    (if transfer h 0 = 0 then (1 : ℝ) else 0) =
      (∑ b : Site t → Bit, signBit ((transfer h *ᵥ b) 0)) /
        Fintype.card (Site t → Bit) := by
  intro t h
  let v : Site t → Bit := transfer h 0
  have hsum := orthogonal_sum v
  have hcard0 : (Fintype.card (Site t → Bit) : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card (Site t → Bit) :=
      Fintype.card_pos_iff.mpr ⟨(fun _ : Site t => (0 : Bit))⟩
    exact_mod_cast hpos.ne'
  change (if v = 0 then (1 : ℝ) else 0) =
    (∑ b : Site t → Bit, signBit ((transfer h *ᵥ b) 0)) / Fintype.card (Site t → Bit)
  have hrewrite : (∑ b : Site t → Bit, signBit ((transfer h *ᵥ b) 0)) =
      ∑ b : Site t → Bit, signBit (∑ i, v i * b i) := by
    apply Finset.sum_congr rfl
    intro b _
    congr 1
  rw [hrewrite, hsum]
  by_cases hv : v = 0
  · simp [hv, hcard0]
  · simp [hv]

end OMA.Mo244828H1

theorem OMA.solution : OMA.R_mo_244828_R1.H1 :=
  OMA.Mo244828H1.solution_type
