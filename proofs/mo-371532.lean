import OMAStatements.S_mo_371532
import Mathlib

open CategoryTheory
open CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_371532.main := by
  let f := CommRingCat.ofHom (Int.castRingHom ℚ)
  change Mono f ∧ ¬ Nonempty (RegularMono f)
  constructor
  · constructor
    intro Z g h hgh
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    have hx : (g x : ℚ) = (h x : ℚ) := by
      simpa [f] using congrArg (fun φ : Z ⟶ CommRingCat.of ℚ => φ x) hgh
    exact Int.cast_injective hx
  · rintro ⟨rm⟩
    haveI : Epi f := by
      constructor
      intro Z g h _
      apply CommRingCat.hom_ext
      apply RingHom.ext_rat
    have hleft : rm.left = rm.right := (cancel_epi f).mp rm.w
    let s : Fork rm.left rm.right :=
      Fork.ofι (𝟙 (CommRingCat.of ℚ)) (by simpa [hleft])
    let g : (CommRingCat.of ℚ) ⟶ (CommRingCat.of ℤ) := rm.isLimit.lift s
    have hgf : g ≫ f = 𝟙 (CommRingCat.of ℚ) := by
      simpa [g, s] using rm.isLimit.fac s WalkingParallelPair.zero
    let n : ℤ := g (1 / 2 : ℚ)
    have hn : (n : ℚ) = 1 / 2 := by
      have h := ConcreteCategory.congr_hom hgf (1 / 2 : ℚ)
      exact h
    have h2Q : ((2 * n : ℤ) : ℚ) = (1 : ℚ) := by
      push_cast
      rw [hn]
      norm_num
    have h2 : (2 * n : ℤ) = 1 := by
      exact_mod_cast h2Q
    omega
