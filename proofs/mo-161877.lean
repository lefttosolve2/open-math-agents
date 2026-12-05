import OMAStatements.S_mo_161877
import Mathlib

/-!
# Proof of OMA.S_mo_161877.main

Every element `x` of `Multiplicative (ZMod 2) × alternatingGroup (Fin 5)` with `x ^ 4 = 1`
satisfies `x ^ 2 = 1`: in `ZMod 2` every element satisfies `2 * a = 0`, and any order-`4`
permutation on `Fin 5` acts as a single `4`-cycle on `4` points fixing the `5`th, hence has
sign `-1` and cannot lie in `alternatingGroup (Fin 5)`. By contrast, `DihedralGroup.r 1`
in `DihedralGroup 4` satisfies `(r 1) ^ 4 = 1` and `(r 1) ^ 2 ≠ 1`, ruling out an
injective group homomorphism.
-/

namespace OMA.P_mo_161877

private lemma zmod2_sq (z : Multiplicative (ZMod 2)) : z ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul]
  change (2 : ZMod 2) * Multiplicative.toAdd z = 0
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

private lemma a5_sq_eq_one_of_pow_four (a : alternatingGroup (Fin 5)) (ha4 : a ^ 4 = 1) :
    a ^ 2 = 1 := by
  by_contra ha2
  have hsign : Equiv.Perm.sign (a : Equiv.Perm (Fin 5)) = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp a.prop
  let σ : Equiv.Perm (Fin 5) := a
  have hσ4 : σ ^ 4 = 1 := congrArg Subtype.val ha4
  have hσ2 : σ ^ 2 ≠ 1 := fun h => ha2 (Subtype.ext h)
  have hex : ∃ x : Fin 5, (σ ^ 2) x ≠ x := by
    by_contra h
    push Not at h
    exact hσ2 (Equiv.ext h)
  rcases hex with ⟨c0, hc02⟩
  let c1 : Fin 5 := σ c0
  let c2 : Fin 5 := σ c1
  let c3 : Fin 5 := σ c2
  have hsq_apply : ∀ z : Fin 5, (σ ^ 2) z = σ (σ z) := fun z => by
    rw [sq]
    rfl
  have h02 : c0 ≠ c2 := fun h => hc02 (by rw [hsq_apply]; exact h.symm)
  have h4_apply : σ c3 = c0 := by
    have h : (σ ^ 4) c0 = c0 := by rw [hσ4]; rfl
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add] at h
    simpa [Equiv.Perm.mul_apply, hsq_apply, c1, c2, c3] using h
  have h13 : c1 ≠ c3 := fun h => h02 (σ.injective h)
  have h01 : c0 ≠ c1 := by
    intro h
    have : c2 = c0 := by
      calc
        c2 = σ c1 := rfl
        _ = σ c0 := by rw [← h]
        _ = c1 := rfl
        _ = c0 := h.symm
    exact h02 this.symm
  have h12 : c1 ≠ c2 := fun h => h01 (σ.injective h)
  have h23 : c2 ≠ c3 := fun h => h12 (σ.injective h)
  have h30 : c3 ≠ c0 := by
    intro h
    have : c0 = c1 := by
      calc
        c0 = σ c3 := h4_apply.symm
        _ = σ c0 := by rw [h]
        _ = c1 := rfl
    exact h01 this
  have hfix : ∀ y : Fin 5, y ≠ c0 → y ≠ c1 → y ≠ c2 → y ≠ c3 → σ y = y := by
    intro y hy0 hy1 hy2 hy3
    let S : Finset (Fin 5) := {c0, c1, c2, c3, y}
    have hcard : S.card = 5 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hy3.symm]
      · simp [h23, hy2.symm]
      · simp [h12, h13, hy1.symm]
      · simp [h01, h02, h30.symm, hy0.symm]
    have hUniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    have hmem : σ y ∈ S := by
      rw [hUniv]
      exact Finset.mem_univ _
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h
    · exact absurd (σ.injective (h.trans h4_apply.symm)) hy3
    · exact absurd (σ.injective h) hy0
    · exact absurd (σ.injective h) hy1
    · exact absurd (σ.injective h) hy2
    · exact h
  have hσ_eq : σ = Equiv.swap c0 c1 * Equiv.swap c1 c2 * Equiv.swap c2 c3 := by
    ext z
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hz0 : z = c0
    · subst hz0
      rw [Equiv.swap_apply_of_ne_of_ne h02 h30.symm,
        Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
    · by_cases hz1 : z = c1
      · subst hz1
        rw [Equiv.swap_apply_of_ne_of_ne h12 h13,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
      · by_cases hz2 : z = c2
        · subst hz2
          rw [Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm,
            Equiv.swap_apply_of_ne_of_ne h30 h13.symm]
        · by_cases hz3 : z = c3
          · subst hz3
            rw [h4_apply, Equiv.swap_apply_right, Equiv.swap_apply_right,
              Equiv.swap_apply_right]
          · rw [hfix z hz0 hz1 hz2 hz3,
              Equiv.swap_apply_of_ne_of_ne hz2 hz3,
              Equiv.swap_apply_of_ne_of_ne hz1 hz2,
              Equiv.swap_apply_of_ne_of_ne hz0 hz1]
  have hs : Equiv.Perm.sign σ = -1 := by
    rw [hσ_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12, Equiv.Perm.sign_swap h23]
    decide
  exact absurd (hsign.symm.trans hs) (by decide)

end OMA.P_mo_161877

theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  let r1 : DihedralGroup 4 := DihedralGroup.r 1
  have hr4 : r1 ^ 4 = 1 := by decide
  have hr2 : r1 ^ 2 ≠ 1 := by decide
  have hfr4 : f r1 ^ 4 = 1 := by
    rw [← map_pow, hr4, map_one]
  have hfr2 : f r1 ^ 2 = 1 := by
    refine Prod.ext ?_ ?_
    · exact OMA.P_mo_161877.zmod2_sq (f r1).1
    · exact OMA.P_mo_161877.a5_sq_eq_one_of_pow_four (f r1).2 (congrArg Prod.snd hfr4)
  have hfr2' : f (r1 ^ 2) = f 1 := by
    rw [map_pow, hfr2, map_one]
  exact hr2 (hf hfr2')
