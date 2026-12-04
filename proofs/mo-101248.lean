import OMAStatements.S_mo_101248

open OMA.S_mo_101248
open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101248.main) := by
  intro h
  let f : (ZMod 2)[X] := X * (X + 1)
  let J : Ideal (ZMod 2)[X] := Ideal.span {f}
  have hf : f ∈ J := Ideal.subset_span (Set.mem_singleton f)
  have ht : ∀ a : ZMod 2, J ≤ Ideal.comap (translation a) J := by
    intro a
    apply Ideal.span_le.mpr
    intro p hp
    have hpf : p = f := Set.mem_singleton_iff.mp hp
    subst p
    have he : translation a f = f := by
      have ha : a = 0 ∨ a = 1 := by
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      have htwo : (1 : (ZMod 2)[X]) + 1 = 0 := by
        rw [← C_1, ← map_add, ← map_zero C]
        congr 1
      rcases ha with rfl | rfl
      · simp [f, translation, eval₂RingHom]
      · have hx : translation (1 : ZMod 2) X = X + 1 := by
          change eval₂ C (X + C (1 : ZMod 2)) X = X + 1
          simp
        simp only [f, map_mul, map_add, map_one, hx]
        rw [add_assoc, htwo, add_zero, mul_comm]
    change translation a f ∈ J
    rw [he]
    exact hf
  have hr := (h (ZMod 2) J).mp ht hf
  change rightUnit (ZMod 2) f ∈ Ideal.map C J at hr
  let g : ((ZMod 2)[X])[X] →+* (ZMod 2)[X] :=
    Polynomial.mapRingHom (Polynomial.evalRingHom (0 : ZMod 2))
  have hg : Ideal.map C J ≤ Ideal.comap g ⊥ := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    intro p hp
    have hpf : p = f := Set.mem_singleton_iff.mp hp
    subst p
    change g (C f) ∈ (⊥ : Ideal (ZMod 2)[X])
    rw [Ideal.mem_bot]
    simp [g, f]
  have hz : g (rightUnit (ZMod 2) f) = 0 :=
    Ideal.mem_bot.mp (hg hr)
  have hgX : g (C (X : (ZMod 2)[X]) + X) = X := by
    simp [g]
  have hgf : g (rightUnit (ZMod 2) f) = f := by
    have hx : rightUnit (ZMod 2) X = C X + X := by
      change eval₂ (C.comp C) (C (X : (ZMod 2)[X]) + X) X = C X + X
      exact eval₂_X _ _
    simp only [f, map_mul, map_add, map_one, hx, hgX]
  rw [hgf] at hz
  have hsum : (X : (ZMod 2)[X]) + 1 ≠ 0 := by
    intro hzero
    have hv := congrArg (Polynomial.eval (0 : ZMod 2)) hzero
    simp at hv
  exact mul_ne_zero X_ne_zero hsum hz
