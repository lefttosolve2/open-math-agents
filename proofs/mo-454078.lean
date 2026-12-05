import OMAStatements.S_mo_454078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454078.main := by
  classical
  intro G H _ _ ι _ S0 hS0 v _ hnoninj hconv C
  by_contra h
  push Not at h
  choose A T hT using h
  have hunbounded : ∃ U ∈ C, ∀ N : ℕ, ∃ n ≥ N, T n = U := by
    by_contra hu
    push Not at hu
    have hbound : ∀ U : ι → H, ∃ N : ℕ, ∀ n ≥ N, U ∈ C → T n ≠ U := by
      intro U
      by_cases hUC : U ∈ C
      · obtain ⟨N, hN⟩ := hu U hUC
        exact ⟨N, fun n hn _ => hN n hn⟩
      · exact ⟨0, fun _ _ hmem => (hUC hmem).elim⟩
    choose B hB using hbound
    have hle : B (T (C.sup B)) ≤ C.sup B :=
      Finset.le_sup (hT (C.sup B)).1
    exact hB (T (C.sup B)) (C.sup B) hle (hT (C.sup B)).1 rfl
  obtain ⟨U, _, hU⟩ := hunbounded
  obtain ⟨n0, _, hTn0⟩ := hU 0
  have hw : ∀ {n m : ℕ}, T n = T m →
      (A n).toMonoidHom.comp (v n) = (A m).toMonoidHom.comp (v m) := by
    intro n m hnm
    apply MonoidHom.ext
    intro g
    have hg : g ∈ Subgroup.closure (Set.range S0) := by
      rw [hS0]
      trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        change A n (v n (S0 i)) = A m (v m (S0 i))
        calc
          A n (v n (S0 i)) = T n i := congrFun (hT n).2 i
          _ = T m i := by rw [hnm]
          _ = A m (v m (S0 i)) := (congrFun (hT m).2 i).symm
    | one => simp
    | mul x y _ _ ihx ihy =>
        simpa only [map_mul, MonoidHom.comp_apply] using
          congrArg₂ (fun a b : H => a * b) ihx ihy
    | inv x _ ih =>
        simpa only [map_inv, MonoidHom.comp_apply, inv_inj] using ih
  have hwn0 : ¬ Function.Injective ((A n0).toMonoidHom.comp (v n0)) := by
    intro hinj
    apply hnoninj n0
    intro x y hxy
    apply hinj
    change A n0 (v n0 x) = A n0 (v n0 y)
    rw [hxy]
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y : G,
      ((A n0).toMonoidHom.comp (v n0)) x =
        ((A n0).toMonoidHom.comp (v n0)) y ∧ x ≠ y := by
    by_contra hpair
    apply hwn0
    intro a b hab
    by_contra hae
    apply hpair
    exact ⟨a, b, hab, hae⟩
  obtain ⟨N, hN⟩ := hconv {x, y}
  obtain ⟨n, hn, hTn⟩ := hU N
  have hcomp : (A n).toMonoidHom.comp (v n) =
      (A n0).toMonoidHom.comp (v n0) :=
    hw (hTn.trans hTn0.symm)
  have hnxy : v n x = v n y := by
    apply (A n).injective
    change ((A n).toMonoidHom.comp (v n)) x =
      ((A n).toMonoidHom.comp (v n)) y
    rw [hcomp]
    exact hxy
  exact hne (hN n hn (by simp) (by simp) hnxy)
