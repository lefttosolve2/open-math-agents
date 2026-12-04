import OMAStatements.S_arxiv_2104_01251
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_arxiv_2104_01251 Monoid.PushoutI

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_01251.main := by
  intro C _ μ hμ G _ a longitude ρ L M h
  constructor
  · rintro ⟨R, hR, _⟩
    have hr (i : Bool) : R (of i (a i μ)) = ρ i (a i μ) :=
      DFunLike.congr_fun (hR i) (a i μ)
    rw [← hr false, ← hr true, of_apply_eq_base a, of_apply_eq_base a]
  · intro hab
    let k := (ρ false).comp (a false)
    have hk (i : Bool) : (ρ i).comp (a i) = k := by
      cases i
      · rfl
      · apply MonoidHom.ext
        intro x
        obtain ⟨j,rfl⟩ := hμ x
        simp only [MonoidHom.comp_apply, map_zpow, k, hab]
    let R := Monoid.PushoutI.lift ρ k hk
    have hR (i : Bool) (g : G i) : R (of i g) = ρ i g := lift_of _ _ _ _
    refine ⟨R, fun i => MonoidHom.ext (hR i), ?_⟩
    rw [map_mul, hR, hR]
    have hbase : R (base a μ) = ρ false (a false μ) := lift_base _ _ _ _
    rw [hbase]
    rcases h false with ⟨h₀,h₁,h₂,h₃⟩
    rcases h true with ⟨h₄,_,h₅,_⟩
    refine ⟨?_,h₁,?_,h₃⟩
    · change ((ρ false (longitude false)).1 * (ρ true (longitude true)).1) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, h₀, h₄]
    · change ((ρ false (longitude false)).1 * (ρ true (longitude true)).1) 0 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, h₂, h₄, h₅]
