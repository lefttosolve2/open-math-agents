import OMAStatements.S_arxiv_2104_01251

open OMA.S_arxiv_2104_01251
open Monoid (PushoutI)

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_01251.main := by
  intro C _ μ hμ G _ a longitude ρ L M h
  constructor
  · rintro ⟨R, hR, _⟩
    have hmeridian (i : Bool) : R (PushoutI.base a μ) = ρ i (a i μ) := by
      rw [← PushoutI.of_apply_eq_base a i μ]
      exact DFunLike.congr_fun (hR i) (a i μ)
    exact (hmeridian false).symm.trans (hmeridian true)
  · intro hagree
    have hbase (i : Bool) : (ρ i).comp (a i) = (ρ false).comp (a false) := by
      apply MonoidHom.ext
      intro c
      obtain ⟨k, rfl⟩ := hμ c
      change ρ i (a i (μ ^ k)) = ρ false (a false (μ ^ k))
      simp only [map_zpow]
      cases i with
      | false => rfl
      | true => rw [hagree]
    refine ⟨PushoutI.lift ρ ((ρ false).comp (a false)) hbase, ?_, ?_⟩
    · intro i
      apply MonoidHom.ext
      intro g
      exact PushoutI.lift_of ρ ((ρ false).comp (a false)) hbase g
    · simp only [map_mul, PushoutI.lift_of, PushoutI.lift_base, MonoidHom.comp_apply]
      obtain ⟨hfalse, hmeridian, hLfalse, hM⟩ := h false
      obtain ⟨htrue, _, hLtrue, _⟩ := h true
      refine ⟨?_, hmeridian, ?_, hM⟩
      · change ((ρ false (longitude false)).1 * (ρ true (longitude true)).1) 1 0 = 0
        simp [Matrix.mul_apply, Fin.sum_univ_two, hfalse, htrue]
      · change ((ρ false (longitude false)).1 * (ρ true (longitude true)).1) 0 0 =
          L false * L true
        simp [Matrix.mul_apply, Fin.sum_univ_two, hLfalse, hLtrue, htrue]
