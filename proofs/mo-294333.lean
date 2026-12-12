import OMAStatements.S_mo_294333
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_294333 Filter Topology
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_294333.main := by
  intro D H V B _ _ _ _ _ _ U L T N grad A a hA ha ibp
  have second (u v : D) :
      ⟪U v, L u⟫ - ⟪L v, U u⟫ = ⟪T v, N u⟫ - ⟪T u, N v⟫ := by
    rw [real_inner_comm (U u) (L v), ibp, ibp, hA (grad v) (grad u), ha (U v) (U u)]
    ring
  refine ⟨second, ?_, ?_⟩
  · intro dom bd
    have sym (u v : D) (hu : dom u) (hv : dom v) : ⟪U v, L u⟫ = ⟪L v, U u⟫ := by
      apply sub_eq_zero.mp
      rw [second]
      rcases bd with ht | hn
      · simp [ht u hu, ht v hv]
      · simp [hn u hu, hn v hv]
    refine ⟨sym, ?_, ?_, ?_, ?_⟩
    · intro c onto y z
      constructor
      · intro adj
        obtain ⟨u, hu, eq⟩ := onto (z - c • y)
        have ortho (v : D) (hv : dom v) :
            ⟪L v - c • U v, y - U u⟫ = 0 := by
          have e := congrArg (fun x : H => ⟪U v, x⟫) eq
          simp only [inner_sub_right, real_inner_smul_right] at e
          rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
            adj v hv, ← sym u v hu hv]
          linarith
        obtain ⟨v, hv, ev⟩ := onto (y - U u)
        have he := ortho v hv
        rw [ev, inner_self_eq_zero, sub_eq_zero] at he
        rw [he, sub_left_inj] at eq
        exact ⟨u, hu, he.symm, eq⟩
      · rintro ⟨u, hu, rfl, rfl⟩ v hv
        exact (sym u v hu hv).symm
    · rintro zero ⟨y, missing⟩ graph
      obtain ⟨u, hu, e, _⟩ := (graph y 0).mp (fun v hv => by simp [zero v hv])
      exact missing u hu e
    · rintro w hw zw f hf ⟨u, hu, rfl⟩
      exact hf (by rw [sym u w hu hw, zw, inner_zero_left])
    · intro X G K hg limit x y xy
      apply tendsto_nhds_unique (limit x y xy)
      refine (limit y x xy.symm).congr' (Eventually.of_forall fun n => ?_)
      exact (real_inner_comm _ _).trans (sym _ _ (hg x n) (hg y n)).symm
  · intro u f h g value bulk flux hu ht hg hv hb hf
    apply tendsto_nhds_unique hv
    refine (hb.add hf).congr' (Eventually.of_forall fun n => ?_)
    have e := second u (g n)
    rw [hg n, inner_zero_left, ht, hu] at e
    linarith
