import OMAStatements.S_mo_503899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_503899.main := by
  intro A _ _ _ θ L _ ι _ K w hK hL hcomm hw _ x hx
  unfold OMA.S_mo_503899.reflectionCone at hx ⊢
  have hcont : Continuous (fun x : A => ∑ i, w i • K i x) :=
    continuous_finsetSum _ fun i _ => (hK i).const_smul (w i)
  refine map_mem_closure (f := fun x : A => ∑ i, w i • K i x) hcont hx ?_
  intro y hy
  have hy' : y ∈ AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z} := hy
  show (∑ i, w i • K i y) ∈ AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z}
  clear hy hx
  induction hy' using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    refine AddSubmonoid.sum_mem _ fun i _ => ?_
    refine AddSubmonoid.subset_closure
      ⟨Real.sqrt (w i) • K i z, L.smul_mem (hL i z hz) _, ?_⟩
    rw [map_mul, hcomm i z hz, map_smul, smul_mul_smul_comm, Real.mul_self_sqrt (hw i)]
  | zero => simp
  | add x y hx hy ihx ihy =>
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    exact AddSubmonoid.add_mem _ ihx ihy
