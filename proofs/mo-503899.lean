import OMAStatements.S_mo_503899

open OMA.S_mo_503899

namespace OMA.P_mo_503899
end OMA.P_mo_503899

theorem OMA.solution : type_of% @OMA.S_mo_503899.main := by
  intro A _ _ _ θ L _ ι _ K w hK hL hθ hw _ x hx
  unfold reflectionCone at hx ⊢
  have hcont : Continuous (fun x : A => ∑ i, w i • K i x) :=
    continuous_finsetSum _ (fun i _ => (hK i).const_smul (w i))
  refine map_mem_closure (f := fun x : A => ∑ i, w i • K i x)
    (s := (AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z} : Set A))
    (t := (AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z} : Set A)) hcont hx ?_
  intro y hy
  show (∑ i, w i • K i y) ∈ AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z}
  refine sum_mem (fun i _ => ?_)
  have hy' : y ∈ AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z} := hy
  clear hy
  induction hy' using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    apply AddSubmonoid.subset_closure
    refine ⟨Real.sqrt (w i) • K i z, L.smul_mem (hL i z hz) _, ?_⟩
    rw [map_mul, hθ i z hz, map_smul, smul_mul_smul_comm, Real.mul_self_sqrt (hw i)]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, smul_add]
    exact add_mem ha hb
