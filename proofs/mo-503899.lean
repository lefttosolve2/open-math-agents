import OMAStatements.S_mo_503899

open OMA.S_mo_503899 Set Finset

theorem OMA.solution : type_of% @OMA.S_mo_503899.main := by
  intro A _ _ _ θ L _ ι _ K w hK hL hθ hw _ x hx
  let S : Set A := {y | ∃ z ∈ L, y = θ z * z}
  let C := AddSubmonoid.closure S
  have he (i : ι) : MapsTo (fun y : A => w i • K i y) (C : Set A) C := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
        obtain ⟨z,hz,rfl⟩ := hy
        apply AddSubmonoid.subset_closure
        refine ⟨Real.sqrt (w i) • K i z, L.smul_mem (hL i z hz) _, ?_⟩
        change w i • K i (θ z * z) = _
        rw [map_mul, hθ i z hz, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          ← pow_two, Real.sq_sqrt (hw i)]
    | zero => simp
    | add a b ha hb hfa hfb =>
        change w i • K i (a+b) ∈ C
        rw [map_add, smul_add]
        exact C.add_mem hfa hfb
  have hf : MapsTo (fun y : A => ∑ i, w i • K i y) (C : Set A) C := by
    intro y hy
    exact C.sum_mem fun i _ => he i hy
  have hc : Continuous (fun y : A => ∑ i, w i • K i y) := by fun_prop
  exact hf.closure hc hx
