import OMAStatements.S_mo_149809

open scoped BigOperators
open OMA.S_mo_149809

namespace OneSidedCRT

theorem finite_criterion {R M ι : Type} [Ring R] [AddCommGroup M]
    [Module R M] [Fintype ι] (P : ι → Submodule R M) :
    (∀ i, P i ⊔ otherIntersection P i = ⊤) ↔
      ∃ e : (M ⧸ (⨅ i, P i)) ≃ₗ[R] ((i : ι) → M ⧸ P i),
        ∀ m : M, e ((⨅ i, P i).mkQ m) = fun i => (P i).mkQ m := by
  classical
  let f : M →ₗ[R] ((i : ι) → M ⧸ P i) :=
    LinearMap.pi (fun i => (P i).mkQ)
  have hf : f.ker = ⨅ i, P i := by
    simp [f, LinearMap.ker_pi]
  have hzero (i : ι) (m : M) : (P i).mkQ m = 0 ↔ m ∈ P i :=
    Submodule.Quotient.mk_eq_zero (P i)
  constructor
  · intro h
    have hs : Function.Surjective f := by
      intro q
      have hb (i : ι) : ∃ b ∈ otherIntersection P i, (P i).mkQ b = q i := by
        obtain ⟨m, hm⟩ := (P i).mkQ_surjective (q i)
        have hm' : m ∈ P i ⊔ otherIntersection P i := by
          rw [h i]
          trivial
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hm'
        refine ⟨b, hb, ?_⟩
        rwa [map_add, (hzero i a).mpr ha, zero_add] at hm
      choose b hb hq using hb
      refine ⟨∑ i, b i, ?_⟩
      funext i
      change (P i).mkQ (∑ j, b j) = q i
      rw [map_sum, Finset.sum_eq_single i]
      · exact hq i
      · intro j _ hji
        apply (hzero i (b j)).mpr
        exact ((Submodule.mem_iInf _).mp (hb j)) ⟨i, Ne.symm hji⟩
      · simp
    let e := (Submodule.quotEquivOfEq _ _ hf.symm).trans (f.quotKerEquivOfSurjective hs)
    refine ⟨e, fun m => ?_⟩
    change f.quotKerEquivOfSurjective hs
      (Submodule.quotEquivOfEq _ _ hf.symm ((⨅ i, P i).mkQ m)) = _
    funext i
    simp [Submodule.mkQ_apply, f, LinearMap.pi_apply]
  · rintro ⟨e, he⟩ i
    apply top_unique
    intro m _
    let q : (j : ι) → M ⧸ P j := fun j => if j = i then (P j).mkQ m else 0
    obtain ⟨u, hu⟩ := e.surjective q
    obtain ⟨y, rfl⟩ := (⨅ j, P j).mkQ_surjective u
    rw [he] at hu
    have hy (j : ι) : (P j).mkQ y = q j := congrFun hu j
    apply Submodule.mem_sup.mpr
    refine ⟨m-y, ?_, y, ?_, sub_add_cancel m y⟩
    · apply (hzero i (m-y)).mp
      rw [map_sub, hy i]
      simp [q]
    · apply (Submodule.mem_iInf _).mpr
      intro j
      apply (hzero j.val y).mp
      simpa [q, j.property] using hy j.val

end OneSidedCRT

theorem OMA.solution : type_of% @OMA.S_mo_149809.main :=
  @OneSidedCRT.finite_criterion

