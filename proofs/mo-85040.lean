import OMAStatements.S_mo_85040

namespace OMA.P_mo_85040

open OMA.S_mo_85040

theorem solution : type_of% @OMA.S_mo_85040.main := by
  constructor
  · intro G _ _ _ f
    constructor
    · rintro ⟨hf, hmem⟩
      refine ⟨hf, fun S => ?_⟩
      let res : (G → G) → (S → G) := fun g x => g x.1
      have hres : Continuous res := continuous_pi fun x => continuous_apply x.1
      have hsub : res '' closure (Set.range fun n : ℤ => fun x : G => x ^ n) ⊆
          closure (res '' Set.range fun n : ℤ => fun x : G => x ^ n) :=
        image_closure_subset_closure_image hres
      have himg : res '' Set.range (fun n : ℤ => fun x : G => x ^ n) =
          Set.range (fun n : ℤ => fun x : S => (x : G) ^ n) := by
        ext h; simp [res]
      rw [himg] at hsub
      exact hsub ⟨f, hmem, rfl⟩
    · rintro ⟨hf, hfin⟩
      refine ⟨hf, ?_⟩
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [nhds_pi, Filter.mem_pi'] at hU
      rcases hU with ⟨S, t, ht, htU⟩
      have hmemS := hfin S
      rw [mem_closure_iff_nhds] at hmemS
      let V : Set (S → G) := Set.univ.pi fun x => t x.1
      have hV : V ∈ nhds (fun x : S => f x) :=
        set_pi_mem_nhds Set.finite_univ fun x _ => ht x.1
      rcases hmemS V hV with ⟨g, hgV, ⟨n, rfl⟩⟩
      refine ⟨fun x : G => x ^ n, ?_, ⟨n, rfl⟩⟩
      apply htU
      intro x hx
      exact hgV ⟨x, hx⟩ trivial
  · intro G _ _ _ Y _ k
    rw [continuous_induced_rng, continuous_pi_iff]
    rfl

end OMA.P_mo_85040

theorem OMA.solution : type_of% @OMA.S_mo_85040.main :=
  OMA.P_mo_85040.solution
