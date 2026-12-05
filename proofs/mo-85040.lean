import OMAStatements.S_mo_85040

open OMA.S_mo_85040 Set

theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  constructor
  · intro G _ _ _ f
    constructor
    · rintro ⟨hf, h⟩
      refine ⟨hf, fun S => ?_⟩
      let r (g : G → G) (x : S) := g x
      have hr : Continuous r := continuous_pi fun x => continuous_apply (x : G)
      have himage : r '' (range fun n : ℤ => fun x : G => x ^ n) =
          (range fun n : ℤ => fun x : S => (x : G) ^ n) := by
        rw [← range_comp]
        rfl
      rw [← himage]
      exact (mapsTo_image r _).closure hr h
    · rintro ⟨hf, h⟩
      refine ⟨hf, mem_closure_iff_nhds.mpr fun U hU => ?_⟩
      rw [nhds_pi] at hU
      obtain ⟨S, V, hV, hsub⟩ := Filter.mem_pi'.mp hU
      let W : Set (S → G) := (Set.univ : Set S).pi fun x : S => V x
      have hW : W ∈ nhds (fun x : S => f x) :=
        set_pi_mem_nhds (Set.toFinite _) fun x _ => hV x
      obtain ⟨_, hpow, ⟨n, rfl⟩⟩ := mem_closure_iff_nhds.mp (h S) W hW
      refine ⟨_, hsub ?_, ⟨n, rfl⟩⟩
      exact fun x hx => hpow ⟨x, hx⟩ (Set.mem_univ _)
  · intro G _ _ _ Y _ k
    exact continuous_induced_rng.trans continuous_pi_iff
