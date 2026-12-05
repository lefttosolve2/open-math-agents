import OMAStatements.S_mo_85040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_85040.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ _ f
    refine and_congr_right fun _ => ⟨fun hf S => ?_, fun h => ?_⟩
    · have hr : Continuous (fun (g : G → G) (x : S) => g x) :=
        continuous_pi fun x => continuous_apply (x : G)
      refine map_mem_closure hr hf ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    · rw [mem_closure_iff]
      intro o ho hfo
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 ho f hfo
      have hV : IsOpen {h : I → G | ∀ a : I, h a ∈ u a} := by
        have : {h : I → G | ∀ a : I, h a ∈ u a} = Set.univ.pi (fun a : I => u a) := by
          ext h; simp [Set.mem_pi]
        rw [this]
        exact isOpen_set_pi Set.finite_univ (fun a _ => (hu a a.2).1)
      obtain ⟨_, hn, n, rfl⟩ := mem_closure_iff.1 (h I) _ hV (fun a => (hu a a.2).2)
      exact ⟨_, hsub (fun a ha => hn ⟨a, ha⟩), n, rfl⟩
  · intro G _ _ _ Y _ k
    exact Topology.IsInducing.subtypeVal.continuous_iff.trans continuous_pi_iff
