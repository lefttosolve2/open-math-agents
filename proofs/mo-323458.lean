import OMAStatements.S_mo_323458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323458.main := by
  intro G H _ _ _ _ q Z _ hker _ hqc hqo hCo hlG hinv hlH
  set C := connectedComponent (1 : G) with hC
  have hmulC : ∀ c ∈ C, ∀ x ∈ C, c * x ∈ C := by
    intro c hc x hx
    have h1 : (fun y => c * y) '' C ⊆ connectedComponent (c * 1) :=
      (isPreconnected_connectedComponent.image _ (hlG c).continuousOn).subset_connectedComponent
        ⟨1, mem_connectedComponent, rfl⟩
    rw [mul_one, ← connectedComponent_eq hc] at h1
    exact h1 ⟨x, hx, rfl⟩
  have hinvC : ∀ x ∈ C, x⁻¹ ∈ C := by
    intro x hx
    have h1 : (fun y : G => y⁻¹) '' C ⊆ connectedComponent ((1 : G)⁻¹) :=
      (isPreconnected_connectedComponent.image _ hinv.continuousOn).subset_connectedComponent
        ⟨1, mem_connectedComponent, rfl⟩
    rw [inv_one] at h1
    exact h1 ⟨x, hx, rfl⟩
  set D := q '' C with hD
  have hDo : IsOpen D := hqo _ hCo
  have hDsub : D ⊆ connectedComponent (1 : H) := by
    have := (isPreconnected_connectedComponent.image _ hqc.continuousOn).subset_connectedComponent
      (⟨1, mem_connectedComponent, rfl⟩ : q 1 ∈ q '' C)
    rwa [map_one] at this
  have hDc : IsClosed D := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro h hh
    refine ⟨(fun x => h⁻¹ * x) ⁻¹' D, ?_, (hDo.preimage (hlH h⁻¹)), ?_⟩
    · intro y hy hyD
      obtain ⟨c1, hc1, e1⟩ := hyD
      obtain ⟨c2, hc2, e2⟩ := hy
      apply hh
      refine ⟨c1 * c2⁻¹, hmulC _ hc1 _ (hinvC _ hc2), ?_⟩
      simp only at e2
      rw [map_mul, map_inv, e1, e2]
      group
    · show h⁻¹ * h ∈ D
      rw [inv_mul_cancel]
      exact ⟨1, mem_connectedComponent, map_one q⟩
  have hHsub : connectedComponent (1 : H) ⊆ D :=
    (IsClopen.connectedComponent_subset ⟨hDc, hDo⟩ ⟨1, mem_connectedComponent, map_one q⟩)
  intro g
  constructor
  · intro hg
    obtain ⟨c, hc, e⟩ := hHsub hg
    refine ⟨c, hc, c⁻¹ * g, ?_, by group⟩
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
  · rintro ⟨c, hc, z, hz, rfl⟩
    rw [← hker, MonoidHom.mem_ker] at hz
    apply hDsub
    exact ⟨c, hc, by rw [map_mul, hz, mul_one]⟩
