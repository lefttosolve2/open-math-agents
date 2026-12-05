import OMAStatements.S_mo_287681
import Mathlib

/-!
Part 1: the plane is a domain of holomorphy (the hull of a compact set is closed, as an
intersection of closed sublevel sets of continuous functions, and bounded, using the identity),
and z ↦ z ^ 2 maps it onto itself without being injective.
Part 2: the hull of K for (e '' D, G) is the image under e of the hull of e⁻¹ K for (D, F),
hence compact.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_287681.main := by
  have mem : ∀ {D : Set ℂ} {F : Set (ℂ → ℂ)} {K : Set ℂ} {z : ℂ},
      z ∈ OMA.S_mo_287681.hull D F K ↔
        z ∈ D ∧ ∀ g ∈ F, ∀ r : ℝ, (∀ w ∈ K, ‖g w‖ ≤ r) → ‖g z‖ ≤ r := Iff.rfl
  have hU : OMA.S_mo_287681.holDomain (univ : Set ℂ) := by
    unfold OMA.S_mo_287681.holDomain OMA.S_mo_287681.convexFor
    refine ⟨isOpen_univ, isConnected_univ, ?_⟩
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    apply Metric.isCompact_of_isClosed_isBounded
    · apply isClosed_of_closure_subset
      intro z hz
      refine mem.2 ⟨mem_univ z, fun g hg r hr => ?_⟩
      have hc : IsClosed {w : ℂ | ‖g w‖ ≤ r} :=
        isClosed_le (continuous_norm.comp (differentiableOn_univ.mp hg).continuous)
          continuous_const
      have hsub : OMA.S_mo_287681.hull univ {g | DifferentiableOn ℂ g univ} K ⊆
          {w : ℂ | ‖g w‖ ≤ r} := fun w hw => (mem.1 hw).2 g hg r hr
      exact hc.closure_subset (closure_mono hsub hz)
    · apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
      intro z hz
      rw [mem_closedBall_zero_iff]
      exact (mem.1 hz).2 id differentiableOn_id R hR
  have hsq : (fun z : ℂ => z ^ 2) '' univ = univ :=
    image_univ_of_surjective fun x => IsAlgClosed.exists_pow_nat_eq x (by norm_num)
  refine ⟨⟨univ, fun z => z ^ 2, hU, by fun_prop, ?_, ?_⟩, ?_⟩
  · rw [hsq]
    exact hU
  · intro hinj
    have h := hinj (mem_univ (1 : ℂ)) (mem_univ (-1 : ℂ)) (by norm_num)
    norm_num at h
  · intro D F G e hFG
    subst hFG
    intro hconv K hKsub hK
    have hK'sub : e.symm '' K ⊆ D := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨d, hd, rfl⟩ := hKsub hw
      rw [e.symm_apply_apply]
      exact hd
    have hc := hconv (e.symm '' K) hK'sub (hK.image e.symm.continuous)
    have claim : OMA.S_mo_287681.hull (e '' D) G K =
        e '' OMA.S_mo_287681.hull D ((fun g => g ∘ e) '' G) (e.symm '' K) := by
      ext z
      constructor
      · intro hz
        obtain ⟨d, hd, rfl⟩ := (mem.1 hz).1
        refine ⟨d, mem.2 ⟨hd, ?_⟩, rfl⟩
        intro f hf r hr
        obtain ⟨g, hg, rfl⟩ := hf
        refine (mem.1 hz).2 g hg r fun w hw => ?_
        have h1 := hr (e.symm w) (mem_image_of_mem e.symm hw)
        have h2 : ‖g w‖ = ‖(g ∘ e) (e.symm w)‖ := by
          rw [Function.comp_apply, e.apply_symm_apply]
        exact h2.trans_le h1
      · rintro ⟨d, hd, rfl⟩
        refine mem.2 ⟨mem_image_of_mem e (mem.1 hd).1, fun g hg r hr => ?_⟩
        refine (mem.1 hd).2 (g ∘ e) (mem_image_of_mem (fun g : ℂ → ℂ => g ∘ e) hg) r ?_
        rintro _ ⟨w, hw, rfl⟩
        have h2 : ‖(g ∘ e) (e.symm w)‖ = ‖g w‖ := by
          rw [Function.comp_apply, e.apply_symm_apply]
        exact h2.trans_le (hr w hw)
    rw [claim]
    exact hc.image e.continuous
