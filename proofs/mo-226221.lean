import OMAStatements.S_mo_226221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226221.main := by
  intro R _ _ _ htors σ I hI hmap
  set a := Submodule.IsPrincipal.generator I with ha_def
  have hIa : I = Ideal.span {a} := (Ideal.span_singleton_generator I).symm
  have haI : a ∈ I := Submodule.IsPrincipal.generator_mem I
  have ha0 : a ≠ 0 := by
    intro h; apply hI; rw [hIa, h, Ideal.span_singleton_eq_bot]
  have h1 : σ a ∈ I := by
    have : σ.toRingHom a ∈ I.map σ.toRingHom := Ideal.mem_map_of_mem _ haI
    rw [hmap] at this; exact this
  rw [hIa, Ideal.mem_span_singleton'] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : σ.symm a ∈ I := by
    have : a ∈ I.map σ.toRingHom := by rw [hmap]; exact haI
    rw [show σ.toRingHom = (σ : R →+* R) from rfl, Ideal.map_comap_of_equiv] at this
    exact this
  rw [hIa, Ideal.mem_span_singleton'] at h2
  obtain ⟨e, he⟩ := h2
  have hce : σ e * c = 1 := by
    have : a = σ e * σ a := by
      rw [← map_mul, he, RingEquiv.apply_symm_apply]
    rw [← hc, ← mul_assoc] at this
    have h3 : (σ e * c) * a = 1 * a := by rw [one_mul]; exact this.symm
    exact mul_right_cancel₀ ha0 h3
  let u : Rˣ := ⟨c, σ e, by rw [mul_comm]; exact hce, hce⟩
  obtain ⟨n, hn, hu⟩ := htors u
  have hcn : c ^ n = 1 := by
    have := congrArg Units.val hu
    simpa [u] using this
  refine ⟨a ^ n, Ideal.pow_mem_of_mem I haI n hn, pow_ne_zero n ha0, ?_⟩
  rw [map_pow, ← hc, mul_pow, hcn, one_mul]
