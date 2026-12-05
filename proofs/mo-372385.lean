import OMAStatements.S_mo_372385

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hc : (J.map f).comap f = I ⊔ J := by
    rw [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
  have hm : (I ⊔ J).map f = J.map f := by
    rw [← hc, Ideal.map_comap_of_surjective f hf]
  constructor
  · constructor
    · intro h
      letI := h
      rw [← hm]
      exact Ideal.map_isPrime_of_surjective hf (by simpa [f, Ideal.mk_ker] using
        (le_sup_left : I ≤ I ⊔ J))
    · intro h
      letI := h
      rw [← hc]
      infer_instance
  · constructor
    · intro h x hx
      obtain ⟨y, rfl⟩ := hf x
      obtain ⟨n, hn⟩ := hx
      apply Ideal.mem_comap.mp
      rw [hc]
      exact h (show y ∈ (I ⊔ J).radical from ⟨n, by
        rw [← hc]
        simpa only [Ideal.mem_comap, map_pow] using hn⟩)
    · intro h
      rw [← hc]
      exact h.comap f
