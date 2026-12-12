import OMAStatements.S_mo_415306

theorem OMA.solution : type_of% @OMA.S_mo_415306.main := by
  intro 𝕜 _ A E
  intros
  constructor
  · intro h I hc
    obtain ⟨p, hp, hs, rfl⟩ := h I hc
    let J := Ideal.span {p}
    change (∀ x ∈ J, star x ∈ J) ∧ Module.Projective A (A ⧸ J)
    constructor
    · intro x hx
      change x ∈ Ideal.span {p} at hx
      change star x ∈ Ideal.span {p}
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact Ideal.mem_span_singleton.mpr ⟨star y, by rw [star_mul, hs, mul_comm]⟩
    · let q := (Ideal.Quotient.mkₐ A J).toLinearMap
      let f : A →ₗ[A] A := (1 - p) • LinearMap.id
      have hf : J ≤ LinearMap.ker f := by
        intro x hx
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
        simp [f, ← mul_assoc, sub_mul, hp]
      let s := J.liftQ f hf
      apply Module.Projective.of_split s q
      apply LinearMap.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk J ((1 - p) * a) = Ideal.Quotient.mk J a
      rw [sub_mul, one_mul, map_sub,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩), sub_zero]
  · intro h I hc
    obtain ⟨hs, hproj⟩ := h I hc
    letI := hproj
    let q := (Ideal.Quotient.mkₐ A I).toLinearMap
    obtain ⟨s, hsq⟩ : ∃ s : A ⧸ I →ₗ[A] A, q.comp s = LinearMap.id :=
      Module.projective_lifting_property q LinearMap.id Ideal.Quotient.mk_surjective
    let f := LinearMap.id - s.comp q
    let p := f 1
    have hqf (x : A) : q (f x) = 0 := by
      have hh : q (s (q x)) = q x := LinearMap.congr_fun hsq (q x)
      rw [show f x = x - s (q x) from rfl, map_sub, hh, sub_self]
    have hi (x : A) (hx : x ∈ I) : f x = x := by
      have hz : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      change x - s (q x) = x
      rw [hz, map_zero, sub_zero]
    have hm (x : A) : f x = x * p := by
      simpa [p] using f.map_smul x (1 : A)
    have hp : p ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (hqf 1)
    have he (x : A) (hx : x ∈ I) : x * p = x := (hm x).symm.trans (hi x hx)
    have hsp : star p * p = star p := he _ (hs _ hp)
    have hstar : star p = p := by
      rw [← hsp]; simpa [star_mul] using congrArg star hsp
    refine ⟨p, he _ hp, hstar, le_antisymm ?_ ?_⟩
    · intro x hx
      exact Ideal.mem_span_singleton.mpr ⟨x, by rw [mul_comm, he x hx]⟩
    · exact Ideal.span_le.mpr (by simpa using hp)
