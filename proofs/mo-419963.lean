import OMAStatements.S_mo_419963

open OMA.S_mo_419963 TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  have hr (a : A k) (w : k × k) : inr w * a = inr (a.fst • w) := by
    apply TrivSqZeroExt.ext
    · simp
    · simp
  have hu (x : A k) : x ∈ U k ↔ ∃ t : k, x = inr (t, 0) := by
    rw [U, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.fst, by simp [u, hr, Prod.smul_mk]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨inl t, by simp [u, hr, Prod.smul_mk]⟩
  have hv (x : A k) : x ∈ V k ↔ ∃ t : k, x = inr (0, t) := by
    rw [V, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.fst, by simp [v, hr, Prod.smul_mk]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨inl t, by simp [v, hr, Prod.smul_mk]⟩
  have hune : (u k : A k) ≠ 0 := by
    intro h
    simpa [u] using congrArg (fun x : A k => x.snd.1) h
  have hvne : (v k : A k) ≠ 0 := by
    intro h
    simpa [v] using congrArg (fun x : A k => x.snd.2) h
  have hU : u k ∈ U k := Ideal.subset_span (by simp)
  have hV : v k ∈ V k := Ideal.subset_span (by simp)
  refine ⟨?_, ?_, disjoint_iff_inf_le.mpr ?_, ?_⟩
  · apply isAtom_iff_le_of_ge.mpr
    refine ⟨fun h => hune (by simpa [h] using hU), ?_⟩
    intro I hI hIU
    obtain ⟨x, hx, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨t, rfl⟩ := (hu x).mp (hIU hx)
    have ht : t ≠ 0 := by rintro rfl; exact hxne (by exact inr_zero _)
    apply Ideal.span_le.mpr
    intro y hy
    have : y = u k := by simpa using hy
    subst y
    simpa [u, ht, inl_mul_inr, Prod.smul_mk] using I.mul_mem_left (inl t⁻¹) hx
  · apply isAtom_iff_le_of_ge.mpr
    refine ⟨fun h => hvne (by simpa [h] using hV), ?_⟩
    intro I hI hIV
    obtain ⟨x, hx, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨t, rfl⟩ := (hv x).mp (hIV hx)
    have ht : t ≠ 0 := by rintro rfl; exact hxne (by exact inr_zero _)
    apply Ideal.span_le.mpr
    intro y hy
    have : y = v k := by simpa using hy
    subst y
    simpa [v, ht, inl_mul_inr, Prod.smul_mk] using I.mul_mem_left (inl t⁻¹) hx
  · intro x hx
    obtain ⟨a, ha⟩ := (hu x).mp hx.1
    obtain ⟨b, hb⟩ := (hv x).mp hx.2
    have ha0 : a = 0 := by simpa using congrArg (fun x : A k => x.snd.1) (ha.symm.trans hb)
    rw [ha, ha0]
    exact Ideal.zero_mem _
  · rintro ⟨e, he, himg⟩
    have hef : e.fst * e.fst = e.fst := by
      simpa using congrArg (fun a : A k => a.fst) he
    have he' : e.fst = 0 ∨ e.fst = 1 := by
      have hz : e.fst * (e.fst - 1) = 0 := by rwa [mul_sub, mul_one, sub_eq_zero]
      exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
    rcases he' with hz | ho
    · have ht : u k ∈ (fun x : A k => x * e) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) :=
        himg.symm ▸ hU
      obtain ⟨x, hx, hxe⟩ := ht
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨s, rfl⟩ := (hu a).mp ha
      obtain ⟨t, rfl⟩ := (hv b).mp hb
      exact hune (by simpa [add_mul, hr, hz, inr_zero] using hxe.symm)
    · have hvi : v k * e ∈ U k := by
        change v k * e ∈ (U k : Set (A k))
        rw [← himg]
        exact ⟨v k, (show V k ≤ U k ⊔ V k from le_sup_right) hV, rfl⟩
      have hve : v k * e = v k := by simp [v, hr, Prod.smul_mk, ho]
      obtain ⟨t, ht⟩ := (hu _).mp (hve ▸ hvi)
      simpa [v] using congrArg (fun x : A k => x.snd.2) ht
