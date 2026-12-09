import OMAStatements.S_mo_294690

open OMA.S_mo_294690

theorem OMA.solution : type_of% @OMA.S_mo_294690.main := by
  intro R _ I hI hfg
  have hcomp : IsCompactElement I := (Submodule.fg_iff_compact I).mp hfg
  constructor
  · rintro ⟨J, hJ, huniq⟩
    have hbelow : ∀ K : Ideal R, ¬ I ≤ K → K ≤ J := by
      intro K hK
      obtain ⟨m, hKm, hm⟩ := zorn_le_nonempty₀ {K : Ideal R | ¬ I ≤ K} (by
        intro c hcs hc y hy
        refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
        intro hle
        rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at hcomp
        obtain ⟨z, hzc, hz⟩ := hcomp c ⟨y, hy⟩ hc.directedOn hle
        exact hcs hzc hz) K hK
      have := huniq m hm
      rw [this] at hKm
      exact hKm
    obtain ⟨y, hyI, hyJ⟩ : ∃ y ∈ I, y ∉ J := by
      by_contra h
      push Not at h
      exact hJ.1 (fun y hy => h y hy)
    have hspan : I = Ideal.span {y} := by
      apply le_antisymm
      · by_contra hn
        exact hyJ (hbelow _ hn (Ideal.mem_span_singleton_self y))
      · rw [Ideal.span_le]
        simpa using hyI
    refine ⟨y, hspan, ?_⟩
    intro a b hab
    by_contra hcon
    push Not at hcon
    have hnd : ∀ x : R, ¬ x ∣ y → x ∈ J := by
      intro x hx
      apply hbelow (Ideal.span {x}) _ (Ideal.mem_span_singleton_self x)
      rw [hspan, Ideal.span_singleton_le_span_singleton]
      exact hx
    have h1 := hnd a hcon.1
    have h2 := hnd b hcon.2
    have h3 : a + b ∈ J := J.add_mem h1 h2
    apply hJ.1
    rw [hspan, Ideal.span_le]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨c, hc⟩ := hab
    rw [SetLike.mem_coe, hc]
    exact J.mul_mem_right c h3
  · rintro ⟨y, hspan, hcond⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      apply hI
      rw [hspan]
      simp
    let J : Ideal R :=
      { carrier := {x | ¬ x ∣ y}
        zero_mem' := by
          intro h
          exact hy0 (zero_dvd_iff.mp h)
        add_mem' := by
          intro a b ha hb h
          rcases hcond a b h with h' | h'
          · exact ha h'
          · exact hb h'
        smul_mem' := by
          intro c x hx h
          exact hx (dvd_trans (dvd_mul_left x c) h) }
    have hmemJ : ∀ x, x ∈ J ↔ ¬ x ∣ y := fun x => Iff.rfl
    have hnJ : ¬ I ≤ J := by
      intro h
      have : y ∈ J := h (by rw [hspan]; exact Ideal.mem_span_singleton_self y)
      exact (hmemJ y).mp this (dvd_refl y)
    have hyK : ∀ K : Ideal R, ¬ I ≤ K → ∀ x ∈ K, ¬ x ∣ y := by
      intro K hK x hx hxy
      apply hK
      rw [hspan, Ideal.span_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨c, hc⟩ := hxy
      rw [SetLike.mem_coe, hc]
      exact K.mul_mem_right c hx
    have hmax : Maximal (fun K : Ideal R => ¬ I ≤ K) J := by
      refine ⟨hnJ, ?_⟩
      intro K hK hJK x hx
      exact (hmemJ x).mpr (hyK K hK x hx)
    refine ⟨J, hmax, ?_⟩
    intro J' hJ'
    apply le_antisymm
    · exact fun x hx => (hmemJ x).mpr (hyK J' hJ'.1 x hx)
    · exact hJ'.2 hnJ (fun x hx => (hmemJ x).mpr (hyK J' hJ'.1 x hx))
