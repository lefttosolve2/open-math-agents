import OMAReductions.R_Erdos273_erdos_273_R1

/-!
# Step H1 of the reduction Erdos273.erdos_273.R1

A finite cover is a finite set `P` of primes from 5 with one residue `a p` for each modulus `p - 1`,
such that every `n` below `L`, the least common multiple of the moduli, lies in a chosen class.
Each modulus divides `L`, so an integer `z` and its remainder `z % L` lie in the same classes, and
the chosen classes cover `ℤ`. Each modulus `p - 1` is at least 4, so its ideal is neither `⊥` nor
`⊤`, and distinct primes give distinct ideals.

Only Mathlib is used; no upstream theorem is invoked.
-/

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1.H1 := by
  intro h
  obtain ⟨P, a, -, hP, hcov⟩ := h
  have hL : 0 < P.lcm (fun p => p - 1) := by
    refine Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun p hp => ?_)
    have := (hP p hp).2
    omega
  refine ⟨{
    ι := {p // p ∈ P}
    residue := fun i => (a i.1 : ℤ)
    moduli := fun i => Ideal.span {((i.1 - 1 : ℕ) : ℤ)}
    unionCovers := ?_
    ne_bot := ?_
    ne_top := ?_
    injective_moduli := ?_ }, ?_⟩
  · refine Set.eq_univ_of_forall fun z => ?_
    have hLz : (0 : ℤ) < ((P.lcm (fun p => p - 1) : ℕ) : ℤ) := by exact_mod_cast hL
    have hnn := Int.emod_nonneg z hLz.ne'
    have hlt := Int.emod_lt_of_pos z hLz
    obtain ⟨p, hp, hmod⟩ := hcov (z % ((P.lcm (fun p => p - 1) : ℕ) : ℤ)).toNat (by omega)
    refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Set.mem_add.mpr ⟨(a p : ℤ), rfl, z - a p, ?_, by ring⟩⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    have hdvdL : ((p - 1 : ℕ) : ℤ) ∣ ((P.lcm (fun p => p - 1) : ℕ) : ℤ) := by
      exact_mod_cast Finset.dvd_lcm hp
    have h1 : ((p - 1 : ℕ) : ℤ) ∣ z - z % ((P.lcm (fun p => p - 1) : ℕ) : ℤ) :=
      hdvdL.trans (Int.dvd_self_sub_of_emod_eq rfl)
    have h2 := Nat.modEq_iff_dvd.mp hmod
    rw [Int.toNat_of_nonneg hnn] at h2
    have key : z - (a p : ℤ)
        = (z - z % ((P.lcm (fun p => p - 1) : ℕ) : ℤ))
          - ((a p : ℤ) - z % ((P.lcm (fun p => p - 1) : ℕ) : ℤ)) := by ring
    rw [key]
    exact dvd_sub h1 h2
  · intro i
    rw [Ne, Ideal.span_singleton_eq_bot]
    have := (hP i.1 i.2).2
    omega
  · intro i
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    have := (hP i.1 i.2).2
    omega
  · intro i j h
    have hass := Int.associated_iff_natAbs.mp (Ideal.span_singleton_eq_span_singleton.mp h)
    rw [Int.natAbs_natCast, Int.natAbs_natCast] at hass
    have hi := (hP i.1 i.2).2
    have hj := (hP j.1 j.2).2
    exact Subtype.ext (by omega)
  · intro i
    exact ⟨i.1, (hP i.1 i.2).1, (hP i.1 i.2).2, rfl⟩
