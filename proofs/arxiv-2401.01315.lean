import OMAStatements.S_arxiv_2401_01315

/-- The automorphism group of a finite group `K` has at most `(|K| - 1)!` elements. -/
theorem OMA.S_arxiv_2401_01315.card_mulAut_le (K : Type) [Group K] [Finite K] :
    Finite (MulAut K) ∧ Nat.card (MulAut K) ≤ (Nat.card K - 1).factorial := by
  classical
  let r : MulAut K → Equiv.Perm {x : K // x ≠ 1} := fun f =>
    f.toEquiv.subtypeEquiv (fun x => by simp)
  have hr : Function.Injective r := by
    intro f g hfg
    ext x
    by_cases hx : x = 1
    · simp [hx]
    · have := congrArg (fun σ => (σ ⟨x, hx⟩ : K)) hfg
      simpa [r] using this
  have hc : Nat.card {x : K // x ≠ 1} = Nat.card K - 1 := by
    have := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  have : Finite (MulAut K) := Finite.of_injective r hr
  refine ⟨this, ?_⟩
  calc Nat.card (MulAut K) ≤ Nat.card (Equiv.Perm {x : K // x ≠ 1}) :=
        Nat.card_le_card_of_injective r hr
    _ = (Nat.card K - 1).factorial := by rw [Nat.card_perm, hc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_01315.main := by
  intro F G H _ _ _ _ ι φ hφ hexact n i hH
  obtain ⟨S, hSi, hS⟩ := hH
  let K : Subgroup G := φ.ker
  have : Finite K := by
    have hs : Function.Surjective (ι.rangeRestrict) := MonoidHom.rangeRestrict_surjective ι
    have : Finite ι.range := Finite.of_surjective _ hs
    rw [hexact] at *
    exact this
  have hKF : Nat.card K ≤ Nat.card F := by
    have hs : Function.Surjective (ι.rangeRestrict) := MonoidHom.rangeRestrict_surjective ι
    have h1 := Nat.card_le_card_of_surjective _ hs
    have h2 : Nat.card ι.range = Nat.card K := by rw [hexact]
    omega
  obtain ⟨hfin, hcard⟩ := OMA.S_arxiv_2401_01315.card_mulAut_le K
  let G' : Subgroup G := S.comap φ
  let C : Subgroup G := (MulAut.conjNormal (H := K)).ker
  refine ⟨G' ⊓ C, ?_, ?_⟩
  · have hG' : G'.index = i := by rw [← hSi]; exact Subgroup.index_comap_of_surjective S hφ
    have hC : C.index ≤ (Nat.card F - 1).factorial := by
      rw [Subgroup.index_ker]
      calc Nat.card (MulAut.conjNormal (H := K)).range ≤ Nat.card (MulAut K) :=
            Finite.card_subtype_le _
        _ ≤ (Nat.card K - 1).factorial := hcard
        _ ≤ (Nat.card F - 1).factorial := Nat.factorial_le (by omega)
    calc (G' ⊓ C).index ≤ G'.index * C.index := Subgroup.index_inf_le
      _ ≤ i * (Nat.card F - 1).factorial := by rw [hG']; exact Nat.mul_le_mul_left _ hC
  · set T := G' ⊓ C with hT
    let f : T →* S := (φ.comp T.subtype).codRestrict S (fun x => x.2.1)
    have hD : derivedSeries T n ≤ f.ker := by
      intro x hx
      have := map_derivedSeries_le_derivedSeries f n (Subgroup.mem_map_of_mem f hx)
      rw [hS] at this
      exact this
    rw [derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hyK : (y : G) ∈ K := by
      have := hD hy
      rw [MonoidHom.mem_ker] at this
      rw [MonoidHom.mem_ker]
      exact congrArg Subtype.val this
    have hxC : (x : G) ∈ C := x.2.2
    rw [MonoidHom.mem_ker] at hxC
    have h := congrArg (fun a : MulAut K => ((a ⟨y, hyK⟩ : K) : G)) hxC
    simp only [MulAut.conjNormal_apply] at h
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    change (x : G) * y * (x : G)⁻¹ = y at h
    rw [mul_inv_eq_iff_eq_mul] at h
    first | exact h | exact h.symm
