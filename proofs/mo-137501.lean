import OMAStatements.S_mo_137501

theorem OMA.solution : type_of% @OMA.S_mo_137501.main := by
  intro n hn N hN hP
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨a⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hNt : Nontrivial N := by
    obtain ⟨b, hb⟩ := exists_ne a
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N a b
    refine ⟨g, 1, ?_⟩
    intro h
    apply hb
    rw [← hg, h, one_smul]
  -- an element of N fixing every point is trivial
  have hfix : ∀ g : N, (∀ x : Fin n, g • x = x) → g = 1 := by
    intro g h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact h x
  have hZ : Subgroup.center N ≠ ⊥ := Group.IsNilpotent.center_ne_bot N
  have hblock := MulAction.IsBlock.orbit_of_normal (G := N) (N := Subgroup.center N) a
  have htriv := hP.isTrivialBlock_of_isBlock hblock
  -- the center acts transitively
  have hZtrans : ∀ x : Fin n, ∃ z ∈ Subgroup.center N, z • a = x := by
    rcases htriv with hs | hu
    · exfalso
      apply hZ
      rw [Subgroup.eq_bot_iff_forall]
      intro z hz
      have hza : z • a = a := by
        apply hs
        · exact ⟨⟨z, hz⟩, rfl⟩
        · exact MulAction.mem_orbit_self a
      apply hfix
      intro x
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq N a x
      rw [smul_smul, ← Subgroup.mem_center_iff.1 hz g, ← smul_smul, hza]
    · intro x
      have : x ∈ MulAction.orbit (Subgroup.center N) a := by rw [hu]; trivial
      obtain ⟨⟨z, hz⟩, h⟩ := this
      exact ⟨z, hz, h⟩
  -- trivial stabiliser
  have hL : ∀ g : N, g • a = a → g = 1 := by
    intro g hg
    apply hfix
    intro x
    obtain ⟨z, hz, rfl⟩ := hZtrans x
    rw [smul_smul, Subgroup.mem_center_iff.1 hz g, ← smul_smul, hg]
  have hinj : Function.Injective (fun g : N => g • a) := by
    intro g h hgh
    have : (h⁻¹ * g) • a = a := by
      simp only at hgh
      rw [mul_smul, hgh, inv_smul_smul]
    have := hL _ this
    exact (inv_mul_eq_one.1 this).symm
  have hsurj : Function.Surjective (fun g : N => g • a) := fun x => MulAction.exists_smul_eq N a x
  have hcard : Nat.card N = n := by
    rw [Nat.card_eq_of_bijective _ ⟨hinj, hsurj⟩]
    simp
  -- N is commutative: every element is central
  have hcomm : ∀ g : N, g ∈ Subgroup.center N := by
    intro g
    obtain ⟨z, hz, hzg⟩ := hZtrans (g • a)
    have h1 : z⁻¹ * g = 1 := hL _ (by rw [mul_smul, ← hzg, inv_smul_smul])
    have : g = z := (inv_mul_eq_one.1 h1).symm
    rw [this]; exact hz
  haveI : IsMulCommutative N := ⟨⟨fun x y => Subgroup.mem_center_iff.1 (hcomm y) x⟩⟩
  haveI : IsSimpleGroup N := ⟨fun H _ => ?_⟩
  · have hpr : (Nat.card N).Prime := (Group.is_simple_iff_prime_card.1 this)
    rw [hcard] at hpr
    haveI : Fact n.Prime := ⟨hpr⟩
    exact ⟨hpr, hcard, isCyclic_of_prime_card hcard⟩
  · have hb := MulAction.IsBlock.of_orbit (G := N) (H := H) (a := a) (by
      intro g hg
      rw [MulAction.mem_stabilizer_iff] at hg
      rw [hL g hg]; exact H.one_mem)
    rcases hP.isTrivialBlock_of_isBlock hb with hs | hu
    · left
      rw [Subgroup.eq_bot_iff_forall]
      intro h hh
      apply hL
      apply hs
      · exact ⟨⟨h, hh⟩, rfl⟩
      · exact MulAction.mem_orbit_self a
    · right
      rw [Subgroup.eq_top_iff']
      intro g
      have : g • a ∈ MulAction.orbit H a := by rw [hu]; trivial
      obtain ⟨⟨h, hh⟩, hg⟩ := this
      have : h = g := hinj hg
      rw [← this]; exact hh
