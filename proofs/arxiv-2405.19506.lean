import OMAStatements.S_arxiv_2405_19506
import Mathlib

lemma OMA.sylow_pretrans (p : ℕ) [Fact p.Prime] (W : Type) [Finite W] [Nonempty W]
    (G : Subgroup (Equiv.Perm W)) (n : ℕ) (hn : Nat.card W = p ^ n)
    (hG : MulAction.IsPretransitive G W) (P : Sylow p G) :
    MulAction.IsPretransitive (P : Subgroup G) W := by
  classical
  haveI : Finite G := inferInstance
  have hp : p.Prime := Fact.out
  obtain ⟨w⟩ := ‹Nonempty W›
  have ha : (MulAction.stabilizer G w).index = p ^ n := by
    rw [MulAction.index_stabilizer_of_transitive, hn]
  have hb : ¬ p ∣ (P : Subgroup G).index := P.not_dvd_index
  have hcop : Nat.Coprime (p ^ n) (P : Subgroup G).index :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).2 hb)
  have h1 : ((P : Subgroup G) ⊓ MulAction.stabilizer G w).relIndex (P : Subgroup G)
      * (P : Subgroup G).index = ((P : Subgroup G) ⊓ MulAction.stabilizer G w).index :=
    Subgroup.relIndex_mul_index inf_le_left
  have h2 : ((P : Subgroup G) ⊓ MulAction.stabilizer G w).relIndex (MulAction.stabilizer G w)
      * (MulAction.stabilizer G w).index
      = ((P : Subgroup G) ⊓ MulAction.stabilizer G w).index :=
    Subgroup.relIndex_mul_index inf_le_right
  have h3 : p ^ n ∣ ((P : Subgroup G) ⊓ MulAction.stabilizer G w).relIndex (P : Subgroup G)
      * (P : Subgroup G).index := by
    rw [h1, ← h2, ha]; exact dvd_mul_left _ _
  have h4 : p ^ n ∣ (MulAction.stabilizer G w).relIndex (P : Subgroup G) := by
    have := hcop.dvd_of_dvd_mul_right h3
    rwa [inf_comm, Subgroup.inf_relIndex_right] at this
  have hstab : MulAction.stabilizer (P : Subgroup G) w
      = (MulAction.stabilizer G w).subgroupOf (P : Subgroup G) := by
    ext k
    simp [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.smul_def]
  have h5 : (MulAction.stabilizer G w).relIndex (P : Subgroup G)
      = (MulAction.orbit (P : Subgroup G) w).ncard := by
    rw [Subgroup.relIndex, ← hstab, MulAction.index_stabilizer]
  have h6 : (MulAction.orbit (P : Subgroup G) w).ncard ≤ Nat.card W := Set.ncard_le_card _
  have h7 : 0 < (MulAction.orbit (P : Subgroup G) w).ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 (MulAction.nonempty_orbit w)
  have h8 : (MulAction.orbit (P : Subgroup G) w).ncard = Nat.card W := by
    rw [h5] at h4
    rw [hn] at h6 ⊢
    exact le_antisymm h6 (Nat.le_of_dvd h7 h4)
  have h9 : MulAction.orbit (P : Subgroup G) w = Set.univ := (Set.eq_univ_iff_ncard _).2 h8
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ MulAction.orbit (P : Subgroup G) w := h9 ▸ Set.mem_univ x
  have hy : y ∈ MulAction.orbit (P : Subgroup G) w := h9 ▸ Set.mem_univ y
  obtain ⟨k₁, rfl⟩ := MulAction.mem_orbit_iff.1 hx
  obtain ⟨k₂, rfl⟩ := MulAction.mem_orbit_iff.1 hy
  exact ⟨k₂ * k₁⁻¹, by rw [mul_smul, inv_smul_smul]⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p _ W _ _ G
  haveI : Finite G := inferInstance
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨H, hH, hHt⟩
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨?_, ⟨fun x y => ?_⟩⟩
    · have h := MulAction.index_stabilizer_of_transitive H w
      rw [← h]
      exact hH.index _
    · obtain ⟨h, hh⟩ := hHt.exists_smul_eq x y
      exact ⟨(h : G), hh⟩
  · rintro ⟨⟨n, hn⟩, hG⟩
    let P : Sylow p G := default
    exact ⟨(P : Subgroup G), P.isPGroup', OMA.sylow_pretrans p W G n hn hG P⟩
  · rintro ⟨n, hn⟩ hG P
    exact OMA.sylow_pretrans p W G n hn hG P
