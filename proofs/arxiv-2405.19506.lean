import OMAStatements.S_arxiv_2405_19506
import Mathlib

theorem OMA.sylTrans_2405 {p : ℕ} [hp : Fact p.Prime] {G W : Type*} [Group G] [Finite G]
    [MulAction G W] [Finite W] (w : W) (n : ℕ) (hW : Nat.card W = p ^ n)
    [MulAction.IsPretransitive G W] (P : Sylow p G) :
    MulAction.IsPretransitive (P : Subgroup G) W := by
  set S := MulAction.stabilizer G w with hS
  have h1 : S.index = p ^ n := by
    rw [hS, MulAction.index_stabilizer_of_transitive, hW]
  have h2 : MulAction.stabilizer (P : Subgroup G) w = S.subgroupOf (P : Subgroup G) := by
    ext g; simp [hS, Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]; rfl
  have h3 : (MulAction.orbit (P : Subgroup G) w).ncard = S.relIndex (P : Subgroup G) := by
    rw [← MulAction.index_stabilizer, h2]; rfl
  have h4 : ((P : Subgroup G) ⊓ S).relIndex (P : Subgroup G) * (P : Subgroup G).index
      = ((P : Subgroup G) ⊓ S).index := Subgroup.relIndex_mul_index inf_le_left
  have h5 : S.index ∣ ((P : Subgroup G) ⊓ S).index := Subgroup.index_dvd_of_le inf_le_right
  rw [Subgroup.inf_relIndex_left] at h4
  have hcop : Nat.Coprime (p ^ n) (P : Subgroup G).index :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 P.not_dvd_index)
  have h6 : p ^ n ∣ S.relIndex (P : Subgroup G) := by
    rw [← h1] at hcop ⊢
    exact hcop.dvd_of_dvd_mul_right (h4 ▸ h5)
  have h7 : S.relIndex (P : Subgroup G) ≠ 0 := by
    rw [← h3]
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨w, MulAction.mem_orbit_self w⟩ |>.ne'
  have h8 : p ^ n ≤ (MulAction.orbit (P : Subgroup G) w).ncard := by
    rw [h3]; exact Nat.le_of_dvd (Nat.pos_of_ne_zero h7) h6
  rw [MulAction.isPretransitive_iff_orbit_eq_univ w]
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ (Set.toFinite _)
  rw [Set.ncard_univ, hW]; exact h8

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p _ W _ _ G
  have key : (∃ n : ℕ, Nat.card W = p ^ n) → MulAction.IsPretransitive G W →
      ∀ P : Sylow p G, MulAction.IsPretransitive (P : Subgroup G) W := by
    rintro ⟨n, hn⟩ hG P
    obtain ⟨w⟩ := ‹Nonempty W›
    exact OMA.sylTrans_2405 w n hn P
  refine ⟨⟨?_, ?_⟩, key⟩
  · rintro ⟨H, hH, hHt⟩
    obtain ⟨w⟩ := ‹Nonempty W›
    have hidx : (MulAction.stabilizer H w).index = Nat.card W :=
      MulAction.index_stabilizer_of_transitive H w
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card.1 hH)
    have hd : Nat.card W ∣ p ^ k := hk ▸ hidx ▸ Subgroup.index_dvd_card _
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hd
    refine ⟨⟨m, hm⟩, ?_⟩
    rw [MulAction.isPretransitive_iff_base w]
    intro x
    obtain ⟨h, rfl⟩ := hHt.exists_smul_eq w x
    exact ⟨(h : G), rfl⟩
  · rintro ⟨hn, hG⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    exact ⟨P, P.isPGroup', key hn hG P⟩
