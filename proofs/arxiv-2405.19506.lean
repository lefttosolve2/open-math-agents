import OMAStatements.S_arxiv_2405_19506
import Mathlib

open MulAction

/- Formalization of the transitivity criterion in Lemma 5.1.3 of
   Coulembier and Flake, arXiv:2405.19506. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  classical
  intro p hp W hfin hne G
  have sylowTransitive (deg : ∃ n : ℕ, Nat.card W = p ^ n)
      (trans : IsPretransitive G W) (P : Sylow p G) : IsPretransitive (P : Subgroup G) W := by
    obtain ⟨n, hn⟩ := deg
    constructor
    intro x y
    let H : Subgroup G := P
    let K := stabilizer H x
    have incl : K.map H.subtype ≤ stabilizer G x := by
      rintro _ ⟨k, hk, rfl⟩
      exact hk
    have hd := Subgroup.index_dvd_of_le incl
    rw [index_stabilizer_of_transitive G x, hn, Subgroup.index_map_subtype] at hd
    have hc : (p ^ n).Coprime H.index :=
      (hp.out.coprime_pow_of_not_dvd P.not_dvd_index).symm
    have horbit : p ^ n ∣ (orbit H x).ncard := by
      rw [← index_stabilizer H x]
      exact hc.dvd_of_dvd_mul_right hd
    have hpos : 0 < (orbit H x).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, mem_orbit_self x⟩
    have hall : orbit H x = Set.univ :=
      (Set.eq_univ_iff_ncard _).mpr (le_antisymm (Set.ncard_le_card _) (hn ▸ Nat.le_of_dvd hpos horbit))
    change y ∈ orbit H x
    rw [hall]
    exact Set.mem_univ y
  refine ⟨⟨?_, ?_⟩, sylowTransitive⟩
  · rintro ⟨H, hH, htrans⟩
    let x : W := Classical.choice hne
    obtain ⟨n, hn⟩ := hH.card_orbit x
    rw [Nat.card_coe_set_eq, orbit_eq_univ, Set.ncard_univ] at hn
    refine ⟨⟨n, hn⟩, ⟨fun a b => ?_⟩⟩
    obtain ⟨g, hg⟩ := exists_smul_eq H a b
    exact ⟨g.val, hg⟩
  · rintro ⟨deg, trans⟩
    let P : Sylow p G := Classical.arbitrary _
    exact ⟨P, P.isPGroup', sylowTransitive deg trans P⟩
