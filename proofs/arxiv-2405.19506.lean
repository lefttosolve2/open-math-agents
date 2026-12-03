import OMAStatements.S_arxiv_2405_19506
import Mathlib

/-!
Sylow subgroups are transitive by an index count: with `Gw` the stabilizer of a point `w`,
`Gw.index = |W| = p ^ n` divides `(P ⊓ Gw).index = Gw.relIndex P * P.index`, and `p` does not divide
`P.index`, so `p ^ n` divides `Gw.relIndex P`, which is the size of the `P`-orbit of `w`.
Conversely a transitive `p`-group has an orbit of prime-power size, which is all of `W`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p _ W _ _ G
  have hp : p.Prime := Fact.out
  have hB : ∀ n : ℕ, Nat.card W = p ^ n → MulAction.IsPretransitive G W →
      ∀ P : Sylow p G, MulAction.IsPretransitive (P : Subgroup G) W := by
    intro n hn hG P
    obtain ⟨w⟩ := (inferInstance : Nonempty W)
    let Gw := MulAction.stabilizer G w
    have h1 : Gw.index = p ^ n := by
      rw [MulAction.index_stabilizer, MulAction.orbit_eq_univ, Set.ncard_univ, hn]
    have h2 : (MulAction.stabilizer (P : Subgroup G) w) = Gw.subgroupOf (P : Subgroup G) :=
      Subgroup.ext fun _ => Iff.rfl
    have h3 : ((P : Subgroup G) ⊓ Gw).relIndex Gw * Gw.index = ((P : Subgroup G) ⊓ Gw).index :=
      Subgroup.relIndex_mul_index inf_le_right
    have h4 : ((P : Subgroup G) ⊓ Gw).relIndex (P : Subgroup G) * (P : Subgroup G).index
        = ((P : Subgroup G) ⊓ Gw).index :=
      Subgroup.relIndex_mul_index inf_le_left
    rw [Subgroup.inf_relIndex_left] at h4
    have h5 : ¬ p ∣ (P : Subgroup G).index := P.not_dvd_index
    have hcop : Nat.Coprime (p ^ n) (P : Subgroup G).index :=
      Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr h5)
    have h6 : p ^ n ∣ Gw.relIndex (P : Subgroup G) := by
      apply hcop.dvd_of_dvd_mul_right
      rw [h4, ← h3, ← h1]
      exact Dvd.intro_left _ rfl
    have h7 : (MulAction.orbit (P : Subgroup G) w).ncard = Gw.relIndex (P : Subgroup G) := by
      rw [← MulAction.index_stabilizer, h2]
      rfl
    have hpos : 0 < (MulAction.orbit (P : Subgroup G) w).ncard :=
      (Set.ncard_pos).mpr (MulAction.nonempty_orbit w)
    have h8 : p ^ n ≤ (MulAction.orbit (P : Subgroup G) w).ncard := by
      rw [h7] at hpos ⊢
      exact Nat.le_of_dvd hpos h6
    have huniv : MulAction.orbit (P : Subgroup G) w = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ, hn]
      exact h8
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ MulAction.orbit (P : Subgroup G) w := huniv ▸ Set.mem_univ x
    have hy : y ∈ MulAction.orbit (P : Subgroup G) w := huniv ▸ Set.mem_univ y
    obtain ⟨g1, hg1⟩ := hx
    obtain ⟨g2, hg2⟩ := hy
    refine ⟨g2 * g1⁻¹, ?_⟩
    rw [← hg1, ← hg2, mul_smul, inv_smul_smul]
  refine ⟨⟨?_, ?_⟩, fun ⟨n, hn⟩ hG => hB n hn hG⟩
  · rintro ⟨H, hH, hHt⟩
    obtain ⟨w⟩ := (inferInstance : Nonempty W)
    obtain ⟨n, hn⟩ := hH.card_orbit w
    refine ⟨⟨n, ?_⟩, ⟨fun x y => ?_⟩⟩
    · rw [MulAction.orbit_eq_univ, Nat.card_univ] at hn
      exact hn
    · obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x y
      exact ⟨(h : G), hh⟩
  · rintro ⟨⟨n, hn⟩, hG⟩
    let P : Sylow p G := default
    exact ⟨(P : Subgroup G), P.isPGroup', hB n hn hG P⟩
