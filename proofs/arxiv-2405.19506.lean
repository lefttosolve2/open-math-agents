import OMAStatements.S_arxiv_2405_19506

open MulAction

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19506.main := by
  intro p hp W _ _ G
  have hpp := hp.out
  have trans_of_orbit : ∀ (H : Subgroup G) (w : W), orbit H w = Set.univ →
      IsPretransitive H W := by
    intro H w h
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ orbit H w := by rw [h]; trivial
    have hy : y ∈ orbit H w := by rw [h]; trivial
    obtain ⟨g1, rfl⟩ := hx
    obtain ⟨g2, rfl⟩ := hy
    exact ⟨g2 * g1⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  have part2 : (∃ n : ℕ, Nat.card W = p ^ n) → IsPretransitive G W →
      ∀ P : Sylow p G, IsPretransitive (P : Subgroup G) W := by
    rintro ⟨n, hn⟩ hG P
    obtain ⟨w⟩ := ‹Nonempty W›
    have hGidx : (stabilizer G w).index = Nat.card W := index_stabilizer_of_transitive G w
    have hGcard : Nat.card (stabilizer G w) * Nat.card W = Nat.card G := by
      rw [← hGidx]; exact Subgroup.card_mul_index _
    have hPcard : Nat.card (stabilizer (P : Subgroup G) w) * (orbit (P : Subgroup G) w).ncard =
        Nat.card (P : Subgroup G) := by
      rw [← index_stabilizer]; exact Subgroup.card_mul_index _
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp
      ((P.isPGroup').to_subgroup (stabilizer (P : Subgroup G) w))
    have hdvd : p ^ b ∣ Nat.card (stabilizer G w) := by
      rw [← hb]
      have hle : (stabilizer (P : Subgroup G) w).map (P : Subgroup G).subtype ≤ stabilizer G w := by
        rintro _ ⟨g, hg, rfl⟩
        exact hg
      have h1 := Subgroup.card_dvd_of_le hle
      rwa [Subgroup.card_map_of_injective (Subgroup.subtype_injective _)] at h1
    have hPa := P.card_eq_multiplicity
    set a := (Nat.card G).factorization p
    have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
    have hba : b + n ≤ a := by
      rw [← hpp.pow_dvd_iff_le_factorization hG0, pow_add, ← hGcard, hn]
      exact Nat.mul_dvd_mul_right hdvd _
    rw [hb, hPa] at hPcard
    have horb : (orbit (P : Subgroup G) w).ncard = p ^ (a - b) := by
      have hpb : 0 < p ^ b := pow_pos hpp.pos _
      have e : p ^ a = p ^ b * p ^ (a - b) := by rw [← pow_add]; congr 1; omega
      rw [e] at hPcard
      exact Nat.eq_of_mul_eq_mul_left hpb hPcard
    apply trans_of_orbit _ w
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    · rw [Set.ncard_univ, horb, hn]
      exact Nat.pow_le_pow_right hpp.pos (by omega)
  refine ⟨⟨?_, ?_⟩, part2⟩
  · rintro ⟨H, hH, hHt⟩
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
      have hidx : (stabilizer H w).index = Nat.card W := index_stabilizer_of_transitive H w
      have hd : Nat.card W ∣ Nat.card H := by
        rw [← hidx]; exact Subgroup.index_dvd_card _
      rw [hk] at hd
      obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hpp).mp hd
      exact ⟨m, hm⟩
    · refine ⟨fun x y => ?_⟩
      obtain ⟨h, hh⟩ := hHt.exists_smul_eq x y
      exact ⟨(h : G), hh⟩
  · rintro ⟨hn, hG⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    exact ⟨P, P.isPGroup', part2 hn hG P⟩
