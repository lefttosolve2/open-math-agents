import OMAStatements.S_mo_236372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236372.main := by
  intro G _ _ a b k hk ha hb hgen
  obtain ⟨a', ha'⟩ : ∃ x : Abelianization G, x = Abelianization.of a := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ x : Abelianization G, x = Abelianization.of b := ⟨_, rfl⟩
  have ha2 : a' ^ 2 = 1 := by
    rw [ha', ← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  have hbk : b' ^ (2 ^ k) = 1 := by
    rw [hb', ← map_pow, ← hb, pow_orderOf_eq_one, map_one]
  have hk1 : 1 ≤ k := by
    by_contra h
    have h0 : k = 0 := by omega
    subst h0
    norm_num at hk
  have hak : a' ^ (2 ^ k) = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, mul_comm, pow_mul, ha2, one_pow]
  have hsurjof : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk'_surjective _
  have htop : Subgroup.closure ({a', b'} : Set (Abelianization G)) = ⊤ := by
    have h1 := congrArg (Subgroup.map (Abelianization.of : G →* Abelianization G)) hgen
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ hsurjof, Set.image_pair] at h1
    rw [ha', hb']
    exact h1
  have hexp : ∀ x : Abelianization G, x ^ (2 ^ k) = 1 := by
    intro x
    have hx : x ∈ Subgroup.closure ({a', b'} : Set (Abelianization G)) := by
      rw [htop]
      exact Subgroup.mem_top x
    have hle : Subgroup.closure ({a', b'} : Set (Abelianization G))
        ≤ (powMonoidHom (2 ^ k) : Abelianization G →* Abelianization G).ker := by
      rw [Subgroup.closure_le]
      rintro y (rfl | rfl)
      · exact hak
      · exact hbk
    exact hle hx
  refine ⟨?_, hexp⟩
  have hp : IsPGroup 2 (Abelianization G) := fun g => ⟨k, hexp g⟩
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have hsurj : Function.Surjective
      (fun p : Fin 2 × Fin (2 ^ k) => a' ^ (p.1 : ℕ) * b' ^ (p.2 : ℕ)) := by
    intro x
    have hx : x ∈ Subgroup.closure ({a', b'} : Set (Abelianization G)) := by
      rw [htop]
      exact Subgroup.mem_top x
    obtain ⟨m, l, rfl⟩ := Subgroup.mem_closure_pair.1 hx
    have hm0 := Int.emod_nonneg m (show ((2 : ℕ) : ℤ) ≠ 0 by norm_num)
    have hm1 := Int.emod_lt_of_pos m (show (0 : ℤ) < ((2 : ℕ) : ℤ) by norm_num)
    have hl0 := Int.emod_nonneg l (show ((2 ^ k : ℕ) : ℤ) ≠ 0 by positivity)
    have hl1 := Int.emod_lt_of_pos l (show (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) by positivity)
    have h1 : a' ^ m = a' ^ ((m % ((2 : ℕ) : ℤ)).toNat) := by
      rw [zpow_eq_zpow_emod' m ha2, ← zpow_natCast, Int.toNat_of_nonneg hm0]
    have h3 : b' ^ l = b' ^ ((l % ((2 ^ k : ℕ) : ℤ)).toNat) := by
      rw [zpow_eq_zpow_emod' l hbk, ← zpow_natCast, Int.toNat_of_nonneg hl0]
    refine ⟨(⟨(m % ((2 : ℕ) : ℤ)).toNat, by omega⟩, ⟨(l % ((2 ^ k : ℕ) : ℤ)).toNat, by omega⟩), ?_⟩
    show a' ^ (m % ((2 : ℕ) : ℤ)).toNat * b' ^ (l % ((2 ^ k : ℕ) : ℤ)).toNat = a' ^ m * b' ^ l
    rw [← h1, ← h3]
  have hcard : Nat.card (Abelianization G) ≤ 2 ^ (k + 1) := by
    have h1 := Nat.card_le_card_of_surjective _ hsurj
    have h2 : Nat.card (Fin 2 × Fin (2 ^ k)) = 2 ^ (k + 1) := by
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, pow_succ, mul_comm]
    rwa [h2] at h1
  rw [hn] at hcard ⊢
  exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).1 hcard)
