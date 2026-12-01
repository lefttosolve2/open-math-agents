import OMAStatements.S_mo_215361

namespace OMA.ChunkCounting

/-- Choosing one point from each forbidden set makes a tuple that is
contained in its own block and in none of the preceding blocks. -/
theorem tuple_count {d m k : ℕ} (S : Fin m → Finset (Fin d))
    (F : Fin m → Fin k → Finset (Fin d))
    (within : ∀ i c, F i c ⊆ S i)
    (avoids : ∀ i j, i < j → ∃ c, Disjoint (S i) (F j c)) :
    ∑ i, ∏ c, (F i c).card ≤ d ^ k := by
  classical
  let tuples (i : Fin m) := Fintype.piFinset (F i)
  have earlier (i j : Fin m) (hij : i < j) : Disjoint (tuples i) (tuples j) := by
    apply Finset.disjoint_left.mpr
    intro p hi hj
    obtain ⟨c, hc⟩ := avoids i j hij
    exact Finset.disjoint_left.mp hc (within i c (Fintype.mem_piFinset.mp hi c))
      (Fintype.mem_piFinset.mp hj c)
  have disj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint tuples := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact earlier i j hij
    · exact (earlier j i hji).symm
  calc
    ∑ i, ∏ c, (F i c).card = ∑ i, (tuples i).card := by simp [tuples]
    _ = (Finset.univ.biUnion tuples).card := (Finset.card_biUnion disj).symm
    _ ≤ Fintype.card (Fin k → Fin d) := Finset.card_le_univ _
    _ = d ^ k := by simp

open OMA.S_mo_215361

/-- With m blocks and a forbidden set of size at least a for each of k chunks,
there must be room in the universe for at least m times a^k ordered tuples. -/
theorem design_bound {d m n k : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (design : HasChunkDesign d m n k a) : (m : ℝ) * a ^ k ≤ (d : ℝ) ^ k := by
  classical
  obtain ⟨blocks, _, hblocks⟩ := design
  choose forbidden chunk monotone bounds distinct avoid using hblocks
  have contained (i : Fin m) (c : Fin k) : forbidden i c ⊆ blocks i :=
    (bounds i c).1
  have avoids (i j : Fin m) (hij : i < j) : ∃ c, Disjoint (blocks i) (forbidden j c) := by
    let r : Fin j.val := ⟨i.val, hij⟩
    exact ⟨chunk j r, avoid j r⟩
  have count : ∑ i, ∏ c, ((forbidden i c).card : ℝ) ≤ (d : ℝ) ^ k := by
    exact_mod_cast tuple_count blocks forbidden contained avoids
  calc
    (m : ℝ) * a ^ k = ∑ _i : Fin m, ∏ _c : Fin k, a := by simp
    _ ≤ ∑ i, ∏ c, ((forbidden i c).card : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.prod_le_prod (fun _ _ => ha) (fun c _ => (bounds i c).2)
    _ ≤ (d : ℝ) ^ k := count

end OMA.ChunkCounting

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215361.main) := by
  rintro ⟨β, C, hβ, _, _, L, hall⟩
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (max (L : ℝ) (C / β))
  have hL : (L : ℝ) < ℓ := lt_of_le_of_lt (le_max_left _ _) hℓ
  have hLnat : L < ℓ := by exact_mod_cast hL
  have hpos : 0 < (ℓ : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg L) hL
  have hlarge : C < (ℓ : ℝ) * β :=
    (div_lt_iff₀ hβ).mp (lt_of_le_of_lt (le_max_right _ _) hℓ)
  obtain ⟨d, hd, hdesign⟩ := hall ℓ hLnat.le
  have hstrict : (d : ℝ) < (ℓ : ℝ) * (β * ℓ) := by
    calc
      (d : ℝ) ≤ C * ℓ := hd
      _ < ((ℓ : ℝ) * β) * ℓ := mul_lt_mul_of_pos_right hlarge hpos
      _ = (ℓ : ℝ) * (β * ℓ) := mul_assoc _ _ _
  have hsq := mul_self_lt_mul_self (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) hstrict
  have hbound := OMA.ChunkCounting.design_bound (mul_nonneg hβ.le hpos.le) hdesign
  push_cast at hbound
  nlinarith only [hsq, hbound]
