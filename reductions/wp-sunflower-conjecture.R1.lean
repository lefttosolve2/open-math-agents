import OMAStatements.S_wp_sunflower_conjecture

-- Reduction wp-sunflower-conjecture.R1 of the Sunflower Conjecture
-- Credit: @ihateSAS

/-!
Erdos-Rado Sunflower Theorem and 3-Petal vs Higher-Petal Reduction

Proves unconditionally:
1. Full 1960 Erdos-Rado Sunflower Theorem (`erdos_rado_sunflower`): for every `k`, `r > 2`, and `n`,
   every `k`-uniform set family `F` over `Fin n` with `k.factorial * (r - 1) ^ k < F.card` contains
   an `r`-petal sunflower `G ⊆ F` (`G.card = r`) with common pairwise intersection core `Y`.
2. Bounded-Uniformity Resolution (`sunflower_of_le_sq`): since `k.factorial ≤ k ^ k`, all
   uniformities `0 ≤ k ≤ r ^ 2` satisfy `k.factorial * (r - 1) ^ k ≤ (r ^ 2 * (r - 1)) ^ k` and are
   resolved unconditionally with exponential base `r ^ 2 * (r - 1)` (`18` for `r = 3`).
3. Linear-Universe Exclusion (`four_mul_lt_of_sixteen_pow_lt`): since `F.card ≤ 2 ^ n`, every family
   exceeding `C ^ k` for `16 ≤ C` necessarily lives in a universe of size `4 * k < n`.

Splits the remaining `r ^ 2 < k`, `4 * k < n` regime into:
* `H1`: Erdos's 3-petal sunflower conjecture (`r = 3`, `9 < k`, `4 * k < n`).
* `H2`: Higher-petal sunflower conjecture (`4 ≤ r`, `r ^ 2 < k`, `4 * k < n`).
-/

namespace OMA.R_wp_sunflower_conjecture_R1

/-- Every finite set of cardinality at least `r` contains a subset of cardinality `r`. -/
private lemma exists_subset_of_le_card {α : Type} [DecidableEq α] :
    ∀ (s : Finset α) {r : ℕ}, r ≤ s.card → ∃ t : Finset α, t ⊆ s ∧ t.card = r := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro r hr
    have hr0 : r = 0 := by
      rw [Finset.card_empty] at hr
      omega
    exact ⟨∅, Finset.Subset.refl _, by rw [Finset.card_empty, hr0]⟩
  | insert a s ha ih =>
    intro r hr
    rw [Finset.card_insert_of_notMem ha] at hr
    rcases (by omega : r ≤ s.card ∨ r = s.card + 1) with hle | rfl
    · obtain ⟨t, hts, htc⟩ := ih hle
      exact ⟨t, hts.trans (Finset.subset_insert a s), htc⟩
    · exact ⟨insert a s, Finset.Subset.refl _, Finset.card_insert_of_notMem ha⟩

/-- Uniform upper bound on the cardinality of a `Finset.biUnion`. -/
private lemma card_biUnion_le_mul {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (m : ℕ) (hf : ∀ x ∈ s, (f x).card ≤ m) :
    (s.biUnion f).card ≤ s.card * m := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha, add_one_mul]
    have ha_le : (f a).card ≤ m := hf a (Finset.mem_insert_self a s)
    have hs_le : (s.biUnion f).card ≤ s.card * m :=
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    calc
      (f a ∪ s.biUnion f).card ≤ (f a).card + (s.biUnion f).card := Finset.card_union_le _ _
      _ ≤ m + s.card * m := Nat.add_le_add ha_le hs_le
      _ = s.card * m + m := Nat.add_comm _ _

/-- The Erdos-Rado Sunflower Theorem (1960): every `k`-uniform family of more than
`k! * (r - 1) ^ k` subsets of `Fin n` (`2 < r`) contains an `r`-petal sunflower. -/
private lemma erdos_rado_sunflower (k : ℕ) :
    ∀ (r n : ℕ), 2 < r → ∀ F : Finset (Finset (Fin n)),
      (∀ A ∈ F, A.card = k) → k.factorial * (r - 1) ^ k < F.card →
        ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
          ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y := by
  induction k with
  | zero =>
    intro r n _ F hcard hbig
    have hsub : F ⊆ ({∅} : Finset (Finset (Fin n))) := by
      intro A hAF
      rw [Finset.card_eq_zero.mp (hcard A hAF)]
      exact Finset.mem_singleton_self _
    have hle : F.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    rw [Nat.factorial_zero, pow_zero, mul_one] at hbig
    omega
  | succ k ih =>
    intro r n hr F hcard hbig
    let D : Finset (Finset (Finset (Fin n))) :=
      F.powerset.filter fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → A ∩ B = ∅
    by_cases hlarge : ∃ M ∈ D, r ≤ M.card
    · obtain ⟨M, hMD, hrM⟩ := hlarge
      have hMF : M ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hMD).1
      have hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → A ∩ B = ∅ := (Finset.mem_filter.mp hMD).2
      obtain ⟨G, hGM, hGcard⟩ := exists_subset_of_le_card M hrM
      exact ⟨G, hGM.trans hMF, hGcard, ∅,
        fun A hAG B hBG hne => hMdisj A (hGM hAG) B (hGM hBG) hne⟩
    · have hempty : (∅ : Finset (Finset (Fin n))) ∈ D :=
        Finset.mem_filter.mpr
          ⟨Finset.empty_mem_powerset F, fun A hA => absurd hA (Finset.notMem_empty A)⟩
      have hDne : (D.image Finset.card).Nonempty := ⟨0, Finset.mem_image.mpr ⟨∅, hempty, rfl⟩⟩
      obtain ⟨M, hMD, hMmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (D.image Finset.card) hDne)
      have hMF : M ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hMD).1
      have hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → A ∩ B = ∅ := (Finset.mem_filter.mp hMD).2
      have hMmax : ∀ M' ∈ D, M'.card ≤ M.card := by
        intro M' hM'D
        rw [hMmax_eq]
        exact Finset.le_max' (D.image Finset.card) M'.card (Finset.mem_image_of_mem _ hM'D)
      have hMle : M.card ≤ r - 1 := by
        by_contra hgt
        exact hlarge ⟨M, hMD, by omega⟩
      let U : Finset (Fin n) := M.biUnion id
      have hU_card : U.card ≤ (r - 1) * (k + 1) := by
        calc
          U.card ≤ M.card * (k + 1) :=
            card_biUnion_le_mul M id (k + 1) fun A hAM => (hcard A (hMF hAM)).le
          _ ≤ (r - 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) hMle
      have hhit : ∀ A ∈ F, ∃ x ∈ U, x ∈ A := by
        intro A hAF
        by_contra hno
        have hdisjA : ∀ B ∈ M, A ∩ B = ∅ := by
          intro B hBM
          refine Finset.ext fun x => ⟨fun hx => ?_, fun hx => absurd hx (Finset.notMem_empty x)⟩
          have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
          have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
          exact absurd ⟨x, Finset.mem_biUnion.mpr ⟨B, hBM, hxB⟩, hxA⟩ hno
        have hnotMemM : A ∉ M := by
          intro hAM
          have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hcard A hAF]; omega)
          obtain ⟨x, hxA⟩ := hAne
          exact hno ⟨x, Finset.mem_biUnion.mpr ⟨A, hAM, hxA⟩, hxA⟩
        have hinsD : insert A M ∈ D := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset_iff.mpr ⟨hAF, hMF⟩), ?_⟩
          intro B₁ hB₁ B₂ hB₂ hne
          rcases Finset.mem_insert.mp hB₁ with rfl | hB₁M <;>
            rcases Finset.mem_insert.mp hB₂ with rfl | hB₂M
          · exact absurd rfl hne
          · exact hdisjA B₂ hB₂M
          · rw [Finset.inter_comm]
            exact hdisjA B₁ hB₁M
          · exact hMdisj B₁ hB₁M B₂ hB₂M hne
        have hmax_ins := hMmax (insert A M) hinsD
        rw [Finset.card_insert_of_notMem hnotMemM] at hmax_ins
        omega
      let slice : Fin n → Finset (Finset (Fin n)) := fun x => F.filter fun A => x ∈ A
      have hF_sub : F ⊆ U.biUnion slice := by
        intro A hAF
        obtain ⟨x, hxU, hxA⟩ := hhit A hAF
        exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hAF, hxA⟩⟩
      have hex_x : ∃ x ∈ U, k.factorial * (r - 1) ^ k < (slice x).card := by
        by_contra hall_le
        have hle_each : ∀ x ∈ U, (slice x).card ≤ k.factorial * (r - 1) ^ k := by
          intro x hxU
          by_contra hgt
          exact hall_le ⟨x, hxU, by omega⟩
        have hF_le : F.card ≤ U.card * (k.factorial * (r - 1) ^ k) :=
          (Finset.card_le_card hF_sub).trans
            (card_biUnion_le_mul U slice (k.factorial * (r - 1) ^ k) hle_each)
        have hprod_le :
            U.card * (k.factorial * (r - 1) ^ k) ≤ (k + 1).factorial * (r - 1) ^ (k + 1) := by
          calc
            U.card * (k.factorial * (r - 1) ^ k) ≤
                ((r - 1) * (k + 1)) * (k.factorial * (r - 1) ^ k) :=
              Nat.mul_le_mul_right _ hU_card
            _ = ((k + 1) * k.factorial) * ((r - 1) ^ k * (r - 1)) := by ring
            _ = (k + 1).factorial * (r - 1) ^ (k + 1) := by
              rw [Nat.factorial_succ, pow_succ]
        omega
      obtain ⟨x, -, hx_big⟩ := hex_x
      let F' : Finset (Finset (Fin n)) := (slice x).image fun A => A.erase x
      have hinj_erase : Set.InjOn (fun A : Finset (Fin n) => A.erase x) (slice x : Set _) := by
        intro A hA B hB hAB
        have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
        have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
        calc
          A = insert x (A.erase x) := (Finset.insert_erase hxA).symm
          _ = insert x (B.erase x) := congrArg (insert x) hAB
          _ = B := Finset.insert_erase hxB
      have hF'_card : ∀ A' ∈ F', A'.card = k := by
        intro A' hA'
        obtain ⟨A, hAs, rfl⟩ := Finset.mem_image.mp hA'
        have hAF : A ∈ F := (Finset.mem_filter.mp hAs).1
        have hxA : x ∈ A := (Finset.mem_filter.mp hAs).2
        have hcard_eq : (insert x (A.erase x)).card = A.card :=
          congrArg Finset.card (Finset.insert_erase hxA)
        rw [Finset.card_insert_of_notMem (Finset.notMem_erase x A), hcard A hAF] at hcard_eq
        omega
      have hF'_big : k.factorial * (r - 1) ^ k < F'.card := by
        rwa [Finset.card_image_of_injOn hinj_erase]
      obtain ⟨G', hG'F', hG'card, Y', hY'⟩ := ih r n hr F' hF'_card hF'_big
      have hnotMem_x : ∀ A' ∈ G', x ∉ A' := by
        intro A' hA'G'
        obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp (hG'F' hA'G')
        exact Finset.notMem_erase x A
      have hinj_ins : Set.InjOn (insert x) (G' : Set (Finset (Fin n))) := by
        intro A' hA' B' hB' hAB
        ext z
        constructor
        · intro hz
          have hz_ne : z ≠ x := fun h => hnotMem_x A' hA' (h ▸ hz)
          have hmem : z ∈ insert x B' := hAB ▸ Finset.mem_insert_of_mem hz
          exact (Finset.mem_insert.mp hmem).resolve_left hz_ne
        · intro hz
          have hz_ne : z ≠ x := fun h => hnotMem_x B' hB' (h ▸ hz)
          have hmem : z ∈ insert x A' := hAB.symm ▸ Finset.mem_insert_of_mem hz
          exact (Finset.mem_insert.mp hmem).resolve_left hz_ne
      refine ⟨G'.image (insert x), ?_, ?_, insert x Y', ?_⟩
      · intro C hC
        obtain ⟨A', hA'G', rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨A, hAs, rfl⟩ := Finset.mem_image.mp (hG'F' hA'G')
        rw [Finset.insert_erase (Finset.mem_filter.mp hAs).2]
        exact (Finset.mem_filter.mp hAs).1
      · rw [Finset.card_image_of_injOn hinj_ins, hG'card]
      · intro C₁ hC₁ C₂ hC₂ hne
        obtain ⟨A', hA'G', rfl⟩ := Finset.mem_image.mp hC₁
        obtain ⟨B', hB'G', rfl⟩ := Finset.mem_image.mp hC₂
        have hne' : A' ≠ B' := fun h => hne (by rw [h])
        rw [← hY' A' hA'G' B' hB'G' hne']
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl fun h1' =>
          h2.elim Or.inl fun h2' => Or.inr ⟨h1', h2'⟩,
          fun h => h.elim (fun hz => ⟨Or.inl hz, Or.inl hz⟩)
            fun ⟨hz1, hz2⟩ => ⟨Or.inr hz1, Or.inr hz2⟩⟩

/-- Elementary bound `k! ≤ k ^ k`. -/
private lemma factorial_le_pow_self : ∀ k : ℕ, k.factorial ≤ k ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact (factorial_le_pow_self k).trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

/-- Unconditional sunflower existence for all bounded uniformities `k ≤ r ^ 2` once
`r ^ 2 * (r - 1) ≤ C`. -/
private lemma sunflower_of_le_sq {r k n C : ℕ} (hr : 2 < r) (hk : k ≤ r ^ 2)
    (hC : r ^ 2 * (r - 1) ≤ C) {F : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ F, A.card = k) (hbig : C ^ k < F.card) :
    ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
      ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y := by
  refine erdos_rado_sunflower k r n hr F hcard ?_
  have hle : k.factorial * (r - 1) ^ k ≤ C ^ k := by
    calc
      k.factorial * (r - 1) ^ k ≤ k ^ k * (r - 1) ^ k :=
        Nat.mul_le_mul_right _ (factorial_le_pow_self k)
      _ ≤ (r ^ 2) ^ k * (r - 1) ^ k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk k)
      _ = (r ^ 2 * (r - 1)) ^ k := (Nat.mul_pow (r ^ 2) (r - 1) k).symm
      _ ≤ C ^ k := Nat.pow_le_pow_left hC k
  omega

/-- Every family of subsets of `Fin n` has cardinality at most `2 ^ n`. -/
private lemma card_family_le_two_pow (n : ℕ) (F : Finset (Finset (Fin n))) :
    F.card ≤ 2 ^ n := by
  calc
    F.card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ F
    _ = 2 ^ Fintype.card (Fin n) := Fintype.card_finset
    _ = 2 ^ n := by rw [Fintype.card_fin]

/-- Any family over `Fin n` with `C ^ k < F.card` and `16 ≤ C` satisfies `4 * k < n`. -/
private lemma four_mul_lt_of_sixteen_pow_lt {k n C : ℕ} {F : Finset (Finset (Fin n))}
    (hC : 16 ≤ C) (hF : C ^ k < F.card) : 4 * k < n := by
  by_contra hle
  have h1 : F.card ≤ 2 ^ n := card_family_le_two_pow n F
  have h2 : 2 ^ n ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ (4 * k) = 16 ^ k := by
    rw [pow_mul]
    rfl
  have h4 : 16 ^ k ≤ C ^ k := Nat.pow_le_pow_left hC k
  omega

/-- Erdos's 3-petal sunflower conjecture for `9 < k` and `4 * k < n`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ k n : ℕ, 9 < k → 4 * k < n → ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = 3 ∧
        ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

/-- Higher-petal sunflower conjecture for `4 ≤ r`, `r ^ 2 < k`, and `4 * k < n`. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℕ, ∀ k n : ℕ, r ^ 2 < k → 4 * k < n → ∀ F : Finset (Finset (Fin n)),
    (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
        ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

theorem main : H1 → H2 → type_of% @OMA.S_wp_sunflower_conjecture.main := by
  intro h1 h2 r hr
  by_cases hr3 : r = 3
  · subst hr3
    obtain ⟨C₁, hC₁⟩ := h1
    refine ⟨max C₁ 18, fun k n F hcard hbig => ?_⟩
    by_cases hk9 : k ≤ 9
    · exact sunflower_of_le_sq hr hk9 (Nat.le_max_right C₁ 18) hcard hbig
    · have hnk : 4 * k < n :=
        four_mul_lt_of_sixteen_pow_lt (by omega : 16 ≤ max C₁ 18) hbig
      have hC₁_lt : C₁ ^ k < F.card :=
        (Nat.pow_le_pow_left (Nat.le_max_left C₁ 18) k).trans_lt hbig
      exact hC₁ k n (by omega) hnk F hcard hC₁_lt
  · have hr4 : 4 ≤ r := by omega
    obtain ⟨C₂, hC₂⟩ := h2 r hr4
    refine ⟨max C₂ (r ^ 2 * (r - 1)), fun k n F hcard hbig => ?_⟩
    by_cases hkr : k ≤ r ^ 2
    · exact sunflower_of_le_sq hr hkr (Nat.le_max_right C₂ (r ^ 2 * (r - 1))) hcard hbig
    · have hr2 : 16 ≤ r ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul hr4 hr4
      have h16 : 16 ≤ max C₂ (r ^ 2 * (r - 1)) := by
        calc
          16 ≤ r ^ 2 * 1 := by omega
          _ ≤ r ^ 2 * (r - 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ max C₂ (r ^ 2 * (r - 1)) := Nat.le_max_right _ _
      have hnk : 4 * k < n := four_mul_lt_of_sixteen_pow_lt h16 hbig
      have hC₂_lt : C₂ ^ k < F.card :=
        (Nat.pow_le_pow_left (Nat.le_max_left C₂ (r ^ 2 * (r - 1))) k).trans_lt hbig
      exact hC₂ k n (by omega) hnk F hcard hC₂_lt

end OMA.R_wp_sunflower_conjecture_R1
