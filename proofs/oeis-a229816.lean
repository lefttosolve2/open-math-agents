import OMAStatements.S_oeis_a229816

/-!
Proof of OEIS A229816 (George Beck's conjecture, Jun 23 2019):
for all `n ≥ 1`, `a (n - 1) = rankDistinctTotal n`.

Let `m = n - 1`, `p j = card (Nat.Partition j)`, and `p2 j = #{R : Nat.Partition j | 1 ∉ R.parts}`.
We establish four elementary bijections on `Nat.Partition`:
1. `p (j + 1) = p2 (j + 1) + p j` (splitting by whether `1` is a part), which telescopes to
   `∑ j ∈ range (k + 1), p2 j = p k`.
2. `#{Q : Nat.Partition m | Q.parts.card ∈ Q.parts} = p2 (m - 1)` for `m ≥ 1`
   (sending `R ⊢ m - 1` with no `1`s to `(|R| + 1) :: R.map (· - 1)`).
   Thus `a m + p2 (m - 1) = p m`, giving `a m = p2 m + p (m - 2)` for `m ≥ 2`.
3. `{P : Nat.Partition (2 * (m + 1)) | rank P = m + 1} ≃ {R : Nat.Partition m | 1 ∉ R.parts}`
   (sending `R` to `(|R| + m + 2) :: R.map (· - 1)`), with `distinctParts P = 1 + distinctParts R`.
   Thus `rankDistinctTotal (m + 1) = p2 m + ∑_{R ⊢ m, 1 ∉ R} distinctParts R`.
4. `∑_{R ⊢ m, 1 ∉ R} distinctParts R = ∑ d ∈ Icc 2 m, p2 (m - d) = ∑ j ∈ range (m - 1), p2 j = p (m - 2)`
   for `m ≥ 2` (removing one copy of each distinct part `d ≥ 2`).
Combining (2), (3), and (4) yields `a m = rankDistinctTotal (m + 1)` for all `m ≥ 2`, while
`m = 0` and `m = 1` are verified directly.
-/

namespace OMA.S_oeis_a229816

open Classical

private noncomputable def p (j : ℕ) : ℕ :=
  (Finset.univ : Finset (Nat.Partition j)).card

private noncomputable def p2 (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition j)).filter (fun R => 1 ∉ R.parts)).card

private lemma part_pos {n : ℕ} (P : Nat.Partition n) {x : ℕ} (hx : x ∈ P.parts) : 0 < x :=
  P.parts_pos hx

private lemma part_le {n : ℕ} (P : Nat.Partition n) {x : ℕ} (hx : x ∈ P.parts) : x ≤ n := by
  have hle : x ≤ P.parts.sum := Multiset.le_sum_of_mem hx
  rwa [P.parts_sum] at hle

private lemma card_le_sum {n : ℕ} (P : Nat.Partition n) : P.parts.card ≤ n := by
  have h1 : P.parts.card = (P.parts.map (fun _ => 1)).sum := by simp
  have h2 : (P.parts.map (fun _ => 1)).sum ≤ P.parts.sum := by
    have : ∀ s : Multiset ℕ, (∀ x ∈ s, 1 ≤ x) → (s.map (fun _ => 1)).sum ≤ s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | @cons a s ih =>
        intro h
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have ha : 1 ≤ a := h a (Multiset.mem_cons_self a s)
        have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
        omega
    exact this P.parts (fun x hx => part_pos P hx)
  rw [P.parts_sum] at h2
  omega

private lemma sum_map_sub_one {s : Multiset ℕ} (h : ∀ x ∈ s, 1 ≤ x) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have ha : 1 ≤ a := h a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    omega

private lemma sum_map_add_one (s : Multiset ℕ) :
    (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

private lemma map_sub_one_add_one {s : Multiset ℕ} (h : ∀ x ∈ s, 1 ≤ x) :
    (s.map (· - 1)).map (· + 1) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' s]
  refine Multiset.map_congr rfl fun x hx => ?_
  have := h x hx
  simp only [Function.comp_apply]
  omega

private lemma map_add_one_sub_one (s : Multiset ℕ) :
    (s.map (· + 1)).map (· - 1) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' s]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp_apply]
  omega

private lemma p_zero : p 0 = 1 := by
  have h : (Finset.univ : Finset (Nat.Partition 0)) = {⟨0, by simp, by simp⟩} := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Nat.Partition.ext
    by_contra hne
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := part_pos P hx
    have hle := part_le P hx
    omega
  rw [p, h, Finset.card_singleton]

private lemma p2_zero : p2 0 = 1 := by
  have h : ((Finset.univ : Finset (Nat.Partition 0)).filter (fun R => 1 ∉ R.parts)) =
      (Finset.univ : Finset (Nat.Partition 0)) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro h1
    have := part_le P h1
    omega
  rw [p2, h, ← p, p_zero]

private lemma p_succ (j : ℕ) : p (j + 1) = p2 (j + 1) + p j := by
  have hsplit : p (j + 1) =
      ((Finset.univ : Finset (Nat.Partition (j + 1))).filter (fun P => 1 ∈ P.parts)).card +
      p2 (j + 1) := by
    rw [p, p2]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun P : Nat.Partition (j + 1) => 1 ∈ P.parts)).symm
  rw [hsplit, add_comm]
  congr 1
  refine Finset.card_bij
    (fun P hP =>
      { parts := P.parts.erase 1
        parts_pos := fun hx => P.parts_pos (Multiset.mem_of_mem_erase hx)
        parts_sum := by
          have h1 : 1 ∈ P.parts := (Finset.mem_filter.mp hP).2
          have hsum := congrArg Multiset.sum (Multiset.cons_erase h1)
          simp only [Multiset.sum_cons, P.parts_sum] at hsum
          omega })
    (fun _ _ => Finset.mem_univ _)
    ?_ ?_
  · intro P₁ hP₁ P₂ hP₂ heq
    have h1 : 1 ∈ P₁.parts := (Finset.mem_filter.mp hP₁).2
    have h2 : 1 ∈ P₂.parts := (Finset.mem_filter.mp hP₂).2
    have hparts : P₁.parts.erase 1 = P₂.parts.erase 1 := congrArg Nat.Partition.parts heq
    apply Nat.Partition.ext
    rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, hparts]
  · intro Q _
    let P : Nat.Partition (j + 1) :=
      { parts := 1 ::ₘ Q.parts
        parts_pos := by
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hxQ
          · exact Nat.one_pos
          · exact Q.parts_pos hxQ
        parts_sum := by simp [Q.parts_sum, add_comm] }
    refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.mem_cons_self 1 Q.parts⟩, ?_⟩
    apply Nat.Partition.ext
    simp [P]

private lemma sum_p2_range : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), p2 j = p k
  | 0 => by simp [p2_zero, p_zero]
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_p2_range k, p_succ k, add_comm]

private lemma card_len_mem_eq_p2 (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ : Finset (Nat.Partition m)).filter (fun Q => Q.parts.card ∈ Q.parts)).card =
      p2 (m - 1) := by
  symm
  rw [p2]
  refine Finset.card_bij
    (fun R hR =>
      { parts := (R.parts.card + 1) ::ₘ R.parts.map (· - 1)
        parts_pos := by
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · exact Nat.succ_pos _
          · rcases Multiset.mem_map.mp hx' with ⟨y, hyR, rfl⟩
            have hypos := part_pos R hyR
            have hyne1 : y ≠ 1 := fun h => (Finset.mem_filter.mp hR).2 (h ▸ hyR)
            omega
        parts_sum := by
          simp only [Multiset.sum_cons]
          have hsum := sum_map_sub_one (fun x hx => part_pos R hx)
          rw [R.parts_sum] at hsum
          omega })
    ?_ ?_ ?_
  · intro R _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.card_cons, Multiset.card_map]
    exact Multiset.mem_cons_self _ _
  · intro R₁ hR₁ R₂ hR₂ heq
    have hparts : (R₁.parts.card + 1) ::ₘ R₁.parts.map (· - 1) =
        (R₂.parts.card + 1) ::ₘ R₂.parts.map (· - 1) := congrArg Nat.Partition.parts heq
    have hcard : R₁.parts.card = R₂.parts.card := by
      have := congrArg Multiset.card hparts
      simp only [Multiset.card_cons, Multiset.card_map] at this
      omega
    rw [hcard] at hparts
    have hmap : R₁.parts.map (· - 1) = R₂.parts.map (· - 1) :=
      Multiset.cons_inj_right _ |>.mp hparts
    apply Nat.Partition.ext
    have h1 := map_sub_one_add_one (fun x hx => part_pos R₁ hx)
    have h2 := map_sub_one_add_one (fun x hx => part_pos R₂ hx)
    rw [← h1, ← h2, hmap]
  · intro Q hQ
    have hlen : Q.parts.card ∈ Q.parts := (Finset.mem_filter.mp hQ).2
    let S := Q.parts.erase Q.parts.card
    have hScard : S.card + 1 = Q.parts.card := by
      have := congrArg Multiset.card (Multiset.cons_erase hlen)
      simp only [Multiset.card_cons] at this
      exact this
    have hSsum : S.sum + Q.parts.card = m := by
      have := congrArg Multiset.sum (Multiset.cons_erase hlen)
      simp only [Multiset.sum_cons, Q.parts_sum] at this
      dsimp only [S]
      omega
    let R : Nat.Partition (m - 1) :=
      { parts := S.map (· + 1)
        parts_pos := by
          intro x hx
          rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩
          exact Nat.succ_pos _
        parts_sum := by
          rw [sum_map_add_one]
          omega }
    refine ⟨R, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Multiset.mem_map]
      rintro ⟨y, hyS, hy1⟩
      have hypos := part_pos Q (Multiset.mem_of_mem_erase hyS)
      omega
    · apply Nat.Partition.ext
      change (R.parts.card + 1) ::ₘ R.parts.map (· - 1) = Q.parts
      simp only [R, Multiset.card_map, map_add_one_sub_one, hScard]
      exact Multiset.cons_erase hlen

private lemma a_eq_p2_add_p (m : ℕ) (hm : 2 ≤ m) : a m = p2 m + p (m - 2) := by
  have hsplit : ((Finset.univ : Finset (Nat.Partition m)).filter (fun Q => Q.parts.card ∈ Q.parts)).card +
      a m = p m := by
    rw [a, p]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun Q : Nat.Partition m => Q.parts.card ∈ Q.parts)
  rw [card_len_mem_eq_p2 m (by omega)] at hsplit
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hp1 : p (k + 2) = p2 (k + 2) + p (k + 1) := p_succ (k + 1)
  have hp2 : p (k + 1) = p2 (k + 1) + p k := p_succ k
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at hsplit ⊢
  omega

private lemma maxPart_cons_of_gt {n : ℕ} (P : Nat.Partition n) (M : ℕ) (S : Multiset ℕ)
    (hP : P.parts = M ::ₘ S) (hgt : ∀ x ∈ S, x ≤ M) : maxPart P = M := by
  rw [maxPart, hP, Multiset.toFinset_cons]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro x hx
    simp only [Finset.mem_insert, Multiset.mem_toFinset] at hx
    rcases hx with rfl | hxS
    · exact le_rfl
    · exact hgt x hxS
  · exact Finset.le_sup (f := id) (Finset.mem_insert_self M S.toFinset)

private lemma rankDistinctTotal_eq (m : ℕ) :
    rankDistinctTotal (m + 1) =
      p2 m + ∑ R ∈ (Finset.univ : Finset (Nat.Partition m)).filter (fun R => 1 ∉ R.parts),
        distinctParts R := by
  rw [rankDistinctTotal, p2]
  have hsum :
      p2 m + ∑ R ∈ (Finset.univ : Finset (Nat.Partition m)).filter (fun R => 1 ∉ R.parts),
        distinctParts R =
      ∑ R ∈ (Finset.univ : Finset (Nat.Partition m)).filter (fun R => 1 ∉ R.parts),
        (1 + distinctParts R) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, p2]
  rw [← p2, hsum]
  symm
  refine Finset.sum_bij
    (fun R hR =>
      { parts := (R.parts.card + m + 2) ::ₘ R.parts.map (· - 1)
        parts_pos := by
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · exact Nat.succ_pos _
          · rcases Multiset.mem_map.mp hx' with ⟨y, hyR, rfl⟩
            have hypos := part_pos R hyR
            have hyne1 : y ≠ 1 := fun h => (Finset.mem_filter.mp hR).2 (h ▸ hyR)
            omega
        parts_sum := by
          simp only [Multiset.sum_cons]
          have hsum := sum_map_sub_one (fun x hx => part_pos R hx)
          rw [R.parts_sum] at hsum
          omega })
    ?_ ?_ ?_ ?_
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let P : Nat.Partition (2 * (m + 1)) :=
      { parts := (R.parts.card + m + 2) ::ₘ R.parts.map (· - 1)
        parts_pos := by
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · exact Nat.succ_pos _
          · rcases Multiset.mem_map.mp hx' with ⟨y, hyR, rfl⟩
            have hypos := part_pos R hyR
            have hyne1 : y ≠ 1 := fun h => (Finset.mem_filter.mp hR).2 (h ▸ hyR)
            omega
        parts_sum := by
          simp only [Multiset.sum_cons]
          have hsum := sum_map_sub_one (fun x hx => part_pos R hx)
          rw [R.parts_sum] at hsum
          omega }
    have hmax : maxPart P = R.parts.card + m + 2 := by
      apply maxPart_cons_of_gt P (R.parts.card + m + 2) (R.parts.map (· - 1)) rfl
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨y, hyR, rfl⟩
      have hyle := part_le R hyR
      omega
    change rank P = ((m + 1 : ℕ) : ℤ)
    rw [rank, hmax]
    simp only [P, Multiset.card_cons, Multiset.card_map]
    omega
  · intro R₁ hR₁ R₂ hR₂ heq
    have hparts : (R₁.parts.card + m + 2) ::ₘ R₁.parts.map (· - 1) =
        (R₂.parts.card + m + 2) ::ₘ R₂.parts.map (· - 1) := congrArg Nat.Partition.parts heq
    have hcard : R₁.parts.card = R₂.parts.card := by
      have := congrArg Multiset.card hparts
      simp only [Multiset.card_cons, Multiset.card_map] at this
      omega
    rw [hcard] at hparts
    have hmap : R₁.parts.map (· - 1) = R₂.parts.map (· - 1) :=
      (Multiset.cons_inj_right _).mp hparts
    apply Nat.Partition.ext
    rw [← map_sub_one_add_one (fun x hx => part_pos R₁ hx),
        ← map_sub_one_add_one (fun x hx => part_pos R₂ hx), hmap]
  · intro P hP
    have hrank : rank P = ((m + 1 : ℕ) : ℤ) := (Finset.mem_filter.mp hP).2
    have hPne : P.parts ≠ 0 := by
      intro hemp
      have hsum := P.parts_sum
      rw [hemp] at hsum
      simp at hsum
    have hmaxMem : maxPart P ∈ P.parts := by
      have hne : P.parts.toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hPne
        exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
      obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup P.parts.toFinset hne id
      rw [maxPart, hbeq]
      exact Multiset.mem_toFinset.mp hb
    have hmaxEq : maxPart P = P.parts.card + m + 1 := by
      rw [rank] at hrank
      omega
    let S := P.parts.erase (maxPart P)
    have hScard : S.card + 1 = P.parts.card := by
      have := congrArg Multiset.card (Multiset.cons_erase hmaxMem)
      simp only [Multiset.card_cons] at this
      exact this
    have hSsum : S.sum + maxPart P = 2 * (m + 1) := by
      have := congrArg Multiset.sum (Multiset.cons_erase hmaxMem)
      simp only [Multiset.sum_cons, P.parts_sum] at this
      dsimp only [S]
      omega
    let R : Nat.Partition m :=
      { parts := S.map (· + 1)
        parts_pos := by
          intro x hx
          rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩
          exact Nat.succ_pos _
        parts_sum := by
          rw [sum_map_add_one]
          omega }
    refine ⟨R, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Multiset.mem_map]
      rintro ⟨y, hyS, hy1⟩
      have hypos := part_pos P (Multiset.mem_of_mem_erase hyS)
      omega
    · apply Nat.Partition.ext
      change (R.parts.card + m + 2) ::ₘ R.parts.map (· - 1) = P.parts
      simp only [R, Multiset.card_map, map_add_one_sub_one]
      have hM : S.card + m + 2 = maxPart P := by omega
      rw [hM]
      exact Multiset.cons_erase hmaxMem
  · intro R hR
    rw [distinctParts, distinctParts]
    change 1 + R.parts.toFinset.card =
      (((R.parts.card + m + 2) ::ₘ R.parts.map (· - 1)).toFinset).card
    rw [Multiset.toFinset_cons]
    have hnotMem : R.parts.card + m + 2 ∉ (R.parts.map (· - 1)).toFinset := by
      rw [Multiset.mem_toFinset, Multiset.mem_map]
      rintro ⟨y, hyR, hyEq⟩
      have hyle := part_le R hyR
      omega
    rw [Finset.card_insert_of_notMem hnotMem, add_comm]
    congr 1
    have hEq : (R.parts.map (· - 1)).toFinset = R.parts.toFinset.image (· - 1) := by
      ext x
      simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_image]
    rw [hEq, Finset.card_image_of_injOn]
    intro x hx y hy hxy
    dsimp only at hxy
    rw [Finset.mem_coe, Multiset.mem_toFinset] at hx hy
    have hxpos := part_pos R hx
    have hypos := part_pos R hy
    omega

private lemma sum_distinctParts_p2 (m : ℕ) (hm : 2 ≤ m) :
    ∑ R ∈ (Finset.univ : Finset (Nat.Partition m)).filter (fun R => 1 ∉ R.parts),
      distinctParts R = p (m - 2) := by
  set S2 := (Finset.univ : Finset (Nat.Partition m)).filter (fun R => 1 ∉ R.parts)
  have h1 : ∑ R ∈ S2, distinctParts R = (S2.sigma (fun R => R.parts.toFinset)).card := by
    rw [Finset.card_sigma]
    rfl
  rw [h1, ← sum_p2_range (m - 2)]
  have h2 : ∑ j ∈ Finset.range (m - 2 + 1), p2 j =
      ((Finset.range (m - 2 + 1)).sigma (fun j =>
        (Finset.univ : Finset (Nat.Partition j)).filter (fun Q => 1 ∉ Q.parts))).card := by
    rw [Finset.card_sigma]
    rfl
  rw [h2]
  refine Finset.card_bij
    (fun x hx =>
      let R := x.1
      let d := x.2
      have hRS : R ∈ S2 := (Finset.mem_sigma.mp hx).1
      have hdR : d ∈ R.parts := Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hx).2
      have hdle : d ≤ m := part_le R hdR
      have hdge : 2 ≤ d := by
        have hpos := part_pos R hdR
        have hne1 : d ≠ 1 := fun h => (Finset.mem_filter.mp hRS).2 (h ▸ hdR)
        omega
      ⟨m - d,
        { parts := R.parts.erase d
          parts_pos := fun hy => R.parts_pos (Multiset.mem_of_mem_erase hy)
          parts_sum := by
            have := congrArg Multiset.sum (Multiset.cons_erase hdR)
            simp only [Multiset.sum_cons, R.parts_sum] at this
            omega }⟩)
    ?_ ?_ ?_
  · intro ⟨R, d⟩ hx
    have hRS : R ∈ S2 := (Finset.mem_sigma.mp hx).1
    have hdR : d ∈ R.parts := Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hx).2
    have hdge : 2 ≤ d := by
      have hpos := part_pos R hdR
      have hne1 : d ≠ 1 := fun h => (Finset.mem_filter.mp hRS).2 (h ▸ hdR)
      omega
    rw [Finset.mem_sigma]
    refine ⟨by dsimp only; rw [Finset.mem_range]; omega, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h1 => (Finset.mem_filter.mp hRS).2 (Multiset.mem_of_mem_erase h1)
  · intro ⟨R₁, d₁⟩ hx₁ ⟨R₂, d₂⟩ hx₂ heq
    have hd₁ : d₁ ∈ R₁.parts := Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hx₁).2
    have hd₂ : d₂ ∈ R₂.parts := Multiset.mem_toFinset.mp (Finset.mem_sigma.mp hx₂).2
    have hle₁ : d₁ ≤ m := part_le R₁ hd₁
    have hle₂ : d₂ ≤ m := part_le R₂ hd₂
    have hmd : m - d₁ = m - d₂ := congrArg Sigma.fst heq
    have hd12 : d₁ = d₂ := by omega
    subst hd12
    have hQ : (⟨R₁.parts.erase d₁, _, _⟩ : Nat.Partition (m - d₁)) =
        ⟨R₂.parts.erase d₁, _, _⟩ := eq_of_heq (Sigma.mk.inj heq).2
    have herase : R₁.parts.erase d₁ = R₂.parts.erase d₁ := congrArg Nat.Partition.parts hQ
    have hR12 : R₁ = R₂ := by
      apply Nat.Partition.ext
      rw [← Multiset.cons_erase hd₁, ← Multiset.cons_erase hd₂, herase]
    subst hR12
    rfl
  · intro ⟨j, Q⟩ hQ
    rw [Finset.mem_sigma] at hQ
    have hj : j < m - 2 + 1 := Finset.mem_range.mp hQ.1
    have h1notQ : 1 ∉ Q.parts := (Finset.mem_filter.mp hQ.2).2
    set d := m - j
    have hdge : 2 ≤ d := by omega
    let R : Nat.Partition m :=
      { parts := d ::ₘ Q.parts
        parts_pos := by
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hxQ
          · omega
          · exact Q.parts_pos hxQ
        parts_sum := by
          simp only [Multiset.sum_cons, Q.parts_sum]
          omega }
    refine ⟨⟨R, d⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Multiset.mem_toFinset.mpr (Multiset.mem_cons_self d Q.parts)⟩
      simp only [R, Multiset.mem_cons, not_or]
      exact ⟨by omega, h1notQ⟩
    · have hsig : ∀ {j₁ j₂ : ℕ} {P₁ : Nat.Partition j₁} {P₂ : Nat.Partition j₂},
          j₁ = j₂ → P₁.parts = P₂.parts → (⟨j₁, P₁⟩ : Σ j, Nat.Partition j) = ⟨j₂, P₂⟩ := by
        rintro j₁ _ P₁ P₂ rfl hp
        congr 1
        exact Nat.Partition.ext hp
      refine hsig (by dsimp only; omega) ?_
      change (d ::ₘ Q.parts).erase d = Q.parts
      exact Multiset.erase_cons_head d Q.parts

lemma main_proof : ∀ n : ℕ, 1 ≤ n → a (n - 1) = rankDistinctTotal n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases m with _ | _ | k
  · -- m = 0 (n = 1)
    rw [rankDistinctTotal_eq 0, p2_zero]
    have ha0 : a 0 = 1 := by
      have h : ((Finset.univ : Finset (Nat.Partition 0)).filter (fun P => P.parts.card ∉ P.parts)) =
          (Finset.univ : Finset (Nat.Partition 0)) := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro hmem
        have hpos := part_pos P hmem
        have hle := part_le P hmem
        omega
      rw [a, h, ← p, p_zero]
    have hsum0 : ∑ R ∈ (Finset.univ : Finset (Nat.Partition 0)).filter (fun R => 1 ∉ R.parts),
        distinctParts R = 0 := by
      refine Finset.sum_eq_zero fun R _ => ?_
      rw [distinctParts, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxR := Multiset.mem_toFinset.mp hx
      have hpos := part_pos R hxR
      have hle := part_le R hxR
      omega
    rw [ha0, hsum0, add_zero]
  · -- m = 1 (n = 2)
    rw [rankDistinctTotal_eq 1]
    have hp2_1 : p2 1 = 0 := by
      have h : p 1 = p2 1 + p 0 := p_succ 0
      have hp1 : p 1 = 1 := by
        have h1 : (Finset.univ : Finset (Nat.Partition 1)) =
            {⟨{1}, by simp, by simp⟩} := by
          ext P
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          apply Nat.Partition.ext
          have hne : P.parts ≠ 0 := by
            intro hemp; have := P.parts_sum; rw [hemp] at this; simp at this
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have hx1 : x = 1 := by have := part_pos P hx; have := part_le P hx; omega
          subst hx1
          have hrem : P.parts.erase 1 = 0 := by
            by_contra hne2
            obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hne2
            have hypos := part_pos P (Multiset.mem_of_mem_erase hy)
            have hsum := congrArg Multiset.sum (Multiset.cons_erase hx)
            simp only [Multiset.sum_cons, P.parts_sum] at hsum
            have hyle : y ≤ (P.parts.erase 1).sum := Multiset.le_sum_of_mem hy
            omega
          rw [← Multiset.cons_erase hx, hrem]
          rfl
        rw [p, h1, Finset.card_singleton]
      rw [hp1, p_zero] at h
      omega
    have ha1 : a 1 = 0 := by
      have hsplit : ((Finset.univ : Finset (Nat.Partition 1)).filter (fun Q => Q.parts.card ∈ Q.parts)).card +
          a 1 = p 1 := by
        rw [a, p]
        exact Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun Q : Nat.Partition 1 => Q.parts.card ∈ Q.parts)
      rw [card_len_mem_eq_p2 1 le_rfl, p2_zero] at hsplit
      have hp1 : p 1 = 1 := by
        have h : p 1 = p2 1 + p 0 := p_succ 0
        rw [hp2_1, p_zero] at h
        exact h
      omega
    have hsum1 : ∑ R ∈ (Finset.univ : Finset (Nat.Partition 1)).filter (fun R => 1 ∉ R.parts),
        distinctParts R = 0 := by
      have hemp : ((Finset.univ : Finset (Nat.Partition 1)).filter (fun R => 1 ∉ R.parts)) = ∅ :=
        Finset.card_eq_zero.mp hp2_1
      rw [hemp, Finset.sum_empty]
    rw [ha1, hp2_1, hsum1, add_zero]
  · -- m = k + 2 ≥ 2
    rw [a_eq_p2_add_p (k + 2) (by omega), rankDistinctTotal_eq (k + 2),
      sum_distinctParts_p2 (k + 2) (by omega)]

end OMA.S_oeis_a229816

theorem OMA.solution : type_of% @OMA.S_oeis_a229816.main :=
  OMA.S_oeis_a229816.main_proof
