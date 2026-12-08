import OMAStatements.S_mo_336383

open OMA.S_mo_336383

private def blockPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.filter (fun p : ℕ × ℕ => p.1 < p.2)
    ((Finset.range k) ×ˢ (Finset.range (k + 1)))

private def pairs4 : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3),
    (2, 4), (3, 4)}

private lemma blockPairs_four : blockPairs 4 = pairs4 := by
  decide

private lemma good_le_blockPairs (n k : ℕ) (A : List ℕ)
    (hlen : A.length = k) (hg : Good n A) :
    n ≤ (blockPairs k).card := by
  classical
  have hrep (m : Fin n) :
      ∃ p : ℕ × ℕ, p.1 < p.2 ∧ p.2 ≤ k ∧
        ((A.drop p.1).take (p.2 - p.1)).sum = m.1 + 1 := by
    obtain ⟨i, j, hij, hjk, hsum⟩ :=
      hg (m.1 + 1) (by omega) (by omega)
    exact ⟨(i, j), hij, by omega, hsum⟩
  choose f hf using hrep
  have hfmem (m : Fin n) : f m ∈ blockPairs k := by
    have h₁ := (hf m).1
    have h₂ := (hf m).2.1
    simp only [blockPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  let g : Fin n → ↥(blockPairs k) := fun m => ⟨f m, hfmem m⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have hp : f x = f y := congrArg Subtype.val hxy
    have hx := (hf x).2.2
    have hy := (hf y).2.2
    have hv : x.1 + 1 = y.1 + 1 := by
      rw [← hx, ← hy, hp]
    apply Fin.ext
    omega
  have hcard := Fintype.card_le_of_injective g hg
  simpa only [Fintype.card_fin, Fintype.card_coe] using hcard

private lemma achievable_le_blockPairs {k n : ℕ} (h : Achievable k n) :
    n ≤ (blockPairs k).card := by
  rcases h with ⟨A, hlen, _, hg⟩
  exact good_le_blockPairs n k A hlen hg

private lemma good_one : Good 1 [1] := by
  intro m hm hmn
  have : m = 1 := by omega
  subst m
  exact ⟨0, 1, by simp, by simp, by simp⟩

private lemma good_two : Good 3 [1, 2] := by
  intro m hm hmn
  interval_cases m
  · exact ⟨0, 1, by simp, by simp, by simp⟩
  · exact ⟨1, 2, by simp, by simp, by simp⟩
  · exact ⟨0, 2, by simp, by simp, by simp⟩

private lemma good_three : Good 6 [1, 3, 2] := by
  intro m hm hmn
  interval_cases m
  · exact ⟨0, 1, by simp, by simp, by simp⟩
  · exact ⟨2, 3, by simp, by simp, by simp⟩
  · exact ⟨1, 2, by simp, by simp, by simp⟩
  · exact ⟨0, 2, by simp, by simp, by simp⟩
  · exact ⟨1, 3, by simp, by simp, by simp⟩
  · exact ⟨0, 3, by simp, by simp, by simp⟩

private lemma good_four : Good 9 [2, 3, 3, 1] := by
  intro m hm hmn
  interval_cases m
  · exact ⟨3, 4, by simp, by simp, by simp⟩
  · exact ⟨0, 1, by simp, by simp, by simp⟩
  · exact ⟨1, 2, by simp, by simp, by simp⟩
  · exact ⟨2, 4, by simp, by simp, by simp⟩
  · exact ⟨0, 2, by simp, by simp, by simp⟩
  · exact ⟨1, 3, by simp, by simp, by simp⟩
  · exact ⟨1, 4, by simp, by simp, by simp⟩
  · exact ⟨0, 3, by simp, by simp, by simp⟩
  · exact ⟨0, 4, by simp, by simp, by simp⟩

private lemma achievable_one : Achievable 1 1 :=
  ⟨[1], by simp, by simp, good_one⟩

private lemma achievable_two : Achievable 2 3 :=
  ⟨[1, 2], by simp, by simp, good_two⟩

private lemma achievable_three : Achievable 3 6 :=
  ⟨[1, 3, 2], by simp, by simp, good_three⟩

private lemma achievable_four : Achievable 4 9 :=
  ⟨[2, 3, 3, 1], by simp, by simp, good_four⟩

private lemma not_good_ten (A : List ℕ) (hlen : A.length = 4) :
    ¬ Good 10 A := by
  classical
  intro hgood
  rcases A with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at hlen
  all_goals try omega
  have hrep (m : Fin 10) :
      ∃ p : ℕ × ℕ, p.1 < p.2 ∧ p.2 ≤ 4 ∧
        ((([a, b, c, d] : List ℕ).drop p.1).take (p.2 - p.1)).sum = m.1 + 1 := by
    obtain ⟨i, j, hij, hjk, hsum⟩ :=
      hgood (m.1 + 1) (by omega) (by omega)
    exact ⟨(i, j), hij, by simpa using hjk, hsum⟩
  choose f hf using hrep
  have hfmem (m : Fin 10) : f m ∈ blockPairs 4 := by
    have h₁ := (hf m).1
    have h₂ := (hf m).2.1
    simp only [blockPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    omega
  let g : Fin 10 → ↥(blockPairs 4) := fun m => ⟨f m, hfmem m⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have hp : f x = f y := congrArg Subtype.val hxy
    have hx := (hf x).2.2
    have hy := (hf y).2.2
    have hv : x.1 + 1 = y.1 + 1 := by
      rw [← hx, ← hy, hp]
    apply Fin.ext
    omega
  have hgbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hg, ?_⟩
    simp only [Fintype.card_fin, Fintype.card_coe]
    decide
  let S : ℕ × ℕ → ℕ := fun p =>
    ((([a, b, c, d] : List ℕ).drop p.1).take (p.2 - p.1)).sum
  have hSg (m : Fin 10) : S (g m).1 = m.1 + 1 := by
    simpa [S, g] using (hf m).2.2
  have hsum : (55 : ℕ) = ∑ p : ↥(blockPairs 4), S p.1 := by
    calc
      55 = ∑ m : Fin 10, (m.1 + 1) := by decide
      _ = ∑ m : Fin 10, S (g m).1 := by
        apply Finset.sum_congr rfl
        intro m hm
        exact (hSg m).symm
      _ = ∑ p : ↥(blockPairs 4), S p.1 := by
        exact (Equiv.ofBijective g hgbij).sum_comp
          (fun p : ↥(blockPairs 4) => S p.1)
  have hattach : (∑ p : ↥(blockPairs 4), S p.1) =
      ∑ p ∈ blockPairs 4, S p := by
    simpa using (Finset.sum_attach (blockPairs 4) S)
  have htotal : (∑ p : ↥(blockPairs 4), S p.1) =
      4 * a + 6 * b + 6 * c + 4 * d := by
    rw [hattach]
    rw [blockPairs_four]
    norm_num [pairs4, S, List.drop, List.take, Finset.sum_insert,
      Finset.sum_singleton] <;> ring
  rw [htotal] at hsum
  omega

private lemma greatest_one : IsGreatest {n | Achievable 1 n} 1 := by
  refine ⟨achievable_one, ?_⟩
  intro n hn
  have hb := achievable_le_blockPairs hn
  have hc : (blockPairs 1).card = 1 := by decide
  omega

private lemma greatest_two : IsGreatest {n | Achievable 2 n} 3 := by
  refine ⟨achievable_two, ?_⟩
  intro n hn
  have hb := achievable_le_blockPairs hn
  have hc : (blockPairs 2).card = 3 := by decide
  omega

private lemma greatest_three : IsGreatest {n | Achievable 3 n} 6 := by
  refine ⟨achievable_three, ?_⟩
  intro n hn
  have hb := achievable_le_blockPairs hn
  have hc : (blockPairs 3).card = 6 := by decide
  omega

private lemma greatest_four : IsGreatest {n | Achievable 4 n} 9 := by
  refine ⟨achievable_four, ?_⟩
  intro n hn
  have hb := achievable_le_blockPairs hn
  have hc : (blockPairs 4).card = 10 := by decide
  by_cases h : n ≤ 9
  · exact h
  · have hn_eq : n = 10 := by omega
    subst n
    exfalso
    rcases hn with ⟨A, hlen, _, hgood⟩
    exact not_good_ten A hlen hgood

theorem OMA.solution : type_of% @OMA.S_mo_336383.main := by
  exact ⟨greatest_one, greatest_two, greatest_three, greatest_four⟩
