import OMAReductions.R_oeis_a118201_R1

/-!
# Every positive jump size occurs in A118201

Source: https://oeis.org/A118201
Credit: @tyagishubham177

New values imply arbitrarily late record highs. At a record high,
the least unused positive length can always be used upward. Induct on
the initial interval of lengths already used, allowing arbitrary jumps
between records.
-/

open OMA.S_oeis_a118201 OMA.R_oeis_a118201_R1

namespace A118201JumpTimes

lemma injective_values {a : ℕ → ℕ} (ha : IsA118201 a) : Function.Injective a := by
  have sep : ∀ i j : ℕ, i < j → a i ≠ a j := by
    intro i j hij
    cases j with
    | zero => omega
    | succ j => exact (jump_spec ha j).2 i (by omega)
  intro i j h
  rcases lt_trichotomy i j with hl | he | hg
  · exact False.elim (sep i j hl h)
  · exact he
  · exact False.elim (sep j i hg h.symm)

lemma late_record {a : ℕ → ℕ} (ha : IsA118201 a) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ i ≤ n, a i ≤ a n := by
  let B := ∑ i ∈ Finset.range N, a i
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.range (B + 2)) a
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hbig : B < a n := by
    by_contra h
    have sub : (Finset.range (B + 2)).image a ⊆ Finset.range (B + 1) := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have := hmax i hi
      exact Finset.mem_range.mpr (by omega)
    have hc := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ (injective_values ha),
      Finset.card_range, Finset.card_range] at hc
    omega
  refine ⟨n, ?_, ?_⟩
  · by_contra h
    have hs : a n ≤ B := Finset.single_le_sum (f := a)
      (fun i _ => Nat.zero_le (a i)) (Finset.mem_range.mpr (show n < N by omega))
    exact (not_le_of_gt hbig) hs
  · intro i hi
    exact hmax i (Finset.mem_range.mpr (lt_of_le_of_lt hi (Finset.mem_range.mp hn)))

lemma extend_used {a : ℕ → ℕ} {N n e : ℕ} (h : UsedDiff a N e) (hle : N ≤ n) :
    UsedDiff a n e := by
  obtain ⟨i, hi, hd⟩ := h
  exact ⟨i, lt_of_lt_of_le hi hle, hd⟩

lemma initial_lengths {a : ℕ → ℕ} (ha : IsA118201 a) (D : ℕ) :
    ∃ N : ℕ, ∀ e : ℕ, 0 < e → e ≤ D → UsedDiff a N e := by
  induction D with
  | zero =>
    refine ⟨0, ?_⟩
    intro e he he0
    omega
  | succ D ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n, hn, hmax⟩ := late_record ha N
    refine ⟨n + 1, ?_⟩
    intro e he heD
    by_cases hu : UsedDiff a n e
    · exact extend_used hu (by omega)
    have hupp : Fresh a n (a n + e) := by
      intro i hi
      have := hmax i hi
      omega
    have cand : Admissible a n e := ⟨he, hu, Or.inr hupp⟩
    let d := Nat.dist (a (n + 1)) (a n)
    have least : IsLeast {j : ℕ | Admissible a n j} d := (jump_spec ha n).1
    have hd : Admissible a n d := least.1
    have hde : d ≤ e := least.2 cand
    have hlarge : D < d := by
      by_contra h
      exact hd.2.1 (extend_used (hN d hd.1 (by omega)) hn)
    exact ⟨n, by omega, show e = d by omega⟩

end A118201JumpTimes

theorem OMA.solution : OMA.R_oeis_a118201_R1.H1 := by
  intro a ha
  have times : ∀ d : ℕ, ∃ n : ℕ, 0 < d → Nat.dist (a (n + 1)) (a n) = d := by
    intro d
    by_cases h : 0 < d
    · obtain ⟨N, hN⟩ := A118201JumpTimes.initial_lengths ha d
      obtain ⟨n, _, hn⟩ := hN d h le_rfl
      exact ⟨n, fun _ => hn.symm⟩
    · exact ⟨0, fun hd => False.elim (h hd)⟩
  exact ⟨fun d => Classical.choose (times d), fun d => Classical.choose_spec (times d)⟩
