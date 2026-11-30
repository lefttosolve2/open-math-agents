import FormalConjectures.OEIS.«331631»

/-!
The tripling construction enumerates every positive integer exactly once:
`3 ^ φ(10^d) ≡ 1 [MOD 10^d]` ensures every block terminates, and closure under
dividing multiples of 3 by 3 prevents repetitions.
-/

section
open OeisA331631

private lemma exists_stop (s : ℕ) : ∃ e, StopsAt s e := by
  classical
  let d := 10 ^ (Nat.digits 10 s).length
  have hm : s ≡ s * 3 ^ d.totient [MOD d] := by
    simpa using (Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 10))).symm.mul_left s
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add (Nat.le_mul_of_pos_right _ (by positivity))).1 hm
  have hex : ∃ e, 0 < e ∧ ContainsSeed s (s * 3 ^ e) :=
    ⟨d.totient, Nat.totient_pos.2 (by positivity), by
      rw [ContainsSeed, hu, ← Nat.digits_append_digits (by decide : 0 < 10)]
      exact (List.prefix_append _ _).isInfix⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun _ hj hlt hc => Nat.find_min hex hlt ⟨hj, hc⟩⟩

private noncomputable def stop (s : ℕ) := (exists_stop s).choose

private lemma missing_exists (l : List ℕ) : ∃ s, 0 < s ∧ s ∉ l :=
  ⟨l.sum + 1, by omega, fun h => by have := List.le_sum_of_mem h; omega⟩

private def seed (l : List ℕ) := Nat.find (missing_exists l)

private lemma seed_spec (l : List ℕ) : 0 < seed l ∧ seed l ∉ l := Nat.find_spec (missing_exists l)

private lemma lt_seed_mem {l : List ℕ} {k : ℕ} (hk : 0 < k) (hlt : k < seed l) : k ∈ l :=
  Classical.byContradiction fun h => Nat.find_min (missing_exists l) hlt ⟨hk, h⟩

private noncomputable def history : ℕ → List ℕ
  | 0 => []
  | b + 1 => history b ++ blockValues (seed (history b)) (stop (seed (history b)))

private lemma history_good (b : ℕ) : (∀ k, k * 3 ∈ history b → k ∈ history b) ∧ (history b).Nodup := by
  induction b with
  | zero => simp [history]
  | succ b ih =>
    have hs := seed_spec (history b)
    refine ⟨fun k hk => ?_, List.nodup_append.2 ⟨ih.2, ?_, ?_⟩⟩
    · rcases List.mem_append.1 hk with h | h
      · exact List.mem_append_left _ (ih.1 _ h)
      · simp only [blockValues, List.mem_map, List.mem_range] at h
        obtain ⟨j, hj, heq⟩ := h
        cases j with
        | zero => exact List.mem_append_left _ (lt_seed_mem (by omega) (by simp at heq; omega))
        | succ j =>
          rw [pow_succ, ← Nat.mul_assoc] at heq
          exact List.mem_append_right _ (by simp [blockValues]; exact ⟨j, by omega, by omega⟩)
    · exact List.Nodup.map (fun _ _ h => Nat.pow_right_injective (by decide : 2 ≤ 3)
        (Nat.eq_of_mul_eq_mul_left hs.1 h)) List.nodup_range
    · rintro a ha _ hb rfl
      simp only [blockValues, List.mem_map, List.mem_range] at hb
      obtain ⟨j, -, rfl⟩ := hb
      induction j with
      | zero => exact hs.2 (by simpa using ha)
      | succ j ihj => exact ihj (ih.1 _ (by simpa [pow_succ, ← Nat.mul_assoc] using ha))

private lemma hist_pfx {b c : ℕ} (h : b ≤ c) : history b <+: history c := by
  induction h with
  | refl => rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private lemma len_ge : ∀ b, b ≤ (history b).length
  | 0 => Nat.zero_le _
  | b + 1 => by simp [history, block_values_length]; have := len_ge b; omega

private noncomputable def term (n : ℕ) := (history (n + 1))[n]'(by have := len_ge (n + 1); omega)

private lemma agrees {b i : ℕ} (hi : i < (history b).length) : term i = (history b)[i] := by
  rcases le_total (i + 1) b with h | h
  · exact (hist_pfx h).getElem _
  · exact ((hist_pfx h).getElem _).symm

private lemma at_off (b j : ℕ) (hj : j ≤ stop (seed (history b))) :
    term ((history b).length + j) = seed (history b) * 3 ^ j := by
  rw [agrees (b := b + 1) (by simp [history, block_values_length]; omega)]
  simp [history, List.getElem_append_right, blockValues]

private lemma lt_seed : ∀ b, b < seed (history b)
  | 0 => (seed_spec []).1
  | b + 1 => by
    have ih := lt_seed b; have hn := seed_spec (history (b + 1))
    by_contra! h
    rcases (show seed (history (b + 1)) ≤ seed (history b) by omega).lt_or_eq with hlt | heq
    · exact hn.2 (List.mem_append_left _ (lt_seed_mem hn.1 hlt))
    · exact hn.2 (List.mem_append_right _ (by simp [blockValues]; exact ⟨0, Nat.zero_le _, by simpa using heq.symm⟩))

theorem OMA.solution : type_of% @OeisA331631.conjecture := by
  refine ⟨term, ⟨fun b => (history b).length, fun b => stop (seed (history b)), rfl, fun b => ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [show term (history b).length = seed (history b) by simpa using at_off b 0 (Nat.zero_le _)]
    have hs := seed_spec (history b)
    refine ⟨⟨⟨hs.1, fun i hi heq => hs.2 (heq ▸ agrees hi ▸ List.getElem_mem _)⟩,
      fun k hk => Nat.find_min' (missing_exists _) ⟨hk.1, fun hm => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm; exact hk.2 i hi (agrees hi)⟩⟩,
      (exists_stop _).choose_spec, at_off b, by simp [history, block_values_length, Nat.add_assoc]⟩
  · intro i j h
    let b := max i j + 1
    have hi : i < (history b).length := by have := len_ge b; omega
    have hj : j < (history b).length := by have := len_ge b; omega
    exact (history_good b).2.getElem_inj_iff.1 ((agrees hi).symm.trans (h.trans (agrees hj)))
  · intro k hk
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 (lt_seed_mem hk (lt_seed k))
    exact ⟨i, (agrees hi).trans h⟩

end
