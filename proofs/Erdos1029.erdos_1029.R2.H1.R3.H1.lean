import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R3

-- Credit: @detochenko
namespace RamseyDyadic
open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/Erdos1029.erdos_1029.R2.lean#L52-L70 (via LTS Wiki)
lemma exists_hitting_set {α : Type*} (bad : Finset (Finset α))
    (hne : ∀ S ∈ bad, S.Nonempty) :
    ∃ hit : Finset α, hit.card ≤ bad.card ∧ ∀ S ∈ bad, ∃ v ∈ hit, v ∈ S := by
  induction bad using Finset.induction_on with
  | empty =>
    exact ⟨∅, le_rfl, by simp⟩
  | @insert S bad hS ih =>
    obtain ⟨hit, hcard, hhit⟩ := ih (fun T hT => hne T (Finset.mem_insert_of_mem hT))
    obtain ⟨v, hv⟩ := hne S (Finset.mem_insert_self S bad)
    refine ⟨insert v hit, ?_, ?_⟩
    · calc
        (insert v hit).card ≤ hit.card + 1 := Finset.card_insert_le v hit
        _ ≤ bad.card + 1 := Nat.add_le_add_right hcard 1
        _ = (insert S bad).card := (Finset.card_insert_of_notMem hS).symm
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hTbad
      · exact ⟨v, Finset.mem_insert_self v hit, hv⟩
      · obtain ⟨w, hw_hit, hw_T⟩ := hhit T hTbad
        exact ⟨w, Finset.mem_insert_of_mem hw_hit, hw_T⟩

/-- Group the greedy deletions by vertex degree, in dyadic ranges.
For M vertices and B sets of size k the cost is at most B/2^t + t M/k. -/
theorem dyadic_hit {V : Type} [Fintype V] (F : Finset (Finset V)) (k : ℕ)
    (hk : 0 < k) (hu : ∀ s ∈ F, s.card = k) (t : ℕ) :
    ∃ T : Finset V, T.card * k * 2^t ≤ F.card * k + t * Fintype.card V * 2^t ∧
      ∀ s ∈ F, ∃ v ∈ T, v ∈ s := by
  induction t generalizing F with
  | zero =>
    obtain ⟨T, ht, h⟩ := exists_hitting_set F
      (fun s hs => Finset.card_pos.mp (by rw [hu s hs]; exact hk))
    exact ⟨T, by simpa using Nat.mul_le_mul_right k ht, h⟩
  | succ t ih =>
    induction F using Finset.strongInductionOn with
    | _ F rec =>
      by_cases high : ∃ v : V, 2^(t+1) ≤ (F.filter fun s => v ∈ s).card
      · obtain ⟨v, hv⟩ := high
        let R := F.filter fun s => v ∉ s
        have hpart : (F.filter fun s => v ∈ s).card + R.card = F.card :=
          Finset.card_filter_add_card_filter_not (s := F) (fun s => v ∈ s)
        have hsize : 2^(t+1) + R.card ≤ F.card := by omega
        have hsub : R ⊆ F := Finset.filter_subset _ _
        have hlt : R ⊂ F := by
          refine ⟨hsub, fun he => ?_⟩
          have hh := Finset.card_le_card he
          have : 0 < 2^(t+1) := by positivity
          omega
        obtain ⟨T, ht, hhit⟩ := rec R hlt (fun s hs => hu s (hsub hs))
        refine ⟨insert v T, ?_, ?_⟩
        · have hi := Nat.mul_le_mul_right (k * 2^(t+1)) (Finset.card_insert_le v T)
          have hmul := Nat.mul_le_mul_right k hsize
          nlinarith
        · intro s hs
          by_cases h : v ∈ s
          · exact ⟨v, Finset.mem_insert_self _ _, h⟩
          obtain ⟨w, hw, hws⟩ := hhit s (Finset.mem_filter.mpr ⟨hs, h⟩)
          exact ⟨w, Finset.mem_insert_of_mem hw, hws⟩
      · push Not at high
        have hcount : F.card * k ≤ (Finset.univ : Finset V).card * 2^(t+1) := by
          refine Finset.card_mul_le_card_mul (fun s v => v ∈ s) ?_ (fun v _ => (high v).le)
          intro s hs
          have he : Finset.univ.bipartiteAbove (fun s : Finset V => fun v => v ∈ s) s = s := by
            ext v
            simp [Finset.bipartiteAbove]
          rw [he, hu s hs]
        rw [Finset.card_univ] at hcount
        obtain ⟨T, ht, h⟩ := ih F hu
        refine ⟨T, ?_, h⟩
        rw [pow_succ] at hcount ⊢
        nlinarith

end RamseyDyadic

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R3.H1 := by
  intro V inst F k hk hu t
  exact RamseyDyadic.dyadic_hit F k hk hu t
