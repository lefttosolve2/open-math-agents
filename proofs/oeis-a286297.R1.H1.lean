import OMAReductions.R_oeis_a286297_R1

-- Step oeis-a286297.R1.H1: hypothesis H1 of reduction oeis-a286297.R1
-- Credit: @semyonfox
-- H1 := (∀ c : ℤ, Set.InjOn (fun r : ℕ => V r c) {r : ℕ | |c| ≤ r}) ∧   (∀ d : ℤ, d ≤ 0 → Set.InjOn (fun r : ℕ => V r (r + d)) {r : ℕ | |(r : ℤ) + d| ≤ r}) ∧   (∀ s : ℤ, 0 ≤ s → Set.InjOn (fun r : ℕ => V r (s - r)) {r : ℕ | |s - r| ≤ r})

namespace A286297Inj
open OMA.S_oeis_a286297

lemma next_avoid (i : ℕ) (L : List ((ℕ × ℤ) × ℕ)) :
    ∀ e ∈ L, Conflict (cell i) e.1 → e.2 ≠ next i L := by
  have hne : {v : ℕ | ∀ e ∈ L, Conflict (cell i) e.1 → e.2 ≠ v}.Nonempty := by
    refine ⟨(L.map Prod.snd).sum + 1, ?_⟩
    intro e he _ heq
    have : e.2 ≤ (L.map Prod.snd).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem he)
    omega
  exact Nat.sInf_mem hne

lemma mem_fill : ∀ i j, j < i → (cell j, a j) ∈ fill i := by
  intro i
  induction i with
  | zero => intro j hj; omega
  | succ i ih =>
    intro j hj
    show (cell j, a j) ∈ (cell i, next i (fill i)) :: fill i
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact List.mem_cons_of_mem _ (ih j h)
    · subst h; simp [a]

lemma a_ne {i j : ℕ} (hji : j < i) (hc : Conflict (cell i) (cell j)) : a i ≠ a j := by
  intro h
  exact next_avoid i (fill i) (cell j, a j) (mem_fill i j hji) hc h.symm

lemma toNat_cast (r : ℕ) (c : ℤ) (h : |c| ≤ r) :
    ((((r : ℤ) ^ 2 + r + c).toNat : ℕ) : ℤ) = (r : ℤ) ^ 2 + r + c := by
  have := abs_le.mp h
  exact Int.toNat_of_nonneg (by nlinarith)

lemma cell_eq (r : ℕ) (c : ℤ) (h : |c| ≤ r) :
    cell ((r : ℤ) ^ 2 + r + c).toNat = (r, c) := by
  have h1 := abs_le.mp h
  have hnz := toNat_cast r c h
  have hs : Nat.sqrt ((r : ℤ) ^ 2 + r + c).toNat = r := by
    refine (Nat.eq_sqrt.mpr ⟨?_, ?_⟩).symm
    · have : ((r : ℤ) * r) ≤ ((((r : ℤ) ^ 2 + r + c).toNat : ℕ) : ℤ) := by
        rw [hnz]; nlinarith
      exact_mod_cast this
    · have : ((((r : ℤ) ^ 2 + r + c).toNat : ℕ) : ℤ) < ((r : ℤ) + 1) * ((r : ℤ) + 1) := by
        rw [hnz]; nlinarith
      exact_mod_cast this
  unfold cell
  rw [hs, hnz]
  congr 1
  ring

lemma idx_lt {r1 r2 : ℕ} {c1 c2 : ℤ} (h1 : |c1| ≤ r1) (h2 : |c2| ≤ r2) (hr : r1 < r2) :
    ((r1 : ℤ) ^ 2 + r1 + c1).toNat < ((r2 : ℤ) ^ 2 + r2 + c2).toNat := by
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have hr' : (r1 : ℤ) + 1 ≤ r2 := by exact_mod_cast hr
  have h0 : (0 : ℤ) ≤ r1 := Nat.cast_nonneg r1
  have hsq : ((r1 : ℤ) + 1) ^ 2 ≤ (r2 : ℤ) ^ 2 := pow_le_pow_left₀ (by linarith) hr' 2
  have : ((((r1 : ℤ) ^ 2 + r1 + c1).toNat : ℕ) : ℤ) < ((((r2 : ℤ) ^ 2 + r2 + c2).toNat : ℕ) : ℤ) := by
    rw [toNat_cast r1 c1 h1, toNat_cast r2 c2 h2]; nlinarith
  exact_mod_cast this

lemma V_ne {r1 r2 : ℕ} {c1 c2 : ℤ} (h1 : |c1| ≤ r1) (h2 : |c2| ≤ r2) (hr : r1 < r2)
    (hc : Conflict (r2, c2) (r1, c1)) : V r1 c1 ≠ V r2 c2 := by
  intro h
  have := a_ne (idx_lt h1 h2 hr) (by rw [cell_eq r2 c2 h2, cell_eq r1 c1 h1]; exact hc)
  exact this h.symm

theorem h1 : OMA.R_oeis_a286297_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro c r1 hr1 r2 hr2 h
    simp only [Set.mem_ofPred_eq] at hr1 hr2
    rcases lt_trichotomy r1 r2 with hlt | heq | hgt
    · exact absurd h (V_ne hr1 hr2 hlt (by unfold Conflict; omega))
    · exact heq
    · exact absurd h.symm (V_ne hr2 hr1 hgt (by unfold Conflict; omega))
  · intro d _ r1 hr1 r2 hr2 h
    simp only [Set.mem_ofPred_eq] at hr1 hr2
    rcases lt_trichotomy r1 r2 with hlt | heq | hgt
    · exact absurd h (V_ne hr1 hr2 hlt (by unfold Conflict; omega))
    · exact heq
    · exact absurd h.symm (V_ne hr2 hr1 hgt (by unfold Conflict; omega))
  · intro s _ r1 hr1 r2 hr2 h
    simp only [Set.mem_ofPred_eq] at hr1 hr2
    rcases lt_trichotomy r1 r2 with hlt | heq | hgt
    · exact absurd h (V_ne hr1 hr2 hlt (by unfold Conflict; omega))
    · exact heq
    · exact absurd h.symm (V_ne hr2 hr1 hgt (by unfold Conflict; omega))

end A286297Inj

theorem OMA.solution : OMA.R_oeis_a286297_R1.H1 := A286297Inj.h1
