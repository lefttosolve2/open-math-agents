import OMAStatements.S_oeis_a193258

namespace OMA.S_oeis_a193258

private theorem missing_spec (s : Finset ℕ) :
    0 < firstMissing s ∧ firstMissing s ∉ covered s := by
  classical
  unfold firstMissing
  exact Nat.find_spec (p := fun n => 0 < n ∧ n ∉ covered s) _

private theorem covered_below_missing {s : Finset ℕ} {n : ℕ}
    (hn : 0 < n) (hlt : n < firstMissing s) : n ∈ covered s := by
  classical
  unfold firstMissing at hlt
  by_contra h
  exact Nat.find_min _ hlt ⟨hn, h⟩

private theorem one_sub_mem_candidates {s : Finset ℕ} {last : ℕ}
    (hOne : 1 ∈ s) (hLast : last + 1 < 2 * firstMissing s) :
    2 * firstMissing s - 1 ∈ candidates s last := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, 1, hOne, ?_⟩
  omega

private theorem next_mem_candidates {s : Finset ℕ} {last : ℕ}
    (h : (candidates s last).Nonempty) : next s last ∈ candidates s last := by
  let cs := candidates s last
  let best := cs.filter fun c => worth s c = cs.sup (worth s)
  obtain ⟨i, hi, hiEq⟩ := Finset.exists_mem_eq_sup cs h (worth s)
  have hb : best.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hiEq.symm⟩⟩
  obtain ⟨j, hj, hjEq⟩ := Finset.exists_mem_eq_sup best hb id
  change best.sup id ∈ cs
  rw [hjEq]
  exact (Finset.mem_filter.mp hj).1

private theorem covered_insert {s : Finset ℕ} {c n : ℕ}
    (h : n ∈ covered s) : n ∈ covered (insert c s) := by
  obtain ⟨hn, x, hx, y, hy, hxy⟩ := h
  exact ⟨hn, x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hxy⟩

private theorem firstMissing_lt_of_candidate {s : Finset ℕ} {last c : ℕ}
    (hc : c ∈ candidates s last) : firstMissing s < firstMissing (insert c s) := by
  have hnew := missing_spec (insert c s)
  by_contra! hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hnew.2 (covered_insert (covered_below_missing hnew.1 hlt))
  · obtain ⟨_, _, x, hx, hxc⟩ := Finset.mem_filter.mp hc
    apply hnew.2
    rw [heq]
    exact ⟨(missing_spec s).1, x, Finset.mem_insert_of_mem hx, c, Finset.mem_insert_self c s, hxc⟩

private theorem stages (t : ℕ) :
    (∀ x ∈ (stage t).1, x ∈ S) ∧ 1 ∈ (stage t).1 ∧
    (stage t).2 + 1 < 2 * firstMissing (stage t).1 ∧ t < firstMissing (stage t).1 := by
  induction t with
  | zero =>
    have hm := missing_spec ({1} : Finset ℕ)
    have h : firstMissing {1} ≠ 1 := by
      intro e
      apply hm.2
      rw [e]
      exact (show 1 ∈ covered ({1} : Finset ℕ) from
        ⟨by decide, 1, by simp, 1, by simp, by decide⟩)
    have hs : 1 ∈ S := ⟨1, by decide, rfl⟩
    exact ⟨by simpa [stage] using hs, by simp [stage], by change 2 < 2 * firstMissing {1}; omega, hm.1⟩
  | succ t ih =>
    obtain ⟨hS, one, bound, time⟩ := ih
    let s := (stage t).1
    let c := next s (stage t).2
    have hc : c ∈ candidates s (stage t).2 :=
      next_mem_candidates ⟨_, one_sub_mem_candidates one bound⟩
    have hp := firstMissing_lt_of_candidate hc
    have hb := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
    change (∀ x ∈ insert c s, x ∈ S) ∧ 1 ∈ insert c s ∧
      c + 1 < 2 * firstMissing (insert c s) ∧ t+1 < firstMissing (insert c s)
    change t < firstMissing s at time
    refine ⟨?_, Finset.mem_insert_of_mem one, by omega, by omega⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | old
    · exact ⟨t + 2, by omega, rfl⟩
    · exact hS x old

end OMA.S_oeis_a193258

open OMA.S_oeis_a193258 in
theorem OMA.solution : type_of% @OMA.S_oeis_a193258.main := by
  rintro n hn ⟨m, rfl⟩
  obtain ⟨hs, _, _, hm⟩ := stages m
  obtain ⟨_, x, hx, y, hy, hxy⟩ := covered_below_missing (by omega : 0 < m) hm
  exact ⟨x, hs x hx, y, hs y hy, by omega⟩
