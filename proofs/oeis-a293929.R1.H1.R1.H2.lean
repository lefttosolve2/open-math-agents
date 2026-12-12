import OMAReductions.R_oeis_a293929_R1_H1_R1

-- Credit: @billylubanski
open OMA.S_oeis_a293929 OMA.R_oeis_a293929_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a293929_R1_H1_R1.H2 := by
  intro n
  let S := fun x : ℕ => {m : ℕ | m = n ∨ CollapsesWith x m}
  let d := fun x => sInf (S x)
  have hn (x : ℕ) : n ∈ S x := Or.inl rfl
  have cap (x : ℕ) : d x ≤ n := Nat.sInf_le (hn x)
  have mem (x : ℕ) : d x = n ∨ CollapsesWith x (d x) :=
    @Nat.sInf_mem (S x) ⟨n, hn x⟩
  refine ⟨d, cap, ?_, ?_, ?_⟩
  · intro x hx
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0 ∈ S x from Or.inr
      ⟨0, fun _ => x, fun _ => 0, rfl, hx, by simp, by simp⟩))
  · intro x y k hs
    rcases mem y with he | hc
    · have := cap x; omega
    exact Nat.sInf_le (show k + d y ∈ S x from Or.inr (prepend hs hc))
  · intro x hx hl
    obtain ⟨r,z,b,h0,hend,hstep,hcost⟩ := (mem x).resolve_left hl.ne
    cases r with
    | zero => omega
    | succ r =>
      have he := hstep 0 (by omega)
      rw [h0] at he
      let m := ∑ i ∈ Finset.range r, b (i+1)
      have tail : CollapsesWith (z 1) m :=
        ⟨r,fun i => z (i+1),fun i => b (i+1),rfl,hend,fun i hi => hstep (i+1) (by omega),le_rfl⟩
      have hy : d (z 1) ≤ m := Nat.sInf_le (show m ∈ S (z 1) from Or.inr tail)
      rw [Finset.sum_range_succ'] at hcost
      exact ⟨z 1,b 0,he,by unfold m at hy; omega⟩
