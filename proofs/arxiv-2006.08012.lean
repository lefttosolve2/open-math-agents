import OMAStatements.S_arxiv_2006_08012

open scoped BigOperators
open OMA.S_arxiv_2006_08012

private lemma marg_mass {n k : ℕ} (v : (Fin k → Fin n) → ℝ) (i : Fin k) :
    ∑ l, marginal v i l = ∑ j, v j := by
  classical
  exact Finset.sum_fiberwise Finset.univ (fun j : Fin k → Fin n => j i) v

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  classical
  intro n k μ P hP
  change P ∈ transportPolytope μ ∧ _ at hP
  obtain ⟨hP, hext⟩ := hP
  change (∀ j, 0 ≤ P j) ∧ ∀ i l, marginal P i l = μ i l at hP
  cases n with
  | zero =>
    cases k with
    | zero => exact (Finset.card_le_univ _).trans (by simp)
    | succ k => exact (Finset.card_le_univ _).trans (by simp)
  | succ n =>
    let J := Fin k → Fin (n + 1)
    let s : Finset J := Finset.univ.filter (fun j => P j ≠ 0)
    let I := Unit ⊕ (Fin k × Fin n)
    let col : s → I → ℝ := fun j a => match a with
      | Sum.inl _ => 1
      | Sum.inr (i,l) => if j.val i = l.succ then 1 else 0
    have hli : LinearIndependent ℝ col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg a
      by_contra ha
      let v : J → ℝ := fun j => if hj : j ∈ s then g ⟨j, hj⟩ else 0
      have hsum (f : J → ℝ) : (∑ j : J, v j * f j) = ∑ j : s, g j * f j.val := by
        calc
          _ = ∑ j ∈ s, v j * f j := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro j _ hj
            simp [v, hj]
          _ = ∑ j : s, v j.val * f j.val := Finset.sum_subtype s (fun _ => Iff.rfl) _
          _ = _ := by
            apply Finset.sum_congr rfl
            intro j _
            simp [v, j.property]
      have hcol (t : I) : (∑ j : s, g j * col j t) = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg t
      have htot : ∑ j, v j = 0 := by
        have h := (hsum (fun _ => 1)).trans (hcol (Sum.inl ()))
        simpa using h
      have hsuc (i : Fin k) (l : Fin n) : marginal v i l.succ = 0 := by
        have h := (hsum (fun j => if j i = l.succ then 1 else 0)).trans (hcol (Sum.inr (i,l)))
        simpa [mul_ite, ← Finset.sum_filter, marginal] using h
      have hm (i : Fin k) (l : Fin (n+1)) : marginal v i l = 0 := by
        refine Fin.cases ?_ (hsuc i) l
        have h := marg_mass v i
        rw [htot, Fin.sum_univ_succ] at h
        simpa [hsuc] using h
      have hpos (j : s) : 0 < P j.val := by
        have hj : P j.val ≠ 0 := (Finset.mem_filter.mp j.property).2
        exact lt_of_le_of_ne (hP.1 _) (Ne.symm hj)
      let r : s → ℝ := fun j => P j.val / (|g j| + 1)
      obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ r ⟨a, Finset.mem_univ _⟩
      let e := r b
      have he : 0 < e := div_pos (hpos b) (by positivity)
      have hbound (j : J) : |e * v j| ≤ P j := by
        by_cases hj : j ∈ s
        · let c : s := ⟨j, hj⟩
          have hr : e ≤ P j / (|g c| + 1) := hb c (Finset.mem_univ _)
          have hh := (le_div_iff₀ (by positivity : 0 < |g c| + 1)).mp hr
          rw [abs_mul, abs_of_pos he, show v j = g c by simp [v, hj, c]]
          linarith
        · simpa [v, hj] using hP.1 j
      let A : J → ℝ := fun j => P j + e * v j
      let B : J → ℝ := fun j => P j - e * v j
      have hA : A ∈ transportPolytope μ := by
        refine ⟨fun j => ?_, fun i l => ?_⟩
        · dsimp [A]
          linarith [(abs_le.mp (hbound j)).1]
        · change (∑ j ∈ Finset.univ.filter (fun j : J => j i = l), (P j + e * v j)) = μ i l
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          change marginal P i l + e * marginal v i l = μ i l
          simp [hm, hP.2]
      have hB : B ∈ transportPolytope μ := by
        refine ⟨fun j => ?_, fun i l => ?_⟩
        · dsimp [B]
          linarith [(abs_le.mp (hbound j)).2]
        · change (∑ j ∈ Finset.univ.filter (fun j : J => j i = l), (P j - e * v j)) = μ i l
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          change marginal P i l - e * marginal v i l = μ i l
          simp [hm, hP.2]
      have hmid : P ∈ openSegment ℝ A B := by
        refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext j
        simp [A, B, Pi.smul_apply, smul_eq_mul]
        ring
      have h := congrFun (hext hA hB hmid) a.val
      change P a.val + e * v a.val = P a.val at h
      have hz : e * v a.val = 0 := by linarith
      apply ha
      simpa [v, a.property] using (mul_eq_zero.mp hz).resolve_left (ne_of_gt he)
    have hc := hli.fintype_card_le_finrank
    have hd : Module.finrank ℝ (I → ℝ) = 1 + k * n := by simp [I]
    rw [hd, Fintype.card_coe] at hc
    change s.card ≤ (n + 1) * k - k + 1
    simpa [Nat.add_mul, Nat.mul_comm k n, Nat.add_comm] using hc
