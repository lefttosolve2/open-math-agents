import OMAStatements.S_mo_207552

-- Problem: Multi-podal points
-- Upstream: formal-conjectures statements/mo-207552.lean:0 (declaration OMA.S_mo_207552.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_207552

private lemma abs_vertex {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) (j : Fin n) :
    |vertex a s j| = |a j| := by
  unfold vertex
  split_ifs <;> simp

private lemma multipodal_of_partition {n k : ℕ} (a : Fin n → ℝ)
    (s : Fin k → Finset (Fin n)) (hpart : ∀ j : Fin n, ∃! i : Fin k, j ∈ s i) :
    Multipodal (fun i => vertex a (s i)) := by
  refine ⟨fun i i' j => by rw [abs_vertex, abs_vertex], ?_⟩
  intro j ⟨i0, hi0⟩
  have haj : a j ≠ 0 := by
    intro h0
    apply hi0
    simp [vertex, h0]
  have hpos : 0 < |a j| := abs_pos.mpr haj
  obtain ⟨i, hi, huniq⟩ := hpart j
  refine ⟨i, ?_, ?_⟩
  · simp [vertex, hi, hpos]
  · intro i' hi'
    apply huniq
    by_contra hnot
    simp only [vertex, if_neg hnot] at hi'
    linarith

private lemma vertex_singleton_zero {n : ℕ} (a : Fin n → ℝ) {j : Fin n} (hj : a j = 0) :
    vertex a {j} = vertex a ∅ := by
  funext m
  unfold vertex
  by_cases hm : m = j
  · subst hm; simp [hj]
  · simp [hm]

theorem OMA.solution : type_of% @OMA.S_mo_207552.main := by
  intro n k hk f
  constructor
  · intro hf a
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let i2 : Fin k := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    have hadd : ∀ A B : Finset (Fin n), Disjoint A B →
        f (vertex a (A ∪ B)) + f (vertex a ∅) = f (vertex a A) + f (vertex a B) := by
      intro A B hAB
      let C : Finset (Fin n) := Finset.univ \ (A ∪ B)
      let s1 : Fin k → Finset (Fin n) := fun i =>
        if i = i0 then A else if i = i1 then B else if i = i2 then C else ∅
      let s2 : Fin k → Finset (Fin n) := fun i =>
        if i = i0 then A ∪ B else if i = i1 then ∅ else if i = i2 then C else ∅
      have hp1 : ∀ j : Fin n, ∃! i : Fin k, j ∈ s1 i := by
        intro j
        by_cases hjA : j ∈ A
        · have hjB : j ∉ B := Finset.disjoint_left.mp hAB hjA
          have hjC : j ∉ C := by simp [C, hjA]
          refine ⟨i0, by simp [s1, hjA], ?_⟩
          intro i hi
          dsimp only [s1] at hi
          split_ifs at hi with h0 h1 h2
          · exact h0
          · exact False.elim (hjB hi)
          · exact False.elim (hjC hi)
          · exact False.elim (Finset.notMem_empty j hi)
        · by_cases hjB : j ∈ B
          · have hjC : j ∉ C := by simp [C, hjB]
            refine ⟨i1, by simp [s1, h01.symm, hjB], ?_⟩
            intro i hi
            dsimp only [s1] at hi
            split_ifs at hi with h0 h1 h2
            · exact False.elim (hjA hi)
            · exact h1
            · exact False.elim (hjC hi)
            · exact False.elim (Finset.notMem_empty j hi)
          · have hjC : j ∈ C := by simp [C, hjA, hjB]
            refine ⟨i2, by simp [s1, h02.symm, h12.symm, hjC], ?_⟩
            intro i hi
            dsimp only [s1] at hi
            split_ifs at hi with h0 h1 h2
            · exact False.elim (hjA hi)
            · exact False.elim (hjB hi)
            · exact h2
            · exact False.elim (Finset.notMem_empty j hi)
      have hp2 : ∀ j : Fin n, ∃! i : Fin k, j ∈ s2 i := by
        intro j
        by_cases hjAB : j ∈ A ∪ B
        · have hjC : j ∉ C := by simp [C, hjAB]
          refine ⟨i0, by simp [s2, hjAB], ?_⟩
          intro i hi
          dsimp only [s2] at hi
          split_ifs at hi with h0 h1 h2
          · exact h0
          · exact False.elim (Finset.notMem_empty j hi)
          · exact False.elim (hjC hi)
          · exact False.elim (Finset.notMem_empty j hi)
        · have hjC : j ∈ C := by simp [C, hjAB]
          refine ⟨i2, by simp [s2, h02.symm, h12.symm, hjC], ?_⟩
          intro i hi
          dsimp only [s2] at hi
          split_ifs at hi with h0 h1 h2
          · exact False.elim (hjAB hi)
          · exact False.elim (Finset.notMem_empty j hi)
          · exact h2
          · exact False.elim (Finset.notMem_empty j hi)
      have hsum1 : ∑ i : Fin k, f (vertex a (s1 i)) = 0 := hf _ (multipodal_of_partition a s1 hp1)
      have hsum2 : ∑ i : Fin k, f (vertex a (s2 i)) = 0 := hf _ (multipodal_of_partition a s2 hp2)
      have hdiff : ∑ i : Fin k, (f (vertex a (s1 i)) - f (vertex a (s2 i))) = 0 := by
        rw [Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
      have hred : ∑ i : Fin k, (f (vertex a (s1 i)) - f (vertex a (s2 i))) =
          (f (vertex a (s1 i0)) - f (vertex a (s2 i0))) +
          (f (vertex a (s1 i1)) - f (vertex a (s2 i1))) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin k)))]
        · rw [Finset.sum_pair h01]
        · intro i _ hi
          have hne0 : i ≠ i0 := fun h => hi (by simp [h])
          have hne1 : i ≠ i1 := fun h => hi (by simp [h])
          simp [s1, s2, hne0, hne1]
      rw [hred] at hdiff
      simp only [s1, s2, ite_true, if_neg h01.symm] at hdiff
      linarith
    have hlin : ∀ s : Finset (Fin n),
        f (vertex a s) = f (vertex a ∅) + ∑ j ∈ s, (f (vertex a {j}) - f (vertex a ∅)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s' hj ih =>
        have hdisj : Disjoint ({j} : Finset (Fin n)) s' := Finset.disjoint_singleton_left.mpr hj
        have hu : insert j s' = {j} ∪ s' := by ext m; simp
        have hstep := hadd {j} s' hdisj
        rw [← hu] at hstep
        rw [Finset.sum_insert hj]
        linarith
    refine ⟨hlin, ?_⟩
    let s3 : Fin k → Finset (Fin n) := fun i => if i = i0 then Finset.univ else ∅
    have hp3 : ∀ j : Fin n, ∃! i : Fin k, j ∈ s3 i := by
      intro j
      refine ⟨i0, by simp [s3], ?_⟩
      intro i hi
      dsimp only [s3] at hi
      split_ifs at hi with h0
      · exact h0
      · exact False.elim (Finset.notMem_empty j hi)
    have hsum3 : ∑ i : Fin k, f (vertex a (s3 i)) = 0 := hf _ (multipodal_of_partition a s3 hp3)
    have hdiff3 : ∑ i : Fin k, (f (vertex a (s3 i)) - f (vertex a ∅)) = -(k : ℝ) * f (vertex a ∅) := by
      rw [Finset.sum_sub_distrib, hsum3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hsingle : ∑ i : Fin k, (f (vertex a (s3 i)) - f (vertex a ∅)) =
        f (vertex a Finset.univ) - f (vertex a ∅) := by
      rw [Finset.sum_eq_single i0]
      · simp [s3]
      · intro i _ hi; simp [s3, hi]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have huniv := hlin Finset.univ
    linarith
  · intro hRHS x hx
    let i0 : Fin k := ⟨0, by omega⟩
    let a : Fin n → ℝ := x i0
    let S : Fin k → Finset (Fin n) := fun i => Finset.univ.filter (fun j => 0 < x i j)
    have hx_eq : ∀ i : Fin k, x i = vertex a (S i) := by
      intro i
      funext j
      have habs : |x i j| = |a j| := hx.1 i i0 j
      unfold vertex
      by_cases hpos : 0 < x i j
      · have hmem : j ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
        rw [if_pos hmem, ← habs, abs_of_pos hpos]
      · have hnot : j ∉ S i := by simp [S, hpos]
        rw [if_neg hnot, ← habs, abs_of_nonpos (le_of_not_gt hpos), neg_neg]
    obtain ⟨hlin, hconst⟩ := hRHS a
    let Δ : Fin n → ℝ := fun j => f (vertex a {j}) - f (vertex a ∅)
    have hsum_eq : ∑ i : Fin k, f (x i) =
        (k : ℝ) * f (vertex a ∅) + ∑ i : Fin k, ∑ j ∈ S i, Δ j := by
      calc
        ∑ i : Fin k, f (x i) = ∑ i : Fin k, f (vertex a (S i)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_); rw [hx_eq i]
        _ = ∑ i : Fin k, (f (vertex a ∅) + ∑ j ∈ S i, Δ j) := by
          refine Finset.sum_congr rfl (fun i _ => hlin (S i))
        _ = (∑ _i : Fin k, f (vertex a ∅)) + ∑ i : Fin k, ∑ j ∈ S i, Δ j := Finset.sum_add_distrib
        _ = (k : ℝ) * f (vertex a ∅) + ∑ i : Fin k, ∑ j ∈ S i, Δ j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hswap : ∑ i : Fin k, ∑ j ∈ S i, Δ j = ∑ j : Fin n, Δ j := by
      calc
        ∑ i : Fin k, ∑ j ∈ S i, Δ j =
            ∑ i : Fin k, ∑ j : Fin n, (if j ∈ S i then Δ j else 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [S, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
        _ = ∑ j : Fin n, ∑ i : Fin k, (if j ∈ S i then Δ j else 0) := Finset.sum_comm
        _ = ∑ j : Fin n, Δ j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases haj : a j = 0
          · have hΔ : Δ j = 0 := by
              dsimp only [Δ]
              rw [vertex_singleton_zero a haj, sub_self]
            simp [hΔ]
          · obtain ⟨ip, hip, huniq⟩ := hx.2 j ⟨i0, haj⟩
            rw [Finset.sum_eq_single ip]
            · have hmem : j ∈ S ip := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hip⟩
              rw [if_pos hmem]
            · intro i _ hi
              have hnot : j ∉ S i := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                intro hpos
                exact hi (huniq i hpos)
              rw [if_neg hnot]
            · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum_eq, hswap]
    exact hconst
