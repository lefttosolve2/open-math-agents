import OMAStatements.S_mo_379594

-- Problem: Characterization of Menger property using Menger game
-- Upstream: formal-conjectures statements/mo-379594.lean:0 (declaration OMA.S_mo_379594.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_379594

namespace Mo379594Proof

private def B (s : List ℕ) (k : ℕ) : Set (ℕ → ℕ) :=
  {x | (∃ i : Fin s.length, x i ≠ s[i]) ∨ x s.length < k}

private def fam : Set (Set (ℕ → ℕ)) :=
  {W | ∀ x ∈ W, ∃ s k, x ∈ B s k ∧ B s k ⊆ W}

private lemma B_mem_fam (s : List ℕ) (k : ℕ) : B s k ∈ fam :=
  fun _ hx => ⟨s, k, hx, Set.Subset.rfl⟩

private lemma B_mono {s : List ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : B s k₁ ⊆ B s k₂ := by
  rintro x (h | h)
  · exact Or.inl h
  · exact Or.inr (lt_of_lt_of_le h hk)

private lemma fam_sUnion_closed (S : Set (Set (ℕ → ℕ))) (hS : S ⊆ fam) : ⋃₀ S ∈ fam := by
  rintro x ⟨W, hW, hxW⟩
  rcases hS hW x hxW with ⟨s, k, hxs, hsub⟩
  exact ⟨s, k, hxs, hsub.trans (Set.subset_sUnion_of_mem hW)⟩

private lemma B_union_univ_of_diff {s₁ s₂ : List ℕ} {k₁ k₂ i : ℕ}
    (h₁ : i < s₁.length) (h₂ : i < s₂.length) (hne : s₁[i] ≠ s₂[i]) :
    B s₁ k₁ ∪ B s₂ k₂ = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_cases hx : x i = s₁[i]
  · right
    left
    exact ⟨⟨i, h₂⟩, by rw [hx]; exact hne⟩
  · left
    left
    exact ⟨⟨i, h₁⟩, hx⟩

private lemma B_union_univ_of_lt {s₁ s₂ : List ℕ} {k₁ k₂ : ℕ}
    (hlen : s₁.length < s₂.length) (hlt : s₂[s₁.length] < k₁) :
    B s₁ k₁ ∪ B s₂ k₂ = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_cases h : ∀ i : Fin s₂.length, x i = s₂[i]
  · left
    right
    have hx := h ⟨s₁.length, hlen⟩
    simpa [hx] using hlt
  · right
    left
    exact not_forall.mp h

private def cov (s : List ℕ) : Set (Set (ℕ → ℕ)) :=
  {T | ∃ k : ℕ, T = B s k}

private lemma cov_isCover (s : List ℕ) : IsCover fam (cov s) := by
  refine ⟨?_, ?_⟩
  · rintro T ⟨k, rfl⟩
    exact B_mem_fam s k
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    exact ⟨B s (x s.length + 1), ⟨x s.length + 1, rfl⟩, Or.inr (Nat.lt_succ_self _)⟩

private noncomputable def idx (s : List ℕ) (T : Set (ℕ → ℕ)) : ℕ :=
  open Classical in
  if h : ∃ k, T = B s k then Classical.choose h else 0

private lemma idx_spec {s : List ℕ} {T : Set (ℕ → ℕ)} (hT : T ∈ cov s) :
    T = B s (idx s T) := by
  unfold idx
  have h : ∃ k, T = B s k := hT
  rw [dif_pos h]
  exact Classical.choose_spec h

private noncomputable def nextVal (s : List ℕ) (W : Set (Set (ℕ → ℕ))) : ℕ :=
  open Classical in
  if h : W.Finite then h.toFinset.sup (idx s) else 0

private lemma idx_le_nextVal {s : List ℕ} {W : Set (Set (ℕ → ℕ))} {T : Set (ℕ → ℕ)}
    (hfin : W.Finite) (hT : T ∈ W) : idx s T ≤ nextVal s W := by
  unfold nextVal
  rw [dif_pos hfin]
  exact Finset.le_sup (f := idx s) (hfin.mem_toFinset.mpr hT)

private noncomputable def branch (l : List (Set (Set (ℕ → ℕ)))) : List ℕ :=
  l.foldl (fun s W => s ++ [nextVal s W]) []

private lemma branch_nil : branch [] = [] := rfl

private lemma branch_append_singleton (l : List (Set (Set (ℕ → ℕ)))) (W : Set (Set (ℕ → ℕ))) :
    branch (l ++ [W]) = branch l ++ [nextVal (branch l) W] := by
  unfold branch
  rw [List.foldl_append]
  rfl

private lemma branch_range_succ (V : ℕ → Set (Set (ℕ → ℕ))) (n : ℕ) :
    branch ((List.range (n + 1)).map V) =
      branch ((List.range n).map V) ++ [nextVal (branch ((List.range n).map V)) (V n)] := by
  rw [List.range_succ, List.map_append, List.map_singleton, branch_append_singleton]

private lemma branch_range_length (V : ℕ → Set (Set (ℕ → ℕ))) (n : ℕ) :
    (branch ((List.range n).map V)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [branch_range_succ, List.length_append, ih]
    rfl

private lemma branch_range_getElem (V : ℕ → Set (Set (ℕ → ℕ))) (n : ℕ)
    (i : ℕ) (hi : i < (branch ((List.range n).map V)).length) :
    (branch ((List.range n).map V))[i] = nextVal (branch ((List.range i).map V)) (V i) := by
  induction n with
  | zero =>
    exfalso
    exact Nat.not_lt_zero i hi
  | succ n ih =>
    have hlen : (branch ((List.range n).map V)).length = n := branch_range_length V n
    have hi' : i < n + 1 := by simpa [branch_range_length] using hi
    have hstep := branch_range_succ V n
    by_cases hlt : i < n
    · have hi_n : i < (branch ((List.range n).map V)).length := by omega
      simp only [hstep, List.getElem_append_left hi_n]
      exact ih hi_n
    · have heq : i = n := by omega
      subst heq
      have hge : (branch ((List.range i).map V)).length ≤ i := by omega
      simp only [hstep, List.getElem_append_right hge, hlen, Nat.sub_self, List.getElem_singleton]

private lemma oneWins_fam : OneWins fam := by
  refine ⟨fun l => cov (branch l), fun l => cov_isCover (branch l), ?_⟩
  intro V hV hcov
  let y : ℕ → ℕ := fun n => nextVal (branch ((List.range n).map V)) (V n)
  have hy : y ∈ ⋃₀ (⋃ n, V n) := by
    rw [hcov]
    trivial
  rcases hy with ⟨T, hT, hyT⟩
  rcases Set.mem_iUnion.mp hT with ⟨n, hTn⟩
  have hsub : V n ⊆ cov (branch ((List.range n).map V)) := (hV n).1
  have hfin : (V n).Finite := (hV n).2
  have hTcov : T ∈ cov (branch ((List.range n).map V)) := hsub hTn
  rw [idx_spec hTcov] at hyT
  have hle : idx (branch ((List.range n).map V)) T ≤ y n := idx_le_nextVal hfin hTn
  rcases hyT with ⟨i, hi⟩ | hlt
  · exact hi (branch_range_getElem V n i.val i.isLt).symm
  · rw [branch_range_length] at hlt
    exact not_lt_of_ge hle hlt

private lemma cover_dichotomy {U : Set (Set (ℕ → ℕ))} (hU : IsCover fam U) :
    (∃ W₁ ∈ U, ∃ W₂ ∈ U, W₁ ∪ W₂ = Set.univ) ∨
      (∃ s : List ℕ, ∀ r : ℕ, ∃ W ∈ U, B s r ⊆ W) := by
  by_cases htwo : ∃ W₁ ∈ U, ∃ W₂ ∈ U, W₁ ∪ W₂ = Set.univ
  · exact Or.inl htwo
  right
  let P : List ℕ → Prop := fun s => ∃ W ∈ U, ∃ k : ℕ, B s k ⊆ W
  have hP_nonempty : ∃ s, P s := by
    have h0 : (fun _ : ℕ => (0 : ℕ)) ∈ ⋃₀ U := by rw [hU.2]; trivial
    rcases h0 with ⟨W, hWU, hxW⟩
    rcases hU.1 hWU _ hxW with ⟨s, k, _, hsub⟩
    exact ⟨s, W, hWU, k, hsub⟩
  have hP_compat : ∀ {s₁ s₂ : List ℕ}, P s₁ → P s₂ →
      ∀ {i : ℕ} (h₁ : i < s₁.length) (h₂ : i < s₂.length), s₁[i] = s₂[i] := by
    intro s₁ s₂ ⟨W₁, hW₁, k₁, hsub₁⟩ ⟨W₂, hW₂, k₂, hsub₂⟩ i h₁ h₂
    by_contra hne
    apply htwo
    refine ⟨W₁, hW₁, W₂, hW₂, ?_⟩
    apply Set.eq_univ_of_subset (Set.union_subset_union hsub₁ hsub₂)
    exact B_union_univ_of_diff h₁ h₂ hne
  have hP_bdd : ∃ m : ℕ, ∀ s, P s → s.length ≤ m := by
    by_contra hunb
    push Not at hunb
    let y : ℕ → ℕ := fun i =>
      let s := Classical.choose (hunb i)
      s[i]'(Classical.choose_spec (hunb i)).2
    have hy_eq : ∀ {s : List ℕ}, P s → ∀ {i : ℕ} (hi : i < s.length), s[i] = y i := by
      intro s hs i hi
      exact hP_compat hs (Classical.choose_spec (hunb i)).1 hi (Classical.choose_spec (hunb i)).2
    have hyU : y ∈ ⋃₀ U := by rw [hU.2]; trivial
    rcases hyU with ⟨W₁, hW₁, hyW₁⟩
    rcases hU.1 hW₁ y hyW₁ with ⟨s₁, k₁, hyB₁, hsub₁⟩
    have hPs₁ : P s₁ := ⟨W₁, hW₁, k₁, hsub₁⟩
    have hy_lt : y s₁.length < k₁ := by
      rcases hyB₁ with ⟨i, hi⟩ | hlt
      · exact absurd (hy_eq hPs₁ i.isLt).symm hi
      · exact hlt
    rcases hunb s₁.length with ⟨s₂, ⟨W₂, hW₂, k₂, hsub₂⟩, hlen⟩
    have hPs₂ : P s₂ := ⟨W₂, hW₂, k₂, hsub₂⟩
    have hs₂_lt : s₂[s₁.length]'hlen < k₁ := by
      rw [hy_eq hPs₂ hlen]
      exact hy_lt
    apply htwo
    refine ⟨W₁, hW₁, W₂, hW₂, ?_⟩
    apply Set.eq_univ_of_subset (Set.union_subset_union hsub₁ hsub₂)
    exact B_union_univ_of_lt hlen hs₂_lt
  classical
  let M := Nat.find hP_bdd
  have hM_ub : ∀ s, P s → s.length ≤ M := Nat.find_spec hP_bdd
  have hM_att : ∃ s, P s ∧ s.length = M := by
    cases hM : M with
    | zero =>
      rcases hP_nonempty with ⟨s, hs⟩
      exact ⟨s, hs, Nat.le_zero.mp (hM ▸ hM_ub s hs)⟩
    | succ m =>
      have hnot : ¬ ∀ s, P s → s.length ≤ m := by
        have hlt : m < M := by omega
        exact Nat.find_min hP_bdd hlt
      push Not at hnot
      rcases hnot with ⟨s, hs, hgt⟩
      have hle : s.length ≤ m + 1 := hM ▸ hM_ub s hs
      exact ⟨s, hs, by omega⟩
  rcases hM_att with ⟨s₀, hPs₀, hs₀_len⟩
  rcases hPs₀ with ⟨W₀, hW₀, k₀, hsub₀⟩
  refine ⟨s₀, ?_⟩
  intro r
  let x : ℕ → ℕ := fun i =>
    if h : i < s₀.length then s₀[i] else if i = s₀.length then r else 0
  have hxU : x ∈ ⋃₀ U := by rw [hU.2]; trivial
  rcases hxU with ⟨W, hWU, hxW⟩
  rcases hU.1 hWU x hxW with ⟨s, k, hxB, hsub⟩
  have hPs : P s := ⟨W, hWU, k, hsub⟩
  have hs_le : s.length ≤ s₀.length := by
    rw [hs₀_len]
    exact hM_ub s hPs
  have hx_lt : x s.length < k := by
    rcases hxB with ⟨i, hi⟩ | hlt
    · exfalso
      apply hi
      have hi₀ : i.val < s₀.length := lt_of_lt_of_le i.isLt hs_le
      simp only [x, dif_pos hi₀]
      exact hP_compat ⟨W₀, hW₀, k₀, hsub₀⟩ hPs hi₀ i.isLt
    · exact hlt
  have hs_eq_len : s.length = s₀.length := by
    by_contra hne
    have hlt : s.length < s₀.length := lt_of_le_of_ne hs_le hne
    have hs₀_lt : s₀[s.length]'hlt < k := by
      simpa [x, dif_pos hlt] using hx_lt
    apply htwo
    refine ⟨W, hWU, W₀, hW₀, ?_⟩
    apply Set.eq_univ_of_subset (Set.union_subset_union hsub hsub₀)
    exact B_union_univ_of_lt hlt hs₀_lt
  have hs_eq : s = s₀ := by
    apply List.ext_getElem hs_eq_len
    intro i h₁ h₂
    exact hP_compat hPs ⟨W₀, hW₀, k₀, hsub₀⟩ h₁ h₂
  have hr_lt : r < k := by
    simpa [x, hs_eq_len] using hx_lt
  refine ⟨W, hWU, ?_⟩
  rw [← hs_eq]
  exact (B_mono (le_of_lt hr_lt)).trans hsub

private lemma sFin_fam : SFin fam := by
  intro U hU
  by_cases htwo : ∃ n₀, ∃ W₁ ∈ U n₀, ∃ W₂ ∈ U n₀, W₁ ∪ W₂ = Set.univ
  · rcases htwo with ⟨n₀, W₁, hW₁, W₂, hW₂, hcov⟩
    refine ⟨fun n => if n = n₀ then {W₁, W₂} else ∅, ?_, ?_⟩
    · intro n
      by_cases hn : n = n₀
      · subst hn
        simp only [ite_true]
        refine ⟨?_, (Set.finite_singleton W₂).insert W₁⟩
        rintro T (rfl | rfl)
        · exact hW₁
        · exact hW₂
      · simp only [if_neg hn]
        exact ⟨Set.empty_subset _, Set.finite_empty⟩
    · apply Set.eq_univ_iff_forall.mpr
      intro x
      have hx : x ∈ W₁ ∪ W₂ := by rw [hcov]; trivial
      rcases hx with hx₁ | hx₂
      · exact ⟨W₁, Set.mem_iUnion.mpr ⟨n₀, by simp⟩, hx₁⟩
      · exact ⟨W₂, Set.mem_iUnion.mpr ⟨n₀, by simp⟩, hx₂⟩
  · have hall : ∀ n, ∃ s : List ℕ, ∀ r : ℕ, ∃ W ∈ U n, B s r ⊆ W := by
      intro n
      rcases cover_dichotomy (hU n) with h | h
      · exact absurd ⟨n, h⟩ htwo
      · exact h
    let s : ℕ → List ℕ := fun n => Classical.choose (hall n)
    have hs : ∀ n r, ∃ W ∈ U n, B (s n) r ⊆ W := fun n => Classical.choose_spec (hall n)
    by_cases hne : ∃ n₁ n₂, s n₁ ≠ s n₂
    · rcases hne with ⟨n₁, n₂, hdiff⟩
      have hpair : ∃ m₁ m₂, ∃ W₁ ∈ U m₁, ∃ W₂ ∈ U m₂, W₁ ∪ W₂ = Set.univ := by
        by_cases hidx : ∃ i : ℕ, ∃ (h₁ : i < (s n₁).length) (h₂ : i < (s n₂).length),
            (s n₁)[i] ≠ (s n₂)[i]
        · rcases hidx with ⟨i, h₁, h₂, hne_i⟩
          rcases hs n₁ 0 with ⟨W₁, hW₁, hsub₁⟩
          rcases hs n₂ 0 with ⟨W₂, hW₂, hsub₂⟩
          refine ⟨n₁, n₂, W₁, hW₁, W₂, hW₂, ?_⟩
          apply Set.eq_univ_of_subset (Set.union_subset_union hsub₁ hsub₂)
          exact B_union_univ_of_diff h₁ h₂ hne_i
        · have hlen_ne : (s n₁).length ≠ (s n₂).length := by
            intro hlen
            apply hdiff
            apply List.ext_getElem hlen
            intro i h₁ h₂
            by_contra hne_i
            exact hidx ⟨i, h₁, h₂, hne_i⟩
          rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
          · rcases hs n₁ ((s n₂)[(s n₁).length]'hlt + 1) with ⟨W₁, hW₁, hsub₁⟩
            rcases hs n₂ 0 with ⟨W₂, hW₂, hsub₂⟩
            refine ⟨n₁, n₂, W₁, hW₁, W₂, hW₂, ?_⟩
            apply Set.eq_univ_of_subset (Set.union_subset_union hsub₁ hsub₂)
            exact B_union_univ_of_lt hlt (Nat.lt_succ_self _)
          · rcases hs n₂ ((s n₁)[(s n₂).length]'hgt + 1) with ⟨W₂, hW₂, hsub₂⟩
            rcases hs n₁ 0 with ⟨W₁, hW₁, hsub₁⟩
            refine ⟨n₂, n₁, W₂, hW₂, W₁, hW₁, ?_⟩
            apply Set.eq_univ_of_subset (Set.union_subset_union hsub₂ hsub₁)
            exact B_union_univ_of_lt hgt (Nat.lt_succ_self _)
      rcases hpair with ⟨m₁, m₂, W₁, hW₁, W₂, hW₂, hcov⟩
      refine ⟨fun n => (if n = m₁ then {W₁} else ∅) ∪ (if n = m₂ then {W₂} else ∅), ?_, ?_⟩
      · intro n
        refine ⟨?_, ?_⟩
        · rintro T (hT | hT)
          · by_cases hn : n = m₁
            · subst hn
              simp only [ite_true, Set.mem_singleton_iff] at hT
              exact hT ▸ hW₁
            · simp only [if_neg hn, Set.mem_empty_iff_false] at hT
          · by_cases hn : n = m₂
            · subst hn
              simp only [ite_true, Set.mem_singleton_iff] at hT
              exact hT ▸ hW₂
            · simp only [if_neg hn, Set.mem_empty_iff_false] at hT
        · apply Set.Finite.union
          · by_cases hn : n = m₁
            · simp [hn]
            · simp [hn]
          · by_cases hn : n = m₂
            · simp [hn]
            · simp [hn]
      · apply Set.eq_univ_iff_forall.mpr
        intro x
        have hx : x ∈ W₁ ∪ W₂ := by rw [hcov]; trivial
        rcases hx with hx₁ | hx₂
        · exact ⟨W₁, Set.mem_iUnion.mpr ⟨m₁, Or.inl (by simp)⟩, hx₁⟩
        · exact ⟨W₂, Set.mem_iUnion.mpr ⟨m₂, Or.inr (by simp)⟩, hx₂⟩
    · push Not at hne
      let W : ℕ → Set (ℕ → ℕ) := fun n => Classical.choose (hs n n)
      have hW_mem : ∀ n, W n ∈ U n := fun n => (Classical.choose_spec (hs n n)).1
      have hW_sub : ∀ n, B (s 0) n ⊆ W n := fun n => by
        rw [← hne n 0]
        exact (Classical.choose_spec (hs n n)).2
      refine ⟨fun n => {W n}, fun n => ⟨Set.singleton_subset_iff.mpr (hW_mem n), Set.finite_singleton _⟩, ?_⟩
      apply Set.eq_univ_iff_forall.mpr
      intro x
      let n := x (s 0).length + 1
      have hxB : x ∈ B (s 0) n := Or.inr (Nat.lt_succ_self _)
      exact ⟨W n, Set.mem_iUnion.mpr ⟨n, rfl⟩, hW_sub n hxB⟩

end Mo379594Proof

theorem OMA.solution : type_of% @OMA.S_mo_379594.main :=
  ⟨ℕ → ℕ, Mo379594Proof.fam, Mo379594Proof.fam_sUnion_closed,
    Mo379594Proof.oneWins_fam, Mo379594Proof.sFin_fam⟩
