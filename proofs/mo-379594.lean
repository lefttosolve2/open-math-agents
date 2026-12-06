import OMAStatements.S_mo_379594

/-!
# Proof of MathOverflow 379594 (Menger property vs. Menger game without finite intersections)

We take `X = ℕ → ℕ` and let `A` be the family of arbitrary unions of the basic sets
`B p k = {x | (∃ i < p.length, x i ≠ p[i]) ∨ x p.length < k}` for `p : List ℕ`, `k : ℕ`.
- `A` is closed under arbitrary unions by definition.
- Player ONE has a winning strategy `strategy` in `G_fin(A, A)`: at inning `n`, ONE plays
  `{B (p n) k | k : ℕ}` along the branch `p n` extended strictly above every witness `k`
  appearing in TWO's previous finite moves `V 0, ..., V (n - 1)`, so the limit sequence `y`
  avoids `⋃₀ (⋃ n, V n)`.
- `X` satisfies `S_fin(A, A)`: for every cover `U` by sets in `A`, the tree `Bad U` of
  prefixes whose cylinders have no finite subcover in `U` is a finite prefix-comparable chain,
  so every `p ∈ Bad U` has a single set in `U` covering `(Cyl p)ᶜ`. Given a sequence
  `U 0, U 1, ...` of covers, either some `[] ∉ Bad (U n)`, or two maximal bad prefixes are
  incomparable, or all maximal bad prefixes lie on a branch and are handled by bounded-length
  pigeonhole or unbounded-length limit coverage.
-/

namespace OMA.P_mo_379594

open OMA.S_mo_379594 Classical

private def Cyl (p : List ℕ) : Set (ℕ → ℕ) :=
  {x | ∀ i (hi : i < p.length), x i = p[i]}

private def B (p : List ℕ) (k : ℕ) : Set (ℕ → ℕ) :=
  {x | (∃ i, ∃ _ : i < p.length, x i ≠ p[i]) ∨ x p.length < k}

private def A : Set (Set (ℕ → ℕ)) :=
  {S | ∀ x ∈ S, ∃ p k, x ∈ B p k ∧ B p k ⊆ S}

private lemma A_sUnion : ∀ S : Set (Set (ℕ → ℕ)), S ⊆ A → ⋃₀ S ∈ A := by
  intro S hS x ⟨T, hT, hxT⟩
  rcases hS hT x hxT with ⟨p, k, hxp, hpk⟩
  exact ⟨p, k, hxp, fun z hz => ⟨T, hT, hpk hz⟩⟩

private lemma B_mem_A (p : List ℕ) (k : ℕ) : B p k ∈ A :=
  fun _ hx => ⟨p, k, hx, Set.Subset.rfl⟩

private lemma not_mem_cyl_iff {p : List ℕ} {x : ℕ → ℕ} :
    x ∉ Cyl p ↔ ∃ i, ∃ _ : i < p.length, x i ≠ p[i] := by
  simp [Cyl]

private noncomputable def witnessK (p : List ℕ) (S : Set (ℕ → ℕ)) : ℕ :=
  if h : ∃ k, S = B p k then Classical.choose h else 0

private noncomputable def stepPrefix (p : List ℕ) (V : Set (Set (ℕ → ℕ))) : List ℕ :=
  if hV : V.Finite then
    p ++ [1 + hV.toFinset.sup (witnessK p)]
  else
    p ++ [0]

private noncomputable def playPrefix (l : List (Set (Set (ℕ → ℕ)))) : List ℕ :=
  l.foldl stepPrefix []

private noncomputable def strategy (l : List (Set (Set (ℕ → ℕ)))) : Set (Set (ℕ → ℕ)) :=
  Set.range (fun k => B (playPrefix l) k)

private lemma stepPrefix_length (p : List ℕ) (V : Set (Set (ℕ → ℕ))) :
    (stepPrefix p V).length = p.length + 1 := by
  by_cases hV : V.Finite <;> simp [stepPrefix, hV]

private lemma playPrefix_length (l : List (Set (Set (ℕ → ℕ)))) :
    (playPrefix l).length = l.length := by
  unfold playPrefix
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepPrefix_length, ih,
      List.length_append, List.length_singleton]

private lemma playPrefix_snoc (V : ℕ → Set (Set (ℕ → ℕ))) (n : ℕ) :
    playPrefix ((List.range (n + 1)).map V) =
      stepPrefix (playPrefix ((List.range n).map V)) (V n) := by
  unfold playPrefix
  rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private lemma stepPrefix_getElem_lt {p : List ℕ} {V : Set (Set (ℕ → ℕ))} {i : ℕ}
    (hi : i < p.length) :
    (stepPrefix p V)[i]'(by rw [stepPrefix_length]; omega) = p[i] := by
  by_cases hV : V.Finite
  · simp [stepPrefix, hV, List.getElem_append_left hi]
  · simp [stepPrefix, hV, List.getElem_append_left hi]

private lemma strategy_isCover (l : List (Set (Set (ℕ → ℕ)))) : IsCover A (strategy l) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact B_mem_A _ k
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    refine ⟨B (playPrefix l) (x (playPrefix l).length + 1), ⟨_, rfl⟩, ?_⟩
    exact Or.inr (Nat.lt_succ_self _)

private lemma oneWins_A : OneWins A := by
  refine ⟨strategy, strategy_isCover, ?_⟩
  intro V hV hcov
  let y : ℕ → ℕ := fun i =>
    (playPrefix ((List.range (i + 1)).map V))[i]'(by rw [playPrefix_length]; simp)
  have hy_prefix : ∀ n i (hi : i < n),
      (playPrefix ((List.range n).map V))[i]'(by rw [playPrefix_length]; simp [hi]) = y i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      by_cases hin : i = n
      · subst hin
        rfl
      · have hi' : i < n := by omega
        have hlen : i < (playPrefix ((List.range n).map V)).length := by
          rw [playPrefix_length]; simp [hi']
        have heq := stepPrefix_getElem_lt (V := V n) hlen
        simpa [playPrefix_snoc, ih i hi'] using heq
  have hy_mem : y ∈ ⋃₀ (⋃ n, V n) := by rw [hcov]; trivial
  rcases hy_mem with ⟨S, hS, hyS⟩
  rw [Set.mem_iUnion] at hS
  rcases hS with ⟨n, hSV⟩
  have hsub := (hV n).1 hSV
  have hfin := (hV n).2
  rcases hsub with ⟨k, hk⟩
  have hk_ex : ∃ m, S = B (playPrefix ((List.range n).map V)) m := ⟨k, hk.symm⟩
  let k' := witnessK (playPrefix ((List.range n).map V)) S
  have hSk' : S = B (playPrefix ((List.range n).map V)) k' := by
    dsimp [k', witnessK]
    rw [dif_pos hk_ex]
    exact Classical.choose_spec hk_ex
  have hk'_le : k' ≤ hfin.toFinset.sup (witnessK (playPrefix ((List.range n).map V))) :=
    Finset.le_sup (f := witnessK (playPrefix ((List.range n).map V)))
      (hfin.mem_toFinset.mpr hSV)
  have hyn : y n = 1 + hfin.toFinset.sup (witnessK (playPrefix ((List.range n).map V))) := by
    have hsnoc : playPrefix ((List.range (n + 1)).map V) =
        playPrefix ((List.range n).map V) ++
          [1 + hfin.toFinset.sup (witnessK (playPrefix ((List.range n).map V)))] := by
      rw [playPrefix_snoc]
      simp [stepPrefix, hfin]
    have hlen : (playPrefix ((List.range n).map V)).length = n := by
      rw [playPrefix_length]; simp
    dsimp [y]
    simp_rw [hsnoc]
    simp [hlen]
  rw [hSk'] at hyS
  rcases hyS with ⟨i, hi, hne⟩ | hlt
  · rw [playPrefix_length, List.length_map, List.length_range] at hi
    exact hne (hy_prefix n i hi).symm
  · rw [playPrefix_length, List.length_map, List.length_range] at hlt
    omega

private def FinitelyCovered (U : Set (Set (ℕ → ℕ))) (S : Set (ℕ → ℕ)) : Prop :=
  ∃ F ⊆ U, F.Finite ∧ S ⊆ ⋃₀ F

private def Bad (U : Set (Set (ℕ → ℕ))) : Set (List ℕ) :=
  {p | ¬ FinitelyCovered U (Cyl p)}

private def Agrees (p q : List ℕ) : Prop :=
  ∀ i (hp : i < p.length) (hq : i < q.length), p[i] = q[i]

private lemma agrees_symm {p q : List ℕ} (h : Agrees p q) : Agrees q p :=
  fun i hq hp => (h i hp hq).symm

private lemma cyl_mono {p q : List ℕ} (hle : p.length ≤ q.length) (hag : Agrees p q) :
    Cyl q ⊆ Cyl p := by
  intro x hx i hi
  have hiq : i < q.length := lt_of_lt_of_le hi hle
  rw [hx i hiq, hag i hi hiq]

private lemma finitelyCovered_mono {U : Set (Set (ℕ → ℕ))} {S T : Set (ℕ → ℕ)}
    (hsub : T ⊆ S) (hcov : FinitelyCovered U S) : FinitelyCovered U T := by
  rcases hcov with ⟨F, hFU, hFfin, hSF⟩
  exact ⟨F, hFU, hFfin, Set.Subset.trans hsub hSF⟩

private lemma bad_prefix_extend {U : Set (Set (ℕ → ℕ))} (hU : IsCover A U)
    {p : List ℕ} (hp : p ∈ Bad U) :
    ∃ q k S, S ∈ U ∧ B q k ⊆ S ∧ p.length ≤ q.length ∧ Agrees p q := by
  let xp : ℕ → ℕ := fun i => if h : i < p.length then p[i] else 0
  have hxp_cyl : xp ∈ Cyl p := fun i hi => by simp [xp, hi]
  have hxp_U : xp ∈ ⋃₀ U := by rw [hU.2]; trivial
  rcases hxp_U with ⟨S, hSU, hxS⟩
  rcases hU.1 hSU xp hxS with ⟨q, k, hxq, hqkS⟩
  have hlen : p.length ≤ q.length := by
    by_contra hlt
    have hqlt : q.length < p.length := Nat.lt_of_not_le hlt
    apply hp
    refine ⟨{S}, Set.singleton_subset_iff.mpr hSU, Set.finite_singleton S, ?_⟩
    rw [Set.sUnion_singleton]
    intro z hz
    apply hqkS
    rcases hxq with ⟨i, hi, hne⟩ | hlt_k
    · refine Or.inl ⟨i, hi, ?_⟩
      have hip : i < p.length := lt_trans hi hqlt
      rw [hz i hip]
      simpa [xp, hip] using hne
    · refine Or.inr ?_
      rw [hz q.length hqlt]
      simpa [xp, hqlt] using hlt_k
  have hag : Agrees p q := by
    intro i hip hiq
    by_contra hne
    apply hp
    refine ⟨{S}, Set.singleton_subset_iff.mpr hSU, Set.finite_singleton S, ?_⟩
    rw [Set.sUnion_singleton]
    intro z hz
    apply hqkS
    refine Or.inl ⟨i, hiq, ?_⟩
    rw [hz i hip]
    exact hne
  exact ⟨q, k, S, hSU, hqkS, hlen, hag⟩

private lemma cover_compl_of_bad {U : Set (Set (ℕ → ℕ))} (hU : IsCover A U)
    {p : List ℕ} (hp : p ∈ Bad U) :
    ∃ S ∈ U, (Cyl p)ᶜ ⊆ S := by
  rcases bad_prefix_extend hU hp with ⟨q, k, S, hSU, hqkS, hlen, hag⟩
  refine ⟨S, hSU, fun z hz => hqkS ?_⟩
  rcases not_mem_cyl_iff.mp hz with ⟨i, hi, hne⟩
  have hiq : i < q.length := lt_of_lt_of_le hi hlen
  refine Or.inl ⟨i, hiq, ?_⟩
  rw [← hag i hi hiq]
  exact hne

private lemma bad_agrees {U : Set (Set (ℕ → ℕ))} (hU : IsCover A U)
    {p q : List ℕ} (hp : p ∈ Bad U) (hq : q ∈ Bad U) : Agrees p q := by
  intro i hip hiq
  by_contra hne
  rcases cover_compl_of_bad hU hq with ⟨S, hSU, hSc⟩
  apply hp
  refine ⟨{S}, Set.singleton_subset_iff.mpr hSU, Set.finite_singleton S, ?_⟩
  rw [Set.sUnion_singleton]
  intro z hz
  apply hSc
  rw [Set.mem_compl_iff, not_mem_cyl_iff]
  exact ⟨i, hiq, by rw [hz i hip]; exact hne⟩

private lemma bad_eq_of_length_eq {U : Set (Set (ℕ → ℕ))} (hU : IsCover A U)
    {p q : List ℕ} (hp : p ∈ Bad U) (hq : q ∈ Bad U) (hlen : p.length = q.length) :
    p = q :=
  List.ext_getElem hlen fun i h1 h2 => bad_agrees hU hp hq i h1 h2

private lemma bad_finite {U : Set (Set (ℕ → ℕ))} (hU : IsCover A U) : (Bad U).Finite := by
  by_contra hinf
  have hinf' : (Bad U).Infinite := hinf
  have hunb : ∀ m : ℕ, ∃ p ∈ Bad U, m < p.length := by
    intro m
    by_contra hle
    push Not at hle
    have hinj : Set.InjOn List.length (Bad U) :=
      fun p hp q hq hlen => bad_eq_of_length_eq hU hp hq hlen
    have himg_sub : List.length '' Bad U ⊆ Set.Iic m := by
      rintro d ⟨p, hp, rfl⟩
      exact hle p hp
    have himg_fin : (List.length '' Bad U).Finite := (Set.finite_Iic m).subset himg_sub
    exact hinf' (himg_fin.of_finite_image hinj)
  let y : ℕ → ℕ := fun i =>
    let p := Classical.choose (hunb i)
    p[i]'(Classical.choose_spec (hunb i)).2
  have hy_eq : ∀ p ∈ Bad U, ∀ i (hi : i < p.length), y i = p[i] := by
    intro p hp i hi
    let q := Classical.choose (hunb i)
    have hq : q ∈ Bad U := (Classical.choose_spec (hunb i)).1
    have hiq : i < q.length := (Classical.choose_spec (hunb i)).2
    exact bad_agrees hU hq hp i hiq hi
  have hy_U : y ∈ ⋃₀ U := by rw [hU.2]; trivial
  rcases hy_U with ⟨S, hSU, hyS⟩
  rcases hU.1 hSU y hyS with ⟨q, k, hyq, hqkS⟩
  rcases hunb q.length with ⟨p, hpBad, hp_gt⟩
  apply hpBad
  refine ⟨{S}, Set.singleton_subset_iff.mpr hSU, Set.finite_singleton S, ?_⟩
  rw [Set.sUnion_singleton]
  intro z hz
  apply hqkS
  rcases hyq with ⟨i, hi, hne⟩ | hlt
  · refine Or.inl ⟨i, hi, ?_⟩
    have hip : i < p.length := lt_trans hi hp_gt
    rw [hz i hip, ← hy_eq p hpBad i hip]
    exact hne
  · refine Or.inr ?_
    rw [hz q.length hp_gt, ← hy_eq p hpBad q.length hp_gt]
    exact hlt

private lemma max_bad_of_zero_mem {U : Set (Set (ℕ → ℕ))} (hU : IsCover A U)
    (h0 : [] ∈ Bad U) :
    ∃ p ∈ Bad U, (∀ q ∈ Bad U, q.length ≤ p.length) ∧
      (∃ S ∈ U, (Cyl p)ᶜ ⊆ S) ∧
      (∀ k, FinitelyCovered U (Cyl (p ++ [k]))) := by
  have hfin : (Bad U).Finite := bad_finite hU
  let S_len := hfin.toFinset.image List.length
  have hne : S_len.Nonempty := ⟨0, Finset.mem_image.mpr ⟨[], hfin.mem_toFinset.mpr h0, rfl⟩⟩
  let m := S_len.max' hne
  have hm : m ∈ S_len := Finset.max'_mem S_len hne
  rcases Finset.mem_image.mp hm with ⟨p, hp_fs, hplen⟩
  have hp : p ∈ Bad U := hfin.mem_toFinset.mp hp_fs
  have hmax : ∀ q ∈ Bad U, q.length ≤ p.length := by
    intro q hq
    rw [hplen]
    exact Finset.le_max' S_len q.length (Finset.mem_image.mpr ⟨q, hfin.mem_toFinset.mpr hq, rfl⟩)
  refine ⟨p, hp, hmax, cover_compl_of_bad hU hp, ?_⟩
  intro k
  by_contra hbad
  have hle := hmax (p ++ [k]) hbad
  simp at hle

private noncomputable def seqFrom (T : Set ℕ) (hT : T.Infinite) : ℕ → ℕ
  | 0 => Nat.find hT.nonempty
  | k + 1 => Nat.find (hT.exists_gt (seqFrom T hT k))

private lemma seqFrom_mem {T : Set ℕ} (hT : T.Infinite) (k : ℕ) : seqFrom T hT k ∈ T := by
  cases k with
  | zero => exact Nat.find_spec hT.nonempty
  | succ k => exact (Nat.find_spec (hT.exists_gt (seqFrom T hT k))).1

private lemma seqFrom_strictMono {T : Set ℕ} (hT : T.Infinite) : StrictMono (seqFrom T hT) := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact (Nat.find_spec (hT.exists_gt (seqFrom T hT k))).2

private lemma sFin_A : SFin A := by
  intro U hU
  classical
  by_cases hzero : ∃ n, [] ∉ Bad (U n)
  · rcases hzero with ⟨n0, hn0⟩
    have hcov0 : FinitelyCovered (U n0) (Cyl []) := by simpa [Bad] using hn0
    rcases hcov0 with ⟨F0, hF0U, hF0fin, hF0cov⟩
    refine ⟨fun n => if n = n0 then F0 else ∅, ?_, ?_⟩
    · intro n
      dsimp only
      split_ifs with h
      · subst h; exact ⟨hF0U, hF0fin⟩
      · exact ⟨Set.empty_subset _, Set.finite_empty⟩
    · ext x
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      have hx : x ∈ Cyl [] := fun i hi => by simp at hi
      rcases hF0cov hx with ⟨S, hSF0, hxS⟩
      exact ⟨S, Set.mem_iUnion.mpr ⟨n0, by simp [hSF0]⟩, hxS⟩
  · push Not at hzero
    have hdata : ∀ n, ∃ p ∈ Bad (U n),
        (∀ q ∈ Bad (U n), q.length ≤ p.length) ∧
        (∃ S ∈ U n, (Cyl p)ᶜ ⊆ S) ∧
        (∀ k, FinitelyCovered (U n) (Cyl (p ++ [k]))) :=
      fun n => max_bad_of_zero_mem (hU n) (hzero n)
    let p : ℕ → List ℕ := fun n => Classical.choose (hdata n)
    have hp_bad : ∀ n, p n ∈ Bad (U n) := fun n => (Classical.choose_spec (hdata n)).1
    have hp_compl : ∀ n, ∃ S ∈ U n, (Cyl (p n))ᶜ ⊆ S :=
      fun n => (Classical.choose_spec (hdata n)).2.2.1
    have hp_succ : ∀ n k, FinitelyCovered (U n) (Cyl (p n ++ [k])) :=
      fun n k => (Classical.choose_spec (hdata n)).2.2.2 k
    let Scomp : ℕ → Set (ℕ → ℕ) := fun n => Classical.choose (hp_compl n)
    have hScomp_mem : ∀ n, Scomp n ∈ U n := fun n => (Classical.choose_spec (hp_compl n)).1
    have hScomp_sub : ∀ n, (Cyl (p n))ᶜ ⊆ Scomp n := fun n => (Classical.choose_spec (hp_compl n)).2
    by_cases hcomp : ∃ n1 n2, ¬ Agrees (p n1) (p n2)
    · rcases hcomp with ⟨n1, n2, hdis⟩
      have hdis' : ∃ i, ∃ (h1 : i < (p n1).length) (h2 : i < (p n2).length),
          (p n1)[i] ≠ (p n2)[i] := by
        by_contra hno
        apply hdis
        intro i h1 h2
        by_contra hne
        exact hno ⟨i, h1, h2, hne⟩
      rcases hdis' with ⟨i, h1, h2, hne⟩
      refine ⟨fun n => if n = n1 then {Scomp n1} else if n = n2 then {Scomp n2} else ∅,
        ?_, ?_⟩
      · intro n
        by_cases h1n : n = n1
        · subst h1n; simp [hScomp_mem n]
        · by_cases h2n : n = n2
          · subst h2n; simp [h1n, hScomp_mem n]
          · simp [h1n, h2n]
      · ext x
        simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
        by_cases hx1 : x ∈ Cyl (p n1)
        · have hx2 : x ∉ Cyl (p n2) := by
            intro hxc
            exact hne (by rw [← hx1 i h1, ← hxc i h2])
          have hmem : Scomp n2 ∈ ⋃ n,
              (if n = n1 then {Scomp n1} else if n = n2 then {Scomp n2} else ∅) := by
            refine Set.mem_iUnion.mpr ⟨n2, ?_⟩
            by_cases hn21 : n2 = n1
            · rw [if_pos hn21, hn21]; simp
            · rw [if_neg hn21, if_pos rfl]; simp
          exact ⟨Scomp n2, hmem, hScomp_sub n2 hx2⟩
        · have hmem : Scomp n1 ∈ ⋃ n,
              (if n = n1 then {Scomp n1} else if n = n2 then {Scomp n2} else ∅) :=
            Set.mem_iUnion.mpr ⟨n1, by simp⟩
          exact ⟨Scomp n1, hmem, hScomp_sub n1 hx1⟩
    · push Not at hcomp
      by_cases hbdd : ∃ M : ℕ, ∀ n, (p n).length ≤ M
      · rcases hbdd with ⟨M, hM⟩
        have hinf_fib : ∃ d < M + 1, Set.Infinite {n | (p n).length = d} := by
          by_contra hno
          push Not at hno
          have hfin_set : ∀ d ∈ Finset.range (M + 1), Set.Finite {n | (p n).length = d} :=
            fun d hd => hno d (Finset.mem_range.mp hd)
          have hunion_fin : (⋃ d ∈ Finset.range (M + 1), {n | (p n).length = d}).Finite :=
            (Finset.range (M + 1)).finite_toSet.biUnion hfin_set
          have huniv : (⋃ d ∈ Finset.range (M + 1), {n | (p n).length = d}) = Set.univ := by
            ext n
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range, exists_prop,
              Set.mem_univ, iff_true]
            exact ⟨(p n).length, Nat.lt_succ_of_le (hM n), rfl⟩
          rw [huniv] at hunion_fin
          exact Set.infinite_univ hunion_fin
        rcases hinf_fib with ⟨d, _, hd_inf⟩
        let idx : ℕ → ℕ := seqFrom {n | (p n).length = d} hd_inf
        have hidx_mem : ∀ k, idx k ∈ {n | (p n).length = d} := seqFrom_mem hd_inf
        have hidx_strict : StrictMono idx := seqFrom_strictMono hd_inf
        have hidx_inj : idx.Injective := hidx_strict.injective
        let p0 := p (idx 0)
        have hp_eq : ∀ k, p (idx k) = p0 := by
          intro k
          have hlen_k : (p (idx k)).length = d := hidx_mem k
          have hlen_0 : p0.length = d := hidx_mem 0
          exact List.ext_getElem (hlen_k.trans hlen_0.symm) fun i h1 h2 =>
            hcomp (idx k) (idx 0) i h1 h2
        let Fk : ℕ → Set (Set (ℕ → ℕ)) := fun k =>
          Classical.choose (hp_succ (idx k) k)
        have hFk_sub : ∀ k, Fk k ⊆ U (idx k) :=
          fun k => (Classical.choose_spec (hp_succ (idx k) k)).1
        have hFk_fin : ∀ k, (Fk k).Finite :=
          fun k => (Classical.choose_spec (hp_succ (idx k) k)).2.1
        have hFk_cov : ∀ k, Cyl (p (idx k) ++ [k]) ⊆ ⋃₀ Fk k :=
          fun k => (Classical.choose_spec (hp_succ (idx k) k)).2.2
        let V : ℕ → Set (Set (ℕ → ℕ)) := fun n =>
          @dite _ (∃ k, idx k = n) (Classical.propDecidable _)
            (fun h => insert (Scomp n) (Fk (Classical.choose h)))
            (fun _ => ∅)
        refine ⟨V, ?_, ?_⟩
        · intro n
          dsimp [V]
          by_cases h : ∃ k, idx k = n
          · rw [dif_pos h]
            refine ⟨?_, (hFk_fin _).insert _⟩
            have hsub_m : Fk (Classical.choose h) ⊆ U (idx (Classical.choose h)) := hFk_sub _
            rw [Classical.choose_spec h] at hsub_m
            exact Set.insert_subset_iff.mpr ⟨hScomp_mem n, hsub_m⟩
          · rw [dif_neg h]
            exact ⟨Set.empty_subset _, Set.finite_empty⟩
        · ext x
          simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
          by_cases hx0 : x ∈ Cyl p0
          · let k := x p0.length
            have hxk : x ∈ Cyl (p (idx k) ++ [k]) := by
              rw [hp_eq k]
              intro i hi
              rw [List.length_append, List.length_singleton] at hi
              by_cases hilt : i < p0.length
              · rw [List.getElem_append_left hilt]
                exact hx0 i hilt
              · have hieq : i = p0.length := by omega
                subst hieq
                simp [k]
            rcases hFk_cov k hxk with ⟨S, hSFk, hxS⟩
            have hSV : S ∈ V (idx k) := by
              dsimp [V]
              have hex : ∃ m, idx m = idx k := ⟨k, rfl⟩
              rw [dif_pos hex]
              have hk : Classical.choose hex = k := hidx_inj (Classical.choose_spec hex)
              rw [hk]
              exact Set.mem_insert_of_mem _ hSFk
            exact ⟨S, Set.mem_iUnion.mpr ⟨idx k, hSV⟩, hxS⟩
          · have hSV : Scomp (idx 0) ∈ V (idx 0) := by
              dsimp [V]
              rw [dif_pos ⟨0, rfl⟩]
              exact Set.mem_insert _ _
            exact ⟨Scomp (idx 0), Set.mem_iUnion.mpr ⟨idx 0, hSV⟩, hScomp_sub (idx 0) hx0⟩
      · push Not at hbdd
        let y : ℕ → ℕ := fun i =>
          let n := Classical.choose (hbdd i)
          (p n)[i]'(Classical.choose_spec (hbdd i))
        have hy_eq : ∀ n i (hi : i < (p n).length), y i = (p n)[i] := by
          intro n i hi
          let m := Classical.choose (hbdd i)
          have him : i < (p m).length := Classical.choose_spec (hbdd i)
          exact hcomp m n i him hi
        have hy_U : y ∈ ⋃₀ (U 0) := by rw [(hU 0).2]; trivial
        rcases hy_U with ⟨Sstar, hSstarU, hySstar⟩
        let V : ℕ → Set (Set (ℕ → ℕ)) := fun n =>
          if n = 0 then {Sstar, Scomp 0} else {Scomp n}
        refine ⟨V, ?_, ?_⟩
        · intro n
          dsimp [V]
          split_ifs with h
          · subst h
            exact ⟨by simp [Set.insert_subset_iff, hSstarU, hScomp_mem 0],
              (Set.finite_singleton _).insert _⟩
          · exact ⟨Set.singleton_subset_iff.mpr (hScomp_mem n), Set.finite_singleton _⟩
        · ext x
          simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
          by_cases hxy : x = y
          · subst hxy
            have hSV : Sstar ∈ V 0 := by simp [V]
            exact ⟨Sstar, Set.mem_iUnion.mpr ⟨0, hSV⟩, hySstar⟩
          · have hne : ∃ i, x i ≠ y i := by
              by_contra hno
              push Not at hno
              exact hxy (funext hno)
            rcases hne with ⟨i, hine⟩
            rcases hbdd i with ⟨n, hin⟩
            have hx_not : x ∉ Cyl (p n) := by
              intro hxc
              exact hine (by rw [hxc i hin, hy_eq n i hin])
            have hSV : Scomp n ∈ V n := by
              dsimp [V]
              split_ifs with hn
              · subst hn; simp
              · simp
            exact ⟨Scomp n, Set.mem_iUnion.mpr ⟨n, hSV⟩, hScomp_sub n hx_not⟩

end OMA.P_mo_379594

theorem OMA.solution : type_of% @OMA.S_mo_379594.main :=
  ⟨ℕ → ℕ, OMA.P_mo_379594.A, OMA.P_mo_379594.A_sUnion,
    OMA.P_mo_379594.oneWins_A, OMA.P_mo_379594.sFin_A⟩
