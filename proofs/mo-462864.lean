import OMAStatements.S_mo_462864
import Mathlib.Analysis.Normed.Module.HahnBanach

open OMA.S_mo_462864

private lemma prefixSeq_length (n : ℕ → ℕ) (k : ℕ) : (prefixSeq n k).length = k + 1 := by
  induction k with
  | zero => simp [prefixSeq]
  | succ k ih => simp [prefixSeq, ih]

private lemma prefixSeq_getLast? (n : ℕ → ℕ) (k : ℕ) : (prefixSeq n k).getLast? = some (n k) := by
  cases k with
  | zero => simp [prefixSeq]
  | succ k => simp [prefixSeq]

private lemma isWeaklyNull_shift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → X} (hx : IsWeaklyNull x) (c : ℕ) :
    IsWeaklyNull (fun k => x (c + k)) := by
  intro f
  have hshift : Filter.Tendsto (fun k : ℕ => c + k) Filter.atTop Filter.atTop := by
    simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat c
  exact (hx f).comp hshift

private lemma isWeaklyNull_comp_strictMono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → X} (hx : IsWeaklyNull x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsWeaklyNull (fun k => x (φ k)) := by
  intro f
  exact (hx f).comp hφ.tendsto_atTop

private lemma isWeaklyNull_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → X} (hx : IsWeaklyNull x) (c : ℝ) :
    IsWeaklyNull (fun k => c • x k) := by
  intro f
  have h : (fun k => f (c • x k)) = fun k => c * f (x k) := by
    funext k
    exact map_smul f c (x k)
  rw [h]
  simpa using (hx f).const_mul c

private lemma isWeaklyNull_comp_clm {W X : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : W →L[ℝ] X) {w : ℕ → W} (hw : IsWeaklyNull w) :
    IsWeaklyNull (fun n => R (w n)) := by
  intro f
  exact hw (f.comp R)

private lemma hasArrayProp_imp_hasSeqProp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : (ℕ → Y) → Prop} {T : X →L[ℝ] Y}
    (harr : HasArrayProp C T) : HasSeqProp C T := by
  intro x hx
  have hwa : IsWeaklyNullArray (fun _ : ℕ => x) := fun _ => hx
  obtain ⟨n, hn, hC⟩ := harr (fun _ : ℕ => x) hwa
  exact ⟨n, hn, hC⟩

private lemma hasTreeProp_imp_hasArrayProp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : (ℕ → Y) → Prop} {T : X →L[ℝ] Y}
    (htree : HasTreeProp C T) : HasArrayProp C T := by
  intro x hx
  let tree : List ℕ → X := fun t =>
    match t.getLast? with
    | none => 0
    | some m => x (t.length - 1) m
  have hwt : IsWeaklyNullTree tree := by
    intro t _
    have hfun : (fun k => tree (t ++ [nextBound t + k])) = fun k => x t.length (nextBound t + k) := by
      funext k
      simp [tree]
    rw [hfun]
    exact isWeaklyNull_shift (hx t.length) (nextBound t)
  obtain ⟨n, hn, hC⟩ := htree tree hwt
  refine ⟨n, hn, ?_⟩
  have hdiag : (fun i => T (ArrayDiagonal x n i)) = fun k => T (TreeBranch tree n k) := by
    funext k
    simp [ArrayDiagonal, TreeBranch, tree, prefixSeq_getLast?, prefixSeq_length]
  rw [hdiag]
  exact hC

private lemma hasSeqProp_comp {W X Y Z : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : W →L[ℝ] X) (T : X →L[ℝ] Y) (S : Y →L[ℝ] Z)
    {CY : (ℕ → Y) → Prop} {CZ : (ℕ → Z) → Prop}
    (hCS : ∀ y : ℕ → Y, CY y → CZ (fun k => S (y k)))
    (hT : HasSeqProp CY T) : HasSeqProp CZ ((S.comp T).comp R) := by
  intro w hw
  obtain ⟨n, hn, hCY⟩ := hT (fun k => R (w k)) (isWeaklyNull_comp_clm R hw)
  exact ⟨n, hn, hCS _ hCY⟩

private lemma hasArrayProp_comp {W X Y Z : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : W →L[ℝ] X) (T : X →L[ℝ] Y) (S : Y →L[ℝ] Z)
    {CY : (ℕ → Y) → Prop} {CZ : (ℕ → Z) → Prop}
    (hCS : ∀ y : ℕ → Y, CY y → CZ (fun k => S (y k)))
    (hT : HasArrayProp CY T) : HasArrayProp CZ ((S.comp T).comp R) := by
  intro w hw
  have hwa : IsWeaklyNullArray (fun i k => R (w i k)) := fun i => isWeaklyNull_comp_clm R (hw i)
  obtain ⟨n, hn, hCY⟩ := hT (fun i k => R (w i k)) hwa
  exact ⟨n, hn, hCS _ hCY⟩

private lemma hasTreeProp_comp {W X Y Z : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (R : W →L[ℝ] X) (T : X →L[ℝ] Y) (S : Y →L[ℝ] Z)
    {CY : (ℕ → Y) → Prop} {CZ : (ℕ → Z) → Prop}
    (hCS : ∀ y : ℕ → Y, CY y → CZ (fun k => S (y k)))
    (hT : HasTreeProp CY T) : HasTreeProp CZ ((S.comp T).comp R) := by
  intro w hw
  have hwt : IsWeaklyNullTree (fun t => R (w t)) := fun t ht => isWeaklyNull_comp_clm R (hw t ht)
  obtain ⟨n, hn, hCY⟩ := hT (fun t => R (w t)) hwt
  exact ⟨n, hn, hCS _ hCY⟩

private lemma mem_lt_nextBound {t : List ℕ} (ht : t.Pairwise (· < ·)) {a : ℕ} (ha : a ∈ t) :
    a < nextBound t := by
  induction t generalizing a with
  | nil => cases ha
  | cons b l ih =>
    cases l with
    | nil =>
      simp only [List.mem_singleton] at ha
      subst ha
      simp [nextBound]
    | cons c l' =>
      have hnb : nextBound (b :: c :: l') = nextBound (c :: l') := by
        simp [nextBound, List.getLast?_cons_cons]
      rw [hnb]
      rcases List.mem_cons.mp ha with hba | ha'
      · subst hba
        have hbc : a < c := (List.pairwise_cons.mp ht).1 c (List.mem_cons_self ..)
        have hc : c < nextBound (c :: l') :=
          ih (List.pairwise_cons.mp ht).2 (List.mem_cons_self ..)
        exact lt_trans hbc hc
      · exact ih (List.pairwise_cons.mp ht).2 ha'

private lemma pairwise_append_nextBound {t : List ℕ} (ht : t.Pairwise (· < ·)) (k : ℕ) :
    (t ++ [nextBound t + k]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨ht, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  exact lt_of_lt_of_le (mem_lt_nextBound ht ha) (Nat.le_add_right _ _)

private lemma nextBound_eq_getLast_succ {t : List ℕ} (hne : t ≠ []) :
    nextBound t = t.getLast hne + 1 := by
  simp [nextBound, List.getLast?_eq_some_getLast hne]

private lemma isCompletelyContinuous_imp_hasTreeProp_normNull {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompletelyContinuous T) :
    HasTreeProp IsNormNull T := by
  intro x hx
  have hstep : ∀ (t : List ℕ) (_ : t.Pairwise (· < ·)) (m : ℕ),
      ∃ k : ℕ, ‖T (x (t ++ [nextBound t + k]))‖ < 1 / ((m : ℝ) + 1) := by
    intro t ht m
    have hlim : Filter.Tendsto (fun k => ‖T (x (t ++ [nextBound t + k]))‖) Filter.atTop (nhds 0) :=
      hT _ (hx t ht)
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (1 / ((m : ℝ) + 1)) hpos
    refine ⟨K, ?_⟩
    have hK' := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hK'
    exact hK'
  let P : (m : ℕ) → { t : List ℕ // t ≠ [] ∧ t.Pairwise (· < ·) ∧
      ‖T (x t)‖ < 1 / ((m : ℝ) + 1) } :=
    Nat.rec
      (let k₀ := Classical.choose (hstep [] List.Pairwise.nil 0)
       ⟨[] ++ [nextBound [] + k₀], by simp,
        pairwise_append_nextBound List.Pairwise.nil k₀,
        Classical.choose_spec (hstep [] List.Pairwise.nil 0)⟩)
      (fun m pm =>
        let k' := Classical.choose (hstep pm.1 pm.2.2.1 (m + 1))
        ⟨pm.1 ++ [nextBound pm.1 + k'], by simp,
         pairwise_append_nextBound pm.2.2.1 k',
         Classical.choose_spec (hstep pm.1 pm.2.2.1 (m + 1))⟩)
  let n : ℕ → ℕ := fun m => (P m).1.getLast (P m).2.1
  have hn_succ : ∀ m : ℕ, n m < n (m + 1) := by
    intro m
    have hPm : (P (m + 1)).1 =
        (P m).1 ++ [nextBound (P m).1 + Classical.choose (hstep (P m).1 (P m).2.2.1 (m + 1))] := rfl
    have hlast : n (m + 1) =
        nextBound (P m).1 + Classical.choose (hstep (P m).1 (P m).2.2.1 (m + 1)) := by
      simp [n, hPm]
    have hlt : n m < nextBound (P m).1 := by
      rw [nextBound_eq_getLast_succ (P m).2.1]
      exact Nat.lt_succ_self (n m)
    rw [hlast]
    exact lt_of_lt_of_le hlt (Nat.le_add_right _ _)
  have hmono : StrictMono n := strictMono_nat_of_lt_succ hn_succ
  have hpref : ∀ m : ℕ, prefixSeq n m = (P m).1 := by
    intro m
    induction m with
    | zero =>
      simp [prefixSeq, n, P]
    | succ m ih =>
      have hPm : (P (m + 1)).1 =
          (P m).1 ++ [nextBound (P m).1 + Classical.choose (hstep (P m).1 (P m).2.2.1 (m + 1))] := rfl
      have hlast : n (m + 1) =
          nextBound (P m).1 + Classical.choose (hstep (P m).1 (P m).2.2.1 (m + 1)) := by
        simp [n, hPm]
      simp [prefixSeq, ih, hPm, hlast]
  refine ⟨n, hmono, ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro m
  simp only [TreeBranch, hpref m]
  exact le_of_lt (P m).2.2.2

private lemma exists_subseq_bounded_below_of_not_normNull {Y : Type*} [NormedAddCommGroup Y]
    {y : ℕ → Y} (hnot : ¬ IsNormNull y) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ε ≤ ‖y (φ k)‖ := by
  rw [IsNormNull, Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ε ≤ ‖y m‖ := by
    intro N
    obtain ⟨m, hm, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact ⟨m, hm, hdist⟩
  let φ : ℕ → ℕ :=
    Nat.rec
      (Classical.choose (hfreq' 0))
      (fun _ prev => Classical.choose (hfreq' (prev + 1)))
  have hmono : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro k
    have hge : φ k + 1 ≤ φ (k + 1) := (Classical.choose_spec (hfreq' (φ k + 1))).1
    exact Nat.lt_of_succ_le hge
  have hbd : ∀ k : ℕ, ε ≤ ‖y (φ k)‖ := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hfreq' 0)).2
    | succ k => exact (Classical.choose_spec (hfreq' (φ k + 1))).2
  exact ⟨ε, hε, φ, hmono, hbd⟩

private lemma hasSeqProp_normNull_imp_isCompletelyContinuous {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hseq : HasSeqProp IsNormNull T) :
    IsCompletelyContinuous T := by
  intro x hx
  by_contra hnot
  obtain ⟨ε, hε, φ, hφ, hbd⟩ := exists_subseq_bounded_below_of_not_normNull hnot
  obtain ⟨ψ, _, hnull⟩ := hseq (fun k => x (φ k)) (isWeaklyNull_comp_strictMono hx hφ)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hnull ε hε
  have hK' := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hK'
  exact not_lt_of_ge (hbd (ψ K)) hK'

private lemma isNormNull_imp_isNormBounded {Y : Type*} [NormedAddCommGroup Y]
    {y : ℕ → Y} (hy : IsNormNull y) : IsNormBounded y := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy 1 zero_lt_one
  let S : Finset ℕ := Finset.range (N + 1)
  refine ⟨max 1 (S.sup' ⟨0, by simp [S]⟩ (fun n => ‖y n‖)), ?_⟩
  intro n
  by_cases hn : n < N + 1
  · exact le_trans (Finset.le_sup' (fun k => ‖y k‖) (Finset.mem_range.mpr hn)) (le_max_right _ _)
  · have hge : N ≤ n := by omega
    have hlt := hN n hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact le_trans (le_of_lt hlt) (le_max_left _ _)

private lemma isWeaklyNull_norm_bounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : ℕ → X} (hx : IsWeaklyNull x) : IsNormBounded x := by
  let g : ℕ → (X →L[ℝ] ℝ) →L[ℝ] ℝ := fun n => ContinuousLinearMap.apply ℝ ℝ (x n)
  have hpt : ∀ f : X →L[ℝ] ℝ, ∃ C : ℝ, ∀ n : ℕ, ‖g n f‖ ≤ C := by
    intro f
    have hnull : IsNormNull (fun n => f (x n)) := by
      simpa [IsNormNull] using (hx f).norm
    exact isNormNull_imp_isNormBounded hnull
  obtain ⟨M, hM⟩ := banach_steinhaus hpt
  refine ⟨max 0 M, ?_⟩
  intro n
  by_cases h0 : x n = 0
  · simp [h0]
  · obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector ℝ (x n) (norm_ne_zero_iff.mpr h0)
    have hle : ‖x n‖ ≤ ‖g n‖ := by
      have h1 : ‖x n‖ = ‖g n f‖ := by
        simp [g, hf_val]
      calc ‖x n‖ = ‖g n f‖ := h1
        _ ≤ ‖g n‖ * ‖f‖ := ContinuousLinearMap.le_opNorm (g n) f
        _ = ‖g n‖ := by rw [hf_norm, mul_one]
    exact le_trans hle (le_trans (hM n) (le_max_right 0 M))

private lemma hasSeqProp_normBounded {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) : HasSeqProp IsNormBounded T := by
  intro x hx
  obtain ⟨M, hM⟩ := isWeaklyNull_norm_bounded hx
  refine ⟨id, strictMono_id, ‖T‖ * M, ?_⟩
  intro k
  calc ‖T (x k)‖ ≤ ‖T‖ * ‖x k‖ := ContinuousLinearMap.le_opNorm T (x k)
    _ ≤ ‖T‖ * M := mul_le_mul_of_nonneg_left (hM k) (norm_nonneg T)

private lemma hasArrayProp_normBounded_imp_isCompletelyContinuous {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (harr : HasArrayProp IsNormBounded T) :
    IsCompletelyContinuous T := by
  intro x hx
  by_contra hnot
  obtain ⟨ε, hε, φ, hφ, hbd⟩ := exists_subseq_bounded_below_of_not_normNull hnot
  let arr : ℕ → ℕ → X := fun i k => (((i : ℝ) + 1) / ε) • x (φ k)
  have hwa : IsWeaklyNullArray arr := fun i =>
    isWeaklyNull_smul (isWeaklyNull_comp_strictMono hx hφ) (((i : ℝ) + 1) / ε)
  obtain ⟨n, _, M, hM⟩ := harr arr hwa
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hle := hM N
  have hpos : (0 : ℝ) ≤ ((N : ℝ) + 1) / ε := by positivity
  have hcalc : (N : ℝ) + 1 ≤ ‖T (ArrayDiagonal arr n N)‖ := by
    simp only [ArrayDiagonal, arr, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    calc (N : ℝ) + 1 = (((N : ℝ) + 1) / ε) * ε := by field_simp
      _ ≤ (((N : ℝ) + 1) / ε) * ‖T (x (φ (n N)))‖ :=
        mul_le_mul_of_nonneg_left (hbd (n N)) hpos
  linarith

private abbrev l2Nat : Type := lp (fun _ : ℕ => ℝ) 2

private noncomputable def stdBasis (n : ℕ) : l2Nat :=
  lp.single 2 n (1 : ℝ)

private lemma norm_stdBasis (n : ℕ) : ‖stdBasis n‖ = 1 := by
  simp [stdBasis, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

private lemma inner_stdBasis (i j : ℕ) :
    inner ℝ (stdBasis i) (stdBasis j) = if i = j then (1 : ℝ) else 0 := by
  rw [stdBasis, stdBasis, lp.inner_single_right]
  by_cases h : i = j
  · subst h
    simp [lp.single_apply]
  · simp [lp.single_apply, h, Ne.symm h]

private lemma norm_signed_sum_stdBasis (S : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ n ∈ S, |c n| = 1) :
    ‖∑ n ∈ S, c n • stdBasis n‖ ^ 2 = (S.card : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have hrow : ∀ i ∈ S, inner ℝ (c i • stdBasis i) (∑ j ∈ S, c j • stdBasis j) = 1 := by
    intro i hi
    rw [inner_sum]
    have hterm : ∀ j ∈ S, inner ℝ (c i • stdBasis i) (c j • stdBasis j) =
        if j = i then (1 : ℝ) else 0 := by
      intro j _
      rw [inner_smul_left, inner_smul_right, inner_stdBasis]
      by_cases hji : j = i
      · subst hji
        have hsq : c j * c j = 1 := by
          have := hc j hi
          nlinarith [sq_abs (c j)]
        simp [hsq]
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S i]
    simp [hi]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma isWeaklyNull_stdBasis : IsWeaklyNull stdBasis := by
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : Set.Finite { n : ℕ | ε ≤ |f (stdBasis n)| } := by
    by_contra hinf
    obtain ⟨K, hK⟩ := exists_nat_gt ((‖f‖ / ε) ^ 2 + 1)
    obtain ⟨S, hSsub, hScard⟩ := (Set.Infinite.exists_subset_card_eq hinf K)
    let c : ℕ → ℝ := fun n => if 0 ≤ f (stdBasis n) then 1 else -1
    have hc : ∀ n ∈ S, |c n| = 1 := by
      intro n _
      dsimp [c]
      split_ifs <;> norm_num
    let v : l2Nat := ∑ n ∈ S, c n • stdBasis n
    have hfv : (S.card : ℝ) * ε ≤ f v := by
      have hsum : f v = ∑ n ∈ S, |f (stdBasis n)| := by
        simp only [v, map_sum, map_smul, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro n _
        dsimp [c]
        split_ifs with hnn
        · rw [one_mul, abs_of_nonneg hnn]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]
      rw [hsum]
      calc (S.card : ℝ) * ε = ∑ _n ∈ S, ε := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ S, |f (stdBasis n)| := by
          apply Finset.sum_le_sum
          intro n hn
          exact hSsub hn
    have hnormv : ‖v‖ ^ 2 = (S.card : ℝ) := norm_signed_sum_stdBasis S c hc
    have hle : (S.card : ℝ) * ε ≤ ‖f‖ * ‖v‖ := by
      calc (S.card : ℝ) * ε ≤ f v := hfv
        _ ≤ |f v| := le_abs_self _
        _ = ‖f v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖v‖ := ContinuousLinearMap.le_opNorm f v
    have hsq : ((S.card : ℝ) * ε) ^ 2 ≤ (‖f‖ * ‖v‖) ^ 2 := by
      have hnn : 0 ≤ (S.card : ℝ) * ε := by positivity
      exact pow_le_pow_left₀ hnn hle 2
    have hKpos : (0 : ℝ) < (K : ℝ) := by
      have : (0 : ℝ) ≤ (‖f‖ / ε) ^ 2 := sq_nonneg _
      linarith
    rw [hScard] at hsq hnormv
    have hsq' : (K : ℝ) ^ 2 * ε ^ 2 ≤ ‖f‖ ^ 2 * (K : ℝ) := by
      calc (K : ℝ) ^ 2 * ε ^ 2 = ((K : ℝ) * ε) ^ 2 := by ring
        _ ≤ (‖f‖ * ‖v‖) ^ 2 := hsq
        _ = ‖f‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ = ‖f‖ ^ 2 * (K : ℝ) := by rw [hnormv]
    have hdiv : (K : ℝ) * ε ^ 2 ≤ ‖f‖ ^ 2 := by
      nlinarith
    have hcontra : (K : ℝ) ≤ (‖f‖ / ε) ^ 2 := by
      rw [div_pow]
      exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr hdiv
    linarith
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, ?_⟩
  intro n hn
  rw [Real.dist_eq, sub_zero]
  by_contra hge
  push Not at hge
  have hle : n ≤ N := hN hge
  omega

private lemma not_isCompletelyContinuous_id_l2Nat :
    ¬ IsCompletelyContinuous (ContinuousLinearMap.id ℝ l2Nat) := by
  intro hcc
  have hnull := hcc stdBasis isWeaklyNull_stdBasis
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnull (1 / 2) (by norm_num)
  have hN' := hN N le_rfl
  simp only [ContinuousLinearMap.id_apply, norm_stdBasis, Real.dist_eq, sub_zero,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at hN'
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_462864.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y _ _ _ _ C T
    exact ⟨hasTreeProp_imp_hasArrayProp, hasArrayProp_imp_hasSeqProp⟩
  · intro W X Y Z _ _ _ _ _ _ _ _ R T S CY CZ hCS
    exact ⟨hasSeqProp_comp R T S hCS, hasArrayProp_comp R T S hCS, hasTreeProp_comp R T S hCS⟩
  · intro X Y _ _ _ _ T
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun h => hasArrayProp_imp_hasSeqProp (hasTreeProp_imp_hasArrayProp
        (isCompletelyContinuous_imp_hasTreeProp_normNull h)),
        hasSeqProp_normNull_imp_isCompletelyContinuous⟩
    · exact ⟨fun h => hasTreeProp_imp_hasArrayProp
        (isCompletelyContinuous_imp_hasTreeProp_normNull
          (hasSeqProp_normNull_imp_isCompletelyContinuous h)),
        hasArrayProp_imp_hasSeqProp⟩
    · exact ⟨fun h => isCompletelyContinuous_imp_hasTreeProp_normNull
        (hasSeqProp_normNull_imp_isCompletelyContinuous (hasArrayProp_imp_hasSeqProp h)),
        hasTreeProp_imp_hasArrayProp⟩
  · intro X Y _ _ _ _ _ T
    refine ⟨hasSeqProp_normBounded T, ?_, ?_⟩
    · exact ⟨hasArrayProp_normBounded_imp_isCompletelyContinuous,
        fun hcc => hasTreeProp_imp_hasArrayProp (fun x hx => by
          obtain ⟨n, hn, hnull⟩ := isCompletelyContinuous_imp_hasTreeProp_normNull hcc x hx
          exact ⟨n, hn, isNormNull_imp_isNormBounded hnull⟩)⟩
    · exact ⟨fun htree => hasArrayProp_normBounded_imp_isCompletelyContinuous
        (hasTreeProp_imp_hasArrayProp htree),
        fun hcc x hx => by
          obtain ⟨n, hn, hnull⟩ := isCompletelyContinuous_imp_hasTreeProp_normNull hcc x hx
          exact ⟨n, hn, isNormNull_imp_isNormBounded hnull⟩⟩
  · refine ⟨hasSeqProp_normBounded (ContinuousLinearMap.id ℝ l2Nat), ?_,
      not_isCompletelyContinuous_id_l2Nat⟩
    intro harr
    exact not_isCompletelyContinuous_id_l2Nat (hasArrayProp_normBounded_imp_isCompletelyContinuous harr)
