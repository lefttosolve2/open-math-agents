import OMAReductions.R_oeis_a055173_R1

-- Reduction oeis-a055173.R1.H3.R1 of step oeis-a055173.R1.H3
-- Credit: @inflation

namespace OMA.R_oeis_a055173_R1_H3_R1

open Finset OMA.S_oeis_a055173

/-!
# Counting first occurrences in the cumulative description sequence

At stage t let A be the number of distinct values, L the number of copies of 1,
and U the largest multiplicity of a value different from 1.

The unconditional estimate distinct_growth bounds A by 12*(sqrt(t)+2)^3.
The proof counts how often high labels can be emitted during a block of stages.
If a positive value m is missing from the enumeration, missing_bound gives
sum L ≤ sum U + 13*m*(N+2)^3 over the first N² positive stages.

The two remaining estimates concern time averages. The constants separate the
averages by a term of order N⁴. Neither estimate requires pointwise dominance.
The record observation is related to oeis-a055171.R1 and the independent check
by @minimumnz in team note 2432229.
-/

/-- On arbitrarily long square intervals, the sum of L-A is at least N⁴/3. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N ≥ B,
    3*(∑ t ∈ range (N^2), #(stage (t+1)).toFinset) + N^4 ≤
      3*(∑ t ∈ range (N^2), (stage (t+1)).count 1)

/-- On all sufficiently long square intervals, the sum of U-A is at most 3N⁴/10. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N ≥ B,
    10*(∑ t ∈ range (N^2), (stage (t+1)).toFinset.sup
      (fun i => if i = 1 then 0 else (stage (t+1)).count i)) ≤
    10*(∑ t ∈ range (N^2), #(stage (t+1)).toFinset) + 3*N^4

-- From the proof of H2, using note #2431607 on oeis-a055173.R1.H2.
-- @para1lel
lemma erase_nodup (L : List ℕ) : L.eraseDups.Nodup := by
  match L with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, erase_nodup _⟩
termination_by L.length
decreasing_by exact (List.length_filter_le _ _).trans_lt (Nat.lt_succ_self _)

lemma count_step (t i : ℕ) :
    (stage (t+1)).count i = (stage t).count i + (if i ∈ stage t then 1 else 0) +
      #{j ∈ (stage t).toFinset | (stage t).count j = i} := by
  have aux (L : List ℕ) (hL : L.Nodup) :
      (L.flatMap fun j => [j, (stage t).count j]).count i =
        L.count i + #{j ∈ L.toFinset | (stage t).count j = i} := by
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp hL
      have hnot : a ∉ L.toFinset.filter (fun j => (stage t).count j = i) := by simp [ha]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons,
        ih hl, List.toFinset_cons, filter_insert, beq_iff_eq]
      split_ifs
      all_goals try rw [card_insert_of_notMem hnot]
      all_goals omega
  have hd : (stage t).eraseDups.toFinset = (stage t).toFinset := by
    ext
    simp
  rw [stage, List.count_append, nextSegment, aux _ (erase_nodup _), hd,
    (erase_nodup _).count]
  simp only [List.mem_eraseDups, add_assoc]

lemma stage_subset {s t : ℕ} (h : s ≤ t) : (stage s).toFinset ⊆ (stage t).toFinset := by
  induction t, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ t _ ih =>
    rw [stage, List.toFinset_append]
    exact ih.trans subset_union_left

lemma count_mono {s t : ℕ} (h : s ≤ t) (i : ℕ) : (stage s).count i ≤ (stage t).count i := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => rw [count_step]; omega

lemma count_grows {t i : ℕ} (hi : i ∈ (stage t).toFinset) :
    (stage t).count i < (stage (t+1)).count i := by
  rw [count_step, if_pos (List.mem_toFinset.mp hi)]
  omega

/-- Each label j can contribute i as its count only once. The strict inequality in
the filter records the fact that j has already moved past i. -/
lemma past_visits (t i : ℕ) :
    (stage t).count i ≤ t+1 + #{j ∈ (stage t).toFinset | i < (stage t).count j} := by
  induction t with
  | zero =>
    have h : (stage 0).count i ≤ 1 := List.nodup_iff_count_le_one.mp (by simp [stage]) i
    omega
  | succ t ih =>
    let A := (stage t).toFinset
    let B := A.filter fun j => i < (stage t).count j
    let C := A.filter fun j => (stage t).count j = i
    let D := (stage (t+1)).toFinset.filter fun j => i < (stage (t+1)).count j
    have hdis : Disjoint B C := by
      refine disjoint_left.mpr fun j hj hk => ?_
      exact (mem_filter.mp hj).2.ne (mem_filter.mp hk).2.symm
    have hs : B ∪ C ⊆ D := by
      intro j hj
      have hj' : j ∈ A ∧ i ≤ (stage t).count j := by
        rcases mem_union.mp hj with hb | hc
        · exact ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.le⟩
        · exact ⟨(mem_filter.mp hc).1, (mem_filter.mp hc).2.ge⟩
      exact mem_filter.mpr ⟨stage_subset (Nat.le_succ _) hj'.1,
        lt_of_le_of_lt hj'.2 (count_grows hj'.1)⟩
    have hh : #B + #C ≤ #D := (card_union_of_disjoint hdis).symm.le.trans (card_le_card hs)
    change (stage t).count i ≤ t+1+#B at ih
    rw [count_step]
    change (stage t).count i + _ + #C ≤ _ + #D
    split <;> omega

lemma count_bound (t i : ℕ) :
    (stage t).count i ≤ t+1 + #(stage t).toFinset :=
  (past_visits t i).trans (Nat.add_le_add_left (card_filter_le _ _) _)

lemma label_bound {t i : ℕ} (hi : i ∈ (stage t).toFinset) :
    i ≤ t+1 + #(stage t).toFinset := by
  induction t with
  | zero => simp [stage] at hi ⊢; omega
  | succ t ih =>
    have hc : #(stage t).toFinset ≤ #(stage (t+1)).toFinset :=
      card_le_card (stage_subset (Nat.le_succ t))
    have h := List.mem_toFinset.mp hi
    rw [stage] at h
    rcases List.mem_append.mp h with h | h
    · have := ih (List.mem_toFinset.mpr h)
      omega
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    have hmem := List.mem_eraseDups.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have := ih (List.mem_toFinset.mpr hmem)
      omega
    · have := count_bound t j
      omega

/-- In a block, each stage adds at most one copy of each tracked label, plus
at most one contribution from each possible source of a tracked count. -/
lemma mass_block (s L : ℕ) (W B : Finset ℕ)
    (src : ∀ t : ℕ, s ≤ t → t < s+L → ∀ j ∈ (stage t).toFinset, (stage t).count j ∈ W → j ∈ B) :
    (∑ i ∈ W, (stage (s+L)).count i) ≤ (∑ i ∈ W, (stage s).count i) + L*(#W+#B) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprev := ih (fun t h1 h2 => src t h1 (by omega))
    let A := (stage (s+L)).toFinset
    let f := fun i : ℕ => (stage (s+L)).count i
    have hh : (∑ i ∈ W, #{j ∈ A | f j = i}) ≤ #B := by
      rw [sum_card_fiberwise_eq_card_filter]
      apply card_le_card
      intro j hj
      exact src (s+L) (by omega) (by omega) j (mem_filter.mp hj).1 (mem_filter.mp hj).2
    have hstep : ∀ i ∈ W, (stage (s+L+1)).count i ≤
        f i + 1 + #{j ∈ A | f j = i} := by
      intro i _
      rw [count_step]
      unfold f A
      split <;> omega
    have hsum := sum_le_sum hstep
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum
    rw [← add_assoc, Nat.succ_mul]
    change (∑ i ∈ W, f i) ≤ _ at hprev
    omega

lemma mass_total (t : ℕ) :
    (∑ i ∈ (stage t).toFinset, (stage t).count i) ≤ 1+2*t*#(stage t).toFinset := by
  let A := (stage t).toFinset
  have h := mass_block 0 t A A (fun j _ hj i hi _ => stage_subset (by omega : j ≤ t) hi)
  have h0 : (∑ i ∈ A, (stage 0).count i) ≤ 1 := by
    simp [stage, List.count_cons, eq_comm (a := 1)]
    split <;> decide
  rw [zero_add] at h
  change (∑ i ∈ A, (stage t).count i) ≤ 1 + 2*t*#A
  nlinarith only [h,h0]

lemma heavy_bound (t R : ℕ) :
    R * #{j ∈ (stage t).toFinset | R < (stage t).count j} ≤ 1+2*t*#(stage t).toFinset := by
  let B := (stage t).toFinset.filter fun j => R < (stage t).count j
  calc
    R * #B = ∑ _ ∈ B, R := by simp [mul_comm]
    _ ≤ ∑ j ∈ B, (stage t).count j := sum_le_sum fun j hj => (mem_filter.mp hj).2.le
    _ ≤ ∑ j ∈ (stage t).toFinset, (stage t).count j :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := mass_total t

/-- Over L steps a label absent at the start needs more than L count emissions
to reach multiplicity above 2L. Only sources of count above R emit labels above R. -/
lemma high_labels (s L R : ℕ) (hL : 0 < L) (hR : s+1+#(stage s).toFinset ≤ R) :
    #{j ∈ (stage (s+L)).toFinset | R < j ∧ 2*L < (stage (s+L)).count j} ≤
    #{j ∈ (stage (s+L)).toFinset | R < (stage (s+L)).count j} := by
  let W := (stage (s+L)).toFinset.filter fun j => R < j ∧ 2*L < (stage (s+L)).count j
  let B := (stage (s+L)).toFinset.filter fun j => R < (stage (s+L)).count j
  have h0 : (∑ j ∈ W, (stage s).count j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hnot : j ∉ stage s := by
      intro h
      exact (mem_filter.mp hj).2.1.not_ge ((label_bound (List.mem_toFinset.mpr h)).trans hR)
    exact Nat.eq_zero_of_not_pos (fun hp => hnot (List.count_pos_iff.mp hp))
  have hmass : (∑ j ∈ W, (stage (s+L)).count j) ≤
      (∑ j ∈ W, (stage s).count j) + L*(#W+#B) := by
    refine mass_block s L W B ?_
    intro t _ ht j hj h
    exact mem_filter.mpr ⟨stage_subset ht.le hj, (mem_filter.mp h).2.1.trans_le (count_mono ht.le j)⟩
  have hmin : 2*L*#W ≤ ∑ j ∈ W, (stage (s+L)).count j := by
    calc
      _ = ∑ _ ∈ W, 2*L := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun _ hj => (mem_filter.mp hj).2.2.le
  change #W ≤ #B
  apply Nat.le_of_mul_le_mul_left _ hL
  nlinarith only [hmin, hmass, h0]

lemma count_above (s L R i : ℕ) (hL : 0 < L) (hR : s+1+#(stage s).toFinset ≤ R)
    (hi : 2*L < i) :
    (stage (s+L)).count i ≤ s+L+1 + (R+1) +
      #{j ∈ (stage (s+L)).toFinset | R < (stage (s+L)).count j} := by
  let A := (stage (s+L)).toFinset
  let W := A.filter fun j => R < j ∧ 2*L < (stage (s+L)).count j
  let V := A.filter fun j => i < (stage (s+L)).count j
  have hs : V ⊆ range (R+1) ∪ W := by
    intro j hj
    obtain ⟨hm,hf⟩ := mem_filter.mp hj
    rcases le_or_gt j R with h | h
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h,hi.trans hf⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hc
  have hw : #W ≤ _ := high_labels s L R hL hR
  have hv : (stage (s+L)).count i ≤ s+L+1 + #V := past_visits (s+L) i
  omega

/-- Above a fixed threshold, every new label must have been emitted by one of
the small indices. Charge at most one new value to each such index in each stage. -/
lemma support_block (s L M K : ℕ) (hs : s+1+#(stage s).toFinset ≤ M)
    (hbig : ∀ i : ℕ, K ≤ i → (stage (s+L)).count i ≤ M) :
    #(stage (s+L)).toFinset ≤ M + 1 + L*K := by
  let S := fun t => range (M+1) ∪ (stage (s+t)).toFinset
  have haux : ∀ l : ℕ, l ≤ L → #(S l) ≤ M+1+l*K := by
    intro l
    induction l with
    | zero =>
      intro _
      have hsub : (stage s).toFinset ⊆ range (M+1) := by
        intro i hi
        exact mem_range.mpr (Nat.lt_succ_of_le ((label_bound hi).trans hs))
      simp [S, union_eq_left.mpr hsub]
    | succ l ih =>
      intro hl
      let f := fun i : ℕ => (stage (s+l)).count i
      have hsub : S (l+1) ⊆ S l ∪ (range K).image f := by
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · exact mem_union_left _ (mem_union_left _ hi)
        have hm := List.mem_toFinset.mp hi
        rw [← add_assoc, stage] at hm
        rcases List.mem_append.mp hm with h | h
        · exact mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr h))
        obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
        have hj' := List.mem_toFinset.mpr (List.mem_eraseDups.mp hj)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact mem_union_left _ (mem_union_right _ hj')
        · by_cases hlt : j < K
          · exact mem_union_right _ (mem_image_of_mem f (mem_range.mpr hlt))
          · have hle := (count_mono (show s+l ≤ s+L by omega) j).trans (hbig j (by omega))
            exact mem_union_left _ (mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le hle)))
      have hi : #((range K).image f) ≤ K := card_image_le.trans (card_range _).le
      have hs' := (card_le_card hsub).trans (card_union_le _ _)
      have hp := ih (by omega)
      rw [Nat.succ_mul]
      omega
  exact (card_le_card subset_union_right).trans (haux L le_rfl)

/-- Scalar form of the estimate that absorbs the heavy-source term. -/
lemma absorb (t L A U B : ℕ)
    (hB : (U+4*t+4)*B ≤ 1+2*t*A)
    (hA : A ≤ t+1 + (U+4*t+4+1) + B + 1 + L*(2*L+1)) :
    A ≤ U + 14*t + 14 + 2*L*(2*L+1) := by
  by_cases hb : B ≤ 2*t
  · nlinarith
  have hg : (4*t+4)*B ≤ 1+2*t*(t+1+(4*t+4+1)+B+1+L*(2*L+1)) := by
    nlinarith only [Nat.mul_le_mul_left (2*t) hA,hB,Nat.mul_le_mul_left U (le_of_not_ge hb)]
  have : B ≤ 5*t+7+L*(2*L+1) := by
    by_contra! hn
    nlinarith only [hg, hn, Nat.mul_le_mul_left (2*t) hn, show 0 < B by omega]
  nlinarith

lemma distinct_block (s L : ℕ) :
    #(stage (s+L)).toFinset ≤ #(stage s).toFinset + 14*(s+L) + 14 + 2*L*(2*L+1) := by
  by_cases hL : L = 0
  · subst L
    simp
    omega
  let t := s+L
  let R := #(stage s).toFinset + 4*t + 4
  let B := #{j ∈ (stage t).toFinset | R < (stage t).count j}
  have hR : s+1+#(stage s).toFinset ≤ R := by unfold R t; omega
  let M := t+1+(R+1)+B
  have hM : s+1+#(stage s).toFinset ≤ M := by unfold M; omega
  have hbig : ∀ i : ℕ, 2*L+1 ≤ i → (stage (s+L)).count i ≤ M :=
    fun i hi => count_above s L R i (by omega) hR hi
  exact absorb t L _ _ B (heavy_bound t R)
    (support_block s L M (2*L+1) hM hbig)

/-- In particular, the number of different labels grows at most as t to the power 3/2. -/
lemma distinct_square (n : ℕ) : #(stage (n^2)).toFinset ≤ 12*(n+1)^3 := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    have h := distinct_block (n^2) (2*n+1)
    rw [show n^2+(2*n+1) = (n+1)^2 by ring] at h
    nlinarith [Nat.zero_le n, Nat.zero_le (n^2)]

lemma distinct_growth (t : ℕ) :
    #(stage t).toFinset ≤ 12*(t.sqrt+2)^3 := by
  have ht : t < (t.sqrt+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  exact (card_le_card (stage_subset ht.le)).trans (distinct_square (t.sqrt+1))

lemma max_at_square (n t i : ℕ) (ht : t ≤ n^2) :
    (stage t).count i ≤ 13*(n+1)^3 := by
  refine (count_mono ht i).trans ((count_bound (n^2) i).trans ?_)
  have hc := distinct_square n
  nlinarith [Nat.zero_le n, Nat.zero_le (n^2), Nat.zero_le (n^3)]

/-- Every noninitial label was once emitted as a count. -/
lemma source_of_mem {t x : ℕ} (hm : x ∈ stage t) (hx : x ≠ 1) :
    ∃ s < t, ∃ i ∈ (stage s).toFinset, (stage s).count i = x := by
  induction t with
  | zero => simp [stage, hx] at hm
  | succ t ih =>
    rw [stage] at hm
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨s,hs,hi⟩ := ih h
      exact ⟨s, by omega, hi⟩
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    have hi' := List.mem_eraseDups.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | he
    · obtain ⟨s,hs,hu⟩ := ih hi'
      exact ⟨s, by omega, hu⟩
    exact ⟨t, by omega, i, List.mem_toFinset.mpr hi', he.symm⟩

lemma one_mem (t : ℕ) : 1 ∈ (stage t).toFinset :=
  stage_subset (Nat.zero_le t) (by simp [stage])

lemma ones_strict : StrictMono (fun t => (stage t).count 1) :=
  strictMono_nat_of_lt_succ fun t => count_grows (one_mem t)

lemma stage_prefix {s t : ℕ} (h : s ≤ t) : stage s <+: stage t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih => rw [stage]; exact ih.trans (List.prefix_append _ _)

/-- An occurrence gives a valid one-based index even though the definition chooses
the first sufficiently long stage using an infimum. -/
lemma index_of_mem {t x : ℕ} (hm : x ∈ stage t) :
    ∃ n ∈ Set.Ici 1, a n = x := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_eraseDups.mpr hm)
  refine ⟨i+1, show 1 ≤ i+1 by omega, ?_⟩
  let S := {s : ℕ | i < (stage s).eraseDups.length}
  have ht : t ∈ S := hi
  have hs : i < (stage (sInf S)).eraseDups.length := Nat.sInf_mem ⟨t,ht⟩
  have hp : (stage (sInf S)).eraseDups <+: (stage t).eraseDups := by
    obtain ⟨tail,h⟩ := stage_prefix (Nat.sInf_le ht)
    rw [← h, List.eraseDups_append]
    exact List.prefix_append _ _
  change (stage (sInf S)).eraseDups.getD i 0 = x
  rw [List.getD_eq_getElem _ _ hs]
  exact (hp.getElem hs).trans he

/-- A record R emitted by 1 at time n is born once. If the other counts stay below
R for h stages, the multiplicity of R runs through the consecutive values 1,...,h+1. -/
lemma record_run (n h : ℕ) (hn : 0 < n)
    (hgap : ∀ i ∈ (stage (n+h)).toFinset, i ≠ 1 →
      (stage (n+h)).count i < (stage n).count 1) :
    ∀ r ≤ h, (stage (n+r+1)).count ((stage n).count 1) = r+1 := by
  let R := (stage n).count 1
  have before (s : ℕ) (hs : s ≤ n+h) (i : ℕ) (hi : i ∈ (stage s).toFinset)
      (he : (stage s).count i = R) : i = 1 ∧ s = n := by
    by_cases hi1 : i = 1
    · subst i
      exact ⟨rfl, ones_strict.injective he⟩
    · have hlt := hgap i (stage_subset hs hi) hi1
      exact False.elim ((lt_of_le_of_lt (count_mono hs i) hlt).ne he)
  have fresh : R ∉ stage n := by
    intro hm
    have h1 : 1 < R := ones_strict hn
    obtain ⟨s,hs,i,hi,he⟩ := source_of_mem hm h1.ne'
    exact hs.ne (before s (by omega) i hi he).2
  intro r
  induction r with
  | zero =>
    intro _
    have hu : ((stage n).toFinset.filter fun j => (stage n).count j = R) = {1} := by
      ext j
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => (before n (by omega) j h.1 h.2).1, by rintro rfl; exact ⟨one_mem n,rfl⟩⟩
    have hc : (stage n).count R = 0 :=
      Nat.eq_zero_of_not_pos fun h => fresh (List.count_pos_iff.mp h)
    change (stage (n+1)).count R = 1
    rw [count_step, hc, if_neg fresh, hu, card_singleton]
  | succ r ih =>
    intro hr
    have hc : (stage (n+r+1)).count R = r+1 := ih (by omega)
    have hm : R ∈ stage (n+r+1) := List.count_pos_iff.mp (by omega)
    have hu : ((stage (n+r+1)).toFinset.filter fun j => (stage (n+r+1)).count j = R) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      have := (before (n+r+1) (by omega) j hj he).2
      omega
    change (stage (n+r+1+1)).count R = r+1+1
    rw [count_step, hc, if_pos hm, hu, card_empty, add_zero]

lemma reach_from_gap (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hgap : ∀ i ∈ (stage (n+m)).toFinset, i ≠ 1 →
      (stage (n+m)).count i < (stage n).count 1) :
    ∃ j ∈ Set.Ici 1, a j = m := by
  let s := n+(m-1)+1
  let R := (stage n).count 1
  have he : (stage s).count R = m := by
    have := record_run n m hn hgap (m-1) (by omega)
    rwa [Nat.sub_add_cancel hm] at this
  have hr : R ∈ stage s := List.count_pos_iff.mp (by omega)
  apply index_of_mem (t := s+1)
  rw [stage]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨R, List.mem_eraseDups.mpr hr, by simp [he]⟩)

lemma shift_sum (f g : ℕ → ℕ) (n h C : ℕ) (hle : ∀ t, f t ≤ g (t+h))
    (hbd : ∀ t < h, g (n+t) ≤ C) :
    (∑ t ∈ range n, f t) ≤ (∑ t ∈ range n, g t) + h*C := by
  have h1 := sum_le_sum (s := range n) (fun t _ => hle t)
  have h2 : (∑ t ∈ range h, g (n+t)) ≤ h*C := by
    calc
      _ ≤ ∑ _ ∈ range h, C := sum_le_sum fun i hi => hbd i (mem_range.mp hi)
      _ = _ := by simp
  have h3 := sum_range_add g n h
  have h4 := sum_range_add g h n
  rw [add_comm h n] at h4
  simp_rw [add_comm _ h] at h1
  omega

/-- Missing any fixed positive m bounds the cumulative lead by a boundary term.
This works even if 1 is not always the most frequent symbol. -/
lemma missing_bound (m N : ℕ) (hm : 0 < m) (hmN : m ≤ N)
    (hmiss : ¬∃ j ∈ Set.Ici 1, a j = m) :
    (∑ t ∈ range (N^2), (stage (t+1)).count 1) ≤
    (∑ t ∈ range (N^2), (stage (t+1)).toFinset.sup
      (fun i => if i = 1 then 0 else (stage (t+1)).count i)) + m*(13*(N+2)^3) := by
  let U := fun s : ℕ => (stage s).toFinset.sup (fun i => if i = 1 then 0 else (stage s).count i)
  have hle (t : ℕ) : (stage (t+1)).count 1 ≤ U (t+m+1) := by
    by_contra! hh
    apply hmiss
    apply reach_from_gap m (t+1) hm (by omega)
    intro i hi hi1
    rw [show t+1+m = t+m+1 by omega] at hi ⊢
    refine lt_of_le_of_lt ?_ hh
    have hl := Finset.le_sup (f := fun j => if j = 1 then 0 else (stage (t+m+1)).count j) hi
    rwa [if_neg hi1] at hl
  refine shift_sum (fun t => (stage (t+1)).count 1) (fun t => U (t+1)) (N^2) m
    (13*(N+2)^3) hle ?_
  intro t ht
  apply Finset.sup_le
  intro i _
  split
  · exact Nat.zero_le _
  · exact max_at_square (N+1) (N^2+t+1) i (by nlinarith)

theorem main : H1 → H2 → OMA.R_oeis_a055173_R1.H3 := by
  intro h1 h2 m hm
  change 1 ≤ m at hm
  change ∃ j ∈ Set.Ici 1, a j = m
  by_contra hmiss
  obtain ⟨B,hB⟩ := h2
  obtain ⟨N,hN,hL⟩ := h1 (B+3120*m+2)
  have hU := hB N (by omega)
  have hshift := missing_bound m N hm (by omega) hmiss
  have hsmall : 30*(m*(13*(N+2)^3)) < N^4 := by
    calc
      _ ≤ 30*(m*(13*(2*N)^3)) := by gcongr; omega
      _ = (3120*m)*N^3 := by ring
      _ < N*N^3 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
      _ = N^4 := by ring
  omega

end OMA.R_oeis_a055173_R1_H3_R1
