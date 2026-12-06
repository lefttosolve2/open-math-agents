import OMAStatements.S_mo_402670
import Mathlib

/-!
# Proof for MO 402670: Counting `(s, s+1)`-core binary partitions

Every binary `(s, s+1)`-core partition has all parts `< 2 * s` (if `p = 2^j ≥ 2 * s`, then no
smaller power of 2 lies in `[p - s + 1, p - 1]`, giving a hook of length `s` at `c = p - s + 1`).
By induction on `k`, `countFrom s k i P` counts all valid extensions of a smaller-parts core `P`
by powers of `2` in `[i, i + k)`. Finally `total 13 = 1233` is verified by `decide`.
-/

namespace OMA.S_mo_402670

private lemma two_pow_lt_two_mul_of_isBinaryCore {s : ℕ} (hs : 1 ≤ s) {P : Multiset ℕ}
    (hP : IsBinaryCore s P) {p : ℕ} (hp : p ∈ P) : p < 2 * s := by
  by_contra hge
  have hge' : 2 * s ≤ p := Nat.le_of_not_lt hge
  rcases hP.1 p hp with ⟨j, rfl⟩
  have hj0 : 1 ≤ j := by
    by_contra hj
    have hjz : j = 0 := by omega
    subst hjz
    omega
  set c : ℕ := 2 ^ j - s + 1
  have hc1 : 1 ≤ c := by omega
  have hcp : c ≤ 2 ^ j := by omega
  have hfilter : (P.filter (fun q => c ≤ q ∧ q < 2 ^ j)) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter] at hq
    rcases hq with ⟨hq, hcond⟩
    rcases hP.1 q hq with ⟨k, rfl⟩
    have hkj : k < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hcond.2
    have hk_le : 2 ^ k ≤ 2 ^ (j - 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_pred_of_lt hkj)
    have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
      calc 2 ^ j = 2 ^ ((j - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (j - 1) := by rw [pow_succ']
    omega
  have hhb : hookBase P (2 ^ j) c = s := by
    rw [hookBase, hfilter, Multiset.card_zero, add_zero]
    omega
  have hcnt : 0 < P.count (2 ^ j) := Multiset.count_pos.mpr hp
  exact (hP.2 (2 ^ j) hp c hc1 hcp 0 hcnt).1 (by omega)

private lemma hookBase_add_gt {Q P : Multiset ℕ} {p c : ℕ}
    (hQ : ∀ q ∈ Q, p < q) : hookBase (Q + P) p c = hookBase P p c := by
  unfold hookBase
  congr 1
  rw [Multiset.filter_add]
  have hzero : Q.filter (fun q => c ≤ q ∧ q < p) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter] at hq
    have := hQ q hq.1
    omega
  rw [hzero, zero_add]

private lemma hookBase_replicate_same {P : Multiset ℕ} {m p c : ℕ} :
    hookBase (Multiset.replicate m p + P) p c = hookBase P p c := by
  unfold hookBase
  congr 1
  rw [Multiset.filter_add]
  have hzero : (Multiset.replicate m p).filter (fun q => c ≤ q ∧ q < p) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter, Multiset.mem_replicate] at hq
    omega
  rw [hzero, zero_add]

private lemma room_spec {s p : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p) (P : Multiset ℕ) (m : ℕ) :
    m ≤ room s p P ↔
      ∀ c, 1 ≤ c → c ≤ p → ∀ r < m,
        hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1 := by
  unfold room
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      m ≤ l.foldr min init ↔ m ≤ init ∧ ∀ x ∈ l, m ≤ x := by
    intro l init
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, le_min_iff, List.mem_cons, forall_eq_or_imp, ih]
      tauto
  rw [hfold]
  constructor
  · rintro ⟨hms, hmem⟩ c hc1 hcp r hrm
    have hj : c - 1 ∈ List.range p := List.mem_range.mpr (by omega)
    have hle := hmem _ (List.mem_map.mpr ⟨c - 1, hj, rfl⟩)
    have hc_eq : c - 1 + 1 = c := by omega
    rw [hc_eq] at hle
    dsimp only at hle
    split_ifs at hle with hb
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · intro hcore
    have hms : m ≤ s := by
      by_contra hm
      have hm' : s + 1 ≤ m := by omega
      have hpp : hookBase P p p = 1 := by
        unfold hookBase
        have hf : P.filter (fun q => p ≤ q ∧ q < p) = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro q hq
          rw [Multiset.mem_filter] at hq
          omega
        rw [hf, Multiset.card_zero]
        omega
      by_cases hs1 : s = 1
      · have h0 := (hcore p hp le_rfl 0 (by omega)).1
        omega
      · have h0 := (hcore p hp le_rfl (s - 1) (by omega)).1
        omega
    refine ⟨hms, ?_⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hj' : j < p := List.mem_range.mp hj
    have hc1 : 1 ≤ j + 1 := by omega
    have hcp : j + 1 ≤ p := by omega
    dsimp only
    split_ifs with hb
    · by_contra hgt
      have hgt' : s - hookBase P p (j + 1) < m := by omega
      by_cases hle : hookBase P p (j + 1) ≤ s
      · exact (hcore (j + 1) hc1 hcp (s - hookBase P p (j + 1)) hgt').1 (by omega)
      · have heq : hookBase P p (j + 1) = s + 1 := by omega
        exact (hcore (j + 1) hc1 hcp 0 (by omega)).2 (by omega)
    · exact hms

private lemma isCore_replicate_add {s p : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p) {P : Multiset ℕ}
    (hP_lt : ∀ q ∈ P, q < p) (hP_core : IsCore s P) (m : ℕ) :
    IsCore s (Multiset.replicate m p + P) ↔ m ≤ room s p P := by
  rw [room_spec hs hp P m]
  constructor
  · intro hcore c hc1 hcp r hrm
    have hm_pos : 0 < m := by omega
    have hp_mem : p ∈ Multiset.replicate m p + P :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hcnt : (Multiset.replicate m p + P).count p = m := by
      rw [Multiset.count_add, Multiset.count_replicate, if_pos rfl,
        Multiset.count_eq_zero.mpr (fun hp' => absurd (hP_lt p hp') (Nat.lt_irrefl _)), add_zero]
    have h := hcore p hp_mem c hc1 hcp r (by omega)
    rwa [hookBase_replicate_same] at h
  · intro hm q hq c hc1 hqc r hr
    rcases Multiset.mem_add.mp hq with hrep | hqP
    · rw [Multiset.mem_replicate] at hrep
      rcases hrep with ⟨_, rfl⟩
      have hcnt : (Multiset.replicate m q + P).count q = m := by
        rw [Multiset.count_add, Multiset.count_replicate, if_pos rfl,
          Multiset.count_eq_zero.mpr (fun hq' => absurd (hP_lt q hq') (Nat.lt_irrefl _)), add_zero]
      rw [hookBase_replicate_same]
      exact hm c hc1 hqc r (by omega)
    · have hlt : q < p := hP_lt q hqP
      have hcnt : (Multiset.replicate m p + P).count q = P.count q := by
        rw [Multiset.count_add, Multiset.count_replicate, if_neg (by omega), zero_add]
      have hhb : hookBase (Multiset.replicate m p + P) q c = hookBase P q c :=
        hookBase_add_gt (fun x hx => by rw [Multiset.mem_replicate] at hx; rw [hx.2]; exact hlt)
      rw [hhb]
      exact hP_core q hqP c hc1 hqc r (by omega)

private def validSet (s k i : ℕ) (P : Multiset ℕ) : Set (Multiset ℕ) :=
  {Q : Multiset ℕ | (∀ p ∈ Q, ∃ j, i ≤ j ∧ j < i + k ∧ p = 2 ^ j) ∧ IsCore s (Q + P)}

private lemma validSet_finite_and_ncard {s : ℕ} (hs : 1 ≤ s) :
    ∀ k i (P : Multiset ℕ), (∀ q ∈ P, q < 2 ^ i) → IsCore s P →
      (validSet s k i P).Finite ∧ (validSet s k i P).ncard = countFrom s k i P := by
  intro k
  induction k with
  | zero =>
    intro i P _ hP_core
    have heq : validSet s 0 i P = {0} := by
      ext Q
      simp only [validSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hQ, _⟩
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro p hp
        rcases hQ p hp with ⟨j, hj1, hj2, _⟩
        omega
      · rintro rfl
        refine ⟨fun p hp => absurd hp (Multiset.notMem_zero p), by simpa using hP_core⟩
    rw [heq]
    exact ⟨Set.finite_singleton 0, by simp [countFrom]⟩
  | succ k ih =>
    intro i P hP_lt hP_core
    set p : ℕ := 2 ^ i
    have hp_pos : 1 ≤ p := Nat.one_le_pow i 2 (by norm_num)
    set R : ℕ := room s p P
    let piece : ℕ → Set (Multiset ℕ) :=
      fun m => (fun Q' => Q' + Multiset.replicate m p) '' validSet s k (i + 1) (Multiset.replicate m p + P)
    have hpiece : ∀ m ∈ Finset.range (R + 1),
        (piece m).Finite ∧ (piece m).ncard = countFrom s k (i + 1) (Multiset.replicate m p + P) := by
      intro m hm
      have hm_le : m ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hP'_lt : ∀ q ∈ Multiset.replicate m p + P, q < 2 ^ (i + 1) := by
        intro q hq
        have hp_lt : p < 2 ^ (i + 1) := by
          dsimp [p]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        rcases Multiset.mem_add.mp hq with hrep | hqP
        · rw [Multiset.mem_replicate] at hrep
          rw [hrep.2]
          exact hp_lt
        · exact lt_trans (hP_lt q hqP) hp_lt
      have hP'_core : IsCore s (Multiset.replicate m p + P) :=
        (isCore_replicate_add hs hp_pos hP_lt hP_core m).mpr hm_le
      have ⟨hfin, hcard⟩ := ih (i + 1) (Multiset.replicate m p + P) hP'_lt hP'_core
      refine ⟨hfin.image _, ?_⟩
      rw [Set.ncard_image_of_injective _ (fun _ _ h => add_right_cancel h), hcard]
    have hunion : validSet s (k + 1) i P = ⋃ m ∈ (Finset.range (R + 1) : Set ℕ), piece m := by
      ext Q
      simp only [validSet, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range,
        Set.mem_image, piece]
      constructor
      · rintro ⟨hQ_pow, hQ_core⟩
        set m : ℕ := Q.count p
        have hQ_parts : ∀ q ∈ Q - Multiset.replicate m p, p < q := by
          intro q hq
          have hqQ : q ∈ Q := Multiset.mem_of_le (Multiset.sub_le_self Q (Multiset.replicate m p)) hq
          rcases hQ_pow q hqQ with ⟨j, hij, _, rfl⟩
          have hne : 2 ^ j ≠ p := by
            intro heq
            have hcnt : (Q - Multiset.replicate m p).count p = 0 := by
              rw [Multiset.count_sub, Multiset.count_replicate_self, Nat.sub_self]
            have hpos := Multiset.count_pos.mpr hq
            rw [heq, hcnt] at hpos
            omega
          have hne_j : j ≠ i := fun h => hne (by subst h; rfl)
          dsimp [p]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        have hm_eq : Q = (Q - Multiset.replicate m p) + Multiset.replicate m p := by
          symm
          exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp le_rfl)
        have hm_le : m ≤ R := by
          rw [← isCore_replicate_add hs hp_pos hP_lt hP_core m]
          intro q hq c hc1 hqc r hrm
          rcases Multiset.mem_add.mp hq with hrep | hqP
          · rw [Multiset.mem_replicate] at hrep
            rcases hrep with ⟨hm_ne, rfl⟩
            have hcnt_P' : (Multiset.replicate m p + P).count p = m := by
              rw [Multiset.count_add, Multiset.count_replicate, if_pos rfl,
                Multiset.count_eq_zero.mpr (fun hp' => absurd (hP_lt p hp') (Nat.lt_irrefl _)), add_zero]
            have hpQ : p ∈ Q := Multiset.count_pos.mp (by omega : 0 < Q.count p)
            have hsub_add : Q + P = (Q - Multiset.replicate m p) + (Multiset.replicate m p + P) := by
              rw [← add_assoc, ← hm_eq]
            have hcnt_Q : (Q + P).count p = m := by
              rw [Multiset.count_add,
                Multiset.count_eq_zero.mpr (fun hp' => absurd (hP_lt p hp') (Nat.lt_irrefl _)), add_zero]
            have hhb_eq : hookBase (Q + P) p c = hookBase (Multiset.replicate m p + P) p c := by
              rw [hsub_add]
              exact hookBase_add_gt hQ_parts
            have hres := hQ_core p (Multiset.mem_add.mpr (Or.inl hpQ)) c hc1 hqc r (by omega)
            rwa [hhb_eq] at hres
          · have hlt : q < p := hP_lt q hqP
            have hcnt_P' : (Multiset.replicate m p + P).count q = P.count q := by
              rw [Multiset.count_add, Multiset.count_replicate, if_neg (by omega), zero_add]
            have hhb_P' : hookBase (Multiset.replicate m p + P) q c = hookBase P q c :=
              hookBase_add_gt (fun x hx => by rw [Multiset.mem_replicate] at hx; rw [hx.2]; exact hlt)
            rw [hhb_P']
            exact hP_core q hqP c hc1 hqc r (by omega)
        refine ⟨m, Nat.lt_succ_of_le hm_le, Q - Multiset.replicate m p, ⟨?_, ?_⟩, hm_eq.symm⟩
        · intro q hq
          have hqQ : q ∈ Q := Multiset.mem_of_le (Multiset.sub_le_self Q (Multiset.replicate m p)) hq
          rcases hQ_pow q hqQ with ⟨j, hij, hj_lt, rfl⟩
          have hgt : p < 2 ^ j := hQ_parts (2 ^ j) hq
          have hj_gt : i < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hgt
          exact ⟨j, hj_gt, by omega, rfl⟩
        · rw [← add_assoc, ← hm_eq]
          exact hQ_core
      · rintro ⟨m, _, Q', ⟨hQ'_pow, hQ'_core⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases Multiset.mem_add.mp hq with hqQ' | hrep
          · rcases hQ'_pow q hqQ' with ⟨j, hij, hj_lt, rfl⟩
            exact ⟨j, by omega, by omega, rfl⟩
          · rw [Multiset.mem_replicate] at hrep
            exact ⟨i, le_rfl, by omega, hrep.2⟩
        · rwa [add_assoc]
    have hdisj : ∀ m₁ m₂, m₁ < m₂ → m₂ < R + 1 → Disjoint (piece m₁) (piece m₂) := by
      intro m₁ m₂ hlt _
      rw [Set.disjoint_left]
      rintro Q ⟨Q₁, ⟨hQ₁, _⟩, rfl⟩ ⟨Q₂, ⟨hQ₂, _⟩, heq⟩
      have hcnt1 : (Q₁ + Multiset.replicate m₁ p).count p = m₁ := by
        rw [Multiset.count_add, Multiset.count_replicate, if_pos rfl,
          Multiset.count_eq_zero.mpr (fun hp1 => by
            rcases hQ₁ p hp1 with ⟨j, hij, _, heqp⟩
            have hlt' : p < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hij
            omega),
          zero_add]
      have hcnt2 : (Q₂ + Multiset.replicate m₂ p).count p = m₂ := by
        rw [Multiset.count_add, Multiset.count_replicate, if_pos rfl,
          Multiset.count_eq_zero.mpr (fun hp2 => by
            rcases hQ₂ p hp2 with ⟨j, hij, _, heqp⟩
            have hlt' : p < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hij
            omega),
          zero_add]
      dsimp only at heq
      rw [← heq] at hcnt1
      omega
    have hncard_biUnion : ∀ (N : ℕ) (hfin : ∀ m < N, (piece m).Finite)
        (hd : ∀ m₁ m₂, m₁ < m₂ → m₂ < N → Disjoint (piece m₁) (piece m₂)),
        (⋃ m ∈ (Finset.range N : Set ℕ), piece m).ncard = ∑ m ∈ Finset.range N, (piece m).ncard := by
      intro N
      induction N with
      | zero => intros; simp
      | succ N ihN =>
        intro hfin hd
        have hset : (⋃ m ∈ (Finset.range (N + 1) : Set ℕ), piece m) =
            piece N ∪ ⋃ m ∈ (Finset.range N : Set ℕ), piece m := by
          ext x
          simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_union]
          constructor
          · rintro ⟨m, hm, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
            · exact Or.inr ⟨m, hm', hx⟩
            · exact Or.inl hx
          · rintro (hx | ⟨m, hm, hx⟩)
            · exact ⟨N, Nat.lt_succ_self N, hx⟩
            · exact ⟨m, Nat.lt_succ_of_lt hm, hx⟩
        have hdisjN : Disjoint (piece N) (⋃ m ∈ (Finset.range N : Set ℕ), piece m) := by
          rw [Set.disjoint_iUnion_right]
          intro m
          rw [Set.disjoint_iUnion_right]
          intro hm
          exact (hd m N (Finset.mem_range.mp hm) (Nat.lt_succ_self N)).symm
        have hfinN_lt : (⋃ m ∈ (Finset.range N : Set ℕ), piece m).Finite :=
          (Finset.finite_toSet (Finset.range N)).biUnion
            (fun m hm => hfin m (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)))
        rw [hset, Finset.sum_range_succ, add_comm,
          Set.ncard_union_eq hdisjN (hfin N (Nat.lt_succ_self N)) hfinN_lt]
        rw [ihN (fun m hm => hfin m (Nat.lt_succ_of_lt hm))
          (fun m₁ m₂ h1 h2 => hd m₁ m₂ h1 (Nat.lt_succ_of_lt h2))]
    rw [hunion]
    have hfin_tot : (⋃ m ∈ (Finset.range (R + 1) : Set ℕ), piece m).Finite :=
      (Finset.finite_toSet _).biUnion (fun m hm => (hpiece m hm).1)
    refine ⟨hfin_tot, ?_⟩
    rw [hncard_biUnion (R + 1) (fun m hm => (hpiece m (Finset.mem_range.mpr hm)).1) hdisj]
    have hsum : ∑ m ∈ Finset.range (R + 1), (piece m).ncard =
        ∑ m ∈ Finset.range (R + 1), countFrom s k (i + 1) (Multiset.replicate m p + P) := by
      refine Finset.sum_congr rfl ?_
      intro m hm
      exact (hpiece m hm).2
    rw [hsum]
    have hrange : ∀ n (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m := by
      intro n f
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.sum_append, ihn, Finset.sum_range_succ]
        simp
    symm
    change ((List.range (R + 1)).map (fun m => countFrom s k (i + 1) (Multiset.replicate m p + P))).sum = _
    exact hrange (R + 1) _

private lemma binaryCore_eq_validSet {s : ℕ} (hs : 1 ≤ s) :
    {P : Multiset ℕ | IsBinaryCore s P} = validSet s (Nat.log 2 (2 * s - 1) + 1) 0 0 := by
  ext P
  simp only [Set.mem_ofPred_eq, validSet, add_zero]
  constructor
  · intro hP
    refine ⟨?_, hP.2⟩
    intro p hp
    have hlt := two_pow_lt_two_mul_of_isBinaryCore hs hP hp
    rcases hP.1 p hp with ⟨j, rfl⟩
    have hle : 2 ^ j ≤ 2 * s - 1 := by omega
    have hj : j ≤ Nat.log 2 (2 * s - 1) := Nat.le_log_of_pow_le (by norm_num) hle
    exact ⟨j, Nat.zero_le j, by omega, rfl⟩
  · rintro ⟨hpow, hcore⟩
    refine ⟨?_, hcore⟩
    intro p hp
    rcases hpow p hp with ⟨j, _, _, rfl⟩
    exact ⟨j, rfl⟩

end OMA.S_mo_402670

/-- Proof of `OMA.S_mo_402670.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_402670.main := by
  refine ⟨?_, by decide⟩
  intro s hs
  rw [OMA.S_mo_402670.binaryCore_eq_validSet hs]
  exact (OMA.S_mo_402670.validSet_finite_and_ncard hs (Nat.log 2 (2 * s - 1) + 1) 0 0
    (fun _ h => absurd h (Multiset.notMem_zero _))
    (fun _ h => absurd h (Multiset.notMem_zero _))).2
