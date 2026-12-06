import OMAStatements.S_mo_301381
import Mathlib

namespace OMA.P301381

open OMA.S_mo_301381

section Part1

def IsCanon {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ i, f i ≤ i ∧ f (f i) = f i

lemma fin_eq_last_or_castSucc {n : ℕ} (i : Fin (n + 1)) :
    i = Fin.last n ∨ ∃ j : Fin n, i = j.castSucc := by
  by_cases h : i = Fin.last n
  · exact Or.inl h
  · refine Or.inr ⟨⟨i.1, ?_⟩, Fin.ext rfl⟩
    have hi : i.1 ≤ n := Nat.le_of_lt_succ i.2
    exact lt_of_le_of_ne hi (fun hne => h (Fin.ext hne))

lemma isCanon_lastCases {n : ℕ} {c : Fin n → Fin n} {t : Fin (n + 1)}
    (hc : IsCanon c) (ht : t = Fin.last n ∨ ∃ j : Fin n, t = (c j).castSucc) :
    IsCanon (Fin.lastCases t (fun i => (c i).castSucc)) := by
  intro i
  rcases fin_eq_last_or_castSucc i with rfl | ⟨k, rfl⟩
  · simp only [Fin.lastCases_last]
    rcases ht with rfl | ⟨j, rfl⟩
    · simp
    · refine ⟨Fin.le_last _, ?_⟩
      change Fin.lastCases (c j).castSucc (fun i => (c i).castSucc) (c j).castSucc = (c j).castSucc
      rw [Fin.lastCases_castSucc, (hc j).2]
  · simp only [Fin.lastCases_castSucc]
    refine ⟨(hc k).1, ?_⟩
    exact congrArg Fin.castSucc (hc k).2

lemma mem_partitionCodes_iff (n : ℕ) (f : Fin n → Fin n) :
    f ∈ partitionCodes n ↔ IsCanon f := by
  induction n with
  | zero =>
    simp only [partitionCodes, Finset.mem_singleton]
    constructor
    · rintro rfl i; exact Fin.elim0 i
    · intro _; ext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [partitionCodes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, t, ht, rfl⟩
      exact isCanon_lastCases ((ih c).mp hc) (Or.imp_right (fun ⟨a, ha⟩ => ⟨a, ha.symm⟩) ht)
    · intro hf
      let c : Fin n → Fin n := fun i => ⟨(f i.castSucc).1, lt_of_le_of_lt (hf i.castSucc).1 i.2⟩
      have hcast : ∀ i : Fin n, (c i).castSucc = f i.castSucc := fun i => Fin.ext rfl
      have hc : IsCanon c := by
        intro i
        constructor
        · change (f i.castSucc).1 ≤ i.1
          exact (hf i.castSucc).1
        · apply Fin.ext
          change (f (c i).castSucc).1 = (f i.castSucc).1
          rw [hcast i, (hf i.castSucc).2]
      refine ⟨c, (ih c).mpr hc, f (Fin.last n), ?_, ?_⟩
      · rcases fin_eq_last_or_castSucc (f (Fin.last n)) with hlast | ⟨j, hj⟩
        · exact Or.inl hlast
        · refine Or.inr ⟨j, ?_⟩
          rw [hcast j, ← hj, (hf (Fin.last n)).2]
      · ext i
        rcases fin_eq_last_or_castSucc i with rfl | ⟨k, rfl⟩
        · simp
        · simp [hcast k]

lemma pairMask_subset_edges {n : ℕ} (f : Fin n → Fin n) : pairMask f ⊆ edges n :=
  Finset.filter_subset _ _

lemma mem_edges_iff {n : ℕ} (e : Edge n) : e ∈ edges n ↔ e.1 < e.2 := by
  simp [edges]

lemma rounds_subset_edges {n : ℕ} {r : Round n} (hr : r ∈ rounds n) : r ⊆ edges n := by
  simp only [rounds, Finset.mem_image] at hr
  rcases hr with ⟨f, _, rfl⟩
  exact pairMask_subset_edges f

lemma meets_pairMask_iff {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) :
    Meets (pairMask f) i j ↔ f i = f j := by
  unfold Meets pairMask
  simp only [Finset.mem_filter, mem_edges_iff]
  by_cases hij : i = j
  · subst hij; simp
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hmin : min i j = i := min_eq_left hlt.le
      have hmax : max i j = j := max_eq_right hlt.le
      simp [hij, hmin, hmax, hlt]
    · have hmin : min i j = j := min_eq_right hgt.le
      have hmax : max i j = i := max_eq_left hgt.le
      simp [hij, hmin, hmax, hgt, eq_comm]

lemma round_eq_of_meets_iff {n : ℕ} {r1 r2 : Round n}
    (h1 : r1 ⊆ edges n) (h2 : r2 ⊆ edges n)
    (h : ∀ i j, Meets r1 i j ↔ Meets r2 i j) : r1 = r2 := by
  ext ⟨i, j⟩
  by_cases hij : i < j
  · have hne : i ≠ j := hij.ne
    have hm1 := h i j
    simp only [Meets, hne, false_or, min_eq_left hij.le, max_eq_right hij.le] at hm1
    exact hm1
  · have hnot : (i, j) ∉ edges n := by simp [edges, hij]
    exact iff_of_false (fun hmem => hnot (h1 hmem)) (fun hmem => hnot (h2 hmem))

section
open Classical

lemma part1 (n : ℕ) (S : Setoid (Fin n)) :
    ∃! r, r ∈ rounds n ∧ ∀ i j, Meets r i j ↔ S.r i j := by
  let f : Fin n → Fin n := fun i =>
    (Finset.univ.filter (fun j => S.r i j)).min' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, S.refl i⟩⟩
  have hf_rel : ∀ i, S.r i (f i) := fun i =>
    (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
  have hf_eq : ∀ i j, S.r i j → f i = f j := by
    intro i j hij
    dsimp [f]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hik => S.trans (S.symm hij) hik, fun hjk => S.trans hij hjk⟩
  have hf_iff : ∀ i j, f i = f j ↔ S.r i j := by
    intro i j
    constructor
    · intro h
      have h1 := hf_rel i
      have h2 := hf_rel j
      rw [h] at h1
      exact S.trans h1 (S.symm h2)
    · exact hf_eq i j
  have hf_canon : IsCanon f := by
    intro i
    constructor
    · exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, S.refl i⟩)
    · exact hf_eq (f i) i (S.symm (hf_rel i))
  have hf_mem : f ∈ partitionCodes n := (mem_partitionCodes_iff n f).mpr hf_canon
  refine ⟨pairMask f, ⟨Finset.mem_image_of_mem pairMask hf_mem, fun i j => (meets_pairMask_iff f i j).trans (hf_iff i j)⟩, ?_⟩
  rintro r' ⟨hr'_mem, hr'_iff⟩
  refine round_eq_of_meets_iff (rounds_subset_edges hr'_mem) (pairMask_subset_edges f) ?_
  intro i j
  exact (hr'_iff i j).trans ((meets_pairMask_iff f i j).trans (hf_iff i j)).symm

lemma mem_rounds_iff (n : ℕ) (r : Round n) :
    r ∈ rounds n ↔ ∃ f : Fin n → Fin n, pairMask f = r := by
  constructor
  · intro hr
    simp only [rounds, Finset.mem_image] at hr
    rcases hr with ⟨f, _, rfl⟩
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    let S : Setoid (Fin n) := Setoid.ker f
    rcases part1 n S with ⟨r', ⟨hr'_mem, hr'_iff⟩, _⟩
    have heq : r' = pairMask f := by
      refine round_eq_of_meets_iff (rounds_subset_edges hr'_mem) (pairMask_subset_edges f) ?_
      intro i j
      exact (hr'_iff i j).trans (meets_pairMask_iff f i j).symm
    rwa [← heq]

lemma empty_mem_rounds (n : ℕ) : (∅ : Round n) ∈ rounds n := by
  rw [mem_rounds_iff]
  refine ⟨id, ?_⟩
  ext ⟨i, j⟩
  simp only [pairMask, Finset.mem_filter, mem_edges_iff, Finset.notMem_empty, iff_false, not_and]
  intro hlt
  exact ne_of_lt hlt

end

end Part1

section Part2

lemma mem_coverSearch_iff {E : Type*} [LinearOrder E] (rows : Finset (Finset E)) :
    ∀ (t : ℕ) (U : Finset E), U.card ≤ t → ∀ K,
      K ∈ coverSearch rows t U ↔ IsExactCover rows U K := by
  intro t
  induction t with
  | zero =>
    intro U hU K
    have hUe : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    subst hUe
    simp only [coverSearch, ↓reduceIte, Finset.mem_singleton, IsExactCover]
    constructor
    · rintro rfl
      refine ⟨fun r hr => False.elim (Finset.notMem_empty r hr), fun u hu => False.elim (Finset.notMem_empty u hu)⟩
    · rintro ⟨hK, _⟩
      ext r
      simp only [Finset.notMem_empty, iff_false]
      intro hr
      rcases hK r hr with ⟨_, ⟨x, hx⟩, hsub⟩
      exact Finset.notMem_empty x (hsub hx)
  | succ t ih =>
    intro U hU K
    by_cases hu : U.Nonempty
    · have hcov : coverSearch rows (t + 1) U =
          (rows.filter (fun r => U.min' hu ∈ r ∧ r ⊆ U)).biUnion fun r =>
            (coverSearch rows t (U \ r)).image (insert r) := by
        simp [coverSearch, hu]
      rw [hcov]
      constructor
      · intro hmem
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hmem
        rcases hmem with ⟨r, ⟨hr_rows, hmin_r, hr_sub⟩, K', hK', rfl⟩
        have hlt : (U \ r).card < U.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩)
          have hmem' : U.min' hu ∈ U \ r := heq.symm ▸ Finset.min'_mem U hu
          exact (Finset.mem_sdiff.mp hmem').2 hmin_r
        have hle : (U \ r).card ≤ t := Nat.le_of_lt_succ (lt_of_lt_of_le hlt hU)
        have hcovK' : IsExactCover rows (U \ r) K' := (ih (U \ r) hle K').mp hK'
        rcases hcovK' with ⟨hK'_prop, hK'_uniq⟩
        refine ⟨?_, ?_⟩
        · intro r' hr'
          rcases Finset.mem_insert.mp hr' with rfl | hr'K'
          · exact ⟨hr_rows, ⟨U.min' hu, hmin_r⟩, hr_sub⟩
          · rcases hK'_prop r' hr'K' with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, h3.trans Finset.sdiff_subset⟩
        · intro u huU
          by_cases hur : u ∈ r
          · refine ⟨r, ⟨Finset.mem_insert_self r K', hur⟩, ?_⟩
            rintro r' ⟨hr'mem, hur'⟩
            rcases Finset.mem_insert.mp hr'mem with rfl | hr'K'
            · rfl
            · exact absurd hur (Finset.mem_sdiff.mp ((hK'_prop r' hr'K').2.2 hur')).2
          · have hu_diff : u ∈ U \ r := Finset.mem_sdiff.mpr ⟨huU, hur⟩
            rcases hK'_uniq u hu_diff with ⟨r', ⟨hr'K', hur'⟩, hr'uniq⟩
            refine ⟨r', ⟨Finset.mem_insert_of_mem hr'K', hur'⟩, ?_⟩
            rintro r'' ⟨hr''mem, hur''⟩
            rcases Finset.mem_insert.mp hr''mem with rfl | hr''K'
            · exact absurd hur'' hur
            · exact hr'uniq r'' ⟨hr''K', hur''⟩
      · intro hcov
        rcases hcov with ⟨hK_prop, hK_uniq⟩
        rcases hK_uniq (U.min' hu) (Finset.min'_mem U hu) with ⟨r, ⟨hrK, hmin_r⟩, hr_uniq⟩
        rcases hK_prop r hrK with ⟨hr_rows, _, hr_sub⟩
        let K' := K.erase r
        have hlt : (U \ r).card < U.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩)
          have hmem' : U.min' hu ∈ U \ r := heq.symm ▸ Finset.min'_mem U hu
          exact (Finset.mem_sdiff.mp hmem').2 hmin_r
        have hle : (U \ r).card ≤ t := Nat.le_of_lt_succ (lt_of_lt_of_le hlt hU)
        have hcovK' : IsExactCover rows (U \ r) K' := by
          refine ⟨?_, ?_⟩
          · intro r' hr'
            have hr'K : r' ∈ K := Finset.mem_of_mem_erase hr'
            have hr'ne : r' ≠ r := Finset.ne_of_mem_erase hr'
            rcases hK_prop r' hr'K with ⟨h1, h2, h3⟩
            refine ⟨h1, h2, fun u hu_r' => Finset.mem_sdiff.mpr ⟨h3 hu_r', fun hu_r => ?_⟩⟩
            rcases hK_uniq u (h3 hu_r') with ⟨r0, _, hr0_uniq⟩
            exact hr'ne ((hr0_uniq r' ⟨hr'K, hu_r'⟩).trans (hr0_uniq r ⟨hrK, hu_r⟩).symm)
          · intro u hu_diff
            have huU : u ∈ U := (Finset.mem_sdiff.mp hu_diff).1
            have hur : u ∉ r := (Finset.mem_sdiff.mp hu_diff).2
            rcases hK_uniq u huU with ⟨r', ⟨hr'K, hur'⟩, hr'uniq⟩
            have hr'ne : r' ≠ r := fun heq => hur (heq ▸ hur')
            refine ⟨r', ⟨Finset.mem_erase.mpr ⟨hr'ne, hr'K⟩, hur'⟩, ?_⟩
            rintro r'' ⟨hr''K', hur''⟩
            exact hr'uniq r'' ⟨Finset.mem_of_mem_erase hr''K', hur''⟩
        have hK'_mem : K' ∈ coverSearch rows t (U \ r) := (ih (U \ r) hle K').mpr hcovK'
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        refine ⟨r, ⟨hr_rows, hmin_r, hr_sub⟩, K', hK'_mem, ?_⟩
        exact Finset.insert_erase hrK
    · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      subst hUe
      simp only [coverSearch, hu, ↓reduceDIte, Finset.mem_singleton, IsExactCover]
      constructor
      · rintro rfl
        refine ⟨fun r hr => False.elim (Finset.notMem_empty r hr), fun u hu => False.elim (Finset.notMem_empty u hu)⟩
      · rintro ⟨hK, _⟩
        ext r
        simp only [Finset.notMem_empty, iff_false]
        intro hr
        rcases hK r hr with ⟨_, ⟨x, hx⟩, hsub⟩
        exact Finset.notMem_empty x (hsub hx)

lemma mem_exactCovers_iff {E : Type*} [LinearOrder E] (rows : Finset (Finset E))
    (U : Finset E) (K : Finset (Finset E)) :
    K ∈ exactCovers rows U ↔ IsExactCover rows U K :=
  mem_coverSearch_iff rows U.card U le_rfl K

lemma mem_labeled_iff (n : ℕ) (K : Schedule n) :
    K ∈ labeled n ↔ IsKlatsch K := by
  unfold labeled
  simp only [Finset.mem_union, Finset.mem_image, mem_exactCovers_iff]
  constructor
  · rintro (h | ⟨K', hK', rfl⟩)
    · rcases h with ⟨hrows, huniq⟩
      refine ⟨fun r hr => (mem_rounds_iff n r).mp (hrows r hr).1, ?_⟩
      intro e he
      rcases huniq e he with ⟨r, hr, hu⟩
      exact ⟨r, hr, hu⟩
    · rcases hK' with ⟨hrows, huniq⟩
      refine ⟨?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrK'
        · exact (mem_rounds_iff n ∅).mp (empty_mem_rounds n)
        · exact (mem_rounds_iff n r).mp (hrows r hrK').1
      · intro e he
        rcases huniq e he with ⟨r, ⟨hrK', her⟩, hu⟩
        refine ⟨r, ⟨Finset.mem_insert_of_mem hrK', her⟩, ?_⟩
        rintro r' ⟨hr'ins, her'⟩
        rcases Finset.mem_insert.mp hr'ins with rfl | hr'K'
        · exact False.elim (Finset.notMem_empty e her')
        · exact hu r' ⟨hr'K', her'⟩
  · rintro ⟨hK_rounds, hK_uniq⟩
    let K' := K.erase ∅
    have hK'_cov : IsExactCover (rounds n) (edges n) K' := by
      refine ⟨?_, ?_⟩
      · intro r hr
        have hrK : r ∈ K := Finset.mem_of_mem_erase hr
        have hrne : r ≠ ∅ := Finset.ne_of_mem_erase hr
        rcases hK_rounds r hrK with ⟨f, rfl⟩
        exact ⟨(mem_rounds_iff n (pairMask f)).mpr ⟨f, rfl⟩,
          Finset.nonempty_iff_ne_empty.mpr hrne, pairMask_subset_edges f⟩
      · intro e he
        rcases hK_uniq e he with ⟨r, ⟨hrK, her⟩, hu⟩
        have hrne : r ≠ ∅ := fun h => by subst h; exact Finset.notMem_empty e her
        refine ⟨r, ⟨Finset.mem_erase.mpr ⟨hrne, hrK⟩, her⟩, ?_⟩
        rintro r' ⟨hr'K', her'⟩
        exact hu r' ⟨Finset.mem_of_mem_erase hr'K', her'⟩
    by_cases he : (∅ : Round n) ∈ K
    · right
      exact ⟨K', hK'_cov, Finset.insert_erase he⟩
    · left
      rwa [show K = K' from (Finset.erase_eq_of_notMem he).symm]

lemma isKlatsch_card_le {n : ℕ} {K : Schedule n} (hK : IsKlatsch K) :
    K.card ≤ (edges n).card + 1 := by
  let K' := K.erase ∅
  have hcov : IsExactCover (rounds n) (edges n) K' := by
    rcases hK with ⟨hK_rounds, hK_uniq⟩
    refine ⟨?_, ?_⟩
    · intro r hr
      have hrK : r ∈ K := Finset.mem_of_mem_erase hr
      have hrne : r ≠ ∅ := Finset.ne_of_mem_erase hr
      rcases hK_rounds r hrK with ⟨f, rfl⟩
      exact ⟨(mem_rounds_iff n _).mpr ⟨f, rfl⟩, Finset.nonempty_iff_ne_empty.mpr hrne, pairMask_subset_edges f⟩
    · intro e he
      rcases hK_uniq e he with ⟨r, ⟨hrK, her⟩, hu⟩
      have hrne : r ≠ ∅ := fun h => by subst h; exact Finset.notMem_empty e her
      refine ⟨r, ⟨Finset.mem_erase.mpr ⟨hrne, hrK⟩, her⟩, ?_⟩
      rintro r' ⟨hr'K', her'⟩
      exact hu r' ⟨Finset.mem_of_mem_erase hr'K', her'⟩
  rcases hcov with ⟨hrows, huniq⟩
  have hdisj : (K' : Set (Round n)).PairwiseDisjoint id := by
    intro r1 hr1 r2 hr2 hne
    dsimp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro e he1 he2
    have heE : e ∈ edges n := (hrows r1 hr1).2.2 he1
    rcases huniq e heE with ⟨r0, _, hu⟩
    exact hne ((hu r1 ⟨hr1, he1⟩).trans (hu r2 ⟨hr2, he2⟩).symm)
  have hcardK' : K'.card ≤ (edges n).card := by
    calc K'.card = ∑ _ ∈ K', 1 := by simp
      _ ≤ ∑ r ∈ K', r.card := Finset.sum_le_sum (fun r hr => Finset.card_pos.mpr (hrows r hr).2.1)
      _ = (K'.biUnion id).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (edges n).card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun r hr => (hrows r hr).2.2))
  have hsub : K ⊆ insert ∅ K' := by
    intro r hr
    by_cases h : r = ∅
    · subst h; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hr⟩)
  calc K.card ≤ (insert ∅ K').card := Finset.card_le_card hsub
    _ ≤ K'.card + 1 := Finset.card_insert_le _ _
    _ ≤ (edges n).card + 1 := Nat.add_le_add_right hcardK' 1

end Part2

section Part3

lemma moveEdge_one {n : ℕ} (e : Edge n) : moveEdge (1 : Equiv.Perm (Fin n)) e = e := by
  unfold moveEdge
  split_ifs with h
  · simp [min_eq_left h.le, max_eq_right h.le]
  · rfl

lemma moveEdge_mem_edges {n : ℕ} (σ : Equiv.Perm (Fin n)) {e : Edge n} (he : e ∈ edges n) :
    moveEdge σ e ∈ edges n := by
  rw [mem_edges_iff] at he ⊢
  unfold moveEdge
  rw [if_pos he]
  exact min_lt_max.mpr (σ.injective.ne he.ne)

lemma moveEdge_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) {e : Edge n} (he : e ∈ edges n) :
    moveEdge σ (moveEdge τ e) = moveEdge (σ * τ) e := by
  rw [mem_edges_iff] at he
  have hlt : min (τ e.1) (τ e.2) < max (τ e.1) (τ e.2) := min_lt_max.mpr (τ.injective.ne he.ne)
  simp only [moveEdge, if_pos he, if_pos hlt]
  rcases lt_or_gt_of_ne (τ.injective.ne he.ne) with h1 | h2
  · simp [min_eq_left h1.le, max_eq_right h1.le]
  · simp [min_eq_right h2.le, max_eq_left h2.le, min_comm, max_comm]

lemma moveEdge_inv_cancel {n : ℕ} (σ : Equiv.Perm (Fin n)) {e : Edge n} (he : e ∈ edges n) :
    moveEdge σ⁻¹ (moveEdge σ e) = e := by
  rw [moveEdge_mul σ⁻¹ σ he, inv_mul_cancel, moveEdge_one]

lemma moveRound_one {n : ℕ} (r : Round n) : moveRound (1 : Equiv.Perm (Fin n)) r = r := by
  ext e
  simp only [moveRound, Finset.mem_image, moveEdge_one]
  exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun he => ⟨e, he, rfl⟩⟩

lemma moveRound_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) {r : Round n} (hr : r ⊆ edges n) :
    moveRound σ (moveRound τ r) = moveRound (σ * τ) r := by
  unfold moveRound
  rw [Finset.image_image]
  refine Finset.image_congr ?_
  intro e he
  exact moveEdge_mul σ τ (hr he)

lemma moveRound_pairMask {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n) :
    moveRound σ (pairMask f) = pairMask (fun i => f (σ⁻¹ i)) := by
  ext e'
  simp only [moveRound, Finset.mem_image, pairMask, Finset.mem_filter, mem_edges_iff]
  constructor
  · rintro ⟨e, ⟨he, hfe⟩, rfl⟩
    have he' : moveEdge σ e ∈ edges n := moveEdge_mem_edges σ ((mem_edges_iff e).mpr he)
    rw [mem_edges_iff] at he'
    refine ⟨he', ?_⟩
    simp only [moveEdge, if_pos he]
    rcases lt_or_gt_of_ne (σ.injective.ne he.ne) with h1 | h2
    · simp only [min_eq_left h1.le, max_eq_right h1.le]
      change f (σ.symm (σ e.1)) = f (σ.symm (σ e.2))
      rw [σ.symm_apply_apply, σ.symm_apply_apply]
      exact hfe
    · simp only [min_eq_right h2.le, max_eq_left h2.le]
      change f (σ.symm (σ e.2)) = f (σ.symm (σ e.1))
      rw [σ.symm_apply_apply, σ.symm_apply_apply]
      exact hfe.symm
  · rintro ⟨he', hfe'⟩
    have hinv_back : moveEdge σ (moveEdge σ⁻¹ e') = e' := by
      have h := moveEdge_inv_cancel σ⁻¹ ((mem_edges_iff e').mpr he')
      rwa [inv_inv] at h
    refine ⟨moveEdge σ⁻¹ e', ?_, hinv_back⟩
    have he : moveEdge σ⁻¹ e' ∈ edges n := moveEdge_mem_edges σ⁻¹ ((mem_edges_iff e').mpr he')
    rw [mem_edges_iff] at he
    refine ⟨he, ?_⟩
    simp only [moveEdge, if_pos he']
    rcases lt_or_gt_of_ne (σ⁻¹.injective.ne he'.ne) with h1 | h2
    · simp only [min_eq_left h1.le, max_eq_right h1.le]
      exact hfe'
    · simp only [min_eq_right h2.le, max_eq_left h2.le]
      exact hfe'.symm

lemma moveEdge_mem_moveRound_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {r : Round n} (hr : r ⊆ edges n)
    {e : Edge n} (he : e ∈ edges n) :
    moveEdge σ e ∈ moveRound σ r ↔ e ∈ r := by
  unfold moveRound
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e', he', h⟩
    have hinj := congrArg (moveEdge σ⁻¹) h
    rw [moveEdge_inv_cancel σ (hr he'), moveEdge_inv_cancel σ he] at hinj
    rwa [← hinj]
  · intro he'
    exact ⟨e, he', rfl⟩

lemma relabel_one {n : ℕ} (K : Schedule n) : relabel (1 : Equiv.Perm (Fin n)) K = K := by
  ext r
  simp only [relabel, Finset.mem_image, moveRound_one]
  exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hr => ⟨r, hr, rfl⟩⟩

lemma relabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) {K : Schedule n} (hK : IsKlatsch K) :
    relabel σ (relabel τ K) = relabel (σ * τ) K := by
  unfold relabel
  rw [Finset.image_image]
  refine Finset.image_congr ?_
  intro r hr
  rcases hK.1 r hr with ⟨f, rfl⟩
  exact moveRound_mul σ τ (pairMask_subset_edges f)

lemma isKlatsch_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) {K : Schedule n} (hK : IsKlatsch K) :
    IsKlatsch (relabel σ K) := by
  rcases hK with ⟨hrounds, huniq⟩
  refine ⟨?_, ?_⟩
  · intro r' hr'
    simp only [relabel, Finset.mem_image] at hr'
    rcases hr' with ⟨r, hrK, rfl⟩
    rcases hrounds r hrK with ⟨f, rfl⟩
    exact ⟨fun i => f (σ⁻¹ i), (moveRound_pairMask σ f).symm⟩
  · intro e' he'
    let e := moveEdge σ⁻¹ e'
    have he : e ∈ edges n := moveEdge_mem_edges σ⁻¹ he'
    have hinv : moveEdge σ e = e' := by
      dsimp [e]
      rw [moveEdge_mul σ σ⁻¹ he', mul_inv_cancel, moveEdge_one]
    rcases huniq e he with ⟨r, ⟨hrK, her⟩, hu⟩
    rcases hrounds r hrK with ⟨f, rfl⟩
    refine ⟨moveRound σ (pairMask f), ⟨Finset.mem_image_of_mem _ hrK, ?_⟩, ?_⟩
    · rw [← hinv]
      exact (moveEdge_mem_moveRound_iff σ (pairMask_subset_edges f) he).mpr her
    · rintro r' ⟨hr'rel, her'⟩
      simp only [relabel, Finset.mem_image] at hr'rel
      rcases hr'rel with ⟨r0, hr0K, rfl⟩
      rcases hrounds r0 hr0K with ⟨g, rfl⟩
      have her0 : e ∈ pairMask g := by
        rw [← hinv] at her'
        exact (moveEdge_mem_moveRound_iff σ (pairMask_subset_edges g) he).mp her'
      rw [hu (pairMask g) ⟨hr0K, her0⟩]

lemma fastOrbitAux_spec {A G : Type*} [LinearOrder A] [Fintype G] [Group G]
    (X : Finset A) (act : G → A → A)
    (hXinv : ∀ g x, x ∈ X → act g x ∈ X)
    (hone : ∀ x ∈ X, act 1 x = x)
    (hmul : ∀ g h x, x ∈ X → act g (act h x) = act (g * h) x) :
    ∀ (k : ℕ) (Y : Finset A), Y ⊆ X → Y.card ≤ k → (∀ g y, y ∈ Y → act g y ∈ Y) →
      fastOrbitAux act k Y ⊆ Y ∧
      ∀ y ∈ Y, ∃! R, R ∈ fastOrbitAux act k Y ∧ ∃ g : G, act g y = R := by
  intro k
  induction k with
  | zero =>
    intro Y _ hY _
    have hYe : Y = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hY)
    subst hYe
    simp [fastOrbitAux]
  | succ k ih =>
    intro Y hYX hY hYinv
    by_cases hne : Y.Nonempty
    · have hdef : fastOrbitAux act (k + 1) Y =
          insert (Y.min' hne) (fastOrbitAux act k (Y \ orbitOf act (Y.min' hne))) := by
        simp [fastOrbitAux, hne]
      rw [hdef]
      let a := Y.min' hne
      have haY : a ∈ Y := Finset.min'_mem Y hne
      have haX : a ∈ X := hYX haY
      have ha_orb : a ∈ orbitOf act a := by
        rw [orbitOf, Finset.mem_image]
        exact ⟨1, Finset.mem_univ _, hone a haX⟩
      have hlt : (Y \ orbitOf act a).card < Y.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩)
        have hmem' : a ∈ Y \ orbitOf act a := heq.symm ▸ haY
        exact (Finset.mem_sdiff.mp hmem').2 ha_orb
      have hle : (Y \ orbitOf act a).card ≤ k := Nat.le_of_lt_succ (lt_of_lt_of_le hlt hY)
      have hdiff_sub : Y \ orbitOf act a ⊆ X := fun y hy => hYX (Finset.mem_sdiff.mp hy).1
      have hdiff_inv : ∀ g y, y ∈ Y \ orbitOf act a → act g y ∈ Y \ orbitOf act a := by
        intro g y hy
        rw [Finset.mem_sdiff] at hy ⊢
        have hyX : y ∈ X := hYX hy.1
        refine ⟨hYinv g y hy.1, fun horb => hy.2 ?_⟩
        rw [orbitOf, Finset.mem_image] at horb ⊢
        rcases horb with ⟨h, _, hh⟩
        refine ⟨g⁻¹ * h, Finset.mem_univ _, ?_⟩
        rw [← hmul g⁻¹ h a haX, hh, hmul g⁻¹ g y hyX, inv_mul_cancel, hone y hyX]
      rcases ih (Y \ orbitOf act a) hdiff_sub hle hdiff_inv with ⟨hsub, huniq⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact haY
        · exact (Finset.mem_sdiff.mp (hsub hx')).1
      · intro y hyY
        have hyX : y ∈ X := hYX hyY
        by_cases hy_orb : y ∈ orbitOf act a
        · rw [orbitOf, Finset.mem_image] at hy_orb
          rcases hy_orb with ⟨g, _, hga⟩
          refine ⟨a, ⟨Finset.mem_insert_self a _, g⁻¹, ?_⟩, ?_⟩
          · rw [← hga, hmul g⁻¹ g a haX, inv_mul_cancel, hone a haX]
          · rintro R ⟨hRmem, h, rfl⟩
            rcases Finset.mem_insert.mp hRmem with hRa | hRdiff
            · exact hRa
            · have hRin : act h y ∈ Y \ orbitOf act a := hsub hRdiff
              exfalso
              apply (Finset.mem_sdiff.mp hRin).2
              rw [orbitOf, Finset.mem_image]
              refine ⟨h * g, Finset.mem_univ _, ?_⟩
              rw [← hmul h g a haX, hga]
        · have hy_diff : y ∈ Y \ orbitOf act a := Finset.mem_sdiff.mpr ⟨hyY, hy_orb⟩
          rcases huniq y hy_diff with ⟨R, ⟨hRmem, hRorb⟩, hRuniq⟩
          refine ⟨R, ⟨Finset.mem_insert_of_mem hRmem, hRorb⟩, ?_⟩
          rintro R' ⟨hR'mem, g, rfl⟩
          rcases Finset.mem_insert.mp hR'mem with hR'a | hR'diff
          · exfalso
            apply hy_orb
            rw [orbitOf, Finset.mem_image]
            refine ⟨g⁻¹, Finset.mem_univ _, ?_⟩
            dsimp only [a] at hR'a ⊢
            rw [← hR'a, hmul g⁻¹ g y hyX, inv_mul_cancel, hone y hyX]
          · exact hRuniq (act g y) ⟨hR'diff, g, rfl⟩
    · have hYe : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hYe
      simp [fastOrbitAux]

end Part3

end OMA.P301381

open OMA.S_mo_301381 OMA.P301381 in
theorem OMA.solution : type_of% @OMA.S_mo_301381.main := by
  intro n
  letI := LinearOrder.lift' (scheduleKey n) (scheduleKey n).injective
  have hone : ∀ S ∈ labeled n, relabel (1 : Equiv.Perm (Fin n)) S = S := fun S _ => relabel_one S
  have hmul : ∀ σ τ S, S ∈ labeled n → relabel σ (relabel τ S) = relabel (σ * τ) S :=
    fun σ τ S hS => relabel_mul σ τ ((mem_labeled_iff n S).mp hS)
  have hinv : ∀ σ S, S ∈ labeled n → relabel σ S ∈ labeled n :=
    fun σ S hS => (mem_labeled_iff n _).mpr (isKlatsch_relabel σ ((mem_labeled_iff n S).mp hS))
  have hspec := fastOrbitAux_spec (labeled n) relabel hinv hone hmul (labeled n).card (labeled n)
    (Finset.Subset.refl _) le_rfl hinv
  change (∀ S : Setoid (Fin n), ∃! r, r ∈ rounds n ∧ ∀ i j, Meets r i j ↔ S.r i j) ∧
      (∀ K ∈ fastOrbitAux relabel (labeled n).card (labeled n), IsKlatsch K) ∧
      (∀ K : Schedule n, IsKlatsch K →
        (∃! R, R ∈ fastOrbitAux relabel (labeled n).card (labeled n) ∧ ∃ σ : Equiv.Perm (Fin n), relabel σ K = R) ∧
        K.card ≤ (edges n).card + 1)
  refine ⟨part1 n, ?_, ?_⟩
  · intro K hK
    exact (mem_labeled_iff n K).mp (hspec.1 hK)
  · intro K hK
    exact ⟨hspec.2 K ((mem_labeled_iff n K).mpr hK), isKlatsch_card_le hK⟩
