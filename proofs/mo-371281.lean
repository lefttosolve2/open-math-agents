import OMAStatements.S_mo_371281

namespace OMA.P_mo_371281

open OMA.S_mo_371281 Metric Filter Set

private def IsSigmaCompact {X : Type} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (⋃ n, K n) = s

private lemma menger_of_rothberger {X : Type} [TopologicalSpace X] (h : Rothberger X) :
    Menger X := by
  intro U hU
  obtain ⟨u, hu, hcov⟩ := h U hU
  refine ⟨fun n => {u n}, ?_, ?_⟩
  · intro n
    exact ⟨Set.singleton_subset_iff.mpr (hu n), Set.finite_singleton _⟩
  · simpa [Set.sUnion_singleton] using hcov

private lemma hurewicz_of_sigmaCompact {X : Type} [TopologicalSpace X]
    (h : IsSigmaCompact (Set.univ : Set X)) : Hurewicz X := by
  obtain ⟨K, hKc, hKu⟩ := h
  intro U hU
  have hsub : ∀ n : ℕ, ∃ V : Set (Set X),
      V ⊆ U n ∧ V.Finite ∧ (⋃ i ≤ n, K i) ⊆ ⋃₀ V := by
    intro n
    have hcomp : IsCompact (⋃ i ∈ Finset.range (n + 1), K i) :=
      (Finset.range (n + 1)).isCompact_biUnion (fun i _ => hKc i)
    have hcov : (⋃ i ∈ Finset.range (n + 1), K i) ⊆ ⋃ u ∈ U n, u := by
      intro x _
      have hx : x ∈ ⋃₀ (U n) := by rw [(hU n).2]; trivial
      simpa [Set.mem_sUnion] using hx
    obtain ⟨t, htU, htfin, htcov⟩ :=
      hcomp.elim_finite_subcover_image (fun u hu => (hU n).1 u hu) hcov
    refine ⟨t, htU, htfin, ?_⟩
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    have hx' : x ∈ ⋃ j ∈ Finset.range (n + 1), K j :=
      Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hxi
    simpa [Set.mem_sUnion] using htcov hx'
  choose V hVU hVfin hVcov using hsub
  refine ⟨V, fun n => ⟨hVU n, hVfin n⟩, ?_⟩
  intro x
  have hx : x ∈ ⋃ n, K n := by rw [hKu]; trivial
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
  rw [Filter.eventually_atTop]
  refine ⟨k, fun n hn => hVcov n ?_⟩
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hn, hxk⟩⟩

private lemma exists_countable_subcover {X : Type} [TopologicalSpace X]
    (hM : Menger X) {U : Set (Set X)} (hU : IsOpenCover U) :
    ∃ C : Set (Set X), C ⊆ U ∧ C.Countable ∧ ⋃₀ C = Set.univ := by
  obtain ⟨V, hV, hcov⟩ := hM (fun _ => U) (fun _ => hU)
  refine ⟨⋃ n, V n, Set.iUnion_subset (fun n => (hV n).1),
    Set.countable_iUnion (fun n => (hV n).2.countable), ?_⟩
  rw [Set.sUnion_iUnion]
  exact hcov

private lemma exists_countable_dense {X : Type} [MetricSpace X] (hM : Menger X) :
    ∃ D : Set X, D.Countable ∧ ∀ (x : X) (r : ℝ), 0 < r → ∃ d ∈ D, dist x d < r := by
  have hlevel : ∀ k : ℕ, ∃ Dk : Set X, Dk.Countable ∧
      ∀ x : X, ∃ d ∈ Dk, dist x d < 1 / ((k : ℝ) + 1) := by
    intro k
    let r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by positivity
    let U : Set (Set X) := Set.range (fun x : X => Metric.ball x r)
    have hU : IsOpenCover U := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, rfl⟩; exact Metric.isOpen_ball
      · ext x; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
        exact ⟨Metric.ball x r, ⟨x, rfl⟩, Metric.mem_ball_self hr⟩
    obtain ⟨C, hCU, hCcnt, hCcov⟩ := exists_countable_subcover hM hU
    have hex : ∀ u : C, ∃ x : X, Metric.ball x r = u.1 := fun u => hCU u.2
    choose f hf using hex
    refine ⟨Set.range f, ?_, ?_⟩
    · haveI : Countable C := hCcnt.to_subtype
      exact Set.countable_range f
    · intro x
      have hx : x ∈ ⋃₀ C := by rw [hCcov]; trivial
      obtain ⟨u, huC, hxu⟩ := Set.mem_sUnion.mp hx
      refine ⟨f ⟨u, huC⟩, Set.mem_range_self (⟨u, huC⟩ : C), ?_⟩
      change x ∈ Metric.ball (f ⟨u, huC⟩) r
      rw [hf ⟨u, huC⟩]
      exact hxu
  choose Dk hDk_cnt hDk_cov using hlevel
  refine ⟨⋃ k, Dk k, Set.countable_iUnion hDk_cnt, ?_⟩
  intro x r hr
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / r)
  obtain ⟨d, hd, hdist⟩ := hDk_cov k x
  refine ⟨d, Set.mem_iUnion.mpr ⟨k, hd⟩, ?_⟩
  have h1 : 1 / ((k : ℝ) + 1) < r := by
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hkpos]
    have h2 : 1 < (k : ℝ) * r := by
      have := (div_lt_iff₀ hr).mp hk
      linarith
    nlinarith
  exact hdist.trans h1

private lemma isSigmaCompact_biUnion {X : Type} [TopologicalSpace X] {ι : Type*}
    {s : Set ι} (hs : s.Countable) {f : ι → Set X} (hf : ∀ i ∈ s, IsSigmaCompact (f i)) :
    IsSigmaCompact (⋃ i ∈ s, f i) := by
  by_cases hne : s.Nonempty
  · obtain ⟨g, hg⟩ := hs.exists_eq_range hne
    have hfg : ∀ n : ℕ, IsSigmaCompact (f (g n)) := fun n => hf (g n) (by rw [hg]; exact ⟨n, rfl⟩)
    choose K hKc hKu using hfg
    refine ⟨fun m => K (Nat.unpair m).1 (Nat.unpair m).2,
      fun m => hKc (Nat.unpair m).1 (Nat.unpair m).2, ?_⟩
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨g (Nat.unpair m).1, ?_, ?_⟩
      · rw [hg]; exact ⟨(Nat.unpair m).1, rfl⟩
      · rw [← hKu (Nat.unpair m).1]
        exact Set.mem_iUnion.mpr ⟨(Nat.unpair m).2, hm⟩
    · rintro ⟨i, hi, hxi⟩
      rw [hg] at hi
      obtain ⟨a, rfl⟩ := hi
      rw [← hKu a] at hxi
      obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp hxi
      refine ⟨Nat.pair a b, ?_⟩
      simpa [Nat.unpair_pair] using hxb
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨fun _ => ∅, fun _ => isCompact_empty, by simp⟩

private lemma isSigmaCompact_union {X : Type} [TopologicalSpace X] {s t : Set X}
    (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) : IsSigmaCompact (s ∪ t) := by
  obtain ⟨K1, hK1c, hK1u⟩ := hs
  obtain ⟨K2, hK2c, hK2u⟩ := ht
  refine ⟨fun n => K1 n ∪ K2 n, fun n => (hK1c n).union (hK2c n), ?_⟩
  rw [Set.iUnion_union_distrib, hK1u, hK2u]

private lemma isSigmaCompact_inter_isOpen {X : Type} [MetricSpace X]
    {D : Set X} (hDcnt : D.Countable)
    (hDden : ∀ (x : X) (r : ℝ), 0 < r → ∃ d ∈ D, dist x d < r)
    {U s : Set X} (hU : IsOpen U) (hs : IsSigmaCompact s) :
    IsSigmaCompact (U ∩ s) := by
  let idx : Set (X × ℚ) := {p | p.1 ∈ D ∧ (0 : ℝ) < (p.2 : ℝ) ∧ Metric.closedBall p.1 (p.2 : ℝ) ⊆ U}
  have hidx_cnt : idx.Countable :=
    (hDcnt.prod Set.countable_univ).mono (fun p hp => Set.mem_prod.mpr ⟨hp.1, Set.mem_univ _⟩)
  have hUeq : U = ⋃ p ∈ idx, Metric.closedBall p.1 (p.2 : ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨d, hd, hxd⟩ := hDden x (r / 3) (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r / 3 < r / 2 by linarith)
      refine Set.mem_biUnion (x := (d, q)) ?_ ?_
      · refine ⟨hd, by linarith, ?_⟩
        intro y hy
        apply hball
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hy
        calc dist y x ≤ dist y d + dist d x := dist_triangle y d x
          _ = dist y d + dist x d := by rw [dist_comm d x]
          _ < (q : ℝ) + r / 3 := by linarith
          _ < r := by linarith
      · rw [Metric.mem_closedBall]
        linarith
    · intro hx
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
      exact hp.2.2 hxp
  obtain ⟨K, hKc, hKu⟩ := hs
  have hEq : U ∩ s = ⋃ p ∈ idx, Metric.closedBall p.1 (p.2 : ℝ) ∩ s := by
    rw [hUeq, Set.iUnion₂_inter]
  rw [hEq]
  apply isSigmaCompact_biUnion hidx_cnt
  intro p _
  refine ⟨fun n => Metric.closedBall p.1 (p.2 : ℝ) ∩ K n,
    fun n => (hKc n).inter_left Metric.isClosed_closedBall, ?_⟩
  rw [← Set.inter_iUnion, hKu]

private lemma exists_sep_seq_of_not_totallyBounded {X : Type} [MetricSpace X]
    {s : Set X} (hs : ¬ TotallyBounded s) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ f : ℕ → X, (∀ k, f k ∈ s) ∧ ∀ i j, i ≠ j → δ ≤ dist (f i) (f j) := by
  rw [Metric.totallyBounded_iff] at hs
  push Not at hs
  obtain ⟨δ, hδ, hncov⟩ := hs
  have hstep : ∀ (n : ℕ) (g : Fin n → X), ∃ x ∈ s, ∀ i : Fin n, δ ≤ dist x (g i) := by
    intro n g
    by_contra h
    push Not at h
    apply hncov (Set.range g) (Set.finite_range g)
    intro x hx
    obtain ⟨i, hi⟩ := h x hx
    exact Set.mem_biUnion (Set.mem_range_self i) (Metric.mem_ball.mpr hi)
  let P : ℕ → Type := fun n =>
    { g : Fin n → X // (∀ i, g i ∈ s) ∧ ∀ i j, i < j → δ ≤ dist (g i) (g j) }
  let build : (n : ℕ) → P n := fun n =>
    Nat.rec
      ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      (fun n prev =>
        let x := Classical.choose (hstep n prev.1)
        let hx := Classical.choose_spec (hstep n prev.1)
        ⟨Fin.snoc (α := fun _ => X) prev.1 x,
          fun i => by
            refine Fin.lastCases ?_ ?_ i
            · simpa using hx.1
            · intro j; simpa using prev.2.1 j,
          fun i j hij => by
            revert hij
            refine Fin.lastCases ?_ ?_ j
            · intro hlt
              have hi : i.val < n := hlt
              let i' : Fin n := ⟨i.val, hi⟩
              have hieq : i = i'.castSucc := by ext; rfl
              rw [hieq]
              simpa [dist_comm] using hx.2 i'
            · intro j' hlt
              have hi : i.val < n := lt_trans hlt j'.isLt
              let i' : Fin n := ⟨i.val, hi⟩
              have hieq : i = i'.castSucc := by ext; rfl
              rw [hieq]
              simpa using prev.2.2 i' j' hlt⟩)
      n
  let f : ℕ → X := fun k => (build (k + 1)).1 (Fin.last k)
  have hcompat : ∀ (m n : ℕ) (h : m ≤ n) (i : Fin m),
      (build n).1 ⟨i.val, lt_of_lt_of_le i.isLt h⟩ = (build m).1 i := by
    intro m n h
    induction n with
    | zero =>
      intro i
      have : m = 0 := Nat.le_zero.mp h
      subst this; exact Fin.elim0 i
    | succ n ih =>
      intro i
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · rfl
      · have hle : m ≤ n := Nat.le_of_lt_succ hlt
        have heq : (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin (n + 1)) =
            (⟨i.val, lt_of_lt_of_le i.isLt hle⟩ : Fin n).castSucc := by ext; rfl
        rw [heq]
        change Fin.snoc (α := fun _ => X) (build n).1 _ (Fin.castSucc _) = _
        rw [Fin.snoc_castSucc]
        exact ih hle i
  refine ⟨δ, hδ, f, ?_, ?_⟩
  · intro k; exact (build (k + 1)).2.1 (Fin.last k)
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : i + 1 ≤ j + 1 := by omega
      have hfi : f i = (build (j + 1)).1 ⟨i, by omega⟩ :=
        (hcompat (i + 1) (j + 1) hle (Fin.last i)).symm
      rw [hfi]
      exact (build (j + 1)).2.2 ⟨i, by omega⟩ (Fin.last j) (by show i < j; exact hlt)
    · have hle : j + 1 ≤ i + 1 := by omega
      have hfj : f j = (build (i + 1)).1 ⟨j, by omega⟩ :=
        (hcompat (j + 1) (i + 1) hle (Fin.last j)).symm
      rw [hfj, dist_comm]
      exact (build (i + 1)).2.2 ⟨j, by omega⟩ (Fin.last i) (by show j < i; exact hlt)

private structure TreeNode (X : Type) (Y : Set X) where
  c : X
  r : ℝ
  hc : c ∈ Y
  hr : 0 < r

private lemma exists_children {X : Type} [MetricSpace X] [CompleteSpace X]
    {Y : Set X} (hYclosed : IsClosed Y)
    (hYnot : ∀ y ∈ Y, ∀ r > 0, ¬ IsCompact (Metric.closedBall y r ∩ Y))
    (node : TreeNode X Y) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ (ch : ℕ → TreeNode X Y),
      (∀ k, (ch k).r ≤ node.r / 4) ∧
      (∀ k, Metric.closedBall (ch k).c (ch k).r ⊆ Metric.closedBall node.c node.r) ∧
      (∀ i j, i ≠ j → ∀ x ∈ Metric.closedBall (ch i).c (ch i).r,
        ∀ y ∈ Metric.closedBall (ch j).c (ch j).r, δ ≤ dist x y) := by
  have hnotTB : ¬ TotallyBounded (Metric.ball node.c (node.r / 2) ∩ Y) := by
    intro hTB
    have hcl_sub : closure (Metric.ball node.c (node.r / 2) ∩ Y) ⊆
        Metric.closedBall node.c (node.r / 2) ∩ Y :=
      closure_minimal (Set.inter_subset_inter_left Y Metric.ball_subset_closedBall)
        (Metric.isClosed_closedBall.inter hYclosed)
    have hnotC : ¬ IsCompact (Metric.closedBall node.c (node.r / 4) ∩ Y) :=
      hYnot node.c node.hc (node.r / 4) (by linarith [node.hr])
    apply hnotC
    have hsub : Metric.closedBall node.c (node.r / 4) ∩ Y ⊆
        Metric.ball node.c (node.r / 2) ∩ Y := by
      refine Set.inter_subset_inter_left Y ?_
      intro x hx
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hx
      linarith [node.hr]
    rw [isCompact_iff_totallyBounded_isComplete]
    exact ⟨hTB.subset hsub, (Metric.isClosed_closedBall.inter hYclosed).isComplete⟩
  obtain ⟨δ0, hδ0, f, hf_mem, hf_sep⟩ := exists_sep_seq_of_not_totallyBounded hnotTB
  let rad : ℝ := min (δ0 / 3) (node.r / 4)
  have hrad_pos : 0 < rad := lt_min (by positivity) (by linarith [node.hr])
  refine ⟨δ0 / 3, by positivity,
    fun k => ⟨f k, rad, (hf_mem k).2, hrad_pos⟩,
    fun _ => min_le_right _ _, ?_, ?_⟩
  · intro k x hx
    rw [Metric.mem_closedBall] at hx ⊢
    have hfk : dist (f k) node.c < node.r / 2 := (hf_mem k).1
    have hrad_le : rad ≤ node.r / 4 := min_le_right _ _
    calc dist x node.c ≤ dist x (f k) + dist (f k) node.c := dist_triangle _ _ _
      _ ≤ rad + node.r / 2 := by linarith
      _ ≤ node.r := by linarith [node.hr]
  · intro i j hij x hx y hy
    rw [Metric.mem_closedBall] at hx hy
    have hrad_le : rad ≤ δ0 / 3 := min_le_left _ _
    have hsep := hf_sep i j hij
    have htri := dist_triangle4 (f i) x y (f j)
    rw [dist_comm (f i) x] at htri
    linarith

private lemma sigmaCompact_of_complete_menger {X : Type} [MetricSpace X] [CompleteSpace X]
    (hM : Menger X) : IsSigmaCompact (Set.univ : Set X) := by
  classical
  by_contra hnotSC
  obtain ⟨D, hDcnt, hDden⟩ := exists_countable_dense hM
  let S : Set (Set X) := {U | IsOpen U ∧ IsSigmaCompact U}
  let G : Set X := ⋃₀ S
  have hGopen : IsOpen G := isOpen_sUnion (fun U hU => hU.1)
  have hGsc : IsSigmaCompact G := by
    let idx : Set (X × ℚ) :=
      {p | p.1 ∈ D ∧ (0 : ℝ) < (p.2 : ℝ) ∧ ∃ U ∈ S, Metric.ball p.1 (p.2 : ℝ) ⊆ U}
    have hidx_cnt : idx.Countable :=
      (hDcnt.prod Set.countable_univ).mono (fun p hp => Set.mem_prod.mpr ⟨hp.1, Set.mem_univ _⟩)
    have hex : ∀ p : idx, ∃ U ∈ S, Metric.ball p.1.1 (p.1.2 : ℝ) ⊆ U := fun p => p.2.2.2
    choose Uf hUfS hUfsub using hex
    have hGeq : G = ⋃ p ∈ idx, if h : p ∈ idx then Uf ⟨p, h⟩ else ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨U, hUS, hxU⟩ := Set.mem_sUnion.mp hx
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUS.1 x hxU
        obtain ⟨d, hd, hxd⟩ := hDden x (r / 3) (by positivity)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r / 3 < r / 2 by linarith)
        have hp : (d, q) ∈ idx := by
          refine ⟨hd, by linarith, U, hUS, ?_⟩
          intro y hy
          apply hball
          rw [Metric.mem_ball] at hy ⊢
          calc dist y x ≤ dist y d + dist d x := dist_triangle y d x
            _ = dist y d + dist x d := by rw [dist_comm d x]
            _ < r := by linarith
        refine Set.mem_biUnion hp ?_
        rw [dif_pos hp]
        exact hUfsub ⟨(d, q), hp⟩ (Metric.mem_ball.mpr (by linarith))
      · intro hx
        obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
        rw [dif_pos hp] at hxp
        exact Set.mem_sUnion.mpr ⟨Uf ⟨p, hp⟩, hUfS ⟨p, hp⟩, hxp⟩
    rw [hGeq]
    apply isSigmaCompact_biUnion hidx_cnt
    intro p hp
    rw [dif_pos hp]
    exact (hUfS ⟨p, hp⟩).2
  let Y : Set X := Gᶜ
  have hYclosed : IsClosed Y := hGopen.isClosed_compl
  have hYne : Y.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hGu : G = Set.univ := compl_empty_iff.mp h
    rw [← hGu] at hnotSC
    exact hnotSC hGsc
  have hYnot : ∀ y ∈ Y, ∀ r > 0, ¬ IsCompact (Metric.closedBall y r ∩ Y) := by
    intro y hy r hr hcomp
    let U : Set X := Metric.ball y r
    have hUopen : IsOpen U := Metric.isOpen_ball
    have hUG : IsSigmaCompact (U ∩ G) := isSigmaCompact_inter_isOpen hDcnt hDden hUopen hGsc
    have hUY : IsSigmaCompact (U ∩ Y) := by
      have hcb_sc : IsSigmaCompact (Metric.closedBall y r ∩ Y) :=
        ⟨fun _ => Metric.closedBall y r ∩ Y, fun _ => hcomp, Set.iUnion_const _⟩
      have hEq : U ∩ Y = U ∩ (Metric.closedBall y r ∩ Y) := by
        ext x; constructor
        · intro ⟨hxU, hxY⟩; exact ⟨hxU, Metric.ball_subset_closedBall hxU, hxY⟩
        · intro ⟨hxU, _, hxY⟩; exact ⟨hxU, hxY⟩
      rw [hEq]
      exact isSigmaCompact_inter_isOpen hDcnt hDden hUopen hcb_sc
    have hUsc : IsSigmaCompact U := by
      have hEq : U = (U ∩ G) ∪ (U ∩ Y) := by
        ext x; by_cases hx : x ∈ G <;> simp [Y, hx]
      rw [hEq]
      exact isSigmaCompact_union hUG hUY
    have hUinG : U ⊆ G := Set.subset_sUnion_of_mem ⟨hUopen, hUsc⟩
    exact hy (hUinG (Metric.mem_ball_self hr))
  obtain ⟨y0, hy0⟩ := hYne
  let root : TreeNode X Y := ⟨y0, 1, hy0, one_pos⟩
  let stepSpec := fun (nd : TreeNode X Y) => exists_children hYclosed hYnot nd
  let sep : TreeNode X Y → ℝ := fun nd => Classical.choose (stepSpec nd)
  have hsep_pos : ∀ nd, 0 < sep nd := fun nd => (Classical.choose_spec (stepSpec nd)).1
  let child : TreeNode X Y → ℕ → TreeNode X Y :=
    fun nd => Classical.choose (Classical.choose_spec (stepSpec nd)).2
  have hchild_rad : ∀ nd k, (child nd k).r ≤ nd.r / 4 :=
    fun nd => (Classical.choose_spec (Classical.choose_spec (stepSpec nd)).2).1
  have hchild_sub : ∀ nd k,
      Metric.closedBall (child nd k).c (child nd k).r ⊆ Metric.closedBall nd.c nd.r :=
    fun nd => (Classical.choose_spec (Classical.choose_spec (stepSpec nd)).2).2.1
  have hchild_sep : ∀ nd i j, i ≠ j →
      ∀ x ∈ Metric.closedBall (child nd i).c (child nd i).r,
      ∀ y ∈ Metric.closedBall (child nd j).c (child nd j).r, sep nd ≤ dist x y :=
    fun nd => (Classical.choose_spec (Classical.choose_spec (stepSpec nd)).2).2.2
  let nodeOf : (ℕ → ℕ) → ℕ → TreeNode X Y := fun α n =>
    Nat.rec root (fun k nd => child nd (α k)) n
  have hnodeOf_succ : ∀ α n, nodeOf α (n + 1) = child (nodeOf α n) (α n) := fun _ _ => rfl
  have hnodeOf_rad : ∀ α n, (nodeOf α n).r ≤ (1 / 4 : ℝ) ^ n := by
    intro α n
    induction n with
    | zero => simp [nodeOf, root]
    | succ n ih =>
      rw [hnodeOf_succ, pow_succ]
      have h1 := hchild_rad (nodeOf α n) (α n)
      linarith
  have hnodeOf_sub : ∀ α {m n : ℕ}, m ≤ n →
      Metric.closedBall (nodeOf α n).c (nodeOf α n).r ⊆
      Metric.closedBall (nodeOf α m).c (nodeOf α m).r := by
    intro α m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (hchild_sub (nodeOf α k) (α k)).trans ih
  have hnodeOf_eq : ∀ α β n, (∀ j < n, α j = β j) → nodeOf α n = nodeOf β n := by
    intro α β n h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hnodeOf_succ, hnodeOf_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
        h n (Nat.lt_succ_self n)]
  have hcauchy : ∀ α : ℕ → ℕ, CauchySeq (fun n => (nodeOf α n).c) := by
    intro α
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
      (show (1 / 4 : ℝ) < 1 by norm_num)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm_in : (nodeOf α m).c ∈ Metric.closedBall (nodeOf α N).c (nodeOf α N).r :=
      hnodeOf_sub α hm (Metric.mem_closedBall_self (le_of_lt (nodeOf α m).hr))
    have hn_in : (nodeOf α n).c ∈ Metric.closedBall (nodeOf α N).c (nodeOf α N).r :=
      hnodeOf_sub α hn (Metric.mem_closedBall_self (le_of_lt (nodeOf α n).hr))
    rw [Metric.mem_closedBall] at hm_in hn_in
    have hrN := hnodeOf_rad α N
    calc dist (nodeOf α m).c (nodeOf α n).c
        ≤ dist (nodeOf α m).c (nodeOf α N).c + dist (nodeOf α N).c (nodeOf α n).c :=
          dist_triangle _ _ _
      _ = dist (nodeOf α m).c (nodeOf α N).c + dist (nodeOf α n).c (nodeOf α N).c := by
          rw [dist_comm (nodeOf α N).c]
      _ ≤ 2 * (nodeOf α N).r := by linarith
      _ ≤ 2 * (1 / 4 : ℝ) ^ N := by linarith
      _ < ε := by linarith
  have hconv : ∀ α : ℕ → ℕ, ∃ x : X, Filter.Tendsto (fun n => (nodeOf α n).c) atTop (nhds x) :=
    fun α => cauchySeq_tendsto_of_complete (hcauchy α)
  choose Φ hΦ using hconv
  have hΦ_mem : ∀ α n, Φ α ∈ Metric.closedBall (nodeOf α n).c (nodeOf α n).r := by
    intro α n
    apply Metric.isClosed_closedBall.mem_of_tendsto (hΦ α)
    rw [Filter.eventually_atTop]
    refine ⟨n, fun m hm => hnodeOf_sub α hm (Metric.mem_closedBall_self (le_of_lt (nodeOf α m).hr))⟩
  have hΦ_inj : Function.Injective Φ := by
    intro α β hEq
    by_contra hne
    have hex : ∃ n, α n ≠ β n := by
      by_contra h; push Not at h; exact hne (funext h)
    let n := Nat.find hex
    have hneq : α n ≠ β n := Nat.find_spec hex
    have hprev : ∀ j < n, α j = β j := fun j hj => by
      by_contra hne'; exact Nat.find_min hex hj hne'
    have hnd : nodeOf α n = nodeOf β n := hnodeOf_eq α β n hprev
    have h1 : Φ α ∈ Metric.closedBall (child (nodeOf α n) (α n)).c (child (nodeOf α n) (α n)).r :=
      hΦ_mem α (n + 1)
    have h2 : Φ β ∈ Metric.closedBall (child (nodeOf α n) (β n)).c (child (nodeOf α n) (β n)).r := by
      rw [hnd]; exact hΦ_mem β (n + 1)
    have hsep := hchild_sep (nodeOf α n) (α n) (β n) hneq (Φ α) h1 (Φ β) h2
    rw [hEq, dist_self] at hsep
    linarith [hsep_pos (nodeOf α n)]
  let B : ℕ → ℕ → Set X := fun n k => {x | ∃ α : ℕ → ℕ, α n ≠ k ∧ Φ α = x}
  have hB_closed : ∀ n k, IsClosed (B n k) := by
    intro n k
    rw [← isSeqClosed_iff_isClosed]
    intro seq x hseq hlim
    choose α hα_ne hα_eq using hseq
    have hcoord : ∀ m : ℕ, ∃ (a : ℕ) (M : ℕ), ∀ i ≥ M, α i m = a := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        have hprev : ∀ j < m, ∃ (a : ℕ) (M : ℕ), ∀ i ≥ M, α i j = a := fun j hj => ih j hj
        choose ap Mp hMp using hprev
        let M0 : ℕ := (Finset.range m).sup (fun j => if hj : j < m then Mp j hj else 0)
        have hM0_eq : ∀ i ≥ M0, ∀ j (hj : j < m), α i j = ap j hj := by
          intro i hi j hj
          apply hMp j hj
          have hle : (if h : j < m then Mp j h else 0) ≤ M0 :=
            Finset.le_sup (f := fun j => if hj : j < m then Mp j hj else 0) (Finset.mem_range.mpr hj)
          rw [dif_pos hj] at hle
          exact le_trans hle hi
        let nd : TreeNode X Y := nodeOf (α M0) m
        have hnd_eq : ∀ i ≥ M0, nodeOf (α i) m = nd := by
          intro i hi
          apply hnodeOf_eq
          intro j hj
          rw [hM0_eq i hi j hj, hM0_eq M0 le_rfl j hj]
        have hδ : 0 < sep nd := hsep_pos nd
        obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.mp hlim (sep nd / 2) (by positivity)
        let M : ℕ := max M0 M1
        refine ⟨α M m, M, fun i hi => ?_⟩
        by_contra hne
        have hi0 : M0 ≤ i := le_trans (le_max_left _ _) hi
        have hM0' : M0 ≤ M := le_max_left _ _
        have hi1 : M1 ≤ i := le_trans (le_max_right _ _) hi
        have hM1' : M1 ≤ M := le_max_right _ _
        have hmem_i : seq i ∈ Metric.closedBall (child nd (α i m)).c (child nd (α i m)).r := by
          rw [← hα_eq i, ← hnd_eq i hi0]; exact hΦ_mem (α i) (m + 1)
        have hmem_M : seq M ∈ Metric.closedBall (child nd (α M m)).c (child nd (α M m)).r := by
          rw [← hα_eq M, ← hnd_eq M hM0']; exact hΦ_mem (α M) (m + 1)
        have hsep_d := hchild_sep nd (α i m) (α M m) hne (seq i) hmem_i (seq M) hmem_M
        have d1 : dist (seq i) x < sep nd / 2 := hM1 i hi1
        have d2 : dist (seq M) x < sep nd / 2 := hM1 M hM1'
        have htri := dist_triangle (seq i) x (seq M)
        rw [dist_comm x (seq M)] at htri
        linarith
    choose β Mβ hMβ using hcoord
    have hβ_eq : Φ β = x := by
      have hdist0 : ∀ m : ℕ, dist x (nodeOf β m).c ≤ (nodeOf β m).r := by
        intro m
        let M0 : ℕ := (Finset.range m).sup Mβ
        have hmem : ∀ i ≥ M0, seq i ∈ Metric.closedBall (nodeOf β m).c (nodeOf β m).r := by
          intro i hi
          have hnd : nodeOf (α i) m = nodeOf β m := by
            apply hnodeOf_eq
            intro j hj
            apply hMβ j
            exact le_trans (Finset.le_sup (f := Mβ) (Finset.mem_range.mpr hj)) hi
          rw [← hα_eq i, ← hnd]
          exact hΦ_mem (α i) m
        have hxmem : x ∈ Metric.closedBall (nodeOf β m).c (nodeOf β m).r :=
          Metric.isClosed_closedBall.mem_of_tendsto hlim
            (Filter.eventually_atTop.mpr ⟨M0, hmem⟩)
        exact Metric.mem_closedBall.mp hxmem
      have hlim2 : Filter.Tendsto (fun m => (nodeOf β m).c) atTop (nhds x) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 4 : ℝ) < 1 by norm_num)
        refine ⟨N, fun m hm => ?_⟩
        rw [dist_comm]
        calc dist x (nodeOf β m).c ≤ (nodeOf β m).r := hdist0 m
          _ ≤ (1 / 4 : ℝ) ^ m := hnodeOf_rad β m
          _ ≤ (1 / 4 : ℝ) ^ N := pow_le_pow_of_le_one (by positivity) (by norm_num) hm
          _ < ε := hN
      exact tendsto_nhds_unique (hΦ β) hlim2
    have hβ_ne : β n ≠ k := by
      rw [← hMβ n (Mβ n) le_rfl]
      exact hα_ne (Mβ n)
    exact ⟨β, hβ_ne, hβ_eq⟩
  let O : ℕ → ℕ → Set X := fun n k => (B n k)ᶜ
  let U : ℕ → Set (Set X) := fun n => Set.range (O n)
  have hU : ∀ n, IsOpenCover (U n) := by
    intro n
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩; exact (hB_closed n k).isOpen_compl
    · ext x
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      by_cases hx : ∃ α : ℕ → ℕ, Φ α = x
      · obtain ⟨α, rfl⟩ := hx
        refine ⟨O n (α n), ⟨α n, rfl⟩, ?_⟩
        rintro ⟨β, hβne, hβeq⟩
        exact hβne (congrFun (hΦ_inj hβeq) n)
      · refine ⟨O n 0, ⟨0, rfl⟩, ?_⟩
        rintro ⟨β, _, hβeq⟩
        exact hx ⟨β, hβeq⟩
  obtain ⟨V, hV, hVcov⟩ := hM U hU
  have hfin_k : ∀ n : ℕ, ∃ F : Finset ℕ, ∀ u ∈ V n, ∃ k ∈ F, u = O n k := by
    intro n
    haveI : Fintype (V n) := (hV n).2.fintype
    have hex : ∀ u : V n, ∃ k : ℕ, O n k = u.1 := fun u => (hV n).1 u.2
    choose kf hkf using hex
    refine ⟨Finset.univ.image kf, fun u hu => ?_⟩
    exact ⟨kf ⟨u, hu⟩, Finset.mem_image_of_mem kf (Finset.mem_univ _), (hkf ⟨u, hu⟩).symm⟩
  choose F hF using hfin_k
  let α : ℕ → ℕ := fun n => (F n).sup id + 1
  have hmem : Φ α ∈ ⋃ n, ⋃₀ (V n) := by rw [hVcov]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨u, huV, hxu⟩ := Set.mem_sUnion.mp hn
  obtain ⟨k, hkF, rfl⟩ := hF n u huV
  have hne : α n ≠ k := by
    have hle : k ≤ (F n).sup id := Finset.le_sup (f := id) hkF
    dsimp [α]
    omega
  exact hxu ⟨α, hne, rfl⟩

end OMA.P_mo_371281

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371281.main) := by
  rintro ⟨X, hM, hComp, hRM, hnotH⟩
  letI : MetricSpace X := hM
  have hMenger : OMA.S_mo_371281.Menger X := by
    rcases hRM with hR | hMg
    · exact OMA.P_mo_371281.menger_of_rothberger hR
    · exact hMg
  exact hnotH (OMA.P_mo_371281.hurewicz_of_sigmaCompact
    (OMA.P_mo_371281.sigmaCompact_of_complete_menger hMenger))
