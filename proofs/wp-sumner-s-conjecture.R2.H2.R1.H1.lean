import OMAReductions.R_wp_sumner_s_conjecture_R2_H2_R1
import Mathlib

open OMA.S_wp_sumner_s_conjecture SimpleGraph


section Tree

variable {W : Type} [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj]

private lemma three_nbrs (hd : ∀ w, T.degree w ≤ 2) {x a b c : W} (ha : T.Adj x a) (hb : T.Adj x b)
    (hc : T.Adj x c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have h3 : 2 < (T.neighborFinset x).card :=
    Finset.two_lt_card_iff.mpr ⟨a, b, c, (T.mem_neighborFinset x a).mpr ha,
      (T.mem_neighborFinset x b).mpr hb, (T.mem_neighborFinset x c).mpr hc, hab, hac, hbc⟩
  have h2 := hd x
  rw [← T.card_neighborFinset_eq_degree] at h2
  omega

-- Credit: the longest-path argument in GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H2.
private lemma tree_path (hT : T.IsTree) (hd : ∀ w, T.degree w ≤ 2) :
    ∃ e : Fin (Fintype.card W) ≃ W, ∀ i j, T.Adj (e i) (e j) ↔
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := by
  classical
  obtain ⟨w0⟩ := hT.connected.nonempty
  let P : ℕ → Prop := fun L => ∃ u v : W, ∃ p : T.Walk u v, p.IsPath ∧ p.length = L
  have P0 : P 0 := ⟨w0, w0, Walk.nil, Walk.IsPath.nil, rfl⟩
  obtain ⟨u, v, p, hp, hpL⟩ : P (Nat.findGreatest P (Fintype.card W)) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) P0
  set L := Nat.findGreatest P (Fintype.card W) with hLdef
  have hmax : ∀ {a b : W} (q : T.Walk a b), q.IsPath → q.length ≤ L := fun q hq =>
    Nat.le_findGreatest hq.length_lt.le ⟨_, _, q, hq, rfl⟩
  have gv_adj : ∀ k, k < L → T.Adj (p.getVert k) (p.getVert (k + 1)) :=
    fun k hk => p.adj_getVert_succ (by omega)
  have ginj : ∀ k l, k ≤ L → l ≤ L → p.getVert k = p.getVert l → k = l :=
    fun k l hk hl h => hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h
  have hall : ∀ w, w ∈ p.support := by
    intro w
    by_contra hw
    obtain ⟨d, -, hdS, hdN⟩ := (hT.connected.preconnected u w).some.exists_boundary_dart
      {x | x ∈ p.support} p.start_mem_support hw
    have hxy : T.Adj d.toProd.1 d.toProd.2 := d.adj
    have hyN : d.toProd.2 ∉ p.support := hdN
    obtain ⟨i, hix, hiL⟩ := Walk.mem_support_iff_exists_getVert.mp hdS
    by_cases hi0 : i = 0
    · rw [hi0, Walk.getVert_zero] at hix
      have hyu : T.Adj d.toProd.2 u := by rw [hix]; exact hxy.symm
      have hq := (Walk.cons_isPath_iff hyu p).mpr ⟨hp, hyN⟩
      have := hmax _ hq
      simp only [Walk.length_cons] at this
      omega
    by_cases hiL' : i = L
    · rw [hiL', ← hpL, Walk.getVert_length] at hix
      have hvy : T.Adj v d.toProd.2 := by rw [hix]; exact hxy
      have hq := hp.concat hyN hvy
      have := hmax _ hq
      simp only [Walk.length_concat] at this
      omega
    have h1 : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have := gv_adj (i - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.symm
    have h2 := gv_adj i (by omega)
    rw [hix] at h1 h2
    refine three_nbrs hd h1 h2 hxy ?_ ?_ ?_
    · intro e; have := ginj _ _ (by omega) (by omega) e; omega
    · intro e; exact hyN (e ▸ p.getVert_mem_support _)
    · intro e; exact hyN (e ▸ p.getVert_mem_support _)
  have key : ∀ a b : ℕ, a ≤ L → b ≤ L → a + 2 ≤ b →
      T.Adj (p.getVert a) (p.getVert b) → False := by
    intro a b ha hb hab h
    by_cases ha0 : 0 < a
    · have h1 : T.Adj (p.getVert a) (p.getVert (a - 1)) := by
        have := gv_adj (a - 1) (by omega)
        rw [Nat.sub_add_cancel ha0] at this
        exact this.symm
      have h2 := gv_adj a (by omega)
      refine three_nbrs hd h1 h2 h ?_ ?_ ?_
      · intro e; have := ginj _ _ (by omega) (by omega) e; omega
      · intro e; have := ginj _ _ (by omega) (by omega) e; omega
      · intro e; have := ginj _ _ (by omega) (by omega) e; omega
    by_cases hbL : b < L
    · have h1 : T.Adj (p.getVert b) (p.getVert (b - 1)) := by
        have := gv_adj (b - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at this
        exact this.symm
      have h2 := gv_adj b hbL
      refine three_nbrs hd h1 h2 h.symm ?_ ?_ ?_
      · intro e; have := ginj _ _ (by omega) (by omega) e; omega
      · intro e; have := ginj _ _ (by omega) (by omega) e; omega
      · intro e; have := ginj _ _ (by omega) (by omega) e; omega
    have ha' : a = 0 := by omega
    have hb' : b = p.length := by omega
    rw [ha', hb', Walk.getVert_zero, Walk.getVert_length] at h
    have hpe := (hT.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ (Path.singleton h)
    have hl := congrArg (fun q : T.Path u v => q.1.length) hpe
    simp only [Path.singleton, Walk.length_cons, Walk.length_nil] at hl
    omega
  let f : Fin (L + 1) → W := fun i => p.getVert i
  have hinj : Function.Injective f := fun i j h =>
    Fin.ext (ginj _ _ (by omega) (by omega) h)
  have hsurj : Function.Surjective f := fun w => by
    obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp (hall w)
    exact ⟨⟨n, by omega⟩, hn⟩
  have hadj : ∀ i j : Fin (L + 1), T.Adj (f i) (f j) ↔ (pathGraph (L + 1)).Adj i j := by
    intro i j
    rw [pathGraph_adj]
    constructor
    · intro h
      by_contra hne
      have hij : (i : ℕ) ≠ j := fun e => h.ne (by simp only [f]; rw [e])
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact key i j (by omega) (by omega) (by omega) h
      · exact key j i (by omega) (by omega) (by omega) h.symm
    · rintro (h | h)
      · have := gv_adj i (by omega)
        simp only [f]
        rw [← h]
        exact this
      · have := gv_adj j (by omega)
        simp only [f]
        rw [← h]
        exact this.symm
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hcard : L + 1 = Fintype.card W := by
    simpa using Fintype.card_congr e
  refine ⟨(finCongr hcard.symm).trans e, fun i j => ?_⟩
  exact (hadj (Fin.cast hcard.symm i) (Fin.cast hcard.symm j)).trans pathGraph_adj

end Tree

section TournamentPath

variable {V : Type} [DecidableEq V] {T : V → V → Prop}

private def arc (T : V → V → Prop) (d : Bool) (x y : V) : Prop :=
  if d then T x y else T y x

omit [DecidableEq V] in
private lemma arc_not (d : Bool) (x y : V) : arc T (!d) x y ↔ arc T d y x := by
  cases d <;> rfl

omit [DecidableEq V] in
private lemma arc_total (hT : IsTournament T) (d : Bool) {x y : V} (h : x ≠ y) :
    arc T d x y ∨ arc T d y x := by
  cases d
  · simpa [arc] using (hT.2.1 x y h).symm
  · simpa [arc] using hT.2.1 x y h

private def reachable (T : V → V → Prop) (d : Bool) (S : Finset V) (x y : V) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ arc T d u v) x y

omit [DecidableEq V] in
private lemma reach_mono {d : Bool} {A S : Finset V} (hAS : A ⊆ S) {x y : V}
    (h : reachable T d A x y) : reachable T d S x y := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail ⟨hAS hxy.1, hAS hxy.2.1, hxy.2.2⟩

private noncomputable def reach (T : V → V → Prop) (d : Bool) (S : Finset V) (x : V) :
    Finset V := by
  classical
  exact S.filter (reachable T d S x)

omit [DecidableEq V] in
private lemma mem_reach {d : Bool} {S : Finset V} {x y : V} :
    y ∈ reach T d S x ↔ y ∈ S ∧ reachable T d S x y := by
  classical
  exact Finset.mem_filter

omit [DecidableEq V] in
private lemma reach_subset {d : Bool} {S : Finset V} {x y : V}
    (h : reachable T d S x y) : reach T d S y ⊆ reach T d S x :=
  fun _ hz => mem_reach.mpr ⟨(mem_reach.mp hz).1, h.trans (mem_reach.mp hz).2⟩

private noncomputable def neighbors (T : V → V → Prop) (d : Bool) (S : Finset V) (x : V) :
    Finset V := by
  classical
  exact S.filter (arc T d x)

omit [DecidableEq V] in
private lemma mem_neighbors {d : Bool} {S : Finset V} {x y : V} :
    y ∈ neighbors T d S x ↔ y ∈ S ∧ arc T d x y := by
  classical
  exact Finset.mem_filter

private lemma generator (hT : IsTournament T) (d : Bool) {A S : Finset V}
    (hA : A.Nonempty) (hAS : A ⊆ S) :
    ∃ z ∈ A, ∀ w ∈ A, reachable T d S z w := by
  induction A using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hA).elim
  | @insert a A ha ih =>
    have haS := hAS (Finset.mem_insert_self a A)
    have hAS' : A ⊆ S := (Finset.subset_insert a A).trans hAS
    by_cases hA' : A.Nonempty
    · obtain ⟨z, hz, hgen⟩ := ih hA' hAS'
      have hzS := hAS' hz
      rcases arc_total hT d (show a ≠ z from fun h => ha (h ▸ hz)) with haz | hza
      · refine ⟨a, Finset.mem_insert_self a A, ?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact .refl
        · exact (Relation.ReflTransGen.single ⟨haS, hzS, haz⟩).trans (hgen w hw)
      · refine ⟨z, Finset.mem_insert_of_mem hz, ?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact .single ⟨hzS, haS, hza⟩
        · exact hgen w hw
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA']
      refine ⟨a, by simp, ?_⟩
      intro w hw
      have hwa : w = a := by simpa using hw
      subst w
      exact .refl

private lemma reach_erase (d : Bool) {S : Finset V} {x z : V}
    (hgen : ∀ w ∈ neighbors T d (S.erase x) x, reachable T d (S.erase x) z w) :
    (reach T d S x).card ≤ (reach T d (S.erase x) z).card + 1 := by
  have hreach : ∀ {w}, reachable T d S x w → w ∈ S → w ≠ x →
      reachable T d (S.erase x) z w := by
    intro w hw
    induction hw with
    | refl => exact fun _ h => (h rfl).elim
    | @tail a b _ hab ih =>
      intro hb hbx
      have hb' := Finset.mem_erase.mpr ⟨hbx, hb⟩
      by_cases hax : a = x
      · subst a
        exact hgen b (mem_neighbors.mpr ⟨hb', hab.2.2⟩)
      · have ha' := Finset.mem_erase.mpr ⟨hax, hab.1⟩
        exact (ih hab.1 hax).tail ⟨ha', hb', hab.2.2⟩
  have hsub : reach T d S x ⊆ insert x (reach T d (S.erase x) z) := by
    intro w hw
    by_cases h : w = x
    · simp [h]
    · have ⟨hwS, hwr⟩ := mem_reach.mp hw
      exact Finset.mem_insert_of_mem (mem_reach.mpr
        ⟨Finset.mem_erase.mpr ⟨h, hwS⟩, hreach hwr hwS h⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private def pathFrom (T : V → V → Prop) : List Bool → Finset V → V → Prop
  | [], S, x => x ∈ S
  | d :: ds, S, x => x ∈ S ∧ ∃ y, arc T d x y ∧ pathFrom T ds (S.erase x) y

private lemma path_mem {ds : List Bool} {S : Finset V} {x : V}
    (h : pathFrom T ds S x) : x ∈ S := by
  cases ds
  · exact h
  · exact h.1

private lemma other_neighbor {A : Finset V} {z : V} (hz : z ∈ A) (hA : 2 ≤ A.card) :
    ∃ w ∈ A, w ≠ z := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (A.erase z).card by
    rw [Finset.card_erase_of_mem hz]
    omega)
  exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩

omit [DecidableEq V] in
private lemma reach_card_of_generator {d : Bool} {A S : Finset V} {z : V}
    (hAS : A ⊆ S) (hz : ∀ w ∈ A, reachable T d A z w) :
    A.card ≤ (reach T d S z).card :=
  Finset.card_le_card fun w hw => mem_reach.mpr ⟨hAS hw, reach_mono hAS (hz w hw)⟩

omit [DecidableEq V] in
private lemma reach_cut (hT : IsTournament T) (d : Bool) {S : Finset V} {z a b : V}
    (ha : a ∈ reach T (!d) S z) (hb : b ∈ S) (hb' : b ∉ reach T (!d) S z) :
    arc T d a b := by
  have hne : a ≠ b := fun h => hb' (h ▸ ha)
  rcases arc_total hT d hne with hab | hba
  · exact hab
  · exact False.elim (hb' (mem_reach.mpr ⟨hb, (mem_reach.mp ha).2.tail
      ⟨(mem_reach.mp ha).1, hb, (arc_not d a b).mpr hba⟩⟩))

omit [DecidableEq V] in
private lemma reach_empty_of_not_mem {d : Bool} {S : Finset V} {x : V} (hx : x ∉ S) :
    reach T d S x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨hwS, h⟩ := mem_reach.mp hw
  clear hw
  apply hx
  revert hwS
  induction h with
  | refl => exact id
  | tail _ hab ih => exact fun _ => ih hab.1

omit [DecidableEq V] in
private lemma neighbors_subset (d : Bool) (S : Finset V) (x : V) :
    neighbors T d S x ⊆ S := fun _ h => (mem_neighbors.mp h).1

private lemma card_erase_lower {S : Finset V} (x : V) : S.card ≤ (S.erase x).card + 1 := by
  by_cases hx : x ∈ S
  · rw [Finset.card_erase_of_mem hx]
    omega
  · rw [Finset.erase_eq_of_notMem hx]
    omega

private lemma card_sdiff_lower {X S : Finset V} (h : X ⊆ S) :
    S.card ≤ (S \ X).card + X.card := by
  have hc := Finset.card_le_card h
  rw [Finset.card_sdiff_of_subset h]
  omega

/-- One of two candidates starts the given path if it can reach enough vertices in
the direction of the first edge. This adapts the two-origin induction of Havet and
Thomassé to tournaments with at least twice as many vertices as path edges. -/
private lemma path_from_pair (hT : IsTournament T) (ds : List Bool) (S : Finset V)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hdir : arc T (ds.headD true) x y)
    (hsize : 2 * ds.length ≤ S.card)
    (hr : ds.length + 1 ≤ (reach T (ds.headD true) S x).card) :
    pathFrom T ds S x ∨ pathFrom T ds S y := by
  generalize hk : ds.length = k at *
  induction k using Nat.strong_induction_on generalizing ds S x y with
  | h k ih =>
    have usePair (l : List Bool) (hl : l.length < k) {U : Finset V} {a b : V}
        (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (hu : 2 * l.length ≤ U.card)
        (hr' : l.length + 1 ≤ (reach T (l.headD true) U a).card) :
        pathFrom T l U a ∨ pathFrom T l U b := by
      rcases arc_total hT (l.headD true) hab with harc | harc
      · exact ih _ hl l U ha hb hab harc rfl hu hr'
      · have hba := Finset.card_le_card (reach_subset
          (show reachable T (l.headD true) U b a from .single ⟨hb, ha, harc⟩))
        exact (ih _ hl l U hb ha hab.symm harc rfl hu (hr'.trans hba)).symm
    have useSet (l : List Bool) (hl : l.length < k) {A U : Finset V}
        (hAU : A ⊆ U) (hu : 2 * l.length ≤ U.card) (hA : l.length + 1 ≤ A.card) :
        ∃ a ∈ A, pathFrom T l U a := by
      by_cases hl0 : l = []
      · subst l
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by simpa using hA)
        exact ⟨a, ha, hAU ha⟩
      · obtain ⟨a, ha, hgen⟩ := generator hT (l.headD true)
          (Finset.card_pos.mp (by omega : 0 < A.card)) (Finset.Subset.rfl : A ⊆ A)
        have hlength : 0 < l.length := List.length_pos_iff.mpr hl0
        obtain ⟨b, hb, hba⟩ := other_neighbor ha (by omega)
        rcases usePair l hl (hAU ha) (hAU hb) hba.symm hu
          (hA.trans (reach_card_of_generator hAU hgen)) with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
    rcases ds with _ | ⟨d, _ | ⟨e, rs⟩⟩
    · exact Or.inl hx
    · exact Or.inl ⟨hx, y, hdir, Finset.mem_erase.mpr ⟨hxy.symm, hy⟩⟩
    simp only [List.length_cons, List.headD_cons] at hk hdir hr
    let A (a : V) := neighbors T d (S.erase a) a
    have hyA : y ∈ A x := mem_neighbors.mpr ⟨Finset.mem_erase.mpr ⟨hxy.symm, hy⟩, hdir⟩
    have useNeighbors {a z : V} (ha : a ∈ S) (hA : 2 ≤ (A a).card) (hz : z ∈ A a)
        (hrz : rs.length + 2 ≤ (reach T e (S.erase a) z).card) :
        pathFrom T (d :: e :: rs) S a := by
      obtain ⟨w, hw, hwz⟩ := other_neighbor hz hA
      obtain ⟨hzS, hza⟩ := mem_neighbors.mp hz
      obtain ⟨hwS, hwa⟩ := mem_neighbors.mp hw
      have hCard := card_erase_lower (S := S) a
      rcases usePair (e :: rs) (by simp only [List.length_cons]; omega)
          hzS hwS hwz.symm (by simp only [List.length_cons]; omega) hrz with hp | hp
      · exact ⟨ha, z, hza, hp⟩
      · exact ⟨ha, w, hwa, hp⟩
    -- If the second edge changes direction, the vertices that can reach an
    -- out-neighbor either support the induction or form a small directed cut.
    have turn (hflip : e = !d) (a : V) (ha : a ∈ S) (hA : 2 ≤ (A a).card) :
        pathFrom T (d :: e :: rs) S a ∨
        ∃ X : Finset V, X ⊆ S.erase a ∧ X.card < rs.length + 2 ∧ A a ⊆ X ∧
          ∀ u ∈ X, ∀ v ∈ (S.erase a) \ X, arc T d u v := by
      obtain ⟨z, hz, hgen⟩ := generator hT e
        (Finset.card_pos.mp (by omega : 0 < (A a).card)) (neighbors_subset d (S.erase a) a)
      let X := reach T e (S.erase a) z
      have hX : X ⊆ S.erase a := fun _ hw => (mem_reach.mp hw).1
      by_cases hlarge : rs.length + 2 ≤ X.card
      · exact Or.inl (useNeighbors ha hA hz hlarge)
      · refine Or.inr ⟨X, hX, by omega, ?_, ?_⟩
        · exact fun w hw => mem_reach.mpr ⟨neighbors_subset d (S.erase a) a hw, hgen w hw⟩
        · intro u hu v hv
          obtain ⟨hvS, hvX⟩ := Finset.mem_sdiff.mp hv
          exact reach_cut hT d (z := z) (by simpa only [X, hflip] using hu) hvS
            (by simpa only [X, hflip] using hvX)
    by_cases hA : 2 ≤ (A x).card
    · by_cases he : e = d
      · obtain ⟨z, hz, hgen⟩ := generator hT d ⟨y, hyA⟩ (neighbors_subset d (S.erase x) x)
        have hc := reach_erase d (S := S) (x := x) (z := z) hgen
        have hrz : rs.length + 2 ≤ (reach T d (S.erase x) z).card := by omega
        exact Or.inl (useNeighbors hx hA hz (he.symm ▸ hrz))
      · have hflip : e = !d := by cases e <;> cases d <;> simp_all
        rcases turn hflip x hx hA with hp | ⟨X, hXS, hX, hAX, hcut⟩
        · exact Or.inl hp
        · let Y := S.erase x \ X
          have hyX := hAX hyA
          have hYsub : Y ⊆ S.erase y := by
            intro w hw
            obtain ⟨hwS, hwX⟩ := Finset.mem_sdiff.mp hw
            exact Finset.mem_erase.mpr ⟨fun h => hwX (h ▸ hyX), (Finset.mem_erase.mp hwS).2⟩
          have hCardX := card_sdiff_lower hXS
          have hCardSx := card_erase_lower (S := S) x
          have hCardSy := card_erase_lower (S := S) y
          have hCardY : rs.length + 2 ≤ Y.card := by
            change (S.erase x \ X).card + X.card ≥ _ at hCardX
            simpa [Y] using (show rs.length + 2 ≤ (S.erase x \ X).card by omega)
          obtain ⟨w, hw, hp⟩ := useSet (e :: rs) (by simp only [List.length_cons]; omega)
            hYsub (by simp only [List.length_cons]; omega) hCardY
          exact Or.inr ⟨hy, w, hcut y hyX w hw, hp⟩
    · -- If x has just one out-neighbor y, start at y or use the first two edges.
      have hOnly : ∀ a ∈ A x, a = y := by
        intro a ha
        by_contra hne
        have hs : {a, y} ⊆ A x := by simp [Finset.insert_subset_iff, ha, hyA]
        have hc := Finset.card_le_card hs
        simp [hne] at hc
        omega
      let U := (S.erase x).erase y
      have hU : 2 * rs.length ≤ U.card := by
        have ha := card_erase_lower (S := S) x
        have hb := card_erase_lower (S := S.erase x) y
        change 2 * rs.length ≤ (S.erase x |>.erase y).card
        omega
      have hxSy : x ∈ S.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
      have hUSy : U ⊆ S.erase y := by
        intro w hw
        obtain ⟨hwy, hw'⟩ := Finset.mem_erase.mp hw
        exact Finset.mem_erase.mpr ⟨hwy, (Finset.mem_erase.mp hw').2⟩
      by_cases he : e = d
      · subst e
        have hyR : rs.length + 2 ≤ (reach T d (S.erase x) y).card := by
          have hc := reach_erase d (S := S) (x := x) (z := y) fun w hw => by
            have heq := hOnly w hw
            subst w
            exact .refl
          omega
        have hN : (neighbors T d U y).Nonempty := by
          by_contra hN
          have hEmpty : reach T d U y = ∅ :=
            reach_empty_of_not_mem (Finset.notMem_erase y (S.erase x))
          have hc := reach_erase d (S := S.erase x) (x := y) (z := y) fun w hw =>
            (hN ⟨w, hw⟩).elim
          change (reach T d (S.erase x) y).card ≤ (reach T d U y).card + 1 at hc
          rw [hEmpty, Finset.card_empty] at hc
          omega
        obtain ⟨z, hz, hgen⟩ := generator hT d hN (neighbors_subset d U y)
        obtain ⟨hzU, hyz⟩ := mem_neighbors.mp hz
        have hc := reach_erase d (S := S.erase x) (x := y) (z := z) hgen
        change (reach T d (S.erase x) y).card ≤ (reach T d U z).card + 1 at hc
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hzU).2).1
        have hzy : z ≠ y := (Finset.mem_erase.mp hzU).1
        have hzToX : arc T d z x := (arc_total hT d hzx).resolve_right fun h =>
          hzy (hOnly z (mem_neighbors.mpr ⟨(Finset.mem_erase.mp hzU).2, h⟩))
        have hInc : insert x (reach T d U z) ⊆ reach T d (S.erase y) z := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact mem_reach.mpr ⟨hxSy, .single ⟨hUSy hzU, hxSy, hzToX⟩⟩
          · obtain ⟨hwU, hwr⟩ := mem_reach.mp hw
            exact mem_reach.mpr ⟨hUSy hwU, reach_mono hUSy hwr⟩
        have hCard := Finset.card_le_card hInc
        have hxNR : x ∉ reach T d U z := fun hw =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (mem_reach.mp hw).1).2).1 rfl
        rw [Finset.card_insert_of_notMem hxNR] at hCard
        have hCardSy := card_erase_lower (S := S) y
        rcases usePair (d :: rs) (by simp only [List.length_cons]; omega)
            (hUSy hzU) hxSy hzx (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons, List.headD_cons]; omega)
          with hp | hp
        · exact Or.inr ⟨hy, z, hyz, hp⟩
        · obtain ⟨_, w, hxw, hp'⟩ := hp
          obtain ⟨hwx, hwy, hwS⟩ := Finset.mem_erase.mp (path_mem hp') |>.imp_right
            (fun h => Finset.mem_erase.mp h)
          exact (hwy (hOnly w (mem_neighbors.mpr ⟨Finset.mem_erase.mpr ⟨hwx, hwS⟩, hxw⟩))).elim
      · have hflip : e = !d := by cases e <;> cases d <;> simp_all
        have finish {Y : Finset V} (hYU : Y ⊆ U) (hY : rs.length + 1 ≤ Y.card)
            (hYdir : ∀ w ∈ Y, arc T e y w) : pathFrom T (d :: e :: rs) S x := by
          obtain ⟨w, hw, hp⟩ := useSet rs (by omega) hYU hU hY
          exact ⟨hx, y, hdir, (mem_neighbors.mp hyA).1, w, hYdir w hw, hp⟩
        by_cases hB : 2 ≤ (A y).card
        · rcases turn hflip y hy hB with hp | ⟨X, hXS, hX, hAX, _⟩
          · exact Or.inr hp
          · let Y := U \ X
            have hU' := card_erase_lower (S := S) x
            have hU'' := card_erase_lower (S := S.erase x) y
            have hXY := card_sdiff_lower (Finset.inter_subset_left : U ∩ X ⊆ U)
            have hXI := Finset.card_le_card (Finset.inter_subset_right : U ∩ X ⊆ X)
            rw [Finset.sdiff_inter_self_left] at hXY
            have hY : rs.length + 1 ≤ Y.card := by
              dsimp only [Y, U] at hXY hXI ⊢
              omega
            refine Or.inl (finish Finset.sdiff_subset hY fun w hw => ?_)
            obtain ⟨hwU, hwX⟩ := Finset.mem_sdiff.mp hw
            rw [hflip, arc_not]
            exact (arc_total hT d (Finset.mem_erase.mp hwU).1).resolve_right fun h =>
              hwX (hAX (mem_neighbors.mpr ⟨hUSy hwU, h⟩))
        · let B := neighbors T d U y
          let Y := U \ B
          have hBU := neighbors_subset (T := T) d U y
          have hBS : B ⊆ A y := fun w hw =>
            let ⟨hwU, hwarc⟩ := mem_neighbors.mp hw
            mem_neighbors.mpr ⟨hUSy hwU, hwarc⟩
          have hCardB := Finset.card_le_card hBS
          have hCardY := card_sdiff_lower hBU
          have hU' := card_erase_lower (S := S) x
          have hU'' := card_erase_lower (S := S.erase x) y
          change U.card ≤ Y.card + B.card at hCardY
          dsimp [U] at hCardY
          have hY : rs.length + 1 ≤ Y.card := by
            by_cases hzero : rs = []
            · subst rs; simp only [List.length_nil] at hk ⊢; omega
            · have hp := List.length_pos_iff.mpr hzero
              omega
          refine Or.inl (finish Finset.sdiff_subset hY fun w hw => ?_)
          obtain ⟨hwU, hwB⟩ := Finset.mem_sdiff.mp hw
          rw [hflip, arc_not]
          exact (arc_total hT d (Finset.mem_erase.mp hwU).1).resolve_right fun h =>
            hwB (mem_neighbors.mpr ⟨hwU, h⟩)

end TournamentPath

section PathNumbering

variable {V : Type} [DecidableEq V] {T : V → V → Prop}

private lemma pathToFunction {ds : List Bool} {S : Finset V} {x : V}
    (hp : pathFrom T ds S x) :
    ∃ f : Fin (ds.length + 1) → V, f 0 = x ∧ Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      ∀ i : Fin ds.length, arc T (ds.get i) (f i.castSucc) (f i.succ) := by
  induction ds generalizing S x with
  | nil =>
    refine ⟨fun _ => x, rfl, ?_, fun _ => hp, fun i => Fin.elim0 i⟩
    intro i j _
    have hi := i.isLt
    have hj := j.isLt
    simp only [List.length_nil] at hi hj
    exact Fin.ext (by omega)
  | cons d ds ih =>
    obtain ⟨hx, y, hxy, hp'⟩ := hp
    obtain ⟨g, hg0, hg, hgS, hgarc⟩ := ih hp'
    refine ⟨Fin.cons x g, rfl, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.cases (fun _ => rfl) (fun j' hj => ?_) j
        exact ((Finset.mem_erase.mp (hgS j')).1 hj.symm).elim
      · intro j
        refine Fin.cases (fun h => ?_) (fun j' h => ?_) j
        · exact ((Finset.mem_erase.mp (hgS i')).1 h).elim
        · exact congrArg Fin.succ (hg h)
    · intro i
      exact Fin.cases hx (fun i' => (Finset.mem_erase.mp (hgS i')).2) i
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero, Fin.cons_succ, List.get_cons_zero,
          show (0 : Fin (ds.length + 1)).castSucc = 0 from rfl, hg0] using hxy
      · change arc T (ds.get j) _ _
        simpa only [Fin.castSucc_succ, Fin.cons_succ] using hgarc j

private lemma embed_sequence (hT : IsTournament T) {k : ℕ} (hk : k ≠ 0)
    (s : Fin k → Bool) (S : Finset V) (hsize : 2 * k ≤ S.card) :
    ∃ f : Fin (k + 1) → V, Function.Injective f ∧
      ∀ i : Fin k, arc T (s i) (f i.castSucc) (f i.succ) := by
  let ds := List.ofFn s
  have hl : ds.length = k := List.length_ofFn
  have hS : 0 < S.card := by omega
  obtain ⟨x, hx, hgen⟩ := generator hT (ds.headD true)
    (Finset.card_pos.mp hS) (Finset.Subset.rfl : S ⊆ S)
  obtain ⟨y, hy, hyx⟩ := other_neighbor hx (by omega)
  have hr : S.card ≤ (reach T (ds.headD true) S x).card :=
    reach_card_of_generator (Finset.Subset.rfl : S ⊆ S) hgen
  have hp : ∃ a : V, pathFrom T ds S a := by
    rcases arc_total hT (ds.headD true) hyx.symm with hxy | hyx'
    · exact (path_from_pair hT ds S hx hy hyx.symm hxy (by omega) (by omega)).elim
        (fun h => ⟨x, h⟩) (fun h => ⟨y, h⟩)
    · have hle := Finset.card_le_card (reach_subset
        (show reachable T (ds.headD true) S y x from .single ⟨hy, hx, hyx'⟩))
      exact (path_from_pair hT ds S hy hx hyx hyx' (by omega) (by omega)).elim
        (fun h => ⟨y, h⟩) (fun h => ⟨x, h⟩)
  obtain ⟨a, ha⟩ := hp
  obtain ⟨f, _, hf, _, hfa⟩ := pathToFunction ha
  let htr : k + 1 = ds.length + 1 := congrArg (· + 1) hl.symm
  refine ⟨fun i => f (Fin.cast htr i), hf.comp (finCongr htr).injective, ?_⟩
  intro i
  let j := Fin.cast hl.symm i
  have hj := hfa j
  change arc T ((List.ofFn s).get j) _ _ at hj
  rw [List.get_ofFn] at hj
  have hji : Fin.cast hl j = i := Fin.ext rfl
  rw [hji] at hj
  exact hj

end PathNumbering

theorem OMA.solution : OMA.R_wp_sumner_s_conjecture_R2_H2_R1.H1 := by
  classical
  intro n hn T hT O hO _ _ hdegree
  cases n with
  | zero => omega
  | succ k =>
    have hdeg : ∀ x, (SimpleGraph.fromRel O).degree x ≤ 2 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      by_contra! h
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
      have hadj {y : Fin (k + 1)} (hy : y ∈ (SimpleGraph.fromRel O).neighborFinset x) :
          O x y ∨ O y x :=
        (SimpleGraph.fromRel_adj O x y).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hy) |>.2
      exact (hdegree x a b c (hadj ha) (hadj hb) (hadj hc)).elim hab (Or.elim · hac hbc)
    obtain ⟨p, hp⟩ := tree_path hO.2.2 hdeg
    let e : Fin (k + 1) ≃ Fin (k + 1) := (finCongr (Fintype.card_fin _).symm).trans p
    have he (i j : Fin (k + 1)) : (SimpleGraph.fromRel O).Adj (e i) (e j) ↔
        (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i :=
      hp (Fin.cast (Fintype.card_fin _).symm i) (Fin.cast (Fintype.card_fin _).symm j)
    let s (i : Fin k) : Bool := if O (e i.castSucc) (e i.succ) then true else false
    obtain ⟨f, hf, hfa⟩ := embed_sequence hT (by omega : k ≠ 0) s Finset.univ
      (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    refine ⟨f ∘ e.symm, hf.comp e.symm.injective, ?_⟩
    intro x y hxy
    let i := e.symm x
    let j := e.symm y
    have hx : e i = x := e.apply_symm_apply x
    have hy : e j = y := e.apply_symm_apply y
    have hne : x ≠ y := fun h => hO.1 y (h ▸ hxy)
    have hadj : (SimpleGraph.fromRel O).Adj (e i) (e j) := by
      rw [hx, hy, SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl hxy⟩
    change T (f i) (f j)
    rcases (he i j).mp hadj with hij | hji
    · let t : Fin k := ⟨i.val, by omega⟩
      have hi : t.castSucc = i := Fin.ext rfl
      have hj : t.succ = j := Fin.ext hij
      simpa [s, hi, hj, hx, hy, hxy, arc] using hfa t
    · let t : Fin k := ⟨j.val, by omega⟩
      have hj : t.castSucc = j := Fin.ext rfl
      have hi : t.succ = i := Fin.ext hji
      simpa [s, hi, hj, hx, hy, hO.2.1 x y hxy, arc] using hfa t
