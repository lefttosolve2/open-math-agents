import OMAStatements.S_mo_446586

universe u

namespace GenericMetric
open Set Filter Topology
open OMA.S_mo_446586

variable {X : Type u} [MetricSpace X]

def Valid (o : X) (f : X × ℤ → ℝ) : Prop :=
  (∀ x n, 0 ≤ f (x, n)) ∧
  (∀ n, f (o, n) = dist (0 : ℤ) n) ∧
  (∀ x, f (x, 0) = dist x o) ∧
  (∀ x y n, f (x, n) ≤ dist x y + f (y, n)) ∧
  (∀ x n m, f (x, n) ≤ f (x, m) + dist m n) ∧
  (∀ x y n, dist x y ≤ f (x, n) + f (y, n)) ∧
  (∀ x n m, dist n m ≤ f (x, n) + f (x, m))

abbrev Extensions (o : X) := {f // Valid o f}

noncomputable def shortcut (o p : X) (q : ℤ) (x : X × ℤ) : ℝ :=
  min (dist x.1 o + dist (0 : ℤ) x.2)
      (dist x.1 p + max (dist p o) (dist (0 : ℤ) q) + dist q x.2)

theorem valid_shortcut (o p : X) (q : ℤ) : Valid o (shortcut o p q) := by
  let L := max (dist p o) (dist (0 : ℤ) q)
  have hp : dist p o ≤ L := le_max_left _ _
  have hq : dist (0 : ℤ) q ≤ L := le_max_right _ _
  have hL : 0 ≤ L := dist_nonneg.trans hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n
    exact le_min (add_nonneg dist_nonneg dist_nonneg)
      (add_nonneg (add_nonneg dist_nonneg hL) dist_nonneg)
  · intro n
    change min (dist o o + dist (0 : ℤ) n) (dist o p + L + dist q n) = _
    rw [dist_self, zero_add, min_eq_left]
    linarith [dist_triangle (0 : ℤ) q n, dist_nonneg (x := o) (y := p)]
  · intro x
    change min (dist x o + dist (0 : ℤ) 0) (dist x p + L + dist q 0) = _
    rw [dist_self, add_zero, min_eq_left]
    linarith [dist_triangle x p o, dist_nonneg (x := q) (y := (0 : ℤ))]
  · intro x y n
    change min _ _ ≤ dist x y +
      min (dist y o + dist (0 : ℤ) n) (dist y p + L + dist q n)
    rw [add_min]
    exact le_min
      ((min_le_left _ _).trans (by linarith [dist_triangle x y o]))
      ((min_le_right _ _).trans (by linarith [dist_triangle x y p]))
  · intro x n m
    change min _ _ ≤
      min (dist x o + dist (0 : ℤ) m) (dist x p + L + dist q m) + dist m n
    rw [min_add]
    exact le_min
      ((min_le_left _ _).trans (by linarith [dist_triangle (0 : ℤ) m n]))
      ((min_le_right _ _).trans (by linarith [dist_triangle q m n]))
  · intro x y n
    change dist x y ≤ min (dist x o + dist (0 : ℤ) n) (dist x p + L + dist q n) +
      min (dist y o + dist (0 : ℤ) n) (dist y p + L + dist q n)
    simp only [add_min, min_add, le_min_iff]
    have ho := dist_triangle x o y
    have hpp := dist_triangle x p y
    have hop := dist_triangle o p y
    have hpo := dist_triangle p o y
    rw [dist_comm o y] at ho hpo
    rw [dist_comm p y] at hpp hop
    rw [dist_comm o p] at hop
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith [dist_triangle x p y, dist_triangle x o y, dist_nonneg (x := (0 : ℤ)) (y := n), dist_nonneg (x := q) (y := n)]
  · intro x n m
    change dist n m ≤ min (dist x o + dist (0 : ℤ) n) (dist x p + L + dist q n) +
      min (dist x o + dist (0 : ℤ) m) (dist x p + L + dist q m)
    simp only [add_min, min_add, le_min_iff]
    have ho := dist_triangle n 0 m
    have hqq := dist_triangle n q m
    have h0q := dist_triangle (0 : ℤ) q m
    have hq0 := dist_triangle q 0 m
    rw [dist_comm n 0] at ho
    rw [dist_comm n q] at hqq
    rw [dist_comm q 0] at hq0
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      linarith [dist_nonneg (x := x) (y := o), dist_nonneg (x := x) (y := p)]

noncomputable def baseline (o : X) : Extensions o :=
  ⟨fun v => dist v.1 o + dist (0 : ℤ) v.2, by
    have he : shortcut o o 0 = fun v => dist v.1 o + dist (0 : ℤ) v.2 := by
      funext v
      simp [shortcut]
    rw [← he]
    exact valid_shortcut o o 0⟩

theorem isClosed_valid (o : X) : IsClosed {f | Valid o f} := by
  simp only [Valid, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))))
  all_goals
    repeat' (apply isClosed_iInter; intro)
    first | apply isClosed_le | apply isClosed_eq
    all_goals fun_prop

theorem compact_valid (o : X) : IsCompact {f | Valid o f} := by
  have hc : IsCompact {f : X × ℤ → ℝ | ∀ p : X × ℤ,
      f p ∈ Icc 0 (dist p.1 o + dist (0 : ℤ) p.2)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  refine hc.of_isClosed_subset (isClosed_valid o) ?_
  intro f hf
  change Valid o f at hf
  intro p
  exact ⟨hf.1 p.1 p.2, (hf.2.2.2.1 p.1 o p.2).trans_eq
    (by rw [hf.2.1])⟩

theorem valid_mix {o : X} {f g : X × ℤ → ℝ}
    (hf : Valid o f) (hg : Valid o g) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Valid o (fun p => (1 - t) * f p + t * g p) := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩ := hf
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6⟩ := hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x n => add_nonneg (mul_nonneg hs (hf0 x n)) (mul_nonneg ht (hg0 x n))
  · intro n
    dsimp only
    rw [hf1, hg1]
    ring
  · intro x
    dsimp only
    rw [hf2, hg2]
    ring
  · intro x y n
    nlinarith [mul_le_mul_of_nonneg_left (hf3 x y n) hs,
      mul_le_mul_of_nonneg_left (hg3 x y n) ht]
  · intro x n m
    nlinarith [mul_le_mul_of_nonneg_left (hf4 x n m) hs,
      mul_le_mul_of_nonneg_left (hg4 x n m) ht]
  · intro x y n
    nlinarith [mul_le_mul_of_nonneg_left (hf5 x y n) hs,
      mul_le_mul_of_nonneg_left (hg5 x y n) ht]
  · intro x n m
    nlinarith [mul_le_mul_of_nonneg_left (hf6 x n m) hs,
      mul_le_mul_of_nonneg_left (hg6 x n m) ht]

noncomputable def clip (t : ℝ) : ℝ := max 0 (min 1 t)

noncomputable def mix {o : X} (f g : Extensions o) (t : ℝ) : Extensions o :=
  ⟨fun p => (1 - clip t) * f.val p + clip t * g.val p,
    valid_mix f.property g.property (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))⟩

theorem continuous_mix {o : X} (f g : Extensions o) : Continuous (mix f g) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro p
  unfold clip
  fun_prop

theorem dense_avoid {o : X} (L : Extensions o → ℝ) (c : ℝ)
    (hL : ∀ f g t, L (mix f g t) = (1 - clip t) * L f + clip t * L g)
    (g : Extensions o) (hg : L g ≠ c) :
    Dense {f | L f ≠ c} := by
  intro f
  by_cases hf : L f = c
  · have hm : mix f g 0 = f := by
      apply Subtype.ext
      funext p
      change (1 - clip 0) * f.val p + clip 0 * g.val p = f.val p
      simp [clip]
    have hc : Tendsto (mix f g) (𝓝[>] (0 : ℝ)) (𝓝 (mix f g 0)) :=
      (continuous_mix f g).continuousAt.continuousWithinAt
    rw [hm] at hc
    apply mem_closure_of_tendsto hc
    have ht : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [ht] with t ht
    rw [hL, hf]
    have hv : clip t = t := by
      unfold clip
      rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
    rw [hv]
    intro he
    have hzero : t * (L g - c) = 0 := by nlinarith only [he]
    exact hg (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ht.1.ne'))
  · exact subset_closure hf

theorem shortcut_at {o p : X} {q : ℤ} (hp : p ≠ o) (hq : q ≠ 0) :
    shortcut o p q (p,q) = max (dist p o) (dist (0 : ℤ) q) ∧
      shortcut o p q (p,q) < (baseline o).val (p,q) := by
  have hx : 0 < dist p o := dist_pos.mpr hp
  have hn : 0 < dist (0 : ℤ) q := dist_pos.mpr hq.symm
  have hm : max (dist p o) (dist (0 : ℤ) q) < dist p o + dist (0 : ℤ) q :=
    max_lt (by linarith) (by linarith)
  constructor
  · change min (dist p o + dist (0 : ℤ) q) (dist p p + _ + dist q q) = _
    rw [dist_self, dist_self, zero_add, add_zero, min_eq_right hm.le]
  · exact (min_le_right _ _).trans_lt (by simpa [baseline] using hm)

theorem avoid_const {o : X} (p : X × ℤ) (hp : p.1 ≠ o) (hn : p.2 ≠ 0) (c : ℝ) :
    Dense {f : Extensions o | f.val p ≠ c} := by
  by_cases h : (baseline o).val p = c
  · apply dense_avoid (fun f => f.val p) c (fun _ _ _ => rfl)
      ⟨shortcut o p.1 p.2, valid_shortcut o p.1 p.2⟩
    exact ((shortcut_at hp hn).2.trans_le h.le).ne
  · exact dense_avoid (fun f => f.val p) c (fun _ _ _ => rfl) (baseline o) h

theorem avoid_pair {o : X} (p q : X × ℤ) (hp : p.1 ≠ o) (hn : p.2 ≠ 0) (hpq : p ≠ q) :
    Dense {f : Extensions o | f.val p - f.val q ≠ 0} := by
  have hL : ∀ (f g : Extensions o) (t : ℝ),
      (mix f g t).val p - (mix f g t).val q =
        (1 - clip t) * (f.val p - f.val q) + clip t * (g.val p - g.val q) := by
    intros
    dsimp [mix]
    ring
  by_cases h : (baseline o).val p - (baseline o).val q = 0
  · apply dense_avoid (fun f => f.val p - f.val q) 0 hL
      ⟨shortcut o p.1 p.2, valid_shortcut o p.1 p.2⟩
    have hs := shortcut_at hp hn
    apply sub_ne_zero.mpr
    apply ne_of_lt
    change shortcut o p.1 p.2 (p.1,p.2) < shortcut o p.1 p.2 q
    rw [hs.1]
    apply lt_min
    · have hlt : max (dist p.1 o) (dist (0 : ℤ) p.2) < (baseline o).val p :=
        hs.1 ▸ hs.2
      exact hlt.trans_le (sub_eq_zero.mp h).le
    · have hd : 0 < dist q.1 p.1 + dist p.2 q.2 := by
        by_cases h1 : q.1 = p.1
        · have h2 : p.2 ≠ q.2 := fun e => hpq (Prod.ext h1.symm e)
          linarith [dist_pos.mpr h2, dist_nonneg (x := q.1) (y := p.1)]
        · linarith [dist_pos.mpr h1, dist_nonneg (x := p.2) (y := q.2)]
      linarith
  · exact dense_avoid (fun f => f.val p - f.val q) 0 hL (baseline o) h

abbrev Away (o : X) := {x : X // x ≠ o} × {n : ℤ // n ≠ 0}

def cross {o : X} (p : Away o) : X × ℤ := (p.1.val, p.2.val)

theorem cross_injective {X : Type u} (o : X) : Function.Injective (@cross X o) := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

theorem exists_generic [Countable X] (o : X) :
    ∃ f : Extensions o,
      (∀ (p : Away o) (c : (X × X) ⊕ ℕ),
        f.val (cross p) ≠ Sum.elim (fun (q : X × X) => dist q.1 q.2) (fun k : ℕ => (k : ℝ)) c) ∧
      Function.Injective (fun p : Away o => f.val (cross p)) := by
  let : CompactSpace (Extensions o) := isCompact_iff_compactSpace.mp (compact_valid o)
  let : Nonempty (Extensions o) := ⟨baseline o⟩
  let K := (Away o × ((X × X) ⊕ ℕ)) ⊕ {pq : Away o × Away o // pq.1 ≠ pq.2}
  let L : K → Extensions o → ℝ := Sum.elim
    (fun i f => f.val (cross i.1) -
      Sum.elim (fun (q : X × X) => dist q.1 q.2) (fun k : ℕ => (k : ℝ)) i.2)
    (fun i f => f.val (cross i.val.1) - f.val (cross i.val.2))
  have hc (p : X × ℤ) : Continuous (fun f : Extensions o => f.val p) :=
    (continuous_apply p).comp continuous_subtype_val
  have ho (i : K) : IsOpen {f : Extensions o | L i f ≠ 0} := by
    apply isOpen_ne_fun _ continuous_const
    cases i with
    | inl i => exact (hc _).sub continuous_const
    | inr i => exact (hc _).sub (hc _)
  have hd (i : K) : Dense {f : Extensions o | L i f ≠ 0} := by
    cases i with
    | inl i =>
      simpa only [L, Sum.elim_inl, sub_ne_zero] using
        (avoid_const (cross i.1) i.1.1.property i.1.2.property
        (Sum.elim (fun (q : X × X) => dist q.1 q.2) (fun k : ℕ => (k : ℝ)) i.2))
    | inr i =>
      exact avoid_pair (cross i.val.1) (cross i.val.2)
        i.val.1.1.property i.val.1.2.property (fun h => i.property (cross_injective o h))
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  have he (i : K) : L i f ≠ 0 := mem_iInter.mp hf i
  refine ⟨f, fun p c => sub_ne_zero.mp (he (Sum.inl (p,c))), ?_⟩
  intro p q h
  by_contra hn
  exact he (.inr ⟨(p,q), hn⟩) (sub_eq_zero.mpr h)

noncomputable def distance {o : X} (f : Extensions o) :
    (X ⊕ {n : ℤ // n ≠ 0}) → (X ⊕ {n : ℤ // n ≠ 0}) → ℝ
  | .inl x, .inl y => dist x y
  | .inl x, .inr n => f.val (x, n.val)
  | .inr n, .inl x => f.val (x, n.val)
  | .inr n, .inr m => dist n.val m.val

noncomputable abbrev metric {o : X} (f : Extensions o)
    (hnz : ∀ p : Away o, f.val (cross p) ≠ 0) :
    MetricSpace (X ⊕ {n : ℤ // n ≠ 0}) where
  dist := distance f
  dist_self := by
    intro x
    cases x <;> exact dist_self _
  dist_comm := by
    intro x y
    cases x <;> cases y <;> first | rfl | exact dist_comm _ _
  dist_triangle := by
    obtain ⟨_, _, _, hX, hZ, hXX, hZZ⟩ := f.property
    intro x y z
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        cases z with
        | inl z => exact dist_triangle x y z
        | inr z => exact hX x y z.val
      | inr y =>
        cases z with
        | inl z => exact hXX x z y.val
        | inr z => exact hZ x z.val y.val
    | inr x =>
      cases y with
      | inl y =>
        cases z with
        | inl z => simpa [distance, dist_comm y z, add_comm] using hX z y x.val
        | inr z => exact hZZ y x.val z.val
      | inr y =>
        cases z with
        | inl z => simpa [distance, dist_comm x.val y.val, add_comm] using hZ z x.val y.val
        | inr z => exact dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero := by
    have hxz (x : X) (n : {n : ℤ // n ≠ 0}) : f.val (x,n.val) ≠ 0 := by
      by_cases hx : x = o
      · subst x
        rw [f.property.2.1]
        exact ne_of_gt (dist_pos.mpr n.property.symm)
      · exact hnz (⟨x,hx⟩,n)
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (dist_eq_zero.mp h)
      | inr y => exact (hxz x y h).elim
    | inr x =>
      cases y with
      | inl y => exact (hxz y x h).elim
      | inr y => exact congrArg Sum.inr (Subtype.ext (dist_eq_zero.mp h))

end GenericMetric

open GenericMetric OMA.S_mo_446586 in
theorem OMA.solution : type_of% @OMA.S_mo_446586.main := by
  intro X _ _ o
  obtain ⟨f, hc, hi⟩ := exists_generic o
  have hzero (p : Away o) : f.val (cross p) ≠ 0 := by
    simpa using hc p (.inr 0)
  refine ⟨metric f hzero, fun _ _ => rfl, ?_, ?_, hi⟩
  · intro n m
    rw [← Int.dist_eq]
    by_cases hn : n = 0 <;> by_cases hm : m = 0
    · subst n
      subst m
      simp [embedInt]
    · subst n
      simp only [embedInt, dif_neg hm]
      exact f.property.2.1 m
    · subst m
      simp only [embedInt, dif_neg hn]
      exact (f.property.2.1 n).trans (dist_comm _ _)
    · simp only [embedInt, dif_neg hn, dif_neg hm]
      rfl
  · intro x n hx h
    rcases h with ⟨p, hp⟩ | ⟨k, hk⟩
    · exact hc (⟨x,hx⟩,n) (.inl p) hp.symm
    · exact hc (⟨x,hx⟩,n) (.inr k) hk.symm
