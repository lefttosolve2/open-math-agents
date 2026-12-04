import OMAStatements.S_mo_496458
import Mathlib

/-!
Disproof of mo-496458 (Thrackle for trees) as formalized.

The statement only asks that every two drawn trees have exactly one common point; it does
not ask that the common point be a common leaf or a proper crossing, so touching is allowed.
Counterexample: `P = {a, b, c, d}` with `a = (1,0)`, `b = (3,0)`, `c = (0,1)`, `d = (4,1)` and
five drawn trees, each a single edge (two vertices) drawn as an arc:

* the straight segments `ab`, `ac`, `bc`, `da`;
* the polygonal arc `c → (1,-1) → (2,0) → (3,-1) → d`, which is the graph over `[0,4]` of
  `f u = min (max (1 - 2u) (u - 2)) (max (2 - u) (2u - 7))` and touches `ab` at `(2,0)`.

The ten pairwise intersections are the single points
`a, b, a, (2,0), c, a, c, (2,1/3), c, d`, so `m = 5 > 4 ≥ |P|`.
-/

namespace OMA.D_mo_496458

open private DrawnTree leavesIn from OMAStatements.S_mo_496458

/-- The plane of the statement. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- The tree with two vertices and one edge. -/
abbrev G2 : SimpleGraph (Fin 2) := SimpleGraph.starGraph 0

/-- The realization of `G2`, spelled out as in the statement. -/
abbrev R2 := {x : Fin 2 → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ i j, 0 < x i → 0 < x j → i ≠ j → G2.Adj i j}

/-! ### Coordinates in the plane -/

noncomputable def E (q : ℝ × ℝ) : Pl := !₂[q.1, q.2]

def Einv (z : Pl) : ℝ × ℝ := (z 0, z 1)

theorem Einv_E (q : ℝ × ℝ) : Einv (E q) = q := by
  simp [E, Einv]

theorem continuous_E : Continuous E := by
  unfold E
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

theorem continuous_Einv : Continuous Einv := by
  unfold Einv
  fun_prop

theorem E_injective : Function.Injective E :=
  Function.LeftInverse.injective Einv_E

/-! ### Parametrizing the realization of an edge by `[0,1]` -/

def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp_nonneg (t : ℝ) : 0 ≤ clamp t := le_max_left _ _

theorem clamp_le_one (t : ℝ) : clamp t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clamp_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp t = t := by
  unfold clamp
  rw [min_eq_right h1, max_eq_right h0]

theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

def mkR (t : ℝ) : R2 :=
  ⟨![1 - clamp t, clamp t], by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa using clamp_le_one t
      · simpa using clamp_nonneg t
    · simp [Fin.sum_univ_two]
    · intro i j _ _ hij
      rw [SimpleGraph.starGraph_adj]
      refine ⟨hij, ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

theorem continuous_mkR : Continuous mkR := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact continuous_const.sub continuous_clamp
  · exact continuous_clamp

theorem continuous_par : Continuous (fun x : R2 => x.val 1) :=
  (continuous_apply 1).comp continuous_subtype_val

theorem par_add (x : R2) : x.val 0 + x.val 1 = 1 := by
  have h := x.2.2.1
  rwa [Fin.sum_univ_two] at h

theorem par_mem (x : R2) : 0 ≤ x.val 1 ∧ x.val 1 ≤ 1 := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h := par_add x
  constructor <;> linarith

theorem mkR_par (x : R2) : mkR (x.val 1) = x := by
  have h := par_add x
  have hc := clamp_eq (par_mem x).1 (par_mem x).2
  apply Subtype.ext
  funext i
  fin_cases i
  · show 1 - clamp (x.val 1) = x.val 0
    rw [hc]
    linarith
  · show clamp (x.val 1) = x.val 1
    exact hc

theorem par_mkR {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (mkR t).val 1 = t :=
  clamp_eq h0 h1

/-! ### Arcs and the drawn trees they define -/

/-- A parametrized arc `c : [0,1] → ℝ²` with a continuous left inverse `lam`. -/
structure Curve where
  c : ℝ → ℝ × ℝ
  cont : Continuous c
  lam : ℝ × ℝ → ℝ
  lam_cont : Continuous lam
  inv : ∀ t, 0 ≤ t → t ≤ 1 → lam (c t) = t

noncomputable def Curve.draw (K : Curve) (x : R2) : Pl := E (K.c (x.val 1))

theorem Curve.embedding (K : Curve) : Topology.IsEmbedding K.draw := by
  have h : Function.LeftInverse (fun z => mkR (K.lam (Einv z))) K.draw := by
    intro x
    show mkR (K.lam (Einv (E (K.c (x.val 1))))) = x
    rw [Einv_E, K.inv _ (par_mem x).1 (par_mem x).2]
    exact mkR_par x
  exact h.isEmbedding (continuous_mkR.comp (K.lam_cont.comp continuous_Einv))
    (continuous_E.comp (K.cont.comp continuous_par))

/-- The drawn tree: one edge, drawn along the arc. -/
noncomputable def Curve.tree (K : Curve) : DrawnTree :=
  DrawnTree.mk 2 G2 (SimpleGraph.isTree_starGraph 0) le_rfl K.draw K.embedding

theorem Curve.range_draw (K : Curve) :
    Set.range (DrawnTree.draw K.tree) = E '' (K.c '' Set.Icc 0 1) := by
  show Set.range K.draw = E '' (K.c '' Set.Icc 0 1)
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x.val 1, par_mem x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ⟨h0, h1⟩, rfl⟩, rfl⟩
    refine ⟨mkR t, ?_⟩
    show E (K.c ((mkR t).val 1)) = E (K.c t)
    rw [par_mkR h0 h1]

theorem Curve.leaves (K : Curve) (P : Finset Pl) (h0 : E (K.c 0) ∈ P) (h1 : E (K.c 1) ∈ P) :
    leavesIn K.tree P := by
  show ∀ i : Fin 2, (G2.neighborSet i).ncard = 1 → ∀ x : R2, x.val i = 1 → K.draw x ∈ P
  intro i _ x hx
  have h := par_add x
  fin_cases i
  · have hx' : x.val 0 = 1 := hx
    have h10 : x.val 1 = 0 := by linarith
    show E (K.c (x.val 1)) ∈ P
    rw [h10]
    exact h0
  · have hx' : x.val 1 = 1 := hx
    show E (K.c (x.val 1)) ∈ P
    rw [hx']
    exact h1

/-! ### The five arcs -/

/-- Height of the bent arc over the abscissa `u ∈ [0,4]`. -/
def f (u : ℝ) : ℝ := min (max (1 - 2 * u) (u - 2)) (max (2 - u) (2 * u - 7))

theorem continuous_f : Continuous f := by
  unfold f
  exact ((continuous_const.sub (continuous_const.mul continuous_id)).max
      (continuous_id.sub continuous_const)).min
    ((continuous_const.sub continuous_id).max
      ((continuous_const.mul continuous_id).sub continuous_const))

theorem f_cases (u : ℝ) (h0 : 0 ≤ u) (h4 : u ≤ 4) :
    (u ≤ 1 ∧ f u = 1 - 2 * u) ∨ (1 ≤ u ∧ u ≤ 2 ∧ f u = u - 2) ∨
      (2 ≤ u ∧ u ≤ 3 ∧ f u = 2 - u) ∨ (3 ≤ u ∧ f u = 2 * u - 7) := by
  unfold f
  rcases le_total u 1 with h1 | h1
  · left
    refine ⟨h1, ?_⟩
    rw [max_eq_left (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]
  · rcases le_total u 2 with h2 | h2
    · right; left
      refine ⟨h1, h2, ?_⟩
      rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]
    · rcases le_total u 3 with h3 | h3
      · right; right; left
        refine ⟨h2, h3, ?_⟩
        rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]
      · right; right; right
        refine ⟨h3, ?_⟩
        rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]

theorem f_zero : f 0 = 1 := by
  rcases f_cases 0 (by norm_num) (by norm_num) with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; norm_num
  all_goals norm_num at h

theorem f_two : f 2 = 0 := by
  rcases f_cases 2 (by norm_num) (by norm_num) with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩
  · norm_num at h
  · rw [h]; norm_num
  · rw [h]; norm_num
  · norm_num at h

theorem f_four : f 4 = 1 := by
  rcases f_cases 4 (by norm_num) (by norm_num) with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · rw [h]; norm_num

/-- segment `ab` -/
def c0 (t : ℝ) : ℝ × ℝ := (1 + 2 * t, 0)
/-- segment `ac` -/
def c1 (t : ℝ) : ℝ × ℝ := (1 - t, t)
/-- segment `bc` -/
def c2 (t : ℝ) : ℝ × ℝ := (3 - 3 * t, t)
/-- segment `da` -/
def c3 (t : ℝ) : ℝ × ℝ := (4 - 3 * t, 1 - t)
/-- bent arc from `c` to `d` -/
def c4 (t : ℝ) : ℝ × ℝ := (4 * t, f (4 * t))

noncomputable def K0 : Curve where
  c := c0
  cont := by unfold c0; fun_prop
  lam := fun q => (q.1 - 1) / 2
  lam_cont := by fun_prop
  inv := by
    intro t _ _
    show (1 + 2 * t - 1) / 2 = t
    ring

noncomputable def K1 : Curve where
  c := c1
  cont := by unfold c1; fun_prop
  lam := fun q => q.2
  lam_cont := by fun_prop
  inv := fun _ _ _ => rfl

noncomputable def K2 : Curve where
  c := c2
  cont := by unfold c2; fun_prop
  lam := fun q => q.2
  lam_cont := by fun_prop
  inv := fun _ _ _ => rfl

noncomputable def K3 : Curve where
  c := c3
  cont := by unfold c3; fun_prop
  lam := fun q => 1 - q.2
  lam_cont := by fun_prop
  inv := by
    intro t _ _
    show 1 - (1 - t) = t
    ring

noncomputable def K4 : Curve where
  c := c4
  cont := by
    unfold c4
    exact (continuous_const.mul continuous_id).prodMk
      (continuous_f.comp (continuous_const.mul continuous_id))
  lam := fun q => q.1 / 4
  lam_cont := by fun_prop
  inv := by
    intro t _ _
    show 4 * t / 4 = t
    ring

noncomputable def curves : Fin 5 → Curve := ![K0, K1, K2, K3, K4]

/-- The image of the `i`-th arc, in coordinates. -/
noncomputable def segs (i : Fin 5) : Set (ℝ × ℝ) := (curves i).c '' Set.Icc 0 1

/-! ### The ten pairwise intersections -/

/-! Each lemma: `⊆` by linear arithmetic on the two parameters (after splitting the bent arc
into its four linear pieces), `⊇` by exhibiting the parameters of the common point. -/

theorem inter01 : c0 '' Set.Icc 0 1 ∩ c1 '' Set.Icc 0 1 = {(1, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff,
    Prod.mk.injEq, c0, c1]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hx, hy⟩, ⟨s, ⟨hs0, hs1⟩, hx', hy'⟩⟩
    constructor <;> linarith
  · rintro ⟨hx, hy⟩
    subst hx hy
    exact ⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩

theorem inter02 : c0 '' Set.Icc 0 1 ∩ c2 '' Set.Icc 0 1 = {(3, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff,
    Prod.mk.injEq, c0, c2]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hx, hy⟩, ⟨s, ⟨hs0, hs1⟩, hx', hy'⟩⟩
    constructor <;> linarith
  · rintro ⟨hx, hy⟩
    subst hx hy
    exact ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩

theorem inter03 : c0 '' Set.Icc 0 1 ∩ c3 '' Set.Icc 0 1 = {(1, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff,
    Prod.mk.injEq, c0, c3]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hx, hy⟩, ⟨s, ⟨hs0, hs1⟩, hx', hy'⟩⟩
    constructor <;> linarith
  · rintro ⟨hx, hy⟩
    subst hx hy
    exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩

theorem inter04 : c0 '' Set.Icc 0 1 ∩ c4 '' Set.Icc 0 1 = {(2, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff,
    Prod.mk.injEq, c0, c4]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hx, hy⟩, ⟨s, ⟨hs0, hs1⟩, hx', hy'⟩⟩
    rcases f_cases (4 * s) (by linarith) (by linarith) with
      ⟨h, hf⟩ | ⟨h, h', hf⟩ | ⟨h, h', hf⟩ | ⟨h, hf⟩ <;>
    rw [hf] at hy' <;> constructor <;> linarith
  · rintro ⟨hx, hy⟩
    subst hx hy
    exact ⟨⟨1 / 2, by norm_num⟩, ⟨1 / 2, by norm_num [f_zero, f_two, f_four]⟩⟩

theorem inter12 : c1 '' Set.Icc 0 1 ∩ c2 '' Set.Icc 0 1 = {(0, 1)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff,
    Prod.mk.injEq, c1, c2]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hx, hy⟩, ⟨s, ⟨hs0, hs1⟩, hx', hy'⟩⟩
    constructor <;> linarith
  · rintro ⟨hx, hy⟩
    subst hx hy
    exact ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩

theorem inter13 : c1 '' Set.Icc 0 1 ∩ c3 '' Set.Icc 0 1 = {(1, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff,
    Prod.mk.injEq, c1, c3]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hx, hy⟩, ⟨s, ⟨hs0, hs1⟩, hx', hy'⟩⟩
    constructor <;> linarith
  · rintro ⟨hx, hy⟩
    subst hx hy
    exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩

theorem inter14 : c1 '' Set.Icc 0 1 ∩ c4 '' Set.Icc 0 1 = {(0, 1)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff,
    Prod.mk.injEq, c1, c4]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hx, hy⟩, ⟨s, ⟨hs0, hs1⟩, hx', hy'⟩⟩
    rcases f_cases (4 * s) (by linarith) (by linarith) with
      ⟨h, hf⟩ | ⟨h, h', hf⟩ | ⟨h, h', hf⟩ | ⟨h, hf⟩ <;>
    rw [hf] at hy' <;> constructor <;> linarith
  · rintro ⟨hx, hy⟩
    subst hx hy
    exact ⟨⟨1, by norm_num⟩, ⟨0, by norm_num [f_zero, f_two, f_four]⟩⟩

theorem inter23 : c2 '' Set.Icc 0 1 ∩ c3 '' Set.Icc 0 1 = {(2, 1 / 3)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff,
    Prod.mk.injEq, c2, c3]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hx, hy⟩, ⟨s, ⟨hs0, hs1⟩, hx', hy'⟩⟩
    constructor <;> linarith
  · rintro ⟨hx, hy⟩
    subst hx hy
    exact ⟨⟨1 / 3, by norm_num⟩, ⟨2 / 3, by norm_num⟩⟩

theorem inter24 : c2 '' Set.Icc 0 1 ∩ c4 '' Set.Icc 0 1 = {(0, 1)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff,
    Prod.mk.injEq, c2, c4]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hx, hy⟩, ⟨s, ⟨hs0, hs1⟩, hx', hy'⟩⟩
    rcases f_cases (4 * s) (by linarith) (by linarith) with
      ⟨h, hf⟩ | ⟨h, h', hf⟩ | ⟨h, h', hf⟩ | ⟨h, hf⟩ <;>
    rw [hf] at hy' <;> constructor <;> linarith
  · rintro ⟨hx, hy⟩
    subst hx hy
    exact ⟨⟨1, by norm_num⟩, ⟨0, by norm_num [f_zero, f_two, f_four]⟩⟩

theorem inter34 : c3 '' Set.Icc 0 1 ∩ c4 '' Set.Icc 0 1 = {(4, 1)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff,
    Prod.mk.injEq, c3, c4]
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, hx, hy⟩, ⟨s, ⟨hs0, hs1⟩, hx', hy'⟩⟩
    rcases f_cases (4 * s) (by linarith) (by linarith) with
      ⟨h, hf⟩ | ⟨h, h', hf⟩ | ⟨h, h', hf⟩ | ⟨h, hf⟩ <;>
    rw [hf] at hy' <;> constructor <;> linarith
  · rintro ⟨hx, hy⟩
    subst hx hy
    exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num [f_zero, f_two, f_four]⟩⟩

theorem pair_lt (i j : Fin 5) (hij : i < j) : ∃ q, segs i ∩ segs j = {q} := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact ⟨_, inter01⟩
    | exact ⟨_, inter02⟩
    | exact ⟨_, inter03⟩
    | exact ⟨_, inter04⟩
    | exact ⟨_, inter12⟩
    | exact ⟨_, inter13⟩
    | exact ⟨_, inter14⟩
    | exact ⟨_, inter23⟩
    | exact ⟨_, inter24⟩
    | exact ⟨_, inter34⟩

theorem pair (i j : Fin 5) (hij : i ≠ j) : ∃ q, segs i ∩ segs j = {q} := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact pair_lt i j h
  · obtain ⟨q, hq⟩ := pair_lt j i h
    exact ⟨q, by rw [Set.inter_comm]; exact hq⟩

/-! ### The point set and the leaves -/

open Classical in
/-- `P = {a, b, c, d}`. -/
noncomputable def P : Finset Pl := {E (1, 0), E (3, 0), E (0, 1), E (4, 1)}

theorem P_card : P.card ≤ 4 := by
  unfold P
  exact Finset.card_le_four

theorem memP {q : ℝ × ℝ} (h : q = (1, 0) ∨ q = (3, 0) ∨ q = (0, 1) ∨ q = (4, 1)) :
    E q ∈ P := by
  unfold P
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem leaves (i : Fin 5) : E ((curves i).c 0) ∈ P ∧ E ((curves i).c 1) ∈ P := by
  fin_cases i
  · exact ⟨memP (Or.inl (by show c0 0 = _; norm_num [c0])),
      memP (Or.inr (Or.inl (by show c0 1 = _; norm_num [c0])))⟩
  · exact ⟨memP (Or.inl (by show c1 0 = _; norm_num [c1])),
      memP (Or.inr (Or.inr (Or.inl (by show c1 1 = _; norm_num [c1]))))⟩
  · exact ⟨memP (Or.inr (Or.inl (by show c2 0 = _; norm_num [c2]))),
      memP (Or.inr (Or.inr (Or.inl (by show c2 1 = _; norm_num [c2]))))⟩
  · exact ⟨memP (Or.inr (Or.inr (Or.inr (by show c3 0 = _; norm_num [c3])))),
      memP (Or.inl (by show c3 1 = _; norm_num [c3]))⟩
  · exact ⟨memP (Or.inr (Or.inr (Or.inl (by show c4 0 = _; norm_num [c4, f_zero])))),
      memP (Or.inr (Or.inr (Or.inr (by show c4 1 = _; norm_num [c4, f_four]))))⟩

/-- All hypotheses of the statement hold for the five drawn trees, yet `5 > |P|`. -/
theorem counterexample :
    (∀ i : Fin 5, leavesIn (curves i).tree P) ∧
    (∀ i j : Fin 5, i ≠ j → ∃ p : Pl,
      Set.range (DrawnTree.draw (curves i).tree) ∩
        Set.range (DrawnTree.draw (curves j).tree) = {p}) := by
  refine ⟨fun i => (curves i).leaves P (leaves i).1 (leaves i).2, fun i j hij => ?_⟩
  obtain ⟨q, hq⟩ := pair i j hij
  refine ⟨E q, ?_⟩
  rw [Curve.range_draw, Curve.range_draw, ← Set.image_inter E_injective]
  have hq' : (curves i).c '' Set.Icc 0 1 ∩ (curves j).c '' Set.Icc 0 1 = {q} := hq
  rw [hq', Set.image_singleton]

end OMA.D_mo_496458

open OMA.D_mo_496458 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496458.main) := by
  intro h
  have h5 : 5 ≤ P.card :=
    h P 5 (fun i => (curves i).tree) counterexample.1 counterexample.2
  have h4 := P_card
  omega
