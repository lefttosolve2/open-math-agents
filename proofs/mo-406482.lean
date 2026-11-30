import OMAStatements.S_mo_406482

-- Problem: mo-406482 (statement written in this run, statements/mo-406482.lean)
-- Credit: @julianibarz

open GromovHausdorff

namespace OMA.Mo406482

-- The off-diagonal entries are grouped by the unordered pair of labels.
def edge (k : Fin 3) (x y : Fin 4) : ℕ :=
  match x.val, y.val with
  | 0, 1 | 1, 0 => 20
  | 2, 3 | 3, 2 => 25
  | 0, 2 | 2, 0 => if k = 0 then 32 else if k = 1 then 31 else 29
  | 1, 2 | 2, 1 => if k = 0 then 28 else if k = 1 then 29 else 31
  | 0, 3 | 3, 0 => if k = 0 then 35 else 37
  | 1, 3 | 3, 1 => if k = 0 then 35 else 33
  | _, _ => 0

lemma edge_diag (k : Fin 3) (x : Fin 4) : edge k x x = 0 := by
  fin_cases x <;> rfl

lemma edge_symm (k : Fin 3) (x y : Fin 4) : edge k x y = edge k y x := by
  fin_cases x <;> fin_cases y <;> rfl

lemma edge_bounds (k : Fin 3) (x y : Fin 4) (h : x ≠ y) :
    20 ≤ edge k x y ∧ edge k x y ≤ 37 := by
  fin_cases k <;> fin_cases x <;> fin_cases y <;> first | contradiction | decide

def Space (_ : Fin 3) := Fin 4

instance (k : Fin 3) : Nonempty (Space k) := ⟨(0 : Fin 4)⟩

instance (k : Fin 3) : Finite (Space k) := inferInstanceAs (Finite (Fin 4))

def D (k : Fin 3) (x y : Fin 4) : ℝ := edge k x y

lemma D_diag (k : Fin 3) (x : Fin 4) : D k x x = 0 := by
  simp [D, edge_diag]

lemma D_nonneg (k : Fin 3) (x y : Fin 4) : 0 ≤ D k x y :=
  Nat.cast_nonneg _

lemma D_bounds (k : Fin 3) (x y : Fin 4) (h : x ≠ y) :
    20 ≤ D k x y ∧ D k x y ≤ 37 := by
  unfold D
  exact_mod_cast edge_bounds k x y h

noncomputable instance (k : Fin 3) : MetricSpace (Space k) where
  dist := D k
  dist_self x := D_diag k x
  dist_comm x y := congrArg Nat.cast (edge_symm k x y)
  dist_triangle x y z := by
    obtain rfl | hxy := eq_or_ne x y
    · rw [D_diag k x, zero_add]
    obtain rfl | hyz := eq_or_ne y z
    · rw [D_diag k y, add_zero]
    obtain rfl | hxz := eq_or_ne x z
    · rw [D_diag k x]
      exact add_nonneg (D_nonneg k x y) (D_nonneg k y x)
    have h₁ := (D_bounds k x y hxy).1
    have h₂ := (D_bounds k y z hyz).1
    have h₃ := (D_bounds k x z hxz).2
    linarith
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have h₁ := (D_bounds k x y hne).1
    change D k x y = 0 at h
    linarith

def next (k : Fin 3) : Fin 3 := k + 1

def anchor (k : Fin 3) : Fin 4 := if k = 1 then 3 else 2

def target (k : Fin 3) : Fin 4 := if k = 2 then 1 else 0

def near (a b : ℕ) : Prop := a ≤ b + 2 ∧ b ≤ a + 2

instance (a b : ℕ) : Decidable (near a b) := inferInstanceAs (Decidable (_ ∧ _))

-- Three distances distinguish the possible images of label 0 on each leg.
lemma forced (k : Fin 3) (a b c : Fin 4)
    (hab : near (edge k 0 1) (edge (next k) a b))
    (hac : near (edge k 0 (anchor k)) (edge (next k) a c))
    (hbc : near (edge k 1 (anchor k)) (edge (next k) b c)) :
    a = target k := by
  have cert : ∀ (i : Fin 3) (u v w : Fin 4),
      near (edge i 0 1) (edge (next i) u v) →
      near (edge i 0 (anchor i)) (edge (next i) u w) →
      near (edge i 1 (anchor i)) (edge (next i) v w) →
      u = target i := by decide
  exact cert k a b c hab hac hbc

def align (k : Fin 3) : Fin 4 ≃ Fin 4 :=
  if k = 2 then Equiv.swap 0 1 else Equiv.refl _

lemma aligned_near (k : Fin 3) (x y : Fin 4) :
    near (edge k x y) (edge (next k) (align k x) (align k y)) := by
  have cert : ∀ (i : Fin 3) (u v : Fin 4),
      near (edge i u v) (edge (next i) (align i u) (align i v)) := by decide
  exact cert k x y

lemma near_iff {a b : ℕ} :
    near a b ↔ (a : ℝ) ≤ (b : ℝ) + 2 ∧ (b : ℝ) ≤ (a : ℝ) + 2 := by
  unfold near
  constructor <;> intro h <;> exact_mod_cast h

instance (k : Fin 3) : CompactSpace (Space k) :=
  ⟨(Set.toFinite _).isCompact⟩

noncomputable def point (k : Fin 3) : GHSpace := toGHSpace (Space k)

noncomputable def repFor (k : Fin 3) (p : GHSpace) (h : point k = p) :
    Space k ≃ᵢ p.Rep :=
  Classical.choice (toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
    (h.trans (GHSpace.toGHSpace_rep p).symm))

lemma point_dist_le (k : Fin 3) : dist (point k) (point (next k)) ≤ 1 := by
  rw [dist_ghDist]
  let e := repFor k (point k) rfl
  let e' := repFor (next k) (point (next k)) rfl
  let Φ : ↑(Set.univ : Set (point k).Rep) → (point (next k)).Rep :=
    fun x => e' (align k (e.symm x.val))
  have h₁ (x : (point k).Rep) :
      ∃ y ∈ (Set.univ : Set (point k).Rep), dist x y ≤ (0 : ℝ) :=
    ⟨x, Set.mem_univ _, (dist_self _).le⟩
  have h₂ (x : (point (next k)).Rep) : ∃ y, dist x (Φ y) ≤ (0 : ℝ) := by
    let z : Space k := (align k).symm (e'.symm x)
    refine ⟨⟨e z, Set.mem_univ _⟩, ?_⟩
    have he : e.symm (e z) = z := e.toEquiv.symm_apply_apply z
    have ha : align k z = (e'.symm x : Fin 4) := (align k).apply_symm_apply (e'.symm x)
    have hΦ : Φ ⟨e z, Set.mem_univ _⟩ = x := calc
      _ = e' (align k z) := congrArg (fun t : Space k => e' (align k t)) he
      _ = e' (e'.symm x) := congrArg (fun t : Fin 4 => e' t) ha
      _ = x := e'.toEquiv.apply_symm_apply x
    rw [hΦ, dist_self]
  have h₃ (x y : ↑(Set.univ : Set (point k).Rep)) :
      |dist x y - dist (Φ x) (Φ y)| ≤ (2 : ℝ) := by
    have hleft : dist x y = D k (e.symm x.val) (e.symm y.val) :=
      (e.symm.isometry.dist_eq x.val y.val).symm
    have hright : dist (Φ x) (Φ y) =
        D (next k) (align k (e.symm x.val)) (align k (e.symm y.val)) :=
      e'.isometry.dist_eq (align k (e.symm x.val)) (align k (e.symm y.val))
    rw [hleft, hright]
    have h := near_iff.mp (aligned_near k (e.symm x.val) (e.symm y.val))
    unfold D
    exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
  calc
    ghDist (point k).Rep (point (next k)).Rep ≤ 0 + 2 / 2 + 0 :=
      ghDist_le_of_approx_subsets Φ h₁ h₂ h₃
    _ = 1 := by norm_num

lemma exists_close {Z : Type} [MetricSpace Z] {k l : Fin 3}
    (f : Space k → Z) (g : Space l → Z)
    (h : Metric.hausdorffDist (Set.range f) (Set.range g) ≤ 1) (x : Space k) :
    ∃ y : Space l, dist (f x) (g y) ≤ 1 := by
  have hs : (Set.range f).Nonempty := ⟨f x, x, rfl⟩
  have ht : (Set.range g).Nonempty := ⟨g (0 : Fin 4), (0 : Fin 4), rfl⟩
  have hsC : IsCompact (Set.range f) := (Set.finite_range f).isCompact
  have htC : IsCompact (Set.range g) := (Set.finite_range g).isCompact
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    hs ht hsC.isBounded htC.isBounded
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := htC.exists_infDist_eq_dist ht (f x)
  refine ⟨y, ?_⟩
  rw [← hy]
  have hx : f x ∈ Set.range f := ⟨x, rfl⟩
  exact (Metric.infDist_le_hausdorffDist_of_mem hx hfin).trans h

lemma close_distortion {Z : Type} [MetricSpace Z] {k l : Fin 3}
    {f : Space k → Z} {g : Space l → Z} (hf : Isometry f) (hg : Isometry g)
    {x y : Space k} {u v : Space l}
    (hx : dist (f x) (g u) ≤ 1) (hy : dist (f y) (g v) ≤ 1) :
    near (edge k x y) (edge l u v) := by
  apply near_iff.mpr
  change dist x y ≤ dist u v + 2 ∧ dist u v ≤ dist x y + 2
  rw [← hf.dist_eq x y, ← hg.dist_eq u v]
  have h₁ := dist_triangle4 (f x) (g u) (g v) (f y)
  have h₂ := dist_triangle4 (g u) (f x) (f y) (g v)
  rw [dist_comm (g v) (f y)] at h₁
  rw [dist_comm (g u) (f x)] at h₂
  constructor <;> linarith

lemma forced_move {Z : Type} [MetricSpace Z] (k : Fin 3)
    (f : Space k → Z) (g : Space (next k) → Z) (hf : Isometry f) (hg : Isometry g)
    (h : Metric.hausdorffDist (Set.range f) (Set.range g) ≤ 1) :
    dist (f (0 : Fin 4)) (g (target k)) ≤ 1 := by
  obtain ⟨a, ha⟩ := exists_close f g h (0 : Fin 4)
  obtain ⟨b, hb⟩ := exists_close f g h (1 : Fin 4)
  obtain ⟨c, hc⟩ := exists_close f g h (anchor k)
  have htarget := forced k a b c (close_distortion hf hg ha hb)
    (close_distortion hf hg ha hc) (close_distortion hf hg hb hc)
  exact htarget ▸ ha

lemma no_common {Z : Type} [MetricSpace Z] {Y : Fin 3 → GHSpace}
    (hY : ∀ k, Y k = point k) (f : (k : Fin 3) → (Y k).Rep → Z)
    (hf : ∀ k, Isometry (f k))
    (hd : ∀ k l, Metric.hausdorffDist (Set.range (f k)) (Set.range (f l)) = dist (Y k) (Y l)) :
    False := by
  let e (k : Fin 3) := repFor k (Y k) (hY k).symm
  let g (k : Fin 3) : Space k → Z := f k ∘ e k
  have hg (k : Fin 3) : Isometry (g k) := (hf k).comp (e k).isometry
  have hr (k : Fin 3) : Set.range (g k) = Set.range (f k) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e k x, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(e k).symm y, by simp [g]⟩
  have hstep (k : Fin 3) : dist (g k (0 : Fin 4)) (g (next k) (target k)) ≤ 1 := by
    apply forced_move k (g k) (g (next k)) (hg k) (hg (next k))
    rw [hr, hr, hd, hY, hY]
    exact point_dist_le k
  -- The three short steps lead from label 0 to label 1 of the same space.
  have hab := hstep 0
  have hbc := hstep 1
  have hca := hstep 2
  change dist (g 0 (0 : Fin 4)) (g 1 (0 : Fin 4)) ≤ 1 at hab
  change dist (g 1 (0 : Fin 4)) (g 2 (0 : Fin 4)) ≤ 1 at hbc
  change dist (g 2 (0 : Fin 4)) (g 0 (1 : Fin 4)) ≤ 1 at hca
  have hfar : dist (g 0 (0 : Fin 4)) (g 0 (1 : Fin 4)) = 20 := by
    calc
      _ = D 0 0 1 := (hg 0).dist_eq (0 : Fin 4) (1 : Fin 4)
      _ = 20 := by norm_num [D, edge]
  linarith [dist_triangle4 (g 0 (0 : Fin 4)) (g 1 (0 : Fin 4))
    (g 2 (0 : Fin 4)) (g 0 (1 : Fin 4))]

end OMA.Mo406482

open OMA.Mo406482

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406482.main) := by
  intro h
  rcases h with hseq | hfin
  · let I (n : ℕ) : Fin 3 := if h : n < 3 then ⟨n, h⟩ else 0
    let X (n : ℕ) : GHSpace := point (I n)
    have ht : Filter.Tendsto X Filter.atTop (nhds (point 0)) := by
      apply (Filter.tendsto_congr' (f₂ := fun _ => point 0) ?_).2 tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
      simp [X, I, Nat.not_lt.mpr hn]
    obtain ⟨Z, mZ, f, hf, hd⟩ := hseq X (point 0) ht
    have hX (k : Fin 3) : X k.val = point k := by
      simp [X, I, k.isLt]
    exact @no_common Z mZ (fun k => X k.val) hX
      (fun k => f k.val) (fun k => hf k.val) (fun k l => hd k.val l.val)
  · obtain ⟨Z, mZ, f, hf, hd⟩ := hfin 3 point
    exact @no_common Z mZ point (fun _ => rfl) f hf hd
