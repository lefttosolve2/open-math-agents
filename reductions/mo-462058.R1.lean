import OMAStatements.S_mo_462058

/-!
# Finite tests for reconstruction from closed walks

The observation at length `2 * n` depends only on the labeling of the triangle
`x + y ≤ n`. Recovering a labeling up to a global transpose can therefore be
split into two finite tests. First recover the unordered labels at each reflected
pair. Then, at any ordered pair of vertices, check whether an asymmetric first
pair whose labels agree in the original orientation forces agreement at the
second vertex. One such first pair fixes the orientation everywhere. If no such
pair exists, the recovered labels agree under transpose at every vertex.

Each proposed cutoff can be tested by enumerating the labelings of its finite
triangle. Conversely, compactness of the space of pairs of labelings shows that
reconstruction would imply both finite tests. Finding the cutoffs remains open.
-/

namespace OMA.R_mo_462058_R1

open OMA.S_mo_462058

open scoped Topology

/-- Recover the two labels of a reflected pair, in either order, from a finite prefix.
The test uses labelings extended by `false` outside the indicated triangle. -/
def H1 : Prop :=
  ∀ u : Vertex, ∃ L : ℕ, u.1 + u.2 ≤ L ∧ ∀ f g : Vertex → Bool,
    (∀ v : Vertex, L < v.1 + v.2 → f v = false ∧ g v = false) →
    (∀ n ≤ L, walkSums f (2 * n) (0, 0) = walkSums g (2 * n) (0, 0)) →
    (f u = g u ∧ f (u.2, u.1) = g (u.2, u.1)) ∨
      (f u = g (u.2, u.1) ∧ f (u.2, u.1) = g u)

/-- An asymmetric pair that agrees in the original orientation fixes the label at
any specified second vertex, using a finite prefix that can depend on both vertices. -/
def H2 : Prop :=
  ∀ u v : Vertex, ∃ L : ℕ, u.1 + u.2 ≤ L ∧ v.1 + v.2 ≤ L ∧ ∀ f g : Vertex → Bool,
    (∀ w : Vertex, L < w.1 + w.2 → f w = false ∧ g w = false) →
    (∀ n ≤ L, walkSums f (2 * n) (0, 0) = walkSums g (2 * n) (0, 0)) →
    f u ≠ f (u.2, u.1) → f u = g u → f v = g v

private theorem neighbor_bounds {v w : Vertex} (hw : w ∈ neighbors v) :
    w.1 + w.2 ≤ v.1 + v.2 + 1 ∧ v.1 + v.2 ≤ w.1 + w.2 + 1 := by
  rcases v with ⟨x, y⟩
  rcases w with ⟨a, b⟩
  simp only [neighbors] at hw
  split_ifs at hw <;> simp_all <;> omega

private theorem sums_eq_zero_of_far (f : Vertex → Bool) (m : ℕ) (v : Vertex)
    (h : m < v.1 + v.2) : walkSums f m v = 0 := by
  induction m generalizing v with
  | zero =>
    have hne : v ≠ (0, 0) := by rintro rfl; simp at h
    simp [walkSums, hne]
  | succ m ih =>
    rw [walkSums]
    have hz : ((neighbors v : Multiset Vertex).bind (walkSums f m)) = 0 := by
      calc
        _ = (neighbors v : Multiset Vertex).bind (fun _ => 0) := by
          apply Multiset.bind_congr
          intro w hw
          have hb := (neighbor_bounds (by simpa using hw)).2
          exact ih w (by omega)
        _ = _ := by simp
    rw [hz, Multiset.map_zero]

/-- Every vertex that affects this observation lies within the indicated triangle. -/
theorem walkSums_congr_radius {f g : Vertex → Bool} {L m : ℕ} {v : Vertex}
    (hfg : ∀ w : Vertex, w.1 + w.2 ≤ L → f w = g w) (hm : m + v.1 + v.2 ≤ 2 * L) :
    walkSums f m v = walkSums g m v := by
  induction m generalizing v with
  | zero =>
    by_cases h : v = (0, 0)
    · subst v
      simp [walkSums, hfg (0, 0) (by simp)]
    · simp [walkSums, h]
  | succ m ih =>
    by_cases h : m + 1 < v.1 + v.2
    · rw [sums_eq_zero_of_far f (m + 1) v h, sums_eq_zero_of_far g (m + 1) v h]
    have hv : v.1 + v.2 ≤ L := by omega
    rw [walkSums, walkSums, hfg v hv]
    congr 1
    apply Multiset.bind_congr
    intro w hw
    have hb := (neighbor_bounds (by simpa using hw)).1
    exact ih (by omega)

private theorem truncated_prefix (L : ℕ) (f g : Vertex → Bool)
    (h : ∀ n, walkSums f (2 * n) (0, 0) = walkSums g (2 * n) (0, 0)) :
    let truncate := fun (a : Vertex → Bool) (v : Vertex) => if v.1 + v.2 ≤ L then a v else false
    ∀ n ≤ L, walkSums (truncate f) (2 * n) (0, 0) = walkSums (truncate g) (2 * n) (0, 0) := by
  intro truncate n hn
  have hc (a : Vertex → Bool) : walkSums (truncate a) (2 * n) (0, 0) = walkSums a (2 * n) (0, 0) :=
    walkSums_congr_radius (fun v hv => if_pos hv) (by simp; omega)
  rw [hc f, hc g, h n]

private theorem isClosed_of_finite_radius {P : ((Vertex → Bool) × (Vertex → Bool)) → Prop}
    (L : ℕ) (hP : ∀ p q,
      (∀ v : Vertex, v.1 + v.2 ≤ L → p.1 v = q.1 v ∧ p.2 v = q.2 v) → (P p ↔ P q)) :
    IsClosed {p | P p} := by
  let X := (Vertex → Bool) × (Vertex → Bool)
  let S : Set Vertex := {v | v.1 + v.2 ≤ L}
  have hS : S.Finite := by
    refine (Finset.finite_toSet ((Finset.range (L + 1)).product (Finset.range (L + 1)))).subset ?_
    intro v hv
    change v.1 + v.2 ≤ L at hv
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have eval_eq (eval : X → Bool) (heval : Continuous eval) :
      ∀ᶠ q in 𝓝 p, eval q = eval p :=
    heval.continuousAt (mem_nhds_discrete.mpr (Set.mem_singleton (eval p)))
  have hneigh : ∀ᶠ q in 𝓝 p, ∀ v ∈ S, q.1 v = p.1 v ∧ q.2 v = p.2 v :=
    hS.eventually_all.mpr fun v _ =>
      (eval_eq (fun q => q.1 v) ((continuous_apply v).comp continuous_fst)).and
        (eval_eq (fun q => q.2 v) ((continuous_apply v).comp continuous_snd))
  exact Filter.mem_of_superset hneigh fun q hq hqP => hp ((hP q p hq).mp hqP)

private theorem exists_finite_prefix {P : ((Vertex → Bool) × (Vertex → Bool)) → Prop}
    (R : ℕ) (hP : ∀ p q,
      (∀ v : Vertex, v.1 + v.2 ≤ R → p.1 v = q.1 v ∧ p.2 v = q.2 v) → (P p ↔ P q))
    (full : ∀ f g : Vertex → Bool,
      (∀ n, walkSums f (2 * n) (0, 0) = walkSums g (2 * n) (0, 0)) → P (f, g)) :
    ∃ L ≥ R, ∀ f g : Vertex → Bool,
      (∀ n ≤ L, walkSums f (2 * n) (0, 0) = walkSums g (2 * n) (0, 0)) → P (f, g) := by
  classical
  by_contra! failure
  let Bad (i : ℕ) : Set ((Vertex → Bool) × (Vertex → Bool)) :=
    {p | (∀ n ≤ R + i, walkSums p.1 (2 * n) (0, 0) = walkSums p.2 (2 * n) (0, 0)) ∧ ¬ P p}
  have hnonempty (i : ℕ) : (Bad i).Nonempty := by
    obtain ⟨f, g, hObs, hPnot⟩ := failure (R + i) (by omega)
    exact ⟨(f, g), hObs, hPnot⟩
  have hnest (i : ℕ) : Bad (i + 1) ⊆ Bad i :=
    fun _ hp => ⟨fun n hn => hp.1 n (by omega), hp.2⟩
  have hclosed (i : ℕ) : IsClosed (Bad i) := by
    apply isClosed_of_finite_radius (R + i)
    intro p q hagree
    have hpq := hP p q (fun v hv => hagree v (by omega))
    have heq (n : ℕ) (hn : n ≤ R + i) :
        (walkSums p.1 (2 * n) (0, 0) = walkSums p.2 (2 * n) (0, 0)) ↔
          (walkSums q.1 (2 * n) (0, 0) = walkSums q.2 (2 * n) (0, 0)) := by
      have hn' : 2 * n + (0, 0).1 + (0, 0).2 ≤ 2 * (R + i) := by simp; omega
      rw [walkSums_congr_radius (fun v hv => (hagree v hv).1) hn',
        walkSums_congr_radius (fun v hv => (hagree v hv).2) hn']
    exact and_congr (forall_congr' fun n => forall_congr' (heq n)) (not_congr hpq)
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    Bad hnest hnonempty (hclosed 0).isCompact hclosed
  have hbad (i : ℕ) : p ∈ Bad i := Set.mem_iInter.mp hp i
  exact (hbad 0).2 (full p.1 p.2 fun n => (hbad n).1 n (by omega))

/-- The two finite conditions are necessary as well as sufficient. -/
theorem finite_tests_of_reconstruction (reconstruct : type_of% @OMA.S_mo_462058.main) : H1 ∧ H2 := by
  constructor
  · intro u
    let P (p : (Vertex → Bool) × (Vertex → Bool)) : Prop :=
      (p.1 u = p.2 u ∧ p.1 (u.2, u.1) = p.2 (u.2, u.1)) ∨
        (p.1 u = p.2 (u.2, u.1) ∧ p.1 (u.2, u.1) = p.2 u)
    obtain ⟨L, hu, hL⟩ := exists_finite_prefix (P := P) (u.1 + u.2) (by
      intro p q h
      obtain ⟨h1, h2⟩ := h u (by omega)
      obtain ⟨h3, h4⟩ := h (u.2, u.1) (by change u.2 + u.1 ≤ u.1 + u.2; omega)
      simp only [P, h1, h2, h3, h4]) (by
      intro f g obs
      rcases reconstruct f g obs with he | ht
      · subst g; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨ht u, ht (u.2, u.1)⟩)
    exact ⟨L, hu, fun f g _ obs => hL f g obs⟩
  · intro u v
    let P (p : (Vertex → Bool) × (Vertex → Bool)) : Prop :=
      p.1 u ≠ p.1 (u.2, u.1) → p.1 u = p.2 u → p.1 v = p.2 v
    obtain ⟨L, hL, hcheck⟩ := exists_finite_prefix (P := P) (max (u.1 + u.2) (v.1 + v.2)) (by
      intro p q h
      obtain ⟨h1, h2⟩ := h u (le_max_left _ _)
      obtain ⟨h3, _⟩ := h (u.2, u.1) (by
        change u.2 + u.1 ≤ max (u.1 + u.2) (v.1 + v.2)
        rw [Nat.add_comm u.2 u.1]; exact le_max_left _ _)
      obtain ⟨h4, h5⟩ := h v (le_max_right _ _)
      simp only [P, h1, h2, h3, h4, h5]) (by
      intro f g obs ha he
      rcases reconstruct f g obs with h | h
      · exact congrFun h v
      · exact (ha (he.trans (h (u.2, u.1)).symm)).elim)
    exact ⟨L, (le_max_left _ _).trans hL, (le_max_right _ _).trans hL, fun f g _ obs => hcheck f g obs⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_462058.main := by
  intro pairs orientation f g equalObs
  have pair (u : Vertex) :
      (f u = g u ∧ f (u.2, u.1) = g (u.2, u.1)) ∨
        (f u = g (u.2, u.1) ∧ f (u.2, u.1) = g u) := by
    obtain ⟨L, hu, check⟩ := pairs u
    let trunc (a : Vertex → Bool) (v : Vertex) := if v.1 + v.2 ≤ L then a v else false
    have hs : u.2 + u.1 ≤ L := by omega
    have hoff (v : Vertex) (hv : L < v.1 + v.2) : trunc f v = false ∧ trunc g v = false := by
      simp [trunc, Nat.not_le.mpr hv]
    simpa [trunc, hu, hs] using check (trunc f) (trunc g) hoff (truncated_prefix L f g equalObs)
  by_cases anchor : ∃ u : Vertex, f u ≠ f (u.2, u.1) ∧ f u = g u
  · obtain ⟨u, ha, he⟩ := anchor
    left
    funext v
    obtain ⟨L, hu, hv, check⟩ := orientation u v
    let trunc (a : Vertex → Bool) (w : Vertex) := if w.1 + w.2 ≤ L then a w else false
    have hs : u.2 + u.1 ≤ L := by omega
    have hoff (w : Vertex) (hw : L < w.1 + w.2) : trunc f w = false ∧ trunc g w = false := by
      simp [trunc, Nat.not_le.mpr hw]
    have ha' : trunc f u ≠ trunc f (u.2, u.1) := by simpa [trunc, hu, hs] using ha
    have he' : trunc f u = trunc g u := by simpa [trunc, hu] using he
    simpa [trunc, hv] using
      check (trunc f) (trunc g) hoff (truncated_prefix L f g equalObs) ha' he'
  · right
    intro u
    rcases pair u with ⟨h, hs⟩ | ⟨h, _⟩
    · have hf : f u = f (u.2, u.1) := by
        by_contra hne
        exact anchor ⟨u, hne, h⟩
      exact hf.trans hs
    · exact h

end OMA.R_mo_462058_R1
