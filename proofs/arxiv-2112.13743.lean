import OMAStatements.S_arxiv_2112_13743

/-!
The counterexample is a stacked tetrahedron with six vertices. Its skeleton
is oriented by the vertex order 4, 2, 0, 3, 5, 1. The convex hull and the
orientation satisfy the hypotheses of Conjecture 5.2.

In the profile with inputs vertex 2 and edge 15, and output the full
polytope, the reduced bar complex contains two distinct nonzero cycles
with three internal vertices. The excess of the profile is three, so
shortness excludes any tree with four internal vertices there. Both
cycles therefore survive in homology. Koszul self-duality would require
this profile to have one-dimensional bar homology.
-/

open OMA.S_arxiv_2112_13743
namespace OperadCounterexample

abbrev Vertex := Fin 6
abbrev Face := Fin 27

/-- Nonempty faces of the convex hull listed by their vertex bit masks. -/
def fromMask (mask : Fin 64) : Finset Vertex :=
  Finset.univ.filter fun v => mask.val.testBit v.val

def vertices (f : Face) : Finset Vertex :=
  fromMask ((![1, 2, 4, 8, 16, 32, 3, 5, 9, 33, 6, 34, 12, 20, 36, 24, 40, 48, 7, 35, 13, 41, 38, 28, 52, 56, 63] : Face → Fin 64) f)

def dim (f : Face) : ℕ :=
  if f.val < 6 then 0 else if f.val < 18 then 1 else if f.val < 26 then 2 else 3

/-- The Hamiltonian path 4, 2, 0, 3, 5, 1 induces reachability on the skeleton. -/
def height : Vertex → ℕ := ![2, 5, 1, 3, 0, 4]

def src (f : Face) : Vertex :=
  (![0, 1, 2, 3, 4, 5, 0, 2, 0, 0, 2, 5, 2, 4, 2, 4, 3, 4, 2, 0, 2, 0, 2, 4, 4, 4, 4] : Face → Vertex) f

def dst (f : Face) : Vertex :=
  (![0, 1, 2, 3, 4, 5, 1, 0, 3, 5, 1, 1, 3, 2, 5, 3, 5, 5, 1, 1, 3, 5, 1, 3, 5, 5, 1] : Face → Vertex) f

def edges (a b : Vertex) : Bool :=
  decide (∃ f : Face, dim f = 1 ∧ vertices f = {a, b})

def witness : DirectedPolytope Vertex Face :=
  ⟨vertices, dim, fun a b => decide (height a < height b) && edges a b,
    fun a b => decide (height a ≤ height b), src, dst⟩

def coords (v : Vertex) : Fin 3 → ℝ :=
  match v.val with
  | 0 => ![1, 1, 0]
  | 1 => ![-1, -1, 1]
  | 2 => ![-2, -2, 1]
  | 3 => ![-2, 1, -1]
  | 4 => ![-2, 1, 0]
  | _ => ![0, 2, 2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma exposed (mask : Fin 64) (hn : (fromMask mask).Nonempty) :
    (∃ f : Face, vertices f = fromMask mask) ↔
    ∃ (u : Fin 3 → ℝ) (m : ℝ),
      (∀ v ∈ fromMask mask, score coords u v = m) ∧
      (∀ v ∉ fromMask mask, score coords u v < m) := by
  fin_cases mask
  · exact False.elim ((by decide : ¬ (fromMask 0).Nonempty) hn)
  · constructor
    · intro _
      refine ⟨![8, 1, -2], (9 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨0, by decide⟩
  · constructor
    · intro _
      refine ⟨![7, -5, 6], (4 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨1, by decide⟩
  · constructor
    · intro _
      refine ⟨![6, -4, 4], (2 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨6, by decide⟩
  · constructor
    · intro _
      refine ⟨![-5, -2, 5], (19 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨2, by decide⟩
  · constructor
    · intro _
      refine ⟨![2, -3, -3], (-1 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨7, by decide⟩
  · constructor
    · intro _
      refine ⟨![2, -2, 2], (2 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨10, by decide⟩
  · constructor
    · intro _
      refine ⟨![1, -1, 0], (0 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨18, by decide⟩
  · constructor
    · intro _
      refine ⟨![0, 7, -6], (13 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨3, by decide⟩
  · constructor
    · intro _
      refine ⟨![2, 5, -6], (7 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨8, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 10) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hout 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 11) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hout 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · intro _
      refine ⟨![0, -2, -3], (1 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨12, by decide⟩
  · constructor
    · intro _
      refine ⟨![1, -2, -3], (-1 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨20, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 14) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hout 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 15) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hout 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · intro _
      refine ⟨![-9, 4, 6], (22 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨4, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 17) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hout 1 (by decide)
      have h3 := hout 3 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hout 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h3 h4 h5
      linarith only [h0, h1, h3, h4, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 18) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hout 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h4 h5
      linarith only [h0, h1, h2, h4, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 19) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hout 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h4 h5
      linarith only [h0, h1, h2, h4, h5]
  · constructor
    · intro _
      refine ⟨![-8, 2, 6], (18 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨13, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 21) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hout 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hout 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 22) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hout 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h4 h5
      linarith only [h0, h1, h2, h4, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 23) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hout 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · intro _
      refine ⟨![-2, 2, 0], (6 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨15, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 25) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hout 1 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hout 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h3 h4 h5
      linarith only [h0, h1, h3, h4, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 26) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 27) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · intro _
      refine ⟨![-1, 0, 0], (2 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨23, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 29) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hout 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 30) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 31) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h5 := hout 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h5
      linarith only [h0, h1, h2, h3, h5]
  · constructor
    · intro _
      refine ⟨![-1, 7, 9], (32 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨5, by decide⟩
  · constructor
    · intro _
      refine ⟨![6, 4, 1], (10 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨9, by decide⟩
  · constructor
    · intro _
      refine ⟨![6, -4, 6], (4 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨11, by decide⟩
  · constructor
    · intro _
      refine ⟨![5, -3, 4], (2 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨19, by decide⟩
  · constructor
    · intro _
      refine ⟨![-6, 1, 8], (18 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨14, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 37) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hout 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hout 3 (by decide)
      have h5 := hin 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h5
      linarith only [h0, h1, h2, h3, h5]
  · constructor
    · intro _
      refine ⟨![1, -1, 2], (2 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨22, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 39) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hout 3 (by decide)
      have h5 := hin 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h5
      linarith only [h0, h1, h2, h3, h5]
  · constructor
    · intro _
      refine ⟨![0, 9, -3], (12 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨16, by decide⟩
  · constructor
    · intro _
      refine ⟨![1, 7, -3], (8 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨21, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 42) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hout 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 43) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hout 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 44) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hout 4 (by decide)
      have h5 := hin 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h2 h3 h4 h5
      linarith only [h0, h2, h3, h4, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 45) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hout 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h5 := hin 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h5
      linarith only [h0, h1, h2, h3, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 46) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hout 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 47) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hout 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · intro _
      refine ⟨![-8, 4, 6], (20 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨17, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 49) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hout 1 (by decide)
      have h3 := hout 3 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hin 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h3 h4 h5
      linarith only [h0, h1, h3, h4, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 50) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hin 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h4 h5
      linarith only [h0, h1, h2, h4, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 51) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hin 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h4 h5
      linarith only [h0, h1, h2, h4, h5]
  · constructor
    · intro _
      refine ⟨![-7, 2, 6], (16 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨24, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 53) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hout 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hout 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 54) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hin 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h4 h5
      linarith only [h0, h1, h2, h4, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 55) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hout 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · intro _
      refine ⟨![-1, 2, 0], (4 : ℝ), ?_, ?_⟩
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        fin_cases v <;> first | (exfalso; revert hv; decide) | norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
    · intro _
      exact ⟨25, by decide⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 57) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hout 1 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hin 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h3 h4 h5
      linarith only [h0, h1, h3, h4, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 58) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 59) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hout 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 60) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      have h5 := hin 5 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h2 h3 h4 h5
      linarith only [h0, h2, h3, h4, h5]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 61) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hin 0 (by decide)
      have h1 := hout 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · rintro ⟨f, hf⟩
      exact False.elim ((by decide : ∀ f : Face, vertices f ≠ fromMask 62) f hf)
    · rintro ⟨u, m, hin, hout⟩
      have h0 := hout 0 (by decide)
      have h1 := hin 1 (by decide)
      have h2 := hin 2 (by decide)
      have h3 := hin 3 (by decide)
      have h4 := hin 4 (by decide)
      norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two] at h0 h1 h2 h3 h4
      linarith only [h0, h1, h2, h3, h4]
  · constructor
    · intro _
      refine ⟨![0, 0, 0], (0 : ℝ), ?_, ?_⟩
      · intro v _
        fin_cases v <;> norm_num [score, coords, Fin.sum_univ_three, Matrix.cons_val_two]
      · intro v hv
        exact (hv ((by decide : ∀ w : Vertex, w ∈ fromMask 63) v)).elim
    · intro _
      exact ⟨26, by decide⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
lemma geometric : witness.Geometric := by
  refine ⟨?_, ?_, ?_, ?_, 3, coords, ?_, ?_⟩
  · change ∀ a b : Face, vertices a = vertices b → a = b
    decide
  · change ∀ v : Vertex, ∃ f : Face, vertices f = {v}
    decide
  · change ∀ f : Face, (vertices f).Nonempty ∧ (dim f = 0 ↔ (vertices f).card = 1)
    decide
  · change ∀ a b : Face,
      (vertices a ⊂ vertices b ∧ ¬ ∃ c : Face, vertices a ⊂ vertices c ∧
          vertices c ⊂ vertices b) → dim b = dim a + 1
    decide
  · intro v w h
    fin_cases v <;> fin_cases w <;> first | rfl |
      (have h0 := congrFun h 0
       have h1 := congrFun h 1
       have h2 := congrFun h 2
       norm_num [coords, Matrix.cons_val_two] at *)
  · intro s hs
    have hm : ∀ t : Finset Vertex, ∃ mask : Fin 64, fromMask mask = t := by decide
    obtain ⟨mask, rfl⟩ := hm s
    exact exposed mask hs

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma directed : witness.Directed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro a b
    constructor
    · intro h
      change decide (height a ≤ height b) = true at h
      have hv := of_decide_eq_true h
      fin_cases a <;> fin_cases b
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail (c := 1) (Relation.ReflTransGen.tail (c := 5) (Relation.ReflTransGen.tail (c := 3) (Relation.ReflTransGen.refl) (by decide)) (by decide)) (by decide)
      · exact False.elim ((by decide : ¬ height 0 ≤ height 2) hv)
      · exact Relation.ReflTransGen.tail (c := 3) (Relation.ReflTransGen.refl) (by decide)
      · exact False.elim ((by decide : ¬ height 0 ≤ height 4) hv)
      · exact Relation.ReflTransGen.tail (c := 5) (Relation.ReflTransGen.tail (c := 3) (Relation.ReflTransGen.refl) (by decide)) (by decide)
      · exact False.elim ((by decide : ¬ height 1 ≤ height 0) hv)
      · exact Relation.ReflTransGen.refl
      · exact False.elim ((by decide : ¬ height 1 ≤ height 2) hv)
      · exact False.elim ((by decide : ¬ height 1 ≤ height 3) hv)
      · exact False.elim ((by decide : ¬ height 1 ≤ height 4) hv)
      · exact False.elim ((by decide : ¬ height 1 ≤ height 5) hv)
      · exact Relation.ReflTransGen.tail (c := 0) (Relation.ReflTransGen.refl) (by decide)
      · exact Relation.ReflTransGen.tail (c := 1) (Relation.ReflTransGen.tail (c := 5) (Relation.ReflTransGen.tail (c := 3) (Relation.ReflTransGen.tail (c := 0) (Relation.ReflTransGen.refl) (by decide)) (by decide)) (by decide)) (by decide)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail (c := 3) (Relation.ReflTransGen.tail (c := 0) (Relation.ReflTransGen.refl) (by decide)) (by decide)
      · exact False.elim ((by decide : ¬ height 2 ≤ height 4) hv)
      · exact Relation.ReflTransGen.tail (c := 5) (Relation.ReflTransGen.tail (c := 3) (Relation.ReflTransGen.tail (c := 0) (Relation.ReflTransGen.refl) (by decide)) (by decide)) (by decide)
      · exact False.elim ((by decide : ¬ height 3 ≤ height 0) hv)
      · exact Relation.ReflTransGen.tail (c := 1) (Relation.ReflTransGen.tail (c := 5) (Relation.ReflTransGen.refl) (by decide)) (by decide)
      · exact False.elim ((by decide : ¬ height 3 ≤ height 2) hv)
      · exact Relation.ReflTransGen.refl
      · exact False.elim ((by decide : ¬ height 3 ≤ height 4) hv)
      · exact Relation.ReflTransGen.tail (c := 5) (Relation.ReflTransGen.refl) (by decide)
      · exact Relation.ReflTransGen.tail (c := 0) (Relation.ReflTransGen.tail (c := 2) (Relation.ReflTransGen.refl) (by decide)) (by decide)
      · exact Relation.ReflTransGen.tail (c := 1) (Relation.ReflTransGen.tail (c := 5) (Relation.ReflTransGen.tail (c := 3) (Relation.ReflTransGen.tail (c := 0) (Relation.ReflTransGen.tail (c := 2) (Relation.ReflTransGen.refl) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
      · exact Relation.ReflTransGen.tail (c := 2) (Relation.ReflTransGen.refl) (by decide)
      · exact Relation.ReflTransGen.tail (c := 3) (Relation.ReflTransGen.tail (c := 0) (Relation.ReflTransGen.tail (c := 2) (Relation.ReflTransGen.refl) (by decide)) (by decide)) (by decide)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail (c := 5) (Relation.ReflTransGen.tail (c := 3) (Relation.ReflTransGen.tail (c := 0) (Relation.ReflTransGen.tail (c := 2) (Relation.ReflTransGen.refl) (by decide)) (by decide)) (by decide)) (by decide)
      · exact False.elim ((by decide : ¬ height 5 ≤ height 0) hv)
      · exact Relation.ReflTransGen.tail (c := 1) (Relation.ReflTransGen.refl) (by decide)
      · exact False.elim ((by decide : ¬ height 5 ≤ height 2) hv)
      · exact False.elim ((by decide : ¬ height 5 ≤ height 3) hv)
      · exact False.elim ((by decide : ¬ height 5 ≤ height 4) hv)
      · exact Relation.ReflTransGen.refl
    · intro h
      change decide (height a ≤ height b) = true
      apply decide_eq_true
      induction h with
      | refl => exact le_rfl
      | tail _ he ih =>
        exact ih.trans (le_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp he).1))
  · decide
  · decide

lemma nonpos (l : List Face) (hl : ∀ a ∈ l, dim a ≤ 1) :
    (l.map fun a => (dim a : ℤ) - 1).sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hh := ih (fun b hb => hl b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    omega

set_option maxRecDepth 5000 in
lemma two_faces (a b : Face) (ha : 2 ≤ dim a) (hb : 2 ≤ dim b) :
    ¬ witness.precedes a b := by
  have h : ∀ a b : Face, 2 ≤ dim a → 2 ≤ dim b →
      witness.reaches (dst a) (src b) = false := by decide
  change ¬ witness.reaches (dst a) (src b) = true
  rw [h a b ha hb]
  decide

lemma upper_sum (l : List Face) (hp : l.Pairwise witness.precedes)
    (hl : ∀ a ∈ l, dim a ≤ 2) : (l.map fun a => (dim a : ℤ) - 1).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    have ha := hl a (by simp)
    have htail : ∀ b ∈ l, dim b ≤ 2 := fun b hb => hl b (by simp [hb])
    simp only [List.map_cons, List.sum_cons]
    by_cases h : 2 ≤ dim a
    · have ht := nonpos l (fun b hb => by
        have hh := hp1 b hb
        by_contra! hn
        exact two_faces a b h (by omega) hh)
      omega
    · have ht := ih hp2 htail
      omega

lemma negative_sum (l : List Face) (hl : ∀ a ∈ l, dim a = 0) :
    (l.map fun a => (dim a : ℤ) - 1).sum = -(l.length : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, hl a (by simp), ih (fun b hb => hl b (by simp [hb]))]
    simp

/- Two facets never occur in the same admissible input list of the full polytope. -/
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
lemma short : witness.Short := by
  intro xs c h hx
  obtain ⟨hxs, hc, hp⟩ := h
  change 0 < (dim c : ℤ) - 1 - (xs.map fun a => (dim a : ℤ) - 1).sum
  have hproper : ∀ a b : Face, vertices a ⊆ vertices b → a ≠ b → dim a < dim b := by decide
  have hdim : ∀ c : Face, dim c ≤ 3 := by decide
  have hboth : ∀ a b : Face, vertices a ⊆ vertices b →
      (witness.reaches (dst a) (src b) = true ∨ witness.reaches (dst b) (src a) = true) →
      dim a = 0 := by decide
  by_cases hmem : c ∈ xs
  · obtain ⟨l, r, rfl⟩ := List.append_of_mem hmem
    obtain ⟨_, hr, hl⟩ := List.pairwise_append.mp hp
    have left := negative_sum l (fun a ha => hboth a c (hc a (by simp [ha]))
      (.inl (hl a ha c (by simp))))
    have right := negative_sum r (fun a ha => hboth a c (hc a (by simp [ha]))
      (.inr ((List.pairwise_cons.mp hr).1 a ha)))
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, left, right]
    have hn : 0 < l.length + r.length := by
      cases l <;> cases r <;> simp_all
    omega
  · have hm : ∀ a ∈ xs, dim a < dim c := fun a ha =>
      hproper a c (hc a ha) (fun he => hmem (he ▸ ha))
    have htop := hdim c
    by_cases hthree : dim c = 3
    · have hh := upper_sum xs hp (fun a ha => by have := hm a ha; omega)
      omega
    · by_cases htwo : dim c = 2
      · have hh := nonpos xs (fun a ha => by have := hm a ha; omega)
        omega
      · have hh := negative_sum xs (fun a ha => by have := hm a ha; omega)
        have hp : 0 < xs.length := List.length_pos_iff.mpr hxs
        cases xs with
        | nil => exact (hxs rfl).elim
        | cons a as =>
          have := hm a (by simp)
          omega

def faceWeight (f : Face) : ℤ := (dim f : ℤ) - 1

lemma sum_of_pointwise_le {α : Type} (l : List α) (f g : α → ℤ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma sum_flatMap {α β : Type} (l : List α) (a : α → List β) (f : β → ℤ) :
    ((l.flatMap a).map f).sum = (l.map fun x => ((a x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma grade_bound : ∀ (t : BarTree Face), t.Valid witness = true →
    (t.grade : ℤ) + (t.inputs.map faceWeight).sum ≤ faceWeight t.output
  | .leaf _, _ => by simp [BarTree.grade, BarTree.inputs, BarTree.output]
  | .node c ts, ht => by
    have ok := ht
    rw [BarTree.Valid, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
    obtain ⟨⟨op, nonunit⟩, allValid⟩ := ok
    have hh : ∀ s ∈ ts, s.Valid witness = true := by
      intro s hs
      exact List.all_eq_true.mp allValid ⟨s, hs⟩ (List.mem_attach _ _)
    have localBound := short _ _ op nonunit
    have childBound := sum_of_pointwise_le ts
      (fun s => (s.grade : ℤ) + (s.inputs.map faceWeight).sum)
      (fun s => faceWeight s.output)
      (fun s hs => grade_bound s (hh s hs))
    rw [BarTree.inputs, BarTree.grade, BarTree.output, List.attach_map_val]
    have hflat : ts.flatMap BarTree.inputs = ts.attach.flatMap (fun a => a.val.inputs) := by
      calc
        _ = (ts.attach.map Subtype.val).flatMap BarTree.inputs := by simp
        _ = _ := List.flatMap_map Subtype.val BarTree.inputs ts.attach
    rw [← hflat, sum_flatMap]
    rw [List.sum_map_add] at childBound
    simp only [DirectedPolytope.excess, List.map_map, Function.comp_def] at localBound
    push_cast
    simp only [List.map_map]
    change 1 + (ts.map fun s => (s.grade : ℤ)).sum +
      (ts.map fun s => (s.inputs.map faceWeight).sum).sum ≤ faceWeight c
    change 0 < faceWeight c - (ts.map fun a => faceWeight a.output).sum at localBound
    omega
termination_by t => sizeOf t
decreasing_by
  have hh := List.sizeOf_lt_of_mem hs
  simp_wf
  omega

lemma noBoundaries (y : Chain (BarTree Face)) (hy : SupportedIn witness [2, 11] 26 4 y) :
    y = 0 := by
  classical
  ext t
  by_contra hne
  have hm : t ∈ y.support := Finsupp.mem_support_iff.mpr (by simpa using hne)
  obtain ⟨hv, hi, ho, hg⟩ := hy t hm
  have hh := grade_bound t hv
  rw [hi, ho, hg] at hh
  norm_num [faceWeight, dim] at hh

abbrev T := BarTree Face

def u (c : Face) (x : T) : T := .node c [x]
def b (c : Face) (x y : T) : T := .node c [x, y]
def v : T := .leaf 2
def e : T := .leaf 11

/-! Each of the following lists gives a cycle by taking its sum over the field
with two elements. Contracting the internal edges produces every resulting
tree twice. Their supports are disjoint. -/
def cycle1 : List T :=
  [b 26 (u 7 v) (u 19 e), b 26 (u 20 (u 7 v)) e, b 26 (u 20 (u 12 v)) e,
   b 26 (u 23 (u 12 v)) e, b 26 (u 23 (u 13 v)) e, b 26 (u 13 v) (u 19 e)]

def cycle2 : List T :=
  [u 26 (b 22 v (u 22 e)), u 26 (b 22 (u 14 v) e), b 26 (u 13 v) (u 22 e),
   b 26 (u 24 (u 13 v)) e, b 26 (u 24 (u 14 v)) e]

noncomputable def vector (ts : List T) : Chain T :=
  (ts.map fun t => Finsupp.single t (1 : Coeff)).sum

lemma vector_not_mem (ts : List T) (t : T) (ht : t ∉ ts) : vector ts t = 0 := by
  classical
  induction ts with
  | nil => simp [vector]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at ht
    obtain ⟨hx, hxs⟩ := ht
    change (Finsupp.single x (1 : Coeff) + vector xs) t = 0
    simp [hx, ih hxs]

lemma vector_supported (ts : List T)
    (h : ∀ t ∈ ts, t.Valid witness = true ∧ t.inputs = [2, 11] ∧ t.output = 26 ∧ t.grade = 3) :
    SupportedIn witness [2, 11] 26 3 (vector ts) := by
  classical
  intro t ht
  have hn := Finsupp.mem_support_iff.mp ht
  by_cases hm : t ∈ ts
  · exact h t hm
  · exact (hn (vector_not_mem ts t hm)).elim

set_option maxHeartbeats 0 in
lemma supp1 : SupportedIn witness [2, 11] 26 3 (vector cycle1) := by
  apply vector_supported
  intro t ht
  simp only [cycle1, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h | h | h | h | h <;> subst t <;>
    simp only [b, u, v, e, BarTree.Valid, BarTree.inputs, BarTree.output, BarTree.grade,
      List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.nil_append, List.cons_append, List.append_nil, List.all_cons,
      List.all_nil] <;> decide

set_option maxHeartbeats 0 in
lemma supp2 : SupportedIn witness [2, 11] 26 3 (vector cycle2) := by
  apply vector_supported
  intro t ht
  simp only [cycle2, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h | h | h | h <;> subst t <;>
    simp only [b, u, v, e, BarTree.Valid, BarTree.inputs, BarTree.output, BarTree.grade,
      List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.nil_append, List.cons_append, List.append_nil, List.all_cons,
      List.all_nil] <;> decide

lemma boundary_single (t : T) :
    boundary Face (Finsupp.single t (1 : Coeff)) = vector t.contract := by
  classical
  simp [boundary, vector]

set_option maxHeartbeats 0 in
lemma cycle1_closed : boundary Face (vector cycle1) = 0 := by
  unfold cycle1 vector
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_add, boundary_single]
  simp only [b, u, v, e, BarTree.contract, BarTree.isNode, BarTree.children, replaceOne, List.attach_cons,
    List.attach_nil, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil,
    Bool.false_eq_true, if_true, if_false, id_eq]
  unfold vector
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  abel_nf
  have twoZero : (2 : Coeff) = 0 := by decide
  simp [twoZero]

set_option maxHeartbeats 0 in
lemma cycle2_closed : boundary Face (vector cycle2) = 0 := by
  unfold cycle2 vector
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_add, boundary_single]
  simp only [b, u, v, e, BarTree.contract, BarTree.isNode, BarTree.children, replaceOne, List.attach_cons,
    List.attach_nil, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil,
    Bool.false_eq_true, if_true, if_false, id_eq]
  unfold vector
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  abel_nf
  have twoZero : (2 : Coeff) = 0 := by decide
  simp [twoZero]

lemma node_ne_leaf (a c : Face) (xs : List T) : BarTree.node a xs ≠ BarTree.leaf c := by
  intro h
  cases h

lemma leaf_ne_node (a c : Face) (xs : List T) : BarTree.leaf a ≠ BarTree.node c xs :=
  Ne.symm (node_ne_leaf c a xs)

set_option maxHeartbeats 0 in
lemma cycles_distinct : vector cycle1 ≠ vector cycle2 := by
  classical
  intro h
  have h' := DFunLike.congr_fun h (b 26 (u 7 v) (u 19 e))
  norm_num [cycle1, cycle2, vector, b, u, v, e, Finsupp.single_apply, node_ne_leaf, leaf_ne_node, Fin.ext_iff] at h'

set_option maxHeartbeats 0 in
lemma cycle1_nonzero : vector cycle1 ≠ 0 := by
  classical
  intro h
  have h' := DFunLike.congr_fun h (b 26 (u 7 v) (u 19 e))
  norm_num [cycle1, vector, b, u, v, e, Finsupp.single_apply, node_ne_leaf, leaf_ne_node, Fin.ext_iff] at h'

set_option maxHeartbeats 0 in
lemma cycle2_nonzero : vector cycle2 ≠ 0 := by
  classical
  intro h
  have h' := DFunLike.congr_fun h (u 26 (b 22 v (u 22 e)))
  norm_num [cycle2, vector, b, u, v, e, Finsupp.single_apply, node_ne_leaf, leaf_ne_node, Fin.ext_iff] at h'

lemma fails : ¬ witness.KoszulSelfDual := by
  rintro ⟨w, z, _, _, span, _, _⟩
  obtain ⟨y₁, a₁, hy₁, _, hz₁⟩ := span _ _ _ _ supp1 cycle1_closed
  obtain ⟨y₂, a₂, hy₂, _, hz₂⟩ := span _ _ _ _ supp2 cycle2_closed
  simp only [noBoundaries _ hy₁, map_zero, zero_add] at hz₁
  simp only [noBoundaries _ hy₂, map_zero, zero_add] at hz₂
  have h₁ : a₁ ≠ 0 := by
    intro h
    exact cycle1_nonzero (by simpa [h] using hz₁)
  have h₂ : a₂ ≠ 0 := by
    intro h
    exact cycle2_nonzero (by simpa [h] using hz₂)
  have hone : ∀ a : Coeff, a ≠ 0 → a = 1 := by decide
  rw [hone a₁ h₁, one_smul] at hz₁
  rw [hone a₂ h₂, one_smul] at hz₂
  exact cycles_distinct (hz₁.trans hz₂.symm)

end OperadCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_13743.main) := by
  intro h
  exact OperadCounterexample.fails
    (h _ _ OperadCounterexample.witness OperadCounterexample.geometric
      OperadCounterexample.directed OperadCounterexample.short)
