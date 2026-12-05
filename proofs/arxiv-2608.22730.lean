import OMAStatements.S_arxiv_2608_22730
import Mathlib

lemma OMA.rank_one_mem {d : ℕ} (T : Affine.Simplex ℝ (Fin d → ℝ) d) (w : Fin d → ℝ) :
    Matrix.vecMulVec w w ∈ Submodule.span ℝ (OMA.S_arxiv_2608_22730.edgeTensors T) := by
  classical
  have hli : LinearIndependent ℝ
      (fun i : {x : Fin (d + 1) // x ≠ 0} => (T.points i -ᵥ T.points 0 : Fin d → ℝ)) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).1 T.independent
  have hcard : Fintype.card {x : Fin (d + 1) // x ≠ 0} = Module.finrank ℝ (Fin d → ℝ) := by
    simp
  have htop := hli.span_eq_top_of_card_eq_finrank' hcard
  have hedge : ∀ i j : Fin (d + 1),
      Matrix.vecMulVec (T.points i - T.points j) (T.points i - T.points j) ∈
        Submodule.span ℝ (OMA.S_arxiv_2608_22730.edgeTensors T) := by
    intro i j
    by_cases h : i = j
    · subst h
      have : Matrix.vecMulVec (T.points i - T.points i) (T.points i - T.points i)
          = (0 : Matrix (Fin d) (Fin d) ℝ) := by
        ext a b
        simp
      rw [this]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨i, j, h, rfl⟩
  have key : ∀ u v : Fin d → ℝ,
      u ∈ Submodule.span ℝ (Set.range
        (fun i : {x : Fin (d + 1) // x ≠ 0} => (T.points i -ᵥ T.points 0 : Fin d → ℝ))) →
      v ∈ Submodule.span ℝ (Set.range
        (fun i : {x : Fin (d + 1) // x ≠ 0} => (T.points i -ᵥ T.points 0 : Fin d → ℝ))) →
      Matrix.vecMulVec u v + Matrix.vecMulVec v u ∈
        Submodule.span ℝ (OMA.S_arxiv_2608_22730.edgeTensors T) := by
    intro u v hu hv
    refine Submodule.span_induction₂
      (p := fun u v _ _ => Matrix.vecMulVec u v + Matrix.vecMulVec v u ∈
        Submodule.span ℝ (OMA.S_arxiv_2608_22730.edgeTensors T))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
    · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      have e : Matrix.vecMulVec (T.points i -ᵥ T.points 0 : Fin d → ℝ) (T.points j -ᵥ T.points 0)
          + Matrix.vecMulVec (T.points j -ᵥ T.points 0 : Fin d → ℝ) (T.points i -ᵥ T.points 0)
          = Matrix.vecMulVec (T.points i - T.points 0) (T.points i - T.points 0)
          + Matrix.vecMulVec (T.points j - T.points 0) (T.points j - T.points 0)
          - Matrix.vecMulVec (T.points i - T.points j) (T.points i - T.points j) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, vsub_eq_sub,
          Pi.sub_apply]
        ring
      rw [e]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (hedge _ _) (hedge _ _)) (hedge _ _)
    · intro y _
      have : Matrix.vecMulVec (0 : Fin d → ℝ) y + Matrix.vecMulVec y 0 = 0 := by
        ext a b
        simp
      rw [this]
      exact Submodule.zero_mem _
    · intro y _
      have : Matrix.vecMulVec y (0 : Fin d → ℝ) + Matrix.vecMulVec 0 y = 0 := by
        ext a b
        simp
      rw [this]
      exact Submodule.zero_mem _
    · intro x y z _ _ _ h1 h2
      have : Matrix.vecMulVec (x + y) z + Matrix.vecMulVec z (x + y)
          = (Matrix.vecMulVec x z + Matrix.vecMulVec z x)
            + (Matrix.vecMulVec y z + Matrix.vecMulVec z y) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply]
        ring
      rw [this]
      exact Submodule.add_mem _ h1 h2
    · intro x y z _ _ _ h1 h2
      have : Matrix.vecMulVec x (y + z) + Matrix.vecMulVec (y + z) x
          = (Matrix.vecMulVec x y + Matrix.vecMulVec y x)
            + (Matrix.vecMulVec x z + Matrix.vecMulVec z x) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply]
        ring
      rw [this]
      exact Submodule.add_mem _ h1 h2
    · intro r x y _ _ h1
      have : Matrix.vecMulVec (r • x) y + Matrix.vecMulVec y (r • x)
          = r • (Matrix.vecMulVec x y + Matrix.vecMulVec y x) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      rw [this]
      exact Submodule.smul_mem _ _ h1
    · intro r x y _ _ h1
      have : Matrix.vecMulVec x (r • y) + Matrix.vecMulVec (r • y) x
          = r • (Matrix.vecMulVec x y + Matrix.vecMulVec y x) := by
        ext a b
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      rw [this]
      exact Submodule.smul_mem _ _ h1
  have hw : w ∈ Submodule.span ℝ (Set.range
      (fun i : {x : Fin (d + 1) // x ≠ 0} => (T.points i -ᵥ T.points 0 : Fin d → ℝ))) := by
    rw [htop]
    exact Submodule.mem_top
  have h2 := key w w hw hw
  have : Matrix.vecMulVec w w
      = (1 / 2 : ℝ) • (Matrix.vecMulVec w w + Matrix.vecMulVec w w) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  rw [this]
  exact Submodule.smul_mem _ _ h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22730.main := by
  intro d hd T A
  constructor
  · intro hA
    refine Submodule.span_induction
      (p := fun x _ => x.IsSymm) ?_ ?_ ?_ ?_ hA
    · rintro x ⟨i, j, _, rfl⟩
      apply Matrix.IsSymm.ext
      intro a b
      simp only [Matrix.vecMulVec_apply]
      ring
    · exact Matrix.isSymm_zero
    · intro x y _ _ hx hy
      exact hx.add hy
    · intro a x _ hx
      exact hx.smul a
  · intro hA
    rcases hd with rfl | rfl
    · have h10 : A 1 0 = A 0 1 := hA.apply 0 1
      have e : A = (A 0 0 - A 0 1) • Matrix.vecMulVec ![1, 0] ![1, 0]
          + (A 1 1 - A 0 1) • Matrix.vecMulVec ![0, 1] ![0, 1]
          + (A 0 1) • Matrix.vecMulVec ![1, 1] ![1, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [h10]
      rw [e]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (OMA.rank_one_mem T _))
        (Submodule.smul_mem _ _ (OMA.rank_one_mem T _)))
        (Submodule.smul_mem _ _ (OMA.rank_one_mem T _))
    · have h10 : A 1 0 = A 0 1 := hA.apply 0 1
      have h20 : A 2 0 = A 0 2 := hA.apply 0 2
      have h21 : A 2 1 = A 1 2 := hA.apply 1 2
      have e : A = (A 0 0 - A 0 1 - A 0 2) • Matrix.vecMulVec ![1, 0, 0] ![1, 0, 0]
          + (A 1 1 - A 0 1 - A 1 2) • Matrix.vecMulVec ![0, 1, 0] ![0, 1, 0]
          + (A 2 2 - A 0 2 - A 1 2) • Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1]
          + (A 0 1) • Matrix.vecMulVec ![1, 1, 0] ![1, 1, 0]
          + (A 0 2) • Matrix.vecMulVec ![1, 0, 1] ![1, 0, 1]
          + (A 1 2) • Matrix.vecMulVec ![0, 1, 1] ![0, 1, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [h10, h20, h21] <;> ring
      rw [e]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _
        (Submodule.smul_mem _ _ (OMA.rank_one_mem T _))
        (Submodule.smul_mem _ _ (OMA.rank_one_mem T _)))
        (Submodule.smul_mem _ _ (OMA.rank_one_mem T _)))
        (Submodule.smul_mem _ _ (OMA.rank_one_mem T _)))
        (Submodule.smul_mem _ _ (OMA.rank_one_mem T _)))
        (Submodule.smul_mem _ _ (OMA.rank_one_mem T _))
