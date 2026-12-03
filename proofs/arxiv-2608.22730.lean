import OMAStatements.S_arxiv_2608_22730

namespace OMA.X_arxiv_2608_22730

open Matrix OMA.S_arxiv_2608_22730

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def symOuter {d : ℕ} : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] Mat d :=
  vecMulVecBilin ℝ ℝ + (vecMulVecBilin ℝ ℝ).flip

lemma symOuter_apply {d : ℕ} (x y : Vec d) :
    symOuter x y = vecMulVec x y + vecMulVec y x := rfl

lemma symOuter_sub {d : ℕ} (x y : Vec d) :
    symOuter x y = vecMulVec x x + vecMulVec y y - vecMulVec (x - y) (x - y) := by
  ext i j
  simp only [symOuter_apply, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, Pi.sub_apply]
  ring

lemma vecMulVec_single {d : ℕ} (i j : Fin d) :
    vecMulVec (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = Matrix.single i j (1 : ℝ) := by
  ext x y
  by_cases h₁ : i = x <;> by_cases h₂ : j = y <;>
    simp [vecMulVec_apply, h₁, h₂, Ne.symm]

lemma symOuter_single {d : ℕ} (i j : Fin d) :
    symOuter (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) =
      Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ) := by
  rw [symOuter_apply, vecMulVec_single, vecMulVec_single]

lemma symmetric_mem {d : ℕ} {A : Mat d} {K : Submodule ℝ (Mat d)}
    (hs : A.IsSymm) (h : ∀ x y, symOuter x y ∈ K) : A ∈ K := by
  let C : Mat d := (1 / 2 : ℝ) • A
  have hC : C.IsSymm := hs.smul _
  have hrev : (∑ i, ∑ j, Matrix.single j i (C i j)) = C := by
    rw [Finset.sum_comm]
    simp_rw [hC.apply]
    exact Matrix.sum_sum_single C
  let B := ∑ i : Fin d, ∑ j : Fin d, C i j • symOuter (Pi.single i 1) (Pi.single j 1)
  have hB : B ∈ K := Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    K.smul_mem (C i j) (h _ _)
  have hEq : B = C + C := by
    dsimp [B]
    simp_rw [symOuter_single, smul_add, Matrix.smul_single, smul_eq_mul, mul_one, Finset.sum_add_distrib]
    rw [Matrix.sum_sum_single C, hrev]
    rfl
  rw [hEq] at hB
  have : C + C = A := by
    ext i j
    simp [C, Matrix.smul_apply, smul_eq_mul]
    ring
  rwa [this] at hB

lemma basis_edges_span {d : ℕ} (T : Affine.Simplex ℝ (Vec d) d) :
    Submodule.span ℝ (Set.range fun i : Fin d => T.points i.succ - T.points 0) = ⊤ := by
  let j : Fin d → {x : Fin (d + 1) // x ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
  have hj : Function.Injective j := fun _ _ h => Fin.succ_inj.mp (congrArg Subtype.val h)
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
  have hl := h.comp j hj
  change LinearIndependent ℝ (fun i : Fin d => T.points i.succ - T.points 0) at hl
  exact hl.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_fintype_fun_eq_card])

lemma edge_span_contains_symOuter {d : ℕ} (T : Affine.Simplex ℝ (Vec d) d) (x y : Vec d) :
    symOuter x y ∈ Submodule.span ℝ (edgeTensors T) := by
  let K := Submodule.span ℝ (edgeTensors T)
  let e := fun i : Fin d => T.points i.succ - T.points 0
  have hspan (v : Vec d) : v ∈ Submodule.span ℝ (Set.range e) := by
    rw [basis_edges_span T]
    exact Submodule.mem_top
  have hdiag (i : Fin d) : vecMulVec (e i) (e i) ∈ K :=
    Submodule.subset_span ⟨i.succ, 0, Fin.succ_ne_zero i, rfl⟩
  have hp (i j : Fin d) : symOuter (e i) (e j) ∈ K := by
    by_cases hij : i = j
    · subst j
      rw [symOuter_apply]
      exact K.add_mem (hdiag i) (hdiag i)
    · have hdiff : e i - e j = T.points i.succ - T.points j.succ := by
        dsimp [e]
        abel
      have hsub : vecMulVec (e i - e j) (e i - e j) ∈ K := by
        rw [hdiff]
        exact Submodule.subset_span ⟨i.succ, j.succ, fun h => hij (Fin.succ_inj.mp h), rfl⟩
      rw [symOuter_sub]
      exact K.sub_mem (K.add_mem (hdiag i) (hdiag j)) hsub
  have hRight (i : Fin d) (v : Vec d) : symOuter (e i) v ∈ K := by
    have hle : Submodule.span ℝ (Set.range e) ≤ K.comap (symOuter (e i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hp i j
    exact hle (hspan v)
  have hle : Submodule.span ℝ (Set.range e) ≤ K.comap (symOuter.flip y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hRight i y
  exact hle (hspan x)

end OMA.X_arxiv_2608_22730

open OMA.S_arxiv_2608_22730 OMA.X_arxiv_2608_22730

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22730.main := by
  intro d _ T A
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem B h =>
      obtain ⟨i, j, _, rfl⟩ := h
      exact Matrix.transpose_vecMulVec _ _
    | zero => exact Matrix.isSymm_zero
    | add B C _ _ hB hC => exact hB.add hC
    | smul r B _ hB => exact hB.smul r
  · intro h
    exact symmetric_mem h (edge_span_contains_symOuter T)
