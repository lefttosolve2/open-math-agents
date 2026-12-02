import OMAStatements.S_arxiv_2611_19322
import Mathlib

/-!
Proof of arxiv-2611.19322 (Lemma 4.1 and Theorem 4.2). For `Z ∈ Ω_E` every entry of `Y - Z`
is at least as large in absolute value as the corresponding entry of `Y - proj Y E` (which
vanishes on the diagonal and on `E`, and equals `Y` elsewhere), so `proj Y E` is a nearest point;
by symmetry the squared distance is `2 ∑_{i<j, {i,j} ∉ E} Y_ij² = W(Y) - wt(Y, E)`. The distance to
`S_d` is therefore attained at an edge set of maximal weight in the finite family `B p d`.
-/

namespace OMA.P_arxiv_2611_19322

open OMA.S_arxiv_2611_19322

variable {p : ℕ}

def F (A : Matrix (Fin p) (Fin p) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem frob_eq (A : Matrix (Fin p) (Fin p) ℝ) : frob A = Real.sqrt (F A) := rfl

theorem F_nonneg (A : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ F A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem proj_mem (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm) (E : Finset (Sym2 (Fin p))) :
    proj Y E ∈ Omega E := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [proj, Matrix.transpose_apply, Matrix.of_apply, Sym2.eq_swap (a := j), eq_comm (a := j)]
    have := congrFun (congrFun hY i) j
    simp only [Matrix.transpose_apply] at this
    rw [this]
  · intro i j hij hE
    simp [proj, hij, hE]

theorem F_le (Y : Matrix (Fin p) (Fin p) ℝ) (E : Finset (Sym2 (Fin p))) (Z) (hZ : Z ∈ Omega E) :
    F (Y - proj Y E) ≤ F (Y - Z) := by
  apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
  simp only [Matrix.sub_apply, proj, Matrix.of_apply]
  split_ifs with h
  · simpa using sq_nonneg (Y i j - Z i j)
  · push Not at h
    rw [hZ.2 i j h.1 h.2]

theorem F_proj (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm) (E : Finset (Sym2 (Fin p))) :
    F (Y - proj Y E) = 2 * ∑ i, ∑ j, if i < j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0 := by
  have hs : ∀ i j, Y j i = Y i j := fun i j => by
    have := congrFun (congrFun hY i) j
    simpa only [Matrix.transpose_apply] using this
  have e : ∀ i j, (Y - proj Y E) i j ^ 2 =
      (if i < j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0) + (if j < i ∧ s(j, i) ∉ E then Y j i ^ 2 else 0) := by
    intro i j
    simp only [Matrix.sub_apply, proj, Matrix.of_apply, Sym2.eq_swap (a := j)]
    rcases lt_trichotomy i j with h | h | h
    · by_cases hE : s(i, j) ∈ E
      · simp [hE, h, h.ne, not_lt.2 h.le]
      · simp [hE, h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · by_cases hE : s(i, j) ∈ E
      · simp [hE, h, h.ne', not_lt.2 h.le, hs]
      · simp [hE, h, h.ne', not_lt.2 h.le, hs]
  unfold F
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i ∧ s(j, i) ∉ E then Y j i ^ 2 else 0)]
  ring

theorem dF_Omega (Y : Matrix (Fin p) (Fin p) ℝ) (hY : Y.IsSymm) (E : Finset (Sym2 (Fin p))) :
    dF Y (Omega E) = frob (Y - proj Y E) := by
  unfold dF
  apply IsLeast.csInf_eq
  refine ⟨⟨proj Y E, proj_mem Y hY E, rfl⟩, ?_⟩
  rintro _ ⟨Z, hZ, rfl⟩
  show frob (Y - proj Y E) ≤ frob (Y - Z)
  rw [frob_eq, frob_eq]
  exact Real.sqrt_le_sqrt (F_le Y E Z hZ)

theorem W_split (Y : Matrix (Fin p) (Fin p) ℝ) (E : Finset (Sym2 (Fin p))) :
    W Y = wt Y E + 2 * ∑ i, ∑ j, if i < j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0 := by
  unfold W wt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : s(i, j) ∈ E <;> simp [h1, h2]

end OMA.P_arxiv_2611_19322

open OMA.S_arxiv_2611_19322 OMA.P_arxiv_2611_19322 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19322.main := by
  intro p d Y hY
  have part1 : ∀ E : Finset (Sym2 (Fin p)),
      proj Y E ∈ Omega E ∧ frob (Y - proj Y E) = dF Y (Omega E) ∧
      dF Y (Omega E) ^ 2 = 2 * ∑ i, ∑ j, if i < j ∧ s(i, j) ∉ E then Y i j ^ 2 else 0 := by
    intro E
    refine ⟨proj_mem Y hY E, (dF_Omega Y hY E).symm, ?_⟩
    rw [dF_Omega Y hY E, frob_eq, Real.sq_sqrt (F_nonneg _), F_proj Y hY E]
  refine ⟨part1, ?_⟩
  have hfin : (B p d).Finite := Set.toFinite _
  have hne : (B p d).Nonempty := ⟨∅, by simp [B]⟩
  obtain ⟨E0, hE0, hmax⟩ := Set.exists_max_image (B p d) (wt Y) hfin hne
  have key : ∀ E, dF Y (Omega E) ^ 2 = W Y - wt Y E := by
    intro E; rw [(part1 E).2.2, W_split Y E]; ring
  have hd : dF Y (Sd p d) = dF Y (Omega E0) := by
    unfold dF
    apply IsLeast.csInf_eq
    refine ⟨⟨proj Y E0, Set.mem_biUnion hE0 (proj_mem Y hY E0), ?_⟩, ?_⟩
    · exact (dF_Omega Y hY E0).symm
    · rintro _ ⟨Z, hZ, rfl⟩
      show dF Y (Omega E0) ≤ frob (Y - Z)
      obtain ⟨E, hE, hZE⟩ := Set.mem_iUnion₂.1 hZ
      have h1 : dF Y (Omega E) ≤ frob (Y - Z) := by
        rw [dF_Omega Y hY E, frob_eq, frob_eq]
        exact Real.sqrt_le_sqrt (F_le Y E Z hZE)
      have h2 : dF Y (Omega E0) ≤ dF Y (Omega E) := by
        have a := key E; have b := key E0
        have nn : ∀ E, 0 ≤ dF Y (Omega E) := fun E => by
          rw [dF_Omega Y hY E, frob_eq]; exact Real.sqrt_nonneg _
        have := hmax E hE
        nlinarith [nn E, nn E0]
      linarith
  refine ⟨⟨E0, hE0, ?_⟩, ?_⟩
  · rw [hd, key]; ring
  · rintro _ ⟨E, hE, rfl⟩
    rw [hd, key]
    linarith [hmax E hE]
