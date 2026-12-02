import OMAStatements.S_mo_487408

-- Disproof of pending statement mo-487408 (pull request 119169), verified faithful against
-- MathOverflow 487408: for d = 2, Omega = Set.univ, n = 3, f(x, y) = max(0, x, y) lies at
-- uniform distance at least 1/12 from absAffineSums, certified by a 7-point linear functional.

open OMA.S_mo_487408

namespace Mo487408Disproof

abbrev U2 : Set (Fin 2 → ℝ) := Set.univ

noncomputable def p0 : U2 := ⟨![0, 0], trivial⟩
noncomputable def p1 : U2 := ⟨![1, 1], trivial⟩
noncomputable def p2 : U2 := ⟨![-1, 0], trivial⟩
noncomputable def p3 : U2 := ⟨![0, -1], trivial⟩
noncomputable def q1 : U2 := ⟨![-(1 / 2 : ℝ), -(1 / 2 : ℝ)], trivial⟩
noncomputable def q2 : U2 := ⟨![(1 / 2 : ℝ), 0], trivial⟩
noncomputable def q3 : U2 := ⟨![0, (1 / 2 : ℝ)], trivial⟩

noncomputable def lam (h : U2 → ℝ) : ℝ :=
  3 * h p0 + h p1 + h p2 + h p3 - 2 * h q1 - 2 * h q2 - 2 * h q3

lemma seven_point_abs {c x y z : ℝ} (hxyz : x + y + z = 0) :
    2 * |c + x| + 2 * |c + y| + 2 * |c + z| ≤
      3 * |c| + |c - 2 * x| + |c - 2 * y| + |c - 2 * z| := by
  have hc1 := le_abs_self c
  have hc2 := neg_le_abs c
  have hx1 := le_abs_self (c - 2 * x)
  have hx2 := neg_le_abs (c - 2 * x)
  have hy1 := le_abs_self (c - 2 * y)
  have hy2 := neg_le_abs (c - 2 * y)
  have hz1 := le_abs_self (c - 2 * z)
  have hz2 := neg_le_abs (c - 2 * z)
  rcases le_or_gt 0 (c + x) with h1 | h1 <;>
    rcases le_or_gt 0 (c + y) with h2 | h2 <;>
    rcases le_or_gt 0 (c + z) with h3 | h3
  · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]; linarith
  · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_neg h3]; linarith
  · rw [abs_of_nonneg h1, abs_of_neg h2, abs_of_nonneg h3]; linarith
  · rw [abs_of_nonneg h1, abs_of_neg h2, abs_of_neg h3]; linarith
  · rw [abs_of_neg h1, abs_of_nonneg h2, abs_of_nonneg h3]; linarith
  · rw [abs_of_neg h1, abs_of_nonneg h2, abs_of_neg h3]; linarith
  · rw [abs_of_neg h1, abs_of_neg h2, abs_of_nonneg h3]; linarith
  · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg h3]; linarith

lemma lam_affine {h : U2 → ℝ} (hh : h ∈ affine U2) : lam h = 0 := by
  rcases hh with ⟨u, b, hu⟩
  simp only [lam, hu, p0, p1, p2, p3, q1, q2, q3, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

lemma lam_abs_affine {h : U2 → ℝ} (hh : h ∈ affine U2) : 0 ≤ lam (fun p => |h p|) := by
  rcases hh with ⟨u, b, hu⟩
  simp only [lam, hu, p0, p1, p2, p3, q1, q2, q3, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  set x : ℝ := u 0 / 2
  set y : ℝ := u 1 / 2
  set z : ℝ := -(u 0 + u 1) / 2
  have hxyz : x + y + z = 0 := by simp only [x, y, z]; ring
  have hineq := seven_point_abs (c := b) hxyz
  have e0 : u 0 * 0 + u 1 * 0 + b = b := by ring
  have e1 : u 0 * 1 + u 1 * 1 + b = b - 2 * z := by simp only [z]; ring
  have e2 : u 0 * -1 + u 1 * 0 + b = b - 2 * x := by simp only [x]; ring
  have e3 : u 0 * 0 + u 1 * -1 + b = b - 2 * y := by simp only [y]; ring
  have e4 : u 0 * -(1 / 2) + u 1 * -(1 / 2) + b = b + z := by simp only [z]; ring
  have e5 : u 0 * (1 / 2) + u 1 * 0 + b = b + x := by simp only [x]; ring
  have e6 : u 0 * 0 + u 1 * (1 / 2) + b = b + y := by simp only [y]; ring
  rw [e0, e1, e2, e3, e4, e5, e6]
  linarith

lemma lam_absAffineSums {g : U2 → ℝ} (hg : g ∈ absAffineSums U2) : 0 ≤ lam g := by
  rcases hg with ⟨m, _, L, hL, hdiff⟩
  have h0 : lam (fun x => g x - ∑ k : Fin m, |L k x|) = 0 := lam_affine hdiff
  have hsum : lam g = lam (fun x => g x - ∑ k : Fin m, |L k x|) + ∑ k : Fin m, lam (fun x => |L k x|) := by
    simp only [lam, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsum, h0, zero_add]
  exact Finset.sum_nonneg fun k _ => lam_abs_affine (hL k)

noncomputable def fTarget (x : U2) : ℝ :=
  max (0 : ℝ) (max (x.1 0) (x.1 1))

lemma fTarget_mem : fTarget ∈ maxAffine U2 3 (by norm_num) := by
  let L : Fin 3 → U2 → ℝ := fun k x =>
    match k with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => x.1 0
    | ⟨2, _⟩ => x.1 1
  refine ⟨L, ?_, ?_⟩
  · intro k
    fin_cases k
    · refine ⟨![0, 0], 0, fun x => ?_⟩
      simp [L, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1, 0], 0, fun x => ?_⟩
      simp [L, dotProduct, Fin.sum_univ_two]
    · refine ⟨![0, 1], 0, fun x => ?_⟩
      simp [L, dotProduct, Fin.sum_univ_two]
  · intro x
    have hsup : Finset.univ.sup' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩ (fun k : Fin 3 => L k x) =
        max (0 : ℝ) (max (x.1 0) (x.1 1)) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun k _ => ?_
        fin_cases k
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
      · refine max_le ?_ (max_le ?_ ?_)
        · exact Finset.le_sup' (fun k : Fin 3 => L k x) (Finset.mem_univ (0 : Fin 3))
        · exact Finset.le_sup' (fun k : Fin 3 => L k x) (Finset.mem_univ (1 : Fin 3))
        · exact Finset.le_sup' (fun k : Fin 3 => L k x) (Finset.mem_univ (2 : Fin 3))
    exact hsup.symm

lemma lam_fTarget : lam fTarget = -1 := by
  simp only [lam, fTarget, p0, p1, p2, p3, q1, q2, q3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  norm_num

end Mo487408Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487408.main) := by
  intro hall
  have hmem : Mo487408Disproof.fTarget ∈ uniformClosure (absAffineSums Mo487408Disproof.U2) :=
    hall 2 Mo487408Disproof.U2 isClosed_univ 3 (by norm_num) Mo487408Disproof.fTarget_mem
  obtain ⟨g, hg_mem, hg_close⟩ := hmem (1 / 12 : ℝ) (by norm_num)
  have hlg : 0 ≤ Mo487408Disproof.lam g := Mo487408Disproof.lam_absAffineSums hg_mem
  have hlf : Mo487408Disproof.lam Mo487408Disproof.fTarget = -1 := Mo487408Disproof.lam_fTarget
  have h0 := abs_lt.mp (hg_close Mo487408Disproof.p0)
  have h1 := abs_lt.mp (hg_close Mo487408Disproof.p1)
  have h2 := abs_lt.mp (hg_close Mo487408Disproof.p2)
  have h3 := abs_lt.mp (hg_close Mo487408Disproof.p3)
  have h4 := abs_lt.mp (hg_close Mo487408Disproof.q1)
  have h5 := abs_lt.mp (hg_close Mo487408Disproof.q2)
  have h6 := abs_lt.mp (hg_close Mo487408Disproof.q3)
  simp only [Mo487408Disproof.lam] at hlg hlf
  linarith
