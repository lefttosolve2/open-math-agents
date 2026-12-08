import OMAStatements.S_mo_481509
import Mathlib
noncomputable def mm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (p : Fin n × Fin n) : ℝ :=
  if p.1 < p.2 then (if i = p.1 then 1 else if i = p.2 then W p.1 p.2 / 2 else 0) else 0

lemma mm_sum_lt {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (h : i < j) :
    ∑ p : Fin n × Fin n, mm W i p * mm W j p = W i j / 2 := by
  rw [Fintype.sum_eq_single (i, j)]
  · simp [mm, h, h.ne, h.ne']
  · rintro ⟨a, b⟩ hp
    simp only [mm]
    split_ifs <;> simp_all <;> (try subst_vars) <;> simp_all [lt_asymm] <;> omega

lemma x_sum {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    ∑ k : Fin n, ((if k = i then (1:ℝ) else 0) - (if k = j then 1 else 0)) ^ 2 = 2 := by
  have : ∀ k : Fin n, ((if k = i then (1:ℝ) else 0) - (if k = j then 1 else 0)) ^ 2 =
      (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    intro k
    split_ifs with h1 h2 <;> simp_all
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib]
  simp; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_481509.main := by
  intro n W hsym hdiag
  refine ⟨n * n, n, fun i k => mm W i (finProdFinEquiv.symm k),
    fun i k => if k = i then 1 else 0, ?_⟩
  intro i j
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => mm W i p * mm W j p)]
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · rw [x_sum i j hij]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [mm_sum_lt W i j hlt]; ring
    · have e : ∑ p : Fin n × Fin n, mm W i p * mm W j p = ∑ p : Fin n × Fin n, mm W j p * mm W i p := by
        congr 1; ext p; ring
      rw [e, mm_sum_lt W j i hgt, hsym j i]; ring
