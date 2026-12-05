import OMAStatements.S_arxiv_2011_09227
import Mathlib

open OMA.S_arxiv_2011_09227 in
theorem OMA.arxiv201109227_dot_alpha {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin n → ℝ) :
    ∑ i, x i * alpha a b i = x b - x a := by
  simp only [alpha, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

open OMA.S_arxiv_2011_09227 in
theorem OMA.arxiv201109227_sum_alpha {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ∑ i, alpha a b i = 0 := by
  have := OMA.arxiv201109227_dot_alpha a b hab (fun _ => 1)
  simpa using this

open OMA.S_arxiv_2011_09227 in
theorem OMA.arxiv201109227_part1 (k n : ℕ) (x : Fin n → ℤ) (a b : Fin n)
    (hb : b.val = a.val + 1) :
    S_arxiv_2011_09227.refl k (alpha a b) (fun j => (x j : ℝ)) = fun j => (x (Equiv.swap a b j) : ℝ) := by
  have hab : a ≠ b := by
    intro h; rw [h] at hb; omega
  have h1 : ip k (alpha a b) (alpha a b) = 2 := by
    unfold ip
    rw [OMA.arxiv201109227_dot_alpha a b hab, OMA.arxiv201109227_sum_alpha a b hab]
    simp [alpha, hab, hab.symm]
    norm_num
  have h2 : ip k (fun j => (x j : ℝ)) (alpha a b) = (x b : ℝ) - x a := by
    unfold ip
    rw [OMA.arxiv201109227_dot_alpha a b hab, OMA.arxiv201109227_sum_alpha a b hab]
    ring
  funext j
  unfold S_arxiv_2011_09227.refl
  rw [h1, h2]
  rw [Equiv.swap_apply_def]
  by_cases hja : j = a
  · subst hja
    simp [alpha, hab]
  · by_cases hjb : j = b
    · subst hjb
      simp [alpha, Ne.symm hab]
    · simp [alpha, hja, hjb]

open OMA.S_arxiv_2011_09227 in
theorem OMA.arxiv201109227_part2 (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → ℤ) :
    S_arxiv_2011_09227.refl k (beta k) (fun j => (x j : ℝ)) =
      fun j => if j.val < k then
        (x j : ℝ) + ((∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ))
          - 2 * (1 / (k : ℝ)) * ∑ i, (x i : ℝ))
      else (x j : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    exact this.ne'
  have hdot : ∀ y : Fin n → ℝ, ∑ i, y i * beta k i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), y i := by
    intro y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [beta]
  have hcard : ∑ i : Fin n, beta k i = (k : ℝ) := by
    have := hdot (fun _ => 1)
    simp only [one_mul] at this
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc := Fin.card_filter_val_lt (n := n) (m := k)
    rw [hc, min_eq_right hkn]
  have hsplit : ∑ i, (x i : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (x i : ℝ) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp
  have h1 : ip k (beta k : Fin n → ℝ) (beta k) = 2 := by
    unfold ip
    rw [hdot, hcard]
    have : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), beta k i = (k : ℝ) := by
      have e : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), beta k i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (1 : ℝ) :=
        Finset.sum_congr rfl (fun i hi => by simp [beta, (Finset.mem_filter.mp hi).2])
      rw [e, Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_filter_val_lt, min_eq_right hkn]
    rw [this]
    field_simp
    ring
  funext j
  unfold S_arxiv_2011_09227.refl
  rw [h1]
  unfold ip
  rw [hdot, hcard]
  by_cases hj : j.val < k
  · simp only [beta, hj, if_true, mul_one]
    rw [hsplit]
    field_simp
    ring
  · simp [beta, hj]

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := by
  intro k n _ hk hkn x
  refine ⟨fun a b hb => OMA.arxiv201109227_part1 k n x a b hb, ?_⟩
  exact OMA.arxiv201109227_part2 k n hk (by omega) x
