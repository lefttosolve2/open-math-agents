import OMAStatements.S_mo_351318
import Mathlib

namespace OMA.P351318

open OMA.S_mo_351318

lemma obj_expand {n : ℕ} (a b x v : Fin n → ℝ) (t : ℝ) :
    objective a b (x + t • v) =
      objective a b x + t * linearChange a b x v + t ^ 2 * ∑ i, a i * (v i) ^ 2 := by
  unfold objective linearChange
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma feasible_closed {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) :
    IsClosed {x : Fin n → ℝ | Feasible E f x} := by
  have h1 : IsClosed {x : Fin n → ℝ | E.mulVec x = f} :=
    isClosed_eq (Continuous.matrix_mulVec continuous_const continuous_id) continuous_const
  have h2 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
    have h : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x : Fin n → ℝ | 0 ≤ x i} := by
      ext x; simp
    rw [h]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  exact h1.inter h2

lemma objective_continuous {n : ℕ} (a b : Fin n → ℝ) : Continuous (objective a b) := by
  show Continuous (fun x : Fin n → ℝ => ∑ i, (a i * (x i) ^ 2 - 2 * b i * x i))
  fun_prop

lemma exists_min {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (x0 : Fin n → ℝ) (hx0 : Feasible E f x0) :
    ∃ x, Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = objective a b x0 + ∑ j, (b j) ^ 2 / a j := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, u = fun i => (b i + a i * M + 1) / a i := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Set (Fin n → ℝ),
      K = {x | Feasible E f x} ∩ {x | objective a b x ≤ objective a b x0} := ⟨_, rfl⟩
  have hKclosed : IsClosed K := by
    rw [hK]
    exact (feasible_closed E f).inter (isClosed_le (objective_continuous a b) continuous_const)
  have hsub : K ⊆ Set.Icc (0 : Fin n → ℝ) u := by
    intro x hxK
    rw [hK] at hxK
    obtain ⟨hxf, hxo⟩ := hxK
    have hxf' : Feasible E f x := hxf
    have hxo' : objective a b x ≤ objective a b x0 := hxo
    refine ⟨fun i => hxf'.2 i, fun i => ?_⟩
    have hterm : ∀ j, 0 ≤ a j * (x j) ^ 2 - 2 * b j * x j + (b j) ^ 2 / a j := by
      intro j
      have hj := (ha j).ne'
      have h : a j * (x j) ^ 2 - 2 * b j * x j + (b j) ^ 2 / a j
          = (a j * x j - b j) ^ 2 / a j := by
        field_simp
        ring
      rw [h]
      exact div_nonneg (sq_nonneg _) (ha j).le
    have hsum : a i * (x i) ^ 2 - 2 * b i * x i + (b i) ^ 2 / a i ≤
        ∑ j, (a j * (x j) ^ 2 - 2 * b j * x j + (b j) ^ 2 / a j) :=
      Finset.single_le_sum
        (f := fun j => a j * (x j) ^ 2 - 2 * b j * x j + (b j) ^ 2 / a j)
        (fun j _ => hterm j) (Finset.mem_univ i)
    have hsum2 : ∑ j, (a j * (x j) ^ 2 - 2 * b j * x j + (b j) ^ 2 / a j)
        = objective a b x + ∑ j, (b j) ^ 2 / a j := by
      unfold objective
      rw [Finset.sum_add_distrib]
    have hle : a i * (x i) ^ 2 - 2 * b i * x i + (b i) ^ 2 / a i ≤ M := by
      rw [hsum2] at hsum
      rw [hM]
      linarith
    have hai := ha i
    have h3 : (a i * x i - b i) ^ 2 ≤ a i * M := by
      have h : a i * (a i * (x i) ^ 2 - 2 * b i * x i + (b i) ^ 2 / a i)
          = (a i * x i - b i) ^ 2 := by
        have hi := hai.ne'
        field_simp
        ring
      rw [← h]
      exact mul_le_mul_of_nonneg_left hle hai.le
    have h4 : a i * x i ≤ b i + a i * M + 1 := by
      nlinarith [sq_nonneg (2 * (a i * x i - b i) - 1)]
    rw [hu]
    show x i ≤ (b i + a i * M + 1) / a i
    rw [le_div_iff₀ hai]
    linarith
  have hKc : IsCompact K := IsCompact.of_isClosed_subset isCompact_Icc hKclosed hsub
  have hKne : K.Nonempty := by
    rw [hK]
    exact ⟨x0, hx0, show objective a b x0 ≤ objective a b x0 from le_refl _⟩
  obtain ⟨x, hxK, hxmin⟩ := hKc.exists_isMinOn hKne (objective_continuous a b).continuousOn
  have hxK' : x ∈ {x | Feasible E f x} ∩ {x | objective a b x ≤ objective a b x0} := by
    rw [← hK]; exact hxK
  refine ⟨x, hxK'.1, fun y hy => ?_⟩
  by_cases hyo : objective a b y ≤ objective a b x0
  · have hyK : y ∈ K := by
      rw [hK]
      exact ⟨hy, hyo⟩
    exact hxmin hyK
  · have h : objective a b x ≤ objective a b x0 := hxK'.2
    linarith

lemma min_candidate {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b x : Fin n → ℝ) (hx : Feasible E f x)
    (hmin : ∀ y, Feasible E f y → objective a b x ≤ objective a b y) :
    Candidate E f a b x := by
  refine ⟨hx, fun v hv hsupp => ?_⟩
  have hev : ∀ᶠ t : ℝ in nhds 0, ∀ i, 0 ≤ x i + t * v i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hxi : x i = 0
    · simp [hxi, hsupp i hxi]
    · have hpos : 0 < x i := lt_of_le_of_ne (hx.2 i) (Ne.symm hxi)
      have hcont : Continuous (fun t : ℝ => x i + t * v i) := by fun_prop
      have hpos' : (0 : ℝ) < x i + 0 * v i := by simpa using hpos
      have h := (hcont.tendsto 0).eventually (lt_mem_nhds hpos')
      exact h.mono (fun t ht => ht.le)
  have hloc : IsLocalMin (fun t : ℝ => objective a b (x + t • v)) 0 := by
    refine hev.mono (fun t ht => ?_)
    simp only [zero_smul, add_zero]
    apply hmin
    refine ⟨?_, fun i => by simpa using ht i⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, hx.1]
    simp
  have hderiv : HasDerivAt (fun t : ℝ => objective a b (x + t • v))
      (linearChange a b x v) 0 := by
    have hfun : (fun t : ℝ => objective a b (x + t • v)) = fun t : ℝ =>
        objective a b x + t * linearChange a b x v + t ^ 2 * ∑ i, a i * (v i) ^ 2 := by
      funext t
      exact obj_expand a b x v t
    rw [hfun]
    have h : HasDerivAt (fun t : ℝ =>
        objective a b x + t * linearChange a b x v + t ^ 2 * ∑ i, a i * (v i) ^ 2)
        (0 + 1 * linearChange a b x v + ((2 : ℕ) : ℝ) * 0 ^ (2 - 1) * ∑ i, a i * (v i) ^ 2) 0 :=
      ((hasDerivAt_const (0 : ℝ) (objective a b x)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (linearChange a b x v))).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∑ i, a i * (v i) ^ 2))
    simpa using h
  exact hloc.hasDerivAt_eq_zero hderiv

lemma candidate_inj {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b x y : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hx : Candidate E f a b x)
    (hy : Candidate E f a b y) (hsupp : ∀ i, x i = 0 ↔ y i = 0) : x = y := by
  have hv : E.mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hx.1.1, hy.1.1, sub_self]
  have h1 := hx.2 (x - y) hv (fun i hi => by simp [hi, (hsupp i).1 hi])
  have h2 := hy.2 (x - y) hv (fun i hi => by simp [hi, (hsupp i).2 hi])
  have h3 : ∑ i, a i * (x i - y i) ^ 2 = 0 := by
    have h : ∑ i, a i * (x i - y i) ^ 2
        = (linearChange a b x (x - y) - linearChange a b y (x - y)) / 2 := by
      unfold linearChange
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [h, h1, h2]
    simp
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (ha i).le (sq_nonneg (x i - y i)))).1 h3
  funext i
  have h5 := h4 i (Finset.mem_univ i)
  have h6 : (x i - y i) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · exact absurd h (ha i).ne'
    · exact h
  have h7 : x i - y i = 0 := by simpa using h6
  linarith

lemma candidate_finite {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) : {x | Candidate E f a b x}.Finite := by
  apply Set.Finite.of_finite_image (f := fun x : Fin n → ℝ => ({i | x i = 0} : Set (Fin n)))
    (Set.toFinite _)
  intro x hx y hy hxy
  have hxy' : ({i | x i = 0} : Set (Fin n)) = {i | y i = 0} := hxy
  apply candidate_inj E f a b x y ha hx hy
  intro i
  have h := Set.ext_iff.1 hxy' i
  simpa using h

end OMA.P351318

theorem OMA.solution : type_of% @OMA.S_mo_351318.main := by
  intro m n E f a b ha hfeas
  obtain ⟨x0, hx0⟩ := hfeas
  obtain ⟨xs, hxs, hxsmin⟩ := OMA.P351318.exists_min E f a b ha x0 hx0
  have hcs := OMA.P351318.min_candidate E f a b xs hxs hxsmin
  refine ⟨⟨xs, hcs⟩, OMA.P351318.candidate_finite E f a b ha, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨hx, hmin⟩
    exact ⟨OMA.P351318.min_candidate E f a b x hx hmin, fun y hy => hmin y hy.1⟩
  · rintro ⟨hx, hmin⟩
    exact ⟨hx.1, fun y hy => (hmin xs hcs).trans (hxsmin y hy)⟩
