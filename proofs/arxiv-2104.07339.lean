import OMAStatements.S_arxiv_2104_07339
import Mathlib

open MvPolynomial

private lemma bl2104_ev (p : MvPolynomial (Fin 2) ℚ) (x y : ℕ) :
    aeval ![(x : ℝ), (y : ℝ)] p = ((eval ![(x : ℚ), (y : ℚ)] p : ℚ) : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, aeval_X, eval_X, Rat.cast_mul]
    congr 1
    fin_cases i <;> simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339.main := by
  intro s a Q _ha hQ hrat
  classical
  let v : ℕ × ℕ → (Fin s → ℚ) := fun p i => eval ![(p.1 : ℚ), (p.2 : ℚ)] (Q i)
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφne, hφ⟩ :=
      Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let c : Fin s → ℚ := fun i => φ (fun j => if i = j then 1 else 0)
    have hφapply : ∀ w : Fin s → ℚ, φ w = ∑ i, w i * c i := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ φ w]
      rfl
    have hzero : ∑ i, c i • Q i = 0 := by
      apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℚ))
        (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
      intro x hx
      obtain ⟨p1, hp1⟩ := hx 0 trivial
      obtain ⟨p2, hp2⟩ := hx 1 trivial
      have hxe : x = ![(p1 : ℚ), (p2 : ℚ)] := by
        ext i
        fin_cases i
        · simp [hp1]
        · simp [hp2]
      subst hxe
      have hk := hφ (Submodule.subset_span ⟨(p1, p2), rfl⟩)
      rw [LinearMap.mem_ker, hφapply] at hk
      rw [map_sum, map_zero]
      simp only [smul_eval]
      rw [← hk]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [v, mul_comm]
    have hc0 : ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp hQ c hzero
    apply hφne
    refine LinearMap.ext (fun w => ?_)
    rw [hφapply, LinearMap.zero_apply]
    simp [hc0]
  have key : ∀ w ∈ Submodule.span ℚ (Set.range v), ∃ r : ℚ, ∑ i, a i * (w i : ℝ) = r := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨r, hr⟩ := hrat p.1 p.2
      refine ⟨r, ?_⟩
      rw [← hr]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [bl2104_ev]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r1, h1⟩ := hx
      obtain ⟨r2, h2⟩ := hy
      refine ⟨r1 + r2, ?_⟩
      simp only [Pi.add_apply, Rat.cast_add, mul_add, Finset.sum_add_distrib, h1, h2]
    | smul q x _ hx =>
      obtain ⟨r, h⟩ := hx
      refine ⟨q * r, ?_⟩
      have : ∑ i, a i * (((q • x) i : ℚ) : ℝ) = (q : ℝ) * ∑ i, a i * (x i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
        ring
      rw [this, h, Rat.cast_mul]
  intro j
  have hmem : (fun i => if j = i then (1 : ℚ) else 0) ∈ Submodule.span ℚ (Set.range v) := by
    rw [hspan]; trivial
  obtain ⟨r, hr⟩ := key _ hmem
  refine ⟨r, ?_⟩
  rw [← hr]
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
