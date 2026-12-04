import OMAStatements.S_arxiv_2402_00158

open OMA.S_arxiv_2402_00158 Set MvPolynomial

namespace OMA.X_arxiv_2402_00158

private abbrev P := MvPolynomial (Fin 2) ℂ

private theorem cancel_two (I : Ideal P) {q : P} (hq : 2 * q ∈ I) : q ∈ I := by
  have h : (C ((1/2 : ℂ)) : P) * 2 = 1 := by
    rw [show (2 : P) = C 2 from (map_natCast (C : ℂ →+* P) 2).symm, ← map_mul]
    norm_num
  have hh := I.mul_mem_left (C (1/2 : ℂ)) hq
  rwa [← mul_assoc, h, one_mul] at hh

private theorem count_standard (n : ℕ) (hn : 1 ≤ n) : (standardMonomials n).ncard = 8*n-1 := by
  let A : Set (ℕ × ℕ) := Iio (2*n) ×ˢ Iio 2
  let B : Set (ℕ × ℕ) := {0} ×ˢ Ico 2 (2*n+2)
  let D : Set (ℕ × ℕ) := {1} ×ˢ Ico 2 (2*n+1)
  have hsets : standardMonomials n = A ∪ (B ∪ D) := by
    ext ⟨a,b⟩
    simp only [standardMonomials, A, B, D, mem_ofPred_eq, mem_union, mem_prod, mem_Iio,
      mem_singleton_iff, mem_Ico]
    omega
  have hd₁ : Disjoint A (B ∪ D) := by
    rw [Set.disjoint_left]
    rintro ⟨a,b⟩ ha hb
    simp only [A, B, D, mem_union, mem_prod, mem_Iio, mem_singleton_iff, mem_Ico] at ha hb
    omega
  have hd₂ : Disjoint B D := by
    rw [Set.disjoint_left]
    rintro ⟨a,b⟩ ha hb
    simp only [B, D, mem_prod, mem_singleton_iff, mem_Ico] at ha hb
    omega
  have hA : A.Finite := (finite_Iio _).prod (finite_Iio _)
  have hB : B.Finite := (finite_singleton _).prod (finite_Ico _ _)
  have hD : D.Finite := (finite_singleton _).prod (finite_Ico _ _)
  rw [hsets, ncard_union_eq hd₁ hA (hB.union hD), ncard_union_eq hd₂ hB hD]
  simp only [A, B, D, ncard_prod, ncard_Iio_nat, ncard_singleton, ncard_Ico_nat, one_mul]
  omega

end OMA.X_arxiv_2402_00158

open OMA.X_arxiv_2402_00158

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00158.main := by
  intro n hn
  have hx1 : x^(n-1)*x = x^n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hy1 : y^(n-1)*y = y^n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hy₂ : y^(2*n+2) = (y^n)^2*y^2 := by rw [pow_add, mul_comm 2 n, pow_mul]
  have hy₃ : y^(2*n+1) = (y^n)^2*y := by rw [pow_succ, mul_comm 2 n, pow_mul]
  have hcross : (x^(n-1)*y^(n-1))*φ₃^2 = x^n*y^n*φ₃ := by
    unfold φ₃
    calc
      _ = (x^(n-1)*x)*(y^(n-1)*y)*(x*y) := by ring
      _ = _ := by rw [hx1, hy1]
  refine ⟨?_, ?_, count_standard n hn⟩
  · intro hEven
    have hn2 : 2 ≤ n := by obtain ⟨j,hj⟩ := hEven; omega
    have hx2 : x^(n-2)*x^2 = x^n := by rw [← pow_add, Nat.sub_add_cancel hn2]
    have hf₁ : φ₃^2 ∈ Ieven n := Ideal.subset_span (by simp)
    have hf₂ : (φ₂ n)^2 ∈ Ieven n := Ideal.subset_span (by simp)
    have hf₃ : φ₁ n * φ₂ n * φ₃ ∈ Ieven n := Ideal.subset_span (by simp)
    constructor
    · let b := x^(n-2) * (x^n - 2*y^n)
      have hmul : b*φ₃^2 = x^n*y^2*(x^n - 2*y^n) := by
        calc
          _ = (x^(n-2)*x^2)*y^2*(x^n - 2*y^n) := by dsimp [b, φ₃]; ring
          _ = _ := by rw [hx2]
      rw [show y^(2*n+2) = y^2 * (φ₂ n)^2 - b*φ₃^2 by rw [hmul, hy₂]; unfold φ₂; ring]
      exact (Ieven n).sub_mem ((Ieven n).mul_mem_left _ hf₂) ((Ieven n).mul_mem_left _ hf₁)
    · apply cancel_two
      have he : 2*(x*y^(2*n+1)) =
          φ₃*(φ₂ n)^2 - φ₁ n*φ₂ n*φ₃ + (2*(x^(n-1)*y^(n-1)))*φ₃^2 := by
        rw [mul_assoc 2, hcross, hy₃]
        unfold φ₁ φ₂ φ₃
        ring
      rw [he]
      exact (Ieven n).add_mem ((Ieven n).sub_mem ((Ieven n).mul_mem_left _ hf₂) hf₃)
        ((Ieven n).mul_mem_left _ hf₁)
  · intro _
    have hg₁ : φ₃^2 ∈ Iodd n := Ideal.subset_span (by simp)
    have hg₂ : φ₁ n * φ₂ n ∈ Iodd n := Ideal.subset_span (by simp)
    have hg₃ : φ₂ n ^ 2 * φ₃ ∈ Iodd n := Ideal.subset_span (by simp)
    constructor
    · have hmul : (x^(n-1))^2*φ₃^2 = (x^n)^2*y^2 := by
        rw [← hx1]
        unfold φ₃
        ring
      rw [show y^(2*n+2) = (x^(n-1))^2*φ₃^2 - y^2*(φ₁ n*φ₂ n) by
        rw [hmul, hy₂]; unfold φ₁ φ₂; ring]
      exact (Iodd n).sub_mem ((Iodd n).mul_mem_left _ hg₁) ((Iodd n).mul_mem_left _ hg₂)
    · apply cancel_two
      have he : 2*(x*y^(2*n+1)) =
          (φ₂ n)^2*φ₃ - φ₃*(φ₁ n*φ₂ n) + (2*(x^(n-1)*y^(n-1)))*φ₃^2 := by
        rw [mul_assoc 2, hcross, hy₃]
        unfold φ₁ φ₂ φ₃
        ring
      rw [he]
      exact (Iodd n).add_mem ((Iodd n).sub_mem hg₃ ((Iodd n).mul_mem_left _ hg₂))
        ((Iodd n).mul_mem_left _ hg₁)
