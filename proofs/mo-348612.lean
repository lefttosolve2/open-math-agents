import OMAStatements.S_mo_348612

namespace OMA.Sol348612
open OMA.S_mo_348612 MonoidAlgebra

abbrev G := Equiv.Perm (Fin 3)
abbrev s1 : G := Equiv.swap 0 1
abbrev s2 : G := Equiv.swap 1 2
abbrev s3 : G := Equiv.swap 2 0

theorem enum (x : G) : x = 1 ∨ x = σ ∨ x = σ * σ ∨ x = s1 ∨ x = s2 ∨ x = s3 := by
  have key : ∀ p : G, x 0 = p 0 → x 1 = p 1 → x 2 = p 2 → x = p := by
    intro p h0 h1 h2
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hinj := x.injective
  have v : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases v (x 0) with h0 | h0 | h0 <;> rcases v (x 1) with h1 | h1 | h1 <;>
    rcases v (x 2) with h2 | h2 | h2 <;>
    first
    | exact absurd (hinj (h0.trans h1.symm)) (by decide)
    | exact absurd (hinj (h0.trans h2.symm)) (by decide)
    | exact absurd (hinj (h1.trans h2.symm)) (by decide)
    | exact Or.inl (key _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))
    | exact Or.inr (Or.inl (key _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)))
    | exact Or.inr (Or.inr (Or.inl
        (key _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl
        (key _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (key _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (key _ (by rw [h0]; decide) (by rw [h1]; decide) (by rw [h2]; decide))))))

theorem ee (a b : G) : e a * e b = e (a * b) := by
  simp [e, single_mul_single]

def C : Submodule ℂ (MonoidAlgebra ℂ G) where
  carrier := {f | e σ * f = f * e σ}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_add, add_mul, ha, hb]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_smul_comm, smul_mul_assoc, hx]

theorem t_mem : t ∈ C := by
  show e σ * t = t * e σ
  simp only [t, mul_add, add_mul, ee]
  rw [show σ * s1 = s2 * σ by decide, show σ * s2 = s3 * σ by decide,
    show σ * s3 = s1 * σ by decide]
  rw [add_comm (e (s2 * σ) + e (s3 * σ)), ← add_assoc]

end OMA.Sol348612

open OMA.S_mo_348612 OMA.Sol348612 MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  refine ⟨fun f => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have hc : ∀ x : G, f.coeff (σ⁻¹ * x) = f.coeff (x * σ⁻¹) := by
      intro x
      have := congrArg (fun y => y.coeff x) h
      simpa [e] using this
    have h12 : f.coeff s1 = f.coeff s2 := by
      have := hc (σ * s1)
      rwa [inv_mul_cancel_left, show σ * s1 * σ⁻¹ = s2 by decide] at this
    have h23 : f.coeff s2 = f.coeff s3 := by
      have := hc (σ * s2)
      rwa [inv_mul_cancel_left, show σ * s2 * σ⁻¹ = s3 by decide] at this
    have hf : f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ * σ) • e (σ * σ) +
        f.coeff s1 • t := by
      ext x
      rcases enum x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide [e, t, Finsupp.single_apply, h12, h23]
    rw [hf]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp
  · have hle : Submodule.span ℂ {e 1, e σ, e (σ * σ), t} ≤ C := by
      rw [Submodule.span_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · show e σ * e 1 = e 1 * e σ
        rw [ee, ee, mul_one, one_mul]
      · rfl
      · show e σ * e (σ * σ) = e (σ * σ) * e σ
        rw [ee, ee, mul_assoc]
      · exact t_mem
    exact hle h
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    let pts : Fin 4 → G := ![1, σ, σ * σ, s1]
    have hv : ∀ k j : Fin 4,
        (![e 1, e σ, e (σ * σ), t] k).coeff (pts j) = if k = j then 1 else 0 := by
      intro k j
      fin_cases k <;> fin_cases j <;> simp +decide [pts, e, t, Finsupp.single_apply]
    have h := congrArg (fun y => y.coeff (pts i)) hg
    simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_zero,
      Finset.sum_apply, Finsupp.coe_finset_sum, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at h
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [hv k i, if_neg hk, mul_zero])
      (fun hi => absurd (Finset.mem_univ i) hi), hv i i, if_pos rfl, mul_one] at h
    exact h
