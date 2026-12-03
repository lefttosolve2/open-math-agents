import OMAStatements.S_mo_436091
import Mathlib

theorem OMA.polyD436091 : ∀ (k : ℕ) (p : Polynomial ℝ),
    iteratedDeriv k (fun t : ℝ => p.eval t)
      = fun t => ((Polynomial.derivative^[k]) p).eval t := by
  intro k
  induction k with
  | zero =>
    intro p
    simp
  | succ k ih =>
    intro p
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t : ℝ => p.eval t) = fun t => (Polynomial.derivative p).eval t := by
      funext t
      exact Polynomial.deriv p
    rw [hd, ih (Polynomial.derivative p)]
    rfl

theorem OMA.smooth436091 (p : Polynomial ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun t : ℝ => p.eval t) := by
  have h := Polynomial.contDiff_aeval (𝕜 := ℝ) p m
  simpa [Polynomial.coe_aeval_eq_eval] using h

theorem OMA.zero436091 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ)
    (p : Polynomial ℝ) (k : ℕ) (hp : p.natDegree < k) (z : E) :
    iteratedFDeriv ℝ k (fun z : E => p.eval (ℓ z)) z = 0 := by
  have h1 := ℓ.iteratedFDeriv_comp_right (OMA.smooth436091 p k) z (i := k) le_rfl
  have hz : iteratedFDeriv ℝ k (fun t : ℝ => p.eval t) (ℓ z) = 0 := by
    rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, OMA.polyD436091,
      Polynomial.iterate_derivative_eq_zero hp]
    simp
  have h2 : iteratedFDeriv ℝ k ((fun t : ℝ => p.eval t) ∘ ℓ) z = 0 := by
    rw [h1, hz]
    ext v
    simp
  exact h2

theorem OMA.solution : type_of% @OMA.S_mo_436091.main := by
  intro n k hn hk x K hKc hKb hKi hxK
  rintro ⟨C, hC⟩
  obtain ⟨i0, i1, h01⟩ : ∃ i0 i1 : Fin k, i1 ≠ i0 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  -- a nonzero functional vanishing on `x i0 - x i1`
  have hfr : Module.finrank ℝ ℝ < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_self]
    omega
  obtain ⟨w, hwker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (innerSL ℝ (x i0 - x i1) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toLinearMap) hfr)
  have hwd : inner ℝ (x i0 - x i1) w = 0 := hwker
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, ∀ z, ℓ z = inner ℝ w z :=
    ⟨innerSL ℝ w, fun z => rfl⟩
  have hℓw : ℓ w ≠ 0 := by
    rw [hℓ]
    exact fun h => hw0 (inner_self_eq_zero.1 h)
  have hℓ0 : ℓ ≠ 0 := fun h => hℓw (by rw [h]; rfl)
  have hℓd : ℓ (x i0) = ℓ (x i1) := by
    have h1 : ℓ (x i0 - x i1) = 0 := by rw [hℓ, real_inner_comm]; exact hwd
    rw [map_sub] at h1
    linarith
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ,
      p = ∏ j ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C (ℓ (x j))) := ⟨_, rfl⟩
  have hdeg : p.natDegree < k := by
    have h1 : p.natDegree ≤ ∑ j ∈ Finset.univ.erase i0,
        (Polynomial.X - Polynomial.C (ℓ (x j))).natDegree := by
      rw [hp]
      exact Polynomial.natDegree_prod_le _ _
    have h2 : ∑ j ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C (ℓ (x j))).natDegree
        ≤ (Finset.univ.erase i0).card • 1 :=
      Finset.sum_le_card_nsmul _ _ _ fun j _ => Polynomial.natDegree_X_sub_C_le _
    have h3 : (Finset.univ.erase i0 : Finset (Fin k)).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [h3, smul_eq_mul, mul_one] at h2
    omega
  have heval : ∀ t : ℝ, p.eval t = ∏ j ∈ Finset.univ.erase i0, (t - ℓ (x j)) := by
    intro t
    rw [hp, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : EuclideanSpace ℝ (Fin n) => p.eval (ℓ z)) :=
    (OMA.smooth436091 p _).comp ℓ.contDiff
  have hroot : ∀ i, (fun z : EuclideanSpace ℝ (Fin n) => p.eval (ℓ z)) (x i) = 0 := by
    intro i
    show p.eval (ℓ (x i)) = 0
    rw [heval]
    by_cases hi : i = i0
    · refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h01, Finset.mem_univ i1⟩) ?_
      rw [hi, hℓd, sub_self]
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩) (sub_self _)
  have hbound : ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun z : EuclideanSpace ℝ (Fin n) => p.eval (ℓ z)) z‖ ≤ 0 := by
    intro z _
    rw [OMA.zero436091 ℓ p k hdeg z, norm_zero]
  have hall := hC _ hsmooth hroot 0 hbound
  -- a point of `K` where the function does not vanish
  have hopen : IsOpen (ℓ '' interior K) := ℓ.isOpenMap_of_ne_zero hℓ0 _ isOpen_interior
  have hne : (ℓ '' interior K).Nonempty := hKi.image _
  have hdense : Dense (Set.range fun j : Fin k => ℓ (x j))ᶜ :=
    (Set.finite_range _).countable.dense_compl ℝ
  obtain ⟨r, hr, ⟨y, hy, rfl⟩⟩ := hdense.exists_mem_open hopen hne
  have hy0 := hall y (interior_subset hy)
  rw [mul_zero] at hy0
  have hy1 : p.eval (ℓ y) = 0 := abs_nonpos_iff.1 hy0
  rw [heval, Finset.prod_eq_zero_iff] at hy1
  obtain ⟨j, -, hj⟩ := hy1
  exact hr ⟨j, (sub_eq_zero.1 hj).symm⟩
