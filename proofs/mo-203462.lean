import OMAStatements.S_mo_203462
import Mathlib

open MvPolynomial

/-- A linear form vanishing at `v` but not at `u`, for non-proportional `u` and `v`. -/
theorem OMA.mo203462_form (K : Type) [Field K] (u v : Fin 3 → K)
    (huv : ∀ c : K, u ≠ c • v) :
    ∃ a : Fin 3 → K, (∑ t, a t * v t = 0) ∧ (∑ t, a t * u t ≠ 0) := by
  have hu : u ∉ Submodule.span K {v} := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    exact huv c hc.symm
  obtain ⟨f, hfu, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  have hfv : f v = 0 := by
    have : f v ∈ (Submodule.span K {v}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v)
    rw [hfp] at this
    exact (Submodule.mem_bot K).mp this
  have key : ∀ x : Fin 3 → K, f x = ∑ t, f (fun s => if t = s then 1 else 0) * x t := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    apply Finset.sum_congr rfl
    intro t _
    rw [smul_eq_mul, mul_comm]
  refine ⟨fun t => f (fun s => if t = s then 1 else 0), ?_, ?_⟩
  · rw [← key]
    exact hfv
  · rw [← key]
    exact hfu

theorem OMA.mo203462_lin (K : Type) [Field K] (a : Fin 3 → K) :
    (∑ t, C (a t) * X t : MvPolynomial (Fin 3) K).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro t _
  have h := (isHomogeneous_C (Fin 3) (a t)).mul (isHomogeneous_X K t)
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_203462.main := by
  intro K _ d m hm p hp0 hpp y
  have hex : ∀ i j : Fin m, ∃ a : Fin 3 → K,
      i ≠ j → (∑ t, a t * p j t = 0 ∧ ∑ t, a t * p i t ≠ 0) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨a, ha⟩ := OMA.mo203462_form K (p i) (p j) (hpp i j hij)
      exact ⟨a, fun _ => ha⟩
  choose a ha using hex
  have hcoord : ∀ i, ∃ t : Fin 3, p i t ≠ 0 := by
    intro i
    by_contra h
    push_neg at h
    exact hp0 i (funext h)
  choose τ hτ using hcoord
  let ℓ : Fin m → Fin m → MvPolynomial (Fin 3) K := fun i j => ∑ t, C (a i j t) * X t
  have evℓ : ∀ i j x, eval x (ℓ i j) = ∑ t, a i j t * x t := by
    intro i j x
    simp [ℓ]
  let G : Fin m → MvPolynomial (Fin 3) K := fun i =>
    (∏ j ∈ Finset.univ.erase i, ℓ i j) * X (τ i) ^ (d - (m - 1))
  have hG : ∀ i, (G i).IsHomogeneous d := by
    intro i
    have h1 : (∏ j ∈ Finset.univ.erase i, ℓ i j).IsHomogeneous
        (∑ j ∈ Finset.univ.erase i, 1) :=
      IsHomogeneous.prod _ _ _ (fun j _ => OMA.mo203462_lin K (a i j))
    have h2 := (isHomogeneous_X K (τ i)).pow (d - (m - 1))
    have h3 := h1.mul h2
    have hc : (∑ j ∈ Finset.univ.erase i, 1) + 1 * (d - (m - 1)) = d := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one, one_mul]
      have : 1 ≤ m := by
        have := i.isLt
        omega
      omega
    rw [hc] at h3
    exact h3
  have evG : ∀ i k, eval (p k) (G i) =
      (∏ j ∈ Finset.univ.erase i, ∑ t, a i j t * p k t) * (p k (τ i)) ^ (d - (m - 1)) := by
    intro i k
    simp only [G, map_mul, map_prod, map_pow, eval_X, evℓ]
  have hGi : ∀ i, eval (p i) (G i) ≠ 0 := by
    intro i
    rw [evG]
    apply mul_ne_zero
    · rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact (ha i j (Finset.ne_of_mem_erase hj).symm).2
    · exact pow_ne_zero _ (hτ i)
  have hGk : ∀ i k, k ≠ i → eval (p k) (G i) = 0 := by
    intro i k hki
    rw [evG]
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
    exact (ha i k hki.symm).1
  refine ⟨∑ i, C (y i / eval (p i) (G i)) * G i, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro i _
    have h := (isHomogeneous_C (Fin 3) (y i / eval (p i) (G i))).mul (hG i)
    simpa using h
  · intro k
    rw [map_sum, Finset.sum_eq_single k]
    · rw [map_mul, eval_C]
      field_simp [hGi k]
    · intro i _ hik
      rw [map_mul, hGk i k (Ne.symm hik), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
