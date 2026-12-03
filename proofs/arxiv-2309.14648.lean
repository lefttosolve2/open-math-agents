import OMAStatements.S_arxiv_2309_14648
import Mathlib

namespace OMA.PArgmax

open scoped Matrix

theorem argmax_exists {N : ℕ} (v : Fin (N + 1) → ℝ) :
    ∃ k : ℕ, ‖v (Fin.ofNat (N + 1) k)‖ = ‖v‖ := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  refine ⟨j.val, ?_⟩
  rw [Fin.ofNat_val_eq_self]
  apply le_antisymm (norm_le_pi_norm v j)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i => hj i (Finset.mem_univ i))

theorem norm_eq_sign_mul (a t : ℝ) (h : ‖t‖ = a) :
    a = (if 0 ≤ t then (1 : ℝ) else -1) * t := by
  rw [← h, Real.norm_eq_abs]
  split_ifs with ht
  · rw [abs_of_nonneg ht, one_mul]
  · rw [abs_of_neg (lt_of_not_ge ht)]
    ring

end OMA.PArgmax

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_14648.main := by
  intro Ω nₓ n_z γ z
  classical
  let m : MeasurableSpace Ω := MeasurableSpace.comap z inferInstance
  have hz : Measurable z := comap_measurable z
  have hy : Measurable (fun ω => γ *ᵥ z ω) :=
    (continuous_const.matrix_mulVec continuous_id).measurable.comp hz
  have hp : ∀ ω, ∃ k : ℕ, ‖(γ *ᵥ z ω) (Fin.ofNat (nₓ + 1) k)‖ = ‖γ *ᵥ z ω‖ :=
    fun ω => OMA.PArgmax.argmax_exists _
  have hm : ∀ k : ℕ,
      MeasurableSet {ω | ‖(γ *ᵥ z ω) (Fin.ofNat (nₓ + 1) k)‖ = ‖γ *ᵥ z ω‖} := fun k =>
    measurableSet_eq_fun ((measurable_pi_apply _).comp hy).norm hy.norm
  have hJ : Measurable (fun ω => Fin.ofNat (nₓ + 1) (Nat.find (hp ω))) :=
    (measurable_from_nat (f := fun k : ℕ => Fin.ofNat (nₓ + 1) k)).comp (measurable_find hp hm)
  have hv : Measurable (fun ω => (γ *ᵥ z ω) (Fin.ofNat (nₓ + 1) (Nat.find (hp ω)))) :=
    Measurable.find (f := fun (k : ℕ) ω => (γ *ᵥ z ω) (Fin.ofNat (nₓ + 1) k))
      (fun k => (measurable_pi_apply _).comp hy) hm hp
  refine ⟨fun ω => if 0 ≤ (γ *ᵥ z ω) (Fin.ofNat (nₓ + 1) (Nat.find (hp ω))) then 1 else -1,
    fun ω => Fin.ofNat (nₓ + 1) (Nat.find (hp ω)), ?_, hJ, ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const hv) measurable_const measurable_const
  · intro ω
    refine ⟨?_, OMA.PArgmax.norm_eq_sign_mul _ _ (Nat.find_spec (hp ω))⟩
    dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
