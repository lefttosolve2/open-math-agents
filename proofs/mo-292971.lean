import OMAStatements.S_mo_292971

namespace OMA.P_mo_292971

open Finset Set

private lemma one_mem_atoms {s : ℕ} (d : Fin s → ℕ) :
    (fun _ => (1 : ℂ)) ∈ OMA.S_mo_292971.atoms d :=
  ⟨fun _ _ => 1, fun _ => by simp⟩

private lemma split_subset_merged (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    OMA.S_mo_292971.Split m n r P ⊆ OMA.S_mo_292971.Merged m n r P := by
  rintro T ⟨x, y, v, hv, hT⟩
  exact ⟨fun a i j => x a i * y a j, v, hv, hT⟩

private lemma merged_subset_split (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    OMA.S_mo_292971.Merged m n r P ⊆ OMA.S_mo_292971.Split m n (r * min m n) P := by
  rintro T ⟨M, v, hv, hT⟩
  rcases le_or_gt m n with hmn | hnm
  · rw [min_eq_left hmn]
    let x₀ : Fin r × Fin m → Fin m → ℂ := fun p i => if p.2 = i then 1 else 0
    let y₀ : Fin r × Fin m → Fin n → ℂ := fun p j => M p.1 p.2 j
    let v₀ : Fin r × Fin m → ι → ℂ := fun p => v p.1
    refine ⟨x₀ ∘ finProdFinEquiv.symm, y₀ ∘ finProdFinEquiv.symm, v₀ ∘ finProdFinEquiv.symm,
      fun c => hv (finProdFinEquiv.symm c).1, fun i j k => ?_⟩
    rw [hT i j k]
    symm
    calc
      ∑ c : Fin (r * m),
          ((x₀ ∘ finProdFinEquiv.symm) c i * (y₀ ∘ finProdFinEquiv.symm) c j) *
            (v₀ ∘ finProdFinEquiv.symm) c k
        = ∑ p : Fin r × Fin m, (x₀ p i * y₀ p j) * v₀ p k :=
            Equiv.sum_comp finProdFinEquiv.symm (fun p => (x₀ p i * y₀ p j) * v₀ p k)
      _ = ∑ a : Fin r, ∑ b : Fin m,
            ((if b = i then (1 : ℂ) else 0) * M a b j) * v a k := by
            simp [x₀, y₀, v₀, Fintype.sum_prod_type]
      _ = ∑ a : Fin r, M a i j * v a k := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [ite_mul]
  · rw [min_eq_right hnm.le]
    let x₀ : Fin r × Fin n → Fin m → ℂ := fun p i => M p.1 i p.2
    let y₀ : Fin r × Fin n → Fin n → ℂ := fun p j => if p.2 = j then 1 else 0
    let v₀ : Fin r × Fin n → ι → ℂ := fun p => v p.1
    refine ⟨x₀ ∘ finProdFinEquiv.symm, y₀ ∘ finProdFinEquiv.symm, v₀ ∘ finProdFinEquiv.symm,
      fun c => hv (finProdFinEquiv.symm c).1, fun i j k => ?_⟩
    rw [hT i j k]
    symm
    calc
      ∑ c : Fin (r * n),
          ((x₀ ∘ finProdFinEquiv.symm) c i * (y₀ ∘ finProdFinEquiv.symm) c j) *
            (v₀ ∘ finProdFinEquiv.symm) c k
        = ∑ p : Fin r × Fin n, (x₀ p i * y₀ p j) * v₀ p k :=
            Equiv.sum_comp finProdFinEquiv.symm (fun p => (x₀ p i * y₀ p j) * v₀ p k)
      _ = ∑ a : Fin r, ∑ b : Fin n,
            (M a i b * (if b = j then (1 : ℂ) else 0)) * v a k := by
            simp [x₀, y₀, v₀, Fintype.sum_prod_type]
      _ = ∑ a : Fin r, M a i j * v a k := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [mul_ite]

/-- Proves sharp tensor rank and border-rank comparison bounds `1` and `min(m, n)` under
merging two factors, along with sharpness witnesses via the `min(m, n) × min(m, n)` identity
slice whose determinant vanishes continuously on `Split m n r` for all `r < min(m, n)`. -/
theorem solution_main : type_of% @OMA.S_mo_292971.main := by
  intro m n s hm hn d hd
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have h1 := split_subset_merged m n r (OMA.S_mo_292971.atoms d)
    have h2 := merged_subset_split m n r (OMA.S_mo_292971.atoms d)
    exact ⟨h1, h2, closure_mono h1, closure_mono h2⟩
  · let T₁ : Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ := fun _ _ _ => 1
    refine ⟨T₁, ?_, ?_⟩
    · refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ => one_mem_atoms d, ?_⟩
      intro i j k
      simp [T₁]
    · have hsub0 : OMA.S_mo_292971.Merged m n 0 (OMA.S_mo_292971.atoms d) ⊆ {0} := by
        rintro T ⟨_, _, _, hT⟩
        rw [Set.mem_singleton_iff]
        ext i j k
        simp [hT i j k]
      have hcl0 : closure (OMA.S_mo_292971.Merged m n 0 (OMA.S_mo_292971.atoms d)) ⊆ {0} :=
        closure_minimal hsub0 isClosed_singleton
      intro hmem
      have hT1_zero : T₁ = 0 := hcl0 hmem
      have hval := congr_fun (congr_fun (congr_fun hT1_zero ⟨0, hm⟩) ⟨0, hn⟩) (fun t => ⟨0, hd t⟩)
      simp [T₁] at hval
  · let q := min m n
    let M₀ : Fin m → Fin n → ℂ := fun i j => if i.val = j.val then 1 else 0
    let T₀ : Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ := fun i j _ => M₀ i j
    refine ⟨T₀, ⟨fun _ => M₀, fun _ _ => 1, fun _ => one_mem_atoms d, fun i j k => by simp [T₀]⟩,
      ?_⟩
    intro r hr
    let k₀ : (t : Fin s) → Fin (d t) := fun t => ⟨0, hd t⟩
    let evalMat :
        (Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ) → Matrix (Fin q) (Fin q) ℂ :=
      fun T => Matrix.of fun i j =>
        T ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left m n)⟩
          ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right m n)⟩ k₀
    have heval_cont : Continuous evalMat :=
      continuous_matrix fun i j =>
        (continuous_apply k₀).comp ((continuous_apply _).comp (continuous_apply _))
    have hdet_cont : Continuous (fun T => (evalMat T).det) := heval_cont.matrix_det
    let S : Set (Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ) :=
      {T | (evalMat T).det = 0}
    have hS_closed : IsClosed S := isClosed_singleton.preimage hdet_cont
    have hsubS : OMA.S_mo_292971.Split m n r (OMA.S_mo_292971.atoms d) ⊆ S := by
      rintro T ⟨x, y, v, _, hT⟩
      let L : (Fin q → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
        { toFun := fun w a =>
            ∑ j : Fin q, y a ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right m n)⟩ * w j
          map_add' := fun w₁ w₂ => by
            ext a
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            ext a
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring }
      have hdim : Module.finrank ℂ (Fin r → ℂ) < Module.finrank ℂ (Fin q → ℂ) := by
        simp only [Module.finrank_fin_fun]
        exact hr
      have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
      have hw_ex : ∃ w : Fin q → ℂ, w ≠ 0 ∧ L w = 0 := by
        by_contra! hall
        apply hker
        rw [Submodule.eq_bot_iff]
        intro w hw
        by_contra hw0
        exact hall w hw0 (LinearMap.mem_ker.mp hw)
      obtain ⟨w, hw_ne, hLw⟩ := hw_ex
      have hmul : Matrix.mulVec (evalMat T) w = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, evalMat, Matrix.of_apply]
        simp_rw [hT ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left m n)⟩ _ k₀]
        calc
          ∑ j : Fin q,
              (∑ a : Fin r,
                (x a ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left m n)⟩ *
                  y a ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right m n)⟩) * v a k₀) * w j
            = ∑ j : Fin q, ∑ a : Fin r,
                (x a ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left m n)⟩ * v a k₀) *
                  (y a ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right m n)⟩ * w j) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  ring
          _ = ∑ a : Fin r,
                (x a ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left m n)⟩ * v a k₀) * (L w a) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [← Finset.mul_sum]
                  rfl
          _ = 0 := by
                  refine Finset.sum_eq_zero fun a _ => ?_
                  have ha0 : L w a = 0 := congr_fun hLw a
                  rw [ha0, mul_zero]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hmul⟩
    have hclS : closure (OMA.S_mo_292971.Split m n r (OMA.S_mo_292971.atoms d)) ⊆ S :=
      closure_minimal hsubS hS_closed
    intro hmem
    have hdet0 : (evalMat T₀).det = 0 := hclS hmem
    have heval1 : evalMat T₀ = (1 : Matrix (Fin q) (Fin q) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [evalMat, T₀, M₀]
      · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [evalMat, T₀, M₀, Matrix.one_apply_ne hij, hv]
    rw [heval1, Matrix.det_one] at hdet0
    exact one_ne_zero hdet0

end OMA.P_mo_292971

theorem OMA.solution : type_of% @OMA.S_mo_292971.main :=
  OMA.P_mo_292971.solution_main
