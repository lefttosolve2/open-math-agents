import OMAStatements.S_mo_292971

namespace OMA.P_mo_292971

open OMA.S_mo_292971 Finset Set

private lemma split_subset_merged (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    Split m n r P ⊆ Merged m n r P := by
  rintro T ⟨x, y, v, hv, hT⟩
  exact ⟨fun a i j => x a i * y a j, v, hv, hT⟩

private lemma merged_subset_split (m n r : ℕ) {ι : Type*} (P : Set (ι → ℂ)) :
    Merged m n r P ⊆ Split m n (r * min m n) P := by
  rintro T ⟨M, v, hv, hT⟩
  let e : Fin r × Fin (min m n) ≃ Fin (r * min m n) := finProdFinEquiv
  by_cases hmn : m ≤ n
  · have hm : min m n = m := Nat.min_eq_left hmn
    let x : Fin (r * min m n) → Fin m → ℂ := fun idx i =>
      let pq := e.symm idx
      if i.1 = pq.2.1 then 1 else 0
    let y : Fin (r * min m n) → Fin n → ℂ := fun idx j =>
      let pq := e.symm idx
      M pq.1 ⟨pq.2.1, by omega⟩ j
    let v' : Fin (r * min m n) → ι → ℂ := fun idx => v (e.symm idx).1
    refine ⟨x, y, v', fun idx => hv (e.symm idx).1, fun i j k => ?_⟩
    rw [hT i j k]
    rw [← e.sum_comp (fun idx => (x idx i * y idx j) * v' idx k)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [x, y, v', Equiv.symm_apply_apply]
    have hi : ∃ p : Fin (min m n), i.1 = p.1 := ⟨⟨i.1, by omega⟩, rfl⟩
    obtain ⟨p0, hp0⟩ := hi
    rw [Finset.sum_eq_single p0]
    · simp only [hp0, ↓reduceIte, one_mul]
      have : (⟨p0.1, by omega⟩ : Fin m) = i := Fin.ext hp0.symm
      rw [this]
    · intro p _ hne
      have hne' : i.1 ≠ p.1 := fun h => hne (Fin.ext (h.symm.trans hp0))
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ p0) h
  · have hn : min m n = n := Nat.min_eq_right (le_of_not_ge hmn)
    let x : Fin (r * min m n) → Fin m → ℂ := fun idx i =>
      let pq := e.symm idx
      M pq.1 i ⟨pq.2.1, by omega⟩
    let y : Fin (r * min m n) → Fin n → ℂ := fun idx j =>
      let pq := e.symm idx
      if j.1 = pq.2.1 then 1 else 0
    let v' : Fin (r * min m n) → ι → ℂ := fun idx => v (e.symm idx).1
    refine ⟨x, y, v', fun idx => hv (e.symm idx).1, fun i j k => ?_⟩
    rw [hT i j k]
    rw [← e.sum_comp (fun idx => (x idx i * y idx j) * v' idx k)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [x, y, v', Equiv.symm_apply_apply]
    let q0 : Fin (min m n) := ⟨j.1, by omega⟩
    rw [Finset.sum_eq_single q0]
    · simp only [q0, ↓reduceIte, mul_one]
    · intro q _ hne
      have hne' : j.1 ≠ q.1 := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ q0) h

private lemma det_eq_zero_of_factor {k r : ℕ} (hr : r < k)
    (A : Matrix (Fin k) (Fin r) ℂ) (B : Matrix (Fin r) (Fin k) ℂ) :
    (A * B).det = 0 := by
  have hlt : Module.finrank ℂ (Fin r → ℂ) < Module.finrank ℂ (Fin k → ℂ) := by
    simp [hr]
  have hker : LinearMap.ker (Matrix.toLin' B) ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (Matrix.toLin' B) := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw_mem
  have hABw : (A * B).mulVec w = 0 := by
    rw [← Matrix.mulVec_mulVec, hw_mem, Matrix.mulVec_zero]
  by_contra hdet
  have hunit : IsUnit (A * B).det := isUnit_iff_ne_zero.mpr hdet
  have h0 : w = 0 := by
    have := congrArg (fun v => (A * B)⁻¹.mulVec v) hABw
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  exact hw_ne h0

end OMA.P_mo_292971

theorem OMA.solution : type_of% @OMA.S_mo_292971.main := by
  intro m n s hm hn d hd
  let k0 : (t : Fin s) → Fin (d t) := fun t => ⟨0, hd t⟩
  have hone_atom : (fun (_ : (t : Fin s) → Fin (d t)) => (1 : ℂ)) ∈ OMA.S_mo_292971.atoms d :=
    ⟨fun _ _ => 1, fun _ => by simp⟩
  refine ⟨fun r => ?_, ?_, ?_⟩
  · have h1 := OMA.P_mo_292971.split_subset_merged m n r (OMA.S_mo_292971.atoms d)
    have h2 := OMA.P_mo_292971.merged_subset_split m n r (OMA.S_mo_292971.atoms d)
    exact ⟨h1, h2, closure_mono h1, closure_mono h2⟩
  · let T : Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ := fun _ _ _ => 1
    refine ⟨T, ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ => hone_atom, fun _ _ _ => by simp [T]⟩, ?_⟩
    have hM0 : OMA.S_mo_292971.Merged m n 0 (OMA.S_mo_292971.atoms d) ⊆ {0} := by
      rintro S ⟨_, _, _, hS⟩
      rw [Set.mem_singleton_iff]
      funext i j k
      simpa using hS i j k
    intro hT
    have hcl : closure (OMA.S_mo_292971.Merged m n 0 (OMA.S_mo_292971.atoms d)) ⊆ {0} :=
      closure_minimal hM0 isClosed_singleton
    have hT0 : T = 0 := Set.mem_singleton_iff.mp (hcl hT)
    have h10 : (1 : ℂ) = 0 := congrFun (congrFun (congrFun hT0 ⟨0, hm⟩) ⟨0, hn⟩) k0
    exact one_ne_zero h10
  · let T : Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ :=
      fun i j _ => if i.1 = j.1 then 1 else 0
    refine ⟨T, ⟨fun _ i j => if i.1 = j.1 then 1 else 0, fun _ _ => 1, fun _ => hone_atom,
      fun i j k => by simp [T]⟩, fun r hr hT => ?_⟩
    let k := min m n
    let Φ : (Fin m → Fin n → ((t : Fin s) → Fin (d t)) → ℂ) → Matrix (Fin k) (Fin k) ℂ :=
      fun S p q => S ⟨p.1, lt_of_lt_of_le p.2 (Nat.min_le_left m n)⟩
                     ⟨q.1, lt_of_lt_of_le q.2 (Nat.min_le_right m n)⟩ k0
    have hcont : Continuous (fun S => (Φ S).det) := by
      have hΦ : Continuous Φ := continuous_pi fun p => continuous_pi fun q => by
        dsimp [Φ]; fun_prop
      exact hΦ.matrix_det
    have hzero_on : ∀ S ∈ OMA.S_mo_292971.Split m n r (OMA.S_mo_292971.atoms d), (Φ S).det = 0 := by
      rintro S ⟨x, y, v, _, hS⟩
      let A : Matrix (Fin k) (Fin r) ℂ :=
        Matrix.of fun p a => x a ⟨p.1, lt_of_lt_of_le p.2 (Nat.min_le_left m n)⟩ * v a k0
      let B : Matrix (Fin r) (Fin k) ℂ :=
        Matrix.of fun a q => y a ⟨q.1, lt_of_lt_of_le q.2 (Nat.min_le_right m n)⟩
      have hAB : Φ S = A * B := by
        ext p q
        simp only [Φ, A, B, Matrix.mul_apply, Matrix.of_apply]
        rw [hS]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hAB]
      exact OMA.P_mo_292971.det_eq_zero_of_factor hr A B
    have hcl_zero : closure (OMA.S_mo_292971.Split m n r (OMA.S_mo_292971.atoms d)) ⊆
        {S | (Φ S).det = 0} :=
      closure_minimal hzero_on (isClosed_eq hcont continuous_const)
    have hdet0 : (Φ T).det = 0 := hcl_zero hT
    have hΦT : Φ T = 1 := by
      ext p q
      simp only [Φ, T, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : p.1 ≠ q.1 := fun h => hpq (Fin.ext h)
        simp [hpq, hne]
    rw [hΦT, Matrix.det_one] at hdet0
    exact one_ne_zero hdet0
