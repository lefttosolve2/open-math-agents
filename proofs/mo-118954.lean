import OMAStatements.S_mo_118954

open Matrix Polynomial UniqueFactorizationMonoid
open OMA.S_mo_118954

private theorem pencil_eval {n : ℕ} (A B D : Mat n) (z : ℂ) :
    (determinantPoly A B D).eval z = (A + z • B + z^2 • D).det := by
  change (evalRingHom z) (determinantPoly A B D) = _
  rw [determinantPoly, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply, smul_eq_mul]
  ring

private theorem radical_root_count (p : ℂ[X]) (hp : p ≠ 0) :
    ∃ s : Finset ℂ, s.card = (radical p).natDegree ∧ ∀ z, z ∈ s ↔ p.eval z = 0 := by
  classical
  refine ⟨(radical p).roots.toFinset, ?_, fun z => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup, (IsAlgClosed.splits (radical p)).natDegree_eq_card_roots]
    exact nodup_roots (PerfectField.separable_iff_squarefree.mpr (squarefree_radical))
  · rw [Multiset.mem_toFinset, mem_roots radical_ne_zero]
    simpa only [dvd_iff_isRoot, IsRoot.def] using
      (dvd_radical_iff_of_irreducible (irreducible_X_sub_C z) hp)

theorem OMA.solution : type_of% @OMA.S_mo_118954.main := by
  classical
  intro n k A B D
  have hkernel (z : ℂ) :
      (∃ x : Fin n → ℂ, x ≠ 0 ∧ (A + z • B + z^2 • D) *ᵥ x = 0) ↔
      (determinantPoly A B D).eval z = 0 := by
    rw [Matrix.exists_mulVec_eq_zero_iff, pencil_eval]
  simp_rw [hkernel]
  constructor
  · rintro ⟨s, hs, hmem⟩
    have hp : determinantPoly A B D ≠ 0 := by
      intro hzero
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset s
      exact hz ((hmem z).2 (by simp [hzero]))
    obtain ⟨r, hr, hroot⟩ := radical_root_count _ hp
    have hsr : s = r := Finset.ext fun z => (hmem z).trans (hroot z).symm
    exact ⟨hp, hr.symm.trans (hsr ▸ hs)⟩
  · rintro ⟨hp, hk⟩
    obtain ⟨s, hs, hmem⟩ := radical_root_count _ hp
    exact ⟨s, hs.trans hk, hmem⟩
