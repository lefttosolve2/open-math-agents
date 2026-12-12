import OMAStatements.S_mo_135303
import Mathlib.Tactic
/-- Expand d and σ through sums/products with the parity-DGA axioms, then noncomm_ring; derivation power rule by induction. -/
theorem OMA.solution : type_of% @OMA.S_mo_135303.main := by
  open OMA.S_mo_135303 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ d σ hD a b ha hda hb hdb
    have s33 : ∀ x y : R, superComm 3 3 x y = x * y + y * x := by
      intros; simp [superComm]
    have s35 : ∀ x y : R, superComm 3 5 x y = x * y + y * x := by
      intros; simp [superComm]
    obtain ⟨dadd, σ1, σadd, σmul, σσ, dσ, dd, dmul⟩ := hD
    have dneg : ∀ x, d (-x) = -d x := fun x => map_neg (AddMonoidHom.mk' d dadd) x
    have dsub : ∀ x y, d (x - y) = d x - d y := fun x y => map_sub (AddMonoidHom.mk' d dadd) x y
    have σneg : ∀ x, σ (-x) = -σ x := fun x => map_neg (AddMonoidHom.mk' σ σadd) x
    have σsub : ∀ x y, σ (x - y) = σ x - σ y := fun x y => map_sub (AddMonoidHom.mk' σ σadd) x y
    have σd : ∀ x, σ (d x) = -d (σ x) := by
      intro x; rw [dσ, neg_neg]
    rw [s33] at hdb
    simp only [masseyCube, masseyTriple, s35, s33]
    refine ⟨?_, ?_, fun b' hb' => ?_, fun w hw => ?_⟩
    · simp only [dadd, dmul, hda, hdb, ha, hb]
      noncomm_ring
    · rw [ha]; noncomm_ring
    · refine ⟨by noncomm_ring, ?_⟩
      rw [dsub, hb', hdb, sub_self]
    · try simp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [σadd, σd, hw, ha]; abel
      · simp only [dadd, dd, hda, add_zero]
      · simp only [two_mul, σadd, σsub, σmul, σd, hw, ha, hb]; noncomm_ring
      · simp only [two_mul, dadd, dsub, dmul, σadd, σsub, σmul, σd, hw, ha, hb, hda, hdb, dd]
        noncomm_ring
      · simp only [two_mul, dadd, dsub, dmul, σadd, σsub, σmul, σd, hw, ha, hb, hda, hdb, dd]
        noncomm_ring
  · intro R _ d σ hD x y z u v hx hy hz hu hv
    obtain ⟨dadd, σ1, σadd, σmul, σσ, dσ, dd, dmul⟩ := hD
    have dneg : ∀ x, d (-x) = -d x := fun x => map_neg (AddMonoidHom.mk' d dadd) x
    have dsub : ∀ x y, d (x - y) = d x - d y := fun x y => map_sub (AddMonoidHom.mk' d dadd) x y
    have σ0 : σ 0 = 0 := map_zero (AddMonoidHom.mk' σ σadd)
    have σneg : ∀ x, σ (-x) = -σ x := fun x => map_neg (AddMonoidHom.mk' σ σadd) x
    simp only [masseyTriple]
    refine ⟨?_, fun u' v' hu' hv' => ?_, fun w => ?_, fun hσu w => ?_⟩
    · simp only [dsub, dmul, dσ, σσ, hx, hv, hu, hz, σ0, neg_zero]
      noncomm_ring
    · refine ⟨by noncomm_ring, by rw [dsub, hu', hu, sub_self], by rw [dsub, hv', hv, sub_self]⟩
    · refine ⟨?_, ?_⟩
      · simp only [dadd, dmul, hu, hy]; noncomm_ring
      · simp only [dmul, σadd, σσ, dσ, hv]; noncomm_ring
    · refine ⟨?_, ?_⟩
      · simp only [dadd, dmul, dσ, hv, hy, σ0, neg_zero, σσ]; noncomm_ring
      · simp only [dmul, dσ, σσ, hu, σmul]; noncomm_ring
  · intro R _
    refine ⟨fun x y z => ?_, fun d σ hD x y hx hy => ?_⟩
    · simp only [superComm]; norm_num; noncomm_ring
    · obtain ⟨dadd, σ1, σadd, σmul, σσ, dσ, dd, dmul⟩ := hD
      have dsub : ∀ x y, d (x - y) = d x - d y := fun x y => map_sub (AddMonoidHom.mk' d dadd) x y
      simp only [superComm]; norm_num
      simp only [dadd, dmul, hx, hy]; noncomm_ring
  · intro R _ d₃ hD t u htu
    obtain ⟨dadd, dmul⟩ := hD
    have key : ∀ k : ℕ, d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
      intro k
      induction k with
      | zero => simp [htu]
      | succ n ih =>
        rw [pow_succ, dmul, ih, htu]; push_cast; ring
    refine ⟨key, fun {M} _ d₅ h5 k => ?_⟩
    rw [← map_nsmul, nsmul_eq_mul, ← mul_assoc, ← key, h5]
