import OMAStatements.S_mo_381450

namespace OMA.P_mo_381450

open OMA.S_mo_381450

-- ============================================================================
-- Section 1: Block Matrix Stabilization, Determinants, and Surjectivity
-- ============================================================================

section BlockStabilizer

private theorem stab_iff {R : Type} [CommRing R] (k r s : Nat)
    (g : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) R)
    (g' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) R) (lam : Rˣ) :
    (g * JBlock R k r s * g'.transpose = (lam : R) • JBlock R k r s) ↔
    (g.toBlocks₂₁ = 0 ∧ g'.toBlocks₂₁ = 0 ∧
     g.toBlocks₁₁ * g'.toBlocks₁₁.transpose = (lam : R) • (1 : Matrix (Fin k) (Fin k) R)) := by
  have hmul : g * JBlock R k r s * g'.transpose =
      Matrix.fromBlocks
        (g.toBlocks₁₁ * g'.toBlocks₁₁.transpose)
        (g.toBlocks₁₁ * g'.toBlocks₂₁.transpose)
        (g.toBlocks₂₁ * g'.toBlocks₁₁.transpose)
        (g.toBlocks₂₁ * g'.toBlocks₂₁.transpose) := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks g, ← Matrix.fromBlocks_toBlocks g']
    unfold JBlock
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hrhs : (lam : R) • JBlock R k r s =
      Matrix.fromBlocks ((lam : R) • (1 : Matrix (Fin k) (Fin k) R)) 0 0 0 := by
    unfold JBlock
    simp only [Matrix.fromBlocks_smul, smul_zero]
  rw [hmul, hrhs, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨h11, h12, h21, _⟩
    have hinv_r : g.toBlocks₁₁ * (((lam⁻¹ : Rˣ) : R) • g'.toBlocks₁₁.transpose) = 1 := by
      rw [Matrix.mul_smul, h11, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    have hinv_l : (((lam⁻¹ : Rˣ) : R) • g'.toBlocks₁₁.transpose) * g.toBlocks₁₁ = 1 := by
      set A := g.toBlocks₁₁
      set B := ((lam⁻¹ : Rˣ) : R) • g'.toBlocks₁₁.transpose
      have hdet : B.det * A.det = 1 := by
        rw [mul_comm, ← Matrix.det_mul, hinv_r, Matrix.det_one]
      have hB'A : (B.det • A.adjugate) * A = 1 := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet, one_smul]
      have hB'eq : B.det • A.adjugate = B := by
        calc B.det • A.adjugate = (B.det • A.adjugate) * 1 := (Matrix.mul_one _).symm
          _ = (B.det • A.adjugate) * (A * B) := by rw [hinv_r]
          _ = ((B.det • A.adjugate) * A) * B := by rw [Matrix.mul_assoc]
          _ = B := by rw [hB'A, Matrix.one_mul]
      rw [← hB'eq]
      exact hB'A
    have hC'T : g'.toBlocks₂₁.transpose = 0 := by
      calc g'.toBlocks₂₁.transpose
          = 1 * g'.toBlocks₂₁.transpose := (Matrix.one_mul _).symm
        _ = ((((lam⁻¹ : Rˣ) : R) • g'.toBlocks₁₁.transpose) * g.toBlocks₁₁) * g'.toBlocks₂₁.transpose := by
            rw [hinv_l]
        _ = (((lam⁻¹ : Rˣ) : R) • g'.toBlocks₁₁.transpose) * (g.toBlocks₁₁ * g'.toBlocks₂₁.transpose) := by
            rw [Matrix.mul_assoc]
        _ = 0 := by rw [h12, Matrix.mul_zero]
    have hC' : g'.toBlocks₂₁ = 0 := by
      rw [← Matrix.transpose_transpose g'.toBlocks₂₁, hC'T, Matrix.transpose_zero]
    have hC : g.toBlocks₂₁ = 0 := by
      calc g.toBlocks₂₁
          = g.toBlocks₂₁ * 1 := (Matrix.mul_one _).symm
        _ = g.toBlocks₂₁ * (g'.toBlocks₁₁.transpose * (((lam⁻¹ : Rˣ) : R) • g.toBlocks₁₁)) := by
            rw [Matrix.mul_smul, ← Matrix.smul_mul, hinv_l]
        _ = (g.toBlocks₂₁ * g'.toBlocks₁₁.transpose) * (((lam⁻¹ : Rˣ) : R) • g.toBlocks₁₁) := by
            rw [Matrix.mul_assoc]
        _ = 0 := by rw [h21, Matrix.zero_mul]
    exact ⟨hC, hC', h11⟩
  · rintro ⟨hC, hC', h11⟩
    refine ⟨h11, ?_, ?_, ?_⟩
    · rw [hC', Matrix.transpose_zero, Matrix.mul_zero]
    · rw [hC, Matrix.zero_mul]
    · rw [hC, Matrix.zero_mul]

private theorem stab_det_rels {R : Type} [CommRing R] {k r s : Nat} (h : StabH R k r s) :
    h.g.toBlocks₁₁.det * h.g.toBlocks₂₂.det = 1 ∧
    h.g'.toBlocks₁₁.det * h.g'.toBlocks₂₂.det = 1 ∧
    h.g.toBlocks₁₁.det * h.g'.toBlocks₁₁.det = (h.lam : R) ^ k ∧
    (r = 0 → h.g.toBlocks₂₂.det = 1 ∧ h.g.toBlocks₁₁.det = 1) ∧
    (s = 0 → h.g'.toBlocks₂₂.det = 1 ∧ h.g'.toBlocks₁₁.det = 1) ∧
    (r = 0 → s = 0 → (h.lam : R) ^ k = 1) := by
  have hblocks := (stab_iff k r s h.g h.g' h.lam).1 h.stab_eq
  rcases hblocks with ⟨hC, hC', hAA'⟩
  have hdet_g : h.g.toBlocks₁₁.det * h.g.toBlocks₂₂.det = 1 := by
    have hg : h.g = Matrix.fromBlocks h.g.toBlocks₁₁ h.g.toBlocks₁₂ 0 h.g.toBlocks₂₂ := by
      rw [← hC, Matrix.fromBlocks_toBlocks]
    have h1 := h.det_g
    rw [hg, Matrix.det_fromBlocks_zero₂₁] at h1
    exact h1
  have hdet_g' : h.g'.toBlocks₁₁.det * h.g'.toBlocks₂₂.det = 1 := by
    have hg' : h.g' = Matrix.fromBlocks h.g'.toBlocks₁₁ h.g'.toBlocks₁₂ 0 h.g'.toBlocks₂₂ := by
      rw [← hC', Matrix.fromBlocks_toBlocks]
    have h1 := h.det_g'
    rw [hg', Matrix.det_fromBlocks_zero₂₁] at h1
    exact h1
  have hdet_AA' : h.g.toBlocks₁₁.det * h.g'.toBlocks₁₁.det = (h.lam : R) ^ k := by
    have h1 := congrArg Matrix.det hAA'
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one,
        Fintype.card_fin, mul_one] at h1
    exact h1
  have hr0 : r = 0 → h.g.toBlocks₂₂.det = 1 ∧ h.g.toBlocks₁₁.det = 1 := by
    rintro rfl
    have hD : h.g.toBlocks₂₂.det = 1 := Matrix.det_isEmpty
    refine ⟨hD, ?_⟩
    rw [hD, mul_one] at hdet_g
    exact hdet_g
  have hs0 : s = 0 → h.g'.toBlocks₂₂.det = 1 ∧ h.g'.toBlocks₁₁.det = 1 := by
    rintro rfl
    have hD' : h.g'.toBlocks₂₂.det = 1 := Matrix.det_isEmpty
    refine ⟨hD', ?_⟩
    rw [hD', mul_one] at hdet_g'
    exact hdet_g'
  refine ⟨hdet_g, hdet_g', hdet_AA', hr0, hs0, fun hr hs => ?_⟩
  rw [(hr0 hr).2, (hs0 hs).2, one_mul] at hdet_AA'
  exact hdet_AA'.symm

private theorem prod_diag_single {R : Type} [CommRing R] {m : Nat} (hm : 1 ≤ m) (c : R) :
    (∏ i : Fin m, if i.val = 0 then c else 1) = c := by
  have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  rw [Finset.prod_eq_single ⟨0, by omega⟩]
  · simp only [ite_true]
  · intro b _ hne
    have hv : b.val ≠ 0 := fun h => hne (Fin.ext h)
    rw [if_neg hv]
  · intro h; exact False.elim (h h0)

private theorem prod_diag_scaled {R : Type} [CommRing R] {m : Nat} (hm : 1 ≤ m) (a b : R) :
    (∏ i : Fin m, if i.val = 0 then a else b) = a * b ^ (m - 1) := by
  have h0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase Finset.univ _ h0]
  simp only [ite_true]
  congr 1
  have hconst : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m),
      (if i.val = 0 then a else b) = b := by
    intro i hi
    have hne : i ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hi
    rw [if_neg (fun h => hne (Fin.ext h))]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem h0,
      Finset.card_univ, Fintype.card_fin]

private theorem stab_surj {R : Type} [CommRing R] {k r s : Nat} (hk : 1 ≤ k)
    (uA uA' lam uD uD' : Rˣ)
    (hAD : uA * uD = 1) (hA'D' : uA' * uD' = 1) (hAA' : uA * uA' = lam ^ k)
    (hr0 : r = 0 → uD = 1) (hs0 : s = 0 → uD' = 1) :
    ∃ h : StabH R k r s,
      h.lam = lam ∧
      h.g.toBlocks₁₁.det = (uA : R) ∧ h.g'.toBlocks₁₁.det = (uA' : R) ∧
      h.g.toBlocks₂₂.det = (uD : R) ∧ h.g'.toBlocks₂₂.det = (uD' : R) := by
  let A : Matrix (Fin k) (Fin k) R := Matrix.diagonal (fun i => if i.val = 0 then (uA : R) else 1)
  let A' : Matrix (Fin k) (Fin k) R :=
    Matrix.diagonal (fun i => if i.val = 0 then ((lam * uA⁻¹ : Rˣ) : R) else (lam : R))
  let D : Matrix (Fin r) (Fin r) R := Matrix.diagonal (fun i => if i.val = 0 then (uD : R) else 1)
  let D' : Matrix (Fin s) (Fin s) R := Matrix.diagonal (fun i => if i.val = 0 then (uD' : R) else 1)
  let g : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) R := Matrix.fromBlocks A 0 0 D
  let g' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) R := Matrix.fromBlocks A' 0 0 D'
  have hdetA : A.det = (uA : R) := by
    rw [Matrix.det_diagonal]
    exact prod_diag_single hk (uA : R)
  have hdetA' : A'.det = (uA' : R) := by
    rw [Matrix.det_diagonal, prod_diag_scaled hk]
    have hpow : (lam : R) * (uA⁻¹ : Rˣ) * (lam : R) ^ (k - 1) = (lam : R) ^ k * (uA⁻¹ : Rˣ) := by
      have hk1 : 1 + (k - 1) = k := by omega
      calc (lam : R) * (uA⁻¹ : Rˣ) * (lam : R) ^ (k - 1)
          = ((lam : R) ^ 1 * (lam : R) ^ (k - 1)) * (uA⁻¹ : Rˣ) := by ring
        _ = (lam : R) ^ (1 + (k - 1)) * (uA⁻¹ : Rˣ) := by rw [← pow_add]
        _ = (lam : R) ^ k * (uA⁻¹ : Rˣ) := by rw [hk1]
    rw [Units.val_mul, hpow]
    have h1 : (lam : R) ^ k = (uA : R) * (uA' : R) := by
      have := congrArg Units.val hAA'
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using this.symm
    rw [h1, mul_assoc, mul_comm (uA' : R), ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul]
  have hdetD : D.det = (uD : R) := by
    cases r with
    | zero =>
        rw [hr0 rfl, Units.val_one]
        exact Matrix.det_isEmpty
    | succ r' =>
        rw [Matrix.det_diagonal]
        exact prod_diag_single (by omega) (uD : R)
  have hdetD' : D'.det = (uD' : R) := by
    cases s with
    | zero =>
        rw [hs0 rfl, Units.val_one]
        exact Matrix.det_isEmpty
    | succ s' =>
        rw [Matrix.det_diagonal]
        exact prod_diag_single (by omega) (uD' : R)
  have hdet_g : g.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, hdetA, hdetD, ← Units.val_mul, hAD, Units.val_one]
  have hdet_g' : g'.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, hdetA', hdetD', ← Units.val_mul, hA'D', Units.val_one]
  have hAA'_mul : A * A'.transpose = (lam : R) • (1 : Matrix (Fin k) (Fin k) R) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hij hi
    · rw [Units.val_mul, mul_comm (lam : R), ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, one_mul, mul_one]
    · rw [one_mul, mul_one]
    · rw [mul_zero]
  have hstab : g * JBlock R k r s * g'.transpose = (lam : R) • JBlock R k r s := by
    rw [stab_iff]
    exact ⟨rfl, rfl, hAA'_mul⟩
  refine ⟨⟨g, g', lam, hdet_g, hdet_g', hstab⟩, rfl, hdetA, hdetA', hdetD, hdetD'⟩

end BlockStabilizer

-- ============================================================================
-- Section 2: Cyclic Group Ring Z[t]/(t^k - 1) for Exact k-Torsion Witness
-- ============================================================================

section CyclicRingWitness

private structure CyclicRing (k : Nat) where
  coeff : Fin k → Int

private theorem cyclicRing_ext {k : Nat} {a b : CyclicRing k} (h : ∀ i, a.coeff i = b.coeff i) : a = b := by
  cases a; cases b; congr; exact funext h

private def cycZero (k : Nat) : CyclicRing k := ⟨fun _ => 0⟩

private def cycOne (k : Nat) : CyclicRing k := ⟨fun i => if i.val = 0 then 1 else 0⟩

private def cycAdd {k : Nat} (a b : CyclicRing k) : CyclicRing k := ⟨fun i => a.coeff i + b.coeff i⟩

private def cycNeg {k : Nat} (a : CyclicRing k) : CyclicRing k := ⟨fun i => -a.coeff i⟩

private def cycMul {k : Nat} (a b : CyclicRing k) : CyclicRing k :=
  ⟨fun i => ∑ j : Fin k, a.coeff j *
    b.coeff ⟨(i.val + k - j.val) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩⟩

private theorem cyc_sub_mod {k : Nat} (i j : Fin k) :
    ((i.val + k - j.val) % k + j.val) % k = i.val := by
  have hi := i.isLt
  have hj := j.isLt
  have h1 : (i.val + k - j.val) + j.val = i.val + k := by omega
  rw [Nat.mod_add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem cycMul_comm {k : Nat} (a b : CyclicRing k) : cycMul a b = cycMul b a := by
  apply cyclicRing_ext; intro i
  change ∑ j : Fin k, a.coeff j *
      b.coeff ⟨(i.val + k - j.val) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ =
    ∑ j : Fin k, b.coeff j *
      a.coeff ⟨(i.val + k - j.val) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  let f : Fin k → Fin k := fun j =>
    ⟨(i.val + k - j.val) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  have hf_inv : ∀ j : Fin k, f (f j) = j := fun j => by
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    change (i.val + k - (i.val + k - j.val) % k) % k = j.val
    rcases Decidable.em (j.val ≤ i.val) with hle | hgt
    · have hm : (i.val + k - j.val) % k = i.val - j.val := by
        have : i.val + k - j.val = (i.val - j.val) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      have : i.val + k - (i.val - j.val) = j.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hm : (i.val + k - j.val) % k = i.val + k - j.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have : i.val + k - (i.val + k - j.val) = j.val := by omega
      rw [this, Nat.mod_eq_of_lt hj]
  refine Fintype.sum_equiv ⟨f, f, hf_inv, hf_inv⟩ _ _ (fun j => ?_)
  change a.coeff j * b.coeff (f j) = b.coeff (f j) * a.coeff (f (f j))
  rw [hf_inv j, mul_comm]

private theorem cycMul_assoc {k : Nat} (a b c : CyclicRing k) :
    cycMul (cycMul a b) c = cycMul a (cycMul b c) := by
  apply cyclicRing_ext; intro i
  have hi := i.isLt
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  change ∑ j : Fin k, (∑ r : Fin k, a.coeff r *
      b.coeff ⟨(j.val + k - r.val) % k, Nat.mod_lt _ hk⟩) *
      c.coeff ⟨(i.val + k - j.val) % k, Nat.mod_lt _ hk⟩ =
    ∑ r : Fin k, a.coeff r * (∑ l : Fin k, b.coeff l *
      c.coeff ⟨((i.val + k - r.val) % k + k - l.val) % k, Nat.mod_lt _ hk⟩)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  let g : Fin k → Fin k := fun j =>
    ⟨(j.val + k - r.val) % k, Nat.mod_lt _ hk⟩
  let gInv : Fin k → Fin k := fun l =>
    ⟨(l.val + r.val) % k, Nat.mod_lt _ hk⟩
  have hfg : ∀ j : Fin k, gInv (g j) = j := fun j => Fin.ext (cyc_sub_mod j r)
  have hgf : ∀ l : Fin k, g (gInv l) = l := fun l => by
    apply Fin.ext
    have hl := l.isLt
    have hr := r.isLt
    change ((l.val + r.val) % k + k - r.val) % k = l.val
    rcases Decidable.em (l.val + r.val < k) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
      have : l.val + r.val + k - r.val = l.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
    · have hm : (l.val + r.val) % k = l.val + r.val - k := by
        have hlr : l.val + r.val = (l.val + r.val - k) + k := by omega
        conv_lhs => rw [hlr]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      have : l.val + r.val - k + k - r.val = l.val := by omega
      rw [this, Nat.mod_eq_of_lt hl]
  refine Fintype.sum_equiv ⟨g, gInv, hfg, hgf⟩ _ _ (fun j => ?_)
  rw [mul_assoc]
  congr 1
  congr 1
  apply congrArg c.coeff
  apply Fin.ext
  have hj := j.isLt
  have hr := r.isLt
  change (i.val + k - j.val) % k = ((i.val + k - r.val) % k + k - (j.val + k - r.val) % k) % k
  have hmod : ((((i.val + k - r.val) % k + k - (j.val + k - r.val) % k) % k : Nat) : Int) =
      (((i.val + k - j.val) % k : Nat) : Int) := by
    have ha : (((i.val + k - r.val) % k : Nat) : Int) % (k : Int) = ((i.val : Int) - (r.val : Int)) % (k : Int) := by
      have : ((i.val + k - r.val : Nat) : Int) = (i.val : Int) - (r.val : Int) + (k : Int) := by omega
      rw [Int.natCast_emod, this, Int.add_emod_right, Int.emod_emod]
    have hb : (((j.val + k - r.val) % k : Nat) : Int) % (k : Int) = ((j.val : Int) - (r.val : Int)) % (k : Int) := by
      have : ((j.val + k - r.val : Nat) : Int) = (j.val : Int) - (r.val : Int) + (k : Int) := by omega
      rw [Int.natCast_emod, this, Int.add_emod_right, Int.emod_emod]
    have hc : (((i.val + k - r.val) % k + k - (j.val + k - r.val) % k : Nat) : Int) =
        (((i.val + k - r.val) % k : Nat) : Int) - (((j.val + k - r.val) % k : Nat) : Int) + (k : Int) := by
      have hlt2 : (j.val + k - r.val) % k < k := Nat.mod_lt _ hk
      omega
    have hd : ((i.val + k - j.val : Nat) : Int) = (i.val : Int) - (j.val : Int) + (k : Int) := by omega
    rw [Int.natCast_emod, Int.natCast_emod, hc, hd, Int.add_emod_right, Int.add_emod_right]
    rw [Int.sub_emod, ha, hb, ← Int.sub_emod]
    congr 1
    omega
  exact Int.ofNat.inj hmod.symm

private theorem cycOne_mul {k : Nat} (a : CyclicRing k) : cycMul (cycOne k) a = a := by
  apply cyclicRing_ext; intro i
  change ∑ j : Fin k, (if j.val = 0 then (1 : Int) else 0) *
      a.coeff ⟨(i.val + k - j.val) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ = a.coeff i
  have h0 : (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.sum_eq_single ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩]
  · simp only [ite_true, one_mul, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt, Fin.eta]
  · intro j _ hne
    rw [if_neg (fun h => hne (Fin.ext h)), zero_mul]
  · intro h; exact False.elim (h h0)

local instance cyclicCommRing (k : Nat) : CommRing (CyclicRing k) where
  add := cycAdd
  add_assoc := fun a b c => cyclicRing_ext (fun i => add_assoc (a.coeff i) (b.coeff i) (c.coeff i))
  zero := cycZero k
  zero_add := fun a => cyclicRing_ext (fun i => zero_add (a.coeff i))
  add_zero := fun a => cyclicRing_ext (fun i => add_zero (a.coeff i))
  nsmul := fun n a => ⟨fun i => (n : Int) * a.coeff i⟩
  nsmul_zero := fun a => cyclicRing_ext (fun i => by change ((0 : Nat) : Int) * a.coeff i = 0; simp)
  nsmul_succ := fun n a => cyclicRing_ext (fun i => by
    change ((n + 1 : Nat) : Int) * a.coeff i = (n : Int) * a.coeff i + a.coeff i
    push_cast; ring)
  neg := cycNeg
  zsmul := fun n a => ⟨fun i => n * a.coeff i⟩
  zsmul_zero' := fun a => cyclicRing_ext (fun i => by change (0 : Int) * a.coeff i = 0; simp)
  zsmul_succ' := fun n a => cyclicRing_ext (fun i => by
    change ((n.succ : Nat) : Int) * a.coeff i = (n : Int) * a.coeff i + a.coeff i
    push_cast; ring)
  zsmul_neg' := fun n a => cyclicRing_ext (fun i => by
    change Int.negSucc n * a.coeff i = -(((n.succ : Nat) : Int) * a.coeff i)
    rw [Int.negSucc_eq]
    push_cast; ring)
  neg_add_cancel := fun a => cyclicRing_ext (fun i => neg_add_cancel (a.coeff i))
  add_comm := fun a b => cyclicRing_ext (fun i => add_comm (a.coeff i) (b.coeff i))
  mul := cycMul
  left_distrib := fun a b c => cyclicRing_ext (fun i => by
    change ∑ j : Fin k, a.coeff j * (b.coeff _ + c.coeff _) =
      (∑ j : Fin k, a.coeff j * b.coeff _) + (∑ j : Fin k, a.coeff j * c.coeff _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => mul_add _ _ _))
  right_distrib := fun a b c => cyclicRing_ext (fun i => by
    change ∑ j : Fin k, (a.coeff j + b.coeff j) * c.coeff _ =
      (∑ j : Fin k, a.coeff j * c.coeff _) + (∑ j : Fin k, b.coeff j * c.coeff _)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => add_mul _ _ _))
  zero_mul := fun a => cyclicRing_ext (fun i => by
    change ∑ j : Fin k, (0 : Int) * a.coeff _ = 0
    exact Finset.sum_eq_zero (fun j _ => zero_mul _))
  mul_zero := fun a => cyclicRing_ext (fun i => by
    change ∑ j : Fin k, a.coeff j * (0 : Int) = 0
    exact Finset.sum_eq_zero (fun j _ => mul_zero _))
  mul_assoc := cycMul_assoc
  one := cycOne k
  one_mul := cycOne_mul
  mul_one := fun a => (cycMul_comm a (cycOne k)).trans (cycOne_mul a)
  mul_comm := cycMul_comm

private def cycBasis (k : Nat) (n : Nat) : CyclicRing k :=
  ⟨fun i => if i.val = n % k then 1 else 0⟩

private theorem cycMul_basis {k : Nat} (hk : 1 ≤ k) (m n : Nat) :
    cycMul (cycBasis k m) (cycBasis k n) = cycBasis k (m + n) := by
  apply cyclicRing_ext; intro i
  change ∑ j : Fin k, (if j.val = m % k then (1 : Int) else 0) *
      (if (i.val + k - j.val) % k = n % k then (1 : Int) else 0) =
    if i.val = (m + n) % k then (1 : Int) else 0
  have hkpos : 0 < k := by omega
  let j0 : Fin k := ⟨m % k, Nat.mod_lt m hkpos⟩
  rw [Finset.sum_eq_single j0]
  · simp only [j0, ite_true, one_mul]
    rcases Decidable.em (i.val = (m + n) % k) with h | h
    · rw [if_pos h, if_pos]
      have h1 : (i.val + k - m % k) % k = n % k := by
        have hi := i.isLt
        have hm : m % k < k := Nat.mod_lt m hkpos
        have hmod : (((i.val + k - m % k) % k : Nat) : Int) = ((n % k : Nat) : Int) := by
          have hc : ((i.val + k - m % k : Nat) : Int) = (i.val : Int) - (m % k : Int) + (k : Int) := by omega
          rw [Int.natCast_emod, hc, Int.add_emod_right, h, Int.natCast_emod, Int.natCast_emod]
          rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod, Nat.cast_add]
          have hmn : ((m : Int) + (n : Int)) - (m : Int) = (n : Int) := by omega
          rw [hmn, ← Int.natCast_emod]
        exact Int.ofNat.inj hmod
      exact h1
    · rw [if_neg h, if_neg]
      intro h1
      apply h
      have h2 := cyc_sub_mod i j0
      change ((i.val + k - m % k) % k + m % k) % k = i.val at h2
      rw [h1, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_comm] at h2
      exact h2.symm
  · intro j _ hne
    rw [if_neg (fun h => hne (Fin.ext h)), zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem cyc_basis_pow {k : Nat} (hk : 1 ≤ k) (n : Nat) :
    (cycBasis k 1) ^ n = cycBasis k n := by
  induction n with
  | zero =>
      change cycOne k = cycBasis k 0
      apply cyclicRing_ext; intro i
      change (if i.val = 0 then (1 : Int) else 0) = (if i.val = 0 % k then (1 : Int) else 0)
      rw [Nat.zero_mod]
  | succ n ih =>
      rw [pow_succ, ih]
      exact cycMul_basis hk n 1

private theorem exists_exact_order_ring (k : Nat) (hk : 1 ≤ k) :
    ∃ (R : Type) (_ : CommRing R) (t : Rˣ),
      t ^ k = 1 ∧ ∀ m : Int, t ^ m = 1 → (k : Int) ∣ m := by
  let tVal : CyclicRing k := cycBasis k 1
  let tInv : CyclicRing k := cycBasis k (k - 1)
  have hmul : tVal * tInv = 1 := by
    change cycMul (cycBasis k 1) (cycBasis k (k - 1)) = cycOne k
    rw [cycMul_basis hk 1 (k - 1)]
    have hk1 : 1 + (k - 1) = k := by omega
    rw [hk1]
    apply cyclicRing_ext; intro i
    change (if i.val = k % k then (1 : Int) else 0) = (if i.val = 0 then (1 : Int) else 0)
    rw [Nat.mod_self]
  let t : (CyclicRing k)ˣ := ⟨tVal, tInv, hmul, (mul_comm tInv tVal).trans hmul⟩
  have htk : t ^ k = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change (cycBasis k 1) ^ k = cycOne k
    rw [cyc_basis_pow hk k]
    apply cyclicRing_ext; intro i
    change (if i.val = k % k then (1 : Int) else 0) = (if i.val = 0 then (1 : Int) else 0)
    rw [Nat.mod_self]
  refine ⟨CyclicRing k, cyclicCommRing k, t, htk, fun m hm => ?_⟩
  let r : Nat := (m % (k : Int)).toNat
  have hr_lt : r < k := by
    have hkpos : (0 : Int) < (k : Int) := by omega
    have h1 := Int.emod_nonneg m (by omega : (k : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos m hkpos
    omega
  have hm_eq : m = (k : Int) * (m / (k : Int)) + (r : Int) := by
    have h1 := Int.emod_nonneg m (by omega : (k : Int) ≠ 0)
    have hr_int : (r : Int) = m % (k : Int) := Int.toNat_of_nonneg h1
    rw [hr_int]
    exact (Int.mul_ediv_add_emod m (k : Int)).symm
  have htr : t ^ r = 1 := by
    have h1 : t ^ m = (t ^ k) ^ (m / (k : Int)) * t ^ (r : Int) := by
      conv_lhs => rw [hm_eq]
      rw [zpow_add, zpow_mul, zpow_natCast]
    rw [htk, one_zpow, one_mul, zpow_natCast] at h1
    rw [← h1]
    exact hm
  have hr0 : r = 0 := by
    have hval := congrArg (fun u : (CyclicRing k)ˣ => (u : CyclicRing k).coeff ⟨0, by omega⟩) htr
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hval
    change ((cycBasis k 1) ^ r).coeff ⟨0, by omega⟩ = (cycOne k).coeff ⟨0, by omega⟩ at hval
    rw [cyc_basis_pow hk r] at hval
    change (if (0 : Nat) = r % k then (1 : Int) else 0) = (if (0 : Nat) = 0 then (1 : Int) else 0) at hval
    simp only [ite_true] at hval
    rw [Nat.mod_eq_of_lt hr_lt] at hval
    rcases Decidable.em (0 = r) with heq | hne
    · exact heq.symm
    · rw [if_neg hne] at hval
      exact False.elim (by omega)
  exact ⟨m / (k : Int), hm_eq.trans (by rw [hr0, Nat.cast_zero, add_zero])⟩

end CyclicRingWitness

-- ============================================================================
-- Section 3: Algebraic Character Group X(H_{k,r,s}) and 4-Case Classification
-- ============================================================================

section CharacterGroup

private def evalW {R : Type} [CommRing R] (w : CharWeight) (uA uA' lam uD uD' : Rˣ) : Rˣ :=
  uA ^ w.1 * uA' ^ w.2.1 * lam ^ w.2.2.1 * uD ^ w.2.2.2.1 * uD' ^ w.2.2.2.2

private theorem evalW_add {R : Type} [CommRing R] (w₁ w₂ : CharWeight) (uA uA' lam uD uD' : Rˣ) :
    evalW (cwAdd w₁ w₂) uA uA' lam uD uD' =
      evalW w₁ uA uA' lam uD uD' * evalW w₂ uA uA' lam uD uD' := by
  unfold evalW cwAdd
  simp only [zpow_add]
  ac_rfl

private theorem evalW_smul {R : Type} [CommRing R] (m : Int) (w : CharWeight)
    (uA uA' lam uD uD' : Rˣ) :
    evalW (cwSmul m w) uA uA' lam uD uD' = (evalW w uA uA' lam uD uD') ^ m := by
  unfold evalW cwSmul
  simp only [mul_zpow, ← zpow_mul, mul_comm m]

private theorem charEvalEq_add {k r s : Nat} {w₁ w₂ v₁ v₂ : CharWeight}
    (h1 : CharEvalEq k r s w₁ w₂) (h2 : CharEvalEq k r s v₁ v₂) :
    CharEvalEq k r s (cwAdd w₁ v₁) (cwAdd w₂ v₂) := by
  intro R _ h uA uA' uD uD' hA hA' hD hD'
  change evalW (cwAdd w₁ v₁) uA uA' h.lam uD uD' = evalW (cwAdd w₂ v₂) uA uA' h.lam uD uD'
  rw [evalW_add, evalW_add]
  unfold evalW
  rw [h1 R h uA uA' uD uD' hA hA' hD hD', h2 R h uA uA' uD uD' hA hA' hD hD']

private theorem charEvalEq_smul {k r s : Nat} (m : Int) {w₁ w₂ : CharWeight}
    (h1 : CharEvalEq k r s w₁ w₂) : CharEvalEq k r s (cwSmul m w₁) (cwSmul m w₂) := by
  intro R _ h uA uA' uD uD' hA hA' hD hD'
  change evalW (cwSmul m w₁) uA uA' h.lam uD uD' = evalW (cwSmul m w₂) uA uA' h.lam uD uD'
  rw [evalW_smul, evalW_smul]
  unfold evalW
  rw [h1 R h uA uA' uD uD' hA hA' hD hD']

private def charAdd {k r s : Nat} : CharGroup k r s → CharGroup k r s → CharGroup k r s :=
  Quot.lift
    (fun w₁ => Quot.lift (fun w₂ => chiOf (cwAdd w₁ w₂))
      (fun _ _ h => Quot.sound (charEvalEq_add (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) h)))
    (fun _ _ h => funext fun y => Quot.inductionOn y (fun _ =>
      Quot.sound (charEvalEq_add h (fun _ _ _ _ _ _ _ _ _ _ _ => rfl))))

private def charSmul {k r s : Nat} (m : Int) : CharGroup k r s → CharGroup k r s :=
  Quot.lift (fun w => chiOf (cwSmul m w))
    (fun _ _ h => Quot.sound (charEvalEq_smul m h))

-- Unit equations forced by StabH
private theorem stab_unit_rels {R : Type} [CommRing R] {k r s : Nat} (h : StabH R k r s)
    (uA uA' uD uD' : Rˣ)
    (hA : (uA : R) = h.g.toBlocks₁₁.det) (hA' : (uA' : R) = h.g'.toBlocks₁₁.det)
    (hD : (uD : R) = h.g.toBlocks₂₂.det) (hD' : (uD' : R) = h.g'.toBlocks₂₂.det) :
    uD = uA⁻¹ ∧ uD' = uA'⁻¹ ∧ uA' = h.lam ^ k * uA⁻¹ ∧
    (r = 0 → uD = 1 ∧ uA = 1) ∧ (s = 0 → uD' = 1 ∧ uA' = 1) := by
  rcases stab_det_rels h with ⟨hAD, hA'D', hAA', hr0, hs0, _⟩
  have h1 : uA * uD = 1 := Units.ext (by rw [Units.val_mul, Units.val_one, hA, hD, hAD])
  have h2 : uA' * uD' = 1 := Units.ext (by rw [Units.val_mul, Units.val_one, hA', hD', hA'D'])
  have h3 : uA * uA' = h.lam ^ k := Units.ext (by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, hA, hA', hAA'])
  refine ⟨eq_inv_of_mul_eq_one_right h1, eq_inv_of_mul_eq_one_right h2, ?_, ?_, ?_⟩
  · calc uA' = uA⁻¹ * (uA * uA') := by rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = uA⁻¹ * h.lam ^ k := by rw [h3]
      _ = h.lam ^ k * uA⁻¹ := mul_comm _ _
  · intro hr
    exact ⟨Units.ext (by rw [hD, (hr0 hr).1, Units.val_one]),
           Units.ext (by rw [hA, (hr0 hr).2, Units.val_one])⟩
  · intro hs
    exact ⟨Units.ext (by rw [hD', (hs0 hs).1, Units.val_one]),
           Units.ext (by rw [hA', (hs0 hs).2, Units.val_one])⟩

-- Universal reduction of evalW on StabH R k r s
private theorem evalW_reduce {R : Type} [CommRing R] {k r s : Nat} (h : StabH R k r s)
    (uA uA' uD uD' : Rˣ)
    (hA : (uA : R) = h.g.toBlocks₁₁.det) (hA' : (uA' : R) = h.g'.toBlocks₁₁.det)
    (hD : (uD : R) = h.g.toBlocks₂₂.det) (hD' : (uD' : R) = h.g'.toBlocks₂₂.det)
    (w : CharWeight) :
    evalW w uA uA' h.lam uD uD' =
      uA ^ (w.1 - w.2.2.2.1 - w.2.1 + w.2.2.2.2) *
      h.lam ^ (w.2.2.1 + (k : Int) * (w.2.1 - w.2.2.2.2)) := by
  rcases stab_unit_rels h uA uA' uD uD' hA hA' hD hD' with ⟨huD, huD', huA', _, _⟩
  unfold evalW
  rw [huD, huD', huA']
  simp only [mul_inv, inv_zpow, mul_zpow, ← zpow_neg, ← zpow_natCast, ← zpow_mul]
  have hrearr :
      uA ^ w.1 * (h.lam ^ ((k : Int) * w.2.1) * uA ^ (-w.2.1)) * h.lam ^ w.2.2.1 *
        uA ^ (-w.2.2.2.1) * (h.lam ^ (-(k : Int) * w.2.2.2.2) * uA ^ (-(-w.2.2.2.2))) =
      (uA ^ w.1 * uA ^ (-w.2.2.2.1) * uA ^ (-w.2.1) * uA ^ w.2.2.2.2) *
        (h.lam ^ w.2.2.1 * h.lam ^ ((k : Int) * w.2.1) * h.lam ^ (-(k : Int) * w.2.2.2.2)) := by
    rw [neg_neg]
    ac_rfl
  rw [hrearr]
  simp only [← zpow_add]
  congr 2
  ring

private theorem rat_two_zpow_inj {p q : Int} (h : ((2 : Rat) ^ p) = ((2 : Rat) ^ q)) : p = q := by
  have hsub : (2 : Rat) ^ (p - q) = 1 := by
    rw [zpow_sub₀ (by norm_num : (2 : Rat) ≠ 0), h, div_self (zpow_ne_zero q (by norm_num))]
  rcases Decidable.em (p = q) with heq | hne
  · exact heq
  · exfalso
    rcases Decidable.em (0 < p - q) with hpos | hneg
    · have hm : 1 ≤ (p - q).toNat := by omega
      have hpeq : ((p - q).toNat : Int) = p - q := by omega
      rw [← hpeq, zpow_natCast] at hsub
      have hgt : (1 : Rat) < (2 : Rat) ^ (p - q).toNat :=
        one_lt_pow₀ (by norm_num : (1 : Rat) < 2) (by omega)
      rw [hsub] at hgt
      exact lt_irrefl 1 hgt
    · have hm : 1 ≤ (q - p).toNat := by omega
      have hinv : (2 : Rat) ^ (q - p) = 1 := by
        have : q - p = -(p - q) := by omega
        rw [this, zpow_neg, hsub, inv_one]
      have hpeq : ((q - p).toNat : Int) = q - p := by omega
      rw [← hpeq, zpow_natCast] at hinv
      have hgt : (1 : Rat) < (2 : Rat) ^ (q - p).toNat :=
        one_lt_pow₀ (by norm_num : (1 : Rat) < 2) (by omega)
      rw [hinv] at hgt
      exact lt_irrefl 1 hgt

private theorem rat_two_unit_zpow_inj {p q : Int}
    (h : (Units.mk0 (2 : Rat) (by norm_num)) ^ p = (Units.mk0 (2 : Rat) (by norm_num)) ^ q) :
    p = q := by
  have hval := congrArg Units.val h
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at hval
  exact rat_two_zpow_inj hval

-- Case 1: r > 0 and s > 0 => Z x Z
private def inv1 (k : Nat) (w : CharWeight) : Int × Int :=
  (w.1 - w.2.2.2.1 - w.2.1 + w.2.2.2.2, w.2.2.1 + (k : Int) * (w.2.1 - w.2.2.2.2))

private theorem inv1_eq_of_charEvalEq {k r s : Nat} (hk : 1 ≤ k) (hr : 0 < r) (hs : 0 < s)
    {w₁ w₂ : CharWeight} (heq : CharEvalEq k r s w₁ w₂) : inv1 k w₁ = inv1 k w₂ := by
  let two : Ratˣ := Units.mk0 (2 : Rat) (by norm_num)
  -- Test 1: uA = 2, lam = 1, uD = 2^-1, uA' = 2^-1, uD' = 2
  rcases stab_surj (R := Rat) (r := r) (s := s) hk two two⁻¹ 1 two⁻¹ two
      (mul_inv_cancel two) (inv_mul_cancel two) (by rw [mul_inv_cancel, one_pow])
      (fun h => by omega) (fun h => by omega) with ⟨h1, hlam1, hA1, hA'1, hD1, hD'1⟩
  have hev1 := heq Rat h1 two two⁻¹ two⁻¹ two hA1.symm hA'1.symm hD1.symm hD'1.symm
  change evalW w₁ two two⁻¹ h1.lam two⁻¹ two = evalW w₂ two two⁻¹ h1.lam two⁻¹ two at hev1
  rw [evalW_reduce h1 two two⁻¹ two⁻¹ two hA1.symm hA'1.symm hD1.symm hD'1.symm w₁,
      evalW_reduce h1 two two⁻¹ two⁻¹ two hA1.symm hA'1.symm hD1.symm hD'1.symm w₂,
      hlam1, one_zpow, one_zpow, mul_one, mul_one] at hev1
  have hp : (inv1 k w₁).1 = (inv1 k w₂).1 := rat_two_unit_zpow_inj hev1
  -- Test 2: uA = 1, lam = 2, uD = 1, uA' = 2^k, uD' = (2^k)^-1
  rcases stab_surj (R := Rat) (r := r) (s := s) hk 1 (two ^ k) two 1 (two ^ k)⁻¹
      (one_mul 1) (mul_inv_cancel _) (one_mul _)
      (fun h => by omega) (fun h => by omega) with ⟨h2, hlam2, hA2, hA'2, hD2, hD'2⟩
  have hev2 := heq Rat h2 1 (two ^ k) 1 (two ^ k)⁻¹ hA2.symm hA'2.symm hD2.symm hD'2.symm
  change evalW w₁ 1 (two ^ k) h2.lam 1 (two ^ k)⁻¹ =
    evalW w₂ 1 (two ^ k) h2.lam 1 (two ^ k)⁻¹ at hev2
  rw [evalW_reduce h2 1 (two ^ k) 1 (two ^ k)⁻¹ hA2.symm hA'2.symm hD2.symm hD'2.symm w₁,
      evalW_reduce h2 1 (two ^ k) 1 (two ^ k)⁻¹ hA2.symm hA'2.symm hD2.symm hD'2.symm w₂,
      hlam2, one_zpow, one_zpow, one_mul, one_mul] at hev2
  have hq : (inv1 k w₁).2 = (inv1 k w₂).2 := rat_two_unit_zpow_inj hev2
  exact Prod.ext hp hq

private theorem charEvalEq_of_inv1_eq {k r s : Nat} {w₁ w₂ : CharWeight}
    (h : inv1 k w₁ = inv1 k w₂) : CharEvalEq k r s w₁ w₂ := by
  intro R _ st uA uA' uD uD' hA hA' hD hD'
  change evalW w₁ uA uA' st.lam uD uD' = evalW w₂ uA uA' st.lam uD uD'
  rw [evalW_reduce st uA uA' uD uD' hA hA' hD hD' w₁,
      evalW_reduce st uA uA' uD uD' hA hA' hD hD' w₂]
  have h1 : (inv1 k w₁).1 = (inv1 k w₂).1 := congrArg Prod.fst h
  have h2 : (inv1 k w₁).2 = (inv1 k w₂).2 := congrArg Prod.snd h
  unfold inv1 at h1 h2
  dsimp only at h1 h2
  rw [h1, h2]

-- Case 2: r = 0 and s > 0 => Z
private def inv2 (k : Nat) (w : CharWeight) : Int :=
  w.2.2.1 + (k : Int) * (w.2.1 - w.2.2.2.2)

private theorem inv2_eq_of_charEvalEq {k s : Nat} (hk : 1 ≤ k) (hs : 0 < s)
    {w₁ w₂ : CharWeight} (heq : CharEvalEq k 0 s w₁ w₂) : inv2 k w₁ = inv2 k w₂ := by
  let two : Ratˣ := Units.mk0 (2 : Rat) (by norm_num)
  rcases stab_surj (R := Rat) (r := 0) (s := s) hk 1 (two ^ k) two 1 (two ^ k)⁻¹
      (one_mul 1) (mul_inv_cancel _) (one_mul _)
      (fun _ => rfl) (fun h => by omega) with ⟨h2, hlam2, hA2, hA'2, hD2, hD'2⟩
  have hev2 := heq Rat h2 1 (two ^ k) 1 (two ^ k)⁻¹ hA2.symm hA'2.symm hD2.symm hD'2.symm
  change evalW w₁ 1 (two ^ k) h2.lam 1 (two ^ k)⁻¹ =
    evalW w₂ 1 (two ^ k) h2.lam 1 (two ^ k)⁻¹ at hev2
  rw [evalW_reduce h2 1 (two ^ k) 1 (two ^ k)⁻¹ hA2.symm hA'2.symm hD2.symm hD'2.symm w₁,
      evalW_reduce h2 1 (two ^ k) 1 (two ^ k)⁻¹ hA2.symm hA'2.symm hD2.symm hD'2.symm w₂,
      hlam2, one_zpow, one_zpow, one_mul, one_mul] at hev2
  exact rat_two_unit_zpow_inj hev2

private theorem charEvalEq_of_inv2_eq {k s : Nat} {w₁ w₂ : CharWeight}
    (h : inv2 k w₁ = inv2 k w₂) : CharEvalEq k 0 s w₁ w₂ := by
  intro R _ st uA uA' uD uD' hA hA' hD hD'
  change evalW w₁ uA uA' st.lam uD uD' = evalW w₂ uA uA' st.lam uD uD'
  rw [evalW_reduce st uA uA' uD uD' hA hA' hD hD' w₁,
      evalW_reduce st uA uA' uD uD' hA hA' hD hD' w₂]
  have huA1 : uA = 1 := ((stab_unit_rels st uA uA' uD uD' hA hA' hD hD').2.2.2.1 rfl).2
  unfold inv2 at h
  rw [huA1, one_zpow, one_zpow, one_mul, one_mul, h]

-- Case 3: r > 0 and s = 0 => Z
private def inv3 (k : Nat) (w : CharWeight) : Int :=
  w.2.2.1 + (k : Int) * (w.1 - w.2.2.2.1)

private theorem inv3_eq_of_charEvalEq {k r : Nat} (hk : 1 ≤ k) (hr : 0 < r)
    {w₁ w₂ : CharWeight} (heq : CharEvalEq k r 0 w₁ w₂) : inv3 k w₁ = inv3 k w₂ := by
  let two : Ratˣ := Units.mk0 (2 : Rat) (by norm_num)
  rcases stab_surj (R := Rat) (r := r) (s := 0) hk (two ^ k) 1 two (two ^ k)⁻¹ 1
      (mul_inv_cancel _) (one_mul 1) (mul_one _)
      (fun h => by omega) (fun _ => rfl) with ⟨h3, hlam3, hA3, hA'3, hD3, hD'3⟩
  have hev3 := heq Rat h3 (two ^ k) 1 (two ^ k)⁻¹ 1 hA3.symm hA'3.symm hD3.symm hD'3.symm
  change evalW w₁ (two ^ k) 1 h3.lam (two ^ k)⁻¹ 1 =
    evalW w₂ (two ^ k) 1 h3.lam (two ^ k)⁻¹ 1 at hev3
  rw [evalW_reduce h3 (two ^ k) 1 (two ^ k)⁻¹ 1 hA3.symm hA'3.symm hD3.symm hD'3.symm w₁,
      evalW_reduce h3 (two ^ k) 1 (two ^ k)⁻¹ 1 hA3.symm hA'3.symm hD3.symm hD'3.symm w₂,
      hlam3] at hev3
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add] at hev3
  have hexp := rat_two_unit_zpow_inj hev3
  unfold inv3
  have h1 : (k : Int) * (w₁.1 - w₁.2.2.2.1 - w₁.2.1 + w₁.2.2.2.2) +
      (w₁.2.2.1 + (k : Int) * (w₁.2.1 - w₁.2.2.2.2)) =
      w₁.2.2.1 + (k : Int) * (w₁.1 - w₁.2.2.2.1) := by ring
  have h2 : (k : Int) * (w₂.1 - w₂.2.2.2.1 - w₂.2.1 + w₂.2.2.2.2) +
      (w₂.2.2.1 + (k : Int) * (w₂.2.1 - w₂.2.2.2.2)) =
      w₂.2.2.1 + (k : Int) * (w₂.1 - w₂.2.2.2.1) := by ring
  rw [← h1, ← h2]
  exact hexp

private theorem charEvalEq_of_inv3_eq {k r : Nat} {w₁ w₂ : CharWeight}
    (h : inv3 k w₁ = inv3 k w₂) : CharEvalEq k r 0 w₁ w₂ := by
  intro R _ st uA uA' uD uD' hA hA' hD hD'
  change evalW w₁ uA uA' st.lam uD uD' = evalW w₂ uA uA' st.lam uD uD'
  rw [evalW_reduce st uA uA' uD uD' hA hA' hD hD' w₁,
      evalW_reduce st uA uA' uD uD' hA hA' hD hD' w₂]
  rcases stab_unit_rels st uA uA' uD uD' hA hA' hD hD' with ⟨_, _, huA', _, hs0⟩
  have huA'1 : uA' = 1 := (hs0 rfl).2
  have huA_eq : uA = st.lam ^ k := by
    rw [huA'1] at huA'
    have h1 := congrArg (fun x => x * uA) huA'
    simp only [one_mul, mul_assoc, inv_mul_cancel, mul_one] at h1
    exact h1
  rw [huA_eq]
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  have h1 : (k : Int) * (w₁.1 - w₁.2.2.2.1 - w₁.2.1 + w₁.2.2.2.2) +
      (w₁.2.2.1 + (k : Int) * (w₁.2.1 - w₁.2.2.2.2)) =
      w₁.2.2.1 + (k : Int) * (w₁.1 - w₁.2.2.2.1) := by ring
  have h2 : (k : Int) * (w₂.1 - w₂.2.2.2.1 - w₂.2.1 + w₂.2.2.2.2) +
      (w₂.2.2.1 + (k : Int) * (w₂.2.1 - w₂.2.2.2.2)) =
      w₂.2.2.1 + (k : Int) * (w₂.1 - w₂.2.2.2.1) := by ring
  rw [h1, h2]
  exact h

-- Case 4: r = 0 and s = 0 => Z / k Z
private def inv4 {k : Nat} (hk : 1 ≤ k) (w : CharWeight) : Fin k :=
  ⟨(w.2.2.1 % (k : Int)).toNat, by
    have h1 := Int.emod_nonneg w.2.2.1 (by omega : (k : Int) ≠ 0)
    have h2 := Int.emod_lt_of_pos w.2.2.1 (by omega : (0 : Int) < (k : Int))
    omega⟩

private theorem inv4_eq_of_charEvalEq {k : Nat} (hk : 1 ≤ k) {w₁ w₂ : CharWeight}
    (heq : CharEvalEq k 0 0 w₁ w₂) : inv4 hk w₁ = inv4 hk w₂ := by
  rcases exists_exact_order_ring k hk with ⟨R, instR, t, htk, htord⟩
  let : CommRing R := instR
  rcases stab_surj (R := R) (r := 0) (s := 0) hk 1 1 t 1 1
      (one_mul 1) (one_mul 1) (by rw [one_mul, htk]) (fun _ => rfl) (fun _ => rfl)
    with ⟨h4, hlam4, hA4, hA'4, hD4, hD'4⟩
  have hev4 := heq R h4 1 1 1 1 hA4.symm hA'4.symm hD4.symm hD'4.symm
  change evalW w₁ 1 1 h4.lam 1 1 = evalW w₂ 1 1 h4.lam 1 1 at hev4
  unfold evalW at hev4
  simp only [one_zpow, one_mul, mul_one, hlam4] at hev4
  have hsub : t ^ (w₁.2.2.1 - w₂.2.2.1) = 1 := by
    rw [zpow_sub, hev4, mul_inv_cancel]
  rcases htord (w₁.2.2.1 - w₂.2.2.1) hsub with ⟨q, hq⟩
  apply Fin.ext
  change (w₁.2.2.1 % (k : Int)).toNat = (w₂.2.2.1 % (k : Int)).toNat
  have hmod : w₁.2.2.1 % (k : Int) = w₂.2.2.1 % (k : Int) := by
    have : w₁.2.2.1 = w₂.2.2.1 + (k : Int) * q := by omega
    rw [this, Int.add_mul_emod_self_left]
  rw [hmod]

private theorem charEvalEq_of_inv4_eq {k : Nat} (hk : 1 ≤ k) {w₁ w₂ : CharWeight}
    (h : inv4 hk w₁ = inv4 hk w₂) : CharEvalEq k 0 0 w₁ w₂ := by
  intro R _ st uA uA' uD uD' hA hA' hD hD'
  rcases stab_unit_rels st uA uA' uD uD' hA hA' hD hD' with ⟨_, _, _, hr0, hs0⟩
  have huD1 : uD = 1 := (hr0 rfl).1
  have huA1 : uA = 1 := (hr0 rfl).2
  have huD'1 : uD' = 1 := (hs0 rfl).1
  have huA'1 : uA' = 1 := (hs0 rfl).2
  have hlamk : st.lam ^ k = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact (stab_det_rels st).2.2.2.2.2 rfl rfl)
  change evalW w₁ uA uA' st.lam uD uD' = evalW w₂ uA uA' st.lam uD uD'
  unfold evalW
  rw [huA1, huA'1, huD1, huD'1]
  simp only [one_zpow, one_mul, mul_one]
  have hmod_nat : (w₁.2.2.1 % (k : Int)).toNat = (w₂.2.2.1 % (k : Int)).toNat := congrArg Fin.val h
  have hmod : w₁.2.2.1 % (k : Int) = w₂.2.2.1 % (k : Int) := by
    have h1 := Int.emod_nonneg w₁.2.2.1 (by omega : (k : Int) ≠ 0)
    have h2 := Int.emod_nonneg w₂.2.2.1 (by omega : (k : Int) ≠ 0)
    omega
  have hdiv : ∃ q : Int, w₁.2.2.1 = w₂.2.2.1 + (k : Int) * q :=
    ⟨w₁.2.2.1 / (k : Int) - w₂.2.2.1 / (k : Int), by
      have e1 := Int.mul_ediv_add_emod w₁.2.2.1 (k : Int)
      have e2 := Int.mul_ediv_add_emod w₂.2.2.1 (k : Int)
      have : (k : Int) * (w₁.2.2.1 / (k : Int) - w₂.2.2.1 / (k : Int)) =
          (k : Int) * (w₁.2.2.1 / (k : Int)) - (k : Int) * (w₂.2.2.1 / (k : Int)) := by ring
      rw [this]; omega⟩
  rcases hdiv with ⟨q, hq⟩
  rw [hq, zpow_add, zpow_mul, zpow_natCast, hlamk, one_zpow, mul_one]

end CharacterGroup

end OMA.P_mo_381450

-- ============================================================================
-- Section 4: Final Solution Theorem
-- ============================================================================

open OMA.S_mo_381450 OMA.P_mo_381450 in
theorem OMA.solution : type_of% @OMA.S_mo_381450.main := by
  intro k r s hk
  refine ⟨?_, ?_⟩
  · -- Part 1: Block characterization, determinant relations, and surjectivity
    intro R _
    exact ⟨fun g g' lam => stab_iff k r s g g' lam,
           fun h => stab_det_rels h,
           fun uA uA' lam uD uD' h1 h2 h3 h4 h5 => stab_surj hk uA uA' lam uD uD' h1 h2 h3 h4 h5⟩
  · -- Part 2: Universal relations and 4-case classification of X(H_{k,r,s})
    refine ⟨charAdd, charSmul, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- d_A + d_D = 0
      exact Quot.sound (charEvalEq_of_inv1_eq (by unfold inv1 cwAdd cwDA cwDD cwZero; simp))
    · -- d'_A + d'_D = 0
      exact Quot.sound (charEvalEq_of_inv1_eq (by unfold inv1 cwAdd cwDA' cwDD' cwZero; simp))
    · -- d_A + d'_A = k * lam
      exact Quot.sound (charEvalEq_of_inv1_eq (by unfold inv1 cwAdd cwDA cwDA' cwSmul cwLam; simp))
    · -- Case 1: 0 < r and 0 < s => Z x Z
      intro hr hs
      let e : CharGroup k r s ≃ Int × Int :=
        { toFun := Quot.lift (inv1 k) (fun _ _ h => inv1_eq_of_charEvalEq hk hr hs h)
          invFun := fun p => chiOf (p.1, 0, p.2, 0, 0)
          left_inv := fun x => Quot.inductionOn x (fun w => Quot.sound (charEvalEq_of_inv1_eq (by
            unfold inv1
            apply Prod.ext <;> simp)))
          right_inv := fun p => by
            change inv1 k (p.1, 0, p.2, 0, 0) = p
            unfold inv1
            apply Prod.ext <;> simp }
      refine ⟨e, ?_, ?_, ?_⟩
      · intro x y
        refine Quot.inductionOn x (fun w₁ => Quot.inductionOn y (fun w₂ => ?_))
        change inv1 k (cwAdd w₁ w₂) = ((inv1 k w₁).1 + (inv1 k w₂).1, (inv1 k w₁).2 + (inv1 k w₂).2)
        unfold inv1 cwAdd
        apply Prod.ext <;> ring
      · change inv1 k cwDA = (1, 0)
        unfold inv1 cwDA; simp
      · change inv1 k cwLam = (0, 1)
        unfold inv1 cwLam; simp
    · -- Case 2: r = 0 and 0 < s => Z
      rintro rfl hs
      refine ⟨?_, ?_, ?_⟩
      · exact Quot.sound (charEvalEq_of_inv2_eq (by unfold inv2 cwDD cwZero; simp))
      · exact Quot.sound (charEvalEq_of_inv2_eq (by unfold inv2 cwDA cwZero; simp))
      · let e : CharGroup k 0 s ≃ Int :=
          { toFun := Quot.lift (inv2 k) (fun _ _ h => inv2_eq_of_charEvalEq hk hs h)
            invFun := fun m => chiOf (0, 0, m, 0, 0)
            left_inv := fun x => Quot.inductionOn x (fun w => Quot.sound (charEvalEq_of_inv2_eq (by
              unfold inv2; simp)))
            right_inv := fun m => by change inv2 k (0, 0, m, 0, 0) = m; unfold inv2; simp }
        refine ⟨e, ?_, ?_⟩
        · intro x y
          refine Quot.inductionOn x (fun w₁ => Quot.inductionOn y (fun w₂ => ?_))
          change inv2 k (cwAdd w₁ w₂) = inv2 k w₁ + inv2 k w₂
          unfold inv2 cwAdd; ring
        · change inv2 k cwLam = 1
          unfold inv2 cwLam; simp
    · -- Case 3: 0 < r and s = 0 => Z
      rintro hr rfl
      refine ⟨?_, ?_, ?_⟩
      · exact Quot.sound (charEvalEq_of_inv3_eq (by unfold inv3 cwDD' cwZero; simp))
      · exact Quot.sound (charEvalEq_of_inv3_eq (by unfold inv3 cwDA' cwZero; simp))
      · let e : CharGroup k r 0 ≃ Int :=
          { toFun := Quot.lift (inv3 k) (fun _ _ h => inv3_eq_of_charEvalEq hk hr h)
            invFun := fun m => chiOf (0, 0, m, 0, 0)
            left_inv := fun x => Quot.inductionOn x (fun w => Quot.sound (charEvalEq_of_inv3_eq (by
              unfold inv3; simp)))
            right_inv := fun m => by change inv3 k (0, 0, m, 0, 0) = m; unfold inv3; simp }
        refine ⟨e, ?_, ?_⟩
        · intro x y
          refine Quot.inductionOn x (fun w₁ => Quot.inductionOn y (fun w₂ => ?_))
          change inv3 k (cwAdd w₁ w₂) = inv3 k w₁ + inv3 k w₂
          unfold inv3 cwAdd; ring
        · change inv3 k cwLam = 1
          unfold inv3 cwLam; simp
    · -- Case 4: r = 0 and s = 0 => Z / k Z
      rintro rfl rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact Quot.sound (charEvalEq_of_inv4_eq hk (by unfold inv4 cwDD cwZero; rfl))
      · exact Quot.sound (charEvalEq_of_inv4_eq hk (by unfold inv4 cwDD' cwZero; rfl))
      · exact Quot.sound (charEvalEq_of_inv4_eq hk (by unfold inv4 cwDA cwZero; rfl))
      · exact Quot.sound (charEvalEq_of_inv4_eq hk (by unfold inv4 cwDA' cwZero; rfl))
      · exact Quot.sound (charEvalEq_of_inv4_eq hk (by
          apply Fin.ext
          change (((k : Int) * 1) % (k : Int)).toNat = ((0 : Int) % (k : Int)).toNat
          rw [mul_one, Int.emod_self, Int.zero_emod]))
      · intro hk2 hEq
        have hinv := congrArg (Quot.lift (inv4 hk) (fun _ _ h => inv4_eq_of_charEvalEq hk h)) hEq
        have hval := congrArg Fin.val hinv
        change ((1 : Int) % (k : Int)).toNat = ((0 : Int) % (k : Int)).toNat at hval
        have h1 : (1 : Int) % (k : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1, Int.zero_emod] at hval
        omega
      · let e : CharGroup k 0 0 ≃ Fin k :=
          { toFun := Quot.lift (inv4 hk) (fun _ _ h => inv4_eq_of_charEvalEq hk h)
            invFun := fun a => chiOf (0, 0, (a.val : Int), 0, 0)
            left_inv := fun x => Quot.inductionOn x (fun w => Quot.sound (charEvalEq_of_inv4_eq hk (by
              apply Fin.ext
              change (((w.2.2.1 % (k : Int)).toNat : Int) % (k : Int)).toNat = (w.2.2.1 % (k : Int)).toNat
              have hnn := Int.emod_nonneg w.2.2.1 (by omega : (k : Int) ≠ 0)
              rw [Int.toNat_of_nonneg hnn, Int.emod_emod])))
            right_inv := fun a => by
              apply Fin.ext
              change ((a.val : Int) % (k : Int)).toNat = a.val
              have h1 : (a.val : Int) % (k : Int) = (a.val : Int) :=
                Int.emod_eq_of_lt (by omega) (by omega)
              rw [h1]; rfl }
        refine ⟨e, ?_, ?_⟩
        · intro x y
          refine Quot.inductionOn x (fun w₁ => Quot.inductionOn y (fun w₂ => ?_))
          apply Fin.ext
          change ((w₁.2.2.1 + w₂.2.2.1) % (k : Int)).toNat =
            ((w₁.2.2.1 % (k : Int)).toNat + (w₂.2.2.1 % (k : Int)).toNat) % k
          have h1 := Int.emod_nonneg w₁.2.2.1 (by omega : (k : Int) ≠ 0)
          have h2 := Int.emod_nonneg w₂.2.2.1 (by omega : (k : Int) ≠ 0)
          have hsum := Int.emod_nonneg (w₁.2.2.1 + w₂.2.2.1) (by omega : (k : Int) ≠ 0)
          have hcast : (((((w₁.2.2.1 % (k : Int)).toNat + (w₂.2.2.1 % (k : Int)).toNat) % k) : Nat) : Int) =
              (w₁.2.2.1 + w₂.2.2.1) % (k : Int) := by
            rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2,
                Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
          have hcast2 : (((w₁.2.2.1 + w₂.2.2.1) % (k : Int)).toNat : Int) =
              (w₁.2.2.1 + w₂.2.2.1) % (k : Int) := Int.toNat_of_nonneg hsum
          exact Int.ofNat.inj (hcast2.trans hcast.symm)
        · apply Fin.ext
          change ((1 : Int) % (k : Int)).toNat = 1 % k
          have h1 : (((1 % k : Nat) : Int)) = (1 : Int) % (k : Int) := by
            rw [Int.natCast_emod]; rfl
          have hnn := Int.emod_nonneg (1 : Int) (by omega : (k : Int) ≠ 0)
          exact Int.ofNat.inj ((Int.toNat_of_nonneg hnn).trans h1.symm)
