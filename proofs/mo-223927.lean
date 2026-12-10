import OMAStatements.S_mo_223927

open OMA.S_mo_223927

structure Rels {k : Type} [Field k] {R : Type} [Ring R] [Algebra k R] (q : k)
    (e1 e2 f1 f2 l1 m1 l2 m2 : R) : Prop where
  l1m1 : l1 * m1 = 1
  m1l1 : m1 * l1 = 1
  l2m2 : l2 * m2 = 1
  m2l2 : m2 * l2 = 1
  l1l2 : l1 * l2 = l2 * l1
  l1m2 : l1 * m2 = m2 * l1
  m1l2 : m1 * l2 = l2 * m1
  m1m2 : m1 * m2 = m2 * m1
  l1e1 : l1 * e1 = q • (e1 * l1)
  l1e2 : l1 * e2 = e2 * l1
  l2e1 : l2 * e1 = e1 * l2
  l2e2 : l2 * e2 = q • (e2 * l2)
  l1f1 : l1 * f1 = q⁻¹ • (f1 * l1)
  l1f2 : l1 * f2 = f2 * l1
  l2f1 : l2 * f1 = f1 * l2
  l2f2 : l2 * f2 = q⁻¹ • (f2 * l2)
  e1f1 : e1 * f1 - f1 * e1 = (q - q⁻¹)⁻¹ • (l1 * l1 * m2 - m1 * m1 * l2)
  e2f2 : e2 * f2 - f2 * e2 = (q - q⁻¹)⁻¹ • (l2 * l2 * m1 - m2 * m2 * l1)
  e1f2 : e1 * f2 = f2 * e1
  e2f1 : e2 * f1 = f1 * e2
  serreE12 : e1 * e1 * e2 - (q + q⁻¹) • (e1 * e2 * e1) + e2 * e1 * e1 = 0
  serreE21 : e2 * e2 * e1 - (q + q⁻¹) • (e2 * e1 * e2) + e1 * e2 * e2 = 0
  serreF12 : f1 * f1 * f2 - (q + q⁻¹) • (f1 * f2 * f1) + f2 * f1 * f1 = 0
  serreF21 : f2 * f2 * f1 - (q + q⁻¹) • (f2 * f1 * f2) + f1 * f2 * f2 = 0

theorem rels_U {k : Type} [Field k] (q : k) :
    Rels q (g k q .E1) (g k q .E2) (g k q .F1) (g k q .F2) (g k q .L1) (g k q .M1)
      (g k q .L2) (g k q .M2) := by
  have key : ∀ {a b : FreeAlgebra k Gen}, Rel k q a b →
      RingQuot.mkAlgHom k (Rel k q) a = RingQuot.mkAlgHom k (Rel k q) b :=
    fun h => RingQuot.mkAlgHom_rel k h
  constructor
  · simpa [g] using key Rel.l1m1
  · simpa [g] using key Rel.m1l1
  · simpa [g] using key Rel.l2m2
  · simpa [g] using key Rel.m2l2
  · simpa [g] using key Rel.l1l2
  · simpa [g] using key Rel.l1m2
  · simpa [g] using key Rel.m1l2
  · simpa [g] using key Rel.m1m2
  · simpa [g] using key Rel.l1e1
  · simpa [g] using key Rel.l1e2
  · simpa [g] using key Rel.l2e1
  · simpa [g] using key Rel.l2e2
  · simpa [g] using key Rel.l1f1
  · simpa [g] using key Rel.l1f2
  · simpa [g] using key Rel.l2f1
  · simpa [g] using key Rel.l2f2
  · simpa [g] using key Rel.e1f1
  · simpa [g] using key Rel.e2f2
  · simpa [g] using key Rel.e1f2
  · simpa [g] using key Rel.e2f1
  · simpa [g] using key Rel.serreE12
  · simpa [g] using key Rel.serreE21
  · simpa [g] using key Rel.serreF12
  · simpa [g] using key Rel.serreF21


section aux

variable {k : Type} [Field k] {R : Type} [Ring R] [Algebra k R] {q : k}
  {e1 e2 f1 f2 l1 m1 l2 m2 : R}

lemma tle {a b d : R} (h : a * b = d) (y : R) : a * (b * y) = d * y := by
  rw [← mul_assoc, h]

lemma tle3 {a b c d : R} (h : a * b * c = d) (y : R) : a * (b * (c * y)) = d * y := by
  rw [← mul_assoc, ← mul_assoc, h]

lemma inv_conj (l m x : R) (c : k) (hc : c ≠ 0) (h1 : l * m = 1) (h2 : m * l = 1)
    (h : l * x = c • (x * l)) : m * x = c⁻¹ • (x * m) := by
  have h3 : x * l = c⁻¹ • (l * x) := by
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  calc m * x = m * x * (l * m) := by rw [h1, mul_one]
    _ = (m * (x * l)) * m := by simp only [mul_assoc]
    _ = c⁻¹ • ((m * l) * x * m) := by
      rw [h3]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = c⁻¹ • (x * m) := by rw [h2, one_mul]

lemma inv_conj1 (l m x : R) (h1 : l * m = 1) (h2 : m * l = 1)
    (h : l * x = x * l) : m * x = x * m := by
  calc m * x = m * x * (l * m) := by rw [h1, mul_one]
    _ = (m * (x * l)) * m := by simp only [mul_assoc]
    _ = ((m * l) * x) * m := by rw [← h]; simp only [mul_assoc]
    _ = x * m := by rw [h2, one_mul]

def zc (q : k) (e1 e2 f1 f2 l1 m1 l2 m2 : R) : R :=
  ((q - q⁻¹)⁻¹ ^ 2) • (q ^ 3 • (l1 * l1) + q • (l2 * l2 * m1 * m1) + q⁻¹ • (m2 * m2))
    + q ^ 2 • (l2 * f1 * e1) + m1 * f2 * e2
    - q • (l1 * m2 * (f1 * f2 - q • (f2 * f1)) * (e1 * e2 - q⁻¹ • (e2 * e1)))

set_option maxHeartbeats 1000000 in
theorem comm_e1 (h : Rels q e1 e2 f1 f2 l1 m1 l2 m2) (hq : q ≠ 0) (ht : q - q⁻¹ ≠ 0) :
    zc q e1 e2 f1 f2 l1 m1 l2 m2 * e1 = e1 * zc q e1 e2 f1 f2 l1 m1 l2 m2 := by
  have hq' : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h0
    apply ht
    field_simp
    linear_combination h0
  have hq3 : -1 + q ^ 2 ≠ 0 := by
    intro h0
    apply hq2
    linear_combination h0
  have m1e1 : m1 * e1 = q⁻¹ • (e1 * m1) := inv_conj l1 m1 e1 q hq h.l1m1 h.m1l1 h.l1e1
  have m1e2 : m1 * e2 = e2 * m1 := inv_conj1 l1 m1 e2 h.l1m1 h.m1l1 h.l1e2
  have m1f1 : m1 * f1 = q • (f1 * m1) := by
    have := inv_conj l1 m1 f1 q⁻¹ hq' h.l1m1 h.m1l1 h.l1f1
    rwa [inv_inv] at this
  have m1f2 : m1 * f2 = f2 * m1 := inv_conj1 l1 m1 f2 h.l1m1 h.m1l1 h.l1f2
  have m2e1 : m2 * e1 = e1 * m2 := inv_conj1 l2 m2 e1 h.l2m2 h.m2l2 h.l2e1
  have m2e2 : m2 * e2 = q⁻¹ • (e2 * m2) := inv_conj l2 m2 e2 q hq h.l2m2 h.m2l2 h.l2e2
  have m2f1 : m2 * f1 = f1 * m2 := inv_conj1 l2 m2 f1 h.l2m2 h.m2l2 h.l2f1
  have m2f2 : m2 * f2 = q • (f2 * m2) := by
    have := inv_conj l2 m2 f2 q⁻¹ hq' h.l2m2 h.m2l2 h.l2f2
    rwa [inv_inv] at this
  have l2l1 : l2 * l1 = l1 * l2 := h.l1l2.symm
  have m2l1 : m2 * l1 = l1 * m2 := h.l1m2.symm
  have l2m1 : l2 * m1 = m1 * l2 := h.m1l2.symm
  have m2m1 : m2 * m1 = m1 * m2 := h.m1m2.symm
  have e1f1' : e1 * f1 = f1 * e1 + (q - q⁻¹)⁻¹ • (l1 * l1 * m2 - m1 * m1 * l2) := by
    rw [← h.e1f1]; abel
  have e2f2' : e2 * f2 = f2 * e2 + (q - q⁻¹)⁻¹ • (l2 * l2 * m1 - m2 * m2 * l1) := by
    rw [← h.e2f2]; abel
  have se1 : e2 * e1 * e1 = (q + q⁻¹) • (e1 * e2 * e1) - e1 * e1 * e2 := by
    rw [← sub_eq_zero]; rw [← h.serreE12]; abel
  have se2 : e1 * e2 * e2 = (q + q⁻¹) • (e2 * e1 * e2) - e2 * e2 * e1 := by
    rw [← sub_eq_zero]; rw [← h.serreE21]; abel
  have sf1 : f2 * f1 * f1 = (q + q⁻¹) • (f1 * f2 * f1) - f1 * f1 * f2 := by
    rw [← sub_eq_zero]; rw [← h.serreF12]; abel
  have sf2 : f1 * f2 * f2 = (q + q⁻¹) • (f2 * f1 * f2) - f2 * f2 * f1 := by
    rw [← sub_eq_zero]; rw [← h.serreF21]; abel
  have L1E1 := tle h.l1e1
  have L1E2 := tle h.l1e2
  have L2E1 := tle h.l2e1
  have L2E2 := tle h.l2e2
  have L1F1 := tle h.l1f1
  have L1F2 := tle h.l1f2
  have L2F1 := tle h.l2f1
  have L2F2 := tle h.l2f2
  have M1E1 := tle m1e1
  have M1E2 := tle m1e2
  have M1F1 := tle m1f1
  have M1F2 := tle m1f2
  have M2E1 := tle m2e1
  have M2E2 := tle m2e2
  have M2F1 := tle m2f1
  have M2F2 := tle m2f2
  have C1 := tle h.l1m1
  have C2 := tle h.m1l1
  have C3 := tle h.l2m2
  have C4 := tle h.m2l2
  have R1 := tle l2l1
  have R2 := tle m2l1
  have R3 := tle l2m1
  have R4 := tle m2m1
  have EF1 := tle e1f1'
  have EF2 := tle e2f2'
  have EF3 := tle h.e1f2
  have EF4 := tle h.e2f1
  have S1 := tle3 se1
  have S2 := tle3 se2
  have S3 := tle3 sf1
  have S4 := tle3 sf2
  have b1 := h.l1e1
  have b2 := h.l1e2
  have b3 := h.l2e1
  have b4 := h.l2e2
  have b5 := h.l1f1
  have b6 := h.l1f2
  have b7 := h.l2f1
  have b8 := h.l2f2
  have b9 := h.l1m1
  have b10 := h.m1l1
  have b11 := h.l2m2
  have b12 := h.m2l2
  have b13 := h.e1f2
  have b14 := h.e2f1
  simp only [zc, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_one, *]
  match_scalars <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem comm_e2 (h : Rels q e1 e2 f1 f2 l1 m1 l2 m2) (hq : q ≠ 0) (ht : q - q⁻¹ ≠ 0) :
    zc q e1 e2 f1 f2 l1 m1 l2 m2 * e2 = e2 * zc q e1 e2 f1 f2 l1 m1 l2 m2 := by
  have hq' : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h0
    apply ht
    field_simp
    linear_combination h0
  have hq3 : -1 + q ^ 2 ≠ 0 := by
    intro h0
    apply hq2
    linear_combination h0
  have m1e1 : m1 * e1 = q⁻¹ • (e1 * m1) := inv_conj l1 m1 e1 q hq h.l1m1 h.m1l1 h.l1e1
  have m1e2 : m1 * e2 = e2 * m1 := inv_conj1 l1 m1 e2 h.l1m1 h.m1l1 h.l1e2
  have m1f1 : m1 * f1 = q • (f1 * m1) := by
    have := inv_conj l1 m1 f1 q⁻¹ hq' h.l1m1 h.m1l1 h.l1f1
    rwa [inv_inv] at this
  have m1f2 : m1 * f2 = f2 * m1 := inv_conj1 l1 m1 f2 h.l1m1 h.m1l1 h.l1f2
  have m2e1 : m2 * e1 = e1 * m2 := inv_conj1 l2 m2 e1 h.l2m2 h.m2l2 h.l2e1
  have m2e2 : m2 * e2 = q⁻¹ • (e2 * m2) := inv_conj l2 m2 e2 q hq h.l2m2 h.m2l2 h.l2e2
  have m2f1 : m2 * f1 = f1 * m2 := inv_conj1 l2 m2 f1 h.l2m2 h.m2l2 h.l2f1
  have m2f2 : m2 * f2 = q • (f2 * m2) := by
    have := inv_conj l2 m2 f2 q⁻¹ hq' h.l2m2 h.m2l2 h.l2f2
    rwa [inv_inv] at this
  have l2l1 : l2 * l1 = l1 * l2 := h.l1l2.symm
  have m2l1 : m2 * l1 = l1 * m2 := h.l1m2.symm
  have l2m1 : l2 * m1 = m1 * l2 := h.m1l2.symm
  have m2m1 : m2 * m1 = m1 * m2 := h.m1m2.symm
  have e1f1' : e1 * f1 = f1 * e1 + (q - q⁻¹)⁻¹ • (l1 * l1 * m2 - m1 * m1 * l2) := by
    rw [← h.e1f1]; abel
  have e2f2' : e2 * f2 = f2 * e2 + (q - q⁻¹)⁻¹ • (l2 * l2 * m1 - m2 * m2 * l1) := by
    rw [← h.e2f2]; abel
  have se1 : e2 * e1 * e1 = (q + q⁻¹) • (e1 * e2 * e1) - e1 * e1 * e2 := by
    rw [← sub_eq_zero]; rw [← h.serreE12]; abel
  have se2 : e1 * e2 * e2 = (q + q⁻¹) • (e2 * e1 * e2) - e2 * e2 * e1 := by
    rw [← sub_eq_zero]; rw [← h.serreE21]; abel
  have sf1 : f2 * f1 * f1 = (q + q⁻¹) • (f1 * f2 * f1) - f1 * f1 * f2 := by
    rw [← sub_eq_zero]; rw [← h.serreF12]; abel
  have sf2 : f1 * f2 * f2 = (q + q⁻¹) • (f2 * f1 * f2) - f2 * f2 * f1 := by
    rw [← sub_eq_zero]; rw [← h.serreF21]; abel
  have L1E1 := tle h.l1e1
  have L1E2 := tle h.l1e2
  have L2E1 := tle h.l2e1
  have L2E2 := tle h.l2e2
  have L1F1 := tle h.l1f1
  have L1F2 := tle h.l1f2
  have L2F1 := tle h.l2f1
  have L2F2 := tle h.l2f2
  have M1E1 := tle m1e1
  have M1E2 := tle m1e2
  have M1F1 := tle m1f1
  have M1F2 := tle m1f2
  have M2E1 := tle m2e1
  have M2E2 := tle m2e2
  have M2F1 := tle m2f1
  have M2F2 := tle m2f2
  have C1 := tle h.l1m1
  have C2 := tle h.m1l1
  have C3 := tle h.l2m2
  have C4 := tle h.m2l2
  have R1 := tle l2l1
  have R2 := tle m2l1
  have R3 := tle l2m1
  have R4 := tle m2m1
  have EF1 := tle e1f1'
  have EF2 := tle e2f2'
  have EF3 := tle h.e1f2
  have EF4 := tle h.e2f1
  have S1 := tle3 se1
  have S2 := tle3 se2
  have S3 := tle3 sf1
  have S4 := tle3 sf2
  have b1 := h.l1e1
  have b2 := h.l1e2
  have b3 := h.l2e1
  have b4 := h.l2e2
  have b5 := h.l1f1
  have b6 := h.l1f2
  have b7 := h.l2f1
  have b8 := h.l2f2
  have b9 := h.l1m1
  have b10 := h.m1l1
  have b11 := h.l2m2
  have b12 := h.m2l2
  have b13 := h.e1f2
  have b14 := h.e2f1
  simp only [zc, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, one_mul, mul_one, *]
  match_scalars <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem comm_f1 (h : Rels q e1 e2 f1 f2 l1 m1 l2 m2) (hq : q ≠ 0) (ht : q - q⁻¹ ≠ 0) :
    zc q e1 e2 f1 f2 l1 m1 l2 m2 * f1 = f1 * zc q e1 e2 f1 f2 l1 m1 l2 m2 := by
  have hq' : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h0
    apply ht
    field_simp
    linear_combination h0
  have hq3 : -1 + q ^ 2 ≠ 0 := by
    intro h0
    apply hq2
    linear_combination h0
  have m1e1 : m1 * e1 = q⁻¹ • (e1 * m1) := inv_conj l1 m1 e1 q hq h.l1m1 h.m1l1 h.l1e1
  have m1e2 : m1 * e2 = e2 * m1 := inv_conj1 l1 m1 e2 h.l1m1 h.m1l1 h.l1e2
  have m1f1 : m1 * f1 = q • (f1 * m1) := by
    have := inv_conj l1 m1 f1 q⁻¹ hq' h.l1m1 h.m1l1 h.l1f1
    rwa [inv_inv] at this
  have m1f2 : m1 * f2 = f2 * m1 := inv_conj1 l1 m1 f2 h.l1m1 h.m1l1 h.l1f2
  have m2e1 : m2 * e1 = e1 * m2 := inv_conj1 l2 m2 e1 h.l2m2 h.m2l2 h.l2e1
  have m2e2 : m2 * e2 = q⁻¹ • (e2 * m2) := inv_conj l2 m2 e2 q hq h.l2m2 h.m2l2 h.l2e2
  have m2f1 : m2 * f1 = f1 * m2 := inv_conj1 l2 m2 f1 h.l2m2 h.m2l2 h.l2f1
  have m2f2 : m2 * f2 = q • (f2 * m2) := by
    have := inv_conj l2 m2 f2 q⁻¹ hq' h.l2m2 h.m2l2 h.l2f2
    rwa [inv_inv] at this
  have l2l1 : l2 * l1 = l1 * l2 := h.l1l2.symm
  have m2l1 : m2 * l1 = l1 * m2 := h.l1m2.symm
  have l2m1 : l2 * m1 = m1 * l2 := h.m1l2.symm
  have m2m1 : m2 * m1 = m1 * m2 := h.m1m2.symm
  have e1f1' : e1 * f1 = f1 * e1 + (q - q⁻¹)⁻¹ • (l1 * l1 * m2 - m1 * m1 * l2) := by
    rw [← h.e1f1]; abel
  have e2f2' : e2 * f2 = f2 * e2 + (q - q⁻¹)⁻¹ • (l2 * l2 * m1 - m2 * m2 * l1) := by
    rw [← h.e2f2]; abel
  have se1 : e2 * e1 * e1 = (q + q⁻¹) • (e1 * e2 * e1) - e1 * e1 * e2 := by
    rw [← sub_eq_zero]; rw [← h.serreE12]; abel
  have se2 : e1 * e2 * e2 = (q + q⁻¹) • (e2 * e1 * e2) - e2 * e2 * e1 := by
    rw [← sub_eq_zero]; rw [← h.serreE21]; abel
  have sf1 : f2 * f1 * f1 = (q + q⁻¹) • (f1 * f2 * f1) - f1 * f1 * f2 := by
    rw [← sub_eq_zero]; rw [← h.serreF12]; abel
  have sf2 : f1 * f2 * f2 = (q + q⁻¹) • (f2 * f1 * f2) - f2 * f2 * f1 := by
    rw [← sub_eq_zero]; rw [← h.serreF21]; abel
  have L1E1 := tle h.l1e1
  have L1E2 := tle h.l1e2
  have L2E1 := tle h.l2e1
  have L2E2 := tle h.l2e2
  have L1F1 := tle h.l1f1
  have L1F2 := tle h.l1f2
  have L2F1 := tle h.l2f1
  have L2F2 := tle h.l2f2
  have M1E1 := tle m1e1
  have M1E2 := tle m1e2
  have M1F1 := tle m1f1
  have M1F2 := tle m1f2
  have M2E1 := tle m2e1
  have M2E2 := tle m2e2
  have M2F1 := tle m2f1
  have M2F2 := tle m2f2
  have C1 := tle h.l1m1
  have C2 := tle h.m1l1
  have C3 := tle h.l2m2
  have C4 := tle h.m2l2
  have R1 := tle l2l1
  have R2 := tle m2l1
  have R3 := tle l2m1
  have R4 := tle m2m1
  have EF1 := tle e1f1'
  have EF2 := tle e2f2'
  have EF3 := tle h.e1f2
  have EF4 := tle h.e2f1
  have S1 := tle3 se1
  have S2 := tle3 se2
  have S3 := tle3 sf1
  have S4 := tle3 sf2
  have b1 := h.l1e1
  have b2 := h.l1e2
  have b3 := h.l2e1
  have b4 := h.l2e2
  have b5 := h.l1f1
  have b6 := h.l1f2
  have b7 := h.l2f1
  have b8 := h.l2f2
  have b9 := h.l1m1
  have b10 := h.m1l1
  have b11 := h.l2m2
  have b12 := h.m2l2
  have b13 := h.e1f2
  have b14 := h.e2f1
  simp only [zc, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_one, *]
  match_scalars <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem comm_f2 (h : Rels q e1 e2 f1 f2 l1 m1 l2 m2) (hq : q ≠ 0) (ht : q - q⁻¹ ≠ 0) :
    zc q e1 e2 f1 f2 l1 m1 l2 m2 * f2 = f2 * zc q e1 e2 f1 f2 l1 m1 l2 m2 := by
  have hq' : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h0
    apply ht
    field_simp
    linear_combination h0
  have hq3 : -1 + q ^ 2 ≠ 0 := by
    intro h0
    apply hq2
    linear_combination h0
  have m1e1 : m1 * e1 = q⁻¹ • (e1 * m1) := inv_conj l1 m1 e1 q hq h.l1m1 h.m1l1 h.l1e1
  have m1e2 : m1 * e2 = e2 * m1 := inv_conj1 l1 m1 e2 h.l1m1 h.m1l1 h.l1e2
  have m1f1 : m1 * f1 = q • (f1 * m1) := by
    have := inv_conj l1 m1 f1 q⁻¹ hq' h.l1m1 h.m1l1 h.l1f1
    rwa [inv_inv] at this
  have m1f2 : m1 * f2 = f2 * m1 := inv_conj1 l1 m1 f2 h.l1m1 h.m1l1 h.l1f2
  have m2e1 : m2 * e1 = e1 * m2 := inv_conj1 l2 m2 e1 h.l2m2 h.m2l2 h.l2e1
  have m2e2 : m2 * e2 = q⁻¹ • (e2 * m2) := inv_conj l2 m2 e2 q hq h.l2m2 h.m2l2 h.l2e2
  have m2f1 : m2 * f1 = f1 * m2 := inv_conj1 l2 m2 f1 h.l2m2 h.m2l2 h.l2f1
  have m2f2 : m2 * f2 = q • (f2 * m2) := by
    have := inv_conj l2 m2 f2 q⁻¹ hq' h.l2m2 h.m2l2 h.l2f2
    rwa [inv_inv] at this
  have l2l1 : l2 * l1 = l1 * l2 := h.l1l2.symm
  have m2l1 : m2 * l1 = l1 * m2 := h.l1m2.symm
  have l2m1 : l2 * m1 = m1 * l2 := h.m1l2.symm
  have m2m1 : m2 * m1 = m1 * m2 := h.m1m2.symm
  have e1f1' : e1 * f1 = f1 * e1 + (q - q⁻¹)⁻¹ • (l1 * l1 * m2 - m1 * m1 * l2) := by
    rw [← h.e1f1]; abel
  have e2f2' : e2 * f2 = f2 * e2 + (q - q⁻¹)⁻¹ • (l2 * l2 * m1 - m2 * m2 * l1) := by
    rw [← h.e2f2]; abel
  have se1 : e2 * e1 * e1 = (q + q⁻¹) • (e1 * e2 * e1) - e1 * e1 * e2 := by
    rw [← sub_eq_zero]; rw [← h.serreE12]; abel
  have se2 : e1 * e2 * e2 = (q + q⁻¹) • (e2 * e1 * e2) - e2 * e2 * e1 := by
    rw [← sub_eq_zero]; rw [← h.serreE21]; abel
  have sf1 : f2 * f1 * f1 = (q + q⁻¹) • (f1 * f2 * f1) - f1 * f1 * f2 := by
    rw [← sub_eq_zero]; rw [← h.serreF12]; abel
  have sf2 : f1 * f2 * f2 = (q + q⁻¹) • (f2 * f1 * f2) - f2 * f2 * f1 := by
    rw [← sub_eq_zero]; rw [← h.serreF21]; abel
  have L1E1 := tle h.l1e1
  have L1E2 := tle h.l1e2
  have L2E1 := tle h.l2e1
  have L2E2 := tle h.l2e2
  have L1F1 := tle h.l1f1
  have L1F2 := tle h.l1f2
  have L2F1 := tle h.l2f1
  have L2F2 := tle h.l2f2
  have M1E1 := tle m1e1
  have M1E2 := tle m1e2
  have M1F1 := tle m1f1
  have M1F2 := tle m1f2
  have M2E1 := tle m2e1
  have M2E2 := tle m2e2
  have M2F1 := tle m2f1
  have M2F2 := tle m2f2
  have C1 := tle h.l1m1
  have C2 := tle h.m1l1
  have C3 := tle h.l2m2
  have C4 := tle h.m2l2
  have R1 := tle l2l1
  have R2 := tle m2l1
  have R3 := tle l2m1
  have R4 := tle m2m1
  have EF1 := tle e1f1'
  have EF2 := tle e2f2'
  have EF3 := tle h.e1f2
  have EF4 := tle h.e2f1
  have S1 := tle3 se1
  have S2 := tle3 se2
  have S3 := tle3 sf1
  have S4 := tle3 sf2
  have b1 := h.l1e1
  have b2 := h.l1e2
  have b3 := h.l2e1
  have b4 := h.l2e2
  have b5 := h.l1f1
  have b6 := h.l1f2
  have b7 := h.l2f1
  have b8 := h.l2f2
  have b9 := h.l1m1
  have b10 := h.m1l1
  have b11 := h.l2m2
  have b12 := h.m2l2
  have b13 := h.e1f2
  have b14 := h.e2f1
  simp only [zc, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, one_mul, mul_one, *]
  match_scalars <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
theorem comm_l1 (h : Rels q e1 e2 f1 f2 l1 m1 l2 m2) (hq : q ≠ 0) (ht : q - q⁻¹ ≠ 0) :
    zc q e1 e2 f1 f2 l1 m1 l2 m2 * l1 = l1 * zc q e1 e2 f1 f2 l1 m1 l2 m2 := by
  have hq' : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h0
    apply ht
    field_simp
    linear_combination h0
  have hq3 : -1 + q ^ 2 ≠ 0 := by
    intro h0
    apply hq2
    linear_combination h0
  have m1e1 : m1 * e1 = q⁻¹ • (e1 * m1) := inv_conj l1 m1 e1 q hq h.l1m1 h.m1l1 h.l1e1
  have m1e2 : m1 * e2 = e2 * m1 := inv_conj1 l1 m1 e2 h.l1m1 h.m1l1 h.l1e2
  have m1f1 : m1 * f1 = q • (f1 * m1) := by
    have := inv_conj l1 m1 f1 q⁻¹ hq' h.l1m1 h.m1l1 h.l1f1
    rwa [inv_inv] at this
  have m1f2 : m1 * f2 = f2 * m1 := inv_conj1 l1 m1 f2 h.l1m1 h.m1l1 h.l1f2
  have m2e1 : m2 * e1 = e1 * m2 := inv_conj1 l2 m2 e1 h.l2m2 h.m2l2 h.l2e1
  have m2e2 : m2 * e2 = q⁻¹ • (e2 * m2) := inv_conj l2 m2 e2 q hq h.l2m2 h.m2l2 h.l2e2
  have m2f1 : m2 * f1 = f1 * m2 := inv_conj1 l2 m2 f1 h.l2m2 h.m2l2 h.l2f1
  have m2f2 : m2 * f2 = q • (f2 * m2) := by
    have := inv_conj l2 m2 f2 q⁻¹ hq' h.l2m2 h.m2l2 h.l2f2
    rwa [inv_inv] at this
  have l2l1 : l2 * l1 = l1 * l2 := h.l1l2.symm
  have m2l1 : m2 * l1 = l1 * m2 := h.l1m2.symm
  have l2m1 : l2 * m1 = m1 * l2 := h.m1l2.symm
  have m2m1 : m2 * m1 = m1 * m2 := h.m1m2.symm
  have e1f1' : e1 * f1 = f1 * e1 + (q - q⁻¹)⁻¹ • (l1 * l1 * m2 - m1 * m1 * l2) := by
    rw [← h.e1f1]; abel
  have e2f2' : e2 * f2 = f2 * e2 + (q - q⁻¹)⁻¹ • (l2 * l2 * m1 - m2 * m2 * l1) := by
    rw [← h.e2f2]; abel
  have se1 : e2 * e1 * e1 = (q + q⁻¹) • (e1 * e2 * e1) - e1 * e1 * e2 := by
    rw [← sub_eq_zero]; rw [← h.serreE12]; abel
  have se2 : e1 * e2 * e2 = (q + q⁻¹) • (e2 * e1 * e2) - e2 * e2 * e1 := by
    rw [← sub_eq_zero]; rw [← h.serreE21]; abel
  have sf1 : f2 * f1 * f1 = (q + q⁻¹) • (f1 * f2 * f1) - f1 * f1 * f2 := by
    rw [← sub_eq_zero]; rw [← h.serreF12]; abel
  have sf2 : f1 * f2 * f2 = (q + q⁻¹) • (f2 * f1 * f2) - f2 * f2 * f1 := by
    rw [← sub_eq_zero]; rw [← h.serreF21]; abel
  have L1E1 := tle h.l1e1
  have L1E2 := tle h.l1e2
  have L2E1 := tle h.l2e1
  have L2E2 := tle h.l2e2
  have L1F1 := tle h.l1f1
  have L1F2 := tle h.l1f2
  have L2F1 := tle h.l2f1
  have L2F2 := tle h.l2f2
  have M1E1 := tle m1e1
  have M1E2 := tle m1e2
  have M1F1 := tle m1f1
  have M1F2 := tle m1f2
  have M2E1 := tle m2e1
  have M2E2 := tle m2e2
  have M2F1 := tle m2f1
  have M2F2 := tle m2f2
  have C1 := tle h.l1m1
  have C2 := tle h.m1l1
  have C3 := tle h.l2m2
  have C4 := tle h.m2l2
  have R1 := tle l2l1
  have R2 := tle m2l1
  have R3 := tle l2m1
  have R4 := tle m2m1
  have EF1 := tle e1f1'
  have EF2 := tle e2f2'
  have EF3 := tle h.e1f2
  have EF4 := tle h.e2f1
  have S1 := tle3 se1
  have S2 := tle3 se2
  have S3 := tle3 sf1
  have S4 := tle3 sf2
  have b1 := h.l1e1
  have b2 := h.l1e2
  have b3 := h.l2e1
  have b4 := h.l2e2
  have b5 := h.l1f1
  have b6 := h.l1f2
  have b7 := h.l2f1
  have b8 := h.l2f2
  have b9 := h.l1m1
  have b10 := h.m1l1
  have b11 := h.l2m2
  have b12 := h.m2l2
  have b13 := h.e1f2
  have b14 := h.e2f1
  simp only [zc, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, one_mul, mul_one, *]
  match_scalars <;> field_simp

set_option maxHeartbeats 1000000 in
theorem comm_m1 (h : Rels q e1 e2 f1 f2 l1 m1 l2 m2) (hq : q ≠ 0) (ht : q - q⁻¹ ≠ 0) :
    zc q e1 e2 f1 f2 l1 m1 l2 m2 * m1 = m1 * zc q e1 e2 f1 f2 l1 m1 l2 m2 := by
  have hq' : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h0
    apply ht
    field_simp
    linear_combination h0
  have hq3 : -1 + q ^ 2 ≠ 0 := by
    intro h0
    apply hq2
    linear_combination h0
  have m1e1 : m1 * e1 = q⁻¹ • (e1 * m1) := inv_conj l1 m1 e1 q hq h.l1m1 h.m1l1 h.l1e1
  have m1e2 : m1 * e2 = e2 * m1 := inv_conj1 l1 m1 e2 h.l1m1 h.m1l1 h.l1e2
  have m1f1 : m1 * f1 = q • (f1 * m1) := by
    have := inv_conj l1 m1 f1 q⁻¹ hq' h.l1m1 h.m1l1 h.l1f1
    rwa [inv_inv] at this
  have m1f2 : m1 * f2 = f2 * m1 := inv_conj1 l1 m1 f2 h.l1m1 h.m1l1 h.l1f2
  have m2e1 : m2 * e1 = e1 * m2 := inv_conj1 l2 m2 e1 h.l2m2 h.m2l2 h.l2e1
  have m2e2 : m2 * e2 = q⁻¹ • (e2 * m2) := inv_conj l2 m2 e2 q hq h.l2m2 h.m2l2 h.l2e2
  have m2f1 : m2 * f1 = f1 * m2 := inv_conj1 l2 m2 f1 h.l2m2 h.m2l2 h.l2f1
  have m2f2 : m2 * f2 = q • (f2 * m2) := by
    have := inv_conj l2 m2 f2 q⁻¹ hq' h.l2m2 h.m2l2 h.l2f2
    rwa [inv_inv] at this
  have l2l1 : l2 * l1 = l1 * l2 := h.l1l2.symm
  have m2l1 : m2 * l1 = l1 * m2 := h.l1m2.symm
  have l2m1 : l2 * m1 = m1 * l2 := h.m1l2.symm
  have m2m1 : m2 * m1 = m1 * m2 := h.m1m2.symm
  have e1f1' : e1 * f1 = f1 * e1 + (q - q⁻¹)⁻¹ • (l1 * l1 * m2 - m1 * m1 * l2) := by
    rw [← h.e1f1]; abel
  have e2f2' : e2 * f2 = f2 * e2 + (q - q⁻¹)⁻¹ • (l2 * l2 * m1 - m2 * m2 * l1) := by
    rw [← h.e2f2]; abel
  have se1 : e2 * e1 * e1 = (q + q⁻¹) • (e1 * e2 * e1) - e1 * e1 * e2 := by
    rw [← sub_eq_zero]; rw [← h.serreE12]; abel
  have se2 : e1 * e2 * e2 = (q + q⁻¹) • (e2 * e1 * e2) - e2 * e2 * e1 := by
    rw [← sub_eq_zero]; rw [← h.serreE21]; abel
  have sf1 : f2 * f1 * f1 = (q + q⁻¹) • (f1 * f2 * f1) - f1 * f1 * f2 := by
    rw [← sub_eq_zero]; rw [← h.serreF12]; abel
  have sf2 : f1 * f2 * f2 = (q + q⁻¹) • (f2 * f1 * f2) - f2 * f2 * f1 := by
    rw [← sub_eq_zero]; rw [← h.serreF21]; abel
  have L1E1 := tle h.l1e1
  have L1E2 := tle h.l1e2
  have L2E1 := tle h.l2e1
  have L2E2 := tle h.l2e2
  have L1F1 := tle h.l1f1
  have L1F2 := tle h.l1f2
  have L2F1 := tle h.l2f1
  have L2F2 := tle h.l2f2
  have M1E1 := tle m1e1
  have M1E2 := tle m1e2
  have M1F1 := tle m1f1
  have M1F2 := tle m1f2
  have M2E1 := tle m2e1
  have M2E2 := tle m2e2
  have M2F1 := tle m2f1
  have M2F2 := tle m2f2
  have C1 := tle h.l1m1
  have C2 := tle h.m1l1
  have C3 := tle h.l2m2
  have C4 := tle h.m2l2
  have R1 := tle l2l1
  have R2 := tle m2l1
  have R3 := tle l2m1
  have R4 := tle m2m1
  have EF1 := tle e1f1'
  have EF2 := tle e2f2'
  have EF3 := tle h.e1f2
  have EF4 := tle h.e2f1
  have S1 := tle3 se1
  have S2 := tle3 se2
  have S3 := tle3 sf1
  have S4 := tle3 sf2
  have b1 := h.l1e1
  have b2 := h.l1e2
  have b3 := h.l2e1
  have b4 := h.l2e2
  have b5 := h.l1f1
  have b6 := h.l1f2
  have b7 := h.l2f1
  have b8 := h.l2f2
  have b9 := h.l1m1
  have b10 := h.m1l1
  have b11 := h.l2m2
  have b12 := h.m2l2
  have b13 := h.e1f2
  have b14 := h.e2f1
  simp only [zc, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, one_mul, mul_one, *]
  match_scalars <;> field_simp

set_option maxHeartbeats 1000000 in
theorem comm_l2 (h : Rels q e1 e2 f1 f2 l1 m1 l2 m2) (hq : q ≠ 0) (ht : q - q⁻¹ ≠ 0) :
    zc q e1 e2 f1 f2 l1 m1 l2 m2 * l2 = l2 * zc q e1 e2 f1 f2 l1 m1 l2 m2 := by
  have hq' : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h0
    apply ht
    field_simp
    linear_combination h0
  have hq3 : -1 + q ^ 2 ≠ 0 := by
    intro h0
    apply hq2
    linear_combination h0
  have m1e1 : m1 * e1 = q⁻¹ • (e1 * m1) := inv_conj l1 m1 e1 q hq h.l1m1 h.m1l1 h.l1e1
  have m1e2 : m1 * e2 = e2 * m1 := inv_conj1 l1 m1 e2 h.l1m1 h.m1l1 h.l1e2
  have m1f1 : m1 * f1 = q • (f1 * m1) := by
    have := inv_conj l1 m1 f1 q⁻¹ hq' h.l1m1 h.m1l1 h.l1f1
    rwa [inv_inv] at this
  have m1f2 : m1 * f2 = f2 * m1 := inv_conj1 l1 m1 f2 h.l1m1 h.m1l1 h.l1f2
  have m2e1 : m2 * e1 = e1 * m2 := inv_conj1 l2 m2 e1 h.l2m2 h.m2l2 h.l2e1
  have m2e2 : m2 * e2 = q⁻¹ • (e2 * m2) := inv_conj l2 m2 e2 q hq h.l2m2 h.m2l2 h.l2e2
  have m2f1 : m2 * f1 = f1 * m2 := inv_conj1 l2 m2 f1 h.l2m2 h.m2l2 h.l2f1
  have m2f2 : m2 * f2 = q • (f2 * m2) := by
    have := inv_conj l2 m2 f2 q⁻¹ hq' h.l2m2 h.m2l2 h.l2f2
    rwa [inv_inv] at this
  have l2l1 : l2 * l1 = l1 * l2 := h.l1l2.symm
  have m2l1 : m2 * l1 = l1 * m2 := h.l1m2.symm
  have l2m1 : l2 * m1 = m1 * l2 := h.m1l2.symm
  have m2m1 : m2 * m1 = m1 * m2 := h.m1m2.symm
  have e1f1' : e1 * f1 = f1 * e1 + (q - q⁻¹)⁻¹ • (l1 * l1 * m2 - m1 * m1 * l2) := by
    rw [← h.e1f1]; abel
  have e2f2' : e2 * f2 = f2 * e2 + (q - q⁻¹)⁻¹ • (l2 * l2 * m1 - m2 * m2 * l1) := by
    rw [← h.e2f2]; abel
  have se1 : e2 * e1 * e1 = (q + q⁻¹) • (e1 * e2 * e1) - e1 * e1 * e2 := by
    rw [← sub_eq_zero]; rw [← h.serreE12]; abel
  have se2 : e1 * e2 * e2 = (q + q⁻¹) • (e2 * e1 * e2) - e2 * e2 * e1 := by
    rw [← sub_eq_zero]; rw [← h.serreE21]; abel
  have sf1 : f2 * f1 * f1 = (q + q⁻¹) • (f1 * f2 * f1) - f1 * f1 * f2 := by
    rw [← sub_eq_zero]; rw [← h.serreF12]; abel
  have sf2 : f1 * f2 * f2 = (q + q⁻¹) • (f2 * f1 * f2) - f2 * f2 * f1 := by
    rw [← sub_eq_zero]; rw [← h.serreF21]; abel
  have L1E1 := tle h.l1e1
  have L1E2 := tle h.l1e2
  have L2E1 := tle h.l2e1
  have L2E2 := tle h.l2e2
  have L1F1 := tle h.l1f1
  have L1F2 := tle h.l1f2
  have L2F1 := tle h.l2f1
  have L2F2 := tle h.l2f2
  have M1E1 := tle m1e1
  have M1E2 := tle m1e2
  have M1F1 := tle m1f1
  have M1F2 := tle m1f2
  have M2E1 := tle m2e1
  have M2E2 := tle m2e2
  have M2F1 := tle m2f1
  have M2F2 := tle m2f2
  have C1 := tle h.l1m1
  have C2 := tle h.m1l1
  have C3 := tle h.l2m2
  have C4 := tle h.m2l2
  have R1 := tle l2l1
  have R2 := tle m2l1
  have R3 := tle l2m1
  have R4 := tle m2m1
  have EF1 := tle e1f1'
  have EF2 := tle e2f2'
  have EF3 := tle h.e1f2
  have EF4 := tle h.e2f1
  have S1 := tle3 se1
  have S2 := tle3 se2
  have S3 := tle3 sf1
  have S4 := tle3 sf2
  have b1 := h.l1e1
  have b2 := h.l1e2
  have b3 := h.l2e1
  have b4 := h.l2e2
  have b5 := h.l1f1
  have b6 := h.l1f2
  have b7 := h.l2f1
  have b8 := h.l2f2
  have b9 := h.l1m1
  have b10 := h.m1l1
  have b11 := h.l2m2
  have b12 := h.m2l2
  have b13 := h.e1f2
  have b14 := h.e2f1
  simp only [zc, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, one_mul, mul_one, *]
  match_scalars <;> field_simp

set_option maxHeartbeats 1000000 in
theorem comm_m2 (h : Rels q e1 e2 f1 f2 l1 m1 l2 m2) (hq : q ≠ 0) (ht : q - q⁻¹ ≠ 0) :
    zc q e1 e2 f1 f2 l1 m1 l2 m2 * m2 = m2 * zc q e1 e2 f1 f2 l1 m1 l2 m2 := by
  have hq' : q⁻¹ ≠ 0 := inv_ne_zero hq
  have hq2 : q ^ 2 - 1 ≠ 0 := by
    intro h0
    apply ht
    field_simp
    linear_combination h0
  have hq3 : -1 + q ^ 2 ≠ 0 := by
    intro h0
    apply hq2
    linear_combination h0
  have m1e1 : m1 * e1 = q⁻¹ • (e1 * m1) := inv_conj l1 m1 e1 q hq h.l1m1 h.m1l1 h.l1e1
  have m1e2 : m1 * e2 = e2 * m1 := inv_conj1 l1 m1 e2 h.l1m1 h.m1l1 h.l1e2
  have m1f1 : m1 * f1 = q • (f1 * m1) := by
    have := inv_conj l1 m1 f1 q⁻¹ hq' h.l1m1 h.m1l1 h.l1f1
    rwa [inv_inv] at this
  have m1f2 : m1 * f2 = f2 * m1 := inv_conj1 l1 m1 f2 h.l1m1 h.m1l1 h.l1f2
  have m2e1 : m2 * e1 = e1 * m2 := inv_conj1 l2 m2 e1 h.l2m2 h.m2l2 h.l2e1
  have m2e2 : m2 * e2 = q⁻¹ • (e2 * m2) := inv_conj l2 m2 e2 q hq h.l2m2 h.m2l2 h.l2e2
  have m2f1 : m2 * f1 = f1 * m2 := inv_conj1 l2 m2 f1 h.l2m2 h.m2l2 h.l2f1
  have m2f2 : m2 * f2 = q • (f2 * m2) := by
    have := inv_conj l2 m2 f2 q⁻¹ hq' h.l2m2 h.m2l2 h.l2f2
    rwa [inv_inv] at this
  have l2l1 : l2 * l1 = l1 * l2 := h.l1l2.symm
  have m2l1 : m2 * l1 = l1 * m2 := h.l1m2.symm
  have l2m1 : l2 * m1 = m1 * l2 := h.m1l2.symm
  have m2m1 : m2 * m1 = m1 * m2 := h.m1m2.symm
  have e1f1' : e1 * f1 = f1 * e1 + (q - q⁻¹)⁻¹ • (l1 * l1 * m2 - m1 * m1 * l2) := by
    rw [← h.e1f1]; abel
  have e2f2' : e2 * f2 = f2 * e2 + (q - q⁻¹)⁻¹ • (l2 * l2 * m1 - m2 * m2 * l1) := by
    rw [← h.e2f2]; abel
  have se1 : e2 * e1 * e1 = (q + q⁻¹) • (e1 * e2 * e1) - e1 * e1 * e2 := by
    rw [← sub_eq_zero]; rw [← h.serreE12]; abel
  have se2 : e1 * e2 * e2 = (q + q⁻¹) • (e2 * e1 * e2) - e2 * e2 * e1 := by
    rw [← sub_eq_zero]; rw [← h.serreE21]; abel
  have sf1 : f2 * f1 * f1 = (q + q⁻¹) • (f1 * f2 * f1) - f1 * f1 * f2 := by
    rw [← sub_eq_zero]; rw [← h.serreF12]; abel
  have sf2 : f1 * f2 * f2 = (q + q⁻¹) • (f2 * f1 * f2) - f2 * f2 * f1 := by
    rw [← sub_eq_zero]; rw [← h.serreF21]; abel
  have L1E1 := tle h.l1e1
  have L1E2 := tle h.l1e2
  have L2E1 := tle h.l2e1
  have L2E2 := tle h.l2e2
  have L1F1 := tle h.l1f1
  have L1F2 := tle h.l1f2
  have L2F1 := tle h.l2f1
  have L2F2 := tle h.l2f2
  have M1E1 := tle m1e1
  have M1E2 := tle m1e2
  have M1F1 := tle m1f1
  have M1F2 := tle m1f2
  have M2E1 := tle m2e1
  have M2E2 := tle m2e2
  have M2F1 := tle m2f1
  have M2F2 := tle m2f2
  have C1 := tle h.l1m1
  have C2 := tle h.m1l1
  have C3 := tle h.l2m2
  have C4 := tle h.m2l2
  have R1 := tle l2l1
  have R2 := tle m2l1
  have R3 := tle l2m1
  have R4 := tle m2m1
  have EF1 := tle e1f1'
  have EF2 := tle e2f2'
  have EF3 := tle h.e1f2
  have EF4 := tle h.e2f1
  have S1 := tle3 se1
  have S2 := tle3 se2
  have S3 := tle3 sf1
  have S4 := tle3 sf2
  have b1 := h.l1e1
  have b2 := h.l1e2
  have b3 := h.l2e1
  have b4 := h.l2e2
  have b5 := h.l1f1
  have b6 := h.l1f2
  have b7 := h.l2f1
  have b8 := h.l2f2
  have b9 := h.l1m1
  have b10 := h.m1l1
  have b11 := h.l2m2
  have b12 := h.m2l2
  have b13 := h.e1f2
  have b14 := h.e2f1
  simp only [zc, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, mul_smul_comm,
    smul_mul_assoc, smul_smul, one_mul, mul_one, *]
  match_scalars <;> field_simp

theorem Rels.swap (h : Rels q e1 e2 f1 f2 l1 m1 l2 m2) : Rels q e2 e1 f2 f1 l2 m2 l1 m1 where
  l1m1 := h.l2m2
  m1l1 := h.m2l2
  l2m2 := h.l1m1
  m2l2 := h.m1l1
  l1l2 := h.l1l2.symm
  l1m2 := h.m1l2.symm
  m1l2 := h.l1m2.symm
  m1m2 := h.m1m2.symm
  l1e1 := h.l2e2
  l1e2 := h.l2e1
  l2e1 := h.l1e2
  l2e2 := h.l1e1
  l1f1 := h.l2f2
  l1f2 := h.l2f1
  l2f1 := h.l1f2
  l2f2 := h.l1f1
  e1f1 := h.e2f2
  e2f2 := h.e1f1
  e1f2 := h.e2f1
  e2f1 := h.e1f2
  serreE12 := h.serreE21
  serreE21 := h.serreE12
  serreF12 := h.serreF21
  serreF21 := h.serreF12

end aux

lemma central_of_gens {k : Type} [Field k] {q : k} (z : U k q)
    (h : ∀ a : Gen, z * g k q a = g k q a * z) (x : U k q) : z * x = x * z := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k q) x
  induction y using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.commutes]
  | grade1 a => exact h a
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]

theorem OMA.solution : type_of% @OMA.S_mo_223927.main := by
  intro k _ q hq ht x
  have h := rels_U q
  refine ⟨?_, ?_⟩
  · refine central_of_gens _ (fun a => ?_) x
    cases a
    · exact comm_e1 h hq ht
    · exact comm_e2 h hq ht
    · exact comm_f1 h hq ht
    · exact comm_f2 h hq ht
    · exact comm_l1 h hq ht
    · exact comm_m1 h hq ht
    · exact comm_l2 h hq ht
    · exact comm_m2 h hq ht
  · refine central_of_gens _ (fun a => ?_) x
    cases a
    · exact comm_e2 h.swap hq ht
    · exact comm_e1 h.swap hq ht
    · exact comm_f2 h.swap hq ht
    · exact comm_f1 h.swap hq ht
    · exact comm_l2 h.swap hq ht
    · exact comm_m2 h.swap hq ht
    · exact comm_l1 h.swap hq ht
    · exact comm_m1 h.swap hq ht
