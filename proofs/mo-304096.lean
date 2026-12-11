import OMAStatements.S_mo_304096
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace MO304096

open OMA.S_mo_304096

def smul4 (t : ℝ) (p : Four) : Four :=
  ⟨t * p.x, t * p.y, t * p.u, t * p.v⟩

private lemma val_smul_right (t : ℝ) (L p : Four) :
    val L (smul4 t p) = t * val L p := by
  simp only [val, smul4]; ring

private lemma val_smul_left (t : ℝ) (L p : Four) :
    val (smul4 t L) p = t * val L p := by
  simp only [val, smul4]; ring

lemma samePoint_refl (p : Four) : samePoint p p :=
  fun _ => Iff.rfl

lemma samePoint_symm {p q : Four} (h : samePoint p q) : samePoint q p :=
  fun L => (h L).symm

lemma samePoint_trans {p q r : Four} (h1 : samePoint p q) (h2 : samePoint q r) :
    samePoint p r :=
  fun L => (h1 L).trans (h2 L)

lemma samePoint_smul {t : ℝ} (ht : t ≠ 0) (p : Four) :
    samePoint (smul4 t p) p := by
  intro L
  simp only [onPlane, val_smul_right, mul_eq_zero, ht, false_or]

private lemma samePlane_symm {p q : Four} (h : samePlane p q) : samePlane q p :=
  fun X => (h X).symm

lemma step_congr {p A A' B B' A₁ A₁' B₁ B₁' : Four}
    (hs : step p A A' B B')
    (hA : samePoint A A₁) (hA' : samePoint A' A₁')
    (hB : samePoint B B₁) (hB' : samePoint B' B₁') :
    step p A₁ A₁' B₁ B₁' := by
  refine ⟨(hA p).mp hs.1, (hA' p).mp hs.2.1, (hB p).mp hs.2.2.1,
    (hB' p).mp hs.2.2.2.1, hs.2.2.2.2.1, ?_⟩
  intro H hH h1 h2 h3
  exact hs.2.2.2.2.2 H hH ((hA H).mpr h1) ((hA' H).mpr h2) ((hB H).mpr h3)

private lemma proper_of_ne (p : Four) (h : p.x ≠ 0 ∨ p.y ≠ 0 ∨ p.u ≠ 0 ∨ p.v ≠ 0) :
    proper p := by
  rcases h with hx | hy | hu | hv
  · exact ⟨⟨1, 0, 0, 0⟩, by simp [val, hx]⟩
  · exact ⟨⟨0, 1, 0, 0⟩, by simp [val, hy]⟩
  · exact ⟨⟨0, 0, 1, 0⟩, by simp [val, hu]⟩
  · exact ⟨⟨0, 0, 0, 1⟩, by simp [val, hv]⟩

private lemma not_samePoint_of_val {p q L : Four} (h1 : onPlane L p) (h2 : ¬ onPlane L q) :
    ¬ samePoint p q :=
  fun h => h2 ((h L).mp h1)

private lemma eq_zero_of_samePoint_zero {p q : Four} (h : samePoint p q)
    (hp : p.x = 0 ∧ p.y = 0 ∧ p.u = 0 ∧ p.v = 0) :
    q.x = 0 ∧ q.y = 0 ∧ q.u = 0 ∧ q.v = 0 := by
  have hx : onPlane ⟨1, 0, 0, 0⟩ p := by simp [onPlane, val, hp.1]
  have hy : onPlane ⟨0, 1, 0, 0⟩ p := by simp [onPlane, val, hp.2.1]
  have hu : onPlane ⟨0, 0, 1, 0⟩ p := by simp [onPlane, val, hp.2.2.1]
  have hv : onPlane ⟨0, 0, 0, 1⟩ p := by simp [onPlane, val, hp.2.2.2]
  exact ⟨by simpa [onPlane, val] using (h ⟨1, 0, 0, 0⟩).mp hx,
    by simpa [onPlane, val] using (h ⟨0, 1, 0, 0⟩).mp hy,
    by simpa [onPlane, val] using (h ⟨0, 0, 1, 0⟩).mp hu,
    by simpa [onPlane, val] using (h ⟨0, 0, 0, 1⟩).mp hv⟩

private lemma det_eq_zero_of_samePoint {p q : Four} (h : samePoint p q) :
    p.x * q.y = p.y * q.x ∧ p.x * q.u = p.u * q.x ∧ p.x * q.v = p.v * q.x ∧
    p.y * q.u = p.u * q.y ∧ p.y * q.v = p.v * q.y ∧ p.u * q.v = p.v * q.u := by
  have h1 : onPlane ⟨p.y, -p.x, 0, 0⟩ p := by simp [onPlane, val]; ring
  have h2 : onPlane ⟨p.u, 0, -p.x, 0⟩ p := by simp [onPlane, val]; ring
  have h3 : onPlane ⟨p.v, 0, 0, -p.x⟩ p := by simp [onPlane, val]; ring
  have h4 : onPlane ⟨0, p.u, -p.y, 0⟩ p := by simp [onPlane, val]; ring
  have h5 : onPlane ⟨0, p.v, 0, -p.y⟩ p := by simp [onPlane, val]; ring
  have h6 : onPlane ⟨0, 0, p.v, -p.u⟩ p := by simp [onPlane, val]; ring
  have q1 := (h _).mp h1
  have q2 := (h _).mp h2
  have q3 := (h _).mp h3
  have q4 := (h _).mp h4
  have q5 := (h _).mp h5
  have q6 := (h _).mp h6
  simp only [onPlane, val] at q1 q2 q3 q4 q5 q6
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Parametrization of normalized conics (`A = 1, k = 0, l = 1`) -/

private def phiA (b c r s : ℝ) : Four :=
  ⟨r * s, s ^ 2, -(r ^ 2 + b * r * s + c * s ^ 2), 0⟩

private def phiB (b c m n r s : ℝ) : Four :=
  ⟨r * (m * r + n * s), s * (m * r + n * s), 0, -(r ^ 2 + b * r * s + c * s ^ 2)⟩

private lemma conicA_param {b c : ℝ} {P : Four} (hP : conic false 1 b c 0 1 P) :
    ∃ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) ∧ samePoint P (phiA b c r s) := by
  rcases hP with ⟨x, y, z, rfl, hne, heq⟩
  simp only [pack, Bool.false_eq_true, ↓reduceIte, binary, one_mul, zero_mul, zero_add] at heq ⊢
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by nlinarith
    subst hx
    have hz : z ≠ 0 := by
      rcases hne with h | h | h
      · exact (h rfl).elim
      · exact (h rfl).elim
      · exact h
    refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    have heqP : (⟨0, 0, z, 0⟩ : Four) = smul4 (-z) (phiA b c 1 0) := by
      simp only [smul4, phiA]; congr 1 <;> ring
    rw [heqP]
    exact samePoint_smul (neg_ne_zero.mpr hz) _
  · refine ⟨x, y, Or.inr hy, ?_⟩
    have heqP : phiA b c x y = smul4 y ⟨x, y, z, 0⟩ := by
      simp only [phiA, smul4]
      congr 1 <;> linarith
    rw [heqP]
    exact samePoint_symm (samePoint_smul hy _)

private lemma conicB_param {b c m n : ℝ} (smB : smoothSection 1 b c m n)
    {P : Four} (hP : conic true 1 b c m n P) :
    ∃ r s : ℝ, (r ≠ 0 ∨ s ≠ 0) ∧ samePoint P (phiB b c m n r s) := by
  rcases hP with ⟨x, y, z, rfl, hne, heq⟩
  simp only [pack, ↓reduceIte, binary, one_mul] at heq ⊢
  by_cases hL : m * x + n * y = 0
  · have hQ : x ^ 2 + b * x * y + c * y ^ 2 = 0 := by
      rw [hL, mul_zero, add_zero] at heq
      exact heq
    have hxy : x = 0 ∧ y = 0 := by
      by_contra h
      push Not at h
      have hne' : x ≠ 0 ∨ y ≠ 0 := by
        by_cases hx : x = 0
        · exact Or.inr (h hx)
        · exact Or.inl hx
      have := smB.2 x y hne' hL
      simp only [binary, one_mul] at this
      exact this hQ
    rcases hxy with ⟨rfl, rfl⟩
    have hz : z ≠ 0 := by
      rcases hne with h | h | h
      · exact (h rfl).elim
      · exact (h rfl).elim
      · exact h
    have hne_nm : -n ≠ 0 ∨ m ≠ 0 := by
      rcases smB.1 with hm | hn
      · exact Or.inr hm
      · exact Or.inl (neg_ne_zero.mpr hn)
    have hQnm : (-n) ^ 2 + b * (-n) * m + c * m ^ 2 ≠ 0 := by
      have := smB.2 (-n) m hne_nm (by ring)
      simpa [binary, one_mul] using this
    refine ⟨-n, m, hne_nm, ?_⟩
    have hphi : phiB b c m n (-n) m = smul4 (-((-n) ^ 2 + b * (-n) * m + c * m ^ 2) / z) ⟨0, 0, 0, z⟩ := by
      simp only [phiB, smul4]
      congr 1
      · ring
      · ring
      · ring
      · field_simp [hz]
    rw [hphi]
    exact samePoint_symm (samePoint_smul (div_ne_zero (neg_ne_zero.mpr hQnm) hz) _)
  · refine ⟨x, y, ?_, ?_⟩
    · by_contra h
      push Not at h
      rcases h with ⟨rfl, rfl⟩
      exact hL (by ring)
    · have heqP : phiB b c m n x y = smul4 (m * x + n * y) ⟨x, y, 0, z⟩ := by
        simp only [phiB, smul4]
        congr 1 <;> linarith
      rw [heqP]
      exact samePoint_symm (samePoint_smul hL _)

private lemma phiA_samePoint_iff {b c r₁ s₁ r₂ s₂ : ℝ}
    (h1 : r₁ ≠ 0 ∨ s₁ ≠ 0) (h2 : r₂ ≠ 0 ∨ s₂ ≠ 0) :
    samePoint (phiA b c r₁ s₁) (phiA b c r₂ s₂) ↔ r₁ * s₂ = r₂ * s₁ := by
  constructor
  · intro hs
    have hd := det_eq_zero_of_samePoint hs
    simp only [phiA] at hd
    by_cases hs1 : s₁ = 0
    · subst hs1
      have hr1 : r₁ ≠ 0 := h1.resolve_right (not_not.mpr rfl)
      have h0 : 0 = -(r₁ ^ 2 + b * r₁ * 0 + c * 0 ^ 2) * s₂ ^ 2 := by
        simpa using hd.2.2.2.1
      have hmul : r₁ ^ 2 * s₂ ^ 2 = 0 := by linarith
      have hs2 : s₂ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hr1))
      subst hs2; ring
    · by_cases hs2 : s₂ = 0
      · subst hs2
        have hr2 : r₂ ≠ 0 := h2.resolve_right (not_not.mpr rfl)
        have h0 : s₁ ^ 2 * -(r₂ ^ 2 + b * r₂ * 0 + c * 0 ^ 2) = 0 := by
          simpa using hd.2.2.2.1
        have hmul : s₁ ^ 2 * r₂ ^ 2 = 0 := by linarith
        exact (hs1 (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hr2)))).elim
      · have hxy := hd.1
        have : s₁ * s₂ * (r₁ * s₂ - r₂ * s₁) = 0 := by linarith
        have hmul : s₁ * s₂ ≠ 0 := mul_ne_zero hs1 hs2
        rcases mul_eq_zero.mp this with h0 | h0
        · exact (hmul h0).elim
        · linarith
  · intro heq
    by_cases hs2 : s₂ = 0
    · subst hs2
      have hr2 : r₂ ≠ 0 := h2.resolve_right (not_not.mpr rfl)
      have hs1 : s₁ = 0 := by
        have : r₂ * s₁ = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hr2
      subst hs1
      have hr1 : r₁ ≠ 0 := h1.resolve_right (not_not.mpr rfl)
      have hsc : phiA b c r₁ 0 = smul4 (r₁ ^ 2 / r₂ ^ 2) (phiA b c r₂ 0) := by
        simp only [phiA, smul4]
        congr 1
        · ring
        · ring
        · field_simp [hr2]; ring
        · ring
      rw [hsc]
      exact samePoint_smul (div_ne_zero (pow_ne_zero 2 hr1) (pow_ne_zero 2 hr2)) _
    · have hs1 : s₁ ≠ 0 := by
        intro h0; subst h0
        have hr1 : r₁ ≠ 0 := h1.resolve_right (not_not.mpr rfl)
        have : r₁ * s₂ = 0 := by linarith
        exact hr1 ((mul_eq_zero.mp this).resolve_right hs2)
      have hsc : phiA b c r₁ s₁ = smul4 ((s₁ / s₂) ^ 2) (phiA b c r₂ s₂) := by
        have hr : r₁ = (s₁ / s₂) * r₂ := by field_simp [hs2]; linarith
        simp only [phiA, smul4, hr]
        congr 1
        · field_simp [hs2]
        · field_simp [hs2]
        · field_simp [hs2]
        · ring
      rw [hsc]
      exact samePoint_smul (pow_ne_zero 2 (div_ne_zero hs1 hs2)) _

private lemma phiB_samePoint_iff {b c m n r₁ s₁ r₂ s₂ : ℝ} (smB : smoothSection 1 b c m n)
    (h1 : r₁ ≠ 0 ∨ s₁ ≠ 0) (h2 : r₂ ≠ 0 ∨ s₂ ≠ 0) :
    samePoint (phiB b c m n r₁ s₁) (phiB b c m n r₂ s₂) ↔ r₁ * s₂ = r₂ * s₁ := by
  constructor
  · intro hs
    have hd := det_eq_zero_of_samePoint hs
    simp only [phiB] at hd
    by_cases hL1 : m * r₁ + n * s₁ = 0
    · have hQ1 : r₁ ^ 2 + b * r₁ * s₁ + c * s₁ ^ 2 ≠ 0 := by
        simpa [binary, one_mul] using smB.2 r₁ s₁ h1 hL1
      have hxv := hd.2.2.1
      have hyv := hd.2.2.2.2.1
      rw [hL1, mul_zero, zero_mul] at hxv hyv
      have h0x : r₂ * (m * r₂ + n * s₂) = 0 := by
        have : -(r₁ ^ 2 + b * r₁ * s₁ + c * s₁ ^ 2) * (r₂ * (m * r₂ + n * s₂)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hQ1)
      have h0y : s₂ * (m * r₂ + n * s₂) = 0 := by
        have : -(r₁ ^ 2 + b * r₁ * s₁ + c * s₁ ^ 2) * (s₂ * (m * r₂ + n * s₂)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hQ1)
      have hL2 : m * r₂ + n * s₂ = 0 := by
        rcases h2 with hr2 | hs2
        · exact (mul_eq_zero.mp h0x).resolve_left hr2
        · exact (mul_eq_zero.mp h0y).resolve_left hs2
      rcases smB.1 with hm | hn
      · have : m * (r₁ * s₂ - r₂ * s₁) = (m * r₁ + n * s₁) * s₂ - (m * r₂ + n * s₂) * s₁ := by ring
        rw [hL1, hL2] at this
        have : m * (r₁ * s₂ - r₂ * s₁) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hm
        linarith
      · have : n * (r₁ * s₂ - r₂ * s₁) = (m * r₂ + n * s₂) * r₁ - (m * r₁ + n * s₁) * r₂ := by ring
        rw [hL1, hL2] at this
        have : n * (r₁ * s₂ - r₂ * s₁) = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_left hn
        linarith
    · by_cases hL2 : m * r₂ + n * s₂ = 0
      · have hQ2 : r₂ ^ 2 + b * r₂ * s₂ + c * s₂ ^ 2 ≠ 0 := by
          simpa [binary, one_mul] using smB.2 r₂ s₂ h2 hL2
        have hxv := hd.2.2.1
        have hyv := hd.2.2.2.2.1
        rw [hL2, mul_zero, mul_zero] at hxv hyv
        have h0x : r₁ * (m * r₁ + n * s₁) = 0 := by
          have : r₁ * (m * r₁ + n * s₁) * -(r₂ ^ 2 + b * r₂ * s₂ + c * s₂ ^ 2) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right (neg_ne_zero.mpr hQ2)
        have h0y : s₁ * (m * r₁ + n * s₁) = 0 := by
          have : s₁ * (m * r₁ + n * s₁) * -(r₂ ^ 2 + b * r₂ * s₂ + c * s₂ ^ 2) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right (neg_ne_zero.mpr hQ2)
        rcases h1 with hr1 | hs1
        · exact (hL1 ((mul_eq_zero.mp h0x).resolve_left hr1)).elim
        · exact (hL1 ((mul_eq_zero.mp h0y).resolve_left hs1)).elim
      · have hxy := hd.1
        have : (m * r₁ + n * s₁) * (m * r₂ + n * s₂) * (r₁ * s₂ - r₂ * s₁) = 0 := by linarith
        have hmul := mul_ne_zero hL1 hL2
        have := (mul_eq_zero.mp this).resolve_left hmul
        linarith
  · intro heq
    by_cases hr2 : r₂ = 0
    · subst hr2
      have hs2 : s₂ ≠ 0 := h2.resolve_left (not_not.mpr rfl)
      have hr1 : r₁ = 0 := (mul_eq_zero.mp (by linarith : r₁ * s₂ = 0)).resolve_right hs2
      subst hr1
      have hs1 : s₁ ≠ 0 := h1.resolve_left (not_not.mpr rfl)
      have hsc : phiB b c m n 0 s₁ = smul4 ((s₁ / s₂) ^ 2) (phiB b c m n 0 s₂) := by
        simp only [phiB, smul4]
        congr 1 <;> field_simp [hs2] <;> ring
      rw [hsc]
      exact samePoint_smul (pow_ne_zero 2 (div_ne_zero hs1 hs2)) _
    · have hr1 : r₁ ≠ 0 := by
        intro h0; subst h0
        have hs1 : s₁ ≠ 0 := h1.resolve_left (not_not.mpr rfl)
        exact hs1 ((mul_eq_zero.mp (by linarith : r₂ * s₁ = 0)).resolve_left hr2)
      have hsc : phiB b c m n r₁ s₁ = smul4 ((r₁ / r₂) ^ 2) (phiB b c m n r₂ s₂) := by
        have hs : s₁ = (r₁ / r₂) * s₂ := by field_simp [hr2]; linarith
        simp only [phiB, smul4, hs]
        congr 1
        · field_simp [hr2]
        · field_simp [hr2]
        · ring
        · field_simp [hr2]
      rw [hsc]
      exact samePoint_smul (pow_ne_zero 2 (div_ne_zero hr1 hr2)) _

private lemma phiA_not_A1 {b c r s : ℝ} (h : r ≠ 0 ∨ s ≠ 0)
    (hne : ¬ samePoint (phiA b c r s) ⟨0, 0, 1, 0⟩) : s ≠ 0 := by
  intro hs
  subst hs
  have hr : r ≠ 0 := h.resolve_right (not_not.mpr rfl)
  apply hne
  have hsc : phiA b c r 0 = smul4 (-(r ^ 2)) ⟨0, 0, 1, 0⟩ := by
    simp only [phiA, smul4]; congr 1 <;> ring
  rw [hsc]
  exact samePoint_smul (neg_ne_zero.mpr (pow_ne_zero 2 hr)) _

private lemma phiB_samePoint_B1 {b c m n r s : ℝ} (smB : smoothSection 1 b c m n)
    (h : r ≠ 0 ∨ s ≠ 0) (hL : m * r + n * s = 0) :
    samePoint (phiB b c m n r s) ⟨0, 0, 0, 1⟩ := by
  have hQ : r ^ 2 + b * r * s + c * s ^ 2 ≠ 0 := by
    simpa [binary, one_mul] using smB.2 r s h hL
  have hsc : phiB b c m n r s = smul4 (-(r ^ 2 + b * r * s + c * s ^ 2)) ⟨0, 0, 0, 1⟩ := by
    simp only [phiB, smul4, hL]; congr 1 <;> ring
  rw [hsc]
  exact samePoint_smul (neg_ne_zero.mpr hQ) _

private lemma phiB_not_B1 {b c m n r s : ℝ} (smB : smoothSection 1 b c m n)
    (h : r ≠ 0 ∨ s ≠ 0) (hne : ¬ samePoint ⟨0, 0, 0, 1⟩ (phiB b c m n r s)) :
    m * r + n * s ≠ 0 :=
  fun hL => hne (samePoint_symm (phiB_samePoint_B1 smB h hL))

/-! ### Explicit plane constructors and normalized theorem -/

private def planeMid (b c m n ri si rj sj rB sB sMult : ℝ) : Four :=
  ⟨-(ri * sj + rj * si + b * si * sj), ri * rj - c * si * sj, -si * sj,
    -sMult * (m * rB + n * sB)⟩

private lemma planeMid_proper {b c m n ri si rj sj rB sB sMult : ℝ}
    (hi : ri ≠ 0 ∨ si ≠ 0) (hj : rj ≠ 0 ∨ sj ≠ 0) :
    proper (planeMid b c m n ri si rj sj rB sB sMult) := by
  apply proper_of_ne
  by_cases hsi : si = 0
  · subst hsi
    have hri : ri ≠ 0 := hi.resolve_right (not_not.mpr rfl)
    rcases hj with hrj | hsj
    · exact Or.inr (Or.inl (by simp [planeMid, mul_ne_zero hri hrj]))
    · exact Or.inl (by simp [planeMid, mul_ne_zero hri hsj])
  · by_cases hsj : sj = 0
    · subst hsj
      have hrj : rj ≠ 0 := hj.resolve_right (not_not.mpr rfl)
      exact Or.inl (by simp [planeMid, mul_ne_zero hrj hsi])
    · exact Or.inr (Or.inr (Or.inl (by simp [planeMid, mul_ne_zero hsi hsj])))

private lemma twist_nonzero {b c m n r s : ℝ} (smB : smoothSection 1 b c m n)
    (h : r ≠ 0 ∨ s ≠ 0) :
    r * n + c * s * m ≠ 0 ∨ -r * m + s * n - b * s * m ≠ 0 := by
  by_contra h0
  push Not at h0
  rcases h0 with ⟨h1, h2⟩
  have hne_nm : -n ≠ 0 ∨ m ≠ 0 := by
    rcases smB.1 with hm | hn
    · exact Or.inr hm
    · exact Or.inl (neg_ne_zero.mpr hn)
  have hdet : (-n) ^ 2 + b * (-n) * m + c * m ^ 2 ≠ 0 := by
    simpa [binary, one_mul] using smB.2 (-n) m hne_nm (by ring)
  have hr : r * ((-n) ^ 2 + b * (-n) * m + c * m ^ 2) = 0 := by
    have : r * ((-n) ^ 2 + b * (-n) * m + c * m ^ 2) =
        (n - b * m) * (r * n + c * s * m) - c * m * (-r * m + s * n - b * s * m) := by ring
    rw [this, h1, h2]; ring
  have hs : s * ((-n) ^ 2 + b * (-n) * m + c * m ^ 2) = 0 := by
    have : s * ((-n) ^ 2 + b * (-n) * m + c * m ^ 2) =
        m * (r * n + c * s * m) + n * (-r * m + s * n - b * s * m) := by ring
    rw [this, h1, h2]; ring
  rcases h with hr0 | hs0
  · exact hr0 ((mul_eq_zero.mp hr).resolve_right hdet)
  · exact hs0 ((mul_eq_zero.mp hs).resolve_right hdet)

theorem main_normalized (b c m n : ℝ)
    (A₂ A₃ A₄ A₅ A₆ B₂ B₃ B₄ B₅ B₆ B₇ : Four)
    (P₁ P₂ P₃ P₄ P₅ P₆ : Four)
    (smB : smoothSection 1 b c m n)
    (as : ∀ p ∈ [A₂, A₃, A₄, A₅, A₆], conic false 1 b c 0 1 p)
    (bs : ∀ p ∈ [B₂, B₃, B₄, B₅, B₆, B₇], conic true 1 b c m n p)
    (av : ¬ samePoint A₃ ⟨0, 0, 1, 0⟩) (axz : ¬ samePoint A₂ A₆)
    (different : ¬ samePoint ⟨0, 0, 0, 1⟩ B₂ ∧ ¬ samePoint B₂ B₃ ∧ ¬ samePoint B₃ B₄ ∧
      ¬ samePoint B₄ B₅ ∧ ¬ samePoint B₅ B₆ ∧ ¬ samePoint B₆ B₇)
    (distinctPlanes : ∃ X, onPlane P₁ X ∧ ¬ onPlane P₄ X)
    (e₁ : step P₁ ⟨0, 0, 1, 0⟩ A₂ ⟨0, 0, 0, 1⟩ B₂)
    (e₂ : step P₂ A₂ A₃ B₂ B₃) (e₃ : step P₃ A₃ A₄ B₃ B₄)
    (e₄ : step P₄ A₄ A₅ B₄ B₅) (e₅ : step P₅ A₅ A₆ B₅ B₆)
    (e₆ : step P₆ A₆ ⟨0, 0, 1, 0⟩ B₆ B₇) :
    samePoint B₇ ⟨0, 0, 0, 1⟩ ∧ ∃ H, proper H ∧ oppositeLines H P₁ P₂ P₃ P₄ P₅ P₆ := by
  obtain ⟨r₂, s₂, h2, hA2⟩ := conicA_param (as A₂ (by simp))
  obtain ⟨r₃, s₃, h3, hA3⟩ := conicA_param (as A₃ (by simp))
  obtain ⟨r₄, s₄, h4, hA4⟩ := conicA_param (as A₄ (by simp))
  obtain ⟨r₅, s₅, h5, hA5⟩ := conicA_param (as A₅ (by simp))
  obtain ⟨r₆, s₆, h6, hA6⟩ := conicA_param (as A₆ (by simp))
  obtain ⟨q₂, t₂, hB2ne, hB2p⟩ := conicB_param smB (bs B₂ (by simp))
  obtain ⟨q₃, t₃, hB3ne, hB3p⟩ := conicB_param smB (bs B₃ (by simp))
  obtain ⟨q₄, t₄, hB4ne, hB4p⟩ := conicB_param smB (bs B₄ (by simp))
  obtain ⟨q₅, t₅, hB5ne, hB5p⟩ := conicB_param smB (bs B₅ (by simp))
  obtain ⟨q₆, t₆, hB6ne, hB6p⟩ := conicB_param smB (bs B₆ (by simp))
  obtain ⟨q₇, t₇, hB7ne, hB7p⟩ := conicB_param smB (bs B₇ (by simp))
  -- Explicit candidate planes
  let Q₁ : Four := ⟨-s₂, r₂, 0, 0⟩
  let Q₂ : Four := planeMid b c m n r₂ s₂ r₃ s₃ r₂ s₂ s₃
  let Q₃ : Four := planeMid b c m n r₃ s₃ r₄ s₄ r₄ s₄ s₃
  let Q₄ : Four := planeMid b c m n r₄ s₄ r₅ s₅ r₄ s₄ s₅
  let Q₅ : Four := planeMid b c m n r₅ s₅ r₆ s₆ r₆ s₆ s₅
  let Q₆ : Four := ⟨-s₆, r₆, 0, 0⟩
  let u₃ : ℝ := r₃ * n + c * s₃ * m
  let v₃ : ℝ := -r₃ * m + s₃ * n - b * s₃ * m
  let u₅ : ℝ := r₅ * n + c * s₅ * m
  let v₅ : ℝ := -r₅ * m + s₅ * n - b * s₅ * m
  have huv3 : u₃ ≠ 0 ∨ v₃ ≠ 0 := twist_nonzero smB h3
  have huv5 : u₅ ≠ 0 ∨ v₅ ≠ 0 := twist_nonzero smB h5
  -- Step 1: P₁ ~ Q₁ and B₂ ~ phiB r₂ s₂
  have hP1 : samePlane P₁ Q₁ := by
    apply e₁.2.2.2.2.2 Q₁
    · apply proper_of_ne
      rcases h2 with hr | hs
      · exact Or.inr (Or.inl hr)
      · exact Or.inl (neg_ne_zero.mpr hs)
    · simp [onPlane, val, Q₁]
    · exact (hA2 Q₁).mpr (by simp only [onPlane, val, Q₁, phiA]; ring)
    · simp [onPlane, val, Q₁]
  have hB2_on : onPlane Q₁ (phiB b c m n q₂ t₂) :=
    (hB2p Q₁).mp ((hP1 B₂).mp e₁.2.2.2.1)
  have hB2_fac : (r₂ * t₂ - s₂ * q₂) * (m * q₂ + n * t₂) = 0 := by
    have : val Q₁ (phiB b c m n q₂ t₂) = (r₂ * t₂ - s₂ * q₂) * (m * q₂ + n * t₂) := by
      simp only [val, Q₁, phiB]; ring
    rw [← this]; exact hB2_on
  have hB2_notB1 : m * q₂ + n * t₂ ≠ 0 :=
    phiB_not_B1 smB hB2ne (fun h => different.1 (samePoint_trans h (samePoint_symm hB2p)))
  have hB2_det : q₂ * s₂ = r₂ * t₂ := by
    have := (mul_eq_zero.mp hB2_fac).resolve_right hB2_notB1; linarith
  have hB2 : samePoint B₂ (phiB b c m n r₂ s₂) :=
    samePoint_trans hB2p ((phiB_samePoint_iff smB hB2ne h2).mpr hB2_det)
  -- Step 2: P₂ ~ Q₂ and B₃ ~ phiB u₃ v₃
  have hP2 : samePlane P₂ Q₂ := by
    apply e₂.2.2.2.2.2 Q₂ (planeMid_proper h2 h3)
    · exact (hA2 Q₂).mpr (by simp only [onPlane, val, Q₂, planeMid, phiA]; ring)
    · exact (hA3 Q₂).mpr (by simp only [onPlane, val, Q₂, planeMid, phiA]; ring)
    · exact (hB2 Q₂).mpr (by simp only [onPlane, val, Q₂, planeMid, phiB]; ring)
  have hB3_on : onPlane Q₂ (phiB b c m n q₃ t₃) :=
    (hB3p Q₂).mp ((hP2 B₃).mp e₂.2.2.2.1)
  have hB3_fac : (s₂ * q₃ - r₂ * t₃) * (v₃ * q₃ - u₃ * t₃) = 0 := by
    have : val Q₂ (phiB b c m n q₃ t₃) = (s₂ * q₃ - r₂ * t₃) * (v₃ * q₃ - u₃ * t₃) := by
      simp only [val, Q₂, planeMid, phiB, u₃, v₃]; ring
    rw [← this]; exact hB3_on
  have hB3_ne2 : s₂ * q₃ - r₂ * t₃ ≠ 0 := by
    intro h0
    apply different.2.1
    exact samePoint_trans hB2 (samePoint_trans ((phiB_samePoint_iff smB h2 hB3ne).mpr (by linarith))
      (samePoint_symm hB3p))
  have hB3_det : q₃ * v₃ = u₃ * t₃ := by
    have := (mul_eq_zero.mp hB3_fac).resolve_left hB3_ne2; linarith
  have hB3 : samePoint B₃ (phiB b c m n u₃ v₃) :=
    samePoint_trans hB3p ((phiB_samePoint_iff smB hB3ne huv3).mpr hB3_det)
  -- Step 3: P₃ ~ Q₃ and B₄ ~ phiB r₄ s₄
  have hP3 : samePlane P₃ Q₃ := by
    apply e₃.2.2.2.2.2 Q₃ (planeMid_proper h3 h4)
    · exact (hA3 Q₃).mpr (by simp only [onPlane, val, Q₃, planeMid, phiA]; ring)
    · exact (hA4 Q₃).mpr (by simp only [onPlane, val, Q₃, planeMid, phiA]; ring)
    · exact (hB3 Q₃).mpr (by simp only [onPlane, val, Q₃, planeMid, phiB, u₃, v₃]; ring)
  have hB4_on : onPlane Q₃ (phiB b c m n q₄ t₄) :=
    (hB4p Q₃).mp ((hP3 B₄).mp e₃.2.2.2.1)
  have hB4_fac : (s₄ * q₄ - r₄ * t₄) * (v₃ * q₄ - u₃ * t₄) = 0 := by
    have : val Q₃ (phiB b c m n q₄ t₄) = (s₄ * q₄ - r₄ * t₄) * (v₃ * q₄ - u₃ * t₄) := by
      simp only [val, Q₃, planeMid, phiB, u₃, v₃]; ring
    rw [← this]; exact hB4_on
  have hB4_ne3 : v₃ * q₄ - u₃ * t₄ ≠ 0 := by
    intro h0
    apply different.2.2.1
    exact samePoint_trans hB3 (samePoint_trans ((phiB_samePoint_iff smB huv3 hB4ne).mpr (by linarith))
      (samePoint_symm hB4p))
  have hB4_det : q₄ * s₄ = r₄ * t₄ := by
    have := (mul_eq_zero.mp hB4_fac).resolve_right hB4_ne3; linarith
  have hB4 : samePoint B₄ (phiB b c m n r₄ s₄) :=
    samePoint_trans hB4p ((phiB_samePoint_iff smB hB4ne h4).mpr hB4_det)
  -- Step 4: P₄ ~ Q₄ and B₅ ~ phiB u₅ v₅
  have hP4 : samePlane P₄ Q₄ := by
    apply e₄.2.2.2.2.2 Q₄ (planeMid_proper h4 h5)
    · exact (hA4 Q₄).mpr (by simp only [onPlane, val, Q₄, planeMid, phiA]; ring)
    · exact (hA5 Q₄).mpr (by simp only [onPlane, val, Q₄, planeMid, phiA]; ring)
    · exact (hB4 Q₄).mpr (by simp only [onPlane, val, Q₄, planeMid, phiB]; ring)
  have hB5_on : onPlane Q₄ (phiB b c m n q₅ t₅) :=
    (hB5p Q₄).mp ((hP4 B₅).mp e₄.2.2.2.1)
  have hB5_fac : (s₄ * q₅ - r₄ * t₅) * (v₅ * q₅ - u₅ * t₅) = 0 := by
    have : val Q₄ (phiB b c m n q₅ t₅) = (s₄ * q₅ - r₄ * t₅) * (v₅ * q₅ - u₅ * t₅) := by
      simp only [val, Q₄, planeMid, phiB, u₅, v₅]; ring
    rw [← this]; exact hB5_on
  have hB5_ne4 : s₄ * q₅ - r₄ * t₅ ≠ 0 := by
    intro h0
    apply different.2.2.2.1
    exact samePoint_trans hB4 (samePoint_trans ((phiB_samePoint_iff smB h4 hB5ne).mpr (by linarith))
      (samePoint_symm hB5p))
  have hB5_det : q₅ * v₅ = u₅ * t₅ := by
    have := (mul_eq_zero.mp hB5_fac).resolve_left hB5_ne4; linarith
  have hB5 : samePoint B₅ (phiB b c m n u₅ v₅) :=
    samePoint_trans hB5p ((phiB_samePoint_iff smB hB5ne huv5).mpr hB5_det)
  -- Step 5: P₅ ~ Q₅ and B₆ ~ phiB r₆ s₆
  have hP5 : samePlane P₅ Q₅ := by
    apply e₅.2.2.2.2.2 Q₅ (planeMid_proper h5 h6)
    · exact (hA5 Q₅).mpr (by simp only [onPlane, val, Q₅, planeMid, phiA]; ring)
    · exact (hA6 Q₅).mpr (by simp only [onPlane, val, Q₅, planeMid, phiA]; ring)
    · exact (hB5 Q₅).mpr (by simp only [onPlane, val, Q₅, planeMid, phiB, u₅, v₅]; ring)
  have hB6_on : onPlane Q₅ (phiB b c m n q₆ t₆) :=
    (hB6p Q₅).mp ((hP5 B₆).mp e₅.2.2.2.1)
  have hB6_fac : (s₆ * q₆ - r₆ * t₆) * (v₅ * q₆ - u₅ * t₆) = 0 := by
    have : val Q₅ (phiB b c m n q₆ t₆) = (s₆ * q₆ - r₆ * t₆) * (v₅ * q₆ - u₅ * t₆) := by
      simp only [val, Q₅, planeMid, phiB, u₅, v₅]; ring
    rw [← this]; exact hB6_on
  have hB6_ne5 : v₅ * q₆ - u₅ * t₆ ≠ 0 := by
    intro h0
    apply different.2.2.2.2.1
    exact samePoint_trans hB5 (samePoint_trans ((phiB_samePoint_iff smB huv5 hB6ne).mpr (by linarith))
      (samePoint_symm hB6p))
  have hB6_det : q₆ * s₆ = r₆ * t₆ := by
    have := (mul_eq_zero.mp hB6_fac).resolve_right hB6_ne5; linarith
  have hB6 : samePoint B₆ (phiB b c m n r₆ s₆) :=
    samePoint_trans hB6p ((phiB_samePoint_iff smB hB6ne h6).mpr hB6_det)
  -- Step 6: P₆ ~ Q₆ and B₇ ~ B₁
  have hP6 : samePlane P₆ Q₆ := by
    apply e₆.2.2.2.2.2 Q₆
    · apply proper_of_ne
      rcases h6 with hr | hs
      · exact Or.inr (Or.inl hr)
      · exact Or.inl (neg_ne_zero.mpr hs)
    · exact (hA6 Q₆).mpr (by simp only [onPlane, val, Q₆, phiA]; ring)
    · simp [onPlane, val, Q₆]
    · exact (hB6 Q₆).mpr (by simp only [onPlane, val, Q₆, phiB]; ring)
  have hB7_on : onPlane Q₆ (phiB b c m n q₇ t₇) :=
    (hB7p Q₆).mp ((hP6 B₇).mp e₆.2.2.2.1)
  have hB7_fac : (r₆ * t₇ - s₆ * q₇) * (m * q₇ + n * t₇) = 0 := by
    have : val Q₆ (phiB b c m n q₇ t₇) = (r₆ * t₇ - s₆ * q₇) * (m * q₇ + n * t₇) := by
      simp only [val, Q₆, phiB]; ring
    rw [← this]; exact hB7_on
  have hB7_ne6 : r₆ * t₇ - s₆ * q₇ ≠ 0 := by
    intro h0
    apply different.2.2.2.2.2
    exact samePoint_trans hB6 (samePoint_trans ((phiB_samePoint_iff smB h6 hB7ne).mpr (by linarith))
      (samePoint_symm hB7p))
  have hB7_L : m * q₇ + n * t₇ = 0 := (mul_eq_zero.mp hB7_fac).resolve_left hB7_ne6
  have hB7_close : samePoint B₇ ⟨0, 0, 0, 1⟩ :=
    samePoint_trans hB7p (phiB_samePoint_B1 smB hB7ne hB7_L)
  -- Part 2: Explicit Pascal plane H
  let D46 : ℝ := r₄ * s₆ - r₆ * s₄
  let D24 : ℝ := r₂ * s₄ - r₄ * s₂
  let D26 : ℝ := r₂ * s₆ - r₆ * s₂
  let D53 : ℝ := r₅ * s₃ - r₃ * s₅
  let H : Four :=
    ⟨-s₅ * D46 * Q₂.x - s₃ * D24 * Q₅.x,
     -s₅ * D46 * Q₂.y - s₃ * D24 * Q₅.y,
     -s₅ * D46 * Q₂.u - s₃ * D24 * Q₅.u,
     -s₅ * D46 * Q₂.v - s₃ * D24 * Q₅.v⟩
  have hH14 : ∀ X, val H X = D53 * D46 * val Q₁ X - s₃ * D26 * val Q₄ X := by
    intro X
    simp only [val, H, Q₁, Q₂, Q₄, Q₅, planeMid, D46, D24, D26, D53]; ring
  have hH25 : ∀ X, val H X = -s₅ * D46 * val Q₂ X - s₃ * D24 * val Q₅ X := by
    intro X
    simp only [val, H]; ring
  have hH36 : ∀ X, val H X = -s₅ * D26 * val Q₃ X - D53 * D24 * val Q₆ X := by
    intro X
    simp only [val, H, Q₂, Q₃, Q₅, Q₆, planeMid, D46, D24, D26, D53]; ring
  have hs3 : s₃ ≠ 0 := phiA_not_A1 h3 (fun h => av (samePoint_trans hA3 h))
  have hD26 : D26 ≠ 0 := by
    intro h0
    apply axz
    exact samePoint_trans hA2 (samePoint_trans ((phiA_samePoint_iff h2 h6).mpr (by linarith))
      (samePoint_symm hA6))
  have hH_proper : proper H := by
    obtain ⟨X, hX1, hX4⟩ := distinctPlanes
    refine ⟨X, ?_⟩
    rw [hH14 X]
    have hq1 : val Q₁ X = 0 := (hP1 X).mp hX1
    have hq4 : val Q₄ X ≠ 0 := fun h => hX4 ((hP4 X).mpr h)
    rw [hq1, mul_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs3 hD26) hq4)
  have hH_opp : oppositeLines H P₁ P₂ P₃ P₄ P₅ P₆ := by
    intro X hX
    rcases hX with ⟨h1, h4⟩ | ⟨h2', h5'⟩ | ⟨h3', h6'⟩
    · change val H X = 0
      rw [hH14 X, (hP1 X).mp h1, (hP4 X).mp h4]; ring
    · change val H X = 0
      rw [hH25 X, (hP2 X).mp h2', (hP5 X).mp h5']; ring
    · change val H X = 0
      rw [hH36 X, (hP3 X).mp h3', (hP6 X).mp h6']; ring
  exact ⟨hB7_close, H, hH_proper, hH_opp⟩

/-! ### Reduction from general coordinates to normalized coordinates -/

noncomputable def fwd (k l D Δ : ℝ) (P : Four) : Four :=
  ⟨-l * P.x + k * P.y, k * P.x + l * P.y, (Δ / D) * P.u, (Δ / D) * P.v⟩

noncomputable def inv (k l D Δ : ℝ) (P : Four) : Four :=
  ⟨(-l * P.x + k * P.y) / D, (k * P.x + l * P.y) / D, (D / Δ) * P.u, (D / Δ) * P.v⟩

lemma fwd_inv {k l D Δ : ℝ} (hD : D = k ^ 2 + l ^ 2) (hD0 : D ≠ 0) (hΔ0 : Δ ≠ 0)
    (P : Four) : fwd k l D Δ (inv k l D Δ P) = P := by
  cases P
  simp only [fwd, inv]
  congr 1
  · field_simp [hD0]; rw [hD]; ring
  · field_simp [hD0]; rw [hD]; ring
  · field_simp [hD0, hΔ0]
  · field_simp [hD0, hΔ0]

lemma inv_fwd {k l D Δ : ℝ} (hD : D = k ^ 2 + l ^ 2) (hD0 : D ≠ 0) (hΔ0 : Δ ≠ 0)
    (P : Four) : inv k l D Δ (fwd k l D Δ P) = P := by
  cases P
  simp only [fwd, inv]
  congr 1
  · field_simp [hD0]; rw [hD]; ring
  · field_simp [hD0]; rw [hD]; ring
  · field_simp [hD0, hΔ0]
  · field_simp [hD0, hΔ0]

lemma val_fwd_left (k l D Δ : ℝ) (P X : Four) :
    val (fwd k l D Δ P) X = val P (fwd k l D Δ X) := by
  simp only [val, fwd]; ring

lemma val_inv_left (k l D Δ : ℝ) (P X : Four) :
    val (inv k l D Δ P) X = val P (inv k l D Δ X) := by
  simp only [val, inv]; ring

end MO304096

open OMA.S_mo_304096 MO304096 in
theorem OMA.solution : type_of% @OMA.S_mo_304096.main := by
  intro A B C k l m n A₂ A₃ A₄ A₅ A₆ B₂ B₃ B₄ B₅ B₆ B₇ P₁ P₂ P₃ P₄ P₅ P₆
    smA smB as bs av axz different distinctPlanes e₁ e₂ e₃ e₄ e₅ e₆
  let D : ℝ := k ^ 2 + l ^ 2
  have hD : D = k ^ 2 + l ^ 2 := rfl
  have hD0 : D ≠ 0 := by
    rcases smA.1 with hk | hl
    · have : 0 < k ^ 2 := sq_pos_of_ne_zero hk
      nlinarith [sq_nonneg l]
    · have : 0 < l ^ 2 := sq_pos_of_ne_zero hl
      nlinarith [sq_nonneg k]
  have hne_lk : -l ≠ 0 ∨ k ≠ 0 := by
    rcases smA.1 with hk | hl
    · exact Or.inr hk
    · exact Or.inl (neg_ne_zero.mpr hl)
  let Δ : ℝ := binary A B C (-l) k
  have hΔ0 : Δ ≠ 0 := smA.2 (-l) k hne_lk (by ring)
  let b' : ℝ := (-2 * A * k * l + B * (k ^ 2 - l ^ 2) + 2 * C * k * l) / Δ
  let c' : ℝ := (A * k ^ 2 + B * k * l + C * l ^ 2) / Δ
  let m' : ℝ := (-m * l + n * k) / D
  let n' : ℝ := (m * k + n * l) / D
  let F : Four → Four := fwd k l D Δ
  let I : Four → Four := inv k l D Δ
  have hFI : ∀ X, F (I X) = X := fwd_inv hD hD0 hΔ0
  have hIF : ∀ X, I (F X) = X := inv_fwd hD hD0 hΔ0
  have hon : ∀ P X, onPlane (F P) (I X) ↔ onPlane P X := by
    intro P X
    simp only [onPlane, F, I, val_fwd_left, hFI]
  have hon' : ∀ P X, onPlane (I P) X ↔ onPlane P (I X) := by
    intro P X
    simp only [onPlane, I, val_inv_left]
  have hprop : ∀ P, proper (F P) ↔ proper P := by
    intro P
    constructor
    · rintro ⟨X, hX⟩
      exact ⟨F X, by simpa [F, val_fwd_left] using hX⟩
    · rintro ⟨X, hX⟩
      exact ⟨I X, by simpa [F, I, val_fwd_left, hFI] using hX⟩
  have hsameP : ∀ X Y, samePoint (I X) (I Y) ↔ samePoint X Y := by
    intro X Y
    constructor
    · intro h L
      have := h (F L)
      rwa [hon L X, hon L Y] at this
    · intro h L
      have := h (I L)
      rwa [← hon' L X, ← hon' L Y]
  have hsameA1 : samePoint (I ⟨0, 0, 1, 0⟩) ⟨0, 0, 1, 0⟩ := by
    have : I ⟨0, 0, 1, 0⟩ = smul4 (D / Δ) ⟨0, 0, 1, 0⟩ := by
      simp only [I, inv, smul4]; congr 1 <;> ring
    rw [this]
    exact samePoint_smul (div_ne_zero hD0 hΔ0) _
  have hsameB1 : samePoint (I ⟨0, 0, 0, 1⟩) ⟨0, 0, 0, 1⟩ := by
    have : I ⟨0, 0, 0, 1⟩ = smul4 (D / Δ) ⟨0, 0, 0, 1⟩ := by
      simp only [I, inv, smul4]; congr 1 <;> ring
    rw [this]
    exact samePoint_smul (div_ne_zero hD0 hΔ0) _
  have hstep : ∀ P X X' Y Y', step P X X' Y Y' → step (F P) (I X) (I X') (I Y) (I Y') := by
    intro P X X' Y Y' hs
    refine ⟨(hon P X).mpr hs.1, (hon P X').mpr hs.2.1, (hon P Y).mpr hs.2.2.1,
      (hon P Y').mpr hs.2.2.2.1, (hprop P).mpr hs.2.2.2.2.1, ?_⟩
    intro H hH h1 h2 h3
    have hIH_prop : proper (I H) := by
      rcases hH with ⟨Z, hZ⟩
      exact ⟨F Z, by rw [show val (I H) (F Z) = val H (I (F Z)) from val_inv_left .., hIF]; exact hZ⟩
    have hsame := hs.2.2.2.2.2 (I H) hIH_prop ((hon' H X).mpr h1) ((hon' H X').mpr h2)
      ((hon' H Y).mpr h3)
    intro Z
    have hZ := hsame (F Z)
    rw [← hon P (F Z), hIF Z, hon' H (F Z), hIF Z] at hZ
    exact hZ
  have hQ_tr : ∀ X Y : ℝ, binary A B C (-l * X + k * Y) (k * X + l * Y) =
      Δ * binary 1 b' c' X Y := by
    intro X Y
    simp only [binary, b', c']
    field_simp [hΔ0]
    simp only [Δ, binary]
    ring
  have hconicA : ∀ P, conic false A B C k l P → conic false 1 b' c' 0 1 (I P) := by
    rintro P ⟨x, y, z, rfl, hne, heq⟩
    refine ⟨(-l * x + k * y) / D, (k * x + l * y) / D, (D / Δ) * z, by simp [I, inv, pack], ?_, ?_⟩
    · by_contra h0
      push Not at h0
      rcases h0 with ⟨h1, h2, h3⟩
      have hx : x = 0 := by
        have h := congrArg Four.x (hFI ⟨x, y, z, 0⟩)
        simp only [F, I, fwd, inv] at h
        rw [h1, h2] at h; linarith
      have hy : y = 0 := by
        have h := congrArg Four.y (hFI ⟨x, y, z, 0⟩)
        simp only [F, I, fwd, inv] at h
        rw [h1, h2] at h; linarith
      have hz : z = 0 := by
        have h := congrArg Four.u (hFI ⟨x, y, z, 0⟩)
        simp only [F, I, fwd, inv] at h
        rw [h3] at h; linarith
      rcases hne with h | h | h
      · exact h hx
      · exact h hy
      · exact h hz
    · have hX := hQ_tr ((-l * x + k * y) / D) ((k * x + l * y) / D)
      have hx_id : -l * ((-l * x + k * y) / D) + k * ((k * x + l * y) / D) = x := by
        field_simp [hD0]; rw [hD]; ring
      have hy_id : k * ((-l * x + k * y) / D) + l * ((k * x + l * y) / D) = y := by
        field_simp [hD0]; rw [hD]; ring
      rw [hx_id, hy_id] at hX
      have hmul : Δ * (binary 1 b' c' ((-l * x + k * y) / D) ((k * x + l * y) / D) +
          (D / Δ) * z * (0 * ((-l * x + k * y) / D) + 1 * ((k * x + l * y) / D))) = 0 := by
        have hstep1 : Δ * ((D / Δ) * z * (0 * ((-l * x + k * y) / D) + 1 * ((k * x + l * y) / D))) =
            z * (k * x + l * y) := by
          field_simp [hD0, hΔ0]
          ring
        rw [mul_add, ← hX, hstep1]
        exact heq
      exact (mul_eq_zero.mp hmul).resolve_left hΔ0
  have hconicB : ∀ P, conic true A B C m n P → conic true 1 b' c' m' n' (I P) := by
    rintro P ⟨x, y, z, rfl, hne, heq⟩
    refine ⟨(-l * x + k * y) / D, (k * x + l * y) / D, (D / Δ) * z, by simp [I, inv, pack], ?_, ?_⟩
    · by_contra h0
      push Not at h0
      rcases h0 with ⟨h1, h2, h3⟩
      have hx : x = 0 := by
        have h := congrArg Four.x (hFI ⟨x, y, 0, z⟩)
        simp only [F, I, fwd, inv] at h
        rw [h1, h2] at h; linarith
      have hy : y = 0 := by
        have h := congrArg Four.y (hFI ⟨x, y, 0, z⟩)
        simp only [F, I, fwd, inv] at h
        rw [h1, h2] at h; linarith
      have hz : z = 0 := by
        have h := congrArg Four.v (hFI ⟨x, y, 0, z⟩)
        simp only [F, I, fwd, inv] at h
        rw [h3] at h; linarith
      rcases hne with h | h | h
      · exact h hx
      · exact h hy
      · exact h hz
    · have hX := hQ_tr ((-l * x + k * y) / D) ((k * x + l * y) / D)
      have hx_id : -l * ((-l * x + k * y) / D) + k * ((k * x + l * y) / D) = x := by
        field_simp [hD0]; rw [hD]; ring
      have hy_id : k * ((-l * x + k * y) / D) + l * ((k * x + l * y) / D) = y := by
        field_simp [hD0]; rw [hD]; ring
      rw [hx_id, hy_id] at hX
      have hmul : Δ * (binary 1 b' c' ((-l * x + k * y) / D) ((k * x + l * y) / D) +
          (D / Δ) * z * (m' * ((-l * x + k * y) / D) + n' * ((k * x + l * y) / D))) = 0 := by
        have hstep1 : Δ * ((D / Δ) * z * (m' * ((-l * x + k * y) / D) + n' * ((k * x + l * y) / D))) =
            z * (m * x + n * y) := by
          simp only [m', n']
          field_simp [hD0, hΔ0]
          rw [hD]; ring
        rw [mul_add, ← hX, hstep1]
        exact heq
      exact (mul_eq_zero.mp hmul).resolve_left hΔ0
  have hsmB' : smoothSection 1 b' c' m' n' := by
    constructor
    · by_contra h0
      push Not at h0
      rcases h0 with ⟨hm', hn'⟩
      have h1 : -m * l + n * k = 0 := by
        have := mul_eq_zero_of_left hm' D
        simpa [m', div_mul_cancel₀ _ hD0] using this
      have h2 : m * k + n * l = 0 := by
        have := mul_eq_zero_of_left hn' D
        simpa [n', div_mul_cancel₀ _ hD0] using this
      have hm0 : m = 0 := by
        have hcalc : m * D = k * (m * k + n * l) - l * (-m * l + n * k) := by rw [hD]; ring
        rw [h1, h2] at hcalc
        have : m * D = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hD0
      have hn0 : n = 0 := by
        have hcalc : n * D = l * (m * k + n * l) + k * (-m * l + n * k) := by rw [hD]; ring
        rw [h1, h2] at hcalc
        have : n * D = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hD0
      exact smB.1.elim (fun h => h hm0) (fun h => h hn0)
    · intro X Y hne hL
      have hne' : -l * X + k * Y ≠ 0 ∨ k * X + l * Y ≠ 0 := by
        by_contra h0
        push Not at h0
        have hsq : (-l * X + k * Y) ^ 2 + (k * X + l * Y) ^ 2 = D * (X ^ 2 + Y ^ 2) := by
          rw [hD]; ring
        rw [h0.1, h0.2] at hsq
        have hXY : X ^ 2 + Y ^ 2 = 0 := by
          have : D * (X ^ 2 + Y ^ 2) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hD0
        rcases hne with hX | hY
        · have : 0 < X ^ 2 := sq_pos_of_ne_zero hX
          nlinarith [sq_nonneg Y]
        · have : 0 < Y ^ 2 := sq_pos_of_ne_zero hY
          nlinarith [sq_nonneg X]
      have hL' : m * (-l * X + k * Y) + n * (k * X + l * Y) = 0 := by
        have : m * (-l * X + k * Y) + n * (k * X + l * Y) = D * (m' * X + n' * Y) := by
          simp only [m', n']; field_simp [hD0]; ring
        rw [this, hL, mul_zero]
      have hnz := smB.2 (-l * X + k * Y) (k * X + l * Y) hne' hL'
      rw [hQ_tr X Y] at hnz
      exact right_ne_zero_of_mul hnz
  have hres := main_normalized b' c' m' n'
    (I A₂) (I A₃) (I A₄) (I A₅) (I A₆) (I B₂) (I B₃) (I B₄) (I B₅) (I B₆) (I B₇)
    (F P₁) (F P₂) (F P₃) (F P₄) (F P₅) (F P₆)
    hsmB'
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact hconicA _ (as A₂ (by simp))
        · exact hconicA _ (as A₃ (by simp))
        · exact hconicA _ (as A₄ (by simp))
        · exact hconicA _ (as A₅ (by simp))
        · exact hconicA _ (as A₆ (by simp)))
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hconicB _ (bs B₂ (by simp))
        · exact hconicB _ (bs B₃ (by simp))
        · exact hconicB _ (bs B₄ (by simp))
        · exact hconicB _ (bs B₅ (by simp))
        · exact hconicB _ (bs B₆ (by simp))
        · exact hconicB _ (bs B₇ (by simp)))
    (fun h => av ((hsameP A₃ ⟨0, 0, 1, 0⟩).mp (samePoint_trans h (samePoint_symm hsameA1))))
    (fun h => axz ((hsameP A₂ A₆).mp h))
    ⟨fun h => different.1 ((hsameP ⟨0, 0, 0, 1⟩ B₂).mp (samePoint_trans hsameB1 h)),
     fun h => different.2.1 ((hsameP B₂ B₃).mp h),
     fun h => different.2.2.1 ((hsameP B₃ B₄).mp h),
     fun h => different.2.2.2.1 ((hsameP B₄ B₅).mp h),
     fun h => different.2.2.2.2.1 ((hsameP B₅ B₆).mp h),
     fun h => different.2.2.2.2.2 ((hsameP B₆ B₇).mp h)⟩
    (by obtain ⟨X, hX1, hX4⟩ := distinctPlanes
        exact ⟨I X, (hon P₁ X).mpr hX1, fun h => hX4 ((hon P₄ X).mp h)⟩)
    (step_congr (hstep _ _ _ _ _ e₁) hsameA1 (samePoint_refl _) hsameB1 (samePoint_refl _))
    (hstep _ _ _ _ _ e₂)
    (hstep _ _ _ _ _ e₃)
    (hstep _ _ _ _ _ e₄)
    (hstep _ _ _ _ _ e₅)
    (step_congr (hstep _ _ _ _ _ e₆) (samePoint_refl _) hsameA1 (samePoint_refl _) (samePoint_refl _))
  refine ⟨(hsameP B₇ ⟨0, 0, 0, 1⟩).mp (samePoint_trans hres.1 (samePoint_symm hsameB1)), ?_⟩
  obtain ⟨H', ⟨Y, hY⟩, hH'opp⟩ := hres.2
  refine ⟨I H', ⟨F Y, ?_⟩, ?_⟩
  · rwa [show val (I H') (F Y) = val H' (I (F Y)) from val_inv_left .., hIF]
  · intro X hX
    rw [hon' H' X]
    apply hH'opp (I X)
    rcases hX with ⟨h1, h4⟩ | ⟨h2, h5⟩ | ⟨h3, h6⟩
    · exact Or.inl ⟨(hon P₁ X).mpr h1, (hon P₄ X).mpr h4⟩
    · exact Or.inr (Or.inl ⟨(hon P₂ X).mpr h2, (hon P₅ X).mpr h5⟩)
    · exact Or.inr (Or.inr ⟨(hon P₃ X).mpr h3, (hon P₆ X).mpr h6⟩)
