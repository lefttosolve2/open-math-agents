import OMAStatements.S_mo_233083
import Mathlib
open OMA.S_mo_233083

@[simp] theorem OMA.S_mo_233083.jp00 (μ u v : ℚ) : jacobiPencilMat μ u v 0 0 = u := rfl
@[simp] theorem OMA.S_mo_233083.jp01 (μ u v : ℚ) : jacobiPencilMat μ u v 0 1 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.jp02 (μ u v : ℚ) : jacobiPencilMat μ u v 0 2 = μ * v := rfl
@[simp] theorem OMA.S_mo_233083.jp03 (μ u v : ℚ) : jacobiPencilMat μ u v 0 3 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.jp10 (μ u v : ℚ) : jacobiPencilMat μ u v 1 0 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.jp11 (μ u v : ℚ) : jacobiPencilMat μ u v 1 1 = v := rfl
@[simp] theorem OMA.S_mo_233083.jp12 (μ u v : ℚ) : jacobiPencilMat μ u v 1 2 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.jp13 (μ u v : ℚ) : jacobiPencilMat μ u v 1 3 = μ * u := rfl
@[simp] theorem OMA.S_mo_233083.jp20 (μ u v : ℚ) : jacobiPencilMat μ u v 2 0 = μ * v := rfl
@[simp] theorem OMA.S_mo_233083.jp21 (μ u v : ℚ) : jacobiPencilMat μ u v 2 1 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.jp22 (μ u v : ℚ) : jacobiPencilMat μ u v 2 2 = u := rfl
@[simp] theorem OMA.S_mo_233083.jp23 (μ u v : ℚ) : jacobiPencilMat μ u v 2 3 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.jp30 (μ u v : ℚ) : jacobiPencilMat μ u v 3 0 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.jp31 (μ u v : ℚ) : jacobiPencilMat μ u v 3 1 = μ * u := rfl
@[simp] theorem OMA.S_mo_233083.jp32 (μ u v : ℚ) : jacobiPencilMat μ u v 3 2 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.jp33 (μ u v : ℚ) : jacobiPencilMat μ u v 3 3 = v := rfl
@[simp] theorem OMA.S_mo_233083.sh4_0 (x : Fin 4 → ℚ) : shift4 x 0 = x 1 := rfl
@[simp] theorem OMA.S_mo_233083.sh4_1 (x : Fin 4 → ℚ) : shift4 x 1 = x 2 := rfl
@[simp] theorem OMA.S_mo_233083.sh4_2 (x : Fin 4 → ℚ) : shift4 x 2 = x 3 := rfl
@[simp] theorem OMA.S_mo_233083.sh4_3 (x : Fin 4 → ℚ) : shift4 x 3 = x 0 := rfl
@[simp] theorem OMA.S_mo_233083.ms4_0 (x : Fin 4 → ℚ) : modSign4 x 0 = x 0 := rfl
@[simp] theorem OMA.S_mo_233083.ms4_1 (x : Fin 4 → ℚ) : modSign4 x 1 = -x 1 := rfl
@[simp] theorem OMA.S_mo_233083.ms4_2 (x : Fin 4 → ℚ) : modSign4 x 2 = x 2 := rfl
@[simp] theorem OMA.S_mo_233083.ms4_3 (x : Fin 4 → ℚ) : modSign4 x 3 = -x 3 := rfl
@[simp] theorem OMA.S_mo_233083.sh5_0 (x : Fin 5 → ℚ) : shift5 x 0 = x 1 := rfl
@[simp] theorem OMA.S_mo_233083.sh5_1 (x : Fin 5 → ℚ) : shift5 x 1 = x 2 := rfl
@[simp] theorem OMA.S_mo_233083.sh5_2 (x : Fin 5 → ℚ) : shift5 x 2 = x 3 := rfl
@[simp] theorem OMA.S_mo_233083.sh5_3 (x : Fin 5 → ℚ) : shift5 x 3 = x 4 := rfl
@[simp] theorem OMA.S_mo_233083.sh5_4 (x : Fin 5 → ℚ) : shift5 x 4 = x 0 := rfl
@[simp] theorem OMA.S_mo_233083.pf0 (M : Fin 5 → Fin 5 → ℚ) : pfaff5 M 0 = M 1 2 * M 3 4 - M 1 3 * M 2 4 + M 1 4 * M 2 3 := rfl
@[simp] theorem OMA.S_mo_233083.pf1 (M : Fin 5 → Fin 5 → ℚ) : pfaff5 M 1 = -(M 0 2 * M 3 4 - M 0 3 * M 2 4 + M 0 4 * M 2 3) := rfl
@[simp] theorem OMA.S_mo_233083.pf2 (M : Fin 5 → Fin 5 → ℚ) : pfaff5 M 2 = M 0 1 * M 3 4 - M 0 3 * M 1 4 + M 0 4 * M 1 3 := rfl
@[simp] theorem OMA.S_mo_233083.pf3 (M : Fin 5 → Fin 5 → ℚ) : pfaff5 M 3 = -(M 0 1 * M 2 4 - M 0 2 * M 1 4 + M 0 4 * M 1 2) := rfl
@[simp] theorem OMA.S_mo_233083.pf4 (M : Fin 5 → Fin 5 → ℚ) : pfaff5 M 4 = M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 := rfl
@[simp] theorem OMA.S_mo_233083.km00 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 0 0 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.km01 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 0 1 = x 3 := rfl
@[simp] theorem OMA.S_mo_233083.km02 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 0 2 = lam * x 1 := rfl
@[simp] theorem OMA.S_mo_233083.km03 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 0 3 = -(lam * x 4) := rfl
@[simp] theorem OMA.S_mo_233083.km04 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 0 4 = -x 2 := rfl
@[simp] theorem OMA.S_mo_233083.km10 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 1 0 = -x 3 := rfl
@[simp] theorem OMA.S_mo_233083.km11 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 1 1 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.km12 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 1 2 = x 4 := rfl
@[simp] theorem OMA.S_mo_233083.km13 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 1 3 = lam * x 2 := rfl
@[simp] theorem OMA.S_mo_233083.km14 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 1 4 = -(lam * x 0) := rfl
@[simp] theorem OMA.S_mo_233083.km20 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 2 0 = -(lam * x 1) := rfl
@[simp] theorem OMA.S_mo_233083.km21 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 2 1 = -x 4 := rfl
@[simp] theorem OMA.S_mo_233083.km22 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 2 2 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.km23 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 2 3 = x 0 := rfl
@[simp] theorem OMA.S_mo_233083.km24 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 2 4 = lam * x 3 := rfl
@[simp] theorem OMA.S_mo_233083.km30 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 3 0 = lam * x 4 := rfl
@[simp] theorem OMA.S_mo_233083.km31 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 3 1 = -(lam * x 2) := rfl
@[simp] theorem OMA.S_mo_233083.km32 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 3 2 = -x 0 := rfl
@[simp] theorem OMA.S_mo_233083.km33 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 3 3 = 0 := rfl
@[simp] theorem OMA.S_mo_233083.km34 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 3 4 = x 1 := rfl
@[simp] theorem OMA.S_mo_233083.km40 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 4 0 = x 2 := rfl
@[simp] theorem OMA.S_mo_233083.km41 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 4 1 = lam * x 0 := rfl
@[simp] theorem OMA.S_mo_233083.km42 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 4 2 = -(lam * x 3) := rfl
@[simp] theorem OMA.S_mo_233083.km43 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 4 3 = -x 1 := rfl
@[simp] theorem OMA.S_mo_233083.km44 (lam : ℚ) (x : Fin 5 → ℚ) : kleinMat lam x 4 4 = 0 := rfl

theorem OMA.S_mo_233083.sym2_eq (n : ℕ) (hn : 3 ≤ n) :
    dimSym2 n = 2 * n + dimIdealQuadrics n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [dimSym2, dimIdealQuadrics, Nat.add_sub_cancel]
  rw [show (m + 3) * (m + 3 + 1) = (m + 3) * m + (2 * (m + 3)) * 2 by ring,
    Nat.add_mul_div_right _ _ (by norm_num)]
  ring

theorem OMA.S_mo_233083.skew_facts (M : Fin 5 → Fin 5 → ℚ) (hM : IsSkew5 M) :
    M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 2 2 = 0 ∧ M 3 3 = 0 ∧ M 4 4 = 0 ∧
    M 1 0 = -M 0 1 ∧ M 2 0 = -M 0 2 ∧ M 3 0 = -M 0 3 ∧ M 4 0 = -M 0 4 ∧
    M 2 1 = -M 1 2 ∧ M 3 1 = -M 1 3 ∧ M 4 1 = -M 1 4 ∧
    M 3 2 = -M 2 3 ∧ M 4 2 = -M 2 4 ∧ M 4 3 = -M 3 4 :=
  ⟨hM.1 0, hM.1 1, hM.1 2, hM.1 3, hM.1 4, hM.2 1 0, hM.2 2 0, hM.2 3 0, hM.2 4 0,
    hM.2 2 1, hM.2 3 1, hM.2 4 1, hM.2 3 2, hM.2 4 2, hM.2 4 3⟩

theorem OMA.S_mo_233083.conj_skew (g M : Fin 5 → Fin 5 → ℚ) (hM : IsSkew5 M) :
    IsSkew5 (conj5 g M) := by
  obtain ⟨e0, e1, e2, e3, e4, a, b, c, d, e, f, h, i, j, k⟩ :=
    OMA.S_mo_233083.skew_facts M hM
  refine ⟨fun p => ?_, fun p q => ?_⟩
  · simp only [conj5, sum5, e0, e1, e2, e3, e4, a, b, c, d, e, f, h, i, j, k]; ring
  · simp only [conj5, sum5, e0, e1, e2, e3, e4, a, b, c, d, e, f, h, i, j, k]; ring

theorem OMA.S_mo_233083.conj_mul (g1 g2 M : Fin 5 → Fin 5 → ℚ) :
    conj5 (mul5 g1 g2) M = conj5 g1 (conj5 g2 M) := by
  funext p q
  simp only [conj5, mul5, sum5]
  ring

set_option maxHeartbeats 4000000 in
/-- Natural-number dimension arithmetic; explicit polynomial identities for the Jacobi pencil,
the 5x5 Pfaffians and the Klein quintic (after normalising skew entries); equivariance is
checked on generators and propagated through products; zero loci via the inverse matrix. -/
theorem OMA.solution : type_of% @OMA.S_mo_233083.main := by
  refine ⟨⟨OMA.S_mo_233083.sym2_eq, ⟨by decide, by decide, by decide⟩, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n hn
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    omega
  · intro n hn
    have hs := OMA.S_mo_233083.sym2_eq n (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
    have hev : 2 ∣ (j + 3) * j := by
      have : (j + 3) * j = j * (j + 1) + 2 * j := by ring
      rw [this]
      exact Nat.dvd_add (Nat.even_mul_succ_self j).two_dvd (dvd_mul_right 2 j)
    obtain ⟨t, ht⟩ := hev
    have hI : dimIdealQuadrics (j + 3) = t := by
      simp only [dimIdealQuadrics, Nat.add_sub_cancel, ht]; omega
    have hG : dimGrassmannian (dimIdealQuadrics (j + 3)) (dimSym2 (j + 3)) =
        (j + 3) ^ 2 * (j + 3 - 3) := by
      rw [hs, hI, dimGrassmannian, Nat.add_sub_cancel, Nat.add_sub_cancel]
      have : (j + 3) * j * (j + 3) = 2 * t * (j + 3) := by rw [ht]
      nlinarith
    refine ⟨hG, ?_, fun h5 => ?_⟩
    · rw [hG, Nat.add_sub_cancel]
      constructor
      · intro h
        have hpos : 0 < (j + 3) ^ 2 := by positivity
        have : j = 1 := by
          have := Nat.eq_of_mul_eq_mul_left hpos (h.trans (mul_one _).symm)
          exact this
        omega
      · intro h; obtain rfl : j = 1 := by omega
        norm_num
    · rw [hG, Nat.add_sub_cancel]
      have : 2 ≤ j := by omega
      nlinarith
  · intro μ c0 c1 h
    have h0 := h ![1, 0, 0, 0]
    have h1 := h ![0, 1, 0, 0]
    simp [jacobiQ0, jacobiQ1] at h0 h1
    exact ⟨h0, h1⟩
  · intro μ x
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [jacobiQ0, jacobiQ1] <;> ring
  · intro μ u v
    simp [det4]; ring
  · intro μ
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun h => h0 (by linarith), fun h => ?_, fun h => by nlinarith [sq_nonneg μ]⟩
      have : (μ - 1) * (μ + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact h1 (by linarith)
      · exact h2 (by linarith)
    · rintro ⟨h0, h1, _⟩
      refine ⟨fun h => h0 (by rw [h]; norm_num), fun h => h1 (by rw [h]; norm_num),
        fun h => h1 (by rw [h]; norm_num)⟩
  · intro M hM i
    obtain ⟨e0, e1, e2, e3, e4, a, b, c, d, e, f, h, i', j, k⟩ :=
      OMA.S_mo_233083.skew_facts M hM
    fin_cases i <;>
      simp [sum5, e0, e1, e2, e3, e4, a, b, c, d, e, f, h, i', j, k] <;> ring
  · intro dd M hM j
    obtain ⟨e0, e1, e2, e3, e4, a, b, c, d, e, f, h, i', j', k⟩ :=
      OMA.S_mo_233083.skew_facts M hM
    fin_cases j <;>
      simp [sum5, conj5, diag5, e0, e1, e2, e3, e4, a, b, c, d, e, f, h, i', j', k] <;>
      ring
  · intro a b hab t M hM j
    obtain ⟨e0, e1, e2, e3, e4, a', b', c, d, e, f, h, i', j', k⟩ :=
      OMA.S_mo_233083.skew_facts M hM
    fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;> fin_cases j <;>
      simp [sum5, conj5, shear5, e0, e1, e2, e3, e4, a', b', c, d, e, f, h, i', j', k] <;>
      ring
  · intro g1 g2 δ1 δ2 h1 h2 M hM j
    have hsk := OMA.S_mo_233083.conj_skew g2 M hM
    have k1 := fun l => h1 (conj5 g2 M) hsk l
    have k2 := h2 M hM j
    rw [OMA.S_mo_233083.conj_mul]
    simp only [sum5, mul5] at k1 k2 ⊢
    linear_combination g2 0 j * k1 0 + g2 1 j * k1 1 + g2 2 j * k1 2 + g2 3 j * k1 3 +
      g2 4 j * k1 4 + δ1 * k2
  · intro g gInv M δ hM hinv hg hδ
    constructor
    · intro hz k
      have hz' : ∀ j, sum5 (fun l => g l j * pfaff5 (conj5 g M) l) = 0 := by
        intro j; rw [hg M hM j, hz j, mul_zero]
      have hid := fun l => congrFun (congrFun hinv l) k
      simp only [sum5, mul5, id5] at hz' hid
      linear_combination (norm := skip) gInv 0 k * hz' 0 + gInv 1 k * hz' 1 + gInv 2 k * hz' 2 +
        gInv 3 k * hz' 3 + gInv 4 k * hz' 4 - pfaff5 (conj5 g M) 0 * hid 0 -
        pfaff5 (conj5 g M) 1 * hid 1 - pfaff5 (conj5 g M) 2 * hid 2 -
        pfaff5 (conj5 g M) 3 * hid 3 - pfaff5 (conj5 g M) 4 * hid 4
      fin_cases k <;> simp <;> ring
    · intro hz j
      have := hg M hM j
      simp only [hz, mul_zero, sum5, add_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hδ
  · intro lam x
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> simp 
  · intro lam x i
    fin_cases i <;> simp  <;> ring
  · intro lam x i
    fin_cases i <;> simp  <;> ring
  · intro lam hl c h i
    have := h (fun j => if j = i then 1 else 0)
    fin_cases i <;> simp [sum5] at this <;>
      first | exact this.resolve_left hl | exact this.resolve_right hl |
        (rcases this with h' | h' <;> simp_all)
  · intro x
    constructor
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
      simp  at h0 h1 h2 h3 h4
      simp only [onNeronLine5]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
        first
          | (refine ⟨0, ?_, ?_, ?_⟩ <;> (simp [*]; done))
          | (refine ⟨1, ?_, ?_, ?_⟩ <;> (simp [*]; done))
          | (refine ⟨2, ?_, ?_, ?_⟩ <;> (simp [*]; done))
          | (refine ⟨3, ?_, ?_, ?_⟩ <;> (simp [*]; done))
          | (refine ⟨4, ?_, ?_, ?_⟩ <;> (simp [*]; done))
    · rintro ⟨k, hk1, hk2, hk3⟩ i
      fin_cases k <;> fin_cases i <;> simp_all 
