import OMAStatements.S_mo_387249
import Mathlib

open OMA.S_mo_387249

namespace OMA.P_mo_387249

variable {n : ℕ}
variable (A B : Matrix (Fin n) (Fin n) ℝ)
variable (x y : Fin n → ℂ) (z : ℂ)

@[local simp] lemma mv_zero : mulVecC A 0 = 0 := by ext i; simp [mulVecC]
@[local simp] lemma mv_neg : mulVecC A (-x) = -mulVecC A x := by
  ext i; simp [mulVecC, Finset.sum_neg_distrib]
lemma mv_add : mulVecC A (x + y) = mulVecC A x + mulVecC A y := by
  ext i; simp [mulVecC, mul_add, Finset.sum_add_distrib]
lemma mv_smul : mulVecC A (z • x) = z • mulVecC A x := by
  funext i
  simp only [mulVecC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
lemma mv_mul : mulVecC (A * B) x = mulVecC A (mulVecC B x) := by
  funext i
  simp only [mulVecC, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma mv_conj : mulVecC A (conjVec x) = conjVec (mulVecC A x) := by
  funext i
  simp [mulVecC, conjVec, map_sum, map_mul]

@[local simp] lemma ip_zero : innerC x 0 = 0 := by simp [innerC]
lemma ip_add_left (w : Fin n → ℂ) : innerC (x + y) w = innerC x w + innerC y w := by
  simp [innerC, map_add, add_mul, Finset.sum_add_distrib]
lemma ip_smul_left : innerC (z • x) y = starRingEnd ℂ z * innerC x y := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, map_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma ip_add' (w : Fin n → ℂ) : innerC x (y + w) = innerC x y + innerC x w := by
  simp [innerC, mul_add, Finset.sum_add_distrib]
lemma ip_smul : innerC x (z • y) = z * innerC x y := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma ip_swap : starRingEnd ℂ (innerC x y) = innerC y x := by
  simp only [innerC, map_sum, map_mul, Complex.conj_conj, mul_comm]
lemma ip_move (h : IsRealSymm A) : innerC x (mulVecC A y) = innerC (mulVecC A x) y := by
  simp only [innerC, mulVecC, Finset.mul_sum, map_sum, map_mul, Complex.conj_ofReal,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h j i]; ring
lemma orth (h : IsRealSymm A) (hx : mulVecC A x = 0) : innerC x (mulVecC A y) = 0 := by
  rw [ip_move A x y h, hx]
  simp [innerC]

lemma psd_zero (h : IsRealSymm A) (hp : IsPosSemiDef A)
    (hx : (innerC x (mulVecC A x)).re = 0) : mulVecC A x = 0 := by
  let w := mulVecC A x
  have hc : ∀ t : ℝ, 0 ≤ (innerC w (mulVecC A w)).re * (t * t) +
      (2 * (innerC w w).re) * t + 0 := by
    intro t
    have hh := hp (x + (t : ℂ) • w)
    rw [mv_add, mv_smul, ip_add', ip_smul, ip_add_left, ip_add_left,
      ip_smul_left, ip_smul_left, ip_move A x w h] at hh
    change 0 ≤ (innerC x w + starRingEnd ℂ (t : ℂ) * innerC w w +
      (t : ℂ) * (innerC w w + starRingEnd ℂ (t : ℂ) * innerC w (mulVecC A w))).re at hh
    simp only [Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hh
    change (innerC x w).re = 0 at hx
    nlinarith only [hh, hx]
  have hd := discrim_le_zero hc
  simp only [discrim, mul_zero, sub_zero] at hd
  have hw : (innerC w w).re = 0 := by nlinarith [sq_nonneg (2 * (innerC w w).re)]
  funext i
  change w i = 0
  have hs : (∑ j, Complex.normSq (w j)) = 0 := by
    simpa [innerC, Complex.re_sum, ← Complex.normSq_eq_conj_mul_self] using hw
  have hi := Finset.single_le_sum (f := fun j => Complex.normSq (w j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp (le_antisymm (hs ▸ hi) (Complex.normSq_nonneg _))

lemma square : nlsOp A B (nlsOp A B (x, y)) =
    (-mulVecC (A * B) x, -mulVecC (B * A) y) := by simp [nlsOp, mv_mul]

lemma neg_mode (h : nlsOp A B (x, y) = (z • x, z • y)) :
    nlsOp A B (x, -y) = ((-z) • x, (-z) • (-y)) := by
  have hv := congrArg Prod.fst h
  have hu := congrArg Prod.snd h
  change mulVecC A y = z • x at hv
  change -mulVecC B x = z • y at hu
  simp [nlsOp, hv, hu, neg_smul]

lemma conj_mode (h : nlsOp A B (x, y) = (z • x, z • y)) :
    nlsOp A B (conjVec x, conjVec y) =
      (starRingEnd ℂ z • conjVec x, starRingEnd ℂ z • conjVec y) := by
  have hv := congrArg (fun p => conjVec p.1) h
  have hu := congrArg (fun p => conjVec p.2) h
  change conjVec (mulVecC A y) = conjVec (z • x) at hv
  change conjVec (-mulVecC B x) = conjVec (z • y) at hu
  apply Prod.ext
  · rw [show (nlsOp A B (conjVec x, conjVec y)).1 = mulVecC A (conjVec y) from rfl,
      mv_conj, hv]
    funext i; simp [conjVec, map_mul]
  · change -mulVecC B (conjVec x) = _
    rw [mv_conj]
    funext i
    simpa [conjVec, map_mul] using congrFun hu i

lemma sq_mode (h : nlsOp A B (x, y) = (z • x, z • y)) :
    mulVecC (A * B) x = (-(z ^ 2)) • x ∧ mulVecC (B * A) y = (-(z ^ 2)) • y := by
  have hv : mulVecC A y = z • x := congrArg Prod.fst h
  have hu : -mulVecC B x = z • y := congrArg Prod.snd h
  have hh := square A B x y
  rw [h] at hh
  simp only [nlsOp, mv_smul, hv, ← smul_neg, hu, smul_smul, ← pow_two] at hh
  constructor
  · simpa [neg_smul] using congrArg (fun p => -p.1) hh.symm
  · simpa [neg_smul] using congrArg (fun p => -p.2) hh.symm

lemma energy (ha : IsRealSymm A) (hb : IsRealSymm B)
    (h : nlsOp A B (x, y) = (z • x, z • y)) :
    (((2 * z.re : ℝ) : ℂ) * hamEnergy A B x y = 0) ∧
    (innerC y (mulVecC A y) * innerC x (mulVecC B x) =
      -(z ^ 2) * (Complex.normSq (innerC x y) : ℂ)) := by
  have hv : mulVecC A y = z • x := congrArg Prod.fst h
  have hu : -mulVecC B x = z • y := congrArg Prod.snd h
  have hu' : mulVecC B x = (-z) • y := by rw [neg_smul, ← hu, neg_neg]
  have e₁ : innerC x (mulVecC B x) = -z * innerC x y := by rw [hu', ip_smul]
  have e₀ : innerC y (mulVecC A y) = z * starRingEnd ℂ (innerC x y) := by
    rw [hv, ip_smul, ip_swap]
  constructor
  · have c₁ := congrArg (starRingEnd ℂ) e₁
    have c₀ := congrArg (starRingEnd ℂ) e₀
    simp only [map_mul, map_neg, ip_swap x, ip_swap y] at c₁ c₀
    rw [← ip_move B x x hb, ← ip_swap x y] at c₁
    rw [← ip_move A y y ha] at c₀
    rw [hamEnergy, ← Complex.add_conj]
    linear_combination z * (c₀ + c₁) + starRingEnd ℂ z * (e₀ + e₁)
  · rw [e₀, e₁, Complex.normSq_eq_conj_mul_self]
    ring

lemma perpendicular (ha : IsRealSymm A) (hb : IsRealSymm B)
    (h : nlsOp A B (x, y) = (z • x, z • y)) (hz : z ≠ 0) :
    (∀ φ, mulVecC A φ = 0 → innerC φ x = 0) ∧
    (∀ ψ, mulVecC B ψ = 0 → innerC ψ y = 0) := by
  have hv : mulVecC A y = z • x := congrArg Prod.fst h
  have hu : -mulVecC B x = z • y := congrArg Prod.snd h
  have hu' : mulVecC B x = (-z) • y := by rw [neg_smul, ← hu, neg_neg]
  constructor
  · intro φ hφ
    have hh := orth A φ y ha hφ
    rw [hv, ip_smul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hz
  · intro ψ hψ
    have hh := orth B ψ x hb hψ
    rw [hu', ip_smul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hz)

lemma unstable (ha : IsRealSymm A) (hb : IsRealSymm B)
    (h : nlsOp A B (x, y) = (z • x, z • y))
    (hp : IsPosSemiDef A) (hr : z.re ≠ 0) (hne : (x, y) ≠ (0, 0)) :
    (innerC x (mulVecC B x)).re < 0 := by
  have hz : z ≠ 0 := by intro he; exact hr (by simp [he])
  have he := (energy A B x y z ha hb h).1
  have hk : (((2 * z.re : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hr
  have hsum := congrArg Complex.re ((mul_eq_zero.mp he).resolve_left hk)
  simp only [hamEnergy, Complex.add_re, Complex.zero_re] at hsum
  have hv : mulVecC A y = z • x := congrArg Prod.fst h
  have hu : -mulVecC B x = z • y := congrArg Prod.snd h
  have hn : (innerC y (mulVecC A y)).re ≠ 0 := by
    intro hy
    have h₁ := psd_zero A y ha hp hy
    have hx : x = 0 := (smul_eq_zero.mp (hv.symm.trans h₁)).resolve_left hz
    have h₂ : z • y = 0 := by simpa [hx] using hu.symm
    exact hne (by rw [hx, (smul_eq_zero.mp h₂).resolve_left hz])
  linarith [(lt_of_le_of_ne (hp y) (Ne.symm hn))]

lemma stable (ha : IsRealSymm A) (hb : IsRealSymm B)
    (h : nlsOp A B (x, y) = (z • x, z • y))
    (hp : IsPosSemiDef A) (hc : IsPosDefOnOrthKer A B) (hne : (x, y) ≠ (0, 0)) :
    z.re = 0 := by
  by_contra hr
  have hn := unstable A B x y z ha hb h hp hr hne
  have hz : z ≠ 0 := by intro he; exact hr (by simp [he])
  have hx : x ≠ 0 := by intro he; simp [he] at hn
  exact (not_lt_of_gt (hc x hx (perpendicular A B x y z ha hb h hz).1)) hn

lemma mat_sym (a b c : ℝ) : IsRealSymm (mat2R a b b c) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma mv_fin₀ (a b c d : ℝ) (x : Fin 2 → ℂ) :
    mulVecC (mat2R a b c d) x 0 = (a : ℂ) * x 0 + (b : ℂ) * x 1 := by
  rw [mulVecC, Fin.sum_univ_two]
  rfl

lemma mv_fin₁ (a b c d : ℝ) (x : Fin 2 → ℂ) :
    mulVecC (mat2R a b c d) x 1 = (c : ℂ) * x 0 + (d : ℂ) * x 1 := by
  rw [mulVecC, Fin.sum_univ_two]
  rfl

lemma ip_fin (x y : Fin 2 → ℂ) :
    innerC x y = starRingEnd ℂ (x 0) * y 0 + starRingEnd ℂ (x 1) * y 1 := by
  simp only [innerC, Fin.sum_univ_two]

lemma mode_fin (α a b c : ℝ) (z : ℂ) (x y : Fin 2 → ℂ) :
    nlsOp (mat2R 0 0 0 α) (mat2R a b b c) (x, y) = (z • x, z • y) ↔
      0 = z * x 0 ∧ (α : ℂ) * y 1 = z * x 1 ∧
      -((a : ℂ) * x 0 + (b : ℂ) * x 1) = z * y 0 ∧
      -((b : ℂ) * x 0 + (c : ℂ) * x 1) = z * y 1 := by
  simp only [nlsOp, Prod.mk.injEq, funext_iff, Fin.forall_fin_two, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, mv_fin₀, mv_fin₁, Complex.ofReal_zero, zero_mul, zero_add]
  tauto

lemma energy_fin (d : ℝ) (x : Fin 2 → ℂ) :
    (starRingEnd ℂ (x 1) * ((d : ℂ) * x 1)).re = d * Complex.normSq (x 1) := by
  rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]

end OMA.P_mo_387249

open OMA.P_mo_387249

theorem OMA.solution : type_of% @OMA.S_mo_387249.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A B z x y
    refine ⟨square A B x y, fun h => ?_⟩
    have h' := conj_mode A B x y z h
    exact ⟨neg_mode A B x y z h, h', neg_mode A B _ _ _ h', sq_mode A B x y z h⟩
  · intro n A B ha hb
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp [nlsOp, Prod.mk.injEq, and_comm]
    · intro φ ψ hφ hψ
      have h : nlsOp A B (ψ, 0) = (0, φ) := by simp [nlsOp, hψ, mv_zero]
      exact ⟨h, by rw [h]; simp [nlsOp, hφ, mv_zero]⟩
    · rintro φ ψ hφ hn ⟨w₁, w₂, h⟩
      have hw : mulVecC A w₂ = ψ := congrArg Prod.fst h
      exact hn (hw ▸ orth A φ w₂ ha hφ)
  · intro n A B ha hb z x y h
    have he := energy A B x y z ha hb h
    exact ⟨he.1, he.2, perpendicular A B x y z ha hb h,
      stable A B x y z ha hb h, unstable A B x y z ha hb h⟩
  · intro α a b c hα
    dsimp
    let φ : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
    have hφ : mulVecC (mat2R 0 0 0 α) φ = 0 := by
      funext i
      fin_cases i <;> simp [mv_fin₀, mv_fin₁, φ]
    have ha := mat_sym 0 0 α
    have hb := mat_sym a b c
    have hp : IsPosSemiDef (mat2R 0 0 0 α) := by
      intro x
      simp only [ip_fin, mv_fin₀, mv_fin₁, Complex.ofReal_zero, zero_mul, zero_add,
        mul_zero, energy_fin]
      exact mul_nonneg hα.le (Complex.normSq_nonneg _)
    refine ⟨ha, hb, hp, ?_, ?_, ?_⟩
    · intro hc
      have hd : IsPosDefOnOrthKer (mat2R 0 0 0 α) (mat2R a b b c) := by
        intro x hn hh
        have hx : x 0 = 0 := by simpa [ip_fin, φ] using hh φ hφ
        have hx₁ : x 1 ≠ 0 := by
          intro h
          exact hn (by funext i; fin_cases i <;> assumption)
        simp only [ip_fin, mv_fin₀, mv_fin₁, hx, map_zero, zero_mul, mul_zero, zero_add,
          energy_fin]
        exact mul_pos hc (Complex.normSq_pos.mpr hx₁)
      refine ⟨hd, fun z x y h hn => ⟨stable _ _ x y z ha hb h hp hd hn, ?_⟩⟩
      by_cases hz : z = 0
      · exact Or.inl (by simp [hz])
      right
      obtain ⟨h₀, h₁, h₂, h₃⟩ := (mode_fin α a b c z x y).mp h
      have hx : x 0 = 0 := (mul_eq_zero.mp h₀.symm).resolve_left hz
      simp only [hx, mul_zero, zero_add] at h₂ h₃
      have hx₁ : x 1 ≠ 0 := by
        intro he
        have hx' : x = 0 := by funext i; fin_cases i <;> assumption
        have hy' : y = 0 := by
          funext i
          fin_cases i
          · exact (mul_eq_zero.mp (by simpa [he] using h₂.symm)).resolve_left hz
          · exact (mul_eq_zero.mp (by simpa [he] using h₃.symm)).resolve_left hz
        exact hn (by rw [hx', hy'])
      have hh : (z ^ 2 + (α : ℂ) * c) * x 1 = 0 := by
        linear_combination -(z * h₁ + (α : ℂ) * h₃)
      have hz' := (mul_eq_zero.mp hh).resolve_right hx₁
      push_cast
      linear_combination hz'
    · intro r hr hs
      let x : Fin 2 → ℂ := fun i => if i = 0 then 0 else α
      let y : Fin 2 → ℂ := fun i => if i = 0 then -(b : ℂ) * α / r else r
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      refine ⟨x, y, ?_, (mode_fin _ _ _ _ _ _ _).mpr ?_⟩
      · intro h
        have h' := congrFun (congrArg Prod.fst h) 1
        exact hα.ne' (by exact_mod_cast (show (α : ℂ) = 0 from by simpa [x] using h'))
      · simp [x, y, mul_comm (α : ℂ) (r : ℂ)]
        constructor
        · field_simp <;> ring
        · have hs' : (r : ℂ) ^ 2 = (α : ℂ) * -(c : ℂ) := by exact_mod_cast hs
          linear_combination -hs'
    · intro h
      have hd : (↑(a * c - b ^ 2) : ℂ) ≠ 0 := by exact_mod_cast h.ne
      let ψ : Fin 2 → ℂ := fun i =>
        if i = 0 then ((-c / (a * c - b ^ 2) : ℝ) : ℂ)
        else ((b / (a * c - b ^ 2) : ℝ) : ℂ)
      have hreal : (innerC φ ψ).re = -c / (a * c - b ^ 2) := by
        simp only [ip_fin, φ, ψ, if_pos (show (0 : Fin 2) = 0 from rfl),
          if_neg (show (1 : Fin 2) ≠ 0 by decide), if_true, if_false,
          map_one, map_zero, one_mul, zero_mul, add_zero, Complex.ofReal_re]
      refine ⟨hφ, ?_, hreal, ?_⟩
      · funext i
        fin_cases i <;> simp [mv_fin₀, mv_fin₁]
        all_goals push_cast at hd ⊢
        all_goals field_simp <;> ring
      · change 0 < (innerC φ ψ).re ↔ 0 < c
        rw [hreal, div_pos_iff]
        constructor
        · rintro (⟨_, hp'⟩ | ⟨hn, _⟩)
          · linarith
          · linarith
        · intro hc
          exact Or.inr ⟨neg_neg_of_pos hc, h⟩
