import OMAStatements.S_mo_458318

namespace OMA.P_mo_458318

open OMA.S_mo_458318

/-! ### Section 0: Self-Contained Field & Group Helpers -/

private lemma field_sub_eq_zero {K : Type} [Field K] {a b : K} (h : a - b = 0) : a = b := by
  calc a = (a - b) + b := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

private lemma field_neg_inj {K : Type} [Field K] {a b : K} (h : -a = -b) : a = b := by
  calc a = -(-a) := (neg_neg a).symm
    _ = -(-b) := congrArg Neg.neg h
    _ = b := neg_neg b

private lemma field_inv_mul_cancel {K : Type} [Field K] {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel₀ ha]

private lemma field_neg_add {K : Type} [Field K] (a b : K) : -(a + b) = -a + -b := by
  rw [neg_add_rev, add_comm]

private lemma field_sub_zero {K : Type} [Field K] (a : K) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma field_one_ne_zero {K : Type} [Field K] : (1 : K) ≠ 0 := by
  intro h
  rcases exists_pair_ne K with ⟨x, y, hxy⟩
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [← h]
    _ = y := mul_one y

private lemma field_three_eq {K : Type} [Field K] : (3 : K) = 1 + 1 + 1 := by
  have h2 : (2 : K) = 1 + 1 := one_add_one_eq_two.symm
  calc (3 : K) = ((2 + 1 : ℕ) : K) := rfl
    _ = (2 : K) + 1 := by rw [Nat.cast_add, Nat.cast_one]; rfl
    _ = 1 + 1 + 1 := by rw [h2]

/-! ### Section 1: Pure Constructive $C_2$ and Character Criterion -/

private lemma c2Mul_eq_true_iff (a b : Bool) : c2Mul a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private lemma c2Mul_self (a : Bool) : c2Mul a a = true := by
  cases a <;> rfl

private lemma quadChar_inv {G : Type} [CommGroup G] {χ : G → Bool}
    (hχ : IsQuadChar χ) (x : G) : χ x⁻¹ = χ x := by
  have h1 : χ (x * x⁻¹) = true := by
    rw [mul_inv_cancel]
    exact hχ.1
  rw [hχ.2] at h1
  exact ((c2Mul_eq_true_iff _ _).mp h1).symm

private lemma char_criterion {Kstar Estar : Type} [CommGroup Kstar] [CommGroup Estar]
    (D : QuadExtCharData Kstar Estar) (χ : Estar → Bool) (hχ : IsQuadChar χ) :
    ((∀ x, χ (D.iota x) = D.chiEK x) →
      (∃ y, χ y = false) ∧ (∀ y, χ (D.tau y) = χ y)) ∧
    ((∀ y, χ (D.tau y) = χ y) ↔
      (∀ x, χ (D.iota x) = true) ∨ (∀ x, χ (D.iota x) = D.chiEK x)) := by
  have hgal_of_eq : (∀ x, χ (D.iota x) = D.chiEK x) → ∀ y, χ (D.tau y) = χ y := by
    intro heq y
    have hnorm : D.chiEK (D.norm y) = true := (D.chiEK_ker (D.norm y)).mpr ⟨y, rfl⟩
    have hmul : c2Mul (χ y) (χ (D.tau y)) = true := by
      rw [← hχ.2, ← D.iota_norm, heq, hnorm]
    exact ((c2Mul_eq_true_iff _ _).mp hmul).symm
  constructor
  · intro heq
    refine ⟨?_, hgal_of_eq heq⟩
    rcases D.chiEK_nontriv with ⟨x₀, hx₀⟩
    exact ⟨D.iota x₀, (heq x₀).trans hx₀⟩
  · constructor
    · intro htau
      rcases D.chiEK_nontriv with ⟨x₀, hx₀⟩
      have hker_true : ∀ x, D.chiEK x = true → χ (D.iota x) = true := by
        intro x hx
        rcases (D.chiEK_ker x).mp hx with ⟨y, rfl⟩
        rw [D.iota_norm, hχ.2, htau, c2Mul_self]
      have hnonker_eq : ∀ x, D.chiEK x = false → χ (D.iota x) = χ (D.iota x₀) := by
        intro x hx
        have hquot_ker : D.chiEK (x * x₀⁻¹) = true := by
          rw [D.chiEK_char.2, quadChar_inv D.chiEK_char, hx, hx₀]
          rfl
        have h1 : χ (D.iota (x * x₀⁻¹)) = true := hker_true (x * x₀⁻¹) hquot_ker
        have hiota_inv : D.iota x₀⁻¹ = (D.iota x₀)⁻¹ := by
          have hmul : D.iota x₀ * D.iota x₀⁻¹ = 1 := by
            rw [← D.iota_mul, mul_inv_cancel, D.iota_one]
          calc D.iota x₀⁻¹ = (D.iota x₀)⁻¹ * (D.iota x₀ * D.iota x₀⁻¹) := by
                rw [← mul_assoc, inv_mul_cancel, one_mul]
            _ = (D.iota x₀)⁻¹ := by rw [hmul, mul_one]
        rw [D.iota_mul, hiota_inv, hχ.2, quadChar_inv hχ] at h1
        exact (c2Mul_eq_true_iff _ _).mp h1
      cases hx0val : χ (D.iota x₀)
      · right
        intro x
        cases hxk : D.chiEK x
        · exact (hnonker_eq x hxk).trans hx0val
        · exact hker_true x hxk
      · left
        intro x
        cases hxk : D.chiEK x
        · exact (hnonker_eq x hxk).trans hx0val
        · exact hker_true x hxk
    · intro hor
      rcases hor with htriv | heq
      · intro y
        have hmul : c2Mul (χ y) (χ (D.tau y)) = true := by
          rw [← hχ.2, ← D.iota_norm, htriv]
        exact ((c2Mul_eq_true_iff _ _).mp hmul).symm
      · exact hgal_of_eq heq

/-! ### Section 2: Hilbert-Symbol Projection Formula Bridge -/

private lemma hilbert_bridge {Kstar Estar : Type} [CommGroup Kstar] [CommGroup Estar]
    (D : QuadExtCharData Kstar Estar) (d : Kstar)
    (H : HilbertSymbolData D d) (α : Estar) :
    ((∀ x, H.symE (D.iota x) α = D.chiEK x) ↔ ∃ c : Kstar, D.norm α = d * (c * c)) ∧
    ((∀ x, H.symE (D.iota x) α = true) ↔ ∃ c : Kstar, D.norm α = c * c) ∧
    ((∀ y, H.symE (D.tau y) α = H.symE y α) ↔
      (∃ c : Kstar, D.norm α = c * c) ∨ (∃ c : Kstar, D.norm α = d * (c * c))) := by
  have hc4 : (∀ x, H.symE (D.iota x) α = D.chiEK x) ↔ ∃ c : Kstar, D.norm α = d * (c * c) := by
    have hiff1 : (∀ x, H.symE (D.iota x) α = D.chiEK x) ↔
        ∀ x, H.symK x (D.norm α * d⁻¹) = true := by
      constructor
      · intro h x
        have hmul : H.symK x (D.norm α * d⁻¹) = c2Mul (H.symK x (D.norm α)) (H.symK x d⁻¹) :=
          (H.symK_right x).2 (D.norm α) d⁻¹
        have hinv : H.symK x d⁻¹ = H.symK x d := quadChar_inv (H.symK_right x) d
        rw [hmul, hinv, ← H.proj_formula, ← H.chiEK_eq_symK]
        exact (c2Mul_eq_true_iff _ _).mpr (h x)
      · intro h x
        have hx := h x
        have hmul : H.symK x (D.norm α * d⁻¹) = c2Mul (H.symK x (D.norm α)) (H.symK x d⁻¹) :=
          (H.symK_right x).2 (D.norm α) d⁻¹
        have hinv : H.symK x d⁻¹ = H.symK x d := quadChar_inv (H.symK_right x) d
        rw [hmul, hinv, ← H.proj_formula, ← H.chiEK_eq_symK] at hx
        exact (c2Mul_eq_true_iff _ _).mp hx
    rw [hiff1, H.symK_nondeg]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      calc D.norm α = (D.norm α * d⁻¹) * d := by rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = (c * c) * d := by rw [hc]
        _ = d * (c * c) := mul_comm _ _
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [hc, mul_comm d (c * c), mul_assoc, mul_inv_cancel, mul_one]
  have hv4 : (∀ x, H.symE (D.iota x) α = true) ↔ ∃ c : Kstar, D.norm α = c * c := by
    have hiff : (∀ x, H.symE (D.iota x) α = true) ↔ ∀ x, H.symK x (D.norm α) = true := by
      constructor <;> intro h x
      · rw [← H.proj_formula]; exact h x
      · rw [H.proj_formula]; exact h x
    rw [hiff, H.symK_nondeg]
  have hgal : (∀ y, H.symE (D.tau y) α = H.symE y α) ↔
      (∃ c : Kstar, D.norm α = c * c) ∨ (∃ c : Kstar, D.norm α = d * (c * c)) := by
    rw [(char_criterion D (fun y => H.symE y α) (H.symE_left α)).2, hv4, hc4]
  exact ⟨hc4, hv4, hgal⟩

/-! ### Section 3: Elementary Kummer Norm Criterion on $E = K(\sqrt{d})$ -/

private lemma quadExt_ext {K : Type} {d : K} {x y : QuadExt K d}
    (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  simp only at hre him
  subst hre
  subst him
  rfl

private lemma quadExt_mul_comm {K : Type} [Field K] {d : K} (x y : QuadExt K d) :
    QuadExt.mul x y = QuadExt.mul y x := by
  apply quadExt_ext <;> simp [QuadExt.mul, mul_comm, add_comm]

private lemma field_mul_left_comm {K : Type} [Field K] (a b c : K) :
    a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

private lemma quadExt_mul_assoc {K : Type} [Field K] {d : K} (x y z : QuadExt K d) :
    QuadExt.mul (QuadExt.mul x y) z = QuadExt.mul x (QuadExt.mul y z) := by
  apply quadExt_ext
  · simp only [QuadExt.mul]
    rw [add_mul, add_mul, mul_add, mul_add, mul_add]
    have t1 : x.re * y.re * z.re = x.re * (y.re * z.re) := mul_assoc _ _ _
    have t2 : d * (x.im * y.im) * z.re = d * (x.im * (y.im * z.re)) := by
      rw [mul_assoc, mul_assoc]
    have t3 : d * (x.re * y.im * z.im) = x.re * (d * (y.im * z.im)) := by
      rw [mul_assoc x.re y.im z.im, field_mul_left_comm d x.re]
    have t4 : d * (x.im * y.re * z.im) = d * (x.im * (y.re * z.im)) := by
      rw [mul_assoc x.im y.re z.im]
    rw [t1, t2, t3, t4]
    rw [add_assoc (x.re * (y.re * z.re)), add_assoc (x.re * (y.re * z.re))]
    congr 1
    rw [← add_assoc, add_comm (d * (x.im * (y.im * z.re))), add_assoc,
      add_comm (d * (x.im * (y.im * z.re))), mul_add]
  · simp only [QuadExt.mul]
    rw [add_mul, add_mul, mul_add, mul_add]
    have t1 : x.re * y.re * z.im = x.re * (y.re * z.im) := mul_assoc _ _ _
    have t2 : d * (x.im * y.im) * z.im = x.im * (d * (y.im * z.im)) := by
      rw [mul_assoc, mul_assoc x.im y.im z.im, field_mul_left_comm d x.im]
    have t3 : x.re * y.im * z.re = x.re * (y.im * z.re) := mul_assoc _ _ _
    have t4 : x.im * y.re * z.re = x.im * (y.re * z.re) := mul_assoc _ _ _
    rw [t1, t2, t3, t4]
    rw [add_assoc (x.re * (y.re * z.im)), add_assoc (x.re * (y.re * z.im))]
    congr 1
    rw [← add_assoc, add_comm (x.im * (d * (y.im * z.im))), add_assoc,
      add_comm (x.im * (d * (y.im * z.im)))]

private lemma quadExt_mul_one {K : Type} [Field K] {d : K} (x : QuadExt K d) :
    QuadExt.mul x QuadExt.one = x := by
  apply quadExt_ext <;> simp [QuadExt.mul, QuadExt.one]

private lemma quadExt_mul_negOne {K : Type} [Field K] {d : K} (x : QuadExt K d) :
    QuadExt.mul x QuadExt.negOne = ⟨-x.re, -x.im⟩ := by
  apply quadExt_ext <;> simp [QuadExt.mul, QuadExt.negOne]

private lemma quadExt_conj_mul {K : Type} [Field K] {d : K} (x y : QuadExt K d) :
    (QuadExt.mul x y).conj = QuadExt.mul x.conj y.conj := by
  apply quadExt_ext
  · simp [QuadExt.mul, QuadExt.conj]
  · simp [QuadExt.mul, QuadExt.conj, neg_add_rev, add_comm]

private lemma quadExt_mul_conj {K : Type} [Field K] {d : K} (x : QuadExt K d) :
    QuadExt.mul x x.conj = ⟨x.norm, 0⟩ := by
  apply quadExt_ext
  · simp [QuadExt.mul, QuadExt.conj, QuadExt.norm, sub_eq_add_neg]
  · simp [QuadExt.mul, QuadExt.conj, mul_comm, neg_add_cancel]

private lemma quadExt_norm_mul {K : Type} [Field K] {d : K} (x y : QuadExt K d) :
    (QuadExt.mul x y).norm = x.norm * y.norm := by
  have h2 : QuadExt.mul (QuadExt.mul x y) (QuadExt.mul x y).conj =
      QuadExt.mul (QuadExt.mul x x.conj) (QuadExt.mul y y.conj) := by
    rw [quadExt_conj_mul, quadExt_mul_assoc, ← quadExt_mul_assoc y x.conj y.conj,
      quadExt_mul_comm y x.conj, quadExt_mul_assoc x.conj y y.conj, ← quadExt_mul_assoc]
  rw [quadExt_mul_conj (QuadExt.mul x y), quadExt_mul_conj x, quadExt_mul_conj y] at h2
  have h3 := congrArg QuadExt.re h2
  simpa [QuadExt.mul] using h3

private lemma quadExt_norm_ne_zero {K : Type} [Field K] {d : K}
    (hd : ∀ c : K, c * c ≠ d) {x : QuadExt K d} (hx : x ≠ QuadExt.zero) :
    x.norm ≠ 0 := by
  intro h0
  have heq : x.re * x.re = d * (x.im * x.im) := field_sub_eq_zero h0
  by_cases him : x.im = 0
  · rw [him, mul_zero, mul_zero] at heq
    have hre : x.re = 0 := by
      by_cases h0r : x.re = 0
      · exact h0r
      · exfalso
        have h1 : (1 : K) = 0 := by
          calc (1 : K) = x.re⁻¹ * (x.re⁻¹ * (x.re * x.re)) := by
                rw [← mul_assoc x.re⁻¹ x.re x.re, field_inv_mul_cancel h0r, one_mul,
                  field_inv_mul_cancel h0r]
            _ = x.re⁻¹ * (x.re⁻¹ * 0) := by rw [heq]
            _ = 0 := by rw [mul_zero, mul_zero]
        exact field_one_ne_zero h1
    exact hx (quadExt_ext hre him)
  · apply hd (x.re * x.im⁻¹)
    have hsq : (x.re * x.im⁻¹) * (x.re * x.im⁻¹) = (x.re * x.re) * (x.im⁻¹ * x.im⁻¹) := by
      rw [mul_assoc, ← mul_assoc x.im⁻¹ x.re, mul_comm x.im⁻¹ x.re, mul_assoc, ← mul_assoc]
    rw [hsq, heq, mul_assoc, ← mul_assoc (x.im * x.im), mul_assoc x.im x.im x.im⁻¹,
      mul_inv_cancel₀ him, mul_one, mul_inv_cancel₀ him, mul_one]

private def quadExt_inv {K : Type} [Field K] {d : K} (x : QuadExt K d) : QuadExt K d :=
  ⟨x.re * x.norm⁻¹, -x.im * x.norm⁻¹⟩

private lemma quadExt_mul_inv {K : Type} [Field K] {d : K}
    {x : QuadExt K d} (hn : x.norm ≠ 0) :
    QuadExt.mul x (quadExt_inv x) = QuadExt.one := by
  apply quadExt_ext
  · simp only [QuadExt.mul, quadExt_inv, QuadExt.one]
    have h1 : x.re * (x.re * x.norm⁻¹) + d * (x.im * (-x.im * x.norm⁻¹)) =
        (x.re * x.re - d * (x.im * x.im)) * x.norm⁻¹ := by
      rw [sub_eq_add_neg, add_mul, mul_assoc, neg_mul, neg_mul, mul_neg, mul_neg,
        mul_assoc, mul_assoc]
    rw [h1]
    exact mul_inv_cancel₀ hn
  · simp only [QuadExt.mul, quadExt_inv, QuadExt.one]
    have h1 : x.re * (-x.im * x.norm⁻¹) = -(x.im * (x.re * x.norm⁻¹)) := by
      rw [neg_mul, mul_neg, ← mul_assoc, mul_comm x.re x.im, mul_assoc]
    rw [h1, neg_add_cancel]

private lemma eq_zero_of_eq_neg {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {a : K}
    (ha : a = -a) : a = 0 := by
  have h1 : a + a = 0 := by
    calc a + a = a + -a := congrArg (a + ·) ha
      _ = 0 := add_neg_cancel a
  have hsum : (2 : K) * a = 0 := by
    rw [← one_add_one_eq_two, add_mul, one_mul]
    exact h1
  calc a = (2 : K)⁻¹ * ((2 : K) * a) := by
        rw [← mul_assoc, field_inv_mul_cancel h2, one_mul]
    _ = (2 : K)⁻¹ * 0 := by rw [hsum]
    _ = 0 := mul_zero _

private lemma kummer_c4_branch {K : Type} [Field K] {d : K}
    (h2 : (2 : K) ≠ 0) (hd : ∀ c : K, c * c ≠ d)
    {α : QuadExt K d} (hα : α ≠ QuadExt.zero) :
    (∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
        α.conj = QuadExt.mul α (QuadExt.mul β β) ∧
        QuadExt.mul β β.conj = QuadExt.negOne) ↔
      (∃ c : K, c ≠ 0 ∧ α.norm = d * (c * c)) := by
  have hαn : α.norm ≠ 0 := quadExt_norm_ne_zero hd hα
  constructor
  · rintro ⟨β, _, hconj, hβn⟩
    let γ : QuadExt K d := QuadExt.mul α β
    have hγconj : γ.conj = ⟨-γ.re, -γ.im⟩ := by
      calc γ.conj = QuadExt.mul α.conj β.conj := quadExt_conj_mul α β
        _ = QuadExt.mul (QuadExt.mul α (QuadExt.mul β β)) β.conj := by rw [hconj]
        _ = QuadExt.mul α (QuadExt.mul (QuadExt.mul β β) β.conj) := quadExt_mul_assoc _ _ _
        _ = QuadExt.mul α (QuadExt.mul β (QuadExt.mul β β.conj)) := by
              rw [quadExt_mul_assoc β β β.conj]
        _ = QuadExt.mul γ (QuadExt.mul β β.conj) := (quadExt_mul_assoc α β _).symm
        _ = QuadExt.mul γ QuadExt.negOne := by rw [hβn]
        _ = ⟨-γ.re, -γ.im⟩ := quadExt_mul_negOne γ
    have hγre : γ.re = 0 := eq_zero_of_eq_neg h2 (congrArg QuadExt.re hγconj)
    have hβnorm : β.norm = -1 := by
      have h := congrArg QuadExt.re ((quadExt_mul_conj β).symm.trans hβn)
      simpa [QuadExt.negOne] using h
    have hγnorm1 : γ.norm = -α.norm := by
      rw [quadExt_norm_mul, hβnorm, mul_neg_one]
    have hγnorm2 : γ.norm = -(d * (γ.im * γ.im)) := by
      simp [QuadExt.norm, hγre]
    have hnorm_eq : α.norm = d * (γ.im * γ.im) := field_neg_inj (hγnorm1.symm.trans hγnorm2)
    have him_ne : γ.im ≠ 0 := by
      intro him0
      rw [him0, mul_zero, mul_zero] at hnorm_eq
      exact hαn hnorm_eq
    exact ⟨γ.im, him_ne, hnorm_eq⟩
  · rintro ⟨c, _, hnorm⟩
    let γ : QuadExt K d := ⟨0, c⟩
    let β : QuadExt K d := QuadExt.mul γ (quadExt_inv α)
    have hαβ : QuadExt.mul α β = γ := by
      calc QuadExt.mul α β = QuadExt.mul α (QuadExt.mul (quadExt_inv α) γ) := by
            dsimp only [β]
            rw [quadExt_mul_comm γ (quadExt_inv α)]
        _ = QuadExt.mul (QuadExt.mul α (quadExt_inv α)) γ := (quadExt_mul_assoc _ _ _).symm
        _ = QuadExt.mul QuadExt.one γ := by rw [quadExt_mul_inv hαn]
        _ = γ := by rw [quadExt_mul_comm, quadExt_mul_one]
    have hγnorm : γ.norm = -α.norm := by
      rw [hnorm]
      simp [γ, QuadExt.norm]
    have hβnorm : β.norm = -1 := by
      have hmul : α.norm * β.norm = -α.norm := by
        rw [← quadExt_norm_mul, hαβ, hγnorm]
      calc β.norm = α.norm⁻¹ * (α.norm * β.norm) := by
            rw [← mul_assoc, field_inv_mul_cancel hαn, one_mul]
        _ = α.norm⁻¹ * (-α.norm) := by rw [hmul]
        _ = -(α.norm⁻¹ * α.norm) := mul_neg _ _
        _ = -1 := by rw [field_inv_mul_cancel hαn]
    have hβmulconj : QuadExt.mul β β.conj = QuadExt.negOne := by
      rw [quadExt_mul_conj, hβnorm]
      rfl
    have hβne : β ≠ QuadExt.zero := by
      intro h0
      rw [h0] at hβnorm
      have h0n : (QuadExt.zero : QuadExt K d).norm = 0 := by
        simp [QuadExt.zero, QuadExt.norm]
      rw [h0n] at hβnorm
      exact field_one_ne_zero (field_neg_inj (hβnorm.symm.trans neg_zero.symm))
    have hγconj : γ.conj = QuadExt.mul γ QuadExt.negOne := by
      apply quadExt_ext <;> simp [γ, QuadExt.conj, QuadExt.mul, QuadExt.negOne]
    have hconj_eq : α.conj = QuadExt.mul α (QuadExt.mul β β) := by
      have hstep : QuadExt.mul (QuadExt.mul α.conj β.conj) β =
          QuadExt.mul (QuadExt.mul γ QuadExt.negOne) β := by
        rw [← quadExt_conj_mul, hαβ, hγconj]
      have hL : QuadExt.mul (QuadExt.mul α.conj β.conj) β = ⟨-α.conj.re, -α.conj.im⟩ := by
        rw [quadExt_mul_assoc, quadExt_mul_comm β.conj β, hβmulconj, quadExt_mul_negOne]
      have hR : QuadExt.mul (QuadExt.mul γ QuadExt.negOne) β =
          ⟨-(QuadExt.mul α (QuadExt.mul β β)).re, -(QuadExt.mul α (QuadExt.mul β β)).im⟩ := by
        calc QuadExt.mul (QuadExt.mul γ QuadExt.negOne) β
            = QuadExt.mul (QuadExt.mul QuadExt.negOne γ) β := by rw [quadExt_mul_comm γ]
          _ = QuadExt.mul QuadExt.negOne (QuadExt.mul γ β) := quadExt_mul_assoc _ _ _
          _ = QuadExt.mul (QuadExt.mul γ β) QuadExt.negOne := quadExt_mul_comm _ _
          _ = QuadExt.mul (QuadExt.mul α (QuadExt.mul β β)) QuadExt.negOne := by
                rw [← hαβ, quadExt_mul_assoc α β β]
          _ = ⟨-(QuadExt.mul α (QuadExt.mul β β)).re, -(QuadExt.mul α (QuadExt.mul β β)).im⟩ :=
                quadExt_mul_negOne _
      rw [hL, hR] at hstep
      exact quadExt_ext (field_neg_inj (congrArg QuadExt.re hstep))
        (field_neg_inj (congrArg QuadExt.im hstep))
    exact ⟨β, hβne, hconj_eq, hβmulconj⟩

private lemma kummer_v4_branch {K : Type} [Field K] {d : K}
    (h2 : (2 : K) ≠ 0) (hd : ∀ c : K, c * c ≠ d)
    {α : QuadExt K d} (hα : α ≠ QuadExt.zero) :
    (∃ β : QuadExt K d, β ≠ QuadExt.zero ∧
        α.conj = QuadExt.mul α (QuadExt.mul β β) ∧
        QuadExt.mul β β.conj = QuadExt.one) ↔
      (∃ c : K, c ≠ 0 ∧ α.norm = c * c) := by
  have hαn : α.norm ≠ 0 := quadExt_norm_ne_zero hd hα
  constructor
  · rintro ⟨β, _, hconj, hβn⟩
    let γ : QuadExt K d := QuadExt.mul α β
    have hγconj : γ.conj = γ := by
      calc γ.conj = QuadExt.mul α.conj β.conj := quadExt_conj_mul α β
        _ = QuadExt.mul (QuadExt.mul α (QuadExt.mul β β)) β.conj := by rw [hconj]
        _ = QuadExt.mul α (QuadExt.mul (QuadExt.mul β β) β.conj) := quadExt_mul_assoc _ _ _
        _ = QuadExt.mul α (QuadExt.mul β (QuadExt.mul β β.conj)) := by
              rw [quadExt_mul_assoc β β β.conj]
        _ = QuadExt.mul γ (QuadExt.mul β β.conj) := (quadExt_mul_assoc α β _).symm
        _ = QuadExt.mul γ QuadExt.one := by rw [hβn]
        _ = γ := quadExt_mul_one γ
    have hγim : γ.im = 0 := eq_zero_of_eq_neg h2 (congrArg QuadExt.im hγconj).symm
    have hβnorm : β.norm = 1 := by
      have h := congrArg QuadExt.re ((quadExt_mul_conj β).symm.trans hβn)
      simpa [QuadExt.one] using h
    have hγnorm1 : γ.norm = α.norm := by
      rw [quadExt_norm_mul, hβnorm, mul_one]
    have hγnorm2 : γ.norm = γ.re * γ.re := by
      simp [QuadExt.norm, hγim, field_sub_zero]
    have hnorm_eq : α.norm = γ.re * γ.re := hγnorm1.symm.trans hγnorm2
    have hre_ne : γ.re ≠ 0 := by
      intro hre0
      rw [hre0, mul_zero] at hnorm_eq
      exact hαn hnorm_eq
    exact ⟨γ.re, hre_ne, hnorm_eq⟩
  · rintro ⟨c, _, hnorm⟩
    let γ : QuadExt K d := ⟨c, 0⟩
    let β : QuadExt K d := QuadExt.mul γ (quadExt_inv α)
    have hαβ : QuadExt.mul α β = γ := by
      calc QuadExt.mul α β = QuadExt.mul α (QuadExt.mul (quadExt_inv α) γ) := by
            dsimp only [β]
            rw [quadExt_mul_comm γ (quadExt_inv α)]
        _ = QuadExt.mul (QuadExt.mul α (quadExt_inv α)) γ := (quadExt_mul_assoc _ _ _).symm
        _ = QuadExt.mul QuadExt.one γ := by rw [quadExt_mul_inv hαn]
        _ = γ := by rw [quadExt_mul_comm, quadExt_mul_one]
    have hγnorm : γ.norm = α.norm := by
      rw [hnorm]
      simp [γ, QuadExt.norm, field_sub_zero]
    have hβnorm : β.norm = 1 := by
      have hmul : α.norm * β.norm = α.norm := by
        rw [← quadExt_norm_mul, hαβ, hγnorm]
      calc β.norm = α.norm⁻¹ * (α.norm * β.norm) := by
            rw [← mul_assoc, field_inv_mul_cancel hαn, one_mul]
        _ = α.norm⁻¹ * α.norm := by rw [hmul]
        _ = 1 := field_inv_mul_cancel hαn
    have hβmulconj : QuadExt.mul β β.conj = QuadExt.one := by
      rw [quadExt_mul_conj, hβnorm]
      rfl
    have hβne : β ≠ QuadExt.zero := by
      intro h0
      rw [h0] at hβnorm
      have h0n : (QuadExt.zero : QuadExt K d).norm = 0 := by
        simp [QuadExt.zero, QuadExt.norm]
      rw [h0n] at hβnorm
      exact field_one_ne_zero hβnorm.symm
    have hγconj : γ.conj = γ := by
      apply quadExt_ext <;> simp [γ, QuadExt.conj]
    have hconj_eq : α.conj = QuadExt.mul α (QuadExt.mul β β) := by
      have hstep : QuadExt.mul (QuadExt.mul α.conj β.conj) β = QuadExt.mul γ β := by
        rw [← quadExt_conj_mul, hαβ, hγconj]
      rw [quadExt_mul_assoc, quadExt_mul_comm β.conj β, hβmulconj, quadExt_mul_one,
        ← hαβ, quadExt_mul_assoc] at hstep
      exact hstep
    exact ⟨β, hβne, hconj_eq, hβmulconj⟩

/-! ### Section 4: Explicit Realization on $K(\sqrt{2})$ -/

private lemma nine_sub_eight {K : Type} [Field K] :
    (3 : K) * 3 - 2 * (2 * 2) = 1 := by
  have h2 : (2 : K) = 1 + 1 := one_add_one_eq_two.symm
  have h22 : (2 : K) * 2 = 2 + 2 := by
    calc (2 : K) * 2 = 2 * (1 + 1) := by rw [← h2]
      _ = 2 + 2 := by rw [mul_add, mul_one]
  have h222 : (2 : K) * (2 * 2) = 2 * 2 + 2 * 2 := by
    calc (2 : K) * (2 * 2) = (1 + 1) * (2 * 2) := by rw [← h2]
      _ = 2 * 2 + 2 * 2 := by rw [add_mul, one_mul]
  have h3 : (3 : K) = 2 + 1 := by rw [field_three_eq, one_add_one_eq_two]
  have h33 : (3 : K) * 3 = 1 + (2 * 2 + 2 * 2) := by
    rw [h3, add_mul, one_mul, mul_add, mul_one, ← add_assoc, add_assoc (2 * 2) 2 2,
      ← h22, add_comm (2 * 2 + 2 * 2) 1]
  rw [h33, h222, add_sub_cancel_right]

private lemma explicit_sqrt2_realization (K : Type) [Field K] :
    let α : QuadExt K 2 := ⟨2, 1⟩
    let β : QuadExt K 2 := ⟨-1, 1⟩
    let α' : QuadExt K 2 := ⟨3, 2⟩
    let β' : QuadExt K 2 := ⟨3, -2⟩
    α.norm = 2 * (1 * 1) ∧
    α.conj = QuadExt.mul α (QuadExt.mul β β) ∧
    QuadExt.mul β β.conj = QuadExt.negOne ∧
    α'.norm = 1 * 1 ∧
    α'.conj = QuadExt.mul α' (QuadExt.mul β' β') ∧
    QuadExt.mul β' β'.conj = QuadExt.one := by
  intro α β α' β'
  have h2 : (2 : K) = 1 + 1 := one_add_one_eq_two.symm
  have hα'norm : α'.norm = 1 := nine_sub_eight
  have hβ'conj : β' = α'.conj := rfl
  have hβ'mul : QuadExt.mul β' β'.conj = QuadExt.one := by
    have hconj_eq : β'.conj = α' := by
      apply quadExt_ext <;> simp [α', β', QuadExt.conj]
    rw [hconj_eq, quadExt_mul_comm, hβ'conj, quadExt_mul_conj, hα'norm]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, hβ'mul⟩
  · simp only [α, QuadExt.norm, mul_one]
    rw [h2, mul_add, mul_one, add_sub_cancel_right]
  · apply quadExt_ext
    · simp only [α, β, QuadExt.conj, QuadExt.mul, mul_one, one_mul, mul_neg, neg_neg]
      have h22 : (2 : K) * 2 = 2 + 2 := by
        calc (2 : K) * 2 = 2 * (1 + 1) := by rw [← h2]
          _ = 2 + 2 := by rw [mul_add, mul_one]
      rw [mul_add, mul_one, h22, mul_add, mul_neg, mul_one, ← add_assoc,
        add_assoc (2 : K) (2 + 2) (-2), add_assoc (2 : K) 2 (-2), add_neg_cancel, add_zero,
        add_assoc (2 : K) 2 (-2), add_neg_cancel, add_zero]
    · simp only [α, β, QuadExt.conj, QuadExt.mul, mul_one, one_mul, mul_neg, neg_neg]
      rw [mul_add, mul_neg, mul_one, add_comm (1 : K) 2, ← add_assoc,
        add_assoc (-2 : K) (-2) 2, neg_add_cancel, add_zero, h2, field_neg_add,
        add_assoc (-1 : K) (-1) 1, neg_add_cancel, add_zero]
  · apply quadExt_ext
    · simp only [β, QuadExt.conj, QuadExt.mul, QuadExt.negOne, mul_one, mul_neg, neg_neg]
      rw [h2, field_neg_add, ← add_assoc, add_neg_cancel, zero_add]
    · simp [β, QuadExt.conj, QuadExt.mul, QuadExt.negOne]
  · rw [mul_one]
    exact hα'norm
  · have hα'β' : QuadExt.mul α' β' = QuadExt.one := by
      rw [hβ'conj, quadExt_mul_conj, hα'norm]
      rfl
    rw [← quadExt_mul_assoc, hα'β', quadExt_mul_comm QuadExt.one, quadExt_mul_one]
    rfl

end OMA.P_mo_458318

open OMA.S_mo_458318 OMA.P_mo_458318

theorem OMA.solution : type_of% @OMA.S_mo_458318.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Kstar Estar _ _ D χ hχ
    exact char_criterion D χ hχ
  · intro Kstar Estar _ _ D d H α
    exact hilbert_bridge D d H α
  · intro K _ d h2 hd α hα
    exact ⟨kummer_c4_branch h2 hd hα, kummer_v4_branch h2 hd hα⟩
  · intro K _ _ _
    exact explicit_sqrt2_realization K
