import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3

/-!
# Proof of `ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R3.H1`

Constructs a `BH(2m, 4)` matrix for every odd prime power `q = p^k = 4m - 1` (`m > 1`)
via signed Paley compression along the fixed-point-free Möbius involution
`σ(x) = -x⁻¹` on `ℙ¹(𝔽_q) = Option (GaloisField p k)`.
-/

-- Step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R3.H1
-- Credit: @josephabickel

namespace ButsonR3H1

open ButsonHadamardMatrix

private lemma fourth_root_of_pm1_pair {u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    (((1 + Complex.I) / 2) * (u : ℂ) + ((1 - Complex.I) / 2) * (v : ℂ)) ^ 4 = 1 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [Int.cast_one, Int.cast_neg]
  · have h : ((1 + Complex.I) / 2) * (1 : ℂ) + ((1 - Complex.I) / 2) * (1 : ℂ) = 1 := by ring
    rw [h]; norm_num
  · have h : ((1 + Complex.I) / 2) * (1 : ℂ) + ((1 - Complex.I) / 2) * (-1 : ℂ) = Complex.I := by ring
    rw [h]; exact Complex.I_pow_four
  · have h : ((1 + Complex.I) / 2) * (-1 : ℂ) + ((1 - Complex.I) / 2) * (1 : ℂ) = -Complex.I := by ring
    rw [h]; rw [neg_pow]; norm_num [Complex.I_pow_four]
  · have h : ((1 + Complex.I) / 2) * (-1 : ℂ) + ((1 - Complex.I) / 2) * (-1 : ℂ) = -1 := by ring
    rw [h]; norm_num

private lemma qchar_pm1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {x : F} (hx : x ≠ 0) :
    quadraticChar F x = 1 ∨ quadraticChar F x = -1 := by
  have hsq : quadraticChar F x ^ 2 = 1 := quadraticChar_sq_one hx
  have hfac : (quadraticChar F x - 1) * (quadraticChar F x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private lemma qchar_inv {F : Type*} [Field F] [Fintype F] [DecidableEq F] {x : F} (hx : x ≠ 0) :
    quadraticChar F x⁻¹ = quadraticChar F x := by
  have h1 : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  rcases qchar_pm1 hx with h | h <;> rw [h] at h1 ⊢ <;> linarith

private lemma bh_of_field (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 1 < m) (hF : ringChar F ≠ 2) (hcard_4m : Fintype.card F + 1 = 4 * m) :
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M := by
  classical
  have hneg1 : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hF]
    have h4 : ((Fintype.card F : ℕ) : ZMod 4) = 3 := by
      have : Fintype.card F = 4 * (m - 1) + 3 := by omega
      rw [this]; push_cast
      have h40 : (4 : ZMod 4) = 0 := by decide
      rw [h40, zero_mul, zero_add]
    rw [h4]; decide
  have hqneg : ∀ x : F, quadraticChar F (-x) = -quadraticChar F x := fun x => by
    rw [show -x = (-1 : F) * x by ring, map_mul, hneg1]; ring
  -- Paley Type I Hadamard matrix H on Option F (size 4m)
  let H : Option F → Option F → ℤ := fun u v =>
    match u, v with
    | none, none => 1
    | none, some _ => 1
    | some _, none => -1
    | some x, some y => if x = y then 1 else quadraticChar F (x - y)
  have hH_pm : ∀ u v, H u v = 1 ∨ H u v = -1 := by
    intro u v
    cases u with
    | none => cases v <;> simp [H]
    | some x => cases v with
      | none => simp [H]
      | some y =>
        dsimp only [H]
        split_ifs with hxy
        · exact Or.inl rfl
        · exact qchar_pm1 (sub_ne_zero.mpr hxy)
  have hH_some_eq : ∀ x y : F, H (some x) (some y) = (if x = y then 1 else 0) + quadraticChar F (x - y) := by
    intro x y; dsimp only [H]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have hH_orth : ∀ u v : Option F, (∑ w : Option F, H u w * H v w) = if u = v then 4 * (m : ℤ) else 0 := by
    intro u v
    rw [Fintype.sum_option]
    cases u with
    | none => cases v with
      | none =>
        simp only [H, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, if_true]
        have : (Fintype.card F : ℤ) + 1 = 4 * (m : ℤ) := by exact_mod_cast hcard_4m
        linarith
      | some y =>
        simp only [H, one_mul, reduceCtorEq, if_false]
        have hsum : ∑ w : F, (if y = w then (1 : ℤ) else quadraticChar F (y - w)) = 1 := by
          have hterm : ∀ w : F, (if y = w then (1 : ℤ) else quadraticChar F (y - w)) =
              (if w = y then 1 else 0) + quadraticChar F (y - w) := fun w => by
            by_cases h : w = y
            · subst h; simp
            · simp [h, Ne.symm h]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          have h0 : ∑ w : F, quadraticChar F (y - w) = 0 := by
            rw [Fintype.sum_equiv (Equiv.subLeft y) (fun w => quadraticChar F (y - w))
              (fun w => quadraticChar F w) (fun _ => rfl), quadraticChar_sum_zero hF]
          rw [h0, add_zero]
        rw [hsum]; ring
    | some x => cases v with
      | none =>
        simp only [H, mul_one, reduceCtorEq, if_false]
        have hsum : ∑ w : F, (if x = w then (1 : ℤ) else quadraticChar F (x - w)) = 1 := by
          have hterm : ∀ w : F, (if x = w then (1 : ℤ) else quadraticChar F (x - w)) =
              (if w = x then 1 else 0) + quadraticChar F (x - w) := fun w => by
            by_cases h : w = x
            · subst h; simp
            · simp [h, Ne.symm h]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          have h0 : ∑ w : F, quadraticChar F (x - w) = 0 := by
            rw [Fintype.sum_equiv (Equiv.subLeft x) (fun w => quadraticChar F (x - w))
              (fun w => quadraticChar F w) (fun _ => rfl), quadraticChar_sum_zero hF]
          rw [h0, add_zero]
        rw [hsum]; ring
      | some y =>
        simp only [Option.some.injEq]
        have h0 : H (some x) none * H (some y) none = 1 := by simp [H]
        rw [h0]
        have hterm : ∀ w : F, H (some x) (some w) * H (some y) (some w) =
            (if x = w ∧ y = w then (1 : ℤ) else 0) +
            (if x = w then quadraticChar F (y - x) else 0) +
            (if y = w then quadraticChar F (x - y) else 0) +
            quadraticChar F (x - w) * quadraticChar F (y - w) := by
          intro w
          rw [hH_some_eq x w, hH_some_eq y w]
          by_cases hxw : x = w <;> by_cases hyw : y = w <;> simp [hxw, hyw]
        simp_rw [hterm, Finset.sum_add_distrib]
        have h1 : (∑ w : F, if x = w ∧ y = w then (1 : ℤ) else 0) = if x = y then 1 else 0 := by
          by_cases hxy : x = y
          · subst hxy
            simp [Finset.sum_ite_eq]
          · rw [if_neg hxy]
            apply Finset.sum_eq_zero
            intro w _; rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hxy rfl
        have h2 : (∑ w : F, if x = w then quadraticChar F (y - x) else 0) = quadraticChar F (y - x) := by
          simp [Finset.sum_ite_eq]
        have h3 : (∑ w : F, if y = w then quadraticChar F (x - y) else 0) = quadraticChar F (x - y) := by
          simp [Finset.sum_ite_eq]
        have h4 := ButsonTwoPaleyDirect.correlation hF x y
        have hcancel : quadraticChar F (y - x) + quadraticChar F (x - y) = 0 := by
          rw [show y - x = -(x - y) by ring, hqneg]; ring
        rw [h1, h2, h3, h4]
        have hc4 : (Fintype.card F : ℤ) + 1 = 4 * (m : ℤ) := by exact_mod_cast hcard_4m
        split_ifs <;> linarith
  -- Signed fixed-point-free Möbius involution (σ, s) on Option F
  let σ : Option F → Option F := fun u =>
    match u with
    | none => some 0
    | some x => if x = 0 then none else some (-x⁻¹)
  let s : Option F → ℤ := fun u =>
    match u with
    | none => 1
    | some x => if x = 0 then -1 else quadraticChar F x
  have hσ_inv : ∀ u, σ (σ u) = u := by
    intro u; cases u with
    | none => simp [σ]
    | some x =>
      by_cases hx : x = 0
      · subst hx; simp [σ]
      · have hne : (-x⁻¹ : F) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hx)
        simp only [σ, if_neg hx, if_neg hne, inv_neg, neg_neg, inv_inv]
  have hσ_ne : ∀ u, σ u ≠ u := by
    intro u; cases u with
    | none => simp [σ]
    | some x =>
      by_cases hx : x = 0
      · subst hx; simp [σ]
      · simp only [σ, if_neg hx, ne_eq, Option.some.injEq]
        intro h
        have hsq : x ^ 2 = -1 := by
          have := congrArg (· * x) h
          rw [neg_mul, inv_mul_cancel₀ hx] at this
          linear_combination -this
        have h1 : quadraticChar F (x ^ 2) = 1 := by
          rw [sq, map_mul, ← sq]; exact quadraticChar_sq_one hx
        rw [hsq, hneg1] at h1
        norm_num at h1
  have hs_pm : ∀ u, s u = 1 ∨ s u = -1 := by
    intro u; cases u with
    | none => exact Or.inl rfl
    | some x =>
      dsimp only [s]
      split_ifs with hx
      · exact Or.inr rfl
      · exact qchar_pm1 hx
  have hs_sq : ∀ u, s u * s u = 1 := fun u => by
    rcases hs_pm u with h | h <;> rw [h] <;> norm_num
  have hs_σ : ∀ u, s (σ u) = -s u := by
    intro u; cases u with
    | none => simp [σ, s]
    | some x =>
      by_cases hx : x = 0
      · subst hx; simp [σ, s]
      · have hne : (-x⁻¹ : F) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hx)
        simp only [σ, s, if_neg hx, if_neg hne, hqneg, qchar_inv hx]
  -- Key commutation identity: s u * H (σ u) v = -s v * H u (σ v)
  have hPH : ∀ u v : Option F, s u * H (σ u) v = -s v * H u (σ v) := by
    intro u v
    cases u with
    | none => cases v with
      | none => simp [σ, s, H]
      | some y =>
        by_cases hy : y = 0
        · subst hy; simp [σ, s, H]
        · simp only [σ, s, H, if_neg hy, one_mul, mul_one, if_neg (Ne.symm hy),
            zero_sub, hqneg]
    | some x =>
      by_cases hx : x = 0
      · subst hx
        cases v with
        | none => simp [σ, s, H]
        | some y =>
          by_cases hy : y = 0
          · subst hy; simp [σ, s, H]
          · simp only [σ, s, H, if_true, if_neg hy, zero_sub,
              if_neg (neg_ne_zero.mpr (inv_ne_zero hy)).symm, neg_neg, qchar_inv hy]
            have hqy : quadraticChar F y * quadraticChar F y = 1 := by
              have := hs_sq (some y); simpa [s, hy] using this
            linarith
      · cases v with
        | none =>
          simp only [σ, s, H, if_neg hx, sub_zero]
          ring
        | some y =>
          by_cases hy : y = 0
          · subst hy
            simp only [σ, s, H, if_neg hx, if_true, if_neg (neg_ne_zero.mpr (inv_ne_zero hx)),
              sub_zero, hqneg, qchar_inv hx]
            have hqx : quadraticChar F x * quadraticChar F x = 1 := by
              have := hs_sq (some x); simpa [s, hx] using this
            linarith
          · have hnx : (-x⁻¹ : F) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hx)
            have hny : (-y⁻¹ : F) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hy)
            simp only [σ, s, H, if_neg hx, if_neg hy]
            by_cases hxy : -x⁻¹ = y
            · have hyx : x = -y⁻¹ := by
                rw [← hxy, inv_neg, neg_neg, inv_inv]
              rw [if_pos hxy, if_pos hyx, ← hxy, hqneg, qchar_inv hx]
              ring
            · have hyx : x ≠ -y⁻¹ := fun h => hxy (by rw [h, inv_neg, neg_neg, inv_inv])
              rw [if_neg hxy, if_neg hyx]
              have halg : -x⁻¹ - y = (-1 : F) * (x - (-y⁻¹)) * y * x⁻¹ := by
                rw [sub_neg_eq_add]
                calc -x⁻¹ - y = -x⁻¹ - y * (x * x⁻¹) := by rw [mul_inv_cancel₀ hx, mul_one]
                  _ = (-1) * (x * y + 1) * x⁻¹ := by ring
                  _ = (-1) * (x * y + y⁻¹ * y) * x⁻¹ := by rw [inv_mul_cancel₀ hy]
                  _ = (-1) * (x + y⁻¹) * y * x⁻¹ := by ring
              rw [halg, map_mul, map_mul, map_mul, hneg1, qchar_inv hx]
              have hqx : quadraticChar F x * quadraticChar F x = 1 := by
                have := hs_sq (some x); simpa [s, hx] using this
              calc quadraticChar F x * (-1 * quadraticChar F (x - -y⁻¹) * quadraticChar F y * quadraticChar F x)
                  = -quadraticChar F y * quadraticChar F (x - -y⁻¹) * (quadraticChar F x * quadraticChar F x) := by ring
                _ = -quadraticChar F y * quadraticChar F (x - -y⁻¹) := by rw [hqx, mul_one]
  -- Quotient Option F by the 2-element involution σ to get a set Q of cardinality 2m
  let setoid : Setoid (Option F) :=
    { r := fun u v => u = v ∨ u = σ v
      iseqv :=
        { refl := fun u => Or.inl rfl
          symm := fun {u v} h => by
            rcases h with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (hσ_inv v).symm
          trans := fun {u v w} h1 h2 => by
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (hσ_inv w) } }
  let Q := Quotient setoid
  let rep : Q → Option F := Quotient.out
  have hrep_eq : ∀ q : Q, Quotient.mk setoid (rep q) = q := Quotient.out_eq
  have hrep_σ : ∀ q : Q, Quotient.mk setoid (σ (rep q)) = q := fun q =>
    (Quotient.sound (Or.inr rfl)).trans (hrep_eq q)
  have hrep_inj : Function.Injective rep := fun q1 q2 h => by
    rw [← hrep_eq q1, ← hrep_eq q2, h]
  have hrep_ne_σ : ∀ q1 q2 : Q, rep q1 ≠ σ (rep q2) := fun q1 q2 h => by
    have hq : q1 = q2 := by rw [← hrep_eq q1, h, hrep_σ q2]
    subst hq
    exact hσ_ne (rep q1) h.symm
  let eQ : Q × Bool ≃ Option F :=
    Equiv.ofBijective (fun p => if p.2 then σ (rep p.1) else rep p.1)
      ⟨fun ⟨q1, b1⟩ ⟨q2, b2⟩ h => by
        cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · exact Prod.ext (hrep_inj h) rfl
        · exact (hrep_ne_σ q1 q2 h).elim
        · exact (hrep_ne_σ q2 q1 h.symm).elim
        · have h' := congrArg σ h
          rw [hσ_inv, hσ_inv] at h'
          exact Prod.ext (hrep_inj h') rfl,
       fun u => by
        let q : Q := Quotient.mk setoid u
        have hrel : setoid.r u (rep q) := Quotient.exact (hrep_eq q).symm
        rcases hrel with h | h
        · exact ⟨⟨q, false⟩, h.symm⟩
        · exact ⟨⟨q, true⟩, h.symm⟩⟩
  have heQ_false : ∀ q : Q, eQ (q, false) = rep q := fun _ => rfl
  have heQ_true : ∀ q : Q, eQ (q, true) = σ (rep q) := fun _ => rfl
  have hcard_Q : Fintype.card Q = 2 * m := by
    have h1 := Fintype.card_congr eQ
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_option] at h1
    omega
  -- Define compressed matrices A, B and complex Butson matrix M on Q
  let A : Matrix Q Q ℤ := Matrix.of fun i j => H (rep i) (rep j)
  let B : Matrix Q Q ℤ := Matrix.of fun i j => s (rep j) * H (rep i) (σ (rep j))
  have hA_pm : ∀ i j, A i j = 1 ∨ A i j = -1 := fun i j => hH_pm (rep i) (rep j)
  have hB_pm : ∀ i j, B i j = 1 ∨ B i j = -1 := fun i j => by
    rcases hs_pm (rep j) with h1 | h1 <;> rcases hH_pm (rep i) (σ (rep j)) with h2 | h2 <;>
      simp [B, h1, h2]
  have hAB_diag : ∀ i l : Q,
      (∑ j : Q, (A i j * A l j + B i j * B l j)) = if i = l then 4 * (m : ℤ) else 0 := by
    intro i l
    have hterm : ∀ j : Q, A i j * A l j + B i j * B l j =
        H (rep i) (rep j) * H (rep l) (rep j) +
        H (rep i) (σ (rep j)) * H (rep l) (σ (rep j)) := fun j => by
      dsimp only [A, B, Matrix.of_apply]
      have hs2 := hs_sq (rep j)
      calc H (rep i) (rep j) * H (rep l) (rep j) +
            s (rep j) * H (rep i) (σ (rep j)) * (s (rep j) * H (rep l) (σ (rep j)))
          = H (rep i) (rep j) * H (rep l) (rep j) +
            (s (rep j) * s (rep j)) * (H (rep i) (σ (rep j)) * H (rep l) (σ (rep j))) := by ring
        _ = H (rep i) (rep j) * H (rep l) (rep j) +
            H (rep i) (σ (rep j)) * H (rep l) (σ (rep j)) := by rw [hs2, one_mul]
    simp_rw [hterm]
    have hsum_eq : ∑ j : Q, (H (rep i) (rep j) * H (rep l) (rep j) +
          H (rep i) (σ (rep j)) * H (rep l) (σ (rep j))) =
        ∑ w : Option F, H (rep i) w * H (rep l) w := by
      rw [← Fintype.sum_equiv eQ (fun p => H (rep i) (eQ p) * H (rep l) (eQ p))
        (fun w => H (rep i) w * H (rep l) w) (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool, heQ_true, heQ_false, add_comm]
    rw [hsum_eq, hH_orth]
    by_cases hil : i = l
    · subst hil; simp
    · have hne : rep i ≠ rep l := fun h => hil (hrep_inj h)
      simp [hil, hne]
  have hAB_comm : ∀ i l : Q, (∑ j : Q, (A i j * B l j - B i j * A l j)) = 0 := by
    intro i l
    have hterm : ∀ j : Q, A i j * B l j - B i j * A l j =
        -s (rep l) * (H (rep i) (rep j) * H (σ (rep l)) (rep j) +
          H (rep i) (σ (rep j)) * H (σ (rep l)) (σ (rep j))) := fun j => by
      dsimp only [A, B, Matrix.of_apply]
      have h1 := hPH (rep l) (rep j)
      have h2 := hPH (rep l) (σ (rep j))
      rw [hσ_inv, hs_σ] at h2
      -- h1 : s (rep l) * H (σ (rep l)) (rep j) = -s (rep j) * H (rep l) (σ (rep j))
      -- h2 : s (rep l) * H (σ (rep l)) (σ (rep j)) = -(-s (rep j)) * H (rep l) (rep j) = s (rep j) * H (rep l) (rep j)
      linarith [congrArg (H (rep i) (rep j) * ·) h1, congrArg (H (rep i) (σ (rep j)) * ·) h2]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_eq : ∑ j : Q, (H (rep i) (rep j) * H (σ (rep l)) (rep j) +
          H (rep i) (σ (rep j)) * H (σ (rep l)) (σ (rep j))) =
        ∑ w : Option F, H (rep i) w * H (σ (rep l)) w := by
      rw [← Fintype.sum_equiv eQ (fun p => H (rep i) (eQ p) * H (σ (rep l)) (eQ p))
        (fun w => H (rep i) w * H (σ (rep l)) w) (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool, heQ_true, heQ_false, add_comm]
    rw [hsum_eq, hH_orth, if_neg (hrep_ne_σ i l), mul_zero]
  -- Complex Butson matrix M = ((1+I)/2) A + ((1-I)/2) B on Q
  let α : ℂ := (1 + Complex.I) / 2
  let β : ℂ := (1 - Complex.I) / 2
  have hαs : star α = β := by
    simp only [α, β, Complex.star_def, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]; ring
  have hβs : star β = α := by
    simp only [α, β, Complex.star_def, map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]; ring
  have hαβ : α * β = (1 : ℂ) / 2 := by simp only [α, β]; ring_nf; rw [Complex.I_sq]; ring
  have hα2 : α * α = Complex.I / 2 := by simp only [α]; ring_nf; rw [Complex.I_sq]; ring
  have hβ2 : β * β = -Complex.I / 2 := by simp only [β]; ring_nf; rw [Complex.I_sq]; ring
  let M : Matrix Q Q ℂ := Matrix.of fun i j => α * (A i j : ℂ) + β * (B i j : ℂ)
  have hM4 : ∀ i j, M i j ^ 4 = 1 := fun i j => fourth_root_of_pm1_pair (hA_pm i j) (hB_pm i j)
  have hM_gram : M * M.conjTranspose = ((2 * m : ℕ) : ℂ) • 1 := by
    ext i l
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hterm : ∀ j : Q, M i j * star (M l j) =
        (1 / 2 : ℂ) * ((A i j : ℂ) * A l j + (B i j : ℂ) * B l j) +
        (Complex.I / 2) * ((A i j : ℂ) * B l j - (B i j : ℂ) * A l j) := fun j => by
      simp only [M, Matrix.of_apply, star_add, star_mul, hαs, hβs, star_intCast]
      calc _ = (α * β) * ((A i j : ℂ) * A l j + B i j * B l j) +
            (α * α) * (A i j * B l j) + (β * β) * (B i j * A l j) := by ring
        _ = (1 / 2 : ℂ) * (A i j * A l j + B i j * B l j) +
            (Complex.I / 2) * (A i j * B l j - B i j * A l j) := by rw [hαβ, hα2, hβ2]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ j : Q, ((A i j : ℂ) * A l j + (B i j : ℂ) * B l j)) =
        if i = l then 4 * (m : ℂ) else 0 := by
      have h := congrArg (Int.cast (R := ℂ)) (hAB_diag i l)
      by_cases hil : i = l <;>
        simpa only [hil, ite_true, ite_false, Int.cast_sum, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_natCast, Int.cast_zero] using h
    have h2 : (∑ j : Q, ((A i j : ℂ) * B l j - (B i j : ℂ) * A l j)) = 0 := by
      have h := congrArg (Int.cast (R := ℂ)) (hAB_comm i l)
      simpa only [Int.cast_sum, Int.cast_sub, Int.cast_mul, Int.cast_zero] using h
    rw [h1, h2, mul_zero, add_zero]
    split_ifs <;> push_cast <;> ring
  let e : Fin (2 * m) ≃ Q := Fintype.equivOfCardEq (by simp [hcard_Q])
  refine ⟨M.submatrix e e, by decide, fun i j => hM4 (e i) (e j), ?_⟩
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hM_gram]
  change ((2 * m : ℕ) : ℂ) • ((1 : Matrix Q Q ℂ).submatrix e e) = _
  rw [Matrix.submatrix_one_equiv]

end ButsonR3H1

open ButsonR3H1 in
theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3.H1 := by
  classical
  intro m p k hm hp hp2 hk hpk
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hF : ringChar (GaloisField p k) ≠ 2 := by rw [ringChar.eq _ p]; exact hp2
  have hcard : Fintype.card (GaloisField p k) = p ^ k :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  exact bh_of_field (GaloisField p k) m hm hF (by omega)
