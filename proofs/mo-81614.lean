import OMAStatements.S_mo_81614

open OMA.S_mo_81614

namespace OMA.P_mo_81614

/-! ## Field laws for `ℚ(ω) = ℚ × ℚ` and characters `char3` -/

private lemma cAdd_zero (x : ℚ × ℚ) : cAdd x cZero = x := by
  apply Prod.ext <;> simp [cAdd, cZero]

private lemma cZero_add (x : ℚ × ℚ) : cAdd cZero x = x := by
  apply Prod.ext <;> simp [cAdd, cZero]

private lemma cSub_eq_zero_iff (x y : ℚ × ℚ) : cSub x y = cZero ↔ x = y := by
  constructor
  · intro h
    have h1 : x.1 - y.1 = 0 := congrArg Prod.fst h
    have h2 : x.2 - y.2 = 0 := congrArg Prod.snd h
    apply Prod.ext
    · exact sub_eq_zero.mp h1
    · exact sub_eq_zero.mp h2
  · rintro rfl
    apply Prod.ext <;> simp [cSub, cZero]

private lemma cMul_comm (x y : ℚ × ℚ) : cMul x y = cMul y x := by
  apply Prod.ext <;> simp [cMul] <;> ring

private lemma cMul_assoc (x y z : ℚ × ℚ) : cMul (cMul x y) z = cMul x (cMul y z) := by
  apply Prod.ext <;> simp [cMul] <;> ring

private lemma cOne_mul (x : ℚ × ℚ) : cMul cOne x = x := by
  apply Prod.ext <;> simp [cMul, cOne]

private lemma cMul_one (x : ℚ × ℚ) : cMul x cOne = x := by
  apply Prod.ext <;> simp [cMul, cOne]

private lemma cMul_zero (x : ℚ × ℚ) : cMul x cZero = cZero := by
  apply Prod.ext <;> simp [cMul, cZero]

private lemma cZero_mul (x : ℚ × ℚ) : cMul cZero x = cZero := by
  apply Prod.ext <;> simp [cMul, cZero]

private lemma cMul_add (x y z : ℚ × ℚ) : cMul x (cAdd y z) = cAdd (cMul x y) (cMul x z) := by
  apply Prod.ext <;> simp [cMul, cAdd] <;> ring

private lemma cNorm_ne_zero {x : ℚ × ℚ} (hx : x ≠ cZero) : cNorm x ≠ 0 := by
  intro h0
  apply hx
  unfold cNorm at h0
  have hsq : (2 * x.1 - x.2) ^ 2 + 3 * x.2 ^ 2 = 0 := by
    calc
      (2 * x.1 - x.2) ^ 2 + 3 * x.2 ^ 2 = 4 * (x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2) := by ring
      _ = 4 * 0 := by rw [h0]
      _ = 0 := by ring
  have h1 : (0 : ℚ) ≤ (2 * x.1 - x.2) ^ 2 := sq_nonneg _
  have hb0 : x.2 ^ 2 = 0 := by
    by_contra hne
    have hpos : (0 : ℚ) < x.2 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have h3pos : (0 : ℚ) < 3 * x.2 ^ 2 := Rat.mul_pos (by norm_num) hpos
    have hsumpos : (0 : ℚ) < (2 * x.1 - x.2) ^ 2 + 3 * x.2 ^ 2 :=
      add_pos_of_nonneg_of_pos h1 h3pos
    rw [hsq] at hsumpos
    exact lt_irrefl 0 hsumpos
  have hx2 : x.2 = 0 := by
    have : x.2 * x.2 = 0 := by simpa [sq] using hb0
    rcases mul_eq_zero.mp this with h | h <;> exact h
  rw [hx2] at h0
  have ha0 : x.1 ^ 2 = 0 := by
    calc
      x.1 ^ 2 = x.1 ^ 2 - x.1 * 0 + 0 ^ 2 := by ring
      _ = 0 := h0
  have hx1 : x.1 = 0 := by
    have : x.1 * x.1 = 0 := by simpa [sq] using ha0
    rcases mul_eq_zero.mp this with h | h <;> exact h
  exact Prod.ext hx1 hx2

private lemma cMul_inv {x : ℚ × ℚ} (hx : x ≠ cZero) : cMul x (cInv x) = cOne := by
  have hn : cNorm x ≠ 0 := cNorm_ne_zero hx
  apply Prod.ext
  · simp only [cMul, cInv, cOne]
    have h : x.1 * ((x.1 - x.2) / cNorm x) - x.2 * (-x.2 / cNorm x) =
        (x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2) / cNorm x := by ring
    rw [h]
    exact div_self hn
  · simp only [cMul, cInv, cOne]
    ring

private lemma cInv_mul {x : ℚ × ℚ} (hx : x ≠ cZero) : cMul (cInv x) x = cOne := by
  rw [cMul_comm]
  exact cMul_inv hx

private lemma cMul_eq_zero_iff (x y : ℚ × ℚ) :
    cMul x y = cZero ↔ x = cZero ∨ y = cZero := by
  constructor
  · intro h
    by_cases hx : x = cZero
    · exact Or.inl hx
    · right
      have := congrArg (cMul (cInv x)) h
      rw [← cMul_assoc, cInv_mul hx, cOne_mul, cMul_zero] at this
      exact this
  · rintro (rfl | rfl)
    · exact cZero_mul y
    · exact cMul_zero x

private lemma cMul_left_cancel {a x y : ℚ × ℚ} (ha : a ≠ cZero) (h : cMul a x = cMul a y) :
    x = y := by
  have := congrArg (cMul (cInv a)) h
  rw [← cMul_assoc, ← cMul_assoc, cInv_mul ha, cOne_mul, cOne_mul] at this
  exact this

private lemma cEq_zero_of_mul_eq_self {a y : ℚ × ℚ} (ha : cSub a cOne ≠ cZero)
    (h : cMul a y = y) : y = cZero := by
  have hsub : cMul (cSub a cOne) y = cZero := by
    have h1 : cMul (cSub a cOne) y = cSub (cMul a y) y := by
      apply Prod.ext <;> simp [cMul, cSub, cOne] <;> ring
    rw [h1, h, cSub_eq_zero_iff]
  rcases (cMul_eq_zero_iff _ _).mp hsub with h0 | h0
  · exact absurd h0 ha
  · exact h0

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private lemma fin3_zero_add (x : Fin 3) : 0 + x = x := by
  revert x; refine fin3_cases rfl rfl rfl

private lemma fin3_add_left_comm (a b c : Fin 3) : a + b + c = b + (a + c) := by
  revert a b c
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> rfl

private lemma fin3_add_zero (x : Fin 3) : x + 0 = x := by
  revert x; refine fin3_cases rfl rfl rfl

private lemma fin3_neg0 : -(0 : Fin 3) = 0 := rfl
private lemma fin3_neg1 : -(1 : Fin 3) = 2 := rfl
private lemma fin3_neg2 : -(2 : Fin 3) = 1 := rfl

private lemma fin3_add_assoc (a b c : Fin 3) : a + b + c = a + (b + c) := by
  revert a b c
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> rfl

private lemma fin3_add_neg (a : Fin 3) : a + (-a) = 0 := by
  revert a; refine fin3_cases rfl rfl rfl

private lemma fin3_neg_add (a : Fin 3) : (-a) + a = 0 := by
  revert a; refine fin3_cases rfl rfl rfl

private lemma proj3_eval (z a b c d e : ℚ × ℚ) :
    cAdd (cAdd z (cMul a (cMul b z))) (cMul c (cMul d (cMul e z))) =
    cMul (cAdd (cAdd cOne (cMul a b)) (cMul c (cMul d e))) z := by
  apply Prod.ext <;> simp [cAdd, cMul, cOne] <;> ring

private lemma proj3_scalar (x₀ x : Fin 3) :
    cAdd (cAdd cOne (cMul (char3 (-1) x₀) (char3 1 x)))
      (cMul (char3 (-2) x₀) (cMul (char3 1 x) (char3 1 x))) =
    if x = x₀ then (3, 0) else cZero := by
  revert x₀ x
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    (apply Prod.ext <;> simp [fin3_neg1, fin3_neg2, char3, cAdd, cMul, cOne, cOmega, cZero] <;> norm_num)

private lemma char3_zero_left (x : Fin 3) : char3 0 x = cOne := by
  revert x; refine fin3_cases rfl rfl rfl

private lemma char3_zero_right (l : Fin 3) : char3 l 0 = cOne := by
  revert l; refine fin3_cases rfl rfl rfl

private lemma char3_add_left (l₁ l₂ x : Fin 3) :
    char3 (l₁ + l₂) x = cMul (char3 l₁ x) (char3 l₂ x) := by
  revert l₁ l₂ x
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    (apply Prod.ext <;> simp [char3, cMul, cOne, cOmega])

private lemma char3_add_right (l x₁ x₂ : Fin 3) :
    char3 l (x₁ + x₂) = cMul (char3 l x₁) (char3 l x₂) := by
  revert l x₁ x₂
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    (apply Prod.ext <;> simp [char3, cMul, cOne, cOmega])

private lemma char3_neg_left (l x : Fin 3) :
    cMul (char3 l x) (char3 (-l) x) = cOne := by
  revert l x
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    (apply Prod.ext <;> simp [fin3_neg0, fin3_neg1, fin3_neg2, char3, cMul, cOne, cOmega])

/-! ## Part 1: Exact Heisenberg group `H_3` axioms, Weyl commutator, and center -/

private lemma part1_heisenberg_group :
    (∀ g₁ g₂ g₃, h3Mul (h3Mul g₁ g₂) g₃ = h3Mul g₁ (h3Mul g₂ g₃)) ∧
    (∀ g, h3Mul h3One g = g ∧ h3Mul g h3One = g) ∧
    (∀ g, g.1 ≠ cZero → h3Mul g (h3Inv g) = h3One ∧ h3Mul (h3Inv g) g = h3One) ∧
    (h3Mul h3Sigma (h3Mul h3Sigma h3Sigma) = h3One ∧
      h3Mul h3Tau (h3Mul h3Tau h3Tau) = h3One ∧
      h3Mul (h3Mul h3Sigma h3Tau) (h3Mul (h3Inv h3Sigma) (h3Inv h3Tau)) = (cOmega, 0, 0)) ∧
    (∀ g, g.1 ≠ cZero → ((∀ h, h.1 ≠ cZero → h3Mul g h = h3Mul h g) ↔ g.2.1 = 0 ∧ g.2.2 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨k₁, t₁, l₁⟩ ⟨k₂, t₂, l₂⟩ ⟨k₃, t₃, l₃⟩
    simp only [h3Mul, Prod.mk.injEq]
    refine ⟨?_, fin3_add_assoc t₁ t₂ t₃, fin3_add_assoc l₁ l₂ l₃⟩
    rw [char3_add_right, char3_add_left]
    apply Prod.ext <;> simp [cMul] <;> ring
  · intro ⟨k, t, l⟩
    constructor
    · simp only [h3Mul, h3One, cOne_mul, char3_zero_right, cMul_one, fin3_zero_add]
    · simp only [h3Mul, h3One, cMul_one, char3_zero_left, fin3_add_zero]
  · intro ⟨k, t, l⟩ hk
    constructor
    · simp only [h3Mul, h3Inv, h3One, Prod.mk.injEq]
      refine ⟨?_, fin3_add_neg t, fin3_add_neg l⟩
      rw [← cMul_assoc, cMul_inv hk, cOne_mul, char3_neg_left]
    · simp only [h3Mul, h3Inv, h3One, Prod.mk.injEq]
      refine ⟨?_, fin3_neg_add t, fin3_neg_add l⟩
      have hneg : char3 l (-t) = char3 (-l) t := by
        clear hk; revert l t
        refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
          (apply Prod.ext <;> simp [fin3_neg0, fin3_neg1, fin3_neg2, char3, cOne, cOmega])
      rw [hneg]
      calc
        cMul (cMul (cMul (cInv k) (char3 l t)) k) (char3 (-l) t)
          = cMul (cMul (cInv k) k) (cMul (char3 l t) (char3 (-l) t)) := by
            apply Prod.ext <;> simp [cMul] <;> ring
        _ = cMul cOne cOne := by rw [cInv_mul hk, char3_neg_left]
        _ = cOne := cOne_mul cOne
  · refine ⟨?_, ?_, ?_⟩
    · simp only [h3Mul, h3Sigma, h3One, Prod.mk.injEq]
      refine ⟨by apply Prod.ext <;> simp [cMul, cOne, char3], rfl, rfl⟩
    · simp only [h3Mul, h3Tau, h3One, Prod.mk.injEq]
      refine ⟨by apply Prod.ext <;> simp [cMul, cOne, char3], rfl, rfl⟩
    · have hinvS : h3Inv h3Sigma = (cOne, 2, 0) := by
        simp only [h3Inv, h3Sigma, Prod.mk.injEq]
        refine ⟨by apply Prod.ext <;> simp [cInv, cNorm, cMul, cOne, char3], rfl, rfl⟩
      have hinvT : h3Inv h3Tau = (cOne, 0, 2) := by
        simp only [h3Inv, h3Tau, Prod.mk.injEq]
        refine ⟨by apply Prod.ext <;> simp [cInv, cNorm, cMul, cOne, char3], rfl, rfl⟩
      rw [hinvS, hinvT]
      simp only [h3Mul, h3Sigma, h3Tau, Prod.mk.injEq]
      refine ⟨by apply Prod.ext <;> simp [cMul, cOne, cOmega, char3], rfl, rfl⟩
  · intro ⟨k, t, l⟩ hk
    have h1ne : cOne ≠ cZero := by
      intro h; have := congrArg Prod.fst h; simp [cOne, cZero] at this
    constructor
    · intro hcomm
      have htau := congrArg Prod.fst (hcomm h3Tau h1ne)
      have hsig := congrArg Prod.fst (hcomm h3Sigma h1ne)
      simp only [h3Mul, h3Tau, h3Sigma, cMul_one, cOne_mul, char3_zero_right, char3_zero_left] at htau hsig
      have hct : char3 1 t = cOne := cMul_left_cancel hk (by rw [cMul_one]; exact htau)
      have hcl : char3 l 1 = cOne := cMul_left_cancel hk (by rw [cMul_one]; exact hsig.symm)
      constructor
      · match t, hct with
        | ⟨0, _⟩, _ => rfl
        | ⟨1, _⟩, h => exfalso; have := congrArg Prod.fst h; simp [char3, cOmega, cOne] at this
        | ⟨2, _⟩, h => have := congrArg Prod.fst h; simp [char3, cOne] at this; have hnum := congrArg Rat.num this; simp at hnum
      · match l, hcl with
        | ⟨0, _⟩, _ => rfl
        | ⟨1, _⟩, h => exfalso; have := congrArg Prod.fst h; simp [char3, cOmega, cOne] at this
        | ⟨2, _⟩, h => have := congrArg Prod.fst h; simp [char3, cOne] at this; have hnum := congrArg Rat.num this; simp at hnum
    · rintro ⟨ht, hl⟩ ⟨k', t', l'⟩ _
      subst ht; subst hl
      simp only [h3Mul, char3_zero_right, char3_zero_left, cMul_comm, fin3_zero_add, fin3_add_zero]

/-! ## Part 2: Canonical Schrödinger representation and action on `X, Y, Z` -/

private lemma part2_schrodinger_rep :
    (∀ g₁ g₂ f, schrodAct (h3Mul g₁ g₂) f = schrodAct g₁ (schrodAct g₂ f)) ∧
    (∀ f, schrodAct h3One f = f) ∧
    (∀ g c f₁ f₂, schrodAct g (vAdd (vSmul c f₁) f₂) =
      vAdd (vSmul c (schrodAct g f₁)) (schrodAct g f₂)) ∧
    (schrodAct h3Sigma (delta3 0) = delta3 2 ∧
      schrodAct h3Sigma (delta3 1) = delta3 0 ∧
      schrodAct h3Sigma (delta3 2) = delta3 1) ∧
    (schrodAct h3Tau (delta3 0) = delta3 0 ∧
      schrodAct h3Tau (delta3 1) = vSmul cOmega (delta3 1) ∧
      schrodAct h3Tau (delta3 2) = vSmul (cMul cOmega cOmega) (delta3 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨k₁, t₁, l₁⟩ ⟨k₂, t₂, l₂⟩ f
    funext x
    simp only [schrodAct, h3Mul]
    rw [char3_add_left, char3_add_right, fin3_add_left_comm]
    apply Prod.ext <;> simp [cMul] <;> ring
  · intro f
    funext x
    simp only [schrodAct, h3One, char3_zero_left, cOne_mul, fin3_zero_add]
  · intro g c f₁ f₂
    funext x
    simp only [schrodAct, vAdd, vSmul]
    rw [cMul_add]
    congr 1
    rw [← cMul_assoc, cMul_comm _ c, cMul_assoc]
  · refine ⟨?_, ?_, ?_⟩ <;>
      (funext x; revert x; refine fin3_cases ?_ ?_ ?_ <;>
        (apply Prod.ext <;> simp [schrodAct, h3Sigma, delta3, char3, cMul, cOne, cZero]))
  · refine ⟨?_, ?_, ?_⟩ <;>
      (funext x; revert x; refine fin3_cases ?_ ?_ ?_ <;>
        (apply Prod.ext <;> simp [schrodAct, h3Tau, vSmul, delta3, char3, cMul, cOne, cOmega, cZero]))

/-! ## Part 3: Irreducibility of the Schrödinger representation and Schur's lemma -/

private lemma vec_decomp (v : Fin 3 → ℚ × ℚ) :
    v = vAdd (vAdd (vSmul (v 0) (delta3 0)) (vSmul (v 1) (delta3 1))) (vSmul (v 2) (delta3 2)) := by
  funext x; revert x
  refine fin3_cases ?_ ?_ ?_ <;>
    simp [vAdd, vSmul, delta3, cMul_one, cMul_zero, cAdd_zero, cZero_add]

private lemma part3_irreducibility_and_schur :
    (∀ W : (Fin 3 → ℚ × ℚ) → Prop,
      (∀ f₁ f₂, W f₁ → W f₂ → W (vAdd f₁ f₂)) →
      (∀ c f, W f → W (vSmul c f)) →
      (∀ g f, W f → W (schrodAct g f)) →
      (∃ f, W f ∧ ∃ x, f x ≠ cZero) →
      ∀ v, W v) ∧
    (∀ T : (Fin 3 → ℚ × ℚ) → (Fin 3 → ℚ × ℚ),
      (∀ f₁ f₂, T (vAdd f₁ f₂) = vAdd (T f₁) (T f₂)) →
      (∀ c f, T (vSmul c f) = vSmul c (T f)) →
      (∀ f, T (schrodAct h3Sigma f) = schrodAct h3Sigma (T f)) →
      (∀ f, T (schrodAct h3Tau f) = schrodAct h3Tau (T f)) →
      ∃ c : ℚ × ℚ, ∀ f, T f = vSmul c f) := by
  constructor
  · intro W hAdd hSmul hAct ⟨f, hfW, x₀, hx₀⟩
    have htauW : W (schrodAct h3Tau f) := hAct _ _ hfW
    have htau2W : W (schrodAct h3Tau (schrodAct h3Tau f)) := hAct _ _ htauW
    have hproj_mem : W (delta3 x₀) := by
      have hcomb :
          vSmul (cInv (cMul (3, 0) (f x₀)))
            (vAdd (vAdd f (vSmul (char3 (-1) x₀) (schrodAct h3Tau f)))
              (vSmul (char3 (-2) x₀) (schrodAct h3Tau (schrodAct h3Tau f)))) =
          delta3 x₀ := by
        have h3ne : (3, 0) ≠ cZero := by
          intro h; have := congrArg Prod.fst h; simp [cZero] at this
        have h3fne : cMul (3, 0) (f x₀) ≠ cZero := by
          intro h0
          rcases (cMul_eq_zero_iff _ _).mp h0 with h | h
          · exact h3ne h
          · exact hx₀ h
        funext x
        simp only [vSmul, vAdd, schrodAct, h3Tau, cOne_mul, fin3_zero_add]
        rw [proj3_eval, proj3_scalar]
        by_cases hx : x = x₀
        · subst hx; simp only [ite_true, delta3, cInv_mul h3fne]
        · simp only [hx, ite_false, delta3, cZero_mul, cMul_zero]
      rw [← hcomb]
      exact hSmul _ _ (hAdd _ _ (hAdd _ _ hfW (hSmul _ _ htauW)) (hSmul _ _ htau2W))
    have hsig0 : schrodAct h3Sigma (delta3 0) = delta3 2 := part2_schrodinger_rep.2.2.2.1.1
    have hsig1 : schrodAct h3Sigma (delta3 1) = delta3 0 := part2_schrodinger_rep.2.2.2.1.2.1
    have hsig2 : schrodAct h3Sigma (delta3 2) = delta3 1 := part2_schrodinger_rep.2.2.2.1.2.2
    have hbasis : W (delta3 0) ∧ W (delta3 1) ∧ W (delta3 2) := by
      revert hproj_mem; revert x₀
      refine fin3_cases ?_ ?_ ?_
      · intro _ hp
        have h2 : W (delta3 2) := by rw [← hsig0]; exact hAct _ _ hp
        have h1 : W (delta3 1) := by rw [← hsig2]; exact hAct _ _ h2
        exact ⟨hp, h1, h2⟩
      · intro _ hp
        have h0 : W (delta3 0) := by rw [← hsig1]; exact hAct _ _ hp
        have h2 : W (delta3 2) := by rw [← hsig0]; exact hAct _ _ h0
        exact ⟨h0, hp, h2⟩
      · intro _ hp
        have h1 : W (delta3 1) := by rw [← hsig2]; exact hAct _ _ hp
        have h0 : W (delta3 0) := by rw [← hsig1]; exact hAct _ _ h1
        exact ⟨h0, h1, hp⟩
    intro v
    rw [vec_decomp v]
    exact hAdd _ _ (hAdd _ _ (hSmul _ _ hbasis.1) (hSmul _ _ hbasis.2.1)) (hSmul _ _ hbasis.2.2)
  · intro T hAdd hSmul hSig hTau
    have hsig0 : schrodAct h3Sigma (delta3 0) = delta3 2 := part2_schrodinger_rep.2.2.2.1.1
    have hsig2 : schrodAct h3Sigma (delta3 2) = delta3 1 := part2_schrodinger_rep.2.2.2.1.2.2
    have htau0 : schrodAct h3Tau (delta3 0) = delta3 0 := part2_schrodinger_rep.2.2.2.2.1
    have hT0_tau : schrodAct h3Tau (T (delta3 0)) = T (delta3 0) := by
      rw [← hTau, htau0]
    have hT0_1 : T (delta3 0) 1 = cZero := by
      have h := congrFun hT0_tau 1
      simp only [schrodAct, h3Tau, cOne_mul] at h
      refine cEq_zero_of_mul_eq_self ?_ h
      intro h0; have := congrArg Prod.fst h0; simp [cSub, char3, cOmega, cOne, cZero] at this
    have hT0_2 : T (delta3 0) 2 = cZero := by
      have h := congrFun hT0_tau 2
      simp only [schrodAct, h3Tau, cOne_mul] at h
      refine cEq_zero_of_mul_eq_self ?_ h
      intro h0; have := congrArg Prod.fst h0; simp [cSub, char3, cOne, cZero] at this; norm_num at this
    set c := T (delta3 0) 0
    have hT0 : T (delta3 0) = vSmul c (delta3 0) := by
      funext x; revert x
      refine fin3_cases ?_ ?_ ?_
      · simp [vSmul, delta3, cMul_one, c]
      · simp [vSmul, delta3, cMul_zero, hT0_1]
      · simp [vSmul, delta3, cMul_zero, hT0_2]
    have hT2 : T (delta3 2) = vSmul c (delta3 2) := by
      rw [← hsig0, hSig, hT0]
      funext x; revert x; refine fin3_cases ?_ ?_ ?_ <;>
        simp [schrodAct, h3Sigma, vSmul, delta3, char3, cOne_mul, cMul_one, cMul_zero]
    have hT1 : T (delta3 1) = vSmul c (delta3 1) := by
      rw [← hsig2, hSig, hT2]
      funext x; revert x; refine fin3_cases ?_ ?_ ?_ <;>
        simp [schrodAct, h3Sigma, vSmul, delta3, char3, cOne_mul, cMul_one, cMul_zero]
    refine ⟨c, fun f => ?_⟩
    conv_lhs => rw [vec_decomp f]
    rw [hAdd, hAdd, hSmul, hSmul, hSmul, hT0, hT1, hT2]
    funext x; revert x
    refine fin3_cases ?_ ?_ ?_ <;>
      (simp [vAdd, vSmul, delta3, cMul_one, cMul_zero, cAdd_zero, cZero_add]; exact cMul_comm _ _)

/-! ## Part 4: Exact classification of `H_3`-invariant cubics as the Hesse pencil -/

private lemma omega_pair_zero {u v : ℚ × ℚ}
    (h1 : cAdd (cMul cOmega u) (cMul (cMul cOmega cOmega) v) = cAdd u v)
    (h2 : cAdd (cMul (cMul cOmega cOmega) u) (cMul cOmega v) = cAdd u v) :
    u = cZero ∧ v = cZero := by
  have hu1 := congrArg Prod.fst h1
  have hu2 := congrArg Prod.snd h1
  have hv1 := congrArg Prod.fst h2
  have hv2 := congrArg Prod.snd h2
  simp only [cAdd, cMul, cOmega] at hu1 hu2 hv1 hv2
  have hsum1 : u.1 + v.1 = 0 := by
    have : 3 * (u.1 + v.1) = 0 := by
      calc
        3 * (u.1 + v.1)
          = ((u.1 + v.1) - (0 * u.1 - 1 * u.2 + ((0 * 0 - 1 * 1) * v.1 - (0 * 1 + 1 * 0 - 1 * 1) * v.2))) +
            ((u.1 + v.1) - ((0 * 0 - 1 * 1) * u.1 - (0 * 1 + 1 * 0 - 1 * 1) * u.2 + (0 * v.1 - 1 * v.2))) := by ring
        _ = 0 := by rw [hu1, hv1]; ring
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hsum2 : u.2 + v.2 = 0 := by
    have : 3 * (u.2 + v.2) = 0 := by
      calc
        3 * (u.2 + v.2)
          = ((u.2 + v.2) - (0 * u.2 + 1 * u.1 - 1 * u.2 + ((0 * 0 - 1 * 1) * v.2 + (0 * 1 + 1 * 0 - 1 * 1) * v.1 - (0 * 1 + 1 * 0 - 1 * 1) * v.2))) +
            ((u.2 + v.2) - ((0 * 0 - 1 * 1) * u.2 + (0 * 1 + 1 * 0 - 1 * 1) * u.1 - (0 * 1 + 1 * 0 - 1 * 1) * u.2 + (0 * v.2 + 1 * v.1 - 1 * v.2))) := by ring
        _ = 0 := by rw [hu2, hv2]; ring
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hv1_eq : v.1 = -u.1 := by
    calc v.1 = (u.1 + v.1) - u.1 := by ring
      _ = -u.1 := by rw [hsum1]; ring
  have hv2_eq : v.2 = -u.2 := by
    calc v.2 = (u.2 + v.2) - u.2 := by ring
      _ = -u.2 := by rw [hsum2]; ring
  have heq1 : u.1 - 2 * u.2 = 0 := by
    calc u.1 - 2 * u.2
        = 0 * u.1 - 1 * u.2 + ((0 * 0 - 1 * 1) * (-u.1) - (0 * 1 + 1 * 0 - 1 * 1) * (-u.2)) := by ring
      _ = 0 * u.1 - 1 * u.2 + ((0 * 0 - 1 * 1) * v.1 - (0 * 1 + 1 * 0 - 1 * 1) * v.2) := by rw [hv1_eq, hv2_eq]
      _ = u.1 + v.1 := hu1
      _ = 0 := hsum1
  have heq2 : 2 * u.1 - u.2 = 0 := by
    calc 2 * u.1 - u.2
        = 0 * u.2 + 1 * u.1 - 1 * u.2 + ((0 * 0 - 1 * 1) * (-u.2) + (0 * 1 + 1 * 0 - 1 * 1) * (-u.1) - (0 * 1 + 1 * 0 - 1 * 1) * (-u.2)) := by ring
      _ = 0 * u.2 + 1 * u.1 - 1 * u.2 + ((0 * 0 - 1 * 1) * v.2 + (0 * 1 + 1 * 0 - 1 * 1) * v.1 - (0 * 1 + 1 * 0 - 1 * 1) * v.2) := by rw [hv1_eq, hv2_eq]
      _ = u.2 + v.2 := hu2
      _ = 0 := hsum2
  have hu1_0 : u.1 = 0 := by
    have : 3 * u.1 = 0 := by
      calc 3 * u.1 = 2 * (2 * u.1 - u.2) - (u.1 - 2 * u.2) := by ring
        _ = 0 := by rw [heq2, heq1]; ring
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hu2_0 : u.2 = 0 := by
    have : 3 * u.2 = 0 := by
      calc 3 * u.2 = (2 * u.1 - u.2) - 2 * (u.1 - 2 * u.2) := by ring
        _ = 0 := by rw [heq2, heq1]; ring
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hu : u = cZero := Prod.ext hu1_0 hu2_0
  have hv : v = cZero := by
    apply Prod.ext
    · rw [hv1_eq, hu1_0]; simp [cZero]
    · rw [hv2_eq, hu2_0]; simp [cZero]
  exact ⟨hu, hv⟩

private lemma part4_hesse_pencil :
    (∀ a b x y z,
      hesseCubic a b z x y = hesseCubic a b x y z ∧
      hesseCubic a b x (cMul cOmega y) (cMul (cMul cOmega cOmega) z) = hesseCubic a b x y z) ∧
    (∀ c : Fin 10 → ℚ × ℚ,
      (∀ x y z, evalCubic c z x y = evalCubic c x y z) →
      (∀ x y z, evalCubic c x (cMul cOmega y) (cMul (cMul cOmega cOmega) z) = evalCubic c x y z) →
      ∃ a b : ℚ × ℚ, ∀ x y z, evalCubic c x y z = hesseCubic a b x y z) := by
  constructor
  · intro a b x y z
    constructor
    · apply Prod.ext <;> simp [hesseCubic, cAdd, cMul, cCube] <;> ring
    · apply Prod.ext <;> simp [hesseCubic, cAdd, cMul, cCube, cOmega] <;> ring
  · intro c hsig htau
    have hc10 : c 1 = c 0 := by
      have h := hsig cZero cOne cZero
      have hL : evalCubic c cZero cZero cOne = c 2 := by
        apply Prod.ext <;> simp [evalCubic, cAdd, cMul, cCube, cZero, cOne]
      have h1 := hsig cOne cZero cZero
      have hA : evalCubic c cZero cOne cZero = c 1 := by
        apply Prod.ext <;> simp [evalCubic, cAdd, cMul, cCube, cZero, cOne]
      have hB : evalCubic c cOne cZero cZero = c 0 := by
        apply Prod.ext <;> simp [evalCubic, cAdd, cMul, cCube, cZero, cOne]
      rw [hA, hB] at h1
      exact h1
    have hc20 : c 2 = c 0 := by
      have h := hsig cZero cOne cZero
      have hA : evalCubic c cZero cZero cOne = c 2 := by
        apply Prod.ext <;> simp [evalCubic, cAdd, cMul, cCube, cZero, cOne]
      have hB : evalCubic c cZero cOne cZero = c 1 := by
        apply Prod.ext <;> simp [evalCubic, cAdd, cMul, cCube, cZero, cOne]
      rw [hA, hB, hc10] at h
      exact h
    -- Extract c 3 = c 4 = 0 from htau at (1, 1, 0) and (1, ω, 0)
    have h34 : c 3 = cZero ∧ c 4 = cZero := by
      have ht1 := htau cOne cOne cZero
      rw [cMul_zero] at ht1
      have ht2 := htau cOne (cMul cOmega cOne) cZero
      rw [cMul_zero] at ht2
      have ht2 := ht2.trans ht1
      have hsub1 : cAdd (cMul cOmega (c 3)) (cMul (cMul cOmega cOmega) (c 4)) = cAdd (c 3) (c 4) := by
        have h1 := congrArg Prod.fst ht1
        have h2 := congrArg Prod.snd ht1
        simp only [evalCubic, cAdd, cMul, cCube, cZero, cOne, cOmega] at h1 h2
        apply Prod.ext <;> simp only [cAdd, cMul, cOmega]
        · have : -(c 3).2 + (-(c 4).1 + (c 4).2) - ((c 3).1 + (c 4).1) = 0 := by
            calc
              -(c 3).2 + (-(c 4).1 + (c 4).2) - ((c 3).1 + (c 4).1)
                = ((c 0).1 + (c 1).1 + (-(c 3).2) + (-(c 4).1 + (c 4).2)) -
                  ((c 0).1 + (c 1).1 + (c 3).1 + (c 4).1) := by ring
              _ = 0 := by
                have h1' : (c 0).1 + (c 1).1 + -(c 3).2 + (-(c 4).1 + (c 4).2) =
                    (c 0).1 + (c 1).1 + (c 3).1 + (c 4).1 := by
                  calc
                    (c 0).1 + (c 1).1 + -(c 3).2 + (-(c 4).1 + (c 4).2) = _ := by ring
                    _ = _ := h1
                    _ = (c 0).1 + (c 1).1 + (c 3).1 + (c 4).1 := by ring
                rw [h1']; ring
          apply sub_eq_zero.mp; calc _ = -(c 3).2 + (-(c 4).1 + (c 4).2) - ((c 3).1 + (c 4).1) := by ring
            _ = 0 := this
        · have : ((c 3).1 - (c 3).2) + -(c 4).1 - ((c 3).2 + (c 4).2) = 0 := by
            have h2' : (c 0).2 + (c 1).2 + ((c 3).1 - (c 3).2) + -(c 4).1 =
                (c 0).2 + (c 1).2 + (c 3).2 + (c 4).2 := by
              calc
                (c 0).2 + (c 1).2 + ((c 3).1 - (c 3).2) + -(c 4).1 = _ := by ring
                _ = _ := h2
                _ = (c 0).2 + (c 1).2 + (c 3).2 + (c 4).2 := by ring
            calc
              ((c 3).1 - (c 3).2) + -(c 4).1 - ((c 3).2 + (c 4).2)
                = ((c 0).2 + (c 1).2 + ((c 3).1 - (c 3).2) + -(c 4).1) -
                  ((c 0).2 + (c 1).2 + (c 3).2 + (c 4).2) := by ring
              _ = 0 := by rw [h2']; ring
          apply sub_eq_zero.mp; calc _ = ((c 3).1 - (c 3).2) + -(c 4).1 - ((c 3).2 + (c 4).2) := by ring
            _ = 0 := this
      have hsub2 : cAdd (cMul (cMul cOmega cOmega) (c 3)) (cMul cOmega (c 4)) = cAdd (c 3) (c 4) := by
        have h1 := congrArg Prod.fst ht2
        have h2 := congrArg Prod.snd ht2
        simp only [evalCubic, cAdd, cMul, cCube, cZero, cOne, cOmega] at h1 h2
        apply Prod.ext <;> simp only [cAdd, cMul, cOmega]
        · have h1' : (c 0).1 + (c 1).1 + (-(c 3).1 + (c 3).2) + -(c 4).2 =
              (c 0).1 + (c 1).1 + (c 3).1 + (c 4).1 := by
            calc
              (c 0).1 + (c 1).1 + (-(c 3).1 + (c 3).2) + -(c 4).2 = _ := by ring
              _ = _ := h1
              _ = (c 0).1 + (c 1).1 + (c 3).1 + (c 4).1 := by ring
          have : (-(c 3).1 + (c 3).2) + -(c 4).2 - ((c 3).1 + (c 4).1) = 0 := by
            calc
              (-(c 3).1 + (c 3).2) + -(c 4).2 - ((c 3).1 + (c 4).1)
                = ((c 0).1 + (c 1).1 + (-(c 3).1 + (c 3).2) + -(c 4).2) -
                  ((c 0).1 + (c 1).1 + (c 3).1 + (c 4).1) := by ring
              _ = 0 := by rw [h1']; ring
          apply sub_eq_zero.mp; calc _ = (-(c 3).1 + (c 3).2) + -(c 4).2 - ((c 3).1 + (c 4).1) := by ring
            _ = 0 := this
        · have h2' : (c 0).2 + (c 1).2 + -(c 3).1 + ((c 4).1 - (c 4).2) =
              (c 0).2 + (c 1).2 + (c 3).2 + (c 4).2 := by
            calc
              (c 0).2 + (c 1).2 + -(c 3).1 + ((c 4).1 - (c 4).2) = _ := by ring
              _ = _ := h2
              _ = (c 0).2 + (c 1).2 + (c 3).2 + (c 4).2 := by ring
          have : -(c 3).1 + ((c 4).1 - (c 4).2) - ((c 3).2 + (c 4).2) = 0 := by
            calc
              -(c 3).1 + ((c 4).1 - (c 4).2) - ((c 3).2 + (c 4).2)
                = ((c 0).2 + (c 1).2 + -(c 3).1 + ((c 4).1 - (c 4).2)) -
                  ((c 0).2 + (c 1).2 + (c 3).2 + (c 4).2) := by ring
              _ = 0 := by rw [h2']; ring
          apply sub_eq_zero.mp; calc _ = -(c 3).1 + ((c 4).1 - (c 4).2) - ((c 3).2 + (c 4).2) := by ring
            _ = 0 := this
      exact omega_pair_zero hsub1 hsub2
    -- By σ-invariance, c 5 = c 3, c 6 = c 4, c 7 = c 3, c 8 = c 4 (wait: check exact permutation!)
    -- Under (x, y, z) ↦ (z, x, y): x²y ↦ z²x (t7), xy² ↦ zx² (t8), y²z ↦ x²y (t3), yz² ↦ xy² (t4)!
    -- So evaluating hsig at (1, 1, 0) and (1, 2, 0) immediately transfers c 3 = c 4 = 0 to c 5, c 6, c 7, c 8!
    have h56 : c 5 = cZero ∧ c 6 = cZero := by
      have hs1 := hsig cOne cOne cZero
      have hs2 := hsig (2, 0) cOne cZero
      -- At (x, y, z) = (1, 1, 0): evalCubic c 0 1 1 = evalCubic c 1 1 0
      -- LHS = c1 + c2 + c5 + c6, RHS = c0 + c1 + c3 + c4 = c0 + c1
      have ha1 := congrArg Prod.fst hs1
      have ha2 := congrArg Prod.snd hs1
      have hb1 := congrArg Prod.fst hs2
      have hb2 := congrArg Prod.snd hs2
      simp only [evalCubic, cAdd, cMul, cCube, cZero, cOne] at ha1 ha2 hb1 hb2
      rw [hc10, hc20, h34.1, h34.2] at ha1 ha2 hb1 hb2
      simp only [cZero] at ha1 ha2 hb1 hb2
      have h5_1 : (c 5).1 = 0 := by
        have : 2 * (c 5).1 = 0 := by
          calc
            2 * (c 5).1 = (4 * (c 5).1 + 2 * (c 6).1) - 2 * ((c 5).1 + (c 6).1) := by ring
            _ = (((c 0).1 + 8 * (c 0).1 + 4 * (c 5).1 + 2 * (c 6).1) - (8 * (c 0).1 + (c 0).1)) -
                2 * (((c 0).1 + (c 0).1 + (c 5).1 + (c 6).1) - ((c 0).1 + (c 0).1)) := by ring
            _ = 0 := by
              have hA : (c 0).1 + (c 0).1 + (c 5).1 + (c 6).1 = (c 0).1 + (c 0).1 := by
                calc
                  (c 0).1 + (c 0).1 + (c 5).1 + (c 6).1 = _ := by ring
                  _ = _ := ha1
                  _ = (c 0).1 + (c 0).1 := by ring
              have hB : (c 0).1 + 8 * (c 0).1 + 4 * (c 5).1 + 2 * (c 6).1 = 8 * (c 0).1 + (c 0).1 := by
                calc
                  (c 0).1 + 8 * (c 0).1 + 4 * (c 5).1 + 2 * (c 6).1 = _ := by ring
                  _ = _ := hb1
                  _ = 8 * (c 0).1 + (c 0).1 := by ring
              rw [hA, hB]; ring
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have h5_2 : (c 5).2 = 0 := by
        have : 2 * (c 5).2 = 0 := by
          have hA : (c 0).2 + (c 0).2 + (c 5).2 + (c 6).2 = (c 0).2 + (c 0).2 := by
            calc
              (c 0).2 + (c 0).2 + (c 5).2 + (c 6).2 = _ := by ring
              _ = _ := ha2
              _ = (c 0).2 + (c 0).2 := by ring
          have hB : (c 0).2 + 8 * (c 0).2 + 4 * (c 5).2 + 2 * (c 6).2 = 8 * (c 0).2 + (c 0).2 := by
            calc
              (c 0).2 + 8 * (c 0).2 + 4 * (c 5).2 + 2 * (c 6).2 = _ := by ring
              _ = _ := hb2
              _ = 8 * (c 0).2 + (c 0).2 := by ring
          calc
            2 * (c 5).2 = (((c 0).2 + 8 * (c 0).2 + 4 * (c 5).2 + 2 * (c 6).2) - (8 * (c 0).2 + (c 0).2)) -
                2 * (((c 0).2 + (c 0).2 + (c 5).2 + (c 6).2) - ((c 0).2 + (c 0).2)) := by ring
            _ = 0 := by rw [hA, hB]; ring
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have h6_1 : (c 6).1 = 0 := by
        have hA : (c 0).1 + (c 0).1 + (c 5).1 + (c 6).1 = (c 0).1 + (c 0).1 := by
          calc
            (c 0).1 + (c 0).1 + (c 5).1 + (c 6).1 = _ := by ring
            _ = _ := ha1
            _ = (c 0).1 + (c 0).1 := by ring
        calc
          (c 6).1 = ((c 0).1 + (c 0).1 + (c 5).1 + (c 6).1) - ((c 0).1 + (c 0).1) - (c 5).1 := by ring
          _ = 0 := by rw [hA, h5_1]; ring
      have h6_2 : (c 6).2 = 0 := by
        have hA : (c 0).2 + (c 0).2 + (c 5).2 + (c 6).2 = (c 0).2 + (c 0).2 := by
          calc
            (c 0).2 + (c 0).2 + (c 5).2 + (c 6).2 = _ := by ring
            _ = _ := ha2
            _ = (c 0).2 + (c 0).2 := by ring
        calc
          (c 6).2 = ((c 0).2 + (c 0).2 + (c 5).2 + (c 6).2) - ((c 0).2 + (c 0).2) - (c 5).2 := by ring
          _ = 0 := by rw [hA, h5_2]; ring
      exact ⟨Prod.ext h5_1 h5_2, Prod.ext h6_1 h6_2⟩
    have h78 : c 7 = cZero ∧ c 8 = cZero := by
      have hs1 := hsig cZero cOne cOne
      have hs2 := hsig cZero (2, 0) cOne
      -- evalCubic c 1 0 1 = evalCubic c 0 1 1; LHS = c0 + c2 + c7 + c8, RHS = c1 + c2
      -- evalCubic c 1 0 2 = evalCubic c 0 2 1; LHS = c0 + 8c2 + 4c7 + 2c8, RHS = 8c1 + c2
      have ha1 := congrArg Prod.fst hs1
      have ha2 := congrArg Prod.snd hs1
      have hb1 := congrArg Prod.fst hs2
      have hb2 := congrArg Prod.snd hs2
      simp only [evalCubic, cAdd, cMul, cCube, cZero, cOne] at ha1 ha2 hb1 hb2
      rw [hc10, hc20, h56.1, h56.2] at ha1 ha2 hb1 hb2
      simp only [cZero] at ha1 ha2 hb1 hb2
      have h7_1 : (c 7).1 = 0 := by
        have : 2 * (c 7).1 = 0 := by
          have hA : (c 0).1 + (c 0).1 + (c 7).1 + (c 8).1 = (c 0).1 + (c 0).1 := by
            calc
              (c 0).1 + (c 0).1 + (c 7).1 + (c 8).1 = _ := by ring
              _ = _ := ha1
              _ = (c 0).1 + (c 0).1 := by ring
          have hB : (c 0).1 + 8 * (c 0).1 + 4 * (c 7).1 + 2 * (c 8).1 = 8 * (c 0).1 + (c 0).1 := by
            calc
              (c 0).1 + 8 * (c 0).1 + 4 * (c 7).1 + 2 * (c 8).1 = _ := by ring
              _ = _ := hb1
              _ = 8 * (c 0).1 + (c 0).1 := by ring
          calc
            2 * (c 7).1 = (((c 0).1 + 8 * (c 0).1 + 4 * (c 7).1 + 2 * (c 8).1) - (8 * (c 0).1 + (c 0).1)) -
                2 * (((c 0).1 + (c 0).1 + (c 7).1 + (c 8).1) - ((c 0).1 + (c 0).1)) := by ring
            _ = 0 := by rw [hA, hB]; ring
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have h7_2 : (c 7).2 = 0 := by
        have : 2 * (c 7).2 = 0 := by
          have hA : (c 0).2 + (c 0).2 + (c 7).2 + (c 8).2 = (c 0).2 + (c 0).2 := by
            calc
              (c 0).2 + (c 0).2 + (c 7).2 + (c 8).2 = _ := by ring
              _ = _ := ha2
              _ = (c 0).2 + (c 0).2 := by ring
          have hB : (c 0).2 + 8 * (c 0).2 + 4 * (c 7).2 + 2 * (c 8).2 = 8 * (c 0).2 + (c 0).2 := by
            calc
              (c 0).2 + 8 * (c 0).2 + 4 * (c 7).2 + 2 * (c 8).2 = _ := by ring
              _ = _ := hb2
              _ = 8 * (c 0).2 + (c 0).2 := by ring
          calc
            2 * (c 7).2 = (((c 0).2 + 8 * (c 0).2 + 4 * (c 7).2 + 2 * (c 8).2) - (8 * (c 0).2 + (c 0).2)) -
                2 * (((c 0).2 + (c 0).2 + (c 7).2 + (c 8).2) - ((c 0).2 + (c 0).2)) := by ring
            _ = 0 := by rw [hA, hB]; ring
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have h8_1 : (c 8).1 = 0 := by
        have hA : (c 0).1 + (c 0).1 + (c 7).1 + (c 8).1 = (c 0).1 + (c 0).1 := by
          calc
            (c 0).1 + (c 0).1 + (c 7).1 + (c 8).1 = _ := by ring
            _ = _ := ha1
            _ = (c 0).1 + (c 0).1 := by ring
        calc
          (c 8).1 = ((c 0).1 + (c 0).1 + (c 7).1 + (c 8).1) - ((c 0).1 + (c 0).1) - (c 7).1 := by ring
          _ = 0 := by rw [hA, h7_1]; ring
      have h8_2 : (c 8).2 = 0 := by
        have hA : (c 0).2 + (c 0).2 + (c 7).2 + (c 8).2 = (c 0).2 + (c 0).2 := by
          calc
            (c 0).2 + (c 0).2 + (c 7).2 + (c 8).2 = _ := by ring
            _ = _ := ha2
            _ = (c 0).2 + (c 0).2 := by ring
        calc
          (c 8).2 = ((c 0).2 + (c 0).2 + (c 7).2 + (c 8).2) - ((c 0).2 + (c 0).2) - (c 7).2 := by ring
          _ = 0 := by rw [hA, h7_2]; ring
      exact ⟨Prod.ext h7_1 h7_2, Prod.ext h8_1 h8_2⟩
    refine ⟨c 0, c 9, fun x y z => ?_⟩
    unfold evalCubic hesseCubic
    rw [hc10, hc20, h34.1, h34.2, h56.1, h56.2, h78.1, h78.2]
    apply Prod.ext <;> simp [cAdd, cMul, cCube, cZero] <;> ring

/-! ## Part 5: Exact smoothness criterion for the Hesse pencil -/

private lemma part5_hesse_smoothness :
    ∀ lam : ℚ × ℚ,
      (∃ x y z : ℚ × ℚ, (x ≠ cZero ∨ y ≠ cZero ∨ z ≠ cZero) ∧ IsHesseSingular lam x y z) ↔
        cCube lam = cOne := by
  intro lam
  constructor
  · rintro ⟨x, y, z, hne, hx, hy, hz⟩
    rw [cSub_eq_zero_iff] at hx hy hz
    have hsq0 : ∀ u : ℚ × ℚ, cMul u u = cZero → u = cZero := by
      intro u hu
      rcases (cMul_eq_zero_iff u u).mp hu with h | h <;> exact h
    have hall : x ≠ cZero ∧ y ≠ cZero ∧ z ≠ cZero := by
      refine ⟨?_, ?_, ?_⟩
      · intro hx0
        rw [hx0, cMul_zero, cMul_zero] at hy
        rw [hx0, cZero_mul, cMul_zero] at hz
        have hy0 := hsq0 y hy
        have hz0 := hsq0 z hz
        rcases hne with h | h | h <;> exact h (by assumption)
      · intro hy0
        rw [hy0, cZero_mul, cMul_zero] at hx
        rw [hy0, cMul_zero, cMul_zero] at hz
        have hx0 := hsq0 x hx
        have hz0 := hsq0 z hz
        rcases hne with h | h | h <;> exact h (by assumption)
      · intro hz0
        rw [hz0, cMul_zero, cMul_zero] at hx
        rw [hz0, cZero_mul, cMul_zero] at hy
        have hx0 := hsq0 x hx
        have hy0 := hsq0 y hy
        rcases hne with h | h | h <;> exact h (by assumption)
    set p := cMul x (cMul y z)
    have hp : p ≠ cZero := by
      intro hp0
      rcases (cMul_eq_zero_iff _ _).mp hp0 with hx0 | hyz0
      · exact hall.1 hx0
      · rcases (cMul_eq_zero_iff _ _).mp hyz0 with hy0 | hz0
        · exact hall.2.1 hy0
        · exact hall.2.2 hz0
    have hp2 : cMul p p ≠ cZero := by
      intro h0
      exact hp (hsq0 p h0)
    have heq : cMul (cCube lam) (cMul p p) = cMul cOne (cMul p p) := by
      have hprod :
          cMul (cMul (cMul x x) (cMul y y)) (cMul z z) =
          cMul (cMul (cMul lam (cMul y z)) (cMul lam (cMul z x))) (cMul lam (cMul x y)) := by
        rw [hx, hy, hz]
      have hL : cMul (cMul (cMul x x) (cMul y y)) (cMul z z) = cMul cOne (cMul p p) := by
        apply Prod.ext <;> simp [p, cMul, cOne] <;> ring
      have hR : cMul (cMul (cMul lam (cMul y z)) (cMul lam (cMul z x))) (cMul lam (cMul x y)) =
          cMul (cCube lam) (cMul p p) := by
        apply Prod.ext <;> simp [p, cMul, cCube] <;> ring
      rw [← hR, ← hL]
      exact hprod.symm
    exact cMul_left_cancel hp2 (by rw [cMul_comm (cMul p p), cMul_comm (cMul p p)]; exact heq)
  · intro hcube
    refine ⟨cOne, cOne, cMul lam lam, Or.inl (by intro h; have := congrArg Prod.fst h; simp [cOne, cZero] at this), ?_, ?_, ?_⟩
    · rw [cSub_eq_zero_iff, cOne_mul, cOne_mul]
      exact hcube.symm
    · rw [cSub_eq_zero_iff, cOne_mul, cMul_one]
      exact hcube.symm
    · rw [cSub_eq_zero_iff, cOne_mul, cMul_one]
      calc
        cMul (cMul lam lam) (cMul lam lam) = cMul lam (cCube lam) := by
          apply Prod.ext <;> simp [cMul, cCube] <;> ring
        _ = cMul lam cOne := by rw [hcube]
        _ = lam := cMul_one lam

end OMA.P_mo_81614

theorem OMA.solution : type_of% @OMA.S_mo_81614.main :=
  ⟨OMA.P_mo_81614.part1_heisenberg_group,
   OMA.P_mo_81614.part2_schrodinger_rep,
   OMA.P_mo_81614.part3_irreducibility_and_schur,
   OMA.P_mo_81614.part4_hesse_pencil,
   OMA.P_mo_81614.part5_hesse_smoothness⟩
