import OMAStatements.S_mo_115633

namespace OMA.P_mo_115633

open OMA.S_mo_115633

/-! ### Section 1: Basic `FPS4` algebra & `Part1` (`τ(f_4, 0) = 81`) -/

private def fpsZero : FPS4 := fun _ _ _ _ => 0

private theorem fpsZero_add (P : FPS4) : fpsAdd fpsZero P = P := by
  funext i j k l
  unfold fpsAdd fpsZero
  ring

private theorem fpsAdd_zero (P : FPS4) : fpsAdd P fpsZero = P := by
  funext i j k l
  unfold fpsAdd fpsZero
  ring

private theorem fpsSmul_add (c : ℚ) (P Q : FPS4) :
    fpsSmul c (fpsAdd P Q) = fpsAdd (fpsSmul c P) (fpsSmul c Q) := by
  funext i j k l
  unfold fpsSmul fpsAdd
  ring

private theorem fpsSmul_smul (c d : ℚ) (P : FPS4) :
    fpsSmul c (fpsSmul d P) = fpsSmul (c * d) P := by
  funext i j k l
  unfold fpsSmul
  ring

private theorem mulMonom_pos {a b c d i j k l : ℕ} {P : FPS4}
    (h : a ≤ i ∧ b ≤ j ∧ c ≤ k ∧ d ≤ l) :
    mulMonom a b c d P i j k l = P (i - a) (j - b) (k - c) (l - d) := by
  unfold mulMonom; rw [if_pos h]

private theorem mulMonom_neg {a b c d i j k l : ℕ} {P : FPS4}
    (h : ¬ (a ≤ i ∧ b ≤ j ∧ c ≤ k ∧ d ≤ l)) :
    mulMonom a b c d P i j k l = 0 := by
  unfold mulMonom; rw [if_neg h]

private theorem cube_eq_zero {x : ℚ} (h : x ^ 3 = 0) : x = 0 := by
  by_contra hx
  have h1 : (1 : ℚ) = 0 := by
    calc (1 : ℚ) = (x⁻¹ * x) ^ 3 := by rw [inv_mul_cancel₀ hx]; ring
      _ = (x⁻¹) ^ 3 * x ^ 3 := by ring
      _ = 0 := by rw [h]; ring
  exact absurd h1 (by decide)

private theorem mulMonom_add (a b c d : ℕ) (P Q : FPS4) :
    mulMonom a b c d (fpsAdd P Q) = fpsAdd (mulMonom a b c d P) (mulMonom a b c d Q) := by
  funext i j k l
  unfold mulMonom fpsAdd
  dsimp only
  by_cases h : a ≤ i ∧ b ≤ j ∧ c ≤ k ∧ d ≤ l
  · rw [if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]; ring

private theorem mulMonom_smul (a b c d : ℕ) (r : ℚ) (P : FPS4) :
    mulMonom a b c d (fpsSmul r P) = fpsSmul r (mulMonom a b c d P) := by
  funext i j k l
  unfold mulMonom fpsSmul
  dsimp only
  by_cases h : a ≤ i ∧ b ≤ j ∧ c ≤ k ∧ d ≤ l
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; ring

private theorem mulMonom_zero (a b c d : ℕ) :
    mulMonom a b c d fpsZero = fpsZero := by
  funext i j k l
  unfold mulMonom fpsZero
  by_cases h : a ≤ i ∧ b ≤ j ∧ c ≤ k ∧ d ≤ l
  · rw [if_pos h]
  · rw [if_neg h]

private theorem mulMonom_mulMonom (a1 b1 c1 d1 a2 b2 c2 d2 : ℕ) (P : FPS4) :
    mulMonom a1 b1 c1 d1 (mulMonom a2 b2 c2 d2 P) =
      mulMonom (a1 + a2) (b1 + b2) (c1 + c2) (d1 + d2) P := by
  funext i j k l
  unfold mulMonom
  by_cases h1 : a1 ≤ i ∧ b1 ≤ j ∧ c1 ≤ k ∧ d1 ≤ l
  · rw [if_pos h1]
    by_cases h2 : a2 ≤ i - a1 ∧ b2 ≤ j - b1 ∧ c2 ≤ k - c1 ∧ d2 ≤ l - d1
    · have h3 : a1 + a2 ≤ i ∧ b1 + b2 ≤ j ∧ c1 + c2 ≤ k ∧ d1 + d2 ≤ l := by omega
      rw [if_pos h2, if_pos h3, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub, Nat.sub_sub]
    · have h3 : ¬ (a1 + a2 ≤ i ∧ b1 + b2 ≤ j ∧ c1 + c2 ≤ k ∧ d1 + d2 ≤ l) := by omega
      rw [if_neg h2, if_neg h3]
  · have h3 : ¬ (a1 + a2 ≤ i ∧ b1 + b2 ≤ j ∧ c1 + c2 ≤ k ∧ d1 + d2 ≤ l) := by omega
    rw [if_neg h1, if_neg h3]

private theorem mulF4_zero : mulF4 fpsZero = fpsZero := by
  unfold mulF4
  rw [mulMonom_zero, mulMonom_zero, mulMonom_zero, mulMonom_zero]
  funext i j k l
  unfold fpsAdd fpsSmul fpsZero
  ring

private theorem mulF_add (P Q : FPS4) : mulF (fpsAdd P Q) = fpsAdd (mulF P) (mulF Q) := by
  unfold mulF mulF4
  simp only [mulMonom_add, fpsSmul_add]
  funext i j k l
  unfold fpsAdd
  ring

private theorem mulF_smul (c : ℚ) (P : FPS4) : mulF (fpsSmul c P) = fpsSmul c (mulF P) := by
  unfold mulF mulF4
  simp only [mulMonom_smul, fpsSmul_smul]
  funext i j k l
  unfold fpsAdd fpsSmul
  ring

private theorem mulF_zero : mulF fpsZero = fpsZero := by
  unfold mulF
  rw [mulF4_zero, mulMonom_zero, fpsAdd_zero]

private theorem part1_proof : Part1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x0 x1 x2 x3
    ring
  · intro u0 u1 u2 u3 h0 h1 h2 h3
    have e0 : u0 ^ 3 = 0 := by
      calc u0 ^ 3 = (1 / 4 : ℚ) * (4 * u0 ^ 3) := by ring
        _ = 0 := by rw [h0]; ring
    have e1 : u1 ^ 3 = 0 := by
      calc u1 ^ 3 = -(1 / 4 : ℚ) * (-4 * u1 ^ 3) := by ring
        _ = 0 := by rw [h1]; ring
    have e2 : u2 ^ 3 = 0 := by
      calc u2 ^ 3 = (1 / 4 : ℚ) * (4 * u2 ^ 3) := by ring
        _ = 0 := by rw [h2]; ring
    have e3 : u3 ^ 3 = 0 := by
      calc u3 ^ 3 = -(1 / 4 : ℚ) * (-4 * u3 ^ 3) := by ring
        _ = 0 := by rw [h3]; ring
    exact ⟨cube_eq_zero e0, cube_eq_zero e1, cube_eq_zero e2, cube_eq_zero e3⟩
  · intro P
    constructor
    · rintro ⟨q0, q1, q2, q3, q4, rfl⟩ idx
      rcases idx with ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩
      unfold proj81 mulF4
      unfold fpsAdd fpsSmul
      dsimp only
      rw [mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
          mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
          mulMonom_neg (by omega), mulMonom_neg (by omega)]
      ring
    · intro h
      let q1 : FPS4 := fun i j k l => (1 / 4 : ℚ) * P (i + 3) j k l
      let q2 : FPS4 := fun i j k l => -(1 / 4 : ℚ) * (if i < 3 then P i (j + 3) k l else 0)
      let q3 : FPS4 := fun i j k l => (1 / 4 : ℚ) * (if i < 3 ∧ j < 3 then P i j (k + 3) l else 0)
      let q4 : FPS4 := fun i j k l =>
        -(1 / 4 : ℚ) * (if i < 3 ∧ j < 3 ∧ k < 3 then P i j k (l + 3) else 0)
      refine ⟨fpsZero, q1, q2, q3, q4, ?_⟩
      rw [mulF4_zero, fpsZero_add]
      funext i j k l
      unfold fpsAdd fpsSmul
      by_cases hi : 3 ≤ i
      · have hq2 : mulMonom 0 3 0 0 q2 i j k l = 0 := by
          unfold mulMonom; by_cases h' : 0 ≤ i ∧ 3 ≤ j ∧ 0 ≤ k ∧ 0 ≤ l
          · rw [if_pos h']; dsimp only [q2]; rw [Nat.sub_zero, if_neg (by omega)]; ring
          · rw [if_neg h']
        have hq3 : mulMonom 0 0 3 0 q3 i j k l = 0 := by
          unfold mulMonom; by_cases h' : 0 ≤ i ∧ 0 ≤ j ∧ 3 ≤ k ∧ 0 ≤ l
          · rw [if_pos h']; dsimp only [q3]; rw [Nat.sub_zero, if_neg (by omega)]; ring
          · rw [if_neg h']
        have hq4 : mulMonom 0 0 0 3 q4 i j k l = 0 := by
          unfold mulMonom; by_cases h' : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 3 ≤ l
          · rw [if_pos h']; dsimp only [q4]; rw [Nat.sub_zero, if_neg (by omega)]; ring
          · rw [if_neg h']
        rw [mulMonom_pos (by omega), hq2, hq3, hq4]
        dsimp only [q1]
        rw [Nat.sub_add_cancel hi, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]; ring
      · rw [mulMonom_neg (by omega)]
        by_cases hj : 3 ≤ j
        · have hq3 : mulMonom 0 0 3 0 q3 i j k l = 0 := by
            unfold mulMonom; by_cases h' : 0 ≤ i ∧ 0 ≤ j ∧ 3 ≤ k ∧ 0 ≤ l
            · rw [if_pos h']; dsimp only [q3]; rw [Nat.sub_zero, Nat.sub_zero, if_neg (by omega)]; ring
            · rw [if_neg h']
          have hq4 : mulMonom 0 0 0 3 q4 i j k l = 0 := by
            unfold mulMonom; by_cases h' : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 3 ≤ l
            · rw [if_pos h']; dsimp only [q4]; rw [Nat.sub_zero, Nat.sub_zero, if_neg (by omega)]; ring
            · rw [if_neg h']
          rw [mulMonom_pos (by omega), hq3, hq4]
          dsimp only [q2]
          rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, if_pos (by omega), Nat.sub_add_cancel hj]; ring
        · rw [mulMonom_neg (by omega)]
          by_cases hk : 3 ≤ k
          · have hq4 : mulMonom 0 0 0 3 q4 i j k l = 0 := by
              unfold mulMonom; by_cases h' : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 3 ≤ l
              · rw [if_pos h']; dsimp only [q4]; rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, if_neg (by omega)]; ring
              · rw [if_neg h']
            rw [mulMonom_pos (by omega), hq4]
            dsimp only [q3]
            rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, if_pos (by omega), Nat.sub_add_cancel hk]; ring
          · rw [mulMonom_neg (by omega)]
            by_cases hl : 3 ≤ l
            · rw [mulMonom_pos (by omega)]
              dsimp only [q4]
              rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, if_pos (by omega), Nat.sub_add_cancel hl]; ring
            · rw [mulMonom_neg (by omega)]
              have hP := h (⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩, ⟨l, by omega⟩)
              unfold proj81 at hP
              rw [hP]; ring
  · intro v
    refine ⟨fun i j k l =>
      if h : i < 3 ∧ j < 3 ∧ k < 3 ∧ l < 3 then
        v (⟨i, h.1⟩, ⟨j, h.2.1⟩, ⟨k, h.2.2.1⟩, ⟨l, h.2.2.2⟩)
      else 0, ?_⟩
    intro idx
    rcases idx with ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩
    unfold proj81
    dsimp only
    rw [dif_pos ⟨hi, hj, hk, hl⟩]

/-! ### Section 2: `Part2` (`τ(f, 0) = 78` for `f = f_4 + u_0^2 u_1^2 u_2^2`) -/

private theorem inTjurinaF_add {P Q : FPS4} (hP : InTjurinaF P) (hQ : InTjurinaF Q) :
    InTjurinaF (fpsAdd P Q) := by
  rcases hP with ⟨a0, a1, a2, a3, a4, rfl⟩
  rcases hQ with ⟨b0, b1, b2, b3, b4, rfl⟩
  refine ⟨fpsAdd a0 b0, fpsAdd a1 b1, fpsAdd a2 b2, fpsAdd a3 b3, fpsAdd a4 b4, ?_⟩
  rw [mulF_add]
  simp only [mulMonom_add, fpsSmul_add]
  funext i j k l
  unfold fpsAdd
  ring

private theorem inTjurinaF_smul (c : ℚ) {P : FPS4} (hP : InTjurinaF P) :
    InTjurinaF (fpsSmul c P) := by
  rcases hP with ⟨a0, a1, a2, a3, a4, rfl⟩
  refine ⟨fpsSmul c a0, fpsSmul c a1, fpsSmul c a2, fpsSmul c a3, fpsSmul c a4, ?_⟩
  rw [mulF_smul]
  simp only [mulMonom_smul, fpsSmul_smul]
  funext i j k l
  unfold fpsAdd fpsSmul
  ring

private theorem inTjurinaF_zero : InTjurinaF fpsZero := by
  refine ⟨fpsZero, fpsZero, fpsZero, fpsZero, fpsZero, ?_⟩
  rw [mulF_zero]
  simp only [mulMonom_zero]
  funext i j k l
  unfold fpsAdd fpsSmul fpsZero
  ring

private theorem inTjurinaF_sub {P Q : FPS4} (hP : InTjurinaF P) (hQ : InTjurinaF Q) :
    InTjurinaF (fpsAdd P (fpsSmul (-1) Q)) :=
  inTjurinaF_add hP (inTjurinaF_smul (-1) hQ)

private theorem inTjurinaF_of_sub {P Q : FPS4}
    (hQ : InTjurinaF Q) (hsub : InTjurinaF (fpsAdd P (fpsSmul (-1) Q))) :
    InTjurinaF P := by
  have heq : P = fpsAdd (fpsAdd P (fpsSmul (-1) Q)) Q := by
    funext i j k l
    unfold fpsAdd fpsSmul
    ring
  rw [heq]
  exact inTjurinaF_add hsub hQ

private theorem inTjurinaF_d0 (q : FPS4) :
    InTjurinaF (fpsAdd (fpsSmul 4 (mulMonom 3 0 0 0 q)) (fpsSmul 2 (mulMonom 1 2 2 0 q))) := by
  refine ⟨fpsZero, q, fpsZero, fpsZero, fpsZero, ?_⟩
  rw [mulF_zero]
  simp only [mulMonom_zero]
  funext i j k l
  unfold fpsAdd fpsSmul fpsZero
  ring

private theorem inTjurinaF_d1 (q : FPS4) :
    InTjurinaF (fpsAdd (fpsSmul (-4) (mulMonom 0 3 0 0 q)) (fpsSmul 2 (mulMonom 2 1 2 0 q))) := by
  refine ⟨fpsZero, fpsZero, q, fpsZero, fpsZero, ?_⟩
  rw [mulF_zero]
  simp only [mulMonom_zero]
  funext i j k l
  unfold fpsAdd fpsSmul fpsZero
  ring

private theorem inTjurinaF_d2 (q : FPS4) :
    InTjurinaF (fpsAdd (fpsSmul 4 (mulMonom 0 0 3 0 q)) (fpsSmul 2 (mulMonom 2 2 1 0 q))) := by
  refine ⟨fpsZero, fpsZero, fpsZero, q, fpsZero, ?_⟩
  rw [mulF_zero]
  simp only [mulMonom_zero]
  funext i j k l
  unfold fpsAdd fpsSmul fpsZero
  ring

private theorem inTjurinaF_u003 (q : FPS4) : InTjurinaF (mulMonom 0 0 0 3 q) := by
  refine ⟨fpsZero, fpsZero, fpsZero, fpsZero, fpsSmul (-(1 / 4 : ℚ)) q, ?_⟩
  rw [mulF_zero]
  simp only [mulMonom_zero, mulMonom_smul, fpsSmul_smul]
  funext i j k l
  unfold fpsAdd fpsSmul fpsZero
  ring

private theorem inTjurinaF_u222 (P : FPS4) : InTjurinaF (mulMonom 2 2 2 0 P) := by
  refine ⟨fpsSmul (-2) P,
    fpsSmul (1 / 2 : ℚ) (mulMonom 1 0 0 0 P),
    fpsSmul (1 / 2 : ℚ) (mulMonom 0 1 0 0 P),
    fpsSmul (1 / 2 : ℚ) (mulMonom 0 0 1 0 P),
    fpsSmul (1 / 2 : ℚ) (mulMonom 0 0 0 1 P), ?_⟩
  rw [mulF_smul]
  unfold mulF mulF4
  simp only [mulMonom_smul, mulMonom_mulMonom]
  funext i j k l
  unfold fpsAdd fpsSmul
  ring

private theorem inTjurinaF_u400 (P : FPS4) : InTjurinaF (mulMonom 4 0 0 0 P) := by
  have h1 := inTjurinaF_smul (1 / 4 : ℚ) (inTjurinaF_d0 (mulMonom 1 0 0 0 P))
  have h2 := inTjurinaF_smul (1 / 2 : ℚ) (inTjurinaF_u222 P)
  have h3 := inTjurinaF_sub h1 h2
  have heq : mulMonom 4 0 0 0 P =
      fpsAdd (fpsSmul (1 / 4 : ℚ)
        (fpsAdd (fpsSmul 4 (mulMonom 3 0 0 0 (mulMonom 1 0 0 0 P)))
          (fpsSmul 2 (mulMonom 1 2 2 0 (mulMonom 1 0 0 0 P)))))
        (fpsSmul (-1) (fpsSmul (1 / 2 : ℚ) (mulMonom 2 2 2 0 P))) := by
    simp only [mulMonom_mulMonom]
    funext i j k l
    unfold fpsAdd fpsSmul
    ring
  rw [heq]
  exact h3

private theorem inTjurinaF_u040 (P : FPS4) : InTjurinaF (mulMonom 0 4 0 0 P) := by
  have h1 := inTjurinaF_smul (-(1 / 4 : ℚ)) (inTjurinaF_d1 (mulMonom 0 1 0 0 P))
  have h2 := inTjurinaF_smul (1 / 2 : ℚ) (inTjurinaF_u222 P)
  have h3 := inTjurinaF_add h1 h2
  have heq : mulMonom 0 4 0 0 P =
      fpsAdd (fpsSmul (-(1 / 4 : ℚ))
        (fpsAdd (fpsSmul (-4) (mulMonom 0 3 0 0 (mulMonom 0 1 0 0 P)))
          (fpsSmul 2 (mulMonom 2 1 2 0 (mulMonom 0 1 0 0 P)))))
        (fpsSmul (1 / 2 : ℚ) (mulMonom 2 2 2 0 P)) := by
    simp only [mulMonom_mulMonom]
    funext i j k l
    unfold fpsAdd fpsSmul
    ring
  rw [heq]
  exact h3

private theorem inTjurinaF_u004 (P : FPS4) : InTjurinaF (mulMonom 0 0 4 0 P) := by
  have h1 := inTjurinaF_smul (1 / 4 : ℚ) (inTjurinaF_d2 (mulMonom 0 0 1 0 P))
  have h2 := inTjurinaF_smul (1 / 2 : ℚ) (inTjurinaF_u222 P)
  have h3 := inTjurinaF_sub h1 h2
  have heq : mulMonom 0 0 4 0 P =
      fpsAdd (fpsSmul (1 / 4 : ℚ)
        (fpsAdd (fpsSmul 4 (mulMonom 0 0 3 0 (mulMonom 0 0 1 0 P)))
          (fpsSmul 2 (mulMonom 2 2 1 0 (mulMonom 0 0 1 0 P)))))
        (fpsSmul (-1) (fpsSmul (1 / 2 : ℚ) (mulMonom 2 2 2 0 P))) := by
    simp only [mulMonom_mulMonom]
    funext i j k l
    unfold fpsAdd fpsSmul
    ring
  rw [heq]
  exact h3

private theorem inTjurinaF_mulMonom_ge4 (a b c : ℕ) (P : FPS4)
    (h : 4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c) : InTjurinaF (mulMonom a b c 0 P) := by
  rcases h with ha | hb | hc
  · rw [show a = 4 + (a - 4) from by omega,
      show mulMonom (4 + (a - 4)) b c 0 P = mulMonom 4 0 0 0 (mulMonom (a - 4) b c 0 P) by
        rw [mulMonom_mulMonom]; simp]
    exact inTjurinaF_u400 _
  · rw [show b = 4 + (b - 4) from by omega,
      show mulMonom a (4 + (b - 4)) c 0 P = mulMonom 0 4 0 0 (mulMonom a (b - 4) c 0 P) by
        rw [mulMonom_mulMonom]; simp]
    exact inTjurinaF_u040 _
  · rw [show c = 4 + (c - 4) from by omega,
      show mulMonom a b (4 + (c - 4)) 0 P = mulMonom 0 0 4 0 (mulMonom a b (c - 4) 0 P) by
        rw [mulMonom_mulMonom]; simp]
    exact inTjurinaF_u004 _

private theorem inTjurinaF_mulMonom_3step (a b c : ℕ) (P : FPS4) :
    InTjurinaF (mulMonom (a + 3) b c 0 P) ↔ InTjurinaF (mulMonom (a + 1) (b + 2) (c + 2) 0 P) := by
  have hd := inTjurinaF_smul (1 / 4 : ℚ) (inTjurinaF_d0 (mulMonom a b c 0 P))
  have heq : fpsSmul (1 / 4 : ℚ)
      (fpsAdd (fpsSmul 4 (mulMonom 3 0 0 0 (mulMonom a b c 0 P)))
        (fpsSmul 2 (mulMonom 1 2 2 0 (mulMonom a b c 0 P)))) =
      fpsAdd (mulMonom (a + 3) b c 0 P) (fpsSmul (1 / 2 : ℚ) (mulMonom (a + 1) (b + 2) (c + 2) 0 P)) := by
    simp only [mulMonom_mulMonom, Nat.add_zero, Nat.zero_add]
    rw [Nat.add_comm 3 a, Nat.add_comm 1 a, Nat.add_comm 2 b, Nat.add_comm 2 c]
    funext i j k l
    unfold fpsAdd fpsSmul
    ring
  rw [heq] at hd
  constructor
  · intro h1
    have h2 := inTjurinaF_smul 2 (inTjurinaF_sub hd h1)
    have h3 : mulMonom (a + 1) (b + 2) (c + 2) 0 P =
        fpsSmul 2 (fpsAdd (fpsAdd (mulMonom (a + 3) b c 0 P)
          (fpsSmul (1 / 2 : ℚ) (mulMonom (a + 1) (b + 2) (c + 2) 0 P)))
          (fpsSmul (-1) (mulMonom (a + 3) b c 0 P))) := by
      funext i j k l; unfold fpsAdd fpsSmul; ring
    rw [h3]; exact h2
  · intro h2
    have h1 := inTjurinaF_sub hd (inTjurinaF_smul (1 / 2 : ℚ) h2)
    have h3 : mulMonom (a + 3) b c 0 P =
        fpsAdd (fpsAdd (mulMonom (a + 3) b c 0 P)
          (fpsSmul (1 / 2 : ℚ) (mulMonom (a + 1) (b + 2) (c + 2) 0 P)))
          (fpsSmul (-1) (fpsSmul (1 / 2 : ℚ) (mulMonom (a + 1) (b + 2) (c + 2) 0 P))) := by
      funext i j k l; unfold fpsAdd fpsSmul; ring
    rw [h3]; exact h1

private theorem inTjurinaF_mulMonom_b3step (a b c : ℕ) (P : FPS4) :
    InTjurinaF (mulMonom a (b + 3) c 0 P) ↔ InTjurinaF (mulMonom (a + 2) (b + 1) (c + 2) 0 P) := by
  have hd := inTjurinaF_smul (-(1 / 4 : ℚ)) (inTjurinaF_d1 (mulMonom a b c 0 P))
  have heq : fpsSmul (-(1 / 4 : ℚ))
      (fpsAdd (fpsSmul (-4) (mulMonom 0 3 0 0 (mulMonom a b c 0 P)))
        (fpsSmul 2 (mulMonom 2 1 2 0 (mulMonom a b c 0 P)))) =
      fpsAdd (mulMonom a (b + 3) c 0 P) (fpsSmul (-(1 / 2 : ℚ)) (mulMonom (a + 2) (b + 1) (c + 2) 0 P)) := by
    simp only [mulMonom_mulMonom, Nat.zero_add, Nat.add_zero]
    rw [Nat.add_comm 3 b, Nat.add_comm 2 a, Nat.add_comm 1 b, Nat.add_comm 2 c]
    funext i j k l; unfold fpsAdd fpsSmul; ring
  rw [heq] at hd
  constructor
  · intro h1
    have h2 := inTjurinaF_smul (-2) (inTjurinaF_sub hd h1)
    have h3 : mulMonom (a + 2) (b + 1) (c + 2) 0 P =
        fpsSmul (-2) (fpsAdd (fpsAdd (mulMonom a (b + 3) c 0 P)
          (fpsSmul (-(1 / 2 : ℚ)) (mulMonom (a + 2) (b + 1) (c + 2) 0 P)))
          (fpsSmul (-1) (mulMonom a (b + 3) c 0 P))) := by
      funext i j k l; unfold fpsAdd fpsSmul; ring
    rw [h3]; exact h2
  · intro h2
    have h1 := inTjurinaF_add hd (inTjurinaF_smul (1 / 2 : ℚ) h2)
    have h3 : mulMonom a (b + 3) c 0 P =
        fpsAdd (fpsAdd (mulMonom a (b + 3) c 0 P)
          (fpsSmul (-(1 / 2 : ℚ)) (mulMonom (a + 2) (b + 1) (c + 2) 0 P)))
          (fpsSmul (1 / 2 : ℚ) (mulMonom (a + 2) (b + 1) (c + 2) 0 P)) := by
      funext i j k l; unfold fpsAdd fpsSmul; ring
    rw [h3]; exact h1

private theorem inTjurinaF_mulMonom_c3step (a b c : ℕ) (P : FPS4) :
    InTjurinaF (mulMonom a b (c + 3) 0 P) ↔ InTjurinaF (mulMonom (a + 2) (b + 2) (c + 1) 0 P) := by
  have hd := inTjurinaF_smul (1 / 4 : ℚ) (inTjurinaF_d2 (mulMonom a b c 0 P))
  have heq : fpsSmul (1 / 4 : ℚ)
      (fpsAdd (fpsSmul 4 (mulMonom 0 0 3 0 (mulMonom a b c 0 P)))
        (fpsSmul 2 (mulMonom 2 2 1 0 (mulMonom a b c 0 P)))) =
      fpsAdd (mulMonom a b (c + 3) 0 P) (fpsSmul (1 / 2 : ℚ) (mulMonom (a + 2) (b + 2) (c + 1) 0 P)) := by
    simp only [mulMonom_mulMonom, Nat.zero_add, Nat.add_zero]
    rw [Nat.add_comm 3 c, Nat.add_comm 2 a, Nat.add_comm 2 b, Nat.add_comm 1 c]
    funext i j k l; unfold fpsAdd fpsSmul; ring
  rw [heq] at hd
  constructor
  · intro h1
    have h2 := inTjurinaF_smul 2 (inTjurinaF_sub hd h1)
    have h3 : mulMonom (a + 2) (b + 2) (c + 1) 0 P =
        fpsSmul 2 (fpsAdd (fpsAdd (mulMonom a b (c + 3) 0 P)
          (fpsSmul (1 / 2 : ℚ) (mulMonom (a + 2) (b + 2) (c + 1) 0 P)))
          (fpsSmul (-1) (mulMonom a b (c + 3) 0 P))) := by
      funext i j k l; unfold fpsAdd fpsSmul; ring
    rw [h3]; exact h2
  · intro h2
    have h1 := inTjurinaF_sub hd (inTjurinaF_smul (1 / 2 : ℚ) h2)
    have h3 : mulMonom a b (c + 3) 0 P =
        fpsAdd (fpsAdd (mulMonom a b (c + 3) 0 P)
          (fpsSmul (1 / 2 : ℚ) (mulMonom (a + 2) (b + 2) (c + 1) 0 P)))
          (fpsSmul (-1) (fpsSmul (1 / 2 : ℚ) (mulMonom (a + 2) (b + 2) (c + 1) 0 P))) := by
      funext i j k l; unfold fpsAdd fpsSmul; ring
    rw [h3]; exact h1

private theorem inTjurinaF_mulMonom_deg3_nonaxis (a b c : ℕ) (P : FPS4)
    (h : (a = 3 ∧ 1 ≤ b + c) ∨ (b = 3 ∧ 1 ≤ a + c) ∨ (c = 3 ∧ 1 ≤ a + b)) :
    InTjurinaF (mulMonom a b c 0 P) := by
  rcases h with ⟨rfl, hbc⟩ | ⟨rfl, hac⟩ | ⟨rfl, hab⟩
  · rw [show (3 : ℕ) = 0 + 3 from rfl, inTjurinaF_mulMonom_3step]
    by_cases h2 : 2 ≤ b ∨ 2 ≤ c
    · exact inTjurinaF_mulMonom_ge4 _ _ _ P (by omega)
    · have hb : b ≤ 1 := by omega
      have hc : c ≤ 1 := by omega
      by_cases hb1 : b = 1
      · subst hb1
        rw [show (1 + 2 : ℕ) = 0 + 3 from rfl, inTjurinaF_mulMonom_b3step]
        exact inTjurinaF_mulMonom_ge4 _ _ _ P (by omega)
      · have hc1 : c = 1 := by omega
        subst hc1
        rw [show (1 + 2 : ℕ) = 0 + 3 from rfl, inTjurinaF_mulMonom_c3step]
        exact inTjurinaF_mulMonom_ge4 _ _ _ P (by omega)
  · rw [show (3 : ℕ) = 0 + 3 from rfl, inTjurinaF_mulMonom_b3step]
    by_cases h2 : 2 ≤ a ∨ 2 ≤ c
    · exact inTjurinaF_mulMonom_ge4 _ _ _ P (by omega)
    · by_cases ha1 : a = 1
      · subst ha1
        rw [show (1 + 2 : ℕ) = 0 + 3 from rfl, inTjurinaF_mulMonom_3step]
        exact inTjurinaF_mulMonom_ge4 _ _ _ P (by omega)
      · have hc1 : c = 1 := by omega
        subst hc1
        rw [show (1 + 2 : ℕ) = 0 + 3 from rfl, inTjurinaF_mulMonom_c3step]
        exact inTjurinaF_mulMonom_ge4 _ _ _ P (by omega)
  · rw [show (3 : ℕ) = 0 + 3 from rfl, inTjurinaF_mulMonom_c3step]
    by_cases h2 : 2 ≤ a ∨ 2 ≤ b
    · exact inTjurinaF_mulMonom_ge4 _ _ _ P (by omega)
    · by_cases ha1 : a = 1
      · subst ha1
        rw [show (1 + 2 : ℕ) = 0 + 3 from rfl, inTjurinaF_mulMonom_3step]
        exact inTjurinaF_mulMonom_ge4 _ _ _ P (by omega)
      · have hb1 : b = 1 := by omega
        subst hb1
        rw [show (1 + 2 : ℕ) = 0 + 3 from rfl, inTjurinaF_mulMonom_b3step]
        exact inTjurinaF_mulMonom_ge4 _ _ _ P (by omega)

private theorem inTjurinaF_outside_box (P : FPS4)
    (hP : ∀ i j k l, i < 4 → j < 4 → k < 4 → l < 3 → P i j k l = 0) :
    InTjurinaF P := by
  let q1 : FPS4 := fun i j k l => P (i + 4) j k l
  let q2 : FPS4 := fun i j k l => if i < 4 then P i (j + 4) k l else 0
  let q3 : FPS4 := fun i j k l => if i < 4 ∧ j < 4 then P i j (k + 4) l else 0
  let q4 : FPS4 := fun i j k l => if i < 4 ∧ j < 4 ∧ k < 4 then P i j k (l + 3) else 0
  have heq : P = fpsAdd (fpsAdd (mulMonom 4 0 0 0 q1) (mulMonom 0 4 0 0 q2))
      (fpsAdd (mulMonom 0 0 4 0 q3) (mulMonom 0 0 0 3 q4)) := by
    funext i j k l
    unfold fpsAdd
    by_cases hi : 4 ≤ i
    · have hq2 : mulMonom 0 4 0 0 q2 i j k l = 0 := by
        unfold mulMonom; by_cases h' : 0 ≤ i ∧ 4 ≤ j ∧ 0 ≤ k ∧ 0 ≤ l
        · rw [if_pos h']; dsimp only [q2]; rw [Nat.sub_zero, if_neg (by omega)]
        · rw [if_neg h']
      have hq3 : mulMonom 0 0 4 0 q3 i j k l = 0 := by
        unfold mulMonom; by_cases h' : 0 ≤ i ∧ 0 ≤ j ∧ 4 ≤ k ∧ 0 ≤ l
        · rw [if_pos h']; dsimp only [q3]; rw [Nat.sub_zero, if_neg (by omega)]
        · rw [if_neg h']
      have hq4 : mulMonom 0 0 0 3 q4 i j k l = 0 := by
        unfold mulMonom; by_cases h' : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 3 ≤ l
        · rw [if_pos h']; dsimp only [q4]; rw [Nat.sub_zero, if_neg (by omega)]
        · rw [if_neg h']
      rw [mulMonom_pos (by omega), hq2, hq3, hq4]
      dsimp only [q1]
      rw [Nat.sub_add_cancel hi, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]; ring
    · rw [mulMonom_neg (by omega)]
      by_cases hj : 4 ≤ j
      · have hq3 : mulMonom 0 0 4 0 q3 i j k l = 0 := by
          unfold mulMonom; by_cases h' : 0 ≤ i ∧ 0 ≤ j ∧ 4 ≤ k ∧ 0 ≤ l
          · rw [if_pos h']; dsimp only [q3]; rw [Nat.sub_zero, Nat.sub_zero, if_neg (by omega)]
          · rw [if_neg h']
        have hq4 : mulMonom 0 0 0 3 q4 i j k l = 0 := by
          unfold mulMonom; by_cases h' : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 3 ≤ l
          · rw [if_pos h']; dsimp only [q4]; rw [Nat.sub_zero, Nat.sub_zero, if_neg (by omega)]
          · rw [if_neg h']
        rw [mulMonom_pos (by omega), hq3, hq4]
        dsimp only [q2]
        rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, if_pos (by omega), Nat.sub_add_cancel hj]; ring
      · rw [mulMonom_neg (by omega)]
        by_cases hk : 4 ≤ k
        · have hq4 : mulMonom 0 0 0 3 q4 i j k l = 0 := by
            unfold mulMonom; by_cases h' : 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 3 ≤ l
            · rw [if_pos h']; dsimp only [q4]; rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, if_neg (by omega)]
            · rw [if_neg h']
          rw [mulMonom_pos (by omega), hq4]
          dsimp only [q3]
          rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, if_pos (by omega), Nat.sub_add_cancel hk]; ring
        · rw [mulMonom_neg (by omega)]
          by_cases hl : 3 ≤ l
          · rw [mulMonom_pos (by omega)]
            dsimp only [q4]
            rw [Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, if_pos (by omega), Nat.sub_add_cancel hl]; ring
          · rw [mulMonom_neg (by omega), hP i j k l (by omega) (by omega) (by omega) (by omega)]; ring
  rw [heq]
  exact inTjurinaF_add (inTjurinaF_add (inTjurinaF_u400 q1) (inTjurinaF_u040 q2))
    (inTjurinaF_add (inTjurinaF_u004 q3) (inTjurinaF_u003 q4))

private def fpsSumFin : ℕ → (ℕ → FPS4) → FPS4
  | 0, _ => fpsZero
  | n + 1, F => fpsAdd (fpsSumFin n F) (F n)

private theorem inTjurinaF_fpsSumFin :
    ∀ (n : ℕ) (F : ℕ → FPS4), (∀ i, i < n → InTjurinaF (F i)) → InTjurinaF (fpsSumFin n F)
  | 0, _, _ => inTjurinaF_zero
  | n + 1, F, h =>
    inTjurinaF_add (inTjurinaF_fpsSumFin n F (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

private theorem fpsSumFin_eval :
    ∀ (n : ℕ) (F : ℕ → FPS4) (i j k l : ℕ),
      (∀ t, t < n → t ≠ i → F t i j k l = 0) →
      (i < n → fpsSumFin n F i j k l = F i i j k l) ∧
      (n ≤ i → fpsSumFin n F i j k l = 0)
  | 0, _, _, _, _, _, _ => ⟨fun h => by omega, fun _ => rfl⟩
  | n + 1, F, i, j, k, l, h => by
    have ih := fpsSumFin_eval n F i j k l (fun t ht hne => h t (Nat.lt_succ_of_lt ht) hne)
    constructor
    · intro hi
      unfold fpsSumFin fpsAdd
      by_cases hni : i = n
      · subst hni
        rw [ih.2 (le_refl i)]
        ring
      · have hi' : i < n := by omega
        rw [ih.1 hi', h n (Nat.lt_succ_self n) (Ne.symm hni)]
        ring
    · intro hi
      unfold fpsSumFin fpsAdd
      rw [ih.2 (by omega), h n (Nat.lt_succ_self n) (by omega)]
      ring

private theorem fpsSumFin_eval_j :
    ∀ (n : ℕ) (F : ℕ → FPS4) (i j k l : ℕ),
      (∀ t, t < n → t ≠ j → F t i j k l = 0) →
      (j < n → fpsSumFin n F i j k l = F j i j k l) ∧
      (n ≤ j → fpsSumFin n F i j k l = 0)
  | 0, _, _, _, _, _, _ => ⟨fun h => by omega, fun _ => rfl⟩
  | n + 1, F, i, j, k, l, h => by
    have ih := fpsSumFin_eval_j n F i j k l (fun t ht hne => h t (Nat.lt_succ_of_lt ht) hne)
    constructor
    · intro hj
      unfold fpsSumFin fpsAdd
      by_cases hnj : j = n
      · subst hnj
        rw [ih.2 (le_refl j)]
        ring
      · have hj' : j < n := by omega
        rw [ih.1 hj', h n (Nat.lt_succ_self n) (Ne.symm hnj)]
        ring
    · intro hj
      unfold fpsSumFin fpsAdd
      rw [ih.2 (by omega), h n (Nat.lt_succ_self n) (by omega)]
      ring

private theorem fpsSumFin_eval_k :
    ∀ (n : ℕ) (F : ℕ → FPS4) (i j k l : ℕ),
      (∀ t, t < n → t ≠ k → F t i j k l = 0) →
      (k < n → fpsSumFin n F i j k l = F k i j k l) ∧
      (n ≤ k → fpsSumFin n F i j k l = 0)
  | 0, _, _, _, _, _, _ => ⟨fun h => by omega, fun _ => rfl⟩
  | n + 1, F, i, j, k, l, h => by
    have ih := fpsSumFin_eval_k n F i j k l (fun t ht hne => h t (Nat.lt_succ_of_lt ht) hne)
    constructor
    · intro hk
      unfold fpsSumFin fpsAdd
      by_cases hnk : k = n
      · subst hnk
        rw [ih.2 (le_refl k)]
        ring
      · have hk' : k < n := by omega
        rw [ih.1 hk', h n (Nat.lt_succ_self n) (Ne.symm hnk)]
        ring
    · intro hk
      unfold fpsSumFin fpsAdd
      rw [ih.2 (by omega), h n (Nat.lt_succ_self n) (by omega)]
      ring

private def slice (a b c : ℕ) (R : FPS4) : FPS4 :=
  mulMonom a b c 0 (fun i j k l => if i = 0 ∧ j = 0 ∧ k = 0 ∧ l < 3 then R a b c l else 0)

private theorem slice_eval (a b c : ℕ) (R : FPS4) (i j k l : ℕ) :
    slice a b c R i j k l = if i = a ∧ j = b ∧ k = c ∧ l < 3 then R a b c l else 0 := by
  unfold slice mulMonom
  by_cases h : i = a ∧ j = b ∧ k = c ∧ l < 3
  · rcases h with ⟨rfl, rfl, rfl, hl⟩
    simp only [le_refl, Nat.zero_le, and_self, ↓reduceIte, Nat.sub_self, Nat.sub_zero, hl]
  · simp only [h, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; apply h; omega
    · rfl
    · rfl

private theorem proj78_inTjurinaF {P : FPS4} (hP : InTjurinaF P) (x : Idx78) :
    proj78 P x = 0 := by
  rcases hP with ⟨q0, q1, q2, q3, q4, rfl⟩
  rcases x with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩, hnot⟩
  dsimp only at hnot
  unfold proj78 mulF mulF4
  unfold fpsAdd fpsSmul
  dsimp only
  by_cases h122 : i = 1 ∧ j = 2 ∧ k = 2
  · rcases h122 with ⟨rfl, rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl, rfl⟩]
    rw [mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
        mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
        mulMonom_pos (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
        mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
        mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
        mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_pos (by omega),
        mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
        mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega)]
    rw [Nat.sub_zero]
    ring
  · rw [if_neg h122]
    by_cases h212 : i = 2 ∧ j = 1 ∧ k = 2
    · rcases h212 with ⟨rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      rw [mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
          mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
          mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_pos (by omega),
          mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
          mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
          mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
          mulMonom_neg (by omega), mulMonom_pos (by omega), mulMonom_neg (by omega),
          mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega)]
      rw [Nat.sub_zero]
      ring
    · rw [if_neg h212]
      by_cases h221 : i = 2 ∧ j = 2 ∧ k = 1
      · rcases h221 with ⟨rfl, rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl, rfl⟩]
        rw [mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
            mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
            mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
            mulMonom_neg (by omega), mulMonom_pos (by omega), mulMonom_neg (by omega),
            mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
            mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
            mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
            mulMonom_pos (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega)]
        rw [Nat.sub_zero]
        ring
      · rw [if_neg h221]
        rw [mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
            mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
            mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
            mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega)]
        ring

private theorem inTjurinaF_of_proj78_zero {P : FPS4}
    (hP : ∀ x : Idx78, proj78 P x = 0) : InTjurinaF P := by
  let a0 : FPS4 := fun i j k l => if i = 0 ∧ j = 0 ∧ k = 0 ∧ l < 3 then (1 / 4 : ℚ) * P 3 0 0 l else 0
  let a1 : FPS4 := fun i j k l => if i = 0 ∧ j = 0 ∧ k = 0 ∧ l < 3 then -(1 / 4 : ℚ) * P 0 3 0 l else 0
  let a2 : FPS4 := fun i j k l => if i = 0 ∧ j = 0 ∧ k = 0 ∧ l < 3 then (1 / 4 : ℚ) * P 0 0 3 l else 0
  let Q1 : FPS4 := fpsAdd
    (fpsAdd (fpsSmul 4 (mulMonom 3 0 0 0 a0)) (fpsSmul 2 (mulMonom 1 2 2 0 a0)))
    (fpsAdd
      (fpsAdd (fpsSmul (-4) (mulMonom 0 3 0 0 a1)) (fpsSmul 2 (mulMonom 2 1 2 0 a1)))
      (fpsAdd (fpsSmul 4 (mulMonom 0 0 3 0 a2)) (fpsSmul 2 (mulMonom 2 2 1 0 a2))))
  have hQ1 : InTjurinaF Q1 :=
    inTjurinaF_add (inTjurinaF_d0 a0) (inTjurinaF_add (inTjurinaF_d1 a1) (inTjurinaF_d2 a2))
  let R : FPS4 := fpsAdd P (fpsSmul (-1) Q1)
  apply inTjurinaF_of_sub hQ1
  -- Decompose R into its finite box sum (over i,j,k < 4, l < 3) plus the outside-box remainder.
  let B : FPS4 := fpsSumFin 4 (fun a => fpsSumFin 4 (fun b => fpsSumFin 4 (fun c => slice a b c R)))
  have hB_eval : ∀ i j k l, B i j k l = if i < 4 ∧ j < 4 ∧ k < 4 ∧ l < 3 then R i j k l else 0 := by
    intro i j k l
    have h1 := fpsSumFin_eval 4 (fun a => fpsSumFin 4 (fun b => fpsSumFin 4 (fun c => slice a b c R)))
      i j k l (fun a ha hne => by
        have hb := fpsSumFin_eval_j 4 (fun b => fpsSumFin 4 (fun c => slice a b c R)) i j k l
          (fun b hb hnej => by
            have hc := fpsSumFin_eval_k 4 (fun c => slice a b c R) i j k l
              (fun c _ hnek => by rw [slice_eval]; simp [hne.symm, hnej.symm, hnek.symm])
            by_cases hk4 : k < 4
            · rw [hc.1 hk4, slice_eval]; simp [hne.symm]
            · exact hc.2 (by omega))
        by_cases hj4 : j < 4
        · rw [hb.1 hj4]
          have hc := fpsSumFin_eval_k 4 (fun c => slice a j c R) i j k l
            (fun c _ hnek => by rw [slice_eval]; simp [hne.symm, hnek.symm])
          by_cases hk4 : k < 4
          · rw [hc.1 hk4, slice_eval]; simp [hne.symm]
          · exact hc.2 (by omega)
        · exact hb.2 (by omega))
    by_cases hi4 : i < 4
    · dsimp only [B]; rw [h1.1 hi4]
      have hb := fpsSumFin_eval_j 4 (fun b => fpsSumFin 4 (fun c => slice i b c R)) i j k l
        (fun b _ hnej => by
          have hc := fpsSumFin_eval_k 4 (fun c => slice i b c R) i j k l
            (fun c _ _ => by rw [slice_eval]; simp [hnej.symm])
          by_cases hk4 : k < 4
          · rw [hc.1 hk4, slice_eval]; simp [hnej.symm]
          · exact hc.2 (by omega))
      by_cases hj4 : j < 4
      · rw [hb.1 hj4]
        have hc := fpsSumFin_eval_k 4 (fun c => slice i j c R) i j k l
          (fun c _ hnek => by rw [slice_eval]; simp [hnek.symm])
        by_cases hk4 : k < 4
        · rw [hc.1 hk4, slice_eval]
          by_cases hl3 : l < 3
          · simp [hi4, hj4, hk4, hl3]
          · simp [hi4, hj4, hk4, hl3]
        · rw [hc.2 (by omega)]; simp [hk4]
      · rw [hb.2 (by omega)]; simp [hj4]
    · dsimp only [B]; rw [h1.2 (by omega)]; simp [hi4]
  have hR_zero_on : ∀ a b c l, a < 4 → b < 4 → c < 4 → l < 3 →
      ((a < 3 ∧ b < 3 ∧ c < 3 ∧ ¬ (a = 2 ∧ b = 2 ∧ c = 2)) ∨
        (a = 3 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 3 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 3)) →
      R a b c l = 0 := by
    intro a b c l ha hb hc hl hcase
    rcases hcase with ⟨ha3, hb3, hc3, hnot⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hproj := hP ⟨(⟨a, ha3⟩, ⟨b, hb3⟩, ⟨c, hc3⟩, ⟨l, hl⟩), hnot⟩
      unfold proj78 at hproj
      dsimp only at hproj
      dsimp only [R, Q1, fpsAdd, fpsSmul]
      by_cases h122 : a = 1 ∧ b = 2 ∧ c = 2
      · rcases h122 with ⟨rfl, rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl, rfl⟩] at hproj
        rw [mulMonom_neg (by omega), mulMonom_pos (by omega), mulMonom_neg (by omega),
            mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega)]
        dsimp only [a0]
        rw [Nat.sub_zero, if_pos ⟨rfl, rfl, rfl, hl⟩]
        calc
          P 1 2 2 l + -1 * (4 * 0 + 2 * (1 / 4 * P 3 0 0 l) + (-4 * 0 + 2 * 0 + (4 * 0 + 2 * 0)))
              = P 1 2 2 l - 1 / 2 * P 3 0 0 l := by ring
          _ = 0 := hproj
      · rw [if_neg h122] at hproj
        by_cases h212 : a = 2 ∧ b = 1 ∧ c = 2
        · rcases h212 with ⟨rfl, rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl, rfl⟩] at hproj
          rw [mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
              mulMonom_pos (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega)]
          dsimp only [a1]
          rw [Nat.sub_zero, if_pos ⟨rfl, rfl, rfl, hl⟩]
          calc
            P 2 1 2 l + -1 * (4 * 0 + 2 * 0 + (-4 * 0 + 2 * (-(1 / 4) * P 0 3 0 l) + (4 * 0 + 2 * 0)))
                = P 2 1 2 l + 1 / 2 * P 0 3 0 l := by ring
            _ = 0 := hproj
        · rw [if_neg h212] at hproj
          by_cases h221 : a = 2 ∧ b = 2 ∧ c = 1
          · rcases h221 with ⟨rfl, rfl, rfl⟩
            rw [if_pos ⟨rfl, rfl, rfl⟩] at hproj
            rw [mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
                mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_pos (by omega)]
            dsimp only [a2]
            rw [Nat.sub_zero, if_pos ⟨rfl, rfl, rfl, hl⟩]
            calc
              P 2 2 1 l + -1 * (4 * 0 + 2 * 0 + (-4 * 0 + 2 * 0 + (4 * 0 + 2 * (1 / 4 * P 0 0 3 l))))
                  = P 2 2 1 l - 1 / 2 * P 0 0 3 l := by ring
              _ = 0 := hproj
          · rw [if_neg h221] at hproj
            rw [mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
                mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega)]
            rw [hproj]; ring
    · dsimp only [R, Q1, fpsAdd, fpsSmul]
      rw [mulMonom_pos (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
          mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega)]
      dsimp only [a0]
      rw [if_pos (by omega), Nat.sub_zero]; ring
    · dsimp only [R, Q1, fpsAdd, fpsSmul]
      rw [mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_pos (by omega),
          mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega)]
      dsimp only [a1]
      rw [if_pos (by omega), Nat.sub_zero]; ring
    · dsimp only [R, Q1, fpsAdd, fpsSmul]
      rw [mulMonom_neg (by omega), mulMonom_neg (by omega), mulMonom_neg (by omega),
          mulMonom_neg (by omega), mulMonom_pos (by omega), mulMonom_neg (by omega)]
      dsimp only [a2]
      rw [if_pos (by omega), Nat.sub_zero]; ring
  have hB_in : InTjurinaF B := by
    apply inTjurinaF_fpsSumFin; intro a ha
    apply inTjurinaF_fpsSumFin; intro b hb
    apply inTjurinaF_fpsSumFin; intro c hc
    by_cases hzero : (a < 3 ∧ b < 3 ∧ c < 3 ∧ ¬ (a = 2 ∧ b = 2 ∧ c = 2)) ∨
        (a = 3 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 3 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 3)
    · have hs0 : slice a b c R = fpsZero := by
        funext i j k l
        rw [slice_eval]
        split_ifs with h
        · exact hR_zero_on a b c l ha hb hc h.2.2.2 hzero
        · rfl
      rw [hs0]; exact inTjurinaF_zero
    · by_cases h222 : a = 2 ∧ b = 2 ∧ c = 2
      · rcases h222 with ⟨rfl, rfl, rfl⟩
        exact inTjurinaF_u222 _
      · exact inTjurinaF_mulMonom_deg3_nonaxis a b c _ (by omega)
  apply inTjurinaF_of_sub hB_in
  apply inTjurinaF_outside_box
  intro i j k l hi hj hk hl
  unfold fpsAdd fpsSmul
  rw [hB_eval i j k l, if_pos ⟨hi, hj, hk, hl⟩]
  dsimp only [R, fpsAdd, fpsSmul]
  ring

private theorem part2_proof : Part2 := by
  refine ⟨fun P => ⟨proj78_inTjurinaF, inTjurinaF_of_proj78_zero⟩, ?_, ?_, ?_⟩
  · intro v
    refine ⟨fun i j k l =>
      if h : i < 3 ∧ j < 3 ∧ k < 3 ∧ l < 3 ∧ ¬ (i = 2 ∧ j = 2 ∧ k = 2) then
        v ⟨(⟨i, h.1⟩, ⟨j, h.2.1⟩, ⟨k, h.2.2.1⟩, ⟨l, h.2.2.2.1⟩), h.2.2.2.2⟩
      else 0, ?_⟩
    rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩, hnot⟩
    unfold proj78
    dsimp only
    have hgood : i < 3 ∧ j < 3 ∧ k < 3 ∧ l < 3 ∧ ¬ (i = 2 ∧ j = 2 ∧ k = 2) :=
      ⟨hi, hj, hk, hl, hnot⟩
    have h300 : ¬ (3 < 3 ∧ 0 < 3 ∧ 0 < 3 ∧ l < 3 ∧ ¬ (3 = 2 ∧ 0 = 2 ∧ 0 = 2)) := by omega
    have h030 : ¬ (0 < 3 ∧ 3 < 3 ∧ 0 < 3 ∧ l < 3 ∧ ¬ (0 = 2 ∧ 3 = 2 ∧ 0 = 2)) := by omega
    have h003 : ¬ (0 < 3 ∧ 0 < 3 ∧ 3 < 3 ∧ l < 3 ∧ ¬ (0 = 2 ∧ 0 = 2 ∧ 3 = 2)) := by omega
    by_cases h1 : i = 1 ∧ j = 2 ∧ k = 2
    · rcases h1 with ⟨rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl⟩, dif_pos hgood, dif_neg h300]; ring
    · rw [if_neg h1]
      by_cases h2 : i = 2 ∧ j = 1 ∧ k = 2
      · rcases h2 with ⟨rfl, rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl, rfl⟩, dif_pos hgood, dif_neg h030]; ring
      · rw [if_neg h2]
        by_cases h3 : i = 2 ∧ j = 2 ∧ k = 1
        · rcases h3 with ⟨rfl, rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl, rfl⟩, dif_pos hgood, dif_neg h003]; ring
        · rw [if_neg h3, dif_pos hgood]
  · have hm : monom 2 2 2 0 = mulMonom 2 2 2 0 (monom 0 0 0 0) := by
      funext i j k l
      unfold monom mulMonom
      by_cases h : i = 2 ∧ j = 2 ∧ k = 2 ∧ l = 0
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        split_ifs with h1 h2
        · exfalso; apply h; omega
        · rfl
        · rfl
    rw [hm]
    exact inTjurinaF_u222 (monom 0 0 0 0)
  · intro h
    have h0 := (part1_proof.2.2.1 (monom 2 2 2 0)).mp h
      (⟨2, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨0, by omega⟩)
    unfold proj81 monom at h0
    norm_num at h0

/-! ### Section 3: `Part3` (Gaussian elimination: no `ℚ`-linear injection `ℚ^81 → ℚ^78`) -/

private def sumVec {m : ℕ} : ℕ → (ℕ → (Fin m → ℚ)) → (Fin m → ℚ)
  | 0, _ => fun _ => 0
  | n + 1, F => fun i => sumVec n F i + F n i

private theorem lin_zero {m n : ℕ} {φ : (Fin m → ℚ) → (Fin n → ℚ)}
    (hsmul : ∀ c v x, φ (fun i => c * v i) x = c * φ v x) (x : Fin n) :
    φ (fun _ => 0) x = 0 := by
  have h := hsmul 0 (fun _ => 0) x
  have h0 : (fun _ : Fin m => (0 : ℚ) * (0 : ℚ)) = (fun _ : Fin m => (0 : ℚ)) := by
    funext _; ring
  rw [h0] at h
  rw [h]; ring

private theorem lin_sumVec {m n : ℕ} {φ : (Fin m → ℚ) → (Fin n → ℚ)}
    (hadd : ∀ v w x, φ (fun i => v i + w i) x = φ v x + φ w x)
    (hsmul : ∀ c v x, φ (fun i => c * v i) x = c * φ v x) :
    ∀ (k : ℕ) (F : ℕ → (Fin m → ℚ)) (x : Fin n),
      (∀ t, t < k → φ (F t) x = 0) → φ (sumVec k F) x = 0
  | 0, _, x, _ => lin_zero hsmul x
  | k + 1, F, x, h => by
    unfold sumVec
    rw [hadd, lin_sumVec hadd hsmul k F x (fun t ht => h t (Nat.lt_succ_of_lt ht)),
      h k (Nat.lt_succ_self k)]
    ring

private def eVec {m : ℕ} (i₀ : Fin m) : Fin m → ℚ :=
  fun i => if i = i₀ then 1 else 0

private def skipIdx {m : ℕ} (i₀ : Fin (m + 1)) (j : Fin m) : Fin (m + 1) :=
  if h : j.1 < i₀.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩

private theorem skipIdx_ne {m : ℕ} (i₀ : Fin (m + 1)) (j : Fin m) : skipIdx i₀ j ≠ i₀ := by
  unfold skipIdx
  split_ifs with h
  · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  · intro heq; have := congrArg Fin.val heq; dsimp at this; omega

private theorem skipIdx_inj {m : ℕ} (i₀ : Fin (m + 1)) {j1 j2 : Fin m}
    (h : skipIdx i₀ j1 = skipIdx i₀ j2) : j1 = j2 := by
  unfold skipIdx at h
  have hv := congrArg Fin.val h
  split_ifs at hv <;> apply Fin.ext <;> dsimp at hv <;> omega

private theorem no_lin_inj_gt :
    ∀ (n m : ℕ), n < m →
      ¬ ∃ φ : (Fin m → ℚ) → (Fin n → ℚ),
        (∀ v w x, φ (fun i => v i + w i) x = φ v x + φ w x) ∧
        (∀ c v x, φ (fun i => c * v i) x = c * φ v x) ∧
        (∀ v w, φ v = φ w → v = w)
  | 0, m, hm, ⟨φ, _, _, hinj⟩ => by
    have heq : φ (fun _ => 1) = φ (fun _ => 0) := funext fun x => Fin.elim0 x
    have h10 := congrFun (hinj _ _ heq) ⟨0, hm⟩
    norm_num at h10
  | n + 1, m, hm, ⟨φ, hadd, hsmul, hinj⟩ => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    let last : (Fin (m' + 1) → ℚ) → ℚ := fun v => φ v ⟨n, Nat.lt_succ_self n⟩
    by_cases hall : ∀ i : Fin (m' + 1), last (eVec i) = 0
    · -- Embed Fin m' → Fin (m' + 1) by appending 0; last coordinate vanishes everywhere.
      let emb : (Fin m' → ℚ) → (Fin (m' + 1) → ℚ) := fun v i =>
        if h : i.1 < m' then v ⟨i.1, h⟩ else 0
      have hemb_sum : ∀ v : Fin m' → ℚ,
          emb v = sumVec m' (fun t =>
            if h : t < m' then fun i => v ⟨t, h⟩ * eVec ⟨t, by omega⟩ i else fun _ => 0) := by
        intro v
        funext i
        have hstep : ∀ k (hk : k ≤ m'),
            sumVec k (fun t =>
              if h : t < m' then fun j => v ⟨t, h⟩ * eVec ⟨t, by omega⟩ j else fun _ => 0) i =
            if h : i.1 < k then v ⟨i.1, by omega⟩ else 0 := by
          intro k hk
          induction k with
          | zero => simp [sumVec]
          | succ k ih =>
            unfold sumVec
            rw [ih (by omega)]
            have hk' : k < m' := by omega
            simp only [hk', ↓reduceDIte, eVec]
            by_cases hik : i.1 < k
            · have hne : i ≠ ⟨k, by omega⟩ := fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
              have hik1 : i.1 < k + 1 := by omega
              simp only [hik, hik1, hne, ↓reduceDIte, ↓reduceIte]; ring
            · by_cases heq : i.1 = k
              · have hieq : i = ⟨k, by omega⟩ := Fin.ext heq
                have hik1 : i.1 < k + 1 := by omega
                rw [dif_neg hik, dif_pos hik1, if_pos hieq]
                have hv : v ⟨k, hk'⟩ = v ⟨i.1, by omega⟩ := congrArg v (Fin.ext heq.symm)
                rw [hv]; ring
              · have hne : i ≠ ⟨k, by omega⟩ := fun h => heq (congrArg Fin.val h)
                have hik1 : ¬ i.1 < k + 1 := by omega
                rw [dif_neg hik, dif_neg hik1, if_neg hne]; ring
        unfold emb
        exact (hstep m' (le_refl m')).symm
      have hlast0 : ∀ v : Fin m' → ℚ, last (emb v) = 0 := by
        intro v
        unfold last
        rw [hemb_sum v]
        apply lin_sumVec hadd hsmul
        intro t ht
        simp only [ht, ↓reduceDIte]
        rw [hsmul]
        change v ⟨t, ht⟩ * last (eVec ⟨t, by omega⟩) = 0
        rw [hall ⟨t, by omega⟩]; ring
      apply no_lin_inj_gt n m' (by omega)
      refine ⟨fun v x => φ (emb v) ⟨x.1, by omega⟩, ?_, ?_, ?_⟩
      · intro v w x
        have heq : emb (fun i => v i + w i) = fun j => emb v j + emb w j := by
          funext j; unfold emb; split_ifs <;> ring
        dsimp only
        rw [heq, hadd]
      · intro c v x
        have heq : emb (fun i => c * v i) = fun j => c * emb v j := by
          funext j; unfold emb; split_ifs <;> ring
        dsimp only
        rw [heq, hsmul]
      · intro v w hvw
        have hfull : φ (emb v) = φ (emb w) := by
          funext x
          by_cases hx : x.1 < n
          · exact congrFun hvw ⟨x.1, hx⟩
          · have hxn : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := x.2; omega)
            rw [hxn]
            exact (hlast0 v).trans (hlast0 w).symm
        have hemb := hinj _ _ hfull
        funext j
        have hj := congrFun hemb ⟨j.1, by omega⟩
        unfold emb at hj
        simp only [j.2, ↓reduceDIte] at hj
        exact hj
    · -- There exists i₀ with c = last (eVec i₀) ≠ 0; eliminate the last coordinate.
      have hex : ∃ i₀ : Fin (m' + 1), last (eVec i₀) ≠ 0 := by
        have haux : ∀ k (hk : k ≤ m' + 1),
            (∃ i : Fin (m' + 1), i.1 < k ∧ last (eVec i) ≠ 0) ∨
            (∀ i : Fin (m' + 1), i.1 < k → last (eVec i) = 0) := by
          intro k hk
          induction k with
          | zero => exact Or.inr fun i hi => by omega
          | succ k ih =>
            rcases ih (by omega) with ⟨i, hi, hne⟩ | hzero
            · exact Or.inl ⟨i, by omega, hne⟩
            · by_cases hk0 : last (eVec ⟨k, hk⟩) = 0
              · right
                intro i hi
                by_cases hik : i.1 < k
                · exact hzero i hik
                · have : i = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
                  rw [this]; exact hk0
              · exact Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hk0⟩
        rcases haux (m' + 1) (le_refl _) with ⟨i₀, _, hne⟩ | hzero
        · exact ⟨i₀, hne⟩
        · exact False.elim (hall fun i => hzero i i.2)
      rcases hex with ⟨i₀, hc⟩
      let c : ℚ := last (eVec i₀)
      let wVec : Fin m' → (Fin (m' + 1) → ℚ) := fun j i =>
        eVec (skipIdx i₀ j) i + (-(last (eVec (skipIdx i₀ j)) / c)) * eVec i₀ i
      have hw_last : ∀ j : Fin m', last (wVec j) = 0 := by
        intro j
        unfold last wVec
        rw [hadd, hsmul]
        change last (eVec (skipIdx i₀ j)) + -(last (eVec (skipIdx i₀ j)) / c) * c = 0
        have hdiv : (last (eVec (skipIdx i₀ j)) / c) * c = last (eVec (skipIdx i₀ j)) :=
          div_mul_cancel₀ _ hc
        calc
          last (eVec (skipIdx i₀ j)) + -(last (eVec (skipIdx i₀ j)) / c) * c
              = last (eVec (skipIdx i₀ j)) - (last (eVec (skipIdx i₀ j)) / c) * c := by ring
          _ = 0 := by rw [hdiv]; ring
      let emb : (Fin m' → ℚ) → (Fin (m' + 1) → ℚ) := fun v =>
        sumVec m' (fun t => if h : t < m' then fun i => v ⟨t, h⟩ * wVec ⟨t, h⟩ i else fun _ => 0)
      have hemb_add : ∀ v w, emb (fun j => v j + w j) = fun i => emb v i + emb w i := by
        intro v w
        have hstep : ∀ k (hk : k ≤ m') i,
            sumVec k (fun t => if h : t < m' then fun i => (v ⟨t, h⟩ + w ⟨t, h⟩) * wVec ⟨t, h⟩ i else fun _ => 0) i =
            sumVec k (fun t => if h : t < m' then fun i => v ⟨t, h⟩ * wVec ⟨t, h⟩ i else fun _ => 0) i +
            sumVec k (fun t => if h : t < m' then fun i => w ⟨t, h⟩ * wVec ⟨t, h⟩ i else fun _ => 0) i := by
          intro k hk i
          induction k with
          | zero => simp [sumVec]
          | succ k ih =>
            unfold sumVec
            rw [ih (by omega)]
            have hk' : k < m' := by omega
            simp only [hk', ↓reduceDIte]
            ring
        funext i; exact hstep m' (le_refl m') i
      have hemb_smul : ∀ r v, emb (fun j => r * v j) = fun i => r * emb v i := by
        intro r v
        have hstep : ∀ k (hk : k ≤ m') i,
            sumVec k (fun t => if h : t < m' then fun i => (r * v ⟨t, h⟩) * wVec ⟨t, h⟩ i else fun _ => 0) i =
            r * sumVec k (fun t => if h : t < m' then fun i => v ⟨t, h⟩ * wVec ⟨t, h⟩ i else fun _ => 0) i := by
          intro k hk i
          induction k with
          | zero => simp [sumVec]
          | succ k ih =>
            unfold sumVec
            rw [ih (by omega)]
            have hk' : k < m' := by omega
            simp only [hk', ↓reduceDIte]
            ring
        funext i; exact hstep m' (le_refl m') i
      have hemb_coord : ∀ v (j : Fin m'), emb v (skipIdx i₀ j) = v j := by
        intro v j
        have hstep : ∀ k (hk : k ≤ m'),
            sumVec k (fun t => if h : t < m' then fun i => v ⟨t, h⟩ * wVec ⟨t, h⟩ i else fun _ => 0)
              (skipIdx i₀ j) = if j.1 < k then v j else 0 := by
          intro k hk
          induction k with
          | zero => simp [sumVec]
          | succ k ih =>
            unfold sumVec
            rw [ih (by omega)]
            have hk' : k < m' := by omega
            simp only [hk', ↓reduceDIte]
            have hne0 : skipIdx i₀ j ≠ i₀ := skipIdx_ne i₀ j
            unfold wVec eVec
            simp only [hne0, ↓reduceIte]
            by_cases hjk : j.1 < k
            · have hne : skipIdx i₀ j ≠ skipIdx i₀ ⟨k, hk'⟩ := fun h => by
                have := congrArg Fin.val (skipIdx_inj i₀ h); dsimp at this; omega
              have hjk1 : j.1 < k + 1 := by omega
              simp only [hjk, hjk1, hne, ↓reduceIte]; ring
            · by_cases heq : j.1 = k
              · have hjeq : j = ⟨k, hk'⟩ := Fin.ext heq
                have hjk1 : j.1 < k + 1 := by omega
                rw [if_neg hjk, if_pos hjk1, hjeq, if_pos rfl]; ring
              · have hne : skipIdx i₀ j ≠ skipIdx i₀ ⟨k, hk'⟩ := fun h => by
                  have := congrArg Fin.val (skipIdx_inj i₀ h); dsimp at this; omega
                have hjk1 : ¬ j.1 < k + 1 := by omega
                simp only [hjk, hjk1, hne, ↓reduceIte]; ring
        have h := hstep m' (le_refl m')
        simp only [j.2, ↓reduceIte] at h
        exact h
      have hlast0 : ∀ v : Fin m' → ℚ, last (emb v) = 0 := by
        intro v
        unfold last emb
        apply lin_sumVec hadd hsmul
        intro t ht
        simp only [ht, ↓reduceDIte]
        rw [hsmul]
        change v ⟨t, ht⟩ * last (wVec ⟨t, ht⟩) = 0
        rw [hw_last ⟨t, ht⟩]; ring
      apply no_lin_inj_gt n m' (by omega)
      refine ⟨fun v x => φ (emb v) ⟨x.1, by omega⟩, ?_, ?_, ?_⟩
      · intro v w x; dsimp only; rw [hemb_add, hadd]
      · intro r v x; dsimp only; rw [hemb_smul, hsmul]
      · intro v w hvw
        have hfull : φ (emb v) = φ (emb w) := by
          funext x
          by_cases hx : x.1 < n
          · exact congrFun hvw ⟨x.1, hx⟩
          · have hxn : x = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := x.2; omega)
            rw [hxn]
            exact (hlast0 v).trans (hlast0 w).symm
        have hemb := hinj _ _ hfull
        funext j
        calc
          v j = emb v (skipIdx i₀ j) := (hemb_coord v j).symm
          _ = emb w (skipIdx i₀ j) := congrFun hemb (skipIdx i₀ j)
          _ = w j := hemb_coord w j

private def idx81ToFin (idx : Idx81) : Fin 81 :=
  ⟨27 * idx.1.1 + 9 * idx.2.1.1 + 3 * idx.2.2.1.1 + idx.2.2.2.1,
   by have := idx.1.2; have := idx.2.1.2; have := idx.2.2.1.2; have := idx.2.2.2.2; omega⟩

private def finToIdx81 (n : Fin 81) : Idx81 :=
  (⟨n.1 / 27, by have := n.2; omega⟩,
   ⟨(n.1 % 27) / 9, by omega⟩,
   ⟨(n.1 % 9) / 3, by omega⟩,
   ⟨n.1 % 3, by omega⟩)

private theorem idx81ToFin_left (idx : Idx81) : finToIdx81 (idx81ToFin idx) = idx := by
  rcases idx with ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩
  unfold finToIdx81 idx81ToFin
  refine Prod.ext (Fin.ext (by dsimp; omega))
    (Prod.ext (Fin.ext (by dsimp; omega))
      (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))))

private theorem idx81ToFin_right (n : Fin 81) : idx81ToFin (finToIdx81 n) = n := by
  unfold idx81ToFin finToIdx81
  apply Fin.ext; dsimp; have := n.2; omega

private def idx78ToFin (x : Idx78) : Fin 78 :=
  ⟨27 * x.1.1.1 + 9 * x.1.2.1.1 + 3 * x.1.2.2.1.1 + x.1.2.2.2.1,
   by
     have h1 := x.1.1.2; have h2 := x.1.2.1.2; have h3 := x.1.2.2.1.2; have h4 := x.1.2.2.2.2
     have hnot := x.2
     omega⟩

private def finToIdx78 (n : Fin 78) : Idx78 :=
  ⟨(⟨n.1 / 27, by have := n.2; omega⟩,
    ⟨(n.1 % 27) / 9, by omega⟩,
    ⟨(n.1 % 9) / 3, by omega⟩,
    ⟨n.1 % 3, by omega⟩),
   by have := n.2; dsimp; omega⟩

private theorem idx78ToFin_left (x : Idx78) : finToIdx78 (idx78ToFin x) = x := by
  rcases x with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩, hnot⟩
  apply Subtype.ext
  unfold finToIdx78 idx78ToFin
  refine Prod.ext (Fin.ext (by dsimp; omega))
    (Prod.ext (Fin.ext (by dsimp; omega))
      (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))))

private theorem idx78ToFin_right (n : Fin 78) : idx78ToFin (finToIdx78 n) = n := by
  unfold idx78ToFin finToIdx78
  apply Fin.ext; dsimp; have := n.2; omega

private theorem part3_proof : Part3 := by
  rintro ⟨φ, ψ, hadd, hsmul, hψφ, _⟩
  apply no_lin_inj_gt 78 81 (by omega)
  refine ⟨fun v y => φ (fun idx => v (idx81ToFin idx)) (finToIdx78 y), ?_, ?_, ?_⟩
  · intro v w y
    exact hadd (fun idx => v (idx81ToFin idx)) (fun idx => w (idx81ToFin idx)) (finToIdx78 y)
  · intro c v y
    exact hsmul c (fun idx => v (idx81ToFin idx)) (finToIdx78 y)
  · intro v w hvw
    have hφ : φ (fun idx => v (idx81ToFin idx)) = φ (fun idx => w (idx81ToFin idx)) := by
      funext x
      have hx := congrFun hvw (idx78ToFin x)
      dsimp only at hx
      rw [idx78ToFin_left] at hx
      exact hx
    have hidx := congrArg ψ hφ
    rw [hψφ, hψφ] at hidx
    funext n
    have hn := congrFun hidx (finToIdx81 n)
    rw [idx81ToFin_right] at hn
    exact hn

/-! ### Section 4: `Part4` (Samuel prime-lifting theorem) -/

private theorem flr_add_zero (L : FilteredLocalRing) (a : L.A) : L.add a L.zero = a := by
  rw [L.add_comm, L.zero_add]

private theorem flr_mul_zero (L : FilteredLocalRing) (a : L.A) : L.mul a L.zero = L.zero := by
  have h : L.add (L.mul a L.zero) (L.mul a L.zero) = L.add (L.mul a L.zero) L.zero := by
    rw [← L.left_distrib, L.zero_add, flr_add_zero]
  have h1 := congrArg (fun x => L.add (L.neg (L.mul a L.zero)) x) h
  rw [← L.add_assoc, ← L.add_assoc, L.add_comm (L.neg _), L.add_neg, L.zero_add, L.zero_add] at h1
  exact h1

private theorem flr_max_order (P : ℕ → Prop) (h0 : P 0) :
    ∀ k : ℕ, ¬ P k → ∃ d : ℕ, P d ∧ ¬ P (d + 1)
  | 0, h => False.elim (h h0)
  | k + 1, hk => by
    by_cases hPk : P k
    · exact ⟨k, hPk, hk⟩
    · exact flr_max_order P h0 k hPk

private theorem part4_proof : Part4 := by
  intro L a d hprime b c ⟨t, hbc⟩
  by_cases hb : ∃ q, b = L.mul a q
  · exact Or.inl hb
  · by_cases hc : ∃ q, c = L.mul a q
    · exact Or.inr hc
    · exfalso
      have hnb : ¬ ∀ k, ∃ q r, b = L.add (L.mul a q) r ∧ L.inPow k r :=
        fun hall => hb (L.krull_principal a b hall)
      have hnc : ¬ ∀ k, ∃ q r, c = L.add (L.mul a q) r ∧ L.inPow k r :=
        fun hall => hc (L.krull_principal a c hall)
      have hex_k1 : ∃ k1, ¬ ∃ q r, b = L.add (L.mul a q) r ∧ L.inPow k1 r :=
        Classical.not_forall.mp hnb
      have hex_k2 : ∃ k2, ¬ ∃ q r, c = L.add (L.mul a q) r ∧ L.inPow k2 r :=
        Classical.not_forall.mp hnc
      rcases hex_k1 with ⟨k1, hk1⟩
      rcases hex_k2 with ⟨k2, hk2⟩
      have hb0 : ∃ q r, b = L.add (L.mul a q) r ∧ L.inPow 0 r :=
        ⟨L.zero, b, by rw [flr_mul_zero, L.zero_add], L.inPow_zero b⟩
      have hc0 : ∃ q r, c = L.add (L.mul a q) r ∧ L.inPow 0 r :=
        ⟨L.zero, c, by rw [flr_mul_zero, L.zero_add], L.inPow_zero c⟩
      rcases flr_max_order (fun k => ∃ q r, b = L.add (L.mul a q) r ∧ L.inPow k r) hb0 k1 hk1 with
        ⟨d1, ⟨q1, r1, hbr1, hr1⟩, hmax1⟩
      rcases flr_max_order (fun k => ∃ q r, c = L.add (L.mul a q) r ∧ L.inPow k r) hc0 k2 hk2 with
        ⟨d2, ⟨q2, r2, hcr2, hr2⟩, hmax2⟩
      -- Show r1 * r2 ∈ (a) + m^{d1 + d2 + 1} (in fact r1 * r2 ∈ (a))
      have hmul_neg : ∀ x y, L.mul x (L.neg y) = L.neg (L.mul x y) := by
        intro x y
        have h1 : L.add (L.mul x y) (L.mul x (L.neg y)) = L.zero := by
          rw [← L.left_distrib, L.add_neg, flr_mul_zero]
        have h2 := congrArg (fun z => L.add (L.neg (L.mul x y)) z) h1
        rw [← L.add_assoc, L.add_comm (L.neg _), L.add_neg, L.zero_add, flr_add_zero] at h2
        exact h2
      have hright_distrib : ∀ x y z, L.mul (L.add x y) z = L.add (L.mul x z) (L.mul y z) := by
        intro x y z; rw [L.mul_comm, L.left_distrib, L.mul_comm z x, L.mul_comm z y]
      have hneg_add : ∀ x y, L.neg (L.add x y) = L.add (L.neg x) (L.neg y) := by
        intro x y
        have h1 : L.add (L.add x y) (L.add (L.neg x) (L.neg y)) = L.zero := by
          rw [L.add_assoc, ← L.add_assoc y, L.add_comm y (L.neg x), L.add_assoc (L.neg x),
            L.add_neg, flr_add_zero, L.add_neg]
        have h2 := congrArg (fun z => L.add (L.neg (L.add x y)) z) h1
        rw [← L.add_assoc, L.add_comm (L.neg _), L.add_neg, L.zero_add, flr_add_zero] at h2
        exact h2.symm
      have hr1_eq : r1 = L.add b (L.neg (L.mul a q1)) := by
        rw [hbr1, L.add_comm (L.mul a q1), L.add_assoc, L.add_neg, flr_add_zero]
      have hr2_eq : r2 = L.add c (L.neg (L.mul a q2)) := by
        rw [hcr2, L.add_comm (L.mul a q2), L.add_assoc, L.add_neg, flr_add_zero]
      have hr1r2 : ∃ t', L.mul r1 r2 = L.mul a t' := by
        refine ⟨L.add (L.add t (L.neg (L.mul q2 b)))
          (L.add (L.neg (L.mul q1 c)) (L.mul q1 (L.mul a q2))), ?_⟩
        rw [hr1_eq, hr2_eq, L.left_distrib, hright_distrib, hright_distrib, hbc]
        rw [L.left_distrib, L.left_distrib, L.left_distrib]
        have h1 : L.mul b (L.neg (L.mul a q2)) = L.neg (L.mul a (L.mul q2 b)) := by
          rw [hmul_neg, L.mul_comm b, L.mul_assoc]
        have h2 : L.mul (L.neg (L.mul a q1)) c = L.neg (L.mul a (L.mul q1 c)) := by
          rw [L.mul_comm, hmul_neg, L.mul_comm c, L.mul_assoc]
        have h3 : L.mul (L.neg (L.mul a q1)) (L.neg (L.mul a q2)) =
            L.mul a (L.mul q1 (L.mul a q2)) := by
          rw [hmul_neg, L.mul_comm, hmul_neg, L.mul_comm (L.mul a q2)]
          have hnn : ∀ z, L.neg (L.neg z) = z := by
            intro z
            have hz : L.add (L.neg z) z = L.zero := by rw [L.add_comm, L.add_neg]
            have hz2 := congrArg (fun w => L.add (L.neg (L.neg z)) w) hz
            rw [← L.add_assoc, L.add_comm (L.neg (L.neg z)), L.add_neg, L.zero_add, flr_add_zero] at hz2
            exact hz2.symm
          rw [hnn, L.mul_assoc]
        rw [h1, h2, h3, hmul_neg, hmul_neg]
        -- Reassociate: (a*t + -(a*(q1*c))) + (-(a*(q2*b)) + a*(q1*(a*q2)))
        -- vs (a*t + -(a*(q2*b))) + (-(a*(q1*c)) + a*(q1*(a*q2)))
        rw [L.add_assoc, ← L.add_assoc (L.neg (L.mul a (L.mul q1 c))),
          L.add_comm (L.neg (L.mul a (L.mul q1 c))) (L.neg (L.mul a (L.mul q2 b))),
          L.add_assoc (L.neg (L.mul a (L.mul q2 b))), ← L.add_assoc]
      rcases hr1r2 with ⟨t', ht'⟩
      have hstep := hprime.2.2 d1 d2 r1 r2 hr1 hr2
        ⟨t', L.zero, by rw [ht', flr_add_zero], L.zero_inPow (d1 + d2 + 1)⟩
      rcases hstep with ⟨s, r, hr, hrin⟩ | ⟨s, r, hr, hrin⟩
      · apply hmax1
        refine ⟨L.add q1 s, r, ?_, hrin⟩
        rw [hbr1, hr, L.left_distrib, L.add_assoc]
      · apply hmax2
        refine ⟨L.add q2 s, r, ?_, hrin⟩
        rw [hcr2, hr, L.left_distrib, L.add_assoc]

end OMA.P_mo_115633

theorem OMA.solution : type_of% @OMA.S_mo_115633.main :=
  ⟨OMA.P_mo_115633.part1_proof,
   OMA.P_mo_115633.part2_proof,
   OMA.P_mo_115633.part3_proof,
   OMA.P_mo_115633.part4_proof⟩
