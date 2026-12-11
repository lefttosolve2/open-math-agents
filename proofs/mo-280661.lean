import OMAStatements.S_mo_280661

namespace OMA.P_mo_280661

open OMA.S_mo_280661

/-! ### Part 1: Koszul signs and Décalage equivalence -/

private theorem koszulSign_add (a b : Int) :
    koszulSign (a + b) = koszulSign a * koszulSign b := by
  unfold koszulSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
  · have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega
    simp [ha, hb, hab]

private theorem koszulSign_add_one (a : Int) :
    koszulSign (a + 1) = -koszulSign a := by
  unfold koszulSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha
  · have h1 : (a + 1) % 2 = 1 := by omega
    simp [ha, h1]
  · have h1 : (a + 1) % 2 = 0 := by omega
    simp [ha, h1]

private theorem koszulSign_sq (a : Int) :
    koszulSign a * koszulSign a = 1 := by
  unfold koszulSign
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha <;> simp [ha]

private theorem koszulSign_smul_cancel (G : GradedMod) (a : Int) (x y : G.M)
    (h : G.smul (koszulSign a) x = G.smul (koszulSign a) y) : x = y := by
  have h1 := congrArg (G.smul (koszulSign a)) h
  rw [G.smul_assoc, G.smul_assoc, koszulSign_sq, G.one_smul, G.one_smul] at h1
  exact h1

private theorem decalage_skew_iff (G : GradedMod) (op : GradedOp G) :
    IsShiftedSkew op ↔ IsDecalageSym op := by
  constructor
  · intro h x y
    unfold decalageBracket
    rw [h x y, G.smul_assoc, G.smul_assoc]
    congr 1
    have h1 : (G.deg x + 1) * (G.deg y + 1) = G.deg x * G.deg y + G.deg x + G.deg y + 1 := by
      have : (G.deg x + 1) * (G.deg y + 1) = G.deg x * G.deg y + G.deg x * 1 + 1 * G.deg y + 1 * 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      omega
    rw [h1, koszulSign_add_one, koszulSign_add, koszulSign_add, Int.neg_neg,
      Int.mul_comm (koszulSign (G.deg x)),
      Int.mul_assoc (koszulSign (G.deg x * G.deg y) * koszulSign (G.deg x)),
      Int.mul_comm (koszulSign (G.deg y)) (koszulSign (G.deg x)),
      ← Int.mul_assoc (koszulSign (G.deg x * G.deg y) * koszulSign (G.deg x)),
      Int.mul_assoc (koszulSign (G.deg x * G.deg y)) (koszulSign (G.deg x)) (koszulSign (G.deg x)),
      koszulSign_sq, Int.mul_one]
  · intro h x y
    have hxy := h x y
    unfold decalageBracket at hxy
    rw [G.smul_assoc] at hxy
    apply koszulSign_smul_cancel G (G.deg x)
    rw [hxy, G.smul_assoc]
    congr 1
    have h1 : (G.deg x + 1) * (G.deg y + 1) = G.deg x * G.deg y + G.deg x + G.deg y + 1 := by
      have : (G.deg x + 1) * (G.deg y + 1) = G.deg x * G.deg y + G.deg x * 1 + 1 * G.deg y + 1 * 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
      omega
    rw [h1, koszulSign_add_one, koszulSign_add, koszulSign_add, Int.neg_neg,
      Int.mul_comm (koszulSign (G.deg x)),
      Int.mul_assoc (koszulSign (G.deg x * G.deg y) * koszulSign (G.deg x)),
      Int.mul_comm (koszulSign (G.deg y)) (koszulSign (G.deg x)),
      ← Int.mul_assoc (koszulSign (G.deg x * G.deg y) * koszulSign (G.deg x)),
      Int.mul_assoc (koszulSign (G.deg x * G.deg y)) (koszulSign (G.deg x)) (koszulSign (G.deg x)),
      koszulSign_sq, Int.mul_one]

private theorem decalage_jacobi_iff (G : GradedMod) (op : GradedOp G) :
    IsShiftedJacobi op ↔ IsDecalageJacobi op := by
  have hLHS : ∀ x y z : G.M,
      decalageBracket op x (decalageBracket op y z) =
        G.smul (koszulSign (G.deg x) * koszulSign (G.deg y)) (op.br x (op.br y z)) := by
    intro x y z
    simp only [decalageBracket, op.br_smul_right, G.smul_assoc]
  have hT1 : ∀ x y z : G.M,
      G.smul (koszulSign (G.deg x + 1)) (decalageBracket op (decalageBracket op x y) z) =
        G.smul (koszulSign (G.deg x) * koszulSign (G.deg y)) (op.br (op.br x y) z) := by
    intro x y z
    simp only [decalageBracket, G.deg_smul, op.deg_br, op.br_smul_left, G.smul_assoc]
    congr 1
    rw [koszulSign_add_one, koszulSign_add_one, koszulSign_add, Int.neg_mul, Int.neg_mul,
      Int.mul_neg, Int.neg_neg,
      Int.mul_comm (koszulSign (G.deg x) * koszulSign (G.deg y)) (koszulSign (G.deg x)),
      ← Int.mul_assoc, koszulSign_sq, Int.one_mul]
  have hT2 : ∀ x y z : G.M,
      G.smul (koszulSign ((G.deg x + 1) * (G.deg y + 1)))
        (decalageBracket op y (decalageBracket op x z)) =
        G.smul (koszulSign (G.deg x) * koszulSign (G.deg y))
          (G.smul (koszulSign ((G.deg x + 1) * (G.deg y + 1))) (op.br y (op.br x z))) := by
    intro x y z
    simp only [decalageBracket, op.br_smul_right, G.smul_assoc]
    congr 1
    rw [Int.mul_comm (koszulSign (G.deg y)) (koszulSign (G.deg x)),
      Int.mul_comm (koszulSign ((G.deg x + 1) * (G.deg y + 1)))]
  constructor
  · intro h x y z
    rw [hLHS, hT1, hT2, ← G.smul_add, h x y z]
  · intro h x y z
    have hxyz := h x y z
    rw [hLHS, hT1, hT2, ← G.smul_add, ← koszulSign_add] at hxyz
    exact koszulSign_smul_cancel G (G.deg x + G.deg y) _ _ hxyz

private theorem decalage_leibniz_iff (G : GradedMod) (op : GradedOp G) :
    IsShiftedLeibniz op ↔ IsDecalageLeibniz op := by
  have hL : ∀ x y : G.M,
      G.smul (koszulSign (G.deg x + 1)) (op.d (op.br x y)) =
        G.neg (op.d (decalageBracket op x y)) := by
    intro x y
    simp only [decalageBracket, op.d_smul, ← G.neg_one_smul, G.smul_assoc, koszulSign_add_one]
    congr 1
    omega
  have hR : ∀ x y : G.M,
      G.smul (koszulSign (G.deg x + 1))
        (G.add (op.br (op.d x) y)
          (G.smul (koszulSign (G.deg x + 1)) (op.br x (op.d y)))) =
      G.add (decalageBracket op (op.d x) y)
        (G.smul (koszulSign (G.deg x)) (decalageBracket op x (op.d y))) := by
    intro x y
    simp only [decalageBracket, op.deg_d, G.smul_add, G.smul_assoc, koszulSign_sq]
  constructor
  · intro h x y
    rw [← hL, ← hR, h x y]
  · intro h x y
    have hxy := h x y
    rw [← hL, ← hR] at hxy
    exact koszulSign_smul_cancel G (G.deg x + 1) _ _ hxy

/-! ### Part 2: Čech cohomology of `T_{ℙ¹} = 𝒪(2)` and `𝒪(-2)` -/

private theorem ker_cechDiff_O2 (p₀ p₁ : LaurentPoly) :
    (InO_U0 p₀ ∧ InO_U1 2 p₁ ∧ cechDiff p₀ p₁ = fun _ => 0) ↔
    (p₀ = p₁ ∧ ∀ k : Int, k < 0 ∨ 2 < k → p₀ k = 0) := by
  constructor
  · rintro ⟨⟨_, h0⟩, ⟨_, h1⟩, hdiff⟩
    have heq : p₀ = p₁ := by
      funext k
      have hk : p₁ k - p₀ k = 0 := congrFun hdiff k
      omega
    refine ⟨heq, fun k hk => ?_⟩
    rcases hk with hlt | hgt
    · exact h0 k hlt
    · rw [heq]; exact h1 k hgt
  · rintro ⟨heq, hsupp⟩
    subst heq
    have hfin : IsLaurent p₀ := ⟨2, fun k hk => hsupp k (by omega)⟩
    refine ⟨⟨hfin, fun k hk => hsupp k (Or.inl hk)⟩,
      ⟨hfin, fun k hk => hsupp k (Or.inr hk)⟩, ?_⟩
    funext k
    simp [cechDiff]

private theorem surj_cechDiff_O2 (f : LaurentPoly) (hf : IsLaurent f) :
    ∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 2 p₁ ∧ cechDiff p₀ p₁ = f := by
  rcases hf with ⟨N, hN⟩
  let p₀ : LaurentPoly := fun k => if 0 ≤ k then -f k else 0
  let p₁ : LaurentPoly := fun k => if k < 0 then f k else 0
  have hp0 : InO_U0 p₀ :=
    ⟨⟨N, fun k hk => by
      dsimp only [p₀]
      split
      · rw [hN k hk]; rfl
      · rfl⟩,
     fun k hk => by dsimp only [p₀]; rw [if_neg (by omega)]⟩
  have hp1 : InO_U1 2 p₁ :=
    ⟨⟨N, fun k hk => by
      dsimp only [p₁]
      split
      · exact hN k hk
      · rfl⟩,
     fun k hk => by dsimp only [p₁]; rw [if_neg (by omega)]⟩
  refine ⟨p₀, p₁, hp0, hp1, ?_⟩
  funext k
  dsimp only [cechDiff, p₀, p₁]
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, if_neg (by omega)]; omega
  · rw [if_neg hk, if_pos (by omega)]; omega

private theorem im_cechDiff_Om2 (f : LaurentPoly) (hf : IsLaurent f) :
    (∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 (-2) p₁ ∧ cechDiff p₀ p₁ = f) ↔ f (-1) = 0 := by
  constructor
  · rintro ⟨p₀, p₁, ⟨_, h0⟩, ⟨_, h1⟩, hdiff⟩
    have h := congrFun hdiff (-1)
    dsimp only [cechDiff] at h
    rw [h0 (-1) (by omega), h1 (-1) (by omega)] at h
    omega
  · intro hres
    rcases hf with ⟨N, hN⟩
    let p₀ : LaurentPoly := fun k => if 0 ≤ k then -f k else 0
    let p₁ : LaurentPoly := fun k => if k ≤ -2 then f k else 0
    have hp0 : InO_U0 p₀ :=
      ⟨⟨N, fun k hk => by
        dsimp only [p₀]
        split
        · rw [hN k hk]; rfl
        · rfl⟩,
       fun k hk => by dsimp only [p₀]; rw [if_neg (by omega)]⟩
    have hp1 : InO_U1 (-2) p₁ :=
      ⟨⟨N, fun k hk => by
        dsimp only [p₁]
        split
        · exact hN k hk
        · rfl⟩,
       fun k hk => by dsimp only [p₁]; rw [if_neg (by omega)]⟩
    refine ⟨p₀, p₁, hp0, hp1, ?_⟩
    funext k
    dsimp only [cechDiff, p₀, p₁]
    by_cases hk0 : 0 ≤ k
    · rw [if_pos hk0, if_neg (by omega)]; omega
    · by_cases hk2 : k ≤ -2
      · rw [if_neg hk0, if_pos hk2]; omega
      · have hkm1 : k = -1 := by omega
        rw [if_neg hk0, if_neg hk2, hkm1, hres]; rfl

private theorem atiyahP1_nontrivial :
    IsLaurent atiyahP1 ∧
      ¬∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 (-2) p₁ ∧ cechDiff p₀ p₁ = atiyahP1 := by
  have hfin : IsLaurent atiyahP1 :=
    ⟨1, fun k hk => by dsimp only [atiyahP1]; rw [if_neg (by omega)]⟩
  refine ⟨hfin, ?_⟩
  intro h
  have h0 := (im_cechDiff_Om2 atiyahP1 hfin).mp h
  simp [atiyahP1] at h0

/-! ### Part 3: Explicit Čech dg-Lie bracket on `T_{ℙ¹}[-1]` -/

private theorem intSum_zero (lo : Int) (len : Nat) (f : Int → Int)
    (h : ∀ i : Nat, i < len → f (lo + i) = 0) : intSum lo len f = 0 := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

private theorem mul01_isLaurent (p q : Cech0P1) : IsLaurent (mul01 p q) := by
  rcases q.p1_supp.1 with ⟨N, hN⟩
  refine ⟨p.deg0 + N, fun k hk => ?_⟩
  dsimp only [mul01]
  apply intSum_zero
  intro i hi
  have hgt : N < (k - (0 + (i : Int))).natAbs := by omega
  rw [hN _ hgt, Int.mul_zero]

private theorem cechBracketP1_props (p q : Cech0P1) :
    IsLaurent (cechBracketP1 p q) ∧ cechBracketP1 p q = cechBracketP1 q p := by
  constructor
  · rcases mul01_isLaurent p q with ⟨N₁, hN₁⟩
    rcases mul01_isLaurent q p with ⟨N₂, hN₂⟩
    refine ⟨N₁ + N₂ + 1, fun k hk => ?_⟩
    dsimp only [cechBracketP1]
    have h1 : N₁ < (k + 1).natAbs := by omega
    have h2 : N₂ < (k + 1).natAbs := by omega
    rw [hN₁ _ h1, hN₂ _ h2]
    rfl
  · funext k
    dsimp only [cechBracketP1]
    rw [Int.add_comm]

private theorem cartanP1_props :
    cechDiff cartanP1.p0 cartanP1.p1 = (fun _ => 0) ∧
      cechBracketP1 cartanP1 cartanP1 1 = 4 ∧
      ∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 2 p₁ ∧
        cechDiff p₀ p₁ = cechBracketP1 cartanP1 cartanP1 := by
  refine ⟨?_, ?_, ?_⟩
  · funext k; simp [cechDiff, cartanP1]
  · decide
  · exact surj_cechDiff_O2 _ (cechBracketP1_props cartanP1 cartanP1).1

end OMA.P_mo_280661

theorem OMA.solution : type_of% @OMA.S_mo_280661.main := by
  refine ⟨?_, OMA.P_mo_280661.ker_cechDiff_O2, OMA.P_mo_280661.surj_cechDiff_O2,
    OMA.P_mo_280661.im_cechDiff_Om2, OMA.P_mo_280661.atiyahP1_nontrivial,
    OMA.P_mo_280661.cechBracketP1_props, OMA.P_mo_280661.cartanP1_props⟩
  intro G op
  refine ⟨OMA.P_mo_280661.decalage_skew_iff G op,
    OMA.P_mo_280661.decalage_jacobi_iff G op,
    OMA.P_mo_280661.decalage_leibniz_iff G op, ?_⟩
  intro hskew x y hx hy
  have h := hskew x y
  rw [hx, hy] at h
  have hsign : -OMA.S_mo_280661.koszulSign ((0 + 1) * (0 + 1)) = 1 := by decide
  rw [hsign, G.one_smul] at h
  exact h
