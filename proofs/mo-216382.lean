import OMAStatements.S_mo_216382

namespace OMA.S_mo_216382

/-! ### 1. Basic `AbGrp` lemmas -/

private theorem ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_add (G : AbGrp) (a : G.Carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_neg_unique (G : AbGrp) (a b : G.Carrier) (h : G.add a b = G.zero) :
    b = G.neg a :=
  calc
    b = G.add G.zero b := (G.zero_add b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [ab_neg_add]
    _ = G.add (G.neg a) (G.add a b) := G.add_assoc _ _ _
    _ = G.add (G.neg a) G.zero := by rw [h]
    _ = G.neg a := ab_add_zero G _

private theorem ab_neg_add_distrib (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm
  refine ab_neg_unique G (G.add a b) (G.add (G.neg a) (G.neg b)) ?_
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a),
      G.add_assoc (G.neg a), G.add_neg, ab_add_zero, G.add_neg]

/-! ### 2. Part 1: Fulton Theorem 6.7 and Iskovskikh–Prokhorov blow-up formulas -/

private theorem blowup_E2_formula (B : Blowup3FoldData) :
    B.E2 = B.A1Xtilde.add (B.A1Xtilde.neg B.sigmaStarC)
      (B.A1Xtilde.smul B.degN (B.jPush B.fE)) := by
  rw [B.E2_eq, B.sigmaStarC_eq, B.c1Q_eq, B.jPush_neg, B.jPush_add, B.jPush_smul]
  rw [ab_neg_add_distrib, B.A1Xtilde.add_assoc, ab_neg_add, ab_add_zero]

private theorem blowup_intE_sigmaStarC (B : Blowup3FoldData) :
    B.intE B.sigmaStarC = 0 := by
  rw [B.sigmaStarC_eq, B.c1Q_eq, B.jPush_add, B.jPush_smul,
      B.intE_add, B.intE_smul, B.intE_jPush_xi, B.intE_jPush_fE]
  rw [Int.mul_neg, Int.mul_one, Int.add_right_neg]

private theorem blowup_intE_E2 (B : Blowup3FoldData) :
    B.intE B.E2 = -B.degN := by
  rw [B.E2_eq, B.jPush_neg, B.intE_neg, B.intE_jPush_xi]

private theorem blowup_div_intersections (B : Blowup3FoldData) (dC : Int) :
    B.intPullDiv dC B.E2 = -dC ∧
    B.intE (B.A1Xtilde.smul dC (B.jPush B.fE)) = -dC ∧
    B.intPullDiv dC (B.A1Xtilde.smul dC (B.jPush B.fE)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [blowup_E2_formula B, B.intPullDiv_add, B.intPullDiv_neg, B.intPullDiv_smul,
        B.intPullDiv_sigmaStarC, B.intPullDiv_f, Int.mul_zero, Int.add_zero]
  · rw [B.intE_smul, B.intE_jPush_fE, Int.mul_neg, Int.mul_one]
  · rw [B.intPullDiv_smul, B.intPullDiv_f, Int.mul_zero]

/-! ### 3. Part 2: Concrete Chow ring `A*(Bl_L ℙ³)` (pure constructive, zero `Classical.choice`) -/

private theorem blAdd_assoc (a b c : ChowBlLineP3) :
    blAdd (blAdd a b) c = blAdd a (blAdd b c) := by
  cases a; cases b; cases c
  dsimp [blAdd]
  congr 1 <;> exact Int.add_assoc _ _ _

private theorem blAdd_comm (a b : ChowBlLineP3) :
    blAdd a b = blAdd b a := by
  cases a; cases b
  dsimp [blAdd]
  congr 1 <;> exact Int.add_comm _ _

private theorem blAdd_zero_left (a : ChowBlLineP3) :
    blAdd blZero a = a := by
  cases a
  dsimp [blAdd, blZero]
  congr 1 <;> exact Int.zero_add _

private theorem blAdd_neg_right (a : ChowBlLineP3) :
    blAdd a (blNeg a) = blZero := by
  cases a
  dsimp [blAdd, blNeg, blZero]
  congr 1 <;> exact Int.add_right_neg _

private theorem blMul_one_left (a : ChowBlLineP3) :
    blMul blOne a = a := by
  cases a
  dsimp [blMul, blOne]
  congr 1 <;> simp only [Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.sub_zero]

private theorem blMul_comm (a b : ChowBlLineP3) :
    blMul a b = blMul b a := by
  cases a with
  | mk a0 aH aE aH2 af apt =>
    cases b with
    | mk b0 bH bE bH2 bf bpt =>
      dsimp [blMul]
      congr 1
      · exact Int.mul_comm a0 b0
      · rw [Int.mul_comm a0 bH, Int.mul_comm aH b0]; omega
      · rw [Int.mul_comm a0 bE, Int.mul_comm aE b0]; omega
      · rw [Int.mul_comm a0 bH2, Int.mul_comm aH bH, Int.mul_comm aE bE, Int.mul_comm aH2 b0]
        omega
      · rw [Int.mul_comm a0 bf, Int.mul_comm aH bE, Int.mul_comm aE bH,
            Int.mul_comm aE bE, Int.mul_comm af b0]
        omega
      · rw [Int.mul_comm a0 bpt, Int.mul_comm aH bH2, Int.mul_comm aE bf,
            Int.mul_comm aH2 bH, Int.mul_comm af bE, Int.mul_comm apt b0]
        omega

private theorem blMul_left_distrib (a b c : ChowBlLineP3) :
    blMul a (blAdd b c) = blAdd (blMul a b) (blMul a c) := by
  cases a; cases b; cases c
  dsimp [blMul, blAdd]
  congr 1 <;> simp only [Int.mul_add] <;> omega

private theorem blMul_assoc (a b c : ChowBlLineP3) :
    blMul (blMul a b) c = blMul a (blMul b c) := by
  cases a with
  | mk a0 aH aE aH2 af apt =>
    cases b with
    | mk b0 bH bE bH2 bf bpt =>
      cases c with
      | mk c0 cH cE cH2 cf cpt =>
        dsimp [blMul]
        congr 1
        · exact Int.mul_assoc a0 b0 c0
        · simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
        · simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega
        · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
            Int.neg_add, Int.mul_assoc]
          omega
        · simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
          have h2a : a0 * (2 * (bE * cE)) = 2 * (a0 * (bE * cE)) := by
            rw [← Int.mul_assoc, Int.mul_comm a0 2, Int.mul_assoc]
          rw [h2a]
          omega
        · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
            Int.neg_add, Int.mul_assoc]
          have h2r : aE * (2 * (bE * cE)) = 2 * (aE * (bE * cE)) := by
            rw [← Int.mul_assoc, Int.mul_comm aE 2, Int.mul_assoc]
          rw [h2r]
          omega

private theorem blE_mul_blH_ne_zero : blMul blE blH ≠ blZero := by
  intro h
  have hf : (1 : Int) = 0 := congrArg ChowBlLineP3.cf h
  cases hf

end OMA.S_mo_216382

/-! ### 4. Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_216382.main := by
  refine ⟨?_, ?_⟩
  · intro B
    exact ⟨OMA.S_mo_216382.blowup_E2_formula B,
      OMA.S_mo_216382.blowup_intE_sigmaStarC B,
      OMA.S_mo_216382.blowup_intE_E2 B,
      OMA.S_mo_216382.blowup_div_intersections B⟩
  · exact ⟨OMA.S_mo_216382.blAdd_assoc,
      OMA.S_mo_216382.blAdd_comm,
      OMA.S_mo_216382.blAdd_zero_left,
      OMA.S_mo_216382.blAdd_neg_right,
      OMA.S_mo_216382.blMul_assoc,
      OMA.S_mo_216382.blMul_comm,
      OMA.S_mo_216382.blMul_one_left,
      OMA.S_mo_216382.blMul_left_distrib,
      rfl, rfl, rfl, rfl, rfl, OMA.S_mo_216382.blE_mul_blH_ne_zero⟩
