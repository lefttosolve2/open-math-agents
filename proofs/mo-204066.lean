import OMAStatements.S_mo_204066

namespace Mo204066Proof

open Matrix Real
open OMA.S_mo_204066

/-! ### Step 1: Integer lifts of Margulis generators and Sanov's ping-pong lemma -/

/-- The four generators `{A, A⁻¹, B, B⁻¹}` of the Sanov subgroup in `SL(2, ℤ)`. -/
private inductive Gen
  | A | Ainv | B | Binv
  deriving DecidableEq, Inhabited

private def Gen.inv : Gen → Gen
  | .A => .Ainv
  | .Ainv => .A
  | .B => .Binv
  | .Binv => .B

private def Gen.mat : Gen → Matrix (Fin 2) (Fin 2) ℤ
  | .A => !![1, 2; 0, 1]
  | .Ainv => !![1, -2; 0, 1]
  | .B => !![1, 0; 2, 1]
  | .Binv => !![1, 0; -2, 1]

private def Gen.toSL (p : ℕ) : Gen → SpecialLinearGroup (Fin 2) (ZMod p)
  | .A => genA p
  | .Ainv => (genA p)⁻¹
  | .B => genB p
  | .Binv => (genB p)⁻¹

private lemma genA_inv_coe (p : ℕ) :
    ((genA p)⁻¹ : SpecialLinearGroup (Fin 2) (ZMod p)).1 = !![1, -2; 0, 1] := by
  let invA : SpecialLinearGroup (Fin 2) (ZMod p) :=
    ⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  have hmul : genA p * invA = 1 := by
    apply Subtype.ext
    change (genA p).1 * invA.1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [genA, invA, Matrix.mul_apply, Fin.sum_univ_two]
  have heq : (genA p)⁻¹ = invA := inv_eq_of_mul_eq_one_right hmul
  rw [heq]

private lemma genB_inv_coe (p : ℕ) :
    ((genB p)⁻¹ : SpecialLinearGroup (Fin 2) (ZMod p)).1 = !![1, 0; -2, 1] := by
  let invB : SpecialLinearGroup (Fin 2) (ZMod p) :=
    ⟨!![1, 0; -2, 1], by simp [Matrix.det_fin_two_of]⟩
  have hmul : genB p * invB = 1 := by
    apply Subtype.ext
    change (genB p).1 * invB.1 = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [genB, invB, Matrix.mul_apply, Fin.sum_univ_two]
  have heq : (genB p)⁻¹ = invB := inv_eq_of_mul_eq_one_right hmul
  rw [heq]

private lemma Gen.mat_map_eq (p : ℕ) (g : Gen) :
    (g.mat.map (Int.cast : ℤ → ZMod p)) = (g.toSL p).1 := by
  cases g
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Gen.mat, Gen.toSL, genA]
  · rw [Gen.toSL, genA_inv_coe]; ext i j; fin_cases i <;> fin_cases j <;> simp [Gen.mat]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Gen.mat, Gen.toSL, genB]
  · rw [Gen.toSL, genB_inv_coe]; ext i j; fin_cases i <;> fin_cases j <;> simp [Gen.mat]

private lemma Gen.toSL_inv (p : ℕ) (g : Gen) : (g.inv.toSL p) = (g.toSL p)⁻¹ := by
  cases g <;> simp [Gen.inv, Gen.toSL]

private lemma Gen.mem_gens (p : ℕ) (s : SpecialLinearGroup (Fin 2) (ZMod p)) (hs : s ∈ gens p) :
    ∃ g : Gen, g.toSL p = s := by
  unfold gens at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨.A, rfl⟩
  · exact ⟨.Ainv, rfl⟩
  · exact ⟨.B, rfl⟩
  · exact ⟨.Binv, rfl⟩

private def wordMat : List Gen → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | g :: gs => g.mat * wordMat gs

private lemma wordMat_append (w1 w2 : List Gen) :
    wordMat (w1 ++ w2) = wordMat w1 * wordMat w2 := by
  induction w1 with
  | nil => simp [wordMat]
  | cons g gs ih => simp [wordMat, ih, Matrix.mul_assoc]

private lemma wordMat_map_eq (p : ℕ) (w : List Gen) :
    (wordMat w).map (Int.cast : ℤ → ZMod p) = (w.map (Gen.toSL p)).prod.1 := by
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wordMat]
  | cons g gs ih =>
    simp only [wordMat, List.map_cons, List.prod_cons]
    have hmul : (g.mat * wordMat gs).map (Int.cast : ℤ → ZMod p) =
        g.mat.map (Int.cast : ℤ → ZMod p) * (wordMat gs).map (Int.cast : ℤ → ZMod p) := by
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, Gen.mat_map_eq, ih]
    rfl

/-- A reduced word has no adjacent inverse pairs. -/
private def IsReduced : List Gen → Prop
  | [] => True
  | [_] => True
  | g1 :: g2 :: gs => g1 ≠ g2.inv ∧ IsReduced (g2 :: gs)

/-- Alternating blocks of nonzero powers of `A` (`true`) and `B` (`false`). -/
private def powMat (isA : Bool) (m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if isA then !![1, 2 * m; 0, 1] else !![1, 0; 2 * m, 1]

private lemma powMat_add (isA : Bool) (m n : ℤ) :
    powMat isA m * powMat isA n = powMat isA (m + n) := by
  cases isA <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [powMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private def blocksMat : List (Bool × ℤ) → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | (b, m) :: bs => powMat b m * blocksMat bs

/-- Alternating nonzero-exponent blocks. -/
private def ValidBlocks : List (Bool × ℤ) → Prop
  | [] => True
  | [(_, m)] => m ≠ 0
  | (b1, m1) :: (b2, m2) :: bs => m1 ≠ 0 ∧ b1 ≠ b2 ∧ ValidBlocks ((b2, m2) :: bs)

private def Gen.isA : Gen → Bool
  | .A => true
  | .Ainv => true
  | .B => false
  | .Binv => false

private def Gen.exp : Gen → ℤ
  | .A => 1
  | .Ainv => -1
  | .B => 1
  | .Binv => -1

private lemma Gen.mat_eq_powMat (g : Gen) : g.mat = powMat g.isA g.exp := by
  cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Gen.mat, Gen.isA, Gen.exp, powMat]

private lemma reduced_to_blocks (w : List Gen) (hw : IsReduced w) (hne : w ≠ []) :
    ∃ bs : List (Bool × ℤ), bs ≠ [] ∧ ValidBlocks bs ∧ blocksMat bs = wordMat w ∧
      (bs.head!.1 = w.head!.isA) ∧
      ((w.head!.exp = 1 ∧ 0 < bs.head!.2) ∨ (w.head!.exp = -1 ∧ bs.head!.2 < 0)) := by
  induction w with
  | nil => exact absurd rfl hne
  | cons g gs ih =>
    cases gs with
    | nil =>
      refine ⟨[(g.isA, g.exp)], by simp, ?_, ?_, rfl, ?_⟩
      · cases g <;> simp [ValidBlocks, Gen.exp]
      · simp [blocksMat, wordMat, Gen.mat_eq_powMat]
      · cases g <;> simp [Gen.exp]
    | cons g2 gs2 =>
      rcases hw with ⟨hne_inv, hred_tail⟩
      obtain ⟨bs, hbs_ne, hbs_val, hbs_mat, hbs_head, hbs_sign⟩ := ih hred_tail (by simp)
      cases bs with
      | nil => exact absurd rfl hbs_ne
      | cons hd tl =>
        rcases hd with ⟨b0, m0⟩
        simp only [List.head!_cons] at hbs_head hbs_sign
        by_cases hsame : g.isA = b0
        · -- Same generator type: exponents have the same sign since g ≠ g2.inv
          have hexp_eq : g.exp = g2.exp := by
            rw [hbs_head] at hsame
            cases g <;> cases g2 <;> simp [Gen.isA, Gen.inv, Gen.exp] at hsame hne_inv ⊢
          have hm_sign : (g.exp = 1 ∧ 0 < g.exp + m0) ∨ (g.exp = -1 ∧ g.exp + m0 < 0) := by
            rcases hbs_sign with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨hexp_eq.trans h1, by omega⟩
            · right; exact ⟨hexp_eq.trans h1, by omega⟩
          have hm_ne : g.exp + m0 ≠ 0 := by
            rcases hm_sign with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          refine ⟨(g.isA, g.exp + m0) :: tl, by simp, ?_, ?_, rfl, hm_sign⟩
          · cases tl with
            | nil => exact hm_ne
            | cons hd2 tl2 =>
              rcases hd2 with ⟨b2, m2⟩
              rcases hbs_val with ⟨_, hb_ne, hval_tl⟩
              exact ⟨hm_ne, hsame.trans_ne hb_ne, hval_tl⟩
          · simp only [blocksMat, wordMat] at hbs_mat ⊢
            rw [← hbs_mat, Gen.mat_eq_powMat, ← Matrix.mul_assoc, hsame, powMat_add]
        · -- Different generator type: prepend new block
          have hg_ne : g.exp ≠ 0 := by cases g <;> decide
          refine ⟨(g.isA, g.exp) :: (b0, m0) :: tl, by simp, ⟨hg_ne, hsame, hbs_val⟩, ?_, rfl, ?_⟩
          · simp only [blocksMat, wordMat] at hbs_mat ⊢
            rw [← hbs_mat, Gen.mat_eq_powMat]
          · cases g <;> simp [Gen.exp]

/-- Sanov ping-pong step: multiplying `(x, y)` with `|y| > |x|` by `A^m` (`m ≠ 0`) gives
`(x', y')` with `|x'| > |y'| = |y|`, strictly increasing `max |x| |y|`. -/
private lemma ping_A {x y m : ℤ} (hm : m ≠ 0) (hxy : |x| < |y|) :
    let v := powMat true m *ᵥ ![x, y]
    |v 1| < |v 0| ∧ max |x| |y| < max |v 0| |v 1| := by
  intro v
  have hv0 : v 0 = x + 2 * m * y := by simp [v, powMat]
  have hv1 : v 1 = y := by simp [v, powMat]
  rw [hv0, hv1]
  have hm1 : 1 ≤ |m| := Int.one_le_abs hm
  have h1 : |2 * m * y| = 2 * |m| * |y| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
  have h2 : 2 * |y| ≤ |2 * m * y| := by
    rw [h1]
    have hy0 : 0 ≤ |y| := abs_nonneg y
    nlinarith
  have htri : |2 * m * y| - |x| ≤ |x + 2 * m * y| := by
    have := abs_sub_abs_le_abs_sub (2 * m * y) (-x)
    simp only [abs_neg, sub_neg_eq_add] at this
    rwa [add_comm (2 * m * y) x] at this
  have hlt : |y| < |x + 2 * m * y| := by linarith
  exact ⟨hlt, by rw [max_eq_right hxy.le, max_eq_left hlt.le]; exact hlt⟩

private lemma ping_B {x y m : ℤ} (hm : m ≠ 0) (hxy : |y| < |x|) :
    let v := powMat false m *ᵥ ![x, y]
    |v 0| < |v 1| ∧ max |x| |y| < max |v 0| |v 1| := by
  intro v
  have hv0 : v 0 = x := by simp [v, powMat]
  have hv1 : v 1 = 2 * m * x + y := by simp [v, powMat]
  rw [hv0, hv1]
  have hm1 : 1 ≤ |m| := Int.one_le_abs hm
  have h1 : |2 * m * x| = 2 * |m| * |x| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
  have h2 : 2 * |x| ≤ |2 * m * x| := by
    rw [h1]
    have hx0 : 0 ≤ |x| := abs_nonneg x
    nlinarith
  have htri : |2 * m * x| - |y| ≤ |2 * m * x + y| := by
    have := abs_sub_abs_le_abs_sub (2 * m * x) (-y)
    simp only [abs_neg, sub_neg_eq_add] at this
    exact this
  have hlt : |x| < |2 * m * x + y| := by linarith
  exact ⟨hlt, by rw [max_eq_left hxy.le, max_eq_right hlt.le]; exact hlt⟩

private lemma ping_blocks (bs : List (Bool × ℤ)) (hval : ValidBlocks bs) (hne : bs ≠ []) :
    ∃ v : Fin 2 → ℤ, blocksMat bs *ᵥ v ≠ v := by
  -- Prove by induction: for any valid nonempty blocks starting with (b, m),
  -- there is a vector v such that (blocksMat bs *ᵥ v) lands in X (if b=true) or Y (if b=false)
  -- with strictly larger max-norm than v.
  suffices hstrong : ∀ (l : List (Bool × ℤ)), ValidBlocks l → l ≠ [] →
      ∃ v : Fin 2 → ℤ,
        (match l.head!.1 with
         | true => |((blocksMat l *ᵥ v) 1)| < |((blocksMat l *ᵥ v) 0)|
         | false => |((blocksMat l *ᵥ v) 0)| < |((blocksMat l *ᵥ v) 1)|) ∧
        max |v 0| |v 1| < max |((blocksMat l *ᵥ v) 0)| |((blocksMat l *ᵥ v) 1)| by
    obtain ⟨v, _, hlt⟩ := hstrong bs hval hne
    refine ⟨v, fun heq => ?_⟩
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons hd tl ih =>
    rcases hd with ⟨b, m⟩
    intro hval _
    cases tl with
    | nil =>
      have hm : m ≠ 0 := hval
      cases b with
      | true =>
        refine ⟨![0, 1], ?_⟩
        have h := ping_A (x := 0) (y := 1) hm (by norm_num)
        simpa [blocksMat] using h
      | false =>
        refine ⟨![1, 0], ?_⟩
        have h := ping_B (x := 1) (y := 0) hm (by norm_num)
        simpa [blocksMat] using h
    | cons hd2 tl2 =>
      rcases hd2 with ⟨b2, m2⟩
      rcases hval with ⟨hm, hne_b, hval2⟩
      obtain ⟨v, hdom, hgrow⟩ := ih hval2 (by simp)
      refine ⟨v, ?_⟩
      set u := blocksMat ((b2, m2) :: tl2) *ᵥ v
      have hu_vec : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
      have hmul : blocksMat ((b, m) :: (b2, m2) :: tl2) *ᵥ v = powMat b m *ᵥ ![u 0, u 1] := by
        rw [blocksMat, ← Matrix.mulVec_mulVec, hu_vec]
      rw [hmul]
      cases b <;> cases b2
      · exact absurd rfl hne_b
      · have h := ping_B hm hdom
        exact ⟨h.1, lt_trans hgrow h.2⟩
      · have h := ping_A hm hdom
        exact ⟨h.1, lt_trans hgrow h.2⟩
      · exact absurd rfl hne_b

private lemma sanov_ne_one (w : List Gen) (hred : IsReduced w) (hne : w ≠ []) :
    wordMat w ≠ 1 := by
  obtain ⟨bs, hbs_ne, hbs_val, hbs_mat, _, _⟩ := reduced_to_blocks w hred hne
  obtain ⟨v, hv⟩ := ping_blocks bs hbs_val hbs_ne
  intro h1
  rw [hbs_mat, h1, Matrix.one_mulVec] at hv
  exact hv rfl

/-! ### Step 2: Entry growth bound `|wordMat w i j| ≤ 3 ^ w.length` -/

private lemma wordMat_entry_bound (w : List Gen) :
    ∀ i j : Fin 2, |(wordMat w) i j| ≤ (3 : ℤ) ^ w.length := by
  induction w with
  | nil =>
    intro i j
    fin_cases i <;> fin_cases j <;> simp [wordMat]
  | cons g gs ih =>
    intro i j
    simp only [wordMat, List.length_cons, pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
    have h0 := ih 0 j
    have h1 := ih 1 j
    have hpow : (0 : ℤ) ≤ 3 ^ gs.length := by positivity
    cases g <;> fin_cases i <;> simp [Gen.mat]
    all_goals
      try (have htri := abs_add_le (wordMat gs 0 j) (2 * wordMat gs 1 j); rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at htri; linarith)
      try (have htri := abs_add_le (wordMat gs 0 j) (-(2 * wordMat gs 1 j)); rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at htri; linarith)
      try (have htri := abs_add_le (2 * wordMat gs 0 j) (wordMat gs 1 j); rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at htri; linarith)
      try (have htri := abs_add_le (-(2 * wordMat gs 0 j)) (wordMat gs 1 j); rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at htri; linarith)
      try linarith

/-! ### Step 3: Lift a cycle in `SimpleGraph.mulCayley (gens p)` to a reduced word -/

private lemma gens_symm (p : ℕ) : ∀ s ∈ gens p, s⁻¹ ∈ gens p := by
  intro s hs
  unfold gens at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl
  · right; left; rfl
  · left; simp
  · right; right; right; rfl
  · right; right; left; simp

private lemma adj_iff_inv_mul_mem (p : ℕ) {u v : SpecialLinearGroup (Fin 2) (ZMod p)}
    (hadj : (SimpleGraph.mulCayley (gens p)).Adj u v) :
    u⁻¹ * v ∈ gens p := by
  rcases hadj with ⟨_, ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩⟩
  · simpa using hg
  · have := gens_symm p g hg
    simpa [← mul_assoc] using this

private noncomputable def walkToWord (p : ℕ) :
    ∀ {u v : SpecialLinearGroup (Fin 2) (ZMod p)},
      (SimpleGraph.mulCayley (gens p)).Walk u v → List Gen
  | _, _, .nil => []
  | u1, _, .cons hadj rest =>
      (Gen.mem_gens p (u1⁻¹ * _) (adj_iff_inv_mul_mem p hadj)).choose :: walkToWord p rest

private lemma walkToWord_length (p : ℕ) {u v : SpecialLinearGroup (Fin 2) (ZMod p)}
    (w : (SimpleGraph.mulCayley (gens p)).Walk u v) :
    (walkToWord p w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [walkToWord, ih]

private lemma walkToWord_prod (p : ℕ) {u v : SpecialLinearGroup (Fin 2) (ZMod p)}
    (w : (SimpleGraph.mulCayley (gens p)).Walk u v) :
    u * ((walkToWord p w).map (Gen.toSL p)).prod = v := by
  induction w with
  | nil => simp [walkToWord]
  | @cons u1 u2 v hadj rest ih =>
    simp only [walkToWord, List.map_cons, List.prod_cons]
    have hg : (Gen.mem_gens p (u1⁻¹ * u2) (adj_iff_inv_mul_mem p hadj)).choose.toSL p = u1⁻¹ * u2 :=
      (Gen.mem_gens p (u1⁻¹ * u2) (adj_iff_inv_mul_mem p hadj)).choose_spec
    rw [hg, ← mul_assoc, mul_inv_cancel_left]
    exact ih

private lemma walkToWord_isReduced (p : ℕ) {u v : SpecialLinearGroup (Fin 2) (ZMod p)}
    (w : (SimpleGraph.mulCayley (gens p)).Walk u v) (hnodup : w.edges.Nodup) :
    IsReduced (walkToWord p w) := by
  induction w with
  | nil => exact trivial
  | @cons u1 u2 v hadj rest ih =>
    cases rest with
    | nil => exact trivial
    | @cons _ u3 _ hadj2 rest2 =>
      have hnodup' : s(u1, u2) ∉ (SimpleGraph.Walk.cons hadj2 rest2).edges ∧
          (SimpleGraph.Walk.cons hadj2 rest2).edges.Nodup :=
        List.nodup_cons.mp hnodup
      refine ⟨?_, ih hnodup'.2⟩
      intro heq
      set g1 := (Gen.mem_gens p (u1⁻¹ * u2) (adj_iff_inv_mul_mem p hadj)).choose
      set g2 := (Gen.mem_gens p (u2⁻¹ * u3) (adj_iff_inv_mul_mem p hadj2)).choose
      have hg1 : g1.toSL p = u1⁻¹ * u2 :=
        (Gen.mem_gens p (u1⁻¹ * u2) (adj_iff_inv_mul_mem p hadj)).choose_spec
      have hg2 : g2.toSL p = u2⁻¹ * u3 :=
        (Gen.mem_gens p (u2⁻¹ * u3) (adj_iff_inv_mul_mem p hadj2)).choose_spec
      have hu13 : u1 = u3 := by
        have h1 : u1⁻¹ * u2 = (u2⁻¹ * u3)⁻¹ := by
          rw [← hg1, ← hg2, heq, Gen.toSL_inv]
        rw [_root_.mul_inv_rev, inv_inv] at h1
        exact inv_injective (mul_right_cancel h1)
      have hsame_edge : s(u1, u2) = s(u2, u3) := by rw [hu13, Sym2.eq_swap]
      exact hnodup'.1 (by simp [hsame_edge])

/-! ### Step 4: Margulis logarithmic girth bound -/

private lemma card_SL2_le (p : ℕ) [NeZero p] :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) ≤ p ^ 4 := by
  have h1 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) ≤
      Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have h2 : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) = p ^ 4 := by
    change Nat.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    simp [← pow_mul]
  omega

private lemma main_proof :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime →
      ∀ (v : SpecialLinearGroup (Fin 2) (ZMod p))
        (w : (SimpleGraph.mulCayley (gens p)).Walk v v), w.IsCycle →
        c * Real.log (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p))) ≤ w.length := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨1 / (8 * Real.log 3), by positivity, ?_⟩
  intro p hp v w hcyc
  have : NeZero p := ⟨hp.ne_zero⟩
  set l := walkToWord p w
  have hlen : l.length = w.length := walkToWord_length p w
  have hlen3 : 3 ≤ w.length := hcyc.three_le_length
  have hne : l ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hred : IsReduced l := walkToWord_isReduced p w hcyc.edges_nodup
  have hne1 : wordMat l ≠ 1 := sanov_ne_one l hred hne
  have hprod1 : (l.map (Gen.toSL p)).prod = 1 := by
    have hp1 := walkToWord_prod p w
    exact mul_left_cancel (by simpa using hp1 : v * (l.map (Gen.toSL p)).prod = v * 1)
  have hmod : (wordMat l).map (Int.cast : ℤ → ZMod p) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [wordMat_map_eq, hprod1]; rfl
  -- Find an entry (i, j) where (wordMat l) i j ≠ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  have hex : ∃ i j : Fin 2, wordMat l i j ≠ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    by_contra h
    push Not at h
    exact hne1 (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hex
  have hdiff_ne : wordMat l i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j ≠ 0 := sub_ne_zero.mpr hij
  have hdiff_mod : ((wordMat l i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod p) = 0 := by
    have hent := congr_fun (congr_fun hmod i) j
    simp only [Matrix.map_apply] at hent
    have h1cast : (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod p) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j := by
      fin_cases i <;> fin_cases j <;> simp
    rw [Int.cast_sub, hent, h1cast, sub_self]
  have hdvd : (p : ℤ) ∣ (wordMat l i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdiff_mod
  have hp_le_abs : (p : ℤ) ≤ |wordMat l i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| := by
    have hdvd_abs : (p : ℤ) ∣ |wordMat l i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| := by
      rcases le_or_gt 0 (wordMat l i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) with h | h
      · rw [abs_of_nonneg h]; exact hdvd
      · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
    exact Int.le_of_dvd (abs_pos.mpr hdiff_ne) hdvd_abs
  have h1_le : |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp
  have habs_le : |wordMat l i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ (3 : ℤ) ^ w.length + 1 := by
    have htri := abs_sub (wordMat l i j) ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j)
    have hbd := wordMat_entry_bound l i j
    rw [hlen] at hbd
    linarith
  have hp_le : (p : ℝ) ≤ 2 * (3 : ℝ) ^ w.length := by
    have h1 : (p : ℤ) ≤ (3 : ℤ) ^ w.length + 1 := le_trans hp_le_abs habs_le
    have h2 : (1 : ℤ) ≤ (3 : ℤ) ^ w.length := one_le_pow₀ (by norm_num)
    have h3 : (p : ℤ) ≤ 2 * (3 : ℤ) ^ w.length := by linarith
    exact_mod_cast h3
  have hcard_pos : 0 < (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) := by
    have hne_sl : Nonempty (SpecialLinearGroup (Fin 2) (ZMod p)) := ⟨1⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hcard_le : (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) ≤ (p : ℝ) ^ 4 := by
    exact_mod_cast card_SL2_le p
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlog_card : Real.log (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p))) ≤ 4 * Real.log p := by
    calc Real.log (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)))
        ≤ Real.log ((p : ℝ) ^ 4) := Real.log_le_log hcard_pos hcard_le
      _ = 4 * Real.log p := by rw [Real.log_pow]; ring
  have hlog_p : Real.log p ≤ 2 * (w.length : ℝ) * Real.log 3 := by
    have h1 : Real.log p ≤ Real.log (2 * (3 : ℝ) ^ w.length) :=
      Real.log_le_log hp_pos hp_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    have hlen_r : (1 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast (show 1 ≤ w.length by omega)
    nlinarith
  have hfinal : Real.log (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p))) ≤
      (8 * Real.log 3) * (w.length : ℝ) := by
    nlinarith
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

end Mo204066Proof

theorem OMA.solution : type_of% @OMA.S_mo_204066.main :=
  Mo204066Proof.main_proof
