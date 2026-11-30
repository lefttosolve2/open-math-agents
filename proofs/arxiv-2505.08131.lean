import OMAStatements.S_arxiv_2505_08131

-- Problem: On the existence of minimally tough graphs having large minimum degrees
-- Upstream: formal-conjectures statements/arxiv-2505.08131.lean:0 (declaration OMA.S_arxiv_2505_08131.main)
-- Credit: @mattk7 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace Arxiv2505_Mod1

/-!
Module 1: Alon-Erdos-Holzman-Krivelevich sparse K_r-saturated graph construction
via the projective plane PG(2, p).
-/

section ProjectivePlane

inductive PG2 (p : ℕ) where
  | affine (y z : ZMod p) : PG2 p
  | line (z : ZMod p) : PG2 p
  | inf : PG2 p
  deriving DecidableEq

def pg2Equiv (p : ℕ) : PG2 p ≃ (ZMod p × ZMod p) ⊕ (ZMod p ⊕ Unit) where
  toFun
    | .affine y z => Sum.inl (y, z)
    | .line z => Sum.inr (Sum.inl z)
    | .inf => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (y, z) => .affine y z
    | Sum.inr (Sum.inl z) => .line z
    | Sum.inr (Sum.inr ()) => .inf
  left_inv := by rintro (⟨y, z⟩ | ⟨z⟩ | ⟨⟩) <;> rfl
  right_inv := by rintro (⟨y, z⟩ | ⟨z⟩ | ⟨⟩) <;> rfl

instance instFintypePG2 (p : ℕ) [NeZero p] : Fintype (PG2 p) :=
  Fintype.ofEquiv _ (pg2Equiv p).symm

lemma card_pg2 (p : ℕ) [NeZero p] : Fintype.card (PG2 p) = p ^ 2 + p + 1 := by
  rw [Fintype.card_congr (pg2Equiv p)]
  simp [ZMod.card, sq, add_assoc]

def toVec {p : ℕ} : PG2 p → ZMod p × ZMod p × ZMod p
  | .affine y z => (1, y, z)
  | .line z => (0, 1, z)
  | .inf => (0, 0, 1)

def dot3 {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) : ZMod p :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

def cross3 {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) : ZMod p × ZMod p × ZMod p :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

def pgInc {p : ℕ} (u l : PG2 p) : Prop :=
  dot3 (toVec u) (toVec l) = 0

instance instDecidablePgInc {p : ℕ} (u l : PG2 p) : Decidable (pgInc u l) := by
  unfold pgInc
  infer_instance

lemma dot3_comm {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) : dot3 a b = dot3 b a := by
  unfold dot3
  ring

lemma pgInc_symm {p : ℕ} (u l : PG2 p) : pgInc u l ↔ pgInc l u := by
  unfold pgInc
  rw [dot3_comm]

lemma dot3_cross3_left {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) :
    dot3 (cross3 a b) a = 0 := by
  unfold dot3 cross3
  ring

lemma dot3_cross3_right {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) :
    dot3 (cross3 a b) b = 0 := by
  unfold dot3 cross3
  ring

lemma cross3_triple {p : ℕ} (u a b : ZMod p × ZMod p × ZMod p) :
    cross3 u (cross3 a b) =
      (dot3 u b * a.1 - dot3 u a * b.1,
       dot3 u b * a.2.1 - dot3 u a * b.2.1,
       dot3 u b * a.2.2 - dot3 u a * b.2.2) := by
  unfold dot3 cross3
  ext <;> dsimp <;> ring

lemma cross3_smul_right {p : ℕ} (k : ZMod p) (u v : ZMod p × ZMod p × ZMod p) :
    cross3 u (k * v.1, k * v.2.1, k * v.2.2) =
      (k * (cross3 u v).1, k * (cross3 u v).2.1, k * (cross3 u v).2.2) := by
  unfold cross3
  ext <;> dsimp <;> ring

lemma dot3_smul_left {p : ℕ} (k : ZMod p) (u v : ZMod p × ZMod p × ZMod p) :
    dot3 (k * u.1, k * u.2.1, k * u.2.2) v = k * dot3 u v := by
  unfold dot3
  ring

lemma cross3_toVec_eq_zero_iff {p : ℕ} [Fact p.Prime] (x y : PG2 p) :
    cross3 (toVec x) (toVec y) = (0, 0, 0) ↔ x = y := by
  constructor
  · intro h
    cases x with
    | affine y1 z1 =>
      cases y with
      | affine y2 z2 =>
        simp only [toVec, cross3, Prod.mk.injEq] at h
        have hy : y1 = y2 := by linear_combination -h.2.2
        have hz : z1 = z2 := by linear_combination h.2.1
        subst hy; subst hz; rfl
      | line z2 =>
        simp only [toVec, cross3, Prod.mk.injEq] at h
        have h1 : (1 : ZMod p) = 0 := by linear_combination h.2.2
        exact absurd h1 one_ne_zero
      | inf =>
        simp only [toVec, cross3, Prod.mk.injEq] at h
        have h1 : (1 : ZMod p) = 0 := by linear_combination -h.2.1
        exact absurd h1 one_ne_zero
    | line z1 =>
      cases y with
      | affine y2 z2 =>
        simp only [toVec, cross3, Prod.mk.injEq] at h
        have h1 : (1 : ZMod p) = 0 := by linear_combination -h.2.2
        exact absurd h1 one_ne_zero
      | line z2 =>
        simp only [toVec, cross3, Prod.mk.injEq] at h
        have hz : z1 = z2 := by linear_combination -h.1
        subst hz; rfl
      | inf =>
        simp only [toVec, cross3, Prod.mk.injEq] at h
        have h1 : (1 : ZMod p) = 0 := by linear_combination h.1
        exact absurd h1 one_ne_zero
    | inf =>
      cases y with
      | affine y2 z2 =>
        simp only [toVec, cross3, Prod.mk.injEq] at h
        have h1 : (1 : ZMod p) = 0 := by linear_combination h.2.1
        exact absurd h1 one_ne_zero
      | line z2 =>
        simp only [toVec, cross3, Prod.mk.injEq] at h
        have h1 : (1 : ZMod p) = 0 := by linear_combination -h.1
        exact absurd h1 one_ne_zero
      | inf => rfl
  · rintro rfl
    unfold cross3
    ext <;> dsimp <;> ring

noncomputable def normalize {p : ℕ} [Fact p.Prime] (v : ZMod p × ZMod p × ZMod p) : PG2 p :=
  if v.1 ≠ 0 then .affine (v.2.1 * v.1⁻¹) (v.2.2 * v.1⁻¹)
  else if v.2.1 ≠ 0 then .line (v.2.2 * v.2.1⁻¹)
  else .inf

lemma normalize_spec {p : ℕ} [Fact p.Prime] (v : ZMod p × ZMod p × ZMod p) (hv : v ≠ (0, 0, 0)) :
    ∃ k : ZMod p, k ≠ 0 ∧ toVec (normalize v) = (k * v.1, k * v.2.1, k * v.2.2) := by
  unfold normalize
  by_cases h1 : v.1 ≠ 0
  · refine ⟨v.1⁻¹, inv_ne_zero h1, ?_⟩
    rw [if_pos h1]
    simp only [toVec, inv_mul_cancel₀ h1]
    ext <;> dsimp <;> ring
  · push Not at h1
    by_cases h2 : v.2.1 ≠ 0
    · refine ⟨v.2.1⁻¹, inv_ne_zero h2, ?_⟩
      rw [if_neg (not_not.mpr h1), if_pos h2]
      simp only [toVec, h1, mul_zero, inv_mul_cancel₀ h2]
      exact Prod.ext rfl (Prod.ext rfl (mul_comm _ _))
    · push Not at h2
      have h3 : v.2.2 ≠ 0 := by
        intro h3
        apply hv
        rcases v with ⟨a, b, c⟩
        dsimp at h1 h2 h3
        subst h1; subst h2; subst h3; rfl
      refine ⟨v.2.2⁻¹, inv_ne_zero h3, ?_⟩
      rw [if_neg (not_not.mpr h1), if_neg (not_not.mpr h2)]
      simp only [toVec, h1, h2, mul_zero, inv_mul_cancel₀ h3]

lemma card_filter_eq_succ_of_inj {p : ℕ} [NeZero p] (P : PG2 p → Prop) [DecidablePred P]
    (f : Option (ZMod p) → PG2 p) (hinj : Function.Injective f)
    (hmem : ∀ l : PG2 p, P l ↔ ∃ x : Option (ZMod p), f x = l) :
    (Finset.univ.filter P).card = p + 1 := by
  have hEq : Finset.univ.filter P = Finset.univ.image f := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hmem]
  rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_option,
    ZMod.card]

lemma card_pgInc {p : ℕ} [Fact p.Prime] (u : PG2 p) :
    (Finset.univ.filter (fun l => pgInc u l)).card = p + 1 := by
  cases u with
  | inf =>
    refine card_filter_eq_succ_of_inj (pgInc .inf)
      (fun x => match x with | some y => .affine y 0 | none => .line 0) ?_ ?_
    · rintro (y1 | _) (y2 | _) h <;> simp at h ⊢
      exact h
    · intro l
      cases l with
      | affine y z =>
        simp only [pgInc, dot3, toVec, zero_mul, add_zero, one_mul, zero_add]
        constructor
        · intro hz; subst hz; exact ⟨some y, rfl⟩
        · rintro ⟨(y' | _), h⟩ <;> simp at h
          exact h.2.symm
      | line z =>
        simp only [pgInc, dot3, toVec, zero_mul, add_zero, one_mul, zero_add]
        constructor
        · intro hz; subst hz; exact ⟨none, rfl⟩
        · rintro ⟨(y' | _), h⟩ <;> simp at h
          exact h.symm
      | inf =>
        simp only [pgInc, dot3, toVec, zero_mul, add_zero, one_mul, zero_add]
        constructor
        · intro h1; exact absurd h1 one_ne_zero
        · rintro ⟨(y' | _), h⟩ <;> simp at h
  | line z =>
    let f : Option (ZMod p) → PG2 p := fun x =>
      match x with
      | some w => .affine (-(z * w)) w
      | none => if z = 0 then .inf else .line (-z⁻¹)
    refine card_filter_eq_succ_of_inj (pgInc (.line z)) f ?_ ?_
    · intro x1 x2 h
      cases x1 with
      | none =>
        cases x2 with
        | none => rfl
        | some w2 =>
          simp only [f] at h
          split_ifs at h
      | some w1 =>
        cases x2 with
        | none =>
          simp only [f] at h
          split_ifs at h
        | some w2 =>
          simp only [f, PG2.affine.injEq] at h
          exact congrArg some h.2
    · intro l
      cases l with
      | affine y w =>
        simp only [pgInc, dot3, toVec, zero_mul, one_mul, zero_add]
        constructor
        · intro hyw
          refine ⟨some w, ?_⟩
          simp only [f, PG2.affine.injEq, and_true]
          linear_combination -hyw
        · rintro ⟨x, h⟩
          cases x with
          | none =>
            simp only [f] at h
            split_ifs at h
          | some w' =>
            simp only [f, PG2.affine.injEq] at h
            rcases h with ⟨hy, hw⟩
            subst hw; subst hy; ring
      | line w =>
        simp only [pgInc, dot3, toVec, zero_mul, one_mul, zero_add]
        constructor
        · intro hzw
          have hz0 : z ≠ 0 := by
            intro hz
            rw [hz, zero_mul, add_zero] at hzw
            exact one_ne_zero hzw
          refine ⟨none, ?_⟩
          simp only [f, hz0, ite_false, PG2.line.injEq]
          have hzw' : z * w = -1 := by linear_combination hzw
          calc -z⁻¹ = z⁻¹ * (z * w) := by rw [hzw']; ring
            _ = (z⁻¹ * z) * w := by ring
            _ = w := by rw [inv_mul_cancel₀ hz0, one_mul]
        · rintro ⟨x, h⟩
          cases x with
          | none =>
            simp only [f] at h
            split_ifs at h with hz0
            simp only [PG2.line.injEq] at h
            rw [← h]
            have hmul : z * (-z⁻¹) = -1 := by
              rw [mul_neg, mul_inv_cancel₀ hz0]
            linear_combination hmul
          | some w' =>
            simp only [f] at h
            exact nomatch h
      | inf =>
        simp only [pgInc, dot3, toVec, mul_zero, add_zero, mul_one, zero_add]
        constructor
        · intro hz0
          refine ⟨none, ?_⟩
          simp only [f, hz0, ite_true]
        · rintro ⟨x, h⟩
          cases x with
          | none =>
            simp only [f] at h
            split_ifs at h with hz0
            exact hz0
          | some w' =>
            simp only [f] at h
            exact nomatch h
  | affine y z =>
    by_cases hz : z ≠ 0
    · let f : Option (ZMod p) → PG2 p := fun x =>
        match x with
        | some a => .affine a (-((1 + y * a) * z⁻¹))
        | none => .line (-(y * z⁻¹))
      refine card_filter_eq_succ_of_inj (pgInc (.affine y z)) f ?_ ?_
      · intro x1 x2 h
        cases x1 <;> cases x2 <;> simp [f] at h ⊢
        exact h.1
      · intro l
        cases l with
        | affine a b =>
          simp only [pgInc, dot3, toVec, one_mul]
          constructor
          · intro hab
            refine ⟨some a, ?_⟩
            simp only [f, PG2.affine.injEq, true_and]
            have hzb : z * b = -(1 + y * a) := by linear_combination hab
            calc -((1 + y * a) * z⁻¹) = z⁻¹ * (z * b) := by rw [hzb]; ring
              _ = (z⁻¹ * z) * b := by ring
              _ = b := by rw [inv_mul_cancel₀ hz, one_mul]
          · rintro ⟨x, h⟩
            cases x with
            | none => simp [f] at h
            | some a' =>
              simp only [f, PG2.affine.injEq] at h
              rcases h with ⟨ha, hb⟩
              subst ha; rw [← hb]
              calc 1 + y * a' + z * -((1 + y * a') * z⁻¹)
                  = (1 + y * a') - (1 + y * a') * (z * z⁻¹) := by ring
                _ = 0 := by rw [mul_inv_cancel₀ hz]; ring
        | line b =>
          simp only [pgInc, dot3, toVec, mul_zero, mul_one, zero_add]
          constructor
          · intro hyb
            refine ⟨none, ?_⟩
            simp only [f, PG2.line.injEq]
            have hzb : z * b = -y := by linear_combination hyb
            calc -(y * z⁻¹) = z⁻¹ * (z * b) := by rw [hzb]; ring
              _ = (z⁻¹ * z) * b := by ring
              _ = b := by rw [inv_mul_cancel₀ hz, one_mul]
          · rintro ⟨x, h⟩
            cases x with
            | none =>
              simp only [f, PG2.line.injEq] at h
              rw [← h]
              calc y + z * -(y * z⁻¹) = y - y * (z * z⁻¹) := by ring
                _ = 0 := by rw [mul_inv_cancel₀ hz]; ring
            | some a' => simp [f] at h
        | inf =>
          simp only [pgInc, dot3, toVec, mul_zero, mul_one, add_zero, zero_add]
          constructor
          · intro h0; exact absurd h0 hz
          · rintro ⟨x, h⟩; cases x <;> simp [f] at h
    · push Not at hz
      subst hz
      by_cases hy : y ≠ 0
      · let f : Option (ZMod p) → PG2 p := fun x =>
          match x with
          | some b => .affine (-y⁻¹) b
          | none => .inf
        refine card_filter_eq_succ_of_inj (pgInc (.affine y 0)) f ?_ ?_
        · intro x1 x2 h
          cases x1 <;> cases x2 <;> simp [f] at h ⊢
          exact h
        · intro l
          cases l with
          | affine a b =>
            simp only [pgInc, dot3, toVec, one_mul, zero_mul, add_zero]
            constructor
            · intro ha
              refine ⟨some b, ?_⟩
              simp only [f, PG2.affine.injEq, and_true]
              have hya : y * a = -1 := by linear_combination ha
              calc -y⁻¹ = y⁻¹ * (y * a) := by rw [hya]; ring
                _ = (y⁻¹ * y) * a := by ring
                _ = a := by rw [inv_mul_cancel₀ hy, one_mul]
            · rintro ⟨x, h⟩
              cases x with
              | none => simp [f] at h
              | some b' =>
                simp only [f, PG2.affine.injEq] at h
                rw [← h.1]
                calc 1 + y * (-y⁻¹) = 1 - (y * y⁻¹) := by ring
                  _ = 0 := by rw [mul_inv_cancel₀ hy]; ring
          | line b =>
            simp only [pgInc, dot3, toVec, mul_zero, mul_one, zero_mul, zero_add, add_zero]
            constructor
            · intro h0; exact absurd h0 hy
            · rintro ⟨x, h⟩; cases x <;> simp [f] at h
          | inf =>
            simp only [pgInc, dot3, toVec, mul_zero, zero_mul, add_zero]
            exact ⟨fun _ => ⟨none, rfl⟩, fun _ => trivial⟩
      · push Not at hy
        subst hy
        let f : Option (ZMod p) → PG2 p := fun x =>
          match x with
          | some b => .line b
          | none => .inf
        refine card_filter_eq_succ_of_inj (pgInc (.affine 0 0)) f ?_ ?_
        · intro x1 x2 h
          cases x1 <;> cases x2 <;> simp [f] at h ⊢
          exact h
        · intro l
          cases l with
          | affine a b =>
            simp only [pgInc, dot3, toVec, one_mul, zero_mul, add_zero]
            constructor
            · intro h1; exact absurd h1 one_ne_zero
            · rintro ⟨x, h⟩; cases x <;> simp [f] at h
          | line b =>
            simp only [pgInc, dot3, toVec, mul_zero, zero_mul, add_zero]
            exact ⟨fun _ => ⟨some b, rfl⟩, fun _ => trivial⟩
          | inf =>
            simp only [pgInc, dot3, toVec, mul_zero, zero_mul, add_zero]
            exact ⟨fun _ => ⟨none, rfl⟩, fun _ => trivial⟩

lemma card_pgInc_left {p : ℕ} [Fact p.Prime] (l : PG2 p) :
    (Finset.univ.filter (fun u => pgInc u l)).card = p + 1 := by
  have hEq : Finset.univ.filter (fun u => pgInc u l) = Finset.univ.filter (fun u => pgInc l u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pgInc_symm]
  rw [hEq, card_pgInc]

lemma exists_unique_common_inc_of_ne {p : ℕ} [Fact p.Prime] {l1 l2 : PG2 p} (hne : l1 ≠ l2) :
    ∃! u : PG2 p, pgInc u l1 ∧ pgInc u l2 := by
  have hcne : cross3 (toVec l1) (toVec l2) ≠ (0, 0, 0) := by
    intro h0
    exact hne ((cross3_toVec_eq_zero_iff l1 l2).mp h0)
  obtain ⟨k, hk0, hnorm⟩ := normalize_spec (cross3 (toVec l1) (toVec l2)) hcne
  refine ⟨normalize (cross3 (toVec l1) (toVec l2)), ⟨?_, ?_⟩, ?_⟩
  · unfold pgInc
    rw [hnorm, dot3_smul_left, dot3_cross3_left, mul_zero]
  · unfold pgInc
    rw [hnorm, dot3_smul_left, dot3_cross3_right, mul_zero]
  · intro u ⟨hu1, hu2⟩
    apply (cross3_toVec_eq_zero_iff u _).mp
    rw [hnorm, cross3_smul_right, cross3_triple]
    unfold pgInc at hu1 hu2
    rw [hu1, hu2]
    ext <;> dsimp <;> ring

lemma exists_common_inc {p : ℕ} [Fact p.Prime] (l1 l2 : PG2 p) :
    ∃ u : PG2 p, pgInc u l1 ∧ pgInc u l2 := by
  by_cases h : l1 = l2
  · subst h
    have hpos : 0 < (Finset.univ.filter (fun u => pgInc u l1)).card := by
      rw [card_pgInc_left]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨u, hu, hu⟩
  · obtain ⟨u, hu, _⟩ := exists_unique_common_inc_of_ne h
    exact ⟨u, hu⟩

lemma exists_inc_not_inc {p : ℕ} [Fact p.Prime] {l1 l2 : PG2 p} (hne : l1 ≠ l2) :
    ∃ u : PG2 p, pgInc u l1 ∧ ¬ pgInc u l2 := by
  obtain ⟨u0, _, huniq⟩ := exists_unique_common_inc_of_ne hne
  have hcard : ({u0} : Finset (PG2 p)).card < (Finset.univ.filter (fun u => pgInc u l1)).card := by
    rw [Finset.card_singleton, card_pgInc_left]
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨u, hu1, hu0⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1
  simp only [Finset.mem_singleton] at hu0
  refine ⟨u, hu1, fun hu2 => hu0 (huniq u ⟨hu1, hu2⟩)⟩

lemma exists_not_inc_both {p : ℕ} [Fact p.Prime] (l1 l2 : PG2 p) :
    ∃ v : PG2 p, ¬ pgInc v l1 ∧ ¬ pgInc v l2 := by
  let S1 := Finset.univ.filter (fun v : PG2 p => pgInc v l1)
  let S2 := Finset.univ.filter (fun v : PG2 p => pgInc v l2)
  have hlt : (S1 ∪ S2).card < (Finset.univ : Finset (PG2 p)).card := by
    have hle : (S1 ∪ S2).card ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    have hs1 : S1.card = p + 1 := card_pgInc_left l1
    have hs2 : S2.card = p + 1 := card_pgInc_left l2
    have huniv : (Finset.univ : Finset (PG2 p)).card = p ^ 2 + p + 1 := by
      rw [Finset.card_univ, card_pg2]
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    nlinarith
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  push Not at hv
  exact ⟨v, hv⟩

end ProjectivePlane

section AEHKGraph

inductive Vert (r p M : ℕ) where
  | A (i : Fin (r - 1)) (u : PG2 p) : Vert r p M
  | B (i : Fin (r - 1)) (l : PG2 p) : Vert r p M
  | C (l : PG2 p) (t : Fin M) : Vert r p M
  deriving DecidableEq

def vertEquiv (r p M : ℕ) :
    Vert r p M ≃ (Fin (r - 1) × PG2 p) ⊕ (Fin (r - 1) × PG2 p) ⊕ (PG2 p × Fin M) where
  toFun
    | .A i u => Sum.inl (i, u)
    | .B i l => Sum.inr (Sum.inl (i, l))
    | .C l t => Sum.inr (Sum.inr (l, t))
  invFun
    | Sum.inl (i, u) => .A i u
    | Sum.inr (Sum.inl (i, l)) => .B i l
    | Sum.inr (Sum.inr (l, t)) => .C l t
  left_inv := by rintro (⟨i, u⟩ | ⟨i, l⟩ | ⟨l, t⟩) <;> rfl
  right_inv := by rintro (⟨i, u⟩ | ⟨i, l⟩ | ⟨l, t⟩) <;> rfl

instance instFintypeVert (r p M : ℕ) [NeZero p] : Fintype (Vert r p M) :=
  Fintype.ofEquiv _ (vertEquiv r p M).symm

lemma card_vert (r p M : ℕ) [NeZero p] :
    Fintype.card (Vert r p M) = (2 * (r - 1) + M) * (p ^ 2 + p + 1) := by
  rw [Fintype.card_congr (vertEquiv r p M)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_pg2]
  ring

def adjF {r p M : ℕ} : Vert r p M → Vert r p M → Prop
  | .A i _, .A j _ => i ≠ j
  | .A i u, .B j l => i ≠ j ∨ ¬ pgInc u l
  | .B j l, .A i u => i ≠ j ∨ ¬ pgInc u l
  | .A _ u, .C l _ => pgInc u l
  | .C l _, .A _ u => pgInc u l
  | .B _ l', .C l _ => l' = l
  | .C l _, .B _ l' => l' = l
  | _, _ => False

instance instDecidableRelAdjF {r p M : ℕ} : DecidableRel (adjF (r := r) (p := p) (M := M)) :=
  fun x y => by
    cases x <;> cases y <;> dsimp only [adjF] <;> infer_instance

lemma adjF_symm {r p M : ℕ} : Std.Symm (adjF (r := r) (p := p) (M := M)) :=
  ⟨fun x y h => by
    cases x <;> cases y <;> dsimp only [adjF] at h ⊢
    all_goals first | exact h.symm | exact h⟩

lemma adjF_loopless {r p M : ℕ} : Std.Irrefl (adjF (r := r) (p := p) (M := M)) :=
  ⟨fun x h => by
    cases x <;> dsimp only [adjF] at h
    exact h rfl⟩

def graphF (r p M : ℕ) : SimpleGraph (Vert r p M) where
  Adj := adjF
  symm := adjF_symm
  loopless := adjF_loopless

instance instDecidableRelGraphF {r p M : ℕ} : DecidableRel (graphF r p M).Adj :=
  instDecidableRelAdjF

def vertIdx {r p M : ℕ} (hr : 2 ≤ r) : Vert r p M → Fin (r - 1)
  | .A i _ => i
  | .B i _ => i
  | .C _ _ => ⟨0, by omega⟩

def vertTag {r p M : ℕ} : Vert r p M → Option (Fin (r - 1))
  | .A i _ => some i
  | .B _ _ => none
  | .C _ _ => none

lemma clique_card_le {r p M : ℕ} (hr : 2 ≤ r) (K : Finset (Vert r p M))
    (hK : (graphF r p M).IsClique (K : Set (Vert r p M))) : K.card ≤ r := by
  by_cases hC : ∃ l t, Vert.C l t ∈ K
  · rcases hC with ⟨l, t, hc⟩
    let K' := K.erase (.C l t)
    have hinj : Set.InjOn (vertIdx hr) (K' : Set (Vert r p M)) := by
      intro x hx y hy heq
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_erase] at hx hy
      have hxc : adjF x (.C l t) := hK hx.2 hc hx.1
      have hyc : adjF y (.C l t) := hK hy.2 hc hy.1
      have hxy : adjF x y := hK hx.2 hy.2 hne
      cases x with
      | A i u =>
        cases y with
        | A j v =>
          dsimp only [vertIdx] at heq
          dsimp only [adjF] at hxy
          exact hxy heq
        | B j l' =>
          dsimp only [vertIdx] at heq
          dsimp only [adjF] at hxc hyc hxy
          subst hyc
          rcases hxy with hneij | hnot
          · exact hneij heq
          · exact hnot hxc
        | C _ _ => exact hyc
      | B i l' =>
        cases y with
        | A j v =>
          dsimp only [vertIdx] at heq
          dsimp only [adjF] at hxc hyc hxy
          subst hxc
          rcases hxy with hneji | hnot
          · exact hneji heq.symm
          · exact hnot hyc
        | B _ _ => exact hxy
        | C _ _ => exact hyc
      | C _ _ => exact hxc
    have hK'card : K'.card ≤ r - 1 := by
      calc K'.card = (K'.image (vertIdx hr)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (r - 1))).card := Finset.card_le_univ _
        _ = r - 1 := by simp
    have hadd : K'.card + 1 = K.card := Finset.card_erase_add_one hc
    omega
  · push Not at hC
    have hinj : Set.InjOn (vertTag (r := r) (p := p) (M := M)) (K : Set (Vert r p M)) := by
      intro x hx y hy heq
      by_contra hne
      rw [Finset.mem_coe] at hx hy
      have hxy : adjF x y := hK hx hy hne
      cases x with
      | A i u =>
        cases y with
        | A j v =>
          dsimp only [vertTag] at heq
          dsimp only [adjF] at hxy
          exact hxy (Option.some.inj heq)
        | B _ _ => simp [vertTag] at heq
        | C l t => exact hC l t hy
      | B _ _ =>
        cases y with
        | A _ _ => simp [vertTag] at heq
        | B _ _ => exact hxy
        | C l t => exact hC l t hy
      | C l t => exact hC l t hx
    calc K.card = (K.image vertTag).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Option (Fin (r - 1)))).card := Finset.card_le_univ _
      _ = r := by
        simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
        omega

lemma exists_clique_card_eq {r p M : ℕ} (hr : 2 ≤ r) (hM : 0 < M) :
    ∃ K : Finset (Vert r p M), (graphF r p M).IsClique (K : Set (Vert r p M)) ∧ K.card = r := by
  let c0 : Vert r p M := .C .inf ⟨0, hM⟩
  let Aset : Finset (Vert r p M) := Finset.univ.image (fun i : Fin (r - 1) => Vert.A i (.line 0))
  refine ⟨insert c0 Aset, ?_, ?_⟩
  · intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact absurd rfl hne
      · simp only [Aset, Finset.mem_image, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨j, rfl⟩
        change pgInc (.line 0) .inf
        simp [pgInc, dot3, toVec]
    · simp only [Aset, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨i, rfl⟩
      rcases hy with rfl | hy
      · change pgInc (.line 0) .inf
        simp [pgInc, dot3, toVec]
      · simp only [Aset, Finset.mem_image, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨j, rfl⟩
        change i ≠ j
        intro hij
        subst hij
        exact hne rfl
  · have hnotmem : c0 ∉ Aset := by
      simp [c0, Aset]
    rw [Finset.card_insert_of_notMem hnotmem]
    have hinj : Function.Injective (fun i : Fin (r - 1) => Vert.A (p := p) (M := M) i (.line 0)) := by
      intro i j h
      injection h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega

def witnessAllA {r p M : ℕ} (u : PG2 p) : Finset (Vert r p M) :=
  Finset.univ.image (fun i : Fin (r - 1) => Vert.A i u)

lemma witnessAllA_card {r p M : ℕ} (u : PG2 p) : (witnessAllA (r := r) (M := M) u).card = r - 1 := by
  have hinj : Function.Injective (fun i : Fin (r - 1) => Vert.A (p := p) (M := M) i u) := by
    intro i j h; injection h
  rw [witnessAllA, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma witnessAllA_clique {r p M : ℕ} (u : PG2 p) :
    (graphF r p M).IsClique (witnessAllA (r := r) (M := M) u : Set (Vert r p M)) := by
  intro x hx y hy hne
  simp only [Finset.mem_coe, witnessAllA, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  rcases hx with ⟨i, rfl⟩
  rcases hy with ⟨j, rfl⟩
  change i ≠ j
  intro hij
  subst hij
  exact hne rfl

def witnessReplaceB {r p M : ℕ} (i : Fin (r - 1)) (l v : PG2 p) : Finset (Vert r p M) :=
  insert (.B i l) ((Finset.univ.erase i).image (fun j => Vert.A j v))

lemma witnessReplaceB_card {r p M : ℕ} (i : Fin (r - 1)) (l v : PG2 p) :
    (witnessReplaceB (r := r) (M := M) i l v).card = r - 1 := by
  unfold witnessReplaceB
  have hnotmem : Vert.B (p := p) (M := M) i l ∉
      (Finset.univ.erase i).image (fun j => Vert.A j v) := by
    simp
  rw [Finset.card_insert_of_notMem hnotmem]
  have hinj : Function.Injective (fun j : Fin (r - 1) => Vert.A (p := p) (M := M) j v) := by
    intro j1 j2 h; injection h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  have hi : 0 < r - 1 := Fin.pos i
  omega

lemma witnessReplaceB_clique {r p M : ℕ} (i : Fin (r - 1)) (l v : PG2 p) :
    (graphF r p M).IsClique (witnessReplaceB (r := r) (M := M) i l v : Set (Vert r p M)) := by
  intro x hx y hy hne
  simp only [Finset.mem_coe, witnessReplaceB, Finset.mem_insert, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true] at hx hy
  rcases hx with rfl | ⟨j, hj, rfl⟩
  · rcases hy with rfl | ⟨k, hk, rfl⟩
    · exact absurd rfl hne
    · exact Or.inl hk
  · rcases hy with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl hj
    · change j ≠ k
      intro hjk
      subst hjk
      exact hne rfl

def witnessReplaceC {r p M : ℕ} (i : Fin (r - 1)) (l : PG2 p) (t0 : Fin M) (u : PG2 p) :
    Finset (Vert r p M) :=
  insert (.C l t0) ((Finset.univ.erase i).image (fun j => Vert.A j u))

lemma witnessReplaceC_card {r p M : ℕ} (i : Fin (r - 1)) (l : PG2 p) (t0 : Fin M) (u : PG2 p) :
    (witnessReplaceC i l t0 u).card = r - 1 := by
  unfold witnessReplaceC
  have hnotmem : Vert.C (r := r) l t0 ∉
      (Finset.univ.erase i).image (fun j => Vert.A j u) := by
    simp
  rw [Finset.card_insert_of_notMem hnotmem]
  have hinj : Function.Injective (fun j : Fin (r - 1) => Vert.A (p := p) (M := M) j u) := by
    intro j1 j2 h; injection h
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  have hi : 0 < r - 1 := Fin.pos i
  omega

lemma witnessReplaceC_clique {r p M : ℕ} (i : Fin (r - 1)) (l : PG2 p) (t0 : Fin M) (u : PG2 p)
    (hinc : pgInc u l) :
    (graphF r p M).IsClique (witnessReplaceC i l t0 u : Set (Vert r p M)) := by
  intro x hx y hy hne
  simp only [Finset.mem_coe, witnessReplaceC, Finset.mem_insert, Finset.mem_image,
    Finset.mem_erase, Finset.mem_univ, and_true] at hx hy
  rcases hx with rfl | ⟨j, _, rfl⟩
  · rcases hy with rfl | ⟨k, _, rfl⟩
    · exact absurd rfl hne
    · exact hinc
  · rcases hy with rfl | ⟨k, _, rfl⟩
    · exact hinc
    · change j ≠ k
      intro hjk
      subst hjk
      exact hne rfl

lemma graphF_saturated {r p M : ℕ} [Fact p.Prime] (hM : 0 < M) :
    ∀ x y : Vert r p M, x ≠ y → ¬ (graphF r p M).Adj x y →
      ∃ W : Finset (Vert r p M), W.card = r - 1 ∧
        (graphF r p M).IsClique (W : Set (Vert r p M)) ∧
        ∀ w ∈ W, (graphF r p M).Adj w x ∧ (graphF r p M).Adj w y := by
  let t0 : Fin M := ⟨0, hM⟩
  have hAC : ∀ (i : Fin (r - 1)) (u l : PG2 p) (t : Fin M), ¬ pgInc u l →
      ∃ W : Finset (Vert r p M), W.card = r - 1 ∧
        (graphF r p M).IsClique (W : Set (Vert r p M)) ∧
        ∀ w ∈ W, (graphF r p M).Adj w (.A i u) ∧ (graphF r p M).Adj w (.C l t) := by
    intro i u l t hnot
    obtain ⟨v, hv, _⟩ := exists_common_inc l l
    refine ⟨witnessReplaceB i l v, witnessReplaceB_card i l v, witnessReplaceB_clique i l v, ?_⟩
    intro w hw
    simp only [witnessReplaceB, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true] at hw
    rcases hw with rfl | ⟨j, hj, rfl⟩
    · exact ⟨Or.inr hnot, rfl⟩
    · exact ⟨hj, hv⟩
  have hBC : ∀ (i : Fin (r - 1)) (l' l : PG2 p) (t : Fin M), l' ≠ l →
      ∃ W : Finset (Vert r p M), W.card = r - 1 ∧
        (graphF r p M).IsClique (W : Set (Vert r p M)) ∧
        ∀ w ∈ W, (graphF r p M).Adj w (.B i l') ∧ (graphF r p M).Adj w (.C l t) := by
    intro i l' l t hne
    obtain ⟨v, hvl, hvl'⟩ := exists_inc_not_inc hne.symm
    refine ⟨witnessAllA v, witnessAllA_card v, witnessAllA_clique v, ?_⟩
    intro w hw
    simp only [witnessAllA, Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨j, rfl⟩
    exact ⟨Or.inr hvl', hvl⟩
  have hAB : ∀ (i : Fin (r - 1)) (u l : PG2 p), pgInc u l →
      ∃ W : Finset (Vert r p M), W.card = r - 1 ∧
        (graphF r p M).IsClique (W : Set (Vert r p M)) ∧
        ∀ w ∈ W, (graphF r p M).Adj w (.A i u) ∧ (graphF r p M).Adj w (.B i l) := by
    intro i u l hinc
    refine ⟨witnessReplaceC i l t0 u, witnessReplaceC_card i l t0 u,
      witnessReplaceC_clique i l t0 u hinc, ?_⟩
    intro w hw
    simp only [witnessReplaceC, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true] at hw
    rcases hw with rfl | ⟨j, hj, rfl⟩
    · exact ⟨hinc, rfl⟩
    · exact ⟨hj, Or.inl hj⟩
  intro x y _ hnadj
  cases x with
  | A i u =>
    cases y with
    | A j v =>
      have hij : i = j := by
        change ¬ (i ≠ j) at hnadj
        push Not at hnadj
        exact hnadj
      subst hij
      obtain ⟨l, hul, hvl⟩ := exists_common_inc u v
      rw [pgInc_symm] at hul hvl
      refine ⟨witnessReplaceC i l t0 u, witnessReplaceC_card i l t0 u,
        witnessReplaceC_clique i l t0 u hul, ?_⟩
      intro w hw
      simp only [witnessReplaceC, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true] at hw
      rcases hw with rfl | ⟨k, hk, rfl⟩
      · exact ⟨hul, hvl⟩
      · exact ⟨hk, hk⟩
    | B j l =>
      change ¬ (i ≠ j ∨ ¬ pgInc u l) at hnadj
      push Not at hnadj
      rcases hnadj with ⟨rfl, hinc⟩
      exact hAB i u l hinc
    | C l t =>
      change ¬ pgInc u l at hnadj
      exact hAC i u l t hnadj
  | B i l =>
    cases y with
    | A j u =>
      change ¬ (j ≠ i ∨ ¬ pgInc u l) at hnadj
      push Not at hnadj
      rcases hnadj with ⟨rfl, hinc⟩
      obtain ⟨W, hWc, hWcl, hWadj⟩ := hAB j u l hinc
      exact ⟨W, hWc, hWcl, fun w hw => (hWadj w hw).symm⟩
    | B j l2 =>
      obtain ⟨v, hv1, hv2⟩ := exists_not_inc_both l l2
      refine ⟨witnessAllA v, witnessAllA_card v, witnessAllA_clique v, ?_⟩
      intro w hw
      simp only [witnessAllA, Finset.mem_image, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨h, rfl⟩
      exact ⟨Or.inr hv1, Or.inr hv2⟩
    | C l2 t =>
      change ¬ (l = l2) at hnadj
      exact hBC i l l2 t hnadj
  | C l t =>
    cases y with
    | A j u =>
      change ¬ pgInc u l at hnadj
      obtain ⟨W, hWc, hWcl, hWadj⟩ := hAC j u l t hnadj
      exact ⟨W, hWc, hWcl, fun w hw => (hWadj w hw).symm⟩
    | B j l' =>
      change ¬ (l' = l) at hnadj
      obtain ⟨W, hWc, hWcl, hWadj⟩ := hBC j l' l t hnadj
      exact ⟨W, hWc, hWcl, fun w hw => (hWadj w hw).symm⟩
    | C l2 t2 =>
      obtain ⟨u, hu1, hu2⟩ := exists_common_inc l l2
      refine ⟨witnessAllA u, witnessAllA_card u, witnessAllA_clique u, ?_⟩
      intro w hw
      simp only [witnessAllA, Finset.mem_image, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨i, rfl⟩
      exact ⟨hu1, hu2⟩

lemma graphF_degree_le {r p M : ℕ} [Fact p.Prime] (v : Vert r p M) :
    (graphF r p M).degree v ≤ 2 * (r - 1) * (p ^ 2 + p + 1) + (p + 1) * M := by
  let setA : Finset (Vert r p M) :=
    (Finset.univ : Finset (Fin (r - 1) × PG2 p)).image (fun x => Vert.A x.1 x.2)
  let setB : Finset (Vert r p M) :=
    (Finset.univ : Finset (Fin (r - 1) × PG2 p)).image (fun x => Vert.B x.1 x.2)
  have hA : setA.card ≤ (r - 1) * (p ^ 2 + p + 1) := by
    calc setA.card ≤ (Finset.univ : Finset (Fin (r - 1) × PG2 p)).card := Finset.card_image_le
      _ = (r - 1) * (p ^ 2 + p + 1) := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_pg2]
  have hB : setB.card ≤ (r - 1) * (p ^ 2 + p + 1) := by
    calc setB.card ≤ (Finset.univ : Finset (Fin (r - 1) × PG2 p)).card := Finset.card_image_le
      _ = (r - 1) * (p ^ 2 + p + 1) := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_pg2]
  have h2AB : (r - 1) * (p ^ 2 + p + 1) + (r - 1) * (p ^ 2 + p + 1) =
      2 * (r - 1) * (p ^ 2 + p + 1) := by ring
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases v with
  | A i u =>
    let setC : Finset (Vert r p M) :=
      ((Finset.univ.filter (pgInc u)) ×ˢ (Finset.univ : Finset (Fin M))).image
        (fun x => Vert.C x.1 x.2)
    have hC : setC.card ≤ (p + 1) * M := by
      calc setC.card
          ≤ ((Finset.univ.filter (pgInc u)) ×ˢ (Finset.univ : Finset (Fin M))).card :=
            Finset.card_image_le
        _ = (Finset.univ.filter (pgInc u)).card * M := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ = (p + 1) * M := by rw [card_pgInc]
    have hsub : (graphF r p M).neighborFinset (.A i u) ⊆ setA ∪ setB ∪ setC := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      cases w with
      | A j v =>
        apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(j, v), Finset.mem_univ _, rfl⟩
      | B j l =>
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(j, l), Finset.mem_univ _, rfl⟩
      | C l t =>
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(l, t), ?_, rfl⟩
        rw [Finset.mem_product]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, Finset.mem_univ _⟩
    calc ((graphF r p M).neighborFinset (.A i u)).card
        ≤ (setA ∪ setB ∪ setC).card := Finset.card_le_card hsub
      _ ≤ (setA ∪ setB).card + setC.card := Finset.card_union_le _ _
      _ ≤ setA.card + setB.card + setC.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 2 * (r - 1) * (p ^ 2 + p + 1) + (p + 1) * M := by omega
  | B i l =>
    let setC : Finset (Vert r p M) :=
      (Finset.univ : Finset (Fin M)).image (fun t => Vert.C l t)
    have hC : setC.card ≤ M := by
      calc setC.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
        _ = M := by simp
    have hsub : (graphF r p M).neighborFinset (.B i l) ⊆ setA ∪ setC := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      cases w with
      | A j u =>
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(j, u), Finset.mem_univ _, rfl⟩
      | B _ _ => exact absurd hw id
      | C l' t =>
        change l = l' at hw
        subst hw
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    have hMle : M ≤ (p + 1) * M := Nat.le_mul_of_pos_left M (Nat.succ_pos p)
    calc ((graphF r p M).neighborFinset (.B i l)).card
        ≤ (setA ∪ setC).card := Finset.card_le_card hsub
      _ ≤ setA.card + setC.card := Finset.card_union_le _ _
      _ ≤ 2 * (r - 1) * (p ^ 2 + p + 1) + (p + 1) * M := by omega
  | C l t =>
    have hsub : (graphF r p M).neighborFinset (.C l t) ⊆ setA ∪ setB := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      cases w with
      | A j u =>
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨(j, u), Finset.mem_univ _, rfl⟩
      | B j l' =>
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(j, l'), Finset.mem_univ _, rfl⟩
      | C _ _ => exact absurd hw id
    calc ((graphF r p M).neighborFinset (.C l t)).card
        ≤ (setA ∪ setB).card := Finset.card_le_card hsub
      _ ≤ setA.card + setB.card := Finset.card_union_le _ _
      _ ≤ 2 * (r - 1) * (p ^ 2 + p + 1) + (p + 1) * M := by omega

lemma graphF_degree_bound {r p : ℕ} [Fact p.Prime] (hp : 4 * r ≤ p)
    (v : Vert r p (8 * r ^ 2)) :
    2 * r * (graphF r p (8 * r ^ 2)).degree v ≤ Fintype.card (Vert r p (8 * r ^ 2)) := by
  rw [card_vert]
  have hdeg := graphF_degree_le (r := r) (p := p) (M := 8 * r ^ 2) v
  set Q := p ^ 2 + p + 1
  have hQ : 4 * r * (p + 1) ≤ Q := by
    dsimp only [Q]
    nlinarith
  have h1 : 2 * r * (2 * (r - 1) * Q) ≤ 4 * r ^ 2 * Q := by
    calc 2 * r * (2 * (r - 1) * Q) = (r - 1) * (4 * r * Q) := by ring
      _ ≤ r * (4 * r * Q) := Nat.mul_le_mul_right _ (Nat.sub_le r 1)
      _ = 4 * r ^ 2 * Q := by ring
  have h2 : 2 * r * ((p + 1) * (8 * r ^ 2)) ≤ 4 * r ^ 2 * Q := by
    have hmul : 2 * r * ((p + 1) * (8 * r ^ 2)) = 4 * r ^ 2 * (4 * r * (p + 1)) := by ring
    rw [hmul]
    exact Nat.mul_le_mul_left (4 * r ^ 2) hQ
  calc 2 * r * (graphF r p (8 * r ^ 2)).degree v
      ≤ 2 * r * (2 * (r - 1) * Q + (p + 1) * (8 * r ^ 2)) := Nat.mul_le_mul_left _ hdeg
    _ = 2 * r * (2 * (r - 1) * Q) + 2 * r * ((p + 1) * (8 * r ^ 2)) := Nat.mul_add _ _ _
    _ ≤ 4 * r ^ 2 * Q + 4 * r ^ 2 * Q := Nat.add_le_add h1 h2
    _ = 8 * r ^ 2 * Q := by ring
    _ ≤ (2 * (r - 1) + 8 * r ^ 2) * Q := Nat.mul_le_mul_right Q (Nat.le_add_left _ _)

end AEHKGraph

theorem exists_sparse_saturated (r : ℕ) (hr : 2 ≤ r) :
    ∃ (n : ℕ) (F : SimpleGraph (Fin n)) (_ : DecidableRel F.Adj),
      4 * r ≤ n ∧
      (∀ K : Finset (Fin n), F.IsClique (K : Set (Fin n)) → K.card ≤ r) ∧
      (∃ K : Finset (Fin n), F.IsClique (K : Set (Fin n)) ∧ K.card = r) ∧
      (∀ x y : Fin n, x ≠ y → ¬ F.Adj x y →
        ∃ W : Finset (Fin n), W.card = r - 1 ∧ F.IsClique (W : Set (Fin n)) ∧
          ∀ w ∈ W, F.Adj w x ∧ F.Adj w y) ∧
      (∀ v : Fin n, 2 * r * F.degree v ≤ n) := by
  obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (4 * r)
  have : Fact p.Prime := ⟨hpprime⟩
  let M : ℕ := 8 * r ^ 2
  have hM : 0 < M := by dsimp only [M]; positivity
  let G : SimpleGraph (Vert r p M) := graphF r p M
  let n : ℕ := Fintype.card (Vert r p M)
  let e : Vert r p M ≃ Fin n := Fintype.equivFin (Vert r p M)
  let F : SimpleGraph (Fin n) := G.comap e.symm
  have hdec : DecidableRel F.Adj := fun x y => instDecidableRelGraphF (e.symm x) (e.symm y)
  refine ⟨n, F, hdec, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [n, M]
    rw [card_vert]
    nlinarith
  · intro K hK
    let K0 : Finset (Vert r p M) := K.map e.symm.toEmbedding
    have hK0 : G.IsClique (K0 : Set (Vert r p M)) := by
      intro u hu v hv huv
      simp only [Finset.mem_coe, K0, Finset.mem_map, Equiv.toEmbedding_apply] at hu hv
      rcases hu with ⟨x, hx, rfl⟩
      rcases hv with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h => huv (congrArg e.symm h)
      exact hK hx hy hxy
    have hle := clique_card_le hr K0 hK0
    simpa only [K0, Finset.card_map] using hle
  · obtain ⟨K0, hK0cl, hK0card⟩ := exists_clique_card_eq (r := r) (p := p) (M := M) hr hM
    refine ⟨K0.map e.toEmbedding, ?_, by rw [Finset.card_map, hK0card]⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hxy (congrArg e h)
    change G.Adj (e.symm (e u)) (e.symm (e v))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact hK0cl hu hv huv
  · intro x y hxy hnadj
    have hne' : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
    have hnadj' : ¬ G.Adj (e.symm x) (e.symm y) := hnadj
    obtain ⟨W0, hW0c, hW0cl, hW0adj⟩ := graphF_saturated (r := r) (p := p) hM _ _ hne' hnadj'
    refine ⟨W0.map e.toEmbedding, by rw [Finset.card_map, hW0c], ?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply] at ha hb
      rcases ha with ⟨u, hu, rfl⟩
      rcases hb with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hab (congrArg e h)
      change G.Adj (e.symm (e u)) (e.symm (e v))
      rw [e.symm_apply_apply, e.symm_apply_apply]
      exact hW0cl hu hv huv
    · intro w hw
      simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hw
      rcases hw with ⟨u, hu, rfl⟩
      change G.Adj (e.symm (e u)) (e.symm x) ∧ G.Adj (e.symm (e u)) (e.symm y)
      rw [e.symm_apply_apply]
      exact hW0adj u hu
  · intro v
    have hdegEq : F.degree v = G.degree (e.symm v) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hset : F.neighborFinset v = (G.neighborFinset (e.symm v)).map e.toEmbedding := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · intro h
          exact ⟨e.symm w, h, e.apply_symm_apply w⟩
        · rintro ⟨u, hu, rfl⟩
          change G.Adj (e.symm v) (e.symm (e u))
          rwa [e.symm_apply_apply]
      rw [hset, Finset.card_map]
    rw [hdegEq]
    exact graphF_degree_bound hpge (e.symm v)

end Arxiv2505_Mod1


namespace Arxiv2505_Mod2

open SimpleGraph

/-- Explicit bijection between `Fin n × Bool` and `Fin (2 * n)`. -/
def pairEquiv (n : ℕ) : Fin n × Bool ≃ Fin (2 * n) where
  toFun p := if p.2 then ⟨p.1.1 + n, by omega⟩ else ⟨p.1.1, by omega⟩
  invFun x := if h : x.1 < n then (⟨x.1, h⟩, false) else (⟨x.1 - n, by omega⟩, true)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, b⟩
    cases b with
    | false => simp [hi]
    | true =>
      have hnot : ¬ i + n < n := by omega
      simp [hnot]
  right_inv x := by
    rcases x with ⟨i, hi⟩
    by_cases h : i < n
    · simp [h]
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      ext
      dsimp
      omega

/-- The 2-solid blowup of `Fᶜ` on `Fin (2 * n)`. -/
def twoSolid {n : ℕ} (F : SimpleGraph (Fin n)) : SimpleGraph (Fin (2 * n)) :=
  Fᶜ.comap (fun x => ((pairEquiv n).symm x).1)

instance twoSolidDecidableRel {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] :
    DecidableRel (twoSolid F).Adj := by
  intro x y
  dsimp [twoSolid, SimpleGraph.comap]
  infer_instance

lemma twoSolid_adj {n : ℕ} (F : SimpleGraph (Fin n)) (x y : Fin (2 * n)) :
    (twoSolid F).Adj x y ↔ Fᶜ.Adj ((pairEquiv n).symm x).1 ((pairEquiv n).symm y).1 :=
  Iff.rfl

/-- `twoSolid F` is not the complete graph when `0 < n`. -/
lemma twoSolid_ne_top {n : ℕ} (F : SimpleGraph (Fin n)) (hn : 0 < n) :
    twoSolid F ≠ ⊤ := by
  intro htop
  let v0 : Fin n := ⟨0, hn⟩
  let x0 := pairEquiv n (v0, false)
  let x1 := pairEquiv n (v0, true)
  have hne : x0 ≠ x1 := by
    intro heq
    have := (pairEquiv n).injective heq
    simp at this
  have hadj : (twoSolid F).Adj x0 x1 := by
    rw [htop]
    exact hne
  rw [twoSolid_adj] at hadj
  simp [x0, x1] at hadj

/-- Complementary degrees sum to `n - 1` on `Fin n`. -/
lemma degree_compl_add_degree {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (v : Fin n) : Fᶜ.degree v + F.degree v = n - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (Fᶜ.neighborFinset v) (F.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
    exact hw1.2 hw2
  have hunion : Fᶜ.neighborFinset v ∪ F.neighborFinset v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (⟨hne, _⟩ | hadj)
      · exact hne.symm
      · exact (F.ne_of_adj hadj).symm
    · intro hne
      by_cases hadj : F.Adj v w
      · exact Or.inr hadj
      · exact Or.inl ⟨hne.symm, hadj⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

/-- Every vertex in `twoSolid F` has degree twice the degree of its projection in `Fᶜ`. -/
lemma twoSolid_degree {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (x : Fin (2 * n)) :
    (twoSolid F).degree x = 2 * Fᶜ.degree ((pairEquiv n).symm x).1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (twoSolid F).neighborFinset x =
      (Fᶜ.neighborFinset ((pairEquiv n).symm x).1 ×ˢ (Finset.univ : Finset Bool)).map
        (pairEquiv n).toEmbedding := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, twoSolid_adj, Finset.mem_map, Finset.mem_product,
      Finset.mem_univ, and_true, Equiv.coe_toEmbedding]
    constructor
    · intro hadj
      refine ⟨(pairEquiv n).symm y, hadj, (pairEquiv n).apply_symm_apply y⟩
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
  rw [hset, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- Minimum degree bound for `twoSolid F`. -/
lemma twoSolid_minDegree_bound {n r : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hn : 0 < n) (hdeg : ∀ v : Fin n, 2 * r * F.degree v ≤ n) :
    2 * r * (n - 1) ≤ r * (twoSolid F).minDegree + n := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx⟩ := (twoSolid F).exists_minimal_degree_vertex
  rw [hx, twoSolid_degree]
  set v := ((pairEquiv n).symm x).1
  have hsum := degree_compl_add_degree F v
  have hv := hdeg v
  have h1 : 2 * r * (n - 1) = r * (2 * Fᶜ.degree v) + 2 * r * F.degree v := by
    rw [← hsum]
    ring
  omega

/-- The set of toughness ratios for any graph is bounded below by 0. -/
lemma toughness_bddBelow {m : ℕ} (G : SimpleGraph (Fin m)) :
    BddBelow {t : ℝ | ∃ S : Finset (Fin m),
      2 ≤ Nat.card (G.induce ((S : Set (Fin m))ᶜ)).ConnectedComponent ∧
      t = (S.card : ℝ) / (Nat.card (G.induce ((S : Set (Fin m))ᶜ)).ConnectedComponent : ℝ)} := by
  refine ⟨0, ?_⟩
  rintro t ⟨S, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound on toughness from a clique `K` of size `r` in `F`. -/
lemma twoSolid_toughness_le {n r : ℕ} (F : SimpleGraph (Fin n))
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (K : Finset (Fin n)) (hK : F.IsClique (K : Set (Fin n))) (hK_card : K.card = r) :
    OMA.S_arxiv_2505_08131.toughness (twoSolid F) ≤ ((n : ℝ) - (r : ℝ)) / (r : ℝ) ∧
    {t : ℝ | ∃ S : Finset (Fin (2 * n)),
      2 ≤ Nat.card ((twoSolid F).induce ((S : Set (Fin (2 * n)))ᶜ)).ConnectedComponent ∧
      t = (S.card : ℝ) /
        (Nat.card ((twoSolid F).induce ((S : Set (Fin (2 * n)))ᶜ)).ConnectedComponent : ℝ)}.Nonempty := by
  let S : Finset (Fin (2 * n)) :=
    (Kᶜ ×ˢ (Finset.univ : Finset Bool)).map (pairEquiv n).toEmbedding
  have hmemS : ∀ x : Fin (2 * n), x ∈ S ↔ ((pairEquiv n).symm x).1 ∉ K := by
    intro x
    simp only [S, Finset.mem_map, Finset.mem_product, Finset.mem_compl, Finset.mem_univ,
      and_true, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · intro hx
      exact ⟨(pairEquiv n).symm x, hx, (pairEquiv n).apply_symm_apply x⟩
  have hScard : S.card = 2 * (n - r) := by
    simp only [S, Finset.card_map, Finset.card_product, Finset.card_compl, Fintype.card_fin,
      Finset.card_univ, Fintype.card_bool, hK_card]
    ring
  let VS : Set (Fin (2 * n)) := (S : Set (Fin (2 * n)))ᶜ
  let G' := (twoSolid F).induce VS
  have hno_edge : ∀ a b : VS, ¬ G'.Adj a b := by
    intro a b hadj
    change Fᶜ.Adj ((pairEquiv n).symm a.1).1 ((pairEquiv n).symm b.1).1 at hadj
    have ha : ((pairEquiv n).symm a.1).1 ∈ K := by
      have : a.1 ∉ S := a.2
      rw [hmemS] at this
      push Not at this
      exact this
    have hb : ((pairEquiv n).symm b.1).1 ∈ K := by
      have : b.1 ∉ S := b.2
      rw [hmemS] at this
      push Not at this
      exact this
    exact hadj.2 (hK ha hb hadj.1)
  have hreach_eq : ∀ a b : VS, G'.Reachable a b → a = b := by
    intro a b ⟨p⟩
    cases p with
    | nil => rfl
    | cons h _ => exact absurd h (hno_edge _ _)
  have hmk_bij : Function.Bijective G'.connectedComponentMk := by
    refine ⟨?_, fun C => ⟨C.out, Quot.out_eq C⟩⟩
    intro a b hab
    exact hreach_eq a b (SimpleGraph.ConnectedComponent.exact hab)
  let eV : {v : Fin n // v ∈ K} × Bool ≃ VS :=
    { toFun := fun p => ⟨pairEquiv n (p.1.1, p.2), by
        change pairEquiv n (p.1.1, p.2) ∉ S
        rw [hmemS]
        simp [p.1.2]⟩
      invFun := fun a => (⟨((pairEquiv n).symm a.1).1, by
        have : a.1 ∉ S := a.2
        rw [hmemS] at this
        push Not at this
        exact this⟩, ((pairEquiv n).symm a.1).2)
      left_inv := fun ⟨⟨v, hv⟩, b⟩ => by simp
      right_inv := fun ⟨x, hx⟩ => by
        ext
        simp }
  have hcard_bool : Nat.card Bool = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have hcard_comp : Nat.card G'.ConnectedComponent = 2 * r := by
    rw [← Nat.card_congr (Equiv.ofBijective G'.connectedComponentMk hmk_bij),
      ← Nat.card_congr eV, Nat.card_prod, hcard_bool]
    have hKsub : Nat.card {v : Fin n // v ∈ K} = K.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hKsub, hK_card]
    ring
  have hmem_set : (S.card : ℝ) / (Nat.card G'.ConnectedComponent : ℝ) ∈
      {t : ℝ | ∃ S : Finset (Fin (2 * n)),
        2 ≤ Nat.card ((twoSolid F).induce ((S : Set (Fin (2 * n)))ᶜ)).ConnectedComponent ∧
        t = (S.card : ℝ) /
          (Nat.card ((twoSolid F).induce ((S : Set (Fin (2 * n)))ᶜ)).ConnectedComponent : ℝ)} :=
    ⟨S, by change 2 ≤ Nat.card G'.ConnectedComponent; omega, rfl⟩
  refine ⟨?_, ⟨_, hmem_set⟩⟩
  have hle : OMA.S_arxiv_2505_08131.toughness (twoSolid F) ≤
      (S.card : ℝ) / (Nat.card G'.ConnectedComponent : ℝ) :=
    csInf_le (toughness_bddBelow (twoSolid F)) hmem_set
  have heq : (S.card : ℝ) / (Nat.card G'.ConnectedComponent : ℝ) =
      ((n : ℝ) - (r : ℝ)) / (r : ℝ) := by
    rw [hScard, hcard_comp]
    have hr_pos : (r : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrn, Nat.cast_ofNat]
    field_simp [hr_pos]
  linarith

/-- Lower bound on the toughness ratio for any vertex cut `S` of `twoSolid F`. -/
lemma twoSolid_cut_ratio_ge {n r : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hr : 2 ≤ r) (hn : 4 * r ≤ n)
    (hfree : ∀ K : Finset (Fin n), F.IsClique (K : Set (Fin n)) → K.card ≤ r)
    (hdeg : ∀ v : Fin n, 2 * r * F.degree v ≤ n)
    (S : Finset (Fin (2 * n)))
    (hc : 2 ≤ Nat.card ((twoSolid F).induce ((S : Set (Fin (2 * n)))ᶜ)).ConnectedComponent) :
    ((n : ℝ) - (r : ℝ)) / (r : ℝ) ≤
      (S.card : ℝ) /
        (Nat.card ((twoSolid F).induce ((S : Set (Fin (2 * n)))ᶜ)).ConnectedComponent : ℝ) := by
  classical
  let G := twoSolid F
  let VS : Set (Fin (2 * n)) := (S : Set (Fin (2 * n)))ᶜ
  let G_S := G.induce VS
  let c := Nat.card G_S.ConnectedComponent
  change 2 ≤ c at hc
  change ((n : ℝ) - (r : ℝ)) / (r : ℝ) ≤ (S.card : ℝ) / (c : ℝ)
  have hmain : c * (n - r) ≤ r * S.card := by
    let A : Finset (Fin n) :=
      Finset.univ.filter (fun v => pairEquiv n (v, false) ∈ S ∧ pairEquiv n (v, true) ∈ S)
    have h2A_le_S : 2 * A.card ≤ S.card := by
      have hsub : (A ×ˢ (Finset.univ : Finset Bool)).map (pairEquiv n).toEmbedding ⊆ S := by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true,
          Equiv.coe_toEmbedding] at hx
        rcases hx with ⟨⟨v, b⟩, hvA, rfl⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
        cases b
        · exact hvA.1
        · exact hvA.2
      have hcard := Finset.card_le_card hsub
      simp only [Finset.card_map, Finset.card_product, Finset.card_univ,
        Fintype.card_bool] at hcard
      omega
    let H := Fᶜ
    let VA : Set (Fin n) := (A : Set (Fin n))ᶜ
    let H' := H.induce VA
    let I1 : Finset (Fin n) :=
      Finset.univ.filter (fun v => v ∉ A ∧ ∀ w : Fin n, w ∉ A → ¬ H.Adj v w)
    let i1 := I1.card
    have hnotA_exists : ∀ v : Fin n, v ∉ A → ∃ b : Bool, pairEquiv n (v, b) ∉ S := by
      intro v hv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [not_and_or] at hv
      rcases hv with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    have hnotS_notA : ∀ x : Fin (2 * n), x ∉ S → ((pairEquiv n).symm x).1 ∉ A := by
      intro x hx hvA
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
      have hx_eq : pairEquiv n (((pairEquiv n).symm x).1, ((pairEquiv n).symm x).2) = x :=
        (pairEquiv n).apply_symm_apply x
      cases hb : ((pairEquiv n).symm x).2
      · rw [hb] at hx_eq
        exact hx (hx_eq ▸ hvA.1)
      · rw [hb] at hx_eq
        exact hx (hx_eq ▸ hvA.2)
    let proj : VS → VA :=
      fun x => ⟨((pairEquiv n).symm x.1).1, hnotS_notA x.1 x.2⟩
    let projHom : G_S →g H' :=
      { toFun := proj
        map_rel' := fun hadj => hadj }
    let projComp : G_S.ConnectedComponent → H'.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map projHom
    have hprojComp_mk : ∀ x : VS,
        projComp (G_S.connectedComponentMk x) = H'.connectedComponentMk (proj x) :=
      fun _ => rfl
    have hI1_isolated : ∀ u : VA,
        u.1 ∈ I1 ↔ ∀ w : VA, ¬ H'.Adj u w := by
      intro u
      simp only [I1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩ w hadj
        exact h w.1 w.2 hadj
      · intro h
        refine ⟨u.2, fun w hw hadj => h ⟨w, hw⟩ hadj⟩
    have hI1_reach_eq : ∀ u w : VA,
        u.1 ∈ I1 → H'.Reachable u w → u = w := by
      intro u w hu ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj ((hI1_isolated u).mp hu _)
    have hlift_walk_aux : ∀ {u v : VA} (p : H'.Walk u v), 1 ≤ p.length →
        ∀ x y : VS, proj x = u → proj y = v → G_S.Reachable x y := by
      intro u v p
      induction p with
      | nil => intro h; simp at h
      | @cons a b d hadj q ih =>
        intro _ x y hx hy
        cases q with
        | nil =>
          have hxy : G_S.Adj x y := by
            change H'.Adj (proj x) (proj y)
            rw [hx, hy]
            exact hadj
          exact hxy.reachable
        | cons hadj' q' =>
          obtain ⟨bit, hbit⟩ := hnotA_exists b.1 b.2
          let z : VS := ⟨pairEquiv n (b.1, bit), hbit⟩
          have hproj_z : proj z = b := by
            ext
            simp [proj, z]
          have hxz : G_S.Adj x z := by
            change H'.Adj (proj x) (proj z)
            rw [hx, hproj_z]
            exact hadj
          have hzy : G_S.Reachable z y := ih (by simp) z y hproj_z hy
          exact hxz.reachable.trans hzy
    have hlift_walk : ∀ (x y : VS) (p : H'.Walk (proj x) (proj y)),
        1 ≤ p.length → G_S.Reachable x y :=
      fun x y p hlen => hlift_walk_aux p hlen x y rfl rfl
    have hnonIso_lift : ∀ x y : VS,
        projComp (G_S.connectedComponentMk x) = projComp (G_S.connectedComponentMk y) →
        (proj x).1 ∉ I1 → G_S.connectedComponentMk x = G_S.connectedComponentMk y := by
      intro x y heq hnotI1
      rw [hprojComp_mk, hprojComp_mk] at heq
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
      apply SimpleGraph.ConnectedComponent.sound
      by_cases hlen : 1 ≤ p.length
      · exact hlift_walk x y p hlen
      · have hlen0 : p.length = 0 := by omega
        have hpxy : proj x = proj y := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
        have hex : ∃ w : VA, H'.Adj (proj x) w := by
          by_contra hno
          push Not at hno
          exact hnotI1 ((hI1_isolated (proj x)).mpr hno)
        obtain ⟨w, hw⟩ := hex
        obtain ⟨b, hb⟩ := hnotA_exists w.1 w.2
        let z : VS := ⟨pairEquiv n (w.1, b), hb⟩
        have hproj_z : proj z = w := by
          ext
          simp [proj, z]
        have hxz : G_S.Adj x z := by
          change H'.Adj (proj x) (proj z)
          rw [hproj_z]
          exact hw
        have hzy : G_S.Adj z y := by
          change H'.Adj (proj z) (proj y)
          rw [hproj_z, ← hpxy]
          exact H'.adj_symm hw
        exact hxz.reachable.trans hzy.reachable
    let IsNonIso : H'.ConnectedComponent → Prop :=
      fun K => ∃ u : VA, H'.connectedComponentMk u = K ∧ u.1 ∉ I1
    let C2Type := { K : H'.ConnectedComponent // IsNonIso K }
    let c2 := Nat.card C2Type
    have hc_le : c ≤ 2 * i1 + c2 := by
      let f : G_S.ConnectedComponent → ({v : Fin n // v ∈ I1} × Bool) ⊕ C2Type :=
        fun C =>
          let x := C.out
          if h : (proj x).1 ∈ I1 then
            Sum.inl (⟨(proj x).1, h⟩, ((pairEquiv n).symm x.1).2)
          else
            Sum.inr ⟨projComp C, ⟨proj x, by
              rw [← hprojComp_mk]
              exact congrArg projComp (Quot.out_eq C), h⟩⟩
      have hf_inj : Function.Injective f := by
        intro C1 C2 heq
        dsimp only [f] at heq
        by_cases h1 : (proj C1.out).1 ∈ I1
        · by_cases h2 : (proj C2.out).1 ∈ I1
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hinj := Sum.inl.inj heq
            have hfst : ((pairEquiv n).symm C1.out.1).1 = ((pairEquiv n).symm C2.out.1).1 := by
              simpa [proj] using congrArg (fun p => p.1.1) hinj
            have hsnd : ((pairEquiv n).symm C1.out.1).2 = ((pairEquiv n).symm C2.out.1).2 := by
              simpa using congrArg Prod.snd hinj
            have hpair : (pairEquiv n).symm C1.out.1 = (pairEquiv n).symm C2.out.1 :=
              Prod.ext hfst hsnd
            have hval : C1.out.1 = C2.out.1 := (pairEquiv n).symm.injective hpair
            have hout : C1.out = C2.out := Subtype.ext hval
            rw [← Quot.out_eq C1, ← Quot.out_eq C2, hout]
          · simp only [h1, h2, ↓reduceDIte] at heq
            exact absurd heq (by simp)
        · by_cases h2 : (proj C2.out).1 ∈ I1
          · simp only [h1, h2, ↓reduceDIte] at heq
            exact absurd heq (by simp)
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hcomp : projComp C1 = projComp C2 :=
              congrArg Subtype.val (Sum.inr.inj heq)
            rw [← Quot.out_eq C1, ← Quot.out_eq C2] at hcomp ⊢
            exact hnonIso_lift C1.out C2.out hcomp h1
      have hcard_bool : Nat.card Bool = 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_bool]
      have hcard := Nat.card_le_card_of_injective f hf_inj
      rw [Nat.card_sum, Nat.card_prod, hcard_bool] at hcard
      have hI1_card : Nat.card {v : Fin n // v ∈ I1} = i1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [hI1_card] at hcard
      omega
    -- Step 2: prove i1 + c2 ≤ r by picking one representative from each component in C2Type
    let rep : C2Type → VA := fun K => K.1.out
    have hrep_notI1 : ∀ K : C2Type, (rep K).1 ∉ I1 := by
      intro K hmem
      obtain ⟨u, huK, hu_notI1⟩ := K.2
      have hreach : H'.Reachable (rep K) u := by
        apply SimpleGraph.ConnectedComponent.exact
        exact (Quot.out_eq K.1).trans huK.symm
      have heq := hI1_reach_eq (rep K) u hmem hreach
      exact hu_notI1 (heq ▸ hmem)
    have hrep_inj : Function.Injective (fun K : C2Type => (rep K).1) := by
      intro K1 K2 heq
      have hsub : rep K1 = rep K2 := Subtype.ext heq
      apply Subtype.ext
      rw [← Quot.out_eq K1.1, ← Quot.out_eq K2.1]
      exact congrArg H'.connectedComponentMk hsub
    have : Fintype C2Type := Fintype.ofFinite C2Type
    let R2 : Finset (Fin n) := Finset.univ.image (fun K : C2Type => (rep K).1)
    have hR2_card : R2.card = c2 := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, ← Nat.card_eq_fintype_card]
    have hdisj_I1_R2 : Disjoint I1 R2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [R2, Finset.mem_image, Finset.mem_univ, true_and] at hv2
      rcases hv2 with ⟨K, rfl⟩
      exact hrep_notI1 K hv1
    have hclique : F.IsClique ((I1 ∪ R2 : Finset (Fin n)) : Set (Fin n)) := by
      intro u hu w hw hne
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hw
      have hnotH : ¬ H.Adj u w := by
        have hnotA_of : ∀ z, z ∈ I1 ∨ z ∈ R2 → z ∉ A := by
          rintro z (hz | hz)
          · exact (Finset.mem_filter.mp hz).2.1
          · simp only [R2, Finset.mem_image, Finset.mem_univ, true_and] at hz
            rcases hz with ⟨K, rfl⟩
            exact (rep K).2
        rcases hu with hu1 | hu2
        · exact (Finset.mem_filter.mp hu1).2.2 w (hnotA_of w hw)
        · rcases hw with hw1 | hw2
          · intro hadj
            exact (Finset.mem_filter.mp hw1).2.2 u (hnotA_of u (Or.inr hu2)) (H.adj_symm hadj)
          · simp only [R2, Finset.mem_image, Finset.mem_univ, true_and] at hu2 hw2
            rcases hu2 with ⟨K1, rfl⟩
            rcases hw2 with ⟨K2, rfl⟩
            intro hadj
            have hKeq : K1 = K2 := by
              apply Subtype.ext
              rw [← Quot.out_eq K1.1, ← Quot.out_eq K2.1]
              exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj)
            exact hne (congrArg (fun K => (rep K).1) hKeq)
      by_contra hnotF
      exact hnotH ⟨hne, hnotF⟩
    have hic : i1 + c2 ≤ r := by
      have hle := hfree (I1 ∪ R2) hclique
      rw [Finset.card_union_of_disjoint hdisj_I1_R2, hR2_card] at hle
      exact hle
    -- Step 3: prove (2 * i1 + c2) * (n - r) ≤ r * (2 * A.card) in 3 cases
    have hkey : (2 * i1 + c2) * (n - r) ≤ r * (2 * A.card) := by
      by_cases hc2_zero : c2 = 0
      · -- Case 1: c2 = 0, so A ∪ I1 = univ and A.card + i1 = n
        have hcov : ∀ v : Fin n, v ∉ A → v ∈ I1 := by
          intro v hvA
          by_contra hvI1
          let K : C2Type := ⟨H'.connectedComponentMk ⟨v, hvA⟩, ⟨⟨v, hvA⟩, rfl, hvI1⟩⟩
          have hpos : 0 < c2 := Nat.card_pos_iff.mpr ⟨⟨K⟩, inferInstance⟩
          omega
        have hdisjAI : Disjoint A I1 := by
          rw [Finset.disjoint_left]
          intro v hvA hvI1
          exact (Finset.mem_filter.mp hvI1).2.1 hvA
        have hunionAI : A ∪ I1 = Finset.univ := by
          ext v
          simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases hvA : v ∈ A
          · exact Or.inl hvA
          · exact Or.inr (hcov v hvA)
        have hsumAI : A.card + i1 = n := by
          rw [← Finset.card_union_of_disjoint hdisjAI, hunionAI, Finset.card_univ,
            Fintype.card_fin]
        have hrn : r ≤ n := by omega
        zify [hrn]
        nlinarith
      · by_cases hi1_pos : 1 ≤ i1
        · -- Case 2: 1 ≤ c2 and 1 ≤ i1
          have hI1_ne : I1.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨v, hv⟩ := hI1_ne
          have hsubA : H.neighborFinset v ⊆ A := by
            intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            by_contra hwA
            exact (Finset.mem_filter.mp hv).2.2 w hwA hw
          have hdegA : H.degree v ≤ A.card := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_le_card hsubA
          have hsum := degree_compl_add_degree F v
          have hdv := hdeg v
          have hA_bound : 2 * r * (n - 1) ≤ 2 * r * A.card + n := by
            have : 2 * r * (n - 1) = 2 * r * H.degree v + 2 * r * F.degree v := by
              rw [← hsum]; ring
            nlinarith
          have hrn : r ≤ n := by omega
          have hn1 : 1 ≤ n := by omega
          have h2ic : (2 * i1 + c2 : ℤ) ≤ 2 * (r : ℤ) - 1 := by omega
          have hr_z : (2 : ℤ) ≤ (r : ℤ) := by omega
          have hnr_z : (0 : ℤ) ≤ (n : ℤ) - (r : ℤ) := by omega
          zify [hrn, hn1] at hA_bound ⊢
          nlinarith
        · -- Case 3: i1 = 0 and 2 ≤ c2
          have hi1_zero : i1 = 0 := by omega
          have hc2_ge2 : 2 ≤ c2 := by omega
          have h1lt : 1 < Fintype.card C2Type := by
            rw [← Nat.card_eq_fintype_card]
            omega
          obtain ⟨K1, K2, hK12⟩ := Fintype.one_lt_card_iff.mp h1lt
          let u := rep K1
          let v := rep K2
          have hK12_val : K1.1 ≠ K2.1 := fun h => hK12 (Subtype.ext h)
          have hsub_compl : Aᶜ ⊆ F.neighborFinset u.1 ∪ F.neighborFinset v.1 := by
            intro w hw
            rw [Finset.mem_compl] at hw
            let w' : VA := ⟨w, hw⟩
            rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
            by_cases h1 : H'.connectedComponentMk w' = K1.1
            · right
              have h2 : H'.connectedComponentMk w' ≠ K2.1 := by rw [h1]; exact hK12_val
              have hne : v.1 ≠ w := by
                intro heq
                apply h2
                have : w' = v := Subtype.ext heq.symm
                rw [this]
                exact Quot.out_eq K2.1
              have hnotH : ¬ H.Adj v.1 w := by
                intro hadj
                apply h2
                have hreach : H'.Reachable w' v :=
                  SimpleGraph.Adj.reachable (show H'.Adj w' v from H.adj_symm hadj)
                rw [SimpleGraph.ConnectedComponent.sound hreach]
                exact Quot.out_eq K2.1
              by_contra hnotF
              exact hnotH ⟨hne, hnotF⟩
            · left
              have hne : u.1 ≠ w := by
                intro heq
                apply h1
                have : w' = u := Subtype.ext heq.symm
                rw [this]
                exact Quot.out_eq K1.1
              have hnotH : ¬ H.Adj u.1 w := by
                intro hadj
                apply h1
                have hreach : H'.Reachable w' u :=
                  SimpleGraph.Adj.reachable (show H'.Adj w' u from H.adj_symm hadj)
                rw [SimpleGraph.ConnectedComponent.sound hreach]
                exact Quot.out_eq K1.1
              by_contra hnotF
              exact hnotH ⟨hne, hnotF⟩
          have hcard_compl : n - A.card ≤ F.degree u.1 + F.degree v.1 := by
            calc n - A.card = Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]
              _ ≤ (F.neighborFinset u.1 ∪ F.neighborFinset v.1).card :=
                Finset.card_le_card hsub_compl
              _ ≤ (F.neighborFinset u.1).card + (F.neighborFinset v.1).card :=
                Finset.card_union_le _ _
              _ = F.degree u.1 + F.degree v.1 := by
                rw [SimpleGraph.card_neighborFinset_eq_degree,
                  SimpleGraph.card_neighborFinset_eq_degree]
          have hdu := hdeg u.1
          have hdv := hdeg v.1
          have hA_le_n : A.card ≤ n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ A
          have hrn : r ≤ n := by omega
          have hr_z : (2 : ℤ) ≤ (r : ℤ) := by omega
          have hc2_z : (c2 : ℤ) ≤ (r : ℤ) := by omega
          have hi1_z : (i1 : ℤ) = 0 := by omega
          have hn_z : (0 : ℤ) ≤ (n : ℤ) := by omega
          zify [hrn, hA_le_n] at hcard_compl hdu hdv ⊢
          nlinarith
    calc c * (n - r) ≤ (2 * i1 + c2) * (n - r) := Nat.mul_le_mul_right _ hc_le
      _ ≤ r * (2 * A.card) := hkey
      _ ≤ r * S.card := Nat.mul_le_mul_left _ h2A_le_S
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    have : 0 < c := by omega
    positivity
  have hrn : r ≤ n := by omega
  rw [div_le_div_iff₀ hr_pos hc_pos]
  have hcast : ((c : ℝ) * ((n - r : ℕ) : ℝ)) ≤ (r : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hmain
  rw [Nat.cast_sub hrn] at hcast
  linarith

/-- Deleting any edge from `twoSolid F` strictly decreases its toughness. -/
lemma twoSolid_deleteEdge_toughness_lt {n r : ℕ} (F : SimpleGraph (Fin n))
    (hr : 2 ≤ r) (hn : 4 * r ≤ n)
    (hsat : ∀ x y : Fin n, x ≠ y → ¬ F.Adj x y →
      ∃ W : Finset (Fin n), W.card = r - 1 ∧ F.IsClique (W : Set (Fin n)) ∧
        ∀ w ∈ W, F.Adj w x ∧ F.Adj w y)
    (ed : Sym2 (Fin (2 * n))) (hed : ed ∈ (twoSolid F).edgeSet) :
    OMA.S_arxiv_2505_08131.toughness ((twoSolid F).deleteEdges {ed}) <
      ((n : ℝ) - (r : ℝ)) / (r : ℝ) := by
  classical
  induction ed using Sym2.ind with
  | _ x y =>
    have hxy : (twoSolid F).Adj x y := by simpa using hed
    let u := ((pairEquiv n).symm x).1
    let bu := ((pairEquiv n).symm x).2
    let w := ((pairEquiv n).symm y).1
    let bw := ((pairEquiv n).symm y).2
    have hx_eq : x = pairEquiv n (u, bu) := ((pairEquiv n).apply_symm_apply x).symm
    have hy_eq : y = pairEquiv n (w, bw) := ((pairEquiv n).apply_symm_apply y).symm
    have hFc_uw : Fᶜ.Adj u w := hxy
    have huw : u ≠ w := hFc_uw.1
    have hnF_uw : ¬ F.Adj u w := hFc_uw.2
    obtain ⟨W, hW_card, hW_clique, hW_adj⟩ := hsat u w huw hnF_uw
    have huW : u ∉ W := fun h => F.ne_of_adj (hW_adj u h).1 rfl
    have hwW : w ∉ W := fun h => F.ne_of_adj (hW_adj w h).2 rfl
    let J : Finset (Fin n) := insert u (insert w W)
    have hJ_card : J.card = r + 1 := by
      have hw_ins : (insert w W).card = W.card + 1 := Finset.card_insert_of_notMem hwW
      have hu_not_ins : u ∉ insert w W := by
        simp [huw, huW]
      rw [Finset.card_insert_of_notMem hu_not_ins, hw_ins, hW_card]
      omega
    let w_alt := pairEquiv n (w, !bw)
    let u_alt := pairEquiv n (u, !bu)
    let baseS : Finset (Fin (2 * n)) :=
      (Jᶜ ×ˢ (Finset.univ : Finset Bool)).map (pairEquiv n).toEmbedding
    let S' : Finset (Fin (2 * n)) := insert w_alt baseS
    have hmem_baseS : ∀ z : Fin (2 * n), z ∈ baseS ↔ ((pairEquiv n).symm z).1 ∉ J := by
      intro z
      simp only [baseS, Finset.mem_map, Finset.mem_product, Finset.mem_compl, Finset.mem_univ,
        and_true, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨p, hp, rfl⟩
        simpa using hp
      · intro hz
        exact ⟨(pairEquiv n).symm z, hz, (pairEquiv n).apply_symm_apply z⟩
    have hw_alt_not_base : w_alt ∉ baseS := by
      rw [hmem_baseS]
      simp [w_alt, J]
    have hS'_card : S'.card = 2 * (n - (r + 1)) + 1 := by
      rw [Finset.card_insert_of_notMem hw_alt_not_base]
      simp only [baseS, Finset.card_map, Finset.card_product, Finset.card_compl,
        Fintype.card_fin, Finset.card_univ, Fintype.card_bool, hJ_card]
      ring
    have hnotS'_iff : ∀ z : Fin (2 * n),
        z ∉ S' ↔ z ≠ w_alt ∧ ((pairEquiv n).symm z).1 ∈ J := by
      intro z
      simp only [S', Finset.mem_insert, hmem_baseS]
      tauto
    have hx_notS' : x ∉ S' := by
      rw [hnotS'_iff]
      refine ⟨?_, by simp [u, J]⟩
      intro heq
      rw [hx_eq] at heq
      have hpair := (pairEquiv n).injective heq
      simp only [Prod.mk.injEq] at hpair
      exact huw hpair.1
    have hy_notS' : y ∉ S' := by
      rw [hnotS'_iff]
      refine ⟨?_, by simp [w, J]⟩
      intro heq
      rw [hy_eq] at heq
      have hpair := (pairEquiv n).injective heq
      simp only [Prod.mk.injEq] at hpair
      have hb : bw = !bw := hpair.2
      cases bw <;> simp at hb
    have hu_alt_notS' : u_alt ∉ S' := by
      rw [hnotS'_iff]
      refine ⟨?_, by simp [u_alt, J]⟩
      intro heq
      have hpair := (pairEquiv n).injective heq
      simp only [Prod.mk.injEq] at hpair
      exact huw hpair.1
    let G_del := (twoSolid F).deleteEdges {s(x, y)}
    let VS' : Set (Fin (2 * n)) := (S' : Set (Fin (2 * n)))ᶜ
    let G' := G_del.induce VS'
    have hu_alt_ne_x : u_alt ≠ x := by
      intro heq
      rw [hx_eq] at heq
      have hpair := (pairEquiv n).injective heq
      simp only [Prod.mk.injEq] at hpair
      have hb : (!bu) = bu := hpair.2
      cases bu <;> simp at hb
    have hu_alt_ne_y : u_alt ≠ y := by
      intro heq
      rw [hy_eq] at heq
      have hpair := (pairEquiv n).injective heq
      simp only [Prod.mk.injEq] at hpair
      exact huw hpair.1
    have hy_ne_x : y ≠ x := by
      intro heq
      rw [hx_eq, hy_eq] at heq
      have hpair := (pairEquiv n).injective heq
      simp only [Prod.mk.injEq] at hpair
      exact huw hpair.1.symm
    have hadj_pair : G'.Adj ⟨u_alt, hu_alt_notS'⟩ ⟨y, hy_notS'⟩ := by
      rw [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
      refine ⟨?_, ?_⟩
      · rw [twoSolid_adj]
        simpa [u_alt, w] using hFc_uw
      · simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hu_alt_ne_x h1
        · exact hu_alt_ne_y h1
    have hnotW_cases : ∀ a : VS',
        ((pairEquiv n).symm a.1).1 ∉ W → a.1 = x ∨ a.1 = u_alt ∨ a.1 = y := by
      intro a hnotW
      have ha : a.1 ≠ w_alt ∧ ((pairEquiv n).symm a.1).1 ∈ J := (hnotS'_iff a.1).mp a.2
      have hmemJ : ((pairEquiv n).symm a.1).1 = u ∨ ((pairEquiv n).symm a.1).1 = w := by
        simpa [J, hnotW] using ha.2
      have ha_eq : a.1 = pairEquiv n (((pairEquiv n).symm a.1).1, ((pairEquiv n).symm a.1).2) :=
        ((pairEquiv n).apply_symm_apply a.1).symm
      rcases hmemJ with hu_eq | hw_eq
      · by_cases hb : ((pairEquiv n).symm a.1).2 = bu
        · left
          rw [ha_eq, hu_eq, hb, ← hx_eq]
        · right; left
          have hb' : ((pairEquiv n).symm a.1).2 = !bu := by
            revert hb
            cases ((pairEquiv n).symm a.1).2 <;> cases bu <;> decide
          rw [ha_eq, hu_eq, hb']
      · right; right
        by_cases hb : ((pairEquiv n).symm a.1).2 = bw
        · rw [ha_eq, hw_eq, hb, ← hy_eq]
        · exfalso
          have hb' : ((pairEquiv n).symm a.1).2 = !bw := by
            revert hb
            cases ((pairEquiv n).symm a.1).2 <;> cases bw <;> decide
          apply ha.1
          rw [ha_eq, hw_eq, hb']
    have hedge_char : ∀ a1 a2 : VS',
        G'.Adj a1 a2 → (a1.1 = u_alt ∧ a2.1 = y) ∨ (a1.1 = y ∧ a2.1 = u_alt) := by
      intro a1 a2 hadj
      rw [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj] at hadj
      rcases hadj with ⟨hGadj, hne_edge⟩
      rw [twoSolid_adj, SimpleGraph.compl_adj] at hGadj
      rcases hGadj with ⟨hv_ne, hnotF⟩
      have h1J : ((pairEquiv n).symm a1.1).1 ∈ J := ((hnotS'_iff a1.1).mp a1.2).2
      have h2J : ((pairEquiv n).symm a2.1).1 ∈ J := ((hnotS'_iff a2.1).mp a2.2).2
      have h1notW : ((pairEquiv n).symm a1.1).1 ∉ W := by
        intro h1W
        simp only [J, Finset.mem_insert] at h2J
        rcases h2J with h2u | h2w | h2W
        · exact hnotF (h2u ▸ (hW_adj _ h1W).1)
        · exact hnotF (h2w ▸ (hW_adj _ h1W).2)
        · exact hnotF (hW_clique h1W h2W hv_ne)
      have h2notW : ((pairEquiv n).symm a2.1).1 ∉ W := by
        intro h2W
        simp only [J, Finset.mem_insert] at h1J
        rcases h1J with h1u | h1w | h1W
        · exact hnotF (F.adj_symm (h1u ▸ (hW_adj _ h2W).1))
        · exact hnotF (F.adj_symm (h1w ▸ (hW_adj _ h2W).2))
        · exact hnotF (hW_clique h1W h2W hv_ne)
      have hc1 := hnotW_cases a1 h1notW
      have hc2 := hnotW_cases a2 h2notW
      simp only [Set.mem_singleton_iff] at hne_edge
      rcases hc1 with h1 | h1 | h1 <;> rcases hc2 with h2 | h2 | h2
      · exfalso; rw [h1, h2] at hv_ne; exact hv_ne rfl
      · exfalso
        rw [h1, h2] at hv_ne
        simp [u_alt, u] at hv_ne
      · exfalso
        apply hne_edge
        rw [h1, h2]
      · exfalso
        rw [h1, h2] at hv_ne
        simp [u_alt, u] at hv_ne
      · exfalso; rw [h1, h2] at hv_ne; exact hv_ne rfl
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        apply hne_edge
        rw [h1, h2, Sym2.eq_swap]
      · exact Or.inr ⟨h1, h2⟩
      · exfalso; rw [h1, h2] at hv_ne; exact hv_ne rfl
    let Target := ({z : Fin n // z ∈ W} × Bool) ⊕ Bool
    let phi : VS' → Target := fun a =>
      if hz : ((pairEquiv n).symm a.1).1 ∈ W then
        Sum.inl (⟨((pairEquiv n).symm a.1).1, hz⟩, ((pairEquiv n).symm a.1).2)
      else if a.1 = x then
        Sum.inr false
      else
        Sum.inr true
    have hphi_u_alt : phi ⟨u_alt, hu_alt_notS'⟩ = Sum.inr true := by
      have h1 : ((pairEquiv n).symm u_alt).1 ∉ W := by simpa [u_alt] using huW
      simp [phi, h1, hu_alt_ne_x]
    have hphi_y : phi ⟨y, hy_notS'⟩ = Sum.inr true := by
      have h1 : ((pairEquiv n).symm y).1 ∉ W := by simpa [w] using hwW
      simp [phi, h1, hy_ne_x]
    have hphi_adj : ∀ a1 a2 : VS', G'.Adj a1 a2 → phi a1 = phi a2 := by
      intro a1 a2 hadj
      rcases hedge_char a1 a2 hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha1 : a1 = ⟨u_alt, hu_alt_notS'⟩ := Subtype.ext h1
        have ha2 : a2 = ⟨y, hy_notS'⟩ := Subtype.ext h2
        rw [ha1, ha2, hphi_u_alt, hphi_y]
      · have ha1 : a1 = ⟨y, hy_notS'⟩ := Subtype.ext h1
        have ha2 : a2 = ⟨u_alt, hu_alt_notS'⟩ := Subtype.ext h2
        rw [ha1, ha2, hphi_y, hphi_u_alt]
    have hphi_reach : ∀ a1 a2 : VS',
        G'.Reachable a1 a2 → phi a1 = phi a2 := by
      intro a1 a2 ⟨p⟩
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hphi_adj _ _ hadj).trans ih
    let Phi : G'.ConnectedComponent → Target :=
      Quot.lift phi (fun _ _ h => hphi_reach _ _ h)
    have hPhi_bij : Function.Bijective Phi := by
      constructor
      · intro C1 C2 heq
        induction C1 using SimpleGraph.ConnectedComponent.ind with
        | _ a1 =>
          induction C2 using SimpleGraph.ConnectedComponent.ind with
          | _ a2 =>
            change phi a1 = phi a2 at heq
            dsimp only [phi] at heq
            by_cases h1 : ((pairEquiv n).symm a1.1).1 ∈ W
            · by_cases h2 : ((pairEquiv n).symm a2.1).1 ∈ W
              · simp only [h1, h2, ↓reduceDIte] at heq
                have hinj := Sum.inl.inj heq
                have hfst : ((pairEquiv n).symm a1.1).1 = ((pairEquiv n).symm a2.1).1 := by
                  simpa using congrArg (fun p => p.1.1) hinj
                have hsnd : ((pairEquiv n).symm a1.1).2 = ((pairEquiv n).symm a2.1).2 := by
                  simpa using congrArg Prod.snd hinj
                have ha : a1 = a2 :=
                  Subtype.ext ((pairEquiv n).symm.injective (Prod.ext hfst hsnd))
                rw [ha]
              · simp only [h1, h2, ↓reduceDIte] at heq
                by_cases h4 : a2.1 = x <;> simp [h4] at heq
            · by_cases h2 : ((pairEquiv n).symm a2.1).1 ∈ W
              · simp only [h1, h2, ↓reduceDIte] at heq
                by_cases h3 : a1.1 = x <;> simp [h3] at heq
              · simp only [h1, h2, ↓reduceDIte] at heq
                by_cases h3 : a1.1 = x
                · by_cases h4 : a2.1 = x
                  · have ha : a1 = a2 := Subtype.ext (h3.trans h4.symm)
                    rw [ha]
                  · simp only [h3, h4, ↓reduceIte] at heq
                    exact absurd (Sum.inr.inj heq) (by decide)
                · by_cases h4 : a2.1 = x
                  · simp only [h3, h4, ↓reduceIte] at heq
                    exact absurd (Sum.inr.inj heq) (by decide)
                  · apply SimpleGraph.ConnectedComponent.sound
                    have hc1 : a1.1 = u_alt ∨ a1.1 = y := by
                      rcases hnotW_cases a1 h1 with hx1 | h | h
                      · exact absurd hx1 h3
                      · exact Or.inl h
                      · exact Or.inr h
                    have hc2 : a2.1 = u_alt ∨ a2.1 = y := by
                      rcases hnotW_cases a2 h2 with hx2 | h | h
                      · exact absurd hx2 h4
                      · exact Or.inl h
                      · exact Or.inr h
                    rcases hc1 with h1' | h1' <;> rcases hc2 with h2' | h2'
                    · have : a1 = a2 := Subtype.ext (h1'.trans h2'.symm)
                      rw [this]
                    · have ha1 : a1 = ⟨u_alt, hu_alt_notS'⟩ := Subtype.ext h1'
                      have ha2 : a2 = ⟨y, hy_notS'⟩ := Subtype.ext h2'
                      rw [ha1, ha2]
                      exact hadj_pair.reachable
                    · have ha1 : a1 = ⟨y, hy_notS'⟩ := Subtype.ext h1'
                      have ha2 : a2 = ⟨u_alt, hu_alt_notS'⟩ := Subtype.ext h2'
                      rw [ha1, ha2]
                      exact (G'.adj_symm hadj_pair).reachable
                    · have : a1 = a2 := Subtype.ext (h1'.trans h2'.symm)
                      rw [this]
      · intro t
        rcases t with ⟨⟨z, hz⟩, b⟩ | b
        · have hz_notS' : pairEquiv n (z, b) ∉ S' := by
            rw [hnotS'_iff]
            refine ⟨?_, by simp [J, hz]⟩
            intro heq
            have hpair := (pairEquiv n).injective heq
            simp only [Prod.mk.injEq] at hpair
            exact hwW (hpair.1 ▸ hz)
          refine ⟨G'.connectedComponentMk ⟨pairEquiv n (z, b), hz_notS'⟩, ?_⟩
          change phi ⟨pairEquiv n (z, b), hz_notS'⟩ = Sum.inl (⟨z, hz⟩, b)
          simp [phi, hz]
        · cases b with
          | false =>
            refine ⟨G'.connectedComponentMk ⟨x, hx_notS'⟩, ?_⟩
            change phi ⟨x, hx_notS'⟩ = Sum.inr false
            have h1 : ((pairEquiv n).symm x).1 ∉ W := by simpa [u] using huW
            simp [phi, h1]
          | true =>
            refine ⟨G'.connectedComponentMk ⟨y, hy_notS'⟩, hphi_y⟩
    have hcard_bool : Nat.card Bool = 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_bool]
    have hcard_G' : Nat.card G'.ConnectedComponent = 2 * r := by
      rw [Nat.card_congr (Equiv.ofBijective Phi hPhi_bij), Nat.card_sum, Nat.card_prod,
        hcard_bool]
      have hWsub : Nat.card {z : Fin n // z ∈ W} = W.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      rw [hWsub, hW_card]
      omega
    have hmem_del : (S'.card : ℝ) / (Nat.card G'.ConnectedComponent : ℝ) ∈
        {t : ℝ | ∃ S : Finset (Fin (2 * n)),
          2 ≤ Nat.card (G_del.induce ((S : Set (Fin (2 * n)))ᶜ)).ConnectedComponent ∧
          t = (S.card : ℝ) /
            (Nat.card (G_del.induce ((S : Set (Fin (2 * n)))ᶜ)).ConnectedComponent : ℝ)} :=
      ⟨S', by change 2 ≤ Nat.card G'.ConnectedComponent; omega, rfl⟩
    have hle : OMA.S_arxiv_2505_08131.toughness G_del ≤
        (S'.card : ℝ) / (Nat.card G'.ConnectedComponent : ℝ) :=
      csInf_le (toughness_bddBelow G_del) hmem_del
    have hlt : (S'.card : ℝ) / (Nat.card G'.ConnectedComponent : ℝ) <
        ((n : ℝ) - (r : ℝ)) / (r : ℝ) := by
      rw [hS'_card, hcard_G']
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have h2r_pos : (0 : ℝ) < ((2 * r : ℕ) : ℝ) := by positivity
      have hr1_le_n : r + 1 ≤ n := by omega
      rw [div_lt_div_iff₀ h2r_pos hr_pos]
      push_cast [hr1_le_n]
      nlinarith
    exact lt_of_le_of_lt hle hlt

/-- Main theorem of Module 2: a sparse `K_{r+1}`-free `K_{r+1}`-saturated graph `F` on `Fin n`
yields a minimally `((n - r) / r)`-tough 2-solid graph `G` on `Fin (2 * n)` with large minimum
degree. -/
theorem minTough_of_sparse_saturated {n r : ℕ}
    (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hr : 2 ≤ r) (hn : 4 * r ≤ n)
    (hfree : ∀ K : Finset (Fin n), F.IsClique (K : Set (Fin n)) → K.card ≤ r)
    (hkr : ∃ K : Finset (Fin n), F.IsClique (K : Set (Fin n)) ∧ K.card = r)
    (hsat : ∀ x y : Fin n, x ≠ y → ¬ F.Adj x y →
      ∃ W : Finset (Fin n), W.card = r - 1 ∧ F.IsClique (W : Set (Fin n)) ∧
        ∀ w ∈ W, F.Adj w x ∧ F.Adj w y)
    (hdeg : ∀ v : Fin n, 2 * r * F.degree v ≤ n) :
    ∃ (G : SimpleGraph (Fin (2 * n))) (_ : DecidableRel G.Adj),
      OMA.S_arxiv_2505_08131.MinTough G ∧
      OMA.S_arxiv_2505_08131.toughness G = ((n : ℝ) - (r : ℝ)) / (r : ℝ) ∧
      2 * r * (n - 1) ≤ r * G.minDegree + n := by
  refine ⟨twoSolid F, inferInstance, ?_, ?_, ?_⟩
  · obtain ⟨K, hK, hK_card⟩ := hkr
    have ⟨hle, hne⟩ := twoSolid_toughness_le F hr (by omega) K hK hK_card
    have hge : ((n : ℝ) - (r : ℝ)) / (r : ℝ) ≤ OMA.S_arxiv_2505_08131.toughness (twoSolid F) := by
      apply le_csInf hne
      rintro t ⟨S, hc, rfl⟩
      exact twoSolid_cut_ratio_ge F hr hn hfree hdeg S hc
    have htough : OMA.S_arxiv_2505_08131.toughness (twoSolid F) =
        ((n : ℝ) - (r : ℝ)) / (r : ℝ) := le_antisymm hle hge
    refine ⟨twoSolid_ne_top F (by omega), ?_, ?_⟩
    · rw [htough]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hnr : (r : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : r < n)
      exact div_pos (by linarith) hr_pos
    · intro ed hed
      rw [htough]
      exact twoSolid_deleteEdge_toughness_lt F hr hn hsat ed hed
  · obtain ⟨K, hK, hK_card⟩ := hkr
    have ⟨hle, hne⟩ := twoSolid_toughness_le F hr (by omega) K hK hK_card
    have hge : ((n : ℝ) - (r : ℝ)) / (r : ℝ) ≤ OMA.S_arxiv_2505_08131.toughness (twoSolid F) := by
      apply le_csInf hne
      rintro t ⟨S, hc, rfl⟩
      exact twoSolid_cut_ratio_ge F hr hn hfree hdeg S hc
    exact le_antisymm hle hge
  · exact twoSolid_minDegree_bound F (by omega) hdeg

end Arxiv2505_Mod2

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08131.main := by
  rintro ⟨c, hc⟩
  set r : ℕ := max 3 (⌈c⌉.toNat + 2)
  have hr3 : 3 ≤ r := le_max_left 3 _
  have hr2 : 2 ≤ r := by omega
  have hcr : c ≤ (r : ℝ) - 2 := by
    have hceil : c ≤ (⌈c⌉ : ℝ) := Int.le_ceil c
    have htoNat : (⌈c⌉ : ℝ) ≤ (⌈c⌉.toNat : ℝ) := by
      exact_mod_cast (by omega : ⌈c⌉ ≤ (⌈c⌉.toNat : ℤ))
    have hmax : (⌈c⌉.toNat + 2 : ℕ) ≤ r := le_max_right 3 _
    have hmaxR : (⌈c⌉.toNat : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast hmax
    linarith
  obtain ⟨n, F, hdecF, hn, hfree, hkr, hsat, hdeg⟩ :=
    Arxiv2505_Mod1.exists_sparse_saturated r hr2
  letI : DecidableRel F.Adj := hdecF
  obtain ⟨G, hdecG, hmt, htough, hmin⟩ :=
    Arxiv2505_Mod2.minTough_of_sparse_saturated F hr2 hn hfree hkr hsat hdeg
  letI : DecidableRel G.Adj := hdecG
  have hbound : (G.minDegree : ℤ) ≤ ⌈c * OMA.S_arxiv_2505_08131.toughness G⌉ :=
    hc (2 * n) G hmt
  have hboundR : (G.minDegree : ℝ) < c * OMA.S_arxiv_2505_08131.toughness G + 1 := by
    have h1 : (G.minDegree : ℝ) ≤ (⌈c * OMA.S_arxiv_2505_08131.toughness G⌉ : ℝ) := by
      exact_mod_cast hbound
    have h2 : (⌈c * OMA.S_arxiv_2505_08131.toughness G⌉ : ℝ) <
        c * OMA.S_arxiv_2505_08131.toughness G + 1 := Int.ceil_lt_add_one _
    linarith
  rw [htough] at hboundR
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hn_ge : (4 * r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
  have ht_nonneg : (0 : ℝ) ≤ ((n : ℝ) - (r : ℝ)) / (r : ℝ) := by
    apply div_nonneg <;> linarith
  have hmul : c * (((n : ℝ) - (r : ℝ)) / (r : ℝ)) ≤
      ((r : ℝ) - 2) * (((n : ℝ) - (r : ℝ)) / (r : ℝ)) :=
    mul_le_mul_of_nonneg_right hcr ht_nonneg
  have hminR : (2 * r * (n - 1) : ℝ) ≤ (r : ℝ) * (G.minDegree : ℝ) + (n : ℝ) := by
    have h1 : (2 * r * (n - 1) : ℕ) ≤ r * G.minDegree + n := hmin
    have h1R : ((2 * r * (n - 1) : ℕ) : ℝ) ≤ ((r * G.minDegree + n : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hn1 : 1 ≤ n := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1] at h1R
    push_cast at h1R
    linarith
  have hlt : (r : ℝ) * (G.minDegree : ℝ) <
      (r : ℝ) * (((r : ℝ) - 2) * (((n : ℝ) - (r : ℝ)) / (r : ℝ)) + 1) := by
    have : (G.minDegree : ℝ) < ((r : ℝ) - 2) * (((n : ℝ) - (r : ℝ)) / (r : ℝ)) + 1 := by
      linarith
    exact mul_lt_mul_of_pos_left this hr_pos
  have hsimp : (r : ℝ) * (((r : ℝ) - 2) * (((n : ℝ) - (r : ℝ)) / (r : ℝ)) + 1) =
      ((r : ℝ) - 2) * ((n : ℝ) - (r : ℝ)) + (r : ℝ) := by
    field_simp
  rw [hsimp] at hlt
  nlinarith
