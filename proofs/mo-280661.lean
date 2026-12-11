-- Upstream: statements/mo-280661.lean (declaration OMA.S_mo_280661.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_280661
import Mathlib

namespace OMA.S_mo_280661

theorem ks_add (a b : Int) : koszulSign (a + b) = koszulSign a * koszulSign b := by
  unfold koszulSign
  split_ifs <;> omega

theorem ks_one : koszulSign 1 = -1 := by
  unfold koszulSign
  norm_num

theorem ks_pm (a : Int) : koszulSign a = 1 ∨ koszulSign a = -1 := by
  unfold koszulSign
  split_ifs <;> simp

theorem ks_sq (a : Int) : koszulSign a * koszulSign a = 1 := by
  rcases ks_pm a with h | h <;> rw [h] <;> norm_num

section Graded

variable (G : GradedMod)

theorem cancel {u : Int} (hu : u * u = 1) {P Q : G.M} (h : G.smul u P = G.smul u Q) : P = Q := by
  have := congrArg (G.smul u) h
  rwa [G.smul_assoc, G.smul_assoc, hu, G.one_smul, G.one_smul] at this

theorem add_smul_congr {c₁ c₁' c₂ c₂' : Int} (P Q : G.M) (h₁ : c₁ = c₁') (h₂ : c₂ = c₂') :
    G.add (G.smul c₁ P) (G.smul c₂ Q) = G.add (G.smul c₁' P) (G.smul c₂' Q) := by
  rw [h₁, h₂]

theorem sign1 (a b : Int) :
    koszulSign a * -koszulSign ((a + 1) * (b + 1)) = koszulSign (a * b) * koszulSign b := by
  rw [show (a + 1) * (b + 1) = a * b + a + b + 1 by ring, ks_add, ks_add, ks_add, ks_one]
  rcases ks_pm a with h | h <;> rcases ks_pm b with h' | h' <;> rw [h, h'] <;> ring

theorem skew_iff (op : GradedOp G) : IsShiftedSkew op ↔ IsDecalageSym op := by
  constructor
  · intro h x y
    unfold decalageBracket
    rw [h x y, G.smul_assoc, G.smul_assoc, sign1]
  · intro h x y
    have hxy := h x y
    unfold decalageBracket at hxy
    rw [G.smul_assoc] at hxy
    apply cancel G (ks_sq (G.deg x))
    rw [hxy, G.smul_assoc, ← sign1]

theorem jacobi_iff (op : GradedOp G) : IsShiftedJacobi op ↔ IsDecalageJacobi op := by
  constructor
  · intro h x y z
    simp only [decalageBracket, G.deg_smul, op.deg_br, op.br_smul_left, op.br_smul_right,
      G.smul_assoc]
    rw [h x y z, G.smul_add, G.smul_assoc]
    refine add_smul_congr G _ _ ?_ ?_
    · simp only [ks_add, ks_one]
      rcases ks_pm (G.deg x) with h1 | h1 <;> rcases ks_pm (G.deg y) with h2 | h2 <;>
        rw [h1, h2] <;> ring
    · ring
  · intro h x y z
    have hxyz := h x y z
    simp only [decalageBracket, G.deg_smul, op.deg_br, op.br_smul_left, op.br_smul_right,
      G.smul_assoc] at hxyz
    have hu : (koszulSign (G.deg x) * koszulSign (G.deg y)) *
        (koszulSign (G.deg x) * koszulSign (G.deg y)) = 1 := by
      rcases ks_pm (G.deg x) with h1 | h1 <;> rcases ks_pm (G.deg y) with h2 | h2 <;>
        rw [h1, h2] <;> ring
    apply cancel G hu
    rw [hxyz, G.smul_add, G.smul_assoc]
    refine add_smul_congr G _ _ ?_ ?_
    · simp only [ks_add, ks_one]
      rcases ks_pm (G.deg x) with h1 | h1 <;> rcases ks_pm (G.deg y) with h2 | h2 <;>
        rw [h1, h2] <;> ring
    · ring

theorem leibniz_iff (op : GradedOp G) : IsShiftedLeibniz op ↔ IsDecalageLeibniz op := by
  constructor
  · intro h x y
    simp only [decalageBracket, op.deg_d, op.d_smul, G.smul_assoc, ← G.neg_one_smul]
    rw [h x y, G.smul_add, G.smul_assoc]
    have e : koszulSign (G.deg x) * koszulSign (G.deg x) = 1 := ks_sq _
    rw [e, G.one_smul]
    congr 1
    · congr 1
      rw [ks_add, ks_one]
      ring
    · rw [ks_add, ks_one]
      rcases ks_pm (G.deg x) with h1 | h1 <;> rw [h1] <;> norm_num [G.one_smul]
  · intro h x y
    have hxy := h x y
    simp only [decalageBracket, op.deg_d, op.d_smul, G.smul_assoc, ← G.neg_one_smul] at hxy
    have e : koszulSign (G.deg x) * koszulSign (G.deg x) = 1 := ks_sq _
    rw [e, G.one_smul] at hxy
    apply cancel G (ks_sq (G.deg x + 1))
    rw [G.smul_add, G.smul_assoc, ks_sq, G.one_smul]
    have e2 : koszulSign (G.deg x + 1) = -1 * koszulSign (G.deg x) := by
      rw [ks_add, ks_one]
      ring
    rw [e2] at hxy ⊢
    rw [hxy]

theorem skew_deg0 (op : GradedOp G) (h : IsShiftedSkew op) (x y : G.M) (hx : G.deg x = 0)
    (hy : G.deg y = 0) : op.br x y = op.br y x := by
  rw [h x y, hx, hy]
  have : -koszulSign ((0 + 1) * (0 + 1)) = 1 := by
    rw [show ((0 : Int) + 1) * (0 + 1) = 1 by norm_num, ks_one]
    norm_num
  rw [this, G.one_smul]

end Graded

theorem natAbs_split (k : Int) (N : Nat) (h : N < k.natAbs) : (N : Int) < k ∨ k < -(N : Int) := by
  have := Int.natAbs_eq k
  omega

theorem laurent_of_bound (f : LaurentPoly) (N : Nat)
    (h : ∀ k : Int, (N : Int) < k ∨ k < -(N : Int) → f k = 0) : IsLaurent f :=
  ⟨N, fun k hk => h k (natAbs_split k N hk)⟩

theorem part2 (p₀ p₁ : LaurentPoly) :
    (InO_U0 p₀ ∧ InO_U1 2 p₁ ∧ cechDiff p₀ p₁ = fun _ => 0) ↔
      (p₀ = p₁ ∧ ∀ k : Int, k < 0 ∨ 2 < k → p₀ k = 0) := by
  constructor
  · rintro ⟨h0, h1, hd⟩
    have heq : p₀ = p₁ := by
      funext k
      have := congrFun hd k
      simp only [cechDiff] at this
      linarith
    refine ⟨heq, fun k hk => ?_⟩
    rcases hk with hk | hk
    · exact h0.2 k hk
    · rw [heq]; exact h1.2 k hk
  · rintro ⟨rfl, h⟩
    have hl : IsLaurent p₀ := laurent_of_bound p₀ 2 (fun k hk => h k (by omega))
    refine ⟨⟨hl, fun k hk => h k (Or.inl hk)⟩, ⟨hl, fun k hk => h k (Or.inr hk)⟩, ?_⟩
    funext k
    simp [cechDiff]

theorem part3 (f : LaurentPoly) (hf : IsLaurent f) :
    ∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 2 p₁ ∧ cechDiff p₀ p₁ = f := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨fun k => if k ≤ 2 then 0 else -f k, fun k => if k ≤ 2 then f k else 0, ⟨⟨N, ?_⟩, ?_⟩,
    ⟨⟨N, ?_⟩, ?_⟩, ?_⟩
  · intro k hk
    simp only
    split_ifs <;> simp [hN k hk]
  · intro k hk
    simp only
    rw [if_pos (by omega)]
  · intro k hk
    simp only
    split_ifs <;> simp [hN k hk]
  · intro k hk
    simp only
    rw [if_neg (by omega)]
  · funext k
    simp only [cechDiff]
    split_ifs <;> ring

theorem part4 (f : LaurentPoly) (hf : IsLaurent f) :
    (∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 (-2) p₁ ∧ cechDiff p₀ p₁ = f) ↔ f (-1) = 0 := by
  constructor
  · rintro ⟨p₀, p₁, h0, h1, hd⟩
    rw [← hd]
    simp only [cechDiff]
    rw [h0.2 (-1) (by norm_num), h1.2 (-1) (by norm_num)]
    ring
  · intro hm
    obtain ⟨N, hN⟩ := hf
    refine ⟨fun k => if k < 0 then 0 else -f k, fun k => if k < 0 then f k else 0,
      ⟨⟨N, ?_⟩, ?_⟩, ⟨⟨N, ?_⟩, ?_⟩, ?_⟩
    · intro k hk
      simp only
      split_ifs <;> simp [hN k hk]
    · intro k hk
      simp only
      rw [if_pos hk]
    · intro k hk
      simp only
      split_ifs <;> simp [hN k hk]
    · intro k hk
      simp only
      split_ifs with h
      · have : k = -1 := by omega
        rw [this, hm]
      · rfl
    · funext k
      simp only [cechDiff]
      split_ifs <;> ring

theorem intSum_zero (lo : Int) (f : Int → Int) :
    ∀ len : Nat, (∀ n : Nat, n < len → f (lo + n) = 0) → intSum lo len f = 0
  | 0, _ => rfl
  | n + 1, h => by
      simp only [intSum]
      rw [intSum_zero lo f n (fun m hm => h m (by omega)), h n (by omega)]
      ring

theorem mul01_laurent (p q : Cech0P1) : ∃ B : Nat, ∀ k : Int,
    (B : Int) < k ∨ k < -(B : Int) → mul01 p q k = 0 := by
  obtain ⟨N, hN⟩ := q.p1_supp.1
  refine ⟨N + p.deg0 + 1, fun k hk => ?_⟩
  unfold mul01
  apply intSum_zero
  intro n hn
  have : q.p1 (k - (0 + (n : Int))) = 0 := by
    apply hN
    have := Int.natAbs_eq (k - (0 + (n : Int)))
    omega
  rw [this, mul_zero]

theorem part6 (p q : Cech0P1) :
    IsLaurent (cechBracketP1 p q) ∧ cechBracketP1 p q = cechBracketP1 q p := by
  refine ⟨?_, ?_⟩
  · obtain ⟨B₁, h₁⟩ := mul01_laurent p q
    obtain ⟨B₂, h₂⟩ := mul01_laurent q p
    refine laurent_of_bound _ (B₁ + B₂ + 1) (fun k hk => ?_)
    simp only [cechBracketP1]
    rw [h₁ (k + 1) (by omega), h₂ (k + 1) (by omega)]
    ring
  · funext k
    simp only [cechBracketP1]
    ring

end OMA.S_mo_280661

open OMA.S_mo_280661 in
theorem OMA.solution : type_of% @OMA.S_mo_280661.main := by
  refine ⟨fun G op => ⟨skew_iff G op, jacobi_iff G op, leibniz_iff G op, skew_deg0 G op⟩,
    part2, part3, part4, ⟨?_, ?_⟩, part6, ?_⟩
  · refine laurent_of_bound _ 1 (fun k hk => ?_)
    simp only [atiyahP1]
    rw [if_neg (by omega)]
  · intro hex
    have hl : IsLaurent atiyahP1 := laurent_of_bound _ 1 (fun k hk => by
      simp only [atiyahP1]
      rw [if_neg (by omega)])
    have := (part4 atiyahP1 hl).1 hex
    simp [atiyahP1] at this
  · refine ⟨?_, ?_, part3 _ (part6 cartanP1 cartanP1).1⟩
    · funext k
      simp [cechDiff, cartanP1]
    · simp [cechBracketP1, mul01, cartanP1, intSum]
