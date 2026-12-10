import OMAStatements.S_mo_459955
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_459955

/-- Signed crossing counts modulo four for pairs of original strand labels. -/
private abbrev qI := ℕ → ℕ → ZMod 4

private def qN : Equiv.Perm ℕ →* MulAut (Multiplicative qI) where
  toFun p :=
    { toFun := fun f ↦ Multiplicative.ofAdd (fun a b ↦ f.toAdd (p⁻¹ a) (p⁻¹ b))
      invFun := fun f ↦ Multiplicative.ofAdd (fun a b ↦ f.toAdd (p a) (p b))
      left_inv := by intro f; change Multiplicative.ofAdd _ = f; funext a b; simp
      right_inv := by intro f; change Multiplicative.ofAdd _ = f; funext a b; simp
      map_mul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

private abbrev q7 := SemidirectProduct (φ := qN)

private def qc (x y : ℕ) : qI :=
  fun a b ↦ if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then 1 else 0

private theorem qF (x y : ℕ) : qc x y = qc y x := by
  funext a b
  simp only [qc, or_comm]

private theorem q9 (p : Equiv.Perm ℕ) (x y a b : ℕ) :
    qc x y (p⁻¹ a) (p⁻¹ b) = qc (p x) (p y) a b := by
  simp only [qc, show ∀ c d, p⁻¹ c = d ↔ c = p d from
    fun c d ↦ p.symm_apply_eq]

private def q1 (x y : ℕ) (d : ZMod 4) : q7 :=
  ⟨Multiplicative.ofAdd (fun a b ↦ d * qc x y a b), Equiv.swap x y⟩

private def q4 {n : ℕ} (i : Crossing n) : q7 :=
  q1 i.val (i.val + 1) 1

@[simp] private theorem q2 (x y : ℕ) (d : ZMod 4) :
    (q1 x y d).right = Equiv.swap x y := rfl

private def count (g : q7) : qI := g.left.toAdd

@[simp] private theorem qr (a b : ℕ) : count 1 a b = 0 := rfl

@[simp] private theorem qa (x y a b : ℕ) (d : ZMod 4) :
    count (q1 x y d) a b = d * qc x y a b := rfl

@[simp] private theorem ql (g h : q7) (a b : ℕ) :
    count (g * h) a b = count g a b + count h (g.right⁻¹ a) (g.right⁻¹ b) := rfl

private theorem qq {g h : q7} (hc : ∀ a b, count g a b = count h a b)
    (hp : g.right = h.right) : g = h :=
  SemidirectProduct.ext (congrArg Multiplicative.ofAdd (funext fun a ↦ funext (hc a))) hp

private theorem qE (x y : ℕ) (d : ZMod 4) :
    (q1 x y d)⁻¹ = q1 x y (-d) := by
  apply qq
  · intro a b
    change -(d * qc x y ((Equiv.swap x y) a) ((Equiv.swap x y) b)) = _
    rw [← Equiv.swap_inv x y, q9]
    simp [qF]
  · simp

private theorem qy (x y z t : ℕ)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t) :
    q1 x y 1 * q1 z t 1 = q1 z t 1 * q1 x y 1 := by
  apply qq
  · intro a b
    simp only [ql, qa, q2, q9, one_mul,
      Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
      Equiv.swap_apply_of_ne_of_ne hxt.symm hyt.symm,
      Equiv.swap_apply_of_ne_of_ne hxz hxt, Equiv.swap_apply_of_ne_of_ne hyz hyt, add_comm]
  · simp only [SemidirectProduct.mul_right, q2]
    conv_lhs => rw [Equiv.mul_swap_eq_swap_mul]
    rw [Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
      Equiv.swap_apply_of_ne_of_ne hxt.symm hyt.symm]

private theorem qu (x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    q1 x y 1 * q1 y z 1 * q1 x y 1 =
      q1 y z 1 * q1 x y 1 * q1 y z 1 := by
  apply qq
  · intro a b
    simp only [ql, qa, SemidirectProduct.mul_right, q2,
      q9, Equiv.Perm.mul_apply, one_mul, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
      Equiv.swap_apply_of_ne_of_ne hxy hxz]
    abel
  · simp only [SemidirectProduct.mul_right, q2]
    rw [Equiv.swap_mul_swap_mul_swap hxy hxz]
    rw [Equiv.swap_comm x y, Equiv.swap_comm y z]
    rw [Equiv.swap_mul_swap_mul_swap hyz.symm hxz.symm, Equiv.swap_comm]

/-- Record the crossing counts and endpoint permutation of an Artin braid. -/
private def qz (n : ℕ) : Braid n →* q7 :=
  PresentedGroup.toGroup (f := q4) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, q4]
      exact qy _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, q4]
      rw [← hij]
      exact qu _ _ _ (by omega) (by omega) (by omega))

private def q3 {n : ℕ} (w : Word n) : q7 := wordValue q4 w

private theorem qv (n : ℕ) : Function.Surjective (@braidValue n) := by
  intro b
  obtain ⟨⟨w⟩, rfl⟩ := PresentedGroup.mk_surjective (artinRelations n) b
  refine ⟨w, ?_⟩
  change wordValue _ w = PresentedGroup.mk _ (FreeGroup.mk w)
  induction w with
  | nil => exact (map_one (PresentedGroup.mk (artinRelations n))).symm
  | cons s w ih =>
    obtain ⟨i, sign⟩ := s
    cases sign <;>
      change _ * wordValue _ w = PresentedGroup.mk _ (FreeGroup.mk [(i, _) ] * FreeGroup.mk w) <;>
      rw [map_mul, ← ih]
    · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv]
      rfl
    · rfl

@[simp] private theorem qM {G α : Type*} [Group G] (f : α → G) :
    wordValue f [] = 1 := rfl

@[simp] private theorem qL {G α : Type*} [Group G] (f : α → G)
    (s : α × Bool) (w : List (α × Bool)) :
    wordValue f (s :: w) = signedGenerator f s * wordValue f w := rfl

@[simp] private theorem qJ {G α : Type*} [Group G] (f : α → G)
    (w v : List (α × Bool)) :
    wordValue f (w ++ v) = wordValue f w * wordValue f v := by
  simp [wordValue, List.prod_append]

@[simp] private theorem qO (n : ℕ) (i : Crossing n) :
    qz n (PresentedGroup.of i) = q4 i :=
  PresentedGroup.toGroup.of _

@[simp] private theorem qn (n : ℕ) (w : Word n) :
    qz n (braidValue w) = q3 w := by
  change qz n (wordValue _ w) = wordValue _ w
  induction w with
  | nil => simp
  | cons s w ih =>
    rcases s with ⟨i, sign⟩
    cases sign <;> simp [signedGenerator, ih]

private def qf (b : Bool) : ZMod 4 := if b then 1 else -1

@[simp] private theorem letterData {n : ℕ} (s : Crossing n × Bool) :
    signedGenerator q4 s = q1 s.1.val (s.1.val + 1) (qf s.2) := by
  obtain ⟨i, sign⟩ := s
  cases sign <;> simp [signedGenerator, q4, qf, qE]

@[simp] private theorem qs (n : ℕ) : q3 ([] : Word n) = 1 := rfl

@[simp] private theorem qd {n : ℕ} (s : Crossing n × Bool) (w : Word n) :
    q3 (s :: w) = q1 s.1.val (s.1.val + 1) (qf s.2) * q3 w := by
  simp [q3]

@[simp] private theorem qk {n : ℕ} (u v : Word n) :
    q3 (u ++ v) = q3 u * q3 v := by simp [q3]

@[simp] private theorem qH {n : ℕ} (s : Crossing n × Bool) (w : Word n) :
    wordPermutation (s :: w) = swapAt s.1.val * wordPermutation w := by
  rcases s with ⟨i, sign⟩
  cases sign <;> simp [wordPermutation, signedGenerator, swapAt]

@[simp] private theorem qe {n : ℕ} (w : Word n) :
    (q3 w).right = wordPermutation w := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih, swapAt]

/-- Each position has a first copy, and the bifurcating position has a second copy. -/
private def q0 (k a : ℕ) (second : Bool) : ℕ :=
  if a < k ∨ (a = k ∧ second = false) then a else a + 1

private theorem q5 (k x : ℕ) :
    ∃ a e, q0 k a e = x := by
  by_cases h : x ≤ k
  · refine ⟨x, false, if_pos ?_⟩
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, rfl⟩
  · refine ⟨x - 1, true, ?_⟩
    unfold q0
    rw [if_neg]
    · omega
    · rintro (hlt | ⟨_, heq⟩)
      · omega
      · cases heq

private theorem qg {n : ℕ} (s : Crossing n × Bool) (k a : ℕ) (e : Bool) :
    (q3 (cloneCrossing k s)).right⁻¹ (q0 k a e) =
      q0 (swapAt s.1.val k) (swapAt s.1.val a) e := by
  unfold cloneCrossing
  dsimp only
  split_ifs with h₁ h₂ h₃ <;>
    simp only [qd, qs, SemidirectProduct.mul_right, q2,
      mul_one, mul_inv_rev, Equiv.swap_inv,
      Equiv.Perm.mul_apply, swapAt, Equiv.swap_apply_def, q0]
  all_goals
    cases e <;> simp only [Bool.true_eq_false, and_false, or_false, and_true] <;>
      split_ifs <;> omega

private theorem q6 {k a x : ℕ} (h : x < k) (e : Bool) :
    q0 k a e = x ↔ a = x := by
  unfold q0
  split_ifs <;> omega

private theorem q8 {k a x : ℕ} (h : k < x) (e : Bool) :
    q0 k a e = x + 1 ↔ a = x := by
  unfold q0
  split_ifs <;> omega

private theorem qm {k a : ℕ} (e : Bool) :
    q0 k a e = k ↔ a = k ∧ e = false := by
  cases e <;> unfold q0 <;> split_ifs <;> simp_all <;> omega

private theorem qj {k a : ℕ} (e : Bool) :
    q0 k a e = k + 1 ↔ a = k ∧ e = true := by
  cases e <;> unfold q0 <;> split_ifs <;> simp_all <;> omega

private theorem qA {n : ℕ} (s : Crossing n × Bool) (k a b : ℕ) (e f : Bool) :
    count (q3 (cloneCrossing k s)) (q0 k a e) (q0 k b f) =
      qf s.2 * qc s.1.val (s.1.val + 1) a b := by
  obtain ⟨⟨i, hi⟩, sign⟩ := s
  unfold cloneCrossing
  dsimp only
  split_ifs with h₁ h₂ h₃ <;>
    simp (disch := omega) only [qd, qs, mul_one, ql, qa,
      q2, q9, Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne]
  · subst k
    simp only [qc, qm, qj,
      q8 (by omega : i < i + 1)]
    cases e <;> cases f <;> simp <;> split_ifs <;> simp_all <;> omega
  · subst k
    simp only [qc, qm, qj,
      q6 (by omega : i < i + 1)]
    cases e <;> cases f <;> simp <;> split_ifs <;> simp_all <;> omega
  · simp only [qc, q8 h₃, q8 (by omega : k < i + 1)]
  · simp only [qc, q6 (by omega : i < k),
      q6 (by omega : i + 1 < k)]

private theorem qB {n : ℕ} (w : Word n) (k a : ℕ) (e : Bool) :
    (q3 (cloneWord k w)).right⁻¹ (q0 k a e) =
      q0 ((q3 w).right⁻¹ k) ((q3 w).right⁻¹ a) e := by
  induction w generalizing k a with
  | nil => rfl
  | cons s w ih =>
    simp only [cloneWord, qk, qd, SemidirectProduct.mul_right,
      mul_inv_rev, Equiv.Perm.mul_apply, q2, Equiv.swap_inv,
      qg, ih, swapAt]

private theorem qt {n : ℕ} (w : Word n) (k a b : ℕ) (e f : Bool) :
    count (q3 (cloneWord k w)) (q0 k a e) (q0 k b f) =
      count (q3 w) a b := by
  induction w generalizing k a b with
  | nil => rfl
  | cons s w ih =>
    simp only [cloneWord, qk, qd, ql, qA,
      qg, ih, qa, q2, Equiv.swap_inv, swapAt]

private theorem qo {n : ℕ} (w : Word n) (k : ℕ)
    (hp : wordPermutation w = 1) :
    q3 (cloneWord k w) = 1 ↔ q3 w = 1 := by
  constructor
  · intro h
    apply qq
    · intro a b
      simp only [← qt w k a b false false, h, qr]
    · simpa only [qe, SemidirectProduct.one_right] using hp
  · intro h
    apply qq
    · intro x y
      obtain ⟨a, e, rfl⟩ := q5 k x
      obtain ⟨b, f, rfl⟩ := q5 k y
      rw [qt, h, qr, qr]
    · apply inv_injective
      apply Equiv.ext
      intro x
      obtain ⟨a, e, rfl⟩ := q5 k x
      rw [qB, h]
      rfl

private def qi : Crossing 2 := ⟨0, by decide⟩

private def twice : Word 2 := [(qi, true), (qi, true)]

private def qb : Word 2 := twice ++ twice

private theorem qw : (q3 twice).right = 1 := by
  simp [twice, qi]

private theorem qG (a b : ℕ) : count (q3 twice) a b = 2 * qc 0 1 a b := by
  simp only [twice, qd, qs, mul_one, ql, qa,
    q2, q9, Equiv.swap_apply_left, Equiv.swap_apply_right,
    qi, qf, if_true, one_mul, qF 1 0, two_mul]

private theorem qC : q3 twice ≠ 1 := by
  intro heq
  have hc := congrArg (fun g ↦ count g 0 1) heq
  simp only [qG, qr, qc, true_and, true_or, if_true, mul_one] at hc
  exact (by decide : (2 : ZMod 4) ≠ 0) hc

private theorem qh : q3 qb = 1 := by
  rw [qb, qk]
  apply qq
  · intro a b
    simp only [ql, qw, inv_one, Equiv.Perm.one_apply, qG, qr,
      ← add_mul, show (2 : ZMod 4) + 2 = 0 by decide, zero_mul]
  · simp only [SemidirectProduct.mul_right, qw, mul_one, SemidirectProduct.one_right]

/-- The total signed exponent of an Artin word is a braid invariant. -/
private def qK (n : ℕ) : Braid n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ <;>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_cancel])

private theorem qp : braidValue qb ≠ 1 := by
  intro heq
  have hh := congrArg (fun g ↦ (qK 2 g).toAdd) heq
  have h4 : (qK 2 (braidValue qb)).toAdd = 4 := rfl
  exact (by decide : (4 : ℤ) ≠ 0) (h4 ▸ hh)

private theorem qD {m : ℕ} (hm : m < 2) (x : Braid 2) : mLoose m x := by
  rw [mLoose, if_neg (by omega)]
  intro w keep _ _
  cases h : deleteWord (m := m) keep w with
  | nil => rfl
  | cons s rest =>
    exfalso
    have hs := s.1.property
    omega

private theorem qx {m : ℕ} (hm : 2 ≤ m) :
    ¬ mLoose m (braidValue qb) := by
  rcases lt_or_eq_of_le hm with hlt | heq
  · rw [mLoose, if_pos hlt]
    exact qp
  · subst m
    rw [mLoose, if_neg (by decide : ¬ (2 : ℕ) < 2)]
    intro h
    have hkeep : (Finset.univ.filter fun _ : Fin 2 ↦ true = true).card = 2 := by decide
    have hdelete : deleteWord (m := 2) (fun _ ↦ true) qb = qb := by decide
    exact qp (hdelete ▸ h qb (fun _ ↦ true) rfl hkeep)

theorem OMA.solution : type_of% @OMA.S_mo_459955.main := by
  refine ⟨fun n ↦ (qz n).ker, fun _ ↦ inferInstance, ?_, ?_, ?_⟩
  · intro n x hx
    obtain ⟨w, rfl⟩ := qv n x
    refine ⟨w, rfl, ?_⟩
    have h : q3 w = 1 := by simpa using (MonoidHom.mem_ker.mp hx)
    rw [← qe, h, SemidirectProduct.one_right]
  · intro n k w hp
    simpa only [MonoidHom.mem_ker, qn] using qo w k.val hp
  · intro m
    by_cases hm : m < 2
    · refine ⟨2, twice, qe twice ▸ qw, ?_⟩
      intro h
      apply qC
      simpa only [MonoidHom.mem_ker, qn] using h.mpr (qD hm _)
    · refine ⟨2, qb, ?_, ?_⟩
      · rw [← qe, qh, SemidirectProduct.one_right]
      · intro h
        apply qx (by omega : 2 ≤ m)
        apply h.mp
        simpa only [MonoidHom.mem_ker, qn] using qh
