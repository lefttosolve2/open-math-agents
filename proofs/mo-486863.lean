import OMAStatements.S_mo_486863
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

open OMA.S_mo_486863
open Finset

namespace OMA.P_mo_486863

lemma sum_eq {n : Nat} (f : Fin n → ℚ) : sumFinQ f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinQ]
  | succ n ih => rw [sumFinQ, ih, Fin.sum_univ_castSucc]

lemma neg_dot {d} (R : RootSys d) (a : Fin R.numRoots) (x : Vec d) :
    dotQ (R.roots (R.negIdx a)) x = -dotQ (R.roots a) x := by
  simp [dotQ, sum_eq, R.roots_neg, Finset.sum_neg_distrib]

lemma root_add {d} (R : RootSys d) (a b c : Fin R.numRoots) (x : Vec d)
    (h : ∀ j, R.roots a j + R.roots b j = R.roots c j) :
    dotQ (R.roots c) x = dotQ (R.roots a) x + dotQ (R.roots b) x := by
  simp only [dotQ, sum_eq, ← h, add_mul, Finset.sum_add_distrib]

lemma dot_add {d} (u x y : Vec d) :
    dotQ u (vecAdd x y) = dotQ u x + dotQ u y := by
  simp [dotQ, sum_eq, vecAdd, mul_add, Finset.sum_add_distrib]

lemma dot_sub {d} (u x y : Vec d) :
    dotQ u (vecSub x y) = dotQ u x - dotQ u y := by
  simp [dotQ, sum_eq, vecSub, mul_sub, Finset.sum_sub_distrib]

lemma ceil_bound (q : ℚ) : q ≤ (ratCeil q : ℚ) := by
  rw [ratCeil, ← Rat.ceil_def']
  exact Int.le_ceil q

lemma ceil_pair {a b : ℚ} (h : 0 ≤ a + b) :
    ratCeil a + ratCeil b = 0 ↔ b = -a ∧ ∃ m : Int, a = (m : ℚ) := by
  constructor
  · intro hz
    have hzq : (ratCeil a : ℚ) + (ratCeil b : ℚ) = 0 := by exact_mod_cast hz
    have ha := ceil_bound a
    have hb := ceil_bound b
    exact ⟨by linarith, ⟨ratCeil a, by linarith⟩⟩
  · rintro ⟨rfl, m, rfl⟩
    have hceil (q : ℚ) : ratCeil q = ⌈q⌉ := (Rat.ceil_def' q).symm
    simp only [hceil, ← Int.cast_neg, Int.ceil_intCast, add_neg_cancel]

lemma red_iff {d} (R : RootSys d) (x : Vec d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ)
    (hc : IsConcave R f₀ f) :
    IsSpecialFiberReductive R x f₀ f ↔ f₀ = 0 ∧
      (∀ a, f (R.negIdx a) = -f a) ∧
      (∀ a, ∃ m : Int, f a - dotQ (R.roots a) x = (m : ℚ)) := by
  have hp (a : Fin R.numRoots) := ceil_pair (a := f a - dotQ (R.roots a) x)
    (b := f (R.negIdx a) - dotQ (R.roots (R.negIdx a)) x)
    (by rw [neg_dot]; linarith [hc.1, hc.2.1 a])
  constructor
  · intro ⟨h₀, h⟩
    refine ⟨h₀, fun a => ?_, fun a => ((hp a).1 (h a)).2⟩
    have ha := ((hp a).1 (h a)).1
    rw [neg_dot] at ha
    linarith
  · rintro ⟨h₀, ho, hi⟩
    refine ⟨h₀, fun a => (hp a).2 ⟨?_, hi a⟩⟩
    rw [neg_dot, ho]
    ring

lemma additive {d} (R : RootSys d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ)
    (hc : IsConcave R f₀ f) (ho : ∀ a, f (R.negIdx a) = -f a)
    (a b c : Fin R.numRoots) (h : ∀ j, R.roots a j + R.roots b j = R.roots c j) :
    f c = f a + f b := by
  have h' : ∀ j, R.roots (R.negIdx a) j + R.roots (R.negIdx b) j = R.roots (R.negIdx c) j := by
    intro j
    rw [R.roots_neg, R.roots_neg, R.roots_neg]
    linarith [h j]
  have hh := hc.2.2 _ _ _ h'
  rw [ho, ho, ho] at hh
  linarith [hc.2.2 a b c h]

lemma extend_f {d} (R : RootSys d) (f₀ : ℚ) (f : Fin R.numRoots → ℚ)
    (hc : IsConcave R f₀ f) (ho : ∀ a, f (R.negIdx a) = -f a) :
    ∃ y : Vec d, ∀ a, f a = dotQ (R.roots a) y := by
  classical
  let y : Vec d := fun j => ∑ l, f (R.simple l) * R.coweight l j
  refine ⟨y, fun a => ?_⟩
  have dual (k : Fin R.rank) : dotQ (R.roots (R.simple k)) y = f (R.simple k) := by
    calc
      _ = ∑ j, ∑ l, f (R.simple l) * (R.roots (R.simple k) j * R.coweight l j) := by
        simp only [dotQ, sum_eq, y, Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro l _
        ring
      _ = ∑ l, ∑ j, f (R.simple l) * (R.roots (R.simple k) j * R.coweight l j) := sum_comm
      _ = ∑ l, f (R.simple l) * dotQ (R.roots (R.simple k)) (R.coweight l) := by
        simp only [dotQ, sum_eq, Finset.mul_sum]
      _ = _ := by simp [R.simple_coweight_dual, mul_ite]
  induction R.generated a with
  | of_simple k => exact (dual k).symm
  | @of_neg a ha ih => rw [ho, neg_dot, ih]
  | @of_add a b c ha hb h ia ib => rw [additive R f₀ f hc ho a b c h, root_add R a b c y h, ia, ib]

lemma zero_concave {d} (R : RootSys d) : IsConcave R 0 (fun _ => 0) := by
  simp [IsConcave]

end OMA.P_mo_486863

open OMA.P_mo_486863

theorem OMA.solution : type_of% @OMA.S_mo_486863.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d R x f₀ f
    constructor
    · intro hc a
      have h₁ := ceil_bound (f a - dotQ (R.roots a) x)
      have h₂ := ceil_bound (f (R.negIdx a) - dotQ (R.roots (R.negIdx a)) x)
      rw [neg_dot] at h₂
      have hh : (0 : ℚ) ≤ (rootJump R x f a : ℚ) + (rootJump R x f (R.negIdx a) : ℚ) := by
        simp only [rootJump, neg_dot]
        linarith [hc.1, hc.2.1 a]
      exact_mod_cast hh
    · rw [red_iff R x 0 _ (zero_concave R)]
      simp only [true_and, neg_zero, zero_sub, forall_true_iff]
      constructor
      · intro h a
        obtain ⟨m, hm⟩ := h a
        exact ⟨-m, by rw [Int.cast_neg]; linarith⟩
      · intro h a
        obtain ⟨m, hm⟩ := h a
        exact ⟨-m, by rw [Int.cast_neg, hm]⟩
  · intro d R x f₀ f hc
    refine ⟨red_iff R x f₀ f hc, ?_⟩
    rw [red_iff R x f₀ f hc]
    constructor
    · rintro ⟨h₀, ho, hi⟩
      obtain ⟨y, hy⟩ := extend_f R f₀ f hc ho
      refine ⟨h₀, y, hy, ?_, ?_⟩
      · intro a
        obtain ⟨m, hm⟩ := hi a
        exact ⟨-m, by rw [dot_sub, Int.cast_neg, hy] at *; linarith⟩
      · intro a
        simp only [rootJump, dot_sub, hy]
        congr 1
        ring
    · rintro ⟨h₀, y, hy, hs, hj⟩
      refine ⟨h₀, fun a => by rw [hy, neg_dot, ← hy], fun a => ?_⟩
      obtain ⟨m, hm⟩ := hs a
      rw [dot_sub] at hm
      exact ⟨-m, by rw [Int.cast_neg, hy]; linarith⟩
  · intro d R x y f₀ f hc
    constructor
    · intro h
      refine ⟨fun hpos => ?_, additive R f₀ f hc (fun a => by linarith [h a])⟩
      let a : Fin R.numRoots := ⟨0, hpos⟩
      linarith [hc.1, hc.2.1 a, h a]
    · refine ⟨⟨hc.1, fun a => ?_, fun a b c h => ?_⟩, fun a => ?_⟩
      · simp only [neg_dot]
        linarith [hc.2.1 a]
      · simp only [root_add R a b c y h]
        linarith [hc.2.2 a b c h]
      · simp only [rootJump, dot_add]
        congr 1
        ring
  · intro d R x f₀ f
    refine ⟨fun hp hr => by linarith [hr.1], ?_⟩
    rintro ⟨a, ha⟩ hr
    have h₁ := ceil_bound (f a - dotQ (R.roots a) x)
    have h₂ := ceil_bound (f (R.negIdx a) - dotQ (R.roots (R.negIdx a)) x)
    have hz := hr.2 a
    simp only [rootJump] at hz
    have hzq : (ratCeil (f a - dotQ (R.roots a) x) : ℚ) +
        (ratCeil (f (R.negIdx a) - dotQ (R.roots (R.negIdx a)) x) : ℚ) = 0 := by exact_mod_cast hz
    simp only [neg_dot] at hzq h₂
    linarith
