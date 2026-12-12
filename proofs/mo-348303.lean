import OMAStatements.S_mo_348303
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic

open OMA.S_mo_348303
open scoped BigOperators

namespace OMA.P_mo_348303

lemma finSum_eq {n : Nat} (f : Fin n → Int) : finSumInt f = ∑ i, f i := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih => rw [finSumInt, Fin.sum_univ_castSucc, ih]

lemma finDot_eq {n : Nat} (u v : Fin n → Int) :
    finDotInt u v = ∑ i, u i * v i := by
  induction n with
  | zero => simp [finDotInt]
  | succ n ih => rw [finDotInt, Fin.sum_univ_castSucc, ih]

lemma transpose {r m : Nat} (a : Fin m → Fin r → Int)
    (v : Fin r → Int) (w : Fin m → Int) :
    (∑ i, (∑ j, a j i * w j) * v i) = ∑ j, w j * (∑ i, a j i * v i) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma distinct_groups (φ : Fin 8 → Fin 8)
    (hm : ∀ x y, φ (d4Mul x y) = q8Mul (φ x) (φ y))
    (hs : Function.Surjective φ) : False := by
  have hi := Finite.injective_iff_surjective.mpr hs
  have idem : ∀ a : Fin 8, q8Mul a a = a → a = 0 := by decide +kernel
  have h0 : φ 0 = 0 := idem _ (hm 0 0).symm
  have sq : ∀ a : Fin 8, q8Mul a a = 0 → a ≠ 0 → a = 2 := by decide +kernel
  have image (a : Fin 8) (ha : d4Mul a a = 0) (hn : a ≠ 0) : φ a = 2 := by
    apply sq
    · rw [← hm, ha, h0]
    · exact fun h => hn (hi (h.trans h0.symm))
  exact (by decide : (2 : Fin 8) ≠ 4) (hi ((image 2 rfl (by decide)).trans
    (image 4 rfl (by decide)).symm))

lemma effective {r m : Nat} (A : Fin m → Fin r → Nat) :
    (∀ w : Fin m → Nat, (∃ j, 0 < w j) →
      matInd A (fun j => (w j : Int)) ≠ fun _ => 0) ↔
    (∀ j : Fin m, ∃ i : Fin r, 0 < A j i) := by
  classical
  constructor
  · intro h j
    by_contra! hz
    refine h (fun k => if k = j then 1 else 0) ⟨j, by simp⟩ ?_
    funext i
    rw [matInd, finSum_eq]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = j
    · subst k
      have hzi : A j i = 0 := by have := hz i; omega
      simp [hzi]
    · simp [hk]
  · intro h w hw he
    obtain ⟨j, hj⟩ := hw
    obtain ⟨i, hi⟩ := h j
    have hzero : matInd A (fun j => (w j : Int)) i = 0 := congrFun he i
    rw [matInd, finSum_eq] at hzero
    have hp : 0 < ∑ k, (A k i : Int) * (w k : Int) :=
      Finset.sum_pos' (fun k _ => by positivity)
        ⟨j, Finset.mem_univ _, mul_pos (by exact_mod_cast hi) (by exact_mod_cast hj)⟩
    omega

lemma torus_effective (d : Int → Int) (key : Int → Nat)
    (at_key : ∀ t, sl2ResCoeff (key t) (d t) = 1) (M : Nat) (g : Int → Nat)
    (hg : ∃ t : Int, t.natAbs ≤ M ∧ 0 < g t) :
    (fun k => finSumInt (fun j : Fin (2 * M + 1) =>
      (g ((j.val : Int) - M) : Int) * sl2ResCoeff (key k) (d ((j.val : Int) - M)))) ≠
      fun _ => 0 := by
  obtain ⟨t, ht, hp⟩ := hg
  let j : Fin (2 * M + 1) := ⟨(t + M).toNat, by omega⟩
  have hweight : (j.val : Int) - M = t := by dsimp [j]; omega
  intro he
  have hzero := congrFun he t
  simp only [finSum_eq] at hzero
  have hpos : 0 < ∑ i : Fin (2 * M + 1),
      (g ((i.val : Int) - M) : Int) * sl2ResCoeff (key t) (d ((i.val : Int) - M)) := by
    apply Finset.sum_pos'
    · intro i _
      apply mul_nonneg (by positivity)
      unfold sl2ResCoeff
      split <;> norm_num
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [hweight, at_key, mul_one]
      exact_mod_cast hp
  omega

lemma virtual_zero (M : Nat) (m : Int) (hm : 0 < m) :
    sl2Ind M (fun t => if t = m then 1 else if t = -m then -1 else 0) = fun _ => 0 := by
  funext k
  rw [sl2Ind, finSum_eq]
  let G (t : Int) : Int := (if t = m then 1 else if t = -m then -1 else 0) * sl2ResCoeff k t
  let F (i : Fin (2 * M + 1)) : Int := G ((i.val : Int) - M)
  change (∑ i, F i) = 0
  have hG (t : Int) : G (-t) = -G t := by
    have hc : sl2ResCoeff k (-t) = sl2ResCoeff k t := by simp [sl2ResCoeff]
    have h₁ : -t = m ↔ t = -m := by omega
    have h₂ : -t = -m ↔ t = m := by omega
    simp only [G, hc, h₁, h₂]
    by_cases h : t = m <;> by_cases h' : t = -m
    all_goals first | omega | simp [h, h', show m ≠ -m by omega, show -m ≠ m by omega]
  have hF (i : Fin (2 * M + 1)) : F i.rev = -F i := by
    have hrev : (i.rev.val : Int) - M = -((i.val : Int) - M) := by
      rw [Fin.val_rev]
      have := i.isLt
      omega
    exact (congrArg G hrev).trans (hG _)
  have he : (∑ i, F (Fin.rev i)) = ∑ i, F i := Fin.rev_bijective.sum_comp F
  simp_rw [hF, Finset.sum_neg_distrib] at he
  omega

end OMA.P_mo_348303

open OMA.P_mo_348303

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_348303.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, distinct_groups, ?_, effective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (decide +kernel)
  · intro r m A v w
    simpa only [finDot_eq, matInd, matRes, finSum_eq] using
      transpose (fun j i => (A j i : Int)) v w
  · intro N M f g _ _
    simpa only [sl2Dot, sl2Ind, sl2Res, torusDot, finSum_eq, mul_comm] using
      transpose (fun (j : Fin (2 * M + 1)) (i : Fin (N + 1)) =>
        sl2ResCoeff i.val ((j.val : Int) - M)) (fun i => f i.val) (fun j => g ((j.val : Int) - M))
  · intro M g hg he
    have h := torus_effective id Int.natAbs (fun t => by simp [sl2ResCoeff]) M g hg
    exact h (funext fun t => by
      simpa only [sl2Ind, id_eq, mul_comm] using congrFun he t.natAbs)
  · exact fun M m hm _ => virtual_zero M m hm
  · intro φ h
    have he := h 1
    simp [pgl2Dim, sl2Dim] at he
    omega
  · intro M
    funext m
    rw [pgl2IndViaSL2Torus, finSum_eq]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : (j.val : Int) - M = 1
    · have hb : ¬(1 ≤ 2 * m ∧ (2 * m - 1) % 2 = 0) := by omega
      simp [h, sl2ResCoeff, hb]
    · simp [h]
  · intro M g hg he
    have h := torus_effective (fun t => 2 * t) (fun t => 2 * t.natAbs)
      (fun t => by simp [sl2ResCoeff, Int.natAbs_mul]) M g hg
    exact h (funext fun t => congrFun he t.natAbs)
