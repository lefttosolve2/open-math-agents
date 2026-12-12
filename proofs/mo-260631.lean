import OMAStatements.S_mo_260631
import Mathlib
open OMA.S_mo_260631

theorem OMA.S_mo_260631.tail_succ (steps : ℕ → ℤ) (r k : ℕ) (h : r ≤ k) :
    tailProd steps r (k + 1) = tailProd steps r k * steps k := by
  simp [tailProd, h]

theorem OMA.S_mo_260631.tail_self (steps : ℕ → ℤ) (k : ℕ) : tailProd steps k k = 1 := by
  cases k with
  | zero => rfl
  | succ k => simp [tailProd]

theorem OMA.S_mo_260631.sumProd_eq (a e : ℕ → ℤ) (k : ℕ) :
    sumProd a e k = ∑ r ∈ Finset.range k, a r * e r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumProd, ih, Finset.sum_range_succ]

theorem OMA.S_mo_260631.towerH_closed (steps e : ℕ → ℤ) (h : ℤ) (k : ℕ) :
    towerH steps e h k =
      tailProd steps 0 k * h - sumProd (fun r => tailProd steps (r + 1) k) e k := by
  induction k with
  | zero => simp [towerH, tailProd, sumProd]
  | succ k ih =>
    rw [towerH, ih, OMA.S_mo_260631.sumProd_eq, OMA.S_mo_260631.sumProd_eq,
      Finset.sum_range_succ, OMA.S_mo_260631.tail_succ steps 0 k (Nat.zero_le _),
      OMA.S_mo_260631.tail_self]
    have : ∀ r ∈ Finset.range k, tailProd steps (r + 1) (k + 1) * e r =
        steps k * (tailProd steps (r + 1) k * e r) := by
      intro r hr
      rw [OMA.S_mo_260631.tail_succ steps (r + 1) k (by simp at hr; omega)]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    ring

theorem OMA.S_mo_260631.tbs_closed (steps a e : ℕ → ℤ) (h : ℤ) (k : ℕ) :
    towerBasisSum steps a e h (k + 1) =
      (∑ r ∈ Finset.range k, (a r - steps (r + 1) * a (r + 1)) * towerH steps e h (r + 1)) +
        a k * towerH steps e h (k + 1) := by
  induction k with
  | zero => simp [towerBasisSum]
  | succ k ih =>
    rw [towerBasisSum, ih, Finset.sum_range_succ]; ring

theorem OMA.S_mo_260631.tbs_sum (steps a e : ℕ → ℤ) (h : ℤ) (k : ℕ) :
    towerBasisSum steps a e h (k + 1) =
      steps 0 * a 0 * h - ∑ r ∈ Finset.range (k + 1), a r * e r := by
  induction k with
  | zero => simp [towerBasisSum, towerH]; ring
  | succ k ih =>
    rw [towerBasisSum, ih, Finset.sum_range_succ _ (k + 1)]
    simp only [towerH]; ring

/-- Direct integer arithmetic for the two-step blow-up; induction on the tower for the
tail-product formula and telescoping identity, then termwise nonnegativity. -/
theorem OMA.solution : type_of% @OMA.S_mo_260631.main := by
  refine ⟨fun n a b m => ?_, fun n a b n1 n2 m h e1 e2 => ?_, fun k hk steps a e n h => ?_⟩
  · simp only [pair3, curveF1, curveF2, curveLPrime]
    refine ⟨by ring, by ring, by ring, fun hm => ?_, fun hm => by linarith, fun hab => by linarith⟩
    constructor
    · rintro ⟨_, h2, h3⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hb, hab⟩
      refine ⟨by nlinarith, by linarith, by linarith⟩
  · simp only [pair3, curveLPrime]
    refine ⟨by ring, by constructor <;> intro h <;> linarith, fun h1 h2 h3 hb hab hn => ?_⟩
    have key : n * h - a * e1 - b * e2 =
        b * (n2 * n1 * h - n2 * e1 - 1 * e2) + (a - n2 * b) * (n1 * h - 1 * e1 - 0 * e2) +
          (n - n1 * a) * h := by ring
    rw [key]
    have := mul_pos hb h1
    have := mul_nonneg (show (0:ℤ) ≤ a - n2 * b by linarith) h2
    have := mul_nonneg (show (0:ℤ) ≤ n - n1 * a by linarith) h3
    linarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨OMA.S_mo_260631.towerH_closed steps e h _, ?_, ?_⟩
    · rw [towerPair, OMA.S_mo_260631.tbs_sum, OMA.S_mo_260631.sumProd_eq]; ring
    · intro hH hr ha hs hn
      have htp : towerPair n a e h (j + 1) = (n - steps 0 * a 0) * h +
          towerBasisSum steps a e h (j + 1) := by
        rw [towerPair, OMA.S_mo_260631.tbs_sum, OMA.S_mo_260631.sumProd_eq]; ring
      rw [htp, OMA.S_mo_260631.tbs_closed]
      have h0 : 0 ≤ h := hr 0 (by omega)
      have t1 := mul_nonneg (show (0:ℤ) ≤ n - steps 0 * a 0 by linarith) h0
      have t2 : 0 ≤ ∑ r ∈ Finset.range j,
          (a r - steps (r + 1) * a (r + 1)) * towerH steps e h (r + 1) := by
        apply Finset.sum_nonneg
        intro r hr'
        simp at hr'
        exact mul_nonneg (by linarith [hs r (by omega)]) (hr (r + 1) (by omega))
      have t3 := mul_pos (show 0 < a j by simpa using ha) hH
      linarith
