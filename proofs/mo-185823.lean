import OMAStatements.S_mo_185823
import Mathlib

-- Problem: mo-185823
-- Upstream: https://mathoverflow.net/questions/185823
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_185823

variable {D : Type} [Ring D]

lemma transfer {a b x : D} (h : a * b = 1) (k : b * a = 1)
    (e : x * a = a * x) : x * b = b * x := by
  calc
    _ = b * (a * x) * b := by rw [← mul_assoc, k, one_mul]
    _ = _ := by rw [← e, mul_assoc, mul_assoc, h, mul_one]

lemma difference {a b x y : D} (h : x * a = 1) (k : b * y = 1) :
    x - y = x * (b - a) * y := by
  rw [mul_sub, sub_mul, h, one_mul, mul_assoc, k, mul_one]

lemma eigen {a b c d v : D} (h : b * a = 1) (k : d * c = 1)
    (e : d * b = b * d) (f : a * v = c * v) : b * v = d * v := by
  calc
    _ = d * (b * (c * v)) := by rw [← mul_assoc d b, e, mul_assoc, ← mul_assoc d c, k, one_mul]
    _ = _ := by rw [← f, ← mul_assoc b, h, one_mul]

end OMA.Aux_mo_185823

open OMA.Aux_mo_185823 OMA.S_mo_185823

theorem OMA.solution : type_of% @OMA.S_mo_185823.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F D _ _ j sub cen s t A X Y hx hy
    constructor
    · have e : j t - A - (j s - A) = j (t - s) := by rw [sub]; abel
      rw [difference hx.2 hy.1, e, ← cen, mul_assoc]
    · apply transfer hy.1 hy.2
      apply Eq.symm
      apply transfer hx.1 hx.2
      rw [sub_mul, mul_sub (j s - A), mul_sub (j t), sub_mul (j s), cen t (j s),
        cen t A, mul_sub A, sub_mul (j s), cen s A]
  · intro F D _ _ j s A B X Y hx hy
    constructor
    · rw [difference hx.2 hy.1, show j s - B - (j s - A) = A - B by abel]
    · rw [← neg_sub, difference hy.2 hx.1,
        show j s - A - (j s - B) = -(A - B) by abel, mul_neg, neg_mul, neg_neg]
  · intro F D _ _ j sub cen R t B hr hc hb hb' s
    have e := hr t s
    rw [← mul_assoc, cen _ (R t), mul_assoc] at e
    have l := congrArg (B * ·) e
    rw [mul_sub, hb', ← mul_assoc, hb', one_mul] at l
    have c := transfer hb hb' (hc s).symm
    unfold isResolvent
    rw [show j s - (j t - B) = j (s - t) + B by rw [sub]; abel,
      add_mul, mul_add, c, ← cen]
    exact ⟨by rw [← l]; abel, by rw [← l]; abel⟩
  · intro F D _ _ j R cen hr hc
    have ker (s t : F) (x : D) (h : R s * x = 0) : R t * x = 0 := by
      have e := congrArg (· * x) (hr t s)
      rw [sub_mul, h, sub_zero, mul_assoc, mul_assoc, h, mul_zero, mul_zero] at e
      exact e
    have ran (s t : F) (y : D) (h : ∃ x, R s * x = y) : ∃ x, R t * x = y := by
      obtain ⟨x, rfl⟩ := h
      have e := hr s t
      rw [hc, ← mul_assoc, cen, mul_assoc] at e
      exact ⟨(1 + j (t - s) * R s) * x, by
        rw [← mul_assoc, mul_add, mul_one, ← e, add_sub_cancel]⟩
    exact ⟨fun s t x => ⟨ker s t x, ker t s x⟩, fun s t y => ⟨ran s t y, ran t s y⟩⟩
  · intro F D _ _ j one sub mul cen s l m A X v g hx
    have inv (a : F) (h : a ≠ 0) : j a⁻¹ * j a = 1 := by rw [← mul, inv_mul_cancel₀ h, one]
    refine ⟨?_, ?_, ?_⟩
    · intro e h
      apply eigen hx.2 (inv _ (sub_ne_zero.mpr h)) (cen _ _)
      rw [sub, sub_mul, e, sub_mul]
    · intro e h
      have f := eigen hx.1 (inv _ h) (cen _ _) e
      rw [sub_mul] at f
      rw [sub, sub_mul, ← f, sub_sub_cancel]
    · intro e c
      apply transfer hx.1 hx.2
      rw [mul_sub, sub_mul, e, c]
  · intro F D _ _ j one mul cen s A X n hs hx
    have formula (k : ℕ) : (j s - A) * neumannSum j s A k =
        1 - j (s⁻¹ ^ k) * A ^ k := by
      induction k with
      | zero => simp [neumannSum, one]
      | succ k ih =>
        have e : j s * j (s⁻¹ ^ (k + 1)) = j (s⁻¹ ^ k) := by
          rw [← mul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
        rw [neumannSum, mul_add, ih, sub_mul, ← mul_assoc, e,
          ← mul_assoc A, ← cen _ A, mul_assoc, ← pow_succ']
        abel
    refine ⟨formula n, ?_⟩
    have e := congrArg (X * ·) (formula n)
    rw [← mul_assoc, hx.2, one_mul, mul_sub, mul_one, ← mul_assoc, ← cen, mul_assoc] at e
    have c : X * A = A * X := by
      symm
      apply transfer hx.1 hx.2
      rw [mul_sub, sub_mul, cen]
    have p : Commute X A := c
    rw [e, (p.pow_right n).eq, sub_add_cancel]
  · intro F D _ _ j conj st neg cen one mul sub sn sc i A R hi ha hr
    let x := A - j i
    let y := A - -j i
    have h : y * (-R) = 1 := by
      rw [show y = -(j (-i) - A) by unfold y; rw [neg, neg_sub], neg_mul_neg, hr.1]
    have k : (-R) * y = 1 := by
      rw [show y = -(j (-i) - A) by unfold y; rw [neg, neg_sub], neg_mul_neg, hr.2]
    have a : st x = y := by unfold x y; rw [sub, ha, sc, hi, neg]
    have b : st y = x := by unfold x y; rw [sub, ha, sn, sc, hi, neg, neg_neg]
    have l := congrArg st h
    have r := congrArg st k
    rw [mul, b, one] at l r
    have c : x * y = y * x := by
      unfold x y
      simp only [sub_neg_eq_add, mul_add, mul_sub, add_mul, sub_mul, cen i A]
      abel
    have d := transfer h k c
    change x * (-R) * st (x * (-R)) = 1 ∧ st (x * (-R)) * (x * (-R)) = 1
    rw [mul, a]
    constructor
    · rw [d, mul_assoc, ← mul_assoc x, r, one_mul, k]
    · rw [mul_assoc, ← mul_assoc y, ← c, mul_assoc x, h, mul_one, l]
