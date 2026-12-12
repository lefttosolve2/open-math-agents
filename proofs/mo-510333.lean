import OMAStatements.S_mo_510333
import Mathlib

/-!
Each part is elementary. Nested = chain because a join of two nonzero elements is
nonzero; the two complements agree by taking singletons; the blow-up identities are
direct computations; the q-binomial facts follow from the Pascal-type recurrence by
induction (qBinom q n d = 0 for n < d, and qBinom q (n+1) 1 is a geometric sum).
-/

open OMA.S_mo_510333 in
theorem OMA.solution : type_of% @OMA.S_mo_510333.main := by
  have hstep : ∀ q n d : ℕ,
      qBinom q (n + 1) (d + 1) = q ^ (d + 1) * qBinom q n (d + 1) + qBinom q n d :=
    fun _ _ _ => rfl
  have hd0 : ∀ q n : ℕ, qBinom q n 0 = 1 := by
    intro q n
    cases n <;> rfl
  have hs : ∀ q m : ℕ, qBinom q (m + 1) 1 = q * qBinom q m 1 + 1 := by
    intro q m
    calc qBinom q (m + 1) 1 = q ^ (0 + 1) * qBinom q m (0 + 1) + qBinom q m 0 := rfl
      _ = q * qBinom q m 1 + 1 := by rw [hd0, zero_add, pow_one]
  have hgt : ∀ q n d : ℕ, n < d → qBinom q n d = 0 := by
    intro q n
    induction n with
    | zero =>
      intro d hd
      cases d with
      | zero => omega
      | succ d => rfl
    | succ n ih =>
      intro d hd
      cases d with
      | zero => omega
      | succ d =>
        rw [hstep, ih (d + 1) (by omega), ih d (by omega), mul_zero, add_zero]
  have hgeo : ∀ q n : ℕ, qBinom q (n + 1) 1 = ∑ i ∈ Finset.range (n + 1), q ^ i := by
    intro q n
    induction n with
    | zero =>
      rw [hs, show qBinom q 0 1 = 0 from rfl]
      simp
    | succ n ih =>
      rw [hs, ih, Finset.sum_range_succ' (fun i => q ^ i) (n + 1), Finset.mul_sum]
      simp only [pow_succ', pow_zero]
  have b11 : ∀ q : ℕ, qBinom q 1 1 = 1 := by
    intro q
    have h : qBinom q 1 1 = q ^ 1 * qBinom q 0 1 + qBinom q 0 0 := rfl
    rw [h, show qBinom q 0 1 = 0 from rfl, show qBinom q 0 0 = 1 from rfl, mul_zero, zero_add]
  have b12 : ∀ q : ℕ, qBinom q 1 2 = 0 := by
    intro q
    have h : qBinom q 1 2 = q ^ 2 * qBinom q 0 2 + qBinom q 0 1 := rfl
    rw [h, show qBinom q 0 2 = 0 from rfl, show qBinom q 0 1 = 0 from rfl, mul_zero, add_zero]
  have b21 : ∀ q : ℕ, qBinom q 2 1 = q + 1 := by
    intro q
    have h : qBinom q 2 1 = q ^ 1 * qBinom q 1 1 + qBinom q 1 0 := rfl
    rw [h, b11, show qBinom q 1 0 = 1 from rfl, pow_one, mul_one]
  have b22 : ∀ q : ℕ, qBinom q 2 2 = 1 := by
    intro q
    have h : qBinom q 2 2 = q ^ 2 * qBinom q 1 2 + qBinom q 1 1 := rfl
    rw [h, b12, b11, mul_zero, zero_add]
  have b31 : ∀ q : ℕ, qBinom q 3 1 = q ^ 2 + q + 1 := by
    intro q
    have h : qBinom q 3 1 = q ^ 1 * qBinom q 2 1 + qBinom q 2 0 := rfl
    rw [h, b21, show qBinom q 2 0 = 1 from rfl]
    ring
  have b32 : ∀ q : ℕ, qBinom q 3 2 = q ^ 2 + q + 1 := by
    intro q
    have h : qBinom q 3 2 = q ^ 2 * qBinom q 2 2 + qBinom q 2 1 := rfl
    rw [h, b22, b21]
    ring
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro L _ _ S
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun x hx y hy => h2 x hx y hy ?_⟩
      show x ⊔ y ≠ ⊥
      intro h
      have hx' : x ≠ ⊥ := h1 hx
      exact hx' (le_bot_iff.mp (le_sup_left.trans h.le))
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun x hx y hy _ => h2 x hx y hy⟩
  · intro F K _ _ ι n v
    constructor
    · rintro h W ⟨w, hw, hw0⟩
      exact ⟨w, hw, h w hw0⟩
    · intro h w hw0
      obtain ⟨w', hw', h'⟩ := h {w} ⟨w, Set.mem_singleton w, hw0⟩
      rw [Set.mem_singleton_iff.mp hw'] at h'
      exact h'
  · intro K _ n i t y hy
    constructor
    · intro h
      have h3 : t * y i = 0 := congrFun h i
      rw [hy, mul_one] at h3
      exact h3
    · rintro rfl
      funext j
      exact zero_mul (y j)
  · intro K _ n c t y
    simp only [dotProd, bl0Map]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro K _ n j t y hy
    show y j / y j = 1 ∧ bl0Map (t * y j) (fun k => y k / y j) = bl0Map t y
    refine ⟨div_self hy, ?_⟩
    funext k
    show t * y j * (y k / y j) = t * y k
    linear_combination (t * y k) * (mul_inv_cancel₀ hy)
  · intro R _ _ h hh
    refine ⟨fun k => ?_, fun k m r s => ?_⟩
    · intro a b hab
      exact mul_right_cancel₀ (pow_ne_zero k hh) hab
    · simp only [reesMap]
      ring
  · intro q n
    rw [hgeo q n, Fin.sum_univ_eq_sum_range (fun i => q ^ i) (n + 1)]
  · intro q
    show ∑ d : Fin 1, qBinom q 2 (d.val + 1) = q + 1
    rw [Fin.sum_univ_one]
    exact b21 q
  · intro q
    show ∑ d : Fin 2, qBinom q 3 (d.val + 1) = 2 * (q ^ 2 + q + 1)
    rw [Fin.sum_univ_two]
    show qBinom q 3 1 + qBinom q 3 2 = 2 * (q ^ 2 + q + 1)
    rw [b31, b32]
    ring
  · intro q n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstep, hgt q n (n + 1) (Nat.lt_succ_self n), ih, mul_zero, zero_add]
