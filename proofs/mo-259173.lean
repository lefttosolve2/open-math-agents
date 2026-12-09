import OMAStatements.S_mo_259173

/-! The special case asked about (polynomials over `ZMod (p^2)`, total degrees summing to less than the
number of variables) has an elementary proof by one Hensel-type step. If `x` is a solution then
`f (x + p β) = f x + p * (β · ∇f x)` modulo `p^2`. Only the non-constant polynomials have a nonzero
gradient, and there are at most `∑ totalDegree < n` of them, so the Jacobian modulo `p` has a nonzero
kernel vector `β`, which gives a second solution `x + p β`. No degenerate case of the statement is used. -/

open MvPolynomial Finset

namespace OMA.Mo259173

variable {R : Type*} [CommRing R] {n : ℕ}

theorem taylor (t : R) (ht : t * t = 0) (x β : Fin n → R) (f : MvPolynomial (Fin n) R) :
    eval (fun j => x j + t * β j) f = eval x f + t * ∑ j, β j * eval x (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, mul_add, sum_add_distrib]
    ring
  | mul_X f i hf =>
    have hD : ∑ j, β j * eval x (pderiv j (f * X i))
        = (∑ j, β j * eval x (pderiv j f)) * x i + eval x f * β i := by
      have h1 : ∀ j, β j * eval x (pderiv j (f * X i))
          = β j * eval x (pderiv j f) * x i + (if j = i then eval x f * β i else 0) := by
        intro j
        rw [pderiv_mul, map_add, map_mul, map_mul, eval_X]
        by_cases h : j = i
        · subst h
          rw [pderiv_X_self, map_one, if_pos rfl]
          ring
        · rw [pderiv_X_of_ne (Ne.symm h), map_zero, if_neg h]
          ring
      rw [sum_congr rfl fun j _ => h1 j, sum_add_distrib, ← sum_mul, sum_ite_eq' univ i]
      simp
    rw [hD, map_mul, map_mul, eval_X, eval_X, hf]
    linear_combination ((∑ j, β j * eval x (pderiv j f)) * β i) * ht

end OMA.Mo259173

theorem OMA.solution : type_of% @OMA.S_mo_259173.main := by
  intro p hp n k f hdeg ⟨x, hx, huniq⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  let r : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom hdvd (ZMod p)
  let S : Finset (Fin k) := univ.filter fun i => (f i).totalDegree ≠ 0
  have hS : S.card < n := by
    refine lt_of_le_of_lt ?_ hdeg
    calc S.card = ∑ i ∈ S, 1 := card_eq_sum_ones S
      _ ≤ ∑ i ∈ S, (f i).totalDegree :=
        sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2
      _ ≤ ∑ i, (f i).totalDegree := sum_le_sum_of_subset (subset_univ S)
  let L : (Fin n → ZMod p) →ₗ[ZMod p] (S → ZMod p) :=
    LinearMap.pi fun i => ∑ j, r (eval x (pderiv j (f i.1))) • LinearMap.proj j
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
    exact hS
  obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hb
  let β : Fin n → ZMod (p ^ 2) := fun j => ((b j).val : ZMod (p ^ 2))
  have hrβ : ∀ j, r (β j) = b j := by
    intro j
    simp only [β, map_natCast]
    exact ZMod.natCast_zmod_val (b j)
  have hpp : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  have hkill : ∀ a : ZMod (p ^ 2), r a = 0 → (p : ZMod (p ^ 2)) * a = 0 := by
    intro a ha
    have h1 : r a = ((a.val : ℕ) : ZMod p) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [map_natCast]
    rw [h1, ZMod.natCast_eq_zero_iff] at ha
    obtain ⟨c, hc⟩ := ha
    rw [← ZMod.natCast_zmod_val a, hc, Nat.cast_mul, ← mul_assoc, hpp, zero_mul]
  have hsol : ∀ i, eval (fun j => x j + (p : ZMod (p ^ 2)) * β j) (f i) = 0 := by
    intro i
    rw [OMA.Mo259173.taylor _ hpp, hx i, zero_add]
    apply hkill
    by_cases hi : (f i).totalDegree = 0
    · rw [totalDegree_eq_zero_iff_eq_C] at hi
      rw [hi]
      simp
    · have := congrFun hb ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      simp only [L, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [map_sum, ← this]
      exact sum_congr rfl fun j _ => by rw [map_mul, hrβ, mul_comm]
  apply hb0
  have heq := huniq _ hsol
  funext j
  have h0 : (p : ZMod (p ^ 2)) * β j = 0 := by
    have := congrFun heq j
    simpa using this
  have h1 : ((p * (b j).val : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul]
    exact h0
  rw [ZMod.natCast_eq_zero_iff, sq, Nat.mul_dvd_mul_iff_left hp.pos] at h1
  have h2 : (b j).val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
  exact (ZMod.val_eq_zero _).mp h2
