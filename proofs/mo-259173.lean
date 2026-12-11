import OMAStatements.S_mo_259173

-- There are fewer nonconstant equations than variables. Two perturbations with
-- the same image modulo p give a nonzero shift that preserves the given root.
-- The first-order strategy appears in the accepted proofs by @t1c1 and @s-m-a-r-t-ism.

open MvPolynomial

namespace OMA.P_mo_259173

abbrev R (p : ℕ) := ZMod (p ^ 2)

lemma sq_zero (p : ℕ) : (p : R p) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

lemma expansion {p n : ℕ} (x : Fin n → R p) (f : MvPolynomial (Fin n) (R p)) :
    ∃ L : (Fin n → R p) →ₗ[R p] R p, ∀ y,
      eval (x + (p : R p) • y) f = eval x f + (p : R p) * L y := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨L, hL⟩ := hf
    obtain ⟨M, hM⟩ := hg
    refine ⟨L + M, fun y => ?_⟩
    simp [hL, hM]
    ring
  | mul_X f j hf =>
    obtain ⟨L, hL⟩ := hf
    refine ⟨x j • L + eval x f • LinearMap.proj j, fun y => ?_⟩
    simp [hL]
    linear_combination L y * y j * sq_zero p

end OMA.P_mo_259173

open OMA.P_mo_259173

theorem OMA.solution : type_of% @OMA.S_mo_259173.main := by
  rintro p hp n k f hdeg ⟨x, hx, unique⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let ρ := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have annihilator (a : R p) : (p : R p) * a = 0 ↔ ρ a = 0 := by
    rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, map_natCast,
      ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
    generalize a.val = v
    rw [pow_two]
    exact Nat.mul_dvd_mul_iff_left hp.pos
  choose L hL using fun i => expansion x (f i)
  let S := {i : Fin k // (f i).totalDegree ≠ 0}
  have hcard : Fintype.card S < n := by
    rw [Fintype.card_subtype, Finset.card_filter]
    exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ => by split_ifs <;> omega) hdeg
  let lift (a : Fin n → ZMod p) (j : Fin n) : R p := (a j).val
  let g (a : Fin n → ZMod p) (i : S) := ρ (L i.val (lift a))
  obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa [Fintype.card_fun, ZMod.card] using
      pow_lt_pow_right₀ hp.one_lt hcard)
  let y := lift a - lift b
  have hsol (i : Fin k) : eval (x + (p : R p) • y) (f i) = 0 := by
    by_cases hd : (f i).totalDegree = 0
    · have h := hx i
      rwa [totalDegree_eq_zero_iff_eq_C.mp hd, eval_C] at h ⊢
    simpa only [y, hL, hx i, zero_add, annihilator, map_sub, sub_eq_zero] using congrFun hab ⟨i, hd⟩
  apply hne
  funext j
  have hj : (p : R p) * y j = 0 := by simpa using congrFun (unique _ hsol) j
  simpa [y, lift, sub_eq_zero] using (annihilator (y j)).mp hj
