import OMAStatements.S_mo_128433
import Mathlib

namespace OMA.P_mo_128433

open Polynomial Finset

/-- The block `∏_{i < p-1} (k p + i + 1)` of the factors of `((k+1) p)!` strictly between
`k p` and `(k+1) p`. -/
def blk (p k : ℕ) : ℕ := ∏ i ∈ range (p - 1), (k * p + (i + 1))

/-- The product of the first `n` blocks. -/
def bigP (p n : ℕ) : ℕ := ∏ k ∈ range n, blk p k

lemma fact_add (m j : ℕ) :
    (m + j).factorial = m.factorial * ∏ i ∈ range j, (m + (i + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, Nat.factorial_succ, ih, prod_range_succ]
    ring

lemma fact_mul (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    (n * p).factorial = n.factorial * p ^ n * bigP p n := by
  induction n with
  | zero => simp [bigP]
  | succ n ih =>
    have h1 : (n + 1) * p = n * p + ((p - 1) + 1) := by
      rw [Nat.sub_add_cancel hp]; ring
    rw [h1, fact_add, ih, prod_range_succ, bigP, bigP, prod_range_succ, Nat.factorial_succ,
      pow_succ, Nat.sub_add_cancel hp, blk]
    ring

/-- The polynomial `∏_{i < p-1} (X + i + 1)` over `ℤ`. -/
noncomputable def F (p : ℕ) : ℤ[X] := ∏ i ∈ range (p - 1), (X + C ((i : ℤ) + 1))

lemma eval_F (p : ℕ) (x : ℤ) :
    (F p).eval x = ∏ i ∈ range (p - 1), (x + ((i : ℤ) + 1)) := by
  rw [F, eval_prod]
  simp only [eval_add, eval_X, eval_C]

lemma eval_expand (f : ℤ[X]) (x : ℤ) :
    f.eval x = f.coeff 0 + f.coeff 1 * x + f.coeff 2 * x ^ 2
      + x ^ 3 * (divX (divX (divX f))).eval x := by
  have e1 : (divX f).coeff 0 = f.coeff 1 := by simp [coeff_divX]
  have e2 : (divX (divX f)).coeff 0 = f.coeff 2 := by simp [coeff_divX]
  have h0 := congrArg (eval x) (X_mul_divX_add f)
  have h1 := congrArg (eval x) (X_mul_divX_add (divX f))
  have h2 := congrArg (eval x) (X_mul_divX_add (divX (divX f)))
  simp only [eval_add, eval_mul, eval_X, eval_C, e1, e2] at h0 h1 h2
  linear_combination (-1 : ℤ) * h0 - x * h1 - x ^ 2 * h2

/-- Reflection `i ↦ p - 2 - i`: `F(-p) = F(0)` since `p - 1` is even. -/
lemma F_reflect (p : ℕ) (hp : Odd p) : (F p).eval (-(p : ℤ)) = (F p).eval 0 := by
  rw [eval_F, eval_F]
  have he : Even (p - 1) := by
    obtain ⟨m, hm⟩ := hp
    exact ⟨m, by omega⟩
  have h1 : ∀ j ∈ range (p - 1),
      (-(p : ℤ) + (((p - 1 - 1 - j : ℕ) : ℤ) + 1)) = -((0 : ℤ) + ((j : ℤ) + 1)) := by
    intro j hj
    rw [mem_range] at hj
    have : ((p - 1 - 1 - j : ℕ) : ℤ) = (p : ℤ) - 2 - j := by omega
    rw [this]; ring
  calc ∏ i ∈ range (p - 1), (-(p : ℤ) + ((i : ℤ) + 1))
      = ∏ j ∈ range (p - 1), (-(p : ℤ) + (((p - 1 - 1 - j : ℕ) : ℤ) + 1)) :=
        (Finset.prod_range_reflect (fun i : ℕ => (-(p : ℤ) + ((i : ℤ) + 1))) (p - 1)).symm
    _ = ∏ j ∈ range (p - 1), (-((0 : ℤ) + ((j : ℤ) + 1))) := prod_congr rfl h1
    _ = ∏ j ∈ range (p - 1), ((0 : ℤ) + ((j : ℤ) + 1)) := by
        rw [prod_neg, card_range, he.neg_one_pow, one_mul]

lemma prod_X_sub_C_zmod (p : ℕ) [Fact p.Prime] :
    ∏ a : ZMod p, (X - C a) = (X ^ p - X : (ZMod p)[X]) := by
  have hp := (Fact.out : p.Prime)
  have hq : Fintype.card (ZMod p) = p := ZMod.card p
  have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [hq] at hroots
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]; exact_mod_cast hp.one_lt
  have hdeg : (X ^ p - X : (ZMod p)[X]).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.one_lt
  have hcard : Multiset.card (X ^ p - X : (ZMod p)[X]).roots
      = (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, hdeg, Finset.card_val, Finset.card_univ, hq]
  have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [hroots] at this
  rw [Finset.prod_eq_multiset_prod]
  exact this

lemma prodX_eq (p : ℕ) [Fact p.Prime] :
    ∏ i ∈ range (p - 1), (X + C ((i : ZMod p) + 1)) = (X ^ (p - 1) - 1 : (ZMod p)[X]) := by
  have hp := (Fact.out : p.Prime)
  have hp1 : 1 ≤ p := hp.one_lt.le
  apply mul_left_cancel₀ (X_ne_zero : (X : (ZMod p)[X]) ≠ 0)
  have step1 : X * ∏ i ∈ range (p - 1), (X + C ((i : ZMod p) + 1))
      = ∏ i ∈ range p, (X + C (i : ZMod p)) := by
    have hr : range p = range (p - 1 + 1) := by rw [Nat.sub_add_cancel hp1]
    rw [hr, prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, map_zero, add_zero]
    ring
  have step2 : ∏ i ∈ range p, (X + C (i : ZMod p)) = ∏ a : ZMod p, (X + C a) := by
    apply prod_nbij' (fun i : ℕ => (i : ZMod p)) (fun a : ZMod p => a.val)
    · intro a _; exact mem_univ _
    · intro a _; exact mem_range.2 (ZMod.val_lt a)
    · intro a ha; exact ZMod.val_cast_of_lt (mem_range.1 ha)
    · intro a _; exact ZMod.natCast_zmod_val a
    · intro a _; rfl
  have step3 : ∏ a : ZMod p, (X + C a) = ∏ a : ZMod p, (X - C a) := by
    apply Fintype.prod_equiv (Equiv.neg (ZMod p))
    intro a; simp [sub_eq_add_neg]
  rw [step1, step2, step3, prod_X_sub_C_zmod p]
  have hXp : (X : (ZMod p)[X]) ^ p = X * X ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hXp]; ring

lemma p_dvd_coeff_two (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : (p : ℤ) ∣ (F p).coeff 2 := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hfac : ∀ i : ℕ, (X + C ((i : ℤ) + 1)).map (Int.castRingHom (ZMod p))
      = X + C ((i : ZMod p) + 1) := by
    intro i; simp
  have hmap : (F p).map (Int.castRingHom (ZMod p)) = X ^ (p - 1) - 1 := by
    rw [F, Polynomial.map_prod]
    simp only [hfac]
    exact prodX_eq p
  have h2 := congrArg (fun q => q.coeff 2) hmap
  simp only [coeff_map, coeff_sub, coeff_X_pow, coeff_one] at h2
  have hne : (2 : ℕ) ≠ p - 1 := by omega
  simpa [hne] using h2

lemma blk_modEq (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) :
    (p : ℤ) ^ 3 ∣ ((blk p 0 : ℕ) : ℤ) - ((blk p k : ℕ) : ℤ) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hb : ∀ m : ℕ, ((blk p m : ℕ) : ℤ) = (F p).eval ((m : ℤ) * p) := by
    intro m
    simp only [eval_F, blk, Nat.cast_prod, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [hb, hb]
  simp only [Nat.cast_zero, zero_mul]
  obtain ⟨d, hd⟩ := p_dvd_coeff_two p hp h5
  have hr := F_reflect p hodd
  have e1 := eval_expand (F p) ((k : ℤ) * p)
  have e2 := eval_expand (F p) (-(p : ℤ))
  have e3 := eval_expand (F p) 0
  refine ⟨-((k : ℤ) * (d - (divX (divX (divX (F p)))).eval (-(p : ℤ))) + d * (k : ℤ) ^ 2
    + (k : ℤ) ^ 3 * (divX (divX (divX (F p)))).eval ((k : ℤ) * p)), ?_⟩
  linear_combination e3 - e1 - (k : ℤ) * (e2 - hr - e3)
    - ((k : ℤ) ^ 2 * (p : ℤ) ^ 2 + (k : ℤ) * (p : ℤ) ^ 2) * hd

lemma blk_zmod (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) :
    ((blk p k : ℕ) : ZMod (p ^ 3)) = ((blk p 0 : ℕ) : ZMod (p ^ 3)) := by
  have h := blk_modEq p hp h5 k
  have h' : (((blk p k : ℕ) : ℤ) : ZMod (p ^ 3)) = (((blk p 0 : ℕ) : ℤ) : ZMod (p ^ 3)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    exact h
  simpa using h'

lemma bigP_zmod (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) :
    ((bigP p n : ℕ) : ZMod (p ^ 3)) = ((blk p 0 : ℕ) : ZMod (p ^ 3)) ^ n := by
  rw [bigP, Nat.cast_prod, prod_congr rfl (fun k _ => blk_zmod p hp h5 k), prod_const,
    card_range]

lemma blk_zero_coprime (p : ℕ) (hp : p.Prime) : (blk p 0).Coprime (p ^ 3) := by
  apply Nat.Coprime.pow_right
  rw [blk, Nat.coprime_prod_left_iff]
  intro i hi
  rw [mem_range] at hi
  rw [zero_mul, zero_add]
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

theorem main' (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (a b : ℕ) :
    (a * p).choose (b * p) ≡ a.choose b [MOD p ^ 3] := by
  rcases lt_or_ge a b with hab | hab
  · have h' : a * p < b * p := mul_lt_mul_of_pos_right hab hp.pos
    unfold Nat.ModEq
    rw [Nat.choose_eq_zero_of_lt hab, Nat.choose_eq_zero_of_lt h']
  · have hp1 : 1 ≤ p := hp.one_lt.le
    have key : (a * p).choose (b * p) * (bigP p b * bigP p (a - b))
        = a.choose b * bigP p a := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul hab (le_refl p))
      have h2 := Nat.choose_mul_factorial_mul_factorial hab
      rw [← Nat.sub_mul, fact_mul p hp1, fact_mul p hp1, fact_mul p hp1, ← h2] at h1
      have hpa : p ^ a = p ^ b * p ^ (a - b) := by
        rw [← pow_add, add_tsub_cancel_of_le hab]
      rw [hpa] at h1
      apply Nat.eq_of_mul_eq_mul_left
        (show 0 < b.factorial * (a - b).factorial * (p ^ b * p ^ (a - b)) by positivity)
      calc b.factorial * (a - b).factorial * (p ^ b * p ^ (a - b))
            * ((a * p).choose (b * p) * (bigP p b * bigP p (a - b)))
          = (a * p).choose (b * p) * (b.factorial * p ^ b * bigP p b)
            * ((a - b).factorial * p ^ (a - b) * bigP p (a - b)) := by ring
        _ = a.choose b * b.factorial * (a - b).factorial * (p ^ b * p ^ (a - b)) * bigP p a := h1
        _ = b.factorial * (a - b).factorial * (p ^ b * p ^ (a - b)) * (a.choose b * bigP p a) := by
          ring
    rw [← ZMod.natCast_eq_natCast_iff]
    have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) key
    simp only [Nat.cast_mul] at hc
    rw [bigP_zmod p hp h5, bigP_zmod p hp h5, bigP_zmod p hp h5, ← pow_add,
      add_tsub_cancel_of_le hab] at hc
    have hunit : IsUnit ((blk p 0 : ℕ) : ZMod (p ^ 3)) :=
      (ZMod.isUnit_iff_coprime _ _).2 (blk_zero_coprime p hp)
    exact (hunit.pow a).mul_right_cancel hc

end OMA.P_mo_128433

theorem OMA.solution : type_of% @OMA.S_mo_128433.main := by
  intro p hp h5 a b
  exact OMA.P_mo_128433.main' p hp h5 a b
