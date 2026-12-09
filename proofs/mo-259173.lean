import OMAStatements.S_mo_259173

-- Proof: lifting x to x + p z is affine in z modulo p^2, so each fibre over a residue mod p is an
-- affine F_p-space of dimension at least n minus the number of nonconstant f_i; pigeonhole.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P
open OMA.S_mo_259173 MvPolynomial
abbrev R (p : ℕ) := ZMod (p ^ 2)

/-- The point `x + p * a`. -/
def s (p : ℕ) {n : ℕ} (x a : Fin n → R p) : Fin n → R p :=
  fun j => x j + (p : R p) * a j

/-- Lift a vector of residues below `p` to `R p`. -/
def l (p : ℕ) {n : ℕ} (z : Fin n → Fin p) : Fin n → R p :=
  fun j => ((z j : ℕ) : R p)

/-- First-order expansion: shifting by multiples of `p` is affine modulo `p ^ 2`,
and moves the value only by a multiple of `p`. -/
lemma K (p : ℕ) {n : ℕ} (x : Fin n → R p) (f : MvPolynomial (Fin n) (R p)) :
    ∀ a b : Fin n → R p,
      eval (s p x (a + b)) f + eval x f = eval (s p x a) f + eval (s p x b) f ∧
      (p : R p) * (eval (s p x a) f - eval x f) = 0 := by
  have hp2 : ((p : R p)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  induction f using MvPolynomial.induction_on with
  | C c => intro a b; simp
  | add f g hf hg =>
    intro a b
    simp only [map_add]
    exact ⟨by linear_combination (hf a b).1 + (hg a b).1, by linear_combination (hf a b).2 + (hg a b).2⟩
  | mul_X f j hf =>
    intro a b
    obtain ⟨h1, ha⟩ := hf a b
    obtain ⟨_, hab⟩ := hf (a + b) 0
    obtain ⟨_, hb⟩ := hf b 0
    have ex : ∀ c,
        eval (s p x c) (f * X j) = eval (s p x c) f * (x j + (p : R p) * c j) := by
      intro c; simp [s]
    have e0 : eval x (f * X j) = eval x f * x j := by simp
    rw [ex, ex, ex, e0]
    simp only [Pi.add_apply]
    exact ⟨by linear_combination (x j) * h1 + (a j) * (hab - ha) + (b j) * (hab - hb),
      by linear_combination (x j) * ha + (a j * eval (s p x a) f) * hp2⟩

lemma dv {p : ℕ} (hp : 0 < p) (c : R p)
    (h : (p : R p) * c = 0) : p ∣ c.val := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have h2 : ((p * c.val : ℕ) : R p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h2
  obtain ⟨m, hm⟩ := h2
  exact ⟨m, Nat.eq_of_mul_eq_mul_left hp (by rw [hm]; ring)⟩

lemma li {p : ℕ} (hp : 0 < p) (u v : Fin p)
    (h : (p : R p) * ((u : ℕ) : R p) = (p : R p) * ((v : ℕ) : R p)) :
    u = v := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff'] at h
  have hu : p * (u : ℕ) < p ^ 2 := by have := u.isLt; rw [pow_two]; nlinarith
  have hv : p * (v : ℕ) < p ^ 2 := by have := v.isLt; rw [pow_two]; nlinarith
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp h)

theorem sl : ∀ (p : ℕ), p.Prime → ∀ (n k : ℕ) (f : Fin k → MvPolynomial (Fin n) (R p)),
    ∑ i, (f i).totalDegree < n →
    ¬ ∃! x : Fin n → R p, ∀ i, eval x (f i) = 0 := by
  intro p hp n k f hdeg huniq
  obtain ⟨x, hx, hxu⟩ := huniq
  have hp0 : 0 < p := hp.pos
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hc : ∀ i, (f i).totalDegree = 0 → ∀ y, eval y (f i) = 0 := by
    intro i hi y
    have h1 := totalDegree_eq_zero_iff_eq_C.mp hi
    have h2 := hx i
    rw [h1, eval_C] at h2 ⊢
    exact h2
  have hm : ∀ i (a : Fin n → R p), (p : R p) * eval (s p x a) (f i) = 0 := fun i a => by
    simpa [hx i] using (K p x (f i) a 0).2
  have hlt : ∀ c : R p, c.val / p < p := fun c => by
    rw [Nat.div_lt_iff_lt_mul hp0]
    exact (ZMod.val_lt c).trans_eq (sq p)
  let S := {i : Fin k // (f i).totalDegree ≠ 0}
  let g : (Fin n → Fin p) → (S → Fin p) :=
    fun z i => ⟨(eval (s p x (l p z)) (f i.1)).val / p, hlt _⟩
  have hS : Fintype.card S ≤ ∑ i, (f i).totalDegree := by
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    rw [Finset.mem_filter] at hi
    omega
  have hN : Fintype.card (S → Fin p) < Fintype.card (Fin n → Fin p) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using pow_lt_pow_right₀ hp.one_lt (by omega)
  obtain ⟨z1, z2, hne, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g hN
  have he : ∀ i, eval (s p x (l p z1)) (f i) = eval (s p x (l p z2)) (f i) := fun i => by
    by_cases hi : (f i).totalDegree = 0
    · rw [hc i hi, hc i hi]
    · have h : (eval (s p x (l p z1)) (f i)).val / p = (eval (s p x (l p z2)) (f i)).val / p :=
        congrArg Fin.val (congrFun hg ⟨i, hi⟩)
      apply ZMod.val_injective
      rw [← Nat.div_mul_cancel (dv hp0 _ (hm i (l p z1))), ← Nat.div_mul_cancel (dv hp0 _ (hm i (l p z2))), h]
  have hs : ∀ i, eval (s p x (l p z1 - l p z2)) (f i) = 0 := fun i => by
    have := (K p x (f i) (l p z1 - l p z2) (l p z2)).1
    rw [sub_add_cancel, hx i, add_zero, he i] at this
    linear_combination -this
  apply hne
  funext j
  have hj := congrFun (hxu _ hs) j
  simp only [s, l, Pi.sub_apply] at hj
  apply li hp0
  linear_combination hj

end OMA.P

theorem OMA.solution : type_of% @OMA.S_mo_259173.main := OMA.P.sl
