import OMAReductions.R_oeis_a242241_R1_H1_R1
import Mathlib.FieldTheory.Finite.Basic

namespace A242241HalfHarmonic

open Finset OMA.S_oeis_a242241

private theorem cast_sum {p : ℕ} [Fact p.Prime] (s : Finset ℕ) {f : ℕ → ℚ}
    (h : ∀ k ∈ s, ((f k).den : ZMod p) ≠ 0) :
    ((∑ k ∈ s, f k).den : ZMod p) ≠ 0 ∧
      ((∑ k ∈ s, f k : ℚ) : ZMod p) = ∑ k ∈ s, (f k : ZMod p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have hx0 := h x (mem_insert_self _ _)
      obtain ⟨hs0, he⟩ := ih (fun k hk => h k (mem_insert_of_mem hk))
      rw [sum_insert hx, sum_insert hx]
      refine ⟨?_, by rw [Rat.cast_add_of_ne_zero hx0 hs0, he]⟩
      intro hz
      obtain ⟨a, ha⟩ := Rat.add_den_dvd (f x) (∑ k ∈ s, f k)
      have hm := congrArg (fun k : ℕ => (k : ZMod p)) ha
      push_cast at hm
      rw [hz, zero_mul] at hm
      exact (mul_ne_zero hx0 hs0) hm

private theorem term_cast {p i : ℕ} [Fact p.Prime] (hi : 0 < i) (hip : i < p) :
    ((1 / (i : ℚ)^2).den : ZMod p) ≠ 0 ∧
      ((1 / (i : ℚ)^2 : ℚ) : ZMod p) = 1 / (i : ZMod p)^2 := by
  have hi0 : (i : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff i p).mp hz
    exact (not_le_of_gt hip) (Nat.le_of_dvd hi hd)
  have hf : (1 / (i : ℚ)^2 : ℚ) = Rat.divInt 1 ((i^2 : ℕ) : ℤ) := by
    rw [← Rat.intCast_div_eq_divInt]
    push_cast <;> rfl
  have hd : ((Rat.divInt 1 ((i^2 : ℕ) : ℤ)).den : ℤ) ∣ ((i^2 : ℕ) : ℤ) :=
    Rat.den_dvd _ _
  rw [hf]
  refine ⟨?_, ?_⟩
  · intro hz
    obtain ⟨a, ha⟩ := hd
    have he := congrArg (fun k : ℤ => (k : ZMod p)) ha
    push_cast at hz he
    rw [hz, zero_mul] at he
    exact (pow_ne_zero _ hi0) he
  · have hi2 : ((((i^2 : ℕ) : ℤ) : ZMod p)) ≠ 0 := by
      simpa only [Int.cast_natCast, Nat.cast_pow, Int.cast_pow] using pow_ne_zero 2 hi0
    rw [Rat.cast_divInt_of_ne_zero _ hi2]
    push_cast
    rfl

private theorem half_field (n : ℕ) (hn : 1 < n) (hp : (2*n+1).Prime) :
    ∑ i ∈ Icc 1 n, ((i : ZMod (2*n+1))^2)⁻¹ = 0 := by
  let p := 2*n+1
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let g (i : ℕ) : ZMod p := ((i : ZMod p)^2)⁻¹
  have hpval : p = 2*n+1 := rfl
  have hfull : (∑ z : ZMod p, (z^2)⁻¹) = 0 := by
    have hz : (∑ z : ZMod p, z^2) = 0 :=
      FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2 (by rw [ZMod.card]; omega)
    rw [← hz]
    refine Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ ?_
    intro z
    simp [inv_pow]
  have hvals : (∑ i ∈ range p, g i) = 0 := by
    rw [← hfull, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ ?_
    intro i
    have hi : ((i.val : ℕ) : ZMod p) = (ZMod.finEquiv p) i :=
      ZMod.natCast_zmod_val ((ZMod.finEquiv p) i)
    change g i.val = (((ZMod.finEquiv p) i)^2)⁻¹
    simp only [g, hi]
  have hrange : range p = insert 0 (Icc 1 (2*n)) := by
    ext i
    simp [hpval]
    omega
  rw [hrange, sum_insert (by simp), show g 0 = 0 by simp [g], zero_add] at hvals
  have hsplit : Icc 1 (2*n) = Icc 1 n ∪ Icc (n+1) (2*n) := by
    ext i
    simp
    omega
  have hdis : Disjoint (Icc 1 n) (Icc (n+1) (2*n)) := by
    rw [Finset.disjoint_left]
    intro x h hx
    simp only [mem_Icc] at h hx
    omega
  rw [hsplit, sum_union hdis] at hvals
  have hmirror : (∑ i ∈ Icc 1 n, g i) = ∑ j ∈ Icc (n+1) (2*n), g j := by
    refine sum_bij (fun i _ => p-i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i hi j hj he
      simp only [mem_Icc] at hi hj
      omega
    · intro j hj
      simp only [mem_Icc] at hj
      refine ⟨p-j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      simp only [mem_Icc] at hi
      simp [g, Nat.cast_sub (show i ≤ p by omega), ZMod.natCast_self]
  rw [← hmirror, ← two_mul] at hvals
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp he
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
    omega
  exact (mul_eq_zero.mp hvals).resolve_left htwo

theorem half (n : ℕ) (hn : 1 < n) (hp : (2*n+1).Prime) :
    RatModZero (H2 n) (2*n+1) := by
  let p := 2*n+1
  letI : Fact p.Prime := ⟨hp⟩
  have hi (i : ℕ) (h : i ∈ Icc 1 n) := (mem_Icc.mp h)
  have hs := cast_sum (p := p) (Icc 1 n) (f := fun i => 1 / (i : ℚ)^2)
    (fun i h => (term_cast (p := p) (show 0 < i by have := hi i h; omega)
      (show i < p by have := hi i h; dsimp [p]; omega)).1)
  have hc : ((H2 n : ℚ) : ZMod p) = 0 := calc
    _ = ∑ i ∈ Icc 1 n, ((1 / (i : ℚ)^2 : ℚ) : ZMod p) := hs.2
    _ = ∑ i ∈ Icc 1 n, (1 / (i : ZMod p)^2) := by
      apply sum_congr rfl
      intro i h
      exact (term_cast (p := p) (by have := hi i h; omega)
        (by have := hi i h; dsimp [p]; omega)).2
    _ = 0 := by simpa only [one_div] using half_field n hn hp
  rw [Rat.cast_def, div_eq_zero_iff] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hc.resolve_right hs.1)

end A242241HalfHarmonic

theorem OMA.solution : OMA.R_oeis_a242241_R1_H1_R1.H1 :=
  A242241HalfHarmonic.half
