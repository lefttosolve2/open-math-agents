import OMAStatements.S_mo_411997
import Mathlib

namespace Mo411997Proof

private lemma geom_eq_sum (u : ℂ) (w : ℕ) :
    OMA.S_mo_411997.geom u w = ∑ y : Fin w, u ^ (y : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun n => u ^ n) w]
  unfold OMA.S_mo_411997.geom
  split_ifs with h
  · subst h
    simp
  · exact (geom_sum_eq h w).symm

private lemma addChar_map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma sum_stdAddChar_mul {m : ℕ} [NeZero m] (z : ZMod m) :
    ∑ h : ZMod m, ZMod.stdAddChar (z * h) = if z = 0 then (m : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m h)

private lemma fourier_count {k m : ℕ} [NeZero m] (a : Fin k → ℤ) (w : Fin k → ℕ) :
    (OMA.S_mo_411997.count m a w : ℂ) =
      (∑ h : ZMod m, ∏ i, OMA.S_mo_411997.geom (ZMod.stdAddChar ((a i : ZMod m) * h)) (w i)) / m := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [eq_div_iff hm]
  symm
  have h1 :
      ∑ h : ZMod m, ∏ i, OMA.S_mo_411997.geom (ZMod.stdAddChar ((a i : ZMod m) * h)) (w i) =
      ∑ x : (i : Fin k) → Fin (w i),
        ∑ h : ZMod m, ZMod.stdAddChar ((∑ i, (a i : ZMod m) * ((x i : ℕ) : ZMod m)) * h) := by
    trans ∑ h : ZMod m, ∑ x : (i : Fin k) → Fin (w i),
        ZMod.stdAddChar ((∑ i, (a i : ZMod m) * ((x i : ℕ) : ZMod m)) * h)
    · refine Finset.sum_congr rfl fun h _ => ?_
      simp_rw [geom_eq_sum]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, addChar_map_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
      congr 1
      ring
    · exact Finset.sum_comm
  rw [h1]
  simp_rw [sum_stdAddChar_mul]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

private lemma count_example (t : ℕ) :
    OMA.S_mo_411997.count (3 * (t + 1)) (fun _ : Fin 2 => 1) (fun _ => t + 2) = 1 := by
  unfold OMA.S_mo_411997.count
  let x0 : (i : Fin 2) → Fin (t + 2) := fun _ => ⟨0, by omega⟩
  have hfilt :
      (Finset.univ.filter fun x : (i : Fin 2) → Fin (t + 2) =>
        (∑ i : Fin 2, ((1 : ℤ) : ZMod (3 * (t + 1))) * ((x i : ℕ) : ZMod (3 * (t + 1)))) = 0) =
      {x0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      rw [Fin.sum_univ_two] at hx
      simp only [Int.cast_one, one_mul, ← Nat.cast_add] at hx
      rw [ZMod.natCast_eq_zero_iff] at hx
      have hlt : (x 0 : ℕ) + (x 1 : ℕ) < 3 * (t + 1) := by
        have h0 := (x 0).isLt
        have h1 := (x 1).isLt
        omega
      have hzero : (x 0 : ℕ) + (x 1 : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hx hlt
      funext i
      fin_cases i <;> ext <;> dsimp [x0] <;> omega
    · rintro rfl
      simp [x0]
  rw [hfilt, Finset.card_singleton]

end Mo411997Proof

theorem OMA.solution : type_of% @OMA.S_mo_411997.main := by
  refine ⟨?_, Mo411997Proof.count_example⟩
  intro k m _ a c _ _
  exact Mo411997Proof.fourier_count a (fun i => ⌊c i * m⌋₊ + 1)
