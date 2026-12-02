import OMAStatements.S_mo_488958

namespace OMA.P_mo_488958

open OMA.S_mo_488958

private lemma forbidden (n : ℕ) (hn : n % 4 = 3) : reps 1 0 1 n = 0 := by
  have he : {p : ℤ × ℤ | 1*p.1^2+0*p.1*p.2+1*p.2^2 = (n:ℤ)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ h
    change 1*x^2+0*x*y+1*y^2 = (n:ℤ) at h
    have h4 : (n:ℤ) % 4 = 3 := by exact_mod_cast hn
    have hz (z : ℤ) : z^2 % 4 = 0 ∨ z^2 % 4 = 1 := by
      rw [pow_two, Int.mul_emod]
      have ht := Int.emod_nonneg z (by decide : (4:ℤ) ≠ 0)
      have hu := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 4)
      interval_cases z % 4 <;> decide
    simp only [one_mul, zero_mul, add_zero] at h
    rw [← h, Int.add_emod] at h4
    rcases hz x with hx|hx <;> rcases hz y with hy|hy <;> simp [hx,hy] at h4
  unfold reps
  rw [he, Set.ncard_empty]

private lemma emptyProgression (X : ℕ) : progression 1 0 1 4 3 X = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  simp [forbidden n (Finset.mem_filter.mp hn).2]

private lemma finiteReps (n : ℕ) : {p : ℤ × ℤ | p.1^2+p.2^2=(n:ℤ)}.Finite := by
  apply ((Set.finite_Icc (-(n:ℤ)-1) (n+1)).prod (Set.finite_Icc (-(n:ℤ)-1) (n+1))).subset
  rintro ⟨x,y⟩ h
  change x^2+y^2=(n:ℤ) at h
  change (_ ≤ x ∧ x ≤ _) ∧ (_ ≤ y ∧ y ≤ _)
  constructor <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y,
    sq_nonneg (x-1),sq_nonneg (x+1),sq_nonneg (y-1),sq_nonneg (y+1)]

private lemma lower (t : ℕ) : t^4 ≤ total 1 0 1 ((2*t)^4) := by
  classical
  let I := Finset.Icc (1:ℤ) ((t:ℤ)^2)
  let B := I ×ˢ I
  let f (p : ℤ × ℤ) := (p.1^2+p.2^2).toNat
  have hf (p : ℤ × ℤ) : (f p : ℤ) = p.1^2+p.2^2 :=
    Int.toNat_of_nonneg (by positivity)
  have maps : (B : Set (ℤ × ℤ)).MapsTo f (Finset.Icc 1 ((2*t)^4) : Finset ℕ) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    obtain ⟨hx1,hx2⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hy1,hy2⟩ := Finset.mem_Icc.mp hy
    change x ≤ (t:ℤ)^2 at hx2
    change y ≤ (t:ℤ)^2 at hy2
    apply Finset.mem_Icc.mpr
    constructor
    · have ht := hf (x,y)
      dsimp at ht
      have : (1:ℤ) ≤ f (x,y) := by nlinarith [sq_nonneg (x-1),sq_nonneg y]
      exact_mod_cast this
    · have ht := hf (x,y)
      push_cast at *
      exact_mod_cast (show (f (x,y):ℤ) ≤ (2*(t:ℤ))^4 by
        change (f (x,y):ℤ) = x^2+y^2 at ht
        nlinarith [mul_self_le_mul_self (by omega : 0 ≤ x) hx2,
          mul_self_le_mul_self (by omega : 0 ≤ y) hy2, sq_nonneg ((t:ℤ)^2)])
  have hcard : B.card = t^4 := by
    have hc : I.card = t^2 := by
      simp only [I,Int.card_Icc,add_sub_cancel_right]
      norm_cast
    simp only [B,Finset.card_product,hc]
    ring
  rw [← hcard, Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_le_sum
  intro n hn
  have hi : ((B.filter fun p => f p = n) : Set (ℤ × ℤ)) ⊆
      {p : ℤ × ℤ | p.1^2+p.2^2=(n:ℤ)} := by
    intro p hp
    have he := (Finset.mem_filter.mp hp).2
    simpa [← he] using (hf p).symm
  have hc := Set.ncard_le_ncard hi (finiteReps n)
  simp only [Set.ncard_coe_finset] at hc
  have hr : reps 1 0 1 n = {p : ℤ × ℤ | p.1^2+p.2^2=(n:ℤ)}.ncard := by simp [reps]
  rw [hr]
  exact hc.trans (by nlinarith [Nat.le_mul_self ({p : ℤ × ℤ | p.1^2+p.2^2=(n:ℤ)}.ncard)])

end OMA.P_mo_488958

open OMA.S_mo_488958 OMA.P_mo_488958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488958.main) := by
  intro H
  have hp : positive 1 0 1 := by
    intro x y h
    rcases h with hx|hy <;> simp only [Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero] <;>
      positivity
  obtain ⟨C,hC,X₀,h⟩ := H 1 0 1 hp 4 3 (by decide) (by decide) (by decide)
  obtain ⟨t,ht⟩ := exists_nat_gt (max (32*C) (X₀+1:ℝ))
  have hbig : 32*C < (t:ℝ) := lt_of_le_of_lt (le_max_left ..) ht
  have hlarge : (X₀+1:ℝ) < t := lt_of_le_of_lt (le_max_right ..) ht
  have htx : X₀ < t := by exact_mod_cast (show (X₀:ℝ) < t by linarith)
  have htn : 0 < t := by omega
  have hpow : X₀ ≤ (2*t)^4 := by nlinarith [Nat.le_self_pow (by decide : 4 ≠ 0) (2*t)]
  specialize h ((2*t)^4) hpow
  rw [emptyProgression] at h
  simp only [Nat.cast_zero, zero_sub, abs_neg, Nat.cast_ofNat] at h
  rw [abs_of_nonneg (by positivity)] at h
  push_cast at h
  rw [← Real.rpow_natCast_mul (by positivity)] at h
  norm_num at h
  have hl : (t:ℝ)^4 ≤ (total 1 0 1 ((2*t)^4):ℝ) := by exact_mod_cast lower t
  have hpos : 0 < (t:ℝ)^3 := by positivity
  nlinarith [mul_lt_mul_of_pos_right hbig hpos]

