import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-!
# The forced least prime for the Erdős 1052 balance

This proves H1 of @RobVanProd’s reduction `95188`. The successor forest,
reserved-prime bounds and kernel-checked search semantics are from W20's
canonical force383 proof for the sibling H2. A table proposes divisors, checked
by W20's proper-factor predicate. The two initial states, their direct-state terminal
certificates, and the deduction of H1 are specific to the present proof.
-/

open scoped BigOperators

section

open scoped BigOperators

namespace FleetGapAfter383

theorem prod_id_le_prod_succ (S : Finset ℕ) :
    (∏ s ∈ S, s) ≤ ∏ s ∈ S, (s + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    exact Nat.mul_le_mul (Nat.le_succ a) ih

theorem scalar_gap (P A B r : ℕ) (hP : 0 < P) (hB : 0 < B) (hBA : B ≤ A)
    (heq : (1048576 * P + 1) * (49152 * (r + 1) * A) =
      P * (51664184073 * r * B)) : 414 ≤ r := by
  have hN : 0 < P * B := Nat.mul_pos hP hB
  have hbound : P * B * (51539607552 * (r + 1)) ≤
      P * B * (51664184073 * r) := by
    calc
      P * B * (51539607552 * (r + 1)) =
          (1048576 * P) * (49152 * (r + 1) * B) := by ring
      _ ≤ (1048576 * P) * (49152 * (r + 1) * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hBA)
      _ ≤ (1048576 * P + 1) * (49152 * (r + 1) * A) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = P * B * (51664184073 * r) := by rw [heq]; ring
  by_contra hbad
  have hr : r ≤ 413 := by omega
  have hcoeff : 51664184073 * r < 51539607552 * (r + 1) := by omega
  have hstrict := Nat.mul_lt_mul_of_pos_left hcoeff hN
  omega

theorem gap_after_383 (p : ℕ) (R : Finset ℕ) (hp : 20 ≤ p)
    (hR : ∀ r ∈ R, 0 < r) (h127 : 127 ∈ R) (h383 : 383 ∈ R)
    (heq : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ s ∈ R, s)) :
    ∀ r ∈ R, r ≠ 127 → r ≠ 383 → 414 ≤ r := by
  classical
  intro r hr hr127 hr383
  let T : Finset ℕ := ((R.erase 127).erase 383).erase r
  let A : ℕ := ∏ s ∈ T, (s + 1)
  let B : ℕ := ∏ s ∈ T, s
  let P : ℕ := 2 ^ (p - 20)
  have h383e : 383 ∈ R.erase 127 := by simp [h383]
  have hre : r ∈ (R.erase 127).erase 383 := by simp [hr, hr127, hr383]
  have hT : T ⊆ R := by
    intro s hs
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
  have hB : 0 < B := by
    dsimp [B]
    exact Finset.prod_pos (fun s hs => hR s (hT hs))
  have hP : 0 < P := by dsimp [P]; positivity
  have hBA : B ≤ A := prod_id_le_prod_succ T
  have hL : (∏ s ∈ R, (s + 1)) = 49152 * (r + 1) * A := by
    rw [← Finset.mul_prod_erase R (fun s : ℕ => s + 1) h127,
      ← Finset.mul_prod_erase (R.erase 127) (fun s : ℕ => s + 1) h383e,
      ← Finset.mul_prod_erase ((R.erase 127).erase 383) (fun s : ℕ => s + 1) hre]
    dsimp [A, T]
    ring
  have hN : (∏ s ∈ R, s) = 48641 * r * B := by
    rw [← Finset.mul_prod_erase R (fun s : ℕ => s) h127,
      ← Finset.mul_prod_erase (R.erase 127) (fun s : ℕ => s) h383e,
      ← Finset.mul_prod_erase ((R.erase 127).erase 383) (fun s : ℕ => s) hre]
    dsimp [B, T]
    ring
  have hpow : 2 ^ p = 1048576 * P := by
    calc
      2 ^ p = 2 ^ ((p - 20) + 20) := by congr 1; omega
      _ = 2 ^ (p - 20) * 2 ^ 20 := pow_add _ _ _
      _ = 1048576 * P := by dsimp [P]; ring
  have hscalar : (1048576 * P + 1) * (49152 * (r + 1) * A) =
      P * (51664184073 * r * B) := by
    calc
      (1048576 * P + 1) * (49152 * (r + 1) * A) =
          (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) := by rw [hpow, hL]
      _ = 2 ^ (p - 20) * 1062153 * (∏ s ∈ R, s) := heq
      _ = P * (51664184073 * r * B) := by rw [hN]; dsimp [P]; ring
  exact scalar_gap P A B r hP hB hBA hscalar

end FleetGapAfter383

end

section

open scoped BigOperators

namespace FleetRefinedForest

theorem weighted_erase_cap (E : Finset ℕ) (z : ℕ) (f : ℕ → ℚ) (C : ℚ)
    (nonneg : ∀ r ∈ E, 0 ≤ f r) (one : 1 ≤ C) (cap : f z ≤ C) :
    (∏ r ∈ E, f r) ≤ C * (∏ r ∈ E.erase z, f r) := by
  classical
  by_cases hz : z ∈ E
  · rw [← Finset.mul_prod_erase E f hz]
    exact mul_le_mul_of_nonneg_right cap
      (Finset.prod_nonneg (fun r hr => nonneg r (Finset.mem_of_mem_erase hr)))
  · have erase : E.erase z = E := by
      ext r
      constructor
      · exact Finset.mem_of_mem_erase
      · intro hr
        exact Finset.mem_erase.mpr ⟨fun eq => hz (eq ▸ hr), hr⟩
    rw [erase]
    calc
      (∏ r ∈ E, f r) = 1 * (∏ r ∈ E, f r) := by ring
      _ ≤ C * (∏ r ∈ E, f r) :=
        mul_le_mul_of_nonneg_right one (Finset.prod_nonneg nonneg)

/-- The refined charge never exceeds the original terminal charge. In particular
    this bounds the reserved large seed's charge by (z+1)/(z-1). -/
theorem refined_charge_le (r g : ℕ) (hr : 1 < r) (growth : 2 * r ≤ g + 1) :
    (((r : ℚ) + 1) / r) * (((g : ℚ) + 1) / ((g : ℚ) - 1)) ≤
      ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
  have rr : (1 : ℚ) < r := by exact_mod_cast hr
  have gr : 2 * (r : ℚ) ≤ (g : ℚ) + 1 := by exact_mod_cast growth
  have gg : (1 : ℚ) < g := by linarith
  have wbound : ((g : ℚ) + 1) / ((g : ℚ) - 1) ≤ (r : ℚ) / ((r : ℚ) - 1) := by
    apply (div_le_div_iff₀ (by linarith : 0 < (g : ℚ) - 1)
      (by linarith : 0 < (r : ℚ) - 1)).mpr
    nlinarith
  calc
    (((r : ℚ) + 1) / r) * (((g : ℚ) + 1) / ((g : ℚ) - 1)) ≤
        (((r : ℚ) + 1) / r) * ((r : ℚ) / ((r : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_left wbound (by positivity)
    _ = ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
      have nz : (r : ℚ) ≠ 0 := by linarith
      have nz1 : (r : ℚ) - 1 ≠ 0 := by linarith
      field_simp


theorem weighted_leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (u w : ℕ → ℚ) (positive : ∀ r ∈ T, 0 < u r)
    (available : ∀ r ∈ T, 1 ≤ w r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T,
      r ∣ i + 1 → r ∣ j + 1 → i = j)
    (step : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → u i * w i ≤ w r) :
    (∏ r ∈ T, u r) ≤ ∏ r ∈ E, (u r * w r) := by
  classical
  let I := T \ E
  let v := fun r => u r * w r
  choose! f hf using child
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj same
    exact unique _ (hf i hi).1 _ (Finset.mem_sdiff.mp hi).1
      _ (Finset.mem_sdiff.mp hj).1 (hf i hi).2 (same ▸ (hf j hj).2)
  have inc : I.image f ⊆ T := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact (hf i hi).1
  have vpos {r : ℕ} (hr : r ∈ T) : 0 < v r :=
    mul_pos (positive r hr) (zero_lt_one.trans_le (available r hr))
  have bound (i : ℕ) (hi : i ∈ I) : v i ≤ w (f i) :=
    step _ (hf i hi).1 _ (Finset.mem_sdiff.mp hi).1 (hf i hi).2
  have paid : (∏ i ∈ I, v i) ≤ ∏ r ∈ T, w r := by
    calc
      (∏ i ∈ I, v i) ≤ ∏ i ∈ I, w (f i) :=
        Finset.prod_le_prod
          (fun i hi => (vpos (Finset.mem_sdiff.mp hi).1).le) bound
      _ = ∏ r ∈ I.image f, w r := (Finset.prod_image inj).symm
      _ ≤ ∏ r ∈ T, w r :=
        Finset.prod_le_prod_of_subset_of_one_le inc
          (fun r hr => zero_le_one.trans (available r (inc hr)))
          (fun r hr _ => available r hr)
  have identity : (∏ r ∈ T, w r) * (∏ r ∈ T, u r) = ∏ r ∈ T, v r := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun r _ => by dsimp [v]; ring)
  have unonneg : 0 ≤ ∏ r ∈ T, u r :=
    Finset.prod_nonneg (fun r hr => (positive r hr).le)
  have total := mul_le_mul_of_nonneg_right paid unonneg
  rw [identity] at total
  have split : (∏ r ∈ I, v r) * (∏ r ∈ E, v r) = ∏ r ∈ T, v r :=
    Finset.prod_sdiff sub
  rw [← split] at total
  have ipos : 0 < ∏ r ∈ I, v r :=
    Finset.prod_pos (fun r hr => vpos (Finset.mem_sdiff.mp hr).1)
  exact le_of_mul_le_mul_left total ipos

/-- A certified lower bound g(r) for the first possible prime parent gives the
    refined terminal charge ((r+1)/r) * ((g(r)+1)/(g(r)-1)). -/
theorem refined_leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (large : ∀ r ∈ T, 1 < r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T,
      r ∣ i + 1 → r ∣ j + 1 → i = j)
    (g : ℕ → ℕ)
    (growth : ∀ r ∈ T, 2 * r ≤ g r + 1)
    (first : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → g r ≤ i) :
    (∏ r ∈ T, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ E, ((((r : ℚ) + 1) / r) *
        (((g r : ℚ) + 1) / ((g r : ℚ) - 1))) := by
  let u := fun r : ℕ => ((r : ℚ) + 1) / r
  let w := fun r : ℕ => ((g r : ℚ) + 1) / ((g r : ℚ) - 1)
  have pos {r : ℕ} (hr : r ∈ T) : (1 : ℚ) < r := by exact_mod_cast large r hr
  have lower {r : ℕ} (hr : r ∈ T) : 2 * (r : ℚ) ≤ (g r : ℚ) + 1 := by
    exact_mod_cast growth r hr
  have gpos {r : ℕ} (hr : r ∈ T) : (1 : ℚ) < g r := by
    have := pos hr
    have := lower hr
    linarith
  have upos (r : ℕ) (hr : r ∈ T) : 0 < u r := by
    have := pos hr
    dsimp [u]
    apply div_pos <;> linarith
  have wone (r : ℕ) (hr : r ∈ T) : 1 ≤ w r := by
    have := gpos hr
    dsimp [w]
    exact (le_div_iff₀ (by linarith : 0 < (g r : ℚ) - 1)).mpr (by linarith)
  have wbound {r : ℕ} (hr : r ∈ T) : w r ≤ (r : ℚ) / ((r : ℚ) - 1) := by
    have rr := pos hr
    have gg := gpos hr
    have gr := lower hr
    dsimp [w]
    apply (div_le_div_iff₀ (by linarith : 0 < (g r : ℚ) - 1)
      (by linarith : 0 < (r : ℚ) - 1)).mpr
    nlinarith
  have step (r : ℕ) (hr : r ∈ T) (i : ℕ) (hi : i ∈ T)
      (edge : r ∣ i + 1) : u i * w i ≤ w r := by
    have ii := pos hi
    have gg := gpos hr
    have gi : (g r : ℚ) ≤ i := by exact_mod_cast first r hr i hi edge
    calc
      u i * w i ≤ u i * ((i : ℚ) / ((i : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left (wbound hi) (upos i hi).le
      _ = ((i : ℚ) + 1) / ((i : ℚ) - 1) := by
        have nz : (i : ℚ) ≠ 0 := by linarith
        have nz1 : (i : ℚ) - 1 ≠ 0 := by linarith
        dsimp [u]
        field_simp
      _ ≤ w r := by
        dsimp [w]
        apply (div_le_div_iff₀ (by linarith : 0 < (i : ℚ) - 1)
          (by linarith : 0 < (g r : ℚ) - 1)).mpr
        nlinarith
  exact weighted_leaf_product T E sub u w upos wone child unique step

end FleetRefinedForest

end

section

open scoped BigOperators

namespace FleetReservedTerminalBudget

/-- Reserving a factor of three from one specified successor is valid even when
    that successor is not terminal. The reserved vertex must be absent from E. -/
theorem reserved_terminal_budget (R E : Finset ℕ) (sub : E ⊆ R)
    (p v c z : ℕ) (hz : z ∈ R) (hzE : z ∉ E)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (pr : ∀ r ∈ R, r.Prime ∧ 3 < r)
    (terminal : ∀ x ∈ E, ∀ r ∈ R, ¬ r ∣ x + 1)
    (bal : (2 ^ p + 1) * (∏ x ∈ R, (x + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r)) :
    (9 * (∏ x ∈ E, (x + 1))) ∣ 2 ^ (p - v) * c := by
  classical
  have insub : insert z E ⊆ R := Finset.insert_subset hz sub
  have spend : 3 * (∏ x ∈ E, (x + 1)) ∣ ∏ x ∈ R, (x + 1) := by
    have whole := Finset.prod_dvd_prod_of_subset (insert z E) R
      (fun x : ℕ => x + 1) insub
    rw [Finset.prod_insert hzE] at whole
    exact (Nat.mul_dvd_mul reserve (dvd_refl _)).trans whole
  have div0 : (3 * (3 * (∏ x ∈ E, (x + 1)))) ∣
      (2 ^ p + 1) * (∏ x ∈ R, (x + 1)) := Nat.mul_dvd_mul seed spend
  have div : (9 * (∏ x ∈ E, (x + 1))) ∣
      (2 ^ p + 1) * (∏ x ∈ R, (x + 1)) := by
    convert div0 using 1; ring
  rw [bal] at div
  have co : (9 * (∏ x ∈ E, (x + 1))).Coprime (∏ r ∈ R, r) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have rp := (pr r hr).1
    have rt := (pr r hr).2
    have c3 : (3 : ℕ).Coprime r :=
      (Nat.coprime_primes Nat.prime_three rp).mpr (by omega)
    apply Nat.Coprime.mul_left
    · change (3 ^ 2).Coprime r
      exact c3.pow_left 2
    · apply Nat.Coprime.prod_left
      intro x hx
      exact (rp.coprime_iff_not_dvd.mpr (terminal x hx r hr)).symm
  exact co.dvd_of_dvd_mul_right div

def charge (r : ℕ) : ℚ := ((r : ℚ) + 1) / ((r : ℚ) - 1)

theorem charge_one_le {r : ℕ} (hr : 1 < r) : 1 ≤ charge r := by
  have h : (1 : ℚ) < r := by exact_mod_cast hr
  dsimp [charge]
  exact (le_div_iff₀ (by linarith : 0 < (r : ℚ) - 1)).mpr (by linarith)

theorem charge_nonneg {r : ℕ} (hr : 1 < r) : 0 ≤ charge r :=
  zero_le_one.trans (charge_one_le hr)

theorem charge_antitone {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    charge b ≤ charge a := by
  have haq : (1 : ℚ) < a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  dsimp [charge]
  apply (div_le_div_iff₀ (by linarith : 0 < (b : ℚ) - 1)
    (by linarith : 0 < (a : ℚ) - 1)).mpr
  nlinarith

theorem terminal_charge_erase_le (E : Finset ℕ) (z : ℕ)
    (large : ∀ r ∈ E, 1 < r) (hz : 1 < z) :
    (∏ r ∈ E, charge r) ≤ charge z * (∏ r ∈ E.erase z, charge r) := by
  classical
  by_cases hzE : z ∈ E
  · exact le_of_eq (Finset.mul_prod_erase E charge hzE).symm
  · have erase : E.erase z = E := by
      ext r
      constructor
      · exact Finset.mem_of_mem_erase
      · intro hr
        exact Finset.mem_erase.mpr ⟨fun eq => hzE (eq ▸ hr), hr⟩
    rw [erase]
    calc
      (∏ r ∈ E, charge r) = 1 * (∏ r ∈ E, charge r) := by ring
      _ ≤ charge z * (∏ r ∈ E, charge r) :=
        mul_le_mul_of_nonneg_right (charge_one_le hz)
          (Finset.prod_nonneg (fun r hr => charge_nonneg (large r hr)))

end FleetReservedTerminalBudget

end

section

open scoped BigOperators

namespace FleetTerminalTokenCount

theorem cancel_reserved_nine (E : Finset ℕ) (k D : ℕ)
    (budget : 9 * (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * (9 * D)) :
    (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D := by
  apply Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 9)
  convert budget using 1; ring

end FleetTerminalTokenCount

end

section

open scoped BigOperators

namespace FleetPureTerminalTail

theorem reciprocal_charge_loss (M : Finset ℕ) (large : ∀ r ∈ M, 1 < r) :
    1 - (∏ r ∈ M, (((r : ℚ) - 1) / (r + 1))) ≤
      ∑ r ∈ M, 2 / ((r : ℚ) + 1) := by
  classical
  revert large
  induction M using Finset.induction_on with
  | empty => intro _; simp
  | @insert a M ha ih =>
    intro large
    have a1 : (1 : ℚ) < a := by exact_mod_cast large a (Finset.mem_insert_self a M)
    have rest : ∀ r ∈ M, 1 < r := fun r hr => large r (Finset.mem_insert_of_mem hr)
    have ih' := ih rest
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    let u := ∏ r ∈ M, (((r : ℚ) - 1) / (r + 1))
    have hu : u ≤ 1 := Finset.prod_le_one
      (fun r hr => by
        have rr : (1 : ℚ) < r := by exact_mod_cast rest r hr
        apply div_nonneg <;> linarith)
      (fun r _ => (div_le_one (by positivity)).mpr (by linarith))
    have rel : ((a : ℚ) - 1) / (a + 1) = 1 - 2 / (a + 1) := by
      field_simp; ring
    change 1 - ((a : ℚ) - 1) / (a + 1) * u ≤ _
    change 1 - u ≤ _ at ih'
    rw [rel]
    have pos : 0 ≤ 2 / ((a : ℚ) + 1) := by positivity
    nlinarith [mul_nonneg pos (sub_nonneg.mpr hu)]

/-- The exponent map is injective because its power determines r+1. Thus even
    allowing every integer exponent gives a geometric reciprocal bound. -/
theorem pure_reciprocal_tail (M : Finset ℕ) (A : ℕ)
    (powers : ∀ r ∈ M, ∃ e : ℕ, A ≤ e ∧ r + 1 = 2 ^ e) :
    (∑ r ∈ M, 2 / ((r : ℚ) + 1)) ≤ 4 / (2 : ℚ) ^ A := by
  classical
  choose! e he using powers
  let j := fun r => e r - A
  let K := M.image j
  have form {r : ℕ} (hr : r ∈ M) : r + 1 = 2 ^ A * 2 ^ (j r) := by
    have h := (he r hr).2
    have split : e r = A + j r := by dsimp [j]; have := (he r hr).1; omega
    rwa [split, pow_add] at h
  have inj : Set.InjOn j (M : Set ℕ) := by
    intro a ha b hb same
    have f := form ha
    rw [same, ← form hb] at f
    omega
  obtain ⟨N, sub⟩ := K.exists_nat_subset_range
  have geom (n : ℕ) : ∑ x ∈ Finset.range n, (1 / (2 : ℚ) ^ x) = 2 - 2 / 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
  have g : (∑ x ∈ K, (1 / (2 : ℚ) ^ x)) ≤ 2 := by
    have u := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun x : ℕ => 1 / (2 : ℚ) ^ x) sub (fun _ _ _ => by positivity)
    rw [geom] at u
    exact u.trans (sub_le_self _ (by positivity))
  have ident : (∑ r ∈ M, 2 / ((r : ℚ) + 1)) =
      (2 / (2 : ℚ) ^ A) * (∑ x ∈ K, 1 / (2 : ℚ) ^ x) := by
    rw [Finset.mul_sum]
    change _ = ∑ x ∈ M.image j, (2 / (2 : ℚ) ^ A) * (1 / (2 : ℚ) ^ x)
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro r hr
    have f : (r : ℚ) + 1 = (2 : ℚ) ^ A * 2 ^ (j r) := by exact_mod_cast form hr
    rw [f]
    ring
  rw [ident]
  calc
    (2 / (2 : ℚ) ^ A) * (∑ x ∈ K, 1 / (2 : ℚ) ^ x) ≤
        (2 / (2 : ℚ) ^ A) * 2 := mul_le_mul_of_nonneg_left g (by positivity)
    _ = 4 / (2 : ℚ) ^ A := by ring

/-- A universal multiplicative cap for every finite collection of pure terminal
    successors whose exponents are at least A. No primality test is needed. -/
theorem pure_charge_tail (M : Finset ℕ) (A : ℕ) (hA : 3 ≤ A)
    (powers : ∀ r ∈ M, ∃ e : ℕ, A ≤ e ∧ r + 1 = 2 ^ e) :
    (∏ r ∈ M, (((r : ℚ) + 1) / ((r : ℚ) - 1))) ≤
      (2 : ℚ) ^ A / ((2 : ℚ) ^ A - 4) := by
  have large : ∀ r ∈ M, 1 < r := by
    intro r hr
    obtain ⟨e, he, eq⟩ := powers r hr
    have lo := Nat.pow_le_pow_right (by decide : 0 < 2) (hA.trans he)
    norm_num at lo
    omega
  have loss := (reciprocal_charge_loss M large).trans (pure_reciprocal_tail M A powers)
  let P := ∏ r ∈ M, (((r : ℚ) + 1) / ((r : ℚ) - 1))
  have positive : 0 < P := by
    apply Finset.prod_pos
    intro r hr
    have rr : (1 : ℚ) < r := by exact_mod_cast large r hr
    apply div_pos <;> linarith
  have invert : (∏ r ∈ M, (((r : ℚ) - 1) / (r + 1))) * P = 1 := by
    dsimp [P]
    rw [← Finset.prod_mul_distrib]
    have each : ∀ r ∈ M,
        (((r : ℚ) - 1) / (r + 1)) * (((r : ℚ) + 1) / ((r : ℚ) - 1)) = 1 := by
      intro r hr
      have rr : (1 : ℚ) < r := by exact_mod_cast large r hr
      have nz1 : (r : ℚ) - 1 ≠ 0 := by linarith
      have nz2 : (r : ℚ) + 1 ≠ 0 := by linarith
      field_simp
    rw [Finset.prod_congr rfl each]
    simp
  have bound : (1 - 4 / (2 : ℚ) ^ A) * P ≤ 1 := by
    have lower : 1 - 4 / (2 : ℚ) ^ A ≤
        ∏ r ∈ M, (((r : ℚ) - 1) / (r + 1)) := by linarith
    have h := mul_le_mul_of_nonneg_right lower positive.le
    rwa [invert] at h
  have lo : (8 : ℚ) ≤ 2 ^ A := by
    calc
      (8 : ℚ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ A := pow_le_pow_right₀ (by norm_num) hA
  have cancel : (2 : ℚ) ^ A * (1 - 4 / (2 : ℚ) ^ A) = (2 : ℚ) ^ A - 4 := by
    field_simp
  have scaled := mul_le_mul_of_nonneg_left bound (by positivity : (0 : ℚ) ≤ 2 ^ A)
  rw [← mul_assoc, cancel, mul_one] at scaled
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < 2 ^ A - 4)).mpr
  simpa only [mul_comm] using scaled

end FleetPureTerminalTail

end

section

open scoped BigOperators

namespace FleetResidualStep

/-- Remove a selected support prime while preserving the exact balance.
    The factor d is the selected successor's odd part; no approximation is used. -/
theorem erase_balance (p v a d b r : ℕ) (R : Finset ℕ)
    (hd : 0 < d) (hvp : v + a ≤ p) (hr : r ∈ R)
    (hsucc : r + 1 = 2 ^ a * d)
    (bal : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (d * b) * (∏ s ∈ R, s)) :
    (2 ^ p + 1) * (∏ s ∈ R.erase r, (s + 1)) =
      2 ^ (p - (v + a)) * (b * r) * (∏ s ∈ R.erase r, s) := by
  classical
  have exp : p - v = a + (p - (v + a)) := by omega
  rw [← Finset.mul_prod_erase R (fun s : ℕ => s + 1) hr,
    ← Finset.mul_prod_erase R (fun s : ℕ => s) hr,
    hsucc, exp, pow_add] at bal
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity : 0 < 2 ^ a) hd)
  calc
    (2 ^ a * d) * ((2 ^ p + 1) * (∏ s ∈ R.erase r, (s + 1))) =
        (2 ^ p + 1) * ((2 ^ a * d) * (∏ s ∈ R.erase r, (s + 1))) := by ring
    _ = (2 ^ a * 2 ^ (p - (v + a))) * (d * b) *
        (r * (∏ s ∈ R.erase r, s)) := bal
    _ = (2 ^ a * d) * (2 ^ (p - (v + a)) * (b * r) *
        (∏ s ∈ R.erase r, s)) := by ring

theorem ratio_identity (p v c : ℕ) (R : Finset ℕ)
    (hv : v ≤ p) (pos : ∀ r ∈ R, 0 < r)
    (bal : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r)) :
    (∏ r ∈ R, (((r : ℚ) + 1) / r)) =
      ((2 : ℚ) ^ p / (2 ^ p + 1)) * ((c : ℚ) / 2 ^ v) := by
  have power : (2 : ℚ) ^ (p - v) * 2 ^ v = 2 ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  have mass : ((2 : ℚ) ^ p + 1) * (∏ r ∈ R, ((r : ℚ) + 1)) =
      (2 : ℚ) ^ (p - v) * c * (∏ r ∈ R, (r : ℚ)) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) bal
    push_cast at h
    exact h
  have live : 0 < ∏ r ∈ R, (r : ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast pos r hr)
  rw [Finset.prod_div_distrib]
  calc
    (∏ r ∈ R, ((r : ℚ) + 1)) / (∏ r ∈ R, (r : ℚ)) =
        ((2 : ℚ) ^ (p - v) * c) / (2 ^ p + 1) := by
      apply (div_eq_div_iff live.ne' (by positivity)).mpr
      linarith only [mass]
    _ = ((2 : ℚ) ^ p / (2 ^ p + 1)) * ((c : ℚ) / 2 ^ v) := by
      rw [← power]
      field_simp

theorem ratio_lower (K p v c : ℕ) (R : Finset ℕ)
    (hp : K < p) (hv : v ≤ p) (hc : 0 < c)
    (pos : ∀ r ∈ R, 0 < r)
    (bal : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r)) :
    ((2 : ℚ) ^ K / (2 ^ K + 1)) * ((c : ℚ) / 2 ^ v) <
      ∏ r ∈ R, (((r : ℚ) + 1) / r) := by
  rw [ratio_identity p v c R hv pos bal]
  have powers : (2 : ℚ) ^ K < 2 ^ p := pow_lt_pow_right₀ (by norm_num) hp
  have frac : (2 : ℚ) ^ K / (2 ^ K + 1) < 2 ^ p / (2 ^ p + 1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  exact mul_lt_mul_of_pos_right frac (by positivity)

end FleetResidualStep

end

section

open scoped BigOperators

namespace FleetOddTerminalCost

def oddCost (r : ℕ) : ℕ := (r + 1) / 2 ^ (r + 1).factorization 2

theorem oddCost_pos (r : ℕ) : 0 < oddCost r :=
  Nat.ordCompl_pos 2 (Nat.succ_ne_zero r)

theorem oddCost_dvd (r : ℕ) : oddCost r ∣ r + 1 :=
  Nat.ordCompl_dvd (r + 1) 2

theorem oddCost_coprime_two (r : ℕ) : (oddCost r).Coprime 2 :=
  (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero r)).symm

theorem oddCost_eq_one_iff (r : ℕ) : oddCost r = 1 ↔ ∃ e : ℕ, r + 1 = 2 ^ e := by
  constructor
  · intro h
    refine ⟨(r + 1).factorization 2, ?_⟩
    have eq := Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2
    change 2 ^ (r + 1).factorization 2 * oddCost r = r + 1 at eq
    simpa only [h, mul_one] using eq.symm
  · rintro ⟨e, he⟩
    dsimp [oddCost]
    rw [he]
    exact Nat.ordCompl_self_pow Nat.prime_two

theorem oddCost_gt_one (r : ℕ) (nonpure : ¬ ∃ e : ℕ, r + 1 = 2 ^ e) :
    1 < oddCost r := by
  have pos := oddCost_pos r
  have ne : oddCost r ≠ 1 := fun h => nonpure ((oddCost_eq_one_iff r).mp h)
  omega

theorem dyadic_spacing (r0 r a b d : ℕ) (lt : r0 < r)
    (form0 : r0 + 1 = 2 ^ a * d) (form : r + 1 = 2 ^ b * d) :
    2 * r0 + 1 ≤ r := by
  have ab : a < b := by
    by_contra bad
    have ba : b ≤ a := by omega
    have powers := Nat.pow_le_pow_right (by decide : 0 < 2) ba
    have products := Nat.mul_le_mul_right d powers
    rw [← form, ← form0] at products
    omega
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt ab)
  have twice : 2 * (r0 + 1) ≤ r + 1 := by
    calc
      2 * (r0 + 1) = 2 ^ (a + 1) * d := by rw [form0, pow_succ]; ring
      _ ≤ 2 ^ b * d := Nat.mul_le_mul_right d powers
      _ = r + 1 := form.symm
  omega


theorem odd_cost_product_dvd (E : Finset ℕ) (k D : ℕ)
    (budget : (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D) :
    (∏ r ∈ E, oddCost r) ∣ D := by
  have co : (∏ r ∈ E, oddCost r).Coprime 2 := by
    apply Nat.Coprime.prod_left
    intro r _
    exact oddCost_coprime_two r
  have pointwise : ∀ F : Finset ℕ,
      (∏ r ∈ F, oddCost r) ∣ ∏ r ∈ F, (r + 1) := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact Nat.mul_dvd_mul (oddCost_dvd a) ih
  have div : (∏ r ∈ E, oddCost r) ∣ 2 ^ k * D :=
    (pointwise E).trans budget
  exact (co.pow_right k).dvd_of_dvd_mul_left div

end FleetOddTerminalCost

end

section

open scoped BigOperators

namespace FleetPrimeTokenCount

theorem prime_product_pos (ps : List ℕ) :
    (∀ p ∈ ps, p.Prime) → 0 < ps.prod := by
  induction ps with
  | nil => intro _; simp
  | cons p ps ih =>
    intro primes
    have hp := (primes p (by simp)).pos
    have rest := ih (fun q hq => primes q (by simp [hq]))
    exact Nat.mul_pos hp rest

theorem card_le_primeFactors_product (E : Finset ℕ) (cost : ℕ → ℕ) :
    (∀ r ∈ E, 1 < cost r) →
      E.card ≤ (∏ r ∈ E, cost r).primeFactorsList.length := by
  classical
  induction E using Finset.induction_on with
  | empty => intro _; simp
  | @insert a E ha ih =>
    intro big
    have a1 : 1 < cost a := big a (Finset.mem_insert_self a E)
    have rest : ∀ r ∈ E, 1 < cost r := fun r hr => big r (Finset.mem_insert_of_mem hr)
    have ep : 0 < ∏ r ∈ E, cost r :=
      Finset.prod_pos (fun r hr => lt_trans Nat.zero_lt_one (rest r hr))
    have ap : 0 < cost a := by omega
    have alen : 0 < (cost a).primeFactorsList.length := by
      by_contra! zero
      have nil := List.length_eq_zero_iff.mp
        (show (cost a).primeFactorsList.length = 0 by omega)
      exact ((Nat.primeFactorsList_ne_nil (cost a)).mpr a1) nil
    have split := (Nat.perm_primeFactorsList_mul ap.ne' ep.ne').length_eq
    rw [List.length_append] at split
    have er := ih rest
    have total : E.card + 1 ≤ (cost a * (∏ r ∈ E, cost r)).primeFactorsList.length := by
      omega
    simpa [ha] using total

theorem card_le_prime_token_count (E : Finset ℕ) (cost : ℕ → ℕ) (ps : List ℕ)
    (primes : ∀ p ∈ ps, p.Prime) (big : ∀ r ∈ E, 1 < cost r)
    (budget : (∏ r ∈ E, cost r) ∣ ps.prod) : E.card ≤ ps.length := by
  have nonzero : ps.prod ≠ 0 := (prime_product_pos ps primes).ne'
  have sub := Nat.primeFactorsList_sublist_of_dvd budget nonzero
  have length := (Nat.primeFactorsList_unique (n := ps.prod) rfl primes).length_eq
  calc
    E.card ≤ (∏ r ∈ E, cost r).primeFactorsList.length :=
      card_le_primeFactors_product E cost big
    _ ≤ ps.prod.primeFactorsList.length := sub.length_le
    _ = ps.length := length.symm

end FleetPrimeTokenCount

end

section

namespace FleetDivisorEnumeration


theorem exists_two_pow_mul_odd (n : ℕ) :
    0 < n → ∃ a d : ℕ, 0 < d ∧ Odd d ∧ n = 2 ^ a * d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases even : 2 ∣ n
    · obtain ⟨m, rfl⟩ := even
      have hm : 0 < m := by omega
      have smaller : m < 2 * m := by omega
      obtain ⟨a, d, hd, odd, eq⟩ := ih m smaller hm
      refine ⟨a + 1, d, hd, odd, ?_⟩
      rw [eq, pow_succ]
      ring
    · refine ⟨0, n, hn, ?_, by simp⟩
      exact Nat.odd_iff.mpr (by omega)

theorem odd_component_dvd {a d k D n : ℕ}
    (odd : Odd d) (form : n = 2 ^ a * d) (budget : n ∣ 2 ^ k * D) : d ∣ D := by
  have dn : d ∣ n := by rw [form]; exact dvd_mul_left d (2 ^ a)
  have total : d ∣ 2 ^ k * D := dn.trans budget
  exact ((Nat.coprime_two_right.mpr odd).pow_right k).dvd_of_dvd_mul_left total

end FleetDivisorEnumeration

end

section

namespace FleetSuccessorCertificates

theorem parent_lower (r K : ℕ) (rp : r.Prime) (r3 : 3 < r)
    (_K2 : 2 ≤ K)
    (excluded : ∀ k : ℕ, 2 ≤ k → k < K → Even k → ¬ (k * r - 1).Prime) :
    ∀ i : ℕ, i.Prime → 3 < i → r ∣ i + 1 → K * r ≤ i + 1 := by
  intro i ip i3 edge
  obtain ⟨k, eq⟩ := edge
  have rodd := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have iodd := Nat.odd_iff.mp (ip.odd_of_ne_two (by omega))
  have k2 : 2 ≤ k := by
    by_contra small
    have cases : k = 0 ∨ k = 1 := by omega
    rcases cases with rfl | rfl
    · simp at eq
    · simp at eq
      omega
  have even : Even k := by
    apply Nat.even_iff.mpr
    have mods := congrArg (fun t : ℕ => t % 2) eq
    rw [Nat.mul_mod, rodd] at mods
    omega
  by_contra bad
  have eq' : i + 1 = k * r := by simpa [Nat.mul_comm] using eq
  have kK : k < K := by
    exact Nat.lt_of_mul_lt_mul_right (show k * r < K * r by omega)
  have repr : i = k * r - 1 := by omega
  exact excluded k k2 kK even (repr ▸ ip)

end FleetSuccessorCertificates

end

section

open scoped BigOperators
open scoped Classical

namespace FleetCoarseCutoff

theorem pure_reciprocal_bound (E : Finset ℕ) (N : ℕ)
    (lower : ∀ r ∈ E, N ≤ r)
    (powers : ∀ r ∈ E, ∃ a : ℕ, r + 1 = 2 ^ a) :
    (∑ r ∈ E, 2 / ((r : ℚ) + 1)) ≤ 4 / ((N : ℚ) + 1) := by
  classical
  by_cases nonempty : E.Nonempty
  · let r0 := E.min' nonempty
    have member : r0 ∈ E := E.min'_mem nonempty
    obtain ⟨A, hA⟩ := powers r0 member
    have bounded : ∀ r ∈ E, ∃ a : ℕ, A ≤ a ∧ r + 1 = 2 ^ a := by
      intro r hr
      obtain ⟨a, ha⟩ := powers r hr
      have min : r0 ≤ r := E.min'_le r hr
      have powle : 2 ^ A ≤ 2 ^ a := by omega
      exact ⟨a, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powle, ha⟩
    have tail := FleetPureTerminalTail.pure_reciprocal_tail E A bounded
    have base : (N : ℚ) + 1 ≤ (2 : ℚ) ^ A := by
      have h : N + 1 ≤ 2 ^ A := by have := lower r0 member; omega
      exact_mod_cast h
    calc
      (∑ r ∈ E, 2 / ((r : ℚ) + 1)) ≤ 4 / (2 : ℚ) ^ A := tail
      _ ≤ 4 / ((N : ℚ) + 1) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  · have empty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp only [empty, Finset.sum_empty]
    positivity

/-- A coarse charge bound used only to make the next prime range finite.
    The sharper knapsack bound is used to close leaves of the search. -/
theorem terminal_product_bound (E : Finset ℕ) (N M : ℕ)
    (cutoff : 2 * M + 3 < N)
    (lower : ∀ r ∈ E, N ≤ r)
    (card : (E.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)).card ≤ M) :
    (∏ r ∈ E, (((r : ℚ) + 1) / ((r : ℚ) - 1))) ≤
      ((N : ℚ) + 1) / ((N : ℚ) - (2 * (M : ℚ) + 3)) := by
  classical
  let P := E.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let Q := E \ P
  have sub : P ⊆ E := Finset.filter_subset _ _
  have Qeq : Q = E.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [Q, P, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have Qcard : Q.card ≤ M := by simpa only [Qeq] using card
  have pure : (∑ r ∈ P, 2 / ((r : ℚ) + 1)) ≤ 4 / ((N : ℚ) + 1) :=
    pure_reciprocal_bound P N (fun r hr => lower r (sub hr))
      (fun r hr => (Finset.mem_filter.mp hr).2)
  have other : (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) ≤
      2 * (M : ℚ) / ((N : ℚ) + 1) := by
    calc
      (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) ≤ ∑ _r ∈ Q, 2 / ((N : ℚ) + 1) := by
        apply Finset.sum_le_sum
        intro r hr
        have h : (N : ℚ) ≤ r := by
          exact_mod_cast lower r (Finset.mem_sdiff.mp hr).1
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        linarith
      _ = (Q.card : ℚ) * (2 / ((N : ℚ) + 1)) := by simp
      _ ≤ (M : ℚ) * (2 / ((N : ℚ) + 1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Qcard) (by positivity)
      _ = 2 * (M : ℚ) / ((N : ℚ) + 1) := by ring
  have split : (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) +
      (∑ r ∈ P, 2 / ((r : ℚ) + 1)) = ∑ r ∈ E, 2 / ((r : ℚ) + 1) :=
    Finset.sum_sdiff sub
  have total : (∑ r ∈ E, 2 / ((r : ℚ) + 1)) ≤
      (2 * (M : ℚ) + 4) / ((N : ℚ) + 1) := by
    calc
      (∑ r ∈ E, 2 / ((r : ℚ) + 1)) =
          (∑ r ∈ Q, 2 / ((r : ℚ) + 1)) +
            (∑ r ∈ P, 2 / ((r : ℚ) + 1)) := split.symm
      _ ≤ 2 * (M : ℚ) / ((N : ℚ) + 1) + 4 / ((N : ℚ) + 1) :=
        add_le_add other pure
      _ = (2 * (M : ℚ) + 4) / ((N : ℚ) + 1) := by ring
  have large : ∀ r ∈ E, 1 < r := by
    intro r hr
    have := lower r hr
    omega
  let product := ∏ r ∈ E, (((r : ℚ) + 1) / ((r : ℚ) - 1))
  have positive : 0 < product := by
    apply Finset.prod_pos
    intro r hr
    have h : (1 : ℚ) < r := by exact_mod_cast large r hr
    apply div_pos <;> linarith
  have invert : (∏ r ∈ E, (((r : ℚ) - 1) / (r + 1))) * product = 1 := by
    dsimp [product]
    rw [← Finset.prod_mul_distrib]
    have each : ∀ r ∈ E, (((r : ℚ) - 1) / (r + 1)) *
        (((r : ℚ) + 1) / ((r : ℚ) - 1)) = 1 := by
      intro r hr
      have h : (1 : ℚ) < r := by exact_mod_cast large r hr
      have nz : (r : ℚ) - 1 ≠ 0 := by linarith
      have nz' : (r : ℚ) + 1 ≠ 0 := by linarith
      field_simp
    rw [Finset.prod_congr rfl each]
    simp
  have loss := (FleetPureTerminalTail.reciprocal_charge_loss E large).trans total
  have bounded : (1 - (2 * (M : ℚ) + 4) / ((N : ℚ) + 1)) * product ≤ 1 := by
    have low : 1 - (2 * (M : ℚ) + 4) / ((N : ℚ) + 1) ≤
        ∏ r ∈ E, (((r : ℚ) - 1) / (r + 1)) := by linarith
    have h := mul_le_mul_of_nonneg_right low positive.le
    rwa [invert] at h
  have cancel : ((N : ℚ) + 1) *
      (1 - (2 * (M : ℚ) + 4) / ((N : ℚ) + 1)) =
      (N : ℚ) - (2 * (M : ℚ) + 3) := by
    field_simp
    ring
  have scaled := mul_le_mul_of_nonneg_left bounded (by positivity : (0 : ℚ) ≤ (N : ℚ) + 1)
  rw [← mul_assoc, cancel, mul_one] at scaled
  have cut : 2 * (M : ℚ) + 3 < N := by exact_mod_cast cutoff
  apply (le_div_iff₀ (by linarith : (0 : ℚ) < (N : ℚ) - (2 * (M : ℚ) + 3))).mpr
  simpa only [mul_comm] using scaled

end FleetCoarseCutoff

end

section

open scoped BigOperators

namespace FleetMinimumTerminal

/-- Odd prime successors grow by at least a factor of two along a divisor edge.
    This is the same elementary argument as the canonical ancestor's growth lemma. -/
theorem prime_successor_growth {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (q3 : 3 < q) (r3 : 3 < r) (divisor : q ∣ r + 1) : 2 * q ≤ r + 1 := by
  obtain ⟨t, eq⟩ := divisor
  have qo := hq.odd_of_ne_two (by omega)
  have ro := hr.odd_of_ne_two (by omega)
  have two : 2 ≤ t := by
    by_contra! small
    obtain ⟨a, ha⟩ := qo
    obtain ⟨b, hb⟩ := ro
    rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst t <;> simp at eq
    omega
  simpa [eq, Nat.mul_comm] using Nat.mul_le_mul_right q two

theorem minimum_is_terminal (R : Finset ℕ) (r : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s) (member : r ∈ R)
    (minimum : ∀ s ∈ R, r ≤ s) : ∀ q ∈ R, ¬ q ∣ r + 1 := by
  intro q hq edge
  have growth := prime_successor_growth (primes q hq).1 (primes r member).1
    (primes q hq).2 (primes r member).2 edge
  have lower := minimum q hq
  have large := (primes r member).2
  omega

/-- The successor of the least remaining support prime spends only the current
    odd budget and powers of two after reserving a three from Q and from z+1. -/
theorem minimum_terminal_budget (p v D : ℕ) (R : Finset ℕ) (r z : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s)
    (member : r ∈ R) (minimum : ∀ s ∈ R, r ≤ s)
    (seed_member : z ∈ R) (distinct : z ≠ r)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (balance : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ s ∈ R, s)) :
    r + 1 ∣ 2 ^ (p - v) * D := by
  classical
  have sub : ({r} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr member
  have no_seed : z ∉ ({r} : Finset ℕ) := by simpa using distinct
  have terminal : ∀ x ∈ ({r} : Finset ℕ), ∀ q ∈ R, ¬ q ∣ x + 1 := by
    intro x hx
    have eq : x = r := Finset.mem_singleton.mp hx
    subst x
    exact minimum_is_terminal R r primes member minimum
  have reserved := FleetReservedTerminalBudget.reserved_terminal_budget
    R {r} sub p v (9 * D) z seed_member no_seed seed reserve primes terminal balance
  have cancelled := FleetTerminalTokenCount.cancel_reserved_nine {r} (p - v) D reserved
  simpa using cancelled

/-- A minimum support prime has a fully enumerated dyadic successor: a positive
    exponent and a positive odd divisor of the current scalar budget. -/
theorem minimum_dyadic_extraction (p v D : ℕ) (R : Finset ℕ) (r z : ℕ)
    (primes : ∀ s ∈ R, s.Prime ∧ 3 < s)
    (member : r ∈ R) (minimum : ∀ s ∈ R, r ≤ s)
    (seed_member : z ∈ R) (distinct : z ≠ r)
    (seed : 3 ∣ 2 ^ p + 1) (reserve : 3 ∣ z + 1)
    (balance : (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) =
      2 ^ (p - v) * (9 * D) * (∏ s ∈ R, s)) :
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ Odd d ∧ r + 1 = 2 ^ a * d ∧ d ∣ D := by
  have budget := minimum_terminal_budget p v D R r z primes member minimum
    seed_member distinct seed reserve balance
  obtain ⟨a, d, positive, odd, form⟩ :=
    FleetDivisorEnumeration.exists_two_pow_mul_odd (r + 1) (by omega)
  have divisor : d ∣ D := FleetDivisorEnumeration.odd_component_dvd odd form budget
  have rodd := Nat.odd_iff.mp ((primes r member).1.odd_of_ne_two (by have := (primes r member).2; omega))
  have dodd := Nat.odd_iff.mp odd
  have exponent : 1 ≤ a := by
    by_contra small
    have zero : a = 0 := by omega
    rw [zero, pow_zero, one_mul] at form
    omega
  exact ⟨a, d, exponent, positive, odd, form, divisor⟩

end FleetMinimumTerminal

end

section

open scoped BigOperators

namespace FleetRoundedProduct

theorem scaled_list_prod_nonneg (S : ℕ) (C : ℕ → ℕ) (xs : List ℕ) :
    0 ≤ (xs.map (fun x => (C x : ℚ) / S)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (by positivity) ih

theorem rounding_step (S : ℕ) (up : ℕ → ℕ) (positive : 0 < S)
    (cover : ∀ n : ℕ, n ≤ up n * S) (b c : ℕ) :
    ((b : ℚ) / S) * ((c : ℚ) / S) ≤ (up (b * c) : ℚ) / S := by
  have hs : (0 : ℚ) < S := by exact_mod_cast positive
  have hs0 : (S : ℚ) ≠ 0 := ne_of_gt hs
  have rounded : (b : ℚ) * c ≤ (up (b * c) : ℚ) * S := by exact_mod_cast cover (b * c)
  calc
    ((b : ℚ) / S) * ((c : ℚ) / S) = ((b : ℚ) * c) / ((S : ℚ) * S) := by ring
    _ ≤ ((up (b * c) : ℚ) * S) / ((S : ℚ) * S) :=
      div_le_div_of_nonneg_right rounded (by positivity)
    _ = (up (b * c) : ℚ) / S := by field_simp

theorem rounded_fold_ratio_bound (S : ℕ) (up C : ℕ → ℕ) (positive : 0 < S)
    (cover : ∀ n : ℕ, n ≤ up n * S) :
    ∀ (xs : List ℕ) (b : ℕ),
      ((b : ℚ) / S) * (xs.map (fun x => (C x : ℚ) / S)).prod ≤
        ((xs.foldl (fun (v : ℕ) x => up (v * C x)) b : ℕ) : ℚ) / S := by
  intro xs
  induction xs with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    calc
      ((b : ℚ) / S) * (((C x : ℚ) / S) *
          (xs.map (fun y => (C y : ℚ) / S)).prod) =
        (((b : ℚ) / S) * ((C x : ℚ) / S)) *
          (xs.map (fun y => (C y : ℚ) / S)).prod := by ring
      _ ≤ ((up (b * C x) : ℚ) / S) *
          (xs.map (fun y => (C y : ℚ) / S)).prod :=
        mul_le_mul_of_nonneg_right (rounding_step S up positive cover b (C x))
          (scaled_list_prod_nonneg S C xs)
      _ ≤ ((xs.foldl (fun (v : ℕ) y => up (v * C y)) (up (b * C x)) : ℕ) : ℚ) / S :=
        ih (up (b * C x))

theorem rounded_product_bound (S : ℕ) (up C : ℕ → ℕ) (positive : 0 < S)
    (cover : ∀ n : ℕ, n ≤ up n * S) (xs : List ℕ) :
    (xs.map (fun x => (C x : ℚ) / S)).prod ≤
      ((xs.foldl (fun (v : ℕ) x => up (v * C x)) S : ℕ) : ℚ) / S := by
  have hs : (S : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  simpa [hs] using rounded_fold_ratio_bound S up C positive cover xs S

theorem subset_product_le (A B : Finset ℕ) (S : ℕ) (C : ℕ → ℕ)
    (sub : A ⊆ B) (one : ∀ x ∈ B, (1 : ℚ) ≤ (C x : ℚ) / S) :
    (∏ x ∈ A, (C x : ℚ) / S) ≤ ∏ x ∈ B, (C x : ℚ) / S := by
  exact Finset.prod_le_prod_of_subset_of_one_le sub
    (fun _ _ => by positivity) (fun x hx _ => one x hx)

end FleetRoundedProduct

end

section

open scoped BigOperators

namespace FleetSeparableTokenBound

def primeWeight (weight : ℕ → ℚ) (n : ℕ) : ℚ :=
  (n.primeFactorsList.map weight).prod

theorem list_prod_one_le (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (ps : List ℕ) : 1 ≤ (ps.map weight).prod := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      1 ≤ (ps.map weight).prod := ih
      _ = 1 * (ps.map weight).prod := (one_mul _).symm
      _ ≤ weight q * (ps.map weight).prod :=
        mul_le_mul_of_nonneg_right (one q) (le_trans (by norm_num) ih)

theorem primeWeight_one_le (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (n : ℕ) : 1 ≤ primeWeight weight n :=
  list_prod_one_le weight one n.primeFactorsList

theorem primeWeight_mul (weight : ℕ → ℚ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    primeWeight weight (a * b) = primeWeight weight a * primeWeight weight b := by
  unfold primeWeight
  calc
    ((a * b).primeFactorsList.map weight).prod =
        ((a.primeFactorsList ++ b.primeFactorsList).map weight).prod :=
      ((Nat.perm_primeFactorsList_mul ha hb).map weight).prod_eq
    _ = (a.primeFactorsList.map weight).prod * (b.primeFactorsList.map weight).prod := by
      rw [List.map_append, List.prod_append]

theorem primeWeight_eq_of_prime_tokens (weight : ℕ → ℚ) (ps : List ℕ) (n : ℕ)
    (product : ps.prod = n) (primes : ∀ q ∈ ps, q.Prime) :
    primeWeight weight n = (ps.map weight).prod := by
  exact ((Nat.primeFactorsList_unique product primes).map weight).prod_eq.symm

theorem primeWeight_mono_of_dvd (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    {a b : ℕ} (divides : a ∣ b) (positive : 0 < b) :
    primeWeight weight a ≤ primeWeight weight b := by
  obtain ⟨c, rfl⟩ := divides
  have az : a ≠ 0 := by
    intro zero
    simp [zero] at positive
  have cz : c ≠ 0 := by
    intro zero
    simp [zero] at positive
  rw [primeWeight_mul weight az cz]
  have nonnegative : 0 ≤ primeWeight weight a :=
    le_trans (by norm_num) (primeWeight_one_le weight one a)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (primeWeight_one_le weight one c) nonnegative

theorem primeWeight_prod (weight : ℕ → ℚ) (E : Finset ℕ) (cost : ℕ → ℕ) :
    (∀ r ∈ E, 0 < cost r) →
      primeWeight weight (∏ r ∈ E, cost r) = ∏ r ∈ E, primeWeight weight (cost r) := by
  classical
  induction E using Finset.induction_on with
  | empty => intro _; simp [primeWeight]
  | @insert a E absent ih =>
    intro positive
    have apos : 0 < cost a := positive a (Finset.mem_insert_self a E)
    have rest : ∀ r ∈ E, 0 < cost r :=
      fun r hr => positive r (Finset.mem_insert_of_mem hr)
    have product_pos : 0 < ∏ r ∈ E, cost r := Finset.prod_pos rest
    simp only [Finset.prod_insert absent]
    rw [primeWeight_mul weight apos.ne' product_pos.ne', ih rest]

theorem prime_tokens_prod_pos (ps : List ℕ) :
    (∀ q ∈ ps, q.Prime) → 0 < ps.prod := by
  induction ps with
  | nil => intro _; simp
  | cons q ps ih =>
    intro primes
    exact Nat.mul_pos (primes q (by simp)).pos
      (ih (fun r hr => primes r (by simp [hr])))

/-- Each terminal charge can be paid by the weights of its prime-factor tokens.
    Divisibility of the total cost prevents any token from being overspent. -/
theorem prod_le_token_product (ps : List ℕ) (primes : ∀ q ∈ ps, q.Prime)
    (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (E : Finset ℕ) (cost : ℕ → ℕ) (charge : ℕ → ℚ)
    (large : ∀ r ∈ E, 1 < cost r)
    (nonnegative : ∀ r ∈ E, 0 ≤ charge r)
    (covered : ∀ r ∈ E, charge r ≤ primeWeight weight (cost r))
    (budget : (∏ r ∈ E, cost r) ∣ ps.prod) :
    (∏ r ∈ E, charge r) ≤ (ps.map weight).prod := by
  calc
    (∏ r ∈ E, charge r) ≤ ∏ r ∈ E, primeWeight weight (cost r) :=
      Finset.prod_le_prod nonnegative covered
    _ = primeWeight weight (∏ r ∈ E, cost r) :=
      (primeWeight_prod weight E cost (fun r hr => Nat.zero_lt_one.trans (large r hr))).symm
    _ ≤ primeWeight weight ps.prod :=
      primeWeight_mono_of_dvd weight one budget (prime_tokens_prod_pos ps primes)
    _ = (ps.map weight).prod := primeWeight_eq_of_prime_tokens weight ps ps.prod rfl primes

theorem list_sum_nonneg {α : Type*} (x : α → ℚ) (nonnegative : ∀ q, 0 ≤ x q)
    (xs : List α) : 0 ≤ (xs.map x).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (nonnegative q) ih

theorem one_add_sum_le_prod {α : Type*} (x : α → ℚ) (nonnegative : ∀ q, 0 ≤ x q)
    (xs : List α) :
    1 + (xs.map x).sum ≤ (xs.map (fun q => 1 + x q)).prod := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have cross : 0 ≤ x q * (xs.map x).sum :=
      mul_nonneg (nonnegative q) (list_sum_nonneg x nonnegative xs)
    calc
      1 + (x q + (xs.map x).sum) ≤
          1 + (x q + (xs.map x).sum) + x q * (xs.map x).sum :=
        le_add_of_nonneg_right cross
      _ = (1 + x q) * (1 + (xs.map x).sum) := by ring
      _ ≤ (1 + x q) * (xs.map (fun r => 1 + x r)).prod :=
        mul_le_mul_of_nonneg_left ih (add_nonneg (by norm_num) (nonnegative q))

end FleetSeparableTokenBound

end

section

namespace FleetCertificate

/-- Numeric state carried by the finite certificate.  The semantic predicate
    also carries the remaining prime support and the reserved large prime. -/
structure State where
  tokens : List ℕ
  exponent : ℕ
  lower : ℕ
  deriving DecidableEq, Repr

def huge : ℕ := 2 ^ 200
def scale : ℕ := 2 ^ 80
def State.budget (s : State) : ℕ := s.tokens.prod
def State.needNum (s : State) : ℕ :=
  9 * s.budget * huge * (huge - 1)
def State.needDen (s : State) : ℕ :=
  2 ^ s.exponent * (huge + 1) ^ 2

theorem all_true_of_mem {α : Type*} (f : α → Bool) (xs : List α)
    (h : xs.all f = true) {x : α} (hx : x ∈ xs) : f x = true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

end FleetCertificate

end

section

namespace FleetCertificate

def scan (excluded : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, start => start
  | fuel + 1, start =>
      if excluded start then scan excluded fuel (start + 1) else start

theorem scan_ge (excluded : ℕ → Bool) (fuel start : ℕ) :
    start ≤ scan excluded fuel start := by
  induction fuel generalizing start with
  | zero => simp [scan]
  | succ fuel ih =>
    by_cases h : excluded start = true
    · simpa [scan, h] using (Nat.le_succ start).trans (ih (start + 1))
    · simp [scan, h]

theorem scan_le (excluded : ℕ → Bool) (fuel start actual : ℕ)
    (lower : start ≤ actual) (live : excluded actual = false) :
    scan excluded fuel start ≤ actual := by
  induction fuel generalizing start with
  | zero => simpa [scan] using lower
  | succ fuel ih =>
    by_cases h : excluded start = true
    · have different : start ≠ actual := by
        intro eq
        subst actual
        simp [h] at live
      have next : start + 1 ≤ actual := by omega
      simpa [scan, h] using ih (start + 1) next
    · simpa [scan, h] using lower

theorem scan_excludes_below (excluded : ℕ → Bool) (fuel start n : ℕ)
    (lower : start ≤ n) (upper : n < scan excluded fuel start) :
    excluded n = true := by
  induction fuel generalizing start with
  | zero => simp [scan] at upper; omega
  | succ fuel ih =>
    by_cases h : excluded start = true
    · by_cases eq : n = start
      · simpa [eq] using h
      · apply ih (start + 1) (by omega)
        simpa [scan, h] using upper
    · simp [scan, h] at upper
      omega

def scanLimit : ℕ := 2 ^ 50
def exponentLimit : ℕ := 60

def dyadicIndex (composite : ℕ → Bool) (d N : ℕ) : ℕ :=
  scan (fun a => decide (d * 2 ^ a - 1 < N) ||
    (decide (d * 2 ^ a - 1 < scanLimit) && composite (d * 2 ^ a - 1))) 100 1

def dyadicFloor (composite : ℕ → Bool) (d N : ℕ) : ℕ :=
  d * 2 ^ dyadicIndex composite d N - 1

def parentIndex (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  scan (fun k => decide (2 * k * r - 1 < scanLimit) &&
    composite (2 * k * r - 1)) 40 1

def parentFloor (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  2 * parentIndex composite r * r - 1

theorem composite_false_of_prime (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (r : ℕ) (prime : r.Prime) :
    composite r = false := by
  cases h : composite r with
  | false => rfl
  | true => exact False.elim (sound r h prime)

theorem dyadicIndex_le (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (d N a : ℕ)
    (positive : 1 ≤ a) (large : N ≤ d * 2 ^ a - 1)
    (prime : (d * 2 ^ a - 1).Prime) : dyadicIndex composite d N ≤ a := by
  have live := composite_false_of_prime composite sound (d * 2 ^ a - 1) prime
  apply scan_le _ 100 1 a positive
  simp [live, not_lt.mpr large]

theorem dyadicFloor_le (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (d N a : ℕ)
    (positive : 1 ≤ a) (large : N ≤ d * 2 ^ a - 1)
    (prime : (d * 2 ^ a - 1).Prime) :
    dyadicFloor composite d N ≤ d * 2 ^ a - 1 := by
  have index := dyadicIndex_le composite sound d N a positive large prime
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) index
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left d powers) 1

theorem parentIndex_ge (composite : ℕ → Bool) (r : ℕ) :
    1 ≤ parentIndex composite r := scan_ge _ 40 1

theorem parentIndex_excludes (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (r k : ℕ)
    (positive : 1 ≤ k) (before : k < parentIndex composite r) :
    ¬ (2 * k * r - 1).Prime := by
  have excluded := scan_excludes_below
    (fun j => decide (2 * j * r - 1 < scanLimit) && composite (2 * j * r - 1))
    40 1 k positive before
  simp only [Bool.and_eq_true] at excluded
  exact sound _ excluded.2

def divisorList : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => divisorList ps ++ (divisorList ps).map (fun d => p * d)

theorem divisorList_complete (ps : List ℕ)
    (primes : ∀ p ∈ ps, p.Prime) {d : ℕ} (hd : d ∣ ps.prod) :
    d ∈ divisorList ps := by
  induction ps generalizing d with
  | nil =>
    have one : d = 1 := Nat.dvd_one.mp hd
    simp [divisorList, one]
  | cons p ps ih =>
    have pp := primes p (by simp)
    have rest : ∀ q ∈ ps, q.Prime := fun q hq => primes q (by simp [hq])
    change d ∣ p * ps.prod at hd
    by_cases hpd : p ∣ d
    · obtain ⟨a, rfl⟩ := hpd
      have ha : a ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left pp.pos hd
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ih rest ha, rfl⟩))
    · have co : d.Coprime p := (pp.coprime_iff_not_dvd.mpr hpd).symm
      have smaller : d ∣ ps.prod := co.dvd_of_dvd_mul_left hd
      exact List.mem_append.mpr (Or.inl (ih rest smaller))

def removeCost : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, p :: ps =>
      if 1 < p ∧ d % p = 0 then removeCost (d / p) ps
      else p :: removeCost d ps

structure Choice where
  oddPart : ℕ
  dyadicExponent : ℕ
  deriving DecidableEq, Repr

def Choice.value (c : Choice) : ℕ := c.oddPart * 2 ^ c.dyadicExponent - 1
def Choice.rest (c : Choice) (s : State) : List ℕ := removeCost c.oddPart s.tokens
def Choice.child (c : Choice) (s : State) : State :=
  { tokens := c.value :: c.rest s
    exponent := s.exponent + c.dyadicExponent
    lower := c.value + 1 }

def cutoff (s : State) : ℕ :=
  ((2 * s.tokens.length + 4) * s.needDen) / (s.needNum - s.needDen) +
    2 * s.tokens.length + 4

def choiceRange (d N U : ℕ) : ℕ → ℕ → List Choice
  | 0, _ => []
  | fuel + 1, a =>
      if d * 2 ^ a - 1 ≤ U then
        let rest := choiceRange d N U fuel (a + 1)
        if N ≤ d * 2 ^ a - 1 then ⟨d, a⟩ :: rest else rest
      else []

theorem choiceRange_complete (d N U fuel start a : ℕ)
    (starts : start ≤ a) (ends : a < start + fuel)
    (lower : N ≤ d * 2 ^ a - 1) (upper : d * 2 ^ a - 1 ≤ U) :
    (⟨d, a⟩ : Choice) ∈ choiceRange d N U fuel start := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    have powers := Nat.pow_le_pow_right (by decide : 0 < 2) starts
    have smaller := Nat.sub_le_sub_right (Nat.mul_le_mul_left d powers) 1
    have in_upper : d * 2 ^ start - 1 ≤ U := smaller.trans upper
    by_cases same : a = start
    · subst a
      simp [choiceRange, in_upper, lower]
    · have tail : (⟨d, a⟩ : Choice) ∈ choiceRange d N U fuel (start + 1) :=
        ih (start + 1) (by omega) (by omega)
      by_cases in_lower : N ≤ d * 2 ^ start - 1
      · simp [choiceRange, in_upper, in_lower, tail]
      · simpa [choiceRange, in_upper, in_lower] using tail

def rawChoices (s : State) : List Choice :=
  (divisorList s.tokens).eraseDups.flatMap (fun d =>
    choiceRange d s.lower (cutoff s) exponentLimit 1)

theorem rawChoices_complete (s : State) (d a : ℕ)
    (hd : d ∈ divisorList s.tokens) (ha : 0 < a) (hb : a ≤ exponentLimit)
    (lower : s.lower ≤ d * 2 ^ a - 1) (upper : d * 2 ^ a - 1 ≤ cutoff s) :
    (⟨d, a⟩ : Choice) ∈ rawChoices s := by
  apply List.mem_flatMap.mpr
  refine ⟨d, ?_, ?_⟩
  · simpa using hd
  · exact choiceRange_complete d s.lower (cutoff s) exponentLimit 1 a
      (by omega) (by omega) lower upper

def choiceActive (composite : ℕ → Bool) (s : State) (c : Choice) : Bool :=
  decide (s.lower ≤ c.value ∧ c.value ≤ cutoff s ∧ composite c.value = false ∧
    2 ^ (s.exponent + c.dyadicExponent) * c.oddPart < 9 * s.budget * c.value)

def choiceValid (s : State) (c : Choice) : Bool :=
  decide (0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
    c.oddPart * (c.rest s).prod = s.budget ∧
    s.exponent + c.dyadicExponent ≤ huge) &&
  (c.rest s).all (fun q => decide (q ∈ s.tokens))

def stepGate (s : State) : Bool :=
  decide (s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
    cutoff s < huge ∧ 3 < s.lower)

def branchChecks (composite : ℕ → Bool) (s : State) : Bool :=
  stepGate s && (rawChoices s).all (fun c =>
    if choiceActive composite s c then choiceValid s c else true)

def childList (composite : ℕ → Bool) (s : State) : List State :=
  ((rawChoices s).filter (choiceActive composite s)).map (fun c => c.child s)

def children (composite : ℕ → Bool) (s : State) : Option (List State) :=
  if branchChecks composite s then some (childList composite s) else none

theorem children_checks (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : branchChecks composite s = true := by
  by_cases checks : branchChecks composite s = true
  · exact checks
  · simp [children, checks] at h

theorem children_list (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : childList composite s = cs := by
  have checks := children_checks composite s cs h
  simpa [children, checks] using h

theorem children_gate (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : stepGate s = true := by
  have checked := children_checks composite s cs h
  simp only [branchChecks, Bool.and_eq_true] at checked
  exact checked.1

theorem choice_valid_of_children (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) (c : Choice) (hc : c ∈ rawChoices s)
    (active : choiceActive composite s c = true) : choiceValid s c = true := by
  have checked := children_checks composite s cs h
  simp only [branchChecks, Bool.and_eq_true] at checked
  have row := all_true_of_mem _ _ checked.2 hc
  simpa [active] using row

theorem choice_child_mem (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) (c : Choice) (hc : c ∈ rawChoices s)
    (active : choiceActive composite s c = true) : c.child s ∈ cs := by
  rw [← children_list composite s cs h]
  apply List.mem_map.mpr
  exact ⟨c, List.mem_filter.mpr ⟨hc, active⟩, rfl⟩

theorem choice_valid_facts (s : State) (c : Choice) (h : choiceValid s c = true) :
    0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
    c.oddPart * (c.rest s).prod = s.budget ∧
    s.exponent + c.dyadicExponent ≤ huge ∧
    (∀ q ∈ c.rest s, q ∈ s.tokens) := by
  have parts := h
  simp only [choiceValid, Bool.and_eq_true] at parts
  have numeric : 0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
      c.oddPart * (c.rest s).prod = s.budget ∧
      s.exponent + c.dyadicExponent ≤ huge := of_decide_eq_true parts.1
  refine ⟨numeric.1, numeric.2.1, numeric.2.2.1, numeric.2.2.2, ?_⟩
  intro q hq
  exact of_decide_eq_true (all_true_of_mem _ _ parts.2 hq)

end FleetCertificate

end

section

namespace FleetCertificate

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem ceilDiv_cover (a b : ℕ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have remainder := Nat.mod_lt (a + b - 1) hb
  have division := Nat.mod_add_div (a + b - 1) b
  rw [Nat.mul_comm b ((a + b - 1) / b)] at division
  have positive : 1 ≤ a + b := by omega
  have cancel := Nat.sub_add_cancel positive
  unfold ceilDiv
  omega


def chargeNum (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  (r + 1) * (parentFloor composite r + 1)

def chargeDen (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  r * (parentFloor composite r - 1)

def roundedCharge (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  ceilDiv (scale * chargeNum composite r) (chargeDen composite r)

def chargeCheck (composite : ℕ → Bool) (r C : ℕ) : Bool :=
  decide (1 < r ∧ 0 < chargeDen composite r ∧
    scale * chargeNum composite r ≤ C * chargeDen composite r)






def smallPureExponents : List ℕ := [2, 3, 5, 7, 13, 17, 19, 31]

def smallPureCheck (composite : ℕ → Bool) : Bool :=
  (List.range 61).all (fun a =>
    if 2 ≤ a ∧ a ∉ smallPureExponents then composite (2 ^ a - 1) else true)

theorem smallPureCheck_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (h : smallPureCheck composite = true) (a : ℕ) (ha : 2 ≤ a)
    (upper : a < 61) (omitted : a ∉ smallPureExponents) :
    ¬ (2 ^ a - 1).Prime := by
  apply sound
  have entry := all_true_of_mem _ _ h (List.mem_range.mpr upper)
  simpa [ha, omitted] using entry

def purePriceChecks (composite : ℕ → Bool) (N : ℕ) : Bool :=
  smallPureExponents.all (fun a =>
    if N ≤ 2 ^ a - 1 then chargeCheck composite (2 ^ a - 1) (roundedCharge composite (2 ^ a - 1))
    else true)

/-- For all exponents a≥61 the generic reciprocal-loss cap is
    2^59/(2^59-1). This deliberately includes even exponents as well. -/
def roundedPureTail : ℕ := ceilDiv (scale * 2 ^ 59) (2 ^ 59 - 1)

def roundedPureFinite (composite : ℕ → Bool) (N : ℕ) : ℕ :=
  (smallPureExponents.filter (fun a => decide (N ≤ 2 ^ a - 1))).foldl
    (fun B a => ceilDiv (B * roundedCharge composite (2 ^ a - 1)) scale) scale

def roundedPure (composite : ℕ → Bool) (N : ℕ) : ℕ :=
  ceilDiv (roundedPureFinite composite N * roundedPureTail) scale

structure BoundsPacket where
  divisors : List ℕ
  prices : List (ℕ × ℕ)
  potentials : List (ℕ × ℕ)
  pure : ℕ
  combined : ℕ
  deriving Repr




def no383Initial : State := ⟨[3, 3, 3, 3, 31, 47, 127], 27, 414⟩
def with281Initial : State := ⟨[3, 3, 3, 31, 127, 281], 28, 681⟩

end FleetCertificate

end

section

open scoped BigOperators

namespace FleetCertificate

/-- A semantic counterexample at an exact numerical search state. The binary
    seed and a reserved large prime are retained through every branch. -/
structure Witness (s : State) where
  p : ℕ
  support : Finset ℕ
  reserved : ℕ
  p_prime : p.Prime
  p_large : huge ≤ p
  exponent_small : s.exponent ≤ huge
  lower_large : 3 < s.lower
  token_primes : ∀ q ∈ s.tokens, q.Prime
  support_primes : ∀ r ∈ support, r.Prime ∧ s.lower ≤ r
  reserved_mem : reserved ∈ support
  reserved_large : huge ≤ reserved
  seed_three : 3 ∣ 2 ^ p + 1
  reserve_three : 3 ∣ reserved + 1
  unique_parent : ∀ r ∈ support, ∀ i ∈ support, ∀ j ∈ support,
    r ∣ i + 1 → r ∣ j + 1 → i = j
  balance : (2 ^ p + 1) * (∏ r ∈ support, (r + 1)) =
    2 ^ (p - s.exponent) * (9 * s.budget) * (∏ r ∈ support, r)

def Counterexample (s : State) : Prop := Nonempty (Witness s)

theorem Witness.support_positive {s : State} (w : Witness s) :
    ∀ r ∈ w.support, 0 < r := fun r hr => (w.support_primes r hr).1.pos

theorem Witness.budget_positive {s : State} (w : Witness s) : 0 < s.budget :=
  FleetPrimeTokenCount.prime_product_pos s.tokens w.token_primes

/-- Exact state transition. The next token list is checked by a product
    identity and membership, so its construction algorithm need not be trusted. -/
def Witness.erase {s : State} (w : Witness s)
    (r a d : ℕ) (rest : List ℕ)
    (member : r ∈ w.support) (small : r < huge)
    (dyadic : r + 1 = 2 ^ a * d) (d_positive : 0 < d)
    (budget : s.budget = d * rest.prod)
    (tokens : ∀ q ∈ rest, q ∈ s.tokens)
    (exponent : s.exponent + a ≤ huge)
    (minimum : ∀ q ∈ w.support.erase r, r + 1 ≤ q) :
    Witness ⟨r :: rest, s.exponent + a, r + 1⟩ := by
  have rp : r.Prime := (w.support_primes r member).1
  have rlarge : 3 < r := lt_of_lt_of_le w.lower_large (w.support_primes r member).2
  have zne : w.reserved ≠ r := by have := w.reserved_large; omega
  have original : (2 ^ w.p + 1) * (∏ q ∈ w.support, (q + 1)) =
      2 ^ (w.p - s.exponent) * (d * (9 * rest.prod)) *
        (∏ q ∈ w.support, q) := by
    rw [w.balance, budget]
    ring
  have reduced := FleetResidualStep.erase_balance w.p s.exponent a d
    (9 * rest.prod) r w.support d_positive (exponent.trans w.p_large)
    member dyadic original
  refine {
    p := w.p
    support := w.support.erase r
    reserved := w.reserved
    p_prime := w.p_prime
    p_large := w.p_large
    exponent_small := exponent
    lower_large := by change 3 < r + 1; omega
    token_primes := ?_
    support_primes := ?_
    reserved_mem := Finset.mem_erase.mpr ⟨zne, w.reserved_mem⟩
    reserved_large := w.reserved_large
    seed_three := w.seed_three
    reserve_three := w.reserve_three
    unique_parent := ?_
    balance := ?_
  }
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact rp
    · exact w.token_primes q (tokens q hq)
  · intro q hq
    exact ⟨(w.support_primes q (Finset.mem_of_mem_erase hq)).1, minimum q hq⟩
  · intro q hq i hi j hj first second
    exact w.unique_parent q (Finset.mem_of_mem_erase hq)
      i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) first second
  · dsimp [State.budget]
    convert reduced using 1
    ring

theorem Witness.euler_lower {s : State} (w : Witness s) :
    ((2 : ℚ) ^ 200 / (2 ^ 200 + 1)) * ((9 * s.budget : ℕ) : ℚ) /
      (2 : ℚ) ^ s.exponent <
        ∏ r ∈ w.support, (((r : ℚ) + 1) / r) := by
  have cutoff : 200 < huge := by norm_num [huge]
  have bound := FleetResidualStep.ratio_lower 200 w.p s.exponent (9 * s.budget)
    w.support (cutoff.trans_le w.p_large) (w.exponent_small.trans w.p_large)
    (Nat.mul_pos (by decide) w.budget_positive) w.support_positive w.balance
  convert bound using 1
  ring

end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

noncomputable def terminalSet (R : Finset ℕ) : Finset ℕ :=
  R.filter (fun r => ∀ q ∈ R, ¬ q ∣ r + 1)

theorem terminalSet_subset (R : Finset ℕ) : terminalSet R ⊆ R :=
  Finset.filter_subset _ _

theorem terminalSet_terminal (R : Finset ℕ) :
    ∀ r ∈ terminalSet R, ∀ q ∈ R, ¬ q ∣ r + 1 := by
  intro r hr
  exact (Finset.mem_filter.mp hr).2

theorem terminalSet_child (R : Finset ℕ) :
    ∀ i ∈ R \ terminalSet R, ∃ r ∈ R, r ∣ i + 1 := by
  intro i hi
  obtain ⟨member, absent⟩ := Finset.mem_sdiff.mp hi
  by_contra no
  push Not at no
  exact absent (Finset.mem_filter.mpr ⟨member, no⟩)

noncomputable def Witness.terminals {s : State} (w : Witness s) : Finset ℕ :=
  (terminalSet w.support).erase w.reserved

theorem Witness.terminals_subset {s : State} (w : Witness s) :
    w.terminals ⊆ w.support := by
  intro r hr
  exact terminalSet_subset w.support (Finset.mem_of_mem_erase hr)

theorem Witness.primes_three {s : State} (w : Witness s) :
    ∀ r ∈ w.support, r.Prime ∧ 3 < r := by
  intro r hr
  exact ⟨(w.support_primes r hr).1,
    lt_of_lt_of_le w.lower_large (w.support_primes r hr).2⟩

theorem Witness.terminal_budget {s : State} (w : Witness s) :
    (∏ r ∈ w.terminals, (r + 1)) ∣ 2 ^ (w.p - s.exponent) * s.budget := by
  have spent := FleetReservedTerminalBudget.reserved_terminal_budget
    w.support w.terminals w.terminals_subset w.p s.exponent (9 * s.budget)
    w.reserved w.reserved_mem (by simp [Witness.terminals])
    w.seed_three w.reserve_three w.primes_three
    (fun r hr => terminalSet_terminal w.support r (Finset.mem_of_mem_erase hr)) w.balance
  exact FleetTerminalTokenCount.cancel_reserved_nine w.terminals (w.p - s.exponent)
    s.budget spent

theorem Witness.terminal_odd_budget {s : State} (w : Witness s) :
    (∏ r ∈ w.terminals, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
  FleetOddTerminalCost.odd_cost_product_dvd w.terminals (w.p - s.exponent)
    s.budget w.terminal_budget

theorem Witness.nonpure_card {s : State} (w : Witness s) :
    (w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)).card ≤
      s.tokens.length := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.tokens.prod :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  exact FleetPrimeTokenCount.card_le_prime_token_count Q FleetOddTerminalCost.oddCost
    s.tokens w.token_primes
    (fun r hr => FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2) budget

def seedCap : ℚ := ((huge : ℚ) + 1) / ((huge : ℚ) - 1)
def State.need (s : State) : ℚ := (s.needNum : ℚ) / s.needDen

theorem huge_large : 3 < huge := by norm_num [huge]
theorem scale_positive : 0 < scale := by norm_num [scale]

theorem seedCap_positive : 0 < seedCap := by
  have hb : (3 : ℚ) < huge := by exact_mod_cast huge_large
  dsimp [seedCap]
  apply div_pos <;> linarith

theorem seedCap_one_le : 1 ≤ seedCap := by
  exact FleetReservedTerminalBudget.charge_one_le (by have := huge_large; omega)

theorem State.need_seedCap (s : State) :
    s.need * seedCap =
      ((2 : ℚ) ^ 200 / (2 ^ 200 + 1)) * ((9 * s.budget : ℕ) : ℚ) /
        (2 : ℚ) ^ s.exponent := by
  have hb : (1 : ℚ) < huge := by exact_mod_cast (show 1 < huge by have := huge_large; omega)
  have hn : 1 ≤ huge := by have := huge_large; omega
  have h1 : (huge : ℚ) - 1 ≠ 0 := by linarith
  have h2 : (huge : ℚ) + 1 ≠ 0 := by linarith
  have hpow : (2 : ℚ) ^ s.exponent ≠ 0 := by positivity
  simp only [State.need, State.needNum, State.needDen, seedCap, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_sub hn, Nat.cast_one, Nat.cast_ofNat]
  have hbpow : (huge : ℚ) = (2 : ℚ) ^ 200 := by norm_num [huge]
  rw [← hbpow]
  field_simp

theorem Witness.coarse_forest {s : State} (w : Witness s) :
    (∏ r ∈ w.support, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ terminalSet w.support, FleetReservedTerminalBudget.charge r := by
  let g : ℕ → ℕ := fun r => 2 * r - 1
  have large : ∀ r ∈ w.support, 1 < r := by
    intro r hr
    have := (w.primes_three r hr).2
    omega
  have growth : ∀ r ∈ w.support, 2 * r ≤ g r + 1 := by
    intro r hr
    have := large r hr
    dsimp [g]
    omega
  have first : ∀ r ∈ w.support, ∀ i ∈ w.support, r ∣ i + 1 → g r ≤ i := by
    intro r hr i hi edge
    have bound := FleetMinimumTerminal.prime_successor_growth
      (w.primes_three r hr).1 (w.primes_three i hi).1
      (w.primes_three r hr).2 (w.primes_three i hi).2 edge
    dsimp [g]
    omega
  have forest := FleetRefinedForest.refined_leaf_product w.support
    (terminalSet w.support) (terminalSet_subset w.support) large
    (terminalSet_child w.support) w.unique_parent g growth first
  apply forest.trans
  apply Finset.prod_le_prod
  · intro r hr
    have hrR := terminalSet_subset w.support hr
    have rr : (1 : ℚ) < r := by exact_mod_cast large r hrR
    have gg : (1 : ℚ) < g r := by
      have h : 2 * (r : ℚ) ≤ (g r : ℚ) + 1 := by exact_mod_cast growth r hrR
      linarith
    apply mul_nonneg
    · positivity
    · exact div_nonneg (by linarith) (by linarith)
  · intro r hr
    have hrR := terminalSet_subset w.support hr
    exact FleetRefinedForest.refined_charge_le r (g r) (large r hrR) (growth r hrR)

theorem Witness.need_lt_coarse_terminals {s : State} (w : Witness s) :
    s.need < ∏ r ∈ w.terminals, FleetReservedTerminalBudget.charge r := by
  have zlarge : 1 < w.reserved := by
    have := huge_large
    have := w.reserved_large
    omega
  have ez := FleetReservedTerminalBudget.terminal_charge_erase_le
    (terminalSet w.support) w.reserved
    (fun r hr => by
      have := (w.primes_three r (terminalSet_subset w.support hr)).2
      omega) zlarge
  have zcap : FleetReservedTerminalBudget.charge w.reserved ≤ seedCap :=
    FleetReservedTerminalBudget.charge_antitone
      (by have := huge_large; omega) w.reserved_large
  have prodnonneg : 0 ≤ ∏ r ∈ w.terminals, FleetReservedTerminalBudget.charge r := by
    apply Finset.prod_nonneg
    intro r hr
    apply FleetReservedTerminalBudget.charge_nonneg
    have := (w.primes_three r (w.terminals_subset hr)).2
    omega
  have bounded : (∏ r ∈ w.support, (((r : ℚ) + 1) / r)) ≤
      seedCap * (∏ r ∈ w.terminals, FleetReservedTerminalBudget.charge r) :=
    w.coarse_forest.trans (ez.trans (mul_le_mul_of_nonneg_right zcap prodnonneg))
  have lower := w.euler_lower.trans_le bounded
  rw [← s.need_seedCap, mul_comm s.need seedCap] at lower
  by_contra! bad
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad seedCap_positive.le)) lower

end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

theorem State.needDen_positive (s : State) : 0 < s.needDen := by
  dsimp [State.needDen]
  positivity

theorem State.beyond_cutoff (s : State) (r : ℕ)
    (need : s.needDen < s.needNum) (large : cutoff s < r) :
    2 * s.tokens.length + 3 < r ∧
    ((r : ℚ) + 1) / ((r : ℚ) - (2 * (s.tokens.length : ℚ) + 3)) ≤ s.need := by
  let T : ℕ := 2 * s.tokens.length + 4
  let d : ℕ := s.needNum - s.needDen
  let q : ℕ := T * s.needDen / d
  have dpos : 0 < d := by dsimp [d]; omega
  have div := Nat.mod_add_div (T * s.needDen) d
  have rem := Nat.mod_lt (T * s.needDen) dpos
  have floor : T * s.needDen < (q + 1) * d := by
    calc
      T * s.needDen = (T * s.needDen) % d + d * q := div.symm
      _ < d + d * q := Nat.add_lt_add_right rem _
      _ = (q + 1) * d := by ring
  have rbound : q + T < r := by
    dsimp [cutoff] at large
    dsimp [q, T, d]
    omega
  have rt : 2 * s.tokens.length + 3 < r := by
    have inner : 2 * s.tokens.length + 3 < T := by dsimp [T]; omega
    exact inner.trans ((Nat.le_add_left T q).trans_lt rbound)
  refine ⟨rt, ?_⟩
  have rtq : 2 * (s.tokens.length : ℚ) + 3 < r := by exact_mod_cast rt
  have denq : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
  have ndq : (d : ℚ) = (s.needNum : ℚ) - s.needDen :=
    Nat.cast_sub (Nat.le_of_lt need)
  have floorq : (T : ℚ) * s.needDen < ((q : ℚ) + 1) * d := by exact_mod_cast floor
  have rboundq : (q : ℚ) + T < r := by exact_mod_cast rbound
  have Tq : (T : ℚ) = 2 * (s.tokens.length : ℚ) + 4 := by dsimp [T]; push_cast; ring
  have dpq : (0 : ℚ) < d := by exact_mod_cast dpos
  dsimp [State.need]
  apply (div_le_div_iff₀ (by linarith :
    (0 : ℚ) < (r : ℚ) - (2 * (s.tokens.length : ℚ) + 3)) denq).mpr
  have multiplied := mul_lt_mul_of_pos_right rboundq dpq
  have numerator : (s.needNum : ℚ) = (s.needDen : ℚ) + d := by linarith only [ndq]
  rw [numerator]
  rw [Tq] at floorq multiplied
  nlinarith only [floorq, multiplied]

theorem Witness.minimum_le_cutoff {s : State} (w : Witness s) (r : ℕ)
    (minimum : ∀ q ∈ w.support, r ≤ q)
    (need : s.needDen < s.needNum) : r ≤ cutoff s := by
  by_contra! large
  have beyond := s.beyond_cutoff r need large
  have terminal := FleetCoarseCutoff.terminal_product_bound w.terminals r s.tokens.length
    beyond.1 (fun q hq => minimum q (w.terminals_subset hq)) w.nonpure_card
  have lower := w.need_lt_coarse_terminals
  exact (not_lt_of_ge (terminal.trans beyond.2)) lower

theorem Witness.choice_abundance {s : State} (w : Witness s) (r a d : ℕ)
    (member : r ∈ w.support) (dpos : 0 < d) (form : r + 1 = 2 ^ a * d) :
    2 ^ (s.exponent + a) * d < 9 * s.budget * r := by
  let A := ∏ q ∈ w.support.erase r, (q + 1)
  let B := ∏ q ∈ w.support.erase r, q
  let P := 2 ^ (w.p - s.exponent)
  have Bpos : 0 < B := Finset.prod_pos
    (fun q hq => w.support_positive q (Finset.mem_of_mem_erase hq))
  have BA : B ≤ A := FleetGapAfter383.prod_id_le_prod_succ (w.support.erase r)
  have Ppos : 0 < P := by dsimp [P]; positivity
  have two : 2 ^ w.p = P * 2 ^ s.exponent := by
    dsimp [P]
    rw [← pow_add, Nat.sub_add_cancel (w.exponent_small.trans w.p_large)]
  have balance : (P * 2 ^ s.exponent + 1) * (2 ^ a * d * A) =
      P * (9 * s.budget) * (r * B) := by
    have h := w.balance
    rw [← Finset.mul_prod_erase w.support (fun q : ℕ => q + 1) member,
      ← Finset.mul_prod_erase w.support (fun q : ℕ => q) member, form, two] at h
    exact h
  have positive : 0 < 2 ^ a * d * B := by positivity
  have prod : (P * B) * (2 ^ (s.exponent + a) * d) <
      (P * B) * (9 * s.budget * r) := by
    calc
      (P * B) * (2 ^ (s.exponent + a) * d) =
          (P * 2 ^ s.exponent) * (2 ^ a * d * B) := by rw [pow_add]; ring
      _ < (P * 2 ^ s.exponent + 1) * (2 ^ a * d * B) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) positive
      _ ≤ (P * 2 ^ s.exponent + 1) * (2 ^ a * d * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ BA)
      _ = (P * B) * (9 * s.budget * r) := by rw [balance]; ring
  exact Nat.lt_of_mul_lt_mul_left prod

/-- Every semantic counterexample follows an accepted branch. The Boolean
    procedure is allowed to retain composite or otherwise spurious choices. -/
theorem children_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State) (cs : List State)
    (accepted : children composite s = some cs) (counterexample : Counterexample s) :
    ∃ t ∈ cs, Counterexample t := by
  obtain ⟨w⟩ := counterexample
  have gate := children_gate composite s cs accepted
  have gateFacts : s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
      cutoff s < huge ∧ 3 < s.lower := of_decide_eq_true gate
  have nonempty : w.support.Nonempty := ⟨w.reserved, w.reserved_mem⟩
  let r := w.support.min' nonempty
  have member : r ∈ w.support := w.support.min'_mem nonempty
  have minimum : ∀ q ∈ w.support, r ≤ q := fun q hq => w.support.min'_le q hq
  have upper := w.minimum_le_cutoff r minimum gateFacts.1
  have small : r < huge := upper.trans_lt gateFacts.2.2.1
  have distinct : w.reserved ≠ r := by have := w.reserved_large; omega
  obtain ⟨a, d, apos, dpos, _dodd, form, divides⟩ :=
    FleetMinimumTerminal.minimum_dyadic_extraction w.p s.exponent s.budget w.support
      r w.reserved w.primes_three member minimum w.reserved_mem distinct
      w.seed_three w.reserve_three w.balance
  have enumerated : d ∈ divisorList s.tokens :=
    divisorList_complete s.tokens w.token_primes divides
  have powbound : 2 ^ a < 2 ^ exponentLimit := by
    have lower : 2 ^ a ≤ 2 ^ a * d := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (2 ^ a) (Nat.succ_le_of_lt dpos)
    rw [← form] at lower
    exact lower.trans_lt ((Nat.succ_le_succ upper).trans_lt gateFacts.2.1)
  have amax : a < exponentLimit := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powbound
  let c : Choice := ⟨d, a⟩
  have value : c.value = r := by dsimp [c, Choice.value]; rw [Nat.mul_comm d]; omega
  have raw : c ∈ rawChoices s := rawChoices_complete s d a enumerated apos (by omega)
      (by simpa only [← value, c, Choice.value] using (w.support_primes r member).2)
      (by simpa only [← value, c, Choice.value] using upper)
  have live : composite r = false := composite_false_of_prime composite sound r
    (w.support_primes r member).1
  have abundant := w.choice_abundance r a d member dpos form
  have active : choiceActive composite s c = true := by
    apply decide_eq_true
    rw [value]
    exact ⟨(w.support_primes r member).2, upper, live, abundant⟩
  have valid := choice_valid_facts s c (choice_valid_of_children composite s cs accepted c raw active)
  have next := w.erase r a d (c.rest s) member small form dpos valid.2.2.1.symm
    valid.2.2.2.2 valid.2.2.2.1
    (fun q hq => by
      obtain ⟨ne, hq⟩ := Finset.mem_erase.mp hq
      have lower := minimum q hq
      omega)
  refine ⟨c.child s, choice_child_mem composite s cs accepted c raw active, ?_⟩
  have same : c.child s = ⟨r :: c.rest s, s.exponent + a, r + 1⟩ := by
    simp only [Choice.child, value, c]
  rw [same]
  exact ⟨next⟩

end FleetCertificate

end

section

namespace W20CompositeOracle

def properFactor (n d : ℕ) : Bool := decide (1 < d ∧ d < n ∧ n % d = 0)

theorem properFactor_sound {n d : ℕ} (h : properFactor n d = true) : ¬ n.Prime := by
  have hd : 1 < d ∧ d < n ∧ n % d = 0 := of_decide_eq_true h
  intro hp
  have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero hd.2.2
  rcases hp.eq_one_or_self_of_dvd d hdiv with he | he <;> omega

end W20CompositeOracle

end

section

namespace FleetCertificate

def refinedCharge (composite : ℕ → Bool) (r : ℕ) : ℚ :=
  (((r : ℚ) + 1) / r) *
    (((parentFloor composite r : ℚ) + 1) / ((parentFloor composite r : ℚ) - 1))

abbrev charge (composite : ℕ → Bool) (r : ℕ) : ℚ := refinedCharge composite r

theorem parentFloor_growth (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    2 * r ≤ parentFloor composite r + 1 := by
  have index := parentIndex_ge composite r
  have bound : 2 * r ≤ 2 * parentIndex composite r * r := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 index)
  have positive : 1 ≤ 2 * parentIndex composite r * r := by omega
  simpa only [parentFloor, Nat.sub_add_cancel positive] using bound

theorem parentFloor_one_lt (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    1 < parentFloor composite r := by
  have := parentFloor_growth composite r hr
  omega

theorem parentFloor_first (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (r i : ℕ) (rp : r.Prime) (ip : i.Prime) (r3 : 3 < r) (i3 : 3 < i)
    (edge : r ∣ i + 1) : parentFloor composite r ≤ i := by
  have index := parentIndex_ge composite r
  have K2 : 2 ≤ 2 * parentIndex composite r := by omega
  have excluded : ∀ k : ℕ, 2 ≤ k → k < 2 * parentIndex composite r →
      Even k → ¬ (k * r - 1).Prime := by
    intro k hk before even
    obtain ⟨j, hj⟩ := even
    have form : k = 2 * j := by omega
    have positive : 1 ≤ j := by omega
    have smaller : j < parentIndex composite r := by omega
    simpa only [form] using
      parentIndex_excludes composite sound r j positive smaller
  have bound := FleetSuccessorCertificates.parent_lower r
    (2 * parentIndex composite r) rp r3 K2 excluded i ip i3 edge
  dsimp [parentFloor]
  omega

theorem refinedCharge_le_coarse (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    refinedCharge composite r ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
  exact FleetRefinedForest.refined_charge_le r (parentFloor composite r) hr
    (parentFloor_growth composite r hr)

theorem euler_le_refinedCharge (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    ((r : ℚ) + 1) / r ≤ refinedCharge composite r := by
  have rr : (1 : ℚ) < r := by exact_mod_cast hr
  have gg : (1 : ℚ) < parentFloor composite r := by
    exact_mod_cast parentFloor_one_lt composite r hr
  have one : (1 : ℚ) ≤ ((parentFloor composite r : ℚ) + 1) /
      ((parentFloor composite r : ℚ) - 1) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  have unonneg : (0 : ℚ) ≤ ((r : ℚ) + 1) / r := by positivity
  calc
    ((r : ℚ) + 1) / r = (((r : ℚ) + 1) / r) * 1 := by ring
    _ ≤ refinedCharge composite r := mul_le_mul_of_nonneg_left one unonneg

theorem refinedCharge_one_le (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    1 ≤ refinedCharge composite r := by
  have rr : (1 : ℚ) < r := by exact_mod_cast hr
  have first : (1 : ℚ) ≤ ((r : ℚ) + 1) / r :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  exact first.trans (euler_le_refinedCharge composite r hr)

theorem refinedCharge_nonneg (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    0 ≤ refinedCharge composite r := zero_le_one.trans (refinedCharge_one_le composite r hr)


theorem charge_one_le (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    1 ≤ charge composite r := refinedCharge_one_le composite r hr

theorem charge_nonneg (composite : ℕ → Bool) (r : ℕ) (hr : 1 < r) :
    0 ≤ charge composite r := refinedCharge_nonneg composite r hr

theorem chargeCheck_bound {composite : ℕ → Bool} {r C : ℕ}
    (h : chargeCheck composite r C = true) :
    refinedCharge composite r ≤ (C : ℚ) / scale := by
  have checked : 1 < r ∧ 0 < chargeDen composite r ∧
      scale * chargeNum composite r ≤ C * chargeDen composite r := of_decide_eq_true h
  have g1 : 1 ≤ parentFloor composite r :=
    (parentFloor_one_lt composite r checked.1).le
  have denpos : (0 : ℚ) < chargeDen composite r := by exact_mod_cast checked.2.1
  have scale_pos : (0 : ℚ) < scale := by norm_num [scale]
  have identity : refinedCharge composite r =
      (chargeNum composite r : ℚ) / (chargeDen composite r : ℚ) := by
    rw [refinedCharge, div_mul_div_comm]
    simp only [chargeNum, chargeDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub g1]
  rw [identity]
  apply (div_le_div_iff₀ denpos scale_pos).mpr
  have numeric : (scale : ℚ) * (chargeNum composite r : ℚ) ≤
      (C : ℚ) * (chargeDen composite r : ℚ) := by exact_mod_cast checked.2.2
  simpa only [mul_comm] using numeric

theorem dyadicFloor_succ (composite : ℕ → Bool) (d N : ℕ) (hd : 0 < d) :
    dyadicFloor composite d N + 1 = 2 ^ dyadicIndex composite d N * d := by
  have positive : 0 < d * 2 ^ dyadicIndex composite d N :=
    Nat.mul_pos hd (pow_pos (by decide) _)
  have one : 1 ≤ d * 2 ^ dyadicIndex composite d N := by omega
  rw [dyadicFloor, Nat.sub_add_cancel one, Nat.mul_comm]

theorem oddCost_succ (r : ℕ) :
    r + 1 = 2 ^ (r + 1).factorization 2 * FleetOddTerminalCost.oddCost r := by
  exact (Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2).symm

theorem oddCost_exponent_pos (r : ℕ) (rp : r.Prime) (r3 : 3 < r) :
    1 ≤ (r + 1).factorization 2 := by
  have odd := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have divisor : 2 ∣ r + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have positive : 0 < (r + 1).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero r) divisor
  exact Nat.succ_le_of_lt positive

/-- A later dyadic successor has coarse charge at most the first candidate's
Euler factor, so no monotonicity of the refined charge is assumed. -/
theorem refinedCharge_le_dyadic_price (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (r N d C : ℕ) (prime : r.Prime) (large : 3 < r) (lower : N ≤ r)
    (cost : d = FleetOddTerminalCost.oddCost r)
    (checked : chargeCheck composite (dyadicFloor composite d N) C = true) :
    refinedCharge composite r ≤ (C : ℚ) / scale := by
  subst d
  let d := FleetOddTerminalCost.oddCost r
  let a := (r + 1).factorization 2
  let r0 := dyadicFloor composite d N
  have dpos : 0 < d := FleetOddTerminalCost.oddCost_pos r
  have apos : 1 ≤ a := oddCost_exponent_pos r prime large
  have form : r + 1 = 2 ^ a * d := oddCost_succ r
  have candidate : d * 2 ^ a - 1 = r := by
    rw [Nat.mul_comm, ← form]
    omega
  have floor_le : r0 ≤ r := by
    have bound := dyadicFloor_le composite sound d N a apos
      (by simpa only [candidate] using lower) (by simpa only [candidate] using prime)
    simpa only [candidate] using bound
  have checks : 1 < r0 ∧ 0 < chargeDen composite r0 ∧
      scale * chargeNum composite r0 ≤ C * chargeDen composite r0 :=
    of_decide_eq_true checked
  have priced : refinedCharge composite r0 ≤ (C : ℚ) / scale := chargeCheck_bound checked
  rcases lt_or_eq_of_le floor_le with later | same
  · have form0 : r0 + 1 = 2 ^ dyadicIndex composite d N * d :=
      dyadicFloor_succ composite d N dpos
    have gap := FleetOddTerminalCost.dyadic_spacing r0 r
      (dyadicIndex composite d N) a d later form0 form
    have gapQ : 2 * (r0 : ℚ) + 1 ≤ r := by exact_mod_cast gap
    have rr : (1 : ℚ) < r := by exact_mod_cast (show 1 < r by omega)
    have r0r : (1 : ℚ) < r0 := by exact_mod_cast checks.1
    have later_bound : ((r : ℚ) + 1) / ((r : ℚ) - 1) ≤
        ((r0 : ℚ) + 1) / r0 := by
      apply (div_le_div_iff₀ (by linarith only [rr])
        (by linarith only [r0r])).mpr
      nlinarith only [gapQ]
    exact (refinedCharge_le_coarse composite r (by omega)).trans
      (later_bound.trans ((euler_le_refinedCharge composite r0 checks.1).trans priced))
  · simpa only [same] using priced

end FleetCertificate

end

section

open scoped BigOperators

namespace FleetCertificate

def smallPureList (N : ℕ) : List ℕ :=
  smallPureExponents.filter (fun a => decide (N ≤ 2 ^ a - 1))

theorem smallPureExponent_two_le (a : ℕ) (ha : a ∈ smallPureExponents) : 2 ≤ a := by
  simp [smallPureExponents] at ha
  omega


theorem mersenne_one_lt (a : ℕ) (ha : 2 ≤ a) : 1 < 2 ^ a - 1 := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  norm_num at bound
  omega


theorem pure_price_bound (composite : ℕ → Bool) (N a : ℕ)
    (prices : purePriceChecks composite N = true)
    (ha : a ∈ smallPureExponents) (large : N ≤ 2 ^ a - 1) :
    refinedCharge composite (2 ^ a - 1) ≤
      (roundedCharge composite (2 ^ a - 1) : ℚ) / scale := by
  apply chargeCheck_bound
  have entry := all_true_of_mem _ _ prices ha
  simpa [large] using entry


theorem roundedPureFinite_filter (composite : ℕ → Bool) (N : ℕ) :
    roundedPureFinite composite N =
      (smallPureList N).foldl (fun B a =>
        ceilDiv (B * roundedCharge composite (2 ^ a - 1)) scale) scale := rfl


theorem pure_finite_list_bound (composite : ℕ → Bool) (N : ℕ) :
    ((smallPureList N).map (fun a =>
      (roundedCharge composite (2 ^ a - 1) : ℚ) / scale)).prod ≤
      (roundedPureFinite composite N : ℚ) / scale := by
  have positive : 0 < scale := by norm_num [scale]
  have rounded := FleetRoundedProduct.rounded_product_bound scale
    (fun n => ceilDiv n scale) (fun a => roundedCharge composite (2 ^ a - 1))
    positive (fun n => ceilDiv_cover n scale positive) (smallPureList N)
  rw [← roundedPureFinite_filter] at rounded
  exact rounded


theorem pure_tail_rounding :
    (2 : ℚ) ^ 61 / ((2 : ℚ) ^ 61 - 4) ≤ (roundedPureTail : ℚ) / scale := by
  decide +kernel


/-- Every finite collection of pure terminal costs is bounded by the computed
    rounded Mersenne factor. The finite scan only excludes composites with a
    sound oracle; the infinite tail deliberately allows every exponent ≥61. -/
theorem pure_refined_product_bound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (E : Finset ℕ) (N : ℕ)
    (primes : ∀ r ∈ E, r.Prime) (large : ∀ r ∈ E, 3 < r)
    (lower : ∀ r ∈ E, N ≤ r)
    (powers : ∀ r ∈ E, ∃ a : ℕ, r + 1 = 2 ^ a)
    (small : smallPureCheck composite = true)
    (prices : purePriceChecks composite N = true) :
    (∏ r ∈ E, refinedCharge composite r) ≤ (roundedPure composite N : ℚ) / scale := by
  classical
  choose! exponent representation using powers
  let F := E.filter (fun r => exponent r < 61)
  let T := E.filter (fun r => 61 ≤ exponent r)
  let xs := smallPureList N
  let C := fun a : ℕ => roundedCharge composite (2 ^ a - 1)
  let A := F.image exponent

  have repr {r : ℕ} (hr : r ∈ E) : r = 2 ^ exponent r - 1 := by
    have eq := representation r hr
    omega

  have exponent_two {r : ℕ} (hr : r ∈ E) : 2 ≤ exponent r := by
    have rr := large r hr
    have form := representation r hr
    by_contra bad
    have cases : exponent r = 0 ∨ exponent r = 1 := by omega
    rcases cases with h | h <;> rw [h] at form <;> norm_num at form <;> omega

  have selected {r : ℕ} (hr : r ∈ F) : exponent r ∈ xs := by
    obtain ⟨hrE, short⟩ := Finset.mem_filter.mp hr
    have listed : exponent r ∈ smallPureExponents := by
      by_contra omitted
      have composite := smallPureCheck_sound composite sound small (exponent r)
        (exponent_two hrE) short omitted
      exact composite ((repr hrE) ▸ primes r hrE)
    apply List.mem_filter.mpr
    refine ⟨listed, ?_⟩
    exact decide_eq_true (by simpa only [← repr hrE] using lower r hrE)

  have injective : Set.InjOn exponent (F : Set ℕ) := by
    intro a ha b hb same
    have fa := representation a (Finset.mem_filter.mp ha).1
    have fb := representation b (Finset.mem_filter.mp hb).1
    rw [same] at fa
    omega

  have subset : A ⊆ xs.toFinset := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (selected hr)

  have one : ∀ a ∈ xs.toFinset, (1 : ℚ) ≤ (C a : ℚ) / scale := by
    intro a ha
    have member : a ∈ xs := List.mem_toFinset.mp ha
    obtain ⟨listed, in_range⟩ := List.mem_filter.mp member
    have in_range' : N ≤ 2 ^ a - 1 := of_decide_eq_true in_range
    exact (refinedCharge_one_le composite (2 ^ a - 1)
      (mersenne_one_lt a (smallPureExponent_two_le a listed))).trans
        (pure_price_bound composite N a prices listed in_range')

  have nodup : xs.Nodup := by
    exact (by decide : smallPureExponents.Nodup).filter _

  have finite_bound : (∏ r ∈ F, refinedCharge composite r) ≤
      (roundedPureFinite composite N : ℚ) / scale := by
    calc
      (∏ r ∈ F, refinedCharge composite r) ≤
          ∏ r ∈ F, (C (exponent r) : ℚ) / scale := by
        apply Finset.prod_le_prod
        · intro r hr
          exact refinedCharge_nonneg composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
        · intro r hr
          have hrE := (Finset.mem_filter.mp hr).1
          obtain ⟨listed, in_range⟩ := List.mem_filter.mp (selected hr)
          have bound := pure_price_bound composite N (exponent r) prices listed
            (of_decide_eq_true in_range)
          calc
            refinedCharge composite r = refinedCharge composite (2 ^ exponent r - 1) :=
              congrArg (refinedCharge composite) (repr hrE)
            _ ≤ (C (exponent r) : ℚ) / scale := bound
      _ = ∏ a ∈ A, (C a : ℚ) / scale := by
        dsimp [A]
        rw [Finset.prod_image injective]
      _ ≤ ∏ a ∈ xs.toFinset, (C a : ℚ) / scale :=
        FleetRoundedProduct.subset_product_le A xs.toFinset scale C subset one
      _ = (xs.map (fun a => (C a : ℚ) / scale)).prod := List.prod_toFinset _ nodup
      _ ≤ (roundedPureFinite composite N : ℚ) / scale := pure_finite_list_bound composite N

  have tail_powers : ∀ r ∈ T, ∃ a : ℕ, 61 ≤ a ∧ r + 1 = 2 ^ a := by
    intro r hr
    obtain ⟨hrE, long⟩ := Finset.mem_filter.mp hr
    exact ⟨exponent r, long, representation r hrE⟩

  have tail_bound : (∏ r ∈ T, refinedCharge composite r) ≤ (roundedPureTail : ℚ) / scale := by
    calc
      (∏ r ∈ T, refinedCharge composite r) ≤
          ∏ r ∈ T, (((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
        apply Finset.prod_le_prod
        · intro r hr
          exact refinedCharge_nonneg composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
        · intro r hr
          exact refinedCharge_le_coarse composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
      _ ≤ (2 : ℚ) ^ 61 / ((2 : ℚ) ^ 61 - 4) :=
        FleetPureTerminalTail.pure_charge_tail T 61 (by decide) tail_powers
      _ ≤ (roundedPureTail : ℚ) / scale := pure_tail_rounding

  have disjoint : Disjoint F T := by
    apply Finset.disjoint_left.mpr
    intro r hf ht
    have short := (Finset.mem_filter.mp hf).2
    have long := (Finset.mem_filter.mp ht).2
    omega
  have cover : F ∪ T = E := by
    ext r
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hf | ht
      · exact (Finset.mem_filter.mp hf).1
      · exact (Finset.mem_filter.mp ht).1
    · intro hr
      by_cases short : exponent r < 61
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, short⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, Nat.le_of_not_gt short⟩)
  have tail_nonnegative : 0 ≤ ∏ r ∈ T, refinedCharge composite r := by
    apply Finset.prod_nonneg
    intro r hr
    exact refinedCharge_nonneg composite r (by have := large r (Finset.mem_filter.mp hr).1; omega)
  have positive : 0 < scale := by norm_num [scale]
  calc
    (∏ r ∈ E, refinedCharge composite r) =
        (∏ r ∈ F, refinedCharge composite r) * (∏ r ∈ T, refinedCharge composite r) := by
      rw [← cover, Finset.prod_union disjoint]
    _ ≤ ((roundedPureFinite composite N : ℚ) / scale) * ((roundedPureTail : ℚ) / scale) :=
      mul_le_mul finite_bound tail_bound tail_nonnegative (by positivity)
    _ ≤ (roundedPure composite N : ℚ) / scale :=
      FleetRoundedProduct.rounding_step scale (fun n => ceilDiv n scale) positive
        (fun n => ceilDiv_cover n scale positive) (roundedPureFinite composite N) roundedPureTail


end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

theorem Witness.refined_forest {s : State} (w : Witness s) (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) :
    (∏ r ∈ w.support, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ terminalSet w.support, refinedCharge composite r := by
  apply FleetRefinedForest.refined_leaf_product w.support (terminalSet w.support)
    (terminalSet_subset w.support)
    (fun r hr => by have := (w.primes_three r hr).2; omega)
    (terminalSet_child w.support) w.unique_parent (parentFloor composite)
  · intro r hr
    apply parentFloor_growth
    have := (w.primes_three r hr).2
    omega
  · intro r hr i hi edge
    exact parentFloor_first composite sound r i (w.primes_three r hr).1
      (w.primes_three i hi).1 (w.primes_three r hr).2 (w.primes_three i hi).2 edge

theorem Witness.need_lt_refined_terminals {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime) :
    s.need < ∏ r ∈ w.terminals, refinedCharge composite r := by
  have zlarge : 1 < w.reserved := by
    have := huge_large
    have := w.reserved_large
    omega
  have zcap : refinedCharge composite w.reserved ≤ seedCap :=
    (refinedCharge_le_coarse composite w.reserved zlarge).trans
      (FleetReservedTerminalBudget.charge_antitone
        (by have := huge_large; omega) w.reserved_large)
  have erased := FleetRefinedForest.weighted_erase_cap (terminalSet w.support)
    w.reserved (refinedCharge composite) seedCap
    (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (terminalSet_subset w.support hr)).2
      omega)) seedCap_one_le zcap
  have bounded := (w.refined_forest composite sound).trans erased
  have lower := w.euler_lower.trans_le bounded
  rw [← s.need_seedCap, mul_comm s.need seedCap] at lower
  by_contra! bad
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad seedCap_positive.le)) lower

end FleetCertificate

end

section

namespace FleetCertificate

def linearMinimum : List ℕ → ℕ
  | [] => 1
  | q :: qs => qs.foldl min q

def linearLower (N m q : ℕ) : ℕ := max N (2 * q * m - 1)

def linearIncrement (composite : ℕ → Bool) (N m q : ℕ) : ℕ :=
  max (roundedCharge composite (dyadicFloor composite q N) - scale)
    (ceilDiv scale (linearLower N m q - 1))

def linearChecks (composite : ℕ → Bool) (s : State) (m : ℕ) (W : ℕ → ℕ) : Bool :=
  s.tokens.all (fun q => decide (m ≤ q) &&
    chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) &&
    decide (scale ≤ W q * (linearLower s.lower m q - 1)))

theorem linearChecks_sound (composite : ℕ → Bool) (s : State) (m : ℕ) (W : ℕ → ℕ)
    (checks : linearChecks composite s m W = true) (q : ℕ) (hq : q ∈ s.tokens) :
    m ≤ q ∧ chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) = true ∧
      scale ≤ W q * (linearLower s.lower m q - 1) := by
  have entry := all_true_of_mem _ _ checks hq
  have row : decide (m ≤ q) = true ∧
      chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) = true ∧
      decide (scale ≤ W q * (linearLower s.lower m q - 1)) = true := by
    simpa only [Bool.and_eq_true, and_assoc] using entry
  exact ⟨of_decide_eq_true row.1, row.2.1, of_decide_eq_true row.2.2⟩


def linearRounded (ps : List ℕ) (W : ℕ → ℕ) : ℕ :=
  ps.foldl (fun B q => ceilDiv (B * (scale + W q)) scale) scale


end FleetCertificate

end

section

open scoped BigOperators Classical

namespace FleetCertificate

def linearWeight (W : ℕ → ℕ) (q : ℕ) : ℚ :=
  ((scale + W q : ℕ) : ℚ) / scale

theorem linearWeight_eq (W : ℕ → ℕ) (q : ℕ) :
    linearWeight W q = 1 + (W q : ℚ) / scale := by
  have nz : (scale : ℚ) ≠ 0 := by exact_mod_cast scale_positive.ne'
  simp only [linearWeight, Nat.cast_add, add_div, div_self nz]

theorem linearWeight_one_le (W : ℕ → ℕ) (q : ℕ) : 1 ≤ linearWeight W q := by
  rw [linearWeight_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem linearRounded_bound (ps : List ℕ) (W : ℕ → ℕ) :
    (ps.map (linearWeight W)).prod ≤ (linearRounded ps W : ℚ) / scale :=
  FleetRoundedProduct.rounded_product_bound scale (fun n => ceilDiv n scale)
    (fun q => scale + W q) scale_positive (fun n => ceilDiv_cover n scale scale_positive) ps

theorem linear_reciprocal_bound (W r L : ℕ) (rlarge : 1 < r) (Le : L ≤ r)
    (cert : scale ≤ W * (L - 1)) :
    (1 : ℚ) / ((r : ℚ) - 1) ≤ (W : ℚ) / scale := by
  have rgt : (1 : ℚ) < r := by exact_mod_cast rlarge
  have den : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr rgt
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have mono : L - 1 ≤ r - 1 := Nat.sub_le_sub_right Le 1
  have bound := cert.trans (Nat.mul_le_mul_left W mono)
  have casted : (scale : ℚ) ≤ (W : ℚ) * ((r - 1 : ℕ) : ℚ) := by exact_mod_cast bound
  rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at casted
  exact (div_le_div_iff₀ den hs).mpr (by simpa only [one_mul] using casted)

private theorem add_two_increments (h a b z : ℚ) (ha : h ≤ a) (hb : h ≤ b)
    (hz : 0 ≤ z) : 1 + (h + h) ≤ 1 + (a + (b + z)) := by
  linarith only [ha, hb, hz]

theorem linear_two_factors_pay (W : ℕ → ℕ) (q t : ℕ) (rest : List ℕ) (r : ℕ)
    (rlarge : 1 < r)
    (hq : (1 : ℚ) / ((r : ℚ) - 1) ≤ (W q : ℚ) / scale)
    (ht : (1 : ℚ) / ((r : ℚ) - 1) ≤ (W t : ℚ) / scale) :
    ((r : ℚ) + 1) / ((r : ℚ) - 1) ≤
      ((q :: t :: rest).map (linearWeight W)).prod := by
  let x := fun p : ℕ => (W p : ℚ) / scale
  have hx : ∀ p, 0 ≤ x p := fun _ => by dsimp [x]; positivity
  have rgt : (1 : ℚ) < r := by exact_mod_cast rlarge
  have den : (r : ℚ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr rgt)
  have form : ((r : ℚ) + 1) / ((r : ℚ) - 1) =
      1 + (1 / ((r : ℚ) - 1) + 1 / ((r : ℚ) - 1)) := by
    field_simp [den]; ring
  have extra := FleetSeparableTokenBound.list_sum_nonneg x hx rest
  have add : 1 + (1 / ((r : ℚ) - 1) + 1 / ((r : ℚ) - 1)) ≤
      1 + (((q :: t :: rest).map x).sum) := by
    simp only [List.map_cons, List.sum_cons]
    exact add_two_increments (1 / ((r : ℚ) - 1)) (x q) (x t)
      (rest.map x).sum hq ht extra
  have weigh : (fun p => 1 + x p) = linearWeight W :=
    funext (fun p => (linearWeight_eq W p).symm)
  rw [form]
  exact add.trans (by
    have paid := FleetSeparableTokenBound.one_add_sum_le_prod x hx (q :: t :: rest)
    rw [weigh] at paid
    exact paid)

theorem linear_cost_covered (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State)
    (psprime : ∀ q ∈ s.tokens, q.Prime) (m : ℕ) (W : ℕ → ℕ)
    (checks : linearChecks composite s m W = true)
    (r : ℕ) (rp : r.Prime) (rlarge : 3 < r) (lower : s.lower ≤ r)
    (big : 1 < FleetOddTerminalCost.oddCost r)
    (budget : FleetOddTerminalCost.oddCost r ∣ s.budget) :
    refinedCharge composite r ≤ FleetSeparableTokenBound.primeWeight (linearWeight W)
      (FleetOddTerminalCost.oddCost r) := by
  let d := FleetOddTerminalCost.oddCost r
  have dpos : 0 < d := FleetOddTerminalCost.oddCost_pos r
  have dprod : d.primeFactorsList.prod = d := Nat.prod_primeFactorsList dpos.ne'
  have tokenpos := FleetSeparableTokenBound.prime_tokens_prod_pos s.tokens psprime
  have sub := Nat.primeFactorsList_sublist_of_dvd budget tokenpos.ne'
  have perm := Nat.primeFactorsList_unique (n := s.budget) (l := s.tokens) rfl psprime
  have member : ∀ q ∈ d.primeFactorsList, q ∈ s.tokens := by
    intro q hq
    exact perm.mem_iff.mpr (sub.subset hq)
  have twice : 2 * d ≤ r + 1 := by
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) (oddCost_exponent_pos r rp rlarge)
    have prod := Nat.mul_le_mul_right d power
    calc
      2 * d ≤ 2 ^ (r+1).factorization 2 * d := by simpa only [pow_one] using prod
      _ = r+1 := (oddCost_succ r).symm
  change refinedCharge composite r ≤ (d.primeFactorsList.map (linearWeight W)).prod
  cases factors : d.primeFactorsList with
  | nil =>
    have impossible : 1 = d := by simpa only [factors, List.prod_nil] using dprod
    exact False.elim (by change 1 < d at big; omega)
  | cons q qs =>
    have hq : q ∈ s.tokens := member q (by rw [factors]; exact List.mem_cons_self)
    have rowq := linearChecks_sound composite s m W checks q hq
    cases qs with
    | nil =>
      have eq : q = d := by simpa only [factors, List.prod_cons, List.prod_nil, mul_one] using dprod
      have priced := refinedCharge_le_dyadic_price composite sound r s.lower q (scale + W q)
        rp rlarge lower eq rowq.2.1
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        linearWeight] using priced
    | cons t rest =>
      have ht : t ∈ s.tokens := member t (by rw [factors]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have rowt := linearChecks_sound composite s m W checks t ht
      have restprime : ∀ a ∈ rest, a.Prime := by
        intro a ha
        apply psprime a
        exact member a (by rw [factors]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
      have restpos := FleetSeparableTokenBound.prime_tokens_prod_pos rest restprime
      have eq : q * (t * rest.prod) = d := by
        simpa only [factors, List.prod_cons] using dprod
      have qt : q * t ≤ d := by
        calc
          q * t = (q * t) * 1 := (mul_one _).symm
          _ ≤ (q * t) * rest.prod := Nat.mul_le_mul_left _ restpos
          _ = d := by simpa only [mul_assoc] using eq
      have qm : q * m ≤ d := (Nat.mul_le_mul_left q rowt.1).trans qt
      have tm : t * m ≤ d := (Nat.mul_le_mul_left t rowq.1).trans (by simpa only [mul_comm t q] using qt)
      have threshold (u : ℕ) (hu : u * m ≤ d) : linearLower s.lower m u ≤ r := by
        have dbl := (Nat.mul_le_mul_left 2 hu).trans twice
        have h : 2 * u * m - 1 ≤ r := by rw [mul_assoc]; omega
        exact max_le lower h
      have hqpay := linear_reciprocal_bound (W q) r (linearLower s.lower m q)
        (by omega) (threshold q qm) rowq.2.2
      have htpay := linear_reciprocal_bound (W t) r (linearLower s.lower m t)
        (by omega) (threshold t tm) rowt.2.2
      exact (refinedCharge_le_coarse composite r (by omega)).trans
        (linear_two_factors_pay W q t rest r (by omega) hqpay htpay)

theorem Witness.nonpure_linear_bound {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (m : ℕ) (W : ℕ → ℕ) (checks : linearChecks composite s m W = true) :
    (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤ (linearRounded s.tokens W : ℚ) / scale := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  have large : ∀ r ∈ Q, 1 < FleetOddTerminalCost.oddCost r :=
    fun r hr => FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2
  have covered : ∀ r ∈ Q, refinedCharge composite r ≤
      FleetSeparableTokenBound.primeWeight (linearWeight W) (FleetOddTerminalCost.oddCost r) := by
    intro r hr
    have h := w.terminals_subset (sub hr)
    exact linear_cost_covered composite sound s w.token_primes m W checks r
      (w.primes_three r h).1 (w.primes_three r h).2 (w.support_primes r h).2 (large r hr)
      ((Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost hr).trans budget)
  have paid := FleetSeparableTokenBound.prod_le_token_product s.tokens w.token_primes
    (linearWeight W) (linearWeight_one_le W) Q FleetOddTerminalCost.oddCost
    (refinedCharge composite) large (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (w.terminals_subset (sub hr))).2
      omega)) covered budget
  exact paid.trans (linearRounded_bound s.tokens W)

theorem Witness.false_of_nonpure_cap {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (nonpure : ℕ)
    (covered : (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤ (nonpure : ℚ) / scale)
    (small : smallPureCheck composite = true)
    (prices : purePriceChecks composite s.lower = true)
    (numeric : ceilDiv (nonpure * roundedPure composite s.lower) scale * s.needDen <
      scale * s.needNum) : False := by
  let P := w.terminals.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let Q := w.terminals \ P
  let pure := roundedPure composite s.lower
  let combined := ceilDiv (nonpure * pure) scale
  have sub : P ⊆ w.terminals := Finset.filter_subset _ _
  have Qeq : Q = w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [Q, P, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have qcap : (∏ r ∈ Q, refinedCharge composite r) ≤ (nonpure : ℚ) / scale := by
    rw [Qeq]
    exact covered
  have pcap : (∏ r ∈ P, refinedCharge composite r) ≤ (pure : ℚ) / scale :=
    pure_refined_product_bound composite sound P s.lower
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).1)
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).2)
      (fun r hr => (w.support_primes r (w.terminals_subset (sub hr))).2)
      (fun _ hr => (Finset.mem_filter.mp hr).2) small prices
  have bounded : (∏ r ∈ w.terminals, refinedCharge composite r) ≤
      (combined : ℚ) / scale := by
    calc
      (∏ r ∈ w.terminals, refinedCharge composite r) =
          (∏ r ∈ Q, refinedCharge composite r) * (∏ r ∈ P, refinedCharge composite r) :=
        (Finset.prod_sdiff sub).symm
      _ ≤ ((nonpure : ℚ) / scale) * ((pure : ℚ) / scale) := by
        apply mul_le_mul qcap pcap
        · exact Finset.prod_nonneg (fun r hr => refinedCharge_nonneg composite r (by
            have := (w.primes_three r (w.terminals_subset (sub hr))).2
            omega))
        · positivity
      _ ≤ (combined : ℚ) / scale :=
        FleetRoundedProduct.rounding_step scale (fun n => ceilDiv n scale) scale_positive
          (fun n => ceilDiv_cover n scale scale_positive) nonpure pure
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have hd : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
  have crossed : (combined : ℚ) * s.needDen < (scale : ℚ) * s.needNum := by
    exact_mod_cast numeric
  have final : (combined : ℚ) / scale < s.need := by
    change (combined : ℚ) / scale < (s.needNum : ℚ) / s.needDen
    exact (div_lt_div_iff₀ hs hd).mpr (by simpa only [mul_comm] using crossed)
  exact (not_lt_of_ge bounded) ((w.need_lt_refined_terminals composite sound).trans' final)


end FleetCertificate

end

section

namespace FleetCertificate

def checkPlan {α : Type*} (firstLeaf secondLeaf : α → Bool)
    (children : α → Option (List α)) : List ℕ → List α → Bool
  | [], pending => pending.isEmpty
  | _ :: _, [] => false
  | 0 :: code, s :: pending =>
      if firstLeaf s then checkPlan firstLeaf secondLeaf children code pending else false
  | 1 :: code, s :: pending =>
      if secondLeaf s then checkPlan firstLeaf secondLeaf children code pending else false
  | (k + 2) :: code, s :: pending =>
      match children s with
      | none => false
      | some cs => if cs.length = k then
          checkPlan firstLeaf secondLeaf children code (cs ++ pending) else false

/-- A successful finite plan excludes every semantic counterexample on its
    initial stack. In particular, a plan cannot silently drop a child, and an
    empty child list is accepted only through successful child computation. -/
theorem checkPlan_sound {α : Type*} (Bad : α → Prop) (firstLeaf secondLeaf : α → Bool)
    (children : α → Option (List α))
    (first_sound : ∀ s, firstLeaf s = true → ¬ Bad s)
    (second_sound : ∀ s, secondLeaf s = true → ¬ Bad s)
    (step_sound : ∀ s cs, children s = some cs → Bad s → ∃ t ∈ cs, Bad t) :
    ∀ code pending, checkPlan firstLeaf secondLeaf children code pending = true →
      ∀ s ∈ pending, ¬ Bad s := by
  intro code
  induction code with
  | nil =>
    intro pending accepted
    cases pending with
    | nil => simp
    | cons s pending => simp [checkPlan] at accepted
  | cons op code ih =>
    intro pending accepted
    cases pending with
    | nil => simp
    | cons s pending =>
      cases op with
      | zero =>
        by_cases hit : firstLeaf s = true
        · have rest : checkPlan firstLeaf secondLeaf children code pending = true := by
            simpa [checkPlan, hit] using accepted
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact first_sound _ hit
          · exact ih pending rest t ht
        · simp [checkPlan, hit] at accepted
      | succ op =>
        cases op with
        | zero =>
          by_cases hit : secondLeaf s = true
          · have rest : checkPlan firstLeaf secondLeaf children code pending = true := by
              simpa [checkPlan, hit] using accepted
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact second_sound _ hit
            · exact ih pending rest t ht
          · simp [checkPlan, hit] at accepted
        | succ k =>
          cases child : children s with
          | none => simp [checkPlan, child] at accepted
          | some cs =>
            by_cases arity : cs.length = k
            · have rest : checkPlan firstLeaf secondLeaf children code (cs ++ pending) = true := by
                simpa [checkPlan, child, arity] using accepted
              have closed := ih (cs ++ pending) rest
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · intro bad
                obtain ⟨u, hu, next⟩ := step_sound _ cs child bad
                exact closed u (List.mem_append.mpr (Or.inl hu)) next
              · exact closed t (List.mem_append.mpr (Or.inr ht))
            · simp [checkPlan, child, arity] at accepted


end FleetCertificate

end

section

namespace FleetCertificate

def leafOKLinearDirect (composite : ℕ → Bool) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let nonpure := linearRounded s.tokens (linearIncrement composite s.lower m)
  let combined := ceilDiv (nonpure * roundedPure composite s.lower) scale
  decide (combined * s.needDen < scale * s.needNum)

end FleetCertificate

end

section

namespace FleetCertificate

theorem linear_all_intro {α : Type*} (p : α → Bool) (xs : List α)
    (h : ∀ a ∈ xs, p a = true) : xs.all p = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.all_cons, head, tail]; rfl

theorem fold_min_le_head (xs : List ℕ) (b : ℕ) : xs.foldl min b ≤ b := by
  induction xs generalizing b with
  | nil => exact le_rfl
  | cons a xs ih => exact (ih (min b a)).trans (min_le_left _ _)

theorem fold_min_le_member (xs : List ℕ) (b a : ℕ) (ha : a ∈ xs) :
    xs.foldl min b ≤ a := by
  induction xs generalizing b with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | tail
    · exact (fold_min_le_head xs _).trans (min_le_right _ _)
    · exact ih (min b x) tail

theorem linearMinimum_le (ps : List ℕ) (q : ℕ) (hq : q ∈ ps) : linearMinimum ps ≤ q := by
  cases ps with
  | nil => simp at hq
  | cons p ps =>
    rcases List.mem_cons.mp hq with rfl | tail
    · exact fold_min_le_head ps _
    · exact fold_min_le_member ps p q tail

theorem roundedCharge_checked_of_le (composite : ℕ → Bool) (r C : ℕ)
    (large : 1 < r) (cover : roundedCharge composite r ≤ C) :
    chargeCheck composite r C = true := by
  have g := parentFloor_one_lt composite r large
  have den : 0 < chargeDen composite r :=
    Nat.mul_pos (Nat.zero_lt_one.trans large) (Nat.sub_pos_of_lt g)
  have hi := ceilDiv_cover (scale * chargeNum composite r) (chargeDen composite r) den
  apply decide_eq_true
  exact ⟨large, den, hi.trans (Nat.mul_le_mul_right _ cover)⟩

theorem dyadicFloor_one_lt_of_token (composite : ℕ → Bool) (q N : ℕ) (prime : q.Prime) :
    1 < dyadicFloor composite q N := by
  have exponent : 1 ≤ dyadicIndex composite q N := scan_ge _ 100 1
  have power : 2 ≤ 2 ^ dyadicIndex composite q N := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) exponent
  have product : 4 ≤ q * 2 ^ dyadicIndex composite q N :=
    Nat.mul_le_mul prime.two_le power
  change 1 < q * 2 ^ dyadicIndex composite q N - 1
  omega

theorem linearChecks_by_construction (composite : ℕ → Bool) (s : State)
    (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower) :
    linearChecks composite s (linearMinimum s.tokens)
      (linearIncrement composite s.lower (linearMinimum s.tokens)) = true := by
  let m := linearMinimum s.tokens
  let W := linearIncrement composite s.lower m
  apply linear_all_intro
  intro q hq
  have minimum := linearMinimum_le s.tokens q hq
  let first := dyadicFloor composite q s.lower
  let L := linearLower s.lower m q
  have base : s.lower ≤ L := le_max_left _ _
  have den : 0 < L-1 := by omega
  have pad : roundedCharge composite first - scale ≤ W q := le_max_left _ _
  have price : roundedCharge composite first ≤ scale + W q := by omega
  have first_check := roundedCharge_checked_of_le composite first (scale + W q)
    (dyadicFloor_one_lt_of_token composite q s.lower (primes q hq)) price
  have half : ceilDiv scale (L-1) ≤ W q := le_max_right _ _
  have cover := (ceilDiv_cover scale (L-1) den).trans (Nat.mul_le_mul_right (L-1) half)
  have h : (decide (m ≤ q) && chargeCheck composite first (scale + W q) &&
      decide (scale ≤ W q * (L-1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true minimum, first_check⟩, decide_eq_true cover⟩
  exact h

theorem purePriceChecks_by_construction (composite : ℕ → Bool) (N : ℕ) :
    purePriceChecks composite N = true := by
  apply linear_all_intro
  intro a ha
  by_cases included : N ≤ 2 ^ a - 1
  · simp only [if_pos included]
    exact roundedCharge_checked_of_le composite _ _
      (mersenne_one_lt a (smallPureExponent_two_le a ha)) le_rfl
  · simp only [if_neg included]

theorem leafOKLinearDirect_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (s : State)
    (accepted : leafOKLinearDirect composite s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  let m := linearMinimum s.tokens
  let W := linearIncrement composite s.lower m
  let nonpure := linearRounded s.tokens W
  exact w.false_of_nonpure_cap composite sound nonpure
    (w.nonpure_linear_bound composite sound m W
      (linearChecks_by_construction composite s w.token_primes w.lower_large))
    small (purePriceChecks_by_construction composite s.lower) (of_decide_eq_true accepted)

end FleetCertificate

end

section

namespace FleetCertificate

def collectValidChildren {α β : Type*} (active valid : α → Bool) (child : α → β) :
    List α → Option (List β)
  | [] => some []
  | x :: xs =>
      if active x then
        if valid x then (collectValidChildren active valid child xs).map
          (fun rest => child x :: rest)
        else none
      else collectValidChildren active valid child xs

theorem collectValidChildren_eq {α β : Type*} (active valid : α → Bool)
    (child : α → β) (xs : List α) :
    collectValidChildren active valid child xs =
      if xs.all (fun x => if active x then valid x else true) then
        some ((xs.filter active).map child) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases ha : active x <;> cases hv : valid x <;>
      cases ht : xs.all (fun y => if active y then valid y else true) <;>
      simp [collectValidChildren, List.all_cons, ha, hv, ih]

def childrenFused (composite : ℕ → Bool) (s : State) : Option (List State) :=
  if stepGate s then
    collectValidChildren (choiceActive composite s) (choiceValid s)
      (fun c => c.child s) (rawChoices s)
  else none

theorem childrenFused_eq (composite : ℕ → Bool) (s : State) :
    childrenFused composite s = children composite s := by
  cases gate : stepGate s <;>
    simp [childrenFused, children, branchChecks, childList, gate, collectValidChildren_eq]

end FleetCertificate

end

section

namespace FleetCertificate

def forceChildNat {α : Type*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceChildNat_eq {α : Type*} (n : ℕ) (k : ℕ → α) :
    forceChildNat n k = k n := by
  cases n <;> rfl

def forceChildTokens {α : Type*} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | q :: qs, k => forceChildNat q (fun q' =>
      forceChildTokens qs (fun qs' => k (q' :: qs')))

theorem forceChildTokens_eq {α : Type*} (ps : List ℕ) (k : List ℕ → α) :
    forceChildTokens ps k = k ps := by
  induction ps generalizing k with
  | nil => rfl
  | cons q qs ih =>
    simp only [forceChildTokens, forceChildNat_eq, ih]

def forceChildState {α : Type*} (s : State) (k : State → α) : α :=
  forceChildTokens s.tokens (fun ps => forceChildNat s.exponent (fun v =>
    forceChildNat s.lower (fun N => k ⟨ps, v, N⟩)))

theorem forceChildState_eq {α : Type*} (s : State) (k : State → α) :
    forceChildState s k = k s := by
  cases s with
  | mk ps v N => simp only [forceChildState, forceChildTokens_eq, forceChildNat_eq]

def forceChildStates {α : Type*} : List State → (List State → α) → α
  | [], k => k []
  | s :: ss, k => forceChildState s (fun s' =>
      forceChildStates ss (fun ss' => k (s' :: ss')))

theorem forceChildStates_eq {α : Type*} (ss : List State) (k : List State → α) :
    forceChildStates ss k = k ss := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih => simp only [forceChildStates, forceChildState_eq, ih]

def eagerChildrenWith (next : State → Option (List State)) (s : State) :
    Option (List State) :=
  match next s with
  | none => none
  | some cs => forceChildStates cs (fun cs' => some cs')

theorem eagerChildrenWith_eq (next : State → Option (List State)) (s : State) :
    eagerChildrenWith next s = next s := by
  cases h : next s with
  | none => simp only [eagerChildrenWith, h]
  | some cs => simp only [eagerChildrenWith, h, forceChildStates_eq]



end FleetCertificate

end

section

namespace FleetCertificate

private theorem bounded_any_eq_mem (a : ℕ) (xs : List ℕ) :
    xs.any (fun b => a == b) = true ↔ a ∈ xs := by
  constructor
  · intro h
    obtain ⟨b, hb, eq⟩ := List.any_eq_true.mp h
    rw [LawfulBEq.eq_of_beq eq]
    exact hb
  · intro h
    exact List.any_eq_true.mpr ⟨a, h, by simp⟩

private theorem bounded_seen_eq (keep : ℕ → Bool) (a : ℕ)
    (hit : keep a = true) (xs : List ℕ) :
    (xs.filter keep).any (fun b => a == b) = xs.any (fun b => a == b) := by
  cases left : (xs.filter keep).any (fun b => a == b) with
  | true =>
    have member := (List.mem_filter.mp ((bounded_any_eq_mem _ _).mp left)).1
    exact ((bounded_any_eq_mem _ _).mpr member).symm
  | false =>
    cases right : xs.any (fun b => a == b) with
    | false => rfl
    | true =>
      have member := (bounded_any_eq_mem _ _).mp right
      have yes := (bounded_any_eq_mem a (xs.filter keep)).mpr
        (List.mem_filter.mpr ⟨member, hit⟩)
      rw [left] at yes
      contradiction

theorem bounded_eraseDups_filter (keep : ℕ → Bool) (xs : List ℕ) :
    (xs.filter keep).eraseDups = xs.eraseDups.filter keep := by
  have inv (as acc : List ℕ) :
      List.eraseDupsBy.loop (fun a b : ℕ => a == b) (as.filter keep) (acc.filter keep) =
      (List.eraseDupsBy.loop (fun a b : ℕ => a == b) as acc).filter keep := by
    induction as generalizing acc with
    | nil => simp only [List.filter_nil, List.eraseDupsBy.loop, List.filter_reverse]
    | cons a as ih =>
      cases hk : keep a with
      | true =>
        have same := bounded_seen_eq keep a hk acc
        cases seen : acc.any (fun b => a == b) with
        | true =>
          simpa only [List.filter_cons_of_pos hk, List.eraseDupsBy.loop, same, seen]
            using ih acc
        | false =>
          simpa only [List.filter_cons_of_pos hk, List.eraseDupsBy.loop, same, seen]
            using ih (a :: acc)
      | false =>
        have miss : ¬ keep a = true := by
          intro h
          rw [hk] at h
          contradiction
        cases seen : acc.any (fun b => a == b) with
        | true =>
          simpa only [List.filter_cons_of_neg miss, List.eraseDupsBy.loop, seen]
            using ih acc
        | false =>
          simpa only [List.filter_cons_of_neg miss, List.eraseDupsBy.loop, seen]
            using ih (a :: acc)
  exact inv xs []

private theorem bounded_flatMap_filter {α β : Type*} (keep : α → Bool)
    (f : α → List β) (vanish : ∀ a, keep a = false → f a = []) (xs : List α) :
    (xs.filter keep).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : keep a with
    | true => simp only [List.filter_cons_of_pos h, List.flatMap_cons, ih]
    | false =>
      have miss : ¬ keep a = true := by
        intro e
        rw [h] at e
        contradiction
      simp only [List.filter_cons_of_neg miss, List.flatMap_cons, vanish a h, List.nil_append, ih]

def boundedDivisorFit (U d : ℕ) : Bool := decide (d * 2 - 1 ≤ U)

theorem choiceRange_fails_first (d N U : ℕ) (miss : boundedDivisorFit U d = false) :
    choiceRange d N U exponentLimit 1 = [] := by
  have outside : ¬ d * 2 - 1 ≤ U := by
    intro inside
    have yes : boundedDivisorFit U d = true := decide_eq_true inside
    rw [miss] at yes
    contradiction
  change choiceRange d N U (59+1) 1 = []
  rw [choiceRange, if_neg (by simpa only [pow_one] using outside)]

def rawChoicesBounded (s : State) : List Choice :=
  let U := cutoff s
  (((divisorList s.tokens).filter (boundedDivisorFit U)).eraseDups).flatMap
    (fun d => choiceRange d s.lower U exponentLimit 1)

theorem rawChoicesBounded_eq (s : State) : rawChoicesBounded s = rawChoices s := by
  let U := cutoff s
  let ds := divisorList s.tokens
  let keep := boundedDivisorFit U
  let generate := fun d => choiceRange d s.lower U exponentLimit 1
  change ((ds.filter keep).eraseDups).flatMap generate = ds.eraseDups.flatMap generate
  exact (congrArg (fun zs : List ℕ => zs.flatMap generate)
    (bounded_eraseDups_filter keep ds)).trans
      (bounded_flatMap_filter keep generate
        (fun d missed => choiceRange_fails_first d s.lower U missed) ds.eraseDups)



end FleetCertificate

end

section

namespace FleetCertificate

/-- Reuse the same cutoff recursively. A positive token contributes only suffix
    values d≤L/p; in particular, no new product p*d greater than L is formed.
    Keep the exclude branch before the include branch exactly as divisorList. -/
def truncatedDivisors (L : ℕ) : List ℕ → List ℕ
  | [] => if 1 ≤ L then [1] else []
  | p :: ps => forceChildTokens (truncatedDivisors L ps) (fun kept =>
      if p = 0 then kept ++ List.replicate (2 ^ ps.length) 0
      else if L < p ∧ 0 ∉ ps then kept
      else kept ++ ((kept.filter (fun d => decide (d ≤ L / p))).map (fun d => p * d)))

private theorem truncated_divisor_count (ps : List ℕ) : (divisorList ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [divisorList, List.length_append, List.length_map, List.length_cons,
      ih, pow_succ, Nat.mul_two]

private theorem truncated_positive {ps : List ℕ} (nz : 0 ∉ ps) {d : ℕ}
    (member : d ∈ divisorList ps) : 0 < d := by
  induction ps generalizing d with
  | nil =>
    have e : d = 1 := by simpa [divisorList] using member
    omega
  | cons p ps ih =>
    have pp : 0 < p := Nat.pos_of_ne_zero (fun h => nz (by simp [h]))
    have tail : 0 ∉ ps := fun h => nz (List.mem_cons_of_mem p h)
    rcases List.mem_append.mp member with left | right
    · exact ih tail left
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp right
      exact Nat.mul_pos pp (ih tail hq)

private theorem truncated_tighter (xs : List ℕ) (L k : ℕ) (h : k ≤ L) :
    (xs.filter (fun d => decide (d ≤ L))).filter (fun d => decide (d ≤ k)) =
      xs.filter (fun d => decide (d ≤ k)) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    by_cases small : d ≤ k
    · have big := small.trans h
      simp [small, big, ih]
    · by_cases big : d ≤ L <;> simp [small, big, ih]

private theorem truncated_map_positive (xs : List ℕ) (L p : ℕ) (pp : 0 < p) :
    (xs.map (fun d => p * d)).filter (fun d => decide (d ≤ L)) =
      (xs.filter (fun d => decide (d ≤ L / p))).map (fun d => p * d) := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have eq : d ≤ L / p ↔ p * d ≤ L := by
      simpa only [Nat.mul_comm] using (show d ≤ L / p ↔ d * p ≤ L from Nat.le_div_iff_mul_le pp)
    by_cases good : d ≤ L / p
    · have fit := eq.mp good
      simp [good, fit, ih]
    · have miss : ¬ p * d ≤ L := fun fit => good (eq.mpr fit)
      simp [good, miss, ih]

private theorem truncated_map_zero (xs : List ℕ) (L : ℕ) :
    (xs.map (fun d => 0 * d)).filter (fun d => decide (d ≤ L)) =
      List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons d ds ih => simp [List.replicate_succ]

private theorem truncated_filter_empty (xs : List ℕ) (k : ℕ)
    (outside : ∀ d ∈ xs, k < d) : xs.filter (fun d => decide (d ≤ k)) = [] := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have hd := outside d List.mem_cons_self
    have rest := ih (fun q hq => outside q (List.mem_cons_of_mem d hq))
    simp [Nat.not_le_of_gt hd, rest]

theorem truncatedDivisors_eq (L : ℕ) (ps : List ℕ) :
    truncatedDivisors L ps = (divisorList ps).filter (fun d => decide (d ≤ L)) := by
  induction ps with
  | nil => by_cases fit : 1 ≤ L <;> simp [truncatedDivisors, divisorList, fit]
  | cons p ps ih =>
    rw [truncatedDivisors, forceChildTokens_eq, ih, divisorList, List.filter_append]
    by_cases zero : p = 0
    · subst p
      simp only [truncated_map_zero, truncated_divisor_count, if_true]
    · have pp := Nat.pos_of_ne_zero zero
      rw [if_neg zero, truncated_map_positive _ _ _ pp]
      by_cases skip : L < p ∧ 0 ∉ ps
      · rw [if_pos skip]
        have div0 : L / p = 0 := Nat.div_eq_of_lt skip.1
        have empty := truncated_filter_empty (divisorList ps) (L / p) (by
          intro d hd
          rw [div0]
          exact truncated_positive skip.2 hd)
        simp only [empty, List.map_nil, List.append_nil]
      · rw [if_neg skip, truncated_tighter _ _ _ (Nat.div_le_self L p)]

theorem boundedDivisorFit_iff (U d : ℕ) :
    boundedDivisorFit U d = decide (d ≤ (U + 1) / 2) := by
  have eq : d * 2 - 1 ≤ U ↔ d ≤ (U + 1) / 2 := by omega
  simp only [boundedDivisorFit, eq]

def rawChoicesTruncated (s : State) : List Choice :=
  let U := cutoff s
  forceChildNat U (fun upper =>
    (truncatedDivisors ((upper + 1) / 2) s.tokens).eraseDups.flatMap
      (fun d => choiceRange d s.lower upper exponentLimit 1))

theorem rawChoicesTruncated_eq (s : State) : rawChoicesTruncated s = rawChoices s := by
  rw [← rawChoicesBounded_eq]
  have fit : boundedDivisorFit (cutoff s) = fun d => decide (d ≤ (cutoff s + 1) / 2) :=
    funext (boundedDivisorFit_iff (cutoff s))
  simp only [rawChoicesTruncated, forceChildNat_eq, truncatedDivisors_eq,
    rawChoicesBounded, fit]



end FleetCertificate

end

section

namespace FleetCertificate

/-- Zero denotes an impossible strict abundance comparison. Otherwise the
    returned positive threshold is the smallest admissible successor. -/
def abundanceFloor (T K : ℕ) : ℕ :=
  if T < K then T / (K - T) + 1 else 0

theorem abundanceFloor_iff (T K r : ℕ) :
    T * (r + 1) < K * r ↔ 0 < abundanceFloor T K ∧ abundanceFloor T K ≤ r := by
  by_cases hk : T < K
  · have gap : 0 < K - T := Nat.sub_pos_of_lt hk
    have sum : (K - T) * r + T * r = K * r := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk.le]
    have left : T * (r + 1) = T * r + T := by rw [Nat.mul_add, Nat.mul_one]
    have div : T / (K - T) < r ↔ T < (K - T) * r := by
      simpa only [Nat.mul_comm] using (show T / (K - T) < r ↔ T < r * (K - T) from Nat.div_lt_iff_lt_mul gap)
    rw [abundanceFloor, if_pos hk]
    constructor
    · intro valid
      have paid : T < (K - T) * r := by omega
      exact ⟨Nat.zero_lt_succ _, Nat.succ_le_of_lt (div.mpr paid)⟩
    · rintro ⟨_, lower⟩
      have paid := div.mp (Nat.lt_of_succ_le lower)
      omega
  · have smallK : K ≤ T := Nat.le_of_not_gt hk
    have kr := Nat.mul_le_mul_right r smallK
    have tr : T * r ≤ T * (r + 1) := Nat.mul_le_mul_left T (Nat.le_succ r)
    have miss : ¬ T * (r + 1) < K * r := not_lt_of_ge (kr.trans tr)
    rw [abundanceFloor, if_neg hk]
    constructor
    · intro h
      exact False.elim (miss h)
    · rintro ⟨h, _⟩
      exact False.elim ((Nat.lt_irrefl 0) h)

theorem choice_abundance_lower_iff (s : State) (c : Choice) :
    2 ^ (s.exponent + c.dyadicExponent) * c.oddPart < 9 * s.budget * c.value ↔
      0 < abundanceFloor (2 ^ s.exponent) (9 * s.budget) ∧
        abundanceFloor (2 ^ s.exponent) (9 * s.budget) ≤ c.value := by
  rw [← abundanceFloor_iff]
  by_cases zero : c.oddPart = 0
  · simp [Choice.value, zero]
  · have product : 0 < c.oddPart * 2 ^ c.dyadicExponent :=
      Nat.mul_pos (Nat.pos_of_ne_zero zero) (pow_pos (by decide) _)
    have form : c.value + 1 = c.oddPart * 2 ^ c.dyadicExponent :=
      Nat.sub_add_cancel product
    rw [form, pow_add]
    simp only [mul_comm, mul_left_comm]

def choiceActiveAt (composite : ℕ → Bool) (N U F : ℕ) (c : Choice) : Bool :=
  decide (0 < F ∧ F ≤ c.value ∧ N ≤ c.value ∧ c.value ≤ U) && !(composite c.value)

theorem choiceActiveAt_eq (composite : ℕ → Bool) (s : State) (c : Choice) :
    choiceActiveAt composite s.lower (cutoff s)
      (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) c = choiceActive composite s c := by
  cases hc : composite c.value <;>
    simp [choiceActiveAt, choiceActive, hc, choice_abundance_lower_iff, and_assoc,
      and_comm]



end FleetCertificate

end

section

namespace FleetCertificate

def childrenCombinedFast (bad : ℕ → Bool) (s : State) : Option (List State) :=
  forceChildNat (cutoff s) (fun U =>
    if decide (s.needDen < s.needNum ∧ U + 1 < 2 ^ exponentLimit ∧ U < huge ∧ 3 < s.lower) then
      forceChildNat (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) (fun F =>
        collectValidChildren (choiceActiveAt bad s.lower U F) (choiceValid s)
          (fun c => c.child s) ((truncatedDivisors ((U + 1) / 2) s.tokens).eraseDups.flatMap
            (fun d => choiceRange d s.lower U exponentLimit 1)))
    else none)

theorem childrenCombinedFast_eq (bad : ℕ → Bool) (s : State) :
    childrenCombinedFast bad s = children bad s := by
  have pred : choiceActiveAt bad s.lower (cutoff s)
      (abundanceFloor (2 ^ s.exponent) (9 * s.budget)) = choiceActive bad s :=
    funext (choiceActiveAt_eq bad s)
  have raw := rawChoicesTruncated_eq s
  simp only [rawChoicesTruncated, forceChildNat_eq] at raw
  rw [← childrenFused_eq]
  simp only [childrenCombinedFast, forceChildNat_eq, pred, raw, childrenFused, stepGate]; rfl

end FleetCertificate

end
section

open scoped BigOperators

namespace FleetFiniteExclusions

def forbiddenFactors : Finset ℕ :=
  {5, 7, 11, 13, 17, 19, 23, 29, 41, 43, 53, 59, 67, 71, 83, 139, 157, 199}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem forbiddenFactors_spec :
    ∀ q ∈ forbiddenFactors,
      Nat.Prime q ∧ q ≤ 199 ∧ q ≠ 127 ∧ ¬ q ∣ 2 ∧ ¬ q ∣ 1062153 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem bounded_candidate_table :
    ∀ r : Fin 414, Nat.Prime r.val → 199 ≤ r.val →
      r.val = 281 ∨ r.val = 383 ∨ ∃ q ∈ forbiddenFactors, q ∣ r.val + 1 := by
  decide +kernel

theorem prime_dvd_product_iff (q : ℕ) (hq : Nat.Prime q) (R : Finset ℕ) :
    q ∣ ∏ r ∈ R, r ↔ ∃ r ∈ R, q ∣ r := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | @insert a R ha ih =>
    rw [Finset.prod_insert ha, hq.dvd_mul, ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨r, Or.inr hr, h⟩
    · rintro ⟨r, hr, h⟩
      rcases hr with rfl | hr
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, h⟩

theorem prime_dvd_product_mem (q : ℕ) (hq : Nat.Prime q) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r) (hdiv : q ∣ ∏ r ∈ R, r) : q ∈ R := by
  obtain ⟨r, hr, hqr⟩ := (prime_dvd_product_iff q hq R).mp hdiv
  have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hR r hr)).mp hqr
  simpa [hqeq] using hr

theorem prime_factor_succ_mem (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    {r q : ℕ} (hr : r ∈ R) (hq : Nat.Prime q)
    (hq2 : ¬ q ∣ 2) (hqC : ¬ q ∣ 1062153) (hqr : q ∣ r + 1) : q ∈ R := by
  have hdprod : q ∣ ∏ s ∈ R, (s + 1) :=
    hqr.trans (Finset.dvd_prod_of_mem (fun s : ℕ => s + 1) hr)
  have hdleft : q ∣ (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) :=
    dvd_mul_of_dvd_right hdprod _
  rw [heq] at hdleft
  rcases hq.dvd_mul.mp hdleft with hdc | hdR
  · rcases hq.dvd_mul.mp hdc with hd2 | hdC
    · exact (hq2 (hq.dvd_of_dvd_pow hd2)).elim
    · exact (hqC hdC).elim
  · exact prime_dvd_product_mem q hq R hR hdR

theorem no_199 (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (hlow : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) : 199 ∉ R := by
  intro h199
  have h5 : 5 ∈ R := prime_factor_succ_mem p R hR heq h199
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := hlow 5 h5 (by norm_num)
  omega

theorem small_member_candidates (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (hlow : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    {r : ℕ} (hr : r ∈ R) (hr127 : r ≠ 127) (hr414 : r < 414) :
    r = 281 ∨ r = 383 := by
  have ht := bounded_candidate_table ⟨r, hr414⟩ (hR r hr) (hlow r hr hr127)
  rcases ht with h281 | h383 | ⟨q, hq, hqr⟩
  · exact Or.inl h281
  · exact Or.inr h383
  · obtain ⟨hqp, hqle, hq127, hq2, hqC⟩ := forbiddenFactors_spec q hq
    have hqm := prime_factor_succ_mem p R hR heq hr hqp hq2 hqC hqr
    have hqge := hlow q hqm hq127
    have hqeq : q = 199 := by omega
    subst q
    exact (no_199 p R hR hlow heq hqm).elim

end FleetFiniteExclusions

end

section

open scoped BigOperators

namespace FleetInitialSupport

def no281State : FleetCertificate.State := ⟨[3, 3, 3, 3, 31, 47, 127], 27, 414⟩
def with281State : FleetCertificate.State := ⟨[3, 3, 3, 31, 127, 281], 28, 681⟩

/-- A positive exact balance excludes every element whose individual Euler
    factor exceeds the available ratio. The coefficient check is purely finite
    natural arithmetic and can be reused at other initial cutoffs. -/
theorem member_lower_of_coefficient (p v c N : ℕ) (R : Finset ℕ)
    (vp : v ≤ p) (positive : ∀ r ∈ R, 0 < r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - v) * c * (∏ r ∈ R, r))
    (coefficient : ∀ r : ℕ, r < N → c * r < 2 ^ v * (r + 1)) :
    ∀ r ∈ R, N ≤ r := by
  classical
  intro r hr
  let A := ∏ s ∈ R.erase r, (s + 1)
  let B := ∏ s ∈ R.erase r, s
  let P := 2 ^ (p - v)
  have bp : 0 < B := Finset.prod_pos
    (fun s hs => positive s (Finset.mem_of_mem_erase hs))
  have pp : 0 < P := by dsimp [P]; positivity
  have ba : B ≤ A := FleetGapAfter383.prod_id_le_prod_succ (R.erase r)
  have pb : 0 < P * B := Nat.mul_pos pp bp
  have power : 2 ^ p = 2 ^ v * P := by
    dsimp [P]
    rw [← pow_add]
    congr 1
    omega
  have left : (∏ s ∈ R, (s + 1)) = (r + 1) * A :=
    (Finset.mul_prod_erase R (fun s : ℕ => s + 1) hr).symm
  have right : (∏ s ∈ R, s) = r * B :=
    (Finset.mul_prod_erase R (fun s : ℕ => s) hr).symm
  have scalar : (2 ^ v * P + 1) * ((r + 1) * A) = P * c * (r * B) := by
    simpa only [power, left, right] using balance
  have bound : P * B * (2 ^ v * (r + 1)) ≤ P * B * (c * r) := by
    calc
      P * B * (2 ^ v * (r + 1)) = (2 ^ v * P) * ((r + 1) * B) := by ring
      _ ≤ (2 ^ v * P) * ((r + 1) * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ba)
      _ ≤ (2 ^ v * P + 1) * ((r + 1) * A) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = P * B * (c * r) := by rw [scalar]; ring
  by_contra! small
  have strict := Nat.mul_lt_mul_of_pos_left (coefficient r small) pb
  omega

theorem gap_no281_no383 (p : ℕ) (R : Finset ℕ)
    (primes : ∀ r ∈ R, r.Prime)
    (first_gap : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    (no281 : 281 ∉ R) (no383 : 383 ∉ R) :
    ∀ r ∈ R.erase 127, 414 ≤ r := by
  intro r hr
  by_contra! small
  have member := Finset.mem_of_mem_erase hr
  have ne := Finset.ne_of_mem_erase hr
  rcases FleetFiniteExclusions.small_member_candidates p R primes first_gap
      balance member ne small with a | b
  · exact no281 (a ▸ member)
  · exact no383 (b ▸ member)

theorem balance_after127 (p : ℕ) (R : Finset ℕ) (large : 27 ≤ p)
    (member : 127 ∈ R)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) :
    (2 ^ p + 1) * (∏ r ∈ R.erase 127, (r + 1)) =
      2 ^ (p - 27) * 134893431 * (∏ r ∈ R.erase 127, r) := by
  have reduced := FleetResidualStep.erase_balance p 20 7 1 1062153 127 R
    (by decide) (by omega) member (by norm_num) (by simpa using balance)
  norm_num at reduced
  exact reduced


end FleetInitialSupport

end

namespace Force127Oracle

private def seedAt (i : ℕ) : ℕ :=
  let blockIndex := i / 32
  let word : ℕ := (if blockIndex < 16 then (if blockIndex < 8 then (if blockIndex < 4 then (if blockIndex < 2 then (if blockIndex < 1 then 0x1000c30050820c00020000010041803040c4042005000000 else 0x11c40890421041010800420800820460000c9100001000) else (if blockIndex < 3 then 0xc00810800000c30850c400a1c01c40830010820c4002200 else 0x1040c30811400c1000001002180104102101082084081006)) else (if blockIndex < 6 then (if blockIndex < 5 then 0x8000900304114c2490010410802c3007007000006000002 else 0x14f048183000140000041140005080085082202041000082) else (if blockIndex < 7 then 0x1410010000001400921c10020400c21020042801840c2 else 0x1020100030800100c00c20020c00030010811030c02811c0))) else (if blockIndex < 12 then (if blockIndex < 10 then (if blockIndex < 9 then 0x1030040402c01030040000831800c6000300085000002180 else 0x700008208308314608a1000090800800c30033c9000080) else (if blockIndex < 11 then 0x1020811c21830800c00000010c00020c10040420010c2100 else 0x831400c70041060c11c00c50433050840420c0004045243)) else (if blockIndex < 14 then (if blockIndex < 13 then 0x18018500000110c0060800020800041c01400821060820c3 else 0x1441060800c214f0400c024218604804510600028c242) else (if blockIndex < 15 then 0x10c20d11851010d30000030020000470071440001010c0 else 0x204000100030418d581143009004201345009104000006)))) else (if blockIndex < 24 then (if blockIndex < 20 then (if blockIndex < 18 then (if blockIndex < 17 then 0x18010000b28b00120628314000e100003006040003002042 else 0x2801001cd1000010800000840cc08010100a100000190182) else (if blockIndex < 19 then 0x805061001000020c00c0003081040083001004159180424 else 0x3011400800045400010020010c009c00300b10a111244141)) else (if blockIndex < 22 then (if blockIndex < 21 then 0xc65430c50401450c200008000208108200424c080 else 0x10040010e2c0003080001140205090040200080005000083) else (if blockIndex < 23 then 0x2802802440062822c00490000840040400c2141040081145 else 0x8320d1001810012820021081ca1801c01091840c1040080))) else (if blockIndex < 28 then (if blockIndex < 26 then (if blockIndex < 25 then 0x2c01081801c11c21800001001020030003c02000841000c0 else 0x1200d0c50c00850c30820000880002452cb0070942991c7) else (if blockIndex < 27 then 0x1051020c00030cf1c84490871060020022803802c028000e else 0x141010032092480c62c42420002032c22852800c77c4181)) else (if blockIndex < 30 then (if blockIndex < 29 then 0x98218310e18a0011c40902400121001c3145000300002005 else 0x1020191806d51c108a0040881c8005040108002083002205) else (if blockIndex < 31 then 0xa1c640208300410004a00d24020014604000a089085080 else (if blockIndex < 32 then 0x10204034800200b4821000010c0008006146003400001306 else 0x51800000041830c064411000f0061c5082))))))
  (word >>> (6 * (i % 32))) % 64

private def indexAt (i : ℕ) : ℕ :=
  let blockIndex := i / 32
  let word : ℕ := (if blockIndex < 74 then (if blockIndex < 37 then (if blockIndex < 18 then (if blockIndex < 9 then (if blockIndex < 4 then (if blockIndex < 2 then (if blockIndex < 1 then 0x480001400000a90000000402018270400000092000000dc0009c8603c00000b3000d8000004e00e else 0x55828060040000501803b62dc4e40007b0e0000426800aa8000000b188093e000008150004fb1001) else (if blockIndex < 3 then 0x1b0441c9d800002e5abc00000000240000c00148050040000c0200000004000000019c0003c00 else 0x8081140000000000010740500000000010140a07c01090010b800000000000000002004000c80b)) else (if blockIndex < 6 then (if blockIndex < 5 then 0xcd0000000004e0080000007000026f800a483302833b0803028001d0000001704c08000005c004 else 0x1401b549e0001100000001230b000000ef0200000005284004503100000000070b8010055100cd4) else (if blockIndex < 7 then 0x1d53e2000003c0128800b8a1a000030000000001004350040603291000070000005c080040001ced else (if blockIndex < 8 then 0x1d8700040006860004705800018030004717c01000000042b000011f40b0140400000000026e82a else 0x33002002b300111a780200c0003aa908400018020041207c03c340500400150004114b00c057e029)))) else (if blockIndex < 13 then (if blockIndex < 11 then (if blockIndex < 10 then 0xac00000350c4000040e0000800055014000000400400058ec01c410007f01402054060640100423 else 0x4400004014bc0058004000000010d01000034300002804c050100007c08000013a0080043b00135) else (if blockIndex < 12 then 0x2948d16c0001c4d05c000d00c0580101841008240000f0dc000500b00c00000000000007800002ab else 0x10000080000100c0000c0e034000000004c0001003018010a00f09007c5c00000000380a0ec06)) else (if blockIndex < 15 then (if blockIndex < 14 then 0xc9d55eceb540000080f42d290000000400000093561b0001001000048db8d8000011b0001b00003 else 0x4070540000cea0781200410280940500000c01011120a800000000008501c0067c020040500012) else (if blockIndex < 16 then 0x264000b5730101e000060000300c010401c0023900000004000000000183168190000008c04ad400 else (if blockIndex < 17 then 0x40000c1003800004ad0085702400000121e40a09955000741c8000000000000004f20000039400 else 0x8400b200f000000380008c42001083600100c000cc000600012d34041400b4010a4000888f00400))))) else (if blockIndex < 27 then (if blockIndex < 22 then (if blockIndex < 20 then (if blockIndex < 19 then 0x50c006540015c01000010040002c0000000004000102100003000f904007004013dc080009906800 else 0x3c0a000001040073806004020000900d44024001f2da4dc070382506e78000001ac4f0dc1b02c00) else (if blockIndex < 21 then 0x800200c0000c00470005bc00000c10100000c0004e710003b0300000012010120500100c0064400 else 0x1004002ac000a5598130008004800006095700303800000be4ec0020066009220000002002000c8)) else (if blockIndex < 24 then (if blockIndex < 23 then 0x6532ee0c4054100600158018001102a8c800b9c3f000010006c00000000006dc0201c0707028 else 0x2dfe0004140c01944030100a190070540100801004086d1a893c00000000200b00ae3108010700e) else (if blockIndex < 25 then 0xd00001405001420040030c000000202c03bcc0c4fc030ec0a068006280400000000500ac0000002 else (if blockIndex < 26 then 0x40e0180000adf020203ec75014007d9686741b0004c04e420140000c000428969c002ac0022425 else 0xa1c0d034007e801000010000000c01010010004c0000b0c03b000000061800006454000003500014)))) else (if blockIndex < 32 then (if blockIndex < 29 then (if blockIndex < 28 then 0x9014000005001c0001c0700000624130201000000000413480006c0000000000050e00f00000 else 0xaab409c190100a060cd0002002c440000d01403005fc018050001c0000200806040000000200400) else (if blockIndex < 30 then 0x202c0000000001b90d084002d60000002004000000003100040214000b307024030280902c05 else (if blockIndex < 31 then 0xc000000001001c702033801aec00bd43ba000031175000da00c0310400000042380300021004ba else 0x89f3046ed0004104800000600ac000001a0002e03400000c338cb40000245c060108d0100100d27))) else (if blockIndex < 34 then (if blockIndex < 33 then 0x144000000300000000030000a000270280db800e000040001a0b406ad81302018000000000100004 else 0xbe680000000000030018a80000000000000001100402000740799600c0600c00000008e0007b428) else (if blockIndex < 35 then 0x187000000aafc02800000bd000021040003403020000040295c240341506c0000db10040700413 else (if blockIndex < 36 then 0xa9300c180010e000030cd770004000004010000000300000000000200a000000026e1bc0967829 else 0xa3c00004000102a00800002ce000006c048000000025f0000f8900001000000cd98a1c02c0000888)))))) else (if blockIndex < 55 then (if blockIndex < 46 then (if blockIndex < 41 then (if blockIndex < 39 then (if blockIndex < 38 then 0x4000002c00000390c70000480d6a00305000139cc01084070c800010160040a010000040001800 else 0x578223641f001e8c44010000032400034003862200a28000ffc00020980000000078250c46401d05) else (if blockIndex < 40 then 0x400000000240102401a80000004a0a2e600c000380018a690440009c000001c00008 else 0x44000080200406001ca17aa300050000000040000000050a800000008096180000014086a83d800)) else (if blockIndex < 43 then (if blockIndex < 42 then 0x40bf01c00004020240064ab70003c00122000026140113809298109340f004030c8c81442e02800 else 0x10006f000507500300003002f210401000000040a00009000000000a00806000000100100248) else (if blockIndex < 44 then 0x80b00c0003000004040980b0023d0000007000008030000900c1e00003000000ac002ec068f9a4 else (if blockIndex < 45 then 0x50383601c01000020080102c110000101282be0640003e020002880074c0c0420e818000280d else 0x5d0000680111c9e01802030010740108d4700006008199b0029d00074800721f0604029a80000000)))) else (if blockIndex < 50 then (if blockIndex < 48 then (if blockIndex < 47 then 0xc0130080e0080c010000000a4240005c2d00000070070c00022c4a0002409898000010000000000 else 0xc200400000020000000000998000000421c0335c070000300aa205800048140009c016be0080a) else (if blockIndex < 49 then 0x1c5e0040d00cc0006a7004000f00000153011da08c00000030400000a020040001d986a40103c00 else 0x1001044010002600001015d6490010000007003014020a4070cae90162e00001014ee0000800000)) else (if blockIndex < 52 then (if blockIndex < 51 then 0x784b806800804b8002cc00000000000001d01002498110000100001120050200003187000000700d else 0x251f00c0002800008000bc0020000000c100e1202401003131b400000530003000c0600c0300407) else (if blockIndex < 53 then 0x11058220002302c5a4840001c496fc07010140014a000000000000c00028000017c0000000003 else (if blockIndex < 54 then 0x6640b0081a00000040000000002804a5c000400b0f8360401204c36320000080a0d28b0000100c55 else 0x964f4000a43e14000038015a8019500b000032d71b7c80b0003b15800001af4c06f))))) else (if blockIndex < 64 then (if blockIndex < 59 then (if blockIndex < 57 then (if blockIndex < 56 then 0x4031f800000000fc340080000000004030e400000480701f09b1000c035fc08010011947b00302 else 0x180798c0063c00000762bd640ca7f000001900d03c000004f04c00000000218800275000000367e) else (if blockIndex < 58 then 0x64000a7000020084100d320000100001008020000065c00ba800024070000500029 else 0x2402000162401f0000057c02000018ed5c64e340180001800000000500000009004a48dcc5)) else (if blockIndex < 61 then (if blockIndex < 60 then 0x1c140240b26800c641c00c00028000280200002ab800000000040010802760cf008020b81f0b58c else 0x968200080901004000011a00a00c000000026c070041d0000184caa419ac12c0000009004030000c) else (if blockIndex < 62 then 0x3400700000024050009f0012e109190fe9c00004770000b4000000001c027c41f00003054000b803 else (if blockIndex < 63 then 0x351e400000000044501000000880000100410118d10680504c07c60030000100000028020000e else 0x37006ac8020057a004010080296c000097a168071981f0081900c02000070097100009000010180f)))) else (if blockIndex < 69 then (if blockIndex < 66 then (if blockIndex < 65 then 0x8003d00000c0201c02018330041a01c6d015e443005000110000b0080001801026841300300400 else 0x208001b800204030410c00c0109800000300b800000932340015d1a00000000050001a0093f00004) else (if blockIndex < 67 then 0xbc431e000054000011300cb05b4030000a002150000700018004f00000f000001d0000900101400 else (if blockIndex < 68 then 0x1741543c00000010101c0ec04150025494f00c012902d900010480f00002062230001a0049c00001 else 0x180305000000b6000110180000000984001344d1c56c00004000077280b02800a90200000000400))) else (if blockIndex < 71 then (if blockIndex < 70 then 0x2dc0700001010000286a00c0001023004020000800c0055cd3001c90030600008008086ec3a02000 else 0x49dba000044670025eb50008fc000740000000008000003c0000005802000010080d000000c801) else (if blockIndex < 72 then 0x180b07c0001ed9004231dc040001a0200035c128f0020062b0100a06ca00a27241c00058000c818 else (if blockIndex < 73 then 0xa5800006b9160000000c0001101c00014000041b0240000401000a0bf80000004004030000010802 else 0x3a404018061f40100c009bc000540a001fd0bc3a00003844000043a148100004870a2700e41))))))) else (if blockIndex < 111 then (if blockIndex < 92 then (if blockIndex < 83 then (if blockIndex < 78 then (if blockIndex < 76 then (if blockIndex < 75 then 0x4000240400005000070000300002022770140e00c6c0001127c00001d0000000000000c0600c39 else 0x800000b5910f1000280080000ec930c0002c00274003592d008140100200004025d7001a502000) else (if blockIndex < 77 then 0x1c1f008024cc0000c00020010000005001020010000107818014000000e098180001f068390380c else 0x1b000000300900071002100100101074008460000003c0010e98bc400b3451024430000003802)) else (if blockIndex < 80 then (if blockIndex < 79 then 0x800100001080104d2c08c1f0040500c2c0000301c000001500924020070380047400b2c220521d else 0xc04c03028580001eaf000000013fc000000900e16008000d40b0024700026000561b80001002) else (if blockIndex < 81 then 0xcc0000008008000000000d5a23810008015200e0001f19038a34017780101006006200080000000 else (if blockIndex < 82 then 0xc07042cf0d80068c3f0000887c95014011f00e000145bc0402409028010158b000220022500000 else 0x2014010040222009594000001518800c28098c400001190000200000014045f41500408006c5)))) else (if blockIndex < 87 then (if blockIndex < 85 then (if blockIndex < 84 then 0x77c12000000b4064780914c0000c0d5c8ac048120000001400000000001010c94278076680000c00 else 0x5400000004ec330108f0000000c190141e00002000830004300301160030a00509000088000040e) else (if blockIndex < 86 then 0xc0000948a005a6000000580001c6e0000001c00008970080000c1e58c000004800000684010b808 else 0x4141f41a0009f000091a8120140c00003002d10140c00802194000080500407040030d40001805)) else (if blockIndex < 89 then (if blockIndex < 88 then 0x3300006000050016b0700e0181573d80000032044e01000000050000507000408000005303c03 else 0x6002000000004900c43000000000700a2900400028000041d000000085516c2a7fddd000000096e) else (if blockIndex < 90 then 0x80100800000111988b12c000002100f151040007c0037c000000000800001e900c08000f12b804 else (if blockIndex < 91 then 0x245104a0c00400008107e400174008d41e0000001424030190000402cde004000f1ec0fc0001402 else 0x4400000000000002c00b840000000010000002606c0c00807010000025301002000000000d00c04))))) else (if blockIndex < 101 then (if blockIndex < 96 then (if blockIndex < 94 then (if blockIndex < 93 then 0x401019744000002b00000000fd51af000000040080001000003020400740e1c002000f000003 else 0x1c81600004b5c0d0a8004da7c0262100000000000000c000010000001c00000002780107c0000000) else (if blockIndex < 95 then 0x200a0482421007be8d605c700600d000030000200017bf45300c018c00070402170e30140100808 else 0x35360002c000001764500000000004f4122a0588b40016001000000441c0900c11408000b300c05)) else (if blockIndex < 98 then (if blockIndex < 97 then 0x7a8063c00000c0111000001ad0340010800020000080700000054010341b01801035040180300401 else 0x5124430305eb01c1c0302a0000000007000a701003000060000600000000000841b0000a0e830) else (if blockIndex < 99 then 0x81e00064ca940022c0009c991e40400000078030000076e850040200004000e70000000403a553c else (if blockIndex < 100 then 0x402000000000100000538000602700000000004f4000655992c0000b16000f6000160440101c08 else 0x2f70840c0040a7180000001001f54300002c4c0000200005a98001242a0300008dcc01420)))) else (if blockIndex < 106 then (if blockIndex < 103 then (if blockIndex < 102 then 0x30000300000018080244f0011caf400000030c40000e2f0a61e0ec000100009d8db000a03430 else 0x183040700000000051197e0041000000000010100d0180c002ca1ec4c0ba33004000000114c01) else (if blockIndex < 104 then 0x3af912c1a0000201c17000004c42b00c020b400000000000000c04001bd4b423000000581d03401 else (if blockIndex < 105 then 0x7340000c000240032c490a40000d7800005001aa27c12002591c800000031800d0000103400c0c88 else 0x2dc000040000001008010083431800064010080f22c00a4000000000000002050000230780d72c00))) else (if blockIndex < 108 then (if blockIndex < 107 then 0x30040000200019366db258006f1e300214002eb0082c000fab05b51b80000001000080000000005 else 0x800000000030500504c1aa840c974310000400c000000f02c00002b800005000000056200190) else (if blockIndex < 109 then 0x174020000203c0b2000b09800000009f400002070001100073b48005a41b00001000060000700096 else (if blockIndex < 110 then 0x1c00019788000c40f17c02004030b400003095e40034c000010a000005d8005c007014210003a else 0x3e01c379ec0b00006000000453a0c400024040000100c00000010041800000898910d00100003)))))) else (if blockIndex < 129 then (if blockIndex < 120 then (if blockIndex < 115 then (if blockIndex < 113 then (if blockIndex < 112 then 0x1dc27328830012a00005070210485a00015104fc02dee0700700608224000000d9700a1240001804 else 0x1800000050101718801040010031a1e477b0c04000b30359b000021003d00000000000068a) else (if blockIndex < 114 then 0x8c00068260000259e990005c000003c0070002a03c0500000008039e652256b009c0000000 else 0x202c8a0c0000001f0001d0b12139009024ef00005834041ec000000b0140c940010000400062)) else (if blockIndex < 117 then (if blockIndex < 116 then 0x314500000002bf0000003c032980204f142a00029c000840305c00004162e4000cc1407edd00000 else 0x60610003d0080c000a700c000000000000054023d40000ceb2f000c3c140000b0b001000000080a) else (if blockIndex < 118 then 0x1c18000550001203c000000100456000102a4190000a01007651c40001f670020040030c2d else (if blockIndex < 119 then 0x10800000050001700c380480000816000000141e011c510800001e50200071d5d048ac000286b800 else 0x6ac6a86466004c202000010000440a28c040020b0001e000001e40383c02018181cc03)))) else (if blockIndex < 124 then (if blockIndex < 122 then (if blockIndex < 121 then 0xac0a000000000000008040040000802431000e20029b0008c26c06000000186c000021d001001b8 else 0x15064040000b00001010000000004000002670240a000a909c0400007002c60507a0000100000) else (if blockIndex < 123 then 0x7000000000a03c453bc0e03c0002004000120083800001000001001500400010000070c01a9d else 0xa51c300003000100000100000014000000001800041200000000c040640600037020000000004001)) else (if blockIndex < 126 then (if blockIndex < 125 then 0x1b00001010000016b00000000f9034000040d024060040d02c000000f19400460004000200670 else 0x1b305c1a00424044040002c0380000407a6800032ef00c0c000000700a0026b040010030b002c7) else (if blockIndex < 127 then 0xec13050000000a04803001610000000e4e0041713800008020000004e8e0000c000014a00704c93 else (if blockIndex < 128 then 0x100c0000c6103000000000000204c0992442000010000300a6d01417000030000500141 else 0xbc0007400011010000000013000010080d1681106c0000000008070a82208400000b10001d0c000))))) else (if blockIndex < 138 then (if blockIndex < 133 then (if blockIndex < 131 then (if blockIndex < 130 then 0x21bc1e02004000020001600400990060000000c010965802c0000003000f106003000000382f else 0x720000003800005ef012467d0070140f06c04004000040300000a200820c1e000001940318643) else (if blockIndex < 132 then 0x3740010405019a20000300c1402c00138027644c000000000000000014000000b6d8000146901000 else 0x30015b0182c02c01050000000d79c00954000044000402004031440600c010012504c0004401)) else (if blockIndex < 135 then (if blockIndex < 134 then 0x1000000001000331080406000000050595fb400017000000000014d0800400c0004c04002ba26000 else 0x1e00009000000040702c000004d0f6f418c060002900002002b10000600000000000503b) else (if blockIndex < 136 then 0x9e80000a4a070001700003c025602d0800803c0607c100002000000000640018e000590004400000 else (if blockIndex < 137 then 0xd00000c0802c0400402000ef0040000800000e6038000205228c19000000006945954700900022c else 0x3b00400050030f00304402174290000b0042900801018010740001c0100014)))) else (if blockIndex < 143 then (if blockIndex < 140 then (if blockIndex < 139 then 0xdcac05c0f7ec0b168d500000040001080007810a30060000345c0003c0204400000090051700000 else 0x40000002014fe0000a0540785c020acba0001d00c12004040040601d210608c0000750de609007) else (if blockIndex < 141 then 0x202e4000000600000002ff000000000a000500014b01c0200023000720000d0000c02c276c804 else (if blockIndex < 142 then 0x22808010b8002e400000000040000c1020a0001400001008020380160800c1026280000000100000 else 0x281000000000405001006de05000a0cf3037120e0122c8004400000000994080101f054000b401))) else (if blockIndex < 145 then (if blockIndex < 144 then 0x4000023ac20be0a8007dc0003c0400a00006fb000e01941200434000450000b02404002f60d807 else 0x3c01000000000000a01c009800100c00002041c008068082f4000005900000a7c020012e00c02) else (if blockIndex < 146 then 0x868149000af0141e000090240000000000050006300433000130000595800000020140104000 else (if blockIndex < 147 then 0x13418b4c150080000810002050880000800140002981700447bb0be0000b0340d0282d000013202a else 0xa14c000000f0000000000010014ad846bc7d00ead))))))))
  (word >>> (10 * (i % 32))) % 1024

private def factorAt (i : ℕ) : ℕ :=
  let blockIndex := i / 32
  let word : ℕ := (if blockIndex < 12 then (if blockIndex < 6 then (if blockIndex < 3 then (if blockIndex < 1 then 0x4e800025c00012a00008b000044800020c0000fe00007100003680001ac0000ce00006500003080001640000a600004f000024800011c00008600003d00001d80000d400005e00002b000014800009400003e00001d00000b800004c000022000000 else (if blockIndex < 2 then 0xad800054400029600013d00009c80004dc00026600012500008d800046400022a00010f000086800041c0002020000fb00007880003bc0001d20000e5000071800037c0001a60000c7000062800030400017e0000b500005980002b400014e0000a3 else 0x11180008740004160002090000fe80007dc0003e60001eb0000f3800077c0003a60001cf0000e680007240003820001bb0000db80006c400035e0001a50000d1800066400032200018d0000c280005fc0002f60001750000b7800059c0002c200015d)) else (if blockIndex < 4 then 0x1828000c040005f20002f50001778000b9c0005c60002dd0001678000acc0005560002a50001508000a5400052600028d0001438000a040004ee00026b00013480009940004be00025900012b800094400049600024100011d80008e400046600022d else (if blockIndex < 5 then 0x21380010940008360004070001fe8000fec0007e20003e50001ef8000f440007960003c70001d98000eb400075200038f0001bb8000dcc0006e200036d0001af8000d6c0006b200034700019e8000cec00066e0003350001958000ca400063a000313 else 0x2c08001594000aba0005570002a880014bc000a5200052700028d800145c000a1600050900028180013fc0009c20004d5000267800133400098e0004b1000254800128c00093a00049300024580012040008fe00046300022a800113c00088a00043f))) else (if blockIndex < 9 then (if blockIndex < 7 then 0x35c8001ab4000d4200069d0003428001a0c000cfe00065b00032a800194c000c9a00064900032380018bc000c5600062300030f800185c000c1a0005fb0002f38001754000ba20005cf0002e580016fc000b660005ad0002d3800167c000b2a000593 else (if blockIndex < 8 then 0x46e800236c0011960008c300045f80022f400114a000883000428800210400107e000827000411800203c000fee0007eb0003e98001f3c000f9a0007c30003cf8001e74000ee600076d0003ab8001d44000e6e00071f0003848001bc4000db20006c5 else 0x5968002bcc0015e2000ae50005678002b0400156a000aab0005548002a7c001526000a7f00053d800298c0014c2000a3d00051c80027f40013c600098f0004b8800255400128600092f000492800248c00123a00090700047c80023d40011de0008e1)) else (if blockIndex < 10 then 0x710800385c001bfe000dfd0006f28003634001b0e000d21000687800340c0019e2000ce500066380032ec001966000c9100064480031dc0018e6000c4100061880030bc001822000c0b0005fa8002f7400179e000bb70005cd8002e340016a2000b3f else (if blockIndex < 11 then 0x8cd80045bc0022c600114500088a80044140021fa0010f300087880042c400213a00109100083480040f4002006000fef0007ec8003f44001f76000fb50007d38003e8c001f2a000f590007a98003d3c001e52000eef00075b8003a54001d1e000e4b else 0xb368005954002c8a001609000acd80055ac002aca00152b000a8f800539c0029aa0014cb000a3a80051bc00289a00143b000a1780050840028360013eb0009e18004eec00273e00138b0009ae8004cb400264e00130700096880047ec0023a20011c5)))) else (if blockIndex < 18 then (if blockIndex < 15 then (if blockIndex < 13 then 0xd978006c8c00360a001ac9000d5c8006ac40034d20019db000ce3800668c003326001949000c6c800631c00315a00188f000c2680060ec00306a0017b9000bd98005e54002ef6001741000b918005be4002db60016d9000b698005af4002cea00166f else (if blockIndex < 14 then 0x10b9800857c0042b600214100107d800817c003fce001f99000fba8007d9c003e72001eef000f628007a3c003c9a001e17000f09800781c003bea001da5000eca800748c0039e6001ca3000e2780070f4003856001c09000dec8006e9c003706001b37 else 0x1535800a9540053e60029c30014ae800a37c00510200285d001428800a06c004fa20026ef0013598009784004b560024f700126b800928400487a0024190011ca8008e3c0046d60023270011858008bb4004546002267001101800877400438e002197)) else (if blockIndex < 16 then 0x1b5c800d9ac006bba003551001a45800d0dc0068320033eb0019bf800cb2c00651a00321d00190b800c7fc0061fa0030550017d2800bc9c005e22002ea5001749800ba14005c7e002e25001701800b804005a76002c770015c6800acfc0055f6002ab9 else (if blockIndex < 17 then 0x259d801295c00923e0048ef00244b801189c008b5a0045a30022508010c7c0084b60042530020b2800ff74007ebe003f3d001f2b800f704007b56003d43001e4b800f044007736003b39001d7e800e96c007496003a1f001c5b800e1c40070960036f7 else 0x316e801899400bf9e005f63002f15801783400b90e005c4b002db38016c3c00b45e005827002be88015d1c00ad1e005689002b418014ffc00a73e0052eb0028d080144d400a0a6004fbb0027d28013ba4009d6a004e670027298013544009a52004d0f))) else (if blockIndex < 21 then (if blockIndex < 19 then 0x4c6780247cc01228a008fe100470a8022c84010aa20084e30042578020fb40106820081c70040a980201dc01007e007b71003d2b801e6dc00ee06007507003899801bf4c00d966006c2b0035af801a00c00cfca0067850033b78019c6400c6ee006305 else (if blockIndex < 20 then 0x692c8032204018ffa00c6dd00625b8030f440186fe00c1790060958030404017eba00bb69005d8f802e6b401723600b6e1005ab9802d52c01698200b3770056ff802af14014ff600a6bb00529a80287ec0141e2009f2f004f47802765c01373e0099f1 else 0xc65c805fad402c78e0156bb00a7d680533b4028f660145c900a1b1804f26402767a012f3100959d804a044024c320123d9008fc68047ccc02304e010f0700862d8041c3c01faaa00fc61007adb803b7c401d84200e80100717f8037cf401bcfa00dc85)) else (if blockIndex < 23 then (if blockIndex < 22 then 0x1582480a50ac0527de0291d901489e809fd7c04eb6202500901200c808ff44047f1a0238e5011ade808990c042dde02162f0108388083e9403f19a01ee0900f63f8079a8403c41e01db5700e06a806e824036f8201b51500d1dc80666ec03253a018d75 else 0x29930814a7dc0a47ce0519d90286438136ea4096c9a049f79024a5e811cd7408c132041bb501f0ad80f05a40737b60394b101c17c80dbfbc06cfd60361b701a5bb80d0f6406565a030cfb01841080c1eac05df2e02e9270171f680b7e0c058c9a02beef) else (if blockIndex < 24 then 0x9c35684bcd4c25b2fe0eac4d0713f7837b79c1ae0ae0c62ab05e72882e49e41605be0abf2f052aea82805bc128d2208d6bf04443081f375c0f367a07444903a17281bfa840df6960667cf032706818dd440c65f60611b90303b3817e75c0b6cea0540c7 else 0x1505b337b76f8a4d744d17dcea6c762d2e64b494ba894a54ade4eb06b25c03e921f4ec7858d238eec51c41f28d57b1c55cb0a2551991191dd88bce2c4128161eeff30f169287332c438e2ce1aaa4b0ce7ed85f98242c82b2149383)))))
  (word >>> (25 * (i % 32))) % 33554432

private def candidate (n : ℕ) : ℕ :=
  factorAt (indexAt ((n % 4721 + (n / 4721 % 4720 + 1) * seedAt (n % 1049)) % 4721))

def isComposite (n : ℕ) : Bool :=
  ([3, 5, 7, 11, 13] : List ℕ).any (W20CompositeOracle.properFactor n) ||
    W20CompositeOracle.properFactor n (candidate n)

theorem isComposite_sound {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by
  have disj : ([3, 5, 7, 11, 13] : List ℕ).any (W20CompositeOracle.properFactor n) = true ∨
      W20CompositeOracle.properFactor n (candidate n) = true := by
    simpa only [isComposite, Bool.or_eq_true] using h
  rcases disj with left | right
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp left
    exact W20CompositeOracle.properFactor_sound hd
  · exact W20CompositeOracle.properFactor_sound right

end Force127Oracle

namespace Force127
open FleetCertificate
open Force127Oracle
private def next := eagerChildrenWith (childrenCombinedFast isComposite)
private def leaf := leafOKLinearDirect isComposite
private theorem small : smallPureCheck isComposite = true := by decide +kernel
private theorem leafSound (s : State) (h : leaf s = true) : ¬ Counterexample s :=
  leafOKLinearDirect_sound isComposite (@isComposite_sound) small s h
private theorem nextSound (s : State) (cs : List State)
    (h : next s = some cs) (w : Counterexample s) : ∃ t ∈ cs, Counterexample t := by
  have eq : next s = children isComposite s :=
    (eagerChildrenWith_eq (childrenCombinedFast isComposite) s).trans (childrenCombinedFast_eq isComposite s)
  exact children_sound isComposite (@isComposite_sound) s cs (eq.symm.trans h) w

private abbrev Safe (s : State) := ¬ Counterexample s

private def S (ps : List Nat) (v : Nat) : State := ⟨ps, v, ps.headD 0 + 1⟩
private abbrev Every (xs : List State) := ∀ s ∈ xs, Safe s
private theorem Z : Every [] := by simp [Every]
private theorem C {s : State} {ss : List State} (h : Safe s) (rest : Every ss) : Every (s :: ss) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact rest t ht
private theorem L (ps : List Nat) (v : Nat)
    (check : leaf (S ps v) = true := by decide +kernel) : Safe (S ps v) :=
  leafSound _ check
private theorem R (s : State) {cs : List State} (covered : Every cs)
    (check : next s = some cs := by decide +kernel) : Safe s := by
  intro bad
  obtain ⟨t, hm, counterexample⟩ := nextSound s cs check bad
  exact covered t hm counterexample
private abbrev B (ps : List Nat) (v : Nat) {cs : List State} (covered : Every cs)
    (check : next (S ps v) = some cs := by decide +kernel) : Safe (S ps v) :=
  R _ covered check
private abbrev za : Nat := 191
private abbrev zb : Nat := 131071
private abbrev zc : Nat := 281
private abbrev zd : Nat := 524287
private abbrev ze : Nat := 8191
private abbrev zf : Nat := 24571
private abbrev zg : Nat := 16381
private abbrev zh : Nat := 1048573
private abbrev zi : Nat := 262111
private abbrev zj : Nat := 383
private abbrev zk : Nat := 4194271
private abbrev zl : Nat := 524221
private abbrev zm : Nat := 786271
private abbrev zn : Nat := 1123
private abbrev zo : Nat := 24481
private abbrev zp : Nat := 16777183
private abbrev zq : Nat := 1048447
private abbrev zr : Nat := 3967
private abbrev zs : Nat := 429367
private abbrev zv : Nat := 6121
private abbrev zw : Nat := 3061
private abbrev zx : Nat := 1568767
private abbrev zy : Nat := 7927
private abbrev zz : Nat := 2096893
private abbrev zA : Nat := 144061
private abbrev zB : Nat := 67108351
private abbrev zC : Nat := 98047
private abbrev zD : Nat := 12241
private abbrev zE : Nat := 7933
private abbrev zF : Nat := 63463
private abbrev zG : Nat := 143743
private abbrev zH : Nat := 33554167
private abbrev zI : Nat := 63487
private abbrev zJ : Nat := 97927
private abbrev zK : Nat := 783487
private abbrev zL : Nat := 72031
private abbrev zM : Nat := 2147483647
private abbrev zN : Nat := 253951
private abbrev zO : Nat := 12534271
private abbrev zP : Nat := 1531
private abbrev zQ : Nat := 48991
private abbrev zR : Nat := 2031103
private abbrev zS : Nat := 743
private abbrev zT : Nat := 4583
private abbrev zU : Nat := 33548287
private abbrev zV : Nat := 144103
private abbrev zW : Nat := 507901
private abbrev zX : Nat := 1015423
private abbrev zY : Nat := 391711
private abbrev zZ : Nat := 3371
private abbrev zaa : Nat := 2251
private abbrev zab : Nat := 18013
private abbrev zac : Nat := 2971
private abbrev zad : Nat := 536866807
private abbrev zae : Nat := 1149943
private abbrev zaf : Nat := 23767
private abbrev zah : Nat := 25100287
private abbrev zai : Nat := 6143
private abbrev zaj : Nat := 34843
private abbrev zak : Nat := 50200573
private abbrev zal : Nat := 9199543
private abbrev zam : Nat := 126943
private abbrev zan : Nat := 380383
private abbrev zao : Nat := 588775423
private abbrev zap : Nat := 8123383
private abbrev zas : Nat := 50200543
private abbrev zat : Nat := 786431
private abbrev zau : Nat := 95071
private abbrev zav : Nat := 2297
private abbrev zaw : Nat := 11887
private abbrev zax : Nat := 13487
private abbrev zaz : Nat := 12123151
private abbrev zaA : Nat := 36671
private abbrev zaB : Nat := 400504843
private abbrev zaC : Nat := 278743
private abbrev zaD : Nat := 380287
private abbrev zaE : Nat := 6007
private abbrev zaF : Nat := 1487
private abbrev zaG : Nat := 783421
private abbrev zaH : Nat := 73327
private abbrev zaI : Nat := 16248823
private abbrev zaJ : Nat := 519962623
private abbrev zaK : Nat := 9007
private abbrev zaL : Nat := 1566847
private abbrev zaM : Nat := 11903
private abbrev zaN : Nat := 393143
private abbrev zaO : Nat := 190207
private abbrev zaP : Nat := 379501
private abbrev zaQ : Nat := 2338603
private abbrev zaR : Nat := 12535807
private abbrev zaS : Nat := 219640831
private abbrev zaT : Nat := 8126431
private abbrev zaU : Nat := 293311
private abbrev zaV : Nat := 5827
private abbrev zaW : Nat := 1610283007
private abbrev zaX : Nat := 760567
private abbrev zaZ : Nat := 195967
private abbrev zba : Nat := 53951
private abbrev zbb : Nat := 146683
private abbrev zbc : Nat := 26947
private abbrev zbd : Nat := 759001
private abbrev zbe : Nat := 194946313
private abbrev zbf : Nat := 200548351
private abbrev zbg : Nat := 1518007
private abbrev zbh : Nat := 18445183
private abbrev zbi : Nat := 6267367
private abbrev zbj : Nat := 6086623
private abbrev zbk : Nat := 48676351
private abbrev zbl : Nat := 8126401
private abbrev zbm : Nat := 4603
private abbrev zbn : Nat := 3043063
private abbrev zbo : Nat := 9388031
private abbrev zbp : Nat := 438271
private abbrev zbq : Nat := 47533
private abbrev zbr : Nat := 8909881
private abbrev zbs : Nat := 863231
private abbrev zbt : Nat := 589298587
private abbrev zbu : Nat := 569137
private abbrev zbv : Nat := 25083391
private abbrev zbw : Nat := 295122943
private abbrev zbx : Nat := 1151
private abbrev zbz : Nat := 2269843
private abbrev zbA : Nat := 24338143
private abbrev zbB : Nat := 23773
private abbrev zbC : Nat := 68718952447
private abbrev zbD : Nat := 6737
private abbrev zbE : Nat := 109567
private abbrev zbF : Nat := 200555743
private abbrev zbG : Nat := 3047167
private abbrev zbH : Nat := 1521133
private abbrev zbI : Nat := 1518001
private abbrev zbJ : Nat := 1073733343
private abbrev zbK : Nat := 110107903
private abbrev zbL : Nat := 779024383
private abbrev zbM : Nat := 3452671
private abbrev zbN : Nat := 3145721
private abbrev zbO : Nat := 50145301
private abbrev zbP : Nat := 109819651
private abbrev zbQ : Nat := 380777
private abbrev zbR : Nat := 16252861
private abbrev zbS : Nat := 2147477503
private abbrev zbT : Nat := 18771967
private abbrev zbU : Nat := 37429123
private abbrev zbV : Nat := 775881727
private abbrev zbW : Nat := 4159700983
private abbrev zbX : Nat := 761567
private abbrev zbY : Nat := 798796808191
private abbrev zbZ : Nat := 32505727
private abbrev zca : Nat := 12144031
private abbrev zcb : Nat := 219133
private abbrev zcc : Nat := 107903
private abbrev zcd : Nat := 3135487
private abbrev zce : Nat := 1604445943
private abbrev zcf : Nat := 389410807
private abbrev zcg : Nat := 568033
private abbrev zch : Nat := 2229943
private abbrev zci : Nat := 137422045183
private abbrev zcj : Nat := 50138623
private abbrev zck : Nat := 1099503239167
private abbrev zcl : Nat := 6899657
private abbrev zcm : Nat := 55245823
private abbrev zcn : Nat := 48748801
private abbrev zco : Nat := 36767
private abbrev zcp : Nat := 190391
private abbrev zcq : Nat := 74907907
private abbrev zcr : Nat := 2276551
private abbrev zcs : Nat := 65011447
private abbrev zct : Nat := 82437127
private abbrev zcu : Nat := 802193407
private abbrev zcv : Nat := 1288103
private abbrev zcw : Nat := 3036001
private abbrev zcx : Nat := 40231
private abbrev zcy : Nat := 16248703
private abbrev zcz : Nat := 1138273
private abbrev zcA : Nat := 23801
private abbrev zcB : Nat := 107791
private abbrev zcC : Nat := 42045432031
private abbrev zcD : Nat := 56277693127
private abbrev zcE : Nat := 3042943
private abbrev zcF : Nat := 10302583
private abbrev zcG : Nat := 26951
private abbrev zcH : Nat := 3452923
private abbrev zcI : Nat := 644051
private abbrev zcJ : Nat := 72728597
private abbrev zcK : Nat := 1523107
private abbrev zcL : Nat := 1173463
private abbrev zcM : Nat := 1283
private abbrev zcN : Nat := 14024671
private abbrev zcO : Nat := 778821613
private abbrev zcP : Nat := 802668511
private abbrev zcQ : Nat := 55197257
private abbrev zcR : Nat := 18187783
private abbrev zcS : Nat := 1099376361463
private abbrev zcT : Nat := 65003713
private abbrev zcU : Nat := 73785343
private abbrev zcV : Nat := 200800771
private abbrev zcW : Nat := 103058112511
private abbrev zcX : Nat := 205621428223
private abbrev zcY : Nat := 110394511
private abbrev zcZ : Nat := 2350847
private abbrev zda : Nat := 12144007
private abbrev zdb : Nat := 48689023
private abbrev zdc : Nat := 100382767
private abbrev zdd : Nat := 3523450681
private abbrev zde : Nat := 3103526911
private abbrev zdf : Nat := 600629647
private abbrev zdg : Nat := 2573533
private abbrev zdh : Nat := 6291437
private abbrev zdi : Nat := 75090503
private abbrev zdj : Nat := 5152403
private abbrev zdk : Nat := 298390879231
private abbrev zdl : Nat := 95231
private abbrev zdm : Nat := 6217736191
private abbrev zdn : Nat := 8588877823
private abbrev zdo : Nat := 200581207
private abbrev zdq : Nat := 129860113
private abbrev zdr : Nat := 3204439087
private abbrev zds : Nat := 95203
private abbrev zdt : Nat := 10321691
private abbrev zdu : Nat := 260045791
private abbrev zdv : Nat := 13267
private abbrev zdw : Nat := 97452031
private abbrev zdx : Nat := 1039917313
private abbrev zdy : Nat := 1204280347
private abbrev zdz : Nat := 8796067856383
private abbrev zdA : Nat := 2198746432261
private abbrev zdB : Nat := 18775423
private abbrev zdC : Nat := 321847
private abbrev zdD : Nat := 770047
private abbrev zdE : Nat := 28049407
private abbrev zdF : Nat := 32505793
private abbrev zdG : Nat := 28176026623
private abbrev zdH : Nat := 100278271
private abbrev zdI : Nat := 2360983423
private abbrev zdJ : Nat := 6230572927
private abbrev zdK : Nat := 549686607871
private abbrev zdL : Nat := 274842779713
private abbrev zdM : Nat := 10304807
private abbrev zdN : Nat := 1099500093463
private abbrev zdO : Nat := 5381815299967
private abbrev zdP : Nat := 3195178091263
private abbrev zdQ : Nat := 1803330781183
private abbrev zdR : Nat := 4700351
private abbrev zdS : Nat := 260046847
private abbrev zdT : Nat := 389990407
private abbrev zdU : Nat := 48576127
private abbrev zdV : Nat := 18857553691
private abbrev zdW : Nat := 9011
private abbrev zdX : Nat := 23311
private abbrev zdY : Nat := 655267
private abbrev zdZ : Nat := 16252801
private abbrev zea : Nat := 28049341
private abbrev zeb : Nat := 200777791
private abbrev zec : Nat := 6232735741
private abbrev zed : Nat := 14093802727
private abbrev zee : Nat := 1724927
private abbrev zef : Nat := 6899663
private abbrev zeg : Nat := 6408105007
private abbrev zeh : Nat := 9187
private abbrev zei : Nat := 1169683
private abbrev zej : Nat := 55246783
private abbrev zek : Nat := 100663097
private abbrev zel : Nat := 201326143
private abbrev zem : Nat := 97480573
private abbrev zen : Nat := 40886138431
private abbrev zeo : Nat := 49918658563
private abbrev zep : Nat := 26757943
private abbrev zeq : Nat := 14022991
private abbrev zer : Nat := 56098687
private abbrev zes : Nat := 56098303
private abbrev zeu : Nat := 387598591
private abbrev zev : Nat := 16624123903
private abbrev zew : Nat := 4457
private abbrev zex : Nat := 4705537
private abbrev zey : Nat := 97385983
private abbrev zez : Nat := 36424831
private abbrev zeA : Nat := 6090751
private abbrev zeB : Nat := 7028506591
private abbrev zeC : Nat := 220755967
private abbrev zeD : Nat := 19268485567
private abbrev zeE : Nat := 18371
private abbrev zeF : Nat := 761623
private abbrev zeG : Nat := 37604207
private abbrev zeH : Nat := 18773771
private abbrev zeI : Nat := 27620051
private abbrev zeJ : Nat := 48740287
private abbrev zeK : Nat := 6290681
private abbrev zeL : Nat := 587711
private abbrev zeM : Nat := 225110772511
private abbrev zeN : Nat := 399349268503
private abbrev zeO : Nat := 16249951
private abbrev zeP : Nat := 107037311
private abbrev zeQ : Nat := 1178596051
private abbrev zeR : Nat := 48576223
private abbrev zeS : Nat := 100335583
private abbrev zeT : Nat := 290539903
private abbrev zeU : Nat := 590282743
private abbrev zeV : Nat := 6230572903
private abbrev zeW : Nat := 25161727
private abbrev zeX : Nat := 100646911
private abbrev zeY : Nat := 328895887
private abbrev zeZ : Nat := 220789031
private abbrev zfa : Nat := 19266252883
private abbrev zfb : Nat := 25632420031
private abbrev zfc : Nat := 24373247
private abbrev zfd : Nat := 401162407
private abbrev zfe : Nat := 41274523
private abbrev zff : Nat := 146891
private abbrev zfg : Nat := 209063
private abbrev zfh : Nat := 24288013
private abbrev zfi : Nat := 97152031
private abbrev zfk : Nat := 1864153
private abbrev zfl : Nat := 112197373
private abbrev zfm : Nat := 27011
private abbrev zfn : Nat := 102680748031
private abbrev zfo : Nat := 880763647
private abbrev zfp : Nat := 56169247
private abbrev zfq : Nat := 2356911103
private abbrev zfr : Nat := 3116367871
private abbrev zfs : Nat := 9088543
private abbrev zft : Nat := 580395901
private abbrev zfu : Nat := 150157411
private abbrev zfv : Nat := 196583
private abbrev zfw : Nat := 201325001
private abbrev zfx : Nat := 150416831
private abbrev zfy : Nat := 12581357
private abbrev zfz : Nat := 150175231
private abbrev zfA : Nat := 8795010891703
private abbrev zfB : Nat := 97509343
private abbrev zfC : Nat := 1726447
private abbrev zfD : Nat := 3452893
private abbrev zfE : Nat := 431611
private abbrev zfF : Nat := 56110451
private abbrev zfG : Nat := 1197169663
private abbrev zfH : Nat := 97152511
private abbrev zfI : Nat := 13649873983
private abbrev zfJ : Nat := 24288007
private abbrev zfK : Nat := 643693
private abbrev zfL : Nat := 448784383
private abbrev zfM : Nat := 10502143
private abbrev zfN : Nat := 112197367
private abbrev zfO : Nat := 36543089503
private abbrev zfP : Nat := 3527765767
private abbrev zfQ : Nat := 97353727
private abbrev zfR : Nat := 12464390143
private abbrev zfS : Nat := 194732833
private abbrev zfT : Nat := 25667055487
private abbrev zfU : Nat := 24922291711
private abbrev zfV : Nat := 570236671
private abbrev zfW : Nat := 1572607
private abbrev zfX : Nat := 401554051
private abbrev zfY : Nat := 450223072657
private abbrev zfZ : Nat := 12465471481
private abbrev zga : Nat := 6231939247
private abbrev zgb : Nat := 13371103
private abbrev zgc : Nat := 24947720191
private abbrev zgd : Nat := 824464900087
private abbrev zge : Nat := 18840669823
private abbrev zgf : Nat := 24828213247
private abbrev zgg : Nat := 9636549631
private abbrev zgh : Nat := 775783171
private abbrev zgi : Nat := 4805623807
private abbrev zgj : Nat := 13796863
private abbrev zgk : Nat := 2580653
private abbrev zgl : Nat := 1757114431
private abbrev zgm : Nat := 220789021
private abbrev zgn : Nat := 47491
private abbrev zgo : Nat := 278503
private abbrev zgp : Nat := 164877311
private abbrev zgq : Nat := 82438591
private abbrev zgr : Nat := 3516953287
private abbrev zgs : Nat := 224402011
private abbrev zgt : Nat := 25561497862111
private abbrev zgu : Nat := 1753608617983
private abbrev zgv : Nat := 214063543
private abbrev zgw : Nat := 3535536127
private abbrev zgx : Nat := 9133850623
private abbrev zgy : Nat := 212966527
private abbrev zgz : Nat := 520029463
private abbrev zgA : Nat := 779980813
private abbrev zgB : Nat := 206116487167
private abbrev zgC : Nat := 20428241047
private abbrev zgD : Nat := 259979263
private abbrev zgE : Nat := 41023
private abbrev zgF : Nat := 6793153
private abbrev zgG : Nat := 1141979473
private abbrev zgH : Nat := 4463
private abbrev zgI : Nat := 25677455623
private abbrev zgJ : Nat := 440973781
private abbrev zgK : Nat := 1719763
private abbrev zgL : Nat := 2324907007
private abbrev zgM : Nat := 295087333
private abbrev zgN : Nat := 199378333663
private abbrev zgO : Nat := 850900033
private abbrev zgP : Nat := 99723771871
private abbrev zgQ : Nat := 1276078723
private abbrev zgR : Nat := 638040847
private abbrev zgS : Nat := 25685392351
private abbrev zgT : Nat := 12473836303
private abbrev zgU : Nat := 9427590463
private abbrev zgV : Nat := 12712020936673
private abbrev zgW : Nat := 206114652481
private abbrev zgX : Nat := 99812385823
private abbrev zgY : Nat := 12851249407
private abbrev zgZ : Nat := 102529240063
private abbrev zha : Nat := 24828215263
private abbrev zhb : Nat := 41176543
private abbrev zhc : Nat := 389916671
private abbrev zhd : Nat := 24369727
private abbrev zhe : Nat := 293983
private abbrev zhf : Nat := 779943551
private abbrev zhg : Nat := 802324813
private abbrev zhh : Nat := 329754241
private abbrev zhi : Nat := 70359885832351
private abbrev zhj : Nat := 25561424730103
private abbrev zhk : Nat := 1800886180087
private abbrev zhl : Nat := 1318920703
private abbrev zhm : Nat := 26620051
private abbrev zhn : Nat := 300822503
private abbrev zho : Nat := 1672457
private abbrev zhp : Nat := 401096887
private abbrev zhq : Nat := 77004334591
private abbrev zhr : Nat := 162945635233
private abbrev zhs : Nat := 102680656423
private abbrev zht : Nat := 150860429527

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb2 : Safe (S [991,751,3,107] 31) :=
  (B [991,751,3,107] 31 (C (L [ze,991,751,3,107] 44) (C (L [zai,991,751,107] 42) (C (B [zcM,991,751] 33 (C (L [ze,zcM,991,751] 46) (C (B [zaE,zcM,991] 36 (C (L [ze,zaE,zcM,991] 49) (C (B [zy,zaE,zcM] 39 (C (B [ze,zy,zaE,zcM] 52 (C (L [zb,ze,zy,zaE,zcM] 69) (C (L [zi,zy,zaE,zcM] 57) Z))) Z)) Z))) (C (L [zy,zcM,751] 36) Z)))) (C (L [zaE,991,3,107] 34) (C (L [zdW,991,107] 33) (C (L [zy,751,3,107] 34) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb1 : Safe (S [751,3,31,107] 26) :=
  (B [751,3,31,107] 26 (C hb2 (C (L [zr,751,3,107] 33) (C (L [zcM,751,31] 28) (C (L [zaF,751,107] 30) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb29 : Safe (S [ze,zP,31,47,107] 44) :=
  (B [ze,zP,31,47,107] 44 (C (L [zcx,ze,zP,31] 47) (C (L [zI,ze,zP,47,107] 55) (C (B [zdv,ze,zP,47] 46 (C (L [zQ,zdv,ze,47] 51) (C (B [zg,zdv,zP,47] 47 (C (L [zb,zg,zdv,zP,47] 64) (C (B [zQ,zg,zdv,47] 52 (C (L [zb,zQ,zg,zdv,47] 69) Z)) (C (L [zaZ,zg,zdv,47] 54) Z)))) Z))) (C (L [zdX,ze,zP,107] 48) (C (L [zQ,ze,31,47,107] 49) (C (B [zg,zP,31,47,107] 45 (C (L [zbE,zg,zP,31,47] 55) (C (L [zcx,zg,zP,31] 48) (C (L [zI,zg,zP,47,107] 56) (C (B [zdX,zg,zP,107] 49 (C (L [zb,zdX,zg,zP,107] 66) (C (L [zbE,zdX,zg,zP] 59) (C (L [zQ,zdX,zg,107] 54) Z)))) (C (L [zQ,zg,31,47,107] 50) Z)))))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb57 : Safe (S [zcx,zr,zP] 41) :=
  (B [zcx,zr,zP] 41 (C (L [zb,zcx,zr,zP] 58) (C (B [zQ,zcx,zr] 46 (C (L [zd,zQ,zcx,zr] 65) (C (L [zR,zQ,zcx] 55) (C (B [zdC,zQ,zr] 49 (C (L [zR,zdC,zQ] 58) (C (B [zfK,zQ,zr] 50 (C (B [zbv,zfK,zr] 59 (C (L [zgC,zbv] 62) Z)) Z)) Z))) Z)))) (C (L [zaZ,zcx,zr] 48) (C (B [zam,zcx,zP] 46 (C (B [zb,zam,zcx,zP] 63 (C (L [zd,zb,zam,zcx,zP] 82) (C (B [zaZ,zb,zam,zcx] 70 (C (L [zd,zaZ,zb,zam,zcx] 89) (C (B [zdC,zaZ,zb,zam] 73 (C (L [zk,zdC,zaZ,zam] 78) Z)) Z))) (C (L [zdC,zb,zam,zP] 66) Z)))) (C (L [zd,zam,zcx,zP] 65) (C (L [zaZ,zam,zcx] 53) (C (L [zdC,zam,zP] 49) Z))))) (C (L [zdC,zr,zP] 44) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb99 : Safe (S [zcb,zb,zam,zQ,47] 76) :=
  (B [zcb,zb,zam,zQ,47] 76 (C (L [zbv,zcb,zb,zam,47] 85) (C (L [zcy,zcb,zb,zQ,47] 83) (C (B [zk,zcb,zam,zQ,47] 81 (C (B [zbv,zk,zcb,zam,47] 90 (C (B [zH,zbv,zcb,zam,47] 93 (C (L [zgD,zH,zbv,zcb,47] 104) Z)) Z)) (C (B [zcy,zk,zcb,zQ,47] 88 (C (B [zbv,zcy,zk,zcb,47] 97 (C (L [zfL,zbv,zcy,zk,47] 108) Z)) (C (B [zH,zcy,zcb,zQ,47] 91 (C (L [zfL,zH,zcy,zQ,47] 102) Z)) Z))) (C (B [zH,zcb,zam,zQ,47] 84 Z) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb93 : Safe (S [zb,zam,zbE,zQ,47] 75) :=
  (B [zb,zam,zbE,zQ,47] 75 (C (B [zd,zb,zam,zbE,zQ,47] 94 (C (L [zdD,zd,zb,zam,zbE,zQ] 108) (C (L [zk,zd,zam,zbE,zQ,47] 99) (C (L [zh,zb,zam,zbE,zQ,47] 95) Z)))) (C (L [zdD,zb,zam,zbE,zQ] 89) (C hb99 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb92 : Safe (S [zam,zbE,zQ,47] 58) :=
  (B [zam,zbE,zQ,47] 58 (C hb93 (C (L [zd,zam,zbE,zQ,47] 77) (C (L [zdD,zam,zbE,zQ] 72) (C (B [zcb,zam,zQ,47] 59 (C (L [zd,zcb,zam,zQ,47] 78) (C (L [zdD,zcb,zam,zQ] 73) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb84 : Safe (S [zbE,zQ,zr,47] 53) :=
  (B [zbE,zQ,zr,47] 53 (C (B [zb,zbE,zQ,zr,47] 70 (C (L [zd,zb,zbE,zQ,zr,47] 89) (C (L [zdD,zb,zbE,zQ,zr] 84) (C (B [zcb,zb,zQ,zr,47] 71 (C (L [zd,zcb,zb,zQ,zr,47] 90) (C (L [zdD,zcb,zb,zQ,zr] 85) Z))) Z)))) (C (L [zd,zbE,zQ,zr,47] 72) (C hb92 (C (L [zcb,zQ,zr,47] 54) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb80 : Safe (S [zQ,zr,47,107] 43) :=
  (B [zQ,zr,47,107] 43 (C (B [zb,zQ,zr,47,107] 60 (C (L [zd,zb,zQ,zr,47,107] 79) (C (L [zbp,zb,zQ,zr,47] 72) Z))) (C hb84 (C (B [zam,zQ,47,107] 48 (C (B [zb,zam,zQ,47,107] 65 (C (L [zd,zb,zam,zQ,47,107] 84) (C (L [zbp,zb,zam,zQ,47] 77) (C (L [zdD,zb,zam,zQ,107] 79) Z)))) (C (L [zd,zam,zQ,47,107] 67) (C (L [zbp,zam,zQ,47] 60) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb50 : Safe (S [zr,zP,47,107] 38) :=
  (B [zr,zP,47,107] 38 (C (L [zb,zr,zP,47,107] 55) (C (B [zbE,zr,zP,47] 48 (C (L [zb,zbE,zr,zP,47] 65) (C (L [zaZ,zbE,zr,47] 55) (C (L [zam,zbE,zP,47] 53) (C (L [zcb,zr,zP,47] 49) Z))))) (C hb57 (C hb80 (C (L [zaZ,zr,47,107] 45) (C (L [zam,zP,47,107] 43) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb168 : Safe (S [zbp,zi,zaV,zP] 63) :=
  (B [zbp,zi,zaV,zP] 63 (C (B [zd,zbp,zi,zaV,zP] 82 (C (B [zcd,zd,zbp,zi,zaV] 93 (C (B [zeS,zd,zbp,zi,zaV] 98 (C (L [zM,zeS,zd,zbp,zi,zaV] 129) Z)) Z)) (C (L [zcN,zd,zi,zaV,zP] 87) (C (L [zp,zbp,zi,zaV,zP] 87) Z)))) (C (L [zcd,zbp,zi,zaV] 74) (C (B [zl,zbp,zaV,zP] 64 (C (B [zcd,zl,zbp,zaV] 75 (C (B [zeS,zl,zbp,zaV] 80 (C (L [zM,zeS,zl,zbp,zaV] 111) Z)) Z)) (C (L [zcN,zl,zaV,zP] 69) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb161 : Safe (S [zi,zaV,zP,107] 51) :=
  (B [zi,zaV,zP,107] 51 (C (B [zd,zi,zaV,zP,107] 70 (C (L [zcd,zd,zi,zaV,107] 81) (C (B [zdY,zd,zi,zaV] 72 (C (L [zh,zdY,zi,zaV] 73) Z)) (C (B [zh,zi,zaV,zP,107] 71 (C (L [zcd,zh,zi,zaV,107] 82) Z)) Z)))) (C hb168 (C (L [zdY,zi,zaV] 53) (C (B [zl,zaV,zP,107] 52 (C (B [zd,zl,zaV,zP,107] 71 (C (B [zcd,zd,zl,zaV,107] 82 (C (L [zdE,zcd,zd,zl,zaV] 100) (C (L [zp,zcd,zl,zaV,107] 87) Z))) (C (L [zp,zl,zaV,zP,107] 76) Z))) (C (L [zcd,zl,zaV,107] 63) (C (L [zdY,zl,zaV] 54) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb129 : Safe (S [ze,zaV,zP,107] 46) :=
  (B [ze,zaV,zP,107] 46 (C (B [zb,ze,zaV,zP,107] 63 (C (B [zcd,zb,ze,zaV,107] 74 (C (L [zdE,zcd,zb,ze,zaV] 92) (C (L [zeq,zcd,zb,zaV] 78) (C (B [zk,zcd,ze,zaV,107] 79 (C (L [zdE,zk,zcd,ze,zaV] 97) (C (L [zeq,zk,zcd,zaV] 83) (C (L [zH,zcd,ze,zaV,107] 82) Z)))) Z)))) (C (L [zeq,zb,zaV,zP] 67) (C (B [zk,ze,zaV,zP,107] 68 (C (L [zdE,zk,ze,zaV,zP] 86) (C (L [zeq,zk,zaV,zP] 72) Z))) Z)))) (C (B [zd,ze,zaV,zP,107] 65 (C (L [zdY,zd,ze,zaV] 67) (C (L [zq,zd,zaV,zP,107] 72) (C (L [zh,ze,zaV,zP,107] 66) Z)))) (C (B [zbp,ze,zaV,zP] 58 (C (L [zd,zbp,ze,zaV,zP] 77) (C (L [zq,zbp,zaV,zP] 65) Z))) (C (B [zaZ,ze,zaV,107] 53 (C (B [zd,zaZ,ze,zaV,107] 72 (C (B [zq,zd,zaZ,zaV,107] 79 (C (L [zdE,zq,zd,zaZ,zaV] 97) (C (L [zp,zq,zaZ,zaV,107] 84) Z))) (C (B [zh,zaZ,ze,zaV,107] 73 (C (L [zdE,zh,zaZ,ze,zaV] 91) (C (L [zeq,zh,zaZ,zaV] 77) Z))) Z))) (C (B [zbp,zaZ,ze,zaV] 65 Z) (C (B [zq,zaZ,zaV,107] 60 (C (L [zz,zaZ,zaV,107] 61) Z)) Z)))) (C (L [zdY,ze,zaV] 48) (C hb161 (C (L [zq,zaV,zP,107] 53) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb128 : Safe (S [zaV,zP,107] 33) :=
  (B [zaV,zP,107] 33 (C hb129 (C (L [zQ,zaV,107] 38) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb28 : Safe (S [zP,31,47,107] 31) :=
  (B [zP,31,47,107] 31 (C hb29 (C hb50 (C (L [zdv,zP,47] 33) (C hb128 (C (L [zdX,zP,107] 35) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb22 : Safe (S [zj,31,47,107] 29) :=
  (B [zj,31,47,107] 29 (C (L [ze,zj,31,47,107] 42) (C (B [zr,zj,47,107] 36 (C (L [ze,zr,zj,47,107] 49) (C (L [zE,zj,47,107] 37) Z))) (C (L [zaV,zj,107] 31) (C hb28 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb201 : Safe (S [ze,zE,zaE,641] 51) :=
  (B [ze,zE,zaE,641] 51 (C (B [zd,ze,zE,zaE,641] 70 (C (B [zX,zd,ze,zaE,641] 77 (C (B [zq,zX,zd,zaE,641] 84 (C (B [zh,zq,zX,zaE,641] 85 (C (L [zap,zh,zq,zaE,641] 88) (C (L [zz,zh,zX,zaE,641] 86) Z))) (C (L [zz,zX,zd,zaE,641] 85) Z))) (C (L [zh,zX,ze,zaE,641] 78) Z))) (C (L [zq,zd,zE,zaE,641] 77) (C (L [zh,ze,zE,zaE,641] 71) Z)))) (C (L [zX,ze,zaE,641] 58) (C (B [zi,zE,zaE,641] 56 (C (B [zd,zi,zE,zaE,641] 75 (C (L [zfM,zd,zi,zE,zaE] 89) (C (L [zp,zi,zE,zaE,641] 80) Z))) (C (L [zX,zi,zaE,641] 63) (C (B [zl,zE,zaE,641] 57 (C (L [zfM,zl,zE,zaE] 71) Z)) Z)))) (C (L [zq,zE,zaE,641] 58) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb200 : Safe (S [zE,zaE,641] 38) :=
  (B [zE,zaE,641] 38 (C hb201 (C (L [zgE,zE,zaE] 44) (C (L [zF,zaE,641] 41) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb198 : Safe (S [zaE,zr,641] 37) :=
  (B [zaE,zr,641] 37 (C (L [ze,zaE,zr,641] 50) (C hb200 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb196 : Safe (S [zr,751,641] 34) :=
  (B [zr,751,641] 34 (C (L [ze,zr,751,641] 47) (C hb198 (C (B [zE,751,641] 35 (C (L [ze,zE,751,641] 48) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb194 : Safe (S [751,641,31] 27) :=
  (B [751,641,31] 27 (C (L [ze,751,641,31] 40) (C hb196 (C (L [zaE,641,31] 30) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb193 : Safe (S [641,31,47] 23) :=
  (B [641,31,47] 23 (C hb194 (C (L [991,641,47] 28) (C (L [zr,641,47] 30) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb230 : Safe (S [zb,zc,31,107] 40) :=
  (B [zb,zc,31,107] 40 (C (B [zd,zb,zc,31,107] 59 (C (B [zfk,zd,zb] 60 (C (L [zB,zfk,zd] 69) Z)) (C (B [zk,zd,zc,31,107] 64 (C (L [zdE,zk,zd,zc,31] 82) (C (L [zp,zk,zc,31,107] 69) (C (L [zdF,zk,zc,107] 65) (C (L [zH,zd,zc,31,107] 67) Z))))) (C (L [zbl,zd,zc,107] 60) (C (L [zp,zb,zc,31,107] 64) Z))))) (C (B [zbp,zb,zc,31] 52 (C (B [zbl,zbp,zc] 53 (C (B [zcN,zbl,zc] 58 (C (L [zfN,zbl,zc] 61) Z)) (C (L [zer,zbl,zc] 60) (C (B [zdZ,zbp,zc] 54 (C (B [zer,zdZ,zc] 61 (C (L [zfl,zdZ,zc] 62) Z)) Z)) Z)))) (C (B [zcN,zb,zc,31] 57 (C (L [zB,zcN,zc,31] 66) (C (L [zea,zb,zc,31] 58) Z))) Z))) (C (L [zfk,zb] 41) (C (L [zk,zc,31,107] 45) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb259 : Safe (S [zN,zc,107] 36) :=
  (B [zN,zc,107] 36 (C (B [zd,zN,zc,107] 55 (C (L [zh,zN,zc,107] 56) Z)) (C (B [zbp,zN,zc] 48 (C (B [zd,zbp,zN,zc] 67 (C (B [zh,zbp,zN,zc] 68 (C (L [zaT,zh,zbp,zc] 73) Z)) Z)) (C (B [zW,zbp,zc] 49 (C (B [zd,zW,zbp,zc] 68 (C (B [zer,zd,zW,zc] 75 (C (L [zbt,zer,zW] 77) (C (B [zfl,zd,zW,zc] 76 (C (L [zbt,zfl,zW] 78) Z)) Z))) Z)) Z)) Z))) (C (B [zW,zc,107] 37 (C (B [zd,zW,zc,107] 56 (C (B [zh,zW,zc,107] 57 Z) Z)) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb229 : Safe (S [zc,31,107] 23) :=
  (B [zc,31,107] 23 (C hb230 (C (L [zd,zc,31,107] 42) (C (B [zbE,zc,31] 33 (C (L [zgF,zc] 34) Z)) (C (B [zbp,zc,31] 35 (C (L [zd,zbp,zc,31] 54) Z)) (C hb259 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb301 : Safe (S [zd,zbp,zb,zL,zg,zy] 101) :=
  (B [zd,zbp,zb,zL,zg,zy] 101 (C (L [zU,zd,zbp,zb,zL,zy] 112) (C (L [zB,zd,zbp,zL,zg,zy] 110) (C (B [zcN,zd,zb,zL,zg,zy] 106 (C (L [zU,zcN,zd,zb,zL,zy] 117) (C (L [zB,zcN,zd,zL,zg,zy] 115) (C (B [zp,zcN,zb,zL,zg,zy] 111 (C (L [zU,zp,zcN,zb,zL,zy] 122) (C (L [zB,zp,zcN,zL,zg,zy] 120) (C (B [zea,zp,zb,zL,zg,zy] 112 (C (B [zU,zea,zp,zb,zL,zy] 123 (C (L [zB,zU,zea,zp,zL,zy] 132) Z)) (C (L [zB,zea,zp,zL,zg,zy] 121) Z))) (C (L [zfN,zp,zb,zL,zg,zy] 114) Z))))) (C (L [zea,zd,zb,zL,zg,zy] 107) Z))))) (C (L [zer,zd,zb,zL,zg,zy] 108) (C (L [zp,zbp,zb,zL,zg,zy] 106) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb300 : Safe (S [zbp,zb,zL,zg,zy] 82) :=
  (B [zbp,zb,zL,zg,zy] 82 (C hb301 (C (L [zk,zbp,zL,zg,zy] 87) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb295 : Safe (S [zb,zL,zg,zy,107] 70) :=
  (B [zb,zL,zg,zy,107] 70 (C (B [zd,zb,zL,zg,zy,107] 89 (C (L [zk,zd,zL,zg,zy,107] 94) (C (B [zh,zb,zL,zg,zy,107] 90 (C (L [zk,zh,zL,zg,zy,107] 95) Z)) Z))) (C hb300 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb294 : Safe (S [zL,zg,zy,107] 53) :=
  (B [zL,zg,zy,107] 53 (C hb295 (C (L [zd,zL,zg,zy,107] 72) (C (B [zbE,zL,zg,zy] 63 (C (B [zd,zbE,zL,zg,zy] 82 (C (B [zh,zbE,zL,zg,zy] 83 (C (B [zU,zh,zbE,zL,zy] 94 (C (B [zes,zU,zh,zL,zy] 103 (C (L [zM,zes,zU,zh,zL,zy] 134) (C (L [zgG,zes,zU,zh] 104) (C (L [zbS,zes,zU,zL,zy] 114) Z)))) Z)) (C (L [zes,zh,zL,zg,zy] 92) Z))) Z)) Z)) (C (L [zbp,zL,zg,zy] 65) (C (B [zA,zg,zy,107] 54 (C (B [zd,zA,zg,zy,107] 73 (C (L [zh,zA,zg,zy,107] 74) Z)) (C (B [zbp,zA,zg,zy] 66 (C (B [zd,zbp,zA,zg,zy] 85 (C (L [zcN,zd,zA,zg,zy] 90) Z)) Z)) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb285 : Safe (S [zg,zy,zaa,107] 48) :=
  (B [zg,zy,zaa,107] 48 (C (L [zb,zg,zy,zaa,107] 65) (C (B [zbE,zg,zy,zaa] 58 (C (B [zb,zbE,zg,zy,zaa] 75 (C (L [zd,zb,zbE,zg,zy,zaa] 94) (C (L [zcb,zb,zg,zy,zaa] 76) Z))) (C (L [zd,zbE,zg,zy,zaa] 77) (C (L [zcb,zg,zy,zaa] 59) Z)))) (C (L [zbp,zg,zy,zaa] 60) (C hb294 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb281 : Safe (S [ze,zy,zaa,107] 47) :=
  (B [ze,zy,zaa,107] 47 (C (L [zb,ze,zy,zaa,107] 64) (C (L [zbE,ze,zy,zaa] 57) (C (L [zL,ze,zy,107] 52) (C hb285 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb280 : Safe (S [zy,zaa,107] 34) :=
  (B [zy,zaa,107] 34 (C hb281 Z))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb278 : Safe (S [zaa,991,107] 31) :=
  (B [zaa,991,107] 31 (C (L [ze,zaa,991,107] 44) (C hb280 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb276 : Safe (S [991,563,107] 29) :=
  (B [991,563,107] 29 (C (L [ze,991,563,107] 42) (C hb278 (C (L [zaK,991,107] 33) (C (L [zy,563,107] 32) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb275 : Safe (S [563,31,107] 24) :=
  (B [563,31,107] 24 (C hb276 (C (L [zr,563,107] 31) (C (L [zaa,31,107] 26) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem hb0 : Safe (⟨[3,31,47,107],22,281⟩) :=
  (R (⟨[3,31,47,107],22,281⟩) (C hb1 (C (B [991,3,47,107] 27 (C (L [zcM,991,47] 29) Z)) (C hb22 (C hb193 (C (L [zcM,31,47] 24) (C hb229 (C hb275 (C (B [zS,47,107] 25 (C (B [751,zS,107] 29 (C (L [ze,751,zS,107] 42) (C (B [zac,751,107] 31 (C (L [ze,zac,751,107] 44) (C (B [zaE,zac,107] 34 (C (L [ze,zaE,zac,107] 47) (C (L [zaf,zaE,107] 37) Z))) Z))) (C (L [zaE,zS,107] 32) Z)))) (C (L [zac,47,107] 27) Z))) (C (L [zaF,47,107] 26) Z))))))))))
theorem with107 : Safe (⟨[3,31,47,107],22,281⟩) := hb0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha36 : Safe (S [zv,zaE,zbm,991,za] 58) :=
  (B [zv,zaE,zbm,991,za] 58 (C (B [ze,zv,zaE,zbm,991,za] 71 (C (B [zD,ze,zaE,zbm,991,za] 72 (C (L [zb,zD,ze,zaE,zbm,991,za] 89) (C (B [zg,zD,zaE,zbm,991,za] 73 (C (L [zb,zg,zD,zaE,zbm,991,za] 90) (C (B [zJ,zg,zaE,zbm,991,za] 76 (C (L [zb,zJ,zg,zaE,zbm,991,za] 93) (C (L [zd,zJ,zg,zaE,zbm,991,za] 95) Z))) (C (L [zY,zg,zaE,zbm,991,za] 78) Z)))) (C (L [zo,ze,zaE,zbm,991,za] 73) (C (L [zJ,ze,zaE,zbm,991,za] 75) Z))))) (C (L [zg,zv,zaE,zbm,991,za] 72) Z))) (C (B [zy,zv,zaE,zbm,za] 61 (C (B [ze,zy,zv,zaE,zbm,za] 74 (C (L [zb,ze,zy,zv,zaE,zbm,za] 91) (C (L [zi,zy,zv,zaE,zbm,za] 79) Z))) (C (L [zD,zy,zaE,zbm,za] 62) Z))) (C (L [zD,zaE,zbm,991,za] 59) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha33 : Safe (S [zaE,zbm,zw,991,za] 57) :=
  (B [zaE,zbm,zw,991,za] 57 (C (L [ze,zaE,zbm,zw,991,za] 70) (C (L [zy,zaE,zbm,zw,za] 60) (C ha36 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha56 : Safe (S [zv,zbm,991,751,za] 55) :=
  (B [zv,zbm,991,751,za] 55 (C (L [ze,zv,zbm,991,751,za] 68) (C (B [zy,zv,zbm,751,za] 58 (C (B [ze,zy,zv,zbm,751,za] 71 (C (B [zD,ze,zy,zbm,751,za] 72 (C (B [zg,zD,zy,zbm,751,za] 73 (C (L [zb,zg,zD,zy,zbm,751,za] 90) (C (L [zo,zg,zy,zbm,751,za] 74) (C (L [zJ,zg,zy,zbm,751,za] 76) Z)))) (C (L [zo,ze,zy,zbm,751,za] 73) (C (L [zJ,ze,zy,zbm,751,za] 75) Z)))) (C (L [zg,zy,zv,zbm,751,za] 72) Z))) (C (L [zD,zy,zbm,751,za] 59) Z))) (C (L [zD,zbm,991,751,za] 56) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha31 : Safe (S [zbm,zw,991,751,za] 54) :=
  (B [zbm,zw,991,751,za] 54 (C (L [ze,zbm,zw,991,751,za] 67) (C ha33 (C (L [zy,zbm,zw,751,za] 57) (C ha56 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha19 : Safe (S [zw,zbx,991,751,za] 52) :=
  (B [zw,zbx,991,751,za] 52 (C (L [ze,zw,zbx,991,751,za] 65) (C (B [zaE,zw,zbx,991,za] 55 (C (L [ze,zaE,zw,zbx,991,za] 68) (C (L [zy,zaE,zw,zbx,za] 58) (C (B [zv,zaE,zbx,991,za] 56 (C (L [ze,zv,zaE,zbx,991,za] 69) (C (B [zy,zv,zaE,zbx,za] 59 (C (L [ze,zy,zv,zaE,zbx,za] 72) (C (L [zD,zy,zaE,zbx,za] 60) Z))) (C (L [zD,zaE,zbx,991,za] 57) Z)))) Z)))) (C (L [zy,zw,zbx,751,za] 55) (C ha31 (C (L [zv,zbx,991,751,za] 53) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha14 : Safe (S [zP,zbx,991,751,za] 51) :=
  (B [zP,zbx,991,751,za] 51 (C (L [ze,zP,zbx,991,751,za] 64) (C (L [zaE,zP,zbx,991,za] 54) (C (L [zy,zP,zbx,751,za] 54) (C (L [zbm,zP,991,751,za] 53) (C ha19 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha13 : Safe (S [zbx,991,751,zj,za] 49) :=
  (B [zbx,991,751,zj,za] 49 (C ha14 (C (L [zaE,zbx,991,zj,za] 52) (C (L [zbm,991,751,zj,za] 51) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha12 : Safe (S [991,751,zj,za,3,3] 42) :=
  (B [991,751,zj,za,3,3] 42 (C ha13 (C (L [zT,991,751,zj,3] 45) (C (B [zP,991,751,za,3,3] 44 (C (L [zai,zP,991,751,za,3] 55) (C (L [zT,zP,991,751,3] 47) (C (L [zaE,zP,991,za,3,3] 47) (C (B [zw,991,751,za,3,3] 45 (C (L [ze,zw,991,751,za,3,3] 58) (C (L [zai,zw,991,751,za,3] 56) (C (L [zT,zw,991,751,3] 48) (C (L [zaE,zw,991,za,3,3] 48) (C (L [zdW,zw,991,za,3] 47) (C (L [zy,zw,751,za,3,3] 48) (C (L [zv,991,751,za,3,3] 46) Z)))))))) Z))))) (C (L [zav,991,751,za,3] 43) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha11 : Safe (S [751,zj,za,3,3,31] 37) :=
  (B [751,zj,za,3,3,31] 37 (C ha12 (C (L [zr,751,zj,za,3,3] 44) (C (B [zaF,751,zj,za,3] 41 (C (L [zT,zaF,751,zj] 44) (C (B [zP,zaF,751,za,3] 43 (C (L [zT,zP,zaF,751] 46) (C (L [zw,zaF,751,za,3] 44) Z))) (C (L [zav,zaF,751,za] 42) Z)))) (C (L [zbx,751,zj,za,31] 44) (C (B [zP,751,za,3,3,31] 39 (C (L [zr,zP,751,za,3,3] 46) (C (L [zgH,zP,751,za] 43) (C (L [zT,zP,751,3,31] 42) (C (L [zw,751,za,3,3,31] 40) Z))))) (C (L [zav,751,za,3,31] 38) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha135 : Safe (S [zL,zg,zD,zy,zT] 72) :=
  (B [zL,zg,zD,zy,zT] 72 (C (L [zb,zL,zg,zD,zy,zT] 89) (C (B [zaH,zL,zg,zD,zy] 76 (C (L [zb,zaH,zL,zg,zD,zy] 93) (C (B [zJ,zaH,zL,zg,zy] 79 (C (B [zb,zJ,zaH,zL,zg,zy] 96 (C (L [zd,zb,zJ,zaH,zL,zg,zy] 115) (C (B [zA,zb,zJ,zaH,zg,zy] 97 (C (L [zd,zA,zb,zJ,zaH,zg,zy] 116) (C (L [zk,zA,zJ,zaH,zg,zy] 102) Z))) Z))) (C (L [zd,zJ,zaH,zL,zg,zy] 98) (C (L [zA,zJ,zaH,zg,zy] 80) Z)))) (C (L [zY,zaH,zL,zg,zy] 81) (C (L [zA,zaH,zg,zD,zy] 77) Z))))) (C (L [zaU,zL,zg,zD,zy] 78) (C (L [zJ,zL,zg,zy,zT] 75) (C (L [zA,zg,zD,zy,zT] 73) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha133 : Safe (S [zg,zD,zy,zT,zaa] 67) :=
  (B [zg,zD,zy,zT,zaa] 67 (C (L [zb,zg,zD,zy,zT,zaa] 84) (C ha135 (C (L [zaH,zg,zD,zy,zaa] 71) (C (B [zo,zg,zy,zT,zaa] 68 (C (B [zb,zo,zg,zy,zT,zaa] 85 (C (L [zd,zb,zo,zg,zy,zT,zaa] 104) (C (B [zaU,zb,zo,zg,zy,zaa] 91 (C (L [zd,zaU,zb,zo,zg,zy,zaa] 110) Z)) Z))) (C (L [zd,zo,zg,zy,zT,zaa] 87) (C (B [zL,zo,zg,zy,zT] 73 Z) (C (B [zaH,zo,zg,zy,zaa] 72 Z) (C (L [zaU,zo,zg,zy,zaa] 74) Z)))))) (C (L [zJ,zg,zy,zT,zaa] 70) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha130 : Safe (S [zD,ze,zy,zT,zaa] 66) :=
  (B [zD,ze,zy,zT,zaa] 66 (C (L [zL,zD,ze,zy,zT] 71) (C (L [zaH,zD,ze,zy,zaa] 70) (C ha133 (C (L [zo,ze,zy,zT,zaa] 67) (C (L [zJ,ze,zy,zT,zaa] 69) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha129 : Safe (S [ze,zy,zv,zT,zaa] 65) :=
  (B [ze,zy,zv,zT,zaa] 65 (C ha130 (C (L [zg,zy,zv,zT,zaa] 66) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha128 : Safe (S [zy,zv,zT,zaa] 52) :=
  (B [zy,zv,zT,zaa] 52 (C ha129 (C (L [zD,zy,zT,zaa] 53) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha126 : Safe (S [zv,zT,zaa,991] 49) :=
  (B [zv,zT,zaa,991] 49 (C (L [ze,zv,zT,zaa,991] 62) (C ha128 (C (L [zD,zT,zaa,991] 50) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha123 : Safe (S [zT,zw,zaa,991] 48) :=
  (B [zT,zw,zaa,991] 48 (C (L [ze,zT,zw,zaa,991] 61) (C (L [zy,zT,zw,zaa] 51) (C ha126 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha204 : Safe (S [zB,zU,zO,zm,zA,zy,za] 135) :=
  (B [zB,zU,zO,zm,zA,zy,za] 135 (C (B [zM,zB,zU,zO,zm,zA,zy,za] 166 (C (L [zev,zM,zB,zU,zO,zm,zA,za] 187) Z)) (C (B [zaW,zB,zU,zO,zA,zy,za] 146 (C (B [zM,zaW,zB,zU,zO,zA,zy,za] 177 (C (B [zev,zM,zaW,zB,zU,zO,zA,za] 198 (C (L [zdG,zev,zM,zaW,zB,zU,zO] 208) (C (L [zfn,zev,zM,zaW,zB,zU,zA,za] 211) Z))) (C (L [zdG,zM,zaW,zB,zU,zO,zy] 187) (C (B [zfO,zM,zaW,zB,zU,zO,za] 182 (C (L [zfn,zfO,zM,zaW,zB,zU,za] 195) Z)) (C (L [zfn,zM,zaW,zB,zU,zA,zy,za] 190) Z))))) (C (L [zev,zaW,zB,zU,zO,zA,za] 167) (C (L [zdG,zaW,zB,zU,zO,zy] 156) Z)))) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha202 : Safe (S [zU,zO,zm,zA,zb,zy,za] 126) :=
  (B [zU,zO,zm,zA,zb,zy,za] 126 (C (L [zeu,zU,zO,zm,zA,zb] 134) (C ha204 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha200 : Safe (S [zO,zm,zA,zb,zg,zy,za] 115) :=
  (B [zO,zm,zA,zb,zg,zy,za] 115 (C (L [zeu,zO,zm,zA,zb,zg] 123) (C ha202 (C (B [zB,zO,zm,zA,zg,zy,za] 124 (C (L [zeu,zB,zO,zm,zA,zg] 132) (C (L [zad,zO,zm,zA,zg,zy,za] 127) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha197 : Safe (S [zm,zA,zb,zo,zg,zy,za] 106) :=
  (B [zm,zA,zb,zo,zg,zy,za] 106 (C (B [zU,zm,zA,zb,zo,zy,za] 117 (C (L [zB,zU,zm,zA,zo,zy,za] 126) Z)) (C ha200 (C (L [zB,zm,zA,zo,zg,zy,za] 115) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha195 : Safe (S [zA,zb,zf,zo,zg,zy,za] 101) :=
  (B [zA,zb,zf,zo,zg,zy,za] 101 (C (L [zO,zA,zb,zf,zg,zy,za] 110) (C ha197 (C (L [zk,zA,zf,zo,zg,zy,za] 106) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha192 : Safe (S [zb,zL,zf,zo,zg,zy,za] 100) :=
  (B [zb,zL,zf,zo,zg,zy,za] 100 (C (L [zd,zb,zL,zf,zo,zg,zy,za] 119) (C (L [zm,zb,zL,zo,zg,zy,za] 105) (C ha195 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha191 : Safe (S [zL,zf,zo,zg,zy,za] 83) :=
  (B [zL,zf,zo,zg,zy,za] 83 (C ha192 (C (L [zd,zL,zf,zo,zg,zy,za] 102) (C (L [zm,zL,zo,zg,zy,za] 88) (C (B [zA,zf,zo,zg,zy,za] 84 (C (L [zd,zA,zf,zo,zg,zy,za] 103) (C (L [zm,zA,zo,zg,zy,za] 89) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha188 : Safe (S [zf,zo,zg,zy,zaa,za] 78) :=
  (B [zf,zo,zg,zy,zaa,za] 78 (C (L [zb,zf,zo,zg,zy,zaa,za] 95) (C (L [zd,zf,zo,zg,zy,zaa,za] 97) (C ha191 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha185 : Safe (S [zo,zg,zy,zai,zaa,za] 76) :=
  (B [zo,zg,zy,zai,zaa,za] 76 (C (L [zb,zo,zg,zy,zai,zaa,za] 93) (C (L [zL,zo,zg,zy,zai,za] 81) (C ha188 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha181 : Safe (S [zg,zD,zy,zai,zaa,za] 75) :=
  (B [zg,zD,zy,zai,zaa,za] 75 (C (L [zb,zg,zD,zy,zai,zaa,za] 92) (C (L [zL,zg,zD,zy,zai,za] 80) (C (L [zf,zg,zD,zy,zaa,za] 77) (C ha185 (C (L [zJ,zg,zy,zai,zaa,za] 78) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha178 : Safe (S [zD,ze,zy,zai,zaa,za] 74) :=
  (B [zD,ze,zy,zai,zaa,za] 74 (C (L [zL,zD,ze,zy,zai,za] 79) (C (L [zf,zD,ze,zy,zaa,za] 76) (C ha181 (C (L [zo,ze,zy,zai,zaa,za] 75) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha177 : Safe (S [ze,zy,zai,zv,zaa,za] 73) :=
  (B [ze,zy,zai,zv,zaa,za] 73 (C ha178 (C (L [zf,ze,zy,zv,zaa,za] 75) (C (L [zg,zy,zai,zv,zaa,za] 74) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha176 : Safe (S [zy,zai,zv,zaa,za] 60) :=
  (B [zy,zai,zv,zaa,za] 60 (C ha177 (C (L [zD,zy,zai,zaa,za] 61) (C (L [zf,zy,zv,zaa,za] 62) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha174 : Safe (S [zai,zv,zaa,991,za] 57) :=
  (B [zai,zv,zaa,991,za] 57 (C (L [ze,zai,zv,zaa,991,za] 70) (C ha176 (C (L [zD,zai,zaa,991,za] 58) (C (L [zf,zv,zaa,991,za] 59) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha169 : Safe (S [zv,zaa,991,za,3] 46) :=
  (B [zv,zaa,991,za,3] 46 (C (B [ze,zv,zaa,991,za,3] 59 (C (L [zfm,ze,zv,991,za] 61) (C (L [zD,ze,zaa,991,za,3] 60) (C (L [zg,zv,zaa,991,za,3] 60) Z)))) (C ha174 (C (B [zy,zv,zaa,za,3] 49 (C (B [ze,zy,zv,zaa,za,3] 62 (C (L [zaA,ze,zy,zv,zaa] 68) (C (L [zfm,ze,zy,zv,za] 64) (C (B [zD,ze,zy,zaa,za,3] 63 (C (L [zaA,zD,ze,zy,zaa] 69) (C (L [zfm,zD,ze,zy,za] 65) (C (L [zg,zD,zy,zaa,za,3] 64) (C (L [zo,ze,zy,zaa,za,3] 64) Z))))) (C (L [zg,zy,zv,zaa,za,3] 63) Z))))) (C (L [zD,zy,zaa,za,3] 50) Z))) (C (L [zD,zaa,991,za,3] 47) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha120 : Safe (S [zw,zaa,991,za,3] 45) :=
  (B [zw,zaa,991,za,3] 45 (C (L [ze,zw,zaa,991,za,3] 58) (C (L [zai,zw,zaa,991,za] 56) (C ha123 (C (L [zy,zw,zaa,za,3] 48) (C ha169 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha115 : Safe (S [zaa,zP,991,za,3] 44) :=
  (B [zaa,zP,991,za,3] 44 (C (L [ze,zaa,zP,991,za,3] 57) (C (L [zai,zaa,zP,991,za] 55) (C (L [zT,zaa,zP,991] 47) (C (L [zy,zaa,zP,za,3] 47) (C ha120 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha111 : Safe (S [zP,991,563,za,3] 42) :=
  (B [zP,991,563,za,3] 42 (C (L [ze,zP,991,563,za,3] 55) (C (L [zai,zP,991,563,za] 53) (C (L [zT,zP,991,563] 45) (C ha115 (C (L [zy,zP,563,za,3] 45) (C (B [zw,991,563,za,3] 43 (C (L [ze,zw,991,563,za,3] 56) (C (L [zai,zw,991,563,za] 54) (C (L [zT,zw,991,563] 46) (C (L [zaK,zw,991,za,3] 47) (C (L [zy,zw,563,za,3] 46) (C (B [zv,991,563,za,3] 44 (C (L [ze,zv,991,563,za,3] 57) (C (L [zai,zv,991,563,za] 55) (C (L [zaK,zv,991,za,3] 48) (C (L [zy,zv,563,za,3] 47) (C (L [zD,991,563,za,3] 45) Z)))))) Z))))))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha108 : Safe (S [991,563,zj,za,3] 40) :=
  (B [991,563,zj,za,3] 40 (C (L [zai,991,563,zj,za] 51) (C (L [zT,991,563,zj] 43) (C ha111 (C (L [zav,991,563,za] 41) (C (B [zaa,991,zj,za,3] 42 (C (L [zai,zaa,991,zj,za] 53) (C (L [zT,zaa,991,zj] 45) (C (L [zav,zaa,991,za] 43) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha285 : Safe (S [zaD,zi,zb,zL,zw,za] 92) :=
  (B [zaD,zi,zb,zL,zw,za] 92 (C (B [zd,zaD,zi,zb,zL,zw,za] 111 (C (L [zaQ,zd,zaD,zi,zb,zL] 113) (C (L [zk,zd,zaD,zi,zL,zw,za] 116) (C (L [zh,zaD,zi,zb,zL,zw,za] 112) Z)))) (C (L [zaQ,zaD,zi,zb,zL] 94) (C (B [zl,zaD,zb,zL,zw,za] 93 (C (B [zd,zl,zaD,zb,zL,zw,za] 112 (C (L [zaQ,zd,zl,zaD,zb,zL] 114) (C (L [zk,zd,zl,zaD,zL,zw,za] 117) (C (B [zh,zl,zaD,zb,zL,zw,za] 113 (C (L [zaQ,zh,zl,zaD,zb,zL] 115) (C (B [zk,zh,zl,zaD,zL,zw,za] 118 (C (L [zH,zh,zl,zaD,zL,zw,za] 121) Z)) Z))) Z)))) (C (L [zaQ,zl,zaD,zb,zL] 95) (C (L [zk,zl,zaD,zL,zw,za] 98) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha283 : Safe (S [zi,zb,zL,zw,zac,za] 85) :=
  (B [zi,zb,zL,zw,zac,za] 85 (C (L [zd,zi,zb,zL,zw,zac,za] 104) (C ha285 (C (B [zl,zb,zL,zw,zac,za] 86 (C (B [zd,zl,zb,zL,zw,zac,za] 105 (C (L [zbz,zd,zl,zb,zL,zw] 107) (C (L [zaQ,zd,zl,zb,zL,zac] 107) (C (L [zh,zl,zb,zL,zw,zac,za] 106) Z)))) (C (L [zbz,zl,zb,zL,zw] 88) (C (L [zaQ,zl,zb,zL,zac] 88) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha322 : Safe (S [zbz,zz,zh,zA,zb,zw] 111) :=
  (B [zbz,zz,zh,zA,zb,zw] 111 (C (B [zk,zbz,zz,zh,zA,zw] 116 (C (L [zeT,zk,zz,zh,zA,zw] 123) (C (B [zH,zbz,zz,zh,zA,zw] 119 (C (L [zM,zH,zbz,zz,zh,zA,zw] 150) (C (L [zfP,zH,zbz,zz,zh] 122) (C (L [zbS,zH,zbz,zz,zA,zw] 130) (C (B [zeT,zH,zz,zh,zA,zw] 126 (C (L [zgI,zeT,zH,zz,zA] 129) Z)) (C (B [zbJ,zbz,zz,zh,zA,zw] 124 (C (L [zM,zbJ,zbz,zz,zh,zA,zw] 155) (C (L [zfP,zbJ,zbz,zz,zh] 127) (C (L [zbS,zbJ,zbz,zz,zA,zw] 135) Z)))) Z)))))) Z))) Z))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha321 : Safe (S [zz,zh,zA,zb,zw,zac,za] 109) :=
  (B [zz,zh,zA,zb,zw,zac,za] 109 (C ha322 (C (B [zaQ,zz,zh,zA,zb,zac] 111 (C (B [zk,zaQ,zz,zh,zA,zac] 116 (C (L [zfQ,zk,zaQ,zz,zh,zA] 131) (C (B [zH,zaQ,zz,zh,zA,zac] 119 (C (L [zfQ,zH,zaQ,zz,zh,zA] 134) Z)) Z))) Z)) (C (B [zk,zz,zh,zA,zw,zac,za] 114 (C (L [zH,zz,zh,zA,zw,zac,za] 117) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha317 : Safe (S [zh,zq,zA,zb,zw,zac,za] 108) :=
  (B [zh,zq,zA,zb,zw,zac,za] 108 (C (L [zbz,zh,zq,zA,zb,zw] 110) (C (L [zaQ,zh,zq,zA,zb,zac] 110) (C (L [zk,zh,zq,zA,zw,zac,za] 113) (C ha321 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha313 : Safe (S [zq,zd,zA,zb,zw,zac,za] 107) :=
  (B [zq,zd,zA,zb,zw,zac,za] 107 (C (L [zbz,zq,zd,zA,zb,zw] 109) (C (L [zaQ,zq,zd,zA,zb,zac] 109) (C (L [zk,zq,zd,zA,zw,zac,za] 112) (C ha317 (C (B [zz,zd,zA,zb,zw,zac,za] 108 (C (L [zbz,zz,zd,zA,zb,zw] 110) (C (L [zaQ,zz,zd,zA,zb,zac] 110) (C (L [zk,zz,zd,zA,zw,zac,za] 113) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha310 : Safe (S [zd,zA,zb,ze,zw,zac,za] 100) :=
  (B [zd,zA,zb,ze,zw,zac,za] 100 (C (L [zbz,zd,zA,zb,ze,zw] 102) (C (L [zaQ,zd,zA,zb,ze,zac] 102) (C ha313 (C (L [zk,zd,zA,ze,zw,zac,za] 105) (C (B [zh,zA,zb,ze,zw,zac,za] 101 (C (L [zbz,zh,zA,zb,ze,zw] 103) (C (L [zaQ,zh,zA,zb,ze,zac] 103) (C (L [zk,zh,zA,ze,zw,zac,za] 106) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha351 : Safe (S [zaD,zA,zb,ze,zw,za] 88) :=
  (B [zaD,zA,zb,ze,zw,za] 88 (C (B [zd,zaD,zA,zb,ze,zw,za] 107 (C (B [zaQ,zd,zaD,zA,zb,ze] 109 (C (L [zB,zaQ,zd,zaD,zA,ze] 118) Z)) (C (B [zk,zd,zaD,zA,ze,zw,za] 112 (C (L [zbO,zk,zd,zaD,zA,za] 113) (C (B [zp,zk,zaD,zA,ze,zw,za] 117 (C (L [zbO,zp,zk,zaD,zA,za] 118) (C (L [zH,zp,zaD,zA,ze,zw,za] 120) Z))) (C (L [zH,zd,zaD,zA,ze,zw,za] 115) Z)))) (C (L [zp,zaD,zA,zb,ze,zw,za] 112) Z)))) (C (L [zaQ,zaD,zA,zb,ze] 90) (C (B [zq,zaD,zA,zb,zw,za] 95 (C (L [zaQ,zq,zaD,zA,zb] 97) (C (L [zk,zq,zaD,zA,zw,za] 100) (C (B [zz,zaD,zA,zb,zw,za] 96 (C (L [zaQ,zz,zaD,zA,zb] 98) (C (L [zk,zz,zaD,zA,zw,za] 101) Z))) Z)))) (C (L [zk,zaD,zA,ze,zw,za] 93) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha309 : Safe (S [zA,zb,ze,zw,zac,za] 81) :=
  (B [zA,zb,ze,zw,zac,za] 81 (C ha310 (C ha351 (C (L [zbz,zA,zb,ze,zw] 83) (C (L [zaQ,zA,zb,ze,zac] 83) (C (B [zi,zA,zb,zw,zac,za] 86 (C (L [zbz,zi,zA,zb,zw] 88) (C (L [zaQ,zi,zA,zb,zac] 88) (C (L [zk,zi,zA,zw,zac,za] 91) Z)))) (C (L [zq,zA,zb,zw,zac,za] 88) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha278 : Safe (S [zb,zL,ze,zw,zac,za] 80) :=
  (B [zb,zL,ze,zw,zac,za] 80 (C (L [zd,zb,zL,ze,zw,zac,za] 99) (C (B [zaD,zb,zL,ze,zw,za] 87 (C (L [zd,zaD,zb,zL,ze,zw,za] 106) (C (L [zq,zaD,zb,zL,zw,za] 94) Z))) (C ha283 (C (L [zq,zb,zL,zw,zac,za] 87) (C ha309 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha379 : Safe (S [zb,zau,zL,ze,zw,za] 85) :=
  (B [zb,zau,zL,ze,zw,za] 85 (C (L [zaQ,zb,zau,zL,ze] 87) (C (B [zq,zb,zau,zL,zw,za] 92 (C (B [zaQ,zq,zb,zau,zL] 94 (C (L [zbk,zaQ,zq,zb,zL] 103) (C (L [zB,zaQ,zq,zau,zL] 103) Z))) (C (B [zk,zq,zau,zL,zw,za] 97 (C (L [zbk,zk,zq,zL,zw,za] 106) (C (L [zH,zq,zau,zL,zw,za] 100) Z))) Z))) (C (B [zaX,zb,zL,ze,zw,za] 88 (C (L [zbO,zaX,zb,zL,za] 89) (C (L [zB,zaX,zL,ze,zw,za] 97) (C (B [zbA,zb,zL,ze,zw,za] 93 (C (B [zbO,zbA,zb,zL,za] 94 (C (B [zB,zbO,zbA,zL,za] 103 Z) Z)) (C (L [zdo,zbA,zb,zL,za] 96) (C (B [zB,zbA,zL,ze,zw,za] 102 (C (L [zdo,zB,zbA,zL,za] 105) Z)) Z)))) Z)))) (C (L [zk,zau,zL,ze,zw,za] 90) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha419 : Safe (S [zl,zau,zL,zw,za] 74) :=
  (B [zl,zau,zL,zw,za] 74 (C (B [zd,zl,zau,zL,zw,za] 93 (C (L [zaQ,zd,zl,zau,zL] 95) (C (B [zaX,zd,zl,zL,zw,za] 96 (C (B [zp,zaX,zl,zL,zw,za] 101 (C (B [zbA,zp,zl,zL,zw,za] 106 (C (L [zgJ,zbA,zp,zl,za] 107) (C (L [zaB,zbA,zp,zL,zw] 108) Z))) Z)) (C (B [zbA,zd,zl,zL,zw,za] 101 Z) Z))) (C (B [zh,zl,zau,zL,zw,za] 94 (C (L [zaQ,zh,zl,zau,zL] 96) Z)) Z)))) (C (L [zaQ,zl,zau,zL] 76) (C (B [zaX,zl,zL,zw,za] 77 (C (L [zaQ,zaX,zl,zL] 79) (C (L [zbH,zl,zL,zw,za] 78) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha406 : Safe (S [zi,zau,zL,zw,za] 73) :=
  (B [zi,zau,zL,zw,za] 73 (C (B [zd,zi,zau,zL,zw,za] 92 (C (L [zaQ,zd,zi,zau,zL] 94) (C (B [zaX,zd,zi,zL,zw,za] 95 (C (L [zaQ,zaX,zd,zi,zL] 97) (C (B [zh,zaX,zi,zL,zw,za] 96 (C (L [zaQ,zh,zaX,zi,zL] 98) (C (B [zbH,zh,zi,zL,zw,za] 97 Z) Z))) (C (B [zbH,zd,zi,zL,zw,za] 96 (C (L [zaQ,zbH,zd,zi,zL] 98) Z)) Z)))) (C (L [zh,zi,zau,zL,zw,za] 93) Z)))) (C (L [zaQ,zi,zau,zL] 75) (C (L [zaX,zi,zL,zw,za] 76) (C ha419 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha435 : Safe (S [zA,zau,ze,zw,za] 69) :=
  (B [zA,zau,ze,zw,za] 69 (C (B [zd,zA,zau,ze,zw,za] 88 (C (L [zbO,zd,zA,zau,za] 89) (C (L [zbk,zd,zA,ze,zw,za] 97) (C (B [zp,zA,zau,ze,zw,za] 93 (C (L [zbO,zp,zA,zau,za] 94) (C (L [zbk,zp,zA,ze,zw,za] 102) Z))) Z)))) (C (L [zaQ,zA,zau,ze] 71) (C (B [zq,zA,zau,zw,za] 76 (C (L [zaQ,zq,zA,zau] 78) (C (B [zz,zA,zau,zw,za] 77 (C (L [zaQ,zz,zA,zau] 79) Z)) Z))) (C (B [zaX,zA,ze,zw,za] 72 (C (L [zaQ,zaX,zA,ze] 74) (C (B [zbH,zA,ze,zw,za] 73 (C (L [zbO,zbH,zA,za] 74) Z)) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha378 : Safe (S [zau,zL,ze,zw,za] 68) :=
  (B [zau,zL,ze,zw,za] 68 (C ha379 (C (B [zd,zau,zL,ze,zw,za] 87 (C (L [zq,zd,zau,zL,zw,za] 94) (C (B [zaX,zd,zL,ze,zw,za] 90 (C (L [zaQ,zaX,zd,zL,ze] 92) (C (L [zq,zaX,zd,zL,zw,za] 97) (C (L [zh,zaX,zL,ze,zw,za] 91) (C (L [zbH,zd,zL,ze,zw,za] 91) Z))))) (C (L [zh,zau,zL,ze,zw,za] 88) Z)))) (C ha406 (C (L [zq,zau,zL,zw,za] 75) (C ha435 (C (L [zaX,zL,ze,zw,za] 71) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha454 : Safe (S [zA,ze,zw,zac,za] 64) :=
  (B [zA,ze,zw,zac,za] 64 (C (L [zd,zA,ze,zw,zac,za] 83) (C (L [zaD,zA,ze,zw,za] 71) (C (B [zi,zA,zw,zac,za] 69 (C (L [zd,zi,zA,zw,zac,za] 88) (C (B [zaD,zi,zA,zw,za] 76 (C (L [zd,zaD,zi,zA,zw,za] 95) (C (B [zl,zaD,zA,zw,za] 77 (C (B [zd,zl,zaD,zA,zw,za] 96 (C (L [zaQ,zd,zl,zaD,zA] 98) (C (B [zh,zl,zaD,zA,zw,za] 97 (C (L [zaQ,zh,zl,zaD,zA] 99) Z)) Z))) (C (L [zaQ,zl,zaD,zA] 79) Z))) Z))) (C (B [zl,zA,zw,zac,za] 70 (C (L [zd,zl,zA,zw,zac,za] 89) Z)) Z)))) (C (L [zq,zA,zw,zac,za] 71) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha277 : Safe (S [zL,ze,zw,zac,za] 63) :=
  (B [zL,ze,zw,zac,za] 63 (C ha278 (C (L [zd,zL,ze,zw,zac,za] 82) (C ha378 (C (L [zaD,zL,ze,zw,za] 70) (C (L [zi,zL,zw,zac,za] 68) (C ha454 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha471 : Safe (S [zb,zau,ze,zw,zaa,za] 80) :=
  (B [zb,zau,ze,zw,zaa,za] 80 (C (L [zd,zb,zau,ze,zw,zaa,za] 99) (C (B [zi,zb,zau,zw,zaa,za] 85 (C (L [zd,zi,zb,zau,zw,zaa,za] 104) (C (L [zaX,zi,zb,zw,zaa,za] 88) (C (B [zl,zb,zau,zw,zaa,za] 86 (C (B [zd,zl,zb,zau,zw,zaa,za] 105 (C (L [zgK,zd,zl,zb,zau,zw] 107) (C (L [zaQ,zd,zl,zb,zau,zaa] 107) (C (L [zaX,zd,zl,zb,zw,zaa,za] 108) (C (L [zh,zl,zb,zau,zw,zaa,za] 106) Z))))) (C (L [zaX,zl,zb,zw,zaa,za] 89) Z))) Z)))) (C (L [zaX,zb,ze,zw,zaa,za] 83) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha470 : Safe (S [zau,ze,zw,zaa,za] 63) :=
  (B [zau,ze,zw,zaa,za] 63 (C ha471 (C (L [zd,zau,ze,zw,zaa,za] 82) (C (L [zi,zau,zw,zaa,za] 68) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha275 : Safe (S [ze,zw,zac,zaa,za] 58) :=
  (B [ze,zw,zac,zaa,za] 58 (C (L [zb,ze,zw,zac,zaa,za] 75) (C ha277 (C ha470 (C (L [zaD,ze,zw,zaa,za] 65) (C (L [zi,zw,zac,zaa,za] 63) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha274 : Safe (S [zw,zac,zaa,za] 45) :=
  (B [zw,zac,zaa,za] 45 (C ha275 (C (L [zL,zw,zac,za] 50) (C (L [zaf,zw,zaa,za] 48) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha272 : Safe (S [zac,zaa,zP,za] 44) :=
  (B [zac,zaa,zP,za] 44 (C (L [ze,zac,zaa,zP,za] 57) (C ha274 (C (L [zaf,zaa,zP,za] 47) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha540 : Safe (S [zbF,zB,zd,zan,zi,zA,za] 137) :=
  (B [zbF,zB,zd,zan,zi,zA,za] 137 (C (L [zM,zbF,zB,zd,zan,zi,zA,za] 168) (C (B [zbL,zbF,zB,zd,zi,zA,za] 148 (C (L [zM,zbL,zbF,zB,zd,zi,zA,za] 179) (C (B [zce,zbL,zB,zd,zi,zA,za] 151 (C (B [zM,zce,zbL,zB,zd,zi,zA,za] 182 Z) Z)) Z))) (C (B [zad,zbF,zd,zan,zi,zA,za] 140 (C (B [zM,zad,zbF,zd,zan,zi,zA,za] 171 Z) (C (B [zbL,zad,zbF,zd,zi,zA,za] 151 (C (B [zM,zbL,zad,zbF,zd,zi,zA,za] 182 (C (L [zdG,zM,zbL,zad,zbF,zd,zi] 192) Z)) (C (B [zce,zbL,zad,zd,zi,zA,za] 154 (C (L [zdG,zce,zbL,zad,zd,zi] 164) Z)) Z))) (C (B [zce,zad,zd,zan,zi,zA,za] 143 (C (B [zM,zce,zad,zd,zan,zi,zA,za] 174 (C (L [zfR,zM,zce,zad,zd,zi,zA,za] 189) Z)) Z)) Z)))) (C (B [zce,zB,zd,zan,zi,zA,za] 140 (C (L [zM,zce,zB,zd,zan,zi,zA,za] 171) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha538 : Safe (S [zB,zbi,zd,zan,zi,zA,za] 132) :=
  (B [zB,zbi,zd,zan,zi,zA,za] 132 (C (L [zbL,zB,zbi,zd,zi,zA,za] 143) (C ha540 (C (B [zad,zbi,zd,zan,zi,zA,za] 135 (C (L [zM,zad,zbi,zd,zan,zi,zA,za] 166) (C (B [zbL,zad,zbi,zd,zi,zA,za] 146 (C (L [zM,zbL,zad,zbi,zd,zi,zA,za] 177) Z)) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha537 : Safe (S [zbi,zd,zan,zi,zA,zb,za] 123) :=
  (B [zbi,zd,zan,zi,zA,zb,za] 123 (C ha538 (C (B [zdb,zbi,zd,zi,zA,zb,za] 130 (C (L [zM,zdb,zbi,zd,zi,zA,zb,za] 161) Z)) (C (B [zbF,zd,zan,zi,zA,zb,za] 128 (C (L [zbL,zbF,zd,zi,zA,zb,za] 139) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha531 : Safe (S [zaG,zd,zan,zi,zA,zb,za] 120) :=
  (B [zaG,zd,zan,zi,zA,zb,za] 120 (C (L [zB,zaG,zd,zan,zi,zA,za] 129) (C (L [zdb,zaG,zd,zi,zA,zb,za] 127) (C (B [zp,zaG,zan,zi,zA,zb,za] 125 (C (L [zB,zp,zaG,zan,zi,zA,za] 134) (C (L [zdb,zp,zaG,zi,zA,zb,za] 132) Z))) (C ha537 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha528 : Safe (S [zd,zY,zan,zi,zA,zb,za] 119) :=
  (B [zd,zY,zan,zi,zA,zb,za] 119 (C (L [zk,zd,zY,zan,zi,zA,za] 124) (C (L [zbn,zd,zY,zi,zA,zb,za] 122) (C ha531 (C (B [zh,zY,zan,zi,zA,zb,za] 120 (C (B [zk,zh,zY,zan,zi,zA,za] 125 (C (L [zdb,zk,zh,zY,zi,zA,za] 132) (C (L [zH,zh,zY,zan,zi,zA,za] 128) Z))) (C (B [zbn,zh,zY,zi,zA,zb,za] 123 (C (L [zB,zbn,zh,zY,zi,zA,za] 132) Z)) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha583 : Safe (S [zbF,zB,zl,zan,zA,za] 119) :=
  (B [zbF,zB,zl,zan,zA,za] 119 (C (L [zM,zbF,zB,zl,zan,zA,za] 150) (C (B [zbL,zbF,zB,zl,zA,za] 130 (C (L [zM,zbL,zbF,zB,zl,zA,za] 161) (C (B [zce,zbL,zB,zl,zA,za] 133 (C (L [zM,zce,zbL,zB,zl,zA,za] 164) Z)) Z))) (C (B [zaB,zbF,zB,zan,zA] 121 (C (L [zM,zaB,zbF,zB,zan,zA] 152) (C (B [zbL,zaB,zbF,zB,zA] 132 Z) (C (L [zce,zaB,zB,zan,zA] 124) Z)))) (C (B [zad,zbF,zl,zan,zA,za] 122 (C (B [zM,zad,zbF,zl,zan,zA,za] 153 Z) (C (B [zbL,zad,zbF,zl,zA,za] 133 (C (B [zM,zbL,zad,zbF,zl,zA,za] 164 (C (L [zdG,zM,zbL,zad,zbF,zl] 174) Z)) (C (B [zce,zbL,zad,zl,zA,za] 136 (C (L [zdG,zce,zbL,zad,zl] 146) Z)) Z))) (C (B [zce,zad,zl,zan,zA,za] 125 (C (B [zM,zce,zad,zl,zan,zA,za] 156 (C (L [zfR,zM,zce,zad,zl,zA,za] 171) Z)) Z)) Z)))) (C (L [zce,zB,zl,zan,zA,za] 122) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha580 : Safe (S [zB,zbi,zl,zan,zA,za] 114) :=
  (B [zB,zbi,zl,zan,zA,za] 114 (C (L [zbL,zB,zbi,zl,zA,za] 125) (C (L [zaB,zB,zbi,zan,zA] 116) (C ha583 (C (B [zad,zbi,zl,zan,zA,za] 117 (C (L [zM,zad,zbi,zl,zan,zA,za] 148) (C (L [zbL,zad,zbi,zl,zA,za] 128) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha579 : Safe (S [zbi,zl,zan,zA,zb,za] 105) :=
  (B [zbi,zl,zan,zA,zb,za] 105 (C ha580 (C (B [zdb,zbi,zl,zA,zb,za] 112 (C (L [zM,zdb,zbi,zl,zA,zb,za] 143) (C (L [zaB,zdb,zbi,zA,zb] 114) Z))) (C (L [zaB,zbi,zan,zA,zb] 107) (C (B [zbF,zl,zan,zA,zb,za] 110 (C (L [zbL,zbF,zl,zA,zb,za] 121) (C (L [zaB,zbF,zan,zA,zb] 112) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha576 : Safe (S [zaG,zl,zan,zA,zb,za] 102) :=
  (B [zaG,zl,zan,zA,zb,za] 102 (C (L [zB,zaG,zl,zan,zA,za] 111) (C (L [zdb,zaG,zl,zA,zb,za] 109) (C ha579 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha573 : Safe (S [zl,zY,zan,zA,zb,za] 101) :=
  (B [zl,zY,zan,zA,zb,za] 101 (C (L [zk,zl,zY,zan,zA,za] 106) (C (L [zbn,zl,zY,zA,zb,za] 104) (C ha576 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha527 : Safe (S [zY,zan,zi,zA,zb,za] 100) :=
  (B [zY,zan,zi,zA,zb,za] 100 (C ha528 (C (L [zk,zY,zan,zi,zA,za] 105) (C ha573 (C (L [zbn,zY,zi,zA,zb,za] 103) (C (B [zaG,zan,zi,zA,zb,za] 101 (C (L [zk,zaG,zan,zi,zA,za] 106) (C (L [zbn,zaG,zi,zA,zb,za] 104) (C (L [zbi,zan,zi,zA,zb,za] 104) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha621 : Safe (S [zd,zl,zan,zA,zb,zD,za] 115) :=
  (B [zd,zl,zan,zA,zb,zD,za] 115 (C (B [zaL,zd,zl,zan,zA,zb,za] 122 (C (L [zk,zaL,zd,zl,zan,zA,za] 127) (C (L [zbn,zaL,zd,zl,zA,zb,za] 125) Z))) (C (L [zk,zd,zl,zan,zA,zD,za] 120) (C (L [zbn,zd,zl,zA,zb,zD,za] 118) (C (B [zh,zl,zan,zA,zb,zD,za] 116 (C (B [zaL,zh,zl,zan,zA,zb,za] 123 (C (B [zk,zaL,zh,zl,zan,zA,za] 128 (C (L [zdb,zk,zaL,zh,zl,zA,za] 135) (C (L [zH,zaL,zh,zl,zan,zA,za] 131) Z))) (C (B [zbn,zaL,zh,zl,zA,zb,za] 126 (C (L [zB,zbn,zaL,zh,zl,zA,za] 135) Z)) Z))) (C (L [zk,zh,zl,zan,zA,zD,za] 121) (C (B [zbn,zh,zl,zA,zb,zD,za] 119 (C (L [zk,zbn,zh,zl,zA,zD,za] 124) Z)) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha620 : Safe (S [zl,zan,zA,zb,zD,za] 96) :=
  (B [zl,zan,zA,zb,zD,za] 96 (C ha621 (C (L [zaL,zl,zan,zA,zb,za] 103) (C (L [zbn,zl,zA,zb,zD,za] 99) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha521 : Safe (S [zan,zi,zA,zb,zD,za] 95) :=
  (B [zan,zi,zA,zb,zD,za] 95 (C (B [zd,zan,zi,zA,zb,zD,za] 114 (C (L [zaL,zd,zan,zi,zA,zb,za] 121) (C (L [zk,zd,zan,zi,zA,zD,za] 119) (C (L [zbn,zd,zi,zA,zb,zD,za] 117) (C (L [zh,zan,zi,zA,zb,zD,za] 115) Z))))) (C ha527 (C (L [zaL,zan,zi,zA,zb,za] 102) (C ha620 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha639 : Safe (S [zY,zi,zA,zb,zaw,za] 95) :=
  (B [zY,zi,zA,zb,zaw,za] 95 (C (B [zd,zY,zi,zA,zb,zaw,za] 114 (C (L [zk,zd,zY,zi,zA,zaw,za] 119) (C (B [zaG,zd,zi,zA,zb,zaw,za] 115 (C (L [zk,zaG,zd,zi,zA,zaw,za] 120) (C (L [zh,zaG,zi,zA,zb,zaw,za] 116) (C (L [zbi,zd,zi,zA,zb,zaw,za] 118) Z)))) (C (L [zh,zY,zi,zA,zb,zaw,za] 115) Z)))) (C (B [zl,zY,zA,zb,zaw,za] 96 (C (B [zd,zl,zY,zA,zb,zaw,za] 115 (C (L [zk,zd,zl,zY,zA,zaw,za] 120) (C (B [zaG,zd,zl,zA,zb,zaw,za] 116 (C (B [zk,zaG,zd,zl,zA,zaw,za] 121 (C (L [zp,zk,zaG,zl,zA,zaw,za] 126) (C (L [zbi,zk,zd,zl,zA,zaw,za] 124) Z))) (C (L [zp,zaG,zl,zA,zb,zaw,za] 121) (C (L [zbi,zd,zl,zA,zb,zaw,za] 119) Z)))) (C (B [zh,zl,zY,zA,zb,zaw,za] 116 (C (L [zk,zh,zl,zY,zA,zaw,za] 121) Z)) Z)))) (C (L [zaG,zl,zA,zb,zaw,za] 97) Z))) (C (L [zaG,zi,zA,zb,zaw,za] 96) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha519 : Safe (S [zi,zA,zb,zD,zaw,za] 90) :=
  (B [zi,zA,zb,zD,zaw,za] 90 (C (L [zd,zi,zA,zb,zD,zaw,za] 109) (C ha521 (C ha639 (C (L [zaL,zi,zA,zb,zaw,za] 97) (C (B [zl,zA,zb,zD,zaw,za] 91 (C (L [zd,zl,zA,zb,zD,zaw,za] 110) (C (L [zaL,zl,zA,zb,zaw,za] 98) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha672 : Safe (S [zaG,zd,zan,zA,zb,ze,za] 115) :=
  (B [zaG,zd,zan,zA,zb,ze,za] 115 (C (B [zq,zaG,zd,zan,zA,zb,za] 122 (C (L [zk,zq,zaG,zd,zan,zA,za] 127) (C (L [zbn,zq,zaG,zd,zA,zb,za] 125) (C (B [zh,zq,zaG,zan,zA,zb,za] 123 (C (L [zk,zh,zq,zaG,zan,zA,za] 128) (C (L [zbn,zh,zq,zaG,zA,zb,za] 126) (C (L [zbi,zh,zq,zan,zA,zb,za] 126) (C (L [zz,zh,zaG,zan,zA,zb,za] 124) Z))))) (C (L [zz,zaG,zd,zan,zA,zb,za] 123) Z))))) (C (L [zk,zaG,zd,zan,zA,ze,za] 120) (C (L [zbn,zaG,zd,zA,zb,ze,za] 118) (C (L [zh,zaG,zan,zA,zb,ze,za] 116) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha669 : Safe (S [zd,zY,zan,zA,zb,ze,za] 114) :=
  (B [zd,zY,zan,zA,zb,ze,za] 114 (C (L [zq,zd,zY,zan,zA,zb,za] 121) (C (L [zbn,zd,zY,zA,zb,ze,za] 117) (C ha672 (C (L [zh,zY,zan,zA,zb,ze,za] 115) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha668 : Safe (S [zY,zan,zA,zb,ze,za] 95) :=
  (B [zY,zan,zA,zb,ze,za] 95 (C ha669 (C (L [zq,zY,zan,zA,zb,za] 102) (C (L [zaG,zan,zA,zb,ze,za] 96) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha665 : Safe (S [zan,zA,zb,zD,ze,za] 90) :=
  (B [zan,zA,zb,zD,ze,za] 90 (C (L [zd,zan,zA,zb,zD,ze,za] 109) (C (L [zq,zan,zA,zb,zD,za] 97) (C ha668 (C (L [zaL,zan,zA,zb,ze,za] 97) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha517 : Safe (S [zA,zb,zD,zaw,ze,za] 85) :=
  (B [zA,zb,zD,zaw,ze,za] 85 (C (L [zd,zA,zb,zD,zaw,ze,za] 104) (C ha519 (C (L [zq,zA,zb,zD,zaw,za] 92) (C ha665 (C (B [zY,zA,zb,zaw,ze,za] 90 (C (L [zd,zY,zA,zb,zaw,ze,za] 109) (C (L [zq,zY,zA,zb,zaw,za] 97) (C (L [zaG,zA,zb,zaw,ze,za] 91) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha502 : Safe (S [zb,zL,zD,zaw,ze,za] 84) :=
  (B [zb,zL,zD,zaw,ze,za] 84 (C (L [zd,zb,zL,zD,zaw,ze,za] 103) (C (B [zi,zb,zL,zD,zaw,za] 89 (C (L [zd,zi,zb,zL,zD,zaw,za] 108) (C (B [zan,zi,zb,zL,zD,za] 94 (C (L [zd,zan,zi,zb,zL,zD,za] 113) (C (B [zY,zan,zi,zb,zL,za] 99 (C (L [zd,zY,zan,zi,zb,zL,za] 118) (C (L [zl,zY,zan,zb,zL,za] 100) (C (L [zaG,zan,zi,zb,zL,za] 100) Z)))) (C (L [zl,zan,zb,zL,zD,za] 95) Z)))) (C (L [zY,zi,zb,zL,zaw,za] 94) (C (L [zl,zb,zL,zD,zaw,za] 90) Z))))) (C (L [zan,zb,zL,zD,ze,za] 89) (C (L [zY,zb,zL,zaw,ze,za] 89) (C ha517 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha702 : Safe (S [zan,zi,zb,zJ,zL,za] 97) :=
  (B [zan,zi,zb,zJ,zL,za] 97 (C (B [zd,zan,zi,zb,zJ,zL,za] 116 (C (L [zk,zd,zan,zi,zJ,zL,za] 121) (C (B [zbn,zd,zi,zb,zJ,zL,za] 119 (C (B [zk,zbn,zd,zi,zJ,zL,za] 124 (C (L [zcj,zk,zbn,zd,zi,zL,za] 133) (C (B [zp,zk,zbn,zi,zJ,zL,za] 129 (C (L [zcj,zp,zk,zbn,zi,zL,za] 138) (C (B [zH,zp,zbn,zi,zJ,zL,za] 132 (C (L [zcj,zH,zp,zbn,zi,zL,za] 141) Z)) Z))) (C (L [zH,zbn,zd,zi,zJ,zL,za] 127) Z)))) (C (L [zp,zbn,zi,zb,zJ,zL,za] 124) Z))) (C (L [zp,zan,zi,zb,zJ,zL,za] 121) Z)))) (C (L [zk,zan,zi,zJ,zL,za] 102) (C (B [zl,zan,zb,zJ,zL,za] 98 (C (L [zk,zl,zan,zJ,zL,za] 103) (C (B [zbn,zl,zb,zJ,zL,za] 101 (C (B [zk,zbn,zl,zJ,zL,za] 106 (C (L [zcj,zk,zbn,zl,zL,za] 115) (C (L [zH,zbn,zl,zJ,zL,za] 109) Z))) Z)) Z))) (C (L [zbn,zi,zb,zJ,zL,za] 100) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha698 : Safe (S [zi,zb,zJ,zL,zaw,za] 92) :=
  (B [zi,zb,zJ,zL,zaw,za] 92 (C (B [zd,zi,zb,zJ,zL,zaw,za] 111 (C (L [zk,zd,zi,zJ,zL,zaw,za] 116) (C (L [zh,zi,zb,zJ,zL,zaw,za] 112) Z))) (C ha702 (C (B [zl,zb,zJ,zL,zaw,za] 93 (C (B [zd,zl,zb,zJ,zL,zaw,za] 112 (C (L [zk,zd,zl,zJ,zL,zaw,za] 117) (C (B [zh,zl,zb,zJ,zL,zaw,za] 113 (C (B [zk,zh,zl,zJ,zL,zaw,za] 118 (C (L [zcj,zk,zh,zl,zL,zaw,za] 127) (C (L [zH,zh,zl,zJ,zL,zaw,za] 121) Z))) Z)) Z))) (C (L [zk,zl,zJ,zL,zaw,za] 98) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha742 : Safe (S [zA,zb,zJ,zaw,ze,za] 88) :=
  (B [zA,zb,zJ,zaw,ze,za] 88 (C (B [zd,zA,zb,zJ,zaw,ze,za] 107 (C (L [zcj,zd,zA,zb,zaw,ze,za] 116) (C (B [zk,zd,zA,zJ,zaw,ze,za] 112 (C (L [zM,zk,zd,zA,zJ,zaw,ze,za] 143) (C (L [zgL,zk,zd,zA,zJ,ze] 122) (C (B [zfS,zk,zd,zA,zJ,za] 113 (C (B [zM,zfS,zk,zd,zA,zJ,za] 144 Z) Z)) Z)))) (C (L [zB,zd,zA,zJ,zaw,ze,za] 116) (C (B [zp,zA,zb,zJ,zaw,ze,za] 112 (C (L [zcj,zp,zA,zb,zaw,ze,za] 121) (C (L [zB,zp,zA,zJ,zaw,ze,za] 121) Z))) Z))))) (C (B [zq,zA,zb,zJ,zaw,za] 95 (C (L [zk,zq,zA,zJ,zaw,za] 100) (C (B [zz,zA,zb,zJ,zaw,za] 96 (C (B [zk,zz,zA,zJ,zaw,za] 101 Z) Z)) Z))) (C (L [zk,zA,zJ,zaw,ze,za] 93) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha696 : Safe (S [zb,zJ,zL,zaw,ze,za] 87) :=
  (B [zb,zJ,zL,zaw,ze,za] 87 (C (L [zd,zb,zJ,zL,zaw,ze,za] 106) (C ha698 (C (L [zq,zb,zJ,zL,zaw,za] 94) (C (B [zan,zb,zJ,zL,ze,za] 92 (C (B [zd,zan,zb,zJ,zL,ze,za] 111 (C (B [zq,zd,zan,zb,zJ,zL,za] 118 (C (L [zk,zq,zd,zan,zJ,zL,za] 123) (C (L [zbn,zq,zd,zb,zJ,zL,za] 121) (C (L [zh,zq,zan,zb,zJ,zL,za] 119) (C (L [zz,zd,zan,zb,zJ,zL,za] 119) Z))))) (C (L [zbn,zd,zb,zJ,zL,ze,za] 114) (C (L [zh,zan,zb,zJ,zL,ze,za] 112) Z)))) (C (L [zq,zan,zb,zJ,zL,za] 99) Z))) (C ha742 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha767 : Safe (S [zi,zA,zJ,zaw,za] 76) :=
  (B [zi,zA,zJ,zaw,za] 76 (C (L [zd,zi,zA,zJ,zaw,za] 95) (C (B [zan,zi,zA,zJ,za] 81 (C (B [zd,zan,zi,zA,zJ,za] 100 (C (L [zbn,zd,zi,zA,zJ,za] 103) (C (B [zh,zan,zi,zA,zJ,za] 101 (C (B [zbn,zh,zi,zA,zJ,za] 104 (C (L [zcj,zbn,zh,zi,zA,za] 113) Z)) Z)) Z))) (C (B [zl,zan,zA,zJ,za] 82 (C (L [zbn,zl,zA,zJ,za] 85) Z)) (C (L [zbn,zi,zA,zJ,za] 84) Z)))) (C (B [zl,zA,zJ,zaw,za] 77 (C (B [zd,zl,zA,zJ,zaw,za] 96 (C (B [zh,zl,zA,zJ,zaw,za] 97 Z) Z)) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha765 : Safe (S [zA,zJ,zaw,ze,za] 71) :=
  (B [zA,zJ,zaw,ze,za] 71 (C (L [zd,zA,zJ,zaw,ze,za] 90) (C ha767 (C (L [zq,zA,zJ,zaw,za] 78) (C (B [zan,zA,zJ,ze,za] 76 (C (B [zd,zan,zA,zJ,ze,za] 95 (C (L [zq,zd,zan,zA,zJ,za] 102) (C (L [zbn,zd,zA,zJ,ze,za] 98) (C (L [zh,zan,zA,zJ,ze,za] 96) Z)))) (C (L [zq,zan,zA,zJ,za] 83) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha695 : Safe (S [zJ,zL,zaw,ze,za] 70) :=
  (B [zJ,zL,zaw,ze,za] 70 (C ha696 (C (L [zd,zJ,zL,zaw,ze,za] 89) (C (B [zi,zJ,zL,zaw,za] 75 (C (L [zd,zi,zJ,zL,zaw,za] 94) (C (L [zan,zi,zJ,zL,za] 80) (C (L [zl,zJ,zL,zaw,za] 76) Z)))) (C (L [zan,zJ,zL,ze,za] 75) (C ha765 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha501 : Safe (S [zL,zD,zaw,ze,za] 67) :=
  (B [zL,zD,zaw,ze,za] 67 (C ha502 (C (L [zi,zL,zD,zaw,za] 72) (C (L [zan,zL,zD,ze,za] 72) (C ha695 (C (L [zY,zL,zaw,ze,za] 72) (C (B [zA,zD,zaw,ze,za] 68 (C (L [zd,zA,zD,zaw,ze,za] 87) (C (B [zi,zA,zD,zaw,za] 73 (C (L [zd,zi,zA,zD,zaw,za] 92) (C (B [zan,zi,zA,zD,za] 78 (C (L [zd,zan,zi,zA,zD,za] 97) (C (L [zY,zan,zi,zA,za] 83) (C (L [zl,zan,zA,zD,za] 79) Z)))) (C (L [zY,zi,zA,zaw,za] 78) (C (L [zl,zA,zD,zaw,za] 74) Z))))) (C (L [zan,zA,zD,ze,za] 73) (C (L [zY,zA,zaw,ze,za] 73) Z))))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha499 : Safe (S [zD,zaw,ze,zaa,za] 62) :=
  (B [zD,zaw,ze,zaa,za] 62 (C (L [zb,zD,zaw,ze,zaa,za] 79) (C ha501 (C (L [zi,zD,zaw,zaa,za] 67) (C (B [zJ,zaw,ze,zaa,za] 65 (C (B [zb,zJ,zaw,ze,zaa,za] 82 (C (L [zd,zb,zJ,zaw,ze,zaa,za] 101) (C (L [zi,zb,zJ,zaw,zaa,za] 87) (C (L [zan,zb,zJ,ze,zaa,za] 87) Z)))) (C (L [zi,zJ,zaw,zaa,za] 70) (C (L [zan,zJ,ze,zaa,za] 70) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha812 : Safe (S [zbB,zg,zv,zaa,za] 63) :=
  (B [zbB,zg,zv,zaa,za] 63 (C (B [zb,zbB,zg,zv,zaa,za] 80 (C (L [zd,zb,zbB,zg,zv,zaa,za] 99) (C (L [zK,zb,zbB,zg,zaa,za] 87) Z))) (C (L [zd,zbB,zg,zv,zaa,za] 82) (C (B [zL,zbB,zg,zv,za] 68 (C (B [zd,zL,zbB,zg,zv,za] 87 (C (B [zK,zd,zL,zbB,zg,za] 94 (C (L [zcE,zK,zd,zL,zg,za] 101) (C (B [zh,zK,zL,zbB,zg,za] 95 (C (L [zcE,zh,zK,zL,zg,za] 102) Z)) Z))) (C (L [zcE,zd,zL,zg,zv,za] 94) (C (L [zh,zL,zbB,zg,zv,za] 88) Z)))) (C (L [zK,zL,zbB,zg,za] 75) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha809 : Safe (S [zg,zaw,zv,zaa,za] 62) :=
  (B [zg,zaw,zv,zaa,za] 62 (C (L [zb,zg,zaw,zv,zaa,za] 79) (C (L [zL,zg,zaw,zv,za] 67) (C ha812 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha497 : Safe (S [zaw,ze,zv,zaa,za] 61) :=
  (B [zaw,ze,zv,zaa,za] 61 (C (L [zL,zaw,ze,zv,za] 66) (C ha499 (C ha809 (C (L [zbB,ze,zv,zaa,za] 62) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha844 : Safe (S [zL,zo,zg,zS,za] 65) :=
  (B [zL,zo,zg,zS,za] 65 (C (B [zb,zL,zo,zg,zS,za] 82 (C (L [zk,zL,zo,zg,zS,za] 87) Z)) (C (L [zd,zL,zo,zg,zS,za] 84) (C (B [zaO,zL,zo,zg,za] 73 (C (B [zd,zaO,zL,zo,zg,za] 92 (C (L [zbj,zd,zL,zo,zg,za] 97) (C (B [zh,zaO,zL,zo,zg,za] 93 (C (L [zO,zh,zaO,zL,zg,za] 102) (C (L [zbj,zh,zL,zo,zg,za] 98) Z))) Z))) Z)) (C (B [zA,zo,zg,zS,za] 66 (C (B [zd,zA,zo,zg,zS,za] 85 (C (L [zU,zd,zA,zo,zS,za] 96) (C (B [zO,zd,zA,zg,zS,za] 94 (C (L [zU,zO,zd,zA,zS,za] 105) (C (B [zp,zO,zA,zg,zS,za] 99 (C (L [zU,zp,zO,zA,zS,za] 110) Z)) Z))) (C (L [zp,zA,zo,zg,zS,za] 90) Z)))) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha837 : Safe (S [zo,zg,zaa,zS,za] 60) :=
  (B [zo,zg,zaa,zS,za] 60 (C (B [zb,zo,zg,zaa,zS,za] 77 (C (L [zd,zb,zo,zg,zaa,zS,za] 96) (C (B [zaO,zb,zo,zg,zaa,za] 85 (C (L [zd,zaO,zb,zo,zg,zaa,za] 104) Z)) Z))) (C (L [zd,zo,zg,zaa,zS,za] 79) (C (L [zaO,zo,zg,zaa,za] 68) (C ha844 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha829 : Safe (S [zg,zD,zaa,zS,za] 59) :=
  (B [zg,zD,zaa,zS,za] 59 (C (L [zb,zg,zD,zaa,zS,za] 76) (C (L [zaO,zg,zD,zaa,za] 67) (C (B [zL,zg,zD,zS,za] 64 (C (L [zb,zL,zg,zD,zS,za] 81) (C (L [zaO,zL,zg,zD,za] 72) (C (L [zJ,zL,zg,zS,za] 67) (C (L [zA,zg,zD,zS,za] 65) Z))))) (C ha837 (C (L [zJ,zg,zaa,zS,za] 62) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha827 : Safe (S [zD,ze,zaa,zS,za] 58) :=
  (B [zD,ze,zaa,zS,za] 58 (C (L [zL,zD,ze,zS,za] 63) (C ha829 (C (L [zo,ze,zaa,zS,za] 59) (C (L [zJ,ze,zaa,zS,za] 61) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha496 : Safe (S [ze,zv,zaa,zS,za] 57) :=
  (B [ze,zv,zaa,zS,za] 57 (C ha497 (C ha827 (C (L [zg,zv,zaa,zS,za] 58) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha495 : Safe (S [zv,zaa,zS,za] 44) :=
  (B [zv,zaa,zS,za] 44 (C ha496 (C (B [zaw,zv,zaa,za] 48 (C (L [zD,zaw,zaa,za] 49) (C (L [zbB,zv,zaa,za] 49) Z))) (C (L [zD,zaa,zS,za] 45) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha492 : Safe (S [zw,zaa,zS,za] 43) :=
  (B [zw,zaa,zS,za] 43 (C (L [ze,zw,zaa,zS,za] 56) (C (L [zaw,zw,zaa,za] 47) (C ha495 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha270 : Safe (S [zaa,zP,zS,za] 42) :=
  (B [zaa,zP,zS,za] 42 (C (L [ze,zaa,zP,zS,za] 55) (C ha272 (C (L [zaw,zaa,zP,za] 46) (C ha492 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha887 : Safe (S [zbq,zo,zaK,ze,za] 67) :=
  (B [zbq,zo,zaK,ze,za] 67 (C (B [zb,zbq,zo,zaK,ze,za] 84 (C (L [zd,zb,zbq,zo,zaK,ze,za] 103) (C (B [zi,zb,zbq,zo,zaK,za] 89 (C (L [zd,zi,zb,zbq,zo,zaK,za] 108) (C (B [zl,zb,zbq,zo,zaK,za] 90 (C (B [zd,zl,zb,zbq,zo,zaK,za] 109 (C (L [zk,zd,zl,zbq,zo,zaK,za] 114) (C (B [zh,zl,zb,zbq,zo,zaK,za] 110 (C (L [zO,zh,zl,zb,zbq,zaK,za] 119) (C (L [zk,zh,zl,zbq,zo,zaK,za] 115) Z))) Z))) Z)) Z))) (C (L [zq,zb,zbq,zo,zaK,za] 91) Z)))) (C (L [zd,zbq,zo,zaK,ze,za] 86) (C (L [zi,zbq,zo,zaK,za] 72) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha884 : Safe (S [zo,zaf,zaK,ze,za] 66) :=
  (B [zo,zaf,zaK,ze,za] 66 (C (L [zb,zo,zaf,zaK,ze,za] 83) (C (L [zi,zo,zaf,zaK,za] 71) (C ha887 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha882 : Safe (S [zaf,zD,zaK,ze,za] 65) :=
  (B [zaf,zD,zaK,ze,za] 65 (C (L [zb,zaf,zD,zaK,ze,za] 82) (C ha884 (C (L [zJ,zaf,zaK,ze,za] 68) (C (L [zbq,zD,zaK,ze,za] 66) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha906 : Safe (S [zaf,zg,zD,zaK,za] 66) :=
  (B [zaf,zg,zD,zaK,za] 66 (C (B [zb,zaf,zg,zD,zaK,za] 83 (C (L [zd,zb,zaf,zg,zD,zaK,za] 102) (C (B [zY,zb,zaf,zg,zaK,za] 88 (C (L [zd,zY,zb,zaf,zg,zaK,za] 107) (C (L [zaG,zb,zaf,zg,zaK,za] 89) Z))) Z))) (C (L [zd,zaf,zg,zD,zaK,za] 85) (C (B [zJ,zaf,zg,zaK,za] 69 (C (B [zb,zJ,zaf,zg,zaK,za] 86 (C (B [zk,zJ,zaf,zg,zaK,za] 91 (C (L [zU,zk,zJ,zaf,zaK,za] 102) (C (L [zH,zJ,zaf,zg,zaK,za] 94) Z))) Z)) (C (L [zd,zJ,zaf,zg,zaK,za] 88) Z))) (C (L [zY,zaf,zg,zaK,za] 71) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha921 : Safe (S [zab,zg,zD,zac,za] 64) :=
  (B [zab,zg,zD,zac,za] 64 (C (B [zd,zab,zg,zD,zac,za] 83 (C (L [zbz,zd,zab,zg,zD] 85) (C (L [zaL,zd,zab,zg,zac,za] 90) (C (B [zh,zab,zg,zD,zac,za] 84 (C (L [zbz,zh,zab,zg,zD] 86) (C (B [zaL,zh,zab,zg,zac,za] 91 (C (L [zbz,zaL,zh,zab,zg] 93) Z)) Z))) Z)))) (C (B [zaD,zab,zg,zD,za] 71 (C (B [zd,zaD,zab,zg,zD,za] 90 (C (L [zU,zd,zaD,zab,zD,za] 101) (C (L [zp,zaD,zab,zg,zD,za] 95) Z))) (C (L [zaL,zaD,zab,zg,za] 78) Z))) (C (L [zbz,zab,zg,zD] 66) (C (B [zY,zab,zg,zac,za] 69 (C (B [zd,zY,zab,zg,zac,za] 88 (C (B [zbz,zd,zY,zab,zg] 90 (C (L [zU,zbz,zd,zY,zab] 101) (C (B [zp,zbz,zY,zab,zg] 95 (C (L [zeT,zp,zY,zab,zg] 102) Z)) Z))) (C (L [zp,zY,zab,zg,zac,za] 93) Z))) (C (L [zbz,zY,zab,zg] 71) (C (B [zaG,zab,zg,zac,za] 70 (C (L [zbz,zaG,zab,zg] 72) (C (L [zbi,zab,zg,zac,za] 73) Z))) Z)))) (C (L [zaL,zab,zg,zac,za] 71) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha963 : Safe (S [zbA,zO,zb,zg,zaK,za] 103) :=
  (B [zbA,zO,zb,zg,zaK,za] 103 (C (L [zcU,zbA,zO,zb,zg,za] 116) (C (B [zU,zbA,zO,zb,zaK,za] 114 (C (B [zcU,zU,zbA,zO,zb,za] 127 (C (L [zeU,zU,zbA,zO,zb,za] 130) Z)) (C (B [zB,zU,zbA,zO,zaK,za] 123 (C (B [zcU,zB,zU,zbA,zO,za] 136 (C (L [zM,zcU,zB,zU,zbA,zO,za] 167) (C (B [zad,zcU,zU,zbA,zO,za] 139 (C (L [zM,zad,zcU,zU,zbA,zO,za] 170) (C (B [zeU,zad,zU,zbA,zO,za] 142 (C (L [zM,zeU,zad,zU,zbA,zO,za] 173) Z)) Z))) (C (L [zeU,zB,zU,zbA,zO,za] 139) Z)))) (C (L [zad,zU,zbA,zO,zaK,za] 126) Z))) Z))) (C (B [zB,zbA,zO,zg,zaK,za] 112 (C (L [zcU,zB,zbA,zO,zg,za] 125) (C (L [zgM,zB,zbA,zO,za] 113) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha957 : Safe (S [zO,zaX,zb,zg,zaK,za] 98) :=
  (B [zO,zaX,zb,zg,zaK,za] 98 (C (L [zcU,zO,zaX,zb,zg,za] 111) (C (B [zU,zO,zaX,zb,zaK,za] 109 (C (L [zcU,zU,zO,zaX,zb,za] 122) (C (L [zB,zU,zO,zaX,zaK,za] 118) Z))) (C (L [zB,zO,zaX,zg,zaK,za] 107) (C ha963 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha954 : Safe (S [zaX,zb,zo,zg,zaK,za] 89) :=
  (B [zaX,zb,zo,zg,zaK,za] 89 (C (L [zcU,zaX,zb,zo,zg,za] 102) (C (L [zU,zaX,zb,zo,zaK,za] 100) (C ha957 (C (L [zB,zaX,zo,zg,zaK,za] 98) (C (B [zbA,zb,zo,zg,zaK,za] 94 (C (L [zcU,zbA,zb,zo,zg,za] 107) (C (L [zU,zbA,zb,zo,zaK,za] 105) (C (L [zB,zbA,zo,zg,zaK,za] 103) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha953 : Safe (S [zb,zau,zo,zg,zaK,za] 86) :=
  (B [zb,zau,zo,zg,zaK,za] 86 (C ha954 (C (L [zk,zau,zo,zg,zaK,za] 91) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha952 : Safe (S [zau,zo,zg,zaK,za] 69) :=
  (B [zau,zo,zg,zaK,za] 69 (C ha953 (C (L [zd,zau,zo,zg,zaK,za] 88) (C (L [zaX,zo,zg,zaK,za] 72) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha947 : Safe (S [zo,zg,zaK,zac,za] 64) :=
  (B [zo,zg,zaK,zac,za] 64 (C (B [zb,zo,zg,zaK,zac,za] 81 (C (L [zd,zb,zo,zg,zaK,zac,za] 100) (C (L [zaD,zb,zo,zg,zaK,za] 88) Z))) (C (L [zd,zo,zg,zaK,zac,za] 83) (C ha952 (C (L [zaD,zo,zg,zaK,za] 71) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha904 : Safe (S [zg,zD,zaK,zac,za] 63) :=
  (B [zg,zD,zaK,zac,za] 63 (C (L [zb,zg,zD,zaK,zac,za] 80) (C ha906 (C (L [zau,zg,zD,zaK,za] 68) (C ha921 (C ha947 (C (L [zJ,zg,zaK,zac,za] 66) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1010 : Safe (S [zY,zi,zV,zb,zaf,za] 96) :=
  (B [zY,zi,zV,zb,zaf,za] 96 (C (B [zd,zY,zi,zV,zb,zaf,za] 115 (C (L [zk,zd,zY,zi,zV,zaf,za] 120) (C (B [zh,zY,zi,zV,zb,zaf,za] 116 (C (L [zB,zh,zY,zi,zV,zaf,za] 125) (C (B [zbh,zh,zY,zi,zb,zaf,za] 123 (C (L [zB,zbh,zh,zY,zi,zaf,za] 132) Z)) Z))) Z))) (C (L [zk,zY,zi,zV,zaf,za] 101) (C (B [zl,zY,zV,zb,zaf,za] 97 (C (L [zk,zl,zY,zV,zaf,za] 102) Z)) (C (B [zaG,zi,zV,zb,zaf,za] 97 (C (L [zk,zaG,zi,zV,zaf,za] 102) (C (L [zbi,zi,zV,zb,zaf,za] 100) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1024 : Safe (S [zl,zV,zb,zaf,zD,za] 92) :=
  (B [zl,zV,zb,zaf,zD,za] 92 (C (B [zd,zl,zV,zb,zaf,zD,za] 111 (C (B [zaL,zd,zl,zV,zb,zaf,za] 118 (C (L [zk,zaL,zd,zl,zV,zaf,za] 123) Z)) (C (L [zk,zd,zl,zV,zaf,zD,za] 116) (C (B [zh,zl,zV,zb,zaf,zD,za] 112 (C (B [zaL,zh,zl,zV,zb,zaf,za] 119 (C (L [zB,zaL,zh,zl,zV,zaf,za] 128) (C (B [zbh,zaL,zh,zl,zb,zaf,za] 126 (C (L [zB,zbh,zaL,zh,zl,zaf,za] 135) Z)) Z))) (C (B [zk,zh,zl,zV,zaf,zD,za] 117 (C (L [zbh,zk,zh,zl,zaf,zD,za] 124) Z)) (C (L [zbh,zh,zl,zb,zaf,zD,za] 119) Z)))) Z)))) (C (L [zaL,zl,zV,zb,zaf,za] 99) (C (L [zk,zl,zV,zaf,zD,za] 97) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1005 : Safe (S [zi,zV,zb,zaf,zD,za] 91) :=
  (B [zi,zV,zb,zaf,zD,za] 91 (C (B [zd,zi,zV,zb,zaf,zD,za] 110 (C (L [zaL,zd,zi,zV,zb,zaf,za] 117) (C (L [zk,zd,zi,zV,zaf,zD,za] 115) (C (L [zh,zi,zV,zb,zaf,zD,za] 111) Z)))) (C ha1010 (C (L [zaL,zi,zV,zb,zaf,za] 98) (C ha1024 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1041 : Safe (S [zd,zY,zV,zb,zaf,ze,za] 110) :=
  (B [zd,zY,zV,zb,zaf,ze,za] 110 (C (L [zq,zd,zY,zV,zb,zaf,za] 117) (C (B [zaG,zd,zV,zb,zaf,ze,za] 111 (C (B [zq,zaG,zd,zV,zb,zaf,za] 118 (C (L [zk,zq,zaG,zd,zV,zaf,za] 123) (C (B [zh,zq,zaG,zV,zb,zaf,za] 119 (C (L [zk,zh,zq,zaG,zV,zaf,za] 124) (C (L [zbi,zh,zq,zV,zb,zaf,za] 122) (C (L [zz,zh,zaG,zV,zb,zaf,za] 120) Z)))) (C (L [zbi,zq,zd,zV,zb,zaf,za] 121) (C (L [zz,zaG,zd,zV,zb,zaf,za] 119) Z))))) (C (L [zk,zaG,zd,zV,zaf,ze,za] 116) (C (L [zh,zaG,zV,zb,zaf,ze,za] 112) Z)))) (C (L [zh,zY,zV,zb,zaf,ze,za] 111) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1040 : Safe (S [zY,zV,zb,zaf,ze,za] 91) :=
  (B [zY,zV,zb,zaf,ze,za] 91 (C ha1041 (C (L [zq,zY,zV,zb,zaf,za] 98) (C (L [zaG,zV,zb,zaf,ze,za] 92) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1003 : Safe (S [zV,zb,zaf,zD,ze,za] 86) :=
  (B [zV,zb,zaf,zD,ze,za] 86 (C (L [zd,zV,zb,zaf,zD,ze,za] 105) (C ha1005 (C (L [zq,zV,zb,zaf,zD,za] 93) (C ha1040 (C (L [zaL,zV,zb,zaf,ze,za] 93) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha993 : Safe (S [zb,zaf,zab,zD,ze,za] 83) :=
  (B [zb,zaf,zab,zD,ze,za] 83 (C (L [zd,zb,zaf,zab,zD,ze,za] 102) (C (B [zi,zb,zaf,zab,zD,za] 88 (C (L [zd,zi,zb,zaf,zab,zD,za] 107) (C (B [zY,zi,zb,zaf,zab,za] 93 (C (L [zd,zY,zi,zb,zaf,zab,za] 112) (C (L [zl,zY,zb,zaf,zab,za] 94) (C (L [zaG,zi,zb,zaf,zab,za] 94) Z)))) (C (L [zl,zb,zaf,zab,zD,za] 89) Z)))) (C (L [zY,zb,zaf,zab,ze,za] 88) (C ha1003 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1069 : Safe (S [zi,zb,zJ,zaf,zab,za] 91) :=
  (B [zi,zb,zJ,zaf,zab,za] 91 (C (B [zd,zi,zb,zJ,zaf,zab,za] 110 (C (B [zk,zd,zi,zJ,zaf,zab,za] 115 (C (L [zcj,zk,zd,zi,zaf,zab,za] 124) (C (B [zp,zk,zi,zJ,zaf,zab,za] 120 (C (B [zcj,zp,zk,zi,zaf,zab,za] 129 Z) (C (B [zH,zp,zi,zJ,zaf,zab,za] 123 (C (B [zcj,zH,zp,zi,zaf,zab,za] 132 Z) Z)) Z))) (C (B [zH,zd,zi,zJ,zaf,zab,za] 118 (C (L [zcj,zH,zd,zi,zaf,zab,za] 127) Z)) Z)))) (C (L [zp,zi,zb,zJ,zaf,zab,za] 115) Z))) (C (L [zk,zi,zJ,zaf,zab,za] 96) (C (B [zl,zb,zJ,zaf,zab,za] 92 (C (B [zk,zl,zJ,zaf,zab,za] 97 (C (L [zcj,zk,zl,zaf,zab,za] 106) (C (B [zH,zl,zJ,zaf,zab,za] 100 (C (L [zcj,zH,zl,zaf,zab,za] 109) Z)) Z))) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1061 : Safe (S [zb,zJ,zaf,zab,ze,za] 86) :=
  (B [zb,zJ,zaf,zab,ze,za] 86 (C (B [zd,zb,zJ,zaf,zab,ze,za] 105 (C (B [zq,zd,zb,zJ,zaf,zab,za] 112 (C (L [zk,zq,zd,zJ,zaf,zab,za] 117) (C (L [zh,zq,zb,zJ,zaf,zab,za] 113) (C (L [zz,zd,zb,zJ,zaf,zab,za] 113) Z)))) (C (L [zk,zd,zJ,zaf,zab,ze,za] 110) (C (L [zh,zb,zJ,zaf,zab,ze,za] 106) Z)))) (C ha1069 (C (L [zq,zb,zJ,zaf,zab,za] 93) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1060 : Safe (S [zJ,zaf,zab,ze,za] 69) :=
  (B [zJ,zaf,zab,ze,za] 69 (C ha1061 (C (L [zd,zJ,zaf,zab,ze,za] 88) (C (B [zi,zJ,zaf,zab,za] 74 (C (L [zd,zi,zJ,zaf,zab,za] 93) (C (L [zl,zJ,zaf,zab,za] 75) Z))) (C (B [zV,zJ,zaf,ze,za] 72 (C (B [zd,zV,zJ,zaf,ze,za] 91 (C (L [zq,zd,zV,zJ,zaf,za] 98) (C (L [zh,zV,zJ,zaf,ze,za] 92) Z))) (C (B [zi,zV,zJ,zaf,za] 77 (C (B [zd,zi,zV,zJ,zaf,za] 96 (C (B [zh,zi,zV,zJ,zaf,za] 97 (C (L [zcj,zh,zi,zV,zaf,za] 106) (C (B [zbh,zh,zi,zJ,zaf,za] 104 (C (B [zcj,zbh,zh,zi,zaf,za] 113 Z) Z)) Z))) Z)) (C (B [zl,zV,zJ,zaf,za] 78 Z) Z))) (C (L [zq,zV,zJ,zaf,za] 79) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1111 : Safe (S [zbq,zab,zD,ze,za] 67) :=
  (B [zbq,zab,zD,ze,za] 67 (C (B [zd,zbq,zab,zD,ze,za] 86 (C (B [zq,zd,zbq,zab,zD,za] 93 (C (L [zdH,zq,zd,zbq,zab,za] 106) Z)) (C (B [zaL,zd,zbq,zab,ze,za] 93 (C (L [zp,zaL,zbq,zab,ze,za] 98) Z)) (C (B [zh,zbq,zab,zD,ze,za] 87 (C (B [zdH,zh,zbq,zab,ze,za] 100 Z) Z)) Z)))) (C (B [zq,zbq,zab,zD,za] 74 (C (B [zaL,zq,zbq,zab,za] 81 (C (L [zz,zaL,zbq,zab,za] 82) Z)) (C (L [zz,zbq,zab,zD,za] 75) Z))) (C (B [zY,zbq,zab,ze,za] 72 Z) (C (L [zaL,zbq,zab,ze,za] 74) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha992 : Safe (S [zaf,zab,zD,ze,za] 66) :=
  (B [zaf,zab,zD,ze,za] 66 (C ha993 (C (L [zd,zaf,zab,zD,ze,za] 85) (C (L [zi,zaf,zab,zD,za] 71) (C ha1060 (C (L [zY,zaf,zab,ze,za] 71) (C (B [zV,zaf,zD,ze,za] 69 (C (L [zd,zV,zaf,zD,ze,za] 88) (C (B [zi,zV,zaf,zD,za] 74 (C (L [zd,zi,zV,zaf,zD,za] 93) (C (L [zY,zi,zV,zaf,za] 79) (C (L [zl,zV,zaf,zD,za] 75) Z)))) (C (L [zY,zV,zaf,ze,za] 74) Z)))) (C ha1111 Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1147 : Safe (S [zk,zd,zl,zaD,zV,zo,za] 121) :=
  (B [zk,zd,zl,zaD,zV,zo,za] 121 (C (B [zO,zk,zd,zl,zaD,zV,za] 130 (C (L [zbw,zO,zk,zd,zl,zaD,za] 141) (C (L [zaB,zO,zk,zd,zaD,zV] 132) (C (B [zH,zO,zd,zl,zaD,zV,za] 133 (C (B [zM,zH,zO,zd,zl,zaD,zV,za] 164 Z) (C (B [zbJ,zO,zd,zl,zaD,zV,za] 138 (C (B [zM,zbJ,zO,zd,zl,zaD,zV,za] 169 Z) Z)) Z))) Z)))) (C (B [zbh,zk,zd,zl,zaD,zo,za] 128 (C (L [zbf,zbh,zk,zd,zl,zaD,za] 141) (C (B [zH,zbh,zd,zl,zaD,zo,za] 131 (C (L [zbf,zH,zbh,zd,zl,zaD,za] 144) (C (L [zaB,zH,zbh,zd,zaD,zo] 133) Z))) Z))) (C (B [zp,zk,zl,zaD,zV,zo,za] 126 (C (L [zbf,zp,zk,zl,zaD,zV,za] 139) (C (L [zbw,zp,zk,zl,zaD,zo,za] 137) (C (B [zH,zp,zl,zaD,zV,zo,za] 129 (C (B [zbf,zH,zp,zl,zaD,zV,za] 142 (C (L [zbw,zbf,zH,zp,zl,zaD,za] 153) (C (L [zaB,zbf,zH,zp,zaD,zV] 144) Z))) (C (L [zcu,zH,zp,zl,zaD,zV,za] 144) (C (L [zbw,zH,zp,zl,zaD,zo,za] 140) (C (L [zaB,zH,zp,zaD,zV,zo] 131) Z))))) Z)))) (C (B [zH,zd,zl,zaD,zV,zo,za] 124 (C (L [zbf,zH,zd,zl,zaD,zV,za] 137) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1145 : Safe (S [zd,zl,zaD,zV,zb,zo,za] 116) :=
  (B [zd,zl,zaD,zV,zb,zo,za] 116 (C (L [zO,zd,zl,zaD,zV,zb,za] 125) (C ha1147 (C (L [zbh,zd,zl,zaD,zb,zo,za] 123) (C (L [zp,zl,zaD,zV,zb,zo,za] 121) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1144 : Safe (S [zl,zaD,zV,zb,zo,za] 97) :=
  (B [zl,zaD,zV,zb,zo,za] 97 (C ha1145 (C (L [zk,zl,zaD,zV,zo,za] 102) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1138 : Safe (S [zaD,zi,zV,zb,zo,za] 96) :=
  (B [zaD,zi,zV,zb,zo,za] 96 (C (B [zd,zaD,zi,zV,zb,zo,za] 115 (C (L [zk,zd,zaD,zi,zV,zo,za] 120) (C (B [zh,zaD,zi,zV,zb,zo,za] 116 (C (L [zO,zh,zaD,zi,zV,zb,za] 125) (C (L [zk,zh,zaD,zi,zV,zo,za] 121) Z))) Z))) (C ha1144 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1136 : Safe (S [zi,zV,zb,zo,zac,za] 89) :=
  (B [zi,zV,zb,zo,zac,za] 89 (C (L [zd,zi,zV,zb,zo,zac,za] 108) (C ha1138 (C (L [zbz,zi,zV,zb,zo] 91) (C (B [zl,zV,zb,zo,zac,za] 90 (C (B [zd,zl,zV,zb,zo,zac,za] 109 (C (L [zbz,zd,zl,zV,zb,zo] 111) (C (L [zk,zd,zl,zV,zo,zac,za] 114) (C (B [zh,zl,zV,zb,zo,zac,za] 110 (C (L [zbz,zh,zl,zV,zb,zo] 112) (C (L [zk,zh,zl,zV,zo,zac,za] 115) Z))) Z)))) (C (L [zbz,zl,zV,zb,zo] 92) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1131 : Safe (S [zV,zb,zo,ze,zac,za] 84) :=
  (B [zV,zb,zo,ze,zac,za] 84 (C (L [zd,zV,zb,zo,ze,zac,za] 103) (C (B [zaD,zV,zb,zo,ze,za] 91 (C (L [zd,zaD,zV,zb,zo,ze,za] 110) (C (L [zq,zaD,zV,zb,zo,za] 98) Z))) (C ha1136 (C (L [zq,zV,zb,zo,zac,za] 91) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1127 : Safe (S [zb,zo,zab,ze,zac,za] 81) :=
  (B [zb,zo,zab,ze,zac,za] 81 (C (L [zd,zb,zo,zab,ze,zac,za] 100) (C (L [zaD,zb,zo,zab,ze,za] 88) (C (L [zi,zb,zo,zab,zac,za] 86) (C ha1131 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1191 : Safe (S [zq,zaX,zd,zb,zo,zab,za] 115) :=
  (B [zq,zaX,zd,zb,zo,zab,za] 115 (C (L [zk,zq,zaX,zd,zo,zab,za] 120) (C (B [zh,zq,zaX,zb,zo,zab,za] 116 (C (L [zk,zh,zq,zaX,zo,zab,za] 121) (C (B [zbH,zh,zq,zb,zo,zab,za] 117 (C (L [zO,zbH,zh,zq,zb,zab,za] 126) (C (L [zk,zbH,zh,zq,zo,zab,za] 122) (C (B [zz,zbH,zh,zb,zo,zab,za] 118 (C (L [zO,zz,zbH,zh,zb,zab,za] 127) (C (B [zk,zz,zbH,zh,zo,zab,za] 123 (C (L [zO,zk,zz,zbH,zh,zab,za] 132) (C (L [zH,zz,zbH,zh,zo,zab,za] 126) Z))) Z))) Z)))) (C (L [zz,zh,zaX,zb,zo,zab,za] 117) Z)))) (C (L [zbH,zq,zd,zb,zo,zab,za] 116) (C (L [zz,zaX,zd,zb,zo,zab,za] 116) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1190 : Safe (S [zaX,zd,zb,zo,zab,ze,za] 108) :=
  (B [zaX,zd,zb,zo,zab,ze,za] 108 (C ha1191 (C (L [zk,zaX,zd,zo,zab,ze,za] 113) (C (L [zh,zaX,zb,zo,zab,ze,za] 109) (C (L [zbH,zd,zb,zo,zab,ze,za] 109) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1188 : Safe (S [zd,zb,zau,zo,zab,ze,za] 105) :=
  (B [zd,zb,zau,zo,zab,ze,za] 105 (C (L [zq,zd,zb,zau,zo,zab,za] 112) (C ha1190 (C (L [zh,zb,zau,zo,zab,ze,za] 106) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1217 : Safe (S [zk,zh,zi,zau,zo,zab,za] 116) :=
  (B [zk,zh,zi,zau,zo,zab,za] 116 (C (B [zO,zk,zh,zi,zau,zab,za] 125 (C (B [zbk,zO,zk,zh,zi,zab,za] 134 (C (L [zfo,zbk,zO,zk,zh,zi] 142) (C (B [zcf,zO,zk,zh,zi,zab,za] 137 (C (L [zfo,zcf,zO,zk,zh,zi] 145) (C (L [zcO,zO,zk,zh,zi,zab,za] 138) Z))) Z))) (C (B [zH,zO,zh,zi,zau,zab,za] 128 (C (L [zM,zH,zO,zh,zi,zau,zab,za] 159) (C (L [zfo,zH,zO,zh,zi,zau] 136) (C (L [zbS,zH,zO,zi,zau,zab,za] 139) (C (L [zbJ,zO,zh,zi,zau,zab,za] 133) Z))))) Z))) (C (L [zbk,zk,zh,zi,zo,zab,za] 125) (C (B [zH,zh,zi,zau,zo,zab,za] 119 (C (L [zbf,zH,zh,zi,zau,zab,za] 132) (C (B [zbk,zH,zh,zi,zo,zab,za] 128 (C (L [zbf,zbk,zH,zh,zi,zab,za] 141) Z)) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1214 : Safe (S [zh,zi,zb,zau,zo,zab,za] 111) :=
  (B [zh,zi,zb,zau,zo,zab,za] 111 (C (L [zO,zh,zi,zb,zau,zab,za] 120) (C (L [zbk,zh,zi,zb,zo,zab,za] 120) (C ha1217 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1211 : Safe (S [zd,zi,zb,zau,zo,zab,za] 110) :=
  (B [zd,zi,zb,zau,zo,zab,za] 110 (C (L [zO,zd,zi,zb,zau,zab,za] 119) (C (L [zk,zd,zi,zau,zo,zab,za] 115) (C ha1214 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1210 : Safe (S [zi,zb,zau,zo,zab,za] 91) :=
  (B [zi,zb,zau,zo,zab,za] 91 (C ha1211 (C (B [zaX,zi,zb,zo,zab,za] 94 (C (L [zk,zaX,zi,zo,zab,za] 99) (C (L [zbH,zi,zb,zo,zab,za] 95) Z))) (C (L [zk,zi,zau,zo,zab,za] 96) (C (B [zl,zb,zau,zo,zab,za] 92 (C (L [zk,zl,zau,zo,zab,za] 97) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1257 : Safe (S [zB,zbk,zbh,zo,ze,za] 114) :=
  (B [zB,zbk,zbh,zo,ze,za] 114 (C (B [zM,zB,zbk,zbh,zo,ze,za] 145 (C (B [zdI,zM,zB,zbk,zo,ze,za] 152 (C (L [zfT,zdI,zM,zB,zbk,za] 159) (C (B [zdJ,zdI,zM,zB,zo,ze,za] 159 (C (L [zfT,zdJ,zdI,zM,zB,za] 166) Z)) (C (L [zfU,zdI,zM,zB,zo,ze,za] 161) Z)))) (C (L [zdJ,zM,zB,zbh,zo,ze,za] 152) Z))) (C (B [zcu,zB,zbk,zbh,ze,za] 129 (C (B [zdJ,zcu,zB,zbh,ze,za] 136 (C (L [zgN,zcu,zB,zbh,ze,za] 141) Z)) (C (L [zfU,zcu,zB,zbh,ze,za] 138) Z))) (C (B [zdI,zB,zbk,zo,ze,za] 121 (C (L [zdJ,zdI,zB,zo,ze,za] 128) Z)) (C (L [zdJ,zB,zbh,zo,ze,za] 121) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1252 : Safe (S [zbk,zbh,zb,zo,ze,za] 105) :=
  (B [zbk,zbh,zb,zo,ze,za] 105 (C (B [zbf,zbk,zbh,zb,ze,za] 118 (C (B [zcf,zbf,zbh,zb,ze,za] 121 (C (L [zcO,zbf,zbh,zb,ze,za] 122) Z)) Z)) (C (L [zcu,zbk,zbh,zb,ze,za] 120) (C ha1257 (C (L [zcf,zbh,zb,zo,ze,za] 108) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1250 : Safe (S [zbh,zb,zau,zo,ze,za] 96) :=
  (B [zbh,zb,zau,zo,ze,za] 96 (C (L [zbf,zbh,zb,zau,ze,za] 109) (C ha1252 (C (B [zB,zbh,zau,zo,ze,za] 105 (C (B [zbf,zB,zbh,zau,ze,za] 118 (C (L [zad,zbf,zbh,zau,ze,za] 121) Z)) (C (L [zad,zbh,zau,zo,ze,za] 108) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1241 : Safe (S [zV,zb,zau,zo,ze,za] 89) :=
  (B [zV,zb,zau,zo,ze,za] 89 (C (B [zO,zV,zb,zau,ze,za] 98 (C (B [zbw,zO,zb,zau,ze,za] 109 Z) Z)) (C (B [zbk,zV,zb,zo,ze,za] 98 (C (L [zbf,zbk,zV,zb,ze,za] 111) (C (B [zB,zbk,zV,zo,ze,za] 107 (C (L [zbf,zB,zbk,zV,ze,za] 120) Z)) Z))) (C (B [zB,zV,zau,zo,ze,za] 98 (C (L [zbf,zB,zV,zau,ze,za] 111) Z)) (C ha1250 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1187 : Safe (S [zb,zau,zo,zab,ze,za] 86) :=
  (B [zb,zau,zo,zab,ze,za] 86 (C ha1188 (C ha1210 (C (L [zq,zb,zau,zo,zab,za] 93) (C ha1241 (C (L [zaX,zb,zo,zab,ze,za] 89) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1333 : Safe (S [zbf,zbk,zp,zl,zV,za] 124) :=
  (B [zbf,zbk,zp,zl,zV,za] 124 (C (L [zM,zbf,zbk,zp,zl,zV,za] 155) (C (B [zbw,zbf,zbk,zp,zl,za] 135 (C (L [zM,zbw,zbf,zbk,zp,zl,za] 166) (C (L [zdJ,zbw,zbf,zp,zl,za] 142) Z))) (C (L [zaB,zbf,zbk,zp,zV] 126) (C (B [zcf,zbf,zp,zl,zV,za] 127 (C (L [zM,zcf,zbf,zp,zl,zV,za] 158) (C (B [zaB,zcf,zbf,zp,zV] 129 Z) (C (B [zcO,zbf,zp,zl,zV,za] 128 (C (B [zM,zcO,zbf,zp,zl,zV,za] 159 (C (L [zeV,zM,zbf,zp,zl,zV,za] 162) Z)) (C (L [zeV,zbf,zp,zl,zV,za] 131) Z))) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1351 : Safe (S [zcf,zbw,zp,zl,zo,za] 125) :=
  (B [zcf,zbw,zp,zl,zo,za] 125 (C (L [zM,zcf,zbw,zp,zl,zo,za] 156) (C (B [zcu,zcf,zbw,zp,zl,za] 140 (C (L [zM,zcu,zcf,zbw,zp,zl,za] 171) Z)) (C (B [zaB,zcf,zbw,zp,zo] 127 (C (L [zM,zaB,zcf,zbw,zp,zo] 158) (C (L [zcu,zaB,zcf,zbw,zp] 142) (C (B [zcO,zaB,zbw,zp,zo] 128 (C (B [zM,zcO,zaB,zbw,zp,zo] 159 Z) (C (L [zeV,zaB,zbw,zp,zo] 131) Z))) Z)))) (C (B [zcO,zbw,zp,zl,zo,za] 126 (C (L [zM,zcO,zbw,zp,zl,zo,za] 157) (C (B [zcu,zcO,zbw,zp,zl,za] 141 (C (L [zM,zcu,zcO,zbw,zp,zl,za] 172) (C (L [zeV,zcu,zbw,zp,zl,za] 144) Z))) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1347 : Safe (S [zbw,zbk,zp,zl,zo,za] 122) :=
  (B [zbw,zbk,zp,zl,zo,za] 122 (C (L [zM,zbw,zbk,zp,zl,zo,za] 153) (C (L [zcu,zbw,zbk,zp,zl,za] 137) (C (L [zaB,zbw,zbk,zp,zo] 124) (C ha1351 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1332 : Safe (S [zbk,zp,zl,zV,zo,za] 111) :=
  (B [zbk,zp,zl,zV,zo,za] 111 (C ha1333 (C (L [zcu,zbk,zp,zl,zV,za] 126) (C ha1347 (C (L [zaB,zbk,zp,zV,zo] 113) (C (B [zcf,zp,zl,zV,zo,za] 114 (C (L [zcu,zcf,zp,zl,zV,za] 129) (C (L [zaB,zcf,zp,zV,zo] 116) (C (L [zcO,zp,zl,zV,zo,za] 115) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1330 : Safe (S [zp,zl,zV,zau,zo,za] 102) :=
  (B [zp,zl,zV,zau,zo,za] 102 (C (L [zbf,zp,zl,zV,zau,za] 115) (C ha1332 (C (L [zbw,zp,zl,zau,zo,za] 113) (C (L [zaB,zp,zV,zau,zo] 104) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1310 : Safe (S [zd,zl,zV,zau,zo,za] 97) :=
  (B [zd,zl,zV,zau,zo,za] 97 (C (B [zO,zd,zl,zV,zau,za] 106 (C (B [zbw,zO,zd,zl,zau,za] 117 (C (L [zM,zbw,zO,zd,zl,zau,za] 148) (C (L [zaB,zbw,zO,zd,zau] 119) Z))) (C (L [zaB,zO,zd,zV,zau] 108) Z))) (C (B [zbk,zd,zl,zV,zo,za] 106 (C (L [zbf,zbk,zd,zl,zV,za] 119) Z)) (C (B [zbh,zd,zl,zau,zo,za] 104 (C (L [zbf,zbh,zd,zl,zau,za] 117) (C (B [zbk,zbh,zd,zl,zo,za] 113 (C (B [zbf,zbk,zbh,zd,zl,za] 126 (C (L [zaB,zbf,zbk,zbh,zd] 128) (C (B [zcf,zbf,zbh,zd,zl,za] 129 (C (L [zaB,zcf,zbf,zbh,zd] 131) (C (L [zcO,zbf,zbh,zd,zl,za] 130) Z))) Z))) (C (L [zcu,zbk,zbh,zd,zl,za] 128) (C (L [zaB,zbk,zbh,zd,zo] 115) (C (L [zcf,zbh,zd,zl,zo,za] 116) Z))))) (C (L [zaB,zbh,zd,zau,zo] 106) Z)))) (C ha1330 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1309 : Safe (S [zl,zV,zau,zo,za] 78) :=
  (B [zl,zV,zau,zo,za] 78 (C ha1310 (C (B [zaX,zl,zV,zo,za] 81 (C (L [zO,zaX,zl,zV,za] 90) (C (L [zbh,zaX,zl,zo,za] 88) (C (B [zbH,zl,zV,zo,za] 82 (C (L [zbf,zbH,zl,zV,za] 95) (C (L [zbw,zbH,zl,zo,za] 93) (C (L [zaB,zbH,zV,zo] 84) Z)))) Z)))) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1296 : Safe (S [zi,zV,zau,zo,za] 77) :=
  (B [zi,zV,zau,zo,za] 77 (C (B [zd,zi,zV,zau,zo,za] 96 (C (B [zaX,zd,zi,zV,zo,za] 99 (C (L [zO,zaX,zd,zi,zV,za] 108) (C (L [zbh,zaX,zd,zi,zo,za] 106) (C (L [zp,zaX,zi,zV,zo,za] 104) (C (B [zbH,zd,zi,zV,zo,za] 100 (C (B [zbf,zbH,zd,zi,zV,za] 113 (C (L [zbw,zbf,zbH,zd,zi,za] 124) Z)) (C (L [zbw,zbH,zd,zi,zo,za] 111) Z))) Z))))) (C (B [zh,zi,zV,zau,zo,za] 97 (C (L [zO,zh,zi,zV,zau,za] 106) Z)) Z))) (C (L [zaX,zi,zV,zo,za] 80) (C ha1309 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1283 : Safe (S [zV,zau,zo,ze,za] 72) :=
  (B [zV,zau,zo,ze,za] 72 (C (B [zd,zV,zau,zo,ze,za] 91 (C (L [zq,zd,zV,zau,zo,za] 98) (C (B [zaX,zd,zV,zo,ze,za] 94 (C (B [zq,zaX,zd,zV,zo,za] 101 (C (B [zh,zq,zaX,zV,zo,za] 102 (C (L [zbH,zh,zq,zV,zo,za] 103) (C (L [zz,zh,zaX,zV,zo,za] 103) Z))) (C (L [zbH,zq,zd,zV,zo,za] 102) (C (L [zz,zaX,zd,zV,zo,za] 102) Z)))) (C (L [zh,zaX,zV,zo,ze,za] 95) (C (L [zbH,zd,zV,zo,ze,za] 95) Z)))) (C (L [zh,zV,zau,zo,ze,za] 92) Z)))) (C ha1296 (C (L [zq,zV,zau,zo,za] 79) (C (L [zaX,zV,zo,ze,za] 75) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1186 : Safe (S [zau,zo,zab,ze,za] 69) :=
  (B [zau,zo,zab,ze,za] 69 (C ha1187 (C (L [zd,zau,zo,zab,ze,za] 88) (C (B [zi,zau,zo,zab,za] 74 (C (L [zd,zi,zau,zo,zab,za] 93) (C (L [zaX,zi,zo,zab,za] 77) (C (L [zl,zau,zo,zab,za] 75) Z)))) (C ha1283 (C (L [zaX,zo,zab,ze,za] 72) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1126 : Safe (S [zo,zab,ze,zac,za] 64) :=
  (B [zo,zab,ze,zac,za] 64 (C ha1127 (C (L [zd,zo,zab,ze,zac,za] 83) (C ha1186 (C (L [zaD,zo,zab,ze,za] 71) (C (L [zi,zo,zab,zac,za] 69) (C (B [zV,zo,ze,zac,za] 67 (C (L [zd,zV,zo,ze,zac,za] 86) (C (L [zaD,zV,zo,ze,za] 74) (C (L [zi,zV,zo,zac,za] 72) Z)))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha990 : Safe (S [zab,zD,ze,zac,za] 63) :=
  (B [zab,zD,ze,zac,za] 63 (C (L [zb,zab,zD,ze,zac,za] 80) (C ha992 (C (L [zau,zab,zD,ze,za] 68) (C ha1126 (C (L [zJ,zab,ze,zac,za] 66) (C (L [zV,zD,ze,zac,za] 66) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha881 : Safe (S [zD,zaK,ze,zac,za] 62) :=
  (B [zD,zaK,ze,zac,za] 62 (C ha882 (C (L [zau,zD,zaK,ze,za] 67) (C ha904 (C ha990 (C (L [zo,zaK,ze,zac,za] 63) (C (L [zJ,zaK,ze,zac,za] 65) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1396 : Safe (S [zab,zg,zv,zac,za] 63) :=
  (B [zab,zg,zv,zac,za] 63 (C (L [zb,zab,zg,zv,zac,za] 80) (C (B [zaf,zab,zg,zv,za] 66 (C (L [zb,zaf,zab,zg,zv,za] 83) (C (L [zV,zaf,zg,zv,za] 69) (C (B [zbq,zab,zg,zv,za] 67 (C (B [zb,zbq,zab,zg,zv,za] 84 (C (L [zd,zb,zbq,zab,zg,zv,za] 103) (C (L [zK,zb,zbq,zab,zg,za] 91) (C (B [zV,zb,zbq,zg,zv,za] 87 (C (L [zd,zV,zb,zbq,zg,zv,za] 106) (C (L [zK,zV,zb,zbq,zg,za] 94) Z))) Z)))) (C (L [zd,zbq,zab,zg,zv,za] 86) (C (L [zV,zbq,zg,zv,za] 70) Z)))) Z)))) (C (L [zau,zab,zg,zv,za] 68) (C (L [zV,zg,zv,zac,za] 66) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1393 : Safe (S [zg,zaK,zv,zac,za] 62) :=
  (B [zg,zaK,zv,zac,za] 62 (C (L [zaf,zg,zaK,zv,za] 65) (C (L [zau,zg,zaK,zv,za] 67) (C ha1396 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha879 : Safe (S [zaK,ze,zv,zac,za] 61) :=
  (B [zaK,ze,zv,zac,za] 61 (C (L [zaf,zaK,ze,zv,za] 64) (C ha881 (C ha1393 (C (L [zab,ze,zv,zac,za] 62) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha878 : Safe (S [ze,zv,zac,563,za] 57) :=
  (B [ze,zv,zac,563,za] 57 (C ha879 (C (L [zaf,ze,zv,563,za] 60) (C (L [zD,ze,zac,563,za] 58) (C (L [zg,zv,zac,563,za] 58) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha877 : Safe (S [zv,zac,563,za] 44) :=
  (B [zv,zac,563,za] 44 (C ha878 (C (B [zaK,zv,zac,za] 48 (C (L [zaf,zaK,zv,za] 51) (C (L [zD,zaK,zac,za] 49) (C (L [zab,zv,zac,za] 49) Z)))) (C (L [zaf,zv,563,za] 47) (C (L [zD,zac,563,za] 45) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha874 : Safe (S [zw,zac,563,za] 43) :=
  (B [zw,zac,563,za] 43 (C (L [ze,zw,zac,563,za] 56) (C (L [zaK,zw,zac,za] 47) (C ha877 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha871 : Safe (S [zac,zP,563,za] 42) :=
  (B [zac,zP,563,za] 42 (C (L [ze,zac,zP,563,za] 55) (C (L [zaK,zac,zP,za] 46) (C ha874 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha268 : Safe (S [zP,zS,563,za] 40) :=
  (B [zP,zS,563,za] 40 (C (L [ze,zP,zS,563,za] 53) (C ha270 (C (L [zaK,zP,zS,za] 44) (C ha871 (C (B [zw,zS,563,za] 41 (C (L [ze,zw,zS,563,za] 54) (C (L [zaK,zw,zS,za] 45) (C (L [zaw,zw,563,za] 45) (C (B [zv,zS,563,za] 42 (C (L [ze,zv,zS,563,za] 55) (C (L [zaK,zv,zS,za] 46) (C (L [zaw,zv,563,za] 46) (C (L [zD,zS,563,za] 43) Z))))) Z))))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha267 : Safe (S [zS,563,zj,za] 38) :=
  (B [zS,563,zj,za] 38 (C ha268 (C (L [zaa,zS,zj,za] 40) (C (L [zac,563,zj,za] 40) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha107 : Safe (S [563,zj,za,3,31] 35) :=
  (B [563,zj,za,3,31] 35 (C ha108 (C (L [zr,563,zj,za,3] 42) (C ha267 (C (L [zaF,563,zj,za] 39) (C (B [zP,563,za,3,31] 37 (C (L [zr,zP,563,za,3] 44) (C (L [zT,zP,563,31] 40) (C (B [zaa,zP,za,3,31] 39 (C (L [zr,zaa,zP,za,3] 46) (C (L [zai,zaa,zP,za,31] 50) (C (L [zT,zaa,zP,31] 42) (C (L [zw,zaa,za,3,31] 40) Z))))) (C (L [zw,563,za,3,31] 38) Z))))) (C (L [zav,563,za,31] 36) (C (L [zaa,zj,za,3,31] 37) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1470 : Safe (S [zaE,zw,zac,za,3] 48) :=
  (B [zaE,zw,zac,za,3] 48 (C (L [ze,zaE,zw,zac,za,3] 61) (C (L [zai,zaE,zw,zac,za] 59) (C (B [zv,zaE,zac,za,3] 49 (C (B [ze,zv,zaE,zac,za,3] 62 (C (L [zaf,ze,zv,zaE,za,3] 65) (C (L [zD,ze,zaE,zac,za,3] 63) (C (L [zg,zv,zaE,zac,za,3] 63) Z)))) (C (B [zai,zv,zaE,zac,za] 60 (C (L [ze,zai,zv,zaE,zac,za] 73) (C (L [zaf,zai,zv,zaE,za] 63) (C (L [zD,zai,zaE,zac,za] 61) (C (L [zf,zv,zaE,zac,za] 62) Z))))) (C (L [zD,zaE,zac,za,3] 50) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1458 : Safe (S [zw,zac,751,za,3] 45) :=
  (B [zw,zac,751,za,3] 45 (C (L [ze,zw,zac,751,za,3] 58) (C (L [zai,zw,zac,751,za] 56) (C (B [zT,zw,zac,751] 48 (C (L [ze,zT,zw,zac,751] 61) (C (B [zaE,zT,zw,zac] 51 (C (L [ze,zaE,zT,zw,zac] 64) (C (B [zv,zaE,zT,zac] 52 (C (L [ze,zv,zaE,zT,zac] 65) (C (L [zaf,zv,zaE,zT] 55) (C (L [zD,zaE,zT,zac] 53) Z)))) Z))) (C (L [zv,zT,zac,751] 49) Z)))) (C ha1470 (C (L [zdW,zw,zac,za] 47) (C (B [zv,zac,751,za,3] 46 (C (L [ze,zv,zac,751,za,3] 59) (C (L [zai,zv,zac,751,za] 57) (C (L [zdW,zv,zac,za] 48) (C (L [zD,zac,751,za,3] 47) Z))))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1452 : Safe (S [zac,zP,751,za,3] 44) :=
  (B [zac,zP,751,za,3] 44 (C (L [ze,zac,zP,751,za,3] 57) (C (L [zai,zac,zP,751,za] 55) (C (L [zT,zac,zP,751] 47) (C (L [zaE,zac,zP,za,3] 47) (C (L [zdW,zac,zP,za] 46) (C ha1458 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1448 : Safe (S [zP,751,zS,za,3] 42) :=
  (B [zP,751,zS,za,3] 42 (C (L [ze,zP,751,zS,za,3] 55) (C (L [zai,zP,751,zS,za] 53) (C (L [zT,zP,751,zS] 45) (C ha1452 (C (L [zew,zP,751,za] 43) (C (L [zaE,zP,zS,za,3] 45) (C (B [zw,751,zS,za,3] 43 (C (L [ze,zw,751,zS,za,3] 56) (C (L [zai,zw,751,zS,za] 54) (C (L [zT,zw,751,zS] 46) (C (L [zew,zw,751,za] 44) (C (L [zaE,zw,zS,za,3] 46) (C (L [zdW,zw,zS,za] 45) (C (L [zv,751,zS,za,3] 44) Z)))))))) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1446 : Safe (S [751,zS,zj,za,3] 40) :=
  (B [751,zS,zj,za,3] 40 (C (L [zT,751,zS,zj] 43) (C ha1448 (C (L [zav,751,zS,za] 41) (C (L [zac,751,zj,za,3] 42) (C (L [zew,751,zj,za] 41) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1445 : Safe (S [zS,zj,za,3,47] 36) :=
  (B [zS,zj,za,3,47] 36 (C ha1446 (C (B [zP,zS,za,3,47] 38 (C (L [zT,zP,zS,47] 41) (C (L [zac,zP,za,3,47] 40) (C (L [zew,zP,za,47] 39) (C (L [zw,zS,za,3,47] 39) Z))))) (C (L [zav,zS,za,47] 37) (C (L [zac,zj,za,3,47] 38) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha10 : Safe (S [zj,za,3,3,31,47] 33) :=
  (B [zj,za,3,3,31,47] 33 (C ha11 (C (B [991,zj,za,3,3,47] 38 (C (L [zbx,991,zj,za,47] 45) (C (B [zP,991,za,3,3,47] 40 (C (L [zT,zP,991,3,47] 43) (C (L [zw,991,za,3,3,47] 41) Z))) (C (L [zav,991,za,3,47] 39) Z)))) (C ha107 (C ha1445 (C (L [zaF,zj,za,3,47] 37) (C (L [zbx,zj,za,31,47] 40) (C (B [557,zj,za,47] 34 (C (L [751,557,zj,za] 38) (C (L [zP,557,za,47] 36) Z))) (C (L [zP,za,3,3,31,47] 35) (C (L [zav,za,3,31,47] 34) Z))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1546 : Safe (S [zi,zb,zf,zy,zj,zc,za] 90) :=
  (B [zi,zb,zf,zy,zj,zc,za] 90 (C (L [zd,zi,zb,zf,zy,zj,zc,za] 109) (C (B [zs,zi,zb,zf,zy,zj] 93 (C (L [zd,zs,zi,zb,zf,zy,zj] 112) (C (L [zx,zs,zi,zb,zf,zy] 105) (C (L [zm,zs,zi,zb,zy,zj] 98) (C (B [zl,zs,zb,zf,zy,zj] 94 (C (L [zd,zl,zs,zb,zf,zy,zj] 113) (C (L [zx,zl,zs,zb,zf,zy] 106) (C (L [zm,zl,zs,zb,zy,zj] 99) Z)))) Z))))) (C (L [zx,zi,zb,zf,zy,zc,za] 102) (C (L [zm,zi,zb,zy,zj,zc,za] 95) (C (B [zl,zb,zf,zy,zj,zc,za] 91 (C (B [zd,zl,zb,zf,zy,zj,zc,za] 110 (C (L [zx,zd,zl,zb,zf,zy,zc,za] 122) (C (L [zm,zd,zl,zb,zy,zj,zc,za] 115) (C (L [zh,zl,zb,zf,zy,zj,zc,za] 111) Z)))) (C (L [zx,zl,zb,zf,zy,zc,za] 103) (C (L [zm,zl,zb,zy,zj,zc,za] 96) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1543 : Safe (S [zb,zf,ze,zy,zj,zc,za] 85) :=
  (B [zb,zf,ze,zy,zj,zc,za] 85 (C (L [zd,zb,zf,ze,zy,zj,zc,za] 104) (C (L [zs,zb,zf,ze,zy,zj] 88) (C ha1546 (C (L [zq,zb,zf,zy,zj,zc,za] 92) (C (L [zm,zb,ze,zy,zj,zc,za] 90) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1588 : Safe (S [zk,zz,zm,zd,zC,zy,zc,za] 130) :=
  (B [zk,zz,zm,zd,zC,zy,zc,za] 130 (C (L [zcq,zk,zz,zm,zd,zy,zc] 132) (C (B [zp,zk,zz,zm,zC,zy,zc,za] 135 (C (L [zeu,zp,zk,zz,zm,zC,zc] 143) (C (L [zfV,zp,zk,zz,zm,zC,za] 143) (C (L [zgO,zp,zk,zz,zm,zC] 136) (C (B [zcq,zp,zk,zz,zm,zy,zc] 137 (C (L [zM,zcq,zp,zk,zz,zm,zy,zc] 168) (C (L [zfV,zcq,zp,zk,zz,zm] 145) (C (B [zaW,zcq,zp,zk,zz,zy,zc] 148 (C (L [zM,zaW,zcq,zp,zk,zz,zy,zc] 179) Z)) Z)))) Z))))) (C (B [zH,zz,zm,zd,zC,zy,zc,za] 133 (C (L [zeu,zH,zz,zm,zd,zC,zc] 141) (C (B [zcq,zH,zz,zm,zd,zy,zc] 135 Z) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1587 : Safe (S [zz,zm,zd,zb,zC,zy,zc,za] 125) :=
  (B [zz,zm,zd,zb,zC,zy,zc,za] 125 (C ha1588 (C (L [zp,zz,zm,zb,zC,zy,zc,za] 130) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1582 : Safe (S [zq,zm,zd,zb,zC,zy,zc,za] 124) :=
  (B [zq,zm,zd,zb,zC,zy,zc,za] 124 (C (B [zk,zq,zm,zd,zC,zy,zc,za] 129 (C (L [zp,zk,zq,zm,zC,zy,zc,za] 134) (C (L [zH,zq,zm,zd,zC,zy,zc,za] 132) Z))) (C (L [zp,zq,zm,zb,zC,zy,zc,za] 129) (C ha1587 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1581 : Safe (S [zm,zd,zb,zC,ze,zy,zc,za] 117) :=
  (B [zm,zd,zb,zC,ze,zy,zc,za] 117 (C ha1582 (C (L [zk,zm,zd,zC,ze,zy,zc,za] 122) (C (B [zh,zm,zb,zC,ze,zy,zc,za] 118 (C (B [zk,zh,zm,zC,ze,zy,zc,za] 123 (C (L [zH,zh,zm,zC,ze,zy,zc,za] 126) Z)) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1571 : Safe (S [zd,zb,zC,zf,ze,zy,zc,za] 112) :=
  (B [zd,zb,zC,zf,ze,zy,zc,za] 112 (C (B [zq,zd,zb,zC,zf,zy,zc,za] 119 (C (L [zk,zq,zd,zC,zf,zy,zc,za] 124) (C (B [zh,zq,zb,zC,zf,zy,zc,za] 120 (C (B [zk,zh,zq,zC,zf,zy,zc,za] 125 Z) (C (B [zz,zh,zb,zC,zf,zy,zc,za] 121 (C (B [zk,zz,zh,zC,zf,zy,zc,za] 126 (C (L [zH,zz,zh,zC,zf,zy,zc,za] 129) Z)) Z)) Z))) (C (B [zz,zd,zb,zC,zf,zy,zc,za] 120 (C (L [zk,zz,zd,zC,zf,zy,zc,za] 125) Z)) Z)))) (C ha1581 (C (L [zk,zd,zC,zf,ze,zy,zc,za] 117) (C (B [zh,zb,zC,zf,ze,zy,zc,za] 113 (C (L [zk,zh,zC,zf,ze,zy,zc,za] 118) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1570 : Safe (S [zb,zC,zf,ze,zy,zc,za] 93) :=
  (B [zb,zC,zf,ze,zy,zc,za] 93 (C ha1571 (C (B [zs,zb,zC,zf,ze,zy] 96 (C (B [zd,zs,zb,zC,zf,ze,zy] 115 (C (L [zk,zd,zs,zC,zf,ze,zy] 120) (C (L [zp,zs,zb,zC,zf,ze,zy] 120) Z))) (C (L [zq,zs,zb,zC,zf,zy] 103) (C (B [zm,zs,zb,zC,ze,zy] 101 (C (B [zq,zm,zs,zb,zC,zy] 108 (C (L [zk,zq,zm,zs,zC,zy] 113) Z)) (C (L [zk,zm,zs,zC,ze,zy] 106) Z))) (C (L [zk,zs,zC,zf,ze,zy] 101) Z))))) (C (B [zi,zb,zC,zf,zy,zc,za] 98 (C (B [zk,zi,zC,zf,zy,zc,za] 103 Z) Z)) (C (L [zq,zb,zC,zf,zy,zc,za] 100) (C (B [zm,zb,zC,ze,zy,zc,za] 98 (C (B [zq,zm,zb,zC,zy,zc,za] 105 (C (L [zk,zq,zm,zC,zy,zc,za] 110) (C (L [zz,zm,zb,zC,zy,zc,za] 106) Z))) (C (L [zk,zm,zC,ze,zy,zc,za] 103) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1630 : Safe (S [zi,zC,zf,zy,zc,za] 81) :=
  (B [zi,zC,zf,zy,zc,za] 81 (C (B [zd,zi,zC,zf,zy,zc,za] 100 (C (L [zm,zd,zi,zC,zy,zc,za] 105) (C (L [zh,zi,zC,zf,zy,zc,za] 101) Z))) (C (B [zs,zi,zC,zf,zy] 84 (C (L [zd,zs,zi,zC,zf,zy] 103) (C (L [zm,zs,zi,zC,zy] 89) (C (B [zl,zs,zC,zf,zy] 85 (C (B [zd,zl,zs,zC,zf,zy] 104 (C (L [zm,zd,zl,zs,zC,zy] 109) (C (L [zh,zl,zs,zC,zf,zy] 105) Z))) (C (L [zm,zl,zs,zC,zy] 90) Z))) Z)))) (C (L [zm,zi,zC,zy,zc,za] 86) (C (B [zl,zC,zf,zy,zc,za] 82 (C (B [zd,zl,zC,zf,zy,zc,za] 101 (C (B [zm,zd,zl,zC,zy,zc,za] 106 (C (L [zh,zm,zl,zC,zy,zc,za] 107) Z)) (C (L [zh,zl,zC,zf,zy,zc,za] 102) Z))) (C (L [zm,zl,zC,zy,zc,za] 87) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1569 : Safe (S [zC,zf,ze,zy,zc,za] 76) :=
  (B [zC,zf,ze,zy,zc,za] 76 (C ha1570 (C (L [zd,zC,zf,ze,zy,zc,za] 95) (C (L [zs,zC,zf,ze,zy] 79) (C ha1630 (C (L [zq,zC,zf,zy,zc,za] 83) (C (L [zm,zC,ze,zy,zc,za] 81) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1542 : Safe (S [zf,ze,zy,zj,zc,za] 68) :=
  (B [zf,ze,zy,zj,zc,za] 68 (C ha1543 (C (L [zd,zf,ze,zy,zj,zc,za] 87) (C (L [zs,zf,ze,zy,zj] 71) (C ha1569 (C (B [zi,zf,zy,zj,zc,za] 73 (C (L [zd,zi,zf,zy,zj,zc,za] 92) (C (L [zs,zi,zf,zy,zj] 76) (C (L [zm,zi,zy,zj,zc,za] 78) (C (L [zl,zf,zy,zj,zc,za] 74) Z))))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1666 : Safe (S [zs,zg,zy,zai,zj] 70) :=
  (B [zs,zg,zy,zai,zj] 70 (C (B [zah,zs,zg,zy,zai] 86 (C (L [zeX,zah,zs,zg,zy] 100) (C (B [zU,zah,zs,zy,zai] 97 Z) (C (B [zak,zs,zg,zy,zai] 87 (C (B [zeX,zak,zs,zg,zy] 101 Z) Z)) Z)))) (C (B [zeW,zs,zg,zy,zj] 82 (C (B [zU,zeW,zs,zy,zj] 93 Z) (C (L [zdc,zeW,zs,zy] 86) Z))) (C (L [zeX,zs,zg,zy,zj] 84) (C (B [zU,zs,zy,zai,zj] 81 (C (L [zeX,zU,zs,zy,zj] 95) Z)) (C (L [zdc,zs,zy,zai] 74) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1656 : Safe (S [zg,zy,zai,zj,zc,za] 67) :=
  (B [zg,zy,zai,zj,zc,za] 67 (C (B [zd,zg,zy,zai,zj,zc,za] 86 (C (L [zah,zd,zg,zy,zai,zc,za] 102) (C (L [zeW,zd,zg,zy,zj,zc,za] 98) (C (B [zex,zd,zg,zy,zc,za] 87 (C (L [zU,zex,zd,zy,zc,za] 98) (C (B [zp,zex,zg,zy,zc,za] 92 (C (L [zU,zp,zex,zy,zc,za] 103) Z)) Z))) (C (L [zU,zd,zy,zai,zj,zc,za] 97) (C (L [zp,zg,zy,zai,zj,zc,za] 91) Z)))))) (C ha1666 (C (B [zx,zg,zy,zai,zc,za] 79 (C (B [zfW,zx,zg,zy,zc,za] 87 Z) Z)) (C (B [zfW,zg,zy,zj,zc,za] 75 Z) (C (L [zex,zg,zy,zc,za] 68) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1539 : Safe (S [ze,zy,zai,zj,zc,za] 66) :=
  (B [ze,zy,zai,zj,zc,za] 66 (C (L [zb,ze,zy,zai,zj,zc,za] 83) (C (L [zC,ze,zy,zai,zc,za] 74) (C ha1542 (C ha1656 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1538 : Safe (S [zy,zai,zj,zc,za] 53) :=
  (B [zy,zai,zj,zc,za] 53 (C ha1539 (C (L [zf,zy,zj,zc,za] 55) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1536 : Safe (S [zai,991,zj,zc,za] 50) :=
  (B [zai,991,zj,zc,za] 50 (C (L [ze,zai,991,zj,zc,za] 63) (C ha1538 (C (L [zf,991,zj,zc,za] 52) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1693 : Safe (S [zk,ze,zy,zT,zj,zc] 80) :=
  (B [zk,ze,zy,zT,zj,zc] 80 (C (B [zah,zk,ze,zy,zT,zc] 96 (C (B [zH,zah,ze,zy,zT,zc] 99 (C (L [zdq,zH,zah,zT,zc] 100) (C (L [zak,zH,ze,zy,zT,zc] 100) Z))) (C (L [zak,zk,ze,zy,zT,zc] 97) Z))) (C (B [zbT,zk,ze,zy,zj,zc] 92 (C (B [zah,zbT,zk,ze,zy,zc] 108 (C (L [zdq,zah,zbT,zk,zc] 109) (C (B [zH,zah,zbT,ze,zy,zc] 111 (C (L [zdq,zH,zah,zbT,zc] 112) (C (B [zak,zH,zbT,ze,zy,zc] 112 (C (L [zdq,zak,zH,zbT,zc] 113) Z)) Z))) (C (L [zak,zbT,zk,ze,zy,zc] 109) Z)))) (C (B [zH,zbT,ze,zy,zj,zc] 95 (C (L [zdq,zH,zbT,zj,zc] 96) Z)) Z))) (C (B [zcF,zk,ze,zy,zj] 83 (C (B [zah,zcF,zk,ze,zy] 99 (C (L [zdq,zah,zcF,zk] 100) (C (B [zH,zah,zcF,ze,zy] 102 (C (L [zdq,zH,zah,zcF] 103) Z)) (C (L [zak,zcF,zk,ze,zy] 100) Z)))) (C (L [zdq,zcF,zk,zj] 84) (C (B [zH,zcF,ze,zy,zj] 86 (C (L [zeb,zH,zcF,zy] 92) (C (L [zdq,zH,zcF,zj] 87) Z))) Z)))) (C (L [zfp,zk,ze,zy,zc] 85) (C (L [zH,ze,zy,zT,zj,zc] 83) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1689 : Safe (S [zb,ze,zy,zT,zj,zc] 75) :=
  (B [zb,ze,zy,zT,zj,zc] 75 (C (L [zah,zb,ze,zy,zT,zc] 91) (C (L [zbT,zb,ze,zy,zj,zc] 87) (C (L [zcF,zb,ze,zy,zj] 78) (C ha1693 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1727 : Safe (S [zd,zaU,ze,zy,zj,zc] 83) :=
  (B [zd,zaU,ze,zy,zj,zc] 83 (C (L [zx,zd,zaU,ze,zy,zc] 95) (C (B [zq,zd,zaU,zy,zj,zc] 90 (C (B [zx,zq,zd,zaU,zy,zc] 102 (C (B [zz,zx,zd,zaU,zy,zc] 103 (C (L [zp,zz,zx,zaU,zy,zc] 108) Z)) Z)) (C (B [zh,zq,zaU,zy,zj,zc] 91 (C (B [zx,zh,zq,zaU,zy,zc] 103 (C (L [zas,zh,zq,zaU,zy,zc] 108) Z)) (C (B [zz,zh,zaU,zy,zj,zc] 92 (C (L [zah,zz,zh,zaU,zy,zc] 108) Z)) Z))) (C (L [zz,zd,zaU,zy,zj,zc] 91) Z)))) (C (B [zh,zaU,ze,zy,zj,zc] 84 (C (L [zx,zh,zaU,ze,zy,zc] 96) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1726 : Safe (S [zaU,ze,zy,zj,zc] 64) :=
  (B [zaU,ze,zy,zj,zc] 64 (C ha1727 (C (L [zx,zaU,ze,zy,zc] 76) (C (L [zq,zaU,zy,zj,zc] 71) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1743 : Safe (S [zi,zy,zT,zj,zc] 63) :=
  (B [zi,zy,zT,zj,zc] 63 (C (B [zd,zi,zy,zT,zj,zc] 82 (C (L [zx,zd,zi,zy,zT,zc] 94) (C (B [zh,zi,zy,zT,zj,zc] 83 (C (B [zx,zh,zi,zy,zT,zc] 95 (C (L [zbT,zx,zh,zi,zy,zc] 107) (C (L [zcF,zx,zh,zi,zy] 98) Z))) (C (L [zcF,zh,zi,zy,zj] 86) Z))) Z))) (C (L [zx,zi,zy,zT,zc] 75) (C (B [zaU,zi,zy,zj,zc] 69 (C (B [zx,zaU,zi,zy,zc] 81 (C (L [zas,zaU,zi,zy,zc] 86) Z)) Z)) (C (B [zl,zy,zT,zj,zc] 64 (C (B [zd,zl,zy,zT,zj,zc] 83 (C (L [zah,zd,zl,zy,zT,zc] 99) (C (L [zbT,zd,zl,zy,zj,zc] 95) (C (L [zcF,zd,zl,zy,zj] 86) (C (L [zp,zl,zy,zT,zj,zc] 88) Z))))) (C (L [zx,zl,zy,zT,zc] 76) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1688 : Safe (S [ze,zy,zT,zj,zc] 58) :=
  (B [ze,zy,zT,zj,zc] 58 (C ha1689 (C (B [zd,ze,zy,zT,zj,zc] 77 (C (L [zx,zd,ze,zy,zT,zc] 89) (C (L [zq,zd,zy,zT,zj,zc] 84) (C (L [zh,ze,zy,zT,zj,zc] 78) Z)))) (C (L [zx,ze,zy,zT,zc] 70) (C ha1726 (C ha1743 (C (L [zq,zy,zT,zj,zc] 65) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1687 : Safe (S [zy,zT,zj,zc] 45) :=
  (B [zy,zT,zj,zc] 45 (C ha1688 (C (L [zaH,zy,zj,zc] 49) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1685 : Safe (S [zT,991,zj,zc] 42) :=
  (B [zT,991,zj,zc] 42 (C (L [ze,zT,991,zj,zc] 55) (C ha1687 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1774 : Safe (S [zy,zj,zc,za,3] 42) :=
  (B [zy,zj,zc,za,3] 42 (C (B [ze,zy,zj,zc,za,3] 55 (C (L [zaA,ze,zy,zj,zc] 61) (C (L [zax,ze,zy,zj,za] 59) (C (L [zba,ze,zy,zj,za] 61) (C (L [zco,ze,zy,zc,za] 60) (C (B [zg,zy,zj,zc,za,3] 56 (C (L [zaA,zg,zy,zj,zc] 62) (C (L [zba,zg,zy,zj,za] 62) (C (L [zco,zg,zy,zc,za] 61) Z)))) Z)))))) (C (L [zaA,zy,zj,zc] 48) (C (L [zax,zy,zj,za] 46) (C (L [zco,zy,zc,za] 47) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1527 : Safe (S [991,zj,zc,za,3] 39) :=
  (B [991,zj,zc,za,3] 39 (C (B [ze,991,zj,zc,za,3] 52 (C (L [zaA,ze,991,zj,zc] 58) (C (L [zax,ze,991,zj,za] 56) (C (L [zco,ze,991,zc,za] 57) (C (B [zg,991,zj,zc,za,3] 53 (C (L [zaA,zg,991,zj,zc] 59) (C (L [zba,zg,991,zj,za] 59) (C (L [zco,zg,991,zc,za] 58) Z)))) Z))))) (C ha1536 (C ha1685 (C (B [zZ,991,zj,za] 41 (C (B [ze,zZ,991,zj,za] 54 (C (L [zb,ze,zZ,991,zj,za] 71) (C (L [zC,ze,zZ,991,za] 62) Z))) (C (B [zy,zZ,zj,za] 44 (C (L [zb,zy,zZ,zj,za] 61) (C (L [zC,zy,zZ,za] 52) Z))) Z))) (C (L [zax,991,zj,za] 43) (C (B [zav,991,zc,za] 40 (C (L [zb,zav,991,zc,za] 57) Z)) (C ha1774 Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1798 : Safe (S [zbu,zd,zb,ze,zc,za] 87) :=
  (B [zbu,zd,zb,ze,zc,za] 87 (C (B [zq,zbu,zd,zb,zc,za] 94 (C (L [zk,zq,zbu,zd,zc,za] 99) (C (B [zh,zq,zbu,zb,zc,za] 95 (C (L [zk,zh,zq,zbu,zc,za] 100) (C (B [zcz,zh,zq,zb,zc,za] 96 (C (L [zk,zcz,zh,zq,zc,za] 101) (C (L [zz,zcz,zh,zb,zc,za] 97) Z))) (C (L [zz,zh,zbu,zb,zc,za] 96) Z)))) (C (L [zcz,zq,zd,zb,zc,za] 95) (C (L [zz,zbu,zd,zb,zc,za] 95) Z))))) (C (L [zh,zbu,zb,ze,zc,za] 88) (C (L [zcz,zd,zb,ze,zc,za] 88) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1796 : Safe (S [zd,zb,ze,zS,zj,zc,za] 86) :=
  (B [zd,zb,ze,zS,zj,zc,za] 86 (C (L [zx,zd,zb,ze,zS,zc,za] 98) (C ha1798 (C (L [zcr,zd,zb,ze,zc,za] 89) (C (B [zq,zd,zb,zS,zj,zc,za] 93 (C (L [zx,zq,zd,zb,zS,zc,za] 105) (C (L [zcr,zq,zd,zb,zc,za] 96) (C (B [zh,zq,zb,zS,zj,zc,za] 94 (C (L [zx,zh,zq,zb,zS,zc,za] 106) (C (L [zcr,zh,zq,zb,zc,za] 97) (C (L [zz,zh,zb,zS,zj,zc,za] 95) Z)))) (C (L [zz,zd,zb,zS,zj,zc,za] 94) Z))))) (C (L [zh,zb,ze,zS,zj,zc,za] 87) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1824 : Safe (S [zbu,zd,zs,zb,ze] 90) :=
  (B [zbu,zd,zs,zb,ze] 90 (C (B [zq,zbu,zd,zs,zb] 97 (C (L [zk,zq,zbu,zd,zs] 102) (C (B [zh,zq,zbu,zs,zb] 98 (C (L [zk,zh,zq,zbu,zs] 103) Z)) (C (B [zcz,zq,zd,zs,zb] 98 (C (L [zk,zcz,zq,zd,zs] 103) (C (L [zp,zcz,zq,zs,zb] 103) (C (B [zz,zcz,zd,zs,zb] 99 (C (L [zB,zz,zcz,zd,zs] 108) Z)) Z)))) (C (L [zz,zbu,zd,zs,zb] 98) Z))))) (C (L [zk,zbu,zd,zs,ze] 95) (C (B [zh,zbu,zs,zb,ze] 91 (C (L [zk,zh,zbu,zs,ze] 96) (C (L [zcz,zh,zs,zb,ze] 92) Z))) (C (L [zcz,zd,zs,zb,ze] 91) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1822 : Safe (S [zd,zs,zb,ze,zS,zj] 89) :=
  (B [zd,zs,zb,ze,zS,zj] 89 (C (L [zx,zd,zs,zb,ze,zS] 101) (C ha1824 (C (L [zcr,zd,zs,zb,ze] 92) (C (B [zq,zd,zs,zb,zS,zj] 96 (C (L [zx,zq,zd,zs,zb,zS] 108) (C (L [zcr,zq,zd,zs,zb] 99) (C (L [zk,zq,zd,zs,zS,zj] 101) (C (B [zh,zq,zs,zb,zS,zj] 97 (C (B [zx,zh,zq,zs,zb,zS] 109 (C (L [zk,zx,zh,zq,zs,zS] 114) (C (L [zz,zx,zh,zs,zb,zS] 110) Z))) (C (L [zcr,zh,zq,zs,zb] 100) (C (L [zk,zh,zq,zs,zS,zj] 102) (C (L [zz,zh,zs,zb,zS,zj] 98) Z))))) (C (L [zz,zd,zs,zb,zS,zj] 97) Z)))))) (C (L [zh,zs,zb,ze,zS,zj] 90) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1821 : Safe (S [zs,zb,ze,zS,zj] 70) :=
  (B [zs,zb,ze,zS,zj] 70 (C ha1822 (C (L [zx,zs,zb,ze,zS] 82) (C (L [zbu,zs,zb,ze] 71) (C (L [zcr,zs,zb,ze] 73) (C (L [zq,zs,zb,zS,zj] 77) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1862 : Safe (S [zk,zx,zd,zaO,ze,zc,za] 111) :=
  (B [zk,zx,zd,zaO,ze,zc,za] 111 (C (B [zbj,zk,zx,zd,ze,zc,za] 116 (C (B [zp,zbj,zk,zx,ze,zc,za] 121 (C (B [zas,zp,zbj,zk,ze,zc,za] 126 Z) (C (B [zH,zp,zbj,zx,ze,zc,za] 124 (C (B [zas,zH,zp,zbj,ze,zc,za] 129 (C (L [zM,zas,zH,zp,zbj,ze,zc,za] 160) (C (L [zfq,zas,zH,zp,zbj,za] 139) (C (L [zbJ,zas,zp,zbj,ze,zc,za] 134) Z)))) Z)) Z))) (C (L [zas,zbj,zk,zd,ze,zc,za] 121) (C (B [zH,zbj,zx,zd,ze,zc,za] 119 (C (B [zas,zH,zbj,zd,ze,zc,za] 124 Z) Z)) Z)))) (C (B [zp,zk,zx,zaO,ze,zc,za] 116 (C (L [zas,zp,zk,zaO,ze,zc,za] 121) (C (L [zH,zp,zx,zaO,ze,zc,za] 119) Z))) (C (L [zas,zk,zd,zaO,ze,zc,za] 116) (C (L [zH,zx,zd,zaO,ze,zc,za] 114) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1861 : Safe (S [zx,zd,zaO,zb,ze,zc,za] 106) :=
  (B [zx,zd,zaO,zb,ze,zc,za] 106 (C ha1862 (C (B [zbj,zx,zd,zb,ze,zc,za] 111 (C (L [zp,zbj,zx,zb,ze,zc,za] 116) (C (L [zas,zbj,zd,zb,ze,zc,za] 116) Z))) (C (L [zp,zx,zaO,zb,ze,zc,za] 111) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1883 : Safe (S [zq,zd,zaO,zb,zj,zc,za] 101) :=
  (B [zq,zd,zaO,zb,zj,zc,za] 101 (C (L [zah,zq,zd,zaO,zb,zc,za] 117) (C (L [zB,zq,zd,zaO,zj,zc,za] 110) (C (B [zbj,zq,zd,zb,zj,zc,za] 106 (C (L [zeY,zbj,zq,zd,zb] 110) (C (B [zB,zbj,zq,zd,zj,zc,za] 115 (C (L [zeY,zB,zbj,zq,zd] 119) (C (L [zbt,zB,zbj,zq,zj,za] 117) (C (L [zad,zbj,zq,zd,zj,zc,za] 118) Z)))) (C (L [zcV,zbj,zq,zd,zc,za] 108) Z)))) (C (B [zp,zq,zaO,zb,zj,zc,za] 106 (C (B [zah,zp,zq,zaO,zb,zc,za] 122 (C (L [zB,zah,zp,zq,zaO,zc,za] 131) (C (L [zey,zah,zp,zq,zb,zc,za] 131) (C (L [zak,zp,zq,zaO,zb,zc,za] 123) Z)))) (C (L [zB,zp,zq,zaO,zj,zc,za] 115) (C (L [zey,zp,zq,zb,zj,zc,za] 115) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1905 : Safe (S [zh,zaO,zb,ze,zj,zc,za] 95) :=
  (B [zh,zaO,zb,ze,zj,zc,za] 95 (C (B [zah,zh,zaO,zb,ze,zc,za] 111 (C (L [zB,zah,zh,zaO,ze,zc,za] 120) (C (L [zey,zah,zh,zb,ze,zc,za] 120) (C (L [zak,zh,zaO,zb,ze,zc,za] 112) Z)))) (C (L [zB,zh,zaO,ze,zj,zc,za] 104) (C (B [zbj,zh,zb,ze,zj,zc,za] 100 (C (L [zeY,zbj,zh,zb,ze] 104) (C (L [zeb,zbj,zh,zb,zc,za] 106) (C (B [zB,zbj,zh,ze,zj,zc,za] 109 (C (L [zeY,zB,zbj,zh,ze] 113) (C (L [zeb,zB,zbj,zh,zc,za] 115) (C (L [zad,zbj,zh,ze,zj,zc,za] 112) Z)))) (C (L [zcV,zbj,zh,ze,zc,za] 102) Z))))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1860 : Safe (S [zd,zaO,zb,ze,zj,zc,za] 94) :=
  (B [zd,zaO,zb,ze,zj,zc,za] 94 (C ha1861 (C ha1883 (C (B [zk,zd,zaO,ze,zj,zc,za] 99 (C (B [zbj,zk,zd,ze,zj,zc,za] 104 (C (L [zp,zbj,zk,ze,zj,zc,za] 109) Z)) (C (L [zp,zk,zaO,ze,zj,zc,za] 104) Z))) (C (L [zbj,zd,zb,ze,zj,zc,za] 99) (C ha1905 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1859 : Safe (S [zaO,zb,ze,zj,zc,za] 75) :=
  (B [zaO,zb,ze,zj,zc,za] 75 (C ha1860 (C (B [zs,zaO,zb,ze,zj] 78 (C (B [zx,zs,zaO,zb,ze] 90 (C (L [zB,zx,zs,zaO,ze] 99) (C (L [zey,zx,zs,zb,ze] 99) (C (L [zas,zs,zaO,zb,ze] 95) Z)))) (C (B [zk,zs,zaO,ze,zj] 83 (C (L [zah,zk,zs,zaO,ze] 99) (C (B [zbj,zk,zs,ze,zj] 88 (C (L [zah,zbj,zk,zs,ze] 104) (C (L [zH,zbj,zs,ze,zj] 91) Z))) Z))) (C (L [zbj,zs,zb,ze,zj] 83) Z)))) (C (L [zx,zaO,zb,ze,zc,za] 87) (C (B [zq,zaO,zb,zj,zc,za] 82 (C (B [zx,zq,zaO,zb,zc,za] 94 (C (L [zk,zx,zq,zaO,zc,za] 99) (C (L [zbj,zx,zq,zb,zc,za] 99) (C (B [zz,zx,zaO,zb,zc,za] 95 (C (L [zk,zz,zx,zaO,zc,za] 100) (C (L [zbj,zz,zx,zb,zc,za] 100) Z))) Z)))) (C (L [zk,zq,zaO,zj,zc,za] 87) (C (L [zbj,zq,zb,zj,zc,za] 87) (C (B [zz,zaO,zb,zj,zc,za] 83 (C (L [zk,zz,zaO,zj,zc,za] 88) (C (L [zbj,zz,zb,zj,zc,za] 88) Z))) Z))))) (C (L [zk,zaO,ze,zj,zc,za] 80) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1948 : Safe (S [zd,zi,zb,zS,zj,zc,za] 91) :=
  (B [zd,zi,zb,zS,zj,zc,za] 91 (C (B [zx,zd,zi,zb,zS,zc,za] 103 (C (L [zk,zx,zd,zi,zS,zc,za] 108) Z)) (C (B [zbu,zd,zi,zb,zc,za] 92 (C (B [zk,zbu,zd,zi,zc,za] 97 (C (L [zp,zk,zbu,zi,zc,za] 102) Z)) (C (L [zp,zbu,zi,zb,zc,za] 97) Z))) (C (L [zcr,zd,zi,zb,zc,za] 94) (C (L [zk,zd,zi,zS,zj,zc,za] 96) (C (B [zh,zi,zb,zS,zj,zc,za] 92 (C (B [zx,zh,zi,zb,zS,zc,za] 104 (C (B [zk,zx,zh,zi,zS,zc,za] 109 Z) Z)) (C (L [zcr,zh,zi,zb,zc,za] 95) (C (L [zk,zh,zi,zS,zj,zc,za] 97) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1969 : Safe (S [zH,zd,zs,zi,zS,zj] 102) :=
  (B [zH,zd,zs,zi,zS,zj] 102 (C (B [zM,zH,zd,zs,zi,zS,zj] 133 (C (B [zfr,zM,zH,zd,zs,zi,zj] 155 (C (B [zec,zM,zH,zd,zs,zi,zj] 156 (C (L [zdK,zec,zM,zH,zd,zs,zj] 177) (C (B [zdL,zec,zM,zH,zs,zj] 157 Z) (C (L [zfY,zec,zM,zH,zi,zj] 157) Z)))) (C (L [zgP,zM,zH,zd,zs,zi,zj] 160) Z))) Z)) (C (B [zfr,zH,zd,zs,zi,zj] 124 (C (B [zec,zH,zd,zs,zi,zj] 125 (C (L [zfZ,zH,zd,zs,zi,zj] 126) Z)) Z)) (C (B [zgQ,zH,zd,zi,zj] 104 Z) (C (B [zbJ,zd,zs,zi,zS,zj] 107 (C (L [zdK,zbJ,zd,zs,zS,zj] 128) (C (L [zdL,zbJ,zs,zS,zj] 108) (C (L [zfY,zbJ,zi,zS,zj] 108) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1966 : Safe (S [zk,zd,zs,zi,zS,zj] 99) :=
  (B [zk,zd,zs,zi,zS,zj] 99 (C (L [zez,zk,zd,zs,zi] 106) (C (L [zfX,zk,zd,zs,zS] 101) (C ha1969 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1963 : Safe (S [zd,zs,zi,zb,zS,zj] 94) :=
  (B [zd,zs,zi,zb,zS,zj] 94 (C (L [zah,zd,zs,zi,zb,zS] 110) (C (L [zez,zd,zs,zi,zb] 101) (C ha1966 (C (L [zp,zs,zi,zb,zS,zj] 99) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1962 : Safe (S [zs,zi,zb,zS,zj] 75) :=
  (B [zs,zi,zb,zS,zj] 75 (C ha1963 (C (L [zx,zs,zi,zb,zS] 87) (C (B [zbu,zs,zi,zb] 76 (C (L [zk,zbu,zs,zi] 81) Z)) (C (L [zcr,zs,zi,zb] 78) (C (L [zk,zs,zi,zS,zj] 80) (C (B [zl,zs,zb,zS,zj] 76 (C (L [zah,zl,zs,zb,zS] 92) (C (L [zez,zl,zs,zb] 83) (C (B [zk,zl,zs,zS,zj] 81 (C (L [zez,zk,zl,zs] 88) (C (B [zH,zl,zs,zS,zj] 84 (C (B [zM,zH,zl,zs,zS,zj] 115 (C (B [zga,zM,zH,zs,zj] 119 Z) Z)) (C (B [zfr,zH,zl,zs,zj] 106 (C (B [zec,zH,zl,zs,zj] 107 (C (B [zfZ,zH,zl,zs,zj] 108 Z) Z)) Z)) (C (L [zga,zH,zs,zj] 88) Z)))) Z))) Z)))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2010 : Safe (S [zd,zl,zb,zS,zj,zc,za] 92) :=
  (B [zd,zl,zb,zS,zj,zc,za] 92 (C (B [zx,zd,zl,zb,zS,zc,za] 104 (C (B [zB,zx,zd,zl,zS,zc,za] 113 (C (L [zaB,zB,zx,zd,zS,zc] 115) Z)) (C (B [zas,zd,zl,zb,zS,zc,za] 109 (C (B [zB,zas,zd,zl,zS,zc,za] 118 (C (L [zgR,zB,zas,zd,zl] 122) (C (L [zaB,zB,zas,zd,zS,zc] 120) (C (L [zbt,zB,zas,zl,zS,za] 120) (C (L [zad,zas,zd,zl,zS,zc,za] 121) Z))))) (C (L [zaB,zas,zd,zb,zS,zc] 111) Z))) Z))) (C (L [zah,zd,zl,zb,zS,zc,za] 108) (C (B [zcr,zd,zl,zb,zc,za] 95 (C (B [zk,zcr,zd,zl,zc,za] 100 (C (L [zaB,zk,zcr,zd,zc] 102) (C (L [zbt,zk,zcr,zl,za] 102) Z))) (C (L [zp,zcr,zl,zb,zc,za] 100) Z))) (C (B [zk,zd,zl,zS,zj,zc,za] 97 (C (L [zah,zk,zd,zl,zS,zc,za] 113) (C (L [zez,zk,zd,zl,zc,za] 104) (C (L [zp,zk,zl,zS,zj,zc,za] 102) (C (L [zH,zd,zl,zS,zj,zc,za] 100) Z))))) (C (L [zp,zl,zb,zS,zj,zc,za] 97) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2009 : Safe (S [zl,zb,zS,zj,zc,za] 73) :=
  (B [zl,zb,zS,zj,zc,za] 73 (C ha2010 (C (B [zx,zl,zb,zS,zc,za] 85 (C (L [zk,zx,zl,zS,zc,za] 90) Z)) (C (B [zbu,zl,zb,zc,za] 74 (C (L [zk,zbu,zl,zc,za] 79) Z)) (C (L [zcr,zl,zb,zc,za] 76) (C (L [zk,zl,zS,zj,zc,za] 78) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1947 : Safe (S [zi,zb,zS,zj,zc,za] 72) :=
  (B [zi,zb,zS,zj,zc,za] 72 (C ha1948 (C ha1962 (C (L [zx,zi,zb,zS,zc,za] 84) (C (B [zbu,zi,zb,zc,za] 73 (C (L [zk,zbu,zi,zc,za] 78) (C (B [zcz,zi,zb,zc,za] 74 (C (L [zk,zcz,zi,zc,za] 79) Z)) Z))) (C (L [zcr,zi,zb,zc,za] 75) (C ha2009 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1795 : Safe (S [zb,ze,zS,zj,zc,za] 67) :=
  (B [zb,ze,zS,zj,zc,za] 67 (C ha1796 (C ha1821 (C (L [zx,zb,ze,zS,zc,za] 79) (C ha1859 (C (B [zbu,zb,ze,zc,za] 68 (C (L [zq,zbu,zb,zc,za] 75) (C (L [zcz,zb,ze,zc,za] 69) Z))) (C ha1947 (C (L [zq,zb,zS,zj,zc,za] 74) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2042 : Safe (S [zC,ze,zS,zc,za] 58) :=
  (B [zC,ze,zS,zc,za] 58 (C (B [zd,zC,ze,zS,zc,za] 77 (C (B [zq,zd,zC,zS,zc,za] 84 (C (B [zh,zq,zC,zS,zc,za] 85 (C (B [zz,zh,zC,zS,zc,za] 86 Z) Z)) (C (L [zz,zd,zC,zS,zc,za] 85) Z))) (C (B [zh,zC,ze,zS,zc,za] 78 Z) Z))) (C (B [zs,zC,ze,zS] 61 (C (B [zd,zs,zC,ze,zS] 80 (C (B [zq,zd,zs,zC,zS] 87 (C (L [zp,zq,zs,zC,zS] 92) (C (B [zz,zd,zs,zC,zS] 88 (C (B [zp,zz,zs,zC,zS] 93 Z) Z)) Z))) (C (B [zh,zs,zC,ze,zS] 81 Z) Z))) (C (L [zq,zs,zC,zS] 68) Z))) (C (B [zaO,zC,ze,zc,za] 66 (C (B [zbj,zC,ze,zc,za] 71 Z) Z)) (C (B [zi,zC,zS,zc,za] 63 (C (B [zd,zi,zC,zS,zc,za] 82 (C (B [zcq,zd,zi,zS,zc] 84 (C (L [zbt,zcq,zi,zS] 86) Z)) Z)) (C (B [zl,zC,zS,zc,za] 64 (C (B [zcq,zl,zS,zc] 66 Z) (C (L [zaB,zC,zS,zc] 66) Z))) Z))) (C (L [zq,zC,zS,zc,za] 65) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2077 : Safe (S [zs,zi,zaO,zj] 66) :=
  (B [zs,zi,zaO,zj] 66 (C (B [zd,zs,zi,zaO,zj] 85 (C (L [zx,zd,zs,zi,zaO] 97) (C (L [zh,zs,zi,zaO,zj] 86) Z))) (C (L [zx,zs,zi,zaO] 78) (C (B [zl,zs,zaO,zj] 67 (C (B [zd,zl,zs,zaO,zj] 86 (C (B [zx,zd,zl,zs,zaO] 98 (C (L [zey,zx,zd,zl,zs] 107) (C (L [zp,zx,zl,zs,zaO] 103) (C (L [zas,zd,zl,zs,zaO] 103) Z)))) (C (L [zbj,zd,zl,zs,zj] 91) (C (L [zp,zl,zs,zaO,zj] 91) Z)))) (C (L [zx,zl,zs,zaO] 79) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2073 : Safe (S [zi,zaO,zj,zc,za] 63) :=
  (B [zi,zaO,zj,zc,za] 63 (C (B [zd,zi,zaO,zj,zc,za] 82 (C (L [zx,zd,zi,zaO,zc,za] 94) (C (L [zh,zi,zaO,zj,zc,za] 83) Z))) (C ha2077 (C (L [zx,zi,zaO,zc,za] 75) (C (B [zl,zaO,zj,zc,za] 64 (C (B [zd,zl,zaO,zj,zc,za] 83 (C (L [zx,zd,zl,zaO,zc,za] 95) (C (B [zh,zl,zaO,zj,zc,za] 84 (C (B [zx,zh,zl,zaO,zc,za] 96 (C (L [zbj,zx,zh,zl,zc,za] 101) Z)) (C (L [zbj,zh,zl,zj,zc,za] 89) Z))) Z))) (C (L [zx,zl,zaO,zc,za] 76) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2067 : Safe (S [zaO,ze,zj,zc,za] 58) :=
  (B [zaO,ze,zj,zc,za] 58 (C (B [zd,zaO,ze,zj,zc,za] 77 (C (L [zx,zd,zaO,ze,zc,za] 89) (C (L [zq,zd,zaO,zj,zc,za] 84) (C (L [zh,zaO,ze,zj,zc,za] 78) Z)))) (C (L [zs,zaO,ze,zj] 61) (C ha2073 (C (L [zq,zaO,zj,zc,za] 65) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2102 : Safe (S [zi,zS,zj,zc,za] 55) :=
  (B [zi,zS,zj,zc,za] 55 (C (L [zd,zi,zS,zj,zc,za] 74) (C (B [zs,zi,zS,zj] 58 (C (L [zd,zs,zi,zS,zj] 77) (C (L [zbu,zs,zi] 59) (C (L [zl,zs,zS,zj] 59) Z)))) (C (L [zbu,zi,zc,za] 56) (C (B [zl,zS,zj,zc,za] 56 (C (B [zd,zl,zS,zj,zc,za] 75 (C (L [zx,zd,zl,zS,zc,za] 87) (C (L [zbu,zd,zl,zc,za] 76) (C (L [zh,zl,zS,zj,zc,za] 76) Z)))) (C (L [zbu,zl,zc,za] 57) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1794 : Safe (S [ze,zS,zj,zc,za] 50) :=
  (B [ze,zS,zj,zc,za] 50 (C ha1795 (C (L [zd,ze,zS,zj,zc,za] 69) (C (L [zs,ze,zS,zj] 53) (C ha2042 (C ha2067 (C (L [zbu,ze,zc,za] 51) (C ha2102 Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2120 : Safe (S [zd,zb,zbB,zj,zc,za] 78) :=
  (B [zd,zb,zbB,zj,zc,za] 78 (C (B [zx,zd,zb,zbB,zc,za] 90 (C (L [zcE,zx,zd,zb,zc,za] 97) (C (L [zk,zx,zd,zbB,zc,za] 95) Z))) (C (L [zcE,zd,zb,zj,zc,za] 85) (C (L [zk,zd,zbB,zj,zc,za] 83) (C (B [zh,zb,zbB,zj,zc,za] 79 (C (B [zx,zh,zb,zbB,zc,za] 91 (C (B [zcE,zx,zh,zb,zc,za] 98 (C (B [zk,zcE,zx,zh,zc,za] 103 (C (L [zas,zk,zcE,zh,zc,za] 108) (C (L [zH,zcE,zx,zh,zc,za] 106) Z))) Z)) (C (B [zk,zx,zh,zbB,zc,za] 96 (C (L [zH,zx,zh,zbB,zc,za] 99) Z)) Z))) (C (B [zcE,zh,zb,zj,zc,za] 86 (C (L [zk,zcE,zh,zj,zc,za] 91) Z)) (C (L [zk,zh,zbB,zj,zc,za] 84) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2119 : Safe (S [zb,zbB,zj,zc,za] 59) :=
  (B [zb,zbB,zj,zc,za] 59 (C ha2120 (C (B [zs,zb,zbB,zj] 62 (C (L [zx,zs,zb,zbB] 74) (C (L [zcE,zs,zb,zj] 69) (C (L [zk,zs,zbB,zj] 67) Z)))) (C (L [zx,zb,zbB,zc,za] 71) (C (L [zcE,zb,zj,zc,za] 66) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2118 : Safe (S [zbB,zj,zc,za] 42) :=
  (B [zbB,zj,zc,za] 42 (C ha2119 (C (L [zd,zbB,zj,zc,za] 61) (C (L [zs,zbB,zj] 45) (C (B [zC,zbB,zc,za] 50 (C (L [zcE,zC,zc,za] 57) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2115 : Safe (S [zaw,zj,zc,za] 41) :=
  (B [zaw,zj,zc,za] 41 (C (L [zb,zaw,zj,zc,za] 58) (C (L [zC,zaw,zc,za] 49) (C ha2118 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1793 : Safe (S [zS,zj,zc,za] 37) :=
  (B [zS,zj,zc,za] 37 (C ha1794 (C ha2115 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2182 : Safe (S [zd,zi,zb,zQ,zaF,zc,za] 99) :=
  (B [zd,zi,zb,zQ,zaF,zc,za] 99 (C (L [zeA,zd,zi,zb,zQ,zc,za] 111) (C (B [zcg,zd,zi,zb,zQ,zc] 100 (C (L [zbv,zcg,zd,zi,zb,zc] 109) (C (L [zB,zcg,zd,zi,zQ,zc] 109) (C (L [zp,zcg,zi,zb,zQ,zc] 105) Z)))) (C (L [zfs,zd,zi,zb,zQ,zc] 104) (C (L [zk,zd,zi,zQ,zaF,zc,za] 104) (C (B [zh,zi,zb,zQ,zaF,zc,za] 100 (C (L [zeA,zh,zi,zb,zQ,zc,za] 112) (C (L [zfs,zh,zi,zb,zQ,zc] 105) (C (L [zgb,zh,zi,zb,zQ,za] 105) (C (B [zk,zh,zi,zQ,zaF,zc,za] 105 (C (L [zeA,zk,zh,zi,zQ,zc,za] 117) (C (L [zfs,zk,zh,zi,zQ,zc] 110) (C (L [zgb,zk,zh,zi,zQ,za] 110) Z)))) Z))))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2207 : Safe (S [zbv,zd,zl,zb,zaF,zc,za] 109) :=
  (B [zbv,zd,zl,zb,zaF,zc,za] 109 (C (L [zM,zbv,zd,zl,zb,zaF,zc,za] 140) (C (B [zaB,zbv,zd,zb,zaF,zc] 111 (C (L [zM,zaB,zbv,zd,zb,zaF,zc] 142) (C (B [zbt,zaB,zbv,zb,zaF] 113 (C (B [zM,zbt,zaB,zbv,zb,zaF] 144 Z) (C (B [zcP,zbt,zaB,zb,zaF] 118 (C (L [zgc,zcP,zbt,zaB,zb] 142) (C (L [zbC,zcP,zbt,zaB,zaF] 137) (C (L [zgS,zbt,zaB,zb,zaF] 123) Z)))) Z))) (C (B [zcP,zaB,zd,zb,zaF,zc] 116 (C (B [zM,zcP,zaB,zd,zb,zaF,zc] 147 (C (L [zgT,zM,zcP,zaB,zb,zc] 151) Z)) Z)) Z)))) (C (B [zbt,zbv,zl,zb,zaF,za] 111 (C (L [zM,zbt,zbv,zl,zb,zaF,za] 142) (C (B [zcP,zbt,zl,zb,zaF,za] 116 (C (L [zM,zcP,zbt,zl,zb,zaF,za] 147) Z)) Z))) (C (B [zcP,zd,zl,zb,zaF,zc,za] 114 (C (L [zM,zcP,zd,zl,zb,zaF,zc,za] 145) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2226 : Safe (S [zbU,zd,zl,zb,zaF,zc] 102) :=
  (B [zbU,zd,zl,zb,zaF,zc] 102 (C (B [zdw,zbU,zd,zl,zb,zc] 118 (C (L [zbt,zdw,zbU,zl,zb] 120) Z)) (C (B [zB,zbU,zd,zl,zaF,zc] 111 (C (L [zM,zB,zbU,zd,zl,zaF,zc] 142) (C (B [zbt,zB,zbU,zl,zaF] 113 (C (L [zM,zbt,zB,zbU,zl,zaF] 144) Z)) (C (B [zad,zbU,zd,zl,zaF,zc] 114 (C (B [zM,zad,zbU,zd,zl,zaF,zc] 145 (C (L [zgU,zM,zad,zbU,zd,zaF] 151) Z)) (C (B [zbt,zad,zbU,zl,zaF] 116 (C (L [zgc,zbt,zad,zbU,zl] 140) Z)) Z))) Z)))) (C (L [zbt,zbU,zl,zb,zaF] 104) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2204 : Safe (S [zd,zl,zb,zQ,zaF,zc,za] 100) :=
  (B [zd,zl,zb,zQ,zaF,zc,za] 100 (C (B [zdw,zd,zl,zb,zQ,zc,za] 116 (C (L [zaB,zdw,zd,zb,zQ,zc] 118) Z)) (C ha2207 (C ha2226 (C (B [zB,zd,zl,zQ,zaF,zc,za] 109 (C (B [zdw,zB,zd,zl,zQ,zc,za] 125 (C (L [zaB,zdw,zB,zd,zQ,zc] 127) (C (L [zbt,zdw,zB,zl,zQ,za] 127) (C (L [zad,zdw,zd,zl,zQ,zc,za] 128) Z)))) (C (L [zaB,zB,zd,zQ,zaF,zc] 111) (C (L [zbt,zB,zl,zQ,zaF,za] 111) (C (L [zad,zd,zl,zQ,zaF,zc,za] 112) Z))))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2203 : Safe (S [zl,zb,zQ,zaF,zc,za] 81) :=
  (B [zl,zb,zQ,zaF,zc,za] 81 (C ha2204 (C (L [zeA,zl,zb,zQ,zc,za] 93) (C (B [zcg,zl,zb,zQ,zc] 82 (C (L [zbv,zcg,zl,zb,zc] 91) (C (L [zB,zcg,zl,zQ,zc] 91) Z))) (C (L [zk,zl,zQ,zaF,zc,za] 86) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2181 : Safe (S [zi,zb,zQ,zaF,zc,za] 80) :=
  (B [zi,zb,zQ,zaF,zc,za] 80 (C ha2182 (C (B [zs,zi,zb,zQ,zaF] 83 (C (L [zeA,zs,zi,zb,zQ] 95) (C (L [zk,zs,zi,zQ,zaF] 88) Z))) (C (B [zcg,zi,zb,zQ,zc] 81 (C (L [zk,zcg,zi,zQ,zc] 86) Z)) (C ha2203 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2162 : Safe (S [zb,zQ,ze,zaF,zc,za] 75) :=
  (B [zb,zQ,ze,zaF,zc,za] 75 (C (B [zd,zb,zQ,ze,zaF,zc,za] 94 (C (B [zcg,zd,zb,zQ,ze,zc] 95 (C (B [zq,zcg,zd,zb,zQ,zc] 102 (C (L [zk,zq,zcg,zd,zQ,zc] 107) (C (L [zh,zq,zcg,zb,zQ,zc] 103) (C (L [zz,zcg,zd,zb,zQ,zc] 103) Z)))) (C (L [zh,zcg,zb,zQ,ze,zc] 96) Z))) (C (B [zq,zd,zb,zQ,zaF,zc,za] 101 (C (L [zh,zq,zb,zQ,zaF,zc,za] 102) (C (L [zz,zd,zb,zQ,zaF,zc,za] 102) Z))) (C (L [zh,zb,zQ,ze,zaF,zc,za] 95) Z)))) (C (B [zs,zb,zQ,ze,zaF] 78 (C (B [zd,zs,zb,zQ,ze,zaF] 97 (C (L [zq,zd,zs,zb,zQ,zaF] 104) (C (L [zk,zd,zs,zQ,ze,zaF] 102) (C (L [zh,zs,zb,zQ,ze,zaF] 98) Z)))) (C (L [zq,zs,zb,zQ,zaF] 85) Z))) (C (L [zcg,zb,zQ,ze,zc] 76) (C ha2181 (C (L [zq,zb,zQ,zaF,zc,za] 82) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2161 : Safe (S [zQ,ze,zaF,zc,za] 58) :=
  (B [zQ,ze,zaF,zc,za] 58 (C ha2162 (C (L [zd,zQ,ze,zaF,zc,za] 77) (C (L [zs,zQ,ze,zaF] 61) (C (L [zcg,zQ,ze,zc] 59) (C (B [zi,zQ,zaF,zc,za] 63 (C (L [zd,zi,zQ,zaF,zc,za] 82) (C (L [zs,zi,zQ,zaF] 66) (C (L [zcg,zi,zQ,zc] 64) (C (L [zl,zQ,zaF,zc,za] 64) Z))))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2150 : Safe (S [ze,zP,zaF,zc,za] 53) :=
  (B [ze,zP,zaF,zc,za] 53 (C (B [zb,ze,zP,zaF,zc,za] 70 (C (L [zd,zb,ze,zP,zaF,zc,za] 89) (C (L [zs,zb,ze,zP,zaF] 73) (C (L [zcg,zb,ze,zP,zc] 71) (C (B [zaZ,zb,ze,zaF,zc,za] 77 (C (L [zd,zaZ,zb,ze,zaF,zc,za] 96) (C (L [zs,zaZ,zb,ze,zaF] 80) (C (L [zcg,zaZ,zb,ze,zc] 78) (C (L [zi,zaZ,zb,zaF,zc,za] 82) Z))))) (C (L [zi,zb,zP,zaF,zc,za] 75) Z)))))) (C ha2161 (C (L [zaZ,ze,zaF,zc,za] 60) (C (L [zi,zP,zaF,zc,za] 58) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2149 : Safe (S [zP,zaF,zc,za] 40) :=
  (B [zP,zaF,zc,za] 40 (C ha2150 (C (L [zQ,zaF,zc,za] 45) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2147 : Safe (S [zaF,zj,zc,za] 38) :=
  (B [zaF,zj,zc,za] 38 (C (L [ze,zaF,zj,zc,za] 51) (C ha2149 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2316 : Safe (S [zh,zq,zm,zb,zr,zn,zj,za] 118) :=
  (B [zh,zq,zm,zb,zr,zn,zj,za] 118 (C (B [zx,zh,zq,zm,zb,zr,zn,za] 130 (C (B [zR,zx,zh,zq,zm,zb,zn,za] 139 (C (L [zk,zR,zx,zh,zq,zm,zn,za] 144) (C (B [zz,zR,zx,zh,zm,zb,zn,za] 140 (C (L [zk,zz,zR,zx,zh,zm,zn,za] 145) (C (L [zaI,zz,zx,zh,zm,zb,zn,za] 143) Z))) Z))) (C (L [zbr,zx,zh,zq,zm,zb,za] 131) (C (L [zk,zx,zh,zq,zm,zr,zn,za] 135) (C (B [zz,zx,zh,zm,zb,zr,zn,za] 131 (C (L [zaz,zz,zx,zh,zm,zb,zn] 135) (C (L [zbr,zz,zx,zh,zm,zb,za] 132) (C (L [zk,zz,zx,zh,zm,zr,zn,za] 136) Z)))) Z))))) (C (B [zR,zh,zq,zm,zb,zn,zj,za] 127 (C (L [zk,zR,zh,zq,zm,zn,zj,za] 132) (C (B [zz,zR,zh,zm,zb,zn,zj,za] 128 (C (L [zk,zz,zR,zh,zm,zn,zj,za] 133) Z)) Z))) (C (L [zk,zh,zq,zm,zr,zn,zj,za] 123) (C (B [zz,zh,zm,zb,zr,zn,zj,za] 119 (C (L [zbr,zz,zh,zm,zb,zj,za] 120) (C (L [zk,zz,zh,zm,zr,zn,zj,za] 124) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2309 : Safe (S [zq,zm,zd,zb,zr,zn,zj,za] 117) :=
  (B [zq,zm,zd,zb,zr,zn,zj,za] 117 (C (B [zx,zq,zm,zd,zb,zr,zn,za] 129 (C (L [zR,zx,zq,zm,zd,zb,zn,za] 138) (C (L [zk,zx,zq,zm,zd,zr,zn,za] 134) (C (L [zz,zx,zm,zd,zb,zr,zn,za] 130) Z)))) (C (L [zR,zq,zm,zd,zb,zn,zj,za] 126) (C (L [zk,zq,zm,zd,zr,zn,zj,za] 122) (C ha2316 (C (L [zz,zm,zd,zb,zr,zn,zj,za] 118) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2306 : Safe (S [zm,zd,zb,ze,zr,zn,zj,za] 110) :=
  (B [zm,zd,zb,ze,zr,zn,zj,za] 110 (C (L [zx,zm,zd,zb,ze,zr,zn,za] 122) (C (L [zR,zm,zd,zb,ze,zn,zj,za] 119) (C ha2309 (C (L [zk,zm,zd,ze,zr,zn,zj,za] 115) (C (B [zh,zm,zb,ze,zr,zn,zj,za] 111 (C (L [zx,zh,zm,zb,ze,zr,zn,za] 123) (C (L [zR,zh,zm,zb,ze,zn,zj,za] 120) (C (L [zk,zh,zm,ze,zr,zn,zj,za] 116) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2294 : Safe (S [zd,zb,zf,ze,zr,zn,zj,za] 105) :=
  (B [zd,zb,zf,ze,zr,zn,zj,za] 105 (C (L [zx,zd,zb,zf,ze,zr,zn,za] 117) (C (L [zR,zd,zb,zf,ze,zn,zj,za] 114) (C (B [zq,zd,zb,zf,zr,zn,zj,za] 112 (C (L [zx,zq,zd,zb,zf,zr,zn,za] 124) (C (L [zR,zq,zd,zb,zf,zn,zj,za] 121) (C (B [zh,zq,zb,zf,zr,zn,zj,za] 113 (C (L [zx,zh,zq,zb,zf,zr,zn,za] 125) (C (L [zR,zh,zq,zb,zf,zn,zj,za] 122) (C (L [zk,zh,zq,zf,zr,zn,zj,za] 118) (C (L [zz,zh,zb,zf,zr,zn,zj,za] 114) Z))))) (C (L [zz,zd,zb,zf,zr,zn,zj,za] 113) Z))))) (C ha2306 (C (L [zh,zb,zf,ze,zr,zn,zj,za] 106) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2346 : Safe (S [zx,zG,zb,zf,ze,zr,za] 105) :=
  (B [zx,zG,zb,zf,ze,zr,za] 105 (C (B [zaz,zx,zG,zb,zf,ze] 109 (C (L [zB,zaz,zx,zG,zf,ze] 118) (C (B [zas,zaz,zG,zb,zf,ze] 114 (C (B [zB,zas,zaz,zG,zf,ze] 123 (C (L [zM,zB,zas,zaz,zG,zf,ze] 154) (C (B [zad,zas,zaz,zG,zf,ze] 126 (C (L [zM,zad,zas,zaz,zG,zf,ze] 157) Z)) Z))) Z)) Z))) (C (L [zB,zx,zG,zf,ze,zr,za] 114) (C (L [zbP,zx,zb,zf,ze,zr] 107) (C (B [zas,zG,zb,zf,ze,zr,za] 110 (C (L [zB,zas,zG,zf,ze,zr,za] 119) (C (L [zbP,zas,zb,zf,ze,zr] 112) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2345 : Safe (S [zG,zb,zf,ze,zr,zj,za] 93) :=
  (B [zG,zb,zf,ze,zr,zj,za] 93 (C ha2346 (C (B [zR,zG,zb,zf,ze,zj,za] 102 (C (L [zah,zR,zG,zb,zf,ze,za] 118) (C (B [zk,zR,zG,zf,ze,zj,za] 107 (C (L [zeb,zk,zR,zG,zf,za] 113) (C (B [zbP,zk,zR,zf,ze,zj] 109 (C (L [zeb,zbP,zk,zR,zf] 115) Z)) Z))) (C (L [zB,zR,zG,zf,ze,zj,za] 111) (C (B [zaI,zG,zb,zf,ze,zj,za] 105 (C (B [zah,zaI,zG,zb,zf,ze,za] 121 (C (L [zB,zah,zaI,zG,zf,ze,za] 130) (C (L [zak,zaI,zG,zb,zf,ze,za] 122) Z))) (C (L [zB,zaI,zG,zf,ze,zj,za] 114) Z))) Z))))) (C (L [zaz,zG,zb,zf,ze,zj] 97) (C (B [zk,zG,zf,ze,zr,zj,za] 98 (C (L [zah,zk,zG,zf,ze,zr,za] 114) (C (L [zaz,zk,zG,zf,ze,zj] 102) (C (L [zH,zG,zf,ze,zr,zj,za] 101) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2399 : Safe (S [zao,zaz,zx,zm,zd,zi,zb] 150) :=
  (B [zao,zaz,zx,zm,zd,zi,zb] 150 (C (B [zbC,zao,zaz,zx,zm,zd,zi] 169 (C (L [zdK,zbC,zao,zaz,zx,zm,zd] 190) (C (L [zdL,zbC,zao,zaz,zx,zm] 170) (C (B [zcW,zbC,zao,zaz,zx,zd,zi] 186 (C (L [zgV,zcW,zbC,zao,zx,zi] 187) Z)) (C (B [zcX,zbC,zao,zaz,zm,zd,zi] 186 (C (L [zdK,zcX,zbC,zao,zaz,zm,zd] 207) (C (L [zdL,zcX,zbC,zao,zaz,zm] 187) Z))) Z))))) (C (L [zdK,zao,zaz,zx,zm,zd,zb] 171) (C (L [zdL,zao,zaz,zx,zm,zb] 151) (C (B [zcW,zao,zaz,zx,zd,zi,zb] 167 (C (L [zck,zcW,zao,zaz,zx,zd,zi] 190) (C (L [zdK,zcW,zao,zaz,zx,zd,zb] 188) (C (L [zdL,zcW,zao,zaz,zx,zb] 168) (C (B [zcX,zcW,zao,zaz,zd,zi,zb] 184 (C (L [zck,zcX,zcW,zao,zaz,zd,zi] 207) (C (L [zdK,zcX,zcW,zao,zaz,zd,zb] 205) (C (L [zdL,zcX,zcW,zao,zaz,zb] 185) (C (L [zgd,zcX,zao,zaz,zd,zi,zb] 187) Z))))) (C (L [zgd,zao,zaz,zx,zd,zi,zb] 170) Z)))))) (C (L [zgW,zao,zaz,zx,zd,zi] 151) (C (L [zcX,zao,zaz,zm,zd,zi,zb] 167) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2395 : Safe (S [zaz,zx,zm,zd,zi,zb,zn] 131) :=
  (B [zaz,zx,zm,zd,zi,zb,zn] 131 (C (B [zM,zaz,zx,zm,zd,zi,zb,zn] 162 (C (L [zdd,zM,zaz,zm,zd,zi,zb] 163) (C (L [zed,zM,zaz,zm,zd,zi,zb] 165) Z))) (C ha2399 (C (B [zaW,zaz,zx,zd,zi,zb,zn] 142 (C (B [zM,zaW,zaz,zx,zd,zi,zb,zn] 173 (C (L [zge,zM,zaW,zaz,zx,zd,zi] 180) (C (L [zdd,zM,zaW,zaz,zd,zi,zb] 174) (C (L [zed,zM,zaW,zaz,zd,zi,zb] 176) (C (L [zgf,zM,zaW,zx,zd,zi,zb,zn] 184) Z))))) (C (L [zdd,zaW,zaz,zd,zi,zb] 143) (C (L [zed,zaW,zaz,zd,zi,zb] 145) Z)))) (C (L [zdd,zaz,zm,zd,zi,zb] 132) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2444 : Safe (S [zaJ,zaS,zB,zp,zx,zm,zi] 168) :=
  (B [zaJ,zaS,zB,zp,zx,zm,zi] 168 (C (L [zM,zaJ,zaS,zB,zp,zx,zm,zi] 199) (C (L [zaW,zaJ,zaS,zB,zp,zx,zi] 179) (C (B [zad,zaJ,zaS,zp,zx,zm,zi] 171 (C (L [zM,zad,zaJ,zaS,zp,zx,zm,zi] 202) (C (B [zaW,zad,zaJ,zaS,zp,zx,zi] 182 (C (B [zM,zaW,zad,zaJ,zaS,zp,zx,zi] 213 (C (L [zeB,zM,zaW,zad,zaJ,zp,zx,zi] 218) (C (B [zbW,zM,zaW,zad,zaS,zp,zx,zi] 216 (C (L [zcX,zbW,zM,zaW,zad,zaS,zp,zi] 233) Z)) Z))) (C (L [zeB,zaW,zad,zaJ,zp,zx,zi] 187) (C (L [zbW,zaW,zad,zaS,zp,zx,zi] 185) Z)))) (C (L [zeB,zad,zaJ,zp,zx,zm,zi] 176) (C (L [zbW,zad,zaS,zp,zx,zm,zi] 174) Z))))) (C (L [zbW,zaS,zB,zp,zx,zm,zi] 171) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2442 : Safe (S [zaS,zB,zp,zx,zm,zi,zr] 151) :=
  (B [zaS,zB,zp,zx,zm,zi,zr] 151 (C (L [zM,zaS,zB,zp,zx,zm,zi,zr] 182) (C ha2444 (C (L [zaW,zaS,zB,zp,zx,zi,zr] 162) (C (B [zad,zaS,zp,zx,zm,zi,zr] 154 (C (L [zM,zad,zaS,zp,zx,zm,zi,zr] 185) (C (L [zaW,zad,zaS,zp,zx,zi,zr] 165) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2463 : Safe (S [zaJ,zB,zp,zx,zm,zi,zn,za] 158) :=
  (B [zaJ,zB,zp,zx,zm,zi,zn,za] 158 (C (L [zM,zaJ,zB,zp,zx,zm,zi,zn,za] 189) (C (B [zao,zaJ,zB,zp,zx,zm,zi,za] 177 (C (L [zM,zao,zaJ,zB,zp,zx,zm,zi,za] 208) (C (L [zaW,zao,zaJ,zB,zp,zx,zi,za] 188) Z))) (C (L [zaW,zaJ,zB,zp,zx,zi,zn,za] 169) (C (B [zad,zaJ,zp,zx,zm,zi,zn,za] 161 (C (L [zM,zad,zaJ,zp,zx,zm,zi,zn,za] 192) (C (B [zao,zad,zaJ,zp,zx,zm,zi,za] 180 (C (L [zM,zao,zad,zaJ,zp,zx,zm,zi,za] 211) (C (L [zaW,zao,zad,zaJ,zp,zx,zi,za] 191) (C (L [zbW,zao,zad,zp,zx,zm,zi,za] 183) Z)))) (C (L [zaW,zad,zaJ,zp,zx,zi,zn,za] 172) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2437 : Safe (S [zB,zp,zx,zm,zi,zr,zn,za] 141) :=
  (B [zB,zp,zx,zm,zi,zr,zn,za] 141 (C (B [zao,zB,zp,zx,zm,zi,zr,za] 160 (C (L [zM,zao,zB,zp,zx,zm,zi,zr,za] 191) (C (L [zbV,zao,zB,zp,zx,zm,zi] 170) (C (L [zaW,zao,zB,zp,zx,zi,zr,za] 171) Z)))) (C ha2442 (C ha2463 (C (L [zbV,zB,zp,zx,zm,zi,zn] 151) (C (L [zaW,zB,zp,zx,zi,zr,zn,za] 152) (C (B [zad,zp,zx,zm,zi,zr,zn,za] 144 (C (L [zM,zad,zp,zx,zm,zi,zr,zn,za] 175) (C (B [zao,zad,zp,zx,zm,zi,zr,za] 163 (C (L [zM,zao,zad,zp,zx,zm,zi,zr,za] 194) (C (L [zbV,zao,zad,zp,zx,zm,zi] 173) (C (L [zde,zao,zad,zp,zx,zm,zi] 175) (C (L [zaW,zao,zad,zp,zx,zi,zr,za] 174) Z))))) (C (L [zbV,zad,zp,zx,zm,zi,zn] 154) (C (L [zaW,zad,zp,zx,zi,zr,zn,za] 155) Z))))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2489 : Safe (S [zao,zas,zp,zm,zi,zb,zr,za] 156) :=
  (B [zao,zas,zp,zm,zi,zb,zr,za] 156 (C (B [zM,zao,zas,zp,zm,zi,zb,zr,za] 187 (C (L [zde,zM,zao,zas,zp,zm,zi,zb] 199) Z)) (C (L [zbV,zao,zas,zp,zm,zi,zb] 166) (C (L [zde,zao,zas,zp,zm,zi,zb] 168) (C (B [zdx,zao,zas,zp,zm,zi,za] 157 (C (B [zM,zdx,zao,zas,zp,zm,zi,za] 188 Z) (C (B [zaW,zdx,zao,zas,zp,zi,za] 168 (C (B [zM,zaW,zdx,zao,zas,zp,zi,za] 199 Z) Z)) Z))) (C (B [zaW,zao,zas,zp,zi,zb,zr,za] 167 (C (B [zM,zaW,zao,zas,zp,zi,zb,zr,za] 198 (C (L [zde,zM,zaW,zao,zas,zp,zi,zb] 210) Z)) (C (L [zde,zaW,zao,zas,zp,zi,zb] 179) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2506 : Safe (S [zaJ,zas,zp,zm,zi,zb,zn,za] 154) :=
  (B [zaJ,zas,zp,zm,zi,zb,zn,za] 154 (C (B [zM,zaJ,zas,zp,zm,zi,zb,zn,za] 185 (C (L [zbW,zM,zas,zp,zm,zi,zb,zn,za] 188) Z)) (C (B [zao,zaJ,zas,zp,zm,zi,zb,za] 173 (C (B [zM,zao,zaJ,zas,zp,zm,zi,zb,za] 204 (C (B [zbW,zM,zao,zas,zp,zm,zi,zb,za] 207 Z) Z)) (C (B [zaW,zao,zaJ,zas,zp,zi,zb,za] 184 (C (B [zbW,zaW,zao,zas,zp,zi,zb,za] 187 (C (L [zbC,zbW,zaW,zao,zas,zp,zi,za] 206) Z)) Z)) (C (B [zbW,zao,zas,zp,zm,zi,zb,za] 176 Z) Z)))) (C (B [zaW,zaJ,zas,zp,zi,zb,zn,za] 165 (C (B [zM,zaW,zaJ,zas,zp,zi,zb,zn,za] 196 (C (L [zbW,zM,zaW,zas,zp,zi,zb,zn,za] 199) Z)) (C (L [zbW,zaW,zas,zp,zi,zb,zn,za] 168) Z))) (C (L [zbW,zas,zp,zm,zi,zb,zn,za] 157) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2487 : Safe (S [zas,zp,zm,zi,zb,zr,zn,za] 137) :=
  (B [zas,zp,zm,zi,zb,zr,zn,za] 137 (C (L [zM,zas,zp,zm,zi,zb,zr,zn,za] 168) (C ha2489 (C (B [zaS,zas,zp,zm,zi,zb,zr] 147 (C (L [zbC,zaS,zas,zp,zm,zi,zr] 166) (C (L [zcW,zaS,zas,zp,zi,zb,zr] 164) (C (L [zgX,zaS,zas,zp,zi,zb] 152) Z)))) (C ha2506 (C (B [zbV,zas,zp,zm,zi,zb,zn] 147 (C (L [zM,zbV,zas,zp,zm,zi,zb,zn] 178) (C (L [zaW,zbV,zas,zp,zi,zb,zn] 158) Z))) (C (L [zde,zas,zp,zm,zi,zb,zn] 149) (C (B [zdx,zas,zp,zm,zi,zn,za] 138 (C (L [zM,zdx,zas,zp,zm,zi,zn,za] 169) (C (L [zaW,zdx,zas,zp,zi,zn,za] 149) Z))) (C (L [zaW,zas,zp,zi,zb,zr,zn,za] 148) Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2432 : Safe (S [zp,zx,zm,zi,zb,zr,zn,za] 132) :=
  (B [zp,zx,zm,zi,zb,zr,zn,za] 132 (C (L [zao,zp,zx,zm,zi,zb,zr,za] 151) (C (L [zaS,zp,zx,zm,zi,zb,zr] 142) (C (L [zaJ,zp,zx,zm,zi,zb,zn,za] 149) (C (L [zbV,zp,zx,zm,zi,zb,zn] 142) (C ha2437 (C ha2487 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2393 : Safe (S [zx,zm,zd,zi,zb,zr,zn,za] 127) :=
  (B [zx,zm,zd,zi,zb,zr,zn,za] 127 (C (L [zaS,zx,zm,zd,zi,zb,zr] 137) (C ha2395 (C (L [zB,zx,zm,zd,zi,zr,zn,za] 136) (C ha2432 (C (B [zas,zm,zd,zi,zb,zr,zn,za] 132 (C (L [zaS,zas,zm,zd,zi,zb,zr] 142) (C (B [zB,zas,zm,zd,zi,zr,zn,za] 141 (C (L [zaS,zB,zas,zm,zd,zi,zr] 151) Z)) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2543 : Safe (S [zaI,zm,zd,zi,zb,zn,zj,za] 127) :=
  (B [zaI,zm,zd,zi,zb,zn,zj,za] 127 (C (B [zah,zaI,zm,zd,zi,zb,zn,za] 143 (C (L [zB,zah,zaI,zm,zd,zi,zn,za] 152) (C (L [zak,zaI,zm,zd,zi,zb,zn,za] 144) Z))) (C (L [zbK,zaI,zm,zd,zi,zb,za] 135) (C (L [zB,zaI,zm,zd,zi,zn,zj,za] 136) (C (B [zp,zaI,zm,zi,zb,zn,zj,za] 132 (C (B [zah,zp,zaI,zm,zi,zb,zn,za] 148 (C (L [zaS,zah,zp,zaI,zm,zi,zb] 158) (C (L [zB,zah,zp,zaI,zm,zi,zn,za] 157) (C (B [zak,zp,zaI,zm,zi,zb,zn,za] 149 (C (L [zaS,zak,zp,zaI,zm,zi,zb] 159) (C (B [zB,zak,zp,zaI,zm,zi,zn,za] 158 (C (L [zao,zB,zak,zp,zaI,zm,zi,za] 177) (C (L [zaS,zB,zak,zp,zaI,zm,zi] 168) (C (L [zad,zak,zp,zaI,zm,zi,zn,za] 161) Z)))) Z))) Z)))) (C (L [zbK,zp,zaI,zm,zi,zb,za] 140) (C (L [zB,zp,zaI,zm,zi,zn,zj,za] 141) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2534 : Safe (S [zR,zm,zd,zi,zb,zn,zj,za] 124) :=
  (B [zR,zm,zd,zi,zb,zn,zj,za] 124 (C (L [zah,zR,zm,zd,zi,zb,zn,za] 140) (C (L [zB,zR,zm,zd,zi,zn,zj,za] 133) (C (B [zp,zR,zm,zi,zb,zn,zj,za] 129 (C (B [zah,zp,zR,zm,zi,zb,zn,za] 145 (C (L [zB,zah,zp,zR,zm,zi,zn,za] 154) (C (L [zak,zp,zR,zm,zi,zb,zn,za] 146) Z))) (C (L [zbK,zp,zR,zm,zi,zb,za] 137) (C (L [zB,zp,zR,zm,zi,zn,zj,za] 138) Z)))) (C ha2543 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2392 : Safe (S [zm,zd,zi,zb,zr,zn,zj,za] 115) :=
  (B [zm,zd,zi,zb,zr,zn,zj,za] 115 (C ha2393 (C (L [zah,zm,zd,zi,zb,zr,zn,za] 131) (C ha2534 (C (L [zaz,zm,zd,zi,zb,zn,zj] 119) (C (L [zbr,zm,zd,zi,zb,zj,za] 116) (C (B [zk,zm,zd,zi,zr,zn,zj,za] 120 (C (L [zah,zk,zm,zd,zi,zr,zn,za] 136) (C (L [zaz,zk,zm,zd,zi,zn,zj] 124) (C (L [zbr,zk,zm,zd,zi,zj,za] 121) (C (L [zp,zk,zm,zi,zr,zn,zj,za] 125) (C (L [zH,zm,zd,zi,zr,zn,zj,za] 123) Z)))))) (C (L [zp,zm,zi,zb,zr,zn,zj,za] 120) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2582 : Safe (S [zH,zbr,zx,zh,zi,zf,za] 132) :=
  (B [zH,zbr,zx,zh,zi,zf,za] 132 (C (B [zas,zH,zbr,zh,zi,zf,za] 137 (C (B [zM,zas,zH,zbr,zh,zi,zf,za] 168 (C (L [zdr,zM,zas,zH,zbr,zi,zf] 172) Z)) (C (B [zbS,zas,zH,zbr,zi,zf,za] 148 (C (B [zM,zbS,zas,zH,zbr,zi,zf,za] 179 Z) Z)) (C (L [zdr,zas,zH,zbr,zi,zf] 141) (C (B [zbJ,zas,zbr,zh,zi,zf,za] 142 (C (B [zM,zbJ,zas,zbr,zh,zi,zf,za] 173 (C (B [zdr,zM,zbJ,zas,zbr,zi,zf] 177 Z) Z)) (C (B [zbS,zbJ,zas,zbr,zi,zf,za] 153 (C (B [zM,zbS,zbJ,zas,zbr,zi,zf,za] 184 Z) Z)) (C (L [zdr,zbJ,zas,zbr,zi,zf] 146) Z)))) Z))))) Z))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2580 : Safe (S [zbr,zk,zx,zh,zi,zf,za] 129) :=
  (B [zbr,zk,zx,zh,zi,zf,za] 129 (C (B [zas,zbr,zk,zh,zi,zf,za] 134 Z) (C ha2582 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2575 : Safe (S [zk,zx,zh,zi,zf,zr,zn,za] 128) :=
  (B [zk,zx,zh,zi,zf,zr,zn,za] 128 (C (B [zaz,zk,zx,zh,zi,zf,zn] 132 (C (L [zas,zaz,zk,zh,zi,zf,zn] 137) (C (B [zH,zaz,zx,zh,zi,zf,zn] 135 (C (B [zas,zH,zaz,zh,zi,zf,zn] 140 Z) Z)) Z))) (C ha2580 (C (L [zas,zk,zh,zi,zf,zr,zn,za] 133) (C (B [zH,zx,zh,zi,zf,zr,zn,za] 131 (C (L [zas,zH,zh,zi,zf,zr,zn,za] 136) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2572 : Safe (S [zx,zh,zi,zb,zf,zr,zn,za] 123) :=
  (B [zx,zh,zi,zb,zf,zr,zn,za] 123 (C (L [zaz,zx,zh,zi,zb,zf,zn] 127) (C (L [zbr,zx,zh,zi,zb,zf,za] 124) (C ha2575 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2571 : Safe (S [zh,zi,zb,zf,zr,zn,zj,za] 111) :=
  (B [zh,zi,zb,zf,zr,zn,zj,za] 111 (C ha2572 (C (B [zR,zh,zi,zb,zf,zn,zj,za] 120 (C (L [zah,zR,zh,zi,zb,zf,zn,za] 136) (C (B [zk,zR,zh,zi,zf,zn,zj,za] 125 (C (L [zah,zk,zR,zh,zi,zf,zn,za] 141) (C (B [zaI,zk,zh,zi,zf,zn,zj,za] 128 (C (L [zah,zaI,zk,zh,zi,zf,zn,za] 144) (C (L [zH,zaI,zh,zi,zf,zn,zj,za] 131) Z))) (C (L [zH,zR,zh,zi,zf,zn,zj,za] 128) Z)))) (C (L [zaI,zh,zi,zb,zf,zn,zj,za] 123) Z)))) (C (L [zaz,zh,zi,zb,zf,zn,zj] 115) (C (L [zbr,zh,zi,zb,zf,zj,za] 112) (C (B [zk,zh,zi,zf,zr,zn,zj,za] 116 (C (L [zaz,zk,zh,zi,zf,zn,zj] 120) (C (L [zbr,zk,zh,zi,zf,zj,za] 117) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2378 : Safe (S [zd,zi,zb,zf,zr,zn,zj,za] 110) :=
  (B [zd,zi,zb,zf,zr,zn,zj,za] 110 (C (B [zx,zd,zi,zb,zf,zr,zn,za] 122 (C (B [zR,zx,zd,zi,zb,zf,zn,za] 131 (C (B [zk,zR,zx,zd,zi,zf,zn,za] 136 (C (L [zp,zk,zR,zx,zi,zf,zn,za] 141) (C (L [zaI,zk,zx,zd,zi,zf,zn,za] 139) Z))) (C (L [zp,zR,zx,zi,zb,zf,zn,za] 136) (C (L [zaI,zx,zd,zi,zb,zf,zn,za] 134) Z)))) (C (L [zaz,zx,zd,zi,zb,zf,zn] 126) (C (L [zbr,zx,zd,zi,zb,zf,za] 123) (C (L [zk,zx,zd,zi,zf,zr,zn,za] 127) Z))))) (C (B [zR,zd,zi,zb,zf,zn,zj,za] 119 (C (L [zk,zR,zd,zi,zf,zn,zj,za] 124) Z)) (C (L [zbr,zd,zi,zb,zf,zj,za] 111) (C ha2392 (C (L [zk,zd,zi,zf,zr,zn,zj,za] 115) (C ha2571 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2659 : Safe (S [zbe,zB,zak,zd,zl,zn,za] 138) :=
  (B [zbe,zB,zak,zd,zl,zn,za] 138 (C (L [zM,zbe,zB,zak,zd,zl,zn,za] 169) (C (B [zao,zbe,zB,zak,zd,zl,za] 157 (C (L [zM,zao,zbe,zB,zak,zd,zl,za] 188) Z)) (C (B [zaS,zbe,zB,zak,zd,zl] 148 (C (L [zM,zaS,zbe,zB,zak,zd,zl] 179) (C (L [zeB,zbe,zB,zak,zd,zl] 153) Z))) (C (B [zaB,zbe,zB,zak,zd,zn] 140 (C (L [zM,zaB,zbe,zB,zak,zd,zn] 171) (C (L [zao,zaB,zbe,zB,zak,zd] 159) (C (B [zad,zaB,zbe,zak,zd,zn] 143 (C (L [zM,zad,zaB,zbe,zak,zd,zn] 174) (C (B [zao,zad,zaB,zbe,zak,zd] 162 Z) Z))) Z)))) (C (B [zad,zbe,zak,zd,zl,zn,za] 141 (C (L [zM,zad,zbe,zak,zd,zl,zn,za] 172) (C (B [zao,zad,zbe,zak,zd,zl,za] 160 (C (L [zM,zao,zad,zbe,zak,zd,zl,za] 191) Z)) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2643 : Safe (S [zB,zak,zd,zl,zf,zr,zn,za] 137) :=
  (B [zB,zak,zd,zl,zf,zr,zn,za] 137 (C (L [zao,zB,zak,zd,zl,zf,zr,za] 156) (C (B [zaS,zB,zak,zd,zl,zf,zr] 147 (C (L [zM,zaS,zB,zak,zd,zl,zf,zr] 178) (C (L [zaJ,zaS,zB,zak,zd,zl,zf] 164) (C (B [zad,zaS,zak,zd,zl,zf,zr] 150 (C (L [zM,zad,zaS,zak,zd,zl,zf,zr] 181) Z)) Z)))) (C (B [zaJ,zB,zak,zd,zl,zf,zn,za] 154 (C (L [zM,zaJ,zB,zak,zd,zl,zf,zn,za] 185) (C (B [zao,zaJ,zB,zak,zd,zl,zf,za] 173 (C (L [zM,zao,zaJ,zB,zak,zd,zl,zf,za] 204) Z)) (C (B [zad,zaJ,zak,zd,zl,zf,zn,za] 157 (C (L [zM,zad,zaJ,zak,zd,zl,zf,zn,za] 188) (C (B [zao,zad,zaJ,zak,zd,zl,zf,za] 176 (C (L [zM,zao,zad,zaJ,zak,zd,zl,zf,za] 207) Z)) Z))) Z)))) (C (L [zbV,zB,zak,zd,zl,zf,zn] 147) (C ha2659 (C (B [zaB,zB,zak,zd,zf,zr,zn] 139 (C (L [zao,zaB,zB,zak,zd,zf,zr] 158) (C (B [zaJ,zaB,zB,zak,zd,zf,zn] 156 (C (L [zM,zaJ,zaB,zB,zak,zd,zf,zn] 187) (C (L [zao,zaJ,zaB,zB,zak,zd,zf] 175) (C (B [zad,zaJ,zaB,zak,zd,zf,zn] 159 (C (L [zM,zad,zaJ,zaB,zak,zd,zf,zn] 190) (C (L [zao,zad,zaJ,zaB,zak,zd,zf] 178) Z))) Z)))) (C (B [zad,zaB,zak,zd,zf,zr,zn] 142 (C (L [zM,zad,zaB,zak,zd,zf,zr,zn] 173) (C (L [zao,zad,zaB,zak,zd,zf,zr] 161) Z))) Z)))) (C (B [zad,zak,zd,zl,zf,zr,zn,za] 140 (C (B [zao,zad,zak,zd,zl,zf,zr,za] 159 (C (L [zM,zao,zad,zak,zd,zl,zf,zr,za] 190) (C (L [zbV,zao,zad,zak,zd,zl,zf] 169) Z))) (C (L [zbV,zad,zak,zd,zl,zf,zn] 150) Z))) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2635 : Safe (S [zak,zd,zl,zb,zf,zr,zn,za] 128) :=
  (B [zak,zd,zl,zb,zf,zr,zn,za] 128 (C (L [zao,zak,zd,zl,zb,zf,zr,za] 147) (C (L [zaS,zak,zd,zl,zb,zf,zr] 138) (C (L [zaJ,zak,zd,zl,zb,zf,zn,za] 145) (C (B [zbe,zak,zd,zl,zb,zn,za] 129 (C (L [zao,zbe,zak,zd,zl,zb,za] 148) (C (L [zaS,zbe,zak,zd,zl,zb] 139) (C (L [zaB,zbe,zak,zd,zb,zn] 131) Z)))) (C ha2643 (C (L [zaB,zak,zd,zb,zf,zr,zn] 130) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2624 : Safe (S [zah,zd,zl,zb,zf,zr,zn,za] 127) :=
  (B [zah,zd,zl,zb,zf,zr,zn,za] 127 (C (L [zaS,zah,zd,zl,zb,zf,zr] 137) (C (L [zbe,zah,zd,zl,zb,zn,za] 128) (C (B [zB,zah,zd,zl,zf,zr,zn,za] 136 (C (L [zao,zB,zah,zd,zl,zf,zr,za] 155) (C (L [zaS,zB,zah,zd,zl,zf,zr] 146) (C (L [zaJ,zB,zah,zd,zl,zf,zn,za] 153) (C (L [zbe,zB,zah,zd,zl,zn,za] 137) (C (L [zaB,zB,zah,zd,zf,zr,zn] 138) (C (L [zad,zah,zd,zl,zf,zr,zn,za] 139) Z))))))) (C (L [zaB,zah,zd,zb,zf,zr,zn] 129) (C ha2635 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2756 : Safe (S [zbe,zB,zp,zl,zn,zj,za] 126) :=
  (B [zbe,zB,zp,zl,zn,zj,za] 126 (C (L [zM,zbe,zB,zp,zl,zn,zj,za] 157) (C (B [zao,zbe,zB,zp,zl,zj,za] 145 (C (L [zM,zao,zbe,zB,zp,zl,zj,za] 176) Z)) (C (B [zaS,zbe,zB,zp,zl,zj] 136 (C (L [zM,zaS,zbe,zB,zp,zl,zj] 167) (C (L [zeB,zbe,zB,zp,zl,zj] 141) Z))) (C (B [zaB,zbe,zB,zp,zn,zj] 128 (C (L [zM,zaB,zbe,zB,zp,zn,zj] 159) (C (B [zao,zaB,zbe,zB,zp,zj] 147 (C (L [zM,zao,zaB,zbe,zB,zp,zj] 178) Z)) (C (B [zad,zaB,zbe,zp,zn,zj] 131 (C (L [zM,zad,zaB,zbe,zp,zn,zj] 162) (C (B [zao,zad,zaB,zbe,zp,zj] 150 Z) Z))) Z)))) (C (B [zad,zbe,zp,zl,zn,zj,za] 129 (C (L [zM,zad,zbe,zp,zl,zn,zj,za] 160) (C (B [zao,zad,zbe,zp,zl,zj,za] 148 (C (L [zM,zao,zad,zbe,zp,zl,zj,za] 179) Z)) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2774 : Safe (S [zaB,zB,zp,zf,zr,zn,zj] 127) :=
  (B [zaB,zB,zp,zf,zr,zn,zj] 127 (C (L [zao,zaB,zB,zp,zf,zr,zj] 146) (C (B [zaJ,zaB,zB,zp,zf,zn,zj] 144 (C (L [zM,zaJ,zaB,zB,zp,zf,zn,zj] 175) (C (L [zao,zaJ,zaB,zB,zp,zf,zj] 163) (C (B [zad,zaJ,zaB,zp,zf,zn,zj] 147 (C (L [zM,zad,zaJ,zaB,zp,zf,zn,zj] 178) (C (B [zao,zad,zaJ,zaB,zp,zf,zj] 166 (C (L [zM,zao,zad,zaJ,zaB,zp,zf,zj] 197) (C (L [zbW,zao,zad,zaB,zp,zf,zj] 169) Z))) Z))) Z)))) (C (B [zad,zaB,zp,zf,zr,zn,zj] 130 (C (L [zM,zad,zaB,zp,zf,zr,zn,zj] 161) (C (B [zao,zad,zaB,zp,zf,zr,zj] 149 (C (L [zM,zao,zad,zaB,zp,zf,zr,zj] 180) Z)) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2725 : Safe (S [zB,zp,zl,zf,zr,zn,zj,za] 125) :=
  (B [zB,zp,zl,zf,zr,zn,zj,za] 125 (C (L [zao,zB,zp,zl,zf,zr,zj,za] 144) (C (B [zaS,zB,zp,zl,zf,zr,zj] 135 (C (L [zM,zaS,zB,zp,zl,zf,zr,zj] 166) (C (B [zaJ,zaS,zB,zp,zl,zf,zj] 152 (C (L [zM,zaJ,zaS,zB,zp,zl,zf,zj] 183) (C (B [zad,zaJ,zaS,zp,zl,zf,zj] 155 (C (L [zM,zad,zaJ,zaS,zp,zl,zf,zj] 186) (C (L [zbW,zad,zaS,zp,zl,zf,zj] 158) Z))) Z))) (C (B [zad,zaS,zp,zl,zf,zr,zj] 138 (C (L [zM,zad,zaS,zp,zl,zf,zr,zj] 169) Z)) Z)))) (C (B [zbK,zB,zp,zl,zf,zr,za] 133 (C (B [zM,zbK,zB,zp,zl,zf,zr,za] 164 (C (L [zde,zM,zbK,zB,zp,zl,zf] 176) Z)) (C (B [zaJ,zbK,zB,zp,zl,zf,za] 150 (C (B [zbW,zbK,zB,zp,zl,zf,za] 153 (C (L [zgZ,zbW,zbK,zB,zp,zf] 163) Z)) Z)) (C (B [zbV,zbK,zB,zp,zl,zf] 143 (C (B [zM,zbV,zbK,zB,zp,zl,zf] 174 (C (L [zha,zM,zbK,zB,zp,zl,zf] 179) Z)) Z)) (C (L [zde,zbK,zB,zp,zl,zf] 145) (C (B [zad,zbK,zp,zl,zf,zr,za] 136 (C (B [zde,zad,zbK,zp,zl,zf] 148 Z) Z)) Z)))))) (C (B [zaJ,zB,zp,zl,zf,zn,zj,za] 142 (C (L [zao,zaJ,zB,zp,zl,zf,zj,za] 161) (C (B [zad,zaJ,zp,zl,zf,zn,zj,za] 145 (C (L [zM,zad,zaJ,zp,zl,zf,zn,zj,za] 176) (C (B [zao,zad,zaJ,zp,zl,zf,zj,za] 164 (C (L [zM,zao,zad,zaJ,zp,zl,zf,zj,za] 195) Z)) Z))) Z))) (C (L [zbV,zB,zp,zl,zf,zn,zj] 135) (C (L [zft,zB,zp,zl,zf,zn] 126) (C ha2756 (C ha2774 (C (B [zad,zp,zl,zf,zr,zn,zj,za] 128 (C (B [zao,zad,zp,zl,zf,zr,zj,za] 147 (C (L [zM,zao,zad,zp,zl,zf,zr,zj,za] 178) (C (L [zbV,zao,zad,zp,zl,zf,zj] 157) Z))) (C (L [zbV,zad,zp,zl,zf,zn,zj] 138) (C (L [zft,zad,zp,zl,zf,zn] 129) Z)))) Z))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2708 : Safe (S [zp,zl,zb,zf,zr,zn,zj,za] 116) :=
  (B [zp,zl,zb,zf,zr,zn,zj,za] 116 (C (L [zao,zp,zl,zb,zf,zr,zj,za] 135) (C (L [zaS,zp,zl,zb,zf,zr,zj] 126) (C (B [zbK,zp,zl,zb,zf,zr,za] 124 (C (L [zaJ,zbK,zp,zl,zb,zf,za] 141) (C (L [zbV,zbK,zp,zl,zb,zf] 134) (C (B [zbe,zbK,zp,zl,zb,za] 125 (C (L [zaB,zbe,zbK,zp,zb] 127) Z)) (C (L [zdx,zbK,zp,zl,zf,za] 125) (C (L [zaB,zbK,zp,zb,zf,zr] 126) Z)))))) (C (L [zaJ,zp,zl,zb,zf,zn,zj,za] 133) (C (L [zft,zp,zl,zb,zf,zn] 117) (C (B [zbe,zp,zl,zb,zn,zj,za] 117 (C (L [zao,zbe,zp,zl,zb,zj,za] 136) (C (L [zaS,zbe,zp,zl,zb,zj] 127) (C (L [zcV,zbe,zp,zl,zn,za] 119) (C (L [zaB,zbe,zp,zb,zn,zj] 119) Z))))) (C ha2725 (C (B [zcV,zp,zl,zf,zr,zn,za] 118 (C (L [zao,zcV,zp,zl,zf,zr,za] 137) (C (L [zaS,zcV,zp,zl,zf,zr] 128) (C (L [zaJ,zcV,zp,zl,zf,zn,za] 135) (C (L [zbV,zcV,zp,zl,zf,zn] 128) (C (L [zaB,zcV,zp,zf,zr,zn] 120) Z)))))) (C (L [zaB,zp,zb,zf,zr,zn,zj] 118) Z))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2623 : Safe (S [zd,zl,zb,zf,zr,zn,zj,za] 111) :=
  (B [zd,zl,zb,zf,zr,zn,zj,za] 111 (C ha2624 (C (L [zaS,zd,zl,zb,zf,zr,zj] 121) (C (L [zbK,zd,zl,zb,zf,zr,za] 119) (C (B [zaz,zd,zl,zb,zf,zn,zj] 115 (C (L [zM,zaz,zd,zl,zb,zf,zn,zj] 146) (C (B [zao,zaz,zd,zl,zb,zf,zj] 134 (C (B [zM,zao,zaz,zd,zl,zb,zf,zj] 165 (C (L [zgg,zM,zao,zaz,zd,zl,zb] 175) (C (L [zgY,zM,zao,zaz,zd,zl,zf] 173) Z))) (C (L [zgg,zao,zaz,zd,zl,zb] 144) Z))) Z))) (C (L [zbe,zd,zl,zb,zn,zj,za] 112) (C (B [zB,zd,zl,zf,zr,zn,zj,za] 120 (C (L [zaS,zB,zd,zl,zf,zr,zj] 130) (C (L [zbK,zB,zd,zl,zf,zr,za] 128) (C (L [zbe,zB,zd,zl,zn,zj,za] 121) Z)))) (C (L [zcV,zd,zl,zf,zr,zn,za] 113) (C ha2708 Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2814 : Safe (S [zaz,zx,zm,zl,zb,zn] 113) :=
  (B [zaz,zx,zm,zl,zb,zn] 113 (C (B [zM,zaz,zx,zm,zl,zb,zn] 144 (C (L [zdd,zM,zaz,zm,zl,zb] 145) (C (L [zed,zM,zaz,zm,zl,zb] 147) Z))) (C (B [zaW,zaz,zx,zl,zb,zn] 124 (C (B [zM,zaW,zaz,zx,zl,zb,zn] 155 (C (L [zge,zM,zaW,zaz,zx,zl] 162) (C (L [zdd,zM,zaW,zaz,zl,zb] 156) (C (L [zed,zM,zaW,zaz,zl,zb] 158) (C (L [zgf,zM,zaW,zx,zl,zb,zn] 166) Z))))) (C (L [zdd,zaW,zaz,zl,zb] 125) (C (L [zed,zaW,zaz,zl,zb] 127) Z)))) (C (L [zdd,zaz,zm,zl,zb] 114) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2813 : Safe (S [zx,zm,zl,zb,zr,zn,za] 109) :=
  (B [zx,zm,zl,zb,zr,zn,za] 109 (C ha2814 (C (L [zB,zx,zm,zl,zr,zn,za] 118) (C (B [zas,zm,zl,zb,zr,zn,za] 114 (C (L [zaS,zas,zm,zl,zb,zr] 124) (C (B [zB,zas,zm,zl,zr,zn,za] 123 (C (L [zaS,zB,zas,zm,zl,zr] 133) Z)) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2812 : Safe (S [zm,zl,zb,zr,zn,zj,za] 97) :=
  (B [zm,zl,zb,zr,zn,zj,za] 97 (C ha2813 (C (B [zR,zm,zl,zb,zn,zj,za] 106 (C (L [zah,zR,zm,zl,zb,zn,za] 122) (C (L [zB,zR,zm,zl,zn,zj,za] 115) (C (B [zaI,zm,zl,zb,zn,zj,za] 109 (C (B [zah,zaI,zm,zl,zb,zn,za] 125 (C (L [zB,zah,zaI,zm,zl,zn,za] 134) (C (L [zak,zaI,zm,zl,zb,zn,za] 126) Z))) (C (L [zB,zaI,zm,zl,zn,zj,za] 118) Z))) Z)))) (C (L [zaz,zm,zl,zb,zn,zj] 101) (C (L [zbr,zm,zl,zb,zj,za] 98) (C (B [zk,zm,zl,zr,zn,zj,za] 102 (C (L [zah,zk,zm,zl,zr,zn,za] 118) (C (L [zaz,zk,zm,zl,zn,zj] 106) (C (L [zbr,zk,zm,zl,zj,za] 103) (C (L [zH,zm,zl,zr,zn,zj,za] 105) Z))))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2622 : Safe (S [zl,zb,zf,zr,zn,zj,za] 92) :=
  (B [zl,zb,zf,zr,zn,zj,za] 92 (C ha2623 (C (B [zx,zl,zb,zf,zr,zn,za] 104 (C (B [zR,zx,zl,zb,zf,zn,za] 113 (C (B [zk,zR,zx,zl,zf,zn,za] 118 (C (L [zaI,zk,zx,zl,zf,zn,za] 121) Z)) (C (L [zaI,zx,zl,zb,zf,zn,za] 116) Z))) (C (L [zaz,zx,zl,zb,zf,zn] 108) (C (L [zbr,zx,zl,zb,zf,za] 105) (C (L [zk,zx,zl,zf,zr,zn,za] 109) Z))))) (C (B [zR,zl,zb,zf,zn,zj,za] 101 (C (L [zk,zR,zl,zf,zn,zj,za] 106) Z)) (C (L [zbr,zl,zb,zf,zj,za] 93) (C ha2812 (C (L [zk,zl,zf,zr,zn,zj,za] 97) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2377 : Safe (S [zi,zb,zf,zr,zn,zj,za] 91) :=
  (B [zi,zb,zf,zr,zn,zj,za] 91 (C ha2378 (C (L [zx,zi,zb,zf,zr,zn,za] 103) (C (L [zR,zi,zb,zf,zn,zj,za] 100) (C (B [zm,zi,zb,zr,zn,zj,za] 96 (C (B [zx,zm,zi,zb,zr,zn,za] 108 (C (L [zR,zx,zm,zi,zb,zn,za] 117) (C (L [zbr,zx,zm,zi,zb,za] 109) (C (L [zk,zx,zm,zi,zr,zn,za] 113) Z)))) (C (L [zR,zm,zi,zb,zn,zj,za] 105) (C (L [zk,zm,zi,zr,zn,zj,za] 101) Z)))) (C (L [zk,zi,zf,zr,zn,zj,za] 96) (C ha2622 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2293 : Safe (S [zb,zf,ze,zr,zn,zj,za] 86) :=
  (B [zb,zf,ze,zr,zn,zj,za] 86 (C ha2294 (C (L [zx,zb,zf,ze,zr,zn,za] 98) (C ha2345 (C (L [zR,zb,zf,ze,zn,zj,za] 95) (C ha2377 (C (L [zq,zb,zf,zr,zn,zj,za] 93) (C (B [zm,zb,ze,zr,zn,zj,za] 91 (C (L [zx,zm,zb,ze,zr,zn,za] 103) (C (L [zR,zm,zb,ze,zn,zj,za] 100) (C (L [zq,zm,zb,zr,zn,zj,za] 98) Z)))) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2857 : Safe (S [zq,zd,zC,zf,zr,zn,za] 103) :=
  (B [zq,zd,zC,zf,zr,zn,za] 103 (C (B [zR,zq,zd,zC,zf,zn,za] 112 (C (L [zz,zR,zd,zC,zf,zn,za] 113) Z)) (C (B [zh,zq,zC,zf,zr,zn,za] 104 (C (B [zR,zh,zq,zC,zf,zn,za] 113 (C (B [zz,zR,zh,zC,zf,zn,za] 114 (C (L [zaI,zz,zh,zC,zf,zn,za] 117) Z)) (C (L [zaI,zh,zq,zC,zf,zn,za] 116) Z))) (C (L [zaz,zh,zq,zC,zf,zn] 108) (C (L [zbr,zh,zq,zC,zf,za] 105) (C (B [zz,zh,zC,zf,zr,zn,za] 105 (C (L [zaz,zz,zh,zC,zf,zn] 109) (C (L [zbr,zz,zh,zC,zf,za] 106) Z))) Z))))) (C (L [zz,zd,zC,zf,zr,zn,za] 104) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2874 : Safe (S [zq,zm,zd,zC,zr,zn,za] 108) :=
  (B [zq,zm,zd,zC,zr,zn,za] 108 (C (B [zR,zq,zm,zd,zC,zn,za] 117 (C (L [zp,zR,zq,zm,zC,zn,za] 122) (C (B [zz,zR,zm,zd,zC,zn,za] 118 (C (L [zaS,zz,zR,zm,zd,zC] 128) (C (L [zcq,zz,zR,zm,zd,zn] 120) Z))) (C (L [zaI,zq,zm,zd,zC,zn,za] 120) Z)))) (C (L [zaz,zq,zm,zd,zC,zn] 112) (C (L [zbr,zq,zm,zd,zC,za] 109) (C (B [zh,zq,zm,zC,zr,zn,za] 109 (C (L [zaS,zh,zq,zm,zC,zr] 119) (C (L [zcq,zh,zq,zm,zr,zn] 111) Z))) (C (L [zp,zq,zm,zC,zr,zn,za] 113) (C (B [zz,zm,zd,zC,zr,zn,za] 109 (C (L [zaz,zz,zm,zd,zC,zn] 113) (C (L [zbr,zz,zm,zd,zC,za] 110) (C (L [zp,zz,zm,zC,zr,zn,za] 114) Z)))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2871 : Safe (S [zm,zd,zC,ze,zr,zn,za] 101) :=
  (B [zm,zd,zC,ze,zr,zn,za] 101 (C (B [zR,zm,zd,zC,ze,zn,za] 110 Z) (C (L [zbr,zm,zd,zC,ze,za] 102) (C ha2874 (C (B [zh,zm,zC,ze,zr,zn,za] 102 (C (B [zR,zh,zm,zC,ze,zn,za] 111 (C (L [zaI,zh,zm,zC,ze,zn,za] 114) Z)) (C (L [zaz,zh,zm,zC,ze,zn] 106) (C (L [zbr,zh,zm,zC,ze,za] 103) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2855 : Safe (S [zd,zC,zf,ze,zr,zn,za] 96) :=
  (B [zd,zC,zf,ze,zr,zn,za] 96 (C (L [zR,zd,zC,zf,ze,zn,za] 105) (C ha2857 (C ha2871 (C (B [zh,zC,zf,ze,zr,zn,za] 97 (C (L [zR,zh,zC,zf,ze,zn,za] 106) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2854 : Safe (S [zC,zf,ze,zr,zn,za] 77) :=
  (B [zC,zf,ze,zr,zn,za] 77 (C ha2855 (C (L [zR,zC,zf,ze,zn,za] 86) (C (B [zi,zC,zf,zr,zn,za] 82 (C (B [zR,zi,zC,zf,zn,za] 91 (C (L [zaI,zi,zC,zf,zn,za] 94) Z)) (C (L [zbr,zi,zC,zf,za] 83) (C (B [zm,zi,zC,zr,zn,za] 87 (C (L [zaS,zm,zi,zC,zr] 97) (C (L [zcq,zm,zi,zr,zn] 89) Z))) Z)))) (C (L [zq,zC,zf,zr,zn,za] 84) (C (B [zm,zC,ze,zr,zn,za] 82 (C (L [zR,zm,zC,ze,zn,za] 91) (C (B [zq,zm,zC,zr,zn,za] 89 (C (L [zR,zq,zm,zC,zn,za] 98) (C (L [zz,zm,zC,zr,zn,za] 90) Z))) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2929 : Safe (S [zh,zq,zm,zG,zr,zj,za] 108) :=
  (B [zh,zq,zm,zG,zr,zj,za] 108 (C (L [zx,zh,zq,zm,zG,zr,za] 120) (C (L [zR,zh,zq,zm,zG,zj,za] 117) (C (B [zae,zh,zq,zm,zr,zj,za] 111 (C (B [zx,zae,zh,zq,zm,zr,za] 123 (C (B [zR,zx,zae,zh,zq,zm,za] 132 (C (L [zz,zR,zx,zae,zh,zm,za] 133) (C (L [zal,zR,zx,zh,zq,zm,za] 135) Z))) (C (L [zz,zx,zae,zh,zm,zr,za] 124) (C (L [zal,zx,zh,zq,zm,zr,za] 126) Z)))) (C (L [zR,zae,zh,zq,zm,zj,za] 120) (C (L [zz,zae,zh,zm,zr,zj,za] 112) Z)))) (C (L [zz,zh,zm,zG,zr,zj,za] 109) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2925 : Safe (S [zq,zm,zd,zG,zr,zj,za] 107) :=
  (B [zq,zm,zd,zG,zr,zj,za] 107 (C (L [zx,zq,zm,zd,zG,zr,za] 119) (C (L [zR,zq,zm,zd,zG,zj,za] 116) (C (L [zae,zq,zm,zd,zr,zj,za] 110) (C ha2929 (C (L [zz,zm,zd,zG,zr,zj,za] 108) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2922 : Safe (S [zm,zd,zG,ze,zr,zj,za] 100) :=
  (B [zm,zd,zG,ze,zr,zj,za] 100 (C (L [zx,zm,zd,zG,ze,zr,za] 112) (C (L [zR,zm,zd,zG,ze,zj,za] 109) (C ha2925 (C (L [zae,zm,zd,ze,zr,zj,za] 103) (C (L [zh,zm,zG,ze,zr,zj,za] 101) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2913 : Safe (S [zd,zG,zf,ze,zr,zj,za] 95) :=
  (B [zd,zG,zf,ze,zr,zj,za] 95 (C (L [zx,zd,zG,zf,ze,zr,za] 107) (C (L [zR,zd,zG,zf,ze,zj,za] 104) (C (B [zq,zd,zG,zf,zr,zj,za] 102 (C (L [zx,zq,zd,zG,zf,zr,za] 114) (C (L [zR,zq,zd,zG,zf,zj,za] 111) (C (L [zae,zq,zd,zf,zr,zj,za] 105) (C (L [zh,zq,zG,zf,zr,zj,za] 103) (C (L [zz,zd,zG,zf,zr,zj,za] 103) Z)))))) (C ha2922 (C (L [zae,zd,zf,ze,zr,zj,za] 98) (C (L [zh,zG,zf,ze,zr,zj,za] 96) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2952 : Safe (S [zm,zd,zi,zG,zr,zj,za] 105) :=
  (B [zm,zd,zi,zG,zr,zj,za] 105 (C (B [zx,zm,zd,zi,zG,zr,za] 117 (C (B [zR,zx,zm,zd,zi,zG,za] 126 (C (L [zp,zR,zx,zm,zi,zG,za] 131) (C (L [zas,zR,zm,zd,zi,zG,za] 131) (C (L [zaI,zx,zm,zd,zi,zG,za] 129) Z)))) (C (L [zaz,zx,zm,zd,zi,zG] 121) (C (L [zp,zx,zm,zi,zG,zr,za] 122) Z)))) (C (B [zR,zm,zd,zi,zG,zj,za] 114 (C (L [zp,zR,zm,zi,zG,zj,za] 119) (C (L [zaI,zm,zd,zi,zG,zj,za] 117) Z))) (C (L [zaz,zm,zd,zi,zG,zj] 109) (C (B [zae,zm,zd,zi,zr,zj,za] 108 (C (L [zah,zae,zm,zd,zi,zr,za] 124) (C (B [zR,zae,zm,zd,zi,zj,za] 117 (C (L [zfX,zR,zae,zm,zd,za] 119) Z)) (C (L [zaz,zae,zm,zd,zi,zj] 112) (C (L [zp,zae,zm,zi,zr,zj,za] 113) (C (B [zal,zm,zd,zi,zr,zj,za] 111 (C (L [zah,zal,zm,zd,zi,zr,za] 127) (C (L [zaz,zal,zm,zd,zi,zj] 115) (C (L [zp,zal,zm,zi,zr,zj,za] 116) Z)))) Z)))))) (C (B [zh,zm,zi,zG,zr,zj,za] 106 (C (L [zah,zh,zm,zi,zG,zr,za] 122) (C (L [zaz,zh,zm,zi,zG,zj] 110) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2994 : Safe (S [zae,zh,zi,zf,zr,zj,za] 104) :=
  (B [zae,zh,zi,zf,zr,zj,za] 104 (C (B [zx,zae,zh,zi,zf,zr,za] 116 (C (L [zaz,zx,zae,zh,zi,zf] 120) (C (B [zal,zx,zh,zi,zf,zr,za] 119 (C (B [zaz,zal,zx,zh,zi,zf] 123 Z) (C (L [zas,zal,zh,zi,zf,zr,za] 124) Z))) (C (L [zas,zae,zh,zi,zf,zr,za] 121) Z)))) (C (B [zR,zae,zh,zi,zf,zj,za] 113 (C (L [zah,zR,zae,zh,zi,zf,za] 129) (C (B [zal,zR,zh,zi,zf,zj,za] 116 (C (L [zah,zal,zR,zh,zi,zf,za] 132) (C (B [zaI,zal,zh,zi,zf,zj,za] 119 (C (L [zah,zaI,zal,zh,zi,zf,za] 135) Z)) Z))) (C (L [zaI,zae,zh,zi,zf,zj,za] 116) Z)))) (C (L [zaz,zae,zh,zi,zf,zj] 108) (C (L [zal,zh,zi,zf,zr,zj,za] 107) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2988 : Safe (S [zh,zi,zG,zf,zr,zj,za] 101) :=
  (B [zh,zi,zG,zf,zr,zj,za] 101 (C (B [zx,zh,zi,zG,zf,zr,za] 113 (C (B [zR,zx,zh,zi,zG,zf,za] 122 (C (L [zaI,zx,zh,zi,zG,zf,za] 125) Z)) (C (L [zaz,zx,zh,zi,zG,zf] 117) Z))) (C (L [zR,zh,zi,zG,zf,zj,za] 110) (C ha2994 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2949 : Safe (S [zd,zi,zG,zf,zr,zj,za] 100) :=
  (B [zd,zi,zG,zf,zr,zj,za] 100 (C (L [zx,zd,zi,zG,zf,zr,za] 112) (C (L [zR,zd,zi,zG,zf,zj,za] 109) (C ha2952 (C (B [zae,zd,zi,zf,zr,zj,za] 103 (C (B [zx,zae,zd,zi,zf,zr,za] 115 (C (B [zR,zx,zae,zd,zi,zf,za] 124 (C (L [zp,zR,zx,zae,zi,zf,za] 129) (C (L [zal,zR,zx,zd,zi,zf,za] 127) (C (L [zaI,zx,zae,zd,zi,zf,za] 127) Z)))) (C (L [zaz,zx,zae,zd,zi,zf] 119) (C (L [zal,zx,zd,zi,zf,zr,za] 118) Z)))) (C (B [zR,zae,zd,zi,zf,zj,za] 112 (C (L [zal,zR,zd,zi,zf,zj,za] 115) Z)) (C (L [zal,zd,zi,zf,zr,zj,za] 106) Z)))) (C ha2988 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3020 : Safe (S [zd,zl,zG,zf,zr,zj,za] 101) :=
  (B [zd,zl,zG,zf,zr,zj,za] 101 (C (B [zx,zd,zl,zG,zf,zr,za] 113 (C (B [zaz,zx,zd,zl,zG,zf] 117 (C (L [zas,zaz,zd,zl,zG,zf] 122) Z)) (C (L [zbP,zx,zd,zl,zf,zr] 115) (C (B [zp,zx,zl,zG,zf,zr,za] 118 (C (L [zbe,zp,zx,zl,zG,za] 119) (C (L [zbP,zp,zx,zl,zf,zr] 120) (C (B [zas,zp,zl,zG,zf,zr,za] 123 (C (L [zbe,zas,zp,zl,zG,za] 124) (C (L [zbP,zas,zp,zl,zf,zr] 125) (C (L [zaB,zas,zp,zG,zf,zr] 125) Z)))) Z)))) (C (L [zas,zd,zl,zG,zf,zr,za] 118) Z))))) (C (B [zR,zd,zl,zG,zf,zj,za] 110 (C (L [zah,zR,zd,zl,zG,zf,za] 126) (C (B [zp,zR,zl,zG,zf,zj,za] 115 (C (L [zah,zp,zR,zl,zG,zf,za] 131) Z)) (C (B [zaI,zd,zl,zG,zf,zj,za] 113 (C (L [zah,zaI,zd,zl,zG,zf,za] 129) (C (B [zp,zaI,zl,zG,zf,zj,za] 118 (C (B [zah,zp,zaI,zl,zG,zf,za] 134 (C (L [zbP,zah,zp,zaI,zl,zf] 136) (C (L [zak,zp,zaI,zl,zG,zf,za] 135) Z))) (C (L [zbP,zp,zaI,zl,zf,zj] 120) Z))) Z))) Z)))) (C (L [zaz,zd,zl,zG,zf,zj] 105) (C (L [zp,zl,zG,zf,zr,zj,za] 106) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3048 : Safe (S [zm,zl,zG,zr,zj,za] 87) :=
  (B [zm,zl,zG,zr,zj,za] 87 (C (B [zx,zm,zl,zG,zr,za] 99 (C (B [zR,zx,zm,zl,zG,za] 108 (C (L [zas,zR,zm,zl,zG,za] 113) (C (L [zaI,zx,zm,zl,zG,za] 111) Z))) (C (L [zaz,zx,zm,zl,zG] 103) Z))) (C (B [zR,zm,zl,zG,zj,za] 96 (C (L [zaI,zm,zl,zG,zj,za] 99) Z)) (C (B [zae,zm,zl,zr,zj,za] 90 (C (L [zah,zae,zm,zl,zr,za] 106) (C (B [zR,zae,zm,zl,zj,za] 99 (C (L [zaB,zR,zae,zm,zj] 101) Z)) (C (L [zaz,zae,zm,zl,zj] 94) (C (L [zal,zm,zl,zr,zj,za] 93) Z))))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3019 : Safe (S [zl,zG,zf,zr,zj,za] 82) :=
  (B [zl,zG,zf,zr,zj,za] 82 (C ha3020 (C (L [zx,zl,zG,zf,zr,za] 94) (C (L [zR,zl,zG,zf,zj,za] 91) (C ha3048 (C (B [zae,zl,zf,zr,zj,za] 85 (C (B [zx,zae,zl,zf,zr,za] 97 (C (B [zR,zx,zae,zl,zf,za] 106 (C (L [zal,zR,zx,zl,zf,za] 109) (C (L [zaI,zx,zae,zl,zf,za] 109) Z))) (C (L [zaz,zx,zae,zl,zf] 101) (C (L [zal,zx,zl,zf,zr,za] 100) Z)))) (C (B [zR,zae,zl,zf,zj,za] 94 (C (L [zal,zR,zl,zf,zj,za] 97) Z)) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2948 : Safe (S [zi,zG,zf,zr,zj,za] 81) :=
  (B [zi,zG,zf,zr,zj,za] 81 (C ha2949 (C (L [zx,zi,zG,zf,zr,za] 93) (C (L [zR,zi,zG,zf,zj,za] 90) (C (B [zm,zi,zG,zr,zj,za] 86 (C (L [zx,zm,zi,zG,zr,za] 98) (C (L [zR,zm,zi,zG,zj,za] 95) (C (B [zae,zm,zi,zr,zj,za] 89 (C (L [zx,zae,zm,zi,zr,za] 101) (C (L [zR,zae,zm,zi,zj,za] 98) Z))) Z)))) (C (L [zae,zi,zf,zr,zj,za] 84) (C ha3019 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2912 : Safe (S [zG,zf,ze,zr,zj,za] 76) :=
  (B [zG,zf,ze,zr,zj,za] 76 (C ha2913 (C (L [zx,zG,zf,ze,zr,za] 88) (C ha2948 (C (L [zq,zG,zf,zr,zj,za] 83) (C (L [zm,zG,ze,zr,zj,za] 81) (C (L [zae,zf,ze,zr,zj,za] 79) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3075 : Safe (S [zd,zam,zf,ze,zn,zj,za] 93) :=
  (B [zd,zam,zf,ze,zn,zj,za] 93 (C (L [zx,zd,zam,zf,ze,zn,za] 105) (C (B [zq,zd,zam,zf,zn,zj,za] 100 (C (L [zx,zq,zd,zam,zf,zn,za] 112) (C (B [zh,zq,zam,zf,zn,zj,za] 101 (C (L [zx,zh,zq,zam,zf,zn,za] 113) (C (L [zz,zh,zam,zf,zn,zj,za] 102) Z))) (C (L [zz,zd,zam,zf,zn,zj,za] 101) Z)))) (C (B [zm,zd,zam,ze,zn,zj,za] 98 (C (L [zx,zm,zd,zam,ze,zn,za] 110) (C (B [zq,zm,zd,zam,zn,zj,za] 105 (C (L [zx,zq,zm,zd,zam,zn,za] 117) (C (B [zh,zq,zm,zam,zn,zj,za] 106 (C (B [zx,zh,zq,zm,zam,zn,za] 118 (C (L [zz,zx,zh,zm,zam,zn,za] 119) Z)) (C (L [zz,zh,zm,zam,zn,zj,za] 107) Z))) (C (L [zz,zm,zd,zam,zn,zj,za] 106) Z)))) (C (L [zh,zm,zam,ze,zn,zj,za] 99) Z)))) (C (L [zh,zam,zf,ze,zn,zj,za] 94) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3099 : Safe (S [zd,zi,zam,zf,zn,zj,za] 98) :=
  (B [zd,zi,zam,zf,zn,zj,za] 98 (C (B [zx,zd,zi,zam,zf,zn,za] 110 Z) (C (B [zm,zd,zi,zam,zn,zj,za] 103 (C (L [zah,zm,zd,zi,zam,zn,za] 119) (C (L [zcy,zm,zd,zi,zn,zj,za] 110) (C (L [zp,zm,zi,zam,zn,zj,za] 108) Z)))) (C (B [zh,zi,zam,zf,zn,zj,za] 99 (C (B [zx,zh,zi,zam,zf,zn,za] 111 (C (B [zcy,zx,zh,zi,zf,zn,za] 118 (C (B [zas,zcy,zh,zi,zf,zn,za] 123 (C (L [zaS,zas,zcy,zh,zi,zf] 133) Z)) Z)) (C (L [zas,zh,zi,zam,zf,zn,za] 116) Z))) (C (L [zcy,zh,zi,zf,zn,zj,za] 106) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3098 : Safe (S [zi,zam,zf,zn,zj,za] 79) :=
  (B [zi,zam,zf,zn,zj,za] 79 (C ha3099 (C (L [zx,zi,zam,zf,zn,za] 91) (C (B [zm,zi,zam,zn,zj,za] 84 (C (L [zx,zm,zi,zam,zn,za] 96) Z)) (C (B [zl,zam,zf,zn,zj,za] 80 (C (B [zx,zl,zam,zf,zn,za] 92 Z) (C (B [zm,zl,zam,zn,zj,za] 85 (C (L [zah,zm,zl,zam,zn,za] 101) (C (L [zcy,zm,zl,zn,zj,za] 92) Z))) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3074 : Safe (S [zam,zf,ze,zn,zj,za] 74) :=
  (B [zam,zf,ze,zn,zj,za] 74 (C ha3075 (C (L [zx,zam,zf,ze,zn,za] 86) (C (B [zG,zam,zf,ze,zj,za] 81 (C (L [zah,zG,zam,zf,ze,za] 97) (C (L [zcy,zG,zf,ze,zj,za] 88) Z))) (C ha3098 (C (L [zq,zam,zf,zn,zj,za] 81) (C (L [zm,zam,ze,zn,zj,za] 79) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2292 : Safe (S [zf,ze,zr,zn,zj,za] 69) :=
  (B [zf,ze,zr,zn,zj,za] 69 (C ha2293 (C (L [zd,zf,ze,zr,zn,zj,za] 88) (C ha2854 (C ha2912 (C ha3074 (C (B [zi,zf,zr,zn,zj,za] 74 (C (L [zd,zi,zf,zr,zn,zj,za] 93) (C (L [zm,zi,zr,zn,zj,za] 79) (C (B [zl,zf,zr,zn,zj,za] 75 (C (B [zd,zl,zf,zr,zn,zj,za] 94 (C (L [zx,zd,zl,zf,zr,zn,za] 106) (C (L [zR,zd,zl,zf,zn,zj,za] 103) (C (L [zm,zd,zl,zr,zn,zj,za] 99) (C (L [zh,zl,zf,zr,zn,zj,za] 95) Z))))) (C (L [zx,zl,zf,zr,zn,za] 87) (C (L [zm,zl,zr,zn,zj,za] 80) Z)))) Z)))) (C (L [zm,ze,zr,zn,zj,za] 74) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2283 : Safe (S [ze,zai,zr,zn,zj,za] 67) :=
  (B [ze,zai,zr,zn,zj,za] 67 (C (L [zb,ze,zai,zr,zn,zj,za] 84) (C (B [zC,ze,zai,zr,zn,za] 75 (C (L [zb,zC,ze,zai,zr,zn,za] 92) (C (L [zG,zC,ze,zai,zr,za] 82) (C (L [zam,zC,ze,zai,zn,za] 80) (C (L [zi,zC,zai,zr,zn,za] 80) Z))))) (C (L [zG,ze,zai,zr,zj,za] 74) (C (L [zam,ze,zai,zn,zj,za] 72) (C ha2292 (C (L [zi,zai,zr,zn,zj,za] 72) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3151 : Safe (S [zap,zx,zd,zb,zf,zn,za] 115) :=
  (B [zap,zx,zd,zb,zf,zn,za] 115 (C (L [zB,zap,zx,zd,zf,zn,za] 124) (C (B [zp,zap,zx,zb,zf,zn,za] 120 (C (L [zaS,zp,zap,zx,zb,zf] 130) (C (B [zB,zp,zap,zx,zf,zn,za] 129 (C (L [zao,zB,zp,zap,zx,zf,za] 148) (C (L [zaS,zB,zp,zap,zx,zf] 139) (C (L [zad,zp,zap,zx,zf,zn,za] 132) Z)))) (C (B [zas,zp,zap,zb,zf,zn,za] 125 (C (L [zao,zas,zp,zap,zb,zf,za] 144) (C (L [zaS,zas,zp,zap,zb,zf] 135) Z))) Z)))) (C (B [zas,zap,zd,zb,zf,zn,za] 120 (C (L [zaS,zas,zap,zd,zb,zf] 130) (C (L [zB,zas,zap,zd,zf,zn,za] 129) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3146 : Safe (S [zx,zX,zd,zb,zf,zn,za] 112) :=
  (B [zx,zX,zd,zb,zf,zn,za] 112 (C (L [zB,zx,zX,zd,zf,zn,za] 121) (C (B [zp,zx,zX,zb,zf,zn,za] 117 (C (L [zB,zp,zx,zX,zf,zn,za] 126) (C (L [zas,zp,zX,zb,zf,zn,za] 122) Z))) (C ha3151 (C (L [zas,zX,zd,zb,zf,zn,za] 117) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3145 : Safe (S [zX,zd,zb,zf,zn,zj,za] 100) :=
  (B [zX,zd,zb,zf,zn,zj,za] 100 (C ha3146 (C (B [zk,zX,zd,zf,zn,zj,za] 105 (C (L [zah,zk,zX,zd,zf,zn,za] 121) (C (L [zp,zk,zX,zf,zn,zj,za] 110) (C (B [zap,zk,zd,zf,zn,zj,za] 108 (C (L [zah,zap,zk,zd,zf,zn,za] 124) (C (L [zp,zap,zk,zf,zn,zj,za] 113) (C (L [zH,zap,zd,zf,zn,zj,za] 111) Z)))) Z)))) (C (L [zp,zX,zb,zf,zn,zj,za] 105) (C (L [zap,zd,zb,zf,zn,zj,za] 103) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3185 : Safe (S [zh,zb,zf,zE,zn,zj,za] 94) :=
  (B [zh,zb,zf,zE,zn,zj,za] 94 (C (B [zx,zh,zb,zf,zE,zn,za] 106 (C (B [zk,zx,zh,zf,zE,zn,za] 111 (C (B [zao,zk,zx,zh,zf,zE,za] 130 (C (L [zM,zao,zk,zx,zh,zf,zE,za] 161) (C (L [zbS,zao,zk,zx,zf,zE,za] 141) Z))) (C (B [zaS,zk,zx,zh,zf,zE] 121 (C (L [zM,zaS,zk,zx,zh,zf,zE] 152) (C (L [zbS,zaS,zk,zx,zf,zE] 132) Z))) Z))) (C (L [zB,zx,zh,zf,zE,zn,za] 115) (C (L [zas,zh,zb,zf,zE,zn,za] 111) Z)))) (C (B [zk,zh,zf,zE,zn,zj,za] 99 (C (L [zah,zk,zh,zf,zE,zn,za] 115) Z)) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3141 : Safe (S [zd,zb,zf,zE,zn,zj,za] 93) :=
  (B [zd,zb,zf,zE,zn,zj,za] 93 (C (B [zx,zd,zb,zf,zE,zn,za] 105 (C (B [zk,zx,zd,zf,zE,zn,za] 110 (C (L [zp,zk,zx,zf,zE,zn,za] 115) Z)) Z)) (C ha3145 (C (B [zm,zd,zb,zE,zn,zj,za] 98 (C (L [zah,zm,zd,zb,zE,zn,za] 114) (C (B [zk,zm,zd,zE,zn,zj,za] 103 (C (L [zah,zk,zm,zd,zE,zn,za] 119) (C (B [zp,zk,zm,zE,zn,zj,za] 108 (C (L [zah,zp,zk,zm,zE,zn,za] 124) (C (L [zH,zp,zm,zE,zn,zj,za] 111) Z))) (C (L [zH,zm,zd,zE,zn,zj,za] 106) Z)))) (C (L [zp,zm,zb,zE,zn,zj,za] 103) Z)))) (C (L [zk,zd,zf,zE,zn,zj,za] 98) (C ha3185 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3140 : Safe (S [zb,zf,zE,zn,zj,za] 74) :=
  (B [zb,zf,zE,zn,zj,za] 74 (C ha3141 (C (L [zx,zb,zf,zE,zn,za] 86) (C (B [zX,zb,zf,zn,zj,za] 81 (C (L [zx,zX,zb,zf,zn,za] 93) (C (L [zk,zX,zf,zn,zj,za] 86) Z))) (C (B [zm,zb,zE,zn,zj,za] 79 (C (B [zx,zm,zb,zE,zn,za] 91 (C (L [zk,zx,zm,zE,zn,za] 96) Z)) (C (B [zX,zm,zb,zn,zj,za] 86 (C (B [zx,zX,zm,zb,zn,za] 98 (C (B [zk,zx,zX,zm,zn,za] 103 (C (L [zap,zk,zx,zm,zn,za] 106) Z)) (C (L [zap,zx,zm,zb,zn,za] 101) Z))) (C (L [zk,zX,zm,zn,zj,za] 91) (C (L [zap,zm,zb,zn,zj,za] 89) Z)))) (C (L [zk,zm,zE,zn,zj,za] 84) Z)))) (C (L [zk,zf,zE,zn,zj,za] 79) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3226 : Safe (S [zX,zd,zG,zf,zj,za] 90) :=
  (B [zX,zd,zG,zf,zj,za] 90 (C (B [zx,zX,zd,zG,zf,za] 102 (C (L [zp,zx,zX,zG,zf,za] 107) (C (L [zap,zx,zd,zG,zf,za] 105) Z))) (C (B [zae,zX,zd,zf,zj,za] 93 (C (B [zx,zae,zX,zd,zf,za] 105 (C (L [zgh,zx,zae,zd,zf] 107) Z)) (C (L [zp,zae,zX,zf,zj,za] 98) (C (B [zap,zae,zd,zf,zj,za] 96 (C (L [zah,zap,zae,zd,zf,za] 112) (C (L [zp,zap,zae,zf,zj,za] 101) (C (L [zal,zap,zd,zf,zj,za] 99) Z)))) (C (L [zal,zX,zd,zf,zj,za] 96) Z))))) (C (B [zh,zX,zG,zf,zj,za] 91 (C (L [zah,zh,zX,zG,zf,za] 107) (C (L [zap,zh,zG,zf,zj,za] 94) Z))) (C (L [zap,zd,zG,zf,zj,za] 93) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3243 : Safe (S [zm,zd,zG,zE,zj,za] 88) :=
  (B [zm,zd,zG,zE,zj,za] 88 (C (B [zx,zm,zd,zG,zE,za] 100 (C (L [zp,zx,zm,zG,zE,za] 105) Z)) (C (B [zX,zm,zd,zG,zj,za] 95 (C (L [zah,zX,zm,zd,zG,za] 111) (C (L [zp,zX,zm,zG,zj,za] 100) (C (B [zap,zm,zd,zG,zj,za] 98 (C (L [zah,zap,zm,zd,zG,za] 114) (C (L [zbP,zap,zm,zd,zj] 100) (C (B [zp,zap,zm,zG,zj,za] 103 (C (B [zah,zp,zap,zm,zG,za] 119 (C (L [zbP,zah,zp,zap,zm] 121) (C (B [zak,zp,zap,zm,zG,za] 120 (C (L [zbP,zak,zp,zap,zm] 122) Z)) Z))) (C (L [zbP,zp,zap,zm,zj] 105) Z))) Z)))) Z)))) (C (B [zae,zm,zd,zE,zj,za] 91 (C (L [zah,zae,zm,zd,zE,za] 107) (C (L [zp,zae,zm,zE,zj,za] 96) (C (B [zal,zm,zd,zE,zj,za] 94 (C (L [zah,zal,zm,zd,zE,za] 110) (C (B [zp,zal,zm,zE,zj,za] 99 (C (L [zah,zp,zal,zm,zE,za] 115) Z)) Z))) Z)))) (C (B [zh,zm,zG,zE,zj,za] 89 (C (L [zah,zh,zm,zG,zE,za] 105) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3224 : Safe (S [zd,zG,zf,zE,zj,za] 83) :=
  (B [zd,zG,zf,zE,zj,za] 83 (C (L [zx,zd,zG,zf,zE,za] 95) (C ha3226 (C ha3243 (C (B [zae,zd,zf,zE,zj,za] 86 (C (B [zx,zae,zd,zf,zE,za] 98 (C (L [zal,zx,zd,zf,zE,za] 101) Z)) (C (L [zal,zd,zf,zE,zj,za] 89) Z))) (C (B [zh,zG,zf,zE,zj,za] 84 (C (B [zx,zh,zG,zf,zE,za] 96 Z) (C (B [zae,zh,zf,zE,zj,za] 87 (C (B [zx,zae,zh,zf,zE,za] 99 (C (B [zas,zae,zh,zf,zE,za] 104 Z) Z)) (C (L [zal,zh,zf,zE,zj,za] 90) Z))) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3223 : Safe (S [zG,zf,zE,zj,za] 64) :=
  (B [zG,zf,zE,zj,za] 64 (C ha3224 (C (L [zx,zG,zf,zE,za] 76) (C (L [zX,zG,zf,zj,za] 71) (C (B [zm,zG,zE,zj,za] 69 (C (L [zx,zm,zG,zE,za] 81) (C (B [zX,zm,zG,zj,za] 76 (C (L [zx,zX,zm,zG,za] 88) (C (B [zae,zX,zm,zj,za] 79 (C (B [zx,zae,zX,zm,za] 91 (C (L [zap,zx,zae,zm,za] 94) (C (L [zal,zx,zX,zm,za] 94) Z))) (C (L [zap,zae,zm,zj,za] 82) (C (L [zal,zX,zm,zj,za] 82) Z)))) Z))) (C (L [zae,zm,zE,zj,za] 72) Z)))) (C (L [zae,zf,zE,zj,za] 67) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3139 : Safe (S [zf,zE,zn,zj,za] 57) :=
  (B [zf,zE,zn,zj,za] 57 (C ha3140 (C (B [zd,zf,zE,zn,zj,za] 76 (C (L [zx,zd,zf,zE,zn,za] 88) (C (L [zX,zd,zf,zn,zj,za] 83) (C (L [zm,zd,zE,zn,zj,za] 81) (C (L [zh,zf,zE,zn,zj,za] 77) Z))))) (C (B [zC,zf,zE,zn,za] 65 (C (B [zX,zC,zf,zn,za] 72 (C (B [zap,zC,zf,zn,za] 75 (C (L [zcq,zap,zf,zn] 77) Z)) Z)) Z)) (C ha3223 (C (L [zX,zf,zn,zj,za] 64) (C (L [zm,zE,zn,zj,za] 62) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3135 : Safe (S [zE,zai,zn,zj,za] 55) :=
  (B [zE,zai,zn,zj,za] 55 (C (L [zb,zE,zai,zn,zj,za] 72) (C (L [zC,zE,zai,zn,za] 63) (C (L [zG,zE,zai,zj,za] 62) (C ha3139 (C (B [zF,zai,zn,zj,za] 58 (C (L [zb,zF,zai,zn,zj,za] 75) (C (B [zC,zF,zai,zn,za] 66 (C (B [zb,zC,zF,zai,zn,za] 83 (C (L [zd,zb,zC,zF,zai,zn,za] 102) (C (B [zG,zb,zC,zF,zai,za] 90 (C (L [zd,zG,zb,zC,zF,zai,za] 109) (C (L [zae,zb,zC,zF,zai,za] 93) Z))) Z))) (C (L [zd,zC,zF,zai,zn,za] 85) (C (L [zG,zC,zF,zai,za] 73) Z)))) (C (L [zG,zF,zai,zj,za] 65) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2282 : Safe (S [zai,zr,zn,zj,za] 54) :=
  (B [zai,zr,zn,zj,za] 54 (C ha2283 (C ha3135 (C (L [zf,zr,zn,zj,za] 56) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3313 : Safe (S [zaJ,zx,ze,zT,zn] 88) :=
  (B [zaJ,zx,ze,zT,zn] 88 (C (L [zM,zaJ,zx,ze,zT,zn] 119) (C (B [zao,zaJ,zx,ze,zT] 107 (C (B [zM,zao,zaJ,zx,ze,zT] 138 (C (L [zgi,zM,zao,zaJ,zx,ze] 158) (C (L [zbW,zM,zao,zx,ze,zT] 141) Z))) (C (L [zgi,zao,zaJ,zx,ze] 127) (C (B [zdf,zao,zaJ,zx] 111 (C (L [zcX,zdf,zao,zaJ] 128) Z)) (C (L [zbW,zao,zx,ze,zT] 110) Z))))) (C (B [zdf,zaJ,zx,zn] 92 (C (L [zM,zdf,zaJ,zx,zn] 123) (C (L [zdd,zdf,zaJ] 93) (C (L [zbW,zdf,zx,zn] 95) Z)))) (C (L [zdd,zaJ,ze,zT] 89) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3307 : Safe (S [zx,ze,zT,zr,zn] 71) :=
  (B [zx,ze,zT,zr,zn] 71 (C (L [zM,zx,ze,zT,zr,zn] 102) (C (B [zao,zx,ze,zT,zr] 90 (C (L [zM,zao,zx,ze,zT,zr] 121) (C (B [zdf,zao,zx,zr] 94 (C (L [zM,zdf,zao,zx,zr] 125) Z)) Z))) (C ha3313 (C (B [zdf,zx,zr,zn] 75 (C (L [zM,zdf,zx,zr,zn] 106) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3330 : Safe (S [zR,ze,zT,zn,zj] 68) :=
  (B [zR,ze,zT,zn,zj] 68 (C (B [zah,zR,ze,zT,zn] 84 (C (L [zak,zR,ze,zT,zn] 85) Z)) (C (B [zbT,zR,ze,zn,zj] 80 (C (B [zah,zbT,zR,ze,zn] 96 (C (B [zak,zbT,zR,ze,zn] 97 Z) Z)) (C (L [zbK,zbT,zR,ze] 88) Z))) (C (L [zfp,zR,ze,zn] 73) (C (B [zaI,ze,zT,zn,zj] 71 (C (B [zah,zaI,ze,zT,zn] 87 (C (L [zfu,zah,zaI,zn] 89) (C (B [zak,zaI,ze,zT,zn] 88 (C (L [zfu,zak,zaI,zn] 90) Z)) Z))) (C (L [zbK,zaI,ze,zT] 79) (C (B [zbT,zaI,ze,zn,zj] 83 (C (L [zbK,zbT,zaI,ze] 91) (C (L [zeb,zbT,zaI,zn] 89) Z))) (C (L [zfp,zaI,ze,zn] 76) (C (L [zfu,zaI,zn,zj] 73) Z)))))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3306 : Safe (S [ze,zT,zr,zn,zj] 59) :=
  (B [ze,zT,zr,zn,zj] 59 (C ha3307 (C ha3330 (C (L [zbr,ze,zT,zj] 60) (C (L [zbT,ze,zr,zn,zj] 71) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3305 : Safe (S [zT,zr,zn,zj] 46) :=
  (B [zT,zr,zn,zj] 46 (C ha3306 (C (L [zaH,zr,zn,zj] 50) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3369 : Safe (S [zb,zam,zC,zbc,ze,za] 89) :=
  (B [zb,zam,zC,zbc,ze,za] 89 (C (L [zd,zb,zam,zC,zbc,ze,za] 108) (C (B [zi,zb,zam,zC,zbc,za] 94 (C (B [zd,zi,zb,zam,zC,zbc,za] 113 (C (L [zk,zd,zi,zam,zC,zbc,za] 118) (C (B [zh,zi,zb,zam,zC,zbc,za] 114 (C (L [zgj,zh,zi,zb,zam,zC,za] 123) (C (L [zcy,zh,zi,zb,zC,zbc,za] 121) (C (L [zk,zh,zi,zam,zC,zbc,za] 119) Z)))) Z))) (C (L [zk,zi,zam,zC,zbc,za] 99) (C (B [zl,zb,zam,zC,zbc,za] 95 (C (L [zk,zl,zam,zC,zbc,za] 100) Z)) Z)))) (C (L [zq,zb,zam,zC,zbc,za] 96) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3368 : Safe (S [zam,zC,zbc,ze,za] 72) :=
  (B [zam,zC,zbc,ze,za] 72 (C ha3369 (C (L [zd,zam,zC,zbc,ze,za] 91) (C (L [zi,zam,zC,zbc,za] 77) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3363 : Safe (S [zC,zbc,ze,zr,za] 67) :=
  (B [zC,zbc,ze,zr,za] 67 (C (B [zb,zC,zbc,ze,zr,za] 84 (C (L [zd,zb,zC,zbc,ze,zr,za] 103) (C (L [zi,zb,zC,zbc,zr,za] 89) Z))) (C (L [zd,zC,zbc,ze,zr,za] 86) (C ha3368 (C (L [zi,zC,zbc,zr,za] 72) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3359 : Safe (S [zbc,ze,zr,zj,za] 59) :=
  (B [zbc,ze,zr,zj,za] 59 (C (B [zb,zbc,ze,zr,zj,za] 76 (C (L [zd,zb,zbc,ze,zr,zj,za] 95) (C (L [zi,zb,zbc,zr,zj,za] 81) Z))) (C ha3363 (C (B [zam,zbc,ze,zj,za] 64 (C (B [zb,zam,zbc,ze,zj,za] 81 (C (L [zd,zb,zam,zbc,ze,zj,za] 100) (C (B [zi,zb,zam,zbc,zj,za] 86 (C (L [zd,zi,zb,zam,zbc,zj,za] 105) (C (L [zl,zb,zam,zbc,zj,za] 87) Z))) Z))) (C (L [zd,zam,zbc,ze,zj,za] 83) (C (L [zi,zam,zbc,zj,za] 69) Z)))) (C (L [zi,zbc,zr,zj,za] 64) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3397 : Safe (S [zx,zb,zg,zbD,zr,za] 87) :=
  (B [zx,zb,zg,zbD,zr,za] 87 (C (B [zR,zx,zb,zg,zbD,za] 96 (C (B [zdg,zR,zx,zb,zg] 97 (C (L [zU,zdg,zR,zx,zb] 108) (C (L [zB,zdg,zR,zx,zg] 106) (C (L [zas,zdg,zR,zb,zg] 102) (C (L [zaI,zdg,zx,zb,zg] 100) Z))))) (C (B [zk,zR,zx,zg,zbD,za] 101 (C (L [zhb,zk,zR,zx,zg] 106) (C (L [zU,zk,zR,zx,zbD,za] 112) (C (L [zaI,zk,zx,zg,zbD,za] 104) (C (L [zH,zR,zx,zg,zbD,za] 104) Z))))) (C (L [zaI,zx,zb,zg,zbD,za] 99) Z)))) (C (L [zaz,zx,zb,zg,zbD] 91) (C (L [zdg,zx,zb,zg,zr] 88) (C (B [zk,zx,zg,zbD,zr,za] 92 (C (L [zaz,zk,zx,zg,zbD] 96) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3396 : Safe (S [zb,zg,zbD,zr,zj,za] 75) :=
  (B [zb,zg,zbD,zr,zj,za] 75 (C ha3397 (C (B [zR,zb,zg,zbD,zj,za] 84 (C (L [zdg,zR,zb,zg,zj] 85) (C (L [zk,zR,zg,zbD,zj,za] 89) Z))) (C (L [zdg,zb,zg,zr,zj] 76) (C (L [zk,zg,zbD,zr,zj,za] 80) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3426 : Safe (S [zah,zcB,zg,zr,za] 78) :=
  (B [zah,zcB,zg,zr,za] 78 (C (B [zU,zah,zcB,zr,za] 89 (C (L [zM,zU,zah,zcB,zr,za] 120) (C (B [zaJ,zU,zah,zcB,za] 106 (C (B [zbW,zU,zah,zcB,za] 109 Z) Z)) (C (L [zbV,zU,zah,zcB] 99) (C (L [zde,zU,zah,zcB] 101) Z))))) (C (L [zeC,zah,zg,zr,za] 89) (C (B [zak,zcB,zg,zr,za] 79 (C (L [zaJ,zak,zcB,zg,za] 96) (C (L [zbV,zak,zcB,zg] 89) (C (B [zeC,zak,zg,zr,za] 90 (C (L [zaJ,zeC,zak,zg,za] 107) (C (L [zbV,zeC,zak,zg] 100) Z))) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3425 : Safe (S [zcB,zg,zr,zj,za] 62) :=
  (B [zcB,zg,zr,zj,za] 62 (C ha3426 (C (B [zU,zcB,zr,zj,za] 73 (C (L [zeC,zU,zr,zj,za] 84) Z)) (C (L [zdc,zcB,zr,za] 66) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3395 : Safe (S [zg,zbD,zr,zj,za] 58) :=
  (B [zg,zbD,zr,zj,za] 58 (C ha3396 (C (L [zd,zg,zbD,zr,zj,za] 77) (C (B [zam,zg,zbD,zj,za] 63 (C (B [zx,zam,zg,zbD,za] 75 (C (L [zdg,zx,zam,zg] 76) (C (L [zcy,zx,zg,zbD,za] 82) Z))) (C (L [zdg,zam,zg,zj] 64) Z))) (C ha3425 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3355 : Safe (S [ze,zbD,zr,zj,za] 57) :=
  (B [ze,zbD,zr,zj,za] 57 (C (L [zb,ze,zbD,zr,zj,za] 74) (C (L [zC,ze,zbD,zr,za] 65) (C (L [zam,ze,zbD,zj,za] 62) (C ha3359 (C (L [zcB,ze,zr,zj,za] 61) (C ha3395 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3446 : Safe (S [zbc,zE,zj,za] 47) :=
  (B [zbc,zE,zj,za] 47 (C (L [zb,zbc,zE,zj,za] 64) (C (B [zC,zbc,zE,za] 55 (C (B [zb,zC,zbc,zE,za] 72 (C (L [zd,zb,zC,zbc,zE,za] 91) (C (L [zX,zb,zC,zbc,za] 79) Z))) (C (L [zd,zC,zbc,zE,za] 74) Z))) (C (B [zF,zbc,zj,za] 50 (C (B [zb,zF,zbc,zj,za] 67 (C (B [zd,zb,zF,zbc,zj,za] 86 (C (L [zx,zd,zb,zF,zbc,za] 98) (C (L [zh,zb,zF,zbc,zj,za] 87) Z))) (C (L [zx,zb,zF,zbc,za] 79) Z))) (C (L [zd,zF,zbc,zj,za] 69) (C (B [zC,zF,zbc,za] 58 (C (B [zd,zC,zF,zbc,za] 77 (C (B [zh,zC,zF,zbc,za] 78 (C (L [zgj,zh,zC,zF,za] 87) Z)) Z)) Z)) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3443 : Safe (S [zE,zbD,zj,za] 45) :=
  (B [zE,zbD,zj,za] 45 (C (L [zb,zE,zbD,zj,za] 62) (C (L [zC,zE,zbD,za] 53) (C ha3446 (C (L [zcB,zE,zj,za] 49) (C (L [zF,zbD,zj,za] 48) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3354 : Safe (S [zbD,zr,zj,za] 44) :=
  (B [zbD,zr,zj,za] 44 (C ha3355 (C ha3443 (C (L [zbc,zr,zj,za] 46) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3495 : Safe (S [zb,zg,zE,zn,zj,za,3] 75) :=
  (B [zb,zg,zE,zn,zj,za,3] 75 (C (L [zd,zb,zg,zE,zn,zj,za,3] 94) (C (B [zG,zb,zg,zE,zj,za,3] 82 (C (L [zd,zG,zb,zg,zE,zj,za,3] 101) (C (L [zat,zG,zb,zg,zE,zj,za] 100) (C (L [zX,zG,zb,zg,zj,za,3] 89) (C (B [zcp,zG,zb,zg,zj,za] 85 (C (L [zd,zcp,zG,zb,zg,zj,za] 104) (C (L [zae,zcp,zb,zg,zj,za] 88) Z))) (C (L [zbX,zG,zb,zg,zj,za] 87) (C (L [zaN,zG,zb,zE,zj,za] 85) Z))))))) (C (L [zcp,zb,zg,zn,zj,za] 78) (C (L [zaN,zb,zE,zn,zj,za] 78) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3508 : Safe (S [zaA,zg,zE,zn,zj] 64) :=
  (B [zaA,zg,zE,zn,zj] 64 (C (B [zd,zaA,zg,zE,zn,zj] 83 (C (L [zx,zd,zaA,zg,zE,zn] 95) (C (B [zX,zd,zaA,zg,zn,zj] 90 (C (L [zx,zX,zd,zaA,zg,zn] 102) (C (B [zh,zX,zaA,zg,zn,zj] 91 (C (L [zah,zh,zX,zaA,zg,zn] 107) (C (L [zap,zh,zaA,zg,zn,zj] 94) Z))) (C (L [zap,zd,zaA,zg,zn,zj] 93) Z)))) (C (B [zh,zaA,zg,zE,zn,zj] 84 (C (L [zx,zh,zaA,zg,zE,zn] 96) Z)) Z)))) (C (L [zx,zaA,zg,zE,zn] 76) (C (L [zX,zaA,zg,zn,zj] 71) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3531 : Safe (S [zat,zd,zG,zb,zC,zg,zE,za] 127) :=
  (B [zat,zd,zG,zb,zC,zg,zE,za] 127 (C (B [zX,zat,zd,zG,zb,zC,zg,za] 134 (C (L [zk,zX,zat,zd,zG,zC,zg,za] 139) (C (L [zae,zX,zat,zd,zb,zC,zg,za] 137) (C (B [zh,zX,zat,zG,zb,zC,zg,za] 135 (C (L [zk,zh,zX,zat,zG,zC,zg,za] 140) (C (B [zae,zh,zX,zat,zb,zC,zg,za] 138 (C (B [zk,zae,zh,zX,zat,zC,zg,za] 143 (C (L [zap,zk,zae,zh,zat,zC,zg,za] 146) (C (L [zal,zk,zh,zX,zat,zC,zg,za] 146) Z))) (C (L [zap,zae,zh,zat,zb,zC,zg,za] 141) (C (L [zal,zh,zX,zat,zb,zC,zg,za] 141) Z)))) (C (L [zap,zh,zat,zG,zb,zC,zg,za] 138) Z)))) Z)))) (C (L [zk,zat,zd,zG,zC,zg,zE,za] 132) (C (L [zae,zat,zd,zb,zC,zg,zE,za] 130) (C (B [zh,zat,zG,zb,zC,zg,zE,za] 128 (C (L [zk,zh,zat,zG,zC,zg,zE,za] 133) (C (L [zae,zh,zat,zb,zC,zg,zE,za] 131) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3549 : Safe (S [zX,zd,zG,zb,zC,zg,za,3] 116) :=
  (B [zX,zd,zG,zb,zC,zg,za,3] 116 (C (L [zk,zX,zd,zG,zC,zg,za,3] 121) (C (B [zae,zX,zd,zb,zC,zg,za,3] 119 (C (L [zk,zae,zX,zd,zC,zg,za,3] 124) (C (L [zbN,zae,zX,zb,zC,zg,za] 120) Z))) (C (B [zh,zX,zG,zb,zC,zg,za,3] 117 (C (L [zk,zh,zX,zG,zC,zg,za,3] 122) (C (B [zae,zh,zX,zb,zC,zg,za,3] 120 (C (L [zk,zae,zh,zX,zC,zg,za,3] 125) (C (L [zap,zae,zh,zb,zC,zg,za,3] 123) (C (L [zdh,zae,zX,zb,zC,zg,za] 121) (C (L [zcl,zh,zX,zb,zC,zg,za] 121) Z))))) (C (L [zdh,zX,zG,zb,zC,zg,za] 118) Z)))) (C (L [zbN,zX,zG,zb,zC,zg,za] 117) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3530 : Safe (S [zd,zG,zb,zC,zg,zE,za,3] 109) :=
  (B [zd,zG,zb,zC,zg,zE,za,3] 109 (C ha3531 (C ha3549 (C (B [zbX,zd,zG,zb,zC,zg,za] 114 (C (L [zk,zbX,zd,zG,zC,zg,za] 119) (C (L [zae,zbX,zd,zb,zC,zg,za] 117) (C (L [zh,zbX,zG,zb,zC,zg,za] 115) Z)))) (C (B [zae,zd,zb,zC,zg,zE,za,3] 112 (C (L [zk,zae,zd,zC,zg,zE,za,3] 117) (C (L [zbN,zae,zb,zC,zg,zE,za] 113) Z))) (C (B [zh,zG,zb,zC,zg,zE,za,3] 110 (C (L [zk,zh,zG,zC,zg,zE,za,3] 115) (C (B [zae,zh,zb,zC,zg,zE,za,3] 113 (C (L [zk,zae,zh,zC,zg,zE,za,3] 118) Z)) Z))) (C (L [zbN,zG,zb,zC,zg,zE,za] 110) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3590 : Safe (S [zk,zae,zX,zd,zaN,zC,za] 127) :=
  (B [zk,zae,zX,zd,zaN,zC,za] 127 (C (L [zp,zk,zae,zX,zaN,zC,za] 132) (C (B [zap,zk,zae,zd,zaN,zC,za] 130 (C (L [zp,zap,zk,zae,zaN,zC,za] 135) (C (B [zal,zap,zk,zd,zaN,zC,za] 133 (C (L [zcq,zal,zap,zk,zd,zaN] 135) (C (B [zp,zal,zap,zk,zaN,zC,za] 138 (C (L [zcq,zp,zal,zap,zk,zaN] 140) (C (L [zH,zp,zal,zap,zaN,zC,za] 141) Z))) (C (L [zH,zal,zap,zd,zaN,zC,za] 136) Z)))) (C (L [zH,zap,zae,zd,zaN,zC,za] 133) Z)))) (C (L [zal,zk,zX,zd,zaN,zC,za] 130) (C (L [zH,zae,zX,zd,zaN,zC,za] 130) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3589 : Safe (S [zae,zX,zd,zaN,zb,zC,za] 122) :=
  (B [zae,zX,zd,zaN,zb,zC,za] 122 (C ha3590 (C (L [zp,zae,zX,zaN,zb,zC,za] 127) (C (L [zap,zae,zd,zaN,zb,zC,za] 125) (C (L [zal,zX,zd,zaN,zb,zC,za] 125) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3587 : Safe (S [zX,zd,zaN,zG,zb,zC,za] 119) :=
  (B [zX,zd,zaN,zG,zb,zC,za] 119 (C (L [zk,zX,zd,zaN,zG,zC,za] 124) (C ha3589 (C (B [zh,zX,zaN,zG,zb,zC,za] 120 (C (B [zk,zh,zX,zaN,zG,zC,za] 125 (C (B [zap,zk,zh,zaN,zG,zC,za] 128 (C (L [zcq,zap,zk,zh,zaN,zG] 130) (C (L [zH,zap,zh,zaN,zG,zC,za] 131) Z))) (C (L [zH,zh,zX,zaN,zG,zC,za] 128) Z))) (C (L [zap,zh,zaN,zG,zb,zC,za] 123) Z))) (C (L [zap,zd,zaN,zG,zb,zC,za] 122) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3586 : Safe (S [zd,zaN,zG,zb,zC,zE,za] 112) :=
  (B [zd,zaN,zG,zb,zC,zE,za] 112 (C ha3587 (C (L [zk,zd,zaN,zG,zC,zE,za] 117) (C (B [zae,zd,zaN,zb,zC,zE,za] 115 (C (L [zk,zae,zd,zaN,zC,zE,za] 120) (C (L [zal,zd,zaN,zb,zC,zE,za] 118) Z))) (C (B [zh,zaN,zG,zb,zC,zE,za] 113 (C (L [zk,zh,zaN,zG,zC,zE,za] 118) (C (B [zae,zh,zaN,zb,zC,zE,za] 116 (C (B [zk,zae,zh,zaN,zC,zE,za] 121 (C (L [zal,zk,zh,zaN,zC,zE,za] 124) (C (L [zH,zae,zh,zaN,zC,zE,za] 124) Z))) (C (L [zal,zh,zaN,zb,zC,zE,za] 119) Z))) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3585 : Safe (S [zaN,zG,zb,zC,zE,za] 93) :=
  (B [zaN,zG,zb,zC,zE,za] 93 (C ha3586 (C (L [zX,zaN,zG,zb,zC,za] 100) (C (L [zae,zaN,zb,zC,zE,za] 96) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3529 : Safe (S [zG,zb,zC,zg,zE,za,3] 90) :=
  (B [zG,zb,zC,zg,zE,za,3] 90 (C ha3530 (C (L [zat,zG,zb,zC,zg,zE,za] 108) (C (B [zX,zG,zb,zC,zg,za,3] 97 (C (L [zae,zX,zb,zC,zg,za,3] 100) Z)) (C (B [zcp,zG,zb,zC,zg,za] 93 (C (L [zk,zcp,zG,zC,zg,za] 98) (C (B [zae,zcp,zb,zC,zg,za] 96 (C (B [zk,zae,zcp,zC,zg,za] 101 (C (L [zal,zk,zcp,zC,zg,za] 104) Z)) (C (L [zal,zcp,zb,zC,zg,za] 99) Z))) Z))) (C (L [zbX,zG,zb,zC,zg,za] 95) (C ha3585 (C (L [zae,zb,zC,zg,zE,za,3] 93) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3522 : Safe (S [zb,zC,zg,zE,zn,za,3] 83) :=
  (B [zb,zC,zg,zE,zn,za,3] 83 (C (B [zd,zb,zC,zg,zE,zn,za,3] 102 (C (L [zat,zd,zb,zC,zg,zE,zn,za] 120) (C (L [zX,zd,zb,zC,zg,zn,za,3] 109) (C (L [zbX,zd,zb,zC,zg,zn,za] 107) (C (L [zh,zb,zC,zg,zE,zn,za,3] 103) Z))))) (C (L [zat,zb,zC,zg,zE,zn,za] 101) (C ha3529 (C (L [zX,zb,zC,zg,zn,za,3] 90) (C (B [zcp,zb,zC,zg,zn,za] 86 (C (L [zd,zcp,zb,zC,zg,zn,za] 105) Z)) (C (L [zbX,zb,zC,zg,zn,za] 88) (C (L [zaN,zb,zC,zE,zn,za] 86) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3521 : Safe (S [zC,zg,zE,zn,za,3] 66) :=
  (B [zC,zg,zE,zn,za,3] 66 (C ha3522 (C (L [zd,zC,zg,zE,zn,za,3] 85) (C (B [zG,zC,zg,zE,za,3] 73 (C (L [zd,zG,zC,zg,zE,za,3] 92) (C (L [zat,zG,zC,zg,zE,za] 91) (C (L [zX,zG,zC,zg,za,3] 80) (C (B [zcp,zG,zC,zg,za] 76 (C (L [zd,zcp,zG,zC,zg,za] 95) (C (L [zae,zcp,zC,zg,za] 79) Z))) (C (L [zbX,zG,zC,zg,za] 78) (C (L [zaN,zG,zC,zE,za] 76) Z))))))) (C (L [zcp,zC,zg,zn,za] 69) (C (L [zaN,zC,zE,zn,za] 69) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3675 : Safe (S [zU,zah,zat,zG,zb,zF,za] 130) :=
  (B [zU,zah,zat,zG,zb,zF,za] 130 (C (B [zB,zU,zah,zat,zG,zF,za] 139 (C (L [zbP,zB,zU,zah,zat,zF] 141) (C (L [zad,zU,zah,zat,zG,zF,za] 142) Z))) (C (L [zbP,zU,zah,zat,zb,zF] 132) (C (B [zak,zU,zat,zG,zb,zF,za] 131 (C (B [zB,zak,zU,zat,zG,zF,za] 140 (C (L [zM,zB,zak,zU,zat,zG,zF,za] 171) (C (L [zgl,zB,zak,zU,zat,zF] 146) (C (B [zad,zak,zU,zat,zG,zF,za] 143 (C (L [zM,zad,zak,zU,zat,zG,zF,za] 174) (C (L [zgl,zad,zak,zU,zat,zF] 149) Z))) Z)))) (C (L [zbP,zak,zU,zat,zb,zF] 133) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3674 : Safe (S [zah,zat,zG,zb,zF,zg,za] 119) :=
  (B [zah,zat,zG,zb,zF,zg,za] 119 (C ha3675 (C (B [zB,zah,zat,zG,zF,zg,za] 128 (C (L [zbP,zB,zah,zat,zF,zg] 130) Z)) (C (L [zbP,zah,zat,zb,zF,zg] 121) (C (B [zak,zat,zG,zb,zF,zg,za] 120 (C (B [zB,zak,zat,zG,zF,zg,za] 129 (C (L [zbP,zB,zak,zat,zF,zg] 131) Z)) (C (L [zbP,zak,zat,zb,zF,zg] 122) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3673 : Safe (S [zat,zG,zb,zF,zg,zj,za] 103) :=
  (B [zat,zG,zb,zF,zg,zj,za] 103 (C ha3674 (C (B [zU,zat,zG,zb,zF,zj,za] 114 (C (B [zB,zU,zat,zG,zF,zj,za] 123 (C (L [zbP,zB,zU,zat,zF,zj] 125) Z)) (C (L [zcV,zU,zat,zG,zF,za] 116) (C (L [zbP,zU,zat,zb,zF,zj] 116) Z)))) (C (L [zdc,zat,zG,zb,zF,za] 107) (C (L [zB,zat,zG,zF,zg,zj,za] 112) (C (L [zbP,zat,zb,zF,zg,zj] 105) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3741 : Safe (S [zU,zah,zal,zk,zF,za,3] 123) :=
  (B [zU,zah,zal,zk,zF,za,3] 123 (C (L [zcJ,zU,zah,zal,zk] 124) (C (B [zH,zU,zah,zal,zF,za,3] 126 (C (L [zcJ,zH,zU,zah,zal] 127) (C (L [zcQ,zH,zU,zah,zF,za] 127) (C (L [zeZ,zH,zU,zah,zF,za] 129) (C (B [zak,zH,zU,zal,zF,za,3] 127 (C (L [zhc,zak,zH,zU,zal,za] 138) (C (L [zcJ,zak,zH,zU,zal] 128) (C (B [zcQ,zak,zH,zU,zF,za] 128 Z) (C (L [zeZ,zak,zH,zU,zF,za] 130) (C (L [zfw,zak,zU,zal,zF,za] 128) Z)))))) (C (L [zfw,zU,zah,zal,zF,za] 127) Z)))))) (C (L [zcQ,zU,zah,zk,zF,za] 124) (C (B [zak,zU,zal,zk,zF,za,3] 124 (C (L [zcJ,zak,zU,zal,zk] 125) (C (L [zcQ,zak,zU,zk,zF,za] 125) (C (L [zeZ,zak,zU,zk,zF,za] 127) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3740 : Safe (S [zah,zal,zk,zF,zg,za,3] 112) :=
  (B [zah,zal,zk,zF,zg,za,3] 112 (C ha3741 (C (L [zdi,zah,zal,zk,zF] 115) (C (L [zcJ,zah,zal,zk,zg] 113) (C (B [zH,zah,zal,zF,zg,za,3] 115 (C (L [zdi,zH,zah,zal,zF] 118) (C (L [zcJ,zH,zah,zal,zg] 116) (C (L [zcQ,zH,zah,zF,zg,za] 116) (C (B [zak,zH,zal,zF,zg,za,3] 116 (C (L [zdi,zak,zH,zal,zF] 119) (C (L [zcJ,zak,zH,zal,zg] 117) (C (L [zcQ,zak,zH,zF,zg,za] 117) (C (L [zeZ,zak,zH,zF,zg,za] 119) (C (L [zfw,zak,zal,zF,zg,za] 117) Z)))))) Z))))) (C (L [zcQ,zah,zk,zF,zg,za] 113) (C (B [zak,zal,zk,zF,zg,za,3] 113 (C (L [zdi,zak,zal,zk,zF] 116) (C (L [zcJ,zak,zal,zk,zg] 114) (C (L [zcQ,zak,zk,zF,zg,za] 114) Z)))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3733 : Safe (S [zal,zk,zF,zg,zj,za,3] 96) :=
  (B [zal,zk,zF,zg,zj,za,3] 96 (C (B [zbo,zal,zk,zF,zg,zj] 110 (C (B [zah,zbo,zal,zk,zF,zg] 126 Z) (C (B [zU,zbo,zal,zk,zF,zj] 121 Z) (C (L [zdc,zbo,zal,zk,zF] 114) (C (B [zH,zbo,zal,zF,zg,zj] 113 (C (L [zdc,zH,zbo,zal,zF] 117) Z)) Z))))) (C ha3740 (C (B [zU,zal,zk,zF,zj,za,3] 107 (C (L [zcJ,zU,zal,zk,zj] 108) (C (B [zH,zU,zal,zF,zj,za,3] 110 (C (L [zcJ,zH,zU,zal,zj] 111) (C (L [zcQ,zH,zU,zF,zj,za] 111) Z))) (C (L [zcQ,zU,zk,zF,zj,za] 108) Z)))) (C (L [zdi,zal,zk,zF,zj] 99) (C (L [zdc,zal,zk,zF,za,3] 100) (C (L [zcJ,zal,zk,zg,zj] 97) (C (B [zH,zal,zF,zg,zj,za,3] 99 (C (L [zdi,zH,zal,zF,zj] 102) (C (L [zdc,zH,zal,zF,za,3] 103) (C (L [zcJ,zH,zal,zg,zj] 100) (C (L [zcQ,zH,zF,zg,zj,za] 100) Z))))) (C (L [zcQ,zk,zF,zg,zj,za] 97) Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3792 : Safe (S [zah,zcl,zk,zF,zg,za] 110) :=
  (B [zah,zcl,zk,zF,zg,za] 110 (C (B [zU,zah,zcl,zk,zF,za] 121 (C (B [zH,zU,zah,zcl,zF,za] 124 (C (B [zcY,zH,zU,zah,zF,za] 128 (C (L [zgm,zH,zU,zah,zF,za] 129) Z)) (C (B [zak,zH,zU,zcl,zF,za] 125 (C (L [zbJ,zak,zU,zcl,zF,za] 130) Z)) Z))) (C (L [zcY,zU,zah,zk,zF,za] 125) (C (B [zak,zU,zcl,zk,zF,za] 122 (C (L [zcY,zak,zU,zk,zF,za] 126) Z)) Z)))) (C (B [zH,zah,zcl,zF,zg,za] 113 (C (L [zcY,zH,zah,zF,zg,za] 117) (C (B [zak,zH,zcl,zF,zg,za] 114 (C (B [zcY,zak,zH,zF,zg,za] 118 (C (L [zgm,zak,zH,zF,zg,za] 119) Z)) Z)) Z))) (C (L [zcY,zah,zk,zF,zg,za] 114) (C (B [zak,zcl,zk,zF,zg,za] 111 (C (L [zcY,zak,zk,zF,zg,za] 115) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3791 : Safe (S [zcl,zk,zF,zg,zj,za] 94) :=
  (B [zcl,zk,zF,zg,zj,za] 94 (C ha3792 (C (B [zU,zcl,zk,zF,zj,za] 105 (C (B [zH,zU,zcl,zF,zj,za] 108 (C (L [zcY,zH,zU,zF,zj,za] 112) Z)) (C (L [zcY,zU,zk,zF,zj,za] 109) Z))) (C (L [zdc,zcl,zk,zF,za] 98) (C (B [zH,zcl,zF,zg,zj,za] 97 (C (L [zdc,zH,zcl,zF,za] 101) (C (L [zcY,zH,zF,zg,zj,za] 101) Z))) (C (L [zcY,zk,zF,zg,zj,za] 98) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3721 : Safe (S [zk,zae,zF,zg,zj,za,3] 93) :=
  (B [zk,zae,zF,zg,zj,za,3] 93 (C (B [zbo,zk,zae,zF,zg,zj] 107 (C (L [zah,zbo,zk,zae,zF,zg] 123) (C (L [zU,zbo,zk,zae,zF,zj] 118) (C (L [zH,zbo,zae,zF,zg,zj] 110) Z)))) (C (B [zah,zk,zae,zF,zg,za,3] 109 (C (L [zU,zah,zk,zae,zF,za,3] 120) (C (L [zdi,zah,zk,zae,zF] 112) (C (L [zcJ,zah,zk,zae,zg] 110) (C (L [zH,zah,zae,zF,zg,za,3] 112) (C (L [zak,zk,zae,zF,zg,za,3] 110) Z)))))) (C (L [zU,zk,zae,zF,zj,za,3] 104) (C ha3733 (C ha3791 (C (L [zH,zae,zF,zg,zj,za,3] 96) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3717 : Safe (S [zae,zb,zF,zg,zj,za,3] 88) :=
  (B [zae,zb,zF,zg,zj,za,3] 88 (C (L [zbo,zae,zb,zF,zg,zj] 102) (C (L [zah,zae,zb,zF,zg,za,3] 104) (C (L [zU,zae,zb,zF,zj,za,3] 99) (C ha3721 (C (B [zal,zb,zF,zg,zj,za,3] 91 (C (L [zbo,zal,zb,zF,zg,zj] 105) (C (L [zah,zal,zb,zF,zg,za,3] 107) (C (L [zU,zal,zb,zF,zj,za,3] 102) Z)))) (C (B [zcl,zb,zF,zg,zj,za] 89 (C (L [zah,zcl,zb,zF,zg,za] 105) (C (L [zU,zcl,zb,zF,zj,za] 100) Z))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3672 : Safe (S [zG,zb,zF,zg,zj,za,3] 85) :=
  (B [zG,zb,zF,zg,zj,za,3] 85 (C ha3673 (C (L [zbo,zG,zb,zF,zg,zj] 99) (C (B [zx,zG,zb,zF,zg,za,3] 97 (C (L [zbo,zx,zG,zb,zF,zg] 111) (C (B [zk,zx,zG,zF,zg,za,3] 102 (C (L [zbo,zk,zx,zG,zF,zg] 116) (C (L [zU,zk,zx,zG,zF,za,3] 113) (C (B [zef,zk,zx,zF,zg,za] 106 (C (L [zU,zef,zk,zx,zF,za] 117) (C (L [zH,zef,zx,zF,zg,za] 109) Z))) (C (L [zH,zx,zG,zF,zg,za,3] 105) Z))))) (C (L [zef,zx,zb,zF,zg,za] 101) Z)))) (C (B [zk,zG,zF,zg,zj,za,3] 90 (C (L [zbo,zk,zG,zF,zg,zj] 104) (C (L [zef,zk,zF,zg,zj,za] 94) Z))) (C ha3717 (C (L [zef,zb,zF,zg,zj,za] 89) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3837 : Safe (S [zbQ,zb,zg,zn,zj,za] 79) :=
  (B [zbQ,zb,zg,zn,zj,za] 79 (C (B [zd,zbQ,zb,zg,zn,zj,za] 98 (C (L [zx,zd,zbQ,zb,zg,zn,za] 110) (C (L [zk,zd,zbQ,zg,zn,zj,za] 103) (C (L [zcK,zd,zb,zg,zn,zj,za] 100) (C (B [zh,zbQ,zb,zg,zn,zj,za] 99 (C (L [zx,zh,zbQ,zb,zg,zn,za] 111) (C (L [zk,zh,zbQ,zg,zn,zj,za] 104) (C (B [zcK,zh,zb,zg,zn,zj,za] 101 (C (B [zx,zcK,zh,zb,zg,zn,za] 113 (C (L [zk,zx,zcK,zh,zg,zn,za] 118) Z)) (C (L [zk,zcK,zh,zg,zn,zj,za] 106) Z))) Z)))) Z))))) (C (L [zx,zbQ,zb,zg,zn,za] 91) (C (L [zcK,zb,zg,zn,zj,za] 81) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3658 : Safe (S [zb,zF,zg,zn,zj,za,3] 78) :=
  (B [zb,zF,zg,zn,zj,za,3] 78 (C (B [zd,zb,zF,zg,zn,zj,za,3] 97 (C (B [zat,zd,zb,zF,zg,zn,zj,za] 115 (C (L [zx,zat,zd,zb,zF,zg,zn,za] 127) (C (L [zh,zat,zb,zF,zg,zn,zj,za] 116) Z))) (C (L [zx,zd,zb,zF,zg,zn,za,3] 109) (C (L [zee,zd,zb,zF,zg,zj,za] 106) (C (L [zgk,zd,zb,zF,zg,za] 98) (C (B [zh,zb,zF,zg,zn,zj,za,3] 98 (C (L [zx,zh,zb,zF,zg,zn,za,3] 110) (C (L [zee,zh,zb,zF,zg,zj,za] 107) (C (L [zgk,zh,zb,zF,zg,za] 99) Z)))) Z)))))) (C (L [zat,zb,zF,zg,zn,zj,za] 96) (C (L [zx,zb,zF,zg,zn,za,3] 90) (C ha3672 (C (L [zee,zb,zF,zg,zj,za] 87) (C (B [zaN,zb,zF,zn,zj,za] 81 (C (B [zd,zaN,zb,zF,zn,zj,za] 100 (C (L [zx,zd,zaN,zb,zF,zn,za] 112) (C (L [zk,zd,zaN,zF,zn,zj,za] 105) (C (B [zh,zaN,zb,zF,zn,zj,za] 101 (C (L [zx,zh,zaN,zb,zF,zn,za] 113) (C (L [zk,zh,zaN,zF,zn,zj,za] 106) Z))) Z)))) (C (L [zx,zaN,zb,zF,zn,za] 93) Z))) (C ha3837 Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3853 : Safe (S [zC,zF,zg,zn,za,3] 69) :=
  (B [zC,zF,zg,zn,za,3] 69 (C (B [zd,zC,zF,zg,zn,za,3] 88 (C (B [zat,zd,zC,zF,zg,zn,za] 106 (C (B [zh,zat,zC,zF,zg,zn,za] 107 Z) Z)) (C (L [zee,zd,zC,zF,zg,za] 97) (C (B [zh,zC,zF,zg,zn,za,3] 89 (C (L [zee,zh,zC,zF,zg,za] 98) Z)) (C (L [zbN,zC,zF,zg,zn,za] 89) Z))))) (C (L [zat,zC,zF,zg,zn,za] 87) (C (L [zee,zC,zF,zg,za] 78) (C (B [zaN,zC,zF,zn,za] 72 (C (B [zd,zaN,zC,zF,zn,za] 91 (C (B [zh,zaN,zC,zF,zn,za] 92 Z) Z)) Z)) (C (B [zbQ,zC,zg,zn,za] 70 (C (B [zd,zbQ,zC,zg,zn,za] 89 (C (B [zcK,zd,zC,zg,zn,za] 91 (C (L [zp,zcK,zC,zg,zn,za] 96) Z)) (C (B [zh,zbQ,zC,zg,zn,za] 90 (C (L [zU,zh,zbQ,zC,zn,za] 101) (C (L [zhd,zh,zC,zg,zn,za] 96) Z))) Z))) (C (L [zcK,zC,zg,zn,za] 72) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3889 : Safe (S [zbQ,zG,zg,zj,za] 69) :=
  (B [zbQ,zG,zg,zj,za] 69 (C (B [zd,zbQ,zG,zg,zj,za] 88 (C (L [zx,zd,zbQ,zG,zg,za] 100) (C (L [zae,zd,zbQ,zg,zj,za] 91) (C (L [zcK,zd,zG,zg,zj,za] 90) (C (B [zh,zbQ,zG,zg,zj,za] 89 (C (L [zx,zh,zbQ,zG,zg,za] 101) (C (B [zae,zh,zbQ,zg,zj,za] 92 (C (L [zx,zae,zh,zbQ,zg,za] 104) (C (L [zcK,zae,zh,zg,zj,za] 94) Z))) (C (L [zcK,zh,zG,zg,zj,za] 91) Z)))) Z))))) (C (L [zx,zbQ,zG,zg,za] 81) (C (L [zae,zbQ,zg,zj,za] 72) (C (L [zcK,zG,zg,zj,za] 71) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3874 : Safe (S [zG,zF,zg,zj,za,3] 68) :=
  (B [zG,zF,zg,zj,za,3] 68 (C (B [zd,zG,zF,zg,zj,za,3] 87 (C (L [zat,zd,zG,zF,zg,zj,za] 105) (C (L [zx,zd,zG,zF,zg,za,3] 99) (C (L [zae,zd,zF,zg,zj,za,3] 90) (C (L [zh,zG,zF,zg,zj,za,3] 88) Z))))) (C (L [zat,zG,zF,zg,zj,za] 86) (C (L [zx,zG,zF,zg,za,3] 80) (C (B [zaN,zG,zF,zj,za] 71 (C (B [zd,zaN,zG,zF,zj,za] 90 (C (L [zx,zd,zaN,zG,zF,za] 102) (C (L [zae,zd,zaN,zF,zj,za] 93) (C (L [zh,zaN,zG,zF,zj,za] 91) Z)))) (C (L [zx,zaN,zG,zF,za] 83) (C (L [zae,zaN,zF,zj,za] 74) Z)))) (C ha3889 (C (L [zae,zF,zg,zj,za,3] 71) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3657 : Safe (S [zF,zg,zn,zj,za,3] 61) :=
  (B [zF,zg,zn,zj,za,3] 61 (C ha3658 (C (L [zd,zF,zg,zn,zj,za,3] 80) (C (L [zat,zF,zg,zn,zj,za] 79) (C ha3853 (C ha3874 (C (L [zaN,zF,zn,zj,za] 64) (C (L [zbQ,zg,zn,zj,za] 62) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3494 : Safe (S [zg,zE,zn,zj,za,3] 58) :=
  (B [zg,zE,zn,zj,za,3] 58 (C ha3495 (C ha3508 (C ha3521 (C (B [zco,zg,zE,zn,za] 63 (C (B [zd,zco,zg,zE,zn,za] 82 (C (B [zX,zd,zco,zg,zn,za] 89 (C (B [zh,zX,zco,zg,zn,za] 90 (C (L [zap,zh,zco,zg,zn,za] 93) Z)) (C (L [zap,zd,zco,zg,zn,za] 92) Z))) (C (B [zh,zco,zg,zE,zn,za] 83 Z) Z))) (C (L [zX,zco,zg,zn,za] 70) Z))) (C (B [zG,zg,zE,zj,za,3] 65 (C (L [zd,zG,zg,zE,zj,za,3] 84) (C (L [zcp,zG,zg,zj,za] 68) (C (L [zaN,zG,zE,zj,za] 68) Z)))) (C ha3657 (C (L [zcp,zg,zn,zj,za] 61) (C (L [zaN,zE,zn,zj,za] 61) Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3469 : Safe (S [ze,zE,zn,zj,za,3] 57) :=
  (B [ze,zE,zn,zj,za,3] 57 (C (L [zb,ze,zE,zn,zj,za,3] 74) (C (B [zaA,ze,zE,zn,zj] 63 (C (L [zb,zaA,ze,zE,zn,zj] 80) (C (L [zC,zaA,ze,zE,zn] 71) (C (L [zG,zaA,ze,zE,zj] 70) (C (L [zF,zaA,ze,zn,zj] 66) (C (L [zbb,ze,zE,zn,zj] 65) Z)))))) (C (L [zC,ze,zE,zn,za,3] 65) (C (L [zco,ze,zE,zn,za] 62) (C (L [zG,ze,zE,zj,za,3] 64) (C (B [zcG,ze,zE,zj,za] 60 (C (L [zb,zcG,ze,zE,zj,za] 77) (C (L [zC,zcG,ze,zE,za] 68) (C (B [zF,zcG,ze,zj,za] 63 (C (L [zb,zF,zcG,ze,zj,za] 80) (C (B [zC,zF,zcG,ze,za] 71 (C (L [zb,zC,zF,zcG,ze,za] 88) (C (L [zi,zC,zF,zcG,za] 76) Z))) (C (L [zi,zF,zcG,zj,za] 68) Z)))) Z)))) (C (B [zF,ze,zn,zj,za,3] 60 (C (L [zb,zF,ze,zn,zj,za,3] 77) (C (L [zC,zF,ze,zn,za,3] 68) (C (L [zG,zF,ze,zj,za,3] 67) (C (L [zfv,zF,zn,zj,za] 63) Z))))) (C ha3494 Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3468 : Safe (S [zE,zn,zj,za,3] 44) :=
  (B [zE,zn,zj,za,3] 44 (C ha3469 (C (L [zaA,zE,zn,zj] 50) (C (L [zco,zE,zn,za] 49) (C (L [zcG,zE,zj,za] 47) (C (L [zF,zn,zj,za,3] 47) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2270 : Safe (S [zr,zn,zj,za,3] 43) :=
  (B [zr,zn,zj,za,3] 43 (C (B [ze,zr,zn,zj,za,3] 56 (C (L [zaA,ze,zr,zn,zj] 62) (C (L [zco,ze,zr,zn,za] 61) (C (L [zcG,ze,zr,zj,za] 59) (C (L [zcA,ze,zn,zj,za] 57) (C (B [zg,zr,zn,zj,za,3] 57 (C (L [zaA,zg,zr,zn,zj] 63) (C (L [zC,zg,zr,zn,za,3] 65) (C (L [zco,zg,zr,zn,za] 62) (C (L [zcG,zg,zr,zj,za] 60) (C (L [zcA,zg,zn,zj,za] 58) Z)))))) Z)))))) (C ha2282 (C ha3305 (C (L [zaA,zr,zn,zj] 49) (C (L [zco,zr,zn,za] 48) (C ha3354 (C (L [zcG,zr,zj,za] 46) (C ha3468 (C (L [zcA,zn,zj,za] 44) Z))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3929 : Safe (S [zG,zb,ze,zav,za,31] 74) :=
  (B [zG,zb,ze,zav,za,31] 74 (C (L [zd,zG,zb,ze,zav,za,31] 93) (C (B [zN,zG,zb,ze,zav,za] 87 (C (L [zd,zN,zG,zb,ze,zav,za] 106) (C (B [zi,zN,zG,zb,zav,za] 92 (C (L [zd,zi,zN,zG,zb,zav,za] 111) (C (L [zae,zi,zN,zb,zav,za] 95) (C (L [zW,zi,zG,zb,zav,za] 93) (C (L [zl,zN,zG,zb,zav,za] 93) Z))))) (C (L [zW,zG,zb,ze,zav,za] 88) Z)))) (C (B [zi,zG,zb,zav,za,31] 79 (C (L [zd,zi,zG,zb,zav,za,31] 98) (C (L [zl,zG,zb,zav,za,31] 80) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3926 : Safe (S [zb,ze,zav,zn,za,31] 67) :=
  (B [zb,ze,zav,zn,za,31] 67 (C (L [zd,zb,ze,zav,zn,za,31] 86) (C (L [zN,zb,ze,zav,zn,za] 80) (C ha3929 (C (L [zgo,zb,ze,zav,za] 70) (C (L [zi,zb,zav,zn,za,31] 72) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3967 : Safe (S [zal,zz,zh,zb,zI,zav,za] 119) :=
  (B [zal,zz,zh,zb,zI,zav,za] 119 (C (B [zM,zal,zz,zh,zb,zI,zav,za] 150 (C (L [zeD,zM,zal,zz,zh,zI,za] 156) (C (B [zdr,zM,zal,zz,zb,zI,zav] 154 (C (L [zeD,zdr,zM,zal,zz,zI] 160) (C (L [zfa,zdr,zM,zal,zb,zI] 156) Z))) (C (L [zeg,zM,zal,zh,zb,zI,zav] 154) (C (L [zfa,zM,zal,zh,zb,zI,za] 152) Z))))) (C (B [zdy,zal,zz,zh,zI,za] 121 (C (B [zM,zdy,zal,zz,zh,zI,za] 152 (C (L [zfb,zM,zdy,zal,zh,zI] 158) Z)) (C (B [zbS,zdy,zal,zz,zI,za] 132 (C (L [zfb,zbS,zdy,zal,zI] 138) Z)) (C (L [zdr,zdy,zal,zz,zI] 125) (C (L [zeg,zdy,zal,zh,zI] 125) (C (L [zfb,zdy,zal,zh,zI] 127) Z)))))) (C (B [zbS,zal,zz,zb,zI,zav,za] 130 (C (B [zM,zbS,zal,zz,zb,zI,zav,za] 161 (C (L [zeD,zM,zbS,zal,zz,zI,za] 167) (C (B [zeg,zM,zbS,zal,zb,zI,zav] 165 (C (L [zeD,zeg,zM,zbS,zal,zI] 171) Z)) (C (L [zfb,zM,zbS,zal,zb,zI,zav] 167) (C (L [zfa,zM,zbS,zal,zb,zI,za] 163) Z))))) (C (L [zeD,zbS,zal,zz,zI,za] 136) (C (L [zeg,zbS,zal,zb,zI,zav] 134) (C (L [zfa,zbS,zal,zb,zI,za] 132) Z))))) (C (L [zdr,zal,zz,zb,zI,zav] 123) (C (L [zeg,zal,zh,zb,zI,zav] 123) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3965 : Safe (S [zz,zae,zh,zb,zI,zav,za] 116) :=
  (B [zz,zae,zh,zb,zI,zav,za] 116 (C (L [zB,zz,zae,zh,zI,zav,za] 125) (C ha3967 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3960 : Safe (S [zae,zh,zq,zb,zI,zav,za] 115) :=
  (B [zae,zh,zq,zb,zI,zav,za] 115 (C (B [zk,zae,zh,zq,zI,zav,za] 120 (C (B [zal,zk,zh,zq,zI,zav,za] 123 (C (L [zH,zal,zh,zq,zI,zav,za] 126) Z)) (C (L [zH,zae,zh,zq,zI,zav,za] 123) Z))) (C ha3965 (C (L [zal,zh,zq,zb,zI,zav,za] 118) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3958 : Safe (S [zh,zq,zG,zb,zI,zav,za] 112) :=
  (B [zh,zq,zG,zb,zI,zav,za] 112 (C (L [zk,zh,zq,zG,zI,zav,za] 117) (C ha3960 (C (B [zz,zh,zG,zb,zI,zav,za] 113 (C (L [zk,zz,zh,zG,zI,zav,za] 118) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3949 : Safe (S [zq,zd,zG,zb,zI,zav,za] 111) :=
  (B [zq,zd,zG,zb,zI,zav,za] 111 (C (L [zk,zq,zd,zG,zI,zav,za] 116) (C (B [zae,zq,zd,zb,zI,zav,za] 114 (C (L [zk,zae,zq,zd,zI,zav,za] 119) (C (B [zz,zae,zd,zb,zI,zav,za] 115 (C (L [zk,zz,zae,zd,zI,zav,za] 120) (C (L [zp,zz,zae,zb,zI,zav,za] 120) (C (L [zal,zz,zd,zb,zI,zav,za] 118) Z)))) (C (L [zal,zq,zd,zb,zI,zav,za] 117) Z)))) (C ha3958 (C (L [zz,zd,zG,zb,zI,zav,za] 112) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3948 : Safe (S [zd,zG,zb,zI,ze,zav,za] 104) :=
  (B [zd,zG,zb,zI,ze,zav,za] 104 (C ha3949 (C (L [zk,zd,zG,zI,ze,zav,za] 109) (C (B [zae,zd,zb,zI,ze,zav,za] 107 (C (L [zk,zae,zd,zI,ze,zav,za] 112) Z)) (C (B [zh,zG,zb,zI,ze,zav,za] 105 (C (L [zk,zh,zG,zI,ze,zav,za] 110) (C (B [zae,zh,zb,zI,ze,zav,za] 108 (C (L [zk,zae,zh,zI,ze,zav,za] 113) (C (L [zal,zh,zb,zI,ze,zav,za] 111) Z))) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3947 : Safe (S [zG,zb,zI,ze,zav,za] 85) :=
  (B [zG,zb,zI,ze,zav,za] 85 (C ha3948 (C (B [zi,zG,zb,zI,zav,za] 90 (C (L [zk,zi,zG,zI,zav,za] 95) (C (B [zae,zi,zb,zI,zav,za] 93 (C (B [zk,zae,zi,zI,zav,za] 98 (C (B [zal,zk,zi,zI,zav,za] 101 (C (L [zH,zal,zi,zI,zav,za] 104) Z)) (C (L [zH,zae,zi,zI,zav,za] 101) Z))) (C (L [zal,zi,zb,zI,zav,za] 96) Z))) Z))) (C (L [zq,zG,zb,zI,zav,za] 92) (C (L [zae,zb,zI,ze,zav,za] 88) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3945 : Safe (S [zb,zI,ze,zav,zn,za] 78) :=
  (B [zb,zI,ze,zav,zn,za] 78 (C (L [zd,zb,zI,ze,zav,zn,za] 97) (C ha3947 (C (B [zi,zb,zI,zav,zn,za] 83 (C (B [zd,zi,zb,zI,zav,zn,za] 102 (C (L [zh,zi,zb,zI,zav,zn,za] 103) Z)) (C (B [zl,zb,zI,zav,zn,za] 84 (C (B [zd,zl,zb,zI,zav,zn,za] 103 (C (L [zh,zl,zb,zI,zav,zn,za] 104) Z)) Z)) Z))) (C (L [zq,zb,zI,zav,zn,za] 85) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3944 : Safe (S [zI,ze,zav,zn,za] 61) :=
  (B [zI,ze,zav,zn,za] 61 (C ha3945 (C (L [zd,zI,ze,zav,zn,za] 80) (C (B [zG,zI,ze,zav,za] 68 (C (L [zd,zG,zI,ze,zav,za] 87) (C (B [zi,zG,zI,zav,za] 73 (C (L [zd,zi,zG,zI,zav,za] 92) (C (L [zae,zi,zI,zav,za] 76) (C (B [zl,zG,zI,zav,za] 74 (C (B [zd,zl,zG,zI,zav,za] 93 (C (L [zae,zd,zl,zI,zav,za] 96) (C (L [zh,zl,zG,zI,zav,za] 94) Z))) (C (L [zae,zl,zI,zav,za] 77) Z))) Z)))) (C (L [zq,zG,zI,zav,za] 75) Z)))) (C (L [zi,zI,zav,zn,za] 66) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3925 : Safe (S [ze,zav,zn,za,31] 50) :=
  (B [ze,zav,zn,za,31] 50 (C ha3926 (C ha3944 (C (L [zN,ze,zav,zn,za] 63) (C (B [zG,ze,zav,za,31] 57 (C (L [zN,zG,ze,zav,za] 70) (C (L [zi,zG,zav,za,31] 62) Z))) (C (L [zgo,ze,zav,za] 53) (C (L [zi,zav,zn,za,31] 55) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3924 : Safe (S [zav,zn,za,31] 37) :=
  (B [zav,zn,za,31] 37 (C ha3925 (C (L [zI,zav,zn,za] 48) (C (B [zeh,zn,za,31] 39 (C (L [zb,zeh,zn,za,31] 56) (C (B [zI,zeh,zn,za] 50 (C (L [zb,zI,zeh,zn,za] 67) (C (L [zG,zI,zeh,za] 57) (C (L [zhe,zI,zn,za] 55) Z)))) (C (L [zG,zeh,za,31] 46) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha2265 : Safe (S [zn,zj,za,3,31] 36) :=
  (B [zn,zj,za,3,31] 36 (C (B [ze,zn,zj,za,3,31] 49 (C (L [zaM,ze,zn,zj,za] 56) (C (L [zcG,ze,zj,za,31] 52) (C (L [zg,zn,zj,za,3,31] 50) Z)))) (C ha2270 (C (B [zai,zn,zj,za,31] 47 (C (B [ze,zai,zn,zj,za,31] 60 (C (L [zgn,ze,zai,zn,za] 62) (C (L [zf,ze,zn,zj,za,31] 62) (C (L [zg,zai,zn,zj,za,31] 61) Z)))) (C (L [zf,zn,zj,za,31] 49) Z))) (C (L [zaM,zn,zj,za] 43) (C (B [zT,zn,zj,31] 39 (C (B [ze,zT,zn,zj,31] 52 (C (L [zgn,ze,zT,zn] 54) (C (L [zg,zT,zn,zj,31] 53) Z))) Z)) (C ha3924 (C (B [zbD,zj,za,31] 37 (C (B [ze,zbD,zj,za,31] 50 (C (L [zbc,ze,zj,za,31] 52) (C (L [zg,zbD,zj,za,31] 51) Z))) (C (L [zbc,zj,za,31] 39) Z))) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4072 : Safe (S [zg,zE,zai,zP,zc,za] 69) :=
  (B [zg,zE,zai,zP,zc,za] 69 (C (L [zb,zg,zE,zai,zP,zc,za] 86) (C (L [zQ,zg,zE,zai,zc,za] 74) (C (B [zf,zg,zE,zP,zc,za] 71 (C (L [zb,zf,zg,zE,zP,zc,za] 88) (C (B [zQ,zf,zg,zE,zc,za] 76 (C (L [zb,zQ,zf,zg,zE,zc,za] 93) (C (B [zF,zQ,zf,zg,zc,za] 79 (C (L [zb,zF,zQ,zf,zg,zc,za] 96) (C (L [zd,zF,zQ,zf,zg,zc,za] 98) (C (L [zs,zF,zQ,zf,zg] 82) Z)))) Z))) (C (L [zaZ,zf,zg,zE,zc,za] 78) (C (L [zF,zf,zg,zP,zc,za] 74) Z))))) (C (L [zF,zg,zai,zP,zc,za] 72) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4068 : Safe (S [ze,zE,zai,zP,zc,za] 68) :=
  (B [ze,zE,zai,zP,zc,za] 68 (C (L [zQ,ze,zE,zai,zc,za] 73) (C (L [zf,ze,zE,zP,zc,za] 70) (C (L [zF,ze,zai,zP,zc,za] 71) (C ha4072 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4067 : Safe (S [zE,zai,zP,zc,za] 55) :=
  (B [zE,zai,zP,zc,za] 55 (C ha4068 (C (L [zf,zE,zP,zc,za] 57) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4065 : Safe (S [zai,zr,zP,zc,za] 54) :=
  (B [zai,zr,zP,zc,za] 54 (C (L [ze,zai,zr,zP,zc,za] 67) (C ha4067 (C (L [zf,zr,zP,zc,za] 56) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4105 : Safe (S [zF,zQ,zg,zT,zc] 69) :=
  (B [zF,zQ,zg,zT,zc] 69 (C (B [zb,zF,zQ,zg,zT,zc] 86 (C (L [zd,zb,zF,zQ,zg,zT,zc] 105) (C (B [zaU,zb,zF,zQ,zg,zc] 92 (C (B [zd,zaU,zb,zF,zQ,zg,zc] 111 (C (L [zk,zd,zaU,zF,zQ,zg,zc] 116) (C (B [zh,zaU,zb,zF,zQ,zg,zc] 112 (C (L [zbv,zh,zaU,zb,zF,zg,zc] 121) (C (B [zk,zh,zaU,zF,zQ,zg,zc] 117 (C (L [zU,zk,zh,zaU,zF,zQ,zc] 128) (C (L [zbv,zk,zh,zaU,zF,zg,zc] 126) (C (L [zH,zh,zaU,zF,zQ,zg,zc] 120) Z)))) Z))) Z))) (C (L [zk,zaU,zF,zQ,zg,zc] 97) Z))) Z))) (C (L [zd,zF,zQ,zg,zT,zc] 88) (C (B [zaH,zF,zQ,zg,zc] 73 Z) (C (L [zaU,zF,zQ,zg,zc] 75) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4097 : Safe (S [zQ,zg,zE,zT,zc] 66) :=
  (B [zQ,zg,zE,zT,zc] 66 (C (L [zb,zQ,zg,zE,zT,zc] 83) (C (B [zaH,zQ,zg,zE,zc] 70 (C (B [zb,zaH,zQ,zg,zE,zc] 87 (C (L [zd,zb,zaH,zQ,zg,zE,zc] 106) (C (L [zX,zb,zaH,zQ,zg,zc] 94) Z))) (C (L [zd,zaH,zQ,zg,zE,zc] 89) Z))) (C (L [zaU,zQ,zg,zE,zc] 72) (C ha4105 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4095 : Safe (S [zg,zE,zT,zP,zc] 61) :=
  (B [zg,zE,zT,zP,zc] 61 (C (L [zb,zg,zE,zT,zP,zc] 78) (C ha4097 (C (L [zaZ,zg,zE,zT,zc] 68) (C (L [zaH,zg,zE,zP,zc] 65) (C (B [zF,zg,zT,zP,zc] 64 (C (L [zb,zF,zg,zT,zP,zc] 81) (C (L [zaZ,zF,zg,zT,zc] 71) (C (B [zaH,zF,zg,zP,zc] 68 (C (B [zb,zaH,zF,zg,zP,zc] 85 (C (L [zd,zb,zaH,zF,zg,zP,zc] 104) (C (B [zaZ,zb,zaH,zF,zg,zc] 92 (C (L [zd,zaZ,zb,zaH,zF,zg,zc] 111) Z)) Z))) (C (L [zd,zaH,zF,zg,zP,zc] 87) (C (L [zaZ,zaH,zF,zg,zc] 75) Z)))) (C (L [zaU,zF,zg,zP,zc] 70) Z))))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4091 : Safe (S [ze,zE,zT,zP,zc] 60) :=
  (B [ze,zE,zT,zP,zc] 60 (C (L [zQ,ze,zE,zT,zc] 65) (C (L [zaH,ze,zE,zP,zc] 64) (C (L [zF,ze,zT,zP,zc] 63) (C ha4095 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4090 : Safe (S [zE,zT,zP,zc] 47) :=
  (B [zE,zT,zP,zc] 47 (C ha4091 (C (L [zQ,zE,zT,zc] 52) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4088 : Safe (S [zT,zr,zP,zc] 46) :=
  (B [zT,zr,zP,zc] 46 (C (L [ze,zT,zr,zP,zc] 59) (C ha4090 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4059 : Safe (S [zr,zP,zc,za,3] 43) :=
  (B [zr,zP,zc,za,3] 43 (C (B [ze,zr,zP,zc,za,3] 56 (C (L [zax,ze,zr,zP,za] 60) (C (L [zeE,ze,zr,zc,za] 58) (C (L [zcA,ze,zP,zc,za] 57) (C (L [zg,zr,zP,zc,za,3] 57) Z))))) (C ha4065 (C ha4088 (C (L [zax,zr,zP,za] 47) (C (L [zeE,zr,zc,za] 45) (C (B [zE,zP,zc,za,3] 44 (C (B [ze,zE,zP,zc,za,3] 57 (C (L [zaA,ze,zE,zP,zc] 63) (C (L [zax,ze,zE,zP,za] 61) (C (L [zeE,ze,zE,zc,za] 59) (C (B [zg,zE,zP,zc,za,3] 58 (C (L [zaA,zg,zE,zP,zc] 64) (C (L [zba,zg,zE,zP,za] 64) (C (L [zQ,zg,zE,zc,za,3] 63) (C (L [zeE,zg,zE,zc,za] 60) Z))))) Z))))) (C (L [zax,zE,zP,za] 48) (C (L [zeE,zE,zc,za] 46) Z)))) (C (L [zcA,zP,zc,za] 44) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4169 : Safe (S [zh,zq,zX,zb,zQ,zZ,za] 115) :=
  (B [zh,zq,zX,zb,zQ,zZ,za] 115 (C (L [zbv,zh,zq,zX,zb,zZ,za] 124) (C (L [zbU,zh,zq,zX,zb,zZ] 117) (C (B [zk,zh,zq,zX,zQ,zZ,za] 120 (C (L [zbv,zk,zh,zq,zX,zZ,za] 129) (C (L [zbU,zk,zh,zq,zX,zZ] 122) (C (B [zap,zk,zh,zq,zQ,zZ,za] 123 (C (B [zbv,zap,zk,zh,zq,zZ,za] 132 (C (B [zH,zbv,zap,zh,zq,zZ,za] 135 (C (L [zcP,zH,zap,zh,zq,zZ,za] 140) (C (L [zbJ,zbv,zap,zh,zq,zZ,za] 140) Z))) Z)) (C (L [zbU,zap,zk,zh,zq,zZ] 125) (C (B [zH,zap,zh,zq,zQ,zZ,za] 126 (C (B [zbU,zH,zap,zh,zq,zZ] 128 Z) Z)) Z)))) (C (L [zH,zh,zq,zX,zQ,zZ,za] 123) Z))))) (C (B [zap,zh,zq,zb,zQ,zZ,za] 118 (C (L [zbv,zap,zh,zq,zb,zZ,za] 127) (C (L [zbU,zap,zh,zq,zb,zZ] 120) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4167 : Safe (S [zq,zX,zd,zb,zQ,zZ,za] 114) :=
  (B [zq,zX,zd,zb,zQ,zZ,za] 114 (C (L [zk,zq,zX,zd,zQ,zZ,za] 119) (C ha4169 (C (L [zap,zq,zd,zb,zQ,zZ,za] 117) (C (B [zz,zX,zd,zb,zQ,zZ,za] 115 (C (B [zk,zz,zX,zd,zQ,zZ,za] 120 (C (L [zbv,zk,zz,zX,zd,zZ,za] 129) (C (L [zp,zk,zz,zX,zQ,zZ,za] 125) (C (L [zap,zk,zz,zd,zQ,zZ,za] 123) Z)))) (C (L [zp,zz,zX,zb,zQ,zZ,za] 120) (C (L [zap,zz,zd,zb,zQ,zZ,za] 118) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4166 : Safe (S [zX,zd,zb,zQ,ze,zZ,za] 107) :=
  (B [zX,zd,zb,zQ,ze,zZ,za] 107 (C ha4167 (C (L [zk,zX,zd,zQ,ze,zZ,za] 112) (C (B [zh,zX,zb,zQ,ze,zZ,za] 108 (C (L [zk,zh,zX,zQ,ze,zZ,za] 113) (C (L [zap,zh,zb,zQ,ze,zZ,za] 111) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4165 : Safe (S [zd,zb,zQ,ze,zE,zZ,za] 100) :=
  (B [zd,zb,zQ,ze,zE,zZ,za] 100 (C ha4166 (C (B [zq,zd,zb,zQ,zE,zZ,za] 107 (C (L [zk,zq,zd,zQ,zE,zZ,za] 112) (C (B [zh,zq,zb,zQ,zE,zZ,za] 108 (C (L [zk,zh,zq,zQ,zE,zZ,za] 113) (C (B [zz,zh,zb,zQ,zE,zZ,za] 109 (C (B [zk,zz,zh,zQ,zE,zZ,za] 114 (C (L [zbv,zk,zz,zh,zE,zZ,za] 123) Z)) Z)) Z))) (C (L [zz,zd,zb,zQ,zE,zZ,za] 108) Z)))) (C (L [zk,zd,zQ,ze,zE,zZ,za] 105) (C (B [zh,zb,zQ,ze,zE,zZ,za] 101 (C (L [zk,zh,zQ,ze,zE,zZ,za] 106) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4212 : Safe (S [zX,zi,zb,zQ,zZ,za] 93) :=
  (B [zX,zi,zb,zQ,zZ,za] 93 (C (L [zbv,zX,zi,zb,zZ,za] 102) (C (B [zk,zX,zi,zQ,zZ,za] 98 (C (L [zbv,zk,zX,zi,zZ,za] 107) (C (L [zbU,zk,zX,zi,zZ] 100) (C (B [zap,zk,zi,zQ,zZ,za] 101 (C (B [zbv,zap,zk,zi,zZ,za] 110 (C (B [zH,zbv,zap,zi,zZ,za] 113 (C (L [zcP,zH,zap,zi,zZ,za] 118) (C (L [zbJ,zbv,zap,zi,zZ,za] 118) Z))) Z)) (C (L [zbU,zap,zk,zi,zZ] 103) (C (B [zH,zap,zi,zQ,zZ,za] 104 (C (B [zbU,zH,zap,zi,zZ] 106 Z) Z)) Z)))) (C (L [zH,zX,zi,zQ,zZ,za] 101) Z))))) (C (B [zap,zi,zb,zQ,zZ,za] 96 (C (L [zbv,zap,zi,zb,zZ,za] 105) (C (L [zbU,zap,zi,zb,zZ] 98) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4211 : Safe (S [zi,zb,zQ,zE,zZ,za] 86) :=
  (B [zi,zb,zQ,zE,zZ,za] 86 (C ha4212 (C (L [zk,zi,zQ,zE,zZ,za] 91) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4164 : Safe (S [zb,zQ,ze,zE,zZ,za] 81) :=
  (B [zb,zQ,ze,zE,zZ,za] 81 (C ha4165 (C (L [zX,zb,zQ,ze,zZ,za] 88) (C ha4211 (C (L [zq,zb,zQ,zE,zZ,za] 88) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4163 : Safe (S [zQ,ze,zE,zZ,za] 64) :=
  (B [zQ,ze,zE,zZ,za] 64 (C ha4164 (C (L [zd,zQ,ze,zE,zZ,za] 83) (C (L [zX,zQ,ze,zZ,za] 71) (C (B [zi,zQ,zE,zZ,za] 69 (C (L [zd,zi,zQ,zE,zZ,za] 88) (C (L [zX,zi,zQ,zZ,za] 76) (C (B [zl,zQ,zE,zZ,za] 70 (C (B [zd,zl,zQ,zE,zZ,za] 89 (C (L [zX,zd,zl,zQ,zZ,za] 96) (C (L [zh,zl,zQ,zE,zZ,za] 90) Z))) (C (L [zX,zl,zQ,zZ,za] 77) Z))) Z)))) (C (L [zq,zQ,zE,zZ,za] 71) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4246 : Safe (S [zaZ,zb,zF,ze,zZ,za] 86) :=
  (B [zaZ,zb,zF,ze,zZ,za] 86 (C (B [zd,zaZ,zb,zF,ze,zZ,za] 105 (C (B [zq,zd,zaZ,zb,zF,zZ,za] 112 (C (L [zk,zq,zd,zaZ,zF,zZ,za] 117) (C (B [zh,zq,zaZ,zb,zF,zZ,za] 113 (C (L [zk,zh,zq,zaZ,zF,zZ,za] 118) (C (B [zz,zh,zaZ,zb,zF,zZ,za] 114 (C (B [zk,zz,zh,zaZ,zF,zZ,za] 119 (C (L [zH,zz,zh,zaZ,zF,zZ,za] 122) Z)) Z)) Z))) (C (L [zz,zd,zaZ,zb,zF,zZ,za] 113) Z)))) (C (L [zk,zd,zaZ,zF,ze,zZ,za] 110) (C (B [zh,zaZ,zb,zF,ze,zZ,za] 106 (C (L [zk,zh,zaZ,zF,ze,zZ,za] 111) Z)) Z)))) (C (B [zi,zaZ,zb,zF,zZ,za] 91 (C (L [zk,zi,zaZ,zF,zZ,za] 96) Z)) (C (L [zq,zaZ,zb,zF,zZ,za] 93) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4263 : Safe (S [zi,zb,zF,zZ,zP,za] 84) :=
  (B [zi,zb,zF,zZ,zP,za] 84 (C (B [zd,zi,zb,zF,zZ,zP,za] 103 (C (L [zcd,zd,zi,zb,zF,zZ,za] 114) (C (L [zei,zd,zi,zb,zF,zZ] 105) (C (L [zk,zd,zi,zF,zZ,zP,za] 108) (C (L [zh,zi,zb,zF,zZ,zP,za] 104) Z))))) (C (L [zei,zi,zb,zF,zZ] 86) (C (B [zl,zb,zF,zZ,zP,za] 85 (C (B [zd,zl,zb,zF,zZ,zP,za] 104 (C (L [zcd,zd,zl,zb,zF,zZ,za] 115) (C (L [zei,zd,zl,zb,zF,zZ] 106) (C (L [zk,zd,zl,zF,zZ,zP,za] 109) (C (B [zh,zl,zb,zF,zZ,zP,za] 105 (C (L [zcd,zh,zl,zb,zF,zZ,za] 116) (C (L [zei,zh,zl,zb,zF,zZ] 107) (C (L [zk,zh,zl,zF,zZ,zP,za] 110) Z)))) Z))))) (C (L [zcd,zl,zb,zF,zZ,za] 96) (C (L [zei,zl,zb,zF,zZ] 87) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4244 : Safe (S [zb,zF,ze,zZ,zP,za] 79) :=
  (B [zb,zF,ze,zZ,zP,za] 79 (C (L [zd,zb,zF,ze,zZ,zP,za] 98) (C ha4246 (C (L [zei,zb,zF,ze,zZ] 81) (C ha4263 (C (L [zq,zb,zF,zZ,zP,za] 86) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4243 : Safe (S [zF,ze,zZ,zP,za] 62) :=
  (B [zF,ze,zZ,zP,za] 62 (C ha4244 (C (L [zd,zF,ze,zZ,zP,za] 81) (C (B [zaZ,zF,ze,zZ,za] 69 (C (L [zd,zaZ,zF,ze,zZ,za] 88) (C (B [zi,zaZ,zF,zZ,za] 74 (C (L [zd,zi,zaZ,zF,zZ,za] 93) (C (L [zl,zaZ,zF,zZ,za] 75) Z))) (C (L [zq,zaZ,zF,zZ,za] 76) Z)))) (C (L [zi,zF,zZ,zP,za] 67) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4158 : Safe (S [ze,zE,zZ,zP,za] 59) :=
  (B [ze,zE,zZ,zP,za] 59 (C (B [zb,ze,zE,zZ,zP,za] 76 (C (L [zd,zb,ze,zE,zZ,zP,za] 95) (C (L [zaZ,zb,ze,zE,zZ,za] 83) (C (L [zi,zb,zE,zZ,zP,za] 81) Z)))) (C ha4163 (C (L [zaZ,ze,zE,zZ,za] 66) (C ha4243 (C (L [zi,zE,zZ,zP,za] 64) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4157 : Safe (S [zE,zZ,zP,za] 46) :=
  (B [zE,zZ,zP,za] 46 (C ha4158 (C (L [zQ,zE,zZ,za] 51) (C (L [zF,zZ,zP,za] 49) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4155 : Safe (S [zr,zZ,zP,za] 45) :=
  (B [zr,zZ,zP,za] 45 (C (L [ze,zr,zZ,zP,za] 58) (C ha4157 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4153 : Safe (S [zZ,zP,za,31] 38) :=
  (B [zZ,zP,za,31] 38 (C (L [ze,zZ,zP,za,31] 51) (C ha4155 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4324 : Safe (S [zds,zg,zw,zc,za] 61) :=
  (B [zds,zg,zw,zc,za] 61 (C (B [zb,zds,zg,zw,zc,za] 78 (C (B [zd,zb,zds,zg,zw,zc,za] 97 (C (L [zaQ,zd,zb,zds,zg,zc] 99) (C (B [zeF,zd,zb,zg,zw,zc,za] 100 (C (L [zaQ,zeF,zd,zb,zg,zc] 102) (C (L [zh,zeF,zb,zg,zw,zc,za] 101) Z))) (C (L [zh,zb,zds,zg,zw,zc,za] 98) Z)))) (C (L [zs,zb,zds,zg,zw] 81) (C (L [zeF,zb,zg,zw,zc,za] 81) Z)))) (C (L [zd,zds,zg,zw,zc,za] 80) (C (L [zs,zds,zg,zw] 64) (C (L [zeF,zg,zw,zc,za] 64) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4318 : Safe (S [zcA,zg,zw,zc,za] 59) :=
  (B [zcA,zg,zw,zc,za] 59 (C (B [zb,zcA,zg,zw,zc,za] 76 (C (L [zd,zb,zcA,zg,zw,zc,za] 95) (C (L [zs,zb,zcA,zg,zw] 79) Z))) (C (L [zd,zcA,zg,zw,zc,za] 78) (C (L [zs,zcA,zg,zw] 62) (C ha4324 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4312 : Safe (S [zg,zr,zw,zc,za,3] 58) :=
  (B [zg,zr,zw,zc,za,3] 58 (C (L [zb,zg,zr,zw,zc,za,3] 75) (C (L [zaA,zg,zr,zw,zc] 64) (C (L [zba,zg,zr,zw,za] 64) (C (L [zcc,zg,zr,zw,za] 65) (C (L [zam,zg,zw,zc,za,3] 63) (C ha4318 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4304 : Safe (S [ze,zr,zw,zc,za,3] 57) :=
  (B [ze,zr,zw,zc,za,3] 57 (C (L [zaA,ze,zr,zw,zc] 63) (C (B [zax,ze,zr,zw,za] 61 (C (L [zb,zax,ze,zr,zw,za] 78) (C (L [zam,zax,ze,zw,za] 66) Z))) (C (L [zba,ze,zr,zw,za] 63) (C (L [zcc,ze,zr,zw,za] 64) (C (L [zcA,ze,zw,zc,za] 58) (C ha4312 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4341 : Safe (S [zT,zr,zw,zc] 47) :=
  (B [zT,zr,zw,zc] 47 (C (L [zb,zT,zr,zw,zc] 64) (C (L [zam,zT,zw,zc] 52) (C (B [zaH,zr,zw,zc] 51 (C (L [zb,zaH,zr,zw,zc] 68) (C (L [zd,zaH,zr,zw,zc] 70) (C (B [zam,zaH,zw,zc] 56 (C (B [zb,zam,zaH,zw,zc] 73 (C (B [zd,zb,zam,zaH,zw,zc] 92 (C (L [zk,zd,zam,zaH,zw,zc] 97) (C (B [zh,zb,zam,zaH,zw,zc] 93 (C (L [zk,zh,zam,zaH,zw,zc] 98) Z)) Z))) Z)) (C (L [zd,zam,zaH,zw,zc] 75) Z))) Z)))) (C (L [zaU,zr,zw,zc] 53) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4362 : Safe (S [zb,zax,zv,zr,za] 66) :=
  (B [zb,zax,zv,zr,za] 66 (C (B [zd,zb,zax,zv,zr,za] 85 (C (L [zR,zd,zb,zax,zv,za] 94) (C (B [zK,zd,zb,zax,zr,za] 92 (C (L [zR,zK,zd,zb,zax,za] 101) (C (L [zbM,zK,zd,zb,zr,za] 100) (C (L [zk,zK,zd,zax,zr,za] 97) (C (B [zh,zK,zb,zax,zr,za] 93 (C (L [zR,zh,zK,zb,zax,za] 102) (C (L [zbM,zh,zK,zb,zr,za] 101) (C (L [zk,zh,zK,zax,zr,za] 98) Z)))) Z))))) (C (L [zbM,zd,zb,zv,zr,za] 93) (C (L [zh,zb,zax,zv,zr,za] 86) Z))))) (C (L [zR,zb,zax,zv,za] 75) (C (L [zK,zb,zax,zr,za] 73) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4361 : Safe (S [zax,zv,zr,za] 49) :=
  (B [zax,zv,zr,za] 49 (C ha4362 (C (L [zd,zax,zv,zr,za] 68) (C (B [zam,zax,zv,za] 54 (C (B [zd,zam,zax,zv,za] 73 (C (B [zK,zd,zam,zax,za] 80 (C (L [zbM,zK,zd,zam,za] 88) (C (L [zh,zK,zam,zax,za] 81) Z))) (C (L [zh,zam,zax,zv,za] 74) Z))) (C (L [zK,zam,zax,za] 61) Z))) (C (L [zK,zax,zr,za] 56) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4393 : Safe (S [zd,zD,zr,zc,za,3] 65) :=
  (B [zd,zD,zr,zc,za,3] 65 (C (B [zat,zd,zD,zr,zc,za] 83 (C (L [zR,zat,zd,zD,zc,za] 92) (C (L [zaL,zat,zd,zr,zc,za] 90) (C (B [zh,zat,zD,zr,zc,za] 84 (C (L [zR,zh,zat,zD,zc,za] 93) (C (B [zaL,zh,zat,zr,zc,za] 91 (C (L [zR,zaL,zh,zat,zc,za] 100) Z)) Z))) Z)))) (C (B [zbs,zd,zD,zr,za] 75 (C (L [zR,zbs,zd,zD,za] 84) (C (L [zaL,zbs,zd,zr,za] 82) (C (B [zh,zbs,zD,zr,za] 76 (C (L [zR,zh,zbs,zD,za] 85) (C (L [zaL,zh,zbs,zr,za] 83) (C (L [zcH,zh,zD,zr,za] 78) Z)))) (C (L [zcH,zd,zD,zr,za] 77) Z))))) (C (L [zcI,zd,zD,zr] 67) (C (L [zcv,zd,zD,zr] 68) (C (L [zR,zd,zD,zc,za,3] 74) (C (L [zaL,zd,zr,zc,za,3] 72) (C (B [zh,zD,zr,zc,za,3] 66 (C (L [zcv,zh,zD,zr] 69) (C (L [zR,zh,zD,zc,za,3] 75) (C (L [zaL,zh,zr,zc,za,3] 73) Z)))) (C (L [zbN,zD,zr,zc,za] 66) Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4438 : Safe (S [zh,zs,zD,zr,3] 69) :=
  (B [zh,zs,zD,zr,3] 69 (C (B [zR,zh,zs,zD,3] 78 (C (L [zdj,zR,zh,zD] 80) (C (L [zdM,zR,zh,zD] 81) (C (L [zdh,zR,zs,zD] 79) (C (L [zaI,zh,zs,zD,3] 81) Z))))) (C (B [zaL,zh,zs,zr,3] 76 (C (B [zR,zaL,zh,zs,3] 85 (C (L [zhf,zaL,zh,zs] 92) Z)) (C (L [zfc,zaL,zh,zs] 87) (C (L [zdj,zaL,zh,zr] 78) (C (L [zdM,zaL,zh,zr] 79) (C (L [zdh,zaL,zs,zr] 77) Z)))))) (C (L [zdj,zh,zD,zr] 71) (C (L [zdM,zh,zD,zr] 72) (C (L [zdh,zs,zD,zr] 70) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4421 : Safe (S [zd,zs,zD,zr,3] 68) :=
  (B [zd,zs,zD,zr,3] 68 (C (B [zat,zd,zs,zD,zr] 86 (C (L [zR,zat,zd,zs,zD] 95) (C (B [zaL,zat,zd,zs,zr] 93 (C (L [zp,zaL,zat,zs,zr] 98) Z)) (C (L [zp,zat,zs,zD,zr] 91) Z)))) (C (B [zR,zd,zs,zD,3] 77 (C (L [zdj,zR,zd,zD] 79) (C (L [zbN,zR,zs,zD] 78) Z))) (C (B [zaL,zd,zs,zr,3] 75 (C (B [zR,zaL,zd,zs,3] 84 (C (L [zdj,zR,zaL,zd] 86) (C (L [zdM,zR,zaL,zd] 87) (C (L [zbN,zR,zaL,zs] 85) Z)))) (C (L [zdj,zaL,zd,zr] 77) (C (L [zbN,zaL,zs,zr] 76) Z)))) (C (L [zdj,zd,zD,zr] 70) (C ha4438 (C (L [zbN,zs,zD,zr] 69) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4420 : Safe (S [zs,zD,zr,3] 49) :=
  (B [zs,zD,zr,3] 49 (C ha4421 (C (L [zat,zs,zD,zr] 67) (C (L [zR,zs,zD,3] 58) (C (L [zaL,zs,zr,3] 56) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4489 : Safe (S [zR,zaG,zd,zc,za,3] 80) :=
  (B [zR,zaG,zd,zc,za,3] 80 (C (B [zp,zR,zaG,zc,za,3] 85 (C (L [zgp,zp,zR,zaG] 95) (C (B [zeG,zp,zR,zc,za] 89 Z) (C (L [zfx,zp,zR,zc,za] 91) (C (L [zek,zR,zaG,zc,za] 86) Z))))) (C (L [zeG,zR,zd,zc,za] 84) (C (L [zfx,zR,zd,zc,za] 86) (C (B [zaI,zaG,zd,zc,za,3] 83 (C (L [zgp,zaI,zaG,zd] 93) (C (B [zeG,zaI,zd,zc,za] 87 (C (L [zbt,zeG,zaI,za] 89) Z)) (C (L [zfx,zaI,zd,zc,za] 89) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4487 : Safe (S [zaG,zd,zr,zc,za,3] 71) :=
  (B [zaG,zd,zr,zc,za,3] 71 (C (L [zbo,zaG,zd,zr,zc] 85) (C ha4489 (C (L [zfc,zaG,zd,zc,za] 82) (C (L [zaz,zaG,zd,zc,3] 75) (C (L [zp,zaG,zr,zc,za,3] 76) (C (B [zbN,zaG,zr,zc,za] 72 (C (L [zaz,zbN,zaG,zc] 76) (C (B [zbi,zbN,zr,zc,za] 75 (C (B [zaz,zbi,zbN,zc] 79 (C (L [zel,zaz,zbi,zc] 85) (C (L [zbF,zaz,zbN,zc] 84) Z))) Z)) Z))) (C (B [zbi,zd,zr,zc,za,3] 74 (C (L [zbo,zbi,zd,zr,zc] 88) (C (L [zfc,zbi,zd,zc,za] 85) (C (L [zaz,zbi,zd,zc,3] 78) (C (L [zp,zbi,zr,zc,za,3] 79) Z))))) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4462 : Safe (S [zd,zY,zr,zc,za,3] 70) :=
  (B [zd,zY,zr,zc,za,3] 70 (C (B [zat,zd,zY,zr,zc,za] 88 (C (B [zR,zat,zd,zY,zc,za] 97 (C (B [zp,zR,zat,zY,zc,za] 102 Z) (C (B [zaI,zat,zd,zY,zc,za] 100 Z) Z))) (C (L [zaz,zat,zd,zY,zc] 92) (C (L [zp,zat,zY,zr,zc,za] 93) Z)))) (C (B [zbs,zd,zY,zr,za] 80 (C (B [zR,zbs,zd,zY,za] 89 (C (L [zp,zR,zbs,zY,za] 94) (C (L [zej,zR,zd,zY,za] 95) (C (B [zaI,zbs,zd,zY,za] 92 (C (L [zp,zaI,zbs,zY,za] 97) (C (L [zej,zaI,zd,zY,za] 98) Z))) Z)))) (C (L [zaz,zbs,zd,zY] 84) (C (L [zp,zbs,zY,zr,za] 85) (C (B [zcH,zd,zY,zr,za] 82 (C (L [zaz,zcH,zd,zY] 86) (C (L [zp,zcH,zY,zr,za] 87) Z))) Z))))) (C (B [zcI,zd,zY,zr] 72 (C (L [zp,zcI,zY,zr] 77) Z)) (C (L [zcv,zd,zY,zr] 73) (C (B [zR,zd,zY,zc,za,3] 79 (C (L [zbo,zR,zd,zY,zc] 93) (C (L [zbN,zR,zY,zc,za] 80) Z))) (C ha4487 (C (B [zh,zY,zr,zc,za,3] 71 (C (L [zbo,zh,zY,zr,zc] 85) (C (B [zcv,zh,zY,zr] 74 (C (L [zgq,zh,zY,zr] 80) Z)) (C (B [zR,zh,zY,zc,za,3] 80 (C (L [zbo,zR,zh,zY,zc] 94) (C (B [zdh,zR,zY,zc,za] 81 (C (L [zaI,zdh,zY,zc,za] 84) Z)) (C (L [zaI,zh,zY,zc,za,3] 83) Z)))) (C (L [zaz,zh,zY,zc,3] 75) (C (L [zdh,zY,zr,zc,za] 72) Z)))))) (C (L [zbN,zY,zr,zc,za] 71) Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4531 : Safe (S [zs,zY,zr,3] 54) :=
  (B [zs,zY,zr,3] 54 (C (B [zat,zs,zY,zr] 72 Z) (C (B [zR,zs,zY,3] 63 (C (L [zdj,zR,zY] 65) (C (L [zdM,zR,zY] 66) Z))) (C (B [zaG,zs,zr,3] 55 (C (L [zfc,zaG,zs] 66) (C (L [zdM,zaG,zr] 58) (C (B [zbi,zs,zr,3] 58 (C (L [zaJ,zbi,zs,3] 75) (C (B [zbF,zs,zr,3] 63 (C (B [zaJ,zbF,zs,3] 80 (C (L [zM,zaJ,zbF,zs,3] 111) (C (L [zce,zaJ,zs,3] 83) Z))) (C (L [zce,zs,zr,3] 66) Z))) Z))) (C (L [zeG,zs,zr] 59) Z))))) (C (L [zdj,zY,zr] 56) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4551 : Safe (S [zaG,zr,zc,za,3] 52) :=
  (B [zaG,zr,zc,za,3] 52 (C (B [zat,zaG,zr,zc,za] 70 (C (B [zR,zat,zaG,zc,za] 79 (C (L [zbi,zR,zat,zc,za] 82) (C (L [zaI,zat,zaG,zc,za] 82) Z))) (C (L [zbi,zat,zr,zc,za] 73) Z))) (C (B [zbs,zaG,zr,za] 62 (C (B [zR,zbs,zaG,za] 71 (C (L [zbi,zR,zbs,za] 74) (C (B [zcH,zR,zaG,za] 73 (C (L [zbi,zcH,zR,za] 76) (C (L [zaI,zcH,zaG,za] 76) Z))) Z))) (C (L [zbi,zbs,zr,za] 65) (C (L [zcH,zaG,zr,za] 64) Z)))) (C (L [zcv,zaG,zr] 55) (C (L [zR,zaG,zc,za,3] 61) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4461 : Safe (S [zY,zr,zc,za,3] 51) :=
  (B [zY,zr,zc,za,3] 51 (C ha4462 (C (B [zat,zY,zr,zc,za] 69 (C (L [zR,zat,zY,zc,za] 78) Z)) (C (L [zbs,zY,zr,za] 61) (C ha4531 (C (L [zcI,zY,zr] 53) (C (L [zcv,zY,zr] 54) (C (L [zR,zY,zc,za,3] 60) (C ha4551 Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4392 : Safe (S [zD,zr,zc,za,3] 46) :=
  (B [zD,zr,zc,za,3] 46 (C ha4393 (C (L [zat,zD,zr,zc,za] 64) (C (L [zbs,zD,zr,za] 56) (C ha4420 (C (L [zcI,zD,zr] 48) (C (L [zcv,zD,zr] 49) (C (L [zR,zD,zc,za,3] 55) (C ha4461 (C (L [zaL,zr,zc,za,3] 53) Z))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4358 : Safe (S [zv,zr,zc,za,3] 45) :=
  (B [zv,zr,zc,za,3] 45 (C (L [zb,zv,zr,zc,za,3] 62) (C (L [zaA,zv,zr,zc] 51) (C ha4361 (C (L [zba,zv,zr,za] 51) (C (L [zcc,zv,zr,za] 52) (C (L [zam,zv,zc,za,3] 50) (C (B [zcA,zv,zc,za] 46 (C (L [zb,zcA,zv,zc,za] 63) (C (L [zds,zv,zc,za] 48) Z))) (C ha4392 Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4610 : Safe (S [zap,zd,ze,zw,zc,za,3] 87) :=
  (B [zap,zd,ze,zw,zc,za,3] 87 (C (B [zbo,zap,zd,ze,zw,zc] 101 (C (L [zbO,zbo,zap,zd,zc] 102) (C (B [zp,zbo,zap,ze,zw,zc] 106 (C (L [zbO,zp,zbo,zap,zc] 107) (C (L [zdo,zp,zbo,zap,zc] 109) Z))) Z))) (C (B [zdt,zap,zd,ze,za] 89 (C (B [zp,zdt,zap,ze,za] 94 Z) Z)) (C (L [zeH,zap,zd,zw,zc] 89) (C (L [zeI,zap,zd,zw,za] 89) (C (L [zbO,zap,zd,zc,za,3] 88) (C (B [zp,zap,ze,zw,zc,za,3] 92 (C (L [zeH,zp,zap,zw,zc] 94) (C (L [zeI,zp,zap,zw,za] 94) (C (L [zbO,zp,zap,zc,za,3] 93) (C (L [zek,zap,ze,zw,zc,za] 93) Z))))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4590 : Safe (S [zX,zd,ze,zw,zc,za,3] 84) :=
  (B [zX,zd,ze,zw,zc,za,3] 84 (C (B [zbo,zX,zd,ze,zw,zc] 98 (C (L [zbO,zbo,zX,zd,zc] 99) (C (L [zp,zbo,zX,ze,zw,zc] 103) Z))) (C (B [zdt,zX,zd,ze,za] 86 (C (L [zp,zdt,zX,ze,za] 91) Z)) (C (L [zeH,zX,zd,zw,zc] 86) (C (L [zeI,zX,zd,zw,za] 86) (C (B [zp,zX,ze,zw,zc,za,3] 89 (C (L [zeH,zp,zX,zw,zc] 91) (C (L [zeI,zp,zX,zw,za] 91) (C (L [zbO,zp,zX,zc,za,3] 90) Z)))) (C (B [zbN,zX,ze,zw,zc,za] 85 (C (B [zbO,zbN,zX,zc,za] 86 (C (B [zel,zbO,zX,zc,za] 92 (C (L [zgh,zel,zbO,zc] 94) (C (L [zfd,zel,zX,zc,za] 95) Z))) (C (L [zfd,zbN,zX,zc,za] 89) Z))) (C (L [zdo,zbN,zX,zc,za] 88) (C (L [zel,zX,ze,zw,zc,za] 91) Z)))) (C ha4610 Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4626 : Safe (S [zbX,zd,ze,zw,zc,za] 82) :=
  (B [zbX,zd,ze,zw,zc,za] 82 (C (B [zbO,zbX,zd,zc,za] 83 (C (L [zbt,zbO,zbX,za] 85) (C (B [zfd,zbX,zd,zc,za] 86 (C (L [zbt,zfd,zbX,za] 88) (C (L [zhg,zbX,zd,zc,za] 87) Z))) Z))) (C (L [zdo,zbX,zd,zc,za] 85) (C (B [zeJ,zd,ze,zw,zc,za] 88 (C (B [zdo,zeJ,zd,zc,za] 91 (C (L [zbt,zdo,zeJ,za] 93) Z)) (C (L [zbt,zeJ,ze,zw,za] 90) (C (B [zem,zd,ze,zw,zc,za] 89 (C (B [zM,zem,zd,ze,zw,zc,za] 120 (C (B [zfq,zM,zem,zd,zw,za] 130 Z) (C (L [zgr,zM,zem,zd,zw] 123) Z))) (C (B [zfq,zem,zd,zw,za] 99 Z) (C (L [zgr,zem,zd,zw] 92) Z)))) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4570 : Safe (S [zd,ze,zE,zw,zc,za,3] 77) :=
  (B [zd,ze,zE,zw,zc,za,3] 77 (C (B [zat,zd,ze,zE,zw,zc,za] 95 (C (B [zbO,zat,zd,zE,zc,za] 96 Z) (C (L [zdo,zat,zd,zE,zc,za] 98) (C (B [zp,zat,ze,zE,zw,zc,za] 100 (C (B [zdo,zp,zat,zE,zc,za] 103 Z) Z)) Z)))) (C (L [zbo,zd,ze,zE,zw,zc] 91) (C (B [zbs,zd,ze,zE,zw,za] 87 (C (L [zbO,zbs,zd,zE,za] 88) (C (B [zp,zbs,ze,zE,zw,za] 92 (C (L [zbO,zp,zbs,zE,za] 93) (C (L [zej,zp,ze,zE,zw,za] 98) Z))) (C (L [zej,zd,ze,zE,zw,za] 93) Z)))) (C (L [zcv,zd,ze,zE,zw] 80) (C (B [zcZ,zd,ze,zE,zc,za] 85 (C (L [zp,zcZ,ze,zE,zc,za] 90) Z)) (C (B [zaQ,zd,ze,zE,zc,3] 79 (C (L [zp,zaQ,ze,zE,zc,3] 84) (C (B [zbN,zaQ,ze,zE,zc] 80 Z) Z))) (C (L [zdt,zd,ze,zE,za] 79) (C ha4590 (C ha4626 (C (B [zq,zd,zE,zw,zc,za,3] 84 (C (B [zbo,zq,zd,zE,zw,zc] 98 (C (L [zp,zbo,zq,zE,zw,zc] 103) Z)) (C (L [zdt,zq,zd,zE,za] 86) (C (B [zp,zq,zE,zw,zc,za,3] 89 Z) (C (B [zbN,zq,zE,zw,zc,za] 85 (C (L [zel,zq,zE,zw,zc,za] 91) Z)) (C (B [zeK,zd,zE,zw,zc,za] 85 (C (B [zp,zeK,zE,zw,zc,za] 90 Z) Z)) Z)))))) (C (B [zh,ze,zE,zw,zc,za,3] 78 (C (B [zbo,zh,ze,zE,zw,zc] 92 (C (L [zbO,zbo,zh,zE,zc] 93) Z)) (C (L [zdt,zh,ze,zE,za] 80) (C (L [zeH,zh,zE,zw,zc] 80) (C (L [zeI,zh,zE,zw,za] 80) (C (B [zdh,ze,zE,zw,zc,za] 79 (C (L [zbO,zdh,zE,zc,za] 80) Z)) Z)))))) (C (B [zbN,ze,zE,zw,zc,za] 78 Z) Z)))))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4672 : Safe (S [zbs,ze,zE,zw,za] 68) :=
  (B [zbs,ze,zE,zw,za] 68 (C (L [zaQ,zbs,ze,zE] 70) (C (B [zX,zbs,ze,zw,za] 75 (C (L [zaQ,zX,zbs,ze] 77) (C (B [zq,zX,zbs,zw,za] 82 (C (L [zej,zq,zX,zw,za] 88) (C (B [zap,zq,zbs,zw,za] 85 (C (B [zej,zap,zq,zw,za] 91 Z) (C (L [zhh,zap,zq,zw] 86) Z))) Z))) (C (B [zcH,zX,ze,zw,za] 77 (C (L [zap,zcH,ze,zw,za] 80) Z)) (C (L [zap,zbs,ze,zw,za] 78) Z))))) (C (B [zq,zbs,zE,zw,za] 75 (C (L [zaQ,zq,zbs,zE] 77) (C (B [zcH,zq,zE,zw,za] 77 Z) (C (B [zz,zbs,zE,zw,za] 76 (C (B [zaQ,zz,zbs,zE] 78 Z) (C (B [zcH,zz,zE,zw,za] 78 Z) Z))) Z)))) (C (L [zcH,ze,zE,zw,za] 70) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4711 : Safe (S [zq,zX,zw,zc,za,3] 72) :=
  (B [zq,zX,zw,zc,za,3] 72 (C (L [zbo,zq,zX,zw,zc] 86) (C (B [zcv,zq,zX,zw] 75 (C (L [zap,zcv,zq,zw] 78) (C (B [zz,zcv,zX,zw] 76 (C (L [zgq,zz,zX,zw] 82) Z)) Z))) (C (B [zcZ,zq,zX,zc,za] 80 (C (L [zap,zcZ,zq,zc,za] 83) Z)) (C (B [zaQ,zq,zX,zc,3] 74 (C (L [zap,zaQ,zq,zc,3] 77) (C (L [zeK,zaQ,zX,zc] 75) Z))) (C (L [zdt,zq,zX,za] 74) (C (L [zap,zq,zw,zc,za,3] 75) (C (B [zz,zX,zw,zc,za,3] 73 (C (L [zbo,zz,zX,zw,zc] 87) (C (B [zcZ,zz,zX,zc,za] 81 (C (L [zap,zcZ,zz,zc,za] 84) Z)) (C (B [zaQ,zz,zX,zc,3] 75 (C (B [zap,zaQ,zz,zc,3] 78 (C (L [zfy,zap,zaQ,zc] 79) Z)) (C (L [zfy,zaQ,zX,zc] 76) Z))) (C (L [zdt,zz,zX,za] 75) (C (L [zap,zz,zw,zc,za,3] 76) (C (L [zfy,zX,zw,zc,za] 74) Z))))))) (C (L [zeK,zX,zw,zc,za] 73) Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4707 : Safe (S [zX,ze,zw,zc,za,3] 65) :=
  (B [zX,ze,zw,zc,za,3] 65 (C (L [zcv,zX,ze,zw] 68) (C (L [zcZ,zX,ze,zc,za] 73) (C (L [zaQ,zX,ze,zc,3] 67) (C ha4711 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4569 : Safe (S [ze,zE,zw,zc,za,3] 58) :=
  (B [ze,zE,zw,zc,za,3] 58 (C ha4570 (C (B [zat,ze,zE,zw,zc,za] 76 (C (L [zaQ,zat,ze,zE,zc] 78) (C (B [zX,zat,ze,zw,zc,za] 83 (C (B [zaQ,zX,zat,ze,zc] 85 (C (L [zap,zaQ,zat,ze,zc] 88) Z)) (C (B [zq,zX,zat,zw,zc,za] 90 Z) (C (L [zap,zat,ze,zw,zc,za] 86) Z)))) (C (B [zq,zat,zE,zw,zc,za] 83 (C (B [zaQ,zq,zat,zE,zc] 85 Z) (C (B [zz,zat,zE,zw,zc,za] 84 (C (B [zaQ,zz,zat,zE,zc] 86 Z) Z)) Z))) Z)))) (C ha4672 (C (B [zs,ze,zE,zw,3] 61 (C (L [zcZ,zs,ze,zE] 69) (C (L [zdj,ze,zE,zw] 63) (C (L [zdM,ze,zE,zw] 64) Z)))) (C (B [zcI,ze,zE,zw] 60 (C (B [zX,zcI,ze,zw] 67 (C (L [zap,zcI,ze,zw] 70) Z)) (C (L [zq,zcI,zE,zw] 67) Z))) (C (L [zcv,ze,zE,zw] 61) (C (B [zeL,ze,zE,zc,za] 64 (C (B [zX,zeL,ze,zc,za] 71 (C (L [zap,zeL,ze,zc,za] 74) Z)) (C (B [zq,zeL,zE,zc,za] 71 (C (B [zz,zeL,zE,zc,za] 72 Z) Z)) Z))) (C (L [zcZ,ze,zE,zc,za] 66) (C (L [zaQ,ze,zE,zc,3] 60) (C ha4707 (C (B [zbX,ze,zw,zc,za] 63 (C (L [zaQ,zbX,ze,zc] 65) (C (B [zq,zbX,zw,zc,za] 70 (C (L [zaQ,zq,zbX,zc] 72) (C (B [zz,zbX,zw,zc,za] 71 (C (B [zaQ,zz,zbX,zc] 73 (C (L [zeJ,zaQ,zz,zc] 79) Z)) Z)) Z))) Z))) (C (B [zq,zE,zw,zc,za,3] 65 (C (L [zcv,zq,zE,zw] 68) (C (L [zcZ,zq,zE,zc,za] 73) (C (L [zaQ,zq,zE,zc,3] 67) (C (B [zz,zE,zw,zc,za,3] 66 (C (L [zcZ,zz,zE,zc,za] 74) (C (B [zaQ,zz,zE,zc,3] 68 Z) Z))) (C (L [zeK,zE,zw,zc,za] 66) Z)))))) Z)))))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4568 : Safe (S [zE,zw,zc,za,3] 45) :=
  (B [zE,zw,zc,za,3] 45 (C ha4569 (C (L [zaA,zE,zw,zc] 51) (C (L [zax,zE,zw,za] 49) (C (L [zba,zE,zw,za] 51) (C (L [zcc,zE,zw,za] 52) (C (L [zF,zw,zc,za,3] 48) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4303 : Safe (S [zr,zw,zc,za,3] 44) :=
  (B [zr,zw,zc,za,3] 44 (C ha4304 (C (B [zai,zr,zw,zc,za] 55 (C (L [zb,zai,zr,zw,zc,za] 72) (C (L [zam,zai,zw,zc,za] 60) (C (L [zf,zr,zw,zc,za] 57) Z)))) (C ha4341 (C (L [zaA,zr,zw,zc] 50) (C (L [zax,zr,zw,za] 48) (C (L [zba,zr,zw,za] 50) (C ha4358 (C ha4568 (C (L [zcA,zw,zc,za] 45) Z))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4757 : Safe (S [zai,zw,zc,za,31] 48) :=
  (B [zai,zw,zc,za,31] 48 (C (B [ze,zai,zw,zc,za,31] 61 (C (L [zI,ze,zai,zw,zc,za] 72) (C (L [zaj,ze,zai,zw,za] 63) (C (L [zf,ze,zw,zc,za,31] 63) (C (B [zg,zai,zw,zc,za,31] 62 (C (L [zI,zg,zai,zw,zc,za] 73) (C (L [zaj,zg,zai,zw,za] 64) (C (B [zf,zg,zw,zc,za,31] 64 (C (L [zb,zf,zg,zw,zc,za,31] 81) (C (L [zI,zf,zg,zw,zc,za] 75) (C (L [zaj,zf,zg,zw,za] 66) Z)))) Z)))) Z))))) (C (L [zaj,zai,zw,za] 50) (C (L [zf,zw,zc,za,31] 50) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4795 : Safe (S [zb,zaH,zI,zD,zc] 74) :=
  (B [zb,zaH,zI,zD,zc] 74 (C (B [zd,zb,zaH,zI,zD,zc] 93 (C (B [zaL,zd,zb,zaH,zI,zc] 100 (C (B [zk,zaL,zd,zaH,zI,zc] 105 (C (L [zp,zk,zaL,zaH,zI,zc] 110) (C (L [zH,zaL,zd,zaH,zI,zc] 108) Z))) (C (L [zp,zaL,zb,zaH,zI,zc] 105) Z))) (C (L [zk,zd,zaH,zI,zD,zc] 98) (C (B [zh,zb,zaH,zI,zD,zc] 94 (C (B [zk,zh,zaH,zI,zD,zc] 99 (C (L [zdH,zk,zh,zaH,zI,zc] 112) (C (B [zH,zh,zaH,zI,zD,zc] 102 (C (L [zdH,zH,zh,zaH,zI,zc] 115) Z)) Z))) Z)) Z)))) (C (B [zY,zb,zaH,zI,zc] 79 (C (L [zk,zY,zaH,zI,zc] 84) Z)) (C (L [zaL,zb,zaH,zI,zc] 81) (C (L [zk,zaH,zI,zD,zc] 79) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4794 : Safe (S [zaH,zI,zD,zc] 57) :=
  (B [zaH,zI,zD,zc] 57 (C ha4795 (C (L [zd,zaH,zI,zD,zc] 76) (C (B [zJ,zaH,zI,zc] 60 Z) (C (L [zY,zaH,zI,zc] 62) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4817 : Safe (S [zb,zJ,zI,zT,zc] 73) :=
  (B [zb,zJ,zI,zT,zc] 73 (C (L [zd,zb,zJ,zI,zT,zc] 92) (C (B [zaU,zb,zJ,zI,zc] 79 (C (B [zd,zaU,zb,zJ,zI,zc] 98 (C (L [zk,zd,zaU,zJ,zI,zc] 103) (C (B [zh,zaU,zb,zJ,zI,zc] 99 (C (B [zk,zh,zaU,zJ,zI,zc] 104 (C (L [zcj,zk,zh,zaU,zI,zc] 113) (C (L [zfz,zk,zh,zJ,zI,zc] 113) (C (B [zH,zh,zaU,zJ,zI,zc] 107 (C (L [zcj,zH,zh,zaU,zI,zc] 116) (C (L [zfz,zH,zh,zJ,zI,zc] 116) Z))) Z)))) Z)) Z))) (C (L [zk,zaU,zJ,zI,zc] 84) Z))) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4816 : Safe (S [zJ,zI,zT,zc] 56) :=
  (B [zJ,zI,zT,zc] 56 (C ha4817 (C (L [zd,zJ,zI,zT,zc] 75) (C (L [zaU,zJ,zI,zc] 62) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4789 : Safe (S [zI,zD,zT,zc] 53) :=
  (B [zI,zD,zT,zc] 53 (C (B [zb,zI,zD,zT,zc] 70 (C (L [zd,zb,zI,zD,zT,zc] 89) (C (L [zaU,zb,zI,zD,zc] 76) (C (L [zY,zb,zI,zT,zc] 75) Z)))) (C ha4794 (C (L [zaU,zI,zD,zc] 59) (C ha4816 (C (L [zY,zI,zT,zc] 58) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4835 : Safe (S [zb,zaj,zD,zT] 61) :=
  (B [zb,zaj,zD,zT] 61 (C (B [zd,zb,zaj,zD,zT] 80 (C (L [zaL,zd,zb,zaj,zT] 87) (C (L [zk,zd,zaj,zD,zT] 85) (C (B [zh,zb,zaj,zD,zT] 81 (C (L [zaL,zh,zb,zaj,zT] 88) (C (L [zk,zh,zaj,zD,zT] 86) Z))) Z)))) (C (B [zaU,zb,zaj,zD] 67 (C (L [zk,zaU,zaj,zD] 72) Z)) (C (B [zY,zb,zaj,zT] 66 (C (L [zk,zY,zaj,zT] 71) (C (B [zaG,zb,zaj,zT] 67 (C (L [zB,zaG,zaj,zT] 76) Z)) Z))) (C (L [zaL,zb,zaj,zT] 68) (C (B [zaC,zb,zD,zT] 64 (C (L [zbT,zaC,zb,zD] 76) (C (B [zk,zaC,zD,zT] 69 (C (L [zdH,zk,zaC,zT] 82) (C (L [zgs,zk,zaC] 71) (C (B [zH,zaC,zD,zT] 72 (C (B [zdH,zH,zaC,zT] 85 (C (L [zbJ,zdH,zaC,zT] 90) Z)) (C (L [zgs,zH,zaC] 74) Z))) Z)))) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4864 : Safe (S [zaC,zD,zT] 47) :=
  (B [zaC,zD,zT] 47 (C (L [zd,zaC,zD,zT] 66) (C (B [zaU,zaC,zD] 53 (C (L [zd,zaU,zaC,zD] 72) (C (B [zY,zaU,zaC] 58 (C (B [zd,zY,zaU,zaC] 77 (C (L [zfz,zd,zY,zaC] 86) Z)) (C (L [zch,zY,zaU] 61) (C (B [zaG,zaU,zaC] 59 (C (L [zch,zaG,zaU] 62) (C (L [zbi,zaU,zaC] 62) Z))) Z)))) (C (L [zaL,zaU,zaC] 60) Z)))) (C (B [zY,zaC,zT] 52 (C (L [zd,zY,zaC,zT] 71) (C (L [zaG,zaC,zT] 53) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4834 : Safe (S [zaj,zD,zT] 44) :=
  (B [zaj,zD,zT] 44 (C ha4835 (C (L [zd,zaj,zD,zT] 63) (C (B [zaU,zaj,zD] 50 (C (L [zd,zaU,zaj,zD] 69) (C (L [zY,zaU,zaj] 55) Z))) (C (B [zJ,zaj,zT] 47 Z) (C (L [zY,zaj,zT] 49) (C ha4864 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4888 : Safe (S [zJ,zaH,zc,31] 49) :=
  (B [zJ,zaH,zc,31] 49 (C (B [zb,zJ,zaH,zc,31] 66 (C (L [zd,zb,zJ,zaH,zc,31] 85) (C (B [zN,zb,zJ,zaH,zc] 79 (C (B [zd,zN,zb,zJ,zaH,zc] 98 (C (L [zk,zd,zN,zJ,zaH,zc] 103) (C (L [zh,zN,zb,zJ,zaH,zc] 99) Z))) (C (B [zW,zb,zJ,zaH,zc] 80 (C (B [zd,zW,zb,zJ,zaH,zc] 99 (C (L [zk,zd,zW,zJ,zaH,zc] 104) (C (L [zp,zW,zb,zJ,zaH,zc] 104) Z))) (C (L [zk,zW,zJ,zaH,zc] 85) Z))) Z))) Z))) (C (L [zd,zJ,zaH,zc,31] 68) (C (L [zN,zJ,zaH,zc] 62) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4879 : Safe (S [zaH,zD,zc,31] 46) :=
  (B [zaH,zD,zc,31] 46 (C (B [zb,zaH,zD,zc,31] 63 (C (L [zd,zb,zaH,zD,zc,31] 82) (C (B [zN,zb,zaH,zD,zc] 76 (C (L [zd,zN,zb,zaH,zD,zc] 95) (C (L [zY,zN,zb,zaH,zc] 81) (C (L [zW,zb,zaH,zD,zc] 77) Z)))) (C (L [zY,zb,zaH,zc,31] 68) Z)))) (C (L [zN,zaH,zD,zc] 59) (C ha4888 (C (L [zY,zaH,zc,31] 51) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4787 : Safe (S [zD,zT,zc,31] 42) :=
  (B [zD,zT,zc,31] 42 (C (L [zb,zD,zT,zc,31] 59) (C ha4789 (C (L [zN,zD,zT,zc] 55) (C ha4834 (C ha4879 (C (L [zaU,zD,zc,31] 48) (C (B [zJ,zT,zc,31] 45 (C (B [zb,zJ,zT,zc,31] 62 (C (L [zd,zb,zJ,zT,zc,31] 81) (C (L [zN,zb,zJ,zT,zc] 75) (C (L [zaU,zb,zJ,zc,31] 68) Z)))) (C (L [zN,zJ,zT,zc] 58) (C (L [zaU,zJ,zc,31] 51) Z)))) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4783 : Safe (S [zv,zT,zc,31] 41) :=
  (B [zv,zT,zc,31] 41 (C (L [zI,zv,zT,zc] 52) (C (L [zaj,zv,zT] 43) (C (L [zaH,zv,zc,31] 45) (C ha4787 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4772 : Safe (S [zT,zw,zc,31] 40) :=
  (B [zT,zw,zc,31] 40 (C (B [ze,zT,zw,zc,31] 53 (C (L [zI,ze,zT,zw,zc] 64) (C (L [zaj,ze,zT,zw] 55) (C (L [zaH,ze,zw,zc,31] 57) (C (B [zg,zT,zw,zc,31] 54 (C (L [zb,zg,zT,zw,zc,31] 71) (C (L [zI,zg,zT,zw,zc] 65) (C (L [zaj,zg,zT,zw] 56) (C (L [zaH,zg,zw,zc,31] 58) Z))))) Z))))) (C (L [zaj,zT,zw] 42) (C ha4783 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4915 : Safe (S [zg,zZ,zw,za,31] 53) :=
  (B [zg,zZ,zw,za,31] 53 (C (B [zb,zg,zZ,zw,za,31] 70 (C (L [zd,zb,zg,zZ,zw,za,31] 89) (C (L [zN,zb,zg,zZ,zw,za] 83) Z))) (C (L [zd,zg,zZ,zw,za,31] 72) (C (B [zI,zg,zZ,zw,za] 64 (C (B [zb,zI,zg,zZ,zw,za] 81 (C (L [zfe,zb,zI,zg,za] 83) (C (L [zU,zb,zI,zZ,zw,za] 92) (C (B [zk,zI,zg,zZ,zw,za] 86 (C (B [zfe,zk,zI,zg,za] 88 Z) (C (B [zU,zk,zI,zZ,zw,za] 97 (C (B [zfe,zU,zk,zI,za] 99 Z) (C (B [zH,zU,zI,zZ,zw,za] 100 Z) Z))) (C (B [zH,zI,zg,zZ,zw,za] 89 (C (B [zfe,zH,zI,zg,za] 91 Z) Z)) Z)))) Z)))) (C (L [zd,zI,zg,zZ,zw,za] 83) Z))) (C (L [zN,zg,zZ,zw,za] 66) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4912 : Safe (S [ze,zZ,zw,za,31] 52) :=
  (B [ze,zZ,zw,za,31] 52 (C (L [zb,ze,zZ,zw,za,31] 69) (C (L [zI,ze,zZ,zw,za] 63) (C ha4915 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4911 : Safe (S [zZ,zw,za,31] 39) :=
  (B [zZ,zw,za,31] 39 (C ha4912 (C (B [zv,zZ,za,31] 40 (C (L [zb,zv,zZ,za,31] 57) (C (B [zI,zv,zZ,za] 51 (C (L [zb,zI,zv,zZ,za] 68) Z)) (C (L [zN,zv,zZ,za] 53) Z)))) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4971 : Safe (S [zbY,zcC,zh,zq,zb] 135) :=
  (B [zbY,zcC,zh,zq,zb] 135 (C (B [zck,zbY,zcC,zh,zq] 158 (C (L [zdz,zck,zbY,zcC,zq] 181) (C (B [zdA,zck,zbY,zcC] 159 (C (B [zdO,zdA,zck,zbY] 166 (C (L [zhi,zdO,zck,zbY] 171) Z)) (C (L [zgt,zdA,zck,zcC] 164) Z))) (C (L [zdO,zck,zbY,zh,zq] 165) Z)))) (C (L [zdz,zbY,zcC,zq,zb] 158) (C (B [zdN,zbY,zcC,zq] 138 (C (L [zdO,zdN,zbY,zq] 145) Z)) (C (L [zdA,zbY,zcC,zb] 136) (C (L [zdO,zbY,zh,zq,zb] 142) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4970 : Safe (S [zcC,zh,zq,zb,zaM] 109) :=
  (B [zcC,zh,zq,zb,zaM] 109 (C ha4971 (C (B [zck,zcC,zh,zq,zaM] 132 (C (L [zdP,zck,zcC,zq] 140) (C (L [zdA,zck,zcC,zaM] 133) (C (L [zdO,zck,zh,zq,zaM] 139) Z)))) (C (L [zdP,zcC,zq,zb] 117) (C (B [zdN,zcC,zq,zaM] 112 (C (L [zdO,zdN,zq,zaM] 119) Z)) (C (L [zdA,zcC,zb,zaM] 110) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4996 : Safe (S [zci,zbC,zh,zo,zaM,zc,za] 140) :=
  (B [zci,zbC,zh,zo,zaM,zc,za] 140 (C (B [zbY,zci,zbC,zh,zo,zc,za] 166 (C (L [zdQ,zbY,zci,zbC,zh,za] 184) (C (B [zcS,zbY,zbC,zh,zo,zc,za] 169 (C (L [zdQ,zcS,zbY,zbC,zh,za] 187) Z)) Z))) (C (L [zgu,zci,zbC,zh,zo,za] 159) (C (L [zdQ,zci,zbC,zh,zaM,za] 158) (C (B [zdk,zci,zbC,zh,zc,za] 150 (C (L [zdz,zdk,zci,zbC,zc,za] 173) (C (B [zcS,zdk,zbC,zh,zc,za] 153 (C (L [zdz,zcS,zdk,zbC,zc,za] 176) (C (L [zfA,zdk,zbC,zh,zc,za] 156) Z))) Z))) (C (L [zdP,zci,zbC,zo,zc,za] 148) (C (B [zcS,zbC,zh,zo,zaM,zc,za] 143 (C (L [zgu,zcS,zbC,zh,zo,za] 162) (C (L [zdQ,zcS,zbC,zh,zaM,za] 161) (C (L [zdP,zcS,zbC,zo,zc,za] 151) Z)))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4993 : Safe (S [zbC,zh,zq,zo,zaM,zc,za] 123) :=
  (B [zbC,zh,zq,zo,zaM,zc,za] 123 (C (L [zbY,zbC,zh,zq,zo,zc,za] 149) (C (B [zdk,zbC,zh,zq,zc,za] 133 Z) (C ha4996 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5013 : Safe (S [zcD,zh,zq,zo,zaM] 107) :=
  (B [zcD,zh,zq,zo,zaM] 107 (C (L [zbY,zcD,zh,zq,zo] 133) (C (L [zdk,zcD,zh,zq] 117) (C (B [zci,zcD,zh,zo,zaM] 124 (C (B [zbY,zci,zcD,zh,zo] 150 (C (L [zdz,zbY,zci,zcD,zo] 173) (C (L [zgt,zci,zcD,zh,zo] 155) Z))) (C (L [zdz,zci,zcD,zo,zaM] 147) (C (L [zdP,zci,zcD,zo] 132) (C (B [zcS,zcD,zh,zo,zaM] 127 (C (L [zdz,zcS,zcD,zo,zaM] 150) (C (B [zdP,zcS,zcD,zo] 135 (C (L [zfA,zdP,zcD,zo] 138) (C (L [zhj,zcS,zcD,zo] 138) Z))) (C (L [zfA,zcD,zh,zo,zaM] 130) Z)))) Z))))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4963 : Safe (S [zh,zq,zb,zo,zaM,zc,za] 104) :=
  (B [zh,zq,zb,zo,zaM,zc,za] 104 (C (B [zen,zh,zq,zb,zo] 110 (C (B [zck,zen,zh,zq,zo] 133 (C (L [zdz,zck,zen,zq,zo] 156) (C (L [zdA,zck,zen,zo] 134) Z))) (C (B [zdN,zen,zq,zo] 113 Z) (C (L [zdA,zen,zb,zo] 111) Z)))) (C ha4970 (C (L [zdk,zh,zq,zb,zc,za] 114) (C ha4993 (C ha5013 (C (L [zeM,zh,zq,zo,zaM] 109) (C (B [zci,zh,zb,zo,zaM,zc,za] 121 (C (L [zbY,zci,zh,zb,zo,zc,za] 147) (C (L [zdk,zci,zh,zb,zc,za] 131) (C (B [zeM,zci,zh,zo,zaM] 126 (C (L [zbY,zeM,zci,zh,zo] 152) (C (L [zdk,zeM,zci,zh] 136) Z))) Z)))) (C (B [zeo,zh,zb,zo,zc,za] 106 (C (L [zdQ,zeo,zh,zb,za] 124) (C (L [zck,zeo,zh,zo,zc,za] 129) (C (B [zeM,zeo,zh,zo] 111 (C (L [zhk,zeo,zh,zo] 114) Z)) (C (L [zdN,zeo,zo,zc,za] 109) (C (B [zeN,zh,zb,zo,zc,za] 109 (C (L [zdQ,zeN,zh,zb,za] 127) (C (B [zck,zeN,zh,zo,zc,za] 132 (C (L [zdQ,zck,zeN,zh,za] 150) Z)) (C (L [zdN,zeN,zo,zc,za] 112) Z)))) Z)))))) Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5065 : Safe (S [zO,zk,zz,zd,zaM,zc,za] 118) :=
  (B [zO,zk,zz,zd,zaM,zc,za] 118 (C (L [zcR,zO,zk,zz,zd,zc] 121) (C (L [zep,zO,zk,zz,zd,za] 121) (C (B [zp,zO,zk,zz,zaM,zc,za] 123 (C (B [zcR,zp,zO,zk,zz,zc] 126 (C (B [zH,zcR,zp,zO,zz,zc] 129 (C (L [zbJ,zcR,zp,zO,zz,zc] 134) Z)) Z)) (C (B [zep,zp,zO,zk,zz,za] 126 (C (B [zH,zep,zp,zO,zz,za] 129 (C (L [zgv,zH,zp,zO,zz,za] 132) Z)) (C (L [zgv,zp,zO,zk,zz,za] 129) Z))) (C (B [zH,zp,zO,zz,zaM,zc,za] 126 Z) Z)))) (C (L [zH,zO,zz,zd,zaM,zc,za] 121) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5062 : Safe (S [zk,zz,zd,zo,zaM,zc,za] 109) :=
  (B [zk,zz,zd,zo,zaM,zc,za] 109 (C (L [zcR,zk,zz,zd,zo,zc] 112) (C (L [zep,zk,zz,zd,zo,za] 112) (C ha5065 (C (B [zp,zk,zz,zo,zaM,zc,za] 114 (C (B [zcR,zp,zk,zz,zo,zc] 117 (C (L [zH,zcR,zp,zz,zo,zc] 120) Z)) (C (L [zep,zp,zk,zz,zo,za] 117) (C (L [zH,zp,zz,zo,zaM,zc,za] 117) Z)))) (C (L [zH,zz,zd,zo,zaM,zc,za] 112) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5047 : Safe (S [zz,zd,zb,zo,zaM,zc,za] 104) :=
  (B [zz,zd,zb,zo,zaM,zc,za] 104 (C (B [zbG,zz,zd,zb,zo,zc,za] 112 (C (B [zO,zbG,zz,zd,zb,zc,za] 121 (C (L [zB,zO,zbG,zz,zd,zc,za] 130) (C (B [zp,zO,zbG,zz,zb,zc,za] 126 Z) (C (L [zfB,zO,zz,zd,zb,zc,za] 126) Z)))) (C (L [zB,zbG,zz,zd,zo,zc,za] 121) (C (B [zp,zbG,zz,zb,zo,zc,za] 117 (C (L [zbf,zp,zbG,zz,zb,zc,za] 130) (C (L [zB,zp,zbG,zz,zo,zc,za] 126) (C (L [zfB,zp,zz,zb,zo,zc,za] 122) Z)))) (C (L [zfB,zz,zd,zb,zo,zc,za] 117) Z))))) (C (L [zcR,zz,zd,zb,zo,zc] 107) (C (L [zep,zz,zd,zb,zo,za] 107) (C (L [zO,zz,zd,zb,zaM,zc,za] 113) (C ha5062 (C (L [zp,zz,zb,zo,zaM,zc,za] 109) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4949 : Safe (S [zq,zd,zb,zo,zaM,zc,za] 103) :=
  (B [zq,zd,zb,zo,zaM,zc,za] 103 (C (B [zbG,zq,zd,zb,zo,zc,za] 111 (C (L [zO,zbG,zq,zd,zb,zc,za] 120) (C (B [zk,zbG,zq,zd,zo,zc,za] 116 (C (L [zO,zk,zbG,zq,zd,zc,za] 125) (C (L [zp,zk,zbG,zq,zo,zc,za] 121) (C (L [zH,zbG,zq,zd,zo,zc,za] 119) Z)))) (C (L [zp,zbG,zq,zb,zo,zc,za] 116) Z)))) (C (L [zcR,zq,zd,zb,zo,zc] 106) (C (L [zO,zq,zd,zb,zaM,zc,za] 112) (C (B [zk,zq,zd,zo,zaM,zc,za] 108 (C (L [zcR,zk,zq,zd,zo,zc] 111) (C (L [zO,zk,zq,zd,zaM,zc,za] 117) (C (L [zp,zk,zq,zo,zaM,zc,za] 113) Z)))) (C ha4963 (C (L [zp,zq,zb,zo,zaM,zc,za] 108) (C ha5047 Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4948 : Safe (S [zd,zb,zo,zaM,ze,zc,za] 96) :=
  (B [zd,zb,zo,zaM,ze,zc,za] 96 (C ha4949 (C (L [zbG,zd,zb,zo,ze,zc,za] 104) (C (L [zk,zd,zo,zaM,ze,zc,za] 101) (C (B [zh,zb,zo,zaM,ze,zc,za] 97 (C (B [zbG,zh,zb,zo,ze,zc,za] 105 (C (L [zO,zbG,zh,zb,ze,zc,za] 114) (C (B [zk,zbG,zh,zo,ze,zc,za] 110 (C (L [zO,zk,zbG,zh,ze,zc,za] 119) (C (L [zH,zbG,zh,zo,ze,zc,za] 113) Z))) Z))) (C (L [zcR,zh,zb,zo,ze,zc] 100) (C (L [zO,zh,zb,zaM,ze,zc,za] 106) (C (B [zk,zh,zo,zaM,ze,zc,za] 102 (C (L [zcR,zk,zh,zo,ze,zc] 105) (C (L [zO,zk,zh,zaM,ze,zc,za] 111) Z))) Z))))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4947 : Safe (S [zb,zo,zaM,ze,zc,za] 77) :=
  (B [zb,zo,zaM,ze,zc,za] 77 (C ha4948 (C (B [zs,zb,zo,zaM,ze] 80 (C (B [zq,zs,zb,zo,zaM] 87 (C (B [zbG,zq,zs,zb,zo] 95 (C (L [zO,zbG,zq,zs,zb] 104) (C (L [zB,zbG,zq,zs,zo] 104) Z))) (C (L [zO,zq,zs,zb,zaM] 96) (C (L [zk,zq,zs,zo,zaM] 92) (C (B [zz,zs,zb,zo,zaM] 88 (C (L [zbf,zz,zs,zb,zaM] 101) (C (L [zB,zz,zs,zo,zaM] 97) Z))) Z))))) (C (L [zbG,zs,zb,zo,ze] 88) (C (L [zk,zs,zo,zaM,ze] 85) Z)))) (C (B [zq,zb,zo,zaM,zc,za] 84 (C (L [zbG,zq,zb,zo,zc,za] 92) (C (L [zk,zq,zo,zaM,zc,za] 89) (C (L [zz,zb,zo,zaM,zc,za] 85) Z)))) (C (L [zbG,zb,zo,ze,zc,za] 85) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5117 : Safe (S [zi,zo,zaM,zc,za] 65) :=
  (B [zi,zo,zaM,zc,za] 65 (C (L [zd,zi,zo,zaM,zc,za] 84) (C (B [zs,zi,zo,zaM] 68 (C (L [zd,zs,zi,zo,zaM] 87) (C (B [zl,zs,zo,zaM] 69 (C (B [zd,zl,zs,zo,zaM] 88 (C (L [zbG,zd,zl,zs,zo] 96) (C (L [zh,zl,zs,zo,zaM] 89) Z))) (C (L [zbG,zl,zs,zo] 77) Z))) Z))) (C (B [zl,zo,zaM,zc,za] 66 (C (B [zd,zl,zo,zaM,zc,za] 85 (C (L [zbG,zd,zl,zo,zc,za] 93) (C (L [zh,zl,zo,zaM,zc,za] 86) Z))) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4946 : Safe (S [zo,zaM,ze,zc,za] 60) :=
  (B [zo,zaM,ze,zc,za] 60 (C ha4947 (C (L [zd,zo,zaM,ze,zc,za] 79) (C (L [zs,zo,zaM,ze] 63) (C ha5117 (C (L [zq,zo,zaM,zc,za] 67) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4943 : Safe (S [zD,zaM,ze,zc,za] 59) :=
  (B [zD,zaM,ze,zc,za] 59 (C (L [zb,zD,zaM,ze,zc,za] 76) (C (L [zi,zD,zaM,zc,za] 64) (C ha4946 (C (L [zJ,zaM,ze,zc,za] 62) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4942 : Safe (S [zaM,ze,zv,zc,za] 58) :=
  (B [zaM,ze,zv,zc,za] 58 (C ha4943 (C (L [zg,zaM,zv,zc,za] 59) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5179 : Safe (S [zd,zl,zW,zb,zo,zax,za] 113) :=
  (B [zd,zl,zW,zb,zo,zax,za] 113 (C (B [zO,zd,zl,zW,zb,zax,za] 122 (C (L [zB,zO,zd,zl,zW,zax,za] 131) (C (B [zp,zO,zl,zW,zb,zax,za] 127 (C (L [zM,zp,zO,zl,zW,zb,zax,za] 158) (C (L [zgw,zp,zO,zl,zW,zb,za] 145) (C (L [zhl,zp,zO,zl,zW,zb] 136) (C (B [zaB,zp,zO,zW,zb,zax] 129 (C (L [zM,zaB,zp,zO,zW,zb,zax] 160) (C (L [zgw,zaB,zp,zO,zW,zb] 147) Z))) Z))))) Z))) (C (L [zB,zd,zl,zW,zo,zax,za] 122) (C (B [zp,zl,zW,zb,zo,zax,za] 118 (C (L [zbf,zp,zl,zW,zb,zax,za] 131) (C (L [zB,zp,zl,zW,zo,zax,za] 127) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5178 : Safe (S [zl,zW,zb,zo,zax,za] 94) :=
  (B [zl,zW,zb,zo,zax,za] 94 (C ha5179 (C (L [zbM,zl,zW,zb,zo,za] 102) (C (L [zk,zl,zW,zo,zax,za] 99) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5169 : Safe (S [zW,zi,zb,zo,zax,za] 93) :=
  (B [zW,zi,zb,zo,zax,za] 93 (C (B [zd,zW,zi,zb,zo,zax,za] 112 (C (L [zbM,zd,zW,zi,zb,zo,za] 120) (C (L [zk,zd,zW,zi,zo,zax,za] 117) (C (B [zh,zW,zi,zb,zo,zax,za] 113 (C (L [zbM,zh,zW,zi,zb,zo,za] 121) (C (L [zO,zh,zW,zi,zb,zax,za] 122) (C (L [zk,zh,zW,zi,zo,zax,za] 118) Z)))) Z)))) (C (L [zbM,zW,zi,zb,zo,za] 101) (C ha5178 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5196 : Safe (S [zd,zl,zN,zb,zo,zax,za] 112) :=
  (B [zd,zl,zN,zb,zo,zax,za] 112 (C (L [zbM,zd,zl,zN,zb,zo,za] 120) (C (L [zk,zd,zl,zN,zo,zax,za] 117) (C (L [zaT,zd,zl,zb,zo,zax,za] 117) (C (B [zh,zl,zN,zb,zo,zax,za] 113 (C (B [zbM,zh,zl,zN,zb,zo,za] 121 (C (L [zO,zbM,zh,zl,zN,zb,za] 130) (C (B [zk,zbM,zh,zl,zN,zo,za] 126 (C (L [zO,zk,zbM,zh,zl,zN,za] 135) (C (L [zaT,zk,zbM,zh,zl,zo,za] 131) Z))) (C (L [zaT,zbM,zh,zl,zb,zo,za] 126) Z)))) (C (L [zO,zh,zl,zN,zb,zax,za] 122) (C (L [zk,zh,zl,zN,zo,zax,za] 118) (C (L [zaT,zh,zl,zb,zo,zax,za] 118) Z))))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5195 : Safe (S [zl,zN,zb,zo,zax,za] 93) :=
  (B [zl,zN,zb,zo,zax,za] 93 (C ha5196 (C (L [zbM,zl,zN,zb,zo,za] 101) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5164 : Safe (S [zi,zN,zb,zo,zax,za] 92) :=
  (B [zi,zN,zb,zo,zax,za] 92 (C (B [zd,zi,zN,zb,zo,zax,za] 111 (C (L [zbM,zd,zi,zN,zb,zo,za] 119) (C (L [zk,zd,zi,zN,zo,zax,za] 116) (C (L [zh,zi,zN,zb,zo,zax,za] 112) Z)))) (C ha5169 (C ha5195 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5162 : Safe (S [zN,zb,zo,zax,ze,za] 87) :=
  (B [zN,zb,zo,zax,ze,za] 87 (C (L [zd,zN,zb,zo,zax,ze,za] 106) (C ha5164 (C (L [zq,zN,zb,zo,zax,za] 94) (C (B [zW,zb,zo,zax,ze,za] 88 (C (L [zd,zW,zb,zo,zax,ze,za] 107) (C (L [zq,zW,zb,zo,zax,za] 95) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5160 : Safe (S [zb,zo,zax,ze,za,31] 74) :=
  (B [zb,zo,zax,ze,za,31] 74 (C (L [zd,zb,zo,zax,ze,za,31] 93) (C ha5162 (C (B [zi,zb,zo,zax,za,31] 79 (C (L [zd,zi,zb,zo,zax,za,31] 98) (C (B [zl,zb,zo,zax,za,31] 80 (C (B [zd,zl,zb,zo,zax,za,31] 99 (C (L [zh,zl,zb,zo,zax,za,31] 100) Z)) Z)) Z))) (C (L [zq,zb,zo,zax,za,31] 81) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5222 : Safe (S [zI,zo,zax,ze,za] 68) :=
  (B [zI,zo,zax,ze,za] 68 (C (B [zd,zI,zo,zax,ze,za] 87 (C (B [zq,zd,zI,zo,zax,za] 94 (C (L [zbM,zq,zd,zI,zo,za] 102) (C (B [zh,zq,zI,zo,zax,za] 95 (C (L [zbM,zh,zq,zI,zo,za] 103) (C (L [zz,zh,zI,zo,zax,za] 96) Z))) (C (L [zz,zd,zI,zo,zax,za] 95) Z)))) (C (L [zbM,zd,zI,zo,ze,za] 95) (C (L [zh,zI,zo,zax,ze,za] 88) Z)))) (C (B [zi,zI,zo,zax,za] 73 (C (L [zbM,zi,zI,zo,za] 81) Z)) (C (L [zq,zI,zo,zax,za] 75) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5159 : Safe (S [zo,zax,ze,za,31] 57) :=
  (B [zo,zax,ze,za,31] 57 (C ha5160 (C (L [zd,zo,zax,ze,za,31] 76) (C ha5222 (C (B [zN,zo,zax,ze,za] 70 (C (L [zd,zN,zo,zax,ze,za] 89) (C (L [zi,zN,zo,zax,za] 75) (C (L [zW,zo,zax,ze,za] 71) Z)))) (C (L [zi,zo,zax,za,31] 62) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5148 : Safe (S [zax,zD,ze,za,31] 56) :=
  (B [zax,zD,ze,za,31] 56 (C (L [zb,zax,zD,ze,za,31] 73) (C (L [zI,zax,zD,ze,za] 67) (C (B [zg,zax,zD,za,31] 57 (C (B [zaL,zg,zax,za,31] 64 (C (B [zbM,zaL,zg,za,31] 72 (C (L [zU,zbM,zaL,za,31] 83) (C (L [zeO,zbM,zaL,za] 77) Z))) (C (L [zeO,zaL,zax,za] 69) Z))) (C (B [zbM,zg,zD,za,31] 65 (C (L [zeO,zbM,zD,za] 70) Z)) Z))) (C ha5159 (C (L [zJ,zax,ze,za,31] 59) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5255 : Safe (S [zI,zaA,zg,zD,zc] 70) :=
  (B [zI,zaA,zg,zD,zc] 70 (C (B [zb,zI,zaA,zg,zD,zc] 87 (C (L [zd,zb,zI,zaA,zg,zD,zc] 106) (C (L [zY,zb,zI,zaA,zg,zc] 92) (C (L [zbb,zb,zI,zg,zD,zc] 89) Z)))) (C (B [zJ,zI,zaA,zg,zc] 73 (C (B [zb,zJ,zI,zaA,zg,zc] 90 (C (L [zd,zb,zJ,zI,zaA,zg,zc] 109) (C (B [zbb,zb,zJ,zI,zg,zc] 92 (C (L [zd,zbb,zb,zJ,zI,zg,zc] 111) (C (L [zcL,zb,zJ,zI,zg,zc] 95) Z))) Z))) (C (L [zd,zJ,zI,zaA,zg,zc] 92) (C (L [zbb,zJ,zI,zg,zc] 75) Z)))) (C (L [zY,zI,zaA,zg,zc] 75) (C (L [zbb,zI,zg,zD,zc] 72) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5253 : Safe (S [zaA,zg,zD,zc,31] 59) :=
  (B [zaA,zg,zD,zc,31] 59 (C (L [zb,zaA,zg,zD,zc,31] 76) (C ha5255 (C (L [zN,zaA,zg,zD,zc] 72) (C (B [zJ,zaA,zg,zc,31] 62 (C (L [zb,zJ,zaA,zg,zc,31] 79) (C (L [zN,zJ,zaA,zg,zc] 75) (C (L [zbb,zJ,zg,zc,31] 64) Z)))) (C (L [zbb,zg,zD,zc,31] 61) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5303 : Safe (S [zY,zbb,zb,zaj,zg] 85) :=
  (B [zY,zbb,zb,zaj,zg] 85 (C (B [zd,zY,zbb,zb,zaj,zg] 104 (C (L [zU,zd,zY,zbb,zb,zaj] 115) (C (B [zk,zd,zY,zbb,zaj,zg] 109 (C (L [zU,zk,zd,zY,zbb,zaj] 120) (C (L [zdB,zk,zd,zY,zaj,zg] 116) (C (B [zp,zk,zY,zbb,zaj,zg] 114 (C (L [zU,zp,zk,zY,zbb,zaj] 125) (C (B [zdB,zp,zk,zY,zaj,zg] 121 Z) (C (L [zH,zp,zY,zbb,zaj,zg] 117) Z)))) (C (L [zH,zd,zY,zbb,zaj,zg] 112) Z))))) (C (L [zdB,zd,zY,zb,zaj,zg] 111) (C (L [zp,zY,zbb,zb,zaj,zg] 109) Z))))) (C (L [zk,zY,zbb,zaj,zg] 90) (C (L [zcL,zY,zb,zaj,zg] 88) (C (B [zaG,zbb,zb,zaj,zg] 86 (C (L [zk,zaG,zbb,zaj,zg] 91) (C (B [zcL,zaG,zb,zaj,zg] 89 (C (L [zU,zcL,zaG,zb,zaj] 100) (C (L [zB,zcL,zaG,zaj,zg] 98) Z))) (C (L [zbi,zbb,zb,zaj,zg] 89) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5325 : Safe (S [zaC,zbb,zb,zg,zD] 83) :=
  (B [zaC,zbb,zb,zg,zD] 83 (C (B [zaL,zaC,zbb,zb,zg] 90 (C (L [zk,zaL,zaC,zbb,zg] 95) (C (L [zdB,zaL,zaC,zb,zg] 97) (C (B [zch,zaL,zbb,zb,zg] 93 (C (L [zU,zch,zaL,zbb,zb] 104) (C (L [zB,zch,zaL,zbb,zg] 102) (C (L [zdB,zch,zaL,zb,zg] 100) Z)))) Z)))) (C (L [zk,zaC,zbb,zg,zD] 88) (C (B [zcL,zaC,zb,zg,zD] 86 (C (L [zU,zcL,zaC,zb,zD] 97) (C (L [zk,zcL,zaC,zg,zD] 91) Z))) (C (L [zch,zbb,zb,zg,zD] 86) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5297 : Safe (S [zbb,zb,zaj,zg,zD] 80) :=
  (B [zbb,zb,zaj,zg,zD] 80 (C (B [zd,zbb,zb,zaj,zg,zD] 99 (C (L [zaL,zd,zbb,zb,zaj,zg] 106) (C (L [zk,zd,zbb,zaj,zg,zD] 104) (C (L [zcL,zd,zb,zaj,zg,zD] 102) (C (L [zh,zbb,zb,zaj,zg,zD] 100) Z))))) (C ha5303 (C (L [zaL,zbb,zb,zaj,zg] 87) (C ha5325 (C (L [zcL,zb,zaj,zg,zD] 83) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5283 : Safe (S [zb,zaA,zaj,zg,zD] 78) :=
  (B [zb,zaA,zaj,zg,zD] 78 (C (L [zd,zb,zaA,zaj,zg,zD] 97) (C (L [zY,zb,zaA,zaj,zg] 83) (C (B [zaC,zb,zaA,zg,zD] 81 (C (L [zd,zaC,zb,zaA,zg,zD] 100) (C (B [zY,zaC,zb,zaA,zg] 86 (C (B [zd,zY,zaC,zb,zaA,zg] 105 (C (L [zk,zd,zY,zaC,zaA,zg] 110) (C (L [zch,zd,zY,zb,zaA,zg] 108) (C (L [zaG,zd,zaC,zb,zaA,zg] 106) (C (L [zh,zY,zaC,zb,zaA,zg] 106) Z))))) (C (L [zch,zY,zb,zaA,zg] 89) (C (L [zaG,zaC,zb,zaA,zg] 87) Z)))) (C (L [zaL,zaC,zb,zaA,zg] 88) Z)))) (C ha5297 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5282 : Safe (S [zaA,zaj,zg,zD] 61) :=
  (B [zaA,zaj,zg,zD] 61 (C ha5283 (C (L [zd,zaA,zaj,zg,zD] 80) (C (B [zJ,zaA,zaj,zg] 64 (C (B [zb,zJ,zaA,zaj,zg] 81 (C (L [zk,zJ,zaA,zaj,zg] 86) Z)) (C (L [zd,zJ,zaA,zaj,zg] 83) (C (L [zaC,zJ,zaA,zg] 67) (C (B [zbb,zJ,zaj,zg] 66 (C (B [zd,zbb,zJ,zaj,zg] 85 (C (L [zU,zd,zbb,zJ,zaj] 96) (C (L [zdB,zd,zJ,zaj,zg] 92) (C (L [zp,zbb,zJ,zaj,zg] 90) Z)))) (C (L [zcL,zJ,zaj,zg] 69) Z))) Z))))) (C (L [zY,zaA,zaj,zg] 66) (C (L [zaC,zaA,zg,zD] 64) (C (B [zbb,zaj,zg,zD] 63 (C (L [zd,zbb,zaj,zg,zD] 82) (C (L [zY,zbb,zaj,zg] 68) (C (B [zaC,zbb,zg,zD] 66 (C (L [zd,zaC,zbb,zg,zD] 85) (C (B [zY,zaC,zbb,zg] 71 (C (L [zd,zY,zaC,zbb,zg] 90) (C (L [zcL,zY,zaC,zg] 74) (C (L [zaG,zaC,zbb,zg] 72) Z)))) (C (L [zcL,zaC,zg,zD] 69) Z)))) Z)))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5276 : Safe (S [zaj,zg,zD,za,3] 55) :=
  (B [zaj,zg,zD,za,3] 55 (C (B [zb,zaj,zg,zD,za,3] 72 (C (L [zY,zb,zaj,zg,za,3] 77) (C (L [zff,zb,zaj,zg,za] 74) (C (L [zaN,zb,zaj,zD,za] 75) (C (L [zaC,zb,zg,zD,za,3] 75) Z))))) (C ha5282 (C (B [zJ,zaj,zg,za,3] 58 (C (B [zb,zJ,zaj,zg,za,3] 75 (C (L [zd,zb,zJ,zaj,zg,za,3] 94) (C (L [zaN,zb,zJ,zaj,za] 78) (C (L [zaC,zb,zJ,zg,za,3] 78) Z)))) (C (L [zaC,zJ,zg,za,3] 61) Z))) (C (L [zff,zaj,zg,za] 57) (C (L [zaC,zg,zD,za,3] 58) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5378 : Safe (S [zb,zo,zg,zc,za,3,31] 71) :=
  (B [zb,zo,zg,zc,za,3,31] 71 (C (L [zd,zb,zo,zg,zc,za,3,31] 90) (C (B [zN,zb,zo,zg,zc,za,3] 84 (C (L [zd,zN,zb,zo,zg,zc,za,3] 103) (C (L [zat,zN,zb,zo,zg,zc,za] 102) (C (L [zs,zN,zb,zo,zg,3] 87) (C (L [zcI,zN,zb,zo,zg] 86) (C (L [zaN,zN,zb,zo,zc,za] 87) (C (L [zW,zb,zo,zg,zc,za,3] 85) Z))))))) (C (L [zfg,zb,zo,zg,za] 74) (C (L [zs,zb,zo,zg,3,31] 74) (C (L [zcI,zb,zo,zg,31] 73) (C (L [zaN,zb,zo,zc,za,31] 74) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5392 : Safe (S [zb,zI,zo,zg,zc,za,3] 82) :=
  (B [zb,zI,zo,zg,zc,za,3] 82 (C (B [zd,zb,zI,zo,zg,zc,za,3] 101 (C (L [zat,zd,zb,zI,zo,zg,zc,za] 119) (C (L [zbs,zd,zb,zI,zo,zg,za] 111) (C (L [zcI,zd,zb,zI,zo,zg] 103) (C (L [zcv,zd,zb,zI,zo,zg] 104) (C (L [zh,zb,zI,zo,zg,zc,za,3] 102) Z)))))) (C (L [zat,zb,zI,zo,zg,zc,za] 100) (C (L [zbs,zb,zI,zo,zg,za] 92) (C (B [zs,zb,zI,zo,zg,3] 85 (C (B [zd,zs,zb,zI,zo,zg,3] 104 (C (L [zat,zd,zs,zb,zI,zo,zg] 122) (C (L [zh,zs,zb,zI,zo,zg,3] 105) Z))) (C (L [zat,zs,zb,zI,zo,zg] 103) Z))) (C (L [zcI,zb,zI,zo,zg] 84) (C (L [zcv,zb,zI,zo,zg] 85) (C (B [zaN,zb,zI,zo,zc,za] 85 (C (L [zd,zaN,zb,zI,zo,zc,za] 104) (C (L [zs,zaN,zb,zI,zo] 88) Z))) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5391 : Safe (S [zI,zo,zg,zc,za,3] 65) :=
  (B [zI,zo,zg,zc,za,3] 65 (C ha5392 (C (L [zd,zI,zo,zg,zc,za,3] 84) (C (L [zat,zI,zo,zg,zc,za] 83) (C (B [zcc,zI,zo,zg,za] 72 (C (B [zb,zcc,zI,zo,zg,za] 89 (C (B [zfC,zb,zI,zo,zg,za] 93 (C (L [zO,zfC,zb,zI,zg,za] 102) (C (L [zk,zfC,zI,zo,zg,za] 98) (C (B [zfD,zb,zI,zo,zg,za] 94 (C (L [zO,zfD,zb,zI,zg,za] 103) (C (L [zk,zfD,zI,zo,zg,za] 99) Z))) Z)))) (C (L [zk,zcc,zI,zo,zg,za] 94) Z))) (C (L [zd,zcc,zI,zo,zg,za] 91) (C (L [zfE,zI,zo,zg,za] 74) Z)))) (C (L [zs,zI,zo,zg,3] 68) (C (L [zcI,zI,zo,zg] 67) (C (L [zaN,zI,zo,zc,za] 68) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5440 : Safe (S [zh,zN,zaA,zo,zg,zc] 93) :=
  (B [zh,zN,zaA,zo,zg,zc] 93 (C (L [zU,zh,zN,zaA,zo,zc] 104) (C (L [zO,zh,zN,zaA,zg,zc] 102) (C (B [zaT,zh,zaA,zo,zg,zc] 98 (C (L [zU,zaT,zh,zaA,zo,zc] 109) (C (B [zO,zaT,zh,zaA,zg,zc] 107 (C (L [zU,zO,zaT,zh,zaA,zc] 118) (C (B [zbR,zO,zh,zaA,zg,zc] 108 (C (B [zU,zbR,zO,zh,zaA,zc] 119 Z) Z)) (C (L [zcs,zO,zh,zaA,zg,zc] 110) Z)))) (C (B [zbR,zh,zaA,zo,zg,zc] 99 (C (L [zU,zbR,zh,zaA,zo,zc] 110) Z)) (C (L [zcs,zh,zaA,zo,zg,zc] 101) Z))))) (C (L [zbZ,zh,zaA,zo,zg,zc] 100) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5438 : Safe (S [zd,zN,zaA,zo,zg,zc] 92) :=
  (B [zd,zN,zaA,zo,zg,zc] 92 (C (L [zaT,zd,zaA,zo,zg,zc] 97) (C ha5440 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5437 : Safe (S [zN,zaA,zo,zg,zc] 73) :=
  (B [zN,zaA,zo,zg,zc] 73 (C ha5438 (C (B [zW,zaA,zo,zg,zc] 74 Z) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5434 : Safe (S [zaA,zo,zg,zc,31] 60) :=
  (B [zaA,zo,zg,zc,31] 60 (C (B [zd,zaA,zo,zg,zc,31] 79 (C (L [zh,zaA,zo,zg,zc,31] 80) Z)) (C ha5437 (C (B [zbb,zo,zg,zc,31] 62 (C (L [zU,zbb,zo,zc,31] 73) (C (L [zeO,zbb,zo,zc] 67) (C (B [zO,zbb,zg,zc,31] 71 (C (L [zU,zO,zbb,zc,31] 82) (C (L [zeO,zO,zbb,zc] 76) (C (L [zdB,zO,zg,zc,31] 78) Z)))) (C (L [zdB,zo,zg,zc,31] 69) Z))))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5483 : Safe (S [zO,zd,zaC,zg,za,3] 87) :=
  (B [zO,zd,zaC,zg,za,3] 87 (C (B [zU,zO,zd,zaC,za,3] 98 (C (L [zeP,zU,zO,zd,za] 105) Z)) (C (L [zdi,zO,zd,zaC] 90) (C (L [zeP,zO,zd,zg,za] 94) (C (B [zp,zO,zaC,zg,za,3] 92 (C (B [zU,zp,zO,zaC,za,3] 103 (C (L [zeP,zU,zp,zO,za] 110) (C (L [zhn,zU,zp,zaC,za] 106) (C (L [zek,zU,zO,zaC,za] 104) Z)))) (C (L [zdi,zp,zO,zaC] 95) (C (L [zeP,zp,zO,zg,za] 99) (C (L [zek,zO,zaC,zg,za] 93) Z))))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5477 : Safe (S [zd,zaC,zo,zg,za,3] 78) :=
  (B [zd,zaC,zo,zg,za,3] 78 (C (B [zbo,zd,zaC,zo,zg] 92 (C (L [zU,zbo,zd,zaC,zo] 103) (C (B [zO,zbo,zd,zaC,zg] 101 Z) (C (L [zp,zbo,zaC,zo,zg] 97) Z)))) (C (L [zU,zd,zaC,zo,za,3] 89) (C ha5483 (C (B [zdR,zd,zaC,zg,za] 84 (C (B [zM,zdR,zd,zaC,zg,za] 115 (C (L [zgx,zM,zdR,zd,zg,za] 130) Z)) (C (L [zgx,zdR,zd,zg,za] 99) Z))) (C (L [zfF,zd,zaC,zg] 80) (C (B [zp,zaC,zo,zg,za,3] 83 (C (B [zU,zp,zaC,zo,za,3] 94 (C (L [zfF,zU,zp,zaC] 96) (C (L [zeP,zU,zp,zo,za] 101) (C (L [zek,zU,zaC,zo,za] 95) Z)))) (C (L [zdi,zp,zaC,zo] 86) (C (L [zfF,zp,zaC,zg] 85) (C (L [zek,zaC,zo,zg,za] 84) Z))))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5476 : Safe (S [zaC,zo,zg,za,3] 59) :=
  (B [zaC,zo,zg,za,3] 59 (C ha5477 (C (B [zat,zaC,zo,zg,za] 77 (C (L [zO,zat,zaC,zg,za] 86) (C (B [zch,zat,zo,zg,za] 80 (C (L [zU,zch,zat,zo,za] 91) (C (L [zO,zch,zat,zg,za] 89) Z))) Z))) (C (L [zdR,zaC,zg,za] 65) (C (B [zch,zo,zg,za,3] 62 (C (L [zdR,zch,zg,za] 68) Z)) (C (L [zho,zo,zg,za] 60) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5463 : Safe (S [zaj,zo,zg,za,3] 56) :=
  (B [zaj,zo,zg,za,3] 56 (C (B [zd,zaj,zo,zg,za,3] 75 (C (B [zat,zd,zaj,zo,zg,za] 93 (C (L [zh,zat,zaj,zo,zg,za] 94) Z)) (C (B [zh,zaj,zo,zg,za,3] 76 (C (L [zdR,zh,zaj,zg,za] 82) Z)) (C (L [zbN,zaj,zo,zg,za] 76) Z)))) (C (L [zat,zaj,zo,zg,za] 74) (C (B [zaN,zaj,zo,za] 59 (C (B [zd,zaN,zaj,zo,za] 78 (C (B [zh,zaN,zaj,zo,za] 79 (C (L [zO,zh,zaN,zaj,za] 88) (C (L [zhm,zh,zaN,zo] 81) Z))) Z)) Z)) (C ha5476 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5543 : Safe (S [zp,zO,zk,zW,zba,zg,za] 129) :=
  (B [zp,zO,zk,zW,zba,zg,za] 129 (C (B [zU,zp,zO,zk,zW,zba,za] 140 (C (B [zcm,zU,zp,zO,zk,zW,za] 150 (C (L [zM,zcm,zU,zp,zO,zk,zW,za] 181) Z)) (C (L [zct,zU,zp,zO,zk,zW] 143) Z))) (C (B [zcm,zp,zO,zk,zW,zg,za] 139 Z) (C (L [zct,zp,zO,zk,zW,zg] 132) (C (B [zH,zp,zO,zW,zba,zg,za] 132 (C (B [zcm,zH,zp,zO,zW,zg,za] 142 (C (L [zM,zcm,zH,zp,zO,zW,zg,za] 173) (C (B [zbJ,zcm,zp,zO,zW,zg,za] 147 (C (L [zM,zbJ,zcm,zp,zO,zW,zg,za] 178) Z)) Z))) (C (L [zct,zH,zp,zO,zW,zg] 135) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5534 : Safe (S [zO,zk,zd,zW,zba,zg,za] 124) :=
  (B [zO,zk,zd,zW,zba,zg,za] 124 (C (B [zU,zO,zk,zd,zW,zba,za] 135 (C (L [zcm,zU,zO,zk,zd,zW,za] 145) (C (L [zct,zU,zO,zk,zd,zW] 138) (C (B [zH,zU,zO,zd,zW,zba,za] 138 (C (L [zcm,zH,zU,zO,zd,zW,za] 148) (C (L [zct,zH,zU,zO,zd,zW] 141) Z))) Z)))) (C (L [zcm,zO,zk,zd,zW,zg,za] 134) (C (L [zct,zO,zk,zd,zW,zg] 127) (C ha5543 (C (B [zH,zO,zd,zW,zba,zg,za] 127 (C (L [zcm,zH,zO,zd,zW,zg,za] 137) (C (L [zct,zH,zO,zd,zW,zg] 130) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5561 : Safe (S [zp,zk,zW,zba,zo,zg,za] 120) :=
  (B [zp,zk,zW,zba,zo,zg,za] 120 (C (B [zU,zp,zk,zW,zba,zo,za] 131 (C (L [zcm,zU,zp,zk,zW,zo,za] 141) (C (L [zct,zU,zp,zk,zW,zo] 134) (C (B [zH,zU,zp,zW,zba,zo,za] 134 (C (L [zbf,zH,zU,zp,zW,zba,za] 147) (C (L [zcm,zH,zU,zp,zW,zo,za] 144) (C (L [zct,zH,zU,zp,zW,zo] 137) Z)))) Z)))) (C (L [zcm,zp,zk,zW,zo,zg,za] 130) (C (L [zct,zp,zk,zW,zo,zg] 123) (C (B [zH,zp,zW,zba,zo,zg,za] 123 (C (L [zcm,zH,zp,zW,zo,zg,za] 133) (C (L [zct,zH,zp,zW,zo,zg] 126) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5532 : Safe (S [zk,zd,zW,zba,zo,zg,za] 115) :=
  (B [zk,zd,zW,zba,zo,zg,za] 115 (C (L [zU,zk,zd,zW,zba,zo,za] 126) (C ha5534 (C (L [zcm,zk,zd,zW,zo,zg,za] 125) (C (L [zct,zk,zd,zW,zo,zg] 118) (C ha5561 (C (L [zH,zd,zW,zba,zo,zg,za] 118) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5529 : Safe (S [zd,zW,zb,zba,zo,zg,za] 110) :=
  (B [zd,zW,zb,zba,zo,zg,za] 110 (C (L [zU,zd,zW,zb,zba,zo,za] 121) (C (L [zO,zd,zW,zb,zba,zg,za] 119) (C ha5532 (C (L [zp,zW,zb,zba,zo,zg,za] 115) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5528 : Safe (S [zW,zb,zba,zo,zg,za] 91) :=
  (B [zW,zb,zba,zo,zg,za] 91 (C ha5529 (C (L [zk,zW,zba,zo,zg,za] 96) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5522 : Safe (S [zN,zb,zba,zo,zg,za] 90) :=
  (B [zN,zb,zba,zo,zg,za] 90 (C (B [zd,zN,zb,zba,zo,zg,za] 109 (C (L [zk,zd,zN,zba,zo,zg,za] 114) (C (B [zh,zN,zb,zba,zo,zg,za] 110 (C (L [zk,zh,zN,zba,zo,zg,za] 115) (C (L [zaT,zh,zb,zba,zo,zg,za] 115) Z))) Z))) (C ha5528 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5519 : Safe (S [zb,zba,zo,zg,za,31] 77) :=
  (B [zb,zba,zo,zg,za,31] 77 (C (B [zd,zb,zba,zo,zg,za,31] 96 (C (L [zh,zb,zba,zo,zg,za,31] 97) Z)) (C ha5522 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5518 : Safe (S [zba,zo,zg,za,31] 60) :=
  (B [zba,zo,zg,za,31] 60 (C ha5519 (C (L [zd,zba,zo,zg,za,31] 79) (C (B [zI,zba,zo,zg,za] 71 (C (B [zU,zI,zba,zo,za] 82 (C (L [zcm,zU,zI,zo,za] 92) (C (L [zct,zU,zI,zo] 85) Z))) (C (B [zO,zI,zba,zg,za] 80 (C (B [zU,zO,zI,zba,za] 91 (C (B [zct,zU,zO,zI] 94 (C (L [zM,zct,zU,zO,zI] 125) Z)) Z)) (C (B [zcm,zO,zI,zg,za] 90 Z) (C (L [zct,zO,zI,zg] 83) Z)))) (C (L [zcm,zI,zo,zg,za] 81) (C (L [zct,zI,zo,zg] 74) Z))))) (C (L [zN,zba,zo,zg,za] 73) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5377 : Safe (S [zo,zg,zc,za,3,31] 54) :=
  (B [zo,zg,zc,za,3,31] 54 (C ha5378 (C ha5391 (C (L [zN,zo,zg,zc,za,3] 67) (C (B [zdl,zo,zg,zc,za] 64 (C (B [zb,zdl,zo,zg,zc,za] 81 (C (L [zd,zb,zdl,zo,zg,zc,za] 100) (C (L [zs,zb,zdl,zo,zg] 84) Z))) (C (L [zd,zdl,zo,zg,zc,za] 83) (C (L [zs,zdl,zo,zg] 67) Z)))) (C ha5434 (C ha5463 (C ha5518 (C (B [zcc,zo,zg,za,31] 61 (C (B [zb,zcc,zo,zg,za,31] 78 (C (L [zd,zb,zcc,zo,zg,za,31] 97) (C (L [zN,zb,zcc,zo,zg,za] 91) (C (L [zfE,zb,zo,zg,za,31] 80) Z)))) (C (L [zd,zcc,zo,zg,za,31] 80) (C (L [zN,zcc,zo,zg,za] 74) (C (L [zfE,zo,zg,za,31] 63) Z))))) (C (L [zfg,zo,zg,za] 57) (C (L [zs,zo,zg,3,31] 57) (C (L [zaN,zo,zc,za,31] 57) Z))))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5243 : Safe (S [zg,zD,zc,za,3,31] 53) :=
  (B [zg,zD,zc,za,3,31] 53 (C (L [zb,zg,zD,zc,za,3,31] 70) (C (B [zI,zg,zD,zc,za,3] 64 (C (L [zb,zI,zg,zD,zc,za,3] 81) (C (L [zcc,zI,zg,zD,za] 71) (C (B [zJ,zI,zg,zc,za,3] 67 (C (L [zb,zJ,zI,zg,zc,za,3] 84) (C (L [zcc,zJ,zI,zg,za] 74) Z))) (C (L [zff,zI,zg,zc,za] 66) Z))))) (C (L [zdl,zg,zD,zc,za] 63) (C ha5253 (C ha5276 (C (B [zba,zg,zD,za,31] 59 (C (L [zb,zba,zg,zD,za,31] 76) (C (L [zI,zba,zg,zD,za] 70) (C (L [zJ,zba,zg,za,31] 62) Z)))) (C (L [zcc,zg,zD,za,31] 60) (C (L [zfg,zg,zD,za] 56) (C ha5377 (C (B [zJ,zg,zc,za,3,31] 56 (C (L [zb,zJ,zg,zc,za,3,31] 73) (C (L [zcc,zJ,zg,za,31] 63) (C (L [zfg,zJ,zg,za] 59) Z)))) (C (L [zff,zg,zc,za,31] 55) Z))))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5607 : Safe (S [zo,ze,zc,za,3,31] 53) :=
  (B [zo,ze,zc,za,3,31] 53 (C (L [zb,zo,ze,zc,za,3,31] 70) (C (B [zI,zo,ze,zc,za,3] 64 (C (L [zb,zI,zo,ze,zc,za,3] 81) (C (L [zcc,zI,zo,ze,za] 71) (C (L [zfv,zI,zo,zc,za] 67) Z)))) (C (L [zdl,zo,ze,zc,za] 63) (C (B [zaA,zo,ze,zc,31] 59 (C (L [zb,zaA,zo,ze,zc,31] 76) (C (L [zI,zaA,zo,ze,zc] 70) (C (L [zbb,zo,ze,zc,31] 61) Z)))) (C (B [zaj,zo,ze,za,3] 55 (C (L [zb,zaj,zo,ze,za,3] 72) (C (L [zaA,zaj,zo,ze] 61) (C (L [zfv,zaj,zo,za] 58) Z)))) (C (L [zba,zo,ze,za,31] 59) (C (L [zcc,zo,ze,za,31] 60) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5141 : Safe (S [zD,ze,zc,za,3,31] 52) :=
  (B [zD,ze,zc,za,3,31] 52 (C (L [zI,zD,ze,zc,za,3] 63) (C (L [zdl,zD,ze,zc,za] 62) (C (L [zaA,zD,ze,zc,31] 58) (C (B [zaj,zD,ze,za,3] 54 (C (L [zaA,zaj,zD,ze] 60) (C (L [zJ,zaj,ze,za,3] 57) Z))) (C ha5148 (C (L [zba,zD,ze,za,31] 58) (C (L [zcc,zD,ze,za,31] 59) (C ha5243 (C ha5607 (C (L [zJ,ze,zc,za,3,31] 55) Z)))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4940 : Safe (S [ze,zv,zc,za,3,31] 51) :=
  (B [ze,zv,zc,za,3,31] 51 (C (L [zI,ze,zv,zc,za,3] 62) (C ha4942 (C (L [zaA,ze,zv,zc,31] 57) (C (L [zaj,ze,zv,za,3] 53) (C (B [zax,ze,zv,za,31] 55 (C (L [zI,zax,ze,zv,za] 66) (C (B [zg,zax,zv,za,31] 56 (C (L [zb,zg,zax,zv,za,31] 73) (C (L [zI,zg,zax,zv,za] 67) Z))) Z))) (C (L [zba,ze,zv,za,31] 57) (C ha5141 (C (B [zg,zv,zc,za,3,31] 52 (C (L [zI,zg,zv,zc,za,3] 63) (C (L [zdl,zg,zv,zc,za] 62) (C (L [zaA,zg,zv,zc,31] 58) (C (L [zaj,zg,zv,za,3] 54) (C (L [zba,zg,zv,za,31] 58) Z)))))) Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5638 : Safe (S [zaj,ze,zai,zv,za] 64) :=
  (B [zaj,ze,zai,zv,za] 64 (C (B [zb,zaj,ze,zai,zv,za] 81 (C (L [zd,zb,zaj,ze,zai,zv,za] 100) (C (L [zK,zb,zaj,ze,zai,za] 88) (C (B [zi,zb,zaj,zai,zv,za] 86 (C (L [zd,zi,zb,zaj,zai,zv,za] 105) (C (L [zK,zi,zb,zaj,zai,za] 93) (C (B [zaC,zi,zb,zai,zv,za] 89 (C (L [zd,zaC,zi,zb,zai,zv,za] 108) (C (L [zK,zaC,zi,zb,zai,za] 96) (C (L [zl,zaC,zb,zai,zv,za] 90) Z)))) (C (L [zl,zb,zaj,zai,zv,za] 87) Z))))) (C (L [zaC,zb,ze,zai,zv,za] 84) Z))))) (C (L [zd,zaj,ze,zai,zv,za] 83) (C (L [zi,zaj,zai,zv,za] 69) (C (L [zaC,ze,zai,zv,za] 67) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5679 : Safe (S [zz,zh,zm,zK,zb,zc,za,31] 121) :=
  (B [zz,zh,zm,zK,zb,zc,za,31] 121 (C (L [zdS,zz,zh,zm,zK,zb,zc,za] 144) (C (L [zgy,zz,zh,zm,zK,zb] 128) (C (B [zB,zz,zh,zm,zK,zc,za,31] 130 (C (L [zdS,zB,zz,zh,zm,zK,zc,za] 153) (C (L [zgy,zB,zz,zh,zm,zK] 137) (C (L [zgz,zB,zh,zm,zK,zc,za] 133) (C (L [zad,zz,zh,zm,zK,zc,za,31] 133) Z))))) (C (B [zcn,zz,zh,zK,zb,zc,za] 122 (C (B [zB,zcn,zz,zh,zK,zc,za] 131 (C (L [zeQ,zB,zcn,zz,zK,za] 133) (C (B [zdT,zB,zz,zh,zK,zc,za] 134 (C (L [zeQ,zdT,zB,zz,zK,za] 136) (C (B [zad,zdT,zz,zh,zK,zc,za] 137 (C (L [zeQ,zad,zdT,zz,zK,za] 139) (C (L [zgA,zad,zz,zh,zK,zc,za] 138) Z))) (C (L [zgA,zB,zz,zh,zK,zc,za] 135) Z)))) (C (L [zad,zcn,zz,zh,zK,zc,za] 134) Z)))) (C (L [zdT,zz,zh,zK,zb,zc,za] 125) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5673 : Safe (S [zh,zq,zm,zK,zb,zc,za,31] 120) :=
  (B [zh,zq,zm,zK,zb,zc,za,31] 120 (C (B [zk,zh,zq,zm,zK,zc,za,31] 125 (C (L [zcn,zk,zh,zq,zK,zc,za] 126) (C (L [zcT,zk,zh,zm,zK,zc,za] 126) (C (L [zH,zh,zq,zm,zK,zc,za,31] 128) Z)))) (C (L [zbl,zh,zq,zm,zK,zc,za] 121) (C ha5679 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5670 : Safe (S [zq,zm,zK,zd,zb,zc,za,31] 119) :=
  (B [zq,zm,zK,zd,zb,zc,za,31] 119 (C (L [zk,zq,zm,zK,zd,zc,za,31] 124) (C (L [zbl,zq,zm,zK,zd,zc,za] 120) (C ha5673 (C (B [zz,zm,zK,zd,zb,zc,za,31] 120 (C (B [zk,zz,zm,zK,zd,zc,za,31] 125 (C (L [zp,zk,zz,zm,zK,zc,za,31] 130) Z)) (C (L [zbl,zz,zm,zK,zd,zc,za] 121) (C (L [zp,zz,zm,zK,zb,zc,za,31] 125) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5669 : Safe (S [zm,zK,zd,zb,ze,zc,za,31] 112) :=
  (B [zm,zK,zd,zb,ze,zc,za,31] 112 (C ha5670 (C (L [zk,zm,zK,zd,ze,zc,za,31] 117) (C (L [zbl,zm,zK,zd,ze,zc,za] 113) (C (B [zh,zm,zK,zb,ze,zc,za,31] 113 (C (L [zk,zh,zm,zK,ze,zc,za,31] 118) (C (L [zbl,zh,zm,zK,ze,zc,za] 114) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5657 : Safe (S [zK,zd,zb,zf,ze,zc,za,31] 107) :=
  (B [zK,zd,zb,zf,ze,zc,za,31] 107 (C (B [zq,zK,zd,zb,zf,zc,za,31] 114 (C (L [zk,zq,zK,zd,zf,zc,za,31] 119) (C (B [zh,zq,zK,zb,zf,zc,za,31] 115 (C (L [zk,zh,zq,zK,zf,zc,za,31] 120) (C (L [zbl,zh,zq,zK,zf,zc,za] 116) (C (B [zz,zh,zK,zb,zf,zc,za,31] 116 (C (L [zk,zz,zh,zK,zf,zc,za,31] 121) (C (L [zbl,zz,zh,zK,zf,zc,za] 117) Z))) Z)))) (C (B [zz,zK,zd,zb,zf,zc,za,31] 115 (C (L [zk,zz,zK,zd,zf,zc,za,31] 120) (C (L [zbl,zz,zK,zd,zf,zc,za] 116) Z))) Z)))) (C ha5669 (C (L [zk,zK,zd,zf,ze,zc,za,31] 112) (C (B [zh,zK,zb,zf,ze,zc,za,31] 108 (C (L [zk,zh,zK,zf,ze,zc,za,31] 113) Z)) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5723 : Safe (S [zq,zm,zd,zb,zv,zc,za,31] 112) :=
  (B [zq,zm,zd,zb,zv,zc,za,31] 112 (C (B [zbg,zq,zm,zd,zb,zc,za] 115 (C (L [zk,zbg,zq,zm,zd,zc,za] 120) (C (L [zz,zbg,zm,zd,zb,zc,za] 116) Z))) (C (L [zk,zq,zm,zd,zv,zc,za,31] 117) (C (B [zh,zq,zm,zb,zv,zc,za,31] 113 (C (B [zbg,zh,zq,zm,zb,zc,za] 116 (C (L [zk,zbg,zh,zq,zm,zc,za] 121) (C (B [zz,zbg,zh,zm,zb,zc,za] 117 (C (B [zk,zz,zbg,zh,zm,zc,za] 122 (C (L [zH,zz,zbg,zh,zm,zc,za] 125) Z)) Z)) Z))) (C (L [zk,zh,zq,zm,zv,zc,za,31] 118) (C (L [zbl,zh,zq,zm,zv,zc,za] 114) (C (B [zz,zh,zm,zb,zv,zc,za,31] 114 (C (L [zaR,zz,zh,zm,zb,zc,za,31] 125) (C (L [zk,zz,zh,zm,zv,zc,za,31] 119) (C (L [zbl,zz,zh,zm,zv,zc,za] 115) Z)))) Z))))) (C (B [zz,zm,zd,zb,zv,zc,za,31] 113 (C (L [zk,zz,zm,zd,zv,zc,za,31] 118) (C (L [zbl,zz,zm,zd,zv,zc,za] 114) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5721 : Safe (S [zm,zd,zb,ze,zv,zc,za,31] 105) :=
  (B [zm,zd,zb,ze,zv,zc,za,31] 105 (C (L [zbg,zm,zd,zb,ze,zc,za] 108) (C ha5723 (C (L [zk,zm,zd,ze,zv,zc,za,31] 110) (C (B [zh,zm,zb,ze,zv,zc,za,31] 106 (C (L [zbg,zh,zm,zb,ze,zc,za] 109) (C (L [zk,zh,zm,ze,zv,zc,za,31] 111) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5656 : Safe (S [zd,zb,zf,ze,zv,zc,za,31] 100) :=
  (B [zd,zb,zf,ze,zv,zc,za,31] 100 (C ha5657 (C (L [zbg,zd,zb,zf,ze,zc,za] 103) (C (B [zq,zd,zb,zf,zv,zc,za,31] 107 (C (L [zbg,zq,zd,zb,zf,zc,za] 110) (C (L [zk,zq,zd,zf,zv,zc,za,31] 112) (C (B [zh,zq,zb,zf,zv,zc,za,31] 108 (C (L [zbg,zh,zq,zb,zf,zc,za] 111) (C (L [zk,zh,zq,zf,zv,zc,za,31] 113) (C (B [zz,zh,zb,zf,zv,zc,za,31] 109 (C (L [zk,zz,zh,zf,zv,zc,za,31] 114) Z)) Z)))) (C (L [zz,zd,zb,zf,zv,zc,za,31] 108) Z))))) (C ha5721 (C (B [zh,zb,zf,ze,zv,zc,za,31] 101 (C (L [zbg,zh,zb,zf,ze,zc,za] 104) (C (L [zk,zh,zf,ze,zv,zc,za,31] 106) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5751 : Safe (S [zd,zN,zb,zf,ze,zv,zc,za] 113) :=
  (B [zd,zN,zb,zf,ze,zv,zc,za] 113 (C (L [zaR,zd,zN,zb,zf,ze,zc,za] 124) (C (B [zq,zd,zN,zb,zf,zv,zc,za] 120 (C (B [zaR,zq,zd,zN,zb,zf,zc,za] 131 (C (B [zbt,zaR,zq,zN,zb,zf,za] 133 Z) Z)) (C (B [zB,zq,zd,zN,zf,zv,zc,za] 129 Z) (C (B [zbZ,zq,zd,zb,zf,zv,zc,za] 127 (C (B [zB,zbZ,zq,zd,zf,zv,zc,za] 136 Z) Z)) (C (B [zp,zq,zN,zb,zf,zv,zc,za] 125 (C (B [zB,zp,zq,zN,zf,zv,zc,za] 134 (C (L [zfG,zB,zp,zq,zN,zf,zc] 144) (C (L [zad,zp,zq,zN,zf,zv,zc,za] 137) Z))) Z)) Z))))) (C (B [zk,zd,zN,zf,ze,zv,zc,za] 118 (C (L [zaR,zk,zd,zN,zf,ze,zc,za] 129) (C (B [zaT,zk,zd,zf,ze,zv,zc,za] 123 (C (L [zaR,zaT,zk,zd,zf,ze,zc,za] 134) (C (L [zp,zaT,zk,zf,ze,zv,zc,za] 128) (C (L [zbR,zk,zd,zf,ze,zv,zc,za] 124) Z)))) (C (L [zp,zk,zN,zf,ze,zv,zc,za] 123) Z)))) (C (L [zaT,zd,zb,zf,ze,zv,zc,za] 118) (C (B [zh,zN,zb,zf,ze,zv,zc,za] 114 (C (B [zaR,zh,zN,zb,zf,ze,zc,za] 125 (C (L [zeQ,zaR,zN,zb,zf,ze,za] 127) Z)) (C (B [zB,zh,zN,zf,ze,zv,zc,za] 123 Z) (C (B [zbZ,zh,zb,zf,ze,zv,zc,za] 121 (C (B [zB,zbZ,zh,zf,ze,zv,zc,za] 130 (C (L [zhp,zB,zbZ,zh,zf,zc,za] 133) Z)) Z)) Z)))) (C (L [zp,zN,zb,zf,ze,zv,zc,za] 118) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5788 : Safe (S [zq,zK,zN,zb,zf,zc,za] 108) :=
  (B [zq,zK,zN,zb,zf,zc,za] 108 (C (B [zk,zq,zK,zN,zf,zc,za] 113 (C (B [zaT,zk,zq,zK,zf,zc,za] 118 (C (L [zH,zaT,zq,zK,zf,zc,za] 121) (C (L [zbR,zk,zq,zK,zf,zc,za] 119) Z))) (C (L [zbZ,zk,zq,zK,zf,zc,za] 120) (C (L [zH,zq,zK,zN,zf,zc,za] 116) Z)))) (C (L [zaT,zq,zK,zb,zf,zc,za] 113) (C (B [zz,zK,zN,zb,zf,zc,za] 109 (C (B [zk,zz,zK,zN,zf,zc,za] 114 (C (L [zM,zk,zz,zK,zN,zf,zc,za] 145) Z)) (C (L [zB,zz,zK,zN,zf,zc,za] 118) (C (B [zaT,zz,zK,zb,zf,zc,za] 114 (C (L [zB,zaT,zz,zK,zf,zc,za] 123) (C (B [zbR,zz,zK,zb,zf,zc,za] 115 (C (B [zB,zbR,zz,zK,zf,zc,za] 124 Z) Z)) (C (L [zcs,zz,zK,zb,zf,zc,za] 117) Z)))) (C (L [zbZ,zz,zK,zb,zf,zc,za] 116) Z))))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5807 : Safe (S [zk,zm,zK,zN,ze,zc,za] 111) :=
  (B [zk,zm,zK,zN,ze,zc,za] 111 (C (B [zaT,zk,zm,zK,ze,zc,za] 116 (C (B [zH,zaT,zm,zK,ze,zc,za] 119 (C (B [zdu,zH,zm,zK,ze,zc,za] 124 (C (L [zM,zdu,zH,zm,zK,ze,zc,za] 155) (C (L [zaW,zdu,zH,zK,ze,zc,za] 135) (C (L [zbJ,zdu,zm,zK,ze,zc,za] 129) Z)))) (C (L [zbJ,zaT,zm,zK,ze,zc,za] 124) Z))) (C (B [zcs,zk,zm,zK,ze,zc,za] 119 Z) (C (L [zdu,zk,zm,zK,ze,zc,za] 121) Z)))) (C (B [zbZ,zk,zm,zK,ze,zc,za] 118 (C (L [zH,zbZ,zm,zK,ze,zc,za] 121) Z)) (C (L [zH,zm,zK,zN,ze,zc,za] 114) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5806 : Safe (S [zm,zK,zN,zb,ze,zc,za] 106) :=
  (B [zm,zK,zN,zb,ze,zc,za] 106 (C ha5807 (C (B [zaT,zm,zK,zb,ze,zc,za] 111 (C (L [zbR,zm,zK,zb,ze,zc,za] 112) Z)) (C (L [zbZ,zm,zK,zb,ze,zc,za] 113) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5787 : Safe (S [zK,zN,zb,zf,ze,zc,za] 101) :=
  (B [zK,zN,zb,zf,ze,zc,za] 101 (C ha5788 (C ha5806 (C (L [zk,zK,zN,zf,ze,zc,za] 106) (C (L [zaT,zK,zb,zf,ze,zc,za] 106) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5851 : Safe (S [zaT,zz,zm,zb,zv,zc,za] 112) :=
  (B [zaT,zz,zm,zb,zv,zc,za] 112 (C (B [zaR,zaT,zz,zm,zb,zc,za] 123 (C (B [zB,zaR,zaT,zz,zm,zc,za] 132 (C (L [zdu,zB,zaR,zz,zm,zc,za] 137) (C (L [zad,zaR,zaT,zz,zm,zc,za] 135) Z))) (C (B [zcs,zaR,zz,zm,zb,zc,za] 126 (C (B [zB,zcs,zaR,zz,zm,zc,za] 135 (C (L [zad,zcs,zaR,zz,zm,zc,za] 138) Z)) Z)) (C (L [zdu,zaR,zz,zm,zb,zc,za] 128) Z)))) (C (L [zB,zaT,zz,zm,zv,zc,za] 121) (C (B [zbR,zz,zm,zb,zv,zc,za] 113 (C (B [zB,zbR,zz,zm,zv,zc,za] 122 Z) Z)) (C (L [zcs,zz,zm,zb,zv,zc,za] 115) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5843 : Safe (S [zz,zm,zN,zb,zv,zc,za] 107) :=
  (B [zz,zm,zN,zb,zv,zc,za] 107 (C (B [zaR,zz,zm,zN,zb,zc,za] 118 (C (L [zB,zaR,zz,zm,zN,zc,za] 127) (C (L [zbZ,zaR,zz,zm,zb,zc,za] 125) Z))) (C (B [zk,zz,zm,zN,zv,zc,za] 112 (C (L [zfG,zk,zz,zm,zN,zc] 122) (C (L [zaW,zk,zz,zN,zv,zc,za] 123) Z))) (C (L [zB,zz,zm,zN,zv,zc,za] 116) (C ha5851 (C (L [zbZ,zz,zm,zb,zv,zc,za] 114) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5832 : Safe (S [zq,zm,zN,zb,zv,zc,za] 106) :=
  (B [zq,zm,zN,zb,zv,zc,za] 106 (C (L [zaR,zq,zm,zN,zb,zc,za] 117) (C (B [zk,zq,zm,zN,zv,zc,za] 111 (C (L [zaR,zk,zq,zm,zN,zc,za] 122) (C (B [zaT,zk,zq,zm,zv,zc,za] 116 (C (L [zaR,zaT,zk,zq,zm,zc,za] 127) (C (L [zH,zaT,zq,zm,zv,zc,za] 119) (C (L [zbR,zk,zq,zm,zv,zc,za] 117) Z)))) (C (L [zbZ,zk,zq,zm,zv,zc,za] 118) (C (L [zH,zq,zm,zN,zv,zc,za] 114) Z))))) (C (L [zaT,zq,zm,zb,zv,zc,za] 111) (C ha5843 Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5831 : Safe (S [zm,zN,zb,ze,zv,zc,za] 99) :=
  (B [zm,zN,zb,ze,zv,zc,za] 99 (C ha5832 (C (L [zk,zm,zN,ze,zv,zc,za] 104) (C (L [zaT,zm,zb,ze,zv,zc,za] 104) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5750 : Safe (S [zN,zb,zf,ze,zv,zc,za] 94) :=
  (B [zN,zb,zf,ze,zv,zc,za] 94 (C ha5751 (C (B [zs,zN,zb,zf,ze,zv] 97 (C (L [zaR,zs,zN,zb,zf,ze] 108) (C (B [zk,zs,zN,zf,ze,zv] 102 (C (L [zaR,zk,zs,zN,zf,ze] 113) (C (L [zaT,zk,zs,zf,ze,zv] 107) (C (L [zbZ,zk,zs,zf,ze,zv] 109) (C (L [zH,zs,zN,zf,ze,zv] 105) Z))))) (C (L [zaT,zs,zb,zf,ze,zv] 102) Z)))) (C ha5787 (C (B [zq,zN,zb,zf,zv,zc,za] 101 (C (L [zk,zq,zN,zf,zv,zc,za] 106) (C (L [zaT,zq,zb,zf,zv,zc,za] 106) (C (B [zz,zN,zb,zf,zv,zc,za] 102 (C (L [zk,zz,zN,zf,zv,zc,za] 107) (C (L [zaT,zz,zb,zf,zv,zc,za] 107) Z))) Z)))) (C ha5831 (C (L [zk,zN,zf,ze,zv,zc,za] 99) (C (B [zW,zb,zf,ze,zv,zc,za] 95 (C (L [zaR,zW,zb,zf,ze,zc,za] 106) (C (B [zq,zW,zb,zf,zv,zc,za] 102 (C (B [zB,zq,zW,zf,zv,zc,za] 111 (C (L [zfG,zB,zq,zW,zf,zc] 121) (C (L [zad,zq,zW,zf,zv,zc,za] 114) Z))) Z)) (C (B [zk,zW,zf,ze,zv,zc,za] 100 (C (L [zaR,zk,zW,zf,ze,zc,za] 111) Z)) Z)))) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5879 : Safe (S [zq,zK,zd,zs,zb,zf,31] 117) :=
  (B [zq,zK,zd,zs,zb,zf,31] 117 (C (B [zk,zq,zK,zd,zs,zf,31] 122 (C (B [zp,zk,zq,zK,zs,zf,31] 127 (C (L [zcT,zp,zk,zK,zs,zf] 128) (C (B [zH,zp,zq,zK,zs,zf,31] 130 (C (L [zcT,zH,zp,zK,zs,zf] 131) Z)) Z))) (C (L [zdF,zk,zq,zK,zs,zf] 123) (C (L [zcT,zk,zK,zd,zs,zf] 123) (C (B [zH,zq,zK,zd,zs,zf,31] 125 (C (L [zcT,zH,zK,zd,zs,zf] 126) Z)) Z))))) (C (L [zbl,zq,zK,zd,zs,zf] 118) (C (L [zp,zq,zK,zs,zb,zf,31] 122) (C (L [zdF,zq,zK,zs,zb,zf] 118) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5892 : Safe (S [zm,zK,zd,zs,zb,ze,31] 115) :=
  (B [zm,zK,zd,zs,zb,ze,31] 115 (C (B [zB,zm,zK,zd,zs,ze,31] 124 Z) (C (B [zp,zm,zK,zs,zb,ze,31] 120 (C (L [zdS,zp,zm,zK,zs,zb,ze] 143) (C (B [zB,zp,zm,zK,zs,ze,31] 129 (C (L [zdS,zB,zp,zm,zK,zs,ze] 152) (C (L [zad,zp,zm,zK,zs,ze,31] 132) Z))) (C (B [zcn,zp,zK,zs,zb,ze] 121 (C (B [zB,zcn,zp,zK,zs,ze] 130 (C (L [zdT,zB,zp,zK,zs,ze] 133) (C (L [zad,zcn,zp,zK,zs,ze] 133) Z))) (C (L [zdT,zp,zK,zs,zb,ze] 124) Z))) Z)))) (C (L [zdF,zm,zK,zs,zb,ze] 116) (C (L [zcn,zK,zd,zs,zb,ze] 116) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5878 : Safe (S [zK,zd,zs,zb,zf,ze,31] 110) :=
  (B [zK,zd,zs,zb,zf,ze,31] 110 (C ha5879 (C ha5892 (C (L [zk,zK,zd,zs,zf,ze,31] 115) (C (L [zbl,zK,zd,zs,zf,ze] 111) (C (B [zh,zK,zs,zb,zf,ze,31] 111 (C (B [zk,zh,zK,zs,zf,ze,31] 116 (C (B [zH,zh,zK,zs,zf,ze,31] 119 Z) Z)) (C (L [zbl,zh,zK,zs,zf,ze] 112) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5926 : Safe (S [zz,zh,zs,zb,zf,zv,31] 112) :=
  (B [zz,zh,zs,zb,zf,zv,31] 112 (C (B [zaR,zz,zh,zs,zb,zf,31] 123 (C (L [zB,zaR,zz,zh,zs,zf,31] 132) Z)) (C (B [zk,zz,zh,zs,zf,zv,31] 117 (C (L [zdS,zk,zz,zh,zs,zf,zv] 140) (C (L [zfH,zk,zz,zh,zs,zf] 126) (C (L [zgz,zk,zh,zs,zf,zv] 120) (C (B [zH,zz,zh,zs,zf,zv,31] 120 (C (L [zhq,zH,zz,zh,zs,31] 129) (C (L [zhr,zH,zz,zh,zf] 121) (C (L [zhs,zH,zh,zs,zf,31] 123) Z)))) Z))))) (C (B [zbl,zz,zh,zs,zf,zv] 113 (C (B [zaR,zbl,zz,zh,zs,zf] 124 (C (L [zdZ,zaR,zz,zh,zs,zf] 125) Z)) (C (L [zdZ,zz,zh,zs,zf,zv] 114) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5917 : Safe (S [zh,zq,zs,zb,zf,zv,31] 111) :=
  (B [zh,zq,zs,zb,zf,zv,31] 111 (C (L [zaR,zh,zq,zs,zb,zf,31] 122) (C (B [zbg,zh,zq,zs,zb,zf] 114 (C (L [zB,zbg,zh,zq,zs,zf] 123) (C (L [zeR,zh,zq,zs,zb,zf] 119) Z))) (C (B [zk,zh,zq,zs,zf,zv,31] 116 (C (L [zaR,zk,zh,zq,zs,zf,31] 127) (C (L [zH,zh,zq,zs,zf,zv,31] 119) Z))) (C (L [zbl,zh,zq,zs,zf,zv] 112) (C ha5926 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5913 : Safe (S [zq,zd,zs,zb,zf,zv,31] 110) :=
  (B [zq,zd,zs,zb,zf,zv,31] 110 (C (L [zbg,zq,zd,zs,zb,zf] 113) (C (L [zk,zq,zd,zs,zf,zv,31] 115) (C (L [zbl,zq,zd,zs,zf,zv] 111) (C ha5917 (C (B [zz,zd,zs,zb,zf,zv,31] 111 (C (L [zaR,zz,zd,zs,zb,zf,31] 122) (C (L [zk,zz,zd,zs,zf,zv,31] 116) (C (L [zbl,zz,zd,zs,zf,zv] 112) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5951 : Safe (S [zaR,zk,zq,zm,zd,zs,31] 131) :=
  (B [zaR,zk,zq,zm,zd,zs,31] 131 (C (B [zp,zaR,zk,zq,zm,zs,31] 136 (C (L [zdS,zp,zaR,zk,zq,zm,zs] 159) (C (L [zcn,zp,zaR,zk,zq,zs] 137) (C (L [zcT,zp,zaR,zk,zm,zs] 137) (C (B [zH,zp,zaR,zq,zm,zs,31] 139 (C (L [zdS,zH,zp,zaR,zq,zm,zs] 162) (C (L [zcT,zH,zp,zaR,zm,zs] 140) Z))) Z))))) (C (L [zdF,zaR,zk,zq,zm,zs] 132) (C (L [zcn,zaR,zk,zq,zd,zs] 132) (C (L [zcT,zaR,zk,zm,zd,zs] 132) (C (B [zH,zaR,zq,zm,zd,zs,31] 134 (C (L [zcn,zH,zaR,zq,zd,zs] 135) (C (L [zcT,zH,zaR,zm,zd,zs] 135) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5950 : Safe (S [zk,zq,zm,zd,zs,zv,31] 120) :=
  (B [zk,zq,zm,zd,zs,zv,31] 120 (C ha5951 (C (B [zp,zk,zq,zm,zs,zv,31] 125 (C (L [zfH,zp,zk,zq,zm,zs] 134) (C (L [zcn,zp,zk,zq,zs,zv] 126) (C (L [zcT,zp,zk,zm,zs,zv] 126) (C (B [zH,zp,zq,zm,zs,zv,31] 128 (C (L [zfH,zH,zp,zq,zm,zs] 137) (C (L [zcn,zH,zp,zq,zs,zv] 129) (C (L [zcT,zH,zp,zm,zs,zv] 129) Z)))) Z))))) (C (L [zdF,zk,zq,zm,zs,zv] 121) (C (L [zcn,zk,zq,zd,zs,zv] 121) (C (L [zcT,zk,zm,zd,zs,zv] 121) (C (L [zH,zq,zm,zd,zs,zv,31] 123) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5948 : Safe (S [zq,zm,zd,zs,zb,zv,31] 115) :=
  (B [zq,zm,zd,zs,zb,zv,31] 115 (C (L [zaR,zq,zm,zd,zs,zb,31] 126) (C ha5950 (C (L [zbl,zq,zm,zd,zs,zv] 116) (C (L [zp,zq,zm,zs,zb,zv,31] 120) (C (L [zdF,zq,zm,zs,zb,zv] 116) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5945 : Safe (S [zm,zd,zs,zb,ze,zv,31] 108) :=
  (B [zm,zd,zs,zb,ze,zv,31] 108 (C (L [zaR,zm,zd,zs,zb,ze,31] 119) (C (L [zbg,zm,zd,zs,zb,ze] 111) (C ha5948 (C (L [zk,zm,zd,zs,ze,zv,31] 113) (C (L [zbl,zm,zd,zs,ze,zv] 109) (C (B [zh,zm,zs,zb,ze,zv,31] 109 (C (L [zaR,zh,zm,zs,zb,ze,31] 120) (C (B [zk,zh,zm,zs,ze,zv,31] 114 (C (B [zaR,zk,zh,zm,zs,ze,31] 125 (C (L [zcn,zaR,zk,zh,zs,ze] 126) (C (B [zH,zaR,zh,zm,zs,ze,31] 128 (C (L [zcn,zH,zaR,zh,zs,ze] 129) Z)) Z))) (C (L [zcn,zk,zh,zs,ze,zv] 115) (C (L [zH,zh,zm,zs,ze,zv,31] 117) Z)))) (C (L [zbl,zh,zm,zs,ze,zv] 110) Z)))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5877 : Safe (S [zd,zs,zb,zf,ze,zv,31] 103) :=
  (B [zd,zs,zb,zf,ze,zv,31] 103 (C ha5878 (C (L [zbg,zd,zs,zb,zf,ze] 106) (C ha5913 (C ha5945 (C (L [zk,zd,zs,zf,ze,zv,31] 108) (C (B [zh,zs,zb,zf,ze,zv,31] 104 (C (L [zbg,zh,zs,zb,zf,ze] 107) (C (L [zk,zh,zs,zf,ze,zv,31] 109) (C (L [zbl,zh,zs,zf,ze,zv] 105) Z)))) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5997 : Safe (S [zK,zs,zb,zf,ze,31] 91) :=
  (B [zK,zs,zb,zf,ze,31] 91 (C (B [zq,zK,zs,zb,zf,31] 98 (C (L [zk,zq,zK,zs,zf,31] 103) (C (L [zz,zK,zs,zb,zf,31] 99) Z))) (C (B [zm,zK,zs,zb,ze,31] 96 (C (B [zq,zm,zK,zs,zb,31] 103 (C (L [zk,zq,zm,zK,zs,31] 108) (C (L [zbl,zq,zm,zK,zs] 104) (C (B [zz,zm,zK,zs,zb,31] 104 (C (B [zk,zz,zm,zK,zs,31] 109 (C (L [zH,zz,zm,zK,zs,31] 112) Z)) (C (L [zbl,zz,zm,zK,zs] 105) Z))) Z)))) (C (L [zk,zm,zK,zs,ze,31] 101) Z))) (C (L [zk,zK,zs,zf,ze,31] 96) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5876 : Safe (S [zs,zb,zf,ze,zv,31] 84) :=
  (B [zs,zb,zf,ze,zv,31] 84 (C ha5877 (C ha5997 (C (L [zbg,zs,zb,zf,ze] 87) (C (L [zq,zs,zb,zf,zv,31] 91) (C (B [zm,zs,zb,ze,zv,31] 89 (C (L [zbg,zm,zs,zb,ze] 92) (C (B [zq,zm,zs,zb,zv,31] 96 (C (L [zbg,zq,zm,zs,zb] 99) (C (L [zk,zq,zm,zs,zv,31] 101) (C (L [zz,zm,zs,zb,zv,31] 97) Z)))) (C (L [zk,zm,zs,ze,zv,31] 94) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6028 : Safe (S [zq,zd,zaP,zb,zf,zc,za] 108) :=
  (B [zq,zd,zaP,zb,zf,zc,za] 108 (C (L [zk,zq,zd,zaP,zf,zc,za] 113) (C (L [zca,zq,zd,zb,zf,zc,za] 113) (C (B [zh,zq,zaP,zb,zf,zc,za] 109 (C (B [zk,zh,zq,zaP,zf,zc,za] 114 (C (B [zca,zk,zh,zq,zf,zc,za] 119 (C (B [zH,zca,zh,zq,zf,zc,za] 122 Z) Z)) (C (L [zdU,zk,zh,zq,zf,zc,za] 121) (C (L [zH,zh,zq,zaP,zf,zc,za] 117) Z)))) (C (L [zca,zh,zq,zb,zf,zc,za] 114) Z))) (C (B [zz,zd,zaP,zb,zf,zc,za] 109 (C (B [zk,zz,zd,zaP,zf,zc,za] 114 (C (L [zca,zk,zz,zd,zf,zc,za] 119) (C (L [zp,zk,zz,zaP,zf,zc,za] 119) Z))) (C (L [zca,zz,zd,zb,zf,zc,za] 114) (C (L [zp,zz,zaP,zb,zf,zc,za] 114) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6044 : Safe (S [zm,zd,zaP,zb,ze,zc,za] 106) :=
  (B [zm,zd,zaP,zb,ze,zc,za] 106 (C (B [zq,zm,zd,zaP,zb,zc,za] 113 (C (L [zB,zq,zm,zd,zaP,zc,za] 122) (C (B [zca,zq,zm,zd,zb,zc,za] 118 (C (B [zB,zca,zq,zm,zd,zc,za] 127 (C (L [zbt,zB,zca,zq,zm,za] 129) (C (L [zad,zca,zq,zm,zd,zc,za] 130) Z))) Z)) (C (L [zdU,zq,zm,zd,zb,zc,za] 120) (C (B [zp,zq,zm,zaP,zb,zc,za] 118 (C (L [zB,zp,zq,zm,zaP,zc,za] 127) (C (B [zdU,zp,zq,zm,zb,zc,za] 125 (C (B [zB,zdU,zp,zq,zm,zc,za] 134 (C (L [zad,zdU,zp,zq,zm,zc,za] 137) Z)) Z)) Z))) Z))))) (C (B [zk,zm,zd,zaP,ze,zc,za] 111 (C (L [zca,zk,zm,zd,ze,zc,za] 116) (C (L [zp,zk,zm,zaP,ze,zc,za] 116) Z))) (C (L [zca,zm,zd,zb,ze,zc,za] 111) (C (B [zh,zm,zaP,zb,ze,zc,za] 107 (C (L [zB,zh,zm,zaP,ze,zc,za] 116) (C (B [zca,zh,zm,zb,ze,zc,za] 112 (C (B [zB,zca,zh,zm,ze,zc,za] 121 (C (L [zad,zca,zh,zm,ze,zc,za] 124) Z)) Z)) (C (L [zdU,zh,zm,zb,ze,zc,za] 114) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6073 : Safe (S [zM,zB,zp,zq,zbd,zf,zc,za] 154) :=
  (B [zM,zB,zp,zq,zbd,zf,zc,za] 154 (C (B [zdm,zM,zB,zp,zq,zf,zc,za] 167 (C (B [zdn,zdm,zM,zB,zp,zf,zc,za] 180 (C (L [zgB,zdn,zdm,zM,zB,zp,zc,za] 203) (C (B [zdV,zdn,zdm,zM,zB,zf,za] 182 (C (L [zgB,zdV,zdn,zdm,zM,zB,za] 205) (C (L [zht,zdn,zdm,zM,zB,zf,za] 185) Z))) Z))) (C (B [zdV,zdm,zM,zB,zq,zf,za] 169 Z) Z))) (C (B [zfI,zM,zB,zp,zq,zf,za] 160 Z) (C (B [zdn,zM,zB,zp,zbd,zf,zc,za] 167 (C (B [zfI,zdn,zM,zB,zp,zf,za] 173 Z) (C (B [zdV,zdn,zM,zB,zbd,zf,za] 169 Z) Z))) (C (L [zdV,zM,zB,zq,zbd,zf,za] 156) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6072 : Safe (S [zB,zp,zq,zbd,zf,zc,za] 123) :=
  (B [zB,zp,zq,zbd,zf,zc,za] 123 (C ha6073 (C (B [zdm,zB,zp,zq,zf,zc,za] 136 (C (L [zdn,zdm,zB,zp,zf,zc,za] 149) (C (L [zdV,zdm,zB,zq,zf,za] 138) Z))) (C (L [zfI,zB,zp,zq,zf,za] 129) (C (L [zdn,zB,zp,zbd,zf,zc,za] 136) (C (L [zdV,zB,zq,zbd,zf,za] 125) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6071 : Safe (S [zp,zq,zbd,zb,zf,zc,za] 114) :=
  (B [zp,zq,zbd,zb,zf,zc,za] 114 (C ha6072 Z))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6069 : Safe (S [zq,zbd,zd,zb,zf,zc,za] 109) :=
  (B [zq,zbd,zd,zb,zf,zc,za] 109 (C (L [zB,zq,zbd,zd,zf,zc,za] 118) (C ha6071 Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6097 : Safe (S [zbI,zd,zb,zf,ze,zc,za] 103) :=
  (B [zbI,zd,zb,zf,ze,zc,za] 103 (C (B [zk,zbI,zd,zf,ze,zc,za] 108 (C (B [zp,zk,zbI,zf,ze,zc,za] 113 (C (B [zH,zp,zbI,zf,ze,zc,za] 116 Z) Z)) (C (B [zda,zk,zd,zf,ze,zc,za] 111 (C (B [zH,zda,zd,zf,ze,zc,za] 114 (C (L [zbt,zH,zda,zf,ze,za] 116) Z)) (C (B [zfh,zk,zd,zf,ze,zc,za] 112 (C (L [zbt,zfh,zk,zf,ze,za] 114) Z)) Z))) (C (B [zH,zbI,zd,zf,ze,zc,za] 111 Z) Z)))) (C (L [zp,zbI,zb,zf,ze,zc,za] 108) (C (B [zcw,zd,zb,zf,ze,zc,za] 104 (C (B [zB,zcw,zd,zf,ze,zc,za] 113 (C (L [zbt,zB,zcw,zf,ze,za] 115) (C (B [zfi,zB,zd,zf,ze,zc,za] 118 (C (L [zbt,zfi,zB,zf,ze,za] 120) (C (L [zad,zfi,zd,zf,ze,zc,za] 121) Z))) (C (L [zad,zcw,zd,zf,ze,zc,za] 116) Z)))) (C (B [zfi,zd,zb,zf,ze,zc,za] 109 Z) Z))) (C (B [zda,zd,zb,zf,ze,zc,za] 106 (C (B [zp,zda,zb,zf,ze,zc,za] 111 (C (L [zB,zp,zda,zf,ze,zc,za] 120) (C (L [zfh,zp,zb,zf,ze,zc,za] 112) Z))) (C (L [zfh,zd,zb,zf,ze,zc,za] 107) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6068 : Safe (S [zbd,zd,zb,zf,ze,zc,za] 102) :=
  (B [zbd,zd,zb,zf,ze,zc,za] 102 (C ha6069 (C (B [zk,zbd,zd,zf,ze,zc,za] 107 (C (L [zp,zk,zbd,zf,ze,zc,za] 112) Z)) (C (B [zh,zbd,zb,zf,ze,zc,za] 103 (C (B [zB,zh,zbd,zf,ze,zc,za] 112 Z) Z)) (C (L [zp,zbd,zb,zf,ze,zc,za] 107) (C ha6097 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6027 : Safe (S [zd,zaP,zb,zf,ze,zc,za] 101) :=
  (B [zd,zaP,zb,zf,ze,zc,za] 101 (C ha6028 (C ha6044 (C (L [zk,zd,zaP,zf,ze,zc,za] 106) (C ha6068 (C (B [zh,zaP,zb,zf,ze,zc,za] 102 (C (L [zk,zh,zaP,zf,ze,zc,za] 107) (C (L [zca,zh,zb,zf,ze,zc,za] 107) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6124 : Safe (S [zs,zaP,zb,zf,ze] 85) :=
  (B [zs,zaP,zb,zf,ze] 85 (C (B [zd,zs,zaP,zb,zf,ze] 104 (C (B [zB,zd,zs,zaP,zf,ze] 113 (C (L [zM,zB,zd,zs,zaP,zf,ze] 144) (C (B [zad,zd,zs,zaP,zf,ze] 116 (C (B [zM,zad,zd,zs,zaP,zf,ze] 147 Z) Z)) Z))) Z)) (C (B [zq,zs,zaP,zb,zf] 92 (C (L [zk,zq,zs,zaP,zf] 97) (C (L [zca,zq,zs,zb,zf] 97) (C (L [zz,zs,zaP,zb,zf] 93) Z)))) (C (B [zm,zs,zaP,zb,ze] 90 (C (L [zk,zm,zs,zaP,ze] 95) (C (L [zca,zm,zs,zb,ze] 95) Z))) (C (L [zk,zs,zaP,zf,ze] 90) (C (B [zbd,zs,zb,zf,ze] 86 (C (L [zk,zbd,zs,zf,ze] 91) Z)) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6149 : Safe (S [zbI,zq,zb,zf,zc,za] 91) :=
  (B [zbI,zq,zb,zf,zc,za] 91 (C (L [zk,zbI,zq,zf,zc,za] 96) (C (B [zz,zbI,zb,zf,zc,za] 92 (C (B [zk,zz,zbI,zf,zc,za] 97 (C (L [zda,zk,zz,zf,zc,za] 100) Z)) (C (B [zcw,zz,zb,zf,zc,za] 93 (C (B [zk,zcw,zz,zf,zc,za] 98 (C (L [zfJ,zk,zz,zf,zc,za] 101) (C (L [zH,zcw,zz,zf,zc,za] 101) Z))) (C (L [zfJ,zz,zb,zf,zc,za] 96) Z))) (C (L [zda,zz,zb,zf,zc,za] 95) Z)))) (C (B [zcw,zq,zb,zf,zc,za] 92 (C (L [zk,zcw,zq,zf,zc,za] 97) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6147 : Safe (S [zq,zbd,zb,zf,zc,za] 90) :=
  (B [zq,zbd,zb,zf,zc,za] 90 (C (L [zk,zq,zbd,zf,zc,za] 95) (C ha6149 (C (L [zz,zbd,zb,zf,zc,za] 91) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6163 : Safe (S [zm,zbd,zb,ze,zc,za] 88) :=
  (B [zm,zbd,zb,ze,zc,za] 88 (C (B [zq,zm,zbd,zb,zc,za] 95 (C (B [zk,zq,zm,zbd,zc,za] 100 (C (L [zH,zq,zm,zbd,zc,za] 103) Z)) (C (B [zbI,zq,zm,zb,zc,za] 96 (C (B [zB,zbI,zq,zm,zc,za] 105 Z) Z)) (C (B [zz,zm,zbd,zb,zc,za] 96 (C (L [zB,zz,zm,zbd,zc,za] 105) Z)) Z)))) (C (L [zk,zm,zbd,ze,zc,za] 93) (C (B [zbI,zm,zb,ze,zc,za] 89 (C (B [zk,zbI,zm,ze,zc,za] 94 (C (L [zda,zk,zm,ze,zc,za] 97) Z)) (C (B [zcw,zm,zb,ze,zc,za] 90 (C (B [zk,zcw,zm,ze,zc,za] 95 (C (L [zfJ,zk,zm,ze,zc,za] 98) (C (L [zH,zcw,zm,ze,zc,za] 98) Z))) Z)) (C (L [zda,zm,zb,ze,zc,za] 92) Z)))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6146 : Safe (S [zbd,zb,zf,ze,zc,za] 83) :=
  (B [zbd,zb,zf,ze,zc,za] 83 (C ha6147 (C ha6163 (C (L [zk,zbd,zf,ze,zc,za] 88) (C (B [zbI,zb,zf,ze,zc,za] 84 (C (L [zk,zbI,zf,ze,zc,za] 89) (C (L [zcw,zb,zf,ze,zc,za] 85) Z))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6026 : Safe (S [zaP,zb,zf,ze,zc,za] 82) :=
  (B [zaP,zb,zf,ze,zc,za] 82 (C ha6027 (C ha6124 (C (L [zq,zaP,zb,zf,zc,za] 89) (C (B [zm,zaP,zb,ze,zc,za] 87 (C (B [zq,zm,zaP,zb,zc,za] 94 (C (L [zk,zq,zm,zaP,zc,za] 99) (C (L [zz,zm,zaP,zb,zc,za] 95) Z))) (C (L [zk,zm,zaP,ze,zc,za] 92) Z))) (C ha6146 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6186 : Safe (S [zd,zi,zb,zf,zv,zc,za,31] 105) :=
  (B [zd,zi,zb,zf,zv,zc,za,31] 105 (C (L [zaR,zd,zi,zb,zf,zc,za,31] 116) (C (B [zbg,zd,zi,zb,zf,zc,za] 108 (C (B [zk,zbg,zd,zi,zf,zc,za] 113 (C (B [zp,zk,zbg,zi,zf,zc,za] 118 (C (L [zeR,zp,zk,zi,zf,zc,za] 123) (C (L [zH,zp,zbg,zi,zf,zc,za] 121) Z))) (C (L [zeR,zk,zd,zi,zf,zc,za] 118) (C (L [zH,zbg,zd,zi,zf,zc,za] 116) Z)))) (C (L [zp,zbg,zi,zb,zf,zc,za] 113) Z))) (C (B [zk,zd,zi,zf,zv,zc,za,31] 110 (C (L [zaR,zk,zd,zi,zf,zc,za,31] 121) (C (L [zp,zk,zi,zf,zv,zc,za,31] 115) Z))) (C (L [zbl,zd,zi,zf,zv,zc,za] 106) (C (B [zh,zi,zb,zf,zv,zc,za,31] 106 (C (B [zaR,zh,zi,zb,zf,zc,za,31] 117 (C (L [zB,zaR,zh,zi,zf,zc,za,31] 126) Z)) (C (L [zB,zh,zi,zf,zv,zc,za,31] 115) (C (B [zbl,zh,zi,zf,zv,zc,za] 107 (C (B [zaR,zbl,zh,zi,zf,zc,za] 118 (C (L [zeQ,zaR,zbl,zi,zf,za] 120) Z)) (C (B [zdZ,zh,zi,zf,zv,zc,za] 108 Z) Z))) Z)))) (C (L [zp,zi,zb,zf,zv,zc,za,31] 110) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6185 : Safe (S [zi,zb,zf,zv,zc,za,31] 86) :=
  (B [zi,zb,zf,zv,zc,za,31] 86 (C ha6186 (C (B [zs,zi,zb,zf,zv,31] 89 (C (L [zaR,zs,zi,zb,zf,31] 100) (C (B [zbg,zs,zi,zb,zf] 92 (C (L [zB,zbg,zs,zi,zf] 101) (C (L [zeR,zs,zi,zb,zf] 97) Z))) (C (B [zk,zs,zi,zf,zv,31] 94 (C (L [zaR,zk,zs,zi,zf,31] 105) Z)) (C (L [zbl,zs,zi,zf,zv] 90) Z))))) (C (B [zK,zi,zb,zf,zc,za,31] 93 (C (B [zm,zK,zi,zb,zc,za,31] 98 (C (B [zk,zm,zK,zi,zc,za,31] 103 (C (L [zcn,zk,zK,zi,zc,za] 104) (C (L [zH,zm,zK,zi,zc,za,31] 106) Z))) (C (L [zbl,zm,zK,zi,zc,za] 99) Z))) (C (L [zk,zK,zi,zf,zc,za,31] 98) (C (L [zbl,zK,zi,zf,zc,za] 94) Z)))) (C (B [zaP,zi,zb,zf,zc,za] 87 (C (B [zk,zaP,zi,zf,zc,za] 92 (C (B [zca,zk,zi,zf,zc,za] 97 (C (B [zH,zca,zi,zf,zc,za] 100 Z) Z)) (C (L [zdU,zk,zi,zf,zc,za] 99) (C (L [zH,zaP,zi,zf,zc,za] 95) Z)))) (C (L [zca,zi,zb,zf,zc,za] 92) Z))) (C (L [zbg,zi,zb,zf,zc,za] 89) (C (B [zm,zi,zb,zv,zc,za,31] 91 (C (B [zbg,zm,zi,zb,zc,za] 94 (C (L [zk,zbg,zm,zi,zc,za] 99) Z)) (C (L [zk,zm,zi,zv,zc,za,31] 96) (C (L [zbl,zm,zi,zv,zc,za] 92) Z)))) (C (L [zk,zi,zf,zv,zc,za,31] 91) (C (B [zl,zb,zf,zv,zc,za,31] 87 (C (L [zaR,zl,zb,zf,zc,za,31] 98) (C (B [zbg,zl,zb,zf,zc,za] 90 (C (B [zk,zbg,zl,zf,zc,za] 95 (C (L [zeR,zk,zl,zf,zc,za] 100) (C (L [zH,zbg,zl,zf,zc,za] 98) Z))) Z)) (C (B [zk,zl,zf,zv,zc,za,31] 92 (C (L [zaR,zk,zl,zf,zc,za,31] 103) Z)) (C (L [zbl,zl,zf,zv,zc,za] 88) Z))))) Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5655 : Safe (S [zb,zf,ze,zv,zc,za,31] 81) :=
  (B [zb,zf,ze,zv,zc,za,31] 81 (C ha5656 (C ha5750 (C ha5876 (C (B [zK,zb,zf,ze,zc,za,31] 88 (C (L [zq,zK,zb,zf,zc,za,31] 95) (C (B [zm,zK,zb,ze,zc,za,31] 93 (C (B [zq,zm,zK,zb,zc,za,31] 100 (C (L [zk,zq,zm,zK,zc,za,31] 105) (C (L [zz,zm,zK,zb,zc,za,31] 101) Z))) Z)) Z))) (C ha6026 (C (L [zbg,zb,zf,ze,zc,za] 84) (C ha6185 (C (L [zq,zb,zf,zv,zc,za,31] 88) (C (B [zm,zb,ze,zv,zc,za,31] 86 (C (L [zbg,zm,zb,ze,zc,za] 89) (C (B [zq,zm,zb,zv,zc,za,31] 93 (C (L [zbg,zq,zm,zb,zc,za] 96) (C (L [zz,zm,zb,zv,zc,za,31] 94) Z))) Z))) Z))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6270 : Safe (S [zd,zW,zs,zf,ze,zv] 100) :=
  (B [zd,zW,zs,zf,ze,zv] 100 (C (B [zK,zd,zW,zs,zf,ze] 107 (C (L [zq,zK,zd,zW,zs,zf] 114) (C (B [zm,zK,zd,zW,zs,ze] 112 (C (B [zq,zm,zK,zd,zW,zs] 119 (C (L [zp,zq,zm,zK,zW,zs] 124) (C (L [zz,zm,zK,zd,zW,zs] 120) Z))) (C (L [zh,zm,zK,zW,zs,ze] 113) Z))) (C (L [zh,zK,zW,zs,zf,ze] 108) Z)))) (C (L [zq,zd,zW,zs,zf,zv] 107) (C (B [zm,zd,zW,zs,ze,zv] 105 (C (L [zq,zm,zd,zW,zs,zv] 112) (C (L [zh,zm,zW,zs,ze,zv] 106) Z))) (C (L [zh,zW,zs,zf,ze,zv] 101) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6269 : Safe (S [zW,zs,zf,ze,zv] 81) :=
  (B [zW,zs,zf,ze,zv] 81 (C ha6270 (C (L [zK,zW,zs,zf,ze] 88) (C (L [zq,zW,zs,zf,zv] 88) (C (L [zm,zW,zs,ze,zv] 86) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6264 : Safe (S [zs,zN,zf,ze,zv] 80) :=
  (B [zs,zN,zf,ze,zv] 80 (C (L [zd,zs,zN,zf,ze,zv] 99) (C (L [zK,zs,zN,zf,ze] 87) (C (L [zq,zs,zN,zf,zv] 87) (C (L [zm,zs,zN,ze,zv] 85) (C ha6269 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6298 : Safe (S [zs,zi,zN,zf,zv] 85) :=
  (B [zs,zi,zN,zf,zv] 85 (C (B [zd,zs,zi,zN,zf,zv] 104 (C (B [zK,zd,zs,zi,zN,zf] 111 (C (L [zaT,zK,zd,zs,zi,zf] 116) (C (L [zh,zK,zs,zi,zN,zf] 112) Z))) (C (B [zm,zd,zs,zi,zN,zv] 109 (C (L [zaR,zm,zd,zs,zi,zN] 120) (C (L [zaT,zm,zd,zs,zi,zv] 114) (C (B [zh,zm,zs,zi,zN,zv] 110 (C (L [zaR,zh,zm,zs,zi,zN] 121) (C (L [zaT,zh,zm,zs,zi,zv] 115) (C (L [zbZ,zh,zm,zs,zi,zv] 117) Z)))) Z)))) (C (L [zh,zs,zi,zN,zf,zv] 105) Z)))) (C (L [zK,zs,zi,zN,zf] 92) (C (L [zm,zs,zi,zN,zv] 90) (C (B [zW,zs,zi,zf,zv] 86 (C (B [zd,zW,zs,zi,zf,zv] 105 (C (L [zaR,zd,zW,zs,zi,zf] 116) (C (L [zp,zW,zs,zi,zf,zv] 110) Z))) (C (B [zK,zW,zs,zi,zf] 93 Z) (C (L [zm,zW,zs,zi,zv] 91) (C (B [zl,zW,zs,zf,zv] 87 (C (L [zaR,zl,zW,zs,zf] 98) Z)) Z))))) (C (B [zl,zs,zN,zf,zv] 86 (C (B [zd,zl,zs,zN,zf,zv] 105 (C (L [zaR,zd,zl,zs,zN,zf] 116) (C (L [zaT,zd,zl,zs,zf,zv] 110) (C (L [zp,zl,zs,zN,zf,zv] 110) Z)))) (C (B [zK,zl,zs,zN,zf] 93 (C (L [zaT,zK,zl,zs,zf] 98) Z)) (C (L [zm,zl,zs,zN,zv] 91) Z)))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6331 : Safe (S [zW,zi,zf,zv,zc,za] 83) :=
  (B [zW,zi,zf,zv,zc,za] 83 (C (B [zd,zW,zi,zf,zv,zc,za] 102 (C (B [zK,zd,zW,zi,zf,zc,za] 109 (C (B [zm,zK,zd,zW,zi,zc,za] 114 (C (L [zp,zm,zK,zW,zi,zc,za] 119) Z)) (C (B [zh,zK,zW,zi,zf,zc,za] 110 Z) Z))) (C (B [zm,zd,zW,zi,zv,zc,za] 107 (C (B [zh,zm,zW,zi,zv,zc,za] 108 (C (L [zaR,zh,zm,zW,zi,zc,za] 119) Z)) Z)) (C (B [zh,zW,zi,zf,zv,zc,za] 103 Z) Z)))) (C (B [zK,zW,zi,zf,zc,za] 90 (C (B [zm,zK,zW,zi,zc,za] 95 Z) Z)) (C (L [zm,zW,zi,zv,zc,za] 88) (C (B [zl,zW,zf,zv,zc,za] 84 (C (B [zd,zl,zW,zf,zv,zc,za] 103 (C (L [zaR,zd,zl,zW,zf,zc,za] 114) (C (B [zh,zl,zW,zf,zv,zc,za] 104 (C (L [zaB,zh,zW,zf,zv,zc] 106) Z)) (C (L [zp,zl,zW,zf,zv,zc,za] 108) Z)))) (C (B [zK,zl,zW,zf,zc,za] 91 (C (B [zm,zK,zl,zW,zc,za] 96 Z) Z)) (C (B [zm,zl,zW,zv,zc,za] 89 Z) Z)))) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6354 : Safe (S [zd,zl,zN,zf,zv,zc,za] 102) :=
  (B [zd,zl,zN,zf,zv,zc,za] 102 (C (B [zK,zd,zl,zN,zf,zc,za] 109 (C (B [zm,zK,zd,zl,zN,zc,za] 114 (C (B [zaT,zm,zK,zd,zl,zc,za] 119 (C (L [zp,zaT,zm,zK,zl,zc,za] 124) (C (L [zbR,zm,zK,zd,zl,zc,za] 120) Z))) (C (L [zbZ,zm,zK,zd,zl,zc,za] 121) (C (L [zp,zm,zK,zl,zN,zc,za] 119) Z)))) (C (L [zaT,zK,zd,zl,zf,zc,za] 114) (C (B [zh,zK,zl,zN,zf,zc,za] 110 (C (L [zaT,zh,zK,zl,zf,zc,za] 115) Z)) Z)))) (C (B [zm,zd,zl,zN,zv,zc,za] 107 (C (L [zaT,zm,zd,zl,zv,zc,za] 112) (C (B [zh,zm,zl,zN,zv,zc,za] 108 (C (L [zaR,zh,zm,zl,zN,zc,za] 119) (C (L [zaT,zh,zm,zl,zv,zc,za] 113) Z))) Z))) (C (B [zh,zl,zN,zf,zv,zc,za] 103 (C (L [zaT,zh,zl,zf,zv,zc,za] 108) Z)) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6353 : Safe (S [zl,zN,zf,zv,zc,za] 83) :=
  (B [zl,zN,zf,zv,zc,za] 83 (C ha6354 (C (B [zK,zl,zN,zf,zc,za] 90 (C (B [zm,zK,zl,zN,zc,za] 95 Z) Z)) (C (L [zm,zl,zN,zv,zc,za] 88) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6288 : Safe (S [zi,zN,zf,zv,zc,za] 82) :=
  (B [zi,zN,zf,zv,zc,za] 82 (C (B [zd,zi,zN,zf,zv,zc,za] 101 (C (B [zK,zd,zi,zN,zf,zc,za] 108 (C (B [zm,zK,zd,zi,zN,zc,za] 113 (C (B [zh,zm,zK,zi,zN,zc,za] 114 (C (L [zaT,zh,zm,zK,zi,zc,za] 119) Z)) Z)) (C (L [zh,zK,zi,zN,zf,zc,za] 109) Z))) (C (B [zm,zd,zi,zN,zv,zc,za] 106 (C (L [zh,zm,zi,zN,zv,zc,za] 107) Z)) (C (L [zh,zi,zN,zf,zv,zc,za] 102) Z)))) (C ha6298 (C (L [zK,zi,zN,zf,zc,za] 89) (C (L [zm,zi,zN,zv,zc,za] 87) (C ha6331 (C ha6353 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6378 : Safe (S [zd,zW,zf,ze,zv,zc,za] 97) :=
  (B [zd,zW,zf,ze,zv,zc,za] 97 (C (B [zK,zd,zW,zf,ze,zc,za] 104 (C (L [zq,zK,zd,zW,zf,zc,za] 111) (C (B [zm,zK,zd,zW,ze,zc,za] 109 (C (B [zq,zm,zK,zd,zW,zc,za] 116 (C (B [zh,zq,zm,zK,zW,zc,za] 117 (C (L [zz,zh,zm,zK,zW,zc,za] 118) Z)) (C (L [zz,zm,zK,zd,zW,zc,za] 117) Z))) (C (L [zh,zm,zK,zW,ze,zc,za] 110) Z))) (C (L [zh,zK,zW,zf,ze,zc,za] 105) Z)))) (C (L [zq,zd,zW,zf,zv,zc,za] 104) (C (B [zm,zd,zW,ze,zv,zc,za] 102 (C (L [zq,zm,zd,zW,zv,zc,za] 109) (C (L [zh,zm,zW,ze,zv,zc,za] 103) Z))) (C (L [zh,zW,zf,ze,zv,zc,za] 98) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6377 : Safe (S [zW,zf,ze,zv,zc,za] 78) :=
  (B [zW,zf,ze,zv,zc,za] 78 (C ha6378 (C (L [zK,zW,zf,ze,zc,za] 85) (C (L [zq,zW,zf,zv,zc,za] 85) (C (L [zm,zW,ze,zv,zc,za] 83) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6255 : Safe (S [zN,zf,ze,zv,zc,za] 77) :=
  (B [zN,zf,ze,zv,zc,za] 77 (C (B [zd,zN,zf,ze,zv,zc,za] 96 (C (B [zK,zd,zN,zf,ze,zc,za] 103 (C (L [zq,zK,zd,zN,zf,zc,za] 110) (C (L [zm,zK,zd,zN,ze,zc,za] 108) (C (L [zh,zK,zN,zf,ze,zc,za] 104) Z)))) (C (L [zq,zd,zN,zf,zv,zc,za] 103) (C (L [zm,zd,zN,ze,zv,zc,za] 101) (C (L [zh,zN,zf,ze,zv,zc,za] 97) Z))))) (C ha6264 (C (L [zK,zN,zf,ze,zc,za] 84) (C ha6288 (C (L [zq,zN,zf,zv,zc,za] 84) (C (L [zm,zN,ze,zv,zc,za] 82) (C ha6377 Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6398 : Safe (S [zaP,zf,ze,zc,za] 65) :=
  (B [zaP,zf,ze,zc,za] 65 (C (B [zd,zaP,zf,ze,zc,za] 84 (C (L [zq,zd,zaP,zf,zc,za] 91) (C (L [zm,zd,zaP,ze,zc,za] 89) (C (L [zbd,zd,zf,ze,zc,za] 85) (C (L [zh,zaP,zf,ze,zc,za] 85) Z))))) (C (B [zs,zaP,zf,ze] 68 (C (L [zd,zs,zaP,zf,ze] 87) (C (L [zq,zs,zaP,zf] 75) (C (L [zm,zs,zaP,ze] 73) (C (L [zbd,zs,zf,ze] 69) Z))))) (C (L [zq,zaP,zf,zc,za] 72) (C (L [zm,zaP,ze,zc,za] 70) (C (L [zbd,zf,ze,zc,za] 66) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6427 : Safe (S [zl,zs,zf,zv,31] 73) :=
  (B [zl,zs,zf,zv,31] 73 (C (B [zd,zl,zs,zf,zv,31] 92 (C (B [zK,zd,zl,zs,zf,31] 99 (C (B [zm,zK,zd,zl,zs,31] 104 (C (B [zh,zm,zK,zl,zs,31] 105 Z) Z)) (C (L [zh,zK,zl,zs,zf,31] 100) Z))) (C (L [zbg,zd,zl,zs,zf] 95) (C (B [zm,zd,zl,zs,zv,31] 97 (C (L [zbg,zm,zd,zl,zs] 100) (C (L [zh,zm,zl,zs,zv,31] 98) Z))) (C (L [zh,zl,zs,zf,zv,31] 93) Z))))) (C (L [zK,zl,zs,zf,31] 80) (C (L [zbg,zl,zs,zf] 76) (C (L [zm,zl,zs,zv,31] 78) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6418 : Safe (S [zs,zi,zf,zv,31] 72) :=
  (B [zs,zi,zf,zv,31] 72 (C (B [zd,zs,zi,zf,zv,31] 91 (C (L [zK,zd,zs,zi,zf,31] 98) (C (L [zbg,zd,zs,zi,zf] 94) (C (L [zm,zd,zs,zi,zv,31] 96) (C (L [zh,zs,zi,zf,zv,31] 92) Z))))) (C (L [zK,zs,zi,zf,31] 79) (C (L [zbg,zs,zi,zf] 75) (C (L [zm,zs,zi,zv,31] 77) (C ha6427 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6464 : Safe (S [zl,zs,zaP,zf] 74) :=
  (B [zl,zs,zaP,zf] 74 (C (B [zd,zl,zs,zaP,zf] 93 (C (B [zm,zd,zl,zs,zaP] 98 (C (L [zca,zm,zd,zl,zs] 103) (C (L [zp,zm,zl,zs,zaP] 103) Z))) (C (B [zbd,zd,zl,zs,zf] 94 (C (L [zp,zbd,zl,zs,zf] 99) Z)) (C (L [zh,zl,zs,zaP,zf] 94) Z)))) (C (L [zm,zl,zs,zaP] 79) (C (B [zbd,zl,zs,zf] 75 (C (B [zm,zbd,zl,zs] 80 (C (L [zbI,zm,zl,zs] 81) Z)) (C (L [zbI,zl,zs,zf] 76) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6453 : Safe (S [zs,zaP,zi,zf] 73) :=
  (B [zs,zaP,zi,zf] 73 (C (B [zd,zs,zaP,zi,zf] 92 (C (L [zm,zd,zs,zaP,zi] 97) (C (B [zbd,zd,zs,zi,zf] 93 (C (B [zm,zbd,zd,zs,zi] 98 (C (B [zh,zm,zbd,zs,zi] 99 Z) (C (L [zbI,zm,zd,zs,zi] 99) Z))) (C (L [zh,zbd,zs,zi,zf] 94) (C (L [zbI,zd,zs,zi,zf] 94) Z)))) (C (L [zh,zs,zaP,zi,zf] 93) Z)))) (C (L [zm,zs,zaP,zi] 78) (C ha6464 (C (L [zbd,zs,zi,zf] 74) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6480 : Safe (S [zd,zl,zaP,zf,zc,za] 90) :=
  (B [zd,zl,zaP,zf,zc,za] 90 (C (B [zm,zd,zl,zaP,zc,za] 95 (C (L [zh,zm,zl,zaP,zc,za] 96) Z)) (C (B [zbd,zd,zl,zf,zc,za] 91 (C (B [zm,zbd,zd,zl,zc,za] 96 (C (B [zh,zm,zbd,zl,zc,za] 97 (C (B [zbI,zh,zm,zl,zc,za] 98 Z) Z)) (C (B [zbI,zm,zd,zl,zc,za] 97 (C (B [zcw,zm,zd,zl,zc,za] 98 (C (L [zp,zcw,zm,zl,zc,za] 103) Z)) (C (L [zda,zm,zd,zl,zc,za] 100) Z))) Z))) (C (B [zh,zbd,zl,zf,zc,za] 92 (C (B [zbI,zh,zl,zf,zc,za] 93 (C (L [zcw,zh,zl,zf,zc,za] 94) Z)) Z)) (C (L [zbI,zd,zl,zf,zc,za] 92) Z)))) (C (L [zh,zl,zaP,zf,zc,za] 91) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6479 : Safe (S [zl,zaP,zf,zc,za] 71) :=
  (B [zl,zaP,zf,zc,za] 71 (C ha6480 (C (L [zm,zl,zaP,zc,za] 76) (C (B [zbd,zl,zf,zc,za] 72 (C (B [zm,zbd,zl,zc,za] 77 (C (L [zbI,zm,zl,zc,za] 78) Z)) (C (L [zbI,zl,zf,zc,za] 73) Z))) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6442 : Safe (S [zaP,zi,zf,zc,za] 70) :=
  (B [zaP,zi,zf,zc,za] 70 (C (B [zd,zaP,zi,zf,zc,za] 89 (C (L [zm,zd,zaP,zi,zc,za] 94) (C (B [zbd,zd,zi,zf,zc,za] 90 (C (B [zm,zbd,zd,zi,zc,za] 95 (C (B [zh,zm,zbd,zi,zc,za] 96 (C (L [zbI,zh,zm,zi,zc,za] 97) Z)) (C (L [zbI,zm,zd,zi,zc,za] 96) Z))) (C (L [zh,zbd,zi,zf,zc,za] 91) (C (L [zbI,zd,zi,zf,zc,za] 91) Z)))) (C (L [zh,zaP,zi,zf,zc,za] 90) Z)))) (C ha6453 (C (L [zm,zaP,zi,zc,za] 75) (C ha6479 (C (L [zbd,zi,zf,zc,za] 71) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6503 : Safe (S [zl,zf,zv,zc,za,31] 70) :=
  (B [zl,zf,zv,zc,za,31] 70 (C (B [zd,zl,zf,zv,zc,za,31] 89 (C (B [zK,zd,zl,zf,zc,za,31] 96 (C (B [zm,zK,zd,zl,zc,za,31] 101 (C (L [zh,zm,zK,zl,zc,za,31] 102) Z)) (C (L [zh,zK,zl,zf,zc,za,31] 97) Z))) (C (L [zbg,zd,zl,zf,zc,za] 92) (C (B [zm,zd,zl,zv,zc,za,31] 94 (C (L [zbg,zm,zd,zl,zc,za] 97) (C (L [zh,zm,zl,zv,zc,za,31] 95) Z))) (C (L [zh,zl,zf,zv,zc,za,31] 90) Z))))) (C (L [zK,zl,zf,zc,za,31] 77) (C (L [zbg,zl,zf,zc,za] 73) (C (L [zm,zl,zv,zc,za,31] 75) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6412 : Safe (S [zi,zf,zv,zc,za,31] 69) :=
  (B [zi,zf,zv,zc,za,31] 69 (C (B [zd,zi,zf,zv,zc,za,31] 88 (C (L [zK,zd,zi,zf,zc,za,31] 95) (C (L [zbg,zd,zi,zf,zc,za] 91) (C (L [zm,zd,zi,zv,zc,za,31] 93) (C (L [zh,zi,zf,zv,zc,za,31] 89) Z))))) (C ha6418 (C (L [zK,zi,zf,zc,za,31] 76) (C ha6442 (C (L [zm,zi,zv,zc,za,31] 74) (C ha6503 Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5654 : Safe (S [zf,ze,zv,zc,za,31] 64) :=
  (B [zf,ze,zv,zc,za,31] 64 (C ha5655 (C (L [zd,zf,ze,zv,zc,za,31] 83) (C ha6255 (C (L [zs,zf,ze,zv,31] 67) (C (L [zK,zf,ze,zc,za,31] 71) (C ha6398 (C ha6412 (C (L [zq,zf,zv,zc,za,31] 71) (C (L [zm,ze,zv,zc,za,31] 69) Z))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5632 : Safe (S [ze,zai,zv,zc,za,31] 62) :=
  (B [ze,zai,zv,zc,za,31] 62 (C (L [zb,ze,zai,zv,zc,za,31] 79) (C (B [zI,ze,zai,zv,zc,za] 73 (C (L [zb,zI,ze,zai,zv,zc,za] 90) (C (L [zi,zI,zai,zv,zc,za] 78) Z))) (C (L [zN,ze,zai,zv,zc,za] 75) (C ha5638 (C ha5654 (C (L [zi,zai,zv,zc,za,31] 67) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6543 : Safe (S [zaC,zb,zJ,zf,za] 77) :=
  (B [zaC,zb,zJ,zf,za] 77 (C (B [zd,zaC,zb,zJ,zf,za] 96 (C (B [zm,zd,zaC,zb,zJ,za] 101 (C (L [zk,zm,zd,zaC,zJ,za] 106) (C (L [zch,zm,zd,zb,zJ,za] 104) (C (B [zh,zm,zaC,zb,zJ,za] 102 (C (L [zk,zh,zm,zaC,zJ,za] 107) (C (B [zch,zh,zm,zb,zJ,za] 105 (C (L [zcj,zch,zh,zm,zb,za] 114) (C (L [zB,zch,zh,zm,zJ,za] 114) Z))) Z))) Z)))) (C (L [zk,zd,zaC,zJ,zf,za] 101) (C (L [zch,zd,zb,zJ,zf,za] 99) (C (L [zh,zaC,zb,zJ,zf,za] 97) Z))))) (C (L [zm,zaC,zb,zJ,za] 82) (C (L [zch,zb,zJ,zf,za] 80) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6540 : Safe (S [zb,zJ,zaj,zf,za] 74) :=
  (B [zb,zJ,zaj,zf,za] 74 (C (L [zd,zb,zJ,zaj,zf,za] 93) (C (L [zm,zb,zJ,zaj,za] 79) (C ha6543 Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6539 : Safe (S [zJ,zaj,zf,za] 57) :=
  (B [zJ,zaj,zf,za] 57 (C ha6540 (C (L [zd,zJ,zaj,zf,za] 76) (C (L [zaC,zJ,zf,za] 60) Z))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6534 : Safe (S [zaj,zf,zD,za] 54) :=
  (B [zaj,zf,zD,za] 54 (C (B [zb,zaj,zf,zD,za] 71 (C (L [zd,zb,zaj,zf,zD,za] 90) (C (L [zY,zb,zaj,zf,za] 76) (C (L [zaC,zb,zf,zD,za] 74) Z)))) (C ha6539 (C (L [zY,zaj,zf,za] 59) (C (L [zaC,zf,zD,za] 57) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6526 : Safe (S [zf,zD,zc,za,31] 52) :=
  (B [zf,zD,zc,za,31] 52 (C (L [zb,zf,zD,zc,za,31] 69) (C (B [zI,zf,zD,zc,za] 63 (C (L [zb,zI,zf,zD,zc,za] 80) (C (B [zJ,zI,zf,zc,za] 66 (C (L [zb,zJ,zI,zf,zc,za] 83) (C (L [zs,zJ,zI,zf] 69) Z))) Z))) (C (L [zN,zf,zD,zc,za] 65) (C ha6534 (C (B [zJ,zf,zc,za,31] 55 (C (L [zb,zJ,zf,zc,za,31] 72) (C (L [zN,zJ,zf,zc,za] 68) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6591 : Safe (S [zaT,zk,zd,zf,zo,zc,za] 112) :=
  (B [zaT,zk,zd,zf,zo,zc,za] 112 (C (B [zO,zaT,zk,zd,zf,zc,za] 121 (C (B [zp,zO,zaT,zk,zf,zc,za] 126 (C (B [zH,zp,zO,zaT,zf,zc,za] 129 (C (B [zcs,zH,zp,zO,zf,zc,za] 132 Z) (C (L [zdu,zH,zp,zO,zf,zc,za] 134) Z))) (C (L [zcs,zp,zO,zk,zf,zc,za] 129) Z))) (C (L [zH,zO,zaT,zd,zf,zc,za] 124) (C (B [zbR,zO,zk,zd,zf,zc,za] 122 (C (B [zp,zbR,zO,zk,zf,zc,za] 127 Z) (C (B [zH,zbR,zO,zd,zf,zc,za] 125 Z) Z))) (C (L [zcs,zO,zk,zd,zf,zc,za] 124) Z))))) (C (B [zp,zaT,zk,zf,zo,zc,za] 117 (C (B [zH,zp,zaT,zf,zo,zc,za] 120 (C (L [zcs,zH,zp,zf,zo,zc,za] 123) Z)) (C (L [zcs,zp,zk,zf,zo,zc,za] 120) Z))) (C (L [zH,zaT,zd,zf,zo,zc,za] 115) (C (B [zbR,zk,zd,zf,zo,zc,za] 113 (C (B [zp,zbR,zk,zf,zo,zc,za] 118 (C (B [zH,zp,zbR,zf,zo,zc,za] 121 (C (L [zbf,zH,zp,zbR,zf,zc,za] 134) Z)) Z)) (C (L [zH,zbR,zd,zf,zo,zc,za] 116) Z))) (C (L [zcs,zk,zd,zf,zo,zc,za] 115) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6584 : Safe (S [zk,zd,zN,zf,zo,zc,za] 107) :=
  (B [zk,zd,zN,zf,zo,zc,za] 107 (C (B [zO,zk,zd,zN,zf,zc,za] 116 (C (L [zbZ,zO,zk,zd,zf,zc,za] 123) (C (B [zp,zO,zk,zN,zf,zc,za] 121 (C (L [zbZ,zp,zO,zk,zf,zc,za] 128) (C (L [zH,zp,zO,zN,zf,zc,za] 124) Z))) (C (L [zH,zO,zd,zN,zf,zc,za] 119) Z)))) (C ha6591 (C (L [zbZ,zk,zd,zf,zo,zc,za] 114) (C (B [zp,zk,zN,zf,zo,zc,za] 112 (C (L [zbZ,zp,zk,zf,zo,zc,za] 119) (C (L [zH,zp,zN,zf,zo,zc,za] 115) Z))) (C (L [zH,zd,zN,zf,zo,zc,za] 110) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6582 : Safe (S [zd,zN,zb,zf,zo,zc,za] 102) :=
  (B [zd,zN,zb,zf,zo,zc,za] 102 (C (L [zO,zd,zN,zb,zf,zc,za] 111) (C ha6584 (C (B [zaT,zd,zb,zf,zo,zc,za] 107 (C (B [zO,zaT,zd,zb,zf,zc,za] 116 (C (L [zp,zO,zaT,zb,zf,zc,za] 121) (C (L [zbR,zO,zd,zb,zf,zc,za] 117) Z))) (C (L [zp,zaT,zb,zf,zo,zc,za] 112) (C (L [zbR,zd,zb,zf,zo,zc,za] 108) Z)))) (C (L [zp,zN,zb,zf,zo,zc,za] 107) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6581 : Safe (S [zN,zb,zf,zo,zc,za] 83) :=
  (B [zN,zb,zf,zo,zc,za] 83 (C ha6582 (C (B [zs,zN,zb,zf,zo] 86 (C (L [zO,zs,zN,zb,zf] 95) (C (L [zB,zs,zN,zf,zo] 95) (C (B [zaT,zs,zb,zf,zo] 91 (C (L [zbf,zaT,zs,zb,zf] 104) (C (L [zB,zaT,zs,zf,zo] 100) (C (B [zcs,zs,zb,zf,zo] 94 (C (L [zbf,zcs,zs,zb,zf] 107) (C (L [zB,zcs,zs,zf,zo] 103) Z))) (C (L [zdu,zs,zb,zf,zo] 96) Z))))) (C (L [zbZ,zs,zb,zf,zo] 93) Z))))) (C (B [zm,zN,zb,zo,zc,za] 88 (C (L [zO,zm,zN,zb,zc,za] 97) (C (L [zk,zm,zN,zo,zc,za] 93) (C (L [zaT,zm,zb,zo,zc,za] 93) Z)))) (C (L [zk,zN,zf,zo,zc,za] 88) (C (B [zW,zb,zf,zo,zc,za] 84 (C (L [zO,zW,zb,zf,zc,za] 93) (C (B [zk,zW,zf,zo,zc,za] 89 (C (B [zO,zk,zW,zf,zc,za] 98 (C (L [zH,zO,zW,zf,zc,za] 101) Z)) (C (L [zH,zW,zf,zo,zc,za] 92) Z))) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6648 : Safe (S [zs,zb,zf,zo,31] 73) :=
  (B [zs,zb,zf,zo,31] 73 (C (B [zd,zs,zb,zf,zo,31] 92 (C (B [zm,zd,zs,zb,zo,31] 97 (C (L [zO,zm,zd,zs,zb,31] 106) (C (L [zk,zm,zd,zs,zo,31] 102) (C (L [zbl,zm,zd,zs,zo] 98) (C (L [zp,zm,zs,zb,zo,31] 102) Z))))) (C (L [zk,zd,zs,zf,zo,31] 97) (C (B [zh,zs,zb,zf,zo,31] 93 (C (L [zO,zh,zs,zb,zf,31] 102) (C (L [zk,zh,zs,zf,zo,31] 98) (C (L [zbl,zh,zs,zf,zo] 94) Z)))) Z)))) (C (L [zm,zs,zb,zo,31] 78) Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6573 : Safe (S [zb,zf,zo,zc,za,31] 70) :=
  (B [zb,zf,zo,zc,za,31] 70 (C (B [zd,zb,zf,zo,zc,za,31] 89 (C (B [zm,zd,zb,zo,zc,za,31] 94 (C (L [zk,zm,zd,zo,zc,za,31] 99) (C (B [zh,zm,zb,zo,zc,za,31] 95 (C (L [zk,zh,zm,zo,zc,za,31] 100) Z)) Z))) (C (B [zh,zb,zf,zo,zc,za,31] 90 (C (L [zk,zh,zf,zo,zc,za,31] 95) Z)) Z))) (C ha6581 (C ha6648 (C (L [zm,zb,zo,zc,za,31] 75) Z)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6572 : Safe (S [zf,zo,zc,za,31] 53) :=
  (B [zf,zo,zc,za,31] 53 (C ha6573 (C (L [zd,zf,zo,zc,za,31] 72) (C (B [zN,zf,zo,zc,za] 66 (C (L [zd,zN,zf,zo,zc,za] 85) (C (L [zs,zN,zf,zo] 69) (C (L [zm,zN,zo,zc,za] 71) (C (B [zW,zf,zo,zc,za] 67 (C (B [zd,zW,zf,zo,zc,za] 86 (C (L [zm,zd,zW,zo,zc,za] 91) (C (L [zh,zW,zf,zo,zc,za] 87) Z))) (C (L [zm,zW,zo,zc,za] 72) Z))) Z))))) (C (L [zs,zf,zo,31] 56) (C (L [zm,zo,zc,za,31] 58) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6565 : Safe (S [zo,zai,zc,za,31] 51) :=
  (B [zo,zai,zc,za,31] 51 (C (L [zb,zo,zai,zc,za,31] 68) (C (L [zI,zo,zai,zc,za] 62) (C (L [zN,zo,zai,zc,za] 64) (C (B [zaj,zo,zai,za] 53 (C (L [zb,zaj,zo,zai,za] 70) (C (L [zaC,zo,zai,za] 56) Z))) (C ha6572 Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6522 : Safe (S [zD,zai,zc,za,31] 50) :=
  (B [zD,zai,zc,za,31] 50 (C (L [zb,zD,zai,zc,za,31] 67) (C (L [zI,zD,zai,zc,za] 61) (C (L [zaj,zD,zai,za] 52) (C ha6526 (C ha6565 (C (L [zJ,zai,zc,za,31] 53) Z)))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha5631 : Safe (S [zai,zv,zc,za,31] 49) :=
  (B [zai,zv,zc,za,31] 49 (C ha5632 (C (L [zI,zai,zv,zc,za] 60) (C (L [zaj,zai,zv,za] 51) (C ha6522 (C (B [zf,zv,zc,za,31] 51 (C (L [zI,zf,zv,zc,za] 62) (C (L [zaj,zf,zv,za] 53) Z))) Z))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4939 : Safe (S [zv,zc,za,3,31] 38) :=
  (B [zv,zc,za,3,31] 38 (C ha4940 (C ha5631 (C (L [zaM,zv,zc,za] 45) (C (L [zaA,zv,zc,31] 44) (C (L [zaj,zv,za,3] 40) (C (L [zax,zv,za,31] 42) (C (B [zD,zc,za,3,31] 39 (C (L [zaA,zD,zc,31] 45) (C (L [zaj,zD,za,3] 41) (C (B [zax,zD,za,31] 43 (C (L [zI,zax,zD,za] 54) (C (L [zo,zax,za,31] 44) Z))) (C (L [zba,zD,za,31] 45) (C (L [zo,zc,za,3,31] 40) Z)))))) Z))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4294 : Safe (S [zw,zc,za,3,31] 37) :=
  (B [zw,zc,za,3,31] 37 (C (B [ze,zw,zc,za,3,31] 50 (C (L [zaM,ze,zw,zc,za] 57) (C (L [zaA,ze,zw,zc,31] 56) (C (L [zaj,ze,zw,za,3] 52) (C (L [zax,ze,zw,za,31] 54) (C (B [zg,zw,zc,za,3,31] 51 (C (L [zaA,zg,zw,zc,31] 57) (C (L [zaj,zg,zw,za,3] 53) Z))) Z)))))) (C ha4303 (C ha4757 (C (L [zaM,zw,zc,za] 44) (C ha4772 (C ha4911 (C (L [zax,zw,za,31] 41) (C ha4939 Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha4057 : Safe (S [zP,zc,za,3,31] 36) :=
  (B [zP,zc,za,3,31] 36 (C (L [ze,zP,zc,za,3,31] 49) (C ha4059 (C (L [zai,zP,zc,za,31] 47) (C (L [zaM,zP,zc,za] 43) (C (L [zT,zP,zc,31] 39) (C ha4153 (C (L [zax,zP,za,31] 40) (C ha4294 Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1525 : Safe (S [zj,zc,za,3,31] 34) :=
  (B [zj,zc,za,3,31] 34 (C (L [ze,zj,zc,za,3,31] 47) (C ha1527 (C (B [zr,zj,zc,za,3] 41 (C (L [ze,zr,zj,zc,za,3] 54) (C (L [zai,zr,zj,zc,za] 52) (C (L [zT,zr,zj,zc] 44) (C (L [zE,zj,zc,za,3] 42) Z))))) (C (L [zai,zj,zc,za,31] 45) (C ha1793 (C ha2147 (C (L [zT,zj,zc,31] 37) (C ha2265 (C (L [zZ,zj,za,31] 36) (C ha4057 (C (L [zav,zc,za,31] 35) Z))))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha1517 : Safe (S [zc,za,3,3,31] 27) :=
  (B [zc,za,3,3,31] 27 (C (B [991,zc,za,3,3] 32 (C (L [zbx,991,zc,za] 39) (C (B [zn,991,za,3,3] 34 (C (L [zai,zn,991,za,3] 45) (C (L [zbx,zn,991,za] 41) (C (L [zT,zn,991,3] 37) Z)))) (C (L [zZ,991,za,3] 34) Z)))) (C ha1525 (C (B [zS,zc,za,3] 30 (C (B [zn,zS,za,3] 32 (C (L [zai,zn,zS,za] 43) (C (L [zT,zn,zS] 35) (C (L [zac,zn,za,3] 34) (C (L [zew,zn,za] 33) Z))))) (C (L [zZ,zS,za] 32) (C (L [zac,zc,za,3] 32) Z)))) (C (L [zaF,zc,za,3] 31) (C (L [zbx,zc,za,31] 34) (C (L [557,zc,za] 28) (C (B [zn,za,3,3,31] 29 (C (L [zr,zn,za,3,3] 36) (C (L [zaF,zn,za,3] 33) (C (L [zbx,zn,za,31] 36) Z)))) (C (L [zZ,za,3,31] 29) Z)))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha3 : Safe (S [za,3,3,3,31,47] 26) :=
  (B [za,3,3,3,31,47] 26 (C (B [751,za,3,3,3,31] 30 (C (L [991,751,za,3,3,3] 35) (C (L [zaF,751,za,3,3] 34) (C (L [zbx,751,za,3,31] 37) (C (L [863,751,za,31] 35) Z))))) (C (L [991,za,3,3,3,47] 31) (C ha10 (C ha1517 (C (B [563,za,3,3,31] 28 (C (L [991,563,za,3,3] 33) (C (L [zS,563,za,3] 31) (C (L [zaF,563,za,3] 32) (C (L [zbx,563,za,31] 35) (C (L [zaa,za,3,3,31] 30) Z)))))) (C (L [zS,za,3,3,47] 29) (C (L [zaF,za,3,3,47] 30) (C (L [zbx,za,3,31,47] 33) (C (L [557,za,3,47] 27) (C (L [431,za,31,47] 30) (C (L [863,za,31,47] 31) Z))))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha6730 : Safe (S [zc,3,3,3,31] 21) :=
  (B [zc,3,3,3,31] 21 (C (L [991,zc,3,3,3] 26) (C (B [zj,zc,3,3,31] 28 (C (L [991,zj,zc,3,3] 33) (C (L [zS,zj,zc,3] 31) (C (L [zaF,zj,zc,3] 32) (C (L [zbx,zj,zc,31] 35) (C (L [557,zj,zc] 29) (C (L [zn,zj,3,3,31] 30) (C (L [zP,zc,3,3,31] 30) Z)))))))) (C (L [zS,zc,3,3] 24) (C (L [zaF,zc,3,3] 25) (C (L [zbx,zc,3,31] 28) (C (L [557,zc,3] 22) (C (L [431,zc,31] 25) (C (L [863,zc,31] 26) (C (L [zn,3,3,3,31] 23) Z))))))))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem ha0 : Safe (⟨[3,3,3,3,31,47],20,191⟩) :=
  (R (⟨[3,3,3,3,31,47],20,191⟩) (C (L [751,3,3,3,3,31] 24) (C (L [991,3,3,3,3,47] 25) (C ha3 (C (B [zj,3,3,3,31,47] 27 (C (L [751,zj,3,3,3,31] 31) (C (L [991,zj,3,3,3,47] 32) (C (L [563,zj,3,3,31] 29) (C (L [zS,zj,3,3,47] 30) (C (L [zaF,zj,3,3,47] 31) (C (L [zbx,zj,3,31,47] 34) (C (L [557,zj,3,47] 28) (C (L [431,zj,31,47] 31) (C (L [863,zj,31,47] 32) (C (L [zP,3,3,3,31,47] 29) Z))))))))))) (C ha6730 (C (L [563,3,3,3,31] 22) (C (L [zS,3,3,3,47] 23) (C (L [zbx,3,3,31,47] 27) (C (L [557,3,3,47] 21) (C (L [431,3,31,47] 24) (C (L [863,3,31,47] 25) (C (L [647,31,47] 23) Z)))))))))))))
theorem no107 : Safe (⟨[3,3,3,3,31,47],20,191⟩) := ha0
end Force127

/- The support witness, erasure identity, and initial coefficient estimate
are from W20's companion proof for the forced prime 383. -/
namespace Force127

open scoped BigOperators
open FleetCertificate

def stateNo107 : State := ⟨[3,3,3,3,31,47],20,191⟩
def stateWith107 : State := ⟨[3,31,47,107],22,281⟩

private def forbidden : Finset ℕ := {5,7,11,19,23,29,41,79}

private theorem forbidden_spec : ∀ q ∈ forbidden, q.Prime ∧ q < 107 ∧ ¬ q ∣ 2 ∧ ¬ q ∣ 1062153 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem range_spec : ∀ r : Fin 191, r.val.Prime → 107 ≤ r.val →
    r.val = 107 ∨ r.val = 127 ∨ ∃ q ∈ forbidden, q ∣ r.val+1 := by
  decide +kernel

private theorem gap (p : ℕ) (R : Finset ℕ) (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2^p+1)*(∏ r ∈ R, (r+1)) = 2^(p-20)*1062153*(∏ r ∈ R, r))
    (h107 : 107 ∉ R) (h127 : 127 ∉ R) : ∀ r ∈ R, 191 ≤ r := by
  intro r hr
  by_contra! small
  rcases range_spec ⟨r,small⟩ (primes r hr).1 (primes r hr).2 with eq | eq | ⟨q,hq,hd⟩
  · exact h107 (eq ▸ hr)
  · exact h127 (eq ▸ hr)
  · obtain ⟨qp,ql,q2,qc⟩ := forbidden_spec q hq
    have mem := FleetFiniteExclusions.prime_factor_succ_mem p R
      (fun s hs => (primes s hs).1) balance hr qp q2 qc hd
    exact (Nat.not_le_of_lt ql) (primes q mem).2

theorem solution_of_exclusions
    (left : ¬ Counterexample stateNo107) (right : ¬ Counterexample stateWith107) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro p pp big pm R primes balance
  have large : 20000 < p := (show 20000 < 2 ^ 200 by norm_num).trans_le big
  have regular : ∀ r ∈ R, r.Prime ∧ 2 < r ∧ ¬ r ∣ 1062153 := by
    intro r hr
    have rp := (primes r hr).1
    have lower := (primes r hr).2
    refine ⟨rp, by omega, ?_⟩
    intro divisor
    change r ∣ 3 ^ 6 * 31 * 47 at divisor
    rcases rp.dvd_mul.mp divisor with h | h
    · rcases rp.dvd_mul.mp h with h | h
      · have bound := Nat.le_of_dvd (by decide : 0 < 3) (rp.dvd_of_dvd_pow h)
        omega
      · have bound := Nat.le_of_dvd (by decide : 0 < 31) h
        omega
    · have bound := Nat.le_of_dvd (by decide : 0 < 47) h
      omega
  have unique :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.unique_parent
      regular (by decide : 0 < 1062153) (by positivity : 0 < 2 ^ p + 1) balance
  obtain ⟨⟨z, member, _seed_divisor, order, residue, _class⟩, _second⟩ :=
    ResidualRoots.window_support p R pp large pm (fun r hr => (primes r hr).1) balance
  have order_lower := Nat.le_of_dvd
    (Nat.sub_pos_of_lt (primes z member).1.one_lt) order
  have seed_large : FleetCertificate.huge ≤ z := by
    change 2 ^ 200 ≤ z
    omega
  have odd := pp.odd_of_ne_two (by omega)
  have seed : 3 ∣ 2 ^ p + 1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have reserve : 3 ∣ z + 1 := by omega
  have member127 : 127 ∈ R := by
    by_contra h127
    by_cases h107 : 107 ∈ R
    · have reduced := FleetResidualStep.erase_balance p 20 2 27 39339 107 R
        (by decide) (by omega) h107 (by decide) balance
      change (2^p+1)*(∏ r ∈ R.erase 107, (r+1)) =
        2^(p-22)*4209273*(∏ r ∈ R.erase 107,r) at reduced
      have bound := FleetInitialSupport.member_lower_of_coefficient p 22 4209273 281
        (R.erase 107) (by omega) (fun r hr => (primes r (Finset.mem_of_mem_erase hr)).1.pos)
        reduced (by intro r hr; norm_num; omega)
      have zne : z ≠ 107 := by
        have cut : 107 < FleetCertificate.huge := by norm_num [FleetCertificate.huge]
        omega
      apply right
      refine ⟨{
        p := p, support := R.erase 107, reserved := z, p_prime := pp, p_large := big
        exponent_small := by norm_num [stateWith107, FleetCertificate.huge]
        lower_large := by decide
        token_primes := by norm_num [stateWith107]
        support_primes := fun r hr => ⟨(primes r (Finset.mem_of_mem_erase hr)).1, bound r hr⟩
        reserved_mem := Finset.mem_erase.mpr ⟨zne,member⟩, reserved_large := seed_large
        seed_three := seed, reserve_three := reserve
        unique_parent := fun r hr i hi j hj => unique r (Finset.mem_of_mem_erase hr)
          i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
        balance := reduced }⟩
    · apply left
      exact ⟨{
        p := p, support := R, reserved := z, p_prime := pp, p_large := big
        exponent_small := by norm_num [stateNo107, FleetCertificate.huge]
        lower_large := by decide
        token_primes := by norm_num [stateNo107]
        support_primes := fun r hr => ⟨(primes r hr).1, gap p R primes balance h107 h127 r hr⟩
        reserved_mem := member, reserved_large := seed_large
        seed_three := seed, reserve_three := reserve, unique_parent := unique
        balance := balance }⟩
  have reduced := FleetInitialSupport.balance_after127 p R (by omega) member127 balance
  have bound := FleetInitialSupport.member_lower_of_coefficient p 27 134893431 199
    (R.erase 127) (by omega) (fun r hr => (primes r (Finset.mem_of_mem_erase hr)).1.pos)
    reduced (by intro r hr; norm_num; omega)
  exact ⟨member127, fun r hr hne => bound r (Finset.mem_erase.mpr ⟨hne,hr⟩)⟩

end Force127

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 :=
  Force127.solution_of_exclusions Force127.no107 Force127.with107
