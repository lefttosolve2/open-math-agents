import OMAReductions.R_oeis_a072217_R1

-- Step oeis-a072217.R1.H3
/-! Kernel evaluation of the five reverse-and-add trajectories (all values stay below `10 ^ 40`; the
largest is `4668731596684224866951378664`). `step` is replaced by a structurally recursive copy built from
a fuel-bounded digit function (equal to `Nat.digits 10` below `10 ^ fuel`) and a list evaluator (equal to
`Nat.ofDigits 10`); the copy agrees with `step` along each trajectory. -/
namespace OMA.P_oeis_a072217_R1_H3

/-- Decimal digits with explicit fuel (structural recursion, evaluable by the kernel). -/
def digF : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 10) :: digF fuel (n / 10)

theorem digF_eq_digits : ∀ fuel n : ℕ, n < 10 ^ fuel → digF fuel n = Nat.digits 10 n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [digF]
  | succ fuel ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [digF]
    · have hlt : n / 10 < 10 ^ fuel := by
        rw [pow_succ] at hn
        omega
      rw [digF, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih (n / 10) hlt]

/-- Base-10 value of a little-endian digit list. -/
def ofD : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * ofD t

theorem ofD_eq : ∀ l : List ℕ, ofD l = Nat.ofDigits 10 l := by
  intro l
  induction l with
  | nil => rfl
  | cons h t ih => rw [ofD, Nat.ofDigits_cons, ih]

/-- The computable reverse-and-add step. -/
def stepC (m : ℕ) : ℕ := m + ofD (digF 40 m).reverse

/-- The computable palindrome test. -/
def palC (m : ℕ) : Prop := (digF 40 m).reverse = digF 40 m

instance : DecidablePred palC := fun m => inferInstanceAs (Decidable ((digF 40 m).reverse = digF 40 m))

theorem step_eq (m : ℕ) (hm : m < 10 ^ 40) : OMA.S_oeis_a072217.step m = stepC m := by
  unfold OMA.S_oeis_a072217.step stepC
  rw [digF_eq_digits 40 m hm, ofD_eq]

theorem iter_eq (N : ℕ) : ∀ j, (∀ i < j, stepC^[i] N < 10 ^ 40) →
    OMA.S_oeis_a072217.step^[j] N = stepC^[j] N := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun i hi => h i (by omega))]
    exact step_eq _ (h j (by omega))

theorem takes_of (N k : ℕ) (h1 : 1 ≤ k) (hb : ∀ i ≤ k, stepC^[i] N < 10 ^ 40)
    (hp : palC (stepC^[k] N)) (hn : ∀ j ∈ Finset.Ico 1 k, ¬ palC (stepC^[j] N)) :
    OMA.S_oeis_a072217.TakesSteps N k := by
  refine ⟨h1, ?_, ?_⟩
  · unfold OMA.S_oeis_a072217.IsPal
    rw [iter_eq N k (fun i hi => hb i hi.le), ← digF_eq_digits 40 _ (hb k le_rfl)]
    exact hp
  · intro j hj1 hjk hpal
    unfold OMA.S_oeis_a072217.IsPal at hpal
    rw [iter_eq N j (fun i hi => hb i (by omega)), ← digF_eq_digits 40 _ (hb j hjk.le)] at hpal
    exact hn j (Finset.mem_Ico.mpr ⟨hj1, hjk⟩) hpal

end OMA.P_oeis_a072217_R1_H3

theorem OMA.solution : OMA.R_oeis_a072217_R1.H3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply OMA.P_oeis_a072217_R1_H3.takes_of <;> decide +kernel
