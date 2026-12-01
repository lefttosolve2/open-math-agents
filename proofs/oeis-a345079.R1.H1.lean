import OMAReductions.R_oeis_a345079_R1

-- Step oeis-a345079.R1.H1: hypothesis H1 of reduction oeis-a345079.R1
-- Credit: @vadimloginov
-- H1 := ∀ k : ℕ, k ≤ 4 → ∃ n : ℕ, 1 ≤ n ∧ a n = (k : ℤ)

/-! Witnesses: spreads 0, 1, 2, 3, 4 at n = 2, 4, 1, 105, 330.
Polynomials are coefficient lists (`ofL`); list multiplication and `expand` are bridged to `ℤ[X]`, and
`expand p Φ_n = Φ_{np} * Φ_n` (p prime, p ∤ n) pins down Φ_15, Φ_105, Φ_165, Φ_330 by cancellation. -/

open Polynomial

namespace OMA.P_oeis_a345079_R1_H1

/-- The polynomial with coefficient list `l` (constant term first). -/
noncomputable def ofL : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * ofL l

theorem coeff_ofL : ∀ (l : List ℤ) (k : ℕ), (ofL l).coeff k = l.getD k 0
  | [], k => by simp [ofL]
  | a :: l, 0 => by simp [ofL]
  | a :: l, k + 1 => by
    simp only [ofL, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, List.getD_cons_succ, coeff_ofL l k]

def ladd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: ladd l m

theorem ofL_ladd : ∀ l m : List ℤ, ofL (ladd l m) = ofL l + ofL m
  | [], m => by simp [ladd, ofL]
  | a :: l, [] => by simp [ladd, ofL]
  | a :: l, b :: m => by simp only [ladd, ofL, ofL_ladd l m, C_add]; ring

def lsmul (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: l => (c * a) :: lsmul c l

theorem ofL_lsmul (c : ℤ) : ∀ l : List ℤ, ofL (lsmul c l) = C c * ofL l
  | [] => by simp [lsmul, ofL]
  | a :: l => by simp only [lsmul, ofL, ofL_lsmul c l, C_mul]; ring

def lmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => ladd (lsmul a m) (0 :: lmul l m)

theorem ofL_lmul : ∀ l m : List ℤ, ofL (lmul l m) = ofL l * ofL m
  | [], m => by simp [lmul, ofL]
  | a :: l, m => by simp only [lmul, ofL_ladd, ofL_lsmul, ofL, ofL_lmul l m, C_0]; ring

def lexp (p : ℕ) : List ℤ → List ℤ
  | [] => []
  | a :: l => a :: (List.replicate (p - 1) 0 ++ lexp p l)

theorem ofL_rep (r : List ℤ) : ∀ m : ℕ, ofL (List.replicate m 0 ++ r) = X ^ m * ofL r
  | 0 => by simp
  | m + 1 => by simp only [List.replicate_succ, List.cons_append, ofL, ofL_rep r m, C_0]; ring

theorem ofL_lexp (q : ℕ) : ∀ l : List ℤ, expand ℤ (q + 1) (ofL l) = ofL (lexp (q + 1) l)
  | [] => by simp [ofL, lexp]
  | a :: l => by
    simp only [ofL, lexp, map_add, map_mul, expand_C, expand_X, ofL_lexp q l, ofL_rep,
      Nat.add_sub_cancel]
    ring

def leq (a b : List ℤ) : Bool :=
  (List.range (max a.length b.length)).all (fun i => a.getD i 0 == b.getD i 0)

theorem ofL_eq_of_leq (a b : List ℤ) (h : leq a b = true) : ofL a = ofL b := by
  ext k
  rw [coeff_ofL, coeff_ofL]
  by_cases hk : k < max a.length b.length
  · simp only [leq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h k hk
  · rw [List.getD_eq_default, List.getD_eq_default] <;> omega

theorem cyc_step (p n m : ℕ) (hp : p.Prime) (hd : ¬ p ∣ n) (hm : n * p = m) (L M : List ℤ)
    (hM : cyclotomic n ℤ = ofL M) (h : leq (lmul L M) (lexp p M) = true) :
    cyclotomic m ℤ = ofL L := by
  have e := cyclotomic_expand_eq_cyclotomic_mul hp hd ℤ
  rw [hm, hM] at e
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [ofL_lexp, ← ofL_eq_of_leq _ _ h, ofL_lmul] at e
  have hne : ofL M ≠ 0 := hM ▸ cyclotomic_ne_zero n ℤ
  exact mul_right_cancel₀ hne e.symm

theorem sup'_cg {s t : Finset ℕ} (hs : s.Nonempty) (ht : t.Nonempty) {f g : ℕ → ℤ} (hst : s = t)
    (hfg : ∀ x, f x = g x) : s.sup' hs f = t.sup' ht g := by
  subst hst
  obtain rfl : f = g := funext hfg
  rfl

theorem inf'_cg {s t : Finset ℕ} (hs : s.Nonempty) (ht : t.Nonempty) {f g : ℕ → ℤ} (hst : s = t)
    (hfg : ∀ x, f x = g x) : s.inf' hs f = t.inf' ht g := by
  subst hst
  obtain rfl : f = g := funext hfg
  rfl

theorem spread (n : ℕ) (L : List ℤ) (hL : cyclotomic n ℤ = ofL L) (d : ℕ) (hd : n.totient = d)
    (v : ℤ) (h : (Finset.range (d + 1)).sup' Finset.nonempty_range_add_one (fun k => L.getD k 0) -
      (Finset.range (d + 1)).inf' Finset.nonempty_range_add_one (fun k => L.getD k 0) = v) :
    OMA.S_oeis_a345079.a n = v := by
  unfold OMA.S_oeis_a345079.a
  have hdeg : (cyclotomic n ℤ).natDegree = d := by rw [natDegree_cyclotomic, hd]
  have hc : ∀ x, (cyclotomic n ℤ).coeff x = L.getD x 0 := fun x => by rw [hL, coeff_ofL]
  rw [← h]
  exact congrArg₂ (· - ·) (sup'_cg _ _ (by rw [hdeg]) hc) (inf'_cg _ _ (by rw [hdeg]) hc)

theorem c3 : cyclotomic 3 ℤ = ofL [1, 1, 1] := by
  rw [cyclotomic_three]; simp [ofL]; ring

def L15 : List ℤ := [1, -1, 0, 1, -1, 1, 0, -1, 1]

def L105 : List ℤ := [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1]

def L165 : List ℤ := [1, 1, 1, 0, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 1, 2, 2, 1, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 1, 2, 2, 2, 1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 1, 2, 2, 2, 1, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 1, 2, 2, 1, 0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 1, 1, 1]

def L330 : List ℤ := [1, -1, 1, 0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, -1, 2, -2, 1, 0, -1, 1, -1, 0, 0, 0, -1, 1, -1, 0, 1, -2, 2, -2, 1, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 2, -2, 1, 0, -1, 1, -1, 0, 0, 0, -1, 1, -1, 0, 1, -2, 2, -1, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0, 0, 1, -1, 1]

theorem k15 : leq (lmul L15 [1, 1, 1]) (lexp 5 [1, 1, 1]) = true := by decide +kernel

theorem k105 : leq (lmul L105 L15) (lexp 7 L15) = true := by decide +kernel

theorem k165 : leq (lmul L165 L15) (lexp 11 L15) = true := by decide +kernel

theorem k330 : leq (lmul L330 L165) (lexp 2 L165) = true := by decide +kernel

theorem c15 : cyclotomic 15 ℤ = ofL L15 :=
  cyc_step 5 3 15 (by norm_num) (by norm_num) rfl _ _ c3 k15

theorem c105 : cyclotomic 105 ℤ = ofL L105 :=
  cyc_step 7 15 105 (by norm_num) (by norm_num) rfl _ _ c15 k105

theorem c165 : cyclotomic 165 ℤ = ofL L165 :=
  cyc_step 11 15 165 (by norm_num) (by norm_num) rfl _ _ c15 k165

theorem c330 : cyclotomic 330 ℤ = ofL L330 :=
  cyc_step 2 165 330 (by norm_num) (by norm_num) rfl _ _ c165 k330

theorem c1 : cyclotomic 1 ℤ = ofL [-1, 1] := by
  rw [cyclotomic_one]; simp [ofL]; ring

theorem c2 : cyclotomic 2 ℤ = ofL [1, 1] := by
  rw [cyclotomic_two]; simp [ofL]; ring

theorem c4 : cyclotomic 4 ℤ = ofL [1, 0, 1] := by
  have e := cyclotomic_expand_eq_cyclotomic (p := 2) (n := 2) Nat.prime_two dvd_rfl ℤ
  rw [c2, ofL_lexp 1] at e
  rw [show (4 : ℕ) = 2 * 2 from rfl, ← e]
  exact ofL_eq_of_leq _ _ (by decide +kernel)

theorem t1 : Nat.totient 1 = 1 := by decide +kernel
theorem t2 : Nat.totient 2 = 1 := by decide +kernel
theorem t4 : Nat.totient 4 = 2 := by decide +kernel
theorem t105 : Nat.totient 105 = 48 := by decide +kernel
theorem t330 : Nat.totient 330 = 80 := by decide +kernel

theorem s1 : (Finset.range (1 + 1)).sup' Finset.nonempty_range_add_one (fun k => ([-1, 1] : List ℤ).getD k 0) -
    (Finset.range (1 + 1)).inf' Finset.nonempty_range_add_one (fun k => ([-1, 1] : List ℤ).getD k 0) = 2 := by
  decide +kernel
theorem s2 : (Finset.range (1 + 1)).sup' Finset.nonempty_range_add_one (fun k => ([1, 1] : List ℤ).getD k 0) -
    (Finset.range (1 + 1)).inf' Finset.nonempty_range_add_one (fun k => ([1, 1] : List ℤ).getD k 0) = 0 := by
  decide +kernel
theorem s4 : (Finset.range (2 + 1)).sup' Finset.nonempty_range_add_one (fun k => ([1, 0, 1] : List ℤ).getD k 0) -
    (Finset.range (2 + 1)).inf' Finset.nonempty_range_add_one (fun k => ([1, 0, 1] : List ℤ).getD k 0) = 1 := by
  decide +kernel
theorem s105 : (Finset.range (48 + 1)).sup' Finset.nonempty_range_add_one (fun k => L105.getD k 0) -
    (Finset.range (48 + 1)).inf' Finset.nonempty_range_add_one (fun k => L105.getD k 0) = 3 := by
  decide +kernel
theorem s330 : (Finset.range (80 + 1)).sup' Finset.nonempty_range_add_one (fun k => L330.getD k 0) -
    (Finset.range (80 + 1)).inf' Finset.nonempty_range_add_one (fun k => L330.getD k 0) = 4 := by
  decide +kernel

end OMA.P_oeis_a345079_R1_H1

open OMA.P_oeis_a345079_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a345079_R1.H1 := by
  intro k hk
  interval_cases k
  · exact ⟨2, by norm_num, (spread 2 _ c2 1 t2 0 s2).trans (by norm_num)⟩
  · exact ⟨4, by norm_num, (spread 4 _ c4 2 t4 1 s4).trans (by norm_num)⟩
  · exact ⟨1, le_rfl, (spread 1 _ c1 1 t1 2 s1).trans (by norm_num)⟩
  · exact ⟨105, by norm_num, (spread 105 _ c105 48 t105 3 s105).trans (by norm_num)⟩
  · exact ⟨330, by norm_num, (spread 330 _ c330 80 t330 4 s330).trans (by norm_num)⟩
