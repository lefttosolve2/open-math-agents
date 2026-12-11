import OMAStatements.S_mo_180458
import Mathlib

-- Problem: mo-180458
-- Upstream: https://mathoverflow.net/questions/180458
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_180458
open OMA.S_mo_180458

abbrev Seq := ℕ → ℚ
abbrev Oper := List Seq

theorem zero_const : constPoly 0 = (0 : Seq) := by
  funext k
  simp [constPoly]

theorem add_def (f g : Seq) : polyAdd f g = f + g := rfl

theorem fold_sum {α : Type*} {β : Type*} [AddCommMonoid β]
    (l : List α) (f : α → β) (a : β) :
    l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [ih, add_assoc]

theorem mul_sum (f g : Seq) (k : ℕ) :
    polyMul f g k = ∑ i ∈ Finset.range (k+1), f i * g (k-i) := by
  rw [polyMul, fold_sum, zero_add, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem mul_zero_left (f : Seq) : polyMul 0 f = 0 := by
  funext k
  simp [mul_sum]

theorem mul_zero_right (f : Seq) : polyMul f 0 = 0 := by
  funext k
  simp [mul_sum]

theorem mul_add_left (f g h : Seq) :
    polyMul (f+g) h = polyMul f h + polyMul g h := by
  funext k
  simp [mul_sum, add_mul, Finset.sum_add_distrib]

theorem mul_monom (n : ℕ) (c : ℚ) (f : Seq) (k : ℕ) :
    polyMul (monomPoly n c) f k = if n ≤ k then c * f (k-n) else 0 := by
  rw [mul_sum]
  by_cases hn : n ≤ k
  · rw [if_pos hn, Finset.sum_eq_single n]
    · simp [monomPoly]
    · intro b hb hb'
      simp [monomPoly, hb']
    · intro hn'
      exact (hn' (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro b hb
    have : b ≠ n := by
      have := Finset.mem_range.mp hb
      omega
    simp [monomPoly, this]

theorem mul_const_left (c : ℚ) (f : Seq) (k : ℕ) :
    polyMul (constPoly c) f k = c * f k := by
  change polyMul (monomPoly 0 c) f k = c * f k
  simpa using mul_monom 0 c f k

theorem mul_const_right (c : ℚ) (f : Seq) (k : ℕ) :
    polyMul f (constPoly c) k = f k * c := by
  rw [mul_sum, Finset.sum_eq_single k]
  · simp [constPoly]
  · intro b hb hb'
    have : k - b ≠ 0 := by
      have := Finset.mem_range.mp hb
      omega
    simp [constPoly, this]
  · simp

theorem deriv_zero : polyDeriv 0 = 0 := by
  funext k
  simp [polyDeriv]

def cf (P : Oper) (j : ℕ) : Seq := P.getD j 0

theorem cf_nil (j : ℕ) : cf [] j = 0 := by cases j <;> rfl
theorem cf_cons_zero (a : Seq) (P : Oper) : cf (a::P) 0 = a := rfl
theorem cf_cons_succ (a : Seq) (P : Oper) (j : ℕ) :
    cf (a::P) (j+1) = cf P j := rfl

theorem cf_add (P Q : Oper) (j : ℕ) :
    cf (opAdd P Q) j = cf P j + cf Q j := by
  induction P generalizing Q j with
  | nil => simp [opAdd, cf_nil]
  | cons a P ih =>
    cases Q with
    | nil => simp [opAdd, cf_nil]
    | cons b Q =>
      cases j with
      | zero => rfl
      | succ j => exact ih Q j

theorem cf_neg (P : Oper) (j : ℕ) :
    cf (opNeg P) j = - cf P j := by
  unfold cf opNeg
  have h : (fun (f : Seq) k => -f k) (0 : Seq) = 0 := by
    funext k
    simp
  rw [← h, List.getD_map]
  rfl

theorem cf_scale (a : Seq) (Q : Oper) (j : ℕ) :
    cf (opScale a Q) j = polyMul a (cf Q j) := by
  unfold cf opScale
  conv_lhs => rw [← mul_zero_right a, List.getD_map]

theorem cf_D (Q : Oper) (j : ℕ) :
    cf (opLeftD Q) j = polyDeriv (cf Q j) + (if j = 0 then 0 else cf Q (j-1)) := by
  have H : cf (Q.map polyDeriv) j = polyDeriv (cf Q j) := by
    unfold cf
    conv_lhs => rw [← deriv_zero, List.getD_map]
  rw [opLeftD, cf_add, H]
  cases j <;> simp [cf_cons_zero, cf_cons_succ, zero_const]

theorem cf_mul_nil (Q : Oper) (j : ℕ) : cf (opMul [] Q) j = 0 := cf_nil j

theorem cf_mul_cons (a : Seq) (P Q : Oper) (j : ℕ) :
    cf (opMul (a::P) Q) j =
      polyMul a (cf Q j) + cf (opMul P (opLeftD Q)) j := by
  rw [opMul, cf_add, cf_scale]

theorem cf_comm_nil (Q : Oper) (j : ℕ) : cf (commOpMul [] Q) j = 0 := cf_nil j

theorem cf_comm_cons (a : Seq) (P Q : Oper) (j : ℕ) :
    cf (commOpMul (a::P) Q) j =
      polyMul a (cf Q j) + (if j = 0 then 0 else cf (commOpMul P Q) (j-1)) := by
  rw [commOpMul, cf_add, cf_scale]
  cases j <;> simp [cf_cons_zero, cf_cons_succ, zero_const]

theorem eq_iff (P Q : Oper) : opEq P Q ↔ ∀ j, cf P j = cf Q j := by
  simp only [opEq, zero_const, cf, funext_iff]

theorem cf_one (j : ℕ) : cf [constPoly 1] j = if j = 0 then constPoly 1 else 0 := by
  cases j <;> simp [cf_cons_zero, cf_cons_succ, cf_nil]

theorem cf_mul_zero_left (P Q : Oper) (h : ∀ j, cf P j = 0) :
    ∀ j, cf (opMul P Q) j = 0 := by
  induction P generalizing Q with
  | nil => exact cf_mul_nil Q
  | cons a P ih =>
    have ha : a = 0 := h 0
    have hp : ∀ j, cf P j = 0 := fun j => h (j+1)
    intro j
    rw [cf_mul_cons, ha, mul_zero_left, ih (opLeftD Q) hp, add_zero]

theorem cf_mul_zero_right (P Q : Oper) (h : ∀ j, cf Q j = 0) :
    ∀ j, cf (opMul P Q) j = 0 := by
  induction P generalizing Q with
  | nil => exact cf_mul_nil Q
  | cons a P ih =>
    have H : ∀ j, cf (opLeftD Q) j = 0 := by
      intro j
      simp [cf_D, h, deriv_zero]
    intro j
    rw [cf_mul_cons, h, mul_zero_right, ih _ H, add_zero]

def bounded {α : Type*} [Zero α] (f : ℕ → α) (n : ℕ) : Prop :=
  ∀ k, n < k → f k = 0

theorem exists_top {α : Type*} [Zero α] (f : ℕ → α) (n : ℕ)
    (h : bounded f n) (hne : ∃ i, f i ≠ 0) :
    ∃ d, bounded f d ∧ f d ≠ 0 := by
  classical
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := hne
    have : i = 0 := by
      by_contra H
      exact hi (h i (by omega))
    exact ⟨0, h, this ▸ hi⟩
  | succ n ih =>
    by_cases hn : f (n+1) = 0
    · apply ih
      intro k hk
      rcases Nat.eq_or_lt_of_le (show n+1 ≤ k by omega) with he | hl
      · simpa [← he] using hn
      · exact h k hl
    · exact ⟨n+1, h, hn⟩

theorem cf_bound (P : Oper) : bounded (cf P) P.length := by
  intro k hk
  exact List.getD_eq_default P 0 (by omega)

theorem seq_mul_top {f g : Seq} {n m : ℕ}
    (hf : bounded f n) (hg : bounded g m) :
    bounded (polyMul f g) (n+m) ∧ polyMul f g (n+m) = f n * g m := by
  constructor
  · intro k hk
    rw [mul_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h : n < i
    · simp [hf i h]
    · simp [hg (k-i) (by omega)]
  · rw [mul_sum, Finset.sum_eq_single n]
    · simp
    · intro i hi hine
      have hi' := Finset.mem_range.mp hi
      by_cases h : n < i
      · simp [hf i h]
      · simp [hg (n+m-i) (by omega)]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim

theorem seq_mul_nonzero {f g : Seq}
    (hf : isPoly f) (hg : isPoly g) (hf' : f ≠ 0) (hg' : g ≠ 0) :
    polyMul f g ≠ 0 := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  have Hf : ∃ i, f i ≠ 0 := by
    by_contra H
    push Not at H
    exact hf' (funext H)
  have Hg : ∃ i, g i ≠ 0 := by
    by_contra H
    push Not at H
    exact hg' (funext H)
  obtain ⟨n, hn, hn'⟩ := exists_top f n hn Hf
  obtain ⟨m, hm, hm'⟩ := exists_top g m hm Hg
  intro he
  have h := (seq_mul_top hn hm).2
  rw [he] at h
  exact mul_ne_zero hn' hm' h.symm

theorem cf_isPoly (P : Oper) (h : opIsPoly P) (j : ℕ) : isPoly (cf P j) := by
  by_cases hj : j < P.length
  · rw [cf, List.getD_eq_getElem P 0 hj]
    exact h _ (List.getElem_mem hj)
  · rw [cf, List.getD_eq_default P 0 (by omega)]
    exact ⟨0, fun _ _ => rfl⟩

theorem cf_D_top {Q : Oper} {m : ℕ} (h : bounded (cf Q) m) :
    bounded (cf (opLeftD Q)) (m+1) ∧ cf (opLeftD Q) (m+1) = cf Q m := by
  constructor
  · intro j hj
    rw [cf_D, h j (by omega), deriv_zero, if_neg (by omega), h (j-1) (by omega), add_zero]
  · rw [cf_D, h (m+1) (by omega), deriv_zero, if_neg (by omega), Nat.add_sub_cancel, zero_add]

theorem op_mul_top (P Q : Oper) (n m : ℕ)
    (hP : bounded (cf P) n) (hQ : bounded (cf Q) m) :
    bounded (cf (opMul P Q)) (n+m) ∧
    cf (opMul P Q) (n+m) = polyMul (cf P n) (cf Q m) := by
  induction P generalizing Q n m with
  | nil => simp [cf_mul_nil, cf_nil, mul_zero_left, bounded]
  | cons a P ih =>
    cases n with
    | zero =>
      have hp : ∀ j, cf P j = 0 := fun j => hP (j+1) (Nat.zero_lt_succ j)
      constructor
      · intro j hj
        rw [cf_mul_cons, cf_mul_zero_left _ _ hp, add_zero, hQ j (by omega), mul_zero_right]
      · rw [Nat.zero_add, cf_mul_cons, cf_mul_zero_left _ _ hp, add_zero, cf_cons_zero]
    | succ n =>
      have hp : bounded (cf P) n := fun j hj => hP (j+1) (by omega)
      obtain ⟨hd, hd'⟩ := cf_D_top hQ
      obtain ⟨H, E⟩ := ih (opLeftD Q) n (m+1) hp hd
      constructor
      · intro j hj
        rw [cf_mul_cons, hQ j (by omega), mul_zero_right, H j (by omega), add_zero]
      · rw [cf_mul_cons, hQ (n.succ+m) (by omega), mul_zero_right, zero_add,
            show n.succ + m = n + (m+1) by omega, E, hd']
        congr 1



theorem const_isPoly (c : ℚ) : isPoly (constPoly c) :=
  ⟨0, fun k hk => if_neg (by omega)⟩

theorem one_nonzero : constPoly 1 ≠ 0 := by
  intro H
  have := congrFun H 0
  norm_num [constPoly] at this

theorem seq_unit {f g : Seq} (hf : isPoly f) (hg : isPoly g)
    (h : polyMul f g = constPoly 1) :
    ∃ c : ℚ, c ≠ 0 ∧ f = constPoly c := by
  have hf' : f ≠ 0 := by
    intro H
    rw [H, mul_zero_left] at h
    exact one_nonzero h.symm
  have hg' : g ≠ 0 := by
    intro H
    rw [H, mul_zero_right] at h
    exact one_nonzero h.symm
  have Hf : ∃ i, f i ≠ 0 := by
    by_contra H
    push Not at H
    exact hf' (funext H)
  have Hg : ∃ i, g i ≠ 0 := by
    by_contra H
    push Not at H
    exact hg' (funext H)
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  obtain ⟨n, hn, hn'⟩ := exists_top f n hn Hf
  obtain ⟨m, hm, hm'⟩ := exists_top g m hm Hg
  have ht := (seq_mul_top hn hm).2
  rw [h] at ht
  have h0 : n + m = 0 := by
    by_contra H
    exact mul_ne_zero hn' hm' (by simpa only [constPoly, if_neg H] using ht.symm)
  have hn0 : n = 0 := by omega
  subst n
  refine ⟨f 0, hn', ?_⟩
  funext k
  cases k with
  | zero => simp [constPoly]
  | succ k => simpa [constPoly] using hn (k+1) (Nat.zero_lt_succ k)

theorem op_units (P : Oper) (hP : opIsPoly P) :
    ((∃ Q : Oper, opIsPoly Q ∧ opEq (opMul P Q) [constPoly 1] ∧
        opEq (opMul Q P) [constPoly 1]) ↔
      ∃ c : ℚ, c ≠ 0 ∧ opEq P [constPoly c]) := by
  constructor
  · rintro ⟨Q, hQ, h, _⟩
    rw [eq_iff] at h
    have Hf : ∃ i, cf P i ≠ 0 := by
      by_contra H
      push Not at H
      have HH := cf_mul_zero_left P Q H 0
      rw [h, cf_cons_zero] at HH
      exact one_nonzero HH
    have Hg : ∃ i, cf Q i ≠ 0 := by
      by_contra H
      push Not at H
      have HH := cf_mul_zero_right P Q H 0
      rw [h, cf_cons_zero] at HH
      exact one_nonzero HH
    obtain ⟨n, hn, hn'⟩ := exists_top (cf P) P.length (cf_bound P) Hf
    obtain ⟨m, hm, hm'⟩ := exists_top (cf Q) Q.length (cf_bound Q) Hg
    have ht := (op_mul_top P Q n m hn hm).2
    rw [h, cf_one] at ht
    have h0 : n+m = 0 := by
      by_contra H
      exact seq_mul_nonzero (cf_isPoly P hP n) (cf_isPoly Q hQ m) hn' hm'
        (by simpa only [if_neg H] using ht.symm)
    have hn0 : n = 0 := by omega
    have hm0 : m = 0 := by omega
    subst n
    subst m
    have hu : polyMul (cf P 0) (cf Q 0) = constPoly 1 := by
      simpa using ht.symm
    obtain ⟨c, hc, he⟩ := seq_unit (cf_isPoly P hP 0) (cf_isPoly Q hQ 0) hu
    refine ⟨c, hc, (eq_iff _ _).2 ?_⟩
    intro j
    cases j with
    | zero => exact he
    | succ j => exact hn (j+1) (Nat.zero_lt_succ j)
  · rintro ⟨c, hc, h⟩
    rw [eq_iff] at h
    let Q : Oper := [constPoly c⁻¹]
    have Qpoly : opIsPoly Q := by
      intro f hf
      have : f = constPoly c⁻¹ := by simpa [Q] using hf
      rw [this]
      exact const_isPoly _
    have hP0 : cf P 0 = constPoly c := h 0
    have hQ0 : cf Q 0 = constPoly c⁻¹ := rfl
    have hPb : bounded (cf P) 0 := by
      intro j hj
      rw [h]
      cases j with
      | zero => omega
      | succ j => exact cf_nil j
    have hQb : bounded (cf Q) 0 := by
      intro j hj
      cases j with
      | zero => omega
      | succ j => exact cf_nil j
    have h1 : polyMul (constPoly c) (constPoly c⁻¹) = constPoly 1 := by
      funext k
      rw [mul_const_left]
      by_cases hk : k = 0 <;> simp [constPoly, hk, hc]
    have h2 : polyMul (constPoly c⁻¹) (constPoly c) = constPoly 1 := by
      funext k
      rw [mul_const_left]
      by_cases hk : k = 0 <;> simp [constPoly, hk, hc]
    refine ⟨Q, Qpoly, (eq_iff _ _).2 ?_, (eq_iff _ _).2 ?_⟩
    · obtain ⟨hb, ht⟩ := op_mul_top P Q 0 0 hPb hQb
      intro j
      cases j with
      | zero => simpa [hP0, hQ0, h1, cf_cons_zero] using ht
      | succ j => simpa [cf_one] using hb (j+1) (by omega)
    · obtain ⟨hb, ht⟩ := op_mul_top Q P 0 0 hQb hPb
      intro j
      cases j with
      | zero => simpa [hP0, hQ0, h2, cf_cons_zero] using ht
      | succ j => simpa [cf_one] using hb (j+1) (by omega)

theorem opMul_one_left (Q : Oper) (j : ℕ) :
    cf (opMul [constPoly 1] Q) j = cf Q j := by
  rw [cf_mul_cons, cf_mul_nil, add_zero]
  funext k
  simp [mul_const_left]

theorem opMul_nil_right (P : Oper) (j : ℕ) :
    cf (opMul P []) j = 0 := cf_mul_zero_right P [] cf_nil j

theorem cf_deriv_const (c : ℚ) : polyDeriv (constPoly c) = 0 := by
  funext k
  simp [polyDeriv, constPoly]

theorem cf_powD (N j : ℕ) :
    cf (opPowD N) j = if N = j then constPoly 1 else 0 := by
  induction N generalizing j with
  | zero =>
    cases j <;> simp [opPowD, cf_one]
  | succ N ih =>
    cases j with
    | zero => simp [opPowD, cf_cons_zero, zero_const]
    | succ j => simp [opPowD, cf_cons_succ, ih]

theorem cf_D_powD (N j : ℕ) :
    cf (opLeftD (opPowD N)) j = cf (opPowD (N+1)) j := by
  rw [cf_D, cf_powD, cf_powD]
  cases j with
  | zero => split <;> simp_all [cf_deriv_const, deriv_zero, cf_powD]
  | succ j => split <;> simp_all [cf_deriv_const, deriv_zero, cf_powD]

theorem cf_D_congr {Q R : Oper} (h : ∀ j, cf Q j = cf R j) (j : ℕ) :
    cf (opLeftD Q) j = cf (opLeftD R) j := by simp [cf_D, h]

theorem opMul_congr_right (P Q R : Oper) (h : ∀ j, cf Q j = cf R j) (j : ℕ) :
    cf (opMul P Q) j = cf (opMul P R) j := by
  induction P generalizing Q R with
  | nil => rfl
  | cons a P ih => simp [cf_mul_cons, h, ih _ _ (cf_D_congr h)]

theorem cf_mul_powD (N M j : ℕ) :
    cf (opMul (opPowD N) (opPowD M)) j = cf (opPowD (N+M)) j := by
  induction N generalizing M with
  | zero => simp [opPowD, opMul_one_left]
  | succ N ih =>
    rw [opPowD, cf_mul_cons, zero_const, mul_zero_left, zero_add,
      opMul_congr_right _ _ _ (cf_D_powD M), ih, show N.succ + M = N + (M+1) by omega]

theorem mul_neg_left (f g : Seq) : polyMul (-f) g = -polyMul f g := by
  funext k
  simp [mul_sum, neg_mul, Finset.sum_neg_distrib]

theorem cf_mul_neg_left (P Q : Oper) (j : ℕ) :
    cf (opMul (opNeg P) Q) j = -cf (opMul P Q) j := by
  induction P generalizing Q with
  | nil => simp [opNeg, cf_mul_nil]
  | cons a P ih =>
    change cf (opMul ((-a)::opNeg P) Q) j = -cf (opMul (a::P) Q) j
    rw [cf_mul_cons, cf_mul_cons, mul_neg_left, ih, neg_add]

theorem cf_powD_right_one (N j : ℕ) :
    cf (opMul (opPowD N) [constPoly 1]) j = cf (opPowD N) j := by
  simpa [opPowD] using cf_mul_powD N 0 j

theorem high_order (N : ℕ) :
    opMat2IsId (opMat2Mul [constPoly 1] (opPowD N) [] [constPoly 1]
      [constPoly 1] (opNeg (opPowD N)) [] [constPoly 1]) ∧
    opMat2IsId (opMat2Mul [constPoly 1] (opNeg (opPowD N)) [] [constPoly 1]
      [constPoly 1] (opPowD N) [] [constPoly 1]) := by
  simp [opMat2IsId, opMat2Mul, eq_iff, cf_add, cf_mul_nil, cf_nil,
    opMul_nil_right, opMul_one_left, cf_neg, cf_mul_neg_left, cf_powD_right_one]



theorem mul_one_left (f : Seq) : polyMul (constPoly 1) f = f := by
  funext k
  simp [mul_const_left]

theorem mul_one_right (f : Seq) : polyMul f (constPoly 1) = f := by
  funext k
  simp [mul_const_right]

theorem deriv_add (f g : Seq) : polyDeriv (f+g) = polyDeriv f + polyDeriv g := by
  funext k
  simp [polyDeriv, mul_add]

theorem deriv_neg (f : Seq) : polyDeriv (-f) = -polyDeriv f := by
  funext k
  simp [polyDeriv]

theorem deriv_monom_sq : polyDeriv (monomPoly 2 1) = monomPoly 1 2 := by
  funext k
  rcases k with _ | _ | k
  · norm_num [polyDeriv, monomPoly]
  · norm_num [polyDeriv, monomPoly]
  · norm_num [polyDeriv, monomPoly, show k + 1 + 1 + 1 ≠ 2 by omega]

theorem deriv_monom_lin : polyDeriv (monomPoly 1 2) = constPoly 2 := by
  funext k
  cases k <;> simp [polyDeriv, monomPoly, constPoly]

theorem deriv_mul_sq (f : Seq) :
    polyDeriv (polyMul (monomPoly 2 1) f) =
      polyMul (monomPoly 1 2) f + polyMul (monomPoly 2 1) (polyDeriv f) := by
  funext k
  rcases k with _ | _ | k
  · norm_num [polyDeriv, mul_monom]
  · norm_num [polyDeriv, mul_monom]
  · simp [polyDeriv, mul_monom, Nat.cast_add]
    ring

theorem no_unit_lin (c : ℚ) (hc : c ≠ 0) :
    ¬ ∃ g : Seq, isPoly g ∧ polyMul (polyAdd (constPoly 1) (monomPoly 1 c)) g = constPoly 1 := by
  rintro ⟨g, hg, hp⟩
  have h : isPoly (polyAdd (constPoly 1) (monomPoly 1 c)) := by
    refine ⟨1, ?_⟩
    intro k hk
    simp [polyAdd, constPoly, monomPoly, show k ≠ 0 by omega, show k ≠ 1 by omega]
  obtain ⟨d, hd, he⟩ := seq_unit h hg hp
  have H := congrFun he 1
  simp [polyAdd, constPoly, monomPoly] at H
  exact hc H

theorem no_unit_lin_neg (c : ℚ) (hc : c ≠ 0) :
    ¬ ∃ g : Seq, isPoly g ∧ polyMul (constPoly 1 - monomPoly 1 c) g = constPoly 1 := by
  rintro ⟨g, hg, H⟩
  apply no_unit_lin (-c) (neg_ne_zero.mpr hc)
  refine ⟨g, hg, ?_⟩
  have he : polyAdd (constPoly 1) (monomPoly 1 (-c)) = constPoly 1 - monomPoly 1 c := by
    funext k
    by_cases hk : k = 1 <;> simp [polyAdd, monomPoly, hk, sub_eq_add_neg]
  simpa [he] using H

theorem no_inverse_q :
    ¬ ∃ R11 R12 R21 R22 : Oper,
           opIsPoly R11 ∧ opIsPoly R12 ∧ opIsPoly R21 ∧ opIsPoly R22 ∧
           opMat2IsId (opMat2Mul [constPoly 1, monomPoly 2 1] [constPoly 0, constPoly 1]
             [monomPoly 2 1] [constPoly 1] R11 R12 R21 R22) := by
  rintro ⟨R11,R12,R21,R22,h11,_,_,_,h⟩
  rcases h with ⟨h1, _, h2, _⟩
  have H1 := (eq_iff _ _).1 h1 0
  have H2 := (eq_iff _ _).1 h2 0
  change cf (opAdd (opMul [constPoly 1, monomPoly 2 1] R11)
      (opMul [constPoly 0, constPoly 1] R21)) 0 = constPoly 1 at H1
  change cf (opAdd (opMul [monomPoly 2 1] R11) (opMul [constPoly 1] R21)) 0 = 0 at H2
  simp only [cf_add, cf_mul_cons, cf_mul_nil, mul_one_left, add_zero,
    zero_const, mul_zero_left, zero_add, cf_D] at H1 H2
  have E : cf R21 0 = -polyMul (monomPoly 2 1) (cf R11 0) := eq_neg_of_add_eq_zero_right H2
  rw [E, deriv_neg, deriv_mul_sq] at H1
  apply no_unit_lin_neg 2 (by norm_num)
  refine ⟨cf R11 0, cf_isPoly _ h11 0, ?_⟩
  rw [sub_eq_add_neg, mul_add_left, mul_neg_left, mul_one_left]
  rw [← H1]
  abel_nf

theorem p_checks :
    let p11 := [polyAdd (constPoly 1) (monomPoly 1 2), monomPoly 2 1]
    let p12 := [constPoly 0, constPoly 1]
    let p21 := [monomPoly 2 1]
    let p22 := [constPoly 1]
    let inv11 := [constPoly 1]
    let inv12 := opNeg [constPoly 0, constPoly 1]
    let inv21 := opNeg [monomPoly 2 1]
    let inv22 := [constPoly 1, monomPoly 2 1]
    opMat2IsId (opMat2Mul p11 p12 p21 p22 inv11 inv12 inv21 inv22) ∧
    opMat2IsId (opMat2Mul inv11 inv12 inv21 inv22 p11 p12 p21 p22) ∧
    opEq (commDet2 p11 p12 p21 p22) [polyAdd (constPoly 1) (monomPoly 1 2)] ∧
    ¬ ∃ g : Seq, isPoly g ∧
        ∀ k, polyMul (polyAdd (constPoly 1) (monomPoly 1 2)) g k = constPoly 1 k := by
  dsimp only
  constructor
  · simp only [opMat2IsId, opMat2Mul, eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro j <;> funext k <;>
      rcases j with _ | _ | _ | j <;>
      simp [cf_add, cf_mul_cons, cf_mul_nil, cf_neg, cf_D,
        cf_cons_zero, cf_cons_succ, cf_nil, zero_const, mul_zero_left, mul_zero_right,
        add_def, mul_add_left, mul_one_left, mul_monom,
        mul_one_right, deriv_zero, deriv_neg, cf_deriv_const, deriv_monom_sq,
        Pi.add_apply, Pi.neg_apply, constPoly, monomPoly]
    all_goals split_ifs <;> simp_all
    all_goals omega
  constructor
  · simp only [opMat2IsId, opMat2Mul, eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro j <;> funext k <;>
      rcases j with _ | _ | _ | j <;>
      simp [cf_add, cf_mul_cons, cf_mul_nil, cf_mul_neg_left, cf_D,
        cf_cons_zero, cf_cons_succ, cf_nil, zero_const, mul_zero_left, mul_zero_right,
        add_def, mul_one_left, mul_monom,
        mul_one_right, deriv_zero, cf_deriv_const, deriv_monom_sq,
        Pi.add_apply, Pi.neg_apply, constPoly, monomPoly]
    all_goals split_ifs <;> simp_all
    all_goals omega
  constructor
  · rw [eq_iff]
    intro j
    funext k
    rcases j with _ | _ | _ | j <;>
      simp [commDet2, cf_add, cf_comm_cons, cf_comm_nil, cf_neg, cf_cons_zero, cf_cons_succ,
        cf_nil, zero_const, mul_zero_left, mul_zero_right, add_def, 
        mul_one_left, mul_one_right, Pi.add_apply, Pi.neg_apply]
  · rintro ⟨g,hg,h⟩
    exact no_unit_lin 2 (by norm_num) ⟨g,hg,funext h⟩

theorem q_checks :
    let q11 := [constPoly 1, monomPoly 2 1]
    let q12 := [constPoly 0, constPoly 1]
    let q21 := [monomPoly 2 1]
    let q22 := [constPoly 1]
    opEq (commDet2 q11 q12 q21 q22) [constPoly 1] ∧
    ¬ ∃ R11 R12 R21 R22 : Oper,
        opIsPoly R11 ∧ opIsPoly R12 ∧ opIsPoly R21 ∧ opIsPoly R22 ∧
        opMat2IsId (opMat2Mul q11 q12 q21 q22 R11 R12 R21 R22) := by
  dsimp only
  refine ⟨?_, no_inverse_q⟩
  rw [eq_iff]
  intro j
  funext k
  rcases j with _ | _ | _ | j <;>
    simp [commDet2, cf_add, cf_comm_cons, cf_comm_nil, cf_neg, cf_cons_zero, cf_cons_succ,
      cf_nil, zero_const, mul_zero_left, mul_zero_right, 
      mul_one_left, mul_one_right, Pi.add_apply, Pi.neg_apply]



theorem lie_rule (c c' : (ℕ → Fin 3 → ℝ) → ℝ) (r : ℕ) (j : Fin 3) :
    lieCartan (scaleForm c' (basisForm r j)) (scaleForm c (basisForm r j)) =
      addForm (scaleForm c' (basisForm r j)) (scaleForm c (basisForm (r + 1) j)) := by
  funext r' j' p
  cases r' with
  | zero => simp [lieCartan, scaleForm, basisForm, addForm]
  | succ r' => simp [lieCartan, scaleForm, basisForm, addForm]

theorem sys_zero (u v w : ℝ) (k : ℕ) :
    sysF1 k (solCurve u v w) = 0 ∧ sysF2 k (solCurve u v w) = 0 := by
  constructor
  · cases k <;> simp [sysF1, solCurve]
  · cases k with
    | zero => norm_num [sysF2, solCurve, List.range_succ, pow_two]
    | succ k =>
      rw [sysF2, fold_sum, zero_add, ← List.sum_toFinset _ List.nodup_range,
        List.toFinset_range]
      have hp : solCurve u v w (k+1+1) 2 = 0 := rfl
      rw [hp, zero_sub, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro i hi
      cases i with
      | zero =>
        have : solCurve u v w (k+1-0) 1 = 0 := by
          simp [solCurve]
        rw [this, mul_zero]
      | succ i =>
        have : solCurve u v w (i+1) 1 = 0 := by
          simp [solCurve]
        rw [this, mul_zero, zero_mul]

theorem obstruction (a₀ h : (ℕ → Fin 3 → ℝ) → ℝ) (ha : ∀ p, a₀ p ≠ 0) :
    ¬ (∀ u v w : ℝ,
        HasDerivAt (fun u' => h (solCurve u' v w)) (-w * a₀ (solCurve u v w)) u ∧
        HasDerivAt (fun v' => h (solCurve u v' w)) (a₀ (solCurve u v w)) v ∧
        HasDerivAt (fun w' => h (solCurve u v w')) 0 w) := by
  intro H
  have hconst (u v : ℝ) : h (solCurve u v 0) = h (solCurve u v 1) := by
    apply is_const_of_deriv_eq_zero (f := fun w : ℝ => h (solCurve u v w))
    · intro w
      exact (H u v w).2.2.differentiableAt
    · intro w
      exact (H u v w).2.2.deriv
  have he : (fun u => h (solCurve u 0 0)) = fun u => h (solCurve u 0 1) :=
    funext fun u => hconst u 0
  have d0 := (H 0 0 0).1
  have d1 := (H 0 0 1).1
  rw [he] at d0
  have E := d0.unique d1
  simp at E
  exact ha _ E

theorem exact_outputs (x1 x2 x3 dx2 : ℝ) :
    HasDerivAt (fun t => t + x3 * dx2) 1 x1 ∧
    HasDerivAt (fun _ : ℝ => x1 + x3 * dx2) 0 x2 ∧
    HasDerivAt (fun t => x1 + t * dx2) dx2 x3 ∧
    HasDerivAt (fun t => x1 + x3 * t) x3 dx2 ∧
    HasDerivAt (fun _ : ℝ => x2) 0 x1 ∧
    HasDerivAt (fun t => t) 1 x2 ∧
    HasDerivAt (fun _ : ℝ => x2) 0 x3 ∧
    HasDerivAt (fun _ : ℝ => x2) 0 dx2 := by
  refine ⟨?_, hasDerivAt_const _ _, ?_, ?_, hasDerivAt_const _ _,
    hasDerivAt_id _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  · simpa using (hasDerivAt_id x1).add_const (x3 * dx2)
  · simpa using ((hasDerivAt_id x3).mul_const dx2).const_add x1
  · simpa using ((hasDerivAt_id dx2).const_mul x3).const_add x1

end OMA.Aux_mo_180458

theorem OMA.solution : type_of% @OMA.S_mo_180458.main := by
  open OMA.Aux_mo_180458 OMA.S_mo_180458 in
  refine ⟨⟨lie_rule, sys_zero, ?_⟩, op_units, ⟨high_order, p_checks, q_checks⟩,
    ⟨fun a ha => mul_ne_zero ha ha, obstruction⟩, ⟨?_, exact_outputs⟩⟩
  · intro c₁ c₂ h₁ h₂
    simpa using And.intro h₁ h₂
  · intro a11 a12 a21 a22 h
    by_cases h11 : a11 = 0
    · right
      apply mul_ne_zero _ h
      intro h21
      simp [h11, h21] at h
    · exact Or.inl (mul_ne_zero h11 h)
