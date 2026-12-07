import OMAStatements.S_oeis_a211476

namespace P1A211476
open OMA.S_oeis_a211476

def G (p q r s : Fin 3) : Bool :=
  decide (nd (((p : ℕ) : ℤ) - 1) (((q : ℕ) : ℤ) - 1) (((r : ℕ) : ℤ) - 1) (((s : ℕ) : ℤ) - 1) ∈ ({1, 3} : Finset ℕ))

def Q1 (u w : Fin 3) : Bool := u != w
def Q2 (u w : Fin 3) : Bool := u == 1 || w == 1
def Q3 (u w : Fin 3) : Bool := Q1 u w && Q2 u w

lemma fin1 : ∀ p q r s : Fin 3, G p q p q = true → G r s r s = true → G p q r s = true → Q1 p q = true ∨ Q2 r s = true := by decide +kernel
lemma fin2 : ∀ p q r s : Fin 3, Q1 p q = true → Q1 r s = true → G p q r s = true := by decide +kernel
lemma fin3 : ∀ p q r s : Fin 3, Q2 p q = true → Q2 r s = true → G p q r s = true := by decide +kernel
lemma q3pt : ∀ u w : Fin 3, Q3 u w = true ↔ Q1 u w = true ∧ Q2 u w = true := by decide

lemma charac (n : ℕ) (x : Fin (n + 1) → Fin 3) :
    (∀ i j : Fin n, nd (v x i.castSucc) (v x i.succ) (v x j.castSucc) (v x j.succ) ∈ ({1, 3} : Finset ℕ)) ↔
    (∀ i : Fin n, Q1 (x i.castSucc) (x i.succ) = true) ∨ (∀ i : Fin n, Q2 (x i.castSucc) (x i.succ) = true) := by
  have hG (i j : Fin n) : (nd (v x i.castSucc) (v x i.succ) (v x j.castSucc) (v x j.succ) ∈ ({1, 3} : Finset ℕ)) ↔
      G (x i.castSucc) (x i.succ) (x j.castSucc) (x j.succ) = true := decide_eq_true_iff.symm
  constructor
  · intro h
    by_cases h1 : ∀ i : Fin n, Q1 (x i.castSucc) (x i.succ) = true
    · exact Or.inl h1
    · right; intro j; obtain ⟨i, hi⟩ := not_forall.mp h1
      exact (fin1 _ _ _ _ ((hG i i).mp (h i i)) ((hG j j).mp (h j j)) ((hG i j).mp (h i j))).resolve_left hi
  · rintro (h | h) i j
    · exact (hG i j).mpr (fin2 _ _ _ _ (h i) (h j))
    · exact (hG i j).mpr (fin3 _ _ _ _ (h i) (h j))

def N (P : Fin 3 → Fin 3 → Bool) (m : ℕ) (u : Fin 3) : ℕ :=
  ∑ t : Fin m → Fin 3, if ∀ i : Fin m, P ((Fin.cons u t : Fin (m + 1) → Fin 3) i.castSucc)
    ((Fin.cons u t : Fin (m + 1) → Fin 3) i.succ) = true then 1 else 0

def T (P : Fin 3 → Fin 3 → Bool) (m : ℕ) : ℕ := N P m 0 + N P m 1 + N P m 2

lemma consSum (m : ℕ) (f : (Fin (m + 1) → Fin 3) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 3, f x = ∑ u : Fin 3, ∑ t : Fin m → Fin 3, f (Fin.cons u t) :=
  (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin 3).symm _
    (fun p : Fin 3 × (Fin m → Fin 3) => f (Fin.cons p.1 p.2))
    fun x => congrArg f (Fin.cons_self_tail x).symm).trans (Fintype.sum_prod_type _)

lemma N0 (P : Fin 3 → Fin 3 → Bool) (u : Fin 3) : N P 0 u = 1 := by
  unfold N; rw [Fintype.sum_unique]; exact if_pos fun i => Fin.elim0 i

lemma T0 (P : Fin 3 → Fin 3 → Bool) : T P 0 = 3 := by simp [T, N0]

lemma consWin (P : Fin 3 → Fin 3 → Bool) (m : ℕ) (u : Fin 3) (t : Fin (m + 1) → Fin 3) :
    (∀ i : Fin (m + 1), P ((Fin.cons u t : Fin (m + 1 + 1) → Fin 3) i.castSucc)
        ((Fin.cons u t : Fin (m + 1 + 1) → Fin 3) i.succ) = true) ↔
      P u (t 0) = true ∧ ∀ i : Fin m, P (t i.castSucc) (t i.succ) = true := by
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
  exact and_congr_right fun _ => forall_congr' fun i => by
    have : (Fin.cons u t : Fin (m + 1 + 1) → Fin 3) i.succ.castSucc = t i.castSucc := by
      rw [← Fin.succ_castSucc, Fin.cons_succ]
    rw [this]

lemma N_eq (P : Fin 3 → Fin 3 → Bool) (m : ℕ) (u : Fin 3) (b0 b1 b2 : Bool)
    (h : P u 0 = b0 ∧ P u 1 = b1 ∧ P u 2 = b2) :
    N P (m + 1) u = (if b0 = true then N P m 0 else 0) +
      (if b1 = true then N P m 1 else 0) + (if b2 = true then N P m 2 else 0) := by
  have hsucc : N P (m + 1) u = ∑ w : Fin 3, if P u w = true then N P m w else 0 := by
    unfold N; rw [consSum m]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : P u w = true
    · rw [if_pos hw]; refine Finset.sum_congr rfl fun s _ => if_congr ?_ rfl rfl
      rw [consWin, Fin.cons_zero]; exact ⟨fun hh => hh.2, fun hh => ⟨hw, hh⟩⟩
    · rw [if_neg hw]; refine Finset.sum_eq_zero fun s _ => if_neg fun hh => ?_
      rw [consWin, Fin.cons_zero] at hh; exact hw hh.1
  rw [hsucc, Fin.sum_univ_three, h.1, h.2.1, h.2.2]

lemma cardP (P : Fin 3 → Fin 3 → Bool) (m : ℕ) :
    (Finset.univ.filter fun x : Fin (m + 1) → Fin 3 => ∀ i : Fin m, P (x i.castSucc) (x i.succ) = true).card = T P m := by
  rw [Finset.card_filter, consSum m, Fin.sum_univ_three]; rfl

lemma T1_eq (m : ℕ) : T Q1 m = 3 * 2 ^ m := by
  induction m with
  | zero => simp [T0]
  | succ m ih =>
    have h0 := N_eq Q1 m 0 false true true (by decide)
    have h1 := N_eq Q1 m 1 true false true (by decide)
    have h2 := N_eq Q1 m 2 true true false (by decide)
    simp [T] at h0 h1 h2 ⊢; rw [show N Q1 (m + 1) 0 + N Q1 (m + 1) 1 + N Q1 (m + 1) 2 = 2 * T Q1 m by simp [T]; omega, ih]; ring

lemma T2_rec (m : ℕ) : T Q2 (m + 1) = T Q2 m + 2 * N Q2 m 1 ∧ N Q2 (m + 1) 1 = T Q2 m := by
  have h0 := N_eq Q2 m 0 false true false (by decide)
  have h1 := N_eq Q2 m 1 true true true (by decide)
  have h2 := N_eq Q2 m 2 false true false (by decide)
  simp [T] at h0 h1 h2 ⊢; omega

lemma T3_rec (m : ℕ) : T Q3 (m + 1) = T Q3 m + N Q3 m 1 ∧ N Q3 (m + 1) 1 + N Q3 m 1 = T Q3 m := by
  have h0 := N_eq Q3 m 0 false true false (by decide)
  have h1 := N_eq Q3 m 1 true false true (by decide)
  have h2 := N_eq Q3 m 2 false true false (by decide)
  simp [T] at h0 h1 h2 ⊢; omega

lemma ie (n : ℕ) : a n + T Q3 n = T Q1 n + T Q2 n := by
  rw [← cardP Q1 n, ← cardP Q2 n, ← cardP Q3 n]
  have hU : (Finset.univ.filter fun x : Fin (n + 1) → Fin 3 =>
      ∀ i j : Fin n, nd (v x i.castSucc) (v x i.succ) (v x j.castSucc) (v x j.succ) ∈ ({1, 3} : Finset ℕ)) =
      (Finset.univ.filter fun x => ∀ i : Fin n, Q1 (x i.castSucc) (x i.succ) = true) ∪
      (Finset.univ.filter fun x => ∀ i : Fin n, Q2 (x i.castSucc) (x i.succ) = true) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact charac n x
  have hI : (Finset.univ.filter fun x : Fin (n + 1) → Fin 3 => ∀ i : Fin n, Q1 (x i.castSucc) (x i.succ) = true) ∩
      (Finset.univ.filter fun x => ∀ i : Fin n, Q2 (x i.castSucc) (x i.succ) = true) =
      (Finset.univ.filter fun x => ∀ i : Fin n, Q3 (x i.castSucc) (x i.succ) = true) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i => (q3pt _ _).mpr ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => ((q3pt _ _).mp (h i)).1, fun i => ((q3pt _ _).mp (h i)).2⟩⟩
  unfold a; rw [hU, ← hI]; exact Finset.card_union_add_card_inter _ _

end P1A211476

open OMA.S_oeis_a211476 P1A211476 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a211476.main := by
  have p2 (m : ℕ) : T Q2 (m + 2) = T Q2 (m + 1) + 2 * T Q2 m := by
    have h1 := (T2_rec (m + 1)).1; have h2 := (T2_rec m).2; rw [show m + 1 + 1 = m + 2 by omega] at h1; omega
  have p3 (m : ℕ) : T Q3 (m + 2) = 2 * T Q3 m := by
    have h1 := (T3_rec (m + 1)).1; have h2 := (T3_rec m).1; have h3 := (T3_rec m).2; rw [show m + 1 + 1 = m + 2 by omega] at h1; omega
  have t21 : T Q2 1 = 5 := by have h := (T2_rec 0).1; rw [T0, N0] at h; omega
  have t31 : T Q3 1 = 4 := by have h := (T3_rec 0).1; rw [T0, N0] at h; omega
  have q2 : ∀ m, (3 : ℚ) * T Q2 m = 8 * 2 ^ m + (-1) ^ m ∧ (3 : ℚ) * T Q2 (m + 1) = 8 * 2 ^ (m + 1) + (-1) ^ (m + 1) := fun m => by
    induction m with
    | zero => rw [T0, t21]; norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hR : (T Q2 (k + 2) : ℚ) = T Q2 (k + 1) + 2 * T Q2 k := by exact_mod_cast p2 k
      linear_combination 3 * hR + ih.2 + 2 * ih.1
  have q3e (k : ℕ) : T Q3 (2 * k) = 3 * 2 ^ k := by
    induction k with | zero => simp [T0] | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by omega, p3, ih]; ring
  have q3o (k : ℕ) : T Q3 (2 * k + 1) = 4 * 2 ^ k := by
    induction k with | zero => simp [t31] | succ k ih => rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, p3, ih]; ring
  have hq (m : ℕ) : (a m : ℚ) = 3 * 2 ^ m + T Q2 m - T Q3 m := by
    have h : (a m : ℚ) + T Q3 m = T Q1 m + T Q2 m := by exact_mod_cast ie m
    have h1 : (T Q1 m : ℚ) = 3 * 2 ^ m := by exact_mod_cast T1_eq m
    linarith
  have hEven (k : ℕ) : (a (2 * k) : ℚ) = 17 / 3 * 2 ^ (2 * k) + 1 / 3 - 3 * 2 ^ k := by
    have h1 := hq (2 * k); have h2 := (q2 (2 * k)).1
    have h3 : (T Q3 (2 * k) : ℚ) = 3 * 2 ^ k := by exact_mod_cast q3e k
    have h4 : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    linear_combination h1 + 1 / 3 * h2 - h3 + 1 / 3 * h4
  have hOdd (k : ℕ) : (a (2 * k + 1) : ℚ) = 17 / 3 * 2 ^ (2 * k + 1) - 1 / 3 - 4 * 2 ^ k := by
    have h1 := hq (2 * k + 1); have h2 := (q2 (2 * k + 1)).1
    have h3 : (T Q3 (2 * k + 1) : ℚ) = 4 * 2 ^ k := by exact_mod_cast q3o k
    have h4 : (-1 : ℚ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    linear_combination h1 + 1 / 3 * h2 - h3 + 1 / 3 * h4
  refine ⟨?_, ?_, ?_⟩
  · let F : ℚ⟦X⟧ := mk fun n => (a (n + 1) : ℚ)
    have hr4 (m : ℕ) (hm : 4 ≤ m) : (a (m + 1) : ℚ) - a m - 4 * a (m - 1) + 2 * a (m - 2) + 4 * a (m - 3) = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      simp only [show k + 4 + 1 = k + 5 by omega, show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
        show k + 4 - 3 = k + 1 by omega, hq]
      have r3 (j : ℕ) : (T Q3 (j + 2) : ℚ) = 2 * T Q3 j := by exact_mod_cast p3 j
      linear_combination 1 / 3 * (q2 (k + 5)).1 - 1 / 3 * (q2 (k + 4)).1 - 4 / 3 * (q2 (k + 3)).1 +
        2 / 3 * (q2 (k + 2)).1 + 4 / 3 * (q2 (k + 1)).1 - r3 (k + 3) + r3 (k + 2) + 2 * r3 (k + 1)
    have gfb : F * ((1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2)) = 7 + 10 * X - 8 * X ^ 2 - 12 * X ^ 3 := by
      have e : F * ((1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2)) =
          F - F * X ^ 1 - C (4 : ℚ) * (F * X ^ 2) + C 2 * (F * X ^ 3) + C 4 * (F * X ^ 4) := by
        rw [map_ofNat C 4, map_ofNat C 2]; ring
      have e2 : (7 + 10 * X - 8 * X ^ 2 - 12 * X ^ 3 : ℚ⟦X⟧) =
          C 7 * X ^ 0 + C 10 * X ^ 1 - C 8 * X ^ 2 - C 12 * X ^ 3 := by
        rw [map_ofNat C 7, map_ofNat C 10, map_ofNat C 8, map_ofNat C 12]; ring
      rw [e, e2]; ext m
      simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
      rcases Nat.lt_or_ge m 4 with hm | hm
      · have ha1 : (a 1 : ℚ) = 7 := by have := hOdd 0; norm_num at this; exact this
        have ha2 : (a 2 : ℚ) = 17 := by have := hEven 1; norm_num at this; exact this
        have ha3 : (a 3 : ℚ) = 37 := by have := hOdd 1; norm_num at this; exact this
        have ha4 : (a 4 : ℚ) = 79 := by have := hEven 2; norm_num at this; exact this
        interval_cases m <;> norm_num [ha1, ha2, ha3, ha4]
      · simp (disch := omega) only [if_pos, if_neg]
        simp only [show m - 1 + 1 = m by omega, show m - 2 + 1 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega,
          show m - 4 + 1 = m - 3 by omega]
        linarith [hr4 m hm]
    change X * F * _ = _; linear_combination X * gfb
  · rintro n _ ⟨k, rfl⟩
    rw [show (k + k) / 2 = k by omega, show k + k = 2 * k by omega, hEven k]; ring
  · rintro n _ ⟨k, rfl⟩
    rw [show (2 * k + 1 + 3) / 2 = k + 2 by omega, hOdd k]; ring
