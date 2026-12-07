import OMAStatements.S_oeis_a211479

namespace P1A211479
open OMA.S_oeis_a211479

def G (p q r s : Fin 3) : Bool :=
  decide (nd (((p : ℕ) : ℤ) - 1) (((q : ℕ) : ℤ) - 1) (((r : ℕ) : ℤ) - 1) (((s : ℕ) : ℤ) - 1) ∈ ({2, 3, 4} : Finset ℕ))

def R1 (u w : Fin 3) : Bool := !(u == 1 && w == 1) && !(u == 0 && w == 0)
def R2 (u w : Fin 3) : Bool := !(u == 1 && w == 1) && !(u == 2 && w == 2)
def R3 (u w : Fin 3) : Bool := R1 u w && R2 u w

lemma fin1 : ∀ p q r s : Fin 3, G p q p q = true → G r s r s = true → G p q r s = true → R1 p q = true ∨ R2 r s = true := by decide +kernel
lemma fin2 : ∀ p q r s : Fin 3, R1 p q = true → R1 r s = true → G p q r s = true := by decide +kernel
lemma fin3 : ∀ p q r s : Fin 3, R2 p q = true → R2 r s = true → G p q r s = true := by decide +kernel
lemma r3pt : ∀ u w : Fin 3, R3 u w = true ↔ R1 u w = true ∧ R2 u w = true := by decide

lemma charac (n : ℕ) (x : Fin (n + 1) → Fin 3) :
    (∀ i j : Fin n, nd (v x i.castSucc) (v x i.succ) (v x j.castSucc) (v x j.succ) ∈ ({2, 3, 4} : Finset ℕ)) ↔
    (∀ i : Fin n, R1 (x i.castSucc) (x i.succ) = true) ∨ (∀ i : Fin n, R2 (x i.castSucc) (x i.succ) = true) := by
  have hG (i j : Fin n) : (nd (v x i.castSucc) (v x i.succ) (v x j.castSucc) (v x j.succ) ∈ ({2, 3, 4} : Finset ℕ)) ↔
      G (x i.castSucc) (x i.succ) (x j.castSucc) (x j.succ) = true := decide_eq_true_iff.symm
  constructor
  · intro h
    by_cases h1 : ∀ i : Fin n, R1 (x i.castSucc) (x i.succ) = true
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

lemma T1_rec (m : ℕ) : T R1 (m + 1) = 2 * T R1 m + N R1 m 2 ∧ N R1 (m + 1) 2 = T R1 m := by
  have h0 := N_eq R1 m 0 false true true (by decide)
  have h1 := N_eq R1 m 1 true false true (by decide)
  have h2 := N_eq R1 m 2 true true true (by decide)
  simp [T] at h0 h1 h2 ⊢; omega

lemma T2_rec (m : ℕ) : T R2 (m + 1) = 2 * T R2 m + N R2 m 0 ∧ N R2 (m + 1) 0 = T R2 m := by
  have h0 := N_eq R2 m 0 true true true (by decide)
  have h1 := N_eq R2 m 1 true false true (by decide)
  have h2 := N_eq R2 m 2 true true false (by decide)
  simp [T] at h0 h1 h2 ⊢; omega

lemma T3_eq (m : ℕ) : T R3 m = 3 * 2 ^ m := by
  induction m with
  | zero => simp [T0]
  | succ m ih =>
    have h0 := N_eq R3 m 0 false true true (by decide)
    have h1 := N_eq R3 m 1 true false true (by decide)
    have h2 := N_eq R3 m 2 true true false (by decide)
    simp [T] at h0 h1 h2 ⊢; rw [show N R3 (m + 1) 0 + N R3 (m + 1) 1 + N R3 (m + 1) 2 = 2 * T R3 m by simp [T]; omega, ih]; ring

lemma ie (n : ℕ) : a n + T R3 n = T R1 n + T R2 n := by
  rw [← cardP R1 n, ← cardP R2 n, ← cardP R3 n]
  have hU : (Finset.univ.filter fun x : Fin (n + 1) → Fin 3 =>
      ∀ i j : Fin n, nd (v x i.castSucc) (v x i.succ) (v x j.castSucc) (v x j.succ) ∈ ({2, 3, 4} : Finset ℕ)) =
      (Finset.univ.filter fun x => ∀ i : Fin n, R1 (x i.castSucc) (x i.succ) = true) ∪
      (Finset.univ.filter fun x => ∀ i : Fin n, R2 (x i.castSucc) (x i.succ) = true) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact charac n x
  have hI : (Finset.univ.filter fun x : Fin (n + 1) → Fin 3 => ∀ i : Fin n, R1 (x i.castSucc) (x i.succ) = true) ∩
      (Finset.univ.filter fun x => ∀ i : Fin n, R2 (x i.castSucc) (x i.succ) = true) =
      (Finset.univ.filter fun x => ∀ i : Fin n, R3 (x i.castSucc) (x i.succ) = true) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i => (r3pt _ _).mpr ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => ((r3pt _ _).mp (h i)).1, fun i => ((r3pt _ _).mp (h i)).2⟩⟩
  unfold a; rw [hU, ← hI]; exact Finset.card_union_add_card_inter _ _

end P1A211479

open OMA.S_oeis_a211479 P1A211479 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a211479.main := by
  have p12 (m : ℕ) : T R1 (m + 2) + T R2 (m + 2) = 2 * (T R1 (m + 1) + T R2 (m + 1)) + (T R1 m + T R2 m) := by
    have h1 := (T1_rec (m + 1)).1; have h2 := (T1_rec m).2
    have h3 := (T2_rec (m + 1)).1; have h4 := (T2_rec m).2
    rw [show m + 1 + 1 = m + 2 by omega] at h1 h3; omega
  have s0 : T R1 0 + T R2 0 = 6 := by simp [T0]
  have s1 : T R1 1 + T R2 1 = 14 := by have h1 := (T1_rec 0).1; have h2 := (T2_rec 0).1; change T R1 1 = _ at h1; change T R2 1 = _ at h2; rw [T0, N0] at h1 h2; omega
  have s2 : T R1 2 + T R2 2 = 34 := by have h := p12 0; change T R1 2 + T R2 2 = 2 * (T R1 1 + T R2 1) + (T R1 0 + T R2 0) at h; omega
  have s3 : T R1 3 + T R2 3 = 82 := by have h := p12 1; change T R1 3 + T R2 3 = 2 * (T R1 2 + T R2 2) + (T R1 1 + T R2 1) at h; omega
  refine ⟨?_, ?_⟩
  · have hq (m : ℕ) : (a m : ℚ) = T R1 m + T R2 m - 3 * 2 ^ m := by
      have h : (a m : ℚ) + T R3 m = T R1 m + T R2 m := by exact_mod_cast ie m
      have h3 : (T R3 m : ℚ) = 3 * 2 ^ m := by exact_mod_cast T3_eq m
      linarith
    let F : ℚ⟦X⟧ := mk fun n => (a (n + 1) : ℚ)
    have hr3 (m : ℕ) (hm : 3 ≤ m) : (a (m + 1) : ℚ) - 4 * a m + 3 * a (m - 1) + 2 * a (m - 2) = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      simp only [show k + 3 + 1 = k + 4 by omega, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, hq]
      have q1 : (T R1 (k + 4) : ℚ) + T R2 (k + 4) = 2 * (T R1 (k + 3) + T R2 (k + 3)) + (T R1 (k + 2) + T R2 (k + 2)) := by exact_mod_cast p12 (k + 2)
      have q2 : (T R1 (k + 3) : ℚ) + T R2 (k + 3) = 2 * (T R1 (k + 2) + T R2 (k + 2)) + (T R1 (k + 1) + T R2 (k + 1)) := by exact_mod_cast p12 (k + 1)
      linear_combination q1 - 2 * q2
    have gfb : F * ((1 - 2 * X) * (1 - 2 * X - X ^ 2)) = 2 * (4 - 5 * X - 3 * X ^ 2) := by
      have e : F * ((1 - 2 * X) * (1 - 2 * X - X ^ 2)) =
          F - C (4 : ℚ) * (F * X ^ 1) + C 3 * (F * X ^ 2) + C 2 * (F * X ^ 3) := by
        rw [map_ofNat C 4, map_ofNat C 3, map_ofNat C 2]; ring
      have e2 : (2 * (4 - 5 * X - 3 * X ^ 2) : ℚ⟦X⟧) = C 8 * X ^ 0 - C 10 * X ^ 1 - C 6 * X ^ 2 := by
        rw [map_ofNat C 8, map_ofNat C 10, map_ofNat C 6]; ring
      rw [e, e2]; ext m
      simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
      rcases Nat.lt_or_ge m 3 with hm | hm
      · have ha1 : (a 1 : ℚ) = 8 := by rw [hq]; have h : (T R1 1 : ℚ) + T R2 1 = 14 := (by exact_mod_cast s1); linarith
        have ha2 : (a 2 : ℚ) = 22 := by rw [hq]; have h : (T R1 2 : ℚ) + T R2 2 = 34 := (by exact_mod_cast s2); linarith
        have ha3 : (a 3 : ℚ) = 58 := by rw [hq]; have h : (T R1 3 : ℚ) + T R2 3 = 82 := (by exact_mod_cast s3); linarith
        interval_cases m <;> norm_num [ha1, ha2, ha3]
      · simp (disch := omega) only [if_pos, if_neg]
        simp only [show m - 1 + 1 = m by omega, show m - 2 + 1 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega]
        linarith [hr3 m hm]
    change X * F * _ = _; linear_combination X * gfb
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    let f : ℕ → ℝ := fun m => (3 - 2 * Real.sqrt 2) * (1 - Real.sqrt 2) ^ m + (3 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2) ^ m
    have pair : ∀ m, (T R1 m : ℝ) + T R2 m = f m ∧ (T R1 (m + 1) : ℝ) + T R2 (m + 1) = f (m + 1) := fun m => by
      induction m with
      | zero =>
        refine ⟨by have h0 : (T R1 0 : ℝ) + T R2 0 = 6 := (by exact_mod_cast s0); dsimp [f]; linarith,
                by have h1 : (T R1 1 : ℝ) + T R2 1 = 14 := (by exact_mod_cast s1); dsimp [f]; linear_combination h1 - 4 * hsq⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hR : (T R1 (k + 2) : ℝ) + T R2 (k + 2) = 2 * (T R1 (k + 1) + T R2 (k + 1)) + (T R1 k + T R2 k) := by exact_mod_cast p12 k
        dsimp [f] at ih ⊢
        linear_combination hR + 2 * ih.2 + ih.1 - ((3 - 2 * Real.sqrt 2) * (1 - Real.sqrt 2) ^ k + (3 + 2 * Real.sqrt 2) * (1 + Real.sqrt 2) ^ k) * hsq
    intro n _
    have hc : (a n : ℝ) + T R3 n = T R1 n + T R2 n := by exact_mod_cast ie n
    have hc3 : (T R3 n : ℝ) = 3 * 2 ^ n := by exact_mod_cast T3_eq n
    linarith [(pair n).1]
