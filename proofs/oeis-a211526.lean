import OMAStatements.S_oeis_a211526

namespace P1A211526
open OMA.S_oeis_a211526

def G (p q r s t u : Fin 3) : Bool :=
  decide (nd (((p : ℕ) : ℤ) - 1) (((q : ℕ) : ℤ) - 1) (((r : ℕ) : ℤ) - 1) (((s : ℕ) : ℤ) - 1)
    (((t : ℕ) : ℤ) - 1) (((u : ℕ) : ℤ) - 1) ∈ ({2, 4, 5} : Finset ℕ))

def R0 (u w : Fin 3) : Bool := u != 1 && w != 1
def star (c u w : Fin 3) : Bool := (u == c) != (w == c)
def edge (a b u w : Fin 3) : Bool := (u == a && w == b) || (u == b && w == a)
def R123 (_ _ : Fin 3) : Bool := false

lemma b0 : ∀ p q r s t u : Fin 3, R0 p q = true → R0 r s = true → R0 t u = true → G p q r s t u = true := by decide +kernel
lemma bs : ∀ c p q r s t u : Fin 3, star c p q = true → star c r s = true → star c t u = true → G p q r s t u = true := by decide +kernel
lemma f12 : ∀ p q r s : Fin 3, (r = 1 ∨ s = 1) → p = q → G p q p q p q = true → G p q r s r s = true → G r s r s r s = true → False := by decide +kernel
lemma f3 : ∀ p q r s t u : Fin 3, edge 0 1 p q = true → edge 1 2 r s = true → edge 0 2 t u = true → G p q r s t u = true → False := by decide +kernel
lemma r0f : ∀ u w : Fin 3, ¬(R0 u w = true) → u = 1 ∨ w = 1 := by decide
lemma r_of : ∀ u w : Fin 3, u ≠ w → (¬(edge 0 1 u w = true) → star 2 u w = true) ∧
    (¬(edge 1 2 u w = true) → star 0 u w = true) ∧ (¬(edge 0 2 u w = true) → star 1 u w = true) := by decide
lemma inter_pts : ∀ u w : Fin 3,
    (edge 0 2 u w = true ↔ star 2 u w = true ∧ star 0 u w = true) ∧
    (edge 1 2 u w = true ↔ star 2 u w = true ∧ star 1 u w = true) ∧
    (edge 0 1 u w = true ↔ star 0 u w = true ∧ star 1 u w = true) ∧
    (R123 u w = true ↔ edge 1 2 u w = true ∧ edge 0 1 u w = true) ∧
    (R0 u w = true → star 2 u w = true ∨ star 0 u w = true ∨ star 1 u w = true → edge 0 2 u w = true) ∧
    (edge 0 2 u w = true → R0 u w = true ∧ star 2 u w = true) := by decide

lemma charac (n : ℕ) (x : Fin (n + 1) → Fin 3) :
    (∀ i j k : Fin n, nd (v x i.castSucc) (v x i.succ) (v x j.castSucc) (v x j.succ)
      (v x k.castSucc) (v x k.succ) ∈ ({2, 4, 5} : Finset ℕ)) ↔
    (∀ i : Fin n, R0 (x i.castSucc) (x i.succ) = true) ∨
      (((∀ i : Fin n, star 2 (x i.castSucc) (x i.succ) = true) ∨
        (∀ i : Fin n, star 0 (x i.castSucc) (x i.succ) = true)) ∨
        (∀ i : Fin n, star 1 (x i.castSucc) (x i.succ) = true)) := by
  have hG (i j k : Fin n) : (nd (v x i.castSucc) (v x i.succ) (v x j.castSucc) (v x j.succ)
      (v x k.castSucc) (v x k.succ) ∈ ({2, 4, 5} : Finset ℕ)) ↔
      G (x i.castSucc) (x i.succ) (x j.castSucc) (x j.succ) (x k.castSucc) (x k.succ) = true :=
    decide_eq_true_iff.symm
  constructor
  · intro h
    have h' i j k := (hG i j k).mp (h i j k)
    by_cases h0 : ∀ i : Fin n, R0 (x i.castSucc) (x i.succ) = true
    · exact Or.inl h0
    · right
      obtain ⟨i0, hi0⟩ := not_forall.mp h0
      have hd (j : Fin n) : x j.castSucc ≠ x j.succ := fun heq =>
        f12 _ _ _ _ (r0f _ _ hi0) heq (h' j j j) (h' j i0 i0) (h' i0 i0 i0)
      by_cases hA : ∃ i : Fin n, edge 0 1 (x i.castSucc) (x i.succ) = true
      · by_cases hC : ∃ i : Fin n, edge 1 2 (x i.castSucc) (x i.succ) = true
        · by_cases hE : ∃ i : Fin n, edge 0 2 (x i.castSucc) (x i.succ) = true
          · obtain ⟨iA, hiA⟩ := hA; obtain ⟨iC, hiC⟩ := hC; obtain ⟨iE, hiE⟩ := hE
            exact (f3 _ _ _ _ _ _ hiA hiC hiE (h' iA iC iE)).elim
          · exact Or.inr fun i => (r_of _ _ (hd i)).2.2 fun hh => hE ⟨i, hh⟩
        · exact Or.inl (Or.inr fun i => (r_of _ _ (hd i)).2.1 fun hh => hC ⟨i, hh⟩)
      · exact Or.inl (Or.inl fun i => (r_of _ _ (hd i)).1 fun hh => hA ⟨i, hh⟩)
  · rintro (h | (h | h) | h) i j k
    · exact (hG i j k).mpr (b0 _ _ _ _ _ _ (h i) (h j) (h k))
    · exact (hG i j k).mpr (bs 2 _ _ _ _ _ _ (h i) (h j) (h k))
    · exact (hG i j k).mpr (bs 0 _ _ _ _ _ _ (h i) (h j) (h k))
    · exact (hG i j k).mpr (bs 1 _ _ _ _ _ _ (h i) (h j) (h k))

def N (P : Fin 3 → Fin 3 → Bool) (m : ℕ) (u : Fin 3) : ℕ :=
  ∑ t : Fin m → Fin 3, if ∀ i : Fin m, P ((Fin.cons u t : Fin (m + 1) → Fin 3) i.castSucc)
    ((Fin.cons u t : Fin (m + 1) → Fin 3) i.succ) = true then 1 else 0

def T (P : Fin 3 → Fin 3 → Bool) (m : ℕ) : ℕ := N P m 0 + N P m 1 + N P m 2

def L (P : Fin 3 → Fin 3 → Bool) (m : ℕ) : Finset (Fin (m + 1) → Fin 3) :=
  Finset.univ.filter fun x => ∀ i : Fin m, P (x i.castSucc) (x i.succ) = true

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
    · rw [if_pos hw]
      refine Finset.sum_congr rfl fun s _ => if_congr ?_ rfl rfl
      rw [consWin, Fin.cons_zero]; exact ⟨fun hh => hh.2, fun hh => ⟨hw, hh⟩⟩
    · rw [if_neg hw]
      refine Finset.sum_eq_zero fun s _ => if_neg fun hh => ?_
      rw [consWin, Fin.cons_zero] at hh; exact hw hh.1
  rw [hsucc, Fin.sum_univ_three, h.1, h.2.1, h.2.2]

lemma cardP (P : Fin 3 → Fin 3 → Bool) (m : ℕ) : (L P m).card = T P m := by
  rw [L, Finset.card_filter, consSum m, Fin.sum_univ_three]; rfl

lemma interL (P Q R : Fin 3 → Fin 3 → Bool) (m : ℕ)
    (h : ∀ u w : Fin 3, R u w = true ↔ P u w = true ∧ Q u w = true) : L P m ∩ L Q m = L R m := by
  ext x; simp only [L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hh i => (h _ _).mpr ⟨hh.1 i, hh.2 i⟩, fun hh => ⟨fun i => ((h _ _).mp (hh i)).1, fun i => ((h _ _).mp (hh i)).2⟩⟩

lemma T_R0 (m : ℕ) (hm : 1 ≤ m) : T R0 m = 2 ^ (m + 1) := by
  have hs : ∀ k, N R0 k 0 + N R0 k 2 = 2 ^ (k + 1) := fun k => by
    induction k with
    | zero => simp [N0]
    | succ k ih =>
      have h0 := N_eq R0 k 0 true false true (by decide)
      have h2 := N_eq R0 k 2 true false true (by decide)
      simp at h0 h2; rw [h0, h2, ih]; ring
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h0 := N_eq R0 k 0 true false true (by decide)
  have h1 := N_eq R0 k 1 false false false (by decide)
  have h2 := N_eq R0 k 2 true false true (by decide)
  simp [T] at h0 h1 h2 ⊢; rw [h0, h1, h2, hs k]; ring

lemma star_rec (c : Fin 3) (m : ℕ) :
    T (star c) (m + 1) = T (star c) m + N (star c) m c ∧
    N (star c) (m + 1) c + N (star c) m c = T (star c) m := by
  fin_cases c
  · have h0 := N_eq (star 0) m 0 false true true (by decide)
    have h1 := N_eq (star 0) m 1 true false false (by decide)
    have h2 := N_eq (star 0) m 2 true false false (by decide)
    simp [T] at h0 h1 h2 ⊢; omega
  · have h0 := N_eq (star 1) m 0 false true false (by decide)
    have h1 := N_eq (star 1) m 1 true false true (by decide)
    have h2 := N_eq (star 1) m 2 false true false (by decide)
    simp [T] at h0 h1 h2 ⊢; omega
  · have h0 := N_eq (star 2) m 0 false false true (by decide)
    have h1 := N_eq (star 2) m 1 false false true (by decide)
    have h2 := N_eq (star 2) m 2 true true false (by decide)
    simp [T] at h0 h1 h2 ⊢; omega

lemma T_star_rec (c : Fin 3) (m : ℕ) : T (star c) (m + 2) = 2 * T (star c) m := by
  have h1 := (star_rec c (m + 1)).1; have h2 := (star_rec c m).1; have h3 := (star_rec c m).2
  rw [show m + 1 + 1 = m + 2 by omega] at h1; omega

lemma T_star_1 (c : Fin 3) : T (star c) 1 = 4 := by
  have h := (star_rec c 0).1; rw [T0, N0] at h; exact h

lemma T_star_even (c : Fin 3) (k : ℕ) : T (star c) (2 * k) = 3 * 2 ^ k := by
  induction k with
  | zero => simp [T0]
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by omega, T_star_rec, ih]; ring

lemma T_star_odd (c : Fin 3) (k : ℕ) : T (star c) (2 * k + 1) = 4 * 2 ^ k := by
  induction k with
  | zero => simp [T_star_1]
  | succ k ih => rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, T_star_rec, ih]; ring

lemma T_edge (a b : Fin 3) (hab : a < b) (m : ℕ) : T (edge a b) (m + 1) = 2 := by
  have hconst : ∀ k, N (edge a b) k a + N (edge a b) k b = 2 ∧ T (edge a b) (k + 1) = N (edge a b) k a + N (edge a b) k b := by
    intro k
    have step : ∀ j, N (edge a b) (j + 1) a + N (edge a b) (j + 1) b = N (edge a b) j a + N (edge a b) j b ∧
        T (edge a b) (j + 1) = N (edge a b) j a + N (edge a b) j b := fun j => by
      fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
      · have h0 := N_eq (edge 0 1) j 0 false true false (by decide)
        have h1 := N_eq (edge 0 1) j 1 true false false (by decide)
        have h2 := N_eq (edge 0 1) j 2 false false false (by decide)
        simp [T] at h0 h1 h2 ⊢; omega
      · have h0 := N_eq (edge 0 2) j 0 false false true (by decide)
        have h1 := N_eq (edge 0 2) j 1 false false false (by decide)
        have h2 := N_eq (edge 0 2) j 2 true false false (by decide)
        simp [T] at h0 h1 h2 ⊢; omega
      · have h0 := N_eq (edge 1 2) j 0 false false false (by decide)
        have h1 := N_eq (edge 1 2) j 1 false false true (by decide)
        have h2 := N_eq (edge 1 2) j 2 false true false (by decide)
        simp [T] at h0 h1 h2 ⊢; omega
    have hsum : N (edge a b) k a + N (edge a b) k b = 2 := by
      induction k with | zero => simp [N0] | succ j ih => rw [(step j).1, ih]
    exact ⟨hsum, (step k).2⟩
  rw [(hconst m).2, (hconst m).1]

lemma T_R123 (m : ℕ) : T R123 (m + 1) = 0 := by
  have h0 := N_eq R123 m 0 false false false (by decide)
  have h1 := N_eq R123 m 1 false false false (by decide)
  have h2 := N_eq R123 m 2 false false false (by decide)
  simp [T, h0, h1, h2]

lemma hA_eq (m : ℕ) (hm : 1 ≤ m) : a m + 8 = 2 ^ (m + 1) + T (star 2) m + T (star 0) m + T (star 1) m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hU : (Finset.univ.filter fun x : Fin (k + 1 + 1) → Fin 3 => ∀ i j l : Fin (k + 1),
      nd (v x i.castSucc) (v x i.succ) (v x j.castSucc) (v x j.succ) (v x l.castSucc) (v x l.succ) ∈ ({2, 4, 5} : Finset ℕ)) =
      L R0 (k + 1) ∪ (L (star 2) (k + 1) ∪ L (star 0) (k + 1) ∪ L (star 1) (k + 1)) := by
    ext x; simp only [L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; exact charac (k + 1) x
  have hI0 : L R0 (k + 1) ∩ (L (star 2) (k + 1) ∪ L (star 0) (k + 1) ∪ L (star 1) (k + 1)) = L (edge 0 2) (k + 1) := by
    ext x; simp only [L, Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, (h1 | h2) | h3⟩ i
      · exact (inter_pts _ _).2.2.2.2.1 (h0 i) (Or.inl (h1 i))
      · exact (inter_pts _ _).2.2.2.2.1 (h0 i) (Or.inr (Or.inl (h2 i)))
      · exact (inter_pts _ _).2.2.2.2.1 (h0 i) (Or.inr (Or.inr (h3 i)))
    · exact fun h => ⟨fun i => ((inter_pts _ _).2.2.2.2.2 (h i)).1, Or.inl (Or.inl fun i => ((inter_pts _ _).2.2.2.2.2 (h i)).2)⟩
  have hD : (L (star 2) (k + 1) ∪ L (star 0) (k + 1)) ∩ L (star 1) (k + 1) = L (edge 1 2) (k + 1) ∪ L (edge 0 1) (k + 1) := by
    ext x; simp only [L, Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1 | h2, h3⟩
      · exact Or.inl fun i => (inter_pts _ _).2.1.mpr ⟨h1 i, h3 i⟩
      · exact Or.inr fun i => (inter_pts _ _).2.2.1.mpr ⟨h2 i, h3 i⟩
    · rintro (h | h)
      · exact ⟨Or.inl fun i => ((inter_pts _ _).2.1.mp (h i)).1, fun i => ((inter_pts _ _).2.1.mp (h i)).2⟩
      · exact ⟨Or.inr fun i => ((inter_pts _ _).2.2.1.mp (h i)).1, fun i => ((inter_pts _ _).2.2.1.mp (h i)).2⟩
  have c1 := Finset.card_union_add_card_inter (L R0 (k + 1)) (L (star 2) (k + 1) ∪ L (star 0) (k + 1) ∪ L (star 1) (k + 1))
  have c2 := Finset.card_union_add_card_inter (L (star 2) (k + 1) ∪ L (star 0) (k + 1)) (L (star 1) (k + 1))
  have c3 := Finset.card_union_add_card_inter (L (star 2) (k + 1)) (L (star 0) (k + 1))
  have c4 := Finset.card_union_add_card_inter (L (edge 1 2) (k + 1)) (L (edge 0 1) (k + 1))
  rw [← hU, hI0] at c1; rw [hD] at c2
  rw [interL _ _ _ _ fun u w => (inter_pts u w).1] at c3
  rw [interL _ _ _ _ fun u w => (inter_pts u w).2.2.2.1] at c4
  simp only [cardP, T_R0 (k + 1) (by omega), T_edge 0 2 (by decide) k, T_edge 1 2 (by decide) k,
    T_edge 0 1 (by decide) k, T_R123 k] at c1 c2 c3 c4
  change a (k + 1) + 2 = _ at c1; omega

end P1A211526

open OMA.S_oeis_a211526 P1A211526 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a211526.main := by
  have hAq (m : ℕ) (hm : 1 ≤ m) : (a m : ℚ) = 2 ^ (m + 1) + T (star 2) m + T (star 0) m + T (star 1) m - 8 := by
    have h : (a m : ℚ) + 8 = 2 ^ (m + 1) + T (star 2) m + T (star 0) m + T (star 1) m := by exact_mod_cast hA_eq m hm
    linarith
  have hEven (k : ℕ) (hk : 1 ≤ k) : (a (2 * k) : ℚ) = 2 ^ (2 * k + 1) + 9 * 2 ^ k - 8 := by
    rw [hAq (2 * k) (by omega), show (T (star 2) (2 * k) : ℚ) = 3 * 2 ^ k by exact_mod_cast T_star_even 2 k,
      show (T (star 0) (2 * k) : ℚ) = 3 * 2 ^ k by exact_mod_cast T_star_even 0 k,
      show (T (star 1) (2 * k) : ℚ) = 3 * 2 ^ k by exact_mod_cast T_star_even 1 k]; ring
  have hOdd (k : ℕ) : (a (2 * k + 1) : ℚ) = 2 ^ (2 * k + 2) + 12 * 2 ^ k - 8 := by
    rw [hAq (2 * k + 1) (by omega), show (T (star 2) (2 * k + 1) : ℚ) = 4 * 2 ^ k by exact_mod_cast T_star_odd 2 k,
      show (T (star 0) (2 * k + 1) : ℚ) = 4 * 2 ^ k by exact_mod_cast T_star_odd 0 k,
      show (T (star 1) (2 * k + 1) : ℚ) = 4 * 2 ^ k by exact_mod_cast T_star_odd 1 k]; ring
  refine ⟨?_, ?_, ?_⟩
  · let F : ℚ⟦X⟧ := mk fun n => (a (n + 1) : ℚ)
    have hr4 (m : ℕ) (hm : 4 ≤ m) : (a (m + 1) : ℚ) - 3 * a m + 6 * a (m - 2) - 4 * a (m - 3) = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      simp only [show k + 4 + 1 = k + 5 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega,
        hAq (k + 5) (by omega), hAq (k + 4) (by omega), hAq (k + 2) (by omega), hAq (k + 1) (by omega)]
      have r (c : Fin 3) (j : ℕ) : (T (star c) (j + 2) : ℚ) = 2 * T (star c) j := by exact_mod_cast T_star_rec c j
      linear_combination r 2 (k + 3) - 3 * r 2 (k + 2) + 2 * r 2 (k + 1) +
        r 0 (k + 3) - 3 * r 0 (k + 2) + 2 * r 0 (k + 1) + r 1 (k + 3) - 3 * r 1 (k + 2) + 2 * r 1 (k + 1)
    have gfb : F * ((1 - X) * (1 - 2 * X) * (1 - 2 * X ^ 2)) = 2 * (4 - 3 * X - 11 * X ^ 2 + 6 * X ^ 3) := by
      have e : F * ((1 - X) * (1 - 2 * X) * (1 - 2 * X ^ 2)) =
          F - C (3 : ℚ) * (F * X ^ 1) + C 6 * (F * X ^ 3) - C 4 * (F * X ^ 4) := by
        rw [map_ofNat C 3, map_ofNat C 6, map_ofNat C 4]; ring
      have e2 : (2 * (4 - 3 * X - 11 * X ^ 2 + 6 * X ^ 3) : ℚ⟦X⟧) =
          C 8 * X ^ 0 - C 6 * X ^ 1 - C 22 * X ^ 2 + C 12 * X ^ 3 := by
        rw [map_ofNat C 8, map_ofNat C 6, map_ofNat C 22, map_ofNat C 12]; ring
      rw [e, e2]; ext m
      simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
      rcases Nat.lt_or_ge m 4 with hm | hm
      · have ha1 : (a 1 : ℚ) = 8 := by have := hOdd 0; norm_num at this; exact this
        have ha2 : (a 2 : ℚ) = 18 := by have := hEven 1 (by omega); norm_num at this; exact this
        have ha3 : (a 3 : ℚ) = 32 := by have := hOdd 1; norm_num at this; exact this
        have ha4 : (a 4 : ℚ) = 60 := by have := hEven 2 (by omega); norm_num at this; exact this
        interval_cases m <;> norm_num [ha1, ha2, ha3, ha4]
      · simp (disch := omega) only [if_pos, if_neg]
        simp only [show m - 1 + 1 = m by omega, show m - 3 + 1 = m - 2 by omega, show m - 4 + 1 = m - 3 by omega]
        linarith [hr4 m hm]
    change X * F * _ = _; linear_combination X * gfb
  · rintro n hn ⟨k, rfl⟩
    rw [show (k + k) / 2 = k by omega, show k + k = 2 * k by omega, hEven k (by omega)]; ring
  · rintro n _ ⟨k, rfl⟩
    rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, hOdd k]; ring
