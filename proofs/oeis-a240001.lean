import OMAStatements.S_oeis_a240001

namespace OMA.S_oeis_a240001
open PowerSeries Finset

lemma sum_Iio {m} (j : Fin m) (h : Fin m → ℕ) : ∑ x ∈ Iio j, h x = ∑ x, if x < j then h x else 0 := by
  rw [← sum_filter]; congr 1; ext x; simp
lemma sum_Iio_0 {m} (h : Fin (m + 1) → ℕ) : ∑ x ∈ Iio (0 : Fin (m + 1)), h x = 0 := by rw [sum_Iio]; simp [Fin.not_lt_zero]
lemma sum_Iio_s {m} (t : Fin m) (h : Fin (m + 1) → ℕ) : ∑ x ∈ Iio t.succ, h x = h 0 + ∑ x ∈ Iio t, h x.succ := by
  rw [sum_Iio, sum_Iio, Fin.sum_univ_succ]; simp only [Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]

def dget (D : Fin 2 → Fin 4) (p : ℕ) := if h : p < 2 then (D ⟨p, h⟩).val else 0
def dg (D : Fin 2 → Fin 4) {m} (g : Fin m → Fin 2 → Fin 4) (t : Fin m) (s : Fin 2) : ℕ :=
  (if t.val ≤ s.val then dget D (s.val - t.val) else 0) +
    ∑ t' ∈ Iio t, ∑ s' ∈ Iio s, if t.val - t'.val = s.val - s'.val then (g t' s').val else 0
def nxt (A v : Fin 2 → Fin 4) : Fin 2 → Fin 4 := fun s => A s + v s
def nxtD (D v : Fin 2 → Fin 4) : Fin 2 → Fin 4 := ![0, D 0 + v 0]

lemma diag_step (D v : Fin 2 → Fin 4) (t : ℕ) (s : Fin 2) :
    ((if t + 1 ≤ s.val then dget D (s.val - (t + 1)) else 0) +
      ∑ s' ∈ Iio s, if t + 1 = s.val - s'.val then (v s').val else 0) % 4 =
    (if t ≤ s.val then dget (nxtD D v) (s.val - t) else 0) % 4 := by
  have hs := s.isLt
  have dn p (hp : p < 2) : dget (nxtD D v) p = if p = 0 then 0 else (dget D (p - 1) + dget v (p - 1)) % 4 := by interval_cases p <;> rfl
  by_cases h : t + 1 ≤ s.val
  · have hsum : ∑ s' ∈ Iio s, (if t + 1 = s.val - s'.val then (v s').val else 0) = dget v (s.val - (t + 1)) := by
      rw [sum_eq_single_of_mem (⟨s.val - (t + 1), by omega⟩ : Fin 2) (mem_Iio.2 (Fin.lt_def.2 (by dsimp; omega))) fun b hb hne =>
        if_neg fun hc => hne (Fin.ext (by have := Fin.lt_def.1 (mem_Iio.1 hb); dsimp; omega)),
        if_pos (by simp; omega)]; simp [dget, show s.val - (t + 1) < 2 by omega]
    rw [if_pos h, if_pos (by omega : t ≤ s.val), hsum, dn (s.val - t) (by omega),
      if_neg (by omega), show s.val - t - 1 = s.val - (t + 1) by omega]; omega
  · rw [if_neg h, sum_eq_zero fun _ _ => if_neg (by omega)]
    by_cases h2 : t ≤ s.val
    · rw [if_pos h2, show s.val - t = 0 by omega, dn 0 (by omega), if_pos rfl]; rfl
    · rw [if_neg h2]; rfl

def colOKo {j} (A D : Fin j → Fin 4) (off : ℕ) (v : Fin j → Fin 4) : Prop :=
  ∀ s : Fin j, (v s).val ≠ (1 + (A s).val) % 4 ∧ (v s).val ≠ (off + ∑ s' ∈ Iio s, (v s').val) % 4 ∧ (v s).val ≠ (1 + (D s).val) % 4
instance {j} (A D : Fin j → Fin 4) (off : ℕ) : DecidablePred (colOKo A D off) := fun _ => by unfold colOKo; infer_instance

lemma colOKo_cons {j} (A D : Fin (j + 1) → Fin 4) off (x : Fin 4) (w : Fin j → Fin 4) :
    colOKo A D off (Fin.cons x w : Fin (j + 1) → Fin 4) ↔
      (x.val ≠ (1 + (A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (1 + (D 0).val) % 4) ∧
        colOKo (Fin.tail A) (Fin.tail D) (off + x.val) w := by
  have key (s : Fin j) : (off + ∑ s' ∈ Iio s.succ, ((Fin.cons x w : Fin (j + 1) → Fin 4) s').val) % 4 =
      (off + x.val + ∑ s' ∈ Iio s, (w s').val) % 4 := by rw [sum_Iio_s]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
  have key0 : (off + ∑ s' ∈ Iio (0 : Fin (j + 1)), ((Fin.cons x w : Fin (j + 1) → Fin 4) s').val) % 4 = off % 4 := by rw [sum_Iio_0, Nat.add_zero]
  refine ⟨fun h => ⟨by simpa [key0] using h 0, fun s => by have := h s.succ; rw [key] at this; simpa [Fin.tail] using this⟩,
    fun ⟨h0, h1⟩ s => Fin.cases (by rw [key0]; simpa using h0) (fun s => by rw [key]; simpa [Fin.tail] using h1 s) s⟩

def nest : (j : ℕ) → (Fin j → Fin 4) → (Fin j → Fin 4) → ℕ → ((Fin j → Fin 4) → ℕ) → ℕ
  | 0, _, _, _, F => F Fin.elim0
  | j + 1, A, D, off, F => ∑ x : Fin 4,
      if x.val ≠ (1 + (A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (1 + (D 0).val) % 4 then
        nest j (Fin.tail A) (Fin.tail D) (off + x.val) fun w => F (Fin.cons x w)
      else 0

lemma ssum_nest : ∀ j (A D : Fin j → Fin 4) off F,
    (∑ v : Fin j → Fin 4, if colOKo A D off v then F v else 0) = nest j A D off F
  | 0, _, _, _, F => by
    rw [Fintype.sum_unique]; simp only [nest]; split_ifs with hc
    · exact congrArg F (Subsingleton.elim _ _)
    · exact absurd (fun s => Fin.elim0 s) hc
  | j + 1, A, D, off, F => by
    rw [← (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 4) _ _ fun _ => rfl), Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    by_cases hc : x.val ≠ (1 + (A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (1 + (D 0).val) % 4
    · rw [if_pos hc, ← ssum_nest j]; exact sum_congr rfl fun w _ =>
        if_congr ((colOKo_cons A D off x w).trans (and_iff_right hc)) rfl rfl
    · rw [if_neg hc]; exact sum_eq_zero fun w _ => by
        change (if colOKo A D off (Fin.cons x w) then F (Fin.cons x w) else 0) = 0
        exact if_neg fun h => hc ((colOKo_cons ..).1 h).1

def V (A D : Fin 2 → Fin 4) {m} (g : Fin m → Fin 2 → Fin 4) : Prop :=
  ∀ t : Fin m, ∀ s : Fin 2, (g t s).val ≠ (1 + ((A s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 4 ∧
    (g t s).val ≠ (2 + ∑ s' ∈ Iio s, (g t s').val) % 4 ∧ (g t s).val ≠ (1 + dg D g t s) % 4
instance (A D : Fin 2 → Fin 4) {m} : DecidablePred (@V A D m) := fun _ => by unfold V; infer_instance

lemma V_cons (A D : Fin 2 → Fin 4) {m} (v : Fin 2 → Fin 4) (g : Fin m → Fin 2 → Fin 4) :
    V A D (Fin.cons v g : Fin (m + 1) → Fin 2 → Fin 4) ↔ colOKo A D 2 v ∧ V (nxt A v) (nxtD D v) g := by
  have key (t : Fin m) (s : Fin 2) : (1 + ((A s).val + ∑ t' ∈ Iio t.succ, ((Fin.cons v g : Fin (m + 1) → Fin 2 → Fin 4) t' s).val)) % 4 =
      (1 + ((nxt A v s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 4 := by rw [sum_Iio_s]; simp only [Fin.cons_zero, Fin.cons_succ, nxt, Fin.val_add]; omega
  have key0 (s : Fin 2) : (1 + ((A s).val + ∑ t' ∈ Iio (0 : Fin (m + 1)), ((Fin.cons v g : Fin (m + 1) → Fin 2 → Fin 4) t' s).val)) % 4 = (1 + (A s).val) % 4 := by rw [sum_Iio_0, Nat.add_zero]
  have dkey0 (s : Fin 2) : dg D (Fin.cons v g : Fin (m + 1) → Fin 2 → Fin 4) 0 s = (D s).val := by
    unfold dg dget; rw [sum_Iio_0, Nat.add_zero, Fin.val_zero, if_pos (Nat.zero_le _), Nat.sub_zero, dif_pos s.isLt]
  have dkey (t : Fin m) (s : Fin 2) : (1 + dg D (Fin.cons v g : Fin (m + 1) → Fin 2 → Fin 4) t.succ s) % 4 = (1 + dg (nxtD D v) g t s) % 4 := by
    unfold dg; rw [sum_Iio_s]; simp only [Fin.val_succ, Fin.val_zero, Nat.sub_zero, Nat.add_sub_add_right, Fin.cons_zero, Fin.cons_succ]
    have := diag_step D v t.val s; omega
  refine ⟨fun h => ⟨fun s => by have := h 0 s; rw [key0, dkey0] at this; simpa using this,
      fun t s => by have := h t.succ s; rw [key, dkey] at this; simpa using this⟩,
    fun ⟨h0, h1⟩ t s => Fin.cases (by rw [key0, dkey0]; simpa using h0 s) (fun t => by rw [key, dkey]; simpa using h1 t s) t⟩

def W (m : ℕ) (A D : Fin 2 → Fin 4) := ((univ : Finset (Fin m → Fin 2 → Fin 4)).filter (V A D)).card

lemma W_succ m A D : W (m + 1) A D = ∑ v : Fin 2 → Fin 4, if colOKo A D 2 v then W m (nxt A v) (nxtD D v) else 0 := by
  unfold W; rw [card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
  refine sum_congr rfl fun v _ => ?_; split_ifs with hv
  · refine card_bij' (fun g _ => Fin.tail g) (fun g' _ => Fin.cons v g')
      (fun g hg => by simp only [mem_filter, mem_univ, true_and] at hg ⊢; exact ((V_cons ..).1 ((hg.2 ▸ (Fin.cons_self_tail g).symm) ▸ hg.1)).2)
      (fun g' hg' => by simp only [mem_filter, mem_univ, true_and] at hg' ⊢; exact ⟨(V_cons ..).2 ⟨hv, hg'⟩, by simp⟩)
      (fun g hg => by simp only [mem_filter, mem_univ, true_and] at hg; rw [← hg.2]; exact Fin.cons_self_tail g) (fun _ _ => by simp)
  · rw [card_eq_zero]; ext g; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
    exact fun hg h0 => hv ((V_cons ..).1 ((h0 ▸ (Fin.cons_self_tail g).symm) ▸ hg)).1

lemma a_eq n : a n = W n 0 0 := by
  have dT {m} (f : Fin 2 → Fin m → Fin 4) i j :
      (∑ i' ∈ Iio i, ∑ j' ∈ Iio j, if i.val - i'.val = j.val - j'.val then (f i' j').val else 0) =
      ∑ j' ∈ Iio j, ∑ i' ∈ Iio i, if j.val - j'.val = i.val - i'.val then (f i' j').val else 0 := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> omega
  unfold a W
  refine card_bij' (fun f _ t s => f s t) (fun g _ i j => g j i) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro f hf; simp only [mem_filter, mem_univ, true_and, good, V, dg, dget, Pi.zero_apply, Fin.val_zero, zero_add, dite_eq_ite, ite_self] at hf ⊢
    exact fun t s => let ⟨h1, h2, h3⟩ := hf s t; ⟨h1, h2, by rwa [dT] at h3⟩
  · intro g hg; simp only [mem_filter, mem_univ, true_and, good, V, dg, dget, Pi.zero_apply, Fin.val_zero, zero_add, dite_eq_ite, ite_self] at hg ⊢
    exact fun i j => let ⟨h1, h2, h3⟩ := hg j i; ⟨h1, h2, by rwa [dT]⟩

def reach (a0 a1 d1 : Fin 4) : Bool :=
  (a0 = 0 ∧ a1 ≠ 1 ∧ d1 = 0) || (a0 = 2 ∧ ((a1 ≠ 1 ∧ d1 = 0) || d1 = 3)) || (a0 = 3 ∧ d1 = 3)
def z := ![0, 0, 0, 0]
def zz := ![z, z, z, z]
def j x := ![x, 0, 0, 0]
def k x y := ![x, 0, 0, y]
def l x := ![0, 0, 0, x]
def T1 : Fin 4 → Fin 4 → Fin 4 → ℕ := ![![j 5, z, j 3, j 3], zz, ![k 2 1, l 2, k 1 1, k 1 2], ![l 2, l 1, l 1, l 2]]
def T2 : Fin 4 → Fin 4 → Fin 4 → ℕ := ![![j 13, z, j 6, j 5], zz, ![k 3 1, l 3, k 1 1, k 1 3], ![l 3, l 1, l 1, l 3]]
def T3 : Fin 4 → Fin 4 → Fin 4 → ℕ := ![![j 25, z, j 10, j 8], zz, ![k 4 1, l 4, k 1 1, k 1 4], ![l 4, l 1, l 1, l 4]]
def T4 : Fin 4 → Fin 4 → Fin 4 → ℕ := ![![j 42, z, j 15, j 12], zz, ![k 5 1, l 5, k 1 1, k 1 5], ![l 5, l 1, l 1, l 5]]

set_option maxHeartbeats 8000000 in
lemma checks : ∀ a0 a1 d1 : Fin 4, reach a0 a1 d1 = true →
    nest 2 ![a0, a1] ![0, d1] 2 (fun v => if reach (nxt ![a0, a1] v 0) (nxt ![a0, a1] v 1) (nxtD ![0, d1] v 1) = true then 0 else 1) = 0 ∧
    nest 2 ![a0, a1] ![0, d1] 2 (fun _ => 1) = T1 a0 a1 d1 ∧
    nest 2 ![a0, a1] ![0, d1] 2 (fun v => T1 (nxt ![a0, a1] v 0) (nxt ![a0, a1] v 1) (nxtD ![0, d1] v 1)) = T2 a0 a1 d1 ∧
    nest 2 ![a0, a1] ![0, d1] 2 (fun v => T2 (nxt ![a0, a1] v 0) (nxt ![a0, a1] v 1) (nxtD ![0, d1] v 1)) = T3 a0 a1 d1 ∧
    nest 2 ![a0, a1] ![0, d1] 2 (fun v => T3 (nxt ![a0, a1] v 0) (nxt ![a0, a1] v 1) (nxtD ![0, d1] v 1)) = T4 a0 a1 d1 ∧
    nest 2 ![a0, a1] ![0, d1] 2 (fun v => T4 (nxt ![a0, a1] v 0) (nxt ![a0, a1] v 1) (nxtD ![0, d1] v 1)) + T1 a0 a1 d1 + 6 * T3 a0 a1 d1 = 4 * T2 a0 a1 d1 + 4 * T4 a0 a1 d1 := by
  decide +kernel

lemma veta (A : Fin 2 → Fin 4) : A = ![A 0, A 1] := funext fun s => by fin_cases s <;> rfl
lemma vetaD (D : Fin 2 → Fin 4) (h : D 0 = 0) : D = ![0, D 1] := funext fun s => by fin_cases s; exact h; rfl
def R (A D : Fin 2 → Fin 4) : Prop := D 0 = 0 ∧ reach (A 0) (A 1) (D 1) = true

lemma R_nxt A D v (hA : R A D) (hv : colOKo A D 2 v) : R (nxt A v) (nxtD D v) := by
  have h := (checks (A 0) (A 1) (D 1) hA.2).1
  rw [← ssum_nest, ← veta A, ← vetaD D hA.1] at h
  have e := (sum_eq_zero_iff.1 h) v (mem_univ v); rw [if_pos hv] at e
  refine ⟨rfl, by_contra fun hc => one_ne_zero (by rwa [if_neg hc] at e)⟩

lemma W_sR m A D (F : (Fin 2 → Fin 4) → (Fin 2 → Fin 4) → ℕ) (hF : ∀ B E, R B E → W m B E = F B E) (hA : R A D) :
    W (m + 1) A D = nest 2 ![A 0, A 1] ![0, D 1] 2 fun v => F (nxt ![A 0, A 1] v) (nxtD ![0, D 1] v) := by
  rw [W_succ, ← veta A, ← vetaD D hA.1, ← ssum_nest]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · exact hF _ _ (R_nxt A D v hA hv)
  · rfl

lemma W1 A D (h : R A D) : W 1 A D = T1 (A 0) (A 1) (D 1) :=
  (W_sR 0 A D (fun _ _ => 1) (fun B E _ => by rw [W, filter_true_of_mem fun _ _ t => Fin.elim0 t]; simp) h).trans (checks _ _ _ h.2).2.1
lemma W2 A D (h : R A D) : W 2 A D = T2 (A 0) (A 1) (D 1) := (W_sR 1 A D (fun B E => T1 (B 0) (B 1) (E 1)) W1 h).trans (checks _ _ _ h.2).2.2.1
lemma W3 A D (h : R A D) : W 3 A D = T3 (A 0) (A 1) (D 1) := (W_sR 2 A D (fun B E => T2 (B 0) (B 1) (E 1)) W2 h).trans (checks _ _ _ h.2).2.2.2.1
lemma W4 A D (h : R A D) : W 4 A D = T4 (A 0) (A 1) (D 1) := (W_sR 3 A D (fun B E => T3 (B 0) (B 1) (E 1)) W3 h).trans (checks _ _ _ h.2).2.2.2.2.1

lemma W_rec n A D (hA : R A D) : W (n + 5) A D + W (n + 1) A D + 6 * W (n + 3) A D = 4 * W (n + 2) A D + 4 * W (n + 4) A D := by
  induction n generalizing A D with
  | zero => rw [show (0 : ℕ) + 5 = 4 + 1 from rfl, W_sR 4 A D (fun B E => T4 (B 0) (B 1) (E 1)) W4 hA, W1 _ _ hA, W2 _ _ hA, W3 _ _ hA, W4 _ _ hA]; exact (checks _ _ _ hA.2).2.2.2.2.2
  | succ n ih =>
    rw [W_succ (n + 5), W_succ (n + 1), W_succ (n + 3), W_succ (n + 2), W_succ (n + 4), mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : colOKo A D 2 v
    · simp only [if_pos hv]; exact ih _ _ (R_nxt A D v hA hv)
    · simp [hv]

lemma R0 : R 0 0 := by unfold R; decide +kernel
lemma a_rec n : (a (n + 5) : ℤ) + a (n + 1) + 6 * a (n + 3) = 4 * a (n + 2) + 4 * a (n + 4) := by
  exact_mod_cast (by simp only [a_eq]; exact W_rec n 0 0 R0 : a (n + 5) + a (n + 1) + 6 * a (n + 3) = 4 * a (n + 2) + 4 * a (n + 4))

theorem conjecture :
    mk (fun n => if n = 0 then (0 : ℚ) else a n) * (1 - X) ^ 4 = X * (5 - 7 * X + 3 * X ^ 2) ∧
    ∀ n : ℕ, 4 < n → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  refine ⟨?_, fun n hn => ?_⟩
  · set A := mk fun n => if n = 0 then (0 : ℚ) else a n with hA
    have a1 : a 1 = 5 := by rw [a_eq, W1 0 0 R0]; rfl
    have a2 : a 2 = 13 := by rw [a_eq, W2 0 0 R0]; rfl
    have a3 : a 3 = 25 := by rw [a_eq, W3 0 0 R0]; rfl
    have a4 : a 4 = 42 := by rw [a_eq, W4 0 0 R0]; rfl
    rw [show A * (1 - X) ^ 4 = A - A * X ^ 1 * C 4 + A * X ^ 2 * C 6 - A * X ^ 3 * C 4 + A * X ^ 4 by simp only [map_ofNat]; ring,
      show (X * (5 - 7 * X + 3 * X ^ 2) : ℚ⟦X⟧) = X ^ 1 * C 5 - X ^ 2 * C 7 + X ^ 3 * C 3 by simp only [map_ofNat]; ring]
    ext n; simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
    rcases n with _ | _ | _ | _ | _ | n
    · simp
    · simp [a1] <;> norm_num
    · simp [a1, a2] <;> norm_num
    · simp [a1, a2, a3] <;> norm_num
    · simp [a1, a2, a3, a4] <;> norm_num
    · have hq : (a (n + 5) : ℚ) + a (n + 1) + 6 * a (n + 3) = 4 * a (n + 2) + 4 * a (n + 4) := by exact_mod_cast a_rec n
      simp (disch := omega) only [if_pos, if_neg]
      simp only [show n + 5 - 1 = n + 4 by omega, show n + 5 - 2 = n + 3 by omega, show n + 5 - 3 = n + 2 by omega, show n + 5 - 4 = n + 1 by omega]
      linear_combination hq
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega]
    linear_combination a_rec k

end OMA.S_oeis_a240001

theorem OMA.solution : type_of% @OMA.S_oeis_a240001.main := OMA.S_oeis_a240001.conjecture
