import OMAStatements.S_oeis_a242235

-- Credit: @Dariusthedoggie
-- Proof: transfer on the last five entries; for m >= 1 appending an entry keeps validity iff the last six entries contain all values. Weight functions H k (number of k-step extensions, determined by the repeat pattern of the last five entries) satisfy T (H k) = H (k+1) and H 5 = H 4 + ... + H 0 (kernel-checked over all 3125 states), giving the 5-bonacci recurrence; base values from the 15 valid arrays of length 6.

namespace OMA.P242235

open OMA.S_oeis_a242235 PowerSeries

abbrev Q := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5

def allv (a b c d e f : Fin 5) : Prop := ∀ v : Fin 5, a = v ∨ b = v ∨ c = v ∨ d = v ∨ e = v ∨ f = v

instance (a b c d e f : Fin 5) : Decidable (allv a b c d e f) := by unfold allv; infer_instance

def T (g : Q → ℤ) (q : Q) : ℤ :=
  ∑ f : Fin 5, if allv q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 f then
    g (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, f) else 0

def valid {L : ℕ} (x : Fin L → Fin 5) : Prop := AllInWindows x ∧ NewInOrder x

instance {L : ℕ} (x : Fin L → Fin 5) : Decidable (valid x) := by unfold valid; infer_instance

def last5 {m : ℕ} (y : Fin (m + 5) → Fin 5) : Q :=
  (y ⟨m, by omega⟩, y ⟨m + 1, by omega⟩, y ⟨m + 2, by omega⟩, y ⟨m + 3, by omega⟩,
    y ⟨m + 4, by omega⟩)

def S (g : Q → ℤ) (m : ℕ) : ℤ :=
  ∑ y : Fin (m + 5) → Fin 5, (if valid y then (1 : ℤ) else 0) * g (last5 y)

lemma snoc_apply {m : ℕ} (y : Fin (m + 5) → Fin 5) (v : Fin 5) (j : Fin (m + 6)) :
    (Fin.snoc y v : Fin (m + 6) → Fin 5) j = if h : (j : ℕ) < m + 5 then y ⟨j, h⟩ else v := by
  unfold Fin.snoc
  split <;> rfl

lemma yget {L : ℕ} (y : Fin L → Fin 5) {i k : ℕ} (hi : i < L) (hk : k < L) (h : i = k) :
    y ⟨i, hi⟩ = y ⟨k, hk⟩ := by
  subst h; rfl

lemma valid_snoc {m : ℕ} (hm : 1 ≤ m) (y : Fin (m + 5) → Fin 5) (v : Fin 5) :
    valid (Fin.snoc y v : Fin (m + 6) → Fin 5) ↔
      valid y ∧ allv (last5 y).1 (last5 y).2.1 (last5 y).2.2.1 (last5 y).2.2.2.1
        (last5 y).2.2.2.2 v := by
  unfold valid AllInWindows NewInOrder last5 allv
  simp only
  constructor
  · rintro ⟨hA, hN⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi w
      obtain ⟨j, hj1, hj2, hj⟩ := hA ⟨i, by omega⟩ (by first | omega | (simp; omega) | simp) w
      simp only at hj1 hj2
      rw [snoc_apply, dif_pos (by omega)] at hj
      exact ⟨⟨j, by omega⟩, hj1, hj2, hj⟩
    · intro j w hw
      have := hN ⟨j, by omega⟩ w (by rw [snoc_apply, dif_pos (by first | omega | (simp; omega) | simp)]; exact hw)
      obtain ⟨k, hk, hkw⟩ := this
      rw [snoc_apply, dif_pos (by simp [Fin.lt_def] at hk; omega)] at hkw
      refine ⟨⟨k, by simp [Fin.lt_def] at hk; omega⟩, ?_, hkw⟩
      simp [Fin.lt_def] at hk ⊢; omega
    · intro w
      obtain ⟨j, hj1, hj2, hj⟩ := hA ⟨m, by omega⟩ (by simp) w
      simp only at hj1 hj2
      rw [snoc_apply] at hj
      have hc : (j : ℕ) = m ∨ (j : ℕ) = m + 1 ∨ (j : ℕ) = m + 2 ∨ (j : ℕ) = m + 3 ∨
          (j : ℕ) = m + 4 ∨ (j : ℕ) = m + 5 := by omega
      rcases hc with h | h | h | h | h | h
      · rw [dif_pos (by omega), yget y _ (by omega) h] at hj; exact Or.inl hj
      · rw [dif_pos (by omega), yget y _ (by omega) h] at hj; exact Or.inr (Or.inl hj)
      · rw [dif_pos (by omega), yget y _ (by omega) h] at hj; exact Or.inr (Or.inr (Or.inl hj))
      · rw [dif_pos (by omega), yget y _ (by omega) h] at hj
        exact Or.inr (Or.inr (Or.inr (Or.inl hj)))
      · rw [dif_pos (by omega), yget y _ (by omega) h] at hj
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hj))))
      · rw [dif_neg (by omega)] at hj
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hj))))
  · rintro ⟨⟨hA, hN⟩, hv⟩
    refine ⟨?_, ?_⟩
    · intro i hi w
      by_cases him : (i : ℕ) < m
      · obtain ⟨j, hj1, hj2, hj⟩ := hA ⟨i, by omega⟩ (by first | omega | (simp; omega) | simp) w
        refine ⟨⟨j, by omega⟩, hj1, hj2, ?_⟩
        rw [snoc_apply, dif_pos (by first | omega | (simp; omega) | simp)]
        exact hj
      · have hi' : (i : ℕ) = m := by omega
        rcases hv w with h | h | h | h | h | h
        · exact ⟨⟨m, by omega⟩, by first | omega | (simp; omega) | simp, by first | omega | (simp; omega) | simp,
            by rw [snoc_apply, dif_pos (by simp)]; exact h⟩
        · exact ⟨⟨m + 1, by omega⟩, by first | omega | (simp; omega) | simp, by first | omega | (simp; omega) | simp,
            by rw [snoc_apply, dif_pos (by simp)]; exact h⟩
        · exact ⟨⟨m + 2, by omega⟩, by first | omega | (simp; omega) | simp, by first | omega | (simp; omega) | simp,
            by rw [snoc_apply, dif_pos (by simp)]; exact h⟩
        · exact ⟨⟨m + 3, by omega⟩, by first | omega | (simp; omega) | simp, by first | omega | (simp; omega) | simp,
            by rw [snoc_apply, dif_pos (by simp)]; exact h⟩
        · exact ⟨⟨m + 4, by omega⟩, by first | omega | (simp; omega) | simp, by first | omega | (simp; omega) | simp,
            by rw [snoc_apply, dif_pos (by simp)]; exact h⟩
        · exact ⟨⟨m + 5, by omega⟩, by first | omega | (simp; omega) | simp, by first | omega | (simp; omega) | simp,
            by rw [snoc_apply, dif_neg (by simp)]; exact h⟩
    · intro j w hw
      rw [snoc_apply] at hw
      by_cases hj : (j : ℕ) < m + 5
      · rw [dif_pos hj] at hw
        obtain ⟨k, hk, hkw⟩ := hN ⟨j, hj⟩ w hw
        refine ⟨⟨k, by omega⟩, ?_, ?_⟩
        · simp [Fin.lt_def] at hk ⊢; omega
        · rw [snoc_apply, dif_pos (by simp)]; exact hkw
      · obtain ⟨k, _, hk2, hkw⟩ := hA ⟨0, by omega⟩ (by first | omega | (simp; omega) | simp) w
        refine ⟨⟨k, by omega⟩, ?_, ?_⟩
        · simp [Fin.lt_def]; omega
        · rw [snoc_apply, dif_pos (by simp)]; exact hkw

lemma S_succ (g : Q → ℤ) (m : ℕ) (hm : 1 ≤ m) : S g (m + 1) = S (T g) m := by
  unfold S
  rw [← (Fin.snocEquiv (fun _ : Fin (m + 6) => Fin 5)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  unfold T
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hl : last5 (Fin.snoc y v : Fin (m + 6) → Fin 5) =
      ((last5 y).2.1, (last5 y).2.2.1, (last5 y).2.2.2.1, (last5 y).2.2.2.2, v) := by
    unfold last5
    simp only [snoc_apply]
    rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega),
      dif_neg (by omega)]
  rw [show (Fin.snocEquiv (fun _ : Fin (m + 6) => Fin 5)) (v, y) = Fin.snoc y v from rfl, hl]
  by_cases h1 : valid y <;>
  by_cases h2 : allv (last5 y).1 (last5 y).2.1 (last5 y).2.2.1 (last5 y).2.2.2.1
        (last5 y).2.2.2.2 v <;>
    simp [valid_snoc hm, h1, h2]

def eqc (u v : Fin 5) : ℕ := if u = v then 1 else 0

def np (q : Q) : ℕ :=
  eqc q.1 q.2.1 + eqc q.1 q.2.2.1 + eqc q.1 q.2.2.2.1 + eqc q.1 q.2.2.2.2 +
  eqc q.2.1 q.2.2.1 + eqc q.2.1 q.2.2.2.1 + eqc q.2.1 q.2.2.2.2 +
  eqc q.2.2.1 q.2.2.2.1 + eqc q.2.2.1 q.2.2.2.2 + eqc q.2.2.2.1 q.2.2.2.2

/-- Shape of the last five entries: 0 if distinct, `a + 1` if exactly one value repeats and its
first occurrence is at position `a`, 5 otherwise. -/
def ty (q : Q) : ℕ :=
  if np q = 0 then 0
  else if np q = 1 then
    (if eqc q.1 q.2.1 + eqc q.1 q.2.2.1 + eqc q.1 q.2.2.2.1 + eqc q.1 q.2.2.2.2 = 1 then 1
     else if eqc q.2.1 q.2.2.1 + eqc q.2.1 q.2.2.2.1 + eqc q.2.1 q.2.2.2.2 = 1 then 2
     else if eqc q.2.2.1 q.2.2.2.1 + eqc q.2.2.1 q.2.2.2.2 = 1 then 3 else 4)
  else 5

def E : ℕ → ℤ
  | 0 => 1
  | 1 => 5
  | 2 => 9
  | 3 => 17
  | 4 => 33
  | _ => 65

/-- `H k q` is the number of ways to extend a valid array ending in `q` by `k` entries. -/
def H (k : ℕ) (q : Q) : ℤ :=
  if ty q = 0 then E k else if ty q = 5 then 0 else if k + 1 ≤ ty q then 1 else E (k - ty q)

lemma TH0 : ∀ q : Q, T (H 0) q = H 1 q := by decide +kernel
lemma TH1 : ∀ q : Q, T (H 1) q = H 2 q := by decide +kernel
lemma TH2 : ∀ q : Q, T (H 2) q = H 3 q := by decide +kernel
lemma TH3 : ∀ q : Q, T (H 3) q = H 4 q := by decide +kernel
lemma TH4 : ∀ q : Q, T (H 4) q = H 5 q := by decide +kernel
lemma TH0' : ∀ q : Q, T (H 0) q = T (fun _ => 1) q := by decide +kernel
lemma H5 : ∀ q : Q, H 5 q = H 4 q + H 3 q + H 2 q + H 1 q + H 0 q := by decide +kernel

lemma TH (k : ℕ) (hk : k < 5) (q : Q) : T (H k) q = H (k + 1) q := by
  interval_cases k
  · exact TH0 q
  · exact TH1 q
  · exact TH2 q
  · exact TH3 q
  · exact TH4 q

lemma S_congr {g g' : Q → ℤ} (h : ∀ q, g q = g' q) (m : ℕ) : S g m = S g' m := by
  unfold S; simp only [h]

lemma S_H5 (m : ℕ) : S (H 5) m = S (H 4) m + S (H 3) m + S (H 2) m + S (H 1) m + S (H 0) m := by
  unfold S
  simp only [H5, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

lemma S_shift (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : k ≤ 5) : S (H k) m = S (H 0) (m + k) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [← S_congr (TH k (by omega)), ← S_succ _ _ hm, ih (m + 1) (by omega) (by omega)]
    congr 1
    omega

lemma a_eq (m : ℕ) : (a m : ℤ) = S (fun _ => 1) m := by
  unfold a S
  rw [Finset.card_filter]
  push_cast
  simp [valid]

lemma SH0 (m : ℕ) (hm : 1 ≤ m) : S (H 0) (m + 1) = a (m + 1) := by
  rw [S_succ _ _ hm, S_congr TH0', ← S_succ _ _ hm, a_eq]

lemma SH (m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ 5) (h2 : 2 ≤ m + k) : S (H k) m = a (m + k) := by
  rw [S_shift m hm k hk]
  obtain ⟨r, hr⟩ : ∃ r, m + k = r + 1 := ⟨m + k - 1, by omega⟩
  rw [hr, SH0 r (by omega)]

def eQ : (Fin 5 → Fin 5) ≃ Q where
  toFun z := (z 0, z 1, z 2, z 3, z 4)
  invFun q := ![q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv q := rfl

def L15 : Finset Q := {(0, 1, 2, 3, 4), (1, 0, 2, 3, 4), (1, 1, 2, 3, 4), (1, 2, 0, 3, 4), (1, 2, 1, 3, 4), (1, 2, 2, 3, 4), (1, 2, 3, 0, 4), (1, 2, 3, 1, 4), (1, 2, 3, 2, 4), (1, 2, 3, 3, 4), (1, 2, 3, 4, 0), (1, 2, 3, 4, 1), (1, 2, 3, 4, 2), (1, 2, 3, 4, 3), (1, 2, 3, 4, 4)}

lemma valid6 : ∀ q : Q, valid (Fin.cons 0 (eQ.symm q) : Fin 6 → Fin 5) ↔ q ∈ L15 := by
  decide +kernel

lemma not_valid (a : Fin 5) (ha : a ≠ 0) (z : Fin 5 → Fin 5) :
    ¬ valid (Fin.cons a z : Fin 6 → Fin 5) := by
  rintro ⟨_, hN⟩
  obtain ⟨k, hk, _⟩ := hN 0 0 (by
    rw [Fin.cons_zero]
    exact lt_of_le_of_ne (Fin.zero_le a) (Ne.symm ha))
  exact absurd hk (Fin.not_lt_zero k)

lemma S_one (g : Q → ℤ) : S g 1 = ∑ q ∈ L15, g q := by
  unfold S
  rw [← (Fin.consEquiv (fun _ : Fin 6 => Fin 5)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single (0 : Fin 5)]
  · rw [← eQ.symm.sum_comp, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q => q ∈ L15)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun q => q ∉ L15))]
    · rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      apply Finset.sum_congr rfl
      intro q hq
      have hv := (valid6 q).2 hq
      show (if valid (Fin.cons 0 (eQ.symm q) : Fin 6 → Fin 5) then (1 : ℤ) else 0) * _ = _
      rw [if_pos hv, one_mul]
      rfl
    · intro q hq
      rw [Finset.mem_filter] at hq
      have hv : ¬ valid (Fin.cons 0 (eQ.symm q) : Fin 6 → Fin 5) := fun h => hq.2 ((valid6 q).1 h)
      show (if valid (Fin.cons 0 (eQ.symm q) : Fin 6 → Fin 5) then (1 : ℤ) else 0) * _ = _
      rw [if_neg hv, zero_mul]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro z _
    show (if valid (Fin.cons b z : Fin 6 → Fin 5) then (1 : ℤ) else 0) * _ = _
    rw [if_neg (not_valid b hb z), zero_mul]
  · simp

lemma v1 : (a 1 : ℤ) = 15 := by rw [a_eq, S_one]; decide
lemma v2 : (a 2 : ℤ) = 35 := by rw [← SH 1 1 le_rfl (by omega) (by omega), S_one]; decide +kernel
lemma v3 : (a 3 : ℤ) = 71 := by rw [← SH 1 2 le_rfl (by omega) (by omega), S_one]; decide +kernel
lemma v4 : (a 4 : ℤ) = 139 := by rw [← SH 1 3 le_rfl (by omega) (by omega), S_one]; decide +kernel
lemma v5 : (a 5 : ℤ) = 271 := by rw [← SH 1 4 le_rfl (by omega) (by omega), S_one]; decide +kernel
lemma v6 : (a 6 : ℤ) = 531 := by rw [← SH 1 5 le_rfl (by omega) (by omega), S_one]; decide +kernel

lemma rec_all (n : ℕ) (hn : 6 ≤ n) :
    (a n : ℤ) = a (n - 1) + a (n - 2) + a (n - 3) + a (n - 4) + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    simp only [show 1 + 5 = 6 from rfl, show 6 - 1 = 5 from rfl, show 6 - 2 = 4 from rfl,
      show 6 - 3 = 3 from rfl, show 6 - 4 = 2 from rfl, show 6 - 5 = 1 from rfl, v1, v2, v3, v4, v5,
      v6]
    norm_num
  · rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega,
      show m + 5 - 5 = m + 0 by omega]
    rw [← SH m 5 (by omega) le_rfl (by omega), ← SH m 4 (by omega) (by omega) (by omega),
      ← SH m 3 (by omega) (by omega) (by omega), ← SH m 2 (by omega) (by omega) (by omega),
      ← SH m 1 (by omega) (by omega) (by omega), ← SH m 0 (by omega) (by omega) (by omega),
      S_H5]

lemma gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
    (1 - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5) =
      X * (15 + 20 * X + 21 * X ^ 2 + 18 * X ^ 3 + 11 * X ^ 4) := by
  set F := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) with hF
  have hl : F * (1 - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5) =
      F - F * X ^ 1 - F * X ^ 2 - F * X ^ 3 - F * X ^ 4 - F * X ^ 5 := by ring
  have hr : (X * (15 + 20 * X + 21 * X ^ 2 + 18 * X ^ 3 + 11 * X ^ 4) : PowerSeries ℤ) =
      C (15 : ℤ) * X ^ 1 + C (20 : ℤ) * X ^ 2 + C (21 : ℤ) * X ^ 3 + C (18 : ℤ) * X ^ 4 +
        C (11 : ℤ) * X ^ 5 := by
    simp only [map_ofNat]; ring
  rw [hl, hr]
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_C, hF, coeff_mk]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n
    · simp
    · simp only [show (1 : ℕ) - 1 = 0 from rfl, v1]; norm_num
    · simp only [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, v1, v2]; norm_num
    · simp only [show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl,
        show (3 : ℕ) - 3 = 0 from rfl, v1, v2, v3]; norm_num
    · simp only [show (4 : ℕ) - 1 = 3 from rfl, show (4 : ℕ) - 2 = 2 from rfl,
        show (4 : ℕ) - 3 = 1 from rfl, show (4 : ℕ) - 4 = 0 from rfl, v1, v2, v3, v4]; norm_num
    · simp only [show (5 : ℕ) - 1 = 4 from rfl, show (5 : ℕ) - 2 = 3 from rfl,
        show (5 : ℕ) - 3 = 2 from rfl, show (5 : ℕ) - 4 = 1 from rfl, show (5 : ℕ) - 5 = 0 from rfl,
        v1, v2, v3, v4, v5]; norm_num
  · have hq := rec_all n hn
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show n ≠ 0 by omega, show n - 1 ≠ 0 by omega,
      show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega,
      show n - 5 ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega, show n - 1 ≠ 0 by omega, if_true, if_false]
    rw [hq]; ring

theorem main_proof :
    (∀ n : ℕ, 6 ≤ n → (a n : ℤ) = a (n - 1) + a (n - 2) + a (n - 3) + a (n - 4) + a (n - 5)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
      (1 - X - X ^ 2 - X ^ 3 - X ^ 4 - X ^ 5) =
      X * (15 + 20 * X + 21 * X ^ 2 + 18 * X ^ 3 + 11 * X ^ 4) :=
  ⟨rec_all, gf⟩

end OMA.P242235

theorem OMA.solution : type_of% @OMA.S_oeis_a242235.main := OMA.P242235.main_proof
