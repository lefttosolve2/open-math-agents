import OMAStatements.S_mo_435104

/-!
# Proof of closed form for extended Stirling array (MO 435104)

We decompose `wordSum (b :: w) k` along the least-significant bit position `0` via
`Fin.cons`, showing `wordSum (b :: w) k = k * wordSum w k + b.toNat * wordSum w (k - 1)`
for `0 < k`, `wordSum w 0 = 0`, and `wordSum w 1 = 1`. Induction via `Nat.binaryRec`
(with inner induction on `k` for `evenRow`) yields `entries n k = k * H n k + H n (k - 1)`
for all `n` and `0 < k`. Finally, `2 ^ (r + 1) - 1 = Nat.bit true (2 ^ r - 1)` gives
the Stirling numbers of the second kind by induction on `r`.
-/

namespace OMA.P_mo_435104

open OMA.S_mo_435104

private def consEquiv (t : ℕ) : (Fin (t + 1) → Bool) ≃ Bool × (Fin t → Bool) where
  toFun u := (u 0, fun i => u i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv u := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext
    · rfl
    · simp

private lemma marks_cons {t : ℕ} (b : Bool) (u : Fin t → Bool) :
    marks (Fin.cons b u) = b.toNat + marks u := by
  unfold marks
  rw [Fin.sum_univ_succ]
  simp

private lemma pathWeight_cons (b b₀ : Bool) (w : List Bool) (u : Fin w.length → Bool) :
    pathWeight (b :: w).get (Fin.cons b₀ u) =
      (if b₀ then b.toNat else 1 + marks u) * pathWeight w.get u := by
  unfold pathWeight
  dsimp only [List.length_cons]
  rw [Fin.prod_univ_succ]
  congr 1
  · simp only [Fin.cons_zero, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
    cases b₀
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      rw [Fin.sum_univ_succ]
      simp [marks, Fin.succ_pos]
    · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.cons_succ, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ]
    congr 2
    rw [Fin.sum_univ_succ]
    have h0 : ¬ (i.succ < (0 : Fin (w.length + 1))) := by
      rw [Fin.not_lt]
      exact Fin.zero_le _
    simp only [h0, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.succ_lt_succ_iff]

private lemma wordSum_zero (w : List Bool) : wordSum w 0 = 0 := by
  unfold wordSum
  simp

private lemma wordSum_one (w : List Bool) : wordSum w 1 = 1 := by
  unfold wordSum
  have hsingle : ∀ u : Fin w.length → Bool,
      (if marks u + 1 = 1 then pathWeight w.get u else 0) =
        if u = (fun _ => false) then 1 else 0 := by
    intro u
    by_cases hu : u = (fun _ => false)
    · subst hu
      have hm : marks (fun _ : Fin w.length => false) = 0 := by simp [marks]
      have hp : pathWeight w.get (fun _ : Fin w.length => false) = 1 := by
        simp [pathWeight]
      simp [hm, hp]
    · have hm : marks u ≠ 0 := by
        intro h0
        apply hu
        ext i
        unfold marks at h0
        have hi : (u i).toNat = 0 :=
          Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
        cases h : u i <;> simp_all
      have hne : marks u + 1 ≠ 1 := by omega
      rw [if_neg hne, if_neg hu]
  simp_rw [hsingle]
  simp

private lemma wordSum_cons (b : Bool) (w : List Bool) (k : ℕ) (hk : 0 < k) :
    wordSum (b :: w) k = k * wordSum w k + b.toNat * wordSum w (k - 1) := by
  unfold wordSum
  let g : (Fin (b :: w).length → Bool) → ℕ :=
    fun u => if marks u + 1 = k then pathWeight (b :: w).get u else 0
  change ∑ u, g u = _
  have hsum : ∑ u, g u = ∑ p : Bool × (Fin w.length → Bool), g (Fin.cons p.1 p.2) := by
    refine Fintype.sum_equiv (consEquiv w.length) g (fun p => g (Fin.cons p.1 p.2)) ?_
    intro u
    dsimp [consEquiv]
    congr 1
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue : (∑ u : Fin w.length → Bool, g (Fin.cons true u)) = b.toNat * wordSum w (k - 1) := by
    have hterm : ∀ u : Fin w.length → Bool,
        g (Fin.cons true u) =
          b.toNat * (if marks u + 1 = k - 1 then pathWeight w.get u else 0) := by
      intro u
      dsimp [g]
      rw [marks_cons, pathWeight_cons]
      simp only [Bool.toNat_true, ↓reduceIte]
      by_cases hm : marks u + 1 = k - 1
      · have hm2 : 1 + marks u + 1 = k := by omega
        simp [hm, hm2]
      · have hm2 : 1 + marks u + 1 ≠ k := by omega
        simp [hm, hm2]
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  have hfalse : (∑ u : Fin w.length → Bool, g (Fin.cons false u)) = k * wordSum w k := by
    have hterm : ∀ u : Fin w.length → Bool,
        g (Fin.cons false u) =
          k * (if marks u + 1 = k then pathWeight w.get u else 0) := by
      intro u
      dsimp [g]
      rw [marks_cons, pathWeight_cons]
      simp only [Bool.toNat_false, zero_add, Bool.false_eq_true, ↓reduceIte]
      by_cases hm : marks u + 1 = k
      · have h1m : 1 + marks u = k := by omega
        simp [hm, h1m]
      · simp [hm]
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  rw [htrue, hfalse, add_comm]
  rfl

private lemma wordSum_nil (k : ℕ) : wordSum [] k = if k = 1 then 1 else 0 := by
  unfold wordSum
  have hu : (Fin ([] : List Bool).length → Bool) ≃ Unit :=
    ⟨fun _ => (), fun _ => Fin.elim0, fun u => by ext i; exact Fin.elim0 i, fun () => rfl⟩
  rw [Fintype.sum_equiv hu _ (fun _ => if 1 = k then 1 else 0) (fun u => by
    simp [marks, pathWeight])]
  simp [eq_comm]

private lemma H_zero (n : ℕ) : H n 0 = 0 := wordSum_zero n.bits

private lemma H_one (n : ℕ) : H n 1 = 1 := wordSum_one n.bits

private lemma H_bit (b : Bool) (m k : ℕ) (hcond : m = 0 → b = true) (hk : 0 < k) :
    H (Nat.bit b m) k = k * H m k + b.toNat * H m (k - 1) := by
  unfold H
  rw [Nat.bits_append_bit m b hcond, wordSum_cons b m.bits k hk]

private lemma evenRow_base :
    evenRow (fun k => if k = 1 ∨ k = 2 then (1 : ℚ) else 0) =
      fun k => if k = 1 ∨ k = 2 then 1 else 0 := by
  funext k
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;> norm_num [evenRow]
  · obtain ⟨t, rfl⟩ : ∃ t, k = t + 4 := ⟨k - 4, by omega⟩
    clear hk
    induction t with
    | zero => norm_num [evenRow]
    | succ t ih =>
      have h1 : t + 1 + 4 = (t + 3) + 2 := by omega
      have h2 : t + 4 = (t + 2) + 2 := by omega
      rw [h1, evenRow]
      rw [show t + 3 + 1 = t + 4 by omega, ih]
      simp only [show t + 3 + 2 ≠ 1 by omega, show t + 3 + 2 ≠ 2 by omega,
        show t + 4 ≠ 1 by omega, show t + 4 ≠ 2 by omega, or_self, ↓reduceIte]
      norm_num

private lemma entries_bit (b : Bool) (m : ℕ) :
    entries (Nat.bit b m) =
      if b then (fun k : ℕ => (k : ℚ) * entries m k + entries m (k - 1)) else evenRow (entries m) := by
  unfold entries
  refine Nat.binaryRec_eq b m (Or.inl ?_)
  dsimp
  exact evenRow_base

private lemma entries_zero_val (n : ℕ) : entries n 0 = 0 := by
  induction n using Nat.binaryRec with
  | zero => simp [entries]
  | bit b m ih =>
    rw [entries_bit]
    cases b <;> simp [evenRow, ih]

private lemma evenRow_step (m : ℕ)
    (ih : ∀ k : ℕ, 0 < k → entries m k = ((k * H m k + H m (k - 1) : ℕ) : ℚ)) :
    ∀ k : ℕ, 0 < k →
      evenRow (entries m) k = ((k ^ 2 * H m k + (k - 1) * H m (k - 1) : ℕ) : ℚ) := by
  intro k hk
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  induction t with
  | zero =>
    simp [evenRow, H_one]
  | succ t ihk =>
    have iht := ihk (by omega)
    rw [show t + 1 + 1 = t + 2 by omega, evenRow]
    have h1 := ih (t + 2) (by omega)
    have h2 := ih (t + 1) (by omega)
    rw [h1, h2, iht]
    simp only [Nat.add_sub_cancel]
    push_cast
    have hdiv : (((t : ℚ) + 1) ^ 2 * (H m (t + 1) : ℚ) + (t : ℚ) * (H m t : ℚ) +
        (((t : ℚ) + 1) * (H m (t + 1) : ℚ) + (H m t : ℚ))) / ((t : ℚ) + 1) =
        ((t : ℚ) + 2) * (H m (t + 1) : ℚ) + (H m t : ℚ) := by
      have hne : (t : ℚ) + 1 ≠ 0 := by positivity
      rw [div_eq_iff hne]
      ring
    rw [hdiv]
    ring

private lemma entries_eq_H (n k : ℕ) (hk : 0 < k) :
    entries n k = ((k * H n k + H n (k - 1) : ℕ) : ℚ) := by
  have hbits0 : (0 : ℕ).bits = [] := by decide
  induction n using Nat.binaryRec generalizing k with
  | zero =>
    have h0 : entries 0 k = if k = 1 ∨ k = 2 then (1 : ℚ) else 0 := by
      simp [entries]
    rw [h0]
    have hb0 : H 0 k = if k = 1 then 1 else 0 := by
      simp [H, hbits0, wordSum_nil]
    have hb1 : H 0 (k - 1) = if k - 1 = 1 then 1 else 0 := by
      simp [H, hbits0, wordSum_nil]
    rw [hb0, hb1]
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · interval_cases k <;> norm_num
    · have h1 : k ≠ 1 := by omega
      have h2 : k ≠ 2 := by omega
      have h3 : k - 1 ≠ 1 := by omega
      simp [h1, h2, h3]
  | bit b m ih =>
    by_cases hbm : m = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := hbm
      have hbit0 : Nat.bit false 0 = 0 := rfl
      rw [hbit0]
      have h0 : entries 0 k = if k = 1 ∨ k = 2 then (1 : ℚ) else 0 := by simp [entries]
      have hb0 : H 0 k = if k = 1 then 1 else 0 := by simp [H, hbits0, wordSum_nil]
      have hb1 : H 0 (k - 1) = if k - 1 = 1 then 1 else 0 := by
        simp [H, hbits0, wordSum_nil]
      rw [h0, hb0, hb1]
      rcases Nat.lt_or_ge k 3 with hk3 | hk3
      · interval_cases k <;> norm_num
      · simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k - 1 ≠ 1 by omega]
    · have hcond : m = 0 → b = true := by
        intro hm
        cases hb : b
        · exact False.elim (hbm ⟨hm, hb⟩)
        · rfl
      rw [entries_bit]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [evenRow_step m ih k hk, H_bit false m k hcond hk]
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero =>
            simp [H_zero]
          | succ k'' =>
            simp only [Nat.add_sub_cancel]
            rw [H_bit false m (k'' + 1) hcond (by omega)]
            simp only [Bool.toNat_false, zero_mul, add_zero, Nat.add_sub_cancel]
            push_cast
            ring
      · simp only [↓reduceIte]
        rw [ih k hk, H_bit true m k hcond hk]
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero =>
            simp [entries_zero_val, H_zero]
          | succ k'' =>
            simp only [Nat.add_sub_cancel]
            rw [ih (k'' + 1) (by omega), H_bit true m (k'' + 1) hcond (by omega)]
            simp only [Bool.toNat_true, one_mul, Nat.add_sub_cancel]
            push_cast
            ring

private lemma entries_mersenne (r k : ℕ) (hk : 0 < k) :
    entries (2 ^ r - 1) k = (Nat.stirlingSecond (r + 2) k : ℚ) := by
  induction r generalizing k with
  | zero =>
    simp only [pow_zero, Nat.sub_self, zero_add]
    have h0 : entries 0 k = if k = 1 ∨ k = 2 then (1 : ℚ) else 0 := by simp [entries]
    rw [h0]
    rcases Nat.lt_or_ge k 3 with hk3 | hk3
    · interval_cases k
      · norm_num [Nat.stirlingSecond]
      · norm_num [Nat.stirlingSecond]
    · have h1 : k ≠ 1 := by omega
      have h2 : k ≠ 2 := by omega
      rw [if_neg (by tauto), Nat.stirlingSecond_eq_zero_of_lt hk3]
      simp
  | succ r ih =>
    have hpow : (1 : ℕ) ≤ 2 ^ r := Nat.one_le_two_pow
    have hbit : 2 ^ (r + 1) - 1 = Nat.bit true (2 ^ r - 1) := by
      rw [Nat.bit_val]
      simp only [Bool.toNat_true, pow_succ']
      omega
    rw [hbit, entries_bit]
    simp only [↓reduceIte]
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        rw [ih 1 (by omega), entries_zero_val]
        simp [Nat.stirlingSecond]
      | succ k'' =>
        simp only [Nat.add_sub_cancel]
        rw [ih (k'' + 2) (by omega), ih (k'' + 1) (by omega)]
        have hst := Nat.stirlingSecond_succ_succ (r + 2) (k'' + 1)
        rw [show r + 1 + 2 = (r + 2) + 1 by omega, show k'' + 1 + 1 = k'' + 2 by omega, hst]
        push_cast
        ring

end OMA.P_mo_435104

theorem OMA.solution : type_of% @OMA.S_mo_435104.main :=
  ⟨OMA.P_mo_435104.entries_eq_H, OMA.P_mo_435104.entries_mersenne⟩
