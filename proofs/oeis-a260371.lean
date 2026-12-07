import OMAStatements.S_oeis_a260371
import Mathlib

section
open OMA.S_oeis_a260371

private def Reachable (x y : ℕ) : Prop := ∃ t : ℕ, (orbitStep 16)^[t] x = y
private lemma Reachable.trans {x y z : ℕ} (h1 : Reachable x y) (h2 : Reachable y z) : Reachable x z :=
  let ⟨t1, e1⟩ := h1; let ⟨t2, e2⟩ := h2; ⟨t2 + t1, by rw [Function.iterate_add_apply, e1, e2]⟩

private lemma lmd_le_15 (x : ℕ) : largestMissingDigit 16 x ≤ 15 := by
  unfold largestMissingDigit; rw [Finset.sup_le_iff]; intro d hd; rw [Finset.mem_filter, Finset.mem_range] at hd; dsimp only [id]; omega

private lemma lmd_ge_of_not_mem {x d : ℕ} (hd : d < 16) (hnm : d ∉ baseDigits 16 x) : d ≤ largestMissingDigit 16 x :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hnm⟩)

private lemma lmd_le_of {x k : ℕ} (hk : ∀ d, k < d → d < 16 → d ∈ baseDigits 16 x) : largestMissingDigit 16 x ≤ k := by
  unfold largestMissingDigit; rw [Finset.sup_le_iff]; intro d hd; rw [Finset.mem_filter, Finset.mem_range] at hd; dsimp only [id]
  by_contra hgt; exact hd.2 (hk d (by omega) hd.1)

private lemma no_fixed_below (x : ℕ) (hx : x < 0x123456789900000) : 1 ≤ largestMissingDigit 16 x := by
  by_contra h0
  have hall : ∀ d, 1 ≤ d → d < 16 → d ∈ baseDigits 16 x := fun d hd1 hd16 => by by_contra hnm; have := lmd_ge_of_not_mem hd16 hnm; omega
  have hxpos : x ≠ 0 := by rintro rfl; have := hall 1 (by omega) (by omega); simp [baseDigits] at this
  let L := Nat.digits 16 x
  have hsub : Finset.Ico 1 16 ⊆ L.toFinset := fun d hd => List.mem_toFinset.mpr (by simpa [baseDigits, hxpos] using hall d (Finset.mem_Ico.mp hd).1 (Finset.mem_Ico.mp hd).2)
  have hlen_ge : 15 ≤ L.length := (by simpa using Finset.card_le_card hsub : 15 ≤ L.toFinset.card).trans (List.toFinset_card_le L)
  have hlen_lt : L.length < 16 := by
    by_contra hge
    have hpow : ∀ m : List ℕ, (hnn : m ≠ []) → m.getLast hnn ≠ 0 → 16 ^ (m.length - 1) ≤ Nat.ofDigits 16 m := fun m => by
      induction m with
      | nil => intro h; exact absurd rfl h
      | cons a t ih => intro _ hlt; cases t with
        | nil => simp only [List.length_singleton, Nat.sub_self, pow_zero, Nat.ofDigits_singleton]; simp only [List.getLast_singleton] at hlt; omega
        | cons b t' =>
          have ht := ih (List.cons_ne_nil b t') (by simpa using hlt)
          simp only [List.length_cons, Nat.add_sub_cancel, Nat.ofDigits_cons] at ht ⊢
          calc 16 ^ (t'.length + 1) = 16 * 16 ^ t'.length := by ring
            _ ≤ 16 * Nat.ofDigits 16 (b :: t') := Nat.mul_le_mul_left 16 ht
            _ ≤ a + 16 * Nat.ofDigits 16 (b :: t') := Nat.le_add_left _ _
    have hbig := (Nat.pow_le_pow_right (by omega) (by omega : 15 ≤ L.length - 1)).trans (hpow L (by intro h; simp [h] at hge) (Nat.getLast_digit_ne_zero 16 hxpos))
    rw [Nat.ofDigits_digits] at hbig; omega
  have hlen : L.length = 15 := by omega
  have hset_eq : L.toFinset = Finset.Ico 1 16 :=
    (Finset.eq_of_subset_of_card_le hsub (by simpa using (hlen ▸ List.toFinset_card_le L : L.toFinset.card ≤ 15))).symm
  have hnodup : L.Nodup := by
    have hded : L.dedup = L := (List.dedup_sublist L).eq_of_length (by rw [← List.card_toFinset, hset_eq]; simp [hlen])
    exact hded ▸ List.nodup_dedup L
  have hmem : ∀ i (hi : i < 15), 1 ≤ L[i]'(hlen ▸ hi) ∧ L[i]'(hlen ▸ hi) < 16 := fun i hi =>
    Finset.mem_Ico.mp (hset_eq ▸ List.mem_toFinset.mpr (List.getElem_mem (hlen ▸ hi)))
  have hne : ∀ i j (hi : i < 15) (hj : j < 15), i ≠ j → L[i]'(hlen ▸ hi) ≠ L[j]'(hlen ▸ hj) := fun i j hi hj hij =>
    fun h => hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup) (a₁ := ⟨i, hlen ▸ hi⟩) (a₂ := ⟨j, hlen ▸ hj⟩) h))
  have hx_eq : x = ∑ i ∈ Finset.range 15, L.getD i 0 * 16 ^ i := by
    have hof : ∀ l : List ℕ, Nat.ofDigits 16 l = ∑ i ∈ Finset.range l.length, l.getD i 0 * 16 ^ i := fun l => by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ => by simp [pow_succ]; ring
    rw [← Nat.ofDigits_digits 16 x, hof L, hlen]
  have hdig (i : ℕ) (hi : i < 15) : L.getD i 0 = L[i]'(hlen ▸ hi) := List.getD_eq_getElem _ _ (hlen ▸ hi)
  have hsum : ∀ k ≤ 15, ∑ i ∈ Finset.Ico k 15, L.getD i 0 * 16 ^ i ≤ x := fun k hk => by
    rw [hx_eq]; exact Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
  have hge_top : ∀ k, k ≤ 10 → ∀ j, 15 - k ≤ j → (hj : j < 15) → L[j]'(hlen ▸ hj) = 15 - j := fun k hk => by
    induction k with
    | zero => intro j h1 h2; omega
    | succ k ih =>
      intro j h1 hj
      by_cases hjk : 15 - k ≤ j
      · exact ih (by omega) j hjk hj
      · have hjeq : j = 15 - (k + 1) := by omega
        subst hjeq
        have hlt : L[15 - (k + 1)]'(hlen ▸ hj) < 16 - (15 - (k + 1)) := by
          have hs := hsum (15 - (k + 1)) (by omega)
          have hsplit : ∑ i ∈ Finset.Ico (15 - (k + 1)) 15, L.getD i 0 * 16 ^ i =
              L[15 - (k + 1)]'(hlen ▸ hj) * 16 ^ (15 - (k + 1)) + ∑ i ∈ Finset.Ico (15 - k) 15, (15 - i) * 16 ^ i := by
            rw [show Finset.Ico (15 - (k + 1)) 15 = insert (15 - (k + 1)) (Finset.Ico (15 - k) 15) by ext a; simp; omega,
              Finset.sum_insert (show 15 - (k + 1) ∉ Finset.Ico (15 - k) 15 by simp; omega), hdig _ hj]
            congr 1
            exact Finset.sum_congr rfl fun i hi => by
              have hi' := Finset.mem_Ico.mp hi; rw [hdig i hi'.2, ih (by omega) i hi'.1 hi'.2]
          rw [hsplit] at hs
          have htop : ∀ t ≤ 9, (∑ i ∈ Finset.Ico (15 - t) 15, (15 - i) * 16 ^ i) + (t + 2) * 16 ^ (15 - (t + 1)) ≥ 0x123456789900000 := by decide
          have := htop k (by omega)
          have hmul : (t_val : ℕ) → 16 - (15 - (k + 1)) ≤ t_val → (k + 2) * 16 ^ (15 - (k + 1)) ≤ t_val * 16 ^ (15 - (k + 1)) := fun _ h => Nat.mul_le_mul_right _ (by omega)
          by_contra hge; push_neg at hge
          have := hmul _ hge; omega
        have hge : 15 - (15 - (k + 1)) ≤ L[15 - (k + 1)]'(hlen ▸ hj) := by
          by_contra hlt'; push_neg at hlt'
          have h1' := (hmem (15 - (k + 1)) hj).1
          have hidx : 15 - L[15 - (k + 1)]'(hlen ▸ hj) < 15 := by omega
          have heq := ih (by omega) (15 - L[15 - (k + 1)]'(hlen ▸ hj)) (by omega) hidx
          exact hne (15 - (k + 1)) (15 - L[15 - (k + 1)]'(hlen ▸ hj)) hj hidx (by omega) (by omega)
        omega
  have h5 := hge_top 10 (le_refl 10) 5 (by omega) (by omega)
  have hs := hsum 5 (by omega)
  have heq : ∑ i ∈ Finset.Ico 5 15, L.getD i 0 * 16 ^ i = ∑ i ∈ Finset.Ico 5 15, (15 - i) * 16 ^ i :=
    Finset.sum_congr rfl fun i hi => by have hi' := Finset.mem_Ico.mp hi; rw [hdig i hi'.2, hge_top 10 (le_refl 10) i (by omega) hi'.2]
  rw [heq] at hs
  have hbig : ∑ i ∈ Finset.Ico 5 15, (15 - i) * 16 ^ i ≥ 0x123456789900000 := by decide
  omega

private def lmd6 (m : Fin 64) : ℕ :=
  if (m.val >>> 5) &&& 1 == 0 then 15 else if (m.val >>> 4) &&& 1 == 0 then 14
  else if (m.val >>> 3) &&& 1 == 0 then 13 else if (m.val >>> 2) &&& 1 == 0 then 12
  else if (m.val >>> 1) &&& 1 == 0 then 11 else if m.val &&& 1 == 0 then 10 else 0

private lemma or_shift_lt_64 : ∀ (m : Fin 64) (j : Fin 6), m.val ||| (1 <<< j.val) < 64 := by decide
private def addDig6 (m : Fin 64) (d : ℕ) : Fin 64 := if h : 10 ≤ d ∧ d < 16 then ⟨m.val ||| (1 <<< (d - 10)), or_shift_lt_64 m ⟨d - 10, by omega⟩⟩ else m

private def HasTopMask (m : Fin 64) (P : ℕ) : Prop :=
  (∀ d, 1 ≤ d → d ≤ 9 → d ∈ Nat.digits 16 P) ∧ ∀ j : Fin 6, ((m.val >>> j.val) &&& 1 = 1) ↔ (10 + j.val) ∈ Nat.digits 16 P

private lemma hasTopMask_mul_add {m : Fin 64} {P : ℕ} (hM : HasTopMask m P) (q : ℕ) (hq : q < 16) : HasTopMask (addDig6 m q) (P * 16 + q) := by
  have hP0 : P ≠ 0 := by rintro rfl; have := hM.1 1 (by omega) (by omega); simp at this
  have hdig : Nat.digits 16 (P * 16 + q) = q :: Nat.digits 16 P := by simpa [add_comm, mul_comm] using Nat.digits_add 16 (by omega) q P hq (Or.inr hP0)
  have hbit : ∀ (m : Fin 64) (d : Fin 16) (j : Fin 6), ((((addDig6 m d.val).val >>> j.val) &&& 1) = 1) ↔ (((m.val >>> j.val) &&& 1) = 1 ∨ d.val = 10 + j.val) := by decide
  exact ⟨fun d h1 h9 => hdig ▸ List.mem_cons_of_mem q (hM.1 d h1 h9), fun j => by rw [hdig, List.mem_cons, hbit m ⟨q, hq⟩ j, hM.2 j]; tauto⟩

private lemma lmd_of_hasTopMask {m : Fin 64} {P : ℕ} (hM : HasTopMask m P) : largestMissingDigit 16 P = lmd6 m := by
  have hP0 : P ≠ 0 := by rintro rfl; have := hM.1 1 (by omega) (by omega); simp at this
  have hbd : baseDigits 16 P = Nat.digits 16 P := by simp [baseDigits, hP0]
  have hspec : ∀ m : Fin 64, (lmd6 m = 0 → ∀ j : Fin 6, (m.val >>> j.val) &&& 1 = 1) ∧
      (lmd6 m ≠ 0 → ∃ j : Fin 6, lmd6 m = 10 + j.val ∧ (m.val >>> j.val) &&& 1 = 0 ∧ ∀ i : Fin 6, j < i → (m.val >>> i.val) &&& 1 = 1) := by decide
  have h01 : ∀ (m : Fin 64) (j : Fin 6), (m.val >>> j.val) &&& 1 = 0 ∨ (m.val >>> j.val) &&& 1 = 1 := by decide
  by_cases h0 : lmd6 m = 0
  · rw [h0]; refine Nat.le_zero.mp (lmd_le_of fun d hd1 hd16 => ?_)
    rw [hbd]; by_cases h9 : d ≤ 9
    · exact hM.1 d (by omega) h9
    · exact (hM.2 ⟨d - 10, by omega⟩).mp ((hspec m).1 h0 ⟨d - 10, by omega⟩) |> fun h => by rwa [show 10 + (d - 10) = d by omega] at h
  · obtain ⟨j, hj, hbit, hall⟩ := (hspec m).2 h0
    have hnm : 10 + j.val ∉ baseDigits 16 P := fun h => by have := (hM.2 j).mpr (hbd ▸ h); omega
    rw [hj]; refine le_antisymm (lmd_le_of fun d hd1 hd16 => ?_) (lmd_ge_of_not_mem (by omega) hnm)
    rw [hbd]; have := (hM.2 ⟨d - 10, by omega⟩).mp (hall ⟨d - 10, by omega⟩ (by simp [Fin.lt_def]; omega))
    rwa [show 10 + (d - 10) = d by omega] at this

private def sim1 (m : Fin 64) : ℕ → ℕ → Option (Fin 16)
  | 0, _ => none
  | fuel + 1, x => if x < 16 then let d := lmd6 (addDig6 m x); if d = 0 then none else sim1 m fuel (x + d) else if hlt : x - 16 < 16 then some ⟨x - 16, hlt⟩ else none

private abbrev Tbl := List (List (Option (Fin 16)))
private def tGet (t : Tbl) (m : Fin 64) (r : Fin 16) : Option (Fin 16) := (t.getD m.val []).getD r.val none
private def tOf (f : Fin 64 → Fin 16 → Option (Fin 16)) : Tbl := (List.finRange 64).map fun m => (List.finRange 16).map fun r => f m r
private lemma tGet_tOf (f : Fin 64 → Fin 16 → Option (Fin 16)) (m : Fin 64) (r : Fin 16) : tGet (tOf f) m r = f m r := by simp [tGet, tOf, List.getD_eq_getElem?_getD]

private def evalRun (prev : Fin 64 → Fin 16 → Option (Fin 16)) (m : Fin 64) : ℕ → ℕ → Fin 16 → Option (Fin 16)
  | 0, _, rem => some rem
  | cnt + 1, q, rem => match prev (addDig6 m q) rem with | none => none | some rem' => evalRun prev m cnt (q + 1) rem'

private lemma evalRun_sound (k : ℕ) (prev : Fin 64 → Fin 16 → Option (Fin 16))
    (hprev : ∀ m P r r', HasTopMask m P → prev m r = some r' → Reachable (P * 16 ^ k + r.val) ((P + 1) * 16 ^ k + r'.val))
    (m : Fin 64) (P : ℕ) (hM : HasTopMask m P) : ∀ cnt q (r r' : Fin 16), q + cnt ≤ 16 → evalRun prev m cnt q r = some r' →
      Reachable ((P * 16 + q) * 16 ^ k + r.val) ((P * 16 + q + cnt) * 16 ^ k + r'.val) := fun cnt => by
  induction cnt with
  | zero => intro q r r' _ h; simp only [evalRun, Option.some.injEq] at h; subst h; exact ⟨0, by simp⟩
  | succ cnt ih =>
    intro q r r' hle h; simp only [evalRun] at h
    cases hp : prev (addDig6 m q) r with
    | none => simp [hp] at h
    | some rem' =>
      rw [hp] at h
      have h1 := hprev (addDig6 m q) (P * 16 + q) r rem' (hasTopMask_mul_add hM q (by omega)) hp
      have h2 := ih (q + 1) rem' r' (by omega) h
      rw [show P * 16 + (q + 1) = P * 16 + q + 1 by omega, show P * 16 + q + 1 + cnt = P * 16 + q + (cnt + 1) by omega] at h2
      exact h1.trans h2

private def tbl1 : Tbl := tOf fun m r => sim1 m 17 r.val
private def tbl2 : Tbl := tOf fun m r => evalRun (tGet tbl1) m 16 0 r
private def tbl3 : Tbl := tOf fun m r => evalRun (tGet tbl2) m 16 0 r
private def tbl4 : Tbl := tOf fun m r => evalRun (tGet tbl3) m 16 0 r

private lemma tbl1_sound (m : Fin 64) (P : ℕ) (r r' : Fin 16) (hM : HasTopMask m P) (h : tGet tbl1 m r = some r') :
    Reachable (P * 16 ^ 1 + r.val) ((P + 1) * 16 ^ 1 + r'.val) := by
  rw [tbl1, tGet_tOf] at h
  have hsim : ∀ fuel x, sim1 m fuel x = some r' → Reachable (P * 16 + x) ((P + 1) * 16 + r'.val) := fun fuel => by
    induction fuel with
    | zero => intro x h; simp [sim1] at h
    | succ fuel ih =>
      intro x h; simp only [sim1] at h
      by_cases hx : x < 16
      · simp only [hx, ↓reduceIte] at h
        by_cases hd : lmd6 (addDig6 m x) = 0; · simp [hd] at h
        simp only [hd, ↓reduceIte] at h
        have hst : orbitStep 16 (P * 16 + x) = P * 16 + (x + lmd6 (addDig6 m x)) := by unfold orbitStep; rw [lmd_of_hasTopMask (hasTopMask_mul_add hM x hx)]; omega
        exact Reachable.trans ⟨1, hst⟩ (ih _ h)
      · simp only [hx, ↓reduceIte] at h
        by_cases hlt : x - 16 < 16
        · simp only [hlt, ↓reduceDIte, Option.some.injEq] at h
          exact ⟨0, by have := congrArg Fin.val h; dsimp only at this; change P * 16 + x = _; omega⟩
        · simp [hlt] at h
  simpa using hsim 17 r.val h

private abbrev RStep (k : ℕ) (t : Tbl) : Prop :=
  ∀ m P r r', HasTopMask m P → tGet t m r = some r' → Reachable (P * 16 ^ k + r.val) ((P + 1) * 16 ^ k + r'.val)

private lemma tblN_step (k : ℕ) (t : Tbl) (ht : RStep k t) :
    RStep (k + 1) (tOf fun m r => evalRun (tGet t) m 16 0 r) := fun m P r r' hM h => by
  rw [tGet_tOf] at h
  have := evalRun_sound k (tGet t) ht m P hM 16 0 r r' le_rfl h
  rwa [show (P * 16 + 0) * 16 ^ k = P * 16 ^ (k + 1) by ring, show (P * 16 + 0 + 16) * 16 ^ k = (P + 1) * 16 ^ (k + 1) by ring] at this

private lemma tbl2_sound : RStep 2 tbl2 := tblN_step 1 tbl1 tbl1_sound
private lemma tbl3_sound : RStep 3 tbl3 := tblN_step 2 tbl2 tbl2_sound
private lemma tbl4_sound : RStep 4 tbl4 := tblN_step 3 tbl3 tbl3_sound

private lemma reach_final : Reachable 0 0x123456789ABCEFD := by
  have hstep : ∀ d x : ℕ, x + d = 0x123456789900000 → ∃ r : Fin 16, Reachable x (0x123456789900000 + r.val) := fun d => by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hx
      by_cases hd0 : d = 0
      · exact ⟨⟨0, by decide⟩, ⟨0, by simp; omega⟩⟩
      · have hl1 := no_fixed_below x (by omega); have hl15 := lmd_le_15 x; set y := orbitStep 16 x
        have hy1 : x < y := by unfold y orbitStep; omega
        have hy2 : y ≤ x + 15 := by unfold y orbitStep; omega
        by_cases hge : 0x123456789900000 ≤ y
        · exact ⟨⟨y - 0x123456789900000, by omega⟩, ⟨1, by change y = 0x123456789900000 + (y - 0x123456789900000); omega⟩⟩
        · obtain ⟨r, hr⟩ := ih (0x123456789900000 - y) (by omega) y (by omega); exact ⟨r, Reachable.trans ⟨1, rfl⟩ hr⟩
  obtain ⟨r, hr⟩ := hstep 0x123456789900000 0 (by omega)
  have hM0 : HasTopMask ⟨0, by decide⟩ 0x1234567899 :=
    ⟨fun d h1 h9 => by interval_cases d <;> decide, fun j => by fin_cases j <;> decide⟩
  have h5eq : ∀ r : Fin 16, evalRun (tGet tbl4) ⟨0, by decide⟩ 16 0 r = some ⟨0, by decide⟩ := by decide +kernel
  have h5 := evalRun_sound 4 (tGet tbl4) tbl4_sound ⟨0, by decide⟩ 0x1234567899 hM0 16 0 r ⟨0, by decide⟩ le_rfl (h5eq r)
  have hMA : HasTopMask ⟨1, by decide⟩ 0x123456789A := ⟨fun d h1 h9 => by interval_cases d <;> decide, fun j => by fin_cases j <;> decide⟩
  have hMAB : HasTopMask ⟨3, by decide⟩ 0x123456789AB := hasTopMask_mul_add hMA 11 (by decide)
  have hMABC : HasTopMask ⟨7, by decide⟩ 0x123456789ABC := hasTopMask_mul_add hMAB 12 (by decide)
  have hMABCE : HasTopMask ⟨23, by decide⟩ 0x123456789ABCE := hasTopMask_mul_add hMABC 14 (by decide)
  have h4 := evalRun_sound 4 (tGet tbl4) tbl4_sound ⟨1, by decide⟩ 0x123456789A hMA 11 0 ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide +kernel)
  have h3 := evalRun_sound 3 (tGet tbl3) tbl3_sound ⟨3, by decide⟩ 0x123456789AB hMAB 12 0 ⟨4, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide +kernel)
  have h2 := evalRun_sound 2 (tGet tbl2) tbl2_sound ⟨7, by decide⟩ 0x123456789ABC hMABC 14 0 ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide +kernel)
  have h1 := evalRun_sound 1 (tGet tbl1) tbl1_sound ⟨23, by decide⟩ 0x123456789ABCE hMABCE 15 0 ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide +kernel)
  have hs0 : Reachable 0x123456789ABCEF0 0x123456789ABCEFD := ⟨1, by decide⟩
  exact hr.trans (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans hs0)))))

private lemma disproof_main : ¬ (type_of% @OMA.S_oeis_a260371.main) := fun h => by
  obtain ⟨T, hT⟩ := reach_final
  have hfix : orbitStep 16 0x123456789ABCEFD = 0x123456789ABCEFD := by decide
  have hfg (t : ℕ) (ht : T ≤ t) : (orbitStep 16)^[t] 0 = 0x123456789ABCEFD := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    induction k with | zero => exact hT | succ k ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have hmono (t1 t2 : ℕ) (hle : t1 ≤ t2) : (orbitStep 16)^[t1] 0 ≤ (orbitStep 16)^[t2] 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
    induction k with | zero => simp | succ k ih => rw [← Nat.add_assoc, Function.iterate_succ_apply']; exact ih.trans (by unfold orbitStep; omega)
  have hle (t : ℕ) : (orbitStep 16)^[t] 0 ≤ 0x123456789ABCEFD := if ht : t ≤ T then hT ▸ hmono t T ht else (hfg t (by omega)).le
  have ha16 : a260351 16 = 0x123456789ABCEFD :=
    le_antisymm (csSup_le ⟨0x123456789ABCEFD, T, hT⟩ fun _ ⟨t, e⟩ => e ▸ hle t) (le_csSup ⟨0x123456789ABCEFD, fun _ ⟨t, e⟩ => e ▸ hle t⟩ ⟨T, hT⟩)
  have h5 := h 5 (by omega); rw [show 3 * 5 + 1 = 16 by rfl] at h5
  unfold a at h5; rw [ha16, show a023811 16 = 0x123456789ABCDEF by decide] at h5; omega

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a260371.main) := disproof_main
