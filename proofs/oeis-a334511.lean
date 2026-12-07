import OMAStatements.S_oeis_a334511

namespace A334511
open OMA.S_oeis_a334511 Finset PowerSeries

private def mask (n : ℕ) : ℕ → ℕ → Bool
  | 0, i => decide (i = 0)
  | 1, i => !decide (i = n - 1 ∨ i = 0 ∨ i = 1)
  | 2, i => decide (i = 0 ∨ i = 2)
  | 3, i => !decide (i = n - 1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3)
  | 4, i => decide (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4)
  | 5, i => !decide (i = n - 1 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5)
  | _, i => decide (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6)

private lemma state_mask {n : ℕ} (hn : 11 ≤ n) (t : ℕ) (ht : t ≤ 6) (i : Fin n) :
    state 9 n t i = mask n t i.val := by
  have hpred : ∀ j : Fin n, (j.val + n - 1) % n = if j.val = 0 then n - 1 else j.val - 1 := fun j => by
    split_ifs with h
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show j.val + n - 1 = j.val - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsucc : ∀ j : Fin n, (j.val + 1) % n = if j.val + 1 = n then 0 else j.val + 1 := fun j => by
    split_ifs with h
    · simp [h]
    · exact Nat.mod_eq_of_lt (by omega)
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [state, show state 9 n t = fun j => mask n t j.val from funext (ih (by omega))]
    simp only [step, hpred, hsucc]
    have hi := i.isLt; have ht' : t < 6 := by omega
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = n - 1 ∨ i.val = n - 2 ∨ (7 ≤ i.val ∧ i.val + 2 < n)) with
        h | h | h | h | h | h | h | h | h | ⟨h, h'⟩ <;>
      interval_cases t <;>
      simp (disch := omega) only [mask, if_pos, if_neg, true_or, or_true, decide_eq_true, decide_eq_false] <;>
      decide

private lemma rule9_certify {n T P : ℕ} (hn : n ≠ 0) (hp : 0 < P) (table : List ℕ)
    (h0 : ∀ i : Fin n, decide (i.val = 0) = (table.getD 0 0).testBit i.val)
    (hstep : ∀ j : Fin (T + P), ∀ i : Fin n,
      step 9 n (fun k => (table.getD j.val 0).testBit k.val) i = (table.getD (j.val + 1) 0).testBit i.val)
    (hcycle : table.getD (T + P) 0 = table.getD T 0)
    (hmin : ∀ j : Fin P, 0 < j.val → ∃ i : Fin n,
      (table.getD (T + j.val) 0).testBit i.val ≠ (table.getD T 0).testBit i.val) : a n = P := by
  have tab (t : ℕ) (ht : t ≤ T + P) : state 9 n t = fun i => (table.getD t 0).testBit i.val := by
    induction t with
    | zero => exact funext h0
    | succ t ih => change step 9 n (state 9 n t) = _; rw [ih (by omega)]; exact funext (hstep ⟨t, by omega⟩)
  have per : Function.Periodic (fun j => state 9 n (T + j)) P := fun j => by
    induction j with
    | zero => change state 9 n (T + (0 + P)) = state 9 n (T + 0); rw [zero_add, add_zero, tab (T + P) le_rfl, tab T (by omega), hcycle]
    | succ j ih =>
      change state 9 n (T + (j + 1 + P)) = state 9 n (T + (j + 1))
      rw [show T + (j + 1 + P) = (T + (j + P)) + 1 by omega, show T + (j + 1) = (T + j) + 1 by omega]
      exact congrArg (step 9 n) ih
  have mem : P ∈ {p : ℕ | 0 < p ∧ EventualPeriod 9 n p} :=
    ⟨hp, T, fun t ht => let ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht; hs ▸ by simpa only [Nat.add_assoc] using per s⟩
  rw [a, if_neg hn]
  refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨P, mem⟩ fun r ⟨hr, U, he⟩ => by
    by_contra! small
    have hu : U ≤ T + U * P := by nlinarith
    have h0' := per.nat_mul U 0; have hr' := per.nat_mul U r
    simp only [Nat.cast_id, zero_add, add_zero] at h0' hr'
    have same : state 9 n (T + r) = state 9 n T :=
      hr'.symm.trans <| (by congr 1; omega : state 9 n (T + (r + U * P)) = state 9 n (T + U * P + r)).trans <|
        (he _ hu).trans h0'
    obtain ⟨i, hi⟩ := hmin ⟨r, small⟩ hr
    rw [tab (T + r) (by omega), tab T (by omega)] at same
    exact hi (congrFun same i))

private lemma rule9_small (n : ℕ) (hn : n < 11) :
    a n = ([0, 2, 2, 2, 2, 2, 9, 5, 12, 18, 5] : List ℕ).getD n 0 := by
  interval_cases n
  · rfl
  · exact rule9_certify (T := 0) (by decide) (by decide) [1, 0, 1] (by decide) (by decide) (by decide) (by decide)
  · exact rule9_certify (T := 1) (by decide) (by decide) [1, 0, 3, 0] (by decide) (by decide) (by decide) (by decide)
  · exact rule9_certify (T := 1) (by decide) (by decide) [1, 0, 7, 0] (by decide) (by decide) (by decide) (by decide)
  · exact rule9_certify (T := 0) (by decide) (by decide) [1, 4, 1] (by decide) (by decide) (by decide) (by decide)
  · exact rule9_certify (T := 3) (by decide) (by decide) [1, 12, 5, 0, 31, 0] (by decide) (by decide) (by decide) (by decide)
  · exact rule9_certify (T := 0) (by decide) (by decide) [1, 28, 5, 16, 7, 17, 4, 49, 20, 1] (by decide) (by decide) (by decide) (by decide)
  · exact rule9_certify (T := 0) (by decide) (by decide) [1, 60, 5, 48, 23, 1] (by decide) (by decide) (by decide) (by decide)
  · exact rule9_certify (T := 2) (by decide) (by decide) [1, 124, 5, 112, 23, 65, 28, 197, 80, 7, 113, 20, 193, 92, 5] (by decide) (by decide) (by decide) (by decide)
  · exact rule9_certify (T := 4) (by decide) (by decide) [1, 252, 5, 240, 23, 193, 92, 261, 368, 22, 450, 88, 267, 352, 46, 386, 184, 11, 225, 44, 389, 176, 23] (by decide) (by decide) (by decide) (by decide)
  · exact rule9_certify (T := 4) (by decide) (by decide) [1, 508, 5, 496, 23, 449, 92, 773, 368, 23] (by decide) (by decide) (by decide) (by decide)

open Fin.NatCast in
private lemma rule9_large (n : ℕ) (hn : 11 ≤ n) : a n = if n % 2 = 0 then n else 2 * n := by
  let : NeZero n := ⟨by omega⟩
  have h4 : ∀ i : Fin n, state 9 n 4 i = decide (i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 4) := state_mask hn 4 (by decide)
  have h5 : ∀ i : Fin n, state 9 n 5 i = !decide (i.val = n - 1 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5) := state_mask hn 5 (by decide)
  have h6 : ∀ i : Fin n, state 9 n 6 i = state 9 n 4 (i - 2) := fun i => by
    rw [state_mask hn 6 (by decide), h4]
    simp only [mask, decide_eq_decide, Fin.val_sub, show (2 : Fin n).val = 2 from Nat.mod_eq_of_lt (by omega : 2 < n)]
    by_cases hi : i.val < 2
    · rw [Nat.mod_eq_of_lt (by omega : n - 2 + i.val < n)]; omega
    · rw [show n - 2 + i.val = i.val - 2 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 2 < n)]; omega
  have hstab : ∀ s : Fin n, (∀ i, state 9 n 4 (i + s) = state 9 n 4 i) → s = 0 := fun s h => by
    have left := h 0; simp [h4] at left
    rcases left with h0 | other; · exact h0
    have right := h ⟨4, by omega⟩
    simp [h4, Fin.val_add, Nat.mod_eq_of_lt (by omega : 4 + s.val < n)] at right
    rcases right with _ | _ | h0 <;> first | omega | exact h0
  have hdiff : ∀ s : Fin n, ¬∀ i, state 9 n 5 (i + s) = state 9 n 4 i := fun s h => by
    have cntV : ∀ U : Finset ℕ, (∀ i ∈ U, i < n) → (univ.filter fun i : Fin n => i.val ∈ U).card = U.card := fun U hU =>
      card_bij (fun i _ => i.val) (fun _ ha => (mem_filter.mp ha).2) (fun _ _ _ _ he => Fin.ext he)
        fun i hi => ⟨⟨i, hU i hi⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
    let A : Finset ℕ := {0, 1, 2, 4}; let B : Finset ℕ := {n - 1, 1, 2, 3, 4, 5}
    have cA : (univ.filter fun i : Fin n => state 9 n 4 i = true).card = 4 := by
      simpa [h4, A] using (cntV A fun i hi => by simp only [A, mem_insert, mem_singleton] at hi; omega).trans (by decide)
    have cB : (univ.filter fun i : Fin n => state 9 n 5 i = true).card = n - 6 := by
      have cB' : B.card = 6 := by
        change (insert (n - 1) ({1, 2, 3, 4, 5} : Finset ℕ)).card = 6
        rw [card_insert_of_notMem (by simp; omega)]; decide
      have cb := (cntV B fun i hi => by simp only [B, mem_insert, mem_singleton] at hi; omega).trans cB'
      have both := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun i => i.val ∈ B)
      rw [cb, card_univ, Fintype.card_fin] at both
      simpa [h5, B] using (show (univ.filter fun i : Fin n => i.val ∉ B).card = n - 6 by omega)
    have hsh : (univ.filter fun i : Fin n => state 9 n 5 (i + s) = true).card = (univ.filter fun i : Fin n => state 9 n 5 i = true).card :=
      card_bij (fun i _ => i + s) (fun _ hi => by simpa using hi) (fun _ _ _ _ he => add_right_cancel he)
        fun i hi => ⟨i - s, by simpa using hi, sub_add_cancel i s⟩
    have hc : (univ.filter fun i : Fin n => state 9 n 5 (i + s) = true).card = (univ.filter fun i : Fin n => state 9 n 4 i = true).card :=
      congrArg (fun f : Fin n → Bool => (univ.filter (f · = true)).card) (funext h)
    rw [hsh, cA, cB] at hc; omega
  have hshift : ∀ (y : Fin n → Bool) (s i : Fin n), step 9 n (fun j => y (j + s)) i = step 9 n y (i + s) := fun y s i => by
    have hprev (j : Fin n) : (⟨(j.val + n - 1) % n, Nat.mod_lt _ (Fin.pos j)⟩ : Fin n) = j - 1 :=
      Fin.ext <| by simp only [Fin.sub_def, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]; congr 1; omega
    have hnext (j : Fin n) : (⟨(j.val + 1) % n, Nat.mod_lt _ (Fin.pos j)⟩ : Fin n) = j + 1 :=
      Fin.ext <| by simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
    unfold step; rw [hprev i, hprev (i + s), hnext i, hnext (i + s)]; dsimp only
    rw [show i - 1 + s = (i + s) - 1 by abel, show i + 1 + s = (i + s) + 1 by abel]
  let K := if n % 2 = 0 then n / 2 else n
  have hpos : 0 < K := by dsimp [K]; split <;> omega
  have hlen : 2 * K = if n % 2 = 0 then n else 2 * n := by dsimp [K]; split <;> omega
  let x := state 9 n
  have slide : ∀ t i, x (6 + t) i = x (4 + t) (i - 2) := fun t => by
    induction t with
    | zero => exact h6
    | succ t ih => intro i; change step 9 n (x (6 + t)) i = step 9 n (x (4 + t)) (i - 2); rw [funext ih]; simpa [sub_eq_add_neg] using hshift (x (4 + t)) (-2) i
  have evenp : ∀ k i, x (4 + 2 * k) i = x 4 (i - ((2 * k : ℕ) : Fin n)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i; rw [show 4 + 2 * (k + 1) = 6 + 2 * k by omega, slide, ih, show 2 * (k + 1) = 2 * k + 2 by omega, Nat.cast_add]
      push_cast; congr 1; abel
  have oddp (k : ℕ) (i : Fin n) : x (4 + (2 * k + 1)) i = x 5 (i - ((2 * k : ℕ) : Fin n)) := by
    change step 9 n (x (4 + 2 * k)) i = step 9 n (x 4) (i - ((2 * k : ℕ) : Fin n))
    rw [funext (evenp k)]; simpa [sub_eq_add_neg] using hshift (x 4) (-((2 * k : ℕ) : Fin n)) i
  have hself : ((2 * K : ℕ) : Fin n) = 0 := Fin.ext <| by rw [Fin.val_natCast, hlen]; split <;> simp
  have per : Function.Periodic (fun j => x (4 + j)) (2 * K) := fun j => by
    induction j with
    | zero => simpa only [zero_add, add_zero, hself, sub_zero] using funext (evenp K)
    | succ j ih => change x (4 + (j + 1 + 2 * K)) = x (4 + (j + 1)); rw [show 4 + (j + 1 + 2 * K) = (4 + (j + 2 * K)) + 1 by omega]; exact congrArg (step 9 n) ih
  have mem : 2 * K ∈ {p : ℕ | 0 < p ∧ EventualPeriod 9 n p} :=
    ⟨by omega, 4, fun t ht => let ⟨j, hj⟩ := Nat.exists_eq_add_of_le ht; hj ▸ by simpa only [Nat.add_assoc] using per j⟩
  rw [a, if_neg (by omega : n ≠ 0), ← hlen]
  refine le_antisymm (Nat.sInf_le mem) (le_csInf ⟨_, mem⟩ fun r ⟨hr, U, hU⟩ => by
    by_contra! small
    have hu : U ≤ 4 + U * (2 * K) := by nlinarith
    have p0 := per.nat_mul U 0; have pr := per.nat_mul U r
    simp only [Nat.cast_id, zero_add, add_zero] at p0 pr
    have same : x (4 + r) = x 4 :=
      pr.symm.trans <| (by congr 1; omega : x (4 + (r + U * (2 * K))) = x (4 + U * (2 * K) + r)).trans <| (hU _ hu).trans p0
    let k := r / 2
    rcases (show r = 2 * k ∨ r = 2 * k + 1 by dsimp [k]; omega) with h | h
    · rw [h] at same
      have hz := hstab (-((2 * k : ℕ) : Fin n)) fun i => by simpa [← sub_eq_add_neg] using (evenp k i).symm.trans (congrFun same i)
      have zv := congrArg Fin.val (neg_eq_zero.mp hz); simp only [Fin.val_natCast, Fin.val_zero] at zv
      by_cases low : 2 * k < n
      · rw [Nat.mod_eq_of_lt low] at zv; omega
      · have bnd : 2 * k < 2 * n := by rw [hlen] at small; split at small <;> omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at zv
        rw [hlen] at small; split at small <;> omega
    · rw [h] at same
      exact hdiff (-((2 * k : ℕ) : Fin n)) fun i => by simpa [← sub_eq_add_neg] using (oddp k i).symm.trans (congrFun same i))

theorem main_proof : type_of% @OMA.S_oeis_a334511.main := by
  have hrec (n : ℕ) (hn : 14 < n) : (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
    rw [rule9_large n (by omega), rule9_large (n - 2) (by omega), rule9_large (n - 4) (by omega)]
    split_ifs <;> omega
  refine ⟨fun n hn => ?_, hrec, ?_⟩
  · rw [rule9_large n hn]
    by_cases h : n % 2 = 0
    · have hp : (-1 : ℤ) ^ n = 1 := by rw [show n = 2 * (n / 2) by omega, pow_mul]; norm_num
      rw [if_pos h, hp]; omega
    · have hp : (-1 : ℤ) ^ n = -1 := by rw [show n = 2 * (n / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [if_neg h, hp]; omega
  · let A := mk fun n => (a n : ℤ)
    change A * ((1 - X) ^ 2 * (1 + X) ^ 2) = _
    rw [show A * ((1 - X) ^ 2 * (1 + X) ^ 2) = A - C 2 * (A * X ^ 2) + A * X ^ 4 by norm_num [map_ofNat]; ring,
      show X * (2 + 2 * X - 2 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 5 + 3 * X ^ 6 - 4 * X ^ 7 +
        10 * X ^ 8 - 10 * X ^ 9 - 9 * X ^ 10 + 14 * X ^ 11 - 5 * X ^ 13) =
        C (2 : ℤ) * X ^ 1 + C 2 * X ^ 2 - C 2 * X ^ 3 - C 2 * X ^ 4 + C 7 * X ^ 6 + C 3 * X ^ 7 - C 4 * X ^ 8 +
        C 10 * X ^ 9 - C 10 * X ^ 10 - C 9 * X ^ 11 + C 14 * X ^ 12 - C 5 * X ^ 14 by norm_num [map_ofNat]; ring]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, A, coeff_mk, coeff_C]
    by_cases large : 14 < n
    · simp (disch := omega) only [if_neg, if_pos]; linarith [hrec n large]
    · have val (k : ℕ) : a k = if k < 11 then ([0, 2, 2, 2, 2, 2, 9, 5, 12, 18, 5] : List ℕ).getD k 0 else if k % 2 = 0 then k else 2 * k := by
        by_cases h : k < 11
        · rw [if_pos h]; exact rule9_small k h
        · rw [if_neg h]; exact rule9_large k (by omega)
      interval_cases n <;> norm_num [val, List.getD]

end A334511

theorem OMA.solution : type_of% @OMA.S_oeis_a334511.main := A334511.main_proof
