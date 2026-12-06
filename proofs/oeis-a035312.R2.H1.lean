import OMAReductions.R_oeis_a035312_R2

-- Step oeis-a035312.R2.H1: hypothesis H1 of reduction oeis-a035312.R2
-- Credit: @pankajarm

namespace Zorach56

open OMA.S_oeis_a035312

def firstEntries : List ℕ :=
  [1, 2, 4, 7, 5, 8, 10, 14, 15, 19, 16, 20, 21, 22, 27, 30, 28, 33, 32, 38, 37, 39, 44, 45, 51, 46, 47, 54, 55, 52, 59, 62, 60, 64, 50, 67, 72, 78, 74, 68, 81, 82, 80, 85, 79, 87, 86, 91, 90, 94, 102, 98, 103, 99, 105, 100]

def buildRow : List ℕ → ℕ → List ℕ
  | [], x => [x]
  | a :: rest, x => x :: buildRow rest (x + a)

def buildRowsAux : List ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | prev, x :: xs =>
      let r := buildRow prev x
      r :: buildRowsAux r xs

def zorachRows : List (List ℕ) :=
  match firstEntries with
  | [] => []
  | x :: xs => [x] :: buildRowsAux [x] xs

def Z (n k : ℕ) : ℕ := (zorachRows.getD n []).getD k 0

def appearPos : List (ℕ × ℕ) :=
  [(0, 0), (0, 0), (1, 0), (1, 1), (2, 0), (4, 0), (2, 1), (3, 0), (5, 0), (2, 2), (6, 0), (3, 1), (4, 1), (5, 1), (7, 0), (8, 0), (10, 0), (3, 2), (6, 1), (9, 0), (11, 0), (12, 0), (13, 0), (4, 2), (7, 1), (5, 2), (3, 3), (14, 0), (16, 0), (8, 1), (15, 0), (6, 2), (18, 0), (17, 0), (9, 1), (10, 1), (11, 1), (20, 0), (19, 0), (21, 0), (4, 3), (12, 1), (7, 2), (13, 1), (22, 0), (23, 0), (25, 0), (26, 0), (5, 3), (14, 1), (34, 0), (24, 0), (29, 0), (8, 2), (27, 0), (28, 0), (6, 3), (15, 1), (16, 1), (30, 0), (32, 0), (17, 1), (31, 0), (9, 2), (33, 0), (18, 1), (4, 4), (35, 0), (39, 0), (10, 2), (19, 1), (11, 2), (36, 0), (7, 3), (38, 0), (20, 1), (21, 1), (12, 2), (37, 0), (44, 0), (42, 0), (40, 0), (41, 0), (22, 1), (13, 2), (43, 0), (46, 0), (45, 0), (5, 4), (23, 1), (48, 0), (47, 0), (14, 2), (26, 1), (49, 0), (8, 3), (24, 1), (25, 1), (51, 0), (53, 0), (55, 0), (27, 1), (50, 0), (52, 0), (6, 4), (54, 0)]

def extraColl : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(3, 5, 1, 2, 2), (9, 16, 1, 6, 2), (15, 28, 2, 6, 4), (17, 32, 3, 7, 5), (19, 37, 1, 10, 2), (24, 46, 7, 15, 8), (24, 47, 1, 14, 2), (24, 50, 1, 8, 3), (27, 50, 1, 25, 1), (27, 52, 2, 6, 5), (28, 50, 1, 6, 4), (28, 52, 1, 15, 2), (29, 50, 6, 17, 7), (30, 50, 3, 7, 6), (31, 50, 1, 28, 1), (31, 60, 1, 17, 2), (32, 50, 2, 7, 5), (33, 50, 2, 31, 2), (36, 68, 1, 19, 2), (37, 68, 1, 11, 3), (37, 74, 3, 20, 4), (38, 68, 2, 21, 3), (40, 79, 2, 37, 2), (40, 80, 1, 12, 3), (41, 79, 2, 13, 4), (41, 80, 1, 13, 3), (42, 79, 1, 13, 3), (43, 79, 1, 22, 2), (45, 86, 1, 43, 1), (47, 90, 1, 14, 3), (50, 98, 1, 6, 5), (50, 99, 1, 25, 2), (50, 100, 1, 27, 2), (52, 99, 3, 16, 5), (52, 100, 1, 15, 3), (54, 100, 2, 52, 2)]

def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictInc (b :: rest)

def mergeDisjointAux : ℕ → List ℕ → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, [], ys => some ys
  | _ + 1, xs, [] => some xs
  | fuel + 1, x :: xs, y :: ys =>
      if Nat.blt x y then
        match mergeDisjointAux fuel xs (y :: ys) with
        | none => none
        | some zs => some (x :: zs)
      else if Nat.blt y x then
        match mergeDisjointAux fuel (x :: xs) ys with
        | none => none
        | some zs => some (y :: zs)
      else
        none

def mergeDisjoint (xs ys : List ℕ) : Option (List ℕ) :=
  mergeDisjointAux (xs.length + ys.length + 1) xs ys

def allDisjointCheck (acc : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | r :: rs =>
      if isStrictInc r then
        match mergeDisjoint acc r with
        | none => false
        | some acc' => allDisjointCheck acc' rs
      else false

def checkAppear : Bool :=
  (List.range 105).all fun idx =>
    let m := idx + 1
    let p := appearPos.getD m (99, 99)
    decide (p.1 < 56) && decide (p.2 ≤ p.1) && decide (Z p.1 p.2 = m)

def checkMinRow (n : ℕ) : Bool :=
  let x0 := firstEntries.getD n 0
  (List.range (x0 - 1)).all fun idx =>
    let x := idx + 1
    let p := appearPos.getD x (99, 99)
    decide (p.1 < n) ||
      extraColl.any fun e =>
        decide (e.1 = n) && decide (e.2.1 = x) &&
          decide (e.2.2.1 ≤ n) && decide (e.2.2.2.1 < n) && decide (e.2.2.2.2 ≤ e.2.2.2.1) &&
          decide (Z e.2.2.2.1 e.2.2.2.2 + Z n 0 = Z n e.2.2.1 + x)

def checkAllMin : Bool :=
  (List.range 56).all checkMinRow

def checkBasics : Bool :=
  decide (zorachRows.length = 56) &&
  (List.range 56).all fun n =>
    decide ((zorachRows.getD n []).length = n + 1) &&
    decide (1 ≤ firstEntries.getD n 0) &&
    decide (firstEntries.getD n 0 ≤ 105) &&
    decide (Z n 0 = firstEntries.getD n 0)

lemma getD_buildRow_zero (prev : List ℕ) (x : ℕ) :
    (buildRow prev x).getD 0 0 = x := by
  cases prev <;> rfl

lemma getD_buildRow_succ (prev : List ℕ) (x k : ℕ) (hk : k < prev.length) :
    (buildRow prev x).getD (k + 1) 0 = (buildRow prev x).getD k 0 + prev.getD k 0 := by
  induction prev generalizing x k with
  | nil => simp at hk
  | cons a rest ih =>
      cases k with
      | zero =>
          simp only [buildRow, List.getD_cons_succ, List.getD_cons_zero, getD_buildRow_zero]
      | succ k' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
          simpa [buildRow] using ih (x + a) k' hk

lemma length_buildRow (prev : List ℕ) (x : ℕ) :
    (buildRow prev x).length = prev.length + 1 := by
  induction prev generalizing x with
  | nil => rfl
  | cons a rest ih => simp [buildRow, ih]

lemma getD_buildRowsAux_succ (prev : List ℕ) (xs : List ℕ) (n : ℕ) (hn : n + 1 < xs.length) :
    (buildRowsAux prev xs).getD (n + 1) [] =
      buildRow ((buildRowsAux prev xs).getD n []) (xs.getD (n + 1) 0) := by
  induction xs generalizing prev n with
  | nil => simp at hn
  | cons x rest ih =>
      cases n with
      | zero =>
          cases rest with
          | nil => simp at hn
          | cons y ys =>
              simp [buildRowsAux]
      | succ n' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hn
          simpa [buildRowsAux] using ih (buildRow prev x) n' hn

lemma zorachRows_step (n : ℕ) (hn : n < 55) :
    zorachRows.getD (n + 1) [] = buildRow (zorachRows.getD n []) (firstEntries.getD (n + 1) 0) := by
  cases n with
  | zero =>
      rfl
  | succ n' =>
      have hlen : n' + 1 < firstEntries.tail.length := by
        have : firstEntries.tail.length = 55 := by decide
        omega
      simpa [zorachRows, firstEntries] using
        getD_buildRowsAux_succ [1] firstEntries.tail n' hlen

lemma checkBasics_true : checkBasics = true := by decide

lemma zorachRows_len (n : ℕ) (hn : n < 56) :
    (zorachRows.getD n []).length = n + 1 := by
  have h := checkBasics_true
  simp only [checkBasics, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact (h.2 n hn).1.1.1

lemma Z_step (n k : ℕ) (hn : n < 56) (hk : k < n) :
    Z n (k + 1) = Z n k + Z (n - 1) k := by
  cases n with
  | zero => omega
  | succ n' =>
      have hn' : n' < 55 := by omega
      have hlen : k < (zorachRows.getD n' []).length := by
        rw [zorachRows_len n' (by omega)]
        omega
      unfold Z
      rw [zorachRows_step n' hn', getD_buildRow_succ _ _ _ hlen]
      rfl

lemma Z_zero_ge_one (n : ℕ) (hn : n < 56) : 1 ≤ Z n 0 := by
  have h := checkBasics_true
  simp only [checkBasics, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  have h1 := (h.2 n hn).1.1.2
  have h2 := (h.2 n hn).2
  omega

lemma Z_zero_eq_first (n : ℕ) (hn : n < 56) : Z n 0 = firstEntries.getD n 0 := by
  have h := checkBasics_true
  simp only [checkBasics, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact (h.2 n hn).2

lemma isStrictInc_pairwise : ∀ l : List ℕ, isStrictInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
      simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := isStrictInc_pairwise (b :: rest) h.2
      rw [List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hc')

lemma mergeDisjointAux_spec :
    ∀ (fuel : ℕ) (xs ys zs : List ℕ),
      xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → mergeDisjointAux fuel xs ys = some zs →
      zs.Pairwise (· < ·) ∧
      (∀ a, a ∈ zs ↔ a ∈ xs ∨ a ∈ ys) ∧
      (∀ x ∈ xs, ∀ y ∈ ys, x ≠ y)
  | 0, _, _, _, _, _, hm => by simp [mergeDisjointAux] at hm
  | _ + 1, [], ys, zs, _, hys, hm => by
      simp only [mergeDisjointAux, Option.some.injEq] at hm
      subst hm
      exact ⟨hys, fun a => by simp, fun x hx => by simp at hx⟩
  | _ + 1, x :: xs, [], zs, hxs, _, hm => by
      simp only [mergeDisjointAux, Option.some.injEq] at hm
      subst hm
      exact ⟨hxs, fun a => by simp, fun _ _ y hy => by simp at hy⟩
  | fuel + 1, x :: xs, y :: ys, zs, hxs, hys, hm => by
      rw [List.pairwise_cons] at hxs hys
      unfold mergeDisjointAux at hm
      by_cases hxy : Nat.blt x y = true
      · rw [if_pos hxy] at hm
        have hxy' : x < y := Nat.blt_eq.mp hxy
        cases hrec : mergeDisjointAux fuel xs (y :: ys) with
        | none => simp [hrec] at hm
        | some ws =>
            simp only [hrec, Option.some.injEq] at hm
            subst hm
            have ⟨hpw, hmem, hdisj⟩ :=
              mergeDisjointAux_spec fuel xs (y :: ys) ws hxs.2 (List.pairwise_cons.mpr hys) hrec
            refine ⟨List.pairwise_cons.mpr ⟨?_, hpw⟩, fun a => ?_, fun u hu v hv => ?_⟩
            · intro c hc
              rcases (hmem c).mp hc with hcx | hcy
              · exact hxs.1 c hcx
              · rcases List.mem_cons.mp hcy with rfl | hcy'
                · exact hxy'
                · exact lt_trans hxy' (hys.1 c hcy')
            · simp only [List.mem_cons, hmem]
              tauto
            · rcases List.mem_cons.mp hu with rfl | hu'
              · rcases List.mem_cons.mp hv with rfl | hv'
                · omega
                · have := hys.1 v hv'; omega
              · exact hdisj u hu' v hv
      · rw [if_neg hxy] at hm
        by_cases hyx : Nat.blt y x = true
        · rw [if_pos hyx] at hm
          have hyx' : y < x := Nat.blt_eq.mp hyx
          cases hrec : mergeDisjointAux fuel (x :: xs) ys with
          | none => simp [hrec] at hm
          | some ws =>
              simp only [hrec, Option.some.injEq] at hm
              subst hm
              have ⟨hpw, hmem, hdisj⟩ :=
                mergeDisjointAux_spec fuel (x :: xs) ys ws (List.pairwise_cons.mpr hxs) hys.2 hrec
              refine ⟨List.pairwise_cons.mpr ⟨?_, hpw⟩, fun a => ?_, fun u hu v hv => ?_⟩
              · intro c hc
                rcases (hmem c).mp hc with hcx | hcy
                · rcases List.mem_cons.mp hcx with rfl | hcx'
                  · exact hyx'
                  · exact lt_trans hyx' (hxs.1 c hcx')
                · exact hys.1 c hcy
              · simp only [List.mem_cons, hmem]
                tauto
              · rcases List.mem_cons.mp hv with rfl | hv'
                · rcases List.mem_cons.mp hu with rfl | hu'
                  · omega
                  · have := hxs.1 u hu'; omega
                · exact hdisj u hu v hv'
        · rw [if_neg hyx] at hm
          simp at hm

lemma mergeDisjoint_spec (xs ys zs : List ℕ)
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·))
    (hm : mergeDisjoint xs ys = some zs) :
    zs.Pairwise (· < ·) ∧
    (∀ a, a ∈ zs ↔ a ∈ xs ∨ a ∈ ys) ∧
    (∀ x ∈ xs, ∀ y ∈ ys, x ≠ y) :=
  mergeDisjointAux_spec (xs.length + ys.length + 1) xs ys zs hxs hys hm

lemma allDisjointCheck_spec :
    ∀ (rs : List (List ℕ)) (acc : List ℕ),
      acc.Pairwise (· < ·) → allDisjointCheck acc rs = true →
      (∀ i < rs.length, ∀ a ∈ rs.getD i [], a ∉ acc) ∧
      (∀ i j, i < j → j < rs.length → ∀ a ∈ rs.getD i [], ∀ b ∈ rs.getD j [], a ≠ b)
  | [], acc, _, _ => ⟨fun i hi => by simp at hi, fun _ _ _ hj => by simp at hj⟩
  | r :: rs, acc, hacc, hchk => by
      unfold allDisjointCheck at hchk
      by_cases hinc : isStrictInc r = true
      · rw [if_pos hinc] at hchk
        cases hm : mergeDisjoint acc r with
        | none => simp [hm] at hchk
        | some acc' =>
            simp only [hm] at hchk
            have ⟨hacc', hmem', hdisj'⟩ :=
              mergeDisjoint_spec acc r acc' hacc (isStrictInc_pairwise r hinc) hm
            have ⟨hnotacc', hpair⟩ := allDisjointCheck_spec rs acc' hacc' hchk
            refine ⟨fun i hi a ha => ?_, fun i j hij hj a ha b hb => ?_⟩
            · cases i with
              | zero =>
                  intro hmem
                  exact hdisj' a hmem a (by simpa using ha) rfl
              | succ i' =>
                  intro hmem
                  exact hnotacc' i' (by simpa using hi) a (by simpa using ha)
                    ((hmem' a).mpr (Or.inl hmem))
            · cases i with
              | zero =>
                  cases j with
                  | zero => omega
                  | succ j' =>
                      intro heq
                      subst heq
                      exact hnotacc' j' (by simpa using hj) a (by simpa using hb)
                        ((hmem' a).mpr (Or.inr (by simpa using ha)))
              | succ i' =>
                  cases j with
                  | zero => omega
                  | succ j' =>
                      exact hpair i' j' (by omega) (by simpa using hj) a (by simpa using ha)
                        b (by simpa using hb)
      · rw [if_neg hinc] at hchk
        simp at hchk

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma allDisjoint_true : allDisjointCheck [] zorachRows = true := by decide

lemma Z_disjoint {n i k j : ℕ} (hn : n < 56) (hin : i < n) (hk : k ≤ n) (hj : j ≤ i) :
    Z n k ≠ Z i j := by
  have hlen : zorachRows.length = 56 := by
    have h := checkBasics_true
    simp only [checkBasics, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have ⟨_, hpair⟩ := allDisjointCheck_spec zorachRows [] List.Pairwise.nil allDisjoint_true
  have h1 : Z i j ∈ zorachRows.getD i [] := by
    unfold Z
    have hli : j < (zorachRows.getD i []).length := by rw [zorachRows_len i (by omega)]; omega
    rw [List.getD_eq_getElem _ _ hli]
    exact List.getElem_mem hli
  have h2 : Z n k ∈ zorachRows.getD n [] := by
    unfold Z
    have hln : k < (zorachRows.getD n []).length := by rw [zorachRows_len n hn]; omega
    rw [List.getD_eq_getElem _ _ hln]
    exact List.getElem_mem hln
  exact (hpair i n hin (by omega) _ h1 _ h2).symm

set_option maxHeartbeats 2000000 in
lemma checkAppear_true : checkAppear = true := by decide

set_option maxHeartbeats 2000000 in
lemma checkAllMin_true : checkAllMin = true := by decide

lemma appearPos_spec {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 105) :
    let p := appearPos.getD m (99, 99)
    p.1 < 56 ∧ p.2 ≤ p.1 ∧ Z p.1 p.2 = m := by
  have h := checkAppear_true
  simp only [checkAppear, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have h' := h (m - 1) (by omega)
  have hsub : m - 1 + 1 = m := by omega
  rw [hsub] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

lemma rowFrom_shift {T : ℕ → ℕ → ℕ} {n : ℕ} (hn : n < 56)
    (hprev : ∀ j < n, T (n - 1) j = Z (n - 1) j) (x : ℕ) :
    ∀ k ≤ n, rowFrom T n x k + Z n 0 = Z n k + x := by
  intro k hk
  induction k with
  | zero =>
      simp [rowFrom, Nat.add_comm]
  | succ k' ih =>
      have hk' : k' < n := by omega
      simp only [rowFrom]
      rw [hprev k' hk', Z_step n k' hn hk']
      have hih := ih (by omega)
      omega

lemma T_eq_Z (T : ℕ → ℕ → ℕ) (hT : IsZorach T) :
    ∀ n < 56, ∀ k ≤ n, T n k = Z n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      have hprev : ∀ j < n, T (n - 1) j = Z (n - 1) j := by
        intro j hj
        cases n with
        | zero => omega
        | succ n' => exact ih n' (by omega) (by omega) j (by omega)
      have hrowZ : ∀ k ≤ n, rowFrom T n (Z n 0) k = Z n k := by
        intro k hk
        have h := rowFrom_shift hn hprev (Z n 0) k hk
        omega
      have hadmZ : Admissible T n (Z n 0) := by
        refine ⟨Z_zero_ge_one n hn, ?_⟩
        intro k hk i hin j hji
        rw [hrowZ k hk, ih i hin (by omega) j hji]
        exact Z_disjoint hn hin hk hji
      have ⟨hadmT, hminT, hrowT⟩ := hT n
      have hle : T n 0 ≤ Z n 0 := by
        by_contra! hlt
        exact hminT (Z n 0) hlt hadmZ
      have hge : Z n 0 ≤ T n 0 := by
        by_contra! hlt
        have hx1 : 1 ≤ T n 0 := hadmT.1
        have hmin := checkAllMin_true
        simp only [checkAllMin, List.all_eq_true, List.mem_range] at hmin
        have hrowm := hmin n hn
        simp only [checkMinRow, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hrowm
        have hzf := Z_zero_eq_first n hn
        have hxlt : T n 0 - 1 < firstEntries.getD n 0 - 1 := by omega
        have hcase := hrowm (T n 0 - 1) hxlt
        have hsub : T n 0 - 1 + 1 = T n 0 := Nat.sub_add_cancel hx1
        rw [hsub] at hcase
        rcases hcase with hlt_app | ⟨e, _, he⟩
        · have hmax : firstEntries.getD n 0 ≤ 105 := by
            have hb := checkBasics_true
            simp only [checkBasics, Bool.and_eq_true, List.all_eq_true, List.mem_range,
              decide_eq_true_eq] at hb
            exact (hb.2 n hn).1.2
          have ⟨_, hp2, hpz⟩ := appearPos_spec hx1 (by omega)
          have hcoll := hadmT.2 0 (Nat.zero_le n) (appearPos.getD (T n 0) (99, 99)).1 hlt_app
            (appearPos.getD (T n 0) (99, 99)).2 hp2
          rw [ih _ hlt_app (by omega) _ hp2, hpz] at hcoll
          exact hcoll rfl
        · rcases he with ⟨⟨⟨⟨⟨_, _⟩, hk_le⟩, hi_lt⟩, hj_le⟩, hsum⟩
          have hsh := rowFrom_shift hn hprev (T n 0) e.2.2.1 hk_le
          have hcoll := hadmT.2 e.2.2.1 hk_le e.2.2.2.1 hi_lt e.2.2.2.2 hj_le
          rw [ih _ hi_lt (by omega) _ hj_le] at hcoll
          exact hcoll (by omega)
      have heq0 : T n 0 = Z n 0 := le_antisymm hle hge
      intro k hk
      rw [hrowT k hk, heq0, hrowZ k hk]

end Zorach56

theorem OMA.solution : OMA.R_oeis_a035312_R2.H1 := by
  intro T hT m hm1 hm100
  have ⟨hn56, hkn, hzm⟩ := Zorach56.appearPos_spec hm1 (by omega)
  refine ⟨(Zorach56.appearPos.getD m (99, 99)).1, (Zorach56.appearPos.getD m (99, 99)).2,
    by omega, hkn, ?_⟩
  rw [Zorach56.T_eq_Z T hT _ hn56 _ hkn, hzm]
