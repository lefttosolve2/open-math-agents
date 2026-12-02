import OMAStatements.S_mo_437509
import Mathlib

namespace OMA.S_mo_437509

open scoped BigOperators

private lemma length_clearFirst : ∀ w : List Bool, (clearFirst w).length = w.length
  | [] => rfl
  | true :: _ => rfl
  | false :: w => by simp [clearFirst, length_clearFirst w]

private lemma length_fillRun : ∀ w : List Bool, (fillRun w).length = w.length
  | [] => rfl
  | true :: w => by simp [fillRun, length_fillRun w]
  | false :: _ => rfl

private lemma length_fill : ∀ w : List Bool, (fill w).length = w.length
  | [] => rfl
  | false :: w => by simp [fill, length_fill w]
  | true :: w => by simp [fill, length_fillRun w]

private def ab (w : List Bool) : ℕ := aBits w.length w

private lemma ab_nil : ab [] = 1 := rfl

private lemma ab_true (w : List Bool) : ab (true :: w) = ab w := rfl

private lemma ab_false (w : List Bool) :
    ab (false :: w) = ab w + if true ∈ w then ab (clearFirst w) else 0 := by
  simp only [ab, List.length_cons, aBits]
  split_ifs
  · rw [length_clearFirst]
  · rfl

private lemma ab_replicate_true_append (k : ℕ) (w : List Bool) :
    ab (List.replicate k true ++ w) = ab w := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, ab_true, ih]

private lemma ab_false_replicate_true_append (k : ℕ) (w : List Bool) (hw : true ∈ w) :
    ab (false :: (List.replicate k true ++ w)) = (k + 1) * ab w + ab (clearFirst w) := by
  induction k with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, ab_false, if_pos hw, zero_add, one_mul]
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, ab_false]
      have hmem : true ∈ true :: (List.replicate k true ++ w) := by simp
      rw [if_pos hmem, ab_true, ab_replicate_true_append, clearFirst, ih]
      ring

private lemma clearFirst_replicate_false_append (a : ℕ) (w : List Bool) :
    clearFirst (List.replicate a false ++ w) = List.replicate a false ++ clearFirst w := by
  induction a with
  | zero => rfl
  | succ a ih =>
      rw [List.replicate_succ, List.cons_append, clearFirst, ih]
      rfl

private lemma ab_replicate_false_true_aux :
    ∀ s a b : ℕ, a + b = s → ab (List.replicate a false ++ List.replicate b true) = Nat.choose s a := by
  intro s
  induction s with
  | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      rfl
  | succ s ih =>
      intro a b hab
      cases a with
      | zero =>
          simp only [List.replicate_zero, List.nil_append, Nat.choose_zero_right]
          simpa [ab_nil] using ab_replicate_true_append b []
      | succ a =>
          cases b with
          | zero =>
              have hs : a = s := by omega
              subst hs
              rw [List.replicate_succ, List.cons_append, ab_false]
              have hnot : true ∉ List.replicate a false ++ List.replicate 0 true := by simp
              rw [if_neg hnot, add_zero, ih a 0 (by omega), Nat.choose_self, Nat.choose_self]
          | succ b =>
              rw [List.replicate_succ, List.cons_append, ab_false]
              have hmem : true ∈ List.replicate a false ++ List.replicate (b + 1) true := by simp
              rw [if_pos hmem]
              have hcl : clearFirst (List.replicate (b + 1) true) = false :: List.replicate b true := rfl
              rw [clearFirst_replicate_false_append, hcl]
              have hrep : List.replicate a false ++ false :: List.replicate b true =
                  List.replicate (a + 1) false ++ List.replicate b true := by
                rw [List.replicate_succ', List.append_assoc]
                rfl
              rw [hrep, ih a (b + 1) (by omega), ih (a + 1) b (by omega), Nat.choose_succ_succ]

private lemma ab_replicate_false_true (a b : ℕ) :
    ab (List.replicate a false ++ List.replicate b true) = Nat.choose (a + b) a :=
  ab_replicate_false_true_aux (a + b) a b rfl

private lemma takeWhile_not_eq_replicate :
    ∀ w : List Bool,
      w.takeWhile (fun b => !b) = List.replicate (w.takeWhile (fun b => !b)).length false
  | [] => rfl
  | false :: ws => by
      simp only [List.takeWhile, Bool.not_false, List.length_cons, List.replicate_succ]
      congr 1
      exact takeWhile_not_eq_replicate ws
  | true :: _ => rfl

private lemma dropWhile_not_cases (w : List Bool) :
    w.dropWhile (fun b => !b) = [] ∨ ∃ u', w.dropWhile (fun b => !b) = true :: u' := by
  induction w with
  | nil => left; rfl
  | cons b ws ih =>
      cases b
      · simpa [List.dropWhile] using ih
      · right; exact ⟨ws, rfl⟩

private lemma fill_replicate_false_append (k : ℕ) (u : List Bool) :
    fill (List.replicate k false ++ u) = List.replicate k false ++ fill u := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.replicate_succ, List.cons_append, fill, ih]
      rfl

private lemma fillRun_count_true_of_mem_false :
    ∀ u : List Bool, false ∈ u → (fillRun u).count true = u.count true + 1
  | [], h => by simp at h
  | false :: u, _ => by simp [fillRun]
  | true :: u, h => by
      have hu : false ∈ u := by simpa using h
      simp [fillRun, fillRun_count_true_of_mem_false u hu]

private lemma fillRun_of_not_mem_false :
    ∀ u : List Bool, false ∉ u → fillRun u = u
  | [], _ => rfl
  | false :: _, h => by simp at h
  | true :: u, h => by
      have hu : false ∉ u := by intro h0; exact h (by simp [h0])
      simp [fillRun, fillRun_of_not_mem_false u hu]

private lemma fill_of_not_mem_false :
    ∀ u : List Bool, false ∉ u → fill u = u
  | [], _ => rfl
  | false :: _, h => by simp at h
  | true :: u, h => by
      have hu : false ∉ u := by intro h0; exact h (by simp [h0])
      simp [fill, fillRun_of_not_mem_false u hu]

private lemma clearFirst_map_not_append_of_mem_false :
    ∀ (u rest : List Bool), false ∈ u →
      clearFirst (u.map (fun b => !b) ++ rest) = (fillRun u).map (fun b => !b) ++ rest
  | [], _, h => by simp at h
  | false :: u, rest, _ => by
      simp [clearFirst, fillRun]
  | true :: u, rest, h => by
      have hu : false ∈ u := by simpa using h
      simp [clearFirst, fillRun, clearFirst_map_not_append_of_mem_false u rest hu]

private lemma eq_replicate_true_of_not_mem_false (u : List Bool) (h : false ∉ u) :
    u = List.replicate (u.count true) true := by
  induction u with
  | nil => rfl
  | cons b us ih =>
      cases b
      · exfalso; exact h (by simp)
      · have hus : false ∉ us := fun h0 => h (by simp [h0])
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.replicate_succ]
        congr 1
        exact ih hus

private noncomputable def evalR (p : Polynomial ℕ) (r m : ℕ) : ℚ :=
  (1 / (Nat.factorial (r + 1) : ℚ)) *
    ∑ k ∈ Finset.Icc 1 (r + 2), ((m + 1 : ℕ) : ℚ) ^ (k - 1) * (p.coeff (r + 2 - k) : ℚ)

private lemma evalR_add (p q : Polynomial ℕ) (r m : ℕ) :
    evalR (p + q) r m = evalR p r m + evalR q r m := by
  simp only [evalR, Polynomial.coeff_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]

private lemma evalR_cX_mul (c : ℕ) (p : Polynomial ℕ) (r m : ℕ) :
    evalR (Polynomial.C ((r + 2) * c) * Polynomial.X * p) (r + 1) m = (c : ℚ) * evalR p r m := by
  simp only [evalR]
  have hsplit :
      ∑ k ∈ Finset.Icc 1 (r + 1 + 2),
        ((m + 1 : ℕ) : ℚ) ^ (k - 1) *
          ((Polynomial.C ((r + 2) * c) * Polynomial.X * p).coeff (r + 1 + 2 - k) : ℚ) =
      ∑ k ∈ Finset.Icc 1 (r + 2),
        ((m + 1 : ℕ) : ℚ) ^ (k - 1) *
          ((Polynomial.C ((r + 2) * c) * Polynomial.X * p).coeff (r + 3 - k) : ℚ) := by
    rw [show r + 1 + 2 = (r + 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    simp [mul_assoc]
  rw [hsplit]
  have hterm : ∀ k ∈ Finset.Icc 1 (r + 2),
      ((m + 1 : ℕ) : ℚ) ^ (k - 1) *
        ((Polynomial.C ((r + 2) * c) * Polynomial.X * p).coeff (r + 3 - k) : ℚ) =
      ((r + 2 : ℕ) : ℚ) * (c : ℚ) *
        (((m + 1 : ℕ) : ℚ) ^ (k - 1) * (p.coeff (r + 2 - k) : ℚ)) := by
    intro k hk
    have hk2 : k ≤ r + 2 := (Finset.mem_Icc.mp hk).2
    have hsub : r + 3 - k = (r + 2 - k) + 1 := by omega
    rw [hsub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hfac : ((Nat.factorial (r + 1 + 1) : ℕ) : ℚ) =
      ((r + 2 : ℕ) : ℚ) * ((Nat.factorial (r + 1) : ℕ) : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hr2 : ((r + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hfn : ((Nat.factorial (r + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hfac]
  field_simp

private lemma evalR_shift (p : Polynomial ℕ) (r m : ℕ) (hp : p.coeff (r + 2) = 0) :
    evalR p (r + 1) m = ((m + 1 : ℕ) : ℚ) / ((r + 2 : ℕ) : ℚ) * evalR p r m := by
  simp only [evalR]
  have hsum :
      ∑ k ∈ Finset.Icc 1 (r + 1 + 2),
        ((m + 1 : ℕ) : ℚ) ^ (k - 1) * (p.coeff (r + 1 + 2 - k) : ℚ) =
      ((m + 1 : ℕ) : ℚ) *
        ∑ j ∈ Finset.Icc 1 (r + 2),
          ((m + 1 : ℕ) : ℚ) ^ (j - 1) * (p.coeff (r + 2 - j) : ℚ) := by
    have h1 : Finset.Icc 1 (r + 1 + 2) = insert 1 (Finset.Icc 2 (r + 3)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h1, Finset.sum_insert (by simp)]
    have hzero : (p.coeff (r + 1 + 2 - 1) : ℚ) = 0 := by
      rw [show r + 1 + 2 - 1 = r + 2 by omega, hp]
      simp
    rw [hzero, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      refine ⟨j + 1, ?_, by omega⟩
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have he0 : k - 1 - 1 = k - 2 := by omega
      have he1 : k - 1 = (k - 2) + 1 := by omega
      have he2 : r + 1 + 2 - k = r + 2 - (k - 1) := by omega
      rw [he2, he0, he1, pow_succ]
      ring
  rw [hsum]
  have hfac : ((Nat.factorial (r + 1 + 1) : ℕ) : ℚ) =
      ((r + 2 : ℕ) : ℚ) * ((Nat.factorial (r + 1) : ℕ) : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hr2 : ((r + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hfn : ((Nat.factorial (r + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hfac]
  field_simp

private lemma main_ind :
    ∀ d (w : List Bool), w.length = d →
      (∀ t, w.count true + 1 < t → (row d w).coeff t = 0) ∧
      ∀ m : ℕ,
        (ab (w.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true) : ℚ) =
          evalR (row d w) (w.count true) m := by
  intro d
  induction d with
  | zero =>
      intro w hw
      have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
      subst hnil
      constructor
      · intro t ht
        simp only [List.count_nil, zero_add] at ht
        simp only [row, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        have h0 : t ≠ 0 := by omega
        have h1 : 1 ≠ t := by omega
        simp [h0, h1]
      · intro m
        have hlhs : ab ([].map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true) = m + 2 := by
          have h1 : [].map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true =
              List.replicate 1 false ++ List.replicate (m + 1) true := rfl
          rw [h1, ab_replicate_false_true, Nat.choose_one_right]
          omega
        rw [hlhs]
        simp only [evalR, List.count_nil, row]
        rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide]
        simp [Polynomial.coeff_one, Polynomial.coeff_X]
        ring
  | succ d ih =>
      intro w hw
      cases w with
      | nil => simp at hw
      | cons b u =>
          have hu : u.length = d := by simpa using hw
          cases b with
          | false =>
              obtain ⟨hdeg_u, heq_u⟩ := ih u hu
              constructor
              · intro t ht
                simpa [row, List.count_cons] using hdeg_u t (by simpa [List.count_cons] using ht)
              · intro m
                have hab : ab ((false :: u).map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true) =
                    ab (u.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true) := by
                  simp only [List.map_cons, Bool.not_false, List.cons_append, ab_true]
                rw [hab, heq_u m]
                simp [row]
          | true =>
              obtain ⟨hdeg_u, heq_u⟩ := ih u hu
              obtain ⟨hdeg_f, heq_f⟩ := ih (fill u) (by rw [length_fill, hu])
              set k := (u.takeWhile (fun b => !b)).length
              set v := u.dropWhile (fun b => !b) with hv_def
              have huv : u = List.replicate k false ++ v := by
                have h := (List.takeWhile_append_dropWhile (p := fun b => !b) (l := u)).symm
                rwa [takeWhile_not_eq_replicate u] at h
              have hcount_v : u.count true = v.count true := by
                rw [huv, List.count_append]
                simp [List.count_replicate]
              have hfill_u : fill u = List.replicate k false ++ fill v := by
                rw [huv, fill_replicate_false_append]
              have hv_cases : v = [] ∨ ∃ v', v = true :: v' := dropWhile_not_cases u
              have hcount_fill_le : (fill u).count true ≤ u.count true + 1 := by
                rw [hfill_u, List.count_append]
                simp only [List.count_replicate, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, zero_add]
                rw [hcount_v]
                rcases hv_cases with hv0 | ⟨v', hv'⟩
                · simp [hv0, fill]
                · by_cases hmem : false ∈ v
                  · have hf : fill v = fillRun v := by rw [hv']; rfl
                    rw [hf, fillRun_count_true_of_mem_false v hmem]
                  · rw [fill_of_not_mem_false v hmem]
                    omega
              constructor
              · intro t ht
                have ht' : u.count true + 2 < t := by
                  simpa [List.count_cons] using ht
                simp only [row, Polynomial.coeff_add]
                have h1 : (Polynomial.C ((u.count true + 2) * (k + 1)) * Polynomial.X * row d u).coeff t = 0 := by
                  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
                  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
                    hdeg_u t' (by omega), mul_zero]
                have h2 : (row d (fill u)).coeff t = 0 := hdeg_f t (by omega)
                rw [h1, h2, add_zero]
              · intro m
                set rest := v.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true
                have htrue_rest : true ∈ rest := by
                  simp [rest]
                have hmap_u : u.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true =
                    List.replicate k true ++ rest := by
                  rw [huv, List.map_append, List.map_replicate]
                  simp [rest, List.append_assoc]
                have hab_step :
                    ab ((true :: u).map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true) =
                      (k + 1) * ab rest + ab (clearFirst rest) := by
                  have h1 : (true :: u).map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true =
                      false :: (List.replicate k true ++ rest) := by
                    simp only [List.map_cons, Bool.not_true, List.cons_append]
                    congr 1
                  rw [h1, ab_false_replicate_true_append k rest htrue_rest]
                have hab_u : ab (u.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true) = ab rest := by
                  rw [hmap_u, ab_replicate_true_append]
                have hcount_tu : (true :: u).count true = u.count true + 1 := by
                  simp
                rw [hab_step, hcount_tu]
                simp only [row]
                rw [evalR_add, evalR_cX_mul]
                push_cast
                rw [← hab_u, heq_u m]
                congr 1
                by_cases hmem : false ∈ v
                · rcases hv_cases with hv0 | ⟨v', hv'⟩
                  · rw [hv0] at hmem; simp at hmem
                  · have hfv : fill v = fillRun v := by rw [hv']; rfl
                    have hcf : (fill u).count true = u.count true + 1 := by
                      rw [hfill_u, List.count_append, hfv, fillRun_count_true_of_mem_false v hmem,
                        hcount_v]
                      simp [List.count_replicate]
                    have hclear : clearFirst rest =
                        (fillRun v).map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true := by
                      simp only [rest, List.append_assoc]
                      rw [clearFirst_map_not_append_of_mem_false v ([false] ++ List.replicate (m + 1) true) hmem]
                    have hab_fill :
                        ab ((fill u).map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true) =
                          ab (clearFirst rest) := by
                      rw [hfill_u, hfv, List.map_append, List.map_replicate]
                      simp only [Bool.not_false, List.append_assoc, ab_replicate_true_append]
                      rw [hclear, List.append_assoc]
                    rw [← hab_fill, heq_f m, hcf]
                · have hfu : fill u = u := by
                    rw [hfill_u, fill_of_not_mem_false v hmem, ← huv]
                  rw [hfu, evalR_shift (row d u) (u.count true) m (hdeg_u (u.count true + 2) (by omega))]
                  rw [← heq_u m, hab_u]
                  have hv_rep : v = List.replicate (u.count true) true := by
                    rw [hcount_v]
                    exact eq_replicate_true_of_not_mem_false v hmem
                  have hrest_rep : rest =
                      List.replicate (u.count true + 1) false ++ List.replicate (m + 1) true := by
                    simp only [rest, hv_rep, List.map_replicate, Bool.not_true]
                    rw [← List.replicate_succ']
                  have hclear_rep : clearFirst rest =
                      List.replicate (u.count true + 2) false ++ List.replicate m true := by
                    have hcl : clearFirst (List.replicate (m + 1) true) = false :: List.replicate m true := rfl
                    rw [hrest_rep, clearFirst_replicate_false_append, hcl]
                    rw [show u.count true + 2 = (u.count true + 1) + 1 by omega]
                    conv_rhs => rw [List.replicate_succ', List.append_assoc]
                    rfl
                  rw [hclear_rep, hrest_rep, ab_replicate_false_true, ab_replicate_false_true]
                  have hsum1 : u.count true + 2 + m = u.count true + 1 + (m + 1) := by omega
                  rw [hsum1]
                  have hch : (u.count true + 2) * Nat.choose (u.count true + 1 + (m + 1)) (u.count true + 2) =
                      (m + 1) * Nat.choose (u.count true + 1 + (m + 1)) (u.count true + 1) := by
                    have hsub : u.count true + 1 + (m + 1) - (u.count true + 1) = m + 1 := by omega
                    have hmul := Nat.choose_succ_right_eq (u.count true + 1 + (m + 1)) (u.count true + 1)
                    rw [hsub] at hmul
                    linarith
                  have hr2 : ((u.count true + 2 : ℕ) : ℚ) ≠ 0 := by positivity
                  have hchq : ((u.count true + 2 : ℕ) : ℚ) *
                      ((Nat.choose (u.count true + 1 + (m + 1)) (u.count true + 2) : ℕ) : ℚ) =
                      ((m + 1 : ℕ) : ℚ) *
                      ((Nat.choose (u.count true + 1 + (m + 1)) (u.count true + 1) : ℕ) : ℚ) := by
                    exact_mod_cast hch
                  field_simp
                  linarith

private theorem w_main : ∀ n m : ℕ, 0 < n →
    let w := true :: lowBits (Nat.log2 n) n
    let z := w.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true
    let r := w.count true
    (aBits z.length z : ℚ) = (1 / (Nat.factorial (r + 1) : ℚ)) *
      (∑ k ∈ Finset.Icc 1 (r + 2),
        ((m + 1 : ℕ) : ℚ) ^ (k - 1) * ((row w.length w).coeff (r + 2 - k) : ℚ)) := by
  intro n m _
  exact (main_ind (true :: lowBits (Nat.log2 n) n).length (true :: lowBits (Nat.log2 n) n) rfl).2 m

end OMA.S_mo_437509

theorem OMA.solution : type_of% @OMA.S_mo_437509.main := OMA.S_mo_437509.w_main
