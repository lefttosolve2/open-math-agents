import OMAStatements.S_mo_249626
import Mathlib

open OMA.S_mo_249626

namespace OMA.P_mo_249626

lemma quad_le_linear (n : ℕ) (cs : List (ℕ × ℕ))
    (h : ∀ p ∈ cs, p.2 ≤ n) : sumQuad cs ≤ n * sumLinear cs := by
  induction cs with
  | nil => simp [sumQuad, sumLinear]
  | cons p ps ih =>
    have hp := Nat.mul_le_mul_left (p.1 * p.2) (h p (by simp))
    specialize ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [sumQuad, sumLinear, List.map_cons, List.sum_cons] at *
    rw [Nat.mul_add]
    calc
      _ = (p.1 * p.2) * p.2 + (List.map (fun p => p.1 * p.2 ^ 2) ps).sum := by ring
      _ ≤ (p.1 * p.2) * n + n * (List.map (fun p => p.1 * p.2) ps).sum :=
        Nat.add_le_add hp ih
      _ = _ := by ring

lemma count_bound (n : ℕ) (cs : List (ℕ × ℕ)) (h : validCenters cs) :
    (cs.filter (fun p => decide (n < p.2))).length * (n + 1)^2 ≤ sumQuad cs := by
  induction cs with
  | nil => simp [sumQuad]
  | cons p ps ih =>
    specialize ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (by simp)
    simp only [List.filter_cons, sumQuad, List.map_cons, List.sum_cons] at *
    by_cases hm : n < p.2
    · simp [hm, Nat.add_mul]
      have hb : (n + 1)^2 ≤ p.1 * p.2^2 := by
        have hs := Nat.mul_le_mul hm hm
        simpa [pow_two] using Nat.mul_le_mul hp hs
      omega
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

lemma quad_mem {p : ℕ × ℕ} {cs : List (ℕ × ℕ)} (h : p ∈ cs) :
    p.1 * p.2 ^ 2 ≤ sumQuad cs := by
  induction cs with
  | nil => simp at h
  | cons q qs ih =>
    simp only [List.mem_cons] at h
    simp only [sumQuad, List.map_cons, List.sum_cons] at *
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

lemma degree_lt {d n : ℕ} {cs : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hv : validCenters cs) (hq : sumQuad cs ≤ d * n^2)
    (hp : p ∈ cs) (hm : n < p.2) : p.1 < d := by
  by_contra! hd
  have hs : n^2 < p.2^2 := by nlinarith
  have hb : d * n^2 < p.1 * p.2^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hd) (Nat.mul_lt_mul_of_pos_left hs (hv p hp))
  exact (not_lt_of_ge ((quad_mem hp).trans hq)) hb

lemma maximal {d n : ℕ} {cs : List (ℕ × ℕ)} {a b : ℕ}
    (hn : 1 ≤ n) (hv : validCenters cs) (hq : sumQuad cs + a = d*n^2)
    (hl : sumLinear cs + b = d*n) (hab : a < b) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d := by
  have he : ∃ p ∈ cs, n < p.2 := by
    by_contra! hf
    have hb := quad_le_linear n cs hf
    have hl' := congrArg (n * ·) hl
    simp only [Nat.mul_add] at hl'
    have he : n * (d * n) = d * n^2 := by ring
    rw [he] at hl'
    have := Nat.mul_le_mul_right b hn
    simp only [one_mul] at this
    omega
  obtain ⟨p,hp,hm⟩ := he
  exact ⟨p,hp,hm,degree_lt hv (by omega) hp hm⟩

lemma mp2 {d n : ℕ} {cs : List (ℕ × ℕ)} (h : satisfiesP2 d n cs) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d :=
  maximal h.1 h.2.1 h.2.2.1 h.2.2.2 (by decide)

lemma mc {d n : ℕ} {cs : List (ℕ × ℕ)} (h : satisfiesConic d n cs) :
    ∃ p ∈ cs, n < p.2 ∧ p.1 < d :=
  maximal h.1 h.2.1 (by simpa using h.2.2.1) h.2.2.2 (by decide : 0 < 2)

lemma replacement (e m m' : ℕ) (cs : List (ℕ × ℕ)) (hm : (e,m) ∈ cs)
    (hv : validCenters cs) :
    validCenters (replaceFirst e m m' cs) ∧
    sumQuad (replaceFirst e m m' cs) + e*m^2 = sumQuad cs + e*m'^2 ∧
    sumLinear (replaceFirst e m m' cs) + e*m = sumLinear cs + e*m' := by
  induction cs with
  | nil => simp at hm
  | cons p ps ih =>
    have ht : validCenters ps := fun q hq => hv q (List.mem_cons_of_mem _ hq)
    have hp := hv p (by simp)
    by_cases he : p = (e,m)
    · subst p
      refine ⟨?_, ?_, ?_⟩
      · simp only [replaceFirst, ↓reduceIte]
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact ht q hq
      · simp [replaceFirst, sumQuad, add_comm, add_left_comm, add_assoc]
      · simp [replaceFirst, sumLinear, add_comm, add_left_comm, add_assoc]
    · have hm' : (e,m) ∈ ps := by simpa [he, Ne.symm he] using hm
      obtain ⟨hv',hq,hl⟩ := ih hm' ht
      refine ⟨?_, ?_, ?_⟩
      · simpa [replaceFirst, he, validCenters, List.forall_mem_cons, hp] using hv'
      · simp only [replaceFirst, he, if_false, sumQuad, List.map_cons, List.sum_cons] at *
        omega
      · simp only [replaceFirst, he, if_false, sumLinear, List.map_cons, List.sum_cons] at *
        omega

lemma transfer {d e n n' m m' : ℕ} {cs : List (ℕ × ℕ)}
    (hs : satisfiesP2 d n cs) (hm : (e,m) ∈ cs) (hn' : 1 ≤ n')
    (hq : (d : ℤ)*n'^2 - e*m'^2 = d*n^2 - e*m^2)
    (hl : (d : ℤ)*n' - e*m' = d*n - e*m) :
    satisfiesP2 d n' (replaceFirst e m m' cs) := by
  obtain ⟨hv, hqr, hlr⟩ := replacement e m m' cs hm hs.2.1
  have hq' : d*n'^2 + e*m^2 = d*n^2 + e*m'^2 := by
    exact_mod_cast (show (d : ℤ)*n'^2 + e*m^2 = d*n^2 + e*m'^2 by linarith)
  have hl' : d*n' + e*m = d*n + e*m' := by
    exact_mod_cast (show (d : ℤ)*n' + e*m = d*n + e*m' by linarith)
  obtain ⟨_,_,hq0,hl0⟩ := hs
  exact ⟨hn', hv, by omega, by omega⟩

lemma b2 (n m : ℤ) :
    bertini2 (bertini2 n m).1 (bertini2 n m).2 = (n,m) ∧
    2 * (bertini2 n m).1 ^ 2 - (bertini2 n m).2 ^ 2 = 2 * n ^ 2 - m ^ 2 ∧
    2 * (bertini2 n m).1 - (bertini2 n m).2 = 2 * n - m := by
  simp only [bertini2, Prod.mk.injEq]
  exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩

lemma g3 (n m : ℤ) :
    geiser3 (geiser3 n m).1 (geiser3 n m).2 = (n,m) ∧
    3 * (geiser3 n m).1 ^ 2 - (geiser3 n m).2 ^ 2 = 3 * n ^ 2 - m ^ 2 ∧
    3 * (geiser3 n m).1 - (geiser3 n m).2 = 3 * n - m := by
  simp only [geiser3, Prod.mk.injEq]
  exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩

lemma b3 (n m : ℤ) :
    bertini3 (bertini3 n m).1 (bertini3 n m).2 = (n,m) ∧
    3 * (bertini3 n m).1 ^ 2 - 2 * (bertini3 n m).2 ^ 2 = 3 * n ^ 2 - 2 * m ^ 2 ∧
    3 * (bertini3 n m).1 - 2 * (bertini3 n m).2 = 3 * n - 2 * m := by
  simp only [bertini3, Prod.mk.injEq]
  exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩

lemma fold_sum {α : Type} (f : α → ℤ) (xs : List α) (a : ℤ) :
    xs.foldl (fun acc i => acc + f i) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

lemma exceptional {r : ℕ} (k : Fin r) (f : Fin r → ℤ) :
    (List.finRange r).foldl (fun a i => a + f i * (if i = k then 1 else 0)) 0 = f k := by
  rw [fold_sum, zero_add, List.sum_map_eq_nsmul_single k]
  · simp
  · intro i hi _
    simp [hi]

lemma blow_last (v : ℤ × (Fin 6 → ℤ)) :
    (dpBlowUp67 v).2 (Fin.last 6) = 0 := by
  simp [dpBlowUp67]

end OMA.P_mo_249626

open OMA.P_mo_249626

theorem OMA.solution : type_of% @OMA.S_mo_249626.main := by
  refine ⟨⟨fun _ _ _ => mp2, fun _ _ _ => mc⟩, ⟨?_,?_⟩, ⟨?_,?_,b2,?_⟩,
    ⟨?_,g3,b3,?_⟩, ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro n cs h
    obtain ⟨p,hp,_,hd⟩ := mp2 h
    exact (Nat.not_lt_of_ge (h.2.1 p hp)) hd
  · intro n cs h
    obtain ⟨p,hp,_,hd⟩ := mc h
    exact (Nat.not_lt_of_ge (h.2.1 p hp)) hd
  · intro n cs h p hp hm
    have := degree_lt h.2.1 (show sumQuad cs ≤ 2*n^2 by have := h.2.2.1; omega) hp hm
    have := h.2.1 p hp
    omega
  · intro n cs h
    obtain ⟨p,hp,hm,_⟩ := mp2 h
    have hf : p ∈ cs.filter (fun p => decide (n < p.2)) := by simp [hp, hm]
    have hpos := List.length_pos_of_mem hf
    have hb := count_bound n cs h.2.1
    by_contra! hne
    have ht : 2 ≤ (cs.filter (fun p => decide (n < p.2))).length := by omega
    have hc := (Nat.mul_le_mul_right ((n+1)^2) ht).trans hb
    have hq := h.2.2.1
    nlinarith
  · intro mobile closed n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro cs hm hs
      obtain ⟨⟨e,m⟩, hp, hlt, hd⟩ := mp2 hs
      have he : e = 1 := by have := hs.2.1 (e,m) hp; simp at hd this; omega
      subst e
      obtain ⟨hb, hn⟩ := closed n cs hm hs m hp hlt
      have hnp : 1 ≤ n := hs.1
      have hsub : 2*m ≤ 3*n := by omega
      have ht := transfer hs hp (n' := 3*n-2*m) (m' := 4*n-3*m) (by omega)
        (by push_cast [Nat.cast_sub hsub, Nat.cast_sub hb]; ring)
        (by push_cast [Nat.cast_sub hsub, Nat.cast_sub hb]; ring)
      exact ih _ (by omega) _ hn ht
  · intro n cs h p hp hm
    have := degree_lt h.2.1 (show sumQuad cs ≤ 3*n^2 by have := h.2.2.1; omega) hp hm
    have := h.2.1 p hp
    omega
  · intro mobile closed n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro cs hm hs
      obtain ⟨⟨e,m⟩, hp, hlt, hd⟩ := mp2 hs
      have he : e = 1 ∨ e = 2 := by have := hs.2.1 (e,m) hp; simp at hd this; omega
      have hnp : 1 ≤ n := hs.1
      rcases he with rfl | rfl
      · obtain ⟨hb, hn⟩ := (closed n cs hm hs).1 m hp hlt
        have hsub : m ≤ 2*n := by omega
        have ht := transfer hs hp (n' := 2*n-m) (m' := 3*n-2*m) (by omega)
          (by push_cast [Nat.cast_sub hsub, Nat.cast_sub hb]; ring)
          (by push_cast [Nat.cast_sub hsub, Nat.cast_sub hb]; ring)
        exact ih _ (by omega) _ hn ht
      · obtain ⟨hb, hn⟩ := (closed n cs hm hs).2 m hp hlt
        have hsub : 4*m ≤ 5*n := by omega
        have ht := transfer hs hp (n' := 5*n-4*m) (m' := 6*n-5*m) (by omega)
          (by push_cast [Nat.cast_sub hsub, Nat.cast_sub hb]; ring)
          (by push_cast [Nat.cast_sub hsub, Nat.cast_sub hb]; ring)
        exact ih _ (by omega) _ hn ht
  · norm_num [satisfiesP2, validCenters, sumQuad, sumLinear]
  · norm_num [satisfiesP2, validCenters, sumQuad, sumLinear]
  · decide
  · decide
  · decide
  · intro r k
    constructor
    · unfold dpPair dpExceptional
      rw [exceptional]
      simp
    · unfold dpPair dpCanonical dpExceptional
      rw [exceptional]
      simp
  · intro v w
    constructor
    · simp only [dpPair, dpBlowUp67, List.finRange_succ_last (n := 6), List.foldl_append,
        List.foldl_map, List.foldl_cons, List.foldl_nil, Fin.val_castSucc, Fin.val_last,
        lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
      have hi (i : Fin 6) : i.val < 6 := i.isLt
      simp [hi]
    · change dpPair (dpBlowUp67 v) (dpExceptional (Fin.last 6)) = 0
      unfold dpPair dpExceptional
      rw [exceptional]
      change (dpBlowUp67 v).1 * 0 - (dpBlowUp67 v).2 (Fin.last 6) = 0
      rw [blow_last, mul_zero, sub_zero]
  · refine Prod.ext rfl (funext fun i => ?_)
    change (dpBlowUp67 (dpCanonical 6)).2 i = 1 - (if i = Fin.last 6 then 1 else 0)
    have hi : i.val < 6 ↔ i ≠ Fin.last 6 := by
      rw [Ne, Fin.ext_iff, Fin.val_last]
      have := i.isLt
      omega
    by_cases h : i.val < 6
    · simp only [dpBlowUp67, dpCanonical, Prod.snd, dif_pos h, if_neg (hi.mp h), sub_zero]
    · have he : i = Fin.last 6 := by simpa using mt hi.mpr h
      simp [dpBlowUp67, dpCanonical, h, he]
