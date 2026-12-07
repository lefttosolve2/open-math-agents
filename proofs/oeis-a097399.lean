import OMAStatements.S_oeis_a097399

namespace A097399P
open OMA.S_oeis_a097399 PowerSeries

def det (n : ℤ) (l : List ℤ) : ℤ :=
  let g k := n + l.getD k 0
  g 0 * (g 4 * g 8 - g 5 * g 7) - g 1 * (g 3 * g 8 - g 5 * g 6) + g 2 * (g 3 * g 7 - g 4 * g 6)

def fSlope (l : List ℤ) : ℤ :=
  let g k := l.getD k 0
  (g 4 - g 1 - (g 3 - g 0)) * (g 8 - g 2 - (g 6 - g 0)) - (g 5 - g 2 - (g 3 - g 0)) * (g 7 - g 1 - (g 6 - g 0))

def bnd (l : List ℤ) : Bool :=
  let b := det 0 l; let s := fSlope l
  decide (b ≤ 86 ∧ s + b ≤ 104 ∧ 2 * s + b ≤ 172 ∧ 12 * s + b ≤ 972 ∧ s ≤ 81)

def chk : ℕ → List ℤ → List ℤ → Bool
  | 0, acc, _ => bnd acc
  | k + 1, acc, rest => rest.all fun x => chk k (acc ++ [x]) (rest.erase x)

def ans (n : ℕ) : ℤ := if n = 0 then 86 else if n = 1 then 104 else if n ≤ 12 then 80 * n + 12 else 81 * n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sc0 : chk 7 [-4, -3] [-2, -1, 0, 1, 2, 3, 4] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sc1 : chk 7 [-4, -2] [-3, -1, 0, 1, 2, 3, 4] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sc2 : chk 7 [-4, -1] [-3, -2, 0, 1, 2, 3, 4] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sc3 : chk 7 [-4, 0] [-3, -2, -1, 1, 2, 3, 4] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sc4 : chk 7 [-4, 1] [-3, -2, -1, 0, 2, 3, 4] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sc5 : chk 7 [-4, 2] [-3, -2, -1, 0, 1, 3, 4] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sc6 : chk 7 [-4, 3] [-3, -2, -1, 0, 1, 2, 4] = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sc7 : chk 7 [-4, 4] [-3, -2, -1, 0, 1, 2, 3] = true := by decide +kernel

lemma chk_sound : ∀ k acc rest suf, suf.Perm rest → suf.length = k → chk k acc rest = true → bnd (acc ++ suf) = true
  | 0, acc, _, suf, _, hl, hc => by obtain rfl : suf = [] := List.length_eq_zero_iff.1 hl; simpa [chk] using hc
  | k + 1, acc, rest, [], _, hl, _ => by simp at hl
  | k + 1, acc, rest, x :: xs, hp, hl, hc => by
    have hr := chk_sound k (acc ++ [x]) (rest.erase x) xs (by simpa only [List.erase_cons_head] using hp.erase x) (by simpa using hl)
      (List.all_eq_true.1 hc x (hp.mem_iff.1 (by simp)))
    simpa only [List.append_assoc, List.singleton_append] using hr

lemma norm_bnd l (hp : l.Perm offsets) : bnd l = true := by
  have h8 : chk 8 [-4] [-3, -2, -1, 0, 1, 2, 3, 4] = true := by
    change (chk 7 [-4, -3] [-2, -1, 0, 1, 2, 3, 4] && (chk 7 [-4, -2] [-3, -1, 0, 1, 2, 3, 4] &&
      (chk 7 [-4, -1] [-3, -2, 0, 1, 2, 3, 4] && (chk 7 [-4, 0] [-3, -2, -1, 1, 2, 3, 4] &&
      (chk 7 [-4, 1] [-3, -2, -1, 0, 2, 3, 4] && (chk 7 [-4, 2] [-3, -2, -1, 0, 1, 3, 4] &&
      (chk 7 [-4, 3] [-3, -2, -1, 0, 1, 2, 4] && (chk 7 [-4, 4] [-3, -2, -1, 0, 1, 2, 3] && true)))))))) = true
    rw [sc0, sc1, sc2, sc3, sc4, sc5, sc6, sc7]; rfl
  have hnb t (ht : t.Perm [-3, -2, -1, 0, 1, 2, 3, 4]) : bnd (-4 :: t) = true :=
    chk_sound 8 [-4] [-3, -2, -1, 0, 1, 2, 3, 4] t ht (by simpa using ht.length_eq) h8
  have hrot (p : List ℕ) (hp9 : p.Perm [0, 1, 2, 3, 4, 5, 6, 7, 8]) (l' : List ℤ) (hl' : l'.length = 9)
      (hd0 : det 0 l' = det 0 (p.map (l'.getD · 0))) (hfs : fSlope l' = fSlope (p.map (l'.getD · 0)))
      (h0 : p.map (l'.getD · 0) = -4 :: (p.map (l'.getD · 0)).tail) (hpl : l'.Perm offsets) : bnd l' = true := by
    have hmp : (p.map (l'.getD · 0)).Perm l' := by
      have : ([0, 1, 2, 3, 4, 5, 6, 7, 8].map (l'.getD · 0)) = l' := by
        match l', hl' with | [a, b, c, d, e, f, g, h, i], _ => rfl
      exact this ▸ hp9.map (l'.getD · 0)
    have htl : (p.map (l'.getD · 0)).tail.Perm [-3, -2, -1, 0, 1, 2, 3, 4] := by
      have h1 := (hmp.trans hpl).erase (-4); rw [h0] at h1; simpa only [offsets, List.erase_cons_head] using h1
    have hbe : bnd l' = bnd (p.map (l'.getD · 0)) := by simp only [bnd, hd0, hfs]
    rw [hbe, h0]; exact hnb _ htl
  have hl9 : l.length = 9 := by simpa [offsets] using hp.length_eq
  match l, hl9, hp with
  | [a, b, c, d, e, f, g, h, i], _, hp =>
    have hm : (-4 : ℤ) ∈ [a, b, c, d, e, f, g, h, i] := hp.mem_iff.2 (by simp [offsets])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnb _ (by simpa only [offsets, List.erase_cons_head] using hp.erase (-4))
    · exact hrot [1, 2, 0, 4, 5, 3, 7, 8, 6] (by decide) _ rfl (by simp [det]; ring) (by simp [fSlope]; ring) rfl hp
    · exact hrot [2, 0, 1, 5, 3, 4, 8, 6, 7] (by decide) _ rfl (by simp [det]; ring) (by simp [fSlope]; ring) rfl hp
    · exact hrot [3, 4, 5, 6, 7, 8, 0, 1, 2] (by decide) _ rfl (by simp [det]; ring) (by simp [fSlope]; ring) rfl hp
    · exact hrot [4, 5, 3, 7, 8, 6, 1, 2, 0] (by decide) _ rfl (by simp [det]; ring) (by simp [fSlope]; ring) rfl hp
    · exact hrot [5, 3, 4, 8, 6, 7, 2, 0, 1] (by decide) _ rfl (by simp [det]; ring) (by simp [fSlope]; ring) rfl hp
    · exact hrot [6, 7, 8, 0, 1, 2, 3, 4, 5] (by decide) _ rfl (by simp [det]; ring) (by simp [fSlope]; ring) rfl hp
    · exact hrot [7, 8, 6, 1, 2, 0, 4, 5, 3] (by decide) _ rfl (by simp [det]; ring) (by simp [fSlope]; ring) rfl hp
    · exact hrot [8, 6, 7, 2, 0, 1, 5, 3, 4] (by decide) _ rfl (by simp [det]; ring) (by simp [fSlope]; ring) rfl hp

lemma a_eq_ans n : a n = ans n := by
  have dmat (k : ℕ) l : det k l = (matrix k l).det := by simp [det, matrix, Matrix.det_fin_three]; ring
  have haff (k : ℤ) l : det k l = k * fSlope l + det 0 l := by simp only [fSlope, det]; ring
  refine le_antisymm (Finset.sup'_le _ _ fun l hl => ?_) ?_
  · rw [← dmat n]
    have hb := norm_bnd l (List.mem_permutations.1 (List.mem_toFinset.1 hl))
    simp only [bnd, decide_eq_true_eq] at hb; rw [haff]; unfold ans
    split_ifs with h0 h1 h12
    · subst n; norm_num; exact hb.1
    · subst n; norm_num; exact hb.2.1
    · nlinarith [mul_nonneg (sub_nonneg.2 (show (2 : ℤ) ≤ n by omega)) (sub_nonneg.2 hb.2.2.2.1),
        mul_nonneg (sub_nonneg.2 (show (n : ℤ) ≤ 12 by omega)) (sub_nonneg.2 hb.2.2.1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 (show (12 : ℤ) ≤ n by omega)) (sub_nonneg.2 hb.2.2.2.2), hb.2.2.2.1]
  · have ⟨l, hl, hd⟩ : ∃ l, l.Perm offsets ∧ det n l = ans n := by
      unfold ans; split_ifs with h0 h1 h12
      · subst n; exact ⟨[-4, -3, 0, 1, -1, 4, -2, 3, 2], by decide, by simp [det]⟩
      · subst n; exact ⟨[-4, -3, 1, 2, -1, 3, -2, 4, 0], by decide, by simp [det]⟩
      · exact ⟨[-4, -1, 3, 2, -3, 1, 0, 4, -2], by decide, by simp [det]; ring⟩
      · exact ⟨[-4, -1, 2, 3, -3, 0, 1, 4, -2], by decide, by simp [det]; ring⟩
    have hh := Finset.le_sup' (f := fun l => (matrix n l).det) (List.mem_toFinset.2 (List.mem_permutations.2 hl))
    change (matrix n l).det ≤ a n at hh; rwa [← dmat n, hd] at hh

set_option maxHeartbeats 2000000 in
lemma gf : mk a * (1 - X) ^ 2 = X ^ 13 + 12 * X ^ 3 + 50 * X ^ 2 - 68 * X + (86 : PowerSeries ℤ) := by
  rw [show a = ans from funext a_eq_ans,
    show ∀ f : PowerSeries ℤ, f * (1 - X) ^ 2 = f - (f * X + f * X) + (f * X) * X by intro; ring,
    show (12 : PowerSeries ℤ) = C 12 by simp, show (50 : PowerSeries ℤ) = C 50 by simp,
    show (68 : PowerSeries ℤ) = C 68 by simp, show (86 : PowerSeries ℤ) = C 86 by simp]
  ext n; rcases n with _ | _ | n
  · simp only [map_add, map_sub, coeff_mk, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero_mul_X]; norm_num [ans]
  · simp only [map_add, map_sub, coeff_mk, coeff_C_mul, coeff_X_pow, coeff_C, coeff_succ_mul_X, coeff_zero_mul_X]; norm_num [ans]
  · simp only [map_add, map_sub, coeff_succ_mul_X, coeff_mk, coeff_C_mul, coeff_X_pow, coeff_C]
    unfold ans; split_ifs <;> norm_num only [Nat.cast_add, Nat.cast_one] <;> first | contradiction | omega

end A097399P

theorem OMA.solution : type_of% @OMA.S_oeis_a097399.main := A097399P.gf
