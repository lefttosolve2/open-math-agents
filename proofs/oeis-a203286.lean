import OMAStatements.S_oeis_a203286

open scoped BigOperators
open PowerSeries OMA.S_oeis_a203286

namespace A203286P

def HistPred (n : ℕ) (c : Fin 7 → ℕ) : Prop :=
  (∑ i, c i) = 2 * n ∧ c 4 + c 5 + c 6 = c 0 + c 1 + c 2 ∧ 3 * c 0 + 2 * c 1 + c 2 = c 4 + 2 * c 5 + 3 * c 6

abbrev Histogram (n : ℕ) := {c : Fin 7 → ℕ // HistPred n c}
abbrev Comp (N : ℕ) := {c : Fin 4 → ℕ // ∑ i, c i = N}
abbrev Params (n : ℕ) := Σ r : Fin (n / 2 + 1), Fin (if (r : ℕ) = 0 then 1 else 2) × Comp (n - 2 * r)
abbrev Good (n : ℕ) := {f : Fin (2 * n) → ℤ // Monotone f ∧ (∀ i, -3 ≤ f i ∧ f i ≤ 3) ∧ ∑ i, f i = 0 ∧
  (Finset.univ.filter fun i => 0 < f i).card = (Finset.univ.filter fun i => f i < 0).card}

def countC (n : ℕ) : ℕ := ∑ r ∈ Finset.range (n / 2 + 1), (if r = 0 then 1 else 2) * (n - 2 * r + 3).choose 3

lemma count_step (n : ℕ) : countC (n + 2) = countC n + (n + 5).choose 3 + (n + 3).choose 3 := by
  have h1 : countC n + (n + 3).choose 3 = 2 * ∑ r ∈ Finset.range (n / 2 + 1), (n - 2 * r + 3).choose 3 := by
    unfold countC; rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, if_false, if_true, mul_zero, Nat.sub_zero, one_mul]; rw [← Finset.mul_sum]; ring
  have h2 : countC (n + 2) = 2 * (∑ r ∈ Finset.range (n / 2 + 1), (n - 2 * r + 3).choose 3) + (n + 5).choose 3 := by
    unfold countC; rw [show (n + 2) / 2 + 1 = n / 2 + 1 + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, if_false, if_true, mul_zero, Nat.sub_zero, one_mul]; rw [Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun r _ => by congr 2; omega
  omega

lemma choose3 (n : ℕ) : 6 * (n + 3).choose 3 = (n + 1) * (n + 2) * (n + 3) := by
  have h2 := Nat.add_one_mul_choose_eq (n + 1) 1; have h3 := Nat.add_one_mul_choose_eq (n + 2) 2
  simp only [Nat.choose_one_right] at h2; have := congrArg (· * (n + 3)) h2; nlinarith

lemma closed_even (n : ℕ) (hn : Even n) : (countC n : ℚ) = (48 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48 := by
  obtain ⟨r, rfl⟩ := hn; rw [← two_mul]
  have hc : 3 * countC (2 * r) = (r + 1) ^ 2 * (2 * r ^ 2 + 4 * r + 3) := by
    induction r with | zero => norm_num [countC] | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, count_step]; have := choose3 (2 * r); have := choose3 (2 * r + 2); nlinarith
  have hq : 3 * (countC (2 * r) : ℚ) = (r + 1) ^ 2 * (2 * r ^ 2 + 4 * r + 3) := by exact_mod_cast hc
  push_cast; nlinarith

lemma closed_odd (n : ℕ) (hn : Odd n) : (countC n : ℚ) = (42 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48 := by
  obtain ⟨r, rfl⟩ := hn
  have hc : 3 * countC (2 * r + 1) = 2 * (r + 1) * (r + 2) * (r ^ 2 + 3 * r + 3) := by
    induction r with | zero => norm_num [countC] | succ r ih =>
      rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by omega, count_step]; have := choose3 (2 * r + 1); have := choose3 (2 * r + 1 + 2); nlinarith
  have hq : 3 * (countC (2 * r + 1) : ℚ) = 2 * (r + 1) * (r + 2) * (r ^ 2 + 3 * r + 3) := by exact_mod_cast hc
  push_cast; nlinarith

def hist {N : ℕ} (f : Fin N → Fin 7) (j : Fin 7) : ℕ := (List.ofFn f).count j

lemma hist_sum {N : ℕ} (f : Fin N → Fin 7) (j : Fin 7) : hist f j = ∑ i, if f i = j then 1 else 0 := by
  induction N with | zero => simp [hist] | succ N ih =>
    simp only [hist, List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, beq_iff_eq]
    rw [← ih (fun i => f i.succ)]; simp [hist, Nat.add_comm]

lemma sum_hist {N : ℕ} (f : Fin N → Fin 7) (v : Fin 7 → ℤ) : ∑ i, v (f i) = ∑ j, (hist f j : ℤ) * v j := by
  simp_rw [hist_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]; rw [Finset.sum_comm]; simp

def encode (j : Fin 7) : ℤ := (j.val : ℤ) - 3

lemma histPred_iff {n : ℕ} (g : Fin (2 * n) → Fin 7) :
    HistPred n (hist g) ↔ (∑ i, encode (g i) = 0 ∧
      (Finset.univ.filter fun i => 0 < encode (g i)).card = (Finset.univ.filter fun i => encode (g i) < 0).card) := by
  have htot : ∑ j, hist g j = 2 * n := by simp_rw [hist_sum]; rw [Finset.sum_comm]; simp
  have hs := sum_hist g encode
  norm_num [encode, Fin.sum_univ_succ, Fin.succ, Fin.reduceFinMk] at hs
  have hs' : (∑ i, encode (g i)) = (hist g 0 : ℤ) * (-3) + ((hist g 1 : ℤ) * (-2) +
      (-(hist g 2 : ℤ) + ((hist g 4 : ℤ) + ((hist g 5 : ℤ) * 2 + (hist g 6 : ℤ) * 3)))) := by
    convert hs using 1 <;> simp [encode, Finset.sum_sub_distrib]
  have hpos : (Finset.univ.filter fun i => 0 < encode (g i)).card = hist g 4 + hist g 5 + hist g 6 := by
    have h : ∑ i, (if 0 < encode (g i) then 1 else 0) = ∑ j, hist g j * (if 0 < encode j then 1 else 0) := by
      exact_mod_cast sum_hist g (fun j => if 0 < encode j then (1 : ℤ) else 0)
    norm_num [encode, Fin.sum_univ_succ, Fin.succ] at h; simpa [encode, sub_pos, Nat.add_assoc] using h
  have hneg : (Finset.univ.filter fun i => encode (g i) < 0).card = hist g 0 + hist g 1 + hist g 2 := by
    have h : ∑ i, (if encode (g i) < 0 then 1 else 0) = ∑ j, hist g j * (if encode j < 0 then 1 else 0) := by
      exact_mod_cast sum_hist g (fun j => if encode j < 0 then (1 : ℤ) else 0)
    norm_num [encode, Fin.sum_univ_succ, Fin.succ] at h; simpa [encode, sub_neg, Nat.add_assoc] using h
  rw [hpos, hneg]; unfold HistPred; rw [htot]; exact ⟨fun ⟨_, hb, hw⟩ => ⟨by omega, hb⟩, fun ⟨hw, hb⟩ => ⟨rfl, hb, by omega⟩⟩

lemma array_card (n : ℕ) : a n = Nat.card (Histogram n) := by
  let toNat (f : Good n) : Fin (2 * n) → Fin 7 := fun i => ⟨(f.1 i + 3).toNat, by have := f.2.2.1 i; omega⟩
  have henc (f : Good n) i : encode (toNat f i) = f.1 i := by have := f.2.2.1 i; simp only [encode, toNat]; omega
  let arrH (f : Good n) : Histogram n := ⟨hist (toNat f), (histPred_iff _).2 (by simpa only [henc] using f.2.2.2)⟩
  refine Nat.card_congr (Equiv.ofBijective arrH ⟨fun f g h => Subtype.ext <| funext fun i => ?_, fun c => ?_⟩)
  · have hm (u : Good n) : Monotone (toNat u) := fun i j hij => by have := u.2.1 hij; change (u.1 i + 3).toNat ≤ (u.1 j + 3).toNat; omega
    have he : toNat f = toNat g := List.ofFn_injective <| List.Perm.eq_of_pairwise' (r := (· ≤ ·))
      (List.pairwise_ofFn.2 fun _ _ hij => hm f hij.le) (List.pairwise_ofFn.2 fun _ _ hij => hm g hij.le)
      (List.perm_iff_count.2 fun j => congrFun (congrArg Subtype.val h) j)
    simpa only [henc] using congrArg encode (congrFun he i)
  · let s : Sym (Fin 7) (2 * n) := (Sym.equivNatSumOfFintype (Fin 7) (2 * n)).symm ⟨c.1, c.2.1⟩
    let l := (s : Multiset (Fin 7)).sort (· ≤ ·); have hl : l.length = 2 * n := by simp [l]
    let g : Fin (2 * n) → Fin 7 := fun i => l.get (Fin.cast hl.symm i)
    have hgl : List.ofFn g = l := List.ext_getElem (by simpa using hl.symm) fun _ _ _ => by simp [g]
    have hgc : hist g = c.1 := funext fun j => by
      change (List.ofFn g).count j = c.1 j; rw [hgl]
      have he := congrArg (fun z : {p : Fin 7 → ℕ // ∑ i, p i = 2 * n} => z.1 j) ((Sym.equivNatSumOfFintype (Fin 7) (2 * n)).apply_symm_apply ⟨c.1, c.2.1⟩)
      simpa only [l, ← Multiset.coe_count, Multiset.sort_eq, Sym.coe_equivNatSumOfFintype_apply_apply] using he
    have hg : Monotone g := fun _ _ hij => (Multiset.pairwise_sort (s : Multiset (Fin 7)) (· ≤ ·)).sortedLE.monotone_get (by simpa using hij)
    let f : Good n := ⟨fun i => encode (g i), fun _ _ hij => by have := hg hij; dsimp [encode]; omega,
      fun i => by have := (g i).isLt; dsimp [encode]; omega, (histPred_iff g).1 (hgc ▸ c.2)⟩
    refine ⟨f, Subtype.ext ?_⟩
    have hgf : toNat f = g := funext fun i => Fin.ext (by dsimp [toNat, f, encode]; omega)
    change hist (toNat f) = c.1; rw [hgf, hgc]

noncomputable instance (N : ℕ) : Finite (Comp N) := Finite.of_equiv (Sym (Fin 4) N) (Sym.equivNatSumOfFintype (Fin 4) N)

lemma hist_card (n : ℕ) : Nat.card (Histogram n) = countC n := by
  let pC (r s : ℕ) (c : Fin 4 → ℕ) : Fin 7 → ℕ :=
    if s = 0 then ![c 2 + r, c 1, c 0 + r, 2 * c 3, c 0, c 1 + 2 * r, c 2]
    else ![c 2, c 1 + 2 * r, c 0, 2 * c 3, c 0 + r, c 1, c 2 + r]
  let toH (p : Params n) : Histogram n := ⟨pC p.1 p.2.1 p.2.2, by
    rcases p with ⟨⟨r, hr⟩, ⟨⟨s, hs⟩, ⟨c, hc⟩⟩⟩; simp only [Fin.sum_univ_four] at hc
    unfold HistPred pC; split
    · refine ⟨by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; change (c 2 + r) + (c 1 + ((c 0 + r) + (2 * c 3 + (c 0 + ((c 1 + 2 * r) + c 2))))) = 2 * n; omega,
        by change c 0 + (c 1 + 2 * r) + c 2 = (c 2 + r) + c 1 + (c 0 + r) ∧ 3 * (c 2 + r) + 2 * c 1 + (c 0 + r) = c 0 + 2 * (c 1 + 2 * r) + 3 * c 2; omega⟩
    · refine ⟨by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; change c 2 + ((c 1 + 2 * r) + (c 0 + (2 * c 3 + ((c 0 + r) + (c 1 + (c 2 + r)))))) = 2 * n; omega,
        by change (c 0 + r) + c 1 + (c 2 + r) = c 2 + (c 1 + 2 * r) + c 0 ∧ 3 * c 2 + 2 * (c 1 + 2 * r) + c 0 = (c 0 + r) + 2 * c 1 + 3 * (c 2 + r); omega⟩⟩
  have hbij : Function.Bijective toH := ⟨by
    rintro ⟨⟨r, hr⟩, ⟨⟨s, hs⟩, ⟨c, hc⟩⟩⟩ ⟨⟨r', hr'⟩, ⟨⟨s', hs'⟩, ⟨c', hc'⟩⟩⟩ he
    have h : pC r s c = pC r' s' c' := congrArg Subtype.val he
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
    have h4 := congrFun h 4; have h5 := congrFun h 5; have h6 := congrFun h 6
    have : s ≤ 1 := by split_ifs at hs <;> omega
    have : s' ≤ 1 := by split_ifs at hs' <;> omega
    have : r = 0 → s = 0 := fun hz => by simp [hz] at hs; omega
    have : r' = 0 → s' = 0 := fun hz => by simp [hz] at hs'; omega
    have heqs : r = r' ∧ s = s' ∧ c = c' := by
      by_cases hz : s = 0 <;> by_cases hz' : s' = 0 <;> simp [pC, hz, hz'] at h0 h1 h2 h3 h4 h5 h6
      all_goals exact ⟨by omega, by omega, funext fun i => by fin_cases i <;> dsimp <;> omega⟩
    rcases heqs with ⟨rfl, rfl, rfl⟩; rfl, by
    rintro ⟨c, hsum, hbal, hweight⟩
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
    change c 0 + (c 1 + (c 2 + (c 3 + (c 4 + (c 5 + c 6))))) = 2 * n at hsum
    by_cases hge : c 6 ≤ c 0
    · let r := c 0 - c 6
      refine ⟨⟨⟨r, by dsimp [r]; omega⟩, ⟨⟨0, by split_ifs <;> decide⟩, ⟨![c 4, c 1, c 6, c 3 / 2], by simpa [Fin.sum_univ_four] using (by dsimp [r]; omega : c 4 + c 1 + c 6 + c 3 / 2 = n - 2 * r)⟩⟩⟩,
        Subtype.ext <| funext fun i => by fin_cases i <;> simp [toH, pC, r] <;> omega⟩
    · let r := c 6 - c 0
      refine ⟨⟨⟨r, by dsimp [r]; omega⟩, ⟨⟨1, by simp [show r ≠ 0 by dsimp [r]; omega]⟩, ⟨![c 2, c 5, c 0, c 3 / 2], by simpa [Fin.sum_univ_four] using (by dsimp [r]; omega : c 2 + c 5 + c 0 + c 3 / 2 = n - 2 * r)⟩⟩⟩,
        Subtype.ext <| funext fun i => by fin_cases i <;> simp [toH, pC, r] <;> omega⟩⟩
  have hcomp (N : ℕ) : Nat.card (Comp N) = (N + 3).choose 3 := by
    rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin 4) N), Sym.natCard_sym_eq_choose, Nat.card_fin,
      show 4 + N - 1 = N + 3 by omega, ← Nat.choose_symm (by omega : N ≤ N + 3)]; congr 1; omega
  rw [← Nat.card_congr (Equiv.ofBijective toH hbij), Nat.card_sigma]
  simp only [Nat.card_prod, Nat.card_fin, hcomp]
  exact Fin.sum_univ_eq_sum_range (fun r : ℕ => (if r = 0 then 1 else 2) * (n - 2 * r + 3).choose 3) _

end A203286P

open A203286P in
theorem OMA.solution : type_of% @OMA.S_oeis_a203286.main := by
  have hcount n : a n = countC n := (array_card n).trans (hist_card n)
  have he n (_ : 1 ≤ n) (hn : Even n) : (a n : ℚ) = (48 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48 := hcount n ▸ closed_even n hn
  have ho n (_ : 1 ≤ n) (hn : Odd n) : (a n : ℚ) = (42 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4) / 48 := hcount n ▸ closed_odd n hn
  have hs n (hn : 1 ≤ n) : 48 * (a n : ℚ) = 48 + 80 * n + 52 * n ^ 2 + 16 * n ^ 3 + 2 * n ^ 4 - if n % 2 = 0 then 0 else 6 := by
    by_cases hm : n % 2 = 0
    · rw [if_pos hm, he n hn (Nat.even_iff.2 hm)]; ring
    · rw [if_neg hm, ho n hn (Nat.odd_iff.2 (by omega))]; ring
  have hrec n (hn : 7 ≤ n) : (a n : ℤ) = 4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6) := by
    have h0 := hs n (by omega); have h1 := hs (n - 1) (by omega); have h2 := hs (n - 2) (by omega)
    have h4 := hs (n - 4) (by omega); have h5 := hs (n - 5) (by omega); have h6 := hs (n - 6) (by omega)
    rw [show (n - 2) % 2 = n % 2 by omega] at h2; rw [show (n - 4) % 2 = n % 2 by omega] at h4
    rw [show (n - 6) % 2 = n % 2 by omega] at h6; rw [show (n - 5) % 2 = (n - 1) % 2 by omega] at h5
    simp only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
      Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_sub (by omega : 6 ≤ n), Nat.cast_ofNat, Nat.cast_one] at h1 h2 h4 h5 h6
    exact_mod_cast (by nlinarith : (a n : ℚ) = 4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6))
  refine ⟨hrec, ?_, he, ho⟩
  have hX (F : PowerSeries ℤ) n : coeff n (X * F) = if 1 ≤ n then coeff (n - 1) F else 0 := by simpa using coeff_X_pow_mul' F 1 n
  have h1 : a 1 = 4 := by have := hs 1 (by decide); norm_num at this; exact_mod_cast (by linarith : (a 1 : ℚ) = 4)
  have h2 : a 2 = 12 := by have := hs 2 (by decide); norm_num at this; exact_mod_cast (by linarith : (a 2 : ℚ) = 12)
  have h3 : a 3 = 28 := by have := hs 3 (by decide); norm_num at this; exact_mod_cast (by linarith : (a 3 : ℚ) = 28)
  have h4 : a 4 = 57 := by have := hs 4 (by decide); norm_num at this; exact_mod_cast (by linarith : (a 4 : ℚ) = 57)
  have h5 : a 5 = 104 := by have := hs 5 (by decide); norm_num at this; exact_mod_cast (by linarith : (a 5 : ℚ) = 104)
  have h6 : a 6 = 176 := by have := hs 6 (by decide); norm_num at this; exact_mod_cast (by linarith : (a 6 : ℚ) = 176)
  rw [show (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * ((1 - X) ^ 5 * (1 + X)) =
      (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) - C 4 * (X * PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
      + C 5 * (X ^ 2 * PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
      - C 5 * (X ^ 4 * PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
      + C 4 * (X ^ 5 * PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
      - X ^ 6 * PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ) by simp only [map_ofNat]; ring,
    show (X * (4 - 4 * X + 5 * X ^ 3 - 4 * X ^ 4 + X ^ 5) : PowerSeries ℤ) =
      C 4 * X - C 4 * X ^ 2 + C 5 * X ^ 4 - C 4 * X ^ 5 + X ^ 6 by simp only [map_ofNat]; ring]
  ext n; simp only [map_add, map_sub, coeff_C_mul, hX, coeff_X_pow_mul', coeff_mk, coeff_X, coeff_X_pow]
  by_cases hn : n < 7
  · interval_cases n <;> norm_num [h1, h2, h3, h4, h5, h6]
  · simp (disch := omega) only [if_pos, if_neg]; linarith [hrec n (by omega)]
