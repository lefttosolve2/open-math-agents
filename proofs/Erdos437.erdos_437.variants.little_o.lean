import FormalConjectures.ErdosProblems.«437»
import Mathlib.NumberTheory.SmoothNumbers

/-! Upper density bound for square partial products via smooth numbers and large prime gaps. -/

open Erdos437 Finset Filter

private lemma even_sq_val {n : ℕ} (hs : IsSquare n) (p : ℕ) : Even (n.factorization p) := by
  obtain ⟨s, rfl⟩ := hs
  rw [← sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨s.factorization p, by omega⟩

private lemma count_bound (x y : ℕ) (hy : 2 ≤ y) :
    (L x : ℝ) ≤ (x.smoothNumbersUpTo y).card + 3 * x / y := by
  classical
  let E := (Icc y x).biUnion fun p => (range (x + 1)).filter fun n => n ≠ 0 ∧ p ^ 2 ∣ n
  have hL : L x ≤ (x.smoothNumbersUpTo y ∪ E).card + x / y := by
    refine csSup_le ⟨0, [], by simp, by simp, by simp [squarePartialProducts]⟩ ?_
    rintro _ ⟨a, ha, hax, rfl⟩
    have hpos : ∀ n ∈ a, 0 < n := fun n hn => (mem_Icc.1 (hax n hn)).1
    have hlt {i j} (hij : i < j) (hj : j < a.length) : a[i]! < a[j]! := by
      simpa [getElem!_pos, hj, hij.trans hj] using List.pairwise_iff_getElem.1 ha i j (hij.trans hj) hj hij
    have hv {i} (hi : i < a.length) : 0 < a[i]! ∧ a[i]! ≤ x := by
      have h := mem_Icc.1 (hax _ (List.getElem_mem hi))
      simp only [getElem!_pos a i hi]; exact ⟨by omega, h.2⟩
    have hstep {j} (hj : j < a.length) (p : ℕ) :
        (a.take (j + 1)).prod.factorization p = (a.take j).prod.factorization p + (a[j]!).factorization p := by
      have hne : ∀ k, (a.take k).prod ≠ 0 := fun k => List.prod_ne_zero fun h => (hpos 0 (List.mem_of_mem_take h)).false
      rw [List.take_succ_eq_append_getElem hj, List.prod_append, List.prod_singleton,
        Nat.factorization_mul (hne _) (hpos _ (List.getElem_mem _)).ne', Finsupp.add_apply]
      simp [hj]
    have hstab (p i j : ℕ) (hij : i ≤ j) (hj : j ≤ a.length) (h : ∀ k, i ≤ k → k < j → ¬p ∣ a[k]!) :
        (a.take j).prod.factorization p = (a.take i).prod.factorization p := by
      induction j with
      | zero => simp [show i = 0 by omega]
      | succ j ih =>
        by_cases heq : i = j + 1
        · simp [heq]
        · rw [hstep (by omega) p, Nat.factorization_eq_zero_of_not_dvd (h j (by omega) (by omega)), add_zero]
          exact ih (by omega) (by omega) fun k hk hkj => h k hk (by omega)
    have hlp {n : ℕ} (hn : 0 < n) (hx : n ≤ x) (h : n ∉ x.smoothNumbersUpTo y ∪ E) :
        ∃ p, p.Prime ∧ y ≤ p ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n := by
      have hns : n ∉ Nat.smoothNumbers y := fun hg => h (mem_union_left _ (Nat.mem_smoothNumbersUpTo.2 ⟨hx, hg⟩))
      rw [Nat.mem_smoothNumbers'] at hns; push Not at hns
      obtain ⟨p, hp, hd, hyp⟩ := hns
      exact ⟨p, hp, hyp, hd, fun hsq => h (mem_union_right _ (mem_biUnion.2
        ⟨p, mem_Icc.2 ⟨hyp, (Nat.le_of_dvd hn hd).trans hx⟩, mem_filter.2 ⟨mem_range.2 (by omega), hn.ne', hsq⟩⟩))⟩
    let S := (range a.length).filter fun i => IsSquare (a.take (i + 1)).prod
    let G := x.smoothNumbersUpTo y ∪ E
    let small := S.filter fun i => a[i]! ∈ G
    let sparse := S.filter fun i => a[i]! ∉ G
    have hgood : small.card ≤ G.card :=
      card_le_card_of_injOn (fun i => a[i]!) (fun _ hi => (mem_filter.1 hi).2) fun i hi j hj heq => by
        have hi' := (mem_range.1 (mem_filter.1 (mem_filter.1 hi).1).1)
        have hj' := (mem_range.1 (mem_filter.1 (mem_filter.1 hj).1).1)
        rcases lt_trichotomy i j with h | h | h
        · exact ((hlt h hj').ne heq).elim
        · exact h
        · exact ((hlt h hi').ne heq.symm).elim
    have hsep {i j} (hi : i ∈ sparse) (hj : j ∈ sparse) (hij : i < j) : a[i]! / y < a[j]! / y := by
      obtain ⟨hjS, hnj⟩ := mem_filter.1 hj
      obtain ⟨hjlen, hsj⟩ := mem_filter.1 hjS; rw [mem_range] at hjlen
      have hsi := (mem_filter.1 (mem_filter.1 hi).1).2
      obtain ⟨p, hp, hyp, hd, hns⟩ := hlp (hv hjlen).1 (hv hjlen).2 hnj
      have hgap : a[i]! + p ≤ a[j]! := by
        by_contra! hshort
        have hmid : ∀ k, i + 1 ≤ k → k < j → ¬p ∣ a[k]! := fun k hik hkj hk => by
          have h1 := hlt (by omega : i < k) (hkj.trans hjlen)
          have h2 := hlt hkj hjlen
          have h3 := Nat.le_of_dvd (Nat.sub_pos_of_lt h2) (Nat.dvd_sub hd hk)
          omega
        have hjpos := (hv hjlen).1
        have hone : (a[j]!).factorization p = 1 := by
          have hg := (hp.dvd_iff_one_le_factorization hjpos.ne').1 hd
          have hnot := mt (hp.pow_dvd_iff_le_factorization hjpos.ne').2 hns
          omega
        obtain ⟨u, hu⟩ := even_sq_val hsi p
        obtain ⟨v, hv'⟩ := even_sq_val hsj p
        rw [hstep hjlen p, hstab p (i + 1) j (by omega) (by omega) hmid, hone, hu] at hv'
        omega
      have hdv := Nat.div_le_div_right (c := y) (show a[i]! + y ≤ a[j]! by omega)
      rw [Nat.add_div_right _ (by omega : 0 < y)] at hdv; omega
    have hsparse : sparse.card ≤ x / y := by
      have hh : sparse.card ≤ (Icc 1 (x / y)).card :=
        card_le_card_of_injOn (fun i => a[i]! / y) (fun i hi => by
          obtain ⟨hiS, hni⟩ := mem_filter.1 hi
          obtain ⟨hnpos, hnx⟩ := hv (mem_range.1 (mem_filter.1 hiS).1)
          obtain ⟨p, _, hyp, hd, _⟩ := hlp hnpos hnx hni
          exact mem_Icc.2 ⟨Nat.div_pos (hyp.trans (Nat.le_of_dvd hnpos hd)) (by omega), Nat.div_le_div_right hnx⟩)
        fun i hi j hj heq => by
          rcases lt_trichotomy i j with h | h | h
          · exact ((hsep hi hj h).ne heq).elim
          · exact h
          · exact ((hsep hj hi h).ne heq.symm).elim
      simpa [Nat.card_Icc] using hh
    have hn : small.card + sparse.card = S.card := card_filter_add_card_filter_not ..
    change S.card ≤ G.card + x / y; omega
  have hE : (E.card : ℝ) ≤ 2 * x / y := by
    by_cases hxy : y ≤ x
    · let f (i : ℕ) : ℝ := -(2 * (x : ℝ) / i)
      calc (E.card : ℝ) ≤ ∑ p ∈ Icc y x, (((range (x + 1)).filter fun n => n ≠ 0 ∧ p ^ 2 ∣ n).card : ℝ) := by
              exact_mod_cast card_biUnion_le
        _ ≤ ∑ p ∈ Icc y x, (f (p + 1) - f p) := sum_le_sum fun p hp => by
            rw [Nat.card_multiples']
            have hyp := (mem_Icc.1 hp).1
            have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
            calc ((x / p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) / (p : ℝ) ^ 2 := by
                    rw [← Nat.cast_pow]; exact Nat.cast_div_le
              _ ≤ f (p + 1) - f p := by
                    dsimp [f]; push_cast; field_simp
                    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (sub_nonneg.2 h1)]
        _ = f (x + 1) - f y := sum_Icc_sub hxy f
        _ ≤ 2 * x / y := by dsimp [f]; linarith [show (0 : ℝ) ≤ 2 * x / (x + 1 : ℕ) by positivity]
    · simp [E, Icc_eq_empty_of_lt (by omega : x < y)]; positivity
  have h1 : (L x : ℝ) ≤ (x.smoothNumbersUpTo y ∪ E).card + (x / y : ℕ) := by exact_mod_cast hL
  have h2 : ((x.smoothNumbersUpTo y ∪ E).card : ℝ) ≤ (x.smoothNumbersUpTo y).card + E.card := by
    exact_mod_cast card_union_le ..
  have h4 := Nat.cast_div_le (α := ℝ) (m := x) (n := y)
  linarith [show (3 * (x : ℝ) / y) = 2 * x / y + x / y by ring]

theorem OMA.solution : type_of% @Erdos437.erdos_437.variants.little_o := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / c)
  let y := max k 2
  have hy : 2 ≤ y := le_max_right _ _
  have hypos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hcy : 6 ≤ (y : ℝ) * c := ((div_lt_iff₀ hc).1 (hk.trans_le (by exact_mod_cast le_max_left k 2))).le
  have hcoef : (3 : ℝ) / y ≤ c / 2 := (div_le_iff₀ hypos).2 (by linarith)
  let C := 2 ^ y.primesBelow.card
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C : ℝ) / c)
  filter_upwards [eventually_ge_atTop (N * N)] with x hx
  have hroot : (N : ℝ) ≤ x.sqrt := by exact_mod_cast Nat.le_sqrt.2 hx
  have hC : (C : ℝ) ≤ (c / 2) * x.sqrt := by
    have := (div_lt_iff₀ hc).1 (hN.trans_le hroot); linarith
  have hsmooth : ((x.smoothNumbersUpTo y).card : ℝ) ≤ (c / 2) * x :=
    calc _ ≤ (C : ℝ) * x.sqrt := by exact_mod_cast Nat.smoothNumbersUpTo_card_le x y
      _ ≤ ((c / 2) * x.sqrt) * x.sqrt := mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ (c / 2) * x := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sqrt_le x) (by positivity)
  have htail := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) x)
  have h := count_bound x y hy
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  linarith [show 3 * (x : ℝ) / y = (3 / y) * x by ring]
