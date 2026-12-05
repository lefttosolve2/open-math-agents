import OMAStatements.S_mo_45135
import Mathlib

open Polynomial Filter

/-- A real polynomial of positive degree with nonnegative leading coefficient tends to
plus infinity at plus infinity. -/
lemma mo45135_tendsto_top (P : ℝ[X]) (hd : 0 < P.natDegree) (hlc : 0 ≤ P.leadingCoeff) :
    Tendsto (fun x => P.eval x) atTop atTop :=
  P.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.1 hd) hlc

/-- Even degree, nonnegative leading coefficient: plus infinity at minus infinity. -/
lemma mo45135_tendsto_neg_even (P : ℝ[X]) (hd : 0 < P.natDegree) (hlc : 0 ≤ P.leadingCoeff)
    (he : Even P.natDegree) : Tendsto (fun x => P.eval (-x)) atTop atTop := by
  have h := (P.comp (-X)).tendsto_atTop_of_leadingCoeff_nonneg
    (by rw [degree_comp_neg_X]; exact natDegree_pos_iff_degree_pos.1 hd)
    (by rw [comp_neg_X_leadingCoeff_eq, he.neg_one_pow, one_mul]; exact hlc)
  simpa [eval_comp] using h

/-- Odd degree, nonnegative leading coefficient: minus infinity at minus infinity. -/
lemma mo45135_tendsto_neg_odd (P : ℝ[X]) (hd : 0 < P.natDegree) (hlc : 0 ≤ P.leadingCoeff)
    (ho : Odd P.natDegree) : Tendsto (fun x => P.eval (-x)) atTop atBot := by
  have h := (P.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos
    (by rw [degree_comp_neg_X]; exact natDegree_pos_iff_degree_pos.1 hd)
    (by rw [comp_neg_X_leadingCoeff_eq, ho.neg_one_pow]; linarith)
  simpa [eval_comp] using h

/-- An odd degree real polynomial with nonnegative leading coefficient has a real root. -/
lemma mo45135_odd_root_pos (P : ℝ[X]) (hlc : 0 ≤ P.leadingCoeff) (ho : Odd P.natDegree) :
    ∃ x, P.eval x = 0 := by
  have hd : 0 < P.natDegree := ho.pos
  obtain ⟨a, ha⟩ := ((mo45135_tendsto_top P hd hlc).eventually_ge_atTop 0).exists
  obtain ⟨b, hb⟩ := ((mo45135_tendsto_neg_odd P hd hlc ho).eventually_le_atBot 0).exists
  have hc : Continuous (fun x => P.eval x) := P.continuous
  exact mem_range_of_exists_le_of_exists_ge hc ⟨-b, hb⟩ ⟨a, ha⟩

/-- An odd degree real polynomial has a real root. -/
lemma mo45135_odd_root (P : ℝ[X]) (ho : Odd P.natDegree) : ∃ x, P.eval x = 0 := by
  rcases le_total 0 P.leadingCoeff with h | h
  · exact mo45135_odd_root_pos P h ho
  · obtain ⟨x, hx⟩ := mo45135_odd_root_pos (-P) (by rw [leadingCoeff_neg]; linarith)
      (by rwa [natDegree_neg])
    exact ⟨x, by simpa using hx⟩

/-- An even degree real polynomial with nonnegative leading coefficient is not injective. -/
lemma mo45135_even_not_inj_pos (P : ℝ[X]) (hd : 0 < P.natDegree) (hlc : 0 ≤ P.leadingCoeff)
    (he : Even P.natDegree) : ¬ Function.Injective (fun x => P.eval x) := by
  intro hinj
  have hc : Continuous (fun x => P.eval x) := P.continuous
  obtain ⟨a, ha⟩ := (((mo45135_tendsto_top P hd hlc).eventually_gt_atTop (P.eval 0)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨b, hb⟩ := (((mo45135_tendsto_neg_even P hd hlc he).eventually_gt_atTop (P.eval 0)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  rcases hc.strictMono_of_inj hinj with hm | hm
  · have h1 : P.eval (-b) ≤ P.eval 0 := hm.monotone (show -b ≤ 0 by linarith [hb.2])
    linarith [hb.1]
  · have h1 : P.eval a ≤ P.eval 0 := hm.antitone ha.2
    linarith [ha.1]

/-- An even degree (positive degree) real polynomial is not injective. -/
lemma mo45135_even_not_inj (P : ℝ[X]) (hd : 0 < P.natDegree) (he : Even P.natDegree) :
    ¬ Function.Injective (fun x => P.eval x) := by
  rcases le_total 0 P.leadingCoeff with h | h
  · exact mo45135_even_not_inj_pos P hd h he
  · intro hinj
    apply mo45135_even_not_inj_pos (-P) (by rwa [natDegree_neg])
      (by rw [leadingCoeff_neg]; linarith) (by rwa [natDegree_neg])
    intro x y hxy
    apply hinj
    simpa using hxy

theorem OMA.solution : type_of% @OMA.S_mo_45135.main := by
  rintro ⟨F, p, hd, hF, hne⟩
  have hinj : Function.Injective (fun x => p.eval x) := by
    intro x y hxy
    simp only [hF] at hxy
    have h1 := F.injective hxy
    have h2 := add_left_cancel h1
    exact F.symm.injective h2
  rcases Nat.even_or_odd p.natDegree with he | ho
  · exact mo45135_even_not_inj p (by omega) he hinj
  · have hq : (p - X).natDegree = p.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)
    obtain ⟨x, hx⟩ := mo45135_odd_root (p - X) (by rwa [hq])
    apply hne x
    simp only [eval_sub, eval_X] at hx
    linarith
