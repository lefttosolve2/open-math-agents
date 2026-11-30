import OMAStatements.S_mo_483584

/-! Solution of Joseph O’Rourke’s Gaussian prime orchard problem, MO 483584. -/
namespace OMA.S_mo_483584

theorem tree_ne_three_mul {a b : ℕ} (h : tree a b) : a ≠ 3*b := by
  intro he
  rcases h.2 with hp | ⟨hb, ha, _⟩
  · have hd : 10 ∣ a^2+b^2 := ⟨b^2, by rw [he]; ring⟩
    rcases (Nat.dvd_prime hp).1 hd with hone | heq
    · omega
    · rw [← heq] at hp
      norm_num at hp
  · subst b
    have hz : a = 0 := by omega
    rw [hz] at ha
    exact Nat.not_prime_zero ha

theorem tree_lower {a b : ℕ} (h : tree a b) : 1 ≤ ((a:ℝ)-3*b)^2 := by
  have hn := tree_ne_three_mul h
  rcases lt_or_gt_of_ne hn with hl | hl
  · have hb : a+1 ≤ 3*b := by omega
    have hh : (a:ℝ)+1 ≤ 3*b := by exact_mod_cast hb
    nlinarith [sq_nonneg ((a:ℝ)-3*b+1)]
  · have hb : 3*b+1 ≤ a := by omega
    have hh : 3*(b:ℝ)+1 ≤ a := by exact_mod_cast hb
    nlinarith [sq_nonneg ((a:ℝ)-3*b-1)]

private theorem orchardCover0 (R r : ℝ) (hR : 2 ≤ R^2) (hr : (1:ℝ) ≤ r^2) : blocked R r := by
  intro t ht h1
  have hmul := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ 1+t^2 by positivity)
  refine ⟨1, 1, by norm_num [tree], ?_, ?_⟩
  · norm_num; linarith only [hR]
  · refine le_trans ?_ hmul
    have hlo : (0:ℝ) ≤ t := ht
    have hhi : t ≤ (1:ℝ) := h1
    have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    push_cast; nlinarith only [hlo,hhi,hb]

private theorem orchardCover1 (R r : ℝ) (hR : 9 ≤ R^2) (hr : (9/26:ℝ) ≤ r^2) : blocked R r := by
  intro t ht h1
  have hmul := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ 1+t^2 by positivity)
  by_cases n0 : t ≤ (1/5:ℝ)
  · refine ⟨3, 0, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (0:ℝ) ≤ t := ht
      have hhi : t ≤ (1/5:ℝ) := n0
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  by_cases n1 : t ≤ (2/3:ℝ)
  · refine ⟨2, 1, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (1/5:ℝ) ≤ t := (le_of_not_ge n0)
      have hhi : t ≤ (2/3:ℝ) := n1
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  refine ⟨1, 1, by norm_num [tree], ?_, ?_⟩
  · norm_num; linarith only [hR]
  · refine le_trans ?_ hmul
    have hlo : (2/3:ℝ) ≤ t := (le_of_not_ge n1)
    have hhi : t ≤ (1:ℝ) := h1
    have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    push_cast; nlinarith only [hlo,hhi,hb]

private theorem orchardCover2 (R r : ℝ) (hR : 17 ≤ R^2) (hr : (9/50:ℝ) ≤ r^2) : blocked R r := by
  intro t ht h1
  have hmul := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ 1+t^2 by positivity)
  by_cases n0 : t ≤ (1/7:ℝ)
  · refine ⟨3, 0, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (0:ℝ) ≤ t := ht
      have hhi : t ≤ (1/7:ℝ) := n0
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  by_cases n1 : t ≤ (1/3:ℝ)
  · refine ⟨4, 1, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (1/7:ℝ) ≤ t := (le_of_not_ge n0)
      have hhi : t ≤ (1/3:ℝ) := n1
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  by_cases n2 : t ≤ (2/3:ℝ)
  · refine ⟨2, 1, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (1/3:ℝ) ≤ t := (le_of_not_ge n1)
      have hhi : t ≤ (2/3:ℝ) := n2
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  refine ⟨1, 1, by norm_num [tree], ?_, ?_⟩
  · norm_num; linarith only [hR]
  · refine le_trans ?_ hmul
    have hlo : (2/3:ℝ) ≤ t := (le_of_not_ge n2)
    have hhi : t ≤ (1:ℝ) := h1
    have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    push_cast; nlinarith only [hlo,hhi,hb]

private theorem orchardCover3 (R r : ℝ) (hR : 37 ≤ R^2) (hr : (9/82:ℝ) ≤ r^2) : blocked R r := by
  intro t ht h1
  have hmul := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ 1+t^2 by positivity)
  by_cases n0 : t ≤ (1/9:ℝ)
  · refine ⟨3, 0, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (0:ℝ) ≤ t := ht
      have hhi : t ≤ (1/9:ℝ) := n0
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  by_cases n1 : t ≤ (1/5:ℝ)
  · refine ⟨6, 1, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (1/9:ℝ) ≤ t := (le_of_not_ge n0)
      have hhi : t ≤ (1/5:ℝ) := n1
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  by_cases n2 : t ≤ (1/3:ℝ)
  · refine ⟨4, 1, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (1/5:ℝ) ≤ t := (le_of_not_ge n1)
      have hhi : t ≤ (1/3:ℝ) := n2
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  by_cases n3 : t ≤ (2/3:ℝ)
  · refine ⟨2, 1, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (1/3:ℝ) ≤ t := (le_of_not_ge n2)
      have hhi : t ≤ (2/3:ℝ) := n3
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  refine ⟨1, 1, by norm_num [tree], ?_, ?_⟩
  · norm_num; linarith only [hR]
  · refine le_trans ?_ hmul
    have hlo : (2/3:ℝ) ≤ t := (le_of_not_ge n3)
    have hhi : t ≤ (1:ℝ) := h1
    have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    push_cast; nlinarith only [hlo,hhi,hb]

private theorem orchardCover4 (R r : ℝ) (hR : 101 ≤ R^2) (hr : (1/10:ℝ) ≤ r^2) : blocked R r := by
  intro t ht h1
  have hmul := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ 1+t^2 by positivity)
  by_cases n0 : t ≤ (1/13:ℝ)
  · refine ⟨3, 0, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (0:ℝ) ≤ t := ht
      have hhi : t ≤ (1/13:ℝ) := n0
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  by_cases n1 : t ≤ (1/8:ℝ)
  · refine ⟨10, 1, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (1/13:ℝ) ≤ t := (le_of_not_ge n0)
      have hhi : t ≤ (1/8:ℝ) := n1
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  by_cases n2 : t ≤ (1/5:ℝ)
  · refine ⟨6, 1, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (1/8:ℝ) ≤ t := (le_of_not_ge n1)
      have hhi : t ≤ (1/5:ℝ) := n2
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  by_cases n3 : t ≤ (1/3:ℝ)
  · refine ⟨4, 1, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (1/5:ℝ) ≤ t := (le_of_not_ge n2)
      have hhi : t ≤ (1/3:ℝ) := n3
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  by_cases n4 : t ≤ (2/3:ℝ)
  · refine ⟨2, 1, by norm_num [tree], ?_, ?_⟩
    · norm_num; linarith only [hR]
    · refine le_trans ?_ hmul
      have hlo : (1/3:ℝ) ≤ t := (le_of_not_ge n3)
      have hhi : t ≤ (2/3:ℝ) := n4
      have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
      push_cast; nlinarith only [hlo,hhi,hb]
  refine ⟨1, 1, by norm_num [tree], ?_, ?_⟩
  · norm_num; linarith only [hR]
  · refine le_trans ?_ hmul
    have hlo : (2/3:ℝ) ≤ t := (le_of_not_ge n4)
    have hhi : t ≤ (1:ℝ) := h1
    have hb := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    push_cast; nlinarith only [hlo,hhi,hb]

theorem orchardUpper (R r : ℝ) (h : 2 ≤ R^2) (hr : criticalSq (R^2) ≤ r^2) : blocked R r := by
  unfold criticalSq at hr
  split at hr
  · apply orchardCover0 R r (by linarith) hr
  split at hr
  · apply orchardCover1 R r (by linarith) hr
  split at hr
  · apply orchardCover2 R r (by linarith) hr
  split at hr
  · apply orchardCover3 R r (by linarith) hr
  exact orchardCover4 R r (by linarith) hr

private theorem two_norm (a b : ℕ) (h : tree a b) : 2 ≤ a^2+b^2 := by
  rcases h.2 with hp | ⟨hb,hp,hm⟩
  · exact hp.two_le
  · have h2 := hp.two_le
    nlinarith

set_option maxRecDepth 4096 in
private theorem test0 (a b : Fin 11) : tree a.val b.val → a.val^2+b.val^2 < 9 →
    (1:ℤ) ≤ (0*(a.val:ℤ)-1*(b.val:ℤ))^2 := by
  unfold tree
  decide +revert

private theorem low0 (R r : ℝ) (h : blocked R r) (hm : R^2 < 9) : (1/1:ℝ) ≤ r^2 := by
  obtain ⟨a,b,ht,hs,hd⟩ := h (0/1:ℝ) (by norm_num) (by norm_num)
  have hsmall : a^2+b^2 < 9 := by exact_mod_cast (lt_of_le_of_lt hs hm)
  have ha : a < 11 := by by_contra! hh; nlinarith
  have hb : b < 11 := by by_contra! hh; nlinarith
  have hz := test0 ⟨a,ha⟩ ⟨b,hb⟩ ht hsmall
  change (1:ℤ) ≤ (0*(a:ℤ)-1*(b:ℤ))^2 at hz
  have hr : (1:ℝ) ≤ (0*(a:ℝ)-1*(b:ℝ))^2 := by exact_mod_cast hz
  nlinarith only [hr,hd]

set_option maxRecDepth 4096 in
private theorem test1 (a b : Fin 11) : tree a.val b.val → a.val^2+b.val^2 < 17 →
    (9:ℤ) ≤ (1*(a.val:ℤ)-5*(b.val:ℤ))^2 := by
  unfold tree
  decide +revert

private theorem low1 (R r : ℝ) (h : blocked R r) (hm : R^2 < 17) : (9/26:ℝ) ≤ r^2 := by
  obtain ⟨a,b,ht,hs,hd⟩ := h (1/5:ℝ) (by norm_num) (by norm_num)
  have hsmall : a^2+b^2 < 17 := by exact_mod_cast (lt_of_le_of_lt hs hm)
  have ha : a < 11 := by by_contra! hh; nlinarith
  have hb : b < 11 := by by_contra! hh; nlinarith
  have hz := test1 ⟨a,ha⟩ ⟨b,hb⟩ ht hsmall
  change (9:ℤ) ≤ (1*(a:ℤ)-5*(b:ℤ))^2 at hz
  have hr : (9:ℝ) ≤ (1*(a:ℝ)-5*(b:ℝ))^2 := by exact_mod_cast hz
  nlinarith only [hr,hd]

set_option maxRecDepth 4096 in
private theorem test2 (a b : Fin 11) : tree a.val b.val → a.val^2+b.val^2 < 37 →
    (9:ℤ) ≤ (1*(a.val:ℤ)-7*(b.val:ℤ))^2 := by
  unfold tree
  decide +revert

private theorem low2 (R r : ℝ) (h : blocked R r) (hm : R^2 < 37) : (9/50:ℝ) ≤ r^2 := by
  obtain ⟨a,b,ht,hs,hd⟩ := h (1/7:ℝ) (by norm_num) (by norm_num)
  have hsmall : a^2+b^2 < 37 := by exact_mod_cast (lt_of_le_of_lt hs hm)
  have ha : a < 11 := by by_contra! hh; nlinarith
  have hb : b < 11 := by by_contra! hh; nlinarith
  have hz := test2 ⟨a,ha⟩ ⟨b,hb⟩ ht hsmall
  change (9:ℤ) ≤ (1*(a:ℤ)-7*(b:ℤ))^2 at hz
  have hr : (9:ℝ) ≤ (1*(a:ℝ)-7*(b:ℝ))^2 := by exact_mod_cast hz
  nlinarith only [hr,hd]

set_option maxRecDepth 4096 in
private theorem test3 (a b : Fin 11) : tree a.val b.val → a.val^2+b.val^2 < 101 →
    (9:ℤ) ≤ (1*(a.val:ℤ)-9*(b.val:ℤ))^2 := by
  unfold tree
  decide +revert

private theorem low3 (R r : ℝ) (h : blocked R r) (hm : R^2 < 101) : (9/82:ℝ) ≤ r^2 := by
  obtain ⟨a,b,ht,hs,hd⟩ := h (1/9:ℝ) (by norm_num) (by norm_num)
  have hsmall : a^2+b^2 < 101 := by exact_mod_cast (lt_of_le_of_lt hs hm)
  have ha : a < 11 := by by_contra! hh; nlinarith
  have hb : b < 11 := by by_contra! hh; nlinarith
  have hz := test3 ⟨a,ha⟩ ⟨b,hb⟩ ht hsmall
  change (9:ℤ) ≤ (1*(a:ℤ)-9*(b:ℤ))^2 at hz
  have hr : (9:ℝ) ≤ (1*(a:ℝ)-9*(b:ℝ))^2 := by exact_mod_cast hz
  nlinarith only [hr,hd]

end OMA.S_mo_483584

open OMA.S_mo_483584 hiding main

theorem OMA.solution : type_of% @OMA.S_mo_483584.main := by
  intro R r _ _
  constructor
  · intro h
    constructor
    · obtain ⟨a,b,ht,hs,_⟩ := h 0 (by norm_num) (by norm_num)
      exact le_trans (by exact_mod_cast two_norm a b ht) hs
    · unfold criticalSq
      split_ifs with h0 h1 h2 h3
      · simpa using low0 R r h h0
      · exact low1 R r h h1
      · exact low2 R r h h2
      · exact low3 R r h h3
      · obtain ⟨a,b,ht,_,hd⟩ := h (1/3:ℝ) (by norm_num) (by norm_num)
        nlinarith only [tree_lower ht,hd]
  · rintro ⟨hR,hr⟩
    exact orchardUpper R r hR hr
