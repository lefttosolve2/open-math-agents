import OMAStatements.S_arxiv_2510_19508

/-!
Proof of Theorem 3.1 of arXiv:2510.19508, following the paper: with t = l1 + l3 and
d = l1 - l3, the purity equals d^2/2 - 2 l2 l4 + (2 - 3t)^2/6 + 1/3, criterion (2) gives
d^2 ≤ 4 l2 l4, and the ordering gives 1/2 ≤ t ≤ 3/4.
-/

namespace OMA.P_arxiv_2510_19508

open OMA.S_arxiv_2510_19508

lemma key {l1 l2 l3 l4 : ℝ} (hs : IsSpectrum l1 l2 l3 l4) (ha : IsAbsSep l1 l2 l3 l4) :
    (l1 - l3) ^ 2 ≤ 4 * (l2 * l4) ∧ 1 / 2 ≤ l1 + l3 ∧ l1 + l3 ≤ 3 / 4 := by
  obtain ⟨h12, h23, h34, h4, hsum⟩ := hs
  unfold IsAbsSep at ha
  have hp : 0 ≤ l2 * l4 := mul_nonneg (by linarith) h4
  set r := Real.sqrt (l2 * l4) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = l2 * l4 := Real.sq_sqrt hp
  have hd : (l1 - l3) ^ 2 ≤ 4 * (l2 * l4) := by
    have h0 : 0 ≤ l1 - l3 := by linarith
    have h1 : l1 - l3 ≤ 2 * r := by linarith
    nlinarith
  have hamgm : 2 * r ≤ l2 + l4 := by nlinarith [sq_nonneg (l2 - l4), sq_nonneg (2 * r - (l2 + l4))]
  refine ⟨hd, by linarith, by linarith⟩

lemma purity_eq (l1 l2 l3 l4 : ℝ) (hsum : l1 + l2 + l3 + l4 = 1) :
    purity l1 l2 l3 l4 - 3 / 8 =
      ((l1 - l3) ^ 2 - 4 * (l2 * l4)) / 2 -
        3 / 2 * ((l1 + l3 - 1 / 2) * (5 / 6 - (l1 + l3))) := by
  have h : l4 = 1 - l1 - l2 - l3 := by linarith
  subst h
  unfold purity
  ring

theorem main_proof :
    (∀ l1 l2 l3 l4 : ℝ, IsSpectrum l1 l2 l3 l4 → IsAbsSep l1 l2 l3 l4 →
      purity l1 l2 l3 l4 ≤ 3 / 8) ∧
    (∀ l1 l2 l3 l4 : ℝ, IsSpectrum l1 l2 l3 l4 → IsAbsSep l1 l2 l3 l4 →
      (purity l1 l2 l3 l4 = 3 / 8 ↔
        l1 = 1 / 4 + 1 / (4 * Real.sqrt 2) ∧ l2 = 1 / 4 + 1 / (4 * Real.sqrt 2) ∧
        l3 = 1 / 4 - 1 / (4 * Real.sqrt 2) ∧ l4 = 1 / 4 - 1 / (4 * Real.sqrt 2))) ∧
    (IsSpectrum (1 / 4 + 1 / (4 * Real.sqrt 2)) (1 / 4 + 1 / (4 * Real.sqrt 2))
        (1 / 4 - 1 / (4 * Real.sqrt 2)) (1 / 4 - 1 / (4 * Real.sqrt 2)) ∧
      IsAbsSep (1 / 4 + 1 / (4 * Real.sqrt 2)) (1 / 4 + 1 / (4 * Real.sqrt 2))
        (1 / 4 - 1 / (4 * Real.sqrt 2)) (1 / 4 - 1 / (4 * Real.sqrt 2))) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  set e := 1 / (4 * Real.sqrt 2) with he
  have he0 : 0 < e := by positivity
  have he2 : e ^ 2 = 1 / 32 := by
    rw [he, div_pow, mul_pow, hs2]
    norm_num
  have he4 : e < 1 / 4 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro l1 l2 l3 l4 hs ha
    obtain ⟨hd, ht1, ht2⟩ := key hs ha
    have := purity_eq l1 l2 l3 l4 hs.2.2.2.2
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (by linarith : (0 : ℝ) ≤ 5 / 6 - (l1 + l3))]
  · intro l1 l2 l3 l4 hs ha
    obtain ⟨hd, ht1, ht2⟩ := key hs ha
    have hpe := purity_eq l1 l2 l3 l4 hs.2.2.2.2
    obtain ⟨h12, h23, h34, h4, hsum⟩ := hs
    constructor
    · intro hp
      have hA : 0 ≤ (l1 + l3 - 1 / 2) * (5 / 6 - (l1 + l3)) :=
        mul_nonneg (sub_nonneg.2 ht1) (by linarith)
      have hz : (l1 + l3 - 1 / 2) * (5 / 6 - (l1 + l3)) = 0 := by nlinarith
      have ht : l1 + l3 = 1 / 2 := by
        rcases mul_eq_zero.mp hz with h | h
        · linarith
        · linarith
      have hd' : (l1 - l3) ^ 2 = 4 * (l2 * l4) := by nlinarith
      have e12 : l1 = l2 := by linarith
      have e34 : l3 = l4 := by linarith
      subst e12 e34
      have hdd : (l1 - l3) ^ 2 = 1 / 8 := by nlinarith
      have hd0 : 0 ≤ l1 - l3 := by linarith
      have hde : l1 - l3 = 2 * e := by
        have h2 : (l1 - l3 - 2 * e) * (l1 - l3 + 2 * e) = 0 := by nlinarith
        rcases mul_eq_zero.mp h2 with h | h
        · linarith
        · nlinarith
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      unfold purity
      nlinarith
  · refine ⟨⟨le_rfl, by linarith, le_rfl, by linarith, by ring⟩, ?_⟩
    unfold IsAbsSep
    have hprod : (1 / 4 + e) * (1 / 4 - e) = e ^ 2 := by nlinarith
    rw [hprod, Real.sqrt_sq he0.le]
    linarith

end OMA.P_arxiv_2510_19508

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_19508.main :=
  OMA.P_arxiv_2510_19508.main_proof
