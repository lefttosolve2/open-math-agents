import OMAStatements.S_arxiv_1902_07301
import Mathlib

/-!
Rowmotion sends the minimal non-members of `J` to the maximal members of `row J`, so
`leave p (row J) = enter p J`. Weighting each ideal by its number of visits along the orbit
gives a toggle-balanced weight (the orbit is closed), and the toggle CDE hypothesis applied to
this weight gives the orbit sum of the down-degrees.
-/

open OMA.S_arxiv_1902_07301 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  intro P _ _ δ hT I k _ hk
  classical
  have hmem : ∀ (J : LowerSet P) (x : P), x ∈ row J ↔ ∃ a, Minimal (· ∉ J) a ∧ x ≤ a := by
    intro J x
    exact mem_lowerClosure
  have hO : ∀ (J : LowerSet P) (p : P), Maximal (· ∈ row J) p ↔ Minimal (· ∉ J) p := by
    intro J p
    constructor
    · rintro ⟨hp, hmax⟩
      obtain ⟨a, ha, hpa⟩ := (hmem J p).1 hp
      have hap : a ≤ p := hmax ((hmem J a).2 ⟨a, ha, le_rfl⟩) hpa
      rwa [le_antisymm hpa hap]
    · intro hp
      refine ⟨(hmem J p).2 ⟨p, hp, le_rfl⟩, ?_⟩
      intro q hq hpq
      obtain ⟨a, ha, hqa⟩ := (hmem J q).1 hq
      exact hqa.trans (ha.2 hp.1 (hpq.trans hqa))
  have hle : ∀ (J : LowerSet P) (p : P), leave p (row J) = enter p J := by
    intro J p
    unfold leave enter
    by_cases h : Minimal (· ∉ J) p
    · rw [if_pos ((hO J p).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((hO J p).1 h')), if_neg h]
  let w : LowerSet P → ℝ := fun L =>
    ∑ i ∈ Finset.range k, if (row^[i]) I = L then 1 else 0
  have hsum : ∀ φ : LowerSet P → ℝ,
      ∑ L, w L * φ L = ∑ i ∈ Finset.range k, φ ((row^[i]) I) := by
    intro φ
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp
  have hw0 : ∀ L, 0 ≤ w L := fun L =>
    Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  have htot : ∑ L, w L = k := by
    have h := hsum (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  have hbal : ∀ p, (∑ L, w L * enter p L) = ∑ L, w L * leave p L := by
    intro p
    rw [hsum, hsum]
    have hs : ∀ i, enter p ((row^[i]) I) = leave p ((row^[i + 1]) I) := by
      intro i
      rw [Function.iterate_succ_apply', hle]
    rw [Finset.sum_congr rfl (fun i _ => hs i)]
    have h1 := Finset.sum_range_succ' (fun i => leave p ((row^[i]) I)) k
    have h2 := Finset.sum_range_succ (fun i => leave p ((row^[i]) I)) k
    have h3 : leave p ((row^[k]) I) = leave p ((row^[0]) I) := by simp [hk]
    beta_reduce at h1 h2
    linarith
  rw [← hsum downDegree, hT w hw0 hbal, htot, mul_comm]
