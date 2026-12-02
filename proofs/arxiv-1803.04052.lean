import OMAStatements.S_arxiv_1803_04052

/-!
Proof of OMA.S_arxiv_1803_04052.main.

Counting: swap the sums. For a fixed pair of strictly increasing tuples `(p, q)`, the number of
word pairs `(X, Y)` with `X ∘ p = Y ∘ q` is `a^n · a^(n-k)` (`X` free, `Y` fixed on the `k`
positions of `q`). There are `C(n,k)` strictly increasing tuples (bijection with `k`-subsets via
`Finset.orderEmbOfFin`).

Limit: with `s = √(a n^α)`, `0 ≤ (2n/(1+s)) log(1 + 1/s) ≤ 2n/s² = (2/a) n^(1-α) → 0`.
-/

namespace OMA.P_arxiv_1803_04052

open OMA.S_arxiv_1803_04052 Filter Topology

lemma count_Y {a n k : ℕ} (q : Fin k → Fin n) (hq : Function.Injective q) (g : Fin k → Fin a) :
    (∑ Y : Fin n → Fin a, if ∀ l, Y (q l) = g l then 1 else 0 : ℕ) = a ^ (n - k) := by
  classical
  have h1 : ∀ Y : Fin n → Fin a, (if ∀ l, Y (q l) = g l then 1 else 0 : ℕ) =
      ∏ i, (if ∀ l, q l = i → Y i = g l then 1 else 0 : ℕ) := by
    intro Y
    by_cases h : ∀ l, Y (q l) = g l
    · rw [if_pos h]; symm
      refine Finset.prod_eq_one fun i _ => ?_
      rw [if_pos]
      rintro l rfl; exact h l
    · rw [if_neg h]
      push Not at h
      obtain ⟨l, hl⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (q l)) ?_
      rw [if_neg]
      intro h'; exact hl (h' l rfl)
  rw [Finset.sum_congr rfl (fun Y _ => h1 Y)]
  rw [← Fintype.prod_sum (fun i (y : Fin a) => (if ∀ l, q l = i → y = g l then 1 else 0 : ℕ))]
  have h2 : ∀ i : Fin n, (∑ y : Fin a, (if ∀ l, q l = i → y = g l then 1 else 0 : ℕ)) =
      if ∃ l, q l = i then 1 else a := by
    intro i
    by_cases hi : ∃ l, q l = i
    · rw [if_pos hi]
      obtain ⟨l, rfl⟩ := hi
      have : ∀ y : Fin a, (∀ l', q l' = q l → y = g l') ↔ y = g l := by
        intro y
        constructor
        · intro h; exact h l rfl
        · rintro rfl l' hl'; rw [hq hl']
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [if_neg hi]
      push Not at hi
      have : ∀ y : Fin a, (∀ l, q l = i → y = g l) := fun y l hl => absurd hl (hi l)
      rw [Finset.sum_congr rfl (fun y _ => if_pos (this y))]
      simp
  rw [Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const]
  congr 1
  have h3 : (Finset.univ.filter fun i : Fin n => ¬ ∃ l, q l = i) = (Finset.univ.image q)ᶜ := by
    ext i; simp
  rw [h3, Finset.card_compl, Finset.card_image_of_injective _ hq, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]

lemma count_SM (n k : ℕ) :
    (Finset.univ.filter fun f : Fin k → Fin n => StrictMono f).card = n.choose k := by
  classical
  have hpc : ((Finset.univ : Finset (Fin n)).powersetCard k).card = n.choose k := by simp
  rw [← hpc]
  refine Finset.card_bij (fun f _ => Finset.univ.image f) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hf.2.injective, Finset.card_univ, Fintype.card_fin]
  · intro f hf g hg hfg
    rw [Finset.mem_filter] at hf hg
    have hc : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hf.2.injective, Finset.card_univ, Fintype.card_fin]
    have e1 := Finset.orderEmbOfFin_unique hc (fun x => Finset.mem_image_of_mem f
      (Finset.mem_univ x)) hf.2
    have e2 := Finset.orderEmbOfFin_unique hc (fun x => by
      rw [hfg]; exact Finset.mem_image_of_mem g (Finset.mem_univ x)) hg.2
    exact e1.trans e2.symm
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    refine ⟨s.orderEmbOfFin hs.2, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (s.orderEmbOfFin hs.2).strictMono⟩
    · exact Finset.image_orderEmbOfFin_univ s hs.2

lemma part1 (a n k : ℕ) (hkn : k ≤ n) :
    ∑ X : Fin n → Fin a, ∑ Y : Fin n → Fin a, steeleT k X Y =
      n.choose k ^ 2 * a ^ (2 * n - k) := by
  classical
  set T := (Finset.univ : Finset ((Fin k → Fin n) × (Fin k → Fin n))).filter
    (fun p => StrictMono p.1 ∧ StrictMono p.2) with hT
  have hst : ∀ X Y : Fin n → Fin a, steeleT k X Y =
      ∑ p ∈ T, if ∀ l, X (p.1 l) = Y (p.2 l) then 1 else 0 := by
    intro X Y
    unfold steeleT
    rw [hT, Finset.sum_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : StrictMono p.1 ∧ StrictMono p.2
    · rw [if_pos h1]
      by_cases h2 : ∀ l, X (p.1 l) = Y (p.2 l)
      · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h2]
      · rw [if_neg (fun h => h2 h.2.2), if_neg h2]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
  simp only [hst]
  rw [Finset.sum_congr rfl (fun X _ => Finset.sum_comm), Finset.sum_comm]
  have hp : ∀ p ∈ T, (∑ X : Fin n → Fin a, ∑ Y : Fin n → Fin a,
      (if ∀ l, X (p.1 l) = Y (p.2 l) then 1 else 0 : ℕ)) = a ^ n * a ^ (n - k) := by
    intro p hpT
    rw [hT, Finset.mem_filter] at hpT
    have : ∀ X : Fin n → Fin a, (∑ Y : Fin n → Fin a,
        (if ∀ l, X (p.1 l) = Y (p.2 l) then 1 else 0 : ℕ)) = a ^ (n - k) := by
      intro X
      rw [← count_Y p.2 hpT.2.2.injective (fun l => X (p.1 l))]
      refine Finset.sum_congr rfl fun Y _ => ?_
      simp only [eq_comm]
    rw [Finset.sum_congr rfl (fun X _ => this X), Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl hp, Finset.sum_const, smul_eq_mul]
  have hcard : T.card = n.choose k ^ 2 := by
    rw [hT, ← Finset.univ_product_univ, Finset.filter_product, Finset.card_product, count_SM,
      sq]
  rw [hcard, ← pow_add, show n + (n - k) = 2 * n - k by omega]

lemma part2 (a α : ℝ) (ha : 0 < a) (h1 : 1 < α) :
    Tendsto (fun n : ℕ => (1 + 1 / Real.sqrt (a * (n : ℝ) ^ α)) ^
        (2 * (n : ℝ) / (1 + Real.sqrt (a * (n : ℝ) ^ α)))) atTop (𝓝 1) := by
  set s : ℕ → ℝ := fun n => Real.sqrt (a * (n : ℝ) ^ α) with hs
  have hs0 : ∀ n, 0 ≤ s n := fun n => Real.sqrt_nonneg _
  have hbase : ∀ n, 0 < 1 + 1 / s n := fun n => by
    have := hs0 n; positivity
  set E : ℕ → ℝ := fun n => 2 * (n : ℝ) / (1 + s n) * Real.log (1 + 1 / s n) with hE
  have hf : ∀ n : ℕ, (1 + 1 / s n) ^ (2 * (n : ℝ) / (1 + s n)) = Real.exp (E n) := by
    intro n
    rw [Real.rpow_def_of_pos (hbase n), hE]
    ring_nf
  show Tendsto (fun n : ℕ => (1 + 1 / s n) ^ (2 * (n : ℝ) / (1 + s n))) atTop (𝓝 1)
  simp_rw [hf]
  rw [← Real.exp_zero]
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  -- squeeze `E n` between `0` and `(2/a) n^(1-α)`
  have hg : Tendsto (fun n : ℕ => 2 / a * (n : ℝ) ^ (1 - α)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < α - 1 by linarith)).comp
      tendsto_natCast_atTop_atTop
    have h' := this.const_mul (2 / a)
    rw [mul_zero] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [neg_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have := hs0 n
    have hl : 0 ≤ Real.log (1 + 1 / s n) := Real.log_nonneg (by
      have : 0 ≤ 1 / s n := by positivity
      linarith)
    simp only [hE]
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hpow : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hnpos α
    have hsq : s n ^ 2 = a * (n : ℝ) ^ α := by
      rw [hs]; exact Real.sq_sqrt (by positivity)
    have hspos : 0 < s n := by
      rw [hs]; exact Real.sqrt_pos.2 (by positivity)
    have hlog : Real.log (1 + 1 / s n) ≤ 1 / s n := by
      have := Real.log_le_sub_one_of_pos (hbase n)
      linarith
    simp only [hE]
    calc 2 * (n : ℝ) / (1 + s n) * Real.log (1 + 1 / s n)
        ≤ 2 * (n : ℝ) / (1 + s n) * (1 / s n) := by
          gcongr
      _ ≤ 2 * (n : ℝ) / s n * (1 / s n) := by
          gcongr
          linarith
      _ = 2 * (n : ℝ) / (s n ^ 2) := by field_simp
      _ = 2 / a * (n : ℝ) ^ (1 - α) := by
          rw [hsq, Real.rpow_sub hnpos, Real.rpow_one]
          field_simp

end OMA.P_arxiv_1803_04052

open OMA.P_arxiv_1803_04052 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_04052.main :=
  ⟨fun a n k _ _ hkn => part1 a n k hkn, fun a α ha h1 _ => part2 a α ha h1⟩
