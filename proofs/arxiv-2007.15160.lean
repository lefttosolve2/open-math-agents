import OMAStatements.S_arxiv_2007_15160

/-!
# Proof of arxiv-2007.15160

Proves Theorem 1.5 (equation 17) of Mayrand, Senécal, and St-Amant:
for any integer corners `1 ≤ q, r` (not both `1`) and `M > 0`,
`edgeCount q r M σ - (main linear term in σ)` is `O(1)` as `σ → ∞`.

Each counting family `countFamily a σ` with `a > 0` equals `(Finset.Ioo 0 ⌈σ / a⌉₊).card`
and therefore differs from `σ / a` by at most `1` for `σ ≥ a`. Positivity of every
`cornerSine q m` for `m < q / 2` yields `O(1)` for each summand, and finite linearity
of `IsBigO` closes the estimate.
-/

namespace OMA.P_arxiv_2007_15160

open Filter Asymptotics

private lemma countFamily_eq_ceil_sub_one (a σ : ℝ) (ha : 0 < a) :
    OMA.S_arxiv_2007_15160.countFamily a σ = ((Finset.Ioo 0 (Nat.ceil (σ / a))).card : ℝ) := by
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} =
      ((Finset.Ioo 0 (Nat.ceil (σ / a)) : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioo]
    rw [and_congr_right_iff]
    intro _
    rw [← lt_div_iff₀ ha, Nat.lt_ceil]
  rw [OMA.S_arxiv_2007_15160.countFamily, hset, Set.ncard_coe_finset]

private lemma countFamily_sub_div_isBigO (a : ℝ) (ha : 0 < a) :
    (fun σ : ℝ => OMA.S_arxiv_2007_15160.countFamily a σ - σ / a) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop a] with σ hσ
  have hge1 : 1 ≤ σ / a := (one_le_div ha).mpr hσ
  have hceil_ge1 : 1 ≤ Nat.ceil (σ / a) := Nat.one_le_ceil_iff.mpr (by linarith)
  have hcard : (Finset.Ioo 0 (Nat.ceil (σ / a))).card = Nat.ceil (σ / a) - 1 := by
    simp [Nat.card_Ioo]
  rw [countFamily_eq_ceil_sub_one a σ ha, hcard, Nat.cast_sub hceil_ge1, Nat.cast_one]
  have hlow : σ / a ≤ (Nat.ceil (σ / a) : ℝ) := Nat.le_ceil (σ / a)
  have hhigh : (Nat.ceil (σ / a) : ℝ) < σ / a + 1 := Nat.ceil_lt_add_one (by linarith)
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
  constructor <;> linarith

private lemma cornerSine_pos (q m : ℕ) (hm : m ∈ Finset.range (q / 2)) :
    0 < OMA.S_arxiv_2007_15160.cornerSine q m := by
  have hm_lt : m < q / 2 := Finset.mem_range.mp hm
  have h2m1 : 2 * m + 1 < q := by omega
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have h2m1_lt : 2 * (m : ℝ) + 1 < q := by exact_mod_cast h2m1
  have harg_pos : 0 < (2 * (m : ℝ) + 1) * (Real.pi / (2 * (q : ℝ))) := by
    positivity
  have harg_lt_pi : (2 * (m : ℝ) + 1) * (Real.pi / (2 * (q : ℝ))) < Real.pi := by
    have : (2 * (m : ℝ) + 1) / (2 * (q : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc
      (2 * (m : ℝ) + 1) * (Real.pi / (2 * (q : ℝ)))
          = ((2 * (m : ℝ) + 1) / (2 * (q : ℝ))) * Real.pi := by ring
      _ < 1 * Real.pi := mul_lt_mul_of_pos_right this Real.pi_pos
      _ = Real.pi := one_mul _
  exact Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt_pi

end OMA.P_arxiv_2007_15160

open OMA.S_arxiv_2007_15160 OMA.P_arxiv_2007_15160 Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr hqr M hM
  have h0_bigO : (fun σ : ℝ =>
      (((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - M * σ / Real.pi)) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := by
    have hbase := countFamily_sub_div_isBigO (Real.pi / M) (div_pos Real.pi_pos hM)
    have hrewrite : (fun σ : ℝ => countFamily (Real.pi / M) σ - M * σ / Real.pi) =
        fun σ : ℝ => countFamily (Real.pi / M) σ - σ / (Real.pi / M) := by
      ext σ
      congr 1
      field_simp [Real.pi_pos.ne', hM.ne']
    rw [← hrewrite] at hbase
    exact hbase.const_mul_left (((q * r) % 2 : ℕ) : ℝ)
  have hsum_bigO : ∀ s : ℕ,
      (fun σ : ℝ =>
        (∑ m ∈ Finset.range (s / 2), countFamily (Real.pi * cornerSine s m / M) σ) -
          ∑ m ∈ Finset.range (s / 2), M * σ / (Real.pi * cornerSine s m)) =O[atTop]
        (fun _ : ℝ => (1 : ℝ)) := by
    intro s
    have hsub : (fun σ : ℝ =>
        (∑ m ∈ Finset.range (s / 2), countFamily (Real.pi * cornerSine s m / M) σ) -
          ∑ m ∈ Finset.range (s / 2), M * σ / (Real.pi * cornerSine s m)) =
        fun σ : ℝ => ∑ m ∈ Finset.range (s / 2),
          (countFamily (Real.pi * cornerSine s m / M) σ - M * σ / (Real.pi * cornerSine s m)) := by
      ext σ
      rw [Finset.sum_sub_distrib]
    rw [hsub]
    have hsum_bigO_finset : ∀ (t : Finset ℕ) (f : ℕ → ℝ → ℝ),
        (∀ m ∈ t, f m =O[atTop] fun _ : ℝ => (1 : ℝ)) →
        (fun σ : ℝ => ∑ m ∈ t, f m σ) =O[atTop] fun _ : ℝ => (1 : ℝ) := by
      classical
      intro t f hf
      induction t using Finset.induction with
      | empty =>
          refine Asymptotics.IsBigO.of_bound 0 ?_
          simp
      | insert a t hat ih =>
          have ha_o : f a =O[atTop] fun _ : ℝ => (1 : ℝ) := hf a (Finset.mem_insert_self a t)
          have ht_o : (fun σ : ℝ => ∑ m ∈ t, f m σ) =O[atTop] fun _ : ℝ => (1 : ℝ) :=
            ih fun m hm => hf m (Finset.mem_insert_of_mem hm)
          simpa [Finset.sum_insert hat] using ha_o.add ht_o
    refine hsum_bigO_finset (Finset.range (s / 2)) _ fun m hm => ?_
    have hsin_pos : 0 < cornerSine s m := cornerSine_pos s m hm
    have ha_pos : 0 < Real.pi * cornerSine s m / M :=
      div_pos (mul_pos Real.pi_pos hsin_pos) hM
    have hbase := countFamily_sub_div_isBigO (Real.pi * cornerSine s m / M) ha_pos
    have hrewrite : (fun σ : ℝ => countFamily (Real.pi * cornerSine s m / M) σ -
          M * σ / (Real.pi * cornerSine s m)) =
        fun σ : ℝ => countFamily (Real.pi * cornerSine s m / M) σ -
          σ / (Real.pi * cornerSine s m / M) := by
      ext σ
      congr 1
      field_simp [Real.pi_pos.ne', hsin_pos.ne', hM.ne']
    rw [← hrewrite] at hbase
    exact hbase
  have hq_bigO := hsum_bigO q
  have hr_bigO := hsum_bigO r
  have htot : (fun σ : ℝ => edgeCount q r M σ -
      ((((q * r) % 2 : ℕ) : ℝ) * (M * σ / Real.pi) +
        (∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)) +
        ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m))) =
      fun σ : ℝ =>
        (((q * r) % 2 : ℕ) : ℝ) * (countFamily (Real.pi / M) σ - M * σ / Real.pi) +
        ((∑ m ∈ Finset.range (q / 2), countFamily (Real.pi * cornerSine q m / M) σ) -
          ∑ m ∈ Finset.range (q / 2), M * σ / (Real.pi * cornerSine q m)) +
        ((∑ m ∈ Finset.range (r / 2), countFamily (Real.pi * cornerSine r m / M) σ) -
          ∑ m ∈ Finset.range (r / 2), M * σ / (Real.pi * cornerSine r m)) := by
    ext σ
    dsimp [edgeCount]
    ring
  rw [htot]
  exact (h0_bigO.add hq_bigO).add hr_bigO
