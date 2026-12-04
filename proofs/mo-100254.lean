import OMAStatements.S_mo_100254

namespace OMA_mo_100254

open OMA.S_mo_100254

private noncomputable def p0 (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private noncomputable def pK (K : ℕ) (n : ℕ) : ℝ :=
  if n = 0 then (1 / 4 : ℝ)
  else if n = K then p0 K + (1 / 4 : ℝ)
  else p0 n

private lemma hasSum_p0 : HasSum p0 1 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 := h.mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
  rw [hval] at h2
  have heq : p0 = fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; simp [p0, pow_succ']
  rw [heq]; exact h2

private lemma hasSum_mean_p0 : HasSum (fun n : ℕ => -(n : ℝ) * p0 n) (-1) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have h2 := h.mul_left (-(1 / 2 : ℝ))
  have hval : -(1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 - 1 / 2) ^ 2) = -1 := by norm_num
  rw [hval] at h2
  have heq : (fun n : ℕ => -(n : ℝ) * p0 n) = fun n : ℕ => -(1 / 2 : ℝ) * ((n : ℝ) * (1 / 2 : ℝ) ^ n) := by
    ext n; simp [p0, pow_succ']; ring
  rw [heq]; exact h2

private lemma p0_pos (n : ℕ) : 0 < p0 n := by
  unfold p0
  positivity

private lemma unbounded_p0 : UnboundedLaw p0 (-1) :=
  ⟨fun n => (p0_pos n).le, hasSum_p0, hasSum_mean_p0, fun N => ⟨N, le_rfl, p0_pos N⟩⟩

private lemma hasSum_delta (K : ℕ) (hK : 1 ≤ K) :
    HasSum (fun n : ℕ => pK K n - p0 n) 0 := by
  have hfin : HasSum (fun n : ℕ => pK K n - p0 n) (∑ n ∈ ({0, K} : Finset ℕ), (pK K n - p0 n)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [pK, hn.1, hn.2]
  have hK0 : (0 : ℕ) ≠ K := by omega
  rw [Finset.sum_pair hK0] at hfin
  have hval : (pK K 0 - p0 0) + (pK K K - p0 K) = 0 := by
    simp [pK, p0, hK0.symm]
    norm_num
  rwa [hval] at hfin

private lemma hasSum_mean_delta (K : ℕ) (hK : 1 ≤ K) :
    HasSum (fun n : ℕ => -(n : ℝ) * (pK K n - p0 n)) (-(K : ℝ) / 4) := by
  have hfin : HasSum (fun n : ℕ => -(n : ℝ) * (pK K n - p0 n))
      (∑ n ∈ ({0, K} : Finset ℕ), -(n : ℝ) * (pK K n - p0 n)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [pK, hn.1, hn.2]
  have hK0 : (0 : ℕ) ≠ K := by omega
  rw [Finset.sum_pair hK0] at hfin
  have hval : -((0 : ℕ) : ℝ) * (pK K 0 - p0 0) + -(K : ℝ) * (pK K K - p0 K) = -(K : ℝ) / 4 := by
    simp [pK, hK0.symm]
    ring
  rwa [hval] at hfin

private lemma unbounded_pK (K : ℕ) (hK : 1 ≤ K) :
    UnboundedLaw (pK K) (-1 - (K : ℝ) / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    unfold pK
    split_ifs
    · norm_num
    · linarith [p0_pos K]
    · exact (p0_pos n).le
  · have h := hasSum_p0.add (hasSum_delta K hK)
    rw [add_zero] at h
    convert h using 1
    ext n; ring
  · have h := hasSum_mean_p0.add (hasSum_mean_delta K hK)
    convert h using 1
    · ext n; ring
    · ring
  · intro N
    refine ⟨max N 1, le_max_left N 1, ?_⟩
    unfold pK
    have hne : max N 1 ≠ 0 := by omega
    split_ifs with h1 h2
    · exact absurd h1 hne
    · linarith [p0_pos K]
    · exact p0_pos _

private lemma pK_ge_half_p0 (K : ℕ) (hK : 1 ≤ K) (n : ℕ) :
    (1 / 2 : ℝ) * p0 n ≤ pK K n := by
  unfold pK
  split_ifs with h1 h2
  · subst h1; unfold p0; norm_num
  · subst h2; linarith [p0_pos n]
  · linarith [p0_pos n]

private lemma likelihood_pK_ge (K : ℕ) (hK : 1 ≤ K) (w : List ℕ) :
    (1 / 2 : ℝ) ^ w.length * likelihood p0 w ≤ likelihood (pK K) w := by
  induction w with
  | nil => simp [likelihood]
  | cons a tl ih =>
    simp only [likelihood, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have ha := pK_ge_half_p0 K hK a
    have htl_nn : 0 ≤ (1 / 2 : ℝ) ^ tl.length * likelihood p0 tl := by
      have : 0 ≤ likelihood p0 tl := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; exact (p0_pos m).le)
      positivity
    have hpK_nn : 0 ≤ pK K a := by linarith [p0_pos a]
    calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ tl.length * (p0 a * (tl.map p0).prod)
        = ((1 / 2 : ℝ) * p0 a) * ((1 / 2 : ℝ) ^ tl.length * likelihood p0 tl) := by unfold likelihood; ring
      _ ≤ pK K a * ((tl.map (pK K)).prod) := by
          exact mul_le_mul ha ih htl_nn hpK_nn

private lemma likelihood_p0_pos (w : List ℕ) : 0 < likelihood p0 w := by
  induction w with
  | nil => simp [likelihood]
  | cons a tl ih =>
    simp only [likelihood, List.map_cons, List.prod_cons]
    exact mul_pos (p0_pos a) ih

end OMA_mo_100254

theorem OMA.solution : type_of% @OMA.S_mo_100254.main := by
  open OMA_mo_100254 OMA.S_mo_100254 in
  rintro ⟨c, hc_nn, hsum⟩
  have hc_zero : ∀ w : List ℕ, c w = 0 := by
    intro w
    by_contra hne
    have hcw_pos : 0 < c w := lt_of_le_of_ne (hc_nn w) (Ne.symm hne)
    have hA_pos : 0 < c w * ((1 / 2 : ℝ) ^ w.length * likelihood p0 w) := by
      have := likelihood_p0_pos w
      positivity
    have hbound : ∀ K : ℕ, 1 ≤ K →
        c w * ((1 / 2 : ℝ) ^ w.length * likelihood p0 w) ≤ Real.exp (-1 - (K : ℝ) / 4) := by
      intro K hK
      have hs := hsum (pK K) (-1 - (K : ℝ) / 4) (unbounded_pK K hK)
      have hnonneg : ∀ u : List ℕ, 0 ≤ c u * likelihood (pK K) u := by
        intro u
        have hlik : 0 ≤ likelihood (pK K) u := by
          apply List.prod_nonneg
          intro x hx
          rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
          exact (unbounded_pK K hK).1 m
        exact mul_nonneg (hc_nn u) hlik
      have hle_sum : c w * likelihood (pK K) w ≤ Real.exp (-1 - (K : ℝ) / 4) :=
        le_hasSum hs w (fun u _ => hnonneg u)
      calc c w * ((1 / 2 : ℝ) ^ w.length * likelihood p0 w)
          ≤ c w * likelihood (pK K) w := mul_le_mul_of_nonneg_left (likelihood_pK_ge K hK w) (hc_nn w)
        _ ≤ Real.exp (-1 - (K : ℝ) / 4) := hle_sum
    obtain ⟨K, hK_gt⟩ := exists_nat_gt (-4 * Real.log (c w * ((1 / 2 : ℝ) ^ w.length * likelihood p0 w)))
    let K' : ℕ := max K 1
    have hK'_ge1 : 1 ≤ K' := le_max_right K 1
    have hK'_geK : (K : ℝ) ≤ (K' : ℝ) := by exact_mod_cast le_max_left K 1
    have hlt : Real.exp (-1 - (K' : ℝ) / 4) < c w * ((1 / 2 : ℝ) ^ w.length * likelihood p0 w) := by
      rw [← Real.exp_log hA_pos]
      apply Real.exp_lt_exp.mpr
      linarith
    linarith [hbound K' hK'_ge1]
  have hs0 := hsum p0 (-1) unbounded_p0
  have hzero : HasSum (fun w : List ℕ => c w * likelihood p0 w) 0 := by
    convert hasSum_zero using 1
    ext w; simp [hc_zero w]
  have heq : Real.exp (-1) = 0 := hs0.unique hzero
  linarith [Real.exp_pos (-1)]
