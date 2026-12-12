import FormalConjectures.ErdosProblems.«615»

/-!
# Erdős Problem 615 — Sudakov's theorem (shorter proof)
-/

open Filter SimpleGraph Real Finset

section Helpers

lemma isIndepSet_common {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) {x y : Fin n} (hxy : G.Adj x y) :
    G.IsIndepSet ((G.neighborFinset x ∩ G.neighborFinset y : Finset (Fin n)) : Set (Fin n)) := by
  intro z hz w hw _ hzw
  simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_neighborFinset] at hz hw
  refine hK4 {x, y, z, w} ?_
  have h1 : G.IsNClique 1 ({w} : Finset (Fin n)) := isNClique_one.2 ⟨w, rfl⟩
  have h2 : G.IsNClique 2 ({z, w} : Finset (Fin n)) := h1.insert (by simp [hzw])
  have h3 : G.IsNClique 3 ({y, z, w} : Finset (Fin n)) := h2.insert (by simp [hz.2, hw.2])
  exact h3.insert (by simp [hz.1, hw.1, hxy])

lemma indep_le_add_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    S.card ≤ G.indepNum + ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card := by
  let I := S.filter fun x => ∀ y ∈ S, ¬G.Adj x y
  let E := (S ×ˢ S).filter fun p => G.Adj p.1 p.2
  have hI : G.IsIndepSet (I : Set (Fin n)) :=
    fun _ hx _ hy _ h => (mem_filter.1 hx).2 _ (mem_filter.1 hy).1 h
  have hsub : S.filter (fun x => ¬∀ y ∈ S, ¬G.Adj x y) ⊆ E.image Prod.fst := by
    intro x hx
    simp only [mem_filter, not_forall, not_not] at hx
    obtain ⟨hxS, y, hyS, hxy⟩ := hx
    exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hxS, hyS⟩, hxy⟩, rfl⟩
  rw [← card_filter_add_card_filter_not (fun x => ∀ y ∈ S, ¬G.Adj x y) (s := S)]
  exact add_le_add hI.card_le_indepNum ((card_le_card hsub).trans card_image_le)

noncomputable def cmn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℕ) (T : Fin t → Fin n) : Finset (Fin n) :=
  univ.filter fun u => ∀ i, G.Adj u (T i)

noncomputable def apr {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : ℕ) (T : Fin t → Fin n) : ℕ :=
  ((cmn G t T ×ˢ cmn G t T).filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card

lemma card_pi_filter {n t : ℕ} (s : Finset (Fin n)) :
    (univ.filter fun T : Fin t → Fin n => ∀ i, T i ∈ s).card = s.card ^ t := by
  have : univ.filter (fun T : Fin t → Fin n => ∀ i, T i ∈ s) = Fintype.piFinset fun _ => s := by
    ext; simp
  rw [this, Fintype.card_piFinset_const]

lemma sum_cmn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) :
    ∑ T : Fin t → Fin n, (cmn G t T).card = ∑ u : Fin n, G.degree u ^ t := by
  have h (T : Fin t → Fin n) :
      (cmn G t T).card = ∑ u : Fin n, if ∀ i, G.Adj u (T i) then 1 else 0 := by
    rw [cmn, card_filter]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_boole, Nat.cast_id]
  simp only [← G.mem_neighborFinset, card_pi_filter, G.card_neighborFinset_eq_degree]

lemma sum_apr_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) (t : ℕ) :
    ∑ T : Fin t → Fin n, apr G t T ≤ n ^ 2 * G.indepNum ^ t := by
  have h (T : Fin t → Fin n) : apr G t T = ∑ p : Fin n × Fin n,
      if (∀ i, G.Adj p.1 (T i)) ∧ (∀ i, G.Adj p.2 (T i)) ∧ G.Adj p.1 p.2 then 1 else 0 := by
    have hp : (cmn G t T ×ˢ cmn G t T).filter (fun p : Fin n × Fin n => G.Adj p.1 p.2) =
        univ.filter fun p : Fin n × Fin n =>
          (∀ i, G.Adj p.1 (T i)) ∧ (∀ i, G.Adj p.2 (T i)) ∧ G.Adj p.1 p.2 := by
      ext p; simp [cmn, and_assoc]
    rw [apr, hp, card_filter]
  simp_rw [h]
  rw [sum_comm]
  calc
    ∑ p : Fin n × Fin n, ∑ T : Fin t → Fin n,
        (if (∀ i, G.Adj p.1 (T i)) ∧ (∀ i, G.Adj p.2 (T i)) ∧ G.Adj p.1 p.2 then 1 else 0)
      ≤ ∑ _p : Fin n × Fin n, G.indepNum ^ t := by
        refine sum_le_sum fun p _ => ?_
        rw [sum_boole, Nat.cast_id]
        by_cases hxy : G.Adj p.1 p.2
        · have hf : (univ.filter fun T : Fin t → Fin n =>
              (∀ i, G.Adj p.1 (T i)) ∧ (∀ i, G.Adj p.2 (T i)) ∧ G.Adj p.1 p.2) =
              univ.filter fun T : Fin t → Fin n =>
                ∀ i, T i ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 := by
            ext T; simp [hxy, G.mem_neighborFinset, forall_and]
          rw [hf, card_pi_filter]
          exact Nat.pow_le_pow_left (isIndepSet_common G hK4 hxy).card_le_indepNum t
        · simp [hxy]
    _ = n ^ 2 * G.indepNum ^ t := by simp [sq]

end Helpers

theorem OMA.solution : type_of% @Erdos615.erdos_615.variants.sudakov := by
  intro f hf ε hε
  classical
  set δ : ℝ := min ε (1 / 4)
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hδle : δ ≤ ε := min_le_left _ _
  have h2δq : 2 * δ ≤ 1 / 2 := by have := min_le_right ε (1 / 4); linarith
  set L : ℝ := log (1 / (2 * δ)) with hLdef
  have hLpos : 0 < L := log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  set M : ℝ := sqrt (2 * L) + 4 * L + 2
  have hsqLpos : 0 < sqrt (2 * L) := sqrt_pos.2 (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)).and (hf.eventually (eventually_ge_atTop M)))
  refine eventually_atTop.2 ⟨max N 2, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : (1 : ℝ) ≤ log n := (hN n (by omega)).1
  have hsqrt1 : 1 ≤ sqrt (log n) := one_le_sqrt.2 hlog
  have hfM : M * sqrt (log n) ≤ f n := (le_div_iff₀ (by positivity)).1 (hN n (by omega)).2
  have hfM' : M ≤ f n := by nlinarith
  have hfpos : 0 < f n := by linarith
  have hfsq : 2 * L * log n ≤ f n ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (show sqrt (2 * L) ≤ M by linarith) (sqrt_nonneg (log n))
    have h2 := pow_le_pow_left₀ (by positivity) (h1.trans hfM) 2
    rwa [mul_pow, sq_sqrt (by positivity), sq_sqrt (by linarith)] at h2
  set t : ℕ := ⌈log n / f n⌉₊ + 1
  have ht1 : 1 ≤ t := by omega
  have hu : log n / f n * f n = log n := div_mul_cancel₀ _ hfpos.ne'
  have hxt : log n / f n + 1 ≤ t := by push_cast [t]; linarith [Nat.le_ceil (log n / f n)]
  have hxt2 : (t : ℝ) < log n / f n + 2 := by
    push_cast [t]; linarith [Nat.ceil_lt_add_one (show 0 ≤ log n / f n by positivity)]
  have htf : log n + f n ≤ (t : ℝ) * f n := by nlinarith
  have htL : (t : ℝ) * L < f n - 1 := by
    have h1 : log n / f n * L ≤ f n / 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ hfpos]; nlinarith
    have h2 : (t : ℝ) * L < log n / f n * L + 2 * L := by nlinarith
    dsimp only [M] at hfM'; linarith
  set α : ℝ := (n : ℝ) * exp (-f n) with hαdef
  have hB : (n : ℝ) ^ 2 * (α / n) ^ t ≤ α := by
    have hαn : α / n = exp (-f n) := by simp [α, hnR.ne']
    rw [hαn, hαdef, ← exp_log hnR, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
    push_cast; linarith
  have hA : 2 * α < (n : ℝ) * (2 * δ) ^ t := by
    have hl : log (2 * δ) = -L := by rw [hLdef, one_div, log_inv, neg_neg]
    rw [hαdef, mul_left_comm, ← exp_log (by positivity : (0 : ℝ) < 2 * δ), ← exp_nat_mul, hl]
    refine mul_lt_mul_of_pos_left ?_ hnR
    rw [← exp_log two_pos, ← exp_add, exp_lt_exp]
    linarith [log_two_lt_d9]
  intro G hK4 hα
  by_contra! hcon
  have hD : 2 * δ * (n : ℝ) ^ 2 < ∑ u : Fin n, (G.degree u : ℝ) := by
    have hdeg : (∑ u : Fin n, (G.degree u : ℝ)) = 2 * G.edgeFinset.card := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have h1 : δ * (n : ℝ) ^ 2 ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hδle (by positivity)
    linarith
  have hsumA : (n : ℝ) ^ (t + 1) * (2 * δ) ^ t ≤ ∑ T : Fin t → Fin n, ((cmn G t T).card : ℝ) := by
    have hsc : (∑ T : Fin t → Fin n, ((cmn G t T).card : ℝ)) = ∑ u : Fin n, (G.degree u : ℝ) ^ t := by
      exact_mod_cast sum_cmn G t
    have hJ := pow_sum_le_card_mul_sum_pow (s := univ) (f := fun u : Fin n => (G.degree u : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (t - 1)
    rw [card_univ, Fintype.card_fin, Nat.sub_add_cancel ht1] at hJ
    have hkey : (n : ℝ) ^ (t + 1) * (2 * δ) ^ t * (n : ℝ) ^ (t - 1) ≤
        (∑ u : Fin n, (G.degree u : ℝ) ^ t) * (n : ℝ) ^ (t - 1) := by
      have hpoweq : (n : ℝ) ^ (t + 1) * (2 * δ) ^ t * (n : ℝ) ^ (t - 1) = (2 * δ * (n : ℝ) ^ 2) ^ t := by
        rw [mul_right_comm, ← pow_add, show t + 1 + (t - 1) = 2 * t by omega, pow_mul, ← mul_pow,
          mul_comm ((n : ℝ) ^ 2)]
      rw [hpoweq, mul_comm _ ((n : ℝ) ^ (t - 1))]
      exact (pow_le_pow_left₀ (by positivity) hD.le t).trans hJ
    rw [hsc]
    exact le_of_mul_le_mul_right hkey (by positivity)
  have hsumC : ∀ T : Fin t → Fin n, ((cmn G t T).card : ℝ) ≤ α + apr G t T := fun T => by
    have h1 : ((cmn G t T).card : ℝ) ≤ (G.indepNum : ℝ) + apr G t T := by
      exact_mod_cast indep_le_add_adj G (cmn G t T)
    linarith
  have hsumP : ∑ T : Fin t → Fin n, (apr G t T : ℝ) ≤ (n : ℝ) ^ 2 * α ^ t := by
    have h1 : (∑ T : Fin t → Fin n, (apr G t T : ℝ)) ≤ (n : ℝ) ^ 2 * (G.indepNum : ℝ) ^ t := by
      exact_mod_cast sum_apr_le G hK4 t
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hα t) (by positivity))
  have hsum_le : ∑ T : Fin t → Fin n, ((cmn G t T).card : ℝ) ≤ (n : ℝ) ^ t * α + (n : ℝ) ^ 2 * α ^ t := by
    have h1 : ∑ T : Fin t → Fin n, ((cmn G t T).card : ℝ) ≤ ∑ T : Fin t → Fin n, (α + apr G t T) :=
      sum_le_sum fun T _ => hsumC T
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow] at h1
    linarith
  have hntpos : (0 : ℝ) < (n : ℝ) ^ t := by positivity
  have hpow : (n : ℝ) ^ t * (α + (n : ℝ) ^ 2 * (α / n) ^ t) < (n : ℝ) ^ (t + 1) * (2 * δ) ^ t := by
    have h1 := mul_lt_mul_of_pos_left (by linarith [hA, hB] : α + (n : ℝ) ^ 2 * (α / n) ^ t < (n : ℝ) * (2 * δ) ^ t) hntpos
    linarith [h1, show (n : ℝ) ^ t * ((n : ℝ) * (2 * δ) ^ t) = (n : ℝ) ^ (t + 1) * (2 * δ) ^ t by rw [pow_succ]; ring]
  have hpoweq : (n : ℝ) ^ t * (α + (n : ℝ) ^ 2 * (α / n) ^ t) = (n : ℝ) ^ t * α + (n : ℝ) ^ 2 * α ^ t := by
    rw [mul_add, div_pow]; field_simp
  linarith
