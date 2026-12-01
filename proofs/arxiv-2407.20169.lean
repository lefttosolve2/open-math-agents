import OMAStatements.S_arxiv_2407_20169
-- Credit: @Oceanswave

private lemma interval_cover_le {ι : Type*} [DecidableEq ι] (l r : ι → ℝ)
    (hlr : ∀ k, l k ≤ r k) :
    ∀ (m : ℕ) (S : Finset ι), S.card = m → ∀ A B : ℝ,
      (∀ t : ℝ, A < t → t < B → ∃ k ∈ S, l k ≤ t ∧ t ≤ r k) →
      B - A ≤ ∑ k ∈ S, (r k - l k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hcard A B hcov
    rcases le_or_gt B A with hle | hlt
    · exact (sub_nonpos.mpr hle).trans (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hlr k))
    · have hex : ∃ k ∈ S, l k ≤ A ∧ A < r k := by
        by_contra hno
        let T := S.filter (fun k => A < l k)
        have hpos : ∃ A' : ℝ, A < A' ∧ A' ≤ B ∧ ∀ k ∈ T, A' ≤ l k := by
          rcases T.eq_empty_or_nonempty with hT | hTne
          · exact ⟨B, hlt, le_rfl, fun k hk => absurd (hT ▸ hk) (Finset.notMem_empty k)⟩
          · obtain ⟨k₁, hk₁, hk₁min⟩ := Finset.exists_min_image T l hTne
            have hAk₁ : A < l k₁ := (Finset.mem_filter.mp hk₁).2
            exact ⟨min B (l k₁), lt_min hlt hAk₁, min_le_left _ _,
              fun k hk => (min_le_right _ _).trans (hk₁min k hk)⟩
        obtain ⟨A', hAA', hA'B, hA'le⟩ := hpos
        obtain ⟨k, hkS, hlk, hrk⟩ := hcov ((A + A') / 2) (by linarith) (by linarith)
        by_cases hAl : A < l k
        · linarith [hA'le k (Finset.mem_filter.mpr ⟨hkS, hAl⟩)]
        · have hleA : l k ≤ A := not_lt.mp hAl
          have hrle : r k ≤ A := by
            by_contra hAr
            exact hno ⟨k, hkS, hleA, lt_of_not_ge hAr⟩
          linarith
      obtain ⟨k₀, hk₀S, hlk₀, hrk₀⟩ := hex
      have hcard_lt : (S.erase k₀).card < m := hcard ▸ Finset.card_erase_lt_of_mem hk₀S
      have hcov' : ∀ t : ℝ, r k₀ < t → t < B → ∃ k ∈ S.erase k₀, l k ≤ t ∧ t ≤ r k := by
        intro t ht1 ht2
        obtain ⟨k, hkS, hlk, hrk⟩ := hcov t (hrk₀.trans ht1) ht2
        have hne : k ≠ k₀ := fun h => by subst h; linarith
        exact ⟨k, Finset.mem_erase.mpr ⟨hne, hkS⟩, hlk, hrk⟩
      have hrec := ih (S.erase k₀).card hcard_lt (S.erase k₀) rfl (r k₀) B hcov'
      rw [← Finset.add_sum_erase S (fun k => r k - l k) hk₀S]
      linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_20169.main := by
  intro n x τ hτ hnonsep
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun i => Fin.elim0 i⟩
  let T : ℝ := ∑ j : Fin n, τ j
  have hTpos : 0 < T := Finset.sum_pos (fun j _ => hτ j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let z : EuclideanSpace ℝ (Fin 2) := T⁻¹ • ∑ j : Fin n, τ j • x j
  refine ⟨z, fun i p hp => ?_⟩
  rw [Metric.mem_closedBall] at hp ⊢
  suffices hdist : dist (x i) z + τ i ≤ T by
    exact (dist_triangle p (x i) z).trans (by linarith)
  by_cases hxz : x i = z
  · rw [hxz, dist_self, zero_add]
    exact Finset.single_le_sum (fun j _ => le_of_lt (hτ j)) (Finset.mem_univ i)
  have hnorm_pos : 0 < ‖x i - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  let u : EuclideanSpace ℝ (Fin 2) := ‖x i - z‖⁻¹ • (x i - z)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hdist_eq : dist (x i) z = inner ℝ u (x i) - inner ℝ u z := by
    rw [dist_eq_norm, ← inner_sub_right]
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnorm_pos), one_mul]
  let a : Fin n → ℝ := fun j => inner ℝ u (x j)
  let l : Fin n → ℝ := fun j => a j - τ j
  let r : Fin n → ℝ := fun j => a j + τ j
  have huz : inner ℝ u z = T⁻¹ * ∑ j : Fin n, τ j * a j := by
    dsimp only [z, a]
    rw [real_inner_smul_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => real_inner_smul_right u (x j) (τ j)
  have hball_bd : ∀ k q, q ∈ Metric.closedBall (x k) (τ k) →
      l k ≤ inner ℝ u q ∧ inner ℝ u q ≤ r k := by
    intro k q hq
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    have hcs : |inner ℝ u (q - x k)| ≤ τ k := by
      calc |inner ℝ u (q - x k)| ≤ ‖u‖ * ‖q - x k‖ := abs_real_inner_le_norm u (q - x k)
        _ = ‖q - x k‖ := by rw [hu_norm, one_mul]
        _ ≤ τ k := hq
    rw [inner_sub_right, abs_le] at hcs
    exact ⟨by dsimp only [l, a]; linarith, by dsimp only [r, a]; linarith⟩
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image Finset.univ r ⟨i, Finset.mem_univ i⟩
  let M : ℝ := r kmax
  have hcov_r : ∀ j : Fin n, M - r j ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => r j < r k), τ k := by
    intro j
    classical
    have hcov_j : ∀ t : ℝ, r j < t → t < M →
        ∃ k ∈ Finset.univ.filter (fun k => r j < r k), l k ≤ t ∧ t ≤ r k := by
      intro t ht1 ht2
      by_contra hmiss
      have hsep : ∀ k, (∀ q ∈ Metric.closedBall (x k) (τ k), inner ℝ u q < t) ∨
          (∀ q ∈ Metric.closedBall (x k) (τ k), t < inner ℝ u q) := by
        intro k
        rcases lt_or_ge (r k) t with hrk | htk
        · exact Or.inl fun q hq => lt_of_le_of_lt (hball_bd k q hq).2 hrk
        · have hlk : t < l k := by
            by_contra hle
            exact hmiss ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_lt_of_le ht1 htk⟩,
              le_of_not_gt hle, htk⟩
          exact Or.inr fun q hq => lt_of_lt_of_le hlk (hball_bd k q hq).1
      apply hnonsep
      refine ⟨u, t, hu_ne, hsep,
        ⟨j, fun q hq => lt_of_le_of_lt (hball_bd j q hq).2 ht1⟩,
        ⟨kmax, fun q hq => ?_⟩⟩
      have hlkmax : t < l kmax := by
        by_contra hle
        exact hmiss ⟨kmax, Finset.mem_filter.mpr ⟨Finset.mem_univ kmax, ht1.trans ht2⟩,
          le_of_not_gt hle, le_of_lt ht2⟩
      exact lt_of_lt_of_le hlkmax (hball_bd kmax q hq).1
    have hstep := interval_cover_le l r (fun k => by dsimp only [l, r]; linarith [hτ k])
      (Finset.univ.filter (fun k => r j < r k)).card
      (Finset.univ.filter (fun k => r j < r k)) rfl (r j) M hcov_j
    refine hstep.trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by dsimp only [l, r]; ring
  have hsq_bound : ∑ j : Fin n, τ j * (M - a j) ≤ T ^ 2 := by
    classical
    have h1 : ∑ j : Fin n, τ j * (M - a j) ≤
        ∑ j : Fin n, (τ j ^ 2 + 2 * ∑ k : Fin n, if r j < r k then τ j * τ k else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := hcov_r j
      rw [Finset.sum_filter, Finset.mul_sum] at hj
      have hmul : τ j * (M - r j) ≤ 2 * ∑ k : Fin n, if r j < r k then τ j * τ k else 0 := by
        calc τ j * (M - r j)
            ≤ τ j * (∑ k : Fin n, 2 * if r j < r k then τ k else 0) :=
              mul_le_mul_of_nonneg_left hj (le_of_lt (hτ j))
          _ = 2 * ∑ k : Fin n, if r j < r k then τ j * τ k else 0 := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      have hMa : M - a j = τ j + (M - r j) := by dsimp only [r]; ring
      rw [hMa, mul_add, ← sq]
      linarith
    have h2 : ∑ j : Fin n, (τ j ^ 2 + 2 * ∑ k : Fin n, if r j < r k then τ j * τ k else 0) ≤
        ∑ j : Fin n, ∑ k : Fin n, τ j * τ k := by
      have hswap : (∑ j : Fin n, ∑ k : Fin n, if r j < r k then τ j * τ k else 0) =
          ∑ j : Fin n, ∑ k : Fin n, if r k < r j then τ j * τ k else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
          split_ifs <;> ring
      have h2S : 2 * (∑ j : Fin n, ∑ k : Fin n, if r j < r k then τ j * τ k else 0) =
          (∑ j : Fin n, ∑ k : Fin n, if r j < r k then τ j * τ k else 0) +
          (∑ j : Fin n, ∑ k : Fin n, if r k < r j then τ j * τ k else 0) := by linarith [hswap]
      have hdiag : (∑ j : Fin n, τ j ^ 2) =
          ∑ j : Fin n, ∑ k : Fin n, if j = k then τ j * τ k else 0 :=
        Finset.sum_congr rfl fun j _ => by simp [sq]
      rw [Finset.sum_add_distrib, hdiag, ← Finset.mul_sum, h2S,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hpos_jk : 0 ≤ τ j * τ k := mul_nonneg (le_of_lt (hτ j)) (le_of_lt (hτ k))
      by_cases hjk : j = k
      · subst hjk; simp
      · rcases lt_trichotomy (r j) (r k) with hlt | heq | hgt
        · simp [hjk, hlt, not_lt_of_gt hlt]
        · simp [hjk, heq, hpos_jk]
        · simp [hjk, hgt, not_lt_of_gt hgt]
    calc ∑ j : Fin n, τ j * (M - a j)
        ≤ ∑ j : Fin n, ∑ k : Fin n, τ j * τ k := h1.trans h2
      _ = T ^ 2 := by dsimp only [T]; rw [sq, Fintype.sum_mul_sum]
  have hfinal : T * (dist (x i) z + τ i) ≤ T * T := by
    have hriM : r i ≤ M := hkmax i (Finset.mem_univ i)
    have hsum_eq : ∑ j : Fin n, τ j * (M - a j) = T * M - ∑ j : Fin n, τ j * a j := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hlhs : T * (dist (x i) z + τ i) = T * r i - ∑ j : Fin n, τ j * a j := by
      rw [hdist_eq, huz]
      dsimp only [r, a]
      have hcancel : T * (T⁻¹ * ∑ j : Fin n, τ j * inner ℝ u (x j)) =
          ∑ j : Fin n, τ j * inner ℝ u (x j) := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hTpos), one_mul]
      rw [mul_add, mul_sub, hcancel]
      ring
    have hleM : T * r i ≤ T * M := mul_le_mul_of_nonneg_left hriM (le_of_lt hTpos)
    rw [← sq]
    linarith
  exact le_of_mul_le_mul_left hfinal hTpos
