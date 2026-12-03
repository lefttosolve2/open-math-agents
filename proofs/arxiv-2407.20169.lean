import OMAStatements.S_arxiv_2407_20169

-- Problem: On separability in discrete geometry
-- Upstream: formal-conjectures statements/arxiv-2407.20169.lean:0 (declaration OMA.S_arxiv_2407_20169.main)
-- Credit: @archittyagi06 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Metric

namespace OMA.P_arxiv_2407_20169

private lemma interval_cover_bound {n : ℕ} (a b τ : Fin n → ℝ)
    (hτ : ∀ j, 0 < τ j)
    (hba : ∀ j, b j - a j = 2 * τ j)
    (hgap : ∀ c : ℝ, (∃ j, b j < c) → (∃ j, c < a j) → ∃ j, a j ≤ c ∧ c ≤ b j)
    (M : ℝ) (hM : ∀ j, b j ≤ M) (hM_att : ∃ j, b j = M) :
    ∀ (s : Finset (Fin n)) (t : ℝ),
      (∃ j₀, b j₀ ≤ t) →
      (∀ j, j ∉ s → b j ≤ t) →
      M - t ≤ ∑ j ∈ s, 2 * τ j := by
  intro s
  induction hs : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    intro t ⟨j₀, hj₀⟩ hle
    by_cases hne : s.Nonempty
    · obtain ⟨jstar, hjstar_mem, hjstar_min⟩ := s.exists_min_image a hne
      have ha_le_t : a jstar ≤ t := by
        by_contra hlt
        push Not at hlt
        let c := (t + a jstar) / 2
        have htc : t < c := by dsimp [c]; linarith
        have hca : c < a jstar := by dsimp [c]; linarith
        have h1 : ∃ j, b j < c := ⟨j₀, lt_of_le_of_lt hj₀ htc⟩
        have h2 : ∃ j, c < a j := ⟨jstar, hca⟩
        obtain ⟨j, haj, hjb⟩ := hgap c h1 h2
        by_cases hjs : j ∈ s
        · have := hjstar_min j hjs
          linarith
        · have := hle j hjs
          linarith
      let t' := max t (b jstar)
      let s' := s.erase jstar
      have hcard : s'.card < m := by
        rw [← hs]
        exact Finset.card_erase_lt_of_mem hjstar_mem
      have hsub := ih s'.card hcard s' rfl t' ⟨j₀, le_trans hj₀ (le_max_left _ _)⟩ (by
        intro j hj
        by_cases hjj : j = jstar
        · subst hjj
          exact le_max_right _ _
        · exact le_trans (hle j (fun hmem => hj (Finset.mem_erase.mpr ⟨hjj, hmem⟩)))
            (le_max_left _ _))
      have hstep : t' - t ≤ 2 * τ jstar := by
        dsimp [t']
        rcases le_total (b jstar) t with hbt | htb
        · rw [max_eq_left hbt]
          have := hτ jstar
          linarith
        · rw [max_eq_right htb]
          linarith [hba jstar]
      have hsum : ∑ j ∈ s, 2 * τ j = 2 * τ jstar + ∑ j ∈ s', 2 * τ j := by
        rw [← Finset.add_sum_erase s (fun j => 2 * τ j) hjstar_mem]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [Finset.sum_empty]
      obtain ⟨jm, hjm⟩ := hM_att
      have hle_m : b jm ≤ t := hle jm (by simp)
      linarith

private lemma weighted_sum_le_sq {n : ℕ} (b τ : Fin n → ℝ) (hτ : ∀ j, 0 < τ j) :
    (∑ k : Fin n, τ k ^ 2) +
      2 * ∑ k : Fin n, τ k * ∑ j ∈ Finset.univ.filter (fun j => b k < b j), τ j ≤
    (∑ k : Fin n, τ k) ^ 2 := by
  have hsq : (∑ k : Fin n, τ k) ^ 2 = ∑ k : Fin n, ∑ j : Fin n, τ k * τ j := by
    rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  have hswap :
      ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j => b k < b j), τ k * τ j =
      ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j => b j < b k), τ k * τ j := by
    trans ∑ k : Fin n, ∑ j : Fin n, if b k < b j then τ k * τ j else 0
    · congr 1; ext k; rw [Finset.sum_filter]
    · rw [Finset.sum_comm]
      trans ∑ j : Fin n, ∑ k : Fin n, if b k < b j then τ j * τ k else 0
      · congr 1; ext j; congr 1; ext k; split_ifs <;> ring
      · congr 1; ext j; rw [Finset.sum_filter]
  have hlt_eq :
      ∑ k : Fin n, τ k * ∑ j ∈ Finset.univ.filter (fun j => b k < b j), τ j =
      ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j => b k < b j), τ k * τ j := by
    congr 1; ext k; rw [Finset.mul_sum]
  rw [hlt_eq, two_mul]
  have hdiag :
      ∑ k : Fin n, τ k ^ 2 ≤
      ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j => b k = b j), τ k * τ j := by
    apply Finset.sum_le_sum
    intro k _
    have hmem : k ∈ Finset.univ.filter (fun j => b k = b j) := by simp
    calc
      τ k ^ 2 = τ k * τ k := sq (τ k)
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => b k = b j), τ k * τ j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hτ k).le (hτ j).le) hmem
  have hpart :
      ∀ k : Fin n,
        (∑ j ∈ Finset.univ.filter (fun j => b k = b j), τ k * τ j) +
        (∑ j ∈ Finset.univ.filter (fun j => b k < b j), τ k * τ j) +
        (∑ j ∈ Finset.univ.filter (fun j => b j < b k), τ k * τ j) =
        ∑ j : Fin n, τ k * τ j := by
    intro k
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; ext j
    rcases lt_trichotomy (b k) (b j) with h | h | h
    · simp [h, ne_of_lt h, not_lt.mpr (le_of_lt h)]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt.mpr (le_of_lt h)]
  have hsum_part :
      (∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j => b k = b j), τ k * τ j) +
      (∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j => b k < b j), τ k * τ j) +
      (∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j => b j < b k), τ k * τ j) =
      ∑ k : Fin n, ∑ j : Fin n, τ k * τ j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => hpart k)
  linarith

end OMA.P_arxiv_2407_20169

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_20169.main := by
  intro n x τ hτ hnonsep
  by_cases hn : n = 0
  · subst hn
    exact ⟨0, fun i => Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      exact Finset.univ_nonempty
    set T : ℝ := ∑ j : Fin n, τ j
    have hT : 0 < T := Finset.sum_pos (fun j _ => hτ j) hne
    set z : EuclideanSpace ℝ (Fin 2) := T⁻¹ • ∑ j : Fin n, τ j • x j
    refine ⟨z, ?_⟩
    intro i p hp
    rw [Metric.mem_closedBall] at hp ⊢
    have hdist_le : dist p z ≤ dist p (x i) + dist (x i) z := dist_triangle p (x i) z
    have hcore : ‖x i - z‖ + τ i ≤ T := by
      by_cases hxz : x i = z
      · rw [hxz, sub_self, norm_zero, zero_add]
        exact Finset.single_le_sum (fun j _ => (hτ j).le) (Finset.mem_univ i)
      · set v : EuclideanSpace ℝ (Fin 2) := x i - z
        have hv : v ≠ 0 := sub_ne_zero.mpr hxz
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        set u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
        have hu_norm : ‖u‖ = 1 := by
          dsimp [u]
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
        have hu_ne : u ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hu_norm
          norm_num at hu_norm
        have huv : inner ℝ u v = ‖v‖ := by
          dsimp [u]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hv_pos.ne', one_mul]
        let m : Fin n → ℝ := fun j => inner ℝ u (x j)
        let a : Fin n → ℝ := fun j => m j - τ j
        let b : Fin n → ℝ := fun j => m j + τ j
        have hba : ∀ j, b j - a j = 2 * τ j := fun j => by dsimp [a, b]; ring
        have hproj : ∀ j q, q ∈ closedBall (x j) (τ j) → a j ≤ inner ℝ u q ∧ inner ℝ u q ≤ b j := by
          intro j q hq
          rw [Metric.mem_closedBall, dist_eq_norm] at hq
          have hcs : |inner ℝ u (q - x j)| ≤ τ j := by
            calc
              |inner ℝ u (q - x j)| ≤ ‖u‖ * ‖q - x j‖ := abs_real_inner_le_norm u (q - x j)
              _ = ‖q - x j‖ := by rw [hu_norm, one_mul]
              _ ≤ τ j := hq
          have hsub : inner ℝ u (q - x j) = inner ℝ u q - m j := by
            dsimp [m]; rw [inner_sub_right]
          rw [hsub, abs_le] at hcs
          dsimp [a, b]
          constructor <;> linarith
        have hgap : ∀ c : ℝ, (∃ j, b j < c) → (∃ j, c < a j) → ∃ j, a j ≤ c ∧ c ≤ b j := by
          intro c ⟨j1, hj1⟩ ⟨j2, hj2⟩
          by_contra hno
          push Not at hno
          apply hnonsep
          refine ⟨u, c, hu_ne, ?_, ?_, ?_⟩
          · intro j
            by_cases haj : a j ≤ c
            · left
              intro q hq
              have hb_lt : b j < c := hno j haj
              linarith [(hproj j q hq).2]
            · right
              intro q hq
              push Not at haj
              linarith [(hproj j q hq).1]
          · exact ⟨j1, fun q hq => lt_of_le_of_lt (hproj j1 q hq).2 hj1⟩
          · exact ⟨j2, fun q hq => lt_of_lt_of_le hj2 (hproj j2 q hq).1⟩
        obtain ⟨jm, _, hjm_max⟩ := Finset.univ.exists_max_image b hne
        set M := b jm
        have hM : ∀ j, b j ≤ M := fun j => hjm_max j (Finset.mem_univ j)
        have hbound_k : ∀ k : Fin n, M - m k ≤ τ k + 2 * ∑ j ∈ Finset.univ.filter (fun j => b k < b j), τ j := by
          intro k
          have hcov := OMA.P_arxiv_2407_20169.interval_cover_bound a b τ hτ hba hgap M hM ⟨jm, rfl⟩
            (Finset.univ.filter (fun j => b k < b j)) (b k) ⟨k, le_rfl⟩ (by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
              exact hj)
          rw [← Finset.mul_sum] at hcov
          dsimp [b] at hcov ⊢
          linarith
        have hsum_le : ∑ k : Fin n, τ k * (M - m k) ≤ T ^ 2 := by
          calc
            ∑ k : Fin n, τ k * (M - m k)
              ≤ ∑ k : Fin n, τ k * (τ k + 2 * ∑ j ∈ Finset.univ.filter (fun j => b k < b j), τ j) := by
                apply Finset.sum_le_sum
                intro k _
                exact mul_le_mul_of_nonneg_left (hbound_k k) (hτ k).le
            _ = (∑ k : Fin n, τ k ^ 2) +
                2 * ∑ k : Fin n, τ k * ∑ j ∈ Finset.univ.filter (fun j => b k < b j), τ j := by
                simp_rw [mul_add, sq]
                rw [Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                apply Finset.sum_congr rfl
                intro k _
                ring
            _ ≤ T ^ 2 := OMA.P_arxiv_2407_20169.weighted_sum_le_sq b τ hτ
        have huz : inner ℝ u z = T⁻¹ * ∑ k : Fin n, τ k * m k := by
          dsimp [z, m]
          rw [real_inner_smul_right, inner_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [real_inner_smul_right]
        have hlhs : ∑ k : Fin n, τ k * (M - m k) = T * (M - inner ℝ u z) := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, huz,
            ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
        rw [hlhs, sq] at hsum_le
        have hMz : M - inner ℝ u z ≤ T := by
          nlinarith
        have hbi_le_M : b i ≤ M := hM i
        have hxi_sub : ‖v‖ + τ i = b i - inner ℝ u z := by
          rw [← huv]
          dsimp [v, b, m]
          rw [inner_sub_right]
          ring
        linarith
    rw [← dist_eq_norm] at hcore
    linarith
