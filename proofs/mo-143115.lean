import OMAStatements.S_mo_143115
import Mathlib
open OMA.S_mo_143115

lemma numeric (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') :
    ∃ N : ℕ, 3 ≤ N ∧ ∃ L q : ℝ, L = Real.log (N:ℝ) ∧ 1 ≤ L ∧ 0 < q ∧ q ≤ 1 ∧
      c * q * L = 1/2 ∧ c' / N < q := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (1/(2*c)) + 16*c^2*c'^2 + 3)
  have hE := Real.exp_pos (1/(2*c))
  have hsq : 0 ≤ 16*c^2*c'^2 := by positivity
  have hn3 : 3 ≤ N := by
    have : (3:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNpos : (0:ℝ) < N := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (N:ℝ) := ⟨_, rfl⟩
  have hL1 : 1/(2*c) < L := by
    rw [hL, Real.lt_log_iff_exp_lt hNpos]; linarith
  have hLpos : 0 < L := lt_trans (by positivity) hL1
  have hL3 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hLs : L ≤ 2 * Real.sqrt N := by
    have h1 : Real.log (Real.sqrt N) ≤ Real.sqrt N - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hNpos)
    have h2 : L = 2 * Real.log (Real.sqrt N) := by
      rw [hL, Real.log_sqrt hNpos.le]; ring
    linarith
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  have hsp : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hbig : 2*c*c'*L < N := by
    have : 4*c*c' < Real.sqrt N := by
      by_contra hh
      push_neg at hh
      have : Real.sqrt N ^ 2 ≤ (4*c*c')^2 := by
        apply pow_le_pow_left₀ hsp hh
      nlinarith
    have h3 : 2*c*c'*L ≤ 2*c*c'*(2*Real.sqrt N) := by
      apply mul_le_mul_of_nonneg_left hLs; positivity
    have h4 : 4*c*c'*Real.sqrt N < Real.sqrt N * Real.sqrt N := by
      apply mul_lt_mul_of_pos_right this
      rcases hsp.lt_or_eq with h | h
      · exact h
      · rw [← h] at hs2; nlinarith
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1/(2*c*L) := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by positivity)]
    nlinarith [(div_lt_iff₀ (by positivity : (0:ℝ) < 2*c)).1 (show 1/(2*c) < L from hL1)]
  refine ⟨N, hn3, L, q, hL, hL3, hqpos, hq1, by rw [hq]; field_simp, ?_⟩
  rw [hq, div_lt_div_iff₀ hNpos (by positivity)]
  nlinarith

lemma construct (c q : ℝ) (N : ℕ) (hn3 : 3 ≤ N) (hc : 0 < c) (hqpos : 0 < q) (hq1 : q ≤ 1)
    (hlt1 : c * q * Real.log N < 1) :
    ∃ (w : Bool → ℝ) (Gf : Bool → Edge N → Bool) (p : Edge N → ℝ),
      IsIndependentBernoulliLaw Bool w Gf p ∧ TailHd Bool w Gf 1 c = q := by
  classical
  -- the edge
  let z : Fin N := ⟨0, by omega⟩
  let o : Fin N := ⟨1, by omega⟩
  let e0 : Edge N := ⟨(z, o), by simp [z, o, Fin.lt_def]⟩
  let Gf : Bool → Edge N → Bool := fun b e => b && decide (e = e0)
  let w : Bool → ℝ := fun b => if b then q else 1 - q
  let p : Edge N → ℝ := fun e => if e = e0 then q else 0
  have hind : IsIndependentBernoulliLaw Bool w Gf p := by
    unfold IsIndependentBernoulliLaw
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b; cases b <;> simp [w] <;> linarith
    · simp [w, Fintype.sum_bool]
    · intro e; simp only [p]; split_ifs <;> constructor <;> linarith
    · intro S
      rw [Fintype.sum_bool]
      by_cases hS : ∀ e ∈ S, e = e0
      · rcases Finset.subset_singleton_iff.1 (fun e he => Finset.mem_singleton.2 (hS e he)) with rfl | rfl
        · simp [w]
        · simp [w, Gf, p]
      · push_neg at hS
        obtain ⟨e, heS, hne⟩ := hS
        rw [Finset.prod_eq_zero heS (by simp [p, hne])]
        have h1 : ¬ (∀ e ∈ S, Gf true e = true) := fun hh => by
          have := hh e heS; simp [Gf, hne] at this
        have h2 : ¬ (∀ e ∈ S, Gf false e = true) := fun hh => by
          have := hh e heS; simp [Gf] at this
        simp [h1, h2]
  have hadj : ∀ (b : Bool) (j : Fin N), j.val ≠ 0 → adj (Gf b) z j = (b && decide (j = o)) := by
    intro b j hj
    have hzj : z < j := by simp [z, Fin.lt_def]; omega
    simp only [adj, hzj, dif_pos, Gf]
    by_cases hjo : j = o
    · subst hjo; simp [e0]; intro _; rfl
    · have hne : (⟨(z, j), hzj⟩ : Edge N) ≠ e0 := fun hh => hjo (by
        have := congrArg (fun e : Edge N => e.1.2) hh
        simpa [e0] using this)
      simp [hne, hjo]; intro _; exact hne
  have hHd : ∀ b : Bool, Hd (Gf b) 1 = if b then 1 else 0 := by
    intro b
    have : Hd (Gf b) 1 = ∑ j : Fin N, if j.val = 0 then 0 else (if adj (Gf b) z j then 1 else 0) := by
      simp only [Hd, Finset.Icc_self, Finset.sum_singleton, walkLevel]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val = 0
      · simp [hj]
      · rw [if_neg hj, if_neg hj, Finset.sum_eq_single z]
        · have hz : (z : Fin N).val = 0 := rfl
          simp [hz]
        · intro i _ hi
          have : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [this]
        · simp
    rw [this]
    cases b
    · apply Finset.sum_eq_zero; intro j _
      split_ifs with h1 h2
      · rfl
      · rw [hadj false j h1] at h2; simp at h2
      · rfl
    · rw [Finset.sum_eq_single o]
      · have : (o.val ≠ 0) := by simp [o]
        simp [this, hadj true o this]
      · intro j _ hj
        by_cases h1 : j.val = 0
        · simp [h1]
        · simp [h1, hadj true j h1, hj]
      · simp
  have hMean : MeanHd Bool w Gf 1 = q := by
    simp [MeanHd, Fintype.sum_bool, hHd, w]
  refine ⟨w, Gf, p, hind, ?_⟩
  simp only [TailHd, Fintype.sum_bool, hHd, hMean]
  have h0 : ¬ (c * q * Real.log N < 0) := by
    push_neg; exact (mul_pos (mul_pos hc hqpos) (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))).le
  simp [hlt1, h0, w]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143115.main) := by
  classical
  rintro ⟨c, c', hc, hc', h⟩
  obtain ⟨N, hn3, L, q, hL, hL3, hqpos, hq1, hcq, hlt⟩ := numeric c c' hc hc'
  have hlt1 : c * q * Real.log N < 1 := by rw [← hL]; linarith
  obtain ⟨w, Gf, p, hind, hTail⟩ := construct c q N hn3 hc hqpos hq1 hlt1
  have hT := h N hn3 1 le_rfl (by rw [← hL]; simpa using hL3) Bool w Gf p hind
  rw [hTail] at hT
  linarith
