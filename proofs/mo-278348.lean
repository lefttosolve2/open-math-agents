import OMAStatements.S_mo_278348
open OMA.S_mo_278348
open Filter Topology

lemma compact_coord_278348 (u : Ultrafilter ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, Tendsto f (u : Filter ℕ) (𝓝 a) := by
  have hc : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hm : Set.Icc (0 : ℝ) 1 ∈ ((u.map f : Ultrafilter ℝ) : Filter ℝ) := by
    change f ⁻¹' Set.Icc (0 : ℝ) 1 ∈ (u : Filter ℕ)
    exact Filter.univ_mem' hf
  exact hc.ultrafilter_le_nhds (u.map f) (le_principal_iff.mpr hm)

lemma scaled_zero_278348 {a b : ℕ → ℝ}
    (hb : ∀ n, b n ∈ Set.Icc (1 : ℝ) 2)
    (h : Tendsto (fun n => a n / b n) atTop (𝓝 1)) :
    Tendsto (fun n => a n - b n) atTop (𝓝 0) := by
  have ht := h.sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [sub_self] at ht
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε
  filter_upwards [ht (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  have hn0 : 0 < b n := by linarith [(hb n).1]
  have he : a n - b n = (a n / b n - 1) * b n := by
    rw [sub_mul, div_mul_cancel₀ _ hn0.ne', one_mul]
  rw [he, abs_mul, abs_of_pos hn0]
  calc
    _ < ε / 2 * b n := mul_lt_mul_of_pos_right hn hn0
    _ ≤ ε := by nlinarith [(hb n).2]

theorem OMA.solution : type_of% @OMA.S_mo_278348.main := by
  classical
  intro G inst S hS hgen X hX hwalk hsuper x hratio hex
  obtain ⟨p, hp⟩ := hex
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let P (n : ℕ) (A : Set G) : ℝ := p.mass ((x n * ·) ⁻¹' A)
  have hP (n : ℕ) (A : Set G) : P n A ∈ Set.Icc (0 : ℝ) 1 := p.bounds _
  choose m hmb hml using
    (fun A : Set G => compact_coord_278348 u (fun n => P n A) (fun n => hP n A))
  have hmfull : m Set.univ = 1 := by
    have ht : Tendsto (fun _ : ℕ => (1 : ℝ)) (u : Filter ℕ) (𝓝 (m Set.univ)) := by
      simpa [P, p.full] using hml Set.univ
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hmadd (A B : Set G) (hd : Disjoint A B) : m (A ∪ B) = m A + m B := by
    have he (n : ℕ) : P n (A ∪ B) = P n A + P n B := by
      change p.mass ((x n * ·) ⁻¹' (A ∪ B)) = _
      rw [Set.preimage_union]
      exact p.add _ _ (hd.preimage _)
    have ht : Tendsto (fun n => P n (A ∪ B)) (u : Filter ℕ) (𝓝 (m A + m B)) := by
      simpa only [he] using (hml A).add (hml B)
    exact tendsto_nhds_unique (hml (A ∪ B)) ht
  refine ⟨⟨m, hmb, hmfull, hmadd⟩, ?_⟩
  intro g A
  change m ((g * ·) ⁻¹' A) = m A
  have hb (n : ℕ) : test p A (x n) ∈ Set.Icc (1 : ℝ) 2 := by
    change 1 ≤ 1 + P n A ∧ 1 + P n A ≤ 2
    exact ⟨by linarith [(hP n A).1], by linarith [(hP n A).2]⟩
  have hz := scaled_zero_278348 hb (hratio (test p A) (hp A) g)
  have he (n : ℕ) :
      test p A (g * x n) - test p A (x n) = P n ((g * ·) ⁻¹' A) - P n A := by
    have hset : ((g * x n * ·) ⁻¹' A) = (x n * ·) ⁻¹' ((g * ·) ⁻¹' A) := by
      ext y
      simp only [Set.mem_preimage, mul_assoc]
    simp only [test, P, hset]
    ring
  simp only [he] at hz
  have hzero := tendsto_nhds_unique ((hml ((g * ·) ⁻¹' A)).sub (hml A)) (hz.mono_left hu)
  exact sub_eq_zero.mp hzero
