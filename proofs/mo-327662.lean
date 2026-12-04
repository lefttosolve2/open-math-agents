import OMAStatements.S_mo_327662
theorem W327662.uniq {T : ℕ → Type} {E : Type*} [TopologicalSpace E] [T2Space E]
    (F : (n : ℕ) → T n → E)
    (h : ∀ tags : (n : ℕ) → T n, ∃ I : E, Filter.Tendsto (fun n => F n (tags n)) Filter.atTop (nhds I))
    (t1 t2 : (n : ℕ) → T n) (I1 I2 : E)
    (h1 : Filter.Tendsto (fun n => F n (t1 n)) Filter.atTop (nhds I1))
    (h2 : Filter.Tendsto (fun n => F n (t2 n)) Filter.atTop (nhds I2)) : I1 = I2 := by
  classical
  obtain ⟨J, hJ⟩ := h (fun n => if Even n then t1 n else t2 n)
  have he : Filter.Tendsto (fun n : ℕ => 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => (show n ≤ 2 * n by omega)) Filter.tendsto_id
  have ho : Filter.Tendsto (fun n : ℕ => 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => (show n ≤ 2 * n + 1 by omega)) Filter.tendsto_id
  have a1 := hJ.comp he
  have a2 := h1.comp he
  have b1 := hJ.comp ho
  have b2 := h2.comp ho
  have e1 : I1 = J := by
    refine tendsto_nhds_unique a2 (a1.congr (fun n => ?_))
    simp [Function.comp]
  have e2 : I2 = J := by
    refine tendsto_nhds_unique b2 (b1.congr (fun n => ?_))
    simp [Function.comp]
  rw [e1, e2]

open OMA.S_mo_327662 in
theorem OMA.solution : type_of% @OMA.S_mo_327662.main := by
  intro Ω _ μ _ p _ _ a b X P _ h
  by_cases hne : Nonempty ((n : ℕ) → (P n).Tags)
  · obtain ⟨t0⟩ := hne
    obtain ⟨I0, hI0⟩ := h t0
    refine ⟨I0, fun tags => ?_⟩
    obtain ⟨I, hI⟩ := h tags
    have := W327662.uniq (fun n (tg : (P n).Tags) => riemannSum X (P n) tg) h tags t0 I I0 hI hI0
    rw [← this]; exact hI
  · exact ⟨0, fun tags => absurd ⟨tags⟩ hne⟩
