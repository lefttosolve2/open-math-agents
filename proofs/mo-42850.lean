import OMAStatements.S_mo_42850

open OMA.S_mo_42850
open scoped BigOperators

private noncomputable def e : Plane := PiLp.single 2 (0 : Fin 2) (1 : ℝ)

private theorem eNorm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]

private theorem axisDistance (r s : ℝ) : dist (r • e) (s • e) = |r-s| := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, eNorm, Real.norm_eq_abs, mul_one]

private noncomputable def L : Fin 3 → Plane := ![0, 0, (4 : ℝ) • e]
private noncomputable def R : Fin 3 → Plane := ![0, e, (4 : ℝ) • e]
private noncomputable def path (x : ℝ) : Fin 3 → Plane := ![0, x • e, (4 : ℝ) • e]

private theorem fitPath (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : fits L R (path x) := by
  intro i
  fin_cases i
  · exact ⟨0, by norm_num, by simp [L, R, path]⟩
  · exact ⟨x, hx, by simp [L, R, path]⟩
  · exact ⟨1, by norm_num, by simp [L, R, path]⟩

private theorem enumerate (p : Fin 3 → Plane) (hp : fits L R p) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, p = path x := by
  obtain ⟨x, hx, h1⟩ := hp 1
  obtain ⟨a, _, h0⟩ := hp 0
  obtain ⟨b, _, h2⟩ := hp 2
  refine ⟨x, hx, ?_⟩
  funext i
  fin_cases i
  · simpa [L, R, path] using h0
  · simpa [L, R, path] using h1
  · simp [L, R] at h2
    simpa [path, ← add_smul] using h2

private theorem leftEdge (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    edgeLength (path x) (0 : Fin 2) = x := by
  change dist 0 (x • e) = x
  rw [← zero_smul ℝ e, axisDistance, zero_sub, abs_neg, abs_of_nonneg hx.1]

private theorem rightEdge (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    edgeLength (path x) (1 : Fin 2) = 4-x := by
  change dist (x • e) (4 • e) = 4-x
  rw [axisDistance, abs_of_nonpos (by linarith [hx.2])]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) := by
  intro h
  have hseg : ∀ i, i ≠ 0 → i ≠ Fin.last 2 → L i ≠ R i := by
    intro i h0 h2
    fin_cases i
    · exact (h0 rfl).elim
    · intro he
      have hz : e = 0 := by simpa [L, R, eq_comm] using he
      have hn := eNorm
      simp [hz] at hn
    · exact (h2 rfl).elim
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hb : bounded L R (path 1) 3 := by
    refine ⟨fitPath 1 h1, ?_⟩
    intro i
    fin_cases i
    · change edgeLength (path 1) (0 : Fin 2) ≤ 3
      rw [leftEdge _ h1]
      norm_num
    · change edgeLength (path 1) (1 : Fin 2) ≤ 3
      rw [rightEdge _ h1]
      norm_num
  have hopt : ∃! q, minimax L R q := by
    refine ⟨(path 1, 3), ⟨hb, ?_⟩, ?_⟩
    · intro p t hp
      obtain ⟨x, hx, rfl⟩ := enumerate p hp.1
      have hi := hp.2 (1 : Fin 2)
      rw [rightEdge _ hx] at hi
      linarith [hx.2]
    · rintro ⟨p, t⟩ ⟨hp, ht⟩
      obtain ⟨x, hx, rfl⟩ := enumerate p hp.1
      have hi := hp.2 (1 : Fin 2)
      rw [rightEdge _ hx] at hi
      have ht' := ht (path 1) 3 hb
      have hx' : x = 1 := by linarith [hx.2]
      subst x
      exact Prod.ext rfl (by dsimp at ht' ⊢; linarith)
  obtain ⟨p, t, hc⟩ := (h 2 (by decide) L R hseg).mp hopt
  obtain ⟨x, hx, rfl⟩ := enumerate p hc.1
  have hl := hc.2.1 (0 : Fin 2)
  have hr := hc.2.1 (1 : Fin 2)
  rw [leftEdge _ hx] at hl
  rw [rightEdge _ hx] at hr
  linarith [hx.2]
