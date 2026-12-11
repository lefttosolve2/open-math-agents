import OMAStatements.S_mo_480956

namespace OMA.P_mo_480956

open CategoryTheory Opposite TopologicalSpace MeasureTheory OMA.S_mo_480956
open scoped Distributions

private lemma exists_pos_integral_test {k : ℕ} (W : Opens (Space k))
    (hw : (W : Set (Space k)).Nonempty) :
    ∃ ψ : 𝓓(W, ℝ), ∫ w, ψ w ≠ 0 := by
  rcases hw with ⟨w₀, hw₀⟩
  rcases Metric.isOpen_iff.mp W.isOpen w₀ hw₀ with ⟨r, hr, hball⟩
  let b : ContDiffBump w₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsub : tsupport b ⊆ (W : Set (Space k)) := by
    rw [b.tsupport_eq]
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hz
    dsimp [b] at hz
    linarith
  let ψ : 𝓓(W, ℝ) := TestFunction.mk b b.contDiff b.hasCompactSupport hsub
  refine ⟨ψ, ne_of_gt ?_⟩
  change 0 < ∫ w, b w
  have hint : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun w => b.nonneg) hint]
  have hopen : IsOpen (Function.support b) := b.continuous.isOpen_support
  have h1 : b w₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hne : (Function.support b).Nonempty := ⟨w₀, by simp [Function.mem_support, h1]⟩
  exact hopen.measure_pos volume hne

private noncomputable def prodTest {m k : ℕ} {A : Opens (Space m)} {W : Opens (Space k)}
    (φ : 𝓓(A, ℝ)) (ψ : 𝓓(W, ℝ)) : 𝓓(rectangle A W, ℝ) :=
  TestFunction.mk
    (fun v : Space m × Space k => φ v.1 * ψ v.2)
    ((φ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd))
    (by
      have hsub : Function.support (fun v : Space m × Space k => φ v.1 * ψ v.2) ⊆
          tsupport φ ×ˢ tsupport ψ := by
        intro v hv
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
        exact ⟨subset_tsupport _ hv.1, subset_tsupport _ hv.2⟩
      exact HasCompactSupport.of_support_subset_isCompact
        (φ.hasCompactSupport.prod ψ.hasCompactSupport) hsub)
    (by
      have hsub : Function.support (fun v : Space m × Space k => φ v.1 * ψ v.2) ⊆
          tsupport φ ×ˢ tsupport ψ := by
        intro v hv
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv
        exact ⟨subset_tsupport _ hv.1, subset_tsupport _ hv.2⟩
      have htsub : tsupport (fun v : Space m × Space k => φ v.1 * ψ v.2) ⊆
          tsupport φ ×ˢ tsupport ψ :=
        closure_minimal hsub (IsClosed.prod (isClosed_tsupport _) (isClosed_tsupport _))
      exact htsub.trans (Set.prod_mono φ.tsupport_subset ψ.tsupport_subset))

end OMA.P_mo_480956

open CategoryTheory Opposite TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_480956.main := by
  intro X Y f D G m k P hsurj hcharts U T₁ T₂ hPT
  have hlocal : ∀ y ∈ U, ∃ (B : Opens Y) (hBU : B ≤ U), y ∈ B ∧
      D.1.map (homOfLE hBU).op T₁ = D.1.map (homOfLE hBU).op T₂ := by
    intro y hy
    rcases hsurj y with ⟨x, rfl⟩
    rcases hcharts U x hy with ⟨c, hxV, hcBU, hpairs⟩
    have hyB : f x ∈ c.B := c.into hxV
    refine ⟨c.B, hcBU, hyB, ?_⟩
    set S₁ := D.1.map (homOfLE hcBU).op T₁
    set S₂ := D.1.map (homOfLE hcBU).op T₂
    have hPS : P.app (op c.B) S₁ = P.app (op c.B) S₂ := by
      have hnat := congrArg (fun fn => fn T₁) (P.naturality (homOfLE hcBU).op)
      have hnat2 := congrArg (fun fn => fn T₂) (P.naturality (homOfLE hcBU).op)
      dsimp at hnat hnat2
      rw [hnat, hnat2, hPT]
    have hw_ne : (c.W : Set (OMA.S_mo_480956.Space k)).Nonempty :=
      ⟨(c.srcCoord ⟨x, hxV⟩).2.1, (c.srcCoord ⟨x, hxV⟩).2.2⟩
    rcases OMA.P_mo_480956.exists_pos_integral_test c.W hw_ne with ⟨ψ, hψ⟩
    apply c.baseSection.injective
    ext φ
    let g := OMA.P_mo_480956.prodTest φ ψ
    have h1 := hpairs S₁ φ ψ g (fun _ => rfl)
    have h2 := hpairs S₂ φ ψ g (fun _ => rfl)
    have hmul : c.baseSection S₁ φ * ∫ w, ψ w = c.baseSection S₂ φ * ∫ w, ψ w := by
      rw [← h1, ← h2, hPS]
    exact mul_right_cancel₀ hψ hmul
  let S : Sieve U :=
    { arrows := fun _ g => D.1.map g.op T₁ = D.1.map g.op T₂
      downward_closed := fun {V W} g hg h => by
        rw [op_comp, D.1.map_comp]
        exact congrArg (D.1.map h.op) hg }
  have hS : S ∈ Opens.grothendieckTopology Y U := by
    intro y hy
    rcases hlocal y hy with ⟨B, hBU, hyB, hBeq⟩
    exact ⟨B, homOfLE hBU, hBeq, hyB⟩
  have hsh : Presieve.IsSheafFor (D.1 ⋙ coyoneda.obj (op PUnit)) S.arrows :=
    D.2 PUnit S hS
  let fam : Presieve.FamilyOfElements (D.1 ⋙ coyoneda.obj (op PUnit)) S.arrows :=
    fun _ g _ => TypeCat.ofHom fun _ => D.1.map g.op T₁
  let t₁ : PUnit ⟶ D.1.obj (op U) := TypeCat.ofHom fun _ => T₁
  let t₂ : PUnit ⟶ D.1.obj (op U) := TypeCat.ofHom fun _ => T₂
  have h1 : fam.IsAmalgamation t₁ := fun _ _ _ => rfl
  have h2 : fam.IsAmalgamation t₂ := fun _ _ hg => congrArg TypeCat.ofHom (funext fun ⟨⟩ => hg.symm)
  have ht : t₁ = t₂ := hsh.isSeparatedFor fam t₁ t₂ h1 h2
  exact congrArg (fun fn => fn PUnit.unit) ht
