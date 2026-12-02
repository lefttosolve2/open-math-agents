import OMAStatements.S_mo_503463
import Mathlib

theorem OMA.mo503463_down {V : Type*} [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V)
    {x z : V} {ε c : ℝ} (hz : z ∈ C) (h : x - ε • z ∈ C) (hc : c ≤ ε) :
    x - c • z ∈ C := by
  have := C.add_mem h (C.smul_mem (sub_nonneg.mpr hc) hz)
  convert this using 1
  module

noncomputable def OMA.mo503463_G {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : PointedCone ℝ V) (x : V) (hx : x ∈ C) : PointedCone ℝ V where
  carrier := {z | z ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ x - ε • z ∈ C}
  zero_mem' := ⟨C.zero_mem, 1, one_pos, by simpa using hx⟩
  add_mem' := by
    rintro a b ⟨ha, ε1, h1, ha'⟩ ⟨hb, ε2, h2, hb'⟩
    refine ⟨C.add_mem ha hb, min ε1 ε2 / 2, by positivity, ?_⟩
    have e1 := OMA.mo503463_down C ha ha' (c := min ε1 ε2) (min_le_left _ _)
    have e2 := OMA.mo503463_down C hb hb' (c := min ε1 ε2) (min_le_right _ _)
    have := C.add_mem (C.smul_mem (by norm_num : (0:ℝ) ≤ 1 / 2) e1)
      (C.smul_mem (by norm_num : (0:ℝ) ≤ 1 / 2) e2)
    convert this using 1
    module
  smul_mem' := by
    rintro ⟨c, hc⟩ z ⟨hz, ε, hε, hz'⟩
    refine ⟨C.smul_mem hc hz, ε / (c + 1), by positivity, ?_⟩
    have hle : ε / (c + 1) * c ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have := OMA.mo503463_down C hz hz' hle
    show x - (ε / (c + 1)) • (c • z) ∈ C
    rwa [smul_smul]

theorem OMA.mo503463_face {V : Type*} [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V)
    {x : V} (hx : x ∈ C) : (OMA.mo503463_G C x hx).IsFaceOf C := by
  apply PointedCone.IsFaceOf.of_mem_of_add_mem_left
  · intro z hz
    exact hz.1
  · rintro u v hu hv ⟨_, ε, hε, h⟩
    refine ⟨hu, ε, hε, ?_⟩
    have := C.add_mem h (C.smul_mem hε.le hv)
    convert this using 1
    module

theorem OMA.solution : type_of% @OMA.S_mo_503463.main := by
  intro V _ _ C hfin hdd hpt
  classical
  let G : V → PointedCone ℝ V := fun y => if hy : y ∈ C then OMA.mo503463_G C y hy else C
  have hG : ∀ y (hy : y ∈ C), G y = OMA.mo503463_G C y hy := fun y hy => dif_pos hy
  have hGmem : ∀ y z, y ∈ C → (z ∈ G y ↔ z ∈ C ∧ ∃ ε : ℝ, 0 < ε ∧ y - ε • z ∈ C) := by
    intro y z hy
    rw [hG y hy]
    exact Iff.rfl
  have hGface : ∀ y ∈ C, (G y).IsFaceOf C := fun y hy => by
    rw [hG y hy]
    exact OMA.mo503463_face C hy
  have hself : ∀ y ∈ C, y ∈ G y := fun y hy => (hGmem y y hy).2 ⟨hy, 1, one_pos, by simp⟩
  have htrans : ∀ y w z, y ∈ C → w ∈ C → w ∈ G y → z ∈ G w → z ∈ G y := by
    intro y w z hy hw h1 h2
    rw [hGmem _ _ hy] at h1 ⊢
    rw [hGmem _ _ hw] at h2
    obtain ⟨-, ε, hε, h1⟩ := h1
    obtain ⟨hz, δ, hδ, h2⟩ := h2
    refine ⟨hz, ε * δ, mul_pos hε hδ, ?_⟩
    have := C.add_mem h1 (C.smul_mem hε.le h2)
    convert this using 1
    module
  let f : PointedCone ℝ V → V := fun F => if h : ∃ x ∈ C, G x = F then h.choose else 0
  have hf : ∀ y ∈ C, f (G y) ∈ C ∧ G (f (G y)) = G y := by
    intro y hy
    have h : ∃ x ∈ C, G x = G y := ⟨y, hy, rfl⟩
    simp only [f, dif_pos h]
    exact h.choose_spec
  have hR : (G '' (C : Set V)).Finite :=
    hfin.subset (by rintro _ ⟨y, hy, rfl⟩; exact hGface y hy)
  refine ⟨hR.toFinset.image f, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro z hz
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hz
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hz
    exact (hf y hy).1
  · have hsub : ∀ y ∈ C,
        f (G y) ∈ PointedCone.hull ℝ ((hR.toFinset.image f : Finset V) : Set V) := by
      intro y hy
      apply PointedCone.subset_hull
      simp only [Finset.coe_image, Set.Finite.coe_toFinset]
      exact ⟨G y, ⟨y, hy, rfl⟩, rfl⟩
    let m : V → ℕ := fun y => Set.ncard {F : PointedCone ℝ V | F.IsFaceOf C ∧ F ≤ G y}
    suffices H : ∀ k : ℕ, ∀ y ∈ C, m y ≤ k →
        y ∈ PointedCone.hull ℝ ((hR.toFinset.image f : Finset V) : Set V) from
      fun y hy => H _ y hy le_rfl
    intro k
    induction k with
    | zero =>
      intro y hy hm
      exfalso
      have : 0 < m y := by
        apply (Set.ncard_pos (hfin.subset (fun F hF => hF.1))).mpr
        exact ⟨G y, hGface y hy, le_rfl⟩
      omega
    | succ k ih =>
      intro y hy hm
      by_cases hy0 : y = 0
      · rw [hy0]
        exact Submodule.zero_mem _
      obtain ⟨hxC, hGx⟩ := hf y hy
      set x := f (G y) with hxdef
      have hxG : x ∈ G y := by
        rw [← hGx]
        exact hself x hxC
      have hyGx : y ∈ G x := by
        rw [hGx]
        exact hself y hy
      have hx0 : x ≠ 0 := by
        intro h0
        obtain ⟨-, ε, hε, h⟩ := (hGmem x y hxC).1 hyGx
        rw [h0, zero_sub] at h
        have := C.smul_mem (inv_nonneg.mpr hε.le) h
        rw [smul_neg, smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at this
        exact hpt y hy hy0 this
      have hnx : -x ∉ C := hpt x hxC hx0
      rw [hdd] at hnx
      push Not at hnx
      obtain ⟨φ, hφC, hφx⟩ := hnx
      rw [map_neg, neg_lt_zero] at hφx
      let T : Set ℝ := {t | 0 ≤ t ∧ y - t • x ∈ C}
      have hT0 : (0:ℝ) ∈ T := ⟨le_rfl, by simpa using hy⟩
      have hTb : ∀ ψ : V →ₗ[ℝ] ℝ, (∀ z ∈ C, 0 ≤ ψ z) → 0 < ψ x →
          ∀ t ∈ T, t ≤ ψ y / ψ x := by
        intro ψ hψ hψx t ht
        have := hψ _ ht.2
        rw [map_sub, map_smul, smul_eq_mul] at this
        rw [le_div_iff₀ hψx]
        linarith
      have hbdd : BddAbove T := ⟨φ y / φ x, hTb φ hφC hφx⟩
      set t0 := sSup T with ht0def
      have ht0 : 0 ≤ t0 := le_csSup hbdd hT0
      have hw : y - t0 • x ∈ C := by
        rw [hdd]
        intro ψ hψ
        rw [map_sub, map_smul, smul_eq_mul]
        rcases (hψ x hxC).lt_or_eq with hψx | hψx
        · have := csSup_le ⟨0, hT0⟩ (hTb ψ hψ hψx)
          rw [le_div_iff₀ hψx] at this
          linarith
        · rw [← hψx, mul_zero, sub_zero]
          exact hψ y hy
      set w := y - t0 • x with hwdef
      have hwG : w ∈ G y :=
        (hGmem y w hy).2 ⟨hw, 1, one_pos, by simpa [w] using C.smul_mem ht0 hxC⟩
      have hxGw : x ∉ G w := by
        intro h
        obtain ⟨-, δ, hδ, h⟩ := (hGmem w x hw).1 h
        have hmem : t0 + δ ∈ T := ⟨by positivity, by convert h using 1; simp only [w]; module⟩
        have := le_csSup hbdd hmem
        linarith
      have hlt : m w < m y := by
        apply Set.ncard_lt_ncard _ (hfin.subset (fun F hF => hF.1))
        rw [Set.ssubset_iff_of_subset]
        · exact ⟨G y, ⟨hGface y hy, le_rfl⟩, fun h => hxGw (h.2 hxG)⟩
        · intro F hF
          exact ⟨hF.1, fun z hz => htrans y w z hy hw hwG (hF.2 hz)⟩
      have hwH := ih w hw (by omega)
      have hyw : y = w + t0 • x := by simp [w]
      rw [hyw]
      exact Submodule.add_mem _ hwH (PointedCone.smul_mem _ ht0 (hsub y hy))
