import OMAStatements.S_mo_92082
import Mathlib

open Filter Topology

theorem OMA.face_92082 {m n : ℕ} (a : Fin n → Fin m → ℝ) (b : Fin n → ℝ)
    (F : Set (Fin m → ℝ)) (hFc : Convex ℝ F)
    (hFe : IsExtreme ℝ {x | ∀ i, dotProduct (a i) x ≤ b i} F) (hne : F.Nonempty) :
    ∃ I : Finset (Fin n), F = {x ∈ {x | ∀ i, dotProduct (a i) x ≤ b i} |
      ∀ i ∈ I, dotProduct (a i) x = b i} := by
  classical
  obtain ⟨x0, hx0⟩ := hne
  set I := Finset.univ.filter (fun i => ∀ x ∈ F, dotProduct (a i) x = b i) with hI
  refine ⟨I, ?_⟩
  ext y
  constructor
  · intro hy
    exact ⟨hFe.1 hy, fun i hi => (Finset.mem_filter.1 hi).2 y hy⟩
  rintro ⟨hyP, hyI⟩
  have hW : ∀ i, ∃ x ∈ F, i ∉ I → dotProduct (a i) x < b i := by
    intro i
    by_cases hi : i ∈ I
    · exact ⟨x0, hx0, fun h => absurd hi h⟩
    · have : ¬ ∀ x ∈ F, dotProduct (a i) x = b i := by
        intro h; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      push Not at this
      obtain ⟨x, hx, hne⟩ := this
      exact ⟨x, hx, fun _ => lt_of_le_of_ne (hFe.1 hx i) hne⟩
  choose W hWF hWlt using hW
  set V : Option (Fin n) → (Fin m → ℝ) := fun o => Option.elim o x0 W with hV
  set w : ℝ := ((n : ℝ) + 1)⁻¹ with hw
  have hwpos : 0 < w := by positivity
  set z := ∑ o, w • V o with hz
  have hVF : ∀ o, V o ∈ F := by
    intro o; cases o with
    | none => exact hx0
    | some i => exact hWF i
  have hsumw : ∑ _o : Option (Fin n), w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul,
      hw]
    push_cast
    field_simp
  have hzF : z ∈ F := hFc.sum_mem (fun _ _ => hwpos.le) hsumw (fun o _ => hVF o)
  have hdz : ∀ i, dotProduct (a i) z = ∑ o, w * dotProduct (a i) (V o) := by
    intro i; rw [hz, dotProduct_sum]; simp [dotProduct_smul, smul_eq_mul]
  have hzlt : ∀ i, i ∉ I → dotProduct (a i) z < b i := by
    intro i hi
    rw [hdz]
    calc ∑ o, w * dotProduct (a i) (V o) < ∑ _o : Option (Fin n), w * b i := by
          apply Finset.sum_lt_sum
          · intro o _; exact mul_le_mul_of_nonneg_left (hFe.1 (hVF o) i) hwpos.le
          · exact ⟨some i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hWlt i hi) hwpos⟩
      _ = b i := by rw [← Finset.sum_mul, hsumw, one_mul]
  have hzI : ∀ i ∈ I, dotProduct (a i) z = b i := fun i hi => (Finset.mem_filter.1 hi).2 z hzF
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, i ∉ I →
      dotProduct (a i) z + ε * (dotProduct (a i) z - dotProduct (a i) y) < b i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ I
    · exact Filter.Eventually.of_forall (fun _ h => absurd hi h)
    · have hc : Continuous fun ε : ℝ =>
          dotProduct (a i) z + ε * (dotProduct (a i) z - dotProduct (a i) y) := by fun_prop
      have h0 : dotProduct (a i) z + 0 * (dotProduct (a i) z - dotProduct (a i) y) < b i := by
        simpa using hzlt i hi
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h0)] with ε hε
      exact fun _ => hε
  obtain ⟨ε, hε, hεpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  have hεpos' : (0 : ℝ) < ε := hεpos
  set w' := z + ε • (z - y) with hw'
  have hdw : ∀ i, dotProduct (a i) w' =
      dotProduct (a i) z + ε * (dotProduct (a i) z - dotProduct (a i) y) := by
    intro i; simp [hw', dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  have hw'P : w' ∈ {x | ∀ i, dotProduct (a i) x ≤ b i} := by
    intro i
    rw [hdw]
    by_cases hi : i ∈ I
    · rw [hzI i hi, hyI i hi]; simp
    · exact (hε i hi).le
  have hseg : z ∈ openSegment ℝ y w' := by
    refine ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, ?_, ?_⟩
    · field_simp; ring
    · ext j
      simp only [hw', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      field_simp
      ring
  exact hFe.2 hyP hw'P hzF hseg

open OMA.S_mo_92082 in
theorem OMA.solution : type_of% @OMA.S_mo_92082.main := by
  intro m n k a _ _ _ _ F
  constructor
  · rintro ⟨hc, he⟩
    rcases F.eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (OMA.face_92082 a (bound k) F hc he h)
  · rintro (rfl | ⟨I, rfl⟩)
    · refine ⟨convex_empty, Set.empty_subset _, ?_⟩
      intro _ _ _ _ x hx; exact absurd hx (Set.notMem_empty x)
    · constructor
      · intro x hx y hy α β hα hβ hαβ
        refine ⟨fun i => ?_, fun i hi => ?_⟩
        · have h1 := hx.1 i; have h2 := hy.1 i
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
          have hb' : α * bound k i + β * bound k i = bound k i := by rw [← add_mul, hαβ, one_mul]
          have t1 := mul_le_mul_of_nonneg_left h1 hα
          have t2 := mul_le_mul_of_nonneg_left h2 hβ
          linarith
        · have h1 := hx.2 i hi; have h2 := hy.2 i hi
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
          rw [h1, h2, ← add_mul, hαβ, one_mul]
      · refine ⟨fun x hx => hx.1, ?_⟩
        rintro x1 hx1 x2 hx2 x hx ⟨α, β, hα, hβ, hαβ, rfl⟩
        have key : ∀ i ∈ I, dotProduct (a i) x1 = bound k i := by
          intro i hi
          have h0 := hx.2 i hi
          have h1 := hx1 i; have h2 := hx2 i
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h0
          have hb' : α * bound k i + β * bound k i = bound k i := by rw [← add_mul, hαβ, one_mul]
          have t1 : 0 ≤ α * (bound k i - dotProduct (a i) x1) := mul_nonneg hα.le (by linarith)
          have t2 : 0 ≤ β * (bound k i - dotProduct (a i) x2) := mul_nonneg hβ.le (by linarith)
          have e : α * (bound k i - dotProduct (a i) x1) + β * (bound k i - dotProduct (a i) x2)
              = 0 := by linear_combination hb' - h0
          have e1 : α * (bound k i - dotProduct (a i) x1) = 0 := by linarith
          rcases mul_eq_zero.1 e1 with h | h
          · linarith
          · linarith
        exact ⟨hx1, key⟩
