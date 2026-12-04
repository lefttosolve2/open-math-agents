import OMAStatements.S_mo_256412
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Polynomial.BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_256412.main := by
  constructor
  · intro K M _ _ _ F hmono hexh hnoeth φ i
    have hfg : (F i ⊓ LinearMap.range φ).FG :=
      (isNoetherian_submodule.mp (hnoeth i)) _ inf_le_left
    obtain ⟨s, hs⟩ := hfg
    have hmem : ∀ m : s, ∃ j, ∃ x ∈ F j, φ x = m := by
      intro m
      have hm : (m : M) ∈ F i ⊓ LinearMap.range φ := by
        rw [← hs]
        exact Submodule.subset_span m.2
      obtain ⟨x, hx⟩ := hm.2
      obtain ⟨j, hj⟩ := hexh x
      exact ⟨j, x, hj, hx⟩
    choose idx x hxF hxφ using hmem
    refine ⟨s.attach.sup idx, fun m hmF ⟨x₀, hx₀⟩ => ?_⟩
    have hm : m ∈ Submodule.map φ (F (s.attach.sup idx)) := by
      have hm' : m ∈ F i ⊓ LinearMap.range φ := ⟨hmF, x₀, hx₀⟩
      rw [← hs] at hm'
      refine (Submodule.span_le.mpr ?_) hm'
      intro a ha
      exact ⟨x ⟨a, ha⟩, hmono (Finset.le_sup (f := idx) (Finset.mem_attach s ⟨a, ha⟩)) (hxF ⟨a, ha⟩),
        hxφ ⟨a, ha⟩⟩
    exact hm
  · have : IsNoetherianRing ℚ := (isNoetherianRing_iff_ideal_fg ℚ).mpr fun I => by
      rcases Ideal.eq_bot_or_top I with rfl | rfl
      · exact Submodule.fg_bot
      · exact ⟨{1}, by simp⟩
    refine ⟨inferInstance, inferInstance, ?_⟩
    let w : ℕ → ℕ → ℕ := fun a b => if b = 0 then a else b
    let F : ℕ → Submodule ℚ OMA.S_mo_256412.PlaneRing := fun i =>
      { carrier := {f | ∀ b a, (f.coeff b).coeff a ≠ 0 → w a b ≤ i}
        zero_mem' := by simp
        add_mem' := by
          intro f g hf hg b a h
          simp only [Polynomial.coeff_add] at h
          by_cases hf0 : (f.coeff b).coeff a = 0
          · rw [hf0, zero_add] at h
            exact hg b a h
          · exact hf b a hf0
        smul_mem' := fun c f hf b a h =>
          hf b a (fun h0 => h (by simp [Polynomial.coeff_smul, h0])) }
    refine ⟨F, fun i j hij f hf b a h => le_trans (hf b a h) hij, ?_, ?_, ?_, ?_⟩
    · intro x
      refine ⟨x.natDegree + (x.coeff 0).natDegree, fun b a h => ?_⟩
      by_cases hb : b = 0
      · subst hb
        have ha : a ≤ (x.coeff 0).natDegree := Polynomial.le_natDegree_of_ne_zero h
        dsimp [w]
        omega
      · have hxb : x.coeff b ≠ 0 := fun h0 => h (by simp [h0])
        have hbd : b ≤ x.natDegree := Polynomial.le_natDegree_of_ne_zero hxb
        dsimp [w]
        simp [hb]
        omega
    · intro x
      constructor
      · intro hx
        refine ⟨(x.coeff 0).coeff 0, ?_⟩
        ext b a
        by_cases hb : b = 0
        · subst hb
          by_cases ha : a = 0
          · subst ha
            simp
          · simp only [Polynomial.coeff_C, ↓reduceIte, ha]
            by_contra h
            have hw := hx 0 a h
            dsimp [w] at hw
            omega
        · simp only [Polynomial.coeff_C, hb, ↓reduceIte, Polynomial.coeff_zero]
          by_contra h
          have hw := hx b a h
          dsimp [w] at hw
          simp [hb] at hw
      · rintro ⟨c, rfl⟩ b a h
        by_cases hb : b = 0
        · subst hb
          by_cases ha : a = 0
          · subst ha
            simp [w]
          · simp [Polynomial.coeff_C, ha] at h
        · simp [Polynomial.coeff_C, hb] at h
    · intro i j x hx y hy b a h
      rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff] at h
      obtain ⟨⟨b1, b2⟩, hb, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Polynomial.coeff_mul] at h1
      obtain ⟨⟨a1, a2⟩, ha, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have hxb : (x.coeff b1).coeff a1 ≠ 0 := fun h0 => h2 (by simp [h0])
      have hyb : (y.coeff b2).coeff a2 ≠ 0 := fun h0 => h2 (by simp [h0])
      have h1' := hx b1 a1 hxb
      have h2' := hy b2 a2 hyb
      have hb' := Finset.mem_antidiagonal.mp hb
      have ha' := Finset.mem_antidiagonal.mp ha
      dsimp [w] at h1' h2' ⊢
      split_ifs at h1' h2' ⊢ <;> omega
    · intro j
      refine ⟨Polynomial.X * Polynomial.C (Polynomial.X ^ (j + 1)), ?_,
        ⟨Polynomial.C (Polynomial.X ^ (j + 1)), rfl⟩, ?_⟩
      · intro b a h
        cases b with
        | zero => simp at h
        | succ k =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_C] at h
          by_cases hk : k = 0
          · subst hk
            simp [w]
          · simp [hk] at h
      · intro x hx heq
        have hx' : x = Polynomial.C (Polynomial.X ^ (j + 1)) :=
          mul_left_cancel₀ Polynomial.X_ne_zero heq
        subst hx'
        have hw := hx 0 (j + 1) (by rw [Polynomial.coeff_C_zero, Polynomial.coeff_X_pow_self]; exact one_ne_zero)
        dsimp [w] at hw
        omega
