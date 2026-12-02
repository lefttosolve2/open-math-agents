import OMAStatements.S_mo_161877
import Mathlib

open OMA.S_mo_161877

private lemma a5_pow4_imp_pow2 (σ : alternatingGroup (Fin 5)) (h4 : σ ^ 4 = 1) : σ ^ 2 = 1 := by
  by_contra h2
  have h2' : (σ.1 ^ 2 : Equiv.Perm (Fin 5)) ≠ 1 := fun h => h2 (Subtype.ext h)
  have h4' : (σ.1 ^ 4 : Equiv.Perm (Fin 5)) = 1 := congrArg Subtype.val h4
  have hex : ∃ x : Fin 5, σ.1 (σ.1 x) ≠ x := by
    by_contra hall
    push Not at hall
    apply h2'
    exact Equiv.ext fun x => by simpa [sq] using hall x
  obtain ⟨x0, hx02⟩ := hex
  set s : Equiv.Perm (Fin 5) := σ.1
  have hs4 : ∀ x, s (s (s (s x))) = x := fun x => by
    have := congrArg (fun f : Equiv.Perm (Fin 5) => f x) h4'
    simpa [pow_succ, pow_zero] using this
  set x1 : Fin 5 := s x0
  set x2 : Fin 5 := s x1
  set x3 : Fin 5 := s x2
  have hsx3 : s x3 = x0 := hs4 x0
  have h01 : x0 ≠ x1 := fun h => hx02 (by show x2 = x0; simp [x2, x1, ← h])
  have h12 : x1 ≠ x2 := fun h => h01 (s.injective h)
  have h23 : x2 ≠ x3 := fun h => h12 (s.injective h)
  have h02 : x0 ≠ x2 := hx02.symm
  have h13 : x1 ≠ x3 := fun h => h02 (s.injective h)
  have h03 : x0 ≠ x3 := fun h => h01 (by calc x0 = s x3 := hsx3.symm
    _ = s x0 := by rw [← h])
  let τ : Equiv.Perm (Fin 5) := Equiv.swap x0 x3 * Equiv.swap x0 x2 * Equiv.swap x0 x1
  have hst : s = τ := by
    apply Equiv.ext
    intro y
    by_cases hy0 : y = x0
    · subst hy0
      simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01.symm h12,
        Equiv.swap_apply_of_ne_of_ne h01.symm h13]
      rfl
    · by_cases hy1 : y = x1
      · subst hy1
        simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply,
          Equiv.swap_apply_right, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h02.symm h23]
        rfl
      · by_cases hy2 : y = x2
        · subst hy2
          simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm,
            Equiv.swap_apply_right, Equiv.swap_apply_left]
          rfl
        · by_cases hy3 : y = x3
          · subst hy3
            simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply,
              Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm,
              Equiv.swap_apply_of_ne_of_ne h03.symm h23.symm, Equiv.swap_apply_right]
            exact hsx3
          · have hsy : s y = y := by
              have hne0 : s y ≠ x0 := fun h => hy3 (s.injective (h.trans hsx3.symm))
              have hne1 : s y ≠ x1 := fun h => hy0 (s.injective h)
              have hne2 : s y ≠ x2 := fun h => hy1 (s.injective h)
              have hne3 : s y ≠ x3 := fun h => hy2 (s.injective h)
              have hcard : ({x0, x1, x2, x3} : Finset (Fin 5)).card = 4 := by
                simp [h01, h02, h03, h12, h13, h23]
              have hmem : ∀ z : Fin 5, z ∉ ({x0, x1, x2, x3} : Finset (Fin 5)) → z = y := by
                intro z hz
                by_contra hzy
                have hsub : (insert z (insert y ({x0, x1, x2, x3} : Finset (Fin 5)))).card ≤ 5 :=
                  (Finset.card_le_univ _).trans (by simp)
                have hy' : y ∉ ({x0, x1, x2, x3} : Finset (Fin 5)) := by
                  simp [hy0, hy1, hy2, hy3]
                have hz' : z ∉ insert y ({x0, x1, x2, x3} : Finset (Fin 5)) := by
                  simp [hzy, hz]
                rw [Finset.card_insert_of_notMem hz', Finset.card_insert_of_notMem hy', hcard] at hsub
                omega
              exact hmem (s y) (by simp [hne0, hne1, hne2, hne3])
            rw [hsy]
            simp only [τ, Equiv.Perm.coe_mul, Function.comp_apply,
              Equiv.swap_apply_of_ne_of_ne hy0 hy1,
              Equiv.swap_apply_of_ne_of_ne hy0 hy2,
              Equiv.swap_apply_of_ne_of_ne hy0 hy3]
  have hsign1 : Equiv.Perm.sign s = 1 := σ.2
  have hsign_neg : Equiv.Perm.sign s = -1 := by
    rw [hst]
    simp only [τ, map_mul, Equiv.Perm.sign_swap h03, Equiv.Perm.sign_swap h02,
      Equiv.Perm.sign_swap h01]
    norm_num
  rw [hsign1] at hsign_neg
  exact absurd hsign_neg (by decide)

private lemma c2_a5_pow4_imp_pow2
    (g : Multiplicative (ZMod 2) × alternatingGroup (Fin 5)) (h4 : g ^ 4 = 1) :
    g ^ 2 = 1 := by
  apply Prod.ext
  · change g.1 ^ 2 = 1
    rw [sq, ← ofAdd_toAdd g.1, ← ofAdd_add]
    have hadd : Multiplicative.toAdd g.1 + Multiplicative.toAdd g.1 = 0 :=
      CharTwo.add_self_eq_zero _
    rw [hadd, ofAdd_zero]
  · exact a5_pow4_imp_pow2 g.2 (congrArg Prod.snd h4)

theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hfinj⟩
  have hr4 : (DihedralGroup.r (1 : ZMod 4)) ^ 4 = 1 := by
    rw [DihedralGroup.r_one_pow]
    rfl
  have h4 : (f (DihedralGroup.r (1 : ZMod 4))) ^ 4 = 1 := by
    rw [← map_pow, hr4, map_one]
  have h2 : (f (DihedralGroup.r (1 : ZMod 4))) ^ 2 = 1 :=
    c2_a5_pow4_imp_pow2 _ h4
  rw [← map_pow, ← map_one f] at h2
  have hr2 : (DihedralGroup.r (1 : ZMod 4)) ^ 2 = 1 := hfinj h2
  rw [DihedralGroup.r_one_pow] at hr2
  have h20 : (2 : ZMod 4) = 0 := DihedralGroup.r.inj hr2
  exact absurd h20 (by decide)
