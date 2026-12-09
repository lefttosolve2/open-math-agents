import OMAStatements.S_mo_262174

open OMA.S_mo_262174
open Polynomial Filter Topology
open scoped Nat

namespace OMA.P_mo_262174

lemma gal_bound (p : Polynomial ℚ) : Nat.card p.Gal ≤ p.natDegree.factorial := by
  classical
  letI : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) :=
    ⟨SplittingField.splits p⟩
  calc
    Nat.card p.Gal ≤ Nat.card (Equiv.Perm (p.rootSet p.SplittingField)) :=
      Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p p.SplittingField)
    _ = (Nat.card (p.rootSet p.SplittingField)).factorial := Nat.card_perm
    _ ≤ p.natDegree.factorial := Nat.factorial_le (p.ncard_rootSet_le p.SplittingField)

lemma const_ne_zero {m N : ℕ} (hm : 2 ≤ m) (f : favorable m N) :
    (f : Polynomial ℤ).coeff 0 ≠ 0 := by
  classical
  obtain ⟨hmon, hdeg, hb, ⟨e⟩⟩ := f.property
  intro hz
  let p := (f : Polynomial ℤ).map (Int.castRingHom ℚ)
  have hpdeg : p.natDegree = m := (hmon.natDegree_map _).trans hdeg
  have hp0 : p.coeff 0 = 0 := by simp [p, hz]
  have hp : X * p.divX = p := by
    simpa [hp0] using X_mul_divX_add p
  have hc := Nat.card_le_card_of_injective _ (Gal.restrictProd_injective (X : Polynomial ℚ) p.divX)
  rw [hp, Nat.card_prod, (Nat.card_unique : Nat.card (X : Polynomial ℚ).Gal = 1), one_mul] at hc
  have he : Nat.card p.Gal = m.factorial := by
    calc
      Nat.card p.Gal = Nat.card (Equiv.Perm (Fin m)) := Nat.card_congr e.toEquiv
      _ = m.factorial := by rw [Nat.card_perm, Nat.card_fin]
  rw [he] at hc
  have hh := hc.trans (gal_bound p.divX)
  rw [natDegree_divX_eq_natDegree_tsub_one, hpdeg] at hh
  exact (not_lt_of_ge hh) (Nat.factorial_lt_of_lt (by omega) (by omega))

lemma bound (N m : ℕ) (hm : 2 ≤ m) :
    Nat.card (favorable m N) ≤ 2 * N * (2 * N + 1) ^ (m - 1) := by
  classical
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let t := s.erase 0
  have hs : s.card = 2 * N + 1 := by
    dsimp [s]
    rw [Int.card_Icc]
    omega
  have ht : t.card = 2 * N := by
    dsimp [t]
    rw [Finset.card_erase_of_mem, hs]
    · omega
    · simp [s]
  let F : favorable m N → t × (Fin (m - 1) → s) := fun f =>
    (⟨f.val.coeff 0, Finset.mem_erase.mpr
      ⟨const_ne_zero hm f, Finset.mem_Icc.mpr (abs_le.mp (f.property.2.2.1 0))⟩⟩,
    fun i => ⟨f.val.coeff (i.val + 1), Finset.mem_Icc.mpr
      (abs_le.mp (f.property.2.2.1 _))⟩)
  have hinj : Function.Injective F := by
    intro f g hfg
    apply Subtype.ext
    apply Polynomial.ext
    intro i
    obtain ⟨hfmon, hfdeg, _⟩ := f.property
    obtain ⟨hgmon, hgdeg, _⟩ := g.property
    by_cases h0 : i = 0
    · subst i
      exact congrArg (fun x : t × (Fin (m - 1) → s) => (x.1 : ℤ)) hfg
    by_cases hi : i < m
    · let j : Fin (m - 1) := ⟨i - 1, by omega⟩
      have hj : j.val + 1 = i := by dsimp [j]; omega
      have he := congrArg (fun x : t × (Fin (m - 1) → s) => (x.2 j : ℤ)) hfg
      change f.val.coeff (j.val + 1) = g.val.coeff (j.val + 1) at he
      simpa only [hj] using he
    by_cases he : i = m
    · subst i
      have hf1 : f.val.coeff m = 1 := by simpa only [hfdeg] using hfmon.coeff_natDegree
      have hg1 : g.val.coeff m = 1 := by simpa only [hgdeg] using hgmon.coeff_natDegree
      exact hf1.trans hg1.symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.val.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : g.val.natDegree < i)]
  calc
    Nat.card (favorable m N) ≤ Nat.card (t × (Fin (m - 1) → s)) :=
      Nat.card_le_card_of_injective F hinj
    _ = 2 * N * (2 * N + 1) ^ (m - 1) := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fin,
        Nat.card_eq_fintype_card (α := ↥t), Nat.card_eq_fintype_card (α := ↥s),
        Fintype.card_coe, Fintype.card_coe, ht, hs]

end OMA.P_mo_262174

theorem OMA.solution : type_of% @OMA.S_mo_262174.main := by
  intro N hN
  refine ⟨OMA.P_mo_262174.bound N, ?_⟩
  intro hlim
  have hpos : 0 < (2 * (N : ℝ) + 1) := by positivity
  have hb : ∀ᶠ m : ℕ in atTop,
      (Nat.card (favorable m N) : ℝ) / (2 * (N : ℝ) + 1) ^ m ≤
      (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hc := OMA.P_mo_262174.bound N m hm
    have hc' : (Nat.card (favorable m N) : ℝ) ≤
        2 * (N : ℝ) * (2 * (N : ℝ) + 1) ^ (m - 1) := by exact_mod_cast hc
    calc
      _ ≤ (2 * (N : ℝ) * (2 * (N : ℝ) + 1) ^ (m - 1)) /
          (2 * (N : ℝ) + 1) ^ m :=
        div_le_div_of_nonneg_right hc' (by positivity)
      _ = _ := by
        have hp : (2 * (N : ℝ) + 1) ^ m =
            (2 * (N : ℝ) + 1) ^ (m - 1) * (2 * (N : ℝ) + 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        rw [hp]
        field_simp
  have h := le_of_tendsto hlim hb
  have hh : (1 : ℝ) ≤ (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) := h
  rw [le_div_iff₀ hpos] at hh
  linarith
