import OMAStatements.S_arxiv_1906_05614

open Filter
open scoped BigOperators Topology

namespace X1Rado

open OMA.S_arxiv_1906_05614

private abbrev noRows : Matrix (Fin 0) (Fin 2) ℤ := 0

private theorem emptyRank {α : Type} [Fintype α] (A : Matrix (Fin 0) α ℤ) :
    rationalRank A = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [rationalRank, Fintype.card_fin] using
    (Matrix.rank_le_card_height (A.map fun a : ℤ => (a : ℚ)))

private theorem noRowsRado : IsRadoMatrix noRows := by
  refine ⟨by decide, emptyRank _, ?_, ?_⟩
  · refine ⟨fun j => ⟨j.val+1, by omega⟩, ?_, fun i => Fin.elim0 i⟩
    intro x y h
    apply Fin.ext
    have h' := congrArg Subtype.val h
    simpa using h'
  · intro q hq color
    let z : PositiveNat := ⟨1, by decide⟩
    exact ⟨color z, fun _ => z, fun i => Fin.elim0 i, fun _ => rfl⟩

private theorem pairCard (W : Finset (Fin 2)) (h : 2 ≤ W.card) : W.card = 2 := by
  have h' := Finset.card_le_univ W
  simp only [Fintype.card_fin] at h'
  omega

private theorem projected (W : Finset (Fin 2)) :
    projectedDimension noRows W = (W.card : ℝ) := by
  simp [projectedDimension, emptyRank]

private theorem density_one : density noRows = 1 := by
  unfold density
  have hs : {v : ℝ | ∃ W : Finset (Fin 2), 2 ≤ W.card ∧
      v = ((W.card : ℝ) - 1) / (projectedDimension noRows W - 1)} = {1} := by
    ext v
    constructor
    · rintro ⟨W, hw, rfl⟩
      norm_num [projected, pairCard W hw]
    · intro hv
      have hv' : v = 1 := hv
      subst v
      exact ⟨Finset.univ, by decide, by norm_num [projected]⟩
  rw [hs, csSup_singleton]

private theorem asymmetric_one : asymmetricDensity noRows noRows = 1 := by
  unfold asymmetricDensity
  have hs : {v : ℝ | ∃ W : Finset (Fin 2), 2 ≤ W.card ∧
      v = (W.card : ℝ) / (projectedDimension noRows W - 1 + (density noRows)⁻¹)} = {1} := by
    ext v
    constructor
    · rintro ⟨W, hw, rfl⟩
      norm_num [projected, pairCard W hw, density_one]
    · intro hv
      have hv' : v = 1 := hv
      subst v
      exact ⟨Finset.univ, by decide, by norm_num [projected, density_one]⟩
  rw [hs, csSup_singleton]

private abbrev systems : Fin 2 → Matrix (Fin 0) (Fin 2) ℤ := fun _ => noRows

private theorem emptyFails (n : ℕ) :
    ¬ HasAsymmetricRadoProperty systems (∅ : Finset (Fin n)) := by
  intro h
  obtain ⟨i, x, _, _, _⟩ := h (fun _ => 0)
  exact Finset.notMem_empty _ (x 0).property

private theorem probability_bound (n : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    radoProbability systems n p ≤ 1 - (1-p)^n := by
  classical
  let mass := fun X : Finset (Fin n) => p^X.card * (1-p)^(n-X.card)
  let ok := fun X : Finset (Fin n) =>
    if HasAsymmetricRadoProperty systems X then mass X else 0
  have htotal : ∑ X, mass X = 1 := by
    simpa [mass] using Fintype.sum_pow_mul_eq_add_pow (Fin n) p (1-p)
  have each (X : Finset (Fin n)) : ok X ≤ mass X := by
    dsimp [ok]
    split_ifs
    · exact le_rfl
    · dsimp [mass]
      exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)
  have hpart := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset (Fin n))).erase ∅)
    (fun X _ => each X)
  have he : (∅ : Finset (Fin n)) ∈ Finset.univ := Finset.mem_univ _
  have allOk := Finset.sum_erase_add (Finset.univ : Finset (Finset (Fin n))) ok he
  have allMass := Finset.sum_erase_add (Finset.univ : Finset (Finset (Fin n))) mass he
  have hze : ok ∅ = 0 := by simp [ok, emptyFails]
  have hme : mass ∅ = (1-p)^n := by simp [mass]
  change (∑ X, ok X) ≤ _
  rw [hze] at allOk
  rw [hme, htotal] at allMass
  linarith

private noncomputable def sampleRate (D : ℝ) (hD : 0 < D) (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨D / ((n : ℝ) + D), div_nonneg hD.le (by positivity),
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private theorem empty_lower (D : ℝ) (hD : 0 < D) (n : ℕ) (hn : 0 < n) :
    Real.exp (-D) ≤ (1 - (sampleRate D hD n).val)^n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hex := Real.add_one_le_exp (D / (n : ℝ))
  have hp : (1 + D/(n:ℝ))^n ≤ (Real.exp (D/(n:ℝ)))^n :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [← Real.exp_nat_mul] at hp
  have hmul : (n:ℝ) * (D/(n:ℝ)) = D := by field_simp
  rw [hmul] at hp
  have eqn : 1 - (sampleRate D hD n).val = (1+D/(n:ℝ))⁻¹ := by
    dsimp [sampleRate]
    field_simp
    ring
  rw [eqn, inv_pow, Real.exp_neg]
  exact inv_anti₀ (by positivity) hp

end X1Rado

open X1Rado OMA.S_arxiv_1906_05614

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_05614.main) := by
  intro claim
  obtain ⟨c, C, hc, hC, h⟩ := claim 0 (fun _ => 0) (fun _ => 2) systems
    (fun _ => noRowsRado) (fun _ _ _ => le_rfl)
  have hpos : 0 < C := lt_trans hc hC
  let D := 2*C
  have hD : 0 < D := by dsimp [D]; positivity
  let p := sampleRate D hD
  have hthreshold : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-1 : ℝ) ≤ (p n).val := by
    obtain ⟨N, hN⟩ := exists_nat_ge D
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hDn : D ≤ (n:ℝ) := hN.trans (by exact_mod_cast (show N ≤ n by omega))
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    change C/(n:ℝ) ≤ D/((n:ℝ)+D)
    apply (div_le_div_iff₀ hn' (by positivity)).mpr
    dsimp [D] at *
    nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hDn)]
  have hup := (h p).1
  have hlim : Tendsto (fun n : ℕ => radoProbability systems n (p n).val) atTop (𝓝 1) := by
    apply hup
    simpa [systems, asymmetric_one] using hthreshold
  have hbound : ∀ᶠ n : ℕ in atTop,
      radoProbability systems n (p n).val ≤ 1 - Real.exp (-D) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (probability_bound n _ (p n).property.1 (p n).property.2).trans
      (sub_le_sub_left (empty_lower D hD n hn) 1)
  have hend := le_of_tendsto hlim hbound
  linarith [Real.exp_pos (-D)]
