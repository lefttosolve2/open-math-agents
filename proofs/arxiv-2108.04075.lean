import OMAStatements.S_arxiv_2108_04075
import Mathlib

namespace OMA.Proof_arxiv_2108_04075

open BigOperators
open OMA.S_arxiv_2108_04075

private lemma quadratic_eq_loss {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (w : V × V → ℝ) (c : V → ℝ) (S : Finset V) :
    quadratic E w c S = loss E w c S := by
  unfold quadratic loss
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold bit
    by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [h1, h2]
  · have hsum : ∑ i : V, c i * bit S i = ∑ i : V, if i ∈ S then c i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold bit
      by_cases hi : i ∈ S <;> simp [hi]
    rw [hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma loss_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (w : V × V → ℝ) (c : V → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e) (hc : ∀ i, 0 ≤ c i) (S : Finset V) :
    0 ≤ loss E w c S := by
  unfold loss
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro e he
    exact hw e (Finset.mem_filter.mp he).1
  · exact Finset.sum_nonneg fun i _ => hc i

private lemma fixed_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (s : ℕ) (S : Finset V) : 0 ≤ fixed s S :=
  sq_nonneg _

private lemma fixed_eq_zero_iff {V : Type} [Fintype V] [DecidableEq V]
    (s : ℕ) (S : Finset V) : fixed s S = 0 ↔ S.card = s := by
  unfold fixed
  constructor
  · intro h
    have h0 : (S.card : ℤ) - (s : ℤ) = 0 := sq_eq_zero_iff.mp h
    omega
  · intro h
    simp [h]

private lemma one_le_fixed_of_ne {V : Type} [Fintype V] [DecidableEq V]
    {s : ℕ} {S : Finset V} (h : S.card ≠ s) : 1 ≤ fixed s S := by
  have hnn : 0 ≤ fixed s S := fixed_nonneg s S
  have hne : fixed s S ≠ 0 := fun h0 => h ((fixed_eq_zero_iff s S).mp h0)
  omega

private lemma oneHot_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset ℕ) (S : Finset V) (Y : Finset D) : 0 ≤ oneHot D S Y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma oneHot_eq_zero_iff {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset ℕ) (S : Finset V) (Y : Finset D) :
    oneHot D S Y = 0 ↔ ∃ k : D, Y = {k} ∧ k.val = S.card := by
  unfold oneHot
  constructor
  · intro h
    have h1 : (1 - (Y.card : ℤ)) ^ 2 = 0 := by nlinarith [sq_nonneg ((∑ k ∈ Y, ((k.val : ℕ) : ℤ)) - (S.card : ℤ))]
    have h2 : ((∑ k ∈ Y, ((k.val : ℕ) : ℤ)) - (S.card : ℤ)) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - (Y.card : ℤ))]
    have hcard_z : 1 - (Y.card : ℤ) = 0 := sq_eq_zero_iff.mp h1
    have hcard : Y.card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard with ⟨k, rfl⟩
    have hsum_z : (∑ x ∈ ({k} : Finset D), ((x.val : ℕ) : ℤ)) - (S.card : ℤ) = 0 :=
      sq_eq_zero_iff.mp h2
    simp only [Finset.sum_singleton] at hsum_z
    refine ⟨k, rfl, by omega⟩
  · rintro ⟨k, rfl, hk⟩
    simp [hk]

private lemma one_le_oneHot_of_ne {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset ℕ} {S : Finset V} {Y : Finset D} (h : oneHot D S Y ≠ 0) :
    1 ≤ oneHot D S Y := by
  have hnn : 0 ≤ oneHot D S Y := oneHot_nonneg D S Y
  omega

private theorem main_proof : type_of% @OMA.S_arxiv_2108_04075.main := by
  intro V _ _ E w c hw hc S₀ B hB
  have hB_pos : 0 < B := lt_of_le_of_lt (loss_nonneg E w c hw hc S₀) hB
  refine ⟨quadratic_eq_loss E w c, ?_, ?_⟩
  · intro s hS₀ S
    simp only [quadratic_eq_loss]
    constructor
    · intro hmin
      have hS_le_S₀ := hmin S₀
      have hfix0 : fixed s S₀ = 0 := (fixed_eq_zero_iff s S₀).mpr hS₀
      rw [hfix0, Int.cast_zero, mul_zero, add_zero] at hS_le_S₀
      have hcard : S.card = s := by
        by_contra hne
        have hge : (1 : ℝ) ≤ (fixed s S : ℝ) := by exact_mod_cast one_le_fixed_of_ne hne
        have hlossS : 0 ≤ loss E w c S := loss_nonneg E w c hw hc S
        nlinarith
      refine ⟨hcard, fun T hT => ?_⟩
      have hST := hmin T
      have hfixS : fixed s S = 0 := (fixed_eq_zero_iff s S).mpr hcard
      have hfixT : fixed s T = 0 := (fixed_eq_zero_iff s T).mpr hT
      rw [hfixS, hfixT, Int.cast_zero, mul_zero, add_zero, add_zero] at hST
      exact hST
    · rintro ⟨hcard, hopt⟩ T
      have hfixS : fixed s S = 0 := (fixed_eq_zero_iff s S).mpr hcard
      rw [hfixS, Int.cast_zero, mul_zero, add_zero]
      by_cases hT : T.card = s
      · have hfixT : fixed s T = 0 := (fixed_eq_zero_iff s T).mpr hT
        rw [hfixT, Int.cast_zero, mul_zero, add_zero]
        exact hopt T hT
      · have hge : (1 : ℝ) ≤ (fixed s T : ℝ) := by exact_mod_cast one_le_fixed_of_ne hT
        have hlossT : 0 ≤ loss E w c T := loss_nonneg E w c hw hc T
        have hS_le_S₀ : loss E w c S ≤ loss E w c S₀ := hopt S₀ hS₀
        nlinarith
  · intro D hS₀ S Y
    simp only [quadratic_eq_loss]
    let k₀ : D := ⟨S₀.card, hS₀⟩
    have hoh0 : oneHot D S₀ {k₀} = 0 :=
      (oneHot_eq_zero_iff D S₀ {k₀}).mpr ⟨k₀, rfl, rfl⟩
    constructor
    · intro hmin
      have hS_le_S₀ := hmin S₀ {k₀}
      rw [hoh0, Int.cast_zero, mul_zero, add_zero] at hS_le_S₀
      have hohS : oneHot D S Y = 0 := by
        by_contra hne
        have hge : (1 : ℝ) ≤ (oneHot D S Y : ℝ) := by exact_mod_cast one_le_oneHot_of_ne hne
        have hlossS : 0 ≤ loss E w c S := loss_nonneg E w c hw hc S
        nlinarith
      refine ⟨(oneHot_eq_zero_iff D S Y).mp hohS, fun T hT => ?_⟩
      let kT : D := ⟨T.card, hT⟩
      have hohT : oneHot D T {kT} = 0 :=
        (oneHot_eq_zero_iff D T {kT}).mpr ⟨kT, rfl, rfl⟩
      have hST := hmin T {kT}
      rw [hohS, hohT, Int.cast_zero, mul_zero, add_zero, add_zero] at hST
      exact hST
    · rintro ⟨hY, hopt⟩ T Z
      have hohS : oneHot D S Y = 0 := (oneHot_eq_zero_iff D S Y).mpr hY
      rw [hohS, Int.cast_zero, mul_zero, add_zero]
      by_cases hohT : oneHot D T Z = 0
      · rw [hohT, Int.cast_zero, mul_zero, add_zero]
        rcases (oneHot_eq_zero_iff D T Z).mp hohT with ⟨kT, _, hkT⟩
        have hTmem : T.card ∈ D := hkT ▸ kT.property
        exact hopt T hTmem
      · have hge : (1 : ℝ) ≤ (oneHot D T Z : ℝ) := by exact_mod_cast one_le_oneHot_of_ne hohT
        have hlossT : 0 ≤ loss E w c T := loss_nonneg E w c hw hc T
        have hS_le_S₀ : loss E w c S ≤ loss E w c S₀ := hopt S₀ hS₀
        nlinarith

end OMA.Proof_arxiv_2108_04075

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_04075.main :=
  OMA.Proof_arxiv_2108_04075.main_proof
