import OMAStatements.S_arxiv_2207_00802
import Mathlib

open Polynomial

theorem OMA.key (K : Type) [Field K] (S : Submodule K (Polynomial K))
    (hS : ∀ p ∈ S, p.divX ∈ S) (d : ℕ) :
    ∀ p ∈ S, p.natDegree = d → p ≠ 0 → ∀ q : K[X], q.natDegree ≤ d → q ∈ S := by
  induction d with
  | zero =>
    intro p hp hd hp0 q hq
    rw [eq_C_of_natDegree_eq_zero hd] at hp hp0
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq)]
    have hc : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [h, C_0])
    have : C (q.coeff 0) = (q.coeff 0 / p.coeff 0) • C (p.coeff 0) := by
      rw [smul_eq_C_mul, ← C_mul, div_mul_cancel₀ _ hc]
    rw [this]; exact S.smul_mem _ hp
  | succ d ih =>
    intro p hp hd hp0 q hq
    have h1 : p.divX ∈ S := hS p hp
    have h2 : p.divX.natDegree = d := by
      rw [natDegree_divX_eq_natDegree_tsub_one, hd]; simp
    have h3 : p.divX ≠ 0 := by
      intro h
      rw [divX_eq_zero_iff] at h
      have := congrArg natDegree h
      rw [natDegree_C, hd] at this
      exact Nat.succ_ne_zero _ this
    have IH := ih p.divX h1 h2 h3
    have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    set c := q.coeff (d+1) / p.leadingCoeff
    have hr : (q - c • p).natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_smul, smul_eq_mul]
      rcases Nat.lt_or_ge (d+1) N with h | h
      · have a := (natDegree_le_iff_coeff_eq_zero.mp hq) N h
        have b := (natDegree_le_iff_coeff_eq_zero.mp hd.le) N h
        rw [a, b]; ring
      · have hN' : N = d + 1 := by omega
        subst hN'
        have : p.coeff (d+1) = p.leadingCoeff := by rw [leadingCoeff, hd]
        rw [this]; simp only [c]; field_simp; ring
    have := S.add_mem (IH _ hr) (S.smul_mem c hp)
    simpa using this

theorem OMA.uniq (K : Type) [Field K] (a b : ℕ) (h : degreeLT K a = degreeLT K b) : a = b := by
  have H : ∀ a b : ℕ, degreeLT K a = degreeLT K b → a ≤ b := by
    intro a b h
    by_contra hc
    rw [not_le] at hc
    have : (X : K[X]) ^ b ∈ degreeLT K a := by
      rw [mem_degreeLT, degree_X_pow]; exact_mod_cast hc
    rw [h, mem_degreeLT, degree_X_pow] at this
    exact lt_irrefl _ (by exact_mod_cast this)
  exact le_antisymm (H a b h) (H b a h.symm)

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_00802.main:= by
  intro K _ n S hn hS
  classical
  have ex : ∃ m, S ≤ degreeLT K m := ⟨n, hn⟩
  have hle : Nat.find ex ≤ n := Nat.find_min' ex hn
  have hspec := Nat.find_spec ex
  have hEq : S = degreeLT K (Nat.find ex) := by
    apply le_antisymm hspec
    rcases h : Nat.find ex with _ | k
    · intro q hq
      rw [mem_degreeLT] at hq
      have : q = 0 := by
        ext m
        simpa using (degree_lt_iff_coeff_zero q 0).mp hq m (Nat.zero_le m)
      rw [this]; exact S.zero_mem
    · have hmin : ¬ S ≤ degreeLT K k := Nat.find_min ex (by omega)
      rw [h] at hspec
      obtain ⟨p, hp, hpk⟩ := Set.not_subset.mp hmin
      have hp1 := hspec hp
      rw [SetLike.mem_coe, mem_degreeLT] at hpk
      rw [mem_degreeLT] at hp1
      have hp0 : p ≠ 0 := by rintro rfl; simp at hpk
      have hd : p.natDegree = k := by
        rw [degree_eq_natDegree hp0] at hpk hp1
        norm_cast at hpk hp1
        omega
      intro q hq
      rw [mem_degreeLT] at hq
      apply OMA.key K S hS k p hp hd hp0 q
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      rw [degree_eq_natDegree hq0] at hq
      norm_cast at hq
      omega
  exact ⟨Nat.find ex, ⟨hle, hEq⟩, fun l hl => OMA.uniq K _ _ (hl.2.symm.trans hEq)⟩
