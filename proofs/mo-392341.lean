import OMAStatements.S_mo_392341
import Mathlib

namespace Mo392341

open scoped BigOperators

theorem part1 (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hfeas : ∃ x : Fin n → ℤ, ∀ i, (∑ j, A i j * x j) ≤ b i) :
    ((∃ B : ℤ, ∀ (x : Fin n → ℤ), (∀ i, (∑ j, A i j * x j) ≤ b i) → ∀ j, |x j| ≤ B) ↔
        ¬ ∃ d : Fin n → ℤ, d ≠ 0 ∧ ∀ i, (∑ j, A i j * d j) ≤ 0) := by
  constructor
  · rintro ⟨B, hB⟩ ⟨d, hd0, hd⟩
    obtain ⟨x0, hx0⟩ := hfeas
    have hj : ∃ j, d j ≠ 0 := by
      by_contra hcon
      apply hd0
      funext j
      by_contra hne
      exact hcon ⟨j, hne⟩
    obtain ⟨j, hj⟩ := hj
    have hfe : ∀ t : ℤ, 0 ≤ t → ∀ i, (∑ j, A i j * (x0 j + t * d j)) ≤ b i := by
      intro t ht i
      have e : (∑ j, A i j * (x0 j + t * d j))
          = (∑ j, A i j * x0 j) + t * ∑ j, A i j * d j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e]
      have h1 := hx0 i
      have h2 := hd i
      nlinarith
    have ht : (0:ℤ) ≤ |B| + |x0 j| + 1 := by positivity
    have h1 : |x0 j + (|B| + |x0 j| + 1) * d j| ≤ B :=
      hB (fun l => x0 l + (|B| + |x0 j| + 1) * d l) (hfe (|B| + |x0 j| + 1) ht) j
    obtain ⟨h1a, h1b⟩ := abs_le.mp h1
    have h5 := le_abs_self B
    have h6 := le_abs_self (x0 j)
    have h7 := neg_abs_le (x0 j)
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have h8 : (|B| + |x0 j| + 1) * d j ≤ -(|B| + |x0 j| + 1) := by
        have h9 : d j ≤ -1 := by omega
        nlinarith
      linarith
    · have h8 : (|B| + |x0 j| + 1) ≤ (|B| + |x0 j| + 1) * d j := by
        have h9 : 1 ≤ d j := by omega
        nlinarith
      linarith
  · intro hno
    by_contra hunb
    apply hno
    have hinf : {x : Fin n → ℤ | ∀ i, (∑ j, A i j * x j) ≤ b i}.Infinite := by
      intro hfin
      apply hunb
      refine ⟨∑ x ∈ hfin.toFinset, ∑ j, |x j|, fun x hx j => ?_⟩
      have h1 : |x j| ≤ ∑ j, |x j| :=
        Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg (x j))
          (Finset.mem_univ j)
      have h2 : (∑ j, |x j|) ≤ ∑ x ∈ hfin.toFinset, ∑ j, |x j| :=
        Finset.single_le_sum (f := fun x : Fin n → ℤ => ∑ j, |x j|)
          (fun x _ => Finset.sum_nonneg (fun j _ => abs_nonneg (x j)))
          (hfin.mem_toFinset.mpr hx)
      exact h1.trans h2
    obtain ⟨e, he⟩ : ∃ e : ℕ → (Fin n → ℤ), Function.Injective e ∧
        ∀ k i, (∑ j, A i j * e k j) ≤ b i := by
      refine ⟨fun k => (hinf.natEmbedding _ k).1, ?_, fun k => (hinf.natEmbedding _ k).2⟩
      intro k l hkl
      exact (hinf.natEmbedding _).injective (Subtype.ext hkl)
    obtain ⟨heinj, hesol⟩ := he
    have hwqo : @WellQuasiOrdered (Fin m → ℕ) (· ≤ ·) := wellQuasiOrdered_le
    obtain ⟨p, q, hpq, hle⟩ := hwqo (fun k i => (b i - ∑ j, A i j * e k j).toNat)
    refine ⟨fun j => e q j - e p j, ?_, ?_⟩
    · intro h0
      have h1 : e q = e p := by
        funext j
        have h2 := congrFun h0 j
        simp only [Pi.zero_apply] at h2
        linarith
      have h3 := heinj h1
      omega
    · intro i
      have hp := hesol p i
      have hq := hesol q i
      have h1 : (b i - ∑ j, A i j * e p j).toNat ≤ (b i - ∑ j, A i j * e q j).toNat := hle i
      have e1 : (∑ j, A i j * (e q j - e p j))
          = (∑ j, A i j * e q j) - ∑ j, A i j * e p j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e1]
      have h2 : ((b i - ∑ j, A i j * e p j).toNat : ℤ)
          ≤ ((b i - ∑ j, A i j * e q j).toNat : ℤ) := Int.ofNat_le.mpr h1
      rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)] at h2
      linarith

theorem part2 (B : ℤ) : ∃ (A : Matrix (Fin 2) (Fin 1) ℤ) (b : Fin 2 → ℤ) (x : Fin 1 → ℤ),
    (∀ y, (∀ i, (∑ j, A i j * y j) ≤ b i) ↔ y = x) ∧ B < |x 0| := by
  refine ⟨!![1; -1], ![|B| + 1, -(|B| + 1)], fun _ => |B| + 1, ?_, ?_⟩
  · intro y
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp at h0 h1
      funext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      show y 0 = |B| + 1
      linarith
    · rintro rfl i
      fin_cases i <;> simp
  · have h := le_abs_self B
    have h2 : (0:ℤ) ≤ |B| + 1 := by positivity
    show B < |(|B| + 1)|
    rw [abs_of_nonneg h2]
    linarith

end Mo392341

theorem OMA.solution : type_of% @OMA.S_mo_392341.main := ⟨Mo392341.part1, Mo392341.part2⟩
