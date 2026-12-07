import OMAStatements.S_mo_207976
import Mathlib

open Metric Set Topology OMA.S_mo_207976
open scoped BigOperators Classical

noncomputable section

namespace Mo207976

private lemma fin_sum_sub {r : ℕ} (f : Fin (r + 1) → ℤ) :
    ∑ j : Fin r, (f j.succ - f j.castSucc) = f (Fin.last r) - f 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j => f j.castSucc)
    have h2 : ∑ i : Fin r, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ j : Fin r, (f j.succ.castSucc - f j.castSucc.castSucc) :=
      Finset.sum_congr rfl fun j _ => by rw [Fin.succ_castSucc]
    rw [h2, h1, Fin.castSucc_zero, show (Fin.last r).succ = Fin.last (r + 1) from rfl]
    ring

/-! ### Section 1. Orthant-Kuhn triangulation, Ky Fan parity, and Cubical Tucker's Lemma -/

/-- The finite grid `{-N, ..., N}^m`. -/
private def gridFinset (m : ℕ) (N : ℤ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-N) N

private lemma mem_gridFinset {m : ℕ} {N : ℤ} {v : Fin m → ℤ} :
    v ∈ gridFinset m N ↔ ∀ i, |v i| ≤ N := by
  simp only [gridFinset, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- `L¹` norm on `Fin m → ℤ`. -/
private def l1Norm {m : ℕ} (v : Fin m → ℤ) : ℤ := ∑ i, |v i|

/-- An orthant-Kuhn `r`-simplex in `{-N, ..., N}^m`: `r + 1` grid points in a common orthant and
unit box, totally ordered coordinatewise in absolute value. -/
private def IsKuhn (m : ℕ) (N : ℤ) (r : ℕ) (A : Finset (Fin m → ℤ)) : Prop :=
  A.card = r + 1 ∧
  (∀ u ∈ A, ∀ i, |u i| ≤ N) ∧
  (∀ u ∈ A, ∀ v ∈ A, ∀ i, 0 ≤ u i * v i) ∧
  (∀ u ∈ A, ∀ v ∈ A, ∀ i, |u i - v i| ≤ 1) ∧
  (∀ u ∈ A, ∀ v ∈ A, (∀ i, |u i| ≤ |v i|) ∨ (∀ i, |v i| ≤ |u i|))

/-- A boundary `(m - 1)`-simplex of `{-N, ..., N}^m`. -/
private def IsBdry (m : ℕ) (N : ℤ) (F : Finset (Fin m → ℤ)) : Prop :=
  IsKuhn m N (m - 1) F ∧ ∃ p : Fin m, (∀ w ∈ F, w p = N) ∨ (∀ w ∈ F, w p = -N)

private lemma isKuhn_subset {m : ℕ} {N : ℤ} {r s : ℕ} {A B : Finset (Fin m → ℤ)}
    (hA : IsKuhn m N r A) (hBA : B ⊆ A) (hcard : B.card = s + 1) :
    IsKuhn m N s B :=
  ⟨hcard, fun u hu => hA.2.1 u (hBA hu), fun u hu v hv => hA.2.2.1 u (hBA hu) v (hBA hv),
    fun u hu v hv => hA.2.2.2.1 u (hBA hu) v (hBA hv),
    fun u hu v hv => hA.2.2.2.2 u (hBA hu) v (hBA hv)⟩

private lemma abs_diff_eq_of_same_sign {a b : ℤ} (hs : 0 ≤ a * b) (hle : |a| ≤ |b|) (hd : |a - b| ≤ 1) :
    |b| - |a| = 0 ∨ |b| - |a| = 1 := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at hle ⊢
    rw [abs_le] at hd; omega
  · have : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hb.le
    have ha0 : a = 0 := by
      rcases mul_eq_zero.mp (le_antisymm this hs) with h | h; · exact h
      · omega
    subst ha0; simp only [abs_zero, sub_zero, zero_sub, abs_neg] at hd ⊢
    have := abs_nonneg b; omega
  · have : a * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le hb
    have hb0 : b = 0 := by
      rcases mul_eq_zero.mp (le_antisymm this hs) with h | h; · omega
      · exact h
    subst hb0; simp only [abs_zero] at hle; rw [abs_of_neg ha] at hle; omega
  · rw [abs_of_neg ha, abs_of_neg hb] at hle ⊢
    rw [abs_le] at hd; omega

private lemma eq_of_same_sign_abs_eq {a b : ℤ} (hs : 0 ≤ a * b) (heq : |a| = |b|) : a = b := by
  rcases abs_eq_abs.mp heq with h | h
  · exact h
  · subst h; nlinarith

private lemma isKuhn_l1_strict {m : ℕ} {N : ℤ} {r : ℕ} {A : Finset (Fin m → ℤ)} (hA : IsKuhn m N r A)
    {u v : Fin m → ℤ} (hu : u ∈ A) (hv : v ∈ A) (huv : ∀ i, |u i| ≤ |v i|) (hne : u ≠ v) :
    l1Norm u < l1Norm v := by
  have hex : ∃ i, |u i| < |v i| := by
    by_contra h; push Not at h
    exact hne (funext fun i => eq_of_same_sign_abs_eq (hA.2.2.1 u hu v hv i)
      (le_antisymm (huv i) (h i)))
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_lt_sum (fun i _ => huv i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

private lemma isKuhn_abs_le_of_l1_le {m : ℕ} {N : ℤ} {r : ℕ} {A : Finset (Fin m → ℤ)}
    (hA : IsKuhn m N r A) {u v : Fin m → ℤ} (hu : u ∈ A) (hv : v ∈ A)
    (hle : l1Norm u ≤ l1Norm v) : ∀ i, |u i| ≤ |v i| := by
  rcases hA.2.2.2.2 u hu v hv with h | h
  · exact h
  · by_cases heq : u = v
    · subst heq; exact fun _ => le_rfl
    · exact absurd (isKuhn_l1_strict hA hv hu h (Ne.symm heq)) (not_lt.mpr hle)

/-- Sorted enumeration `Fin (r + 1) → (Fin m → ℤ)` of an `IsKuhn m N r` simplex by `l1Norm`. -/
private lemma isKuhn_sorted {m : ℕ} {N : ℤ} : ∀ {r : ℕ} {A : Finset (Fin m → ℤ)}, IsKuhn m N r A →
    ∃ w : Fin (r + 1) → (Fin m → ℤ),
      Function.Injective w ∧
      (∀ j, w j ∈ A) ∧
      (∀ u ∈ A, ∃ j, w j = u) ∧
      (∀ j₁ j₂ : Fin (r + 1), j₁ ≤ j₂ → ∀ i, |w j₁ i| ≤ |w j₂ i|) ∧
      (∀ j₁ j₂ : Fin (r + 1), j₁ < j₂ → l1Norm (w j₁) < l1Norm (w j₂))
  | 0, A, hA => by
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hA.1
    refine ⟨fun _ => u, fun a b _ => Fin.ext (by omega),
      fun _ => Finset.mem_singleton_self u,
      fun v hv => ⟨0, (Finset.mem_singleton.mp hv).symm⟩,
      fun _ _ _ _ => le_rfl, fun a b h => absurd h (by omega)⟩
  | r + 1, A, hA => by
    -- Pick u_max ∈ A achieving maximum l1Norm!
    have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hA.1]; omega)
    obtain ⟨v_max, hvA, hvmax⟩ := A.exists_max_image l1Norm hAne
    let A' := A.erase v_max
    have hA' : IsKuhn m N r A' := isKuhn_subset hA (Finset.erase_subset v_max A)
      (by rw [Finset.card_erase_of_mem hvA, hA.1]; omega)
    obtain ⟨w', hw'inj, hw'mem, hw'surj, _, hw'l1⟩ := isKuhn_sorted hA'
    let w : Fin (r + 2) → (Fin m → ℤ) := Fin.snoc w' v_max
    have hmem : ∀ j, w j ∈ A := Fin.lastCases (by simpa [w] using hvA)
      (fun j => by simpa [w] using Finset.erase_subset v_max A (hw'mem j))
    have hlt_last : ∀ j : Fin (r + 1), l1Norm (w' j) < l1Norm v_max := fun j => by
      have hj := hw'mem j
      have hne : w' j ≠ v_max := (Finset.mem_erase.mp hj).1
      have hA_j := Finset.erase_subset v_max A hj
      exact isKuhn_l1_strict hA hA_j hvA
        (isKuhn_abs_le_of_l1_le hA hA_j hvA (hvmax (w' j) hA_j)) hne
    have hwl1 : ∀ j₁ j₂ : Fin (r + 2), j₁ < j₂ → l1Norm (w j₁) < l1Norm (w j₂) := by
      refine Fin.lastCases (fun j₂ h => absurd h (not_lt_of_ge (Fin.le_last j₂))) (fun j₁ => ?_)
      refine Fin.lastCases (fun _ => by simpa [w] using hlt_last j₁) (fun j₂ h => ?_)
      simpa [w] using hw'l1 j₁ j₂ (Fin.castSucc_lt_castSucc_iff.mp h)
    have hinj : Function.Injective w := fun a b he => by
      rcases lt_trichotomy a b with h | h | h
      · have := hwl1 a b h; rw [he] at this; omega
      · exact h
      · have := hwl1 b a h; rw [he] at this; omega
    have hsurj : ∀ u ∈ A, ∃ j, w j = u := fun u hu => by
      by_cases huv : u = v_max
      · exact ⟨Fin.last (r + 1), by simp [w, huv]⟩
      · obtain ⟨j, rfl⟩ := hw'surj u (Finset.mem_erase.mpr ⟨huv, hu⟩)
        exact ⟨j.castSucc, by simp [w]⟩
    refine ⟨w, hinj, hmem, hsurj, fun j₁ j₂ hle => ?_, hwl1⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact fun _ => le_rfl
    · exact isKuhn_abs_le_of_l1_le hA (hmem j₁) (hmem j₂) (hwl1 j₁ j₂ hlt).le

private lemma isKuhn_insert_iff {m : ℕ} {N : ℤ} {r : ℕ} {F : Finset (Fin m → ℤ)}
    (hF : IsKuhn m N r F) (u : Fin m → ℤ) :
    (u ∉ F ∧ IsKuhn m N (r + 1) (insert u F)) ↔
      u ∉ F ∧ (∀ i, |u i| ≤ N) ∧
      (∀ v ∈ F, ∀ i, 0 ≤ u i * v i) ∧
      (∀ v ∈ F, ∀ i, |u i - v i| ≤ 1) ∧
      (∀ v ∈ F, (∀ i, |u i| ≤ |v i|) ∨ (∀ i, |v i| ≤ |u i|)) := by
  constructor
  · rintro ⟨hnu, hK⟩
    refine ⟨hnu, hK.2.1 u (Finset.mem_insert_self u F),
      fun v hv => hK.2.2.1 u (Finset.mem_insert_self u F) v (Finset.mem_insert_of_mem hv),
      fun v hv => hK.2.2.2.1 u (Finset.mem_insert_self u F) v (Finset.mem_insert_of_mem hv),
      fun v hv => hK.2.2.2.2 u (Finset.mem_insert_self u F) v (Finset.mem_insert_of_mem hv)⟩
  · rintro ⟨hnu, hN, hs, hd, ho⟩
    refine ⟨hnu, by rw [Finset.card_insert_of_notMem hnu, hF.1], ?_, ?_, ?_, ?_⟩
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hN
      · exact hF.2.1 x hx
    · intro x hx y hy i
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact mul_self_nonneg _
      · exact hs y hy' i
      · rw [mul_comm]; exact hs x hx' i
      · exact hF.2.2.1 x hx' y hy' i
    · intro x hx y hy i
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp
      · exact hd y hy' i
      · rw [abs_sub_comm]; exact hd x hx' i
      · exact hF.2.2.2.1 x hx' y hy' i
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Or.inl fun _ => le_rfl
      · exact ho y hy'
      · exact (ho x hx').symm
      · exact hF.2.2.2.2 x hx' y hy'

/-- Extensions `u ∉ F` making `insert u F` an `IsKuhn (r + 1) N (r + 1)` simplex:
cardinality is `1` if `IsBdry (r + 1) N F`, and `2` otherwise. -/
private lemma card_kuhn_extensions {r : ℕ} {N : ℤ} (hN : 1 ≤ N) {F : Finset (Fin (r + 1) → ℤ)}
    (hF : IsKuhn (r + 1) N r F) :
    ((gridFinset (r + 1) N).filter fun u => u ∉ F ∧ IsKuhn (r + 1) N (r + 1) (insert u F)).card =
      if IsBdry (r + 1) N F then 1 else 2 := by
  classical
  let S := (gridFinset (r + 1) N).filter fun u => u ∉ F ∧ IsKuhn (r + 1) N (r + 1) (insert u F)
  have hmemS : ∀ u, u ∈ S ↔ u ∉ F ∧ (∀ i, |u i| ≤ N) ∧
      (∀ v ∈ F, ∀ i, 0 ≤ u i * v i) ∧
      (∀ v ∈ F, ∀ i, |u i - v i| ≤ 1) ∧
      (∀ v ∈ F, (∀ i, |u i| ≤ |v i|) ∨ (∀ i, |v i| ≤ |u i|)) := by
    intro u
    simp only [S, Finset.mem_filter, mem_gridFinset, isKuhn_insert_iff hF u]
    tauto
  obtain ⟨w, hwinj, hwmem, hwsurj, hwabs, hwl1⟩ := isKuhn_sorted hF
  let w0 := w 0
  let wr := w (Fin.last r)
  have h0_le : ∀ j, ∀ i, |w0 i| ≤ |w j i| := fun j => hwabs 0 j (Fin.zero_le j)
  have hle_r : ∀ j, ∀ i, |w j i| ≤ |wr i| := fun j => hwabs j (Fin.last r) (Fin.le_last j)
  have hdiff01 : ∀ i, |wr i| - |w0 i| = 0 ∨ |wr i| - |w0 i| = 1 := fun i =>
    abs_diff_eq_of_same_sign (hF.2.2.1 w0 (hwmem 0) wr (hwmem _) i)
      (h0_le (Fin.last r) i) (hF.2.2.2.1 w0 (hwmem 0) wr (hwmem _) i)
  have hdiff_le1 : ∀ i, |wr i| - |w0 i| ≤ 1 := fun i => by rcases hdiff01 i with h | h <;> omega
  have hdiff_nn : ∀ i, 0 ≤ |wr i| - |w0 i| := fun i => sub_nonneg.mpr (h0_le (Fin.last r) i)
  have htot_eq : l1Norm wr - l1Norm w0 = ∑ i, (|wr i| - |w0 i|) := by
    simp [l1Norm, Finset.sum_sub_distrib]
  have htot_ub : l1Norm wr - l1Norm w0 ≤ r + 1 := by
    rw [htot_eq]
    have := Finset.sum_le_sum (s := Finset.univ (α := Fin (r + 1))) (fun i _ => hdiff_le1 i)
    simpa using this
  have hstep_ge1 : ∀ j : Fin r, 1 ≤ l1Norm (w j.succ) - l1Norm (w j.castSucc) := fun j => by
    have := hwl1 j.castSucc j.succ j.castSucc_lt_succ; omega
  have htel : ∑ j : Fin r, (l1Norm (w j.succ) - l1Norm (w j.castSucc)) = l1Norm wr - l1Norm w0 :=
    fin_sum_sub (fun j => l1Norm (w j))
  have htot_lb : (r : ℤ) ≤ l1Norm wr - l1Norm w0 := by
    rw [← htel]
    have := Finset.sum_le_sum (s := Finset.univ (α := Fin r)) (fun j _ => hstep_ge1 j)
    simpa using this
  rcases (by omega : l1Norm wr - l1Norm w0 = r + 1 ∨ l1Norm wr - l1Norm w0 = r) with hcase1 | hcase2
  · -- Case 1: total jump r + 1. Every coordinate jumps by 1; not boundary; unique step of size 2.
    have hall1 : ∀ i, |wr i| - |w0 i| = 1 := by
      intro i; by_contra hne
      have h0 : |wr i| - |w0 i| = 0 := (hdiff01 i).resolve_right hne
      have hlt : ∑ k : Fin (r + 1), (|wr k| - |w0 k|) < ∑ _k : Fin (r + 1), (1 : ℤ) :=
        Finset.sum_lt_sum (fun k _ => hdiff_le1 k) ⟨i, Finset.mem_univ i, by omega⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
      omega
    have hnbdry : ¬IsBdry (r + 1) N F := by
      rintro ⟨_, p, hp | hp⟩
      · have h1 := hp w0 (hwmem 0); have h2 := hp wr (hwmem (Fin.last r))
        have := hall1 p; rw [h1, h2] at this; omega
      · have h1 := hp w0 (hwmem 0); have h2 := hp wr (hwmem (Fin.last r))
        have := hall1 p; rw [h1, h2] at this; omega
    rw [if_neg hnbdry]
    -- Find unique j₀ : Fin r with step = 2
    have hexj : ∃ j₀ : Fin r, l1Norm (w j₀.succ) - l1Norm (w j₀.castSucc) = 2 ∧
        ∀ j ≠ j₀, l1Norm (w j.succ) - l1Norm (w j.castSucc) = 1 := by
      have hsum1 : ∑ j : Fin r, (l1Norm (w j.succ) - l1Norm (w j.castSucc) - 1) = 1 := by
        have : ∑ j : Fin r, (l1Norm (w j.succ) - l1Norm (w j.castSucc) - 1) =
            (∑ j : Fin r, (l1Norm (w j.succ) - l1Norm (w j.castSucc))) - r := by
          simp [Finset.sum_sub_distrib]
        omega
      have hnn : ∀ j : Fin r, 0 ≤ l1Norm (w j.succ) - l1Norm (w j.castSucc) - 1 :=
        fun j => by have := hstep_ge1 j; omega
      obtain ⟨j₀, _, hj₀pos⟩ : ∃ j₀ ∈ (Finset.univ : Finset (Fin r)),
          0 < l1Norm (w j₀.succ) - l1Norm (w j₀.castSucc) - 1 := by
        by_contra h; push Not at h
        have := Finset.sum_eq_zero fun j hj => le_antisymm (h j hj) (hnn j)
        omega
      have hj₀le : l1Norm (w j₀.succ) - l1Norm (w j₀.castSucc) - 1 ≤ 1 := by
        have := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j₀); omega
      refine ⟨j₀, by omega, fun j hne => ?_⟩
      have h2 := Finset.add_sum_erase Finset.univ
        (fun k : Fin r => l1Norm (w k.succ) - l1Norm (w k.castSucc) - 1) (Finset.mem_univ j₀)
      have hle := Finset.single_le_sum (fun k _ => hnn k)
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      have := hnn j; omega
    obtain ⟨j₀, hj₀, hjother⟩ := hexj
    let a := w j₀.castSucc
    let b := w j₀.succ
    -- Find the two distinct coordinates p ≠ q where |b i| - |a i| = 1
    let D : Finset (Fin (r + 1)) := Finset.univ.filter fun i => |b i| - |a i| = 1
    have hab01 : ∀ i, |b i| - |a i| = 0 ∨ |b i| - |a i| = 1 := fun i =>
      abs_diff_eq_of_same_sign (hF.2.2.1 a (hwmem _) b (hwmem _) i)
        (hwabs j₀.castSucc j₀.succ j₀.castSucc_lt_succ.le i)
        (hF.2.2.2.1 a (hwmem _) b (hwmem _) i)
    have hDcard : D.card = 2 := by
      have : ∑ i : Fin (r + 1), (|b i| - |a i|) = D.card := by
        rw [← Finset.sum_filter_ne_zero]
        have hfeq : (Finset.univ.filter fun i => |b i| - |a i| ≠ 0) = D := by
          ext i; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hab01 i with h | h <;> omega
        rw [hfeq]
        have : ∑ i ∈ D, (|b i| - |a i|) = ∑ _i ∈ D, (1 : ℤ) :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        simp [this]
      have hba : l1Norm b - l1Norm a = ∑ i, (|b i| - |a i|) := by
        simp [l1Norm, Finset.sum_sub_distrib]
      have hj₀' : l1Norm b - l1Norm a = 2 := hj₀
      omega
    obtain ⟨p, q, hpq, hDeq⟩ := Finset.card_eq_two.mp hDcard
    have hab_eq : ∀ i, i ≠ p → i ≠ q → a i = b i := by
      intro i hip hiq
      have hnD : i ∉ D := by simp [hDeq, hip, hiq]
      have h1 : |b i| - |a i| ≠ 1 := by simpa [D] using hnD
      have h0 : |b i| - |a i| = 0 := (hab01 i).resolve_right h1
      exact eq_of_same_sign_abs_eq (hF.2.2.1 a (hwmem _) b (hwmem _) i) (by omega)
    have hp1 : |b p| - |a p| = 1 := (Finset.mem_filter.mp (by simp [hDeq] : p ∈ D)).2
    have hq1 : |b q| - |a q| = 1 := (Finset.mem_filter.mp (by simp [hDeq] : q ∈ D)).2
    let u₁ := Function.update a p (b p)
    let u₂ := Function.update a q (b q)
    have hu_ne : u₁ ≠ u₂ := by
      intro heq
      have := congrFun heq p
      simp only [u₁, u₂, Function.update_self, Function.update_of_ne hpq] at this
      rw [this] at hp1; omega
    have hSeq : S = {u₁, u₂} := by
      ext u; rw [hmemS, Finset.mem_insert, Finset.mem_singleton]
      have hmk : ∀ t : Fin (r + 1), |b t| - |a t| = 1 →
          let ut := Function.update a t (b t)
          ut ∉ F ∧ (∀ i, |ut i| ≤ N) ∧ (∀ v ∈ F, ∀ i, 0 ≤ ut i * v i) ∧
          (∀ v ∈ F, ∀ i, |ut i - v i| ≤ 1) ∧
          (∀ v ∈ F, (∀ i, |ut i| ≤ |v i|) ∨ (∀ i, |v i| ≤ |ut i|)) := by
        intro t ht ut
        have hut_l1 : l1Norm ut = l1Norm a + 1 := by
          unfold l1Norm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
          have h1 := Finset.add_sum_erase Finset.univ (fun i => |a i|) (Finset.mem_univ t)
          have h2 : ∑ i ∈ Finset.univ.erase t, |ut i| = ∑ i ∈ Finset.univ.erase t, |a i| :=
            Finset.sum_congr rfl fun i hi => by
              simp [ut, Function.update_of_ne (Finset.mem_erase.mp hi).1]
          simp only [ut, Function.update_self] at h2 ⊢; omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro hutF
          obtain ⟨k, hk⟩ := hwsurj ut hutF
          have hkl1 : l1Norm (w k) = l1Norm a + 1 := hk ▸ hut_l1
          rcases le_or_gt k j₀.castSucc with hle | hgt
          · rcases eq_or_lt_of_le hle with rfl | hlt
            · change l1Norm a = l1Norm a + 1 at hkl1; omega
            · have := hwl1 k j₀.castSucc hlt; change l1Norm (w k) < l1Norm a at this; omega
          · have hge : j₀.succ ≤ k := hgt
            rcases eq_or_lt_of_le hge with rfl | hlt
            · change l1Norm b = l1Norm a + 1 at hkl1; have : l1Norm b - l1Norm a = 2 := hj₀; omega
            · have := hwl1 j₀.succ k hlt; change l1Norm b < l1Norm (w k) at this; have : l1Norm b - l1Norm a = 2 := hj₀; omega
        · intro i; by_cases hit : i = t
          · subst hit; simpa [ut] using hF.2.1 b (hwmem _) i
          · simpa [ut, hit] using hF.2.1 a (hwmem _) i
        · intro v hv i; by_cases hit : i = t
          · subst hit; simpa [ut] using hF.2.2.1 b (hwmem _) v hv i
          · simpa [ut, hit] using hF.2.2.1 a (hwmem _) v hv i
        · intro v hv i; by_cases hit : i = t
          · subst hit; simpa [ut] using hF.2.2.2.1 b (hwmem _) v hv i
          · simpa [ut, hit] using hF.2.2.2.1 a (hwmem _) v hv i
        · intro v hv
          obtain ⟨k, rfl⟩ := hwsurj v hv
          rcases le_or_gt k j₀.castSucc with hle | hgt
          · refine Or.inr fun i => ?_
            by_cases hit : i = t
            · subst hit; simpa [ut] using hwabs k j₀.succ (hle.trans j₀.castSucc_lt_succ.le) i
            · simpa [ut, hit] using hwabs k j₀.castSucc hle i
          · have hge : j₀.succ ≤ k := hgt
            refine Or.inl fun i => ?_
            by_cases hit : i = t
            · subst hit; simpa [ut] using hwabs j₀.succ k hge i
            · simpa [ut, hit] using hwabs j₀.castSucc k (j₀.castSucc_lt_succ.le.trans hge) i
      constructor
      · rintro ⟨hnu, _, hs, hd, ho⟩
        -- u must satisfy |w0 i| ≤ |u i| ≤ |wr i| (else |u i - wr i| or |u i - w0 i| ≥ 2)
        have hge0 : ∀ i, |w0 i| ≤ |u i| := by
          rcases ho w0 (hwmem 0) with h | h
          · exfalso
            have hne : u ≠ w0 := fun e => hnu (e ▸ hwmem 0)
            have hex : ∃ i, |u i| < |w0 i| := by
              by_contra hc; push Not at hc
              exact hne (funext fun i => eq_of_same_sign_abs_eq (hs w0 (hwmem 0) i)
                (le_antisymm (h i) (hc i)))
            obtain ⟨i, hi⟩ := hex
            have h1 := hall1 i
            have h2 := abs_diff_eq_of_same_sign (hs wr (hwmem _) i)
              (le_trans (h i) (h0_le (Fin.last r) i)) (hd wr (hwmem _) i)
            omega
          · exact h
        have hler : ∀ i, |u i| ≤ |wr i| := by
          rcases ho wr (hwmem (Fin.last r)) with h | h
          · exact h
          · exfalso
            have hne : u ≠ wr := fun e => hnu (e ▸ hwmem _)
            have hex : ∃ i, |wr i| < |u i| := by
              by_contra hc; push Not at hc
              exact hne (funext fun i => eq_of_same_sign_abs_eq (hs wr (hwmem _) i)
                (le_antisymm (hc i) (h i)))
            obtain ⟨i, hi⟩ := hex
            have h1 := hall1 i
            have h2 := abs_diff_eq_of_same_sign (by rw [mul_comm]; exact hs w0 (hwmem 0) i)
              (hge0 i) (by rw [abs_sub_comm]; exact hd w0 (hwmem 0) i)
            omega
        have hul1_gt0 : l1Norm w0 < l1Norm u := by
          have hex : ∃ i, |w0 i| < |u i| := by
            by_contra hc; push Not at hc
            exact hnu ((funext fun i => eq_of_same_sign_abs_eq (hs w0 (hwmem 0) i)
              (le_antisymm (hc i) (hge0 i))) ▸ hwmem 0)
          obtain ⟨i, hi⟩ := hex
          exact Finset.sum_lt_sum (fun k _ => hge0 k) ⟨i, Finset.mem_univ i, hi⟩
        have hul1_ltr : l1Norm u < l1Norm wr := by
          have hex : ∃ i, |u i| < |wr i| := by
            by_contra hc; push Not at hc
            exact hnu ((funext fun i => eq_of_same_sign_abs_eq (hs wr (hwmem _) i)
              (le_antisymm (hler i) (hc i))) ▸ hwmem _)
          obtain ⟨i, hi⟩ := hex
          exact Finset.sum_lt_sum (fun k _ => hler k) ⟨i, Finset.mem_univ i, hi⟩
        -- Since distinct w k achieve every l1Norm in [l1Norm w0, l1Norm wr] except l1Norm a + 1:
        have hul1_ne : ∀ k : Fin (r + 1), l1Norm u ≠ l1Norm (w k) := by
          intro k heq
          rcases ho (w k) (hwmem k) with h | h
          · have : ∀ i, |u i| = |w k i| := fun i => by
              by_contra hne
              have := Finset.sum_lt_sum (fun t _ => h t)
                ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h i) hne⟩
              change l1Norm u < l1Norm (w k) at this; omega
            exact hnu ((funext fun i => eq_of_same_sign_abs_eq (hs (w k) (hwmem k) i) (this i)) ▸
              hwmem k)
          · have : ∀ i, |w k i| = |u i| := fun i => by
              by_contra hne
              have := Finset.sum_lt_sum (fun t _ => h t)
                ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h i) hne⟩
              change l1Norm (w k) < l1Norm u at this; omega
            exact hnu ((funext fun i => eq_of_same_sign_abs_eq (hs (w k) (hwmem k) i)
              (this i).symm) ▸ hwmem k)
        have hbetween : (∀ i, |a i| ≤ |u i|) ∧ (∀ i, |u i| ≤ |b i|) ∧ l1Norm u = l1Norm a + 1 := by
          -- Find largest k with l1Norm (w k) < l1Norm u
          let below := Finset.univ.filter fun k : Fin (r + 1) => l1Norm (w k) < l1Norm u
          have hbne : below.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hul1_gt0⟩⟩
          let k := below.max' hbne
          have hkl : l1Norm (w k) < l1Norm u := (Finset.mem_filter.mp (Finset.max'_mem below hbne)).2
          have hk_ne_last : k ≠ Fin.last r := fun e => by
            rw [e] at hkl; change l1Norm wr < l1Norm u at hkl; omega
          let k' : Fin r := ⟨k.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) (by
            intro e; exact hk_ne_last (Fin.ext e))⟩
          have hk_eq : k'.castSucc = k := Fin.ext rfl
          have hsucc_not : k'.succ ∉ below := fun hm =>
            not_lt.mpr (Finset.le_max' below k'.succ hm) (show k < k'.succ by rw [← hk_eq]; exact k'.castSucc_lt_succ)
          have hsucc_ge : l1Norm u ≤ l1Norm (w k'.succ) := by
            simpa [below] using hsucc_not
          have hsucc_gt : l1Norm u < l1Norm (w k'.succ) :=
            lt_of_le_of_ne hsucc_ge (hul1_ne k'.succ)
          have hk'eq : k' = j₀ := by
            by_contra hne
            have := hjother k' hne; rw [hk_eq] at this; omega
          subst hk'eq
          have ha_le : ∀ i, |a i| ≤ |u i| := by
            rcases ho a (hwmem _) with h | h
            · have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
              change l1Norm u ≤ l1Norm a at this
              have hkl' : l1Norm a < l1Norm u := by rw [← hk_eq] at hkl; exact hkl
              omega
            · exact h
          have hu_le : ∀ i, |u i| ≤ |b i| := by
            rcases ho b (hwmem _) with h | h
            · exact h
            · have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
              change l1Norm b ≤ l1Norm u at this
              have hsg : l1Norm u < l1Norm b := hsucc_gt
              omega
          exact ⟨ha_le, hu_le, by
            have hkl' : l1Norm a < l1Norm u := by rw [← hk_eq] at hkl; exact hkl
            have hsg : l1Norm u < l1Norm b := hsucc_gt
            have hj₀' : l1Norm b - l1Norm a = 2 := hj₀
            omega⟩
        obtain ⟨ha_le, hu_le, hul1⟩ := hbetween
        have hu_other : ∀ i, i ≠ p → i ≠ q → u i = a i := fun i hip hiq => by
          have hab := hab_eq i hip hiq
          have : |u i| = |a i| := le_antisymm (by rw [hab]; exact hu_le i) (ha_le i)
          exact eq_of_same_sign_abs_eq (hs a (hwmem _) i) this
        have hsum_pq : (|u p| - |a p|) + (|u q| - |a q|) = 1 := by
          have h1 : l1Norm u - l1Norm a = ∑ i, (|u i| - |a i|) := by
            simp [l1Norm, Finset.sum_sub_distrib]
          have h2 : ∑ i, (|u i| - |a i|) = ∑ i ∈ D, (|u i| - |a i|) := by
            symm; refine Finset.sum_subset (Finset.subset_univ D) fun i _ hi => ?_
            have hip : i ≠ p := fun e => hi (by simp [hDeq, e])
            have hiq : i ≠ q := fun e => hi (by simp [hDeq, e])
            rw [hu_other i hip hiq, sub_self]
          rw [hDeq, Finset.sum_pair hpq] at h2; omega
        have hbp := ha_le p; have hup := hu_le p; have hbq := ha_le q; have huq := hu_le q
        rcases (by omega : (|u p| = |b p| ∧ |u q| = |a q|) ∨ (|u p| = |a p| ∧ |u q| = |b q|))
          with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Or.inl (funext fun i => ?_)
          by_cases hip : i = p
          · subst hip; simp [u₁, eq_of_same_sign_abs_eq (hs b (hwmem _) i) h1]
          · simp only [u₁, Function.update_of_ne hip]
            by_cases hiq : i = q
            · subst hiq; exact eq_of_same_sign_abs_eq (hs a (hwmem _) i) h2
            · exact hu_other i hip hiq
        · refine Or.inr (funext fun i => ?_)
          by_cases hiq : i = q
          · subst hiq; simp [u₂, eq_of_same_sign_abs_eq (hs b (hwmem _) i) h2]
          · simp only [u₂, Function.update_of_ne hiq]
            by_cases hip : i = p
            · subst hip; exact eq_of_same_sign_abs_eq (hs a (hwmem _) i) h1
            · exact hu_other i hip hiq
      · rintro (rfl | rfl)
        · exact hmk p hp1
        · exact hmk q hq1
    change S.card = 2
    rw [hSeq, Finset.card_pair hu_ne]
  · -- Case 2: total jump r. Unique coordinate p with |wr p| = |w0 p| (constant c = w0 p on F).
    have hexp : ∃ p : Fin (r + 1), |wr p| - |w0 p| = 0 ∧
        ∀ i ≠ p, |wr i| - |w0 i| = 1 := by
      have hsum : ∑ i : Fin (r + 1), (1 - (|wr i| - |w0 i|)) = 1 := by
        have : ∑ i : Fin (r + 1), (1 - (|wr i| - |w0 i|)) =
            (r + 1 : ℤ) - ∑ i : Fin (r + 1), (|wr i| - |w0 i|) := by
          simp [Finset.sum_sub_distrib]
        omega
      have hnn : ∀ i, 0 ≤ 1 - (|wr i| - |w0 i|) := fun i => by have := hdiff_le1 i; omega
      obtain ⟨p, _, hp⟩ : ∃ p ∈ Finset.univ, 0 < 1 - (|wr p| - |w0 p|) := by
        by_contra hc; push Not at hc
        have := Finset.sum_eq_zero fun i hi => le_antisymm (hc i hi) (hnn i)
        omega
      have h0 : |wr p| - |w0 p| = 0 := by have := hdiff_nn p; omega
      refine ⟨p, h0, fun i hip => ?_⟩
      have h2 := Finset.add_sum_erase Finset.univ
        (fun k : Fin (r + 1) => 1 - (|wr k| - |w0 k|)) (Finset.mem_univ p)
      have hle := Finset.single_le_sum (fun k _ => hnn k)
        (Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩)
      have := hnn i; omega
    obtain ⟨p, hp0, hpother⟩ := hexp
    let c : ℤ := w0 p
    have hconst : ∀ v ∈ F, v p = c := by
      intro v hv; obtain ⟨k, rfl⟩ := hwsurj v hv
      have h1 : |c| ≤ |w k p| := h0_le k p; have h2 := hle_r k p; have h3 : |wr p| - |c| = 0 := hp0
      exact eq_of_same_sign_abs_eq (hF.2.2.1 (w k) (hwmem k) w0 (hwmem 0) p) (by omega)
    have hcN : |c| ≤ N := hF.2.1 w0 (hwmem 0) p
    have hbdry_iff : IsBdry (r + 1) N F ↔ |c| = N := by
      constructor
      · rintro ⟨_, q, hq | hq⟩
        · by_cases hqp : q = p
          · subst hqp; rw [show c = N from hq w0 (hwmem 0), abs_of_pos (by omega)]
          · have h1 := hq w0 (hwmem 0); have h2 := hq wr (hwmem _); have := hpother q hqp
            rw [h1, h2] at this; omega
        · by_cases hqp : q = p
          · subst hqp; rw [show c = -N from hq w0 (hwmem 0), abs_neg, abs_of_pos (by omega)]
          · have h1 := hq w0 (hwmem 0); have h2 := hq wr (hwmem _); have := hpother q hqp
            rw [h1, h2] at this; omega
      · intro habs
        refine ⟨hF, p, ?_⟩
        rcases eq_or_eq_neg_of_abs_eq habs with hce | hce
        · exact Or.inl fun v hv => (hconst v hv).trans hce
        · exact Or.inr fun v hv => (hconst v hv).trans hce
    have hall_step1 : ∀ j : Fin r, l1Norm (w j.succ) - l1Norm (w j.castSucc) = 1 := by
      intro j; by_contra hne
      have hgt : 1 < l1Norm (w j.succ) - l1Norm (w j.castSucc) :=
        lt_of_le_of_ne (hstep_ge1 j) (Ne.symm hne)
      have := Finset.sum_lt_sum (s := Finset.univ) (fun k _ => hstep_ge1 k)
        ⟨j, Finset.mem_univ j, hgt⟩
      simp only [htel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at this
      omega
    -- Every u ∈ S must be either update w0 p c' (with |c'| = |c| - 1, same sign) or
    -- update wr p c' (with |c'| = |c| + 1, same sign, |c'| ≤ N).
    have hchar : ∀ u, u ∈ S ↔
        (∃ d : ℤ, |d| ≤ N ∧ 0 ≤ d * c ∧ |d| = |c| - 1 ∧ u = Function.update w0 p d) ∨
        (∃ d : ℤ, |d| ≤ N ∧ 0 ≤ d * c ∧ |d| = |c| + 1 ∧ u = Function.update wr p d) := by
      intro u; rw [hmemS]
      constructor
      · rintro ⟨hnu, huN, hs, hd, ho⟩
        -- For every i ≠ p, |w0 i| ≤ |u i| ≤ |wr i|
        have hmid : ∀ i ≠ p, |w0 i| ≤ |u i| ∧ |u i| ≤ |wr i| := by
          intro i hip
          have h1 := hpother i hip
          constructor
          · by_contra hlt; push Not at hlt
            have := abs_diff_eq_of_same_sign (hs wr (hwmem _) i)
              (by omega) (hd wr (hwmem _) i)
            omega
          · by_contra hgt; push Not at hgt
            have := abs_diff_eq_of_same_sign (by rw [mul_comm]; exact hs w0 (hwmem 0) i)
              (by omega) (by rw [abs_sub_comm]; exact hd w0 (hwmem 0) i)
            omega
        have hup : |u p| = |c| - 1 ∨ |u p| = |c| ∨ |u p| = |c| + 1 := by
          have hsc : 0 ≤ u p * c := by simpa [c] using hs w0 (hwmem 0) p
          have hdc : |u p - c| ≤ 1 := by simpa [c] using hd w0 (hwmem 0) p
          rcases le_or_gt |u p| |c| with hle | hgt
          · rcases abs_diff_eq_of_same_sign hsc hle hdc with h | h <;> omega
          · rcases abs_diff_eq_of_same_sign (by rw [mul_comm]; exact hsc) hgt.le
              (by rw [abs_sub_comm]; exact hdc) with h | h <;> omega
        have hsc : 0 ≤ u p * c := by simpa [c] using hs w0 (hwmem 0) p
        rcases hup with hm1 | h0 | hp1
        · refine Or.inl ⟨u p, huN p, hsc, hm1, funext fun i => ?_⟩
          by_cases hip : i = p
          · subst hip; simp
          · simp only [Function.update_of_ne hip]
            rcases ho w0 (hwmem 0) with h | h
            · exact eq_of_same_sign_abs_eq (hs w0 (hwmem 0) i)
                (le_antisymm (h i) (hmid i hip).1)
            · have := h p; change |c| ≤ |u p| at this; omega
        · -- |u p| = |c| implies l1Norm w0 ≤ l1Norm u ≤ l1Norm wr, hitting some w k, contradiction!
          exfalso
          have hge0 : ∀ i, |w0 i| ≤ |u i| := fun i => by
            by_cases hip : i = p; · subst hip; change |c| ≤ |u i|; omega
            · exact (hmid i hip).1
          have hler : ∀ i, |u i| ≤ |wr i| := fun i => by
            by_cases hip : i = p
            · subst hip; rw [show wr i = c from hconst wr (hwmem _)]; omega
            · exact (hmid i hip).2
          have hl0 : l1Norm w0 ≤ l1Norm u := Finset.sum_le_sum fun i _ => hge0 i
          have hlr : l1Norm u ≤ l1Norm wr := Finset.sum_le_sum fun i _ => hler i
          have hwk : ∀ j : Fin (r + 1), l1Norm (w j) = l1Norm w0 + j.1 := by
            intro j; obtain ⟨jv, hjv⟩ := j
            induction jv with
            | zero => simp [w0]
            | succ t ih =>
              have ht := hall_step1 ⟨t, by omega⟩
              have iht := ih (by omega)
              have ht' : l1Norm (w ⟨t + 1, hjv⟩) - l1Norm (w ⟨t, by omega⟩) = 1 := ht
              have hcast : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := by push_cast; rfl
              change l1Norm (w ⟨t + 1, hjv⟩) = l1Norm w0 + ((t + 1 : ℕ) : ℤ)
              change l1Norm (w ⟨t, by omega⟩) = l1Norm w0 + (t : ℤ) at iht
              omega
          let idx : ℕ := (l1Norm u - l1Norm w0).toNat
          have hidx_eq : (idx : ℤ) = l1Norm u - l1Norm w0 := Int.toNat_of_nonneg (by omega)
          have hidx : idx < r + 1 := by
            have : (idx : ℤ) < (r : ℤ) + 1 := by omega
            omega
          let k : Fin (r + 1) := ⟨idx, hidx⟩
          have heql1 : l1Norm u = l1Norm (w k) := by rw [hwk k]; change l1Norm u = l1Norm w0 + (idx : ℤ); omega
          rcases ho (w k) (hwmem k) with h | h
          · have hall : ∀ i, |u i| = |w k i| := fun i => by
              by_contra hne
              have := Finset.sum_lt_sum (fun t _ => h t)
                ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h i) hne⟩
              change l1Norm u < l1Norm (w k) at this; omega
            exact hnu ((funext fun i => eq_of_same_sign_abs_eq (hs (w k) (hwmem k) i) (hall i)) ▸
              hwmem k)
          · have hall : ∀ i, |w k i| = |u i| := fun i => by
              by_contra hne
              have := Finset.sum_lt_sum (fun t _ => h t)
                ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h i) hne⟩
              change l1Norm (w k) < l1Norm u at this; omega
            exact hnu ((funext fun i => eq_of_same_sign_abs_eq (hs (w k) (hwmem k) i)
              (hall i).symm) ▸ hwmem k)
        · refine Or.inr ⟨u p, huN p, hsc, hp1, funext fun i => ?_⟩
          by_cases hip : i = p
          · subst hip; simp
          · simp only [Function.update_of_ne hip]
            rcases ho wr (hwmem _) with h | h
            · have := h p; rw [show wr p = c from hconst wr (hwmem _)] at this; omega
            · exact eq_of_same_sign_abs_eq (hs wr (hwmem _) i)
                (le_antisymm (hmid i hip).2 (h i))
      · have hdc_le : ∀ d : ℤ, 0 ≤ d * c → (|d| = |c| - 1 ∨ |d| = |c| + 1) → |d - c| ≤ 1 := by
          intro d hsc hdm
          rcases le_or_gt 0 d with hd0 | hd0 <;> rcases le_or_gt 0 c with hc0 | hc0
          · rw [abs_of_nonneg hd0, abs_of_nonneg hc0] at hdm; rw [abs_le]; omega
          · have : d = 0 := by nlinarith
            subst this; simp only [abs_zero, zero_sub, abs_neg] at hdm ⊢
            have := abs_nonneg c; omega
          · have hc0' : c = 0 := by nlinarith
            rw [hc0'] at hdm ⊢; simp only [abs_zero, sub_zero] at hdm ⊢
            rcases hdm with h | h <;> omega
          · rw [abs_of_neg hd0, abs_of_neg hc0] at hdm; rw [abs_le]; omega
        rintro (⟨d, hdN, hsc, hdm, rfl⟩ | ⟨d, hdN, hsc, hdm, rfl⟩)
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro hmem; have := hconst _ hmem; simp only [Function.update_self] at this
            rw [this] at hdm; omega
          · intro i; by_cases hip : i = p
            · subst hip; simpa using hdN
            · simpa [hip] using hF.2.1 w0 (hwmem 0) i
          · intro v hv i; by_cases hip : i = p
            · subst hip; simpa [hconst v hv] using hsc
            · simpa [hip] using hF.2.2.1 w0 (hwmem 0) v hv i
          · intro v hv i; by_cases hip : i = p
            · subst hip; simpa [hconst v hv] using hdc_le d hsc (Or.inl hdm)
            · simpa [hip] using hF.2.2.2.1 w0 (hwmem 0) v hv i
          · intro v hv; obtain ⟨k, rfl⟩ := hwsurj v hv
            refine Or.inl fun i => ?_
            by_cases hip : i = p
            · subst hip; simp only [Function.update_self, hconst (w k) (hwmem k)]; omega
            · simpa [hip] using h0_le k i
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro hmem; have := hconst _ hmem; simp only [Function.update_self] at this
            rw [this] at hdm; omega
          · intro i; by_cases hip : i = p
            · subst hip; simpa using hdN
            · simpa [hip] using hF.2.1 wr (hwmem _) i
          · intro v hv i; by_cases hip : i = p
            · subst hip; simpa [hconst v hv] using hsc
            · simpa [hip] using hF.2.2.1 wr (hwmem _) v hv i
          · intro v hv i; by_cases hip : i = p
            · subst hip; simpa [hconst v hv] using hdc_le d hsc (Or.inr hdm)
            · simpa [hip] using hF.2.2.2.1 wr (hwmem _) v hv i
          · intro v hv; obtain ⟨k, rfl⟩ := hwsurj v hv
            refine Or.inr fun i => ?_
            by_cases hip : i = p
            · subst hip; simp only [Function.update_self, hconst (w k) (hwmem k)]; omega
            · simpa [hip] using hle_r k i
    by_cases hbd : |c| = N
    · rw [if_pos (hbdry_iff.mpr hbd)]
      let d₀ : ℤ := if 0 < c then c - 1 else c + 1
      have hSeq : S = {Function.update w0 p d₀} := by
        ext u; rw [hchar, Finset.mem_singleton]
        constructor
        · rintro (⟨d, _, hsc, hdm, rfl⟩ | ⟨d, hdN, _, hdm, rfl⟩)
          · congr 1
            rcases lt_or_ge 0 c with hcpos | hcneg
            · have : c = N := by rw [abs_of_pos hcpos] at hbd; exact hbd
              have hdnn : 0 ≤ d := by nlinarith
              rw [abs_of_nonneg hdnn, abs_of_pos hcpos] at hdm
              simp [d₀, hcpos]; omega
            · have hcneg' : c < 0 := by
                rcases eq_or_lt_of_le hcneg with hc0 | h; · rw [hc0] at hbd; simp at hbd; omega
                · exact h
              have hdnp : d ≤ 0 := by nlinarith
              rw [abs_of_nonpos hdnp, abs_of_neg hcneg'] at hdm
              simp [d₀, not_lt.mpr hcneg]; omega
          · omega
        · rintro rfl; refine Or.inl ⟨d₀, ?_, ?_, ?_, rfl⟩
          · rcases lt_or_ge 0 c with hc | hc
            · simp only [d₀, if_pos hc]; rw [abs_of_pos hc] at hbd; rw [abs_le]; omega
            · simp only [d₀, if_neg (not_lt.mpr hc)]
              have : c = -N := by
                rcases eq_or_eq_neg_of_abs_eq hbd with h | h <;> omega
              rw [abs_le]; omega
          · rcases lt_or_ge 0 c with hc | hc
            · simp only [d₀, if_pos hc]; exact mul_nonneg (by omega) hc.le
            · simp only [d₀, if_neg (not_lt.mpr hc)]
              have : c = -N := by rcases eq_or_eq_neg_of_abs_eq hbd with h | h <;> omega
              exact mul_nonneg_of_nonpos_of_nonpos (by omega) hc
          · rcases lt_or_ge 0 c with hc | hc
            · simp only [d₀, if_pos hc]; rw [abs_of_nonneg (by omega), abs_of_pos hc]
            · simp only [d₀, if_neg (not_lt.mpr hc)]
              have : c = -N := by rcases eq_or_eq_neg_of_abs_eq hbd with h | h <;> omega
              rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]; omega
      change S.card = 1; rw [hSeq, Finset.card_singleton]
    · rw [if_neg (mt hbdry_iff.mp hbd)]
      have hclt : |c| < N := lt_of_le_of_ne hcN hbd
      rcases lt_trichotomy c 0 with hcneg | hczero | hcpos
      · have hSeq : S = {Function.update w0 p (c + 1), Function.update wr p (c - 1)} := by
          ext u; rw [hchar, Finset.mem_insert, Finset.mem_singleton]
          have hc1 : |c + 1| = |c| - 1 := by rw [abs_of_nonpos (by omega), abs_of_neg hcneg]; omega
          have hc2 : |c - 1| = |c| + 1 := by rw [abs_of_neg (by omega), abs_of_neg hcneg]; omega
          constructor
          · rintro (⟨d, _, hsc, hdm, rfl⟩ | ⟨d, _, hsc, hdm, rfl⟩)
            · left; congr 1; have : d ≤ 0 := by nlinarith
              rw [abs_of_nonpos this, abs_of_neg hcneg] at hdm; omega
            · right; congr 1; have : d ≤ 0 := by nlinarith
              rw [abs_of_nonpos this, abs_of_neg hcneg] at hdm; omega
          · rintro (rfl | rfl)
            · exact Or.inl ⟨c + 1, by omega, mul_nonneg_of_nonpos_of_nonpos (by omega) hcneg.le,
                hc1, rfl⟩
            · exact Or.inr ⟨c - 1, by omega, mul_nonneg_of_nonpos_of_nonpos (by omega) hcneg.le,
                hc2, rfl⟩
        have hne : Function.update w0 p (c + 1) ≠ Function.update wr p (c - 1) := fun e => by
          have := congrFun e p; simp at this; omega
        change S.card = 2; rw [hSeq, Finset.card_pair hne]
      · have hSeq : S = {Function.update wr p 1, Function.update wr p (-1)} := by
          ext u; rw [hchar, Finset.mem_insert, Finset.mem_singleton]
          simp only [hczero]
          constructor
          · rintro (⟨d, _, _, hdm, rfl⟩ | ⟨d, _, _, hdm, rfl⟩)
            · simp at hdm; linarith [abs_nonneg d]
            · simp only [abs_zero, zero_add] at hdm
              rcases eq_or_eq_neg_of_abs_eq hdm with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact Or.inr ⟨1, by simpa using hN, by simp, by simp, rfl⟩
            · exact Or.inr ⟨-1, by simpa using hN, by simp, by simp, rfl⟩
        have hne : Function.update wr p 1 ≠ Function.update wr p (-1) := fun e => by
          have := congrFun e p; simp at this
        change S.card = 2; rw [hSeq, Finset.card_pair hne]
      · have hSeq : S = {Function.update w0 p (c - 1), Function.update wr p (c + 1)} := by
          ext u; rw [hchar, Finset.mem_insert, Finset.mem_singleton]
          have hc1 : |c - 1| = |c| - 1 := by rw [abs_of_nonneg (by omega), abs_of_pos hcpos]
          have hc2 : |c + 1| = |c| + 1 := by rw [abs_of_pos (by omega), abs_of_pos hcpos]
          constructor
          · rintro (⟨d, _, hsc, hdm, rfl⟩ | ⟨d, _, hsc, hdm, rfl⟩)
            · left; congr 1; have : 0 ≤ d := by nlinarith
              rw [abs_of_nonneg this, abs_of_pos hcpos] at hdm; omega
            · right; congr 1; have : 0 ≤ d := by nlinarith
              rw [abs_of_nonneg this, abs_of_pos hcpos] at hdm; omega
          · rintro (rfl | rfl)
            · exact Or.inl ⟨c - 1, by omega, mul_nonneg (by omega) hcpos.le, hc1, rfl⟩
            · exact Or.inr ⟨c + 1, by omega, mul_nonneg (by omega) hcpos.le, hc2, rfl⟩
        have hne : Function.update w0 p (c - 1) ≠ Function.update wr p (c + 1) := fun e => by
          have := congrFun e p; simp at this; omega
        change S.card = 2; rw [hSeq, Finset.card_pair hne]

/-- Upper-hemisphere extension lemma: for a `(k + 1)`-vertex `IsKuhn (k + 2) N k` simplex `E`
lying in the upper boundary `{0 ≤ w (last (k + 1))}` with some coordinate constant `±N`, the number
of upper-boundary `(k + 1)`-simplices `F = insert u E` is `1` if `E` is on the equator
`∀ w ∈ E, w (last (k + 1)) = 0` and `2` otherwise. -/
private lemma isBdry_unique_face {r : ℕ} {N : ℤ} {F : Finset (Fin (r + 1) → ℤ)}
    (hF : IsBdry (r + 1) N F) :
    ∃! p : Fin (r + 1), (∀ w ∈ F, w p = N) ∨ (∀ w ∈ F, w p = -N) := by
  obtain ⟨hK, p, hp⟩ := hF
  refine ⟨p, hp, fun q hq => ?_⟩
  by_contra hqp
  obtain ⟨w, _, hwmem, _, hwabs, hwl1⟩ := isKuhn_sorted hK
  have hdiff_le1 : ∀ i, |w (Fin.last r) i| - |w 0 i| ≤ 1 := fun i => by
    rcases abs_diff_eq_of_same_sign (hK.2.2.1 (w 0) (hwmem 0) (w (Fin.last r)) (hwmem _) i)
      (hwabs 0 (Fin.last r) (Fin.zero_le _) i)
      (hK.2.2.2.1 (w 0) (hwmem 0) (w (Fin.last r)) (hwmem _) i) with h | h <;> omega
  have hp0 : |w (Fin.last r) p| - |w 0 p| = 0 := by
    rcases hp with h | h <;> simp [h (w 0) (hwmem 0), h (w (Fin.last r)) (hwmem _)]
  have hq0 : |w (Fin.last r) q| - |w 0 q| = 0 := by
    rcases hq with h | h <;> simp [h (w 0) (hwmem 0), h (w (Fin.last r)) (hwmem _)]
  have hub : l1Norm (w (Fin.last r)) - l1Norm (w 0) ≤ r - 1 := by
    have h1 : l1Norm (w (Fin.last r)) - l1Norm (w 0) =
        ∑ i, (|w (Fin.last r) i| - |w 0 i|) := by simp [l1Norm, Finset.sum_sub_distrib]
    have h2 := Finset.add_sum_erase Finset.univ
      (fun i => |w (Fin.last r) i| - |w 0 i|) (Finset.mem_univ p)
    have h3 := Finset.add_sum_erase (Finset.univ.erase p)
      (fun i => |w (Fin.last r) i| - |w 0 i|) (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩)
    have h4 := Finset.sum_le_sum (s := (Finset.univ.erase p).erase q) (fun i _ => hdiff_le1 i)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h4
    have hcard : ((Finset.univ.erase p).erase q).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩),
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
      omega
    omega
  have htel : ∑ j : Fin r, (l1Norm (w j.succ) - l1Norm (w j.castSucc)) =
      l1Norm (w (Fin.last r)) - l1Norm (w 0) := fin_sum_sub (fun j => l1Norm (w j))
  have hlb : (r : ℤ) ≤ l1Norm (w (Fin.last r)) - l1Norm (w 0) := by
    rw [← htel]
    have := Finset.sum_le_sum (s := Finset.univ (α := Fin r)) fun j _ =>
      (by have := hwl1 j.castSucc j.succ j.castSucc_lt_succ; omega :
        (1 : ℤ) ≤ l1Norm (w j.succ) - l1Norm (w j.castSucc))
    simpa using this
  have hrpos : 1 ≤ r := by
    by_contra h0; have : r = 0 := by omega
    subst this; exact hqp (Fin.ext (by omega))
  omega

/-- Delete coordinate `p` from a vector `Fin (k + 1) → ℤ`. -/
private def dropIdx {k : ℕ} (p : Fin (k + 1)) (v : Fin (k + 1) → ℤ) : Fin k → ℤ :=
  v ∘ p.succAbove

/-- Insert constant `c` at coordinate `p` into a vector `Fin k → ℤ`. -/
private def insIdx {k : ℕ} (p : Fin (k + 1)) (c : ℤ) (v : Fin k → ℤ) : Fin (k + 1) → ℤ :=
  p.insertNth c v

private lemma dropIdx_insIdx {k : ℕ} (p : Fin (k + 1)) (c : ℤ) (v : Fin k → ℤ) :
    dropIdx p (insIdx p c v) = v := by
  funext i; simp [dropIdx, insIdx]

private lemma insIdx_dropIdx {k : ℕ} (p : Fin (k + 1)) {w : Fin (k + 1) → ℤ} {c : ℤ} (hw : w p = c) :
    insIdx p c (dropIdx p w) = w := by
  funext i
  exact p.succAboveCases (by simp [insIdx, hw]) (fun j => by simp [insIdx, dropIdx]) i

private lemma isKuhn_insIdx_iff {k r : ℕ} {N c : ℤ} (hc : |c| ≤ N) (p : Fin (k + 1))
    (A : Finset (Fin k → ℤ)) :
    IsKuhn (k + 1) N r (A.image (insIdx p c)) ↔ IsKuhn k N r A := by
  have hinj : Function.Injective (insIdx p c) := fun u v h => by
    have := congrArg (dropIdx p) h; simpa [dropIdx_insIdx] using this
  simp only [IsKuhn, Finset.card_image_of_injective A hinj, Finset.forall_mem_image]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  · refine ⟨fun u hu i => by simpa [insIdx] using h1 hu (p.succAbove i),
      fun u hu v hv i => by simpa [insIdx] using h2 hu hv (p.succAbove i),
      fun u hu v hv i => by simpa [insIdx] using h3 hu hv (p.succAbove i),
      fun u hu v hv => (h4 hu hv).imp
        (fun h i => by simpa [insIdx] using h (p.succAbove i))
        (fun h i => by simpa [insIdx] using h (p.succAbove i))⟩
  · refine ⟨fun u hu => p.succAboveCases (by simpa [insIdx] using hc) (fun i => by simpa [insIdx] using h1 u hu i),
      fun u hu v hv => p.succAboveCases (by simp [insIdx, mul_self_nonneg])
        (fun i => by simpa [insIdx] using h2 u hu v hv i),
      fun u hu v hv => p.succAboveCases (by simp [insIdx])
        (fun i => by simpa [insIdx] using h3 u hu v hv i),
      fun u hu v hv => (h4 u hu v hv).imp
        (fun h => p.succAboveCases (by simp [insIdx]) (fun i => by simpa [insIdx] using h i))
        (fun h => p.succAboveCases (by simp [insIdx]) (fun i => by simpa [insIdx] using h i))⟩

/-- Predicate for upper-hemisphere boundary `(r + 1)`-simplices in `{-N, ..., N}^{r + 2}`. -/
private def IsUpperBdry (r : ℕ) (N : ℤ) (F : Finset (Fin (r + 2) → ℤ)) : Prop :=
  IsBdry (r + 2) N F ∧ ∀ w ∈ F, 0 ≤ w (Fin.last (r + 1))

private lemma card_upperBdry_extensions {r : ℕ} {N : ℤ} (hN : 1 ≤ N)
    {E : Finset (Fin (r + 2) → ℤ)} (hE : IsKuhn (r + 2) N r E)
    (hface : ∃ p : Fin (r + 2), (∀ w ∈ E, w p = N) ∨ (∀ w ∈ E, w p = -N))
    (hup : ∀ w ∈ E, 0 ≤ w (Fin.last (r + 1))) :
    ((gridFinset (r + 2) N).filter fun u => u ∉ E ∧ IsUpperBdry r N (insert u E)).card =
      if (∀ w ∈ E, w (Fin.last (r + 1)) = 0) then 1 else 2 := by
  classical
  let last := Fin.last (r + 1)
  let S := (gridFinset (r + 2) N).filter fun u => u ∉ E ∧ IsUpperBdry r N (insert u E)
  -- For each face (p, ε ∈ {N, -N}) containing E, extensions on that face correspond to
  -- extensions of dropIdx p '' E in Fin (r + 1) → ℤ (with upper constraint if p ≠ last).
  have hface_ext : ∀ (p : Fin (r + 2)) (c : ℤ), (c = N ∨ c = -N) → (∀ w ∈ E, w p = c) →
      let Ep := E.image (dropIdx p)
      IsKuhn (r + 1) N r Ep ∧
      ((gridFinset (r + 2) N).filter fun u =>
        u ∉ E ∧ u p = c ∧ IsKuhn (r + 2) N (r + 1) (insert u E) ∧ 0 ≤ u last).card =
      ((gridFinset (r + 1) N).filter fun v =>
        v ∉ Ep ∧ IsKuhn (r + 1) N (r + 1) (insert v Ep) ∧ 0 ≤ insIdx p c v last).card := by
    intro p c hc hEp Ep
    have hcN : |c| ≤ N := by rcases hc with rfl | rfl <;> rw [abs_le] <;> omega
    have hEeq : Ep.image (insIdx p c) = E := by
      ext w; simp only [Ep, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩; rwa [insIdx_dropIdx p (hEp w' hw')]
      · intro hw; exact ⟨dropIdx p w, ⟨w, hw, rfl⟩, insIdx_dropIdx p (hEp w hw)⟩
    have hKEp : IsKuhn (r + 1) N r Ep := by
      have := (isKuhn_insIdx_iff hcN p Ep).mp (hEeq.symm ▸ hE); exact this
    refine ⟨hKEp, ?_⟩
    symm
    refine Finset.card_bij (fun v _ => insIdx p c v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, mem_gridFinset] at hv ⊢
      have hins : insert (insIdx p c v) E = (insert v Ep).image (insIdx p c) := by
        rw [Finset.image_insert, hEeq]
      refine ⟨p.succAboveCases (by simpa [insIdx] using hcN) (fun i => by simpa [insIdx] using hv.1 i),
        fun hm => hv.2.1 (by simpa [Ep, dropIdx_insIdx] using Finset.mem_image_of_mem (dropIdx p) hm),
        by simp [insIdx],
        hins ▸ (isKuhn_insIdx_iff hcN p (insert v Ep)).mpr hv.2.2.1, hv.2.2.2⟩
    · intro v₁ _ v₂ _ h
      simpa [dropIdx_insIdx] using congrArg (dropIdx p) h
    · intro u hu
      simp only [Finset.mem_filter, mem_gridFinset] at hu
      refine ⟨dropIdx p u, ?_, insIdx_dropIdx p hu.2.2.1⟩
      simp only [Finset.mem_filter, mem_gridFinset]
      have hins : (insert (dropIdx p u) Ep).image (insIdx p c) = insert u E := by
        rw [Finset.image_insert, hEeq, insIdx_dropIdx p hu.2.2.1]
      refine ⟨fun i => hu.1 (p.succAbove i),
        fun hm => hu.2.1 (by
          obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hm
          have := congrArg (insIdx p c) heq
          rw [insIdx_dropIdx p (hEp w hw), insIdx_dropIdx p hu.2.2.1] at this; exact this ▸ hw),
        (isKuhn_insIdx_iff hcN p _).mp (hins.symm ▸ hu.2.2.2.1),
        by rw [insIdx_dropIdx p hu.2.2.1]; exact hu.2.2.2.2⟩
  -- Note: faces (p, c) containing insert u E are disjoint (by isBdry_unique_face),
  -- and any face containing insert u E already contains E!
  let faces : Finset (Fin (r + 2)) :=
    Finset.univ.filter fun p => (∀ w ∈ E, w p = N) ∨ (∀ w ∈ E, w p = -N)
  have hfaces_ne : faces.Nonempty := by
    obtain ⟨p, hp⟩ := hface; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  have hEne : E.Nonempty := Finset.card_pos.mp (by rw [hE.1]; omega)
  let cOf : Fin (r + 2) → ℤ := fun p => if ∀ w ∈ E, w p = N then N else -N
  have hcOf : ∀ p ∈ faces, (cOf p = N ∨ cOf p = -N) ∧ ∀ w ∈ E, w p = cOf p := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with h | h
    · exact ⟨Or.inl (if_pos h), fun w hw => by dsimp only [cOf]; rw [if_pos h]; exact h w hw⟩
    · have hn : ¬∀ w ∈ E, w p = N := fun h2 => by
        obtain ⟨w, hw⟩ := hEne; have := h w hw; have := h2 w hw; omega
      exact ⟨Or.inr (if_neg hn), fun w hw => by dsimp only [cOf]; rw [if_neg hn]; exact h w hw⟩
  let Sp : Fin (r + 2) → Finset (Fin (r + 2) → ℤ) := fun p =>
    (gridFinset (r + 2) N).filter fun u =>
      u ∉ E ∧ u p = cOf p ∧ IsKuhn (r + 2) N (r + 1) (insert u E) ∧ 0 ≤ u last
  have hS_union : S = faces.biUnion Sp := by
    ext u
    have hL : u ∈ S ↔ u ∈ gridFinset (r + 2) N ∧ u ∉ E ∧
        (IsKuhn (r + 2) N (r + 1) (insert u E) ∧
          ∃ p, (∀ w ∈ insert u E, w p = N) ∨ ∀ w ∈ insert u E, w p = -N) ∧
        ∀ w ∈ insert u E, 0 ≤ w last := Finset.mem_filter
    rw [hL, Finset.mem_biUnion]
    simp only [Sp, Finset.mem_filter]
    constructor
    · rintro ⟨hu1, hnu, ⟨hK, p, hp⟩, hup'⟩
      have hpE : (∀ w ∈ E, w p = N) ∨ (∀ w ∈ E, w p = -N) :=
        hp.imp (fun h w hw => h w (Finset.mem_insert_of_mem hw))
          (fun h w hw => h w (Finset.mem_insert_of_mem hw))
      have hpf : p ∈ faces := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpE⟩
      have hup_c : u p = cOf p := by
        obtain ⟨w, hw⟩ := hEne
        have hwc := (hcOf p hpf).2 w hw
        rcases hp with h | h
        · have := h w (Finset.mem_insert_of_mem hw); have := h u (Finset.mem_insert_self u E); omega
        · have := h w (Finset.mem_insert_of_mem hw); have := h u (Finset.mem_insert_self u E); omega
      exact ⟨p, hpf, hu1, hnu, hup_c, hK, hup' u (Finset.mem_insert_self u E)⟩
    · rintro ⟨p, hpf, hu1, hnu, hupc, hK, hul⟩
      refine ⟨hu1, hnu, ⟨hK, p, ?_⟩, fun w hw => ?_⟩
      · rcases (hcOf p hpf).1 with hc | hc
        · left; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · omega
          · rw [(hcOf p hpf).2 w hw, hc]
        · right; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · omega
          · rw [(hcOf p hpf).2 w hw, hc]
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hul
        · exact hup w hw
  have hS_disj : (faces : Set (Fin (r + 2))).PairwiseDisjoint Sp := by
    intro p₁ hp₁ p₂ hp₂ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
    dsimp only [Sp] at hu₁ hu₂; simp only [Finset.mem_filter] at hu₁ hu₂
    have hf1 : (∀ w ∈ insert u E, w p₁ = N) ∨ (∀ w ∈ insert u E, w p₁ = -N) := by
      rcases (hcOf p₁ hp₁).1 with hc | hc
      · left; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · omega
        · rw [(hcOf p₁ hp₁).2 w hw, hc]
      · right; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · omega
        · rw [(hcOf p₁ hp₁).2 w hw, hc]
    have hf2 : (∀ w ∈ insert u E, w p₂ = N) ∨ (∀ w ∈ insert u E, w p₂ = -N) := by
      rcases (hcOf p₂ hp₂).1 with hc | hc
      · left; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · omega
        · rw [(hcOf p₂ hp₂).2 w hw, hc]
      · right; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · omega
        · rw [(hcOf p₂ hp₂).2 w hw, hc]
    obtain ⟨_, _, huniq⟩ := isBdry_unique_face ⟨hu₁.2.2.2.1, p₁, hf1⟩
    exact hne ((huniq p₁ hf1).trans (huniq p₂ hf2).symm)
  have hScard : S.card = ∑ p ∈ faces, (Sp p).card := by
    rw [hS_union, Finset.card_biUnion hS_disj]
  -- Also faces.card ≤ 2 (because E has r + 1 vertices in r + 2 coords, so at most 2 constant coords!)
  have hfaces_le2 : faces.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨w, _, hwmem, _, hwabs, hwl1⟩ := isKuhn_sorted hE
    have hd1 : ∀ i, |w (Fin.last r) i| - |w 0 i| ≤ 1 := fun i => by
      rcases abs_diff_eq_of_same_sign (hE.2.2.1 (w 0) (hwmem 0) (w (Fin.last r)) (hwmem _) i)
        (hwabs 0 (Fin.last r) (Fin.zero_le _) i)
        (hE.2.2.2.1 (w 0) (hwmem 0) (w (Fin.last r)) (hwmem _) i) with h | h <;> omega
    have h0f : ∀ i ∈ faces, |w (Fin.last r) i| - |w 0 i| = 0 := fun i hi => by
      simp [(hcOf i hi).2 (w 0) (hwmem 0), (hcOf i hi).2 (w (Fin.last r)) (hwmem _)]
    have hsum : l1Norm (w (Fin.last r)) - l1Norm (w 0) ≤ (r + 2 : ℤ) - faces.card := by
      have h1 : l1Norm (w (Fin.last r)) - l1Norm (w 0) =
          ∑ i ∈ Finset.univ \ faces, (|w (Fin.last r) i| - |w 0 i|) := by
        rw [show l1Norm (w (Fin.last r)) - l1Norm (w 0) =
          ∑ i, (|w (Fin.last r) i| - |w 0 i|) by simp [l1Norm, Finset.sum_sub_distrib]]
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        exact h0f i (by simpa using hi)
      have h2 := Finset.sum_le_sum (s := Finset.univ \ faces) (fun i _ => hd1 i)
      have hcard : (Finset.univ \ faces).card = r + 2 - faces.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      have hfle : faces.card ≤ r + 2 := by
        simpa using Finset.card_le_univ faces
      omega
    have htel := fin_sum_sub (fun j : Fin (r + 1) => l1Norm (w j))
    have hlb : (r : ℤ) ≤ l1Norm (w (Fin.last r)) - l1Norm (w 0) := by
      rw [← htel]
      have := Finset.sum_le_sum (s := Finset.univ (α := Fin r)) fun j _ =>
        (by have := hwl1 j.castSucc j.succ j.castSucc_lt_succ; omega :
          (1 : ℤ) ≤ l1Norm (w j.succ) - l1Norm (w j.castSucc))
      simpa using this
    omega
  -- Helper: (Sp p).card equals 1 if (p ≠ last ∧ ∀ w ∈ E, w last = 0) or IsBdry (r+1) N (dropIdx p '' E), else 2!
  have hSp_card : ∀ p ∈ faces,
      (Sp p).card =
        if IsBdry (r + 1) N (E.image (dropIdx p)) ∨ (p ≠ last ∧ ∀ w ∈ E, w last = 0)
        then 1 else 2 := by
    intro p hpf
    obtain ⟨hc, hEp⟩ := hcOf p hpf
    obtain ⟨hKEp, hcard_eq⟩ := hface_ext p (cOf p) hc hEp
    let Ep := E.image (dropIdx p)
    change (Sp p).card = _
    rw [hcard_eq]
    by_cases hpl : p = last
    · -- p = last: since ∀ w ∈ E, 0 ≤ w last, cOf p = N > 0, so 0 ≤ insIdx p (cOf p) v last is always true!
      have hcN' : cOf p = N := by
        obtain ⟨w, hw⟩ := hEne
        have h1 : 0 ≤ w p := hpl ▸ hup w hw
        have h2 : w p = cOf p := hEp w hw
        rcases hc with h | h <;> omega
      have hcond : ∀ v : Fin (r + 1) → ℤ, 0 ≤ insIdx p (cOf p) v last := fun v => by
        subst hpl; simp [insIdx, hcN']; omega
      have hfilt : ((gridFinset (r + 1) N).filter fun v =>
          v ∉ Ep ∧ IsKuhn (r + 1) N (r + 1) (insert v Ep) ∧ 0 ≤ insIdx p (cOf p) v last) =
        ((gridFinset (r + 1) N).filter fun v =>
          v ∉ Ep ∧ IsKuhn (r + 1) N (r + 1) (insert v Ep)) := by
        ext v; simp [hcond v]
      rw [hfilt, card_kuhn_extensions hN hKEp]; simp [hpl]
    · -- p ≠ last: find q : Fin (r + 1) with p.succAbove q = last
      obtain ⟨q, hq⟩ : ∃ q : Fin (r + 1), p.succAbove q = last := by
        have : last ≠ p := Ne.symm hpl
        exact Fin.exists_succAbove_eq this
      have hins_l : ∀ v : Fin (r + 1) → ℤ, insIdx p (cOf p) v last = v q := fun v => by
        rw [← hq]; simp [insIdx]
      by_cases heq0 : ∀ w ∈ E, w last = 0
      · -- Equator case! Every w ∈ Ep has w q = 0, and E cannot be on another face (else 2 const coords: p and last, and a 3rd!).
        have hnbd : ¬IsBdry (r + 1) N Ep := by
          rintro ⟨_, q', hq'⟩
          have hp' : p.succAbove q' ∈ faces := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            exact hq'.imp (fun h w hw => by simpa [dropIdx] using h _ (Finset.mem_image_of_mem _ hw))
              (fun h w hw => by simpa [dropIdx] using h _ (Finset.mem_image_of_mem _ hw))
          have hne1 : p.succAbove q' ≠ p := p.succAbove_ne q'
          have hne2 : p.succAbove q' ≠ last := fun e => by
            obtain ⟨w, hw⟩ := hEne; have := heq0 w hw
            rcases hq' with h | h
            · have := h _ (Finset.mem_image_of_mem _ hw); simp [dropIdx, e] at this; omega
            · have := h _ (Finset.mem_image_of_mem _ hw); simp [dropIdx, e] at this; omega
          -- Now p, p.succAbove q', last are 3 distinct constant coords in E!
          obtain ⟨w, _, hwmem, _, hwabs, hwl1⟩ := isKuhn_sorted hE
          have hd1 : ∀ i, |w (Fin.last r) i| - |w 0 i| ≤ 1 := fun i => by
            rcases abs_diff_eq_of_same_sign (hE.2.2.1 (w 0) (hwmem 0) (w (Fin.last r)) (hwmem _) i)
              (hwabs 0 (Fin.last r) (Fin.zero_le _) i)
              (hE.2.2.2.1 (w 0) (hwmem 0) (w (Fin.last r)) (hwmem _) i) with h | h <;> omega
          let T : Finset (Fin (r + 2)) := {p, p.succAbove q', last}
          have hTc : T.card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hpl]),
              Finset.card_pair hne2]
          have hT0 : ∀ i ∈ T, |w (Fin.last r) i| - |w 0 i| = 0 := by
            intro i hi; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl | rfl
            · simp [hEp (w 0) (hwmem 0), hEp (w (Fin.last r)) (hwmem _)]
            · simp [(hcOf _ hp').2 (w 0) (hwmem 0), (hcOf _ hp').2 (w (Fin.last r)) (hwmem _)]
            · simp [heq0 (w 0) (hwmem 0), heq0 (w (Fin.last r)) (hwmem _)]
          have hub : l1Norm (w (Fin.last r)) - l1Norm (w 0) ≤ (r + 2 : ℤ) - 3 := by
            have h1 : l1Norm (w (Fin.last r)) - l1Norm (w 0) =
                ∑ i ∈ Finset.univ \ T, (|w (Fin.last r) i| - |w 0 i|) := by
              rw [show l1Norm (w (Fin.last r)) - l1Norm (w 0) =
                ∑ i, (|w (Fin.last r) i| - |w 0 i|) by simp [l1Norm, Finset.sum_sub_distrib]]
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
                hT0 i (by simpa using hi)
            have h2 := Finset.sum_le_sum (s := Finset.univ \ T) (fun i _ => hd1 i)
            have hsc : (Finset.univ \ T).card = r + 2 - 3 := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTc]
            have hTle : 3 ≤ r + 2 := by rw [← hTc]; simpa using Finset.card_le_univ T
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2; omega
          have htel := fin_sum_sub (fun j : Fin (r + 1) => l1Norm (w j))
          have hlb : (r : ℤ) ≤ l1Norm (w (Fin.last r)) - l1Norm (w 0) := by
            rw [← htel]
            have := Finset.sum_le_sum (s := Finset.univ (α := Fin r)) fun j _ =>
              (by have := hwl1 j.castSucc j.succ j.castSucc_lt_succ; omega :
                (1 : ℤ) ≤ l1Norm (w j.succ) - l1Norm (w j.castSucc))
            simpa using this
          omega
        -- Full extensions T_ext of Ep have card 2, and v ↦ update v q (- v q) swaps positive/negative v q!
        let Text := (gridFinset (r + 1) N).filter fun v =>
          v ∉ Ep ∧ IsKuhn (r + 1) N (r + 1) (insert v Ep)
        have hText_card : Text.card = 2 := by
          have := card_kuhn_extensions hN hKEp; rw [if_neg hnbd] at this; exact this
        have hvq_ne0 : ∀ v ∈ Text, v q ≠ 0 := by
          intro v hv hv0
          simp only [Text, Finset.mem_filter] at hv
          have hK' := hv.2.2
          have hall0 : ∀ z ∈ insert v Ep, z q = 0 := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hv0
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
              simpa [dropIdx, hq] using heq0 w hw
          obtain ⟨z, _, hzmem, _, hzabs, hzl1⟩ := isKuhn_sorted hK'
          have hd1 : ∀ i, |z (Fin.last (r + 1)) i| - |z 0 i| ≤ 1 := fun i => by
            rcases abs_diff_eq_of_same_sign (hK'.2.2.1 (z 0) (hzmem 0) (z (Fin.last (r + 1))) (hzmem _) i)
              (hzabs 0 (Fin.last (r + 1)) (Fin.zero_le _) i)
              (hK'.2.2.2.1 (z 0) (hzmem 0) (z (Fin.last (r + 1))) (hzmem _) i) with h | h <;> omega
          have hq0 : |z (Fin.last (r + 1)) q| - |z 0 q| = 0 := by
            simp [hall0 _ (hzmem 0), hall0 _ (hzmem _)]
          have hsum := Finset.add_sum_erase Finset.univ
            (fun i => |z (Fin.last (r + 1)) i| - |z 0 i|) (Finset.mem_univ q)
          have hub := Finset.sum_le_sum (s := Finset.univ.erase q) (fun i _ => hd1 i)
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ q),
            Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right, nsmul_eq_mul, mul_one] at hub
          have htot : l1Norm (z (Fin.last (r + 1))) - l1Norm (z 0) =
              ∑ i, (|z (Fin.last (r + 1)) i| - |z 0 i|) := by simp [l1Norm, Finset.sum_sub_distrib]
          have htel := fin_sum_sub (fun j : Fin (r + 2) => l1Norm (z j))
          have hlb := Finset.sum_le_sum (s := Finset.univ (α := Fin (r + 1))) fun j _ =>
            (by have := hzl1 j.castSucc j.succ j.castSucc_lt_succ; omega :
              (1 : ℤ) ≤ l1Norm (z j.succ) - l1Norm (z j.castSucc))
          simp only [htel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one] at hlb
          omega
        let flip : (Fin (r + 1) → ℤ) → (Fin (r + 1) → ℤ) := fun v => Function.update v q (-v q)
        have hflip_mem : ∀ v ∈ Text, flip v ∈ Text := by
          intro v hv
          have hEq0 : ∀ z ∈ Ep, z q = 0 := by
            intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
            simpa [dropIdx, hq] using heq0 w hw
          have hfl_abs : ∀ i, |flip v i| = |v i| := fun i => by
            by_cases hi : i = q
            · subst hi; simp [flip]
            · simp [flip, hi]
          have hv' := Finset.mem_filter.mp hv
          have hvG : ∀ i, |v i| ≤ N := mem_gridFinset.mp hv'.1
          obtain ⟨_, _, hvs, hvd, hvo⟩ := (isKuhn_insert_iff hKEp v).mp hv'.2
          have hnEp : flip v ∉ Ep := fun hm => hvq_ne0 v hv (by
            have := hEq0 _ hm; simp [flip] at this; exact this)
          refine Finset.mem_filter.mpr ⟨mem_gridFinset.mpr fun i => (hfl_abs i).symm ▸ hvG i,
            (isKuhn_insert_iff hKEp (flip v)).mpr ⟨hnEp, fun i => (hfl_abs i).symm ▸ hvG i,
              fun z hz i => ?_, fun z hz i => ?_,
              fun z hz => (hvo z hz).imp (fun h i => (hfl_abs i).symm ▸ h i)
                (fun h i => (hfl_abs i).symm ▸ h i)⟩⟩
          · by_cases hi : i = q
            · subst hi; simp [flip, hEq0 z hz]
            · simpa [flip, hi] using hvs z hz i
          · by_cases hi : i = q
            · subst hi; have := hvd z hz i; simp [flip, hEq0 z hz] at this ⊢; exact this
            · simpa [flip, hi] using hvd z hz i
        let Tpos := Text.filter fun v => 0 ≤ v q
        let Tneg := Text.filter fun v => ¬(0 ≤ v q)
        have hsum_pn : Tpos.card + Tneg.card = 2 := by
          rw [Finset.card_filter_add_card_filter_not, hText_card]
        have hflip_inv : ∀ v, flip (flip v) = v := fun v => funext fun i => by
          by_cases hi : i = q
          · subst hi; simp [flip]
          · simp [flip, hi]
        have heq_pn : Tpos.card = Tneg.card := by
          refine Finset.card_bij (fun v _ => flip v) ?_ ?_ ?_
          · intro v hv
            obtain ⟨hvT, hvp⟩ := Finset.mem_filter.mp hv
            refine Finset.mem_filter.mpr ⟨hflip_mem v hvT, ?_⟩
            have := hvq_ne0 v hvT; simp only [flip, Function.update_self]; omega
          · intro v₁ _ v₂ _ h
            have := congrArg flip h; rwa [hflip_inv, hflip_inv] at this
          · intro v hv
            obtain ⟨hvT, hvn⟩ := Finset.mem_filter.mp hv
            exact ⟨flip v, Finset.mem_filter.mpr ⟨hflip_mem v hvT, by
              simp only [flip, Function.update_self]; omega⟩, hflip_inv v⟩
        have hTpos1 : Tpos.card = 1 := by omega
        rw [if_pos (Or.inr ⟨hpl, heq0⟩)]
        refine Eq.trans (congrArg Finset.card (Finset.ext fun v => ?_)) hTpos1
        simp only [Tpos, Text, Ep, Finset.mem_filter, hins_l, and_assoc]
      · -- Not equator: some w₀ ∈ E has 0 < w₀ last = (dropIdx p w₀) q, so EVERY extension v of Ep has 0 ≤ v q automatically!
        push Not at heq0
        obtain ⟨w₀, hw₀, hw₀ne⟩ := heq0
        have hw₀pos : 0 < w₀ last := lt_of_le_of_ne (hup w₀ hw₀) (Ne.symm hw₀ne)
        have hauto : ∀ v, IsKuhn (r + 1) N (r + 1) (insert v Ep) → 0 ≤ insIdx p (cOf p) v last := by
          intro v hK'
          rw [hins_l]
          have := hK'.2.2.1 v (Finset.mem_insert_self v Ep) (dropIdx p w₀)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw₀)) q
          have hpos : 0 < dropIdx p w₀ q := by simpa [dropIdx, hq] using hw₀pos
          nlinarith
        have hfilt : ((gridFinset (r + 1) N).filter fun v =>
            v ∉ Ep ∧ IsKuhn (r + 1) N (r + 1) (insert v Ep) ∧ 0 ≤ insIdx p (cOf p) v last) =
          ((gridFinset (r + 1) N).filter fun v =>
            v ∉ Ep ∧ IsKuhn (r + 1) N (r + 1) (insert v Ep)) := by
          ext v; simp only [Finset.mem_filter]; constructor
          · tauto
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, hauto v h3⟩
        rw [hfilt, card_kuhn_extensions hN hKEp]
        have hfalse : ¬(p ≠ last ∧ ∀ w ∈ E, w last = 0) := fun h => hw₀ne (h.2 w₀ hw₀)
        simp [hfalse]
  -- Also note: for p ∈ faces, IsBdry (r + 1) N (dropIdx p '' E) ↔ faces.card = 2!
  have hbd_iff : ∀ p ∈ faces, IsBdry (r + 1) N (E.image (dropIdx p)) ↔ faces.card = 2 := by
    intro p hpf
    obtain ⟨hc, hEp⟩ := hcOf p hpf
    obtain ⟨hKEp, _⟩ := hface_ext p (cOf p) hc hEp
    constructor
    · rintro ⟨_, q, hq⟩
      have hp' : p.succAbove q ∈ faces := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hq.imp (fun h w hw => by simpa [dropIdx] using h _ (Finset.mem_image_of_mem _ hw))
          (fun h w hw => by simpa [dropIdx] using h _ (Finset.mem_image_of_mem _ hw))⟩
      have hge2 : 2 ≤ faces.card := by
        have : ({p, p.succAbove q} : Finset _) ⊆ faces := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hc2 : ({p, p.succAbove q} : Finset _).card = 2 :=
          Finset.card_pair (p.succAbove_ne q).symm
        linarith [Finset.card_le_card this]
      omega
    · intro hc2
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hc2
      have hpab : p = a ∨ p = b := by simpa [heq] using hpf
      let p' := if p = a then b else a
      have hp'ne : p' ≠ p := by rcases hpab with rfl | rfl <;> simp [p', hab, Ne.symm hab]
      have hp'f : p' ∈ faces := by rcases hpab with rfl | rfl <;> simp [p', heq]
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hp'ne
      refine ⟨hKEp, q, ?_⟩
      exact (Finset.mem_filter.mp hp'f).2.imp
        (fun h z hz => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz; simpa [dropIdx, hq] using h w hw)
        (fun h z hz => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz; simpa [dropIdx, hq] using h w hw)
  change S.card = _
  rw [hScard]
  by_cases heq0 : ∀ w ∈ E, w last = 0
  · rw [if_pos heq0]
    have hnl : last ∉ faces := fun hlf => by
      obtain ⟨w, hw⟩ := hEne; have := heq0 w hw
      rcases (Finset.mem_filter.mp hlf).2 with h | h <;> [have := h w hw; have := h w hw] <;> omega
    have hfc1 : faces.card = 1 := by
      have hpos_fc : 1 ≤ faces.card := Finset.card_pos.mpr hfaces_ne
      by_contra hne1
      have hfc2 : faces.card = 2 := by omega
      obtain ⟨a1, b1, hab, heq⟩ := Finset.card_eq_two.mp hfc2
      have hal : a1 ≠ last := fun e => hnl (by simp [heq, e])
      have hbl : b1 ≠ last := fun e => hnl (by simp [heq, e])
      -- a, b, last are 3 distinct constant coords in E!
      obtain ⟨w, _, hwmem, _, hwabs, hwl1⟩ := isKuhn_sorted hE
      have hd1 : ∀ i, |w (Fin.last r) i| - |w 0 i| ≤ 1 := fun i => by
        rcases abs_diff_eq_of_same_sign (hE.2.2.1 (w 0) (hwmem 0) (w (Fin.last r)) (hwmem _) i)
          (hwabs 0 (Fin.last r) (Fin.zero_le _) i)
          (hE.2.2.2.1 (w 0) (hwmem 0) (w (Fin.last r)) (hwmem _) i) with h | h <;> omega
      let T : Finset (Fin (r + 2)) := {a1, b1, last}
      have hTc : T.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hal]), Finset.card_pair hbl]
      have ha_f : a1 ∈ faces := by simp [heq]
      have hb_f : b1 ∈ faces := by simp [heq]
      have hT0 : ∀ i ∈ T, |w (Fin.last r) i| - |w 0 i| = 0 := by
        intro i hi; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · simp [(hcOf i ha_f).2 (w 0) (hwmem 0), (hcOf i ha_f).2 (w (Fin.last r)) (hwmem _)]
        · simp [(hcOf i hb_f).2 (w 0) (hwmem 0), (hcOf i hb_f).2 (w (Fin.last r)) (hwmem _)]
        · simp [heq0 (w 0) (hwmem 0), heq0 (w (Fin.last r)) (hwmem _)]
      have h1 : l1Norm (w (Fin.last r)) - l1Norm (w 0) =
          ∑ i ∈ Finset.univ \ T, (|w (Fin.last r) i| - |w 0 i|) := by
        rw [show l1Norm (w (Fin.last r)) - l1Norm (w 0) =
          ∑ i, (|w (Fin.last r) i| - |w 0 i|) by simp [l1Norm, Finset.sum_sub_distrib]]
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hT0 i (by simpa using hi)
      have h2 := Finset.sum_le_sum (s := Finset.univ \ T) (fun i _ => hd1 i)
      have hsc : (Finset.univ \ T).card = r + 2 - 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hTc]
      have hTle : 3 ≤ r + 2 := by rw [← hTc]; simpa using Finset.card_le_univ T
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      have htel := fin_sum_sub (fun j : Fin (r + 1) => l1Norm (w j))
      have hlb := Finset.sum_le_sum (s := Finset.univ (α := Fin r)) fun j _ =>
        (by have := hwl1 j.castSucc j.succ j.castSucc_lt_succ; omega :
          (1 : ℤ) ≤ l1Norm (w j.succ) - l1Norm (w j.castSucc))
      simp only [htel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hlb
      omega
    obtain ⟨p, hfeq⟩ := Finset.card_eq_one.mp hfc1
    have hpf : p ∈ faces := hfeq ▸ Finset.mem_singleton_self p
    have hpl : p ≠ last := fun e => hnl (e ▸ hpf)
    rw [hfeq, Finset.sum_singleton, hSp_card p hpf, if_pos (Or.inr ⟨hpl, heq0⟩)]
  · rw [if_neg heq0]
    have hfc_pos : 1 ≤ faces.card := Finset.card_pos.mpr hfaces_ne
    rcases (by omega : faces.card = 1 ∨ faces.card = 2) with hc1 | hc2
    · obtain ⟨p, heq⟩ := Finset.card_eq_one.mp hc1
      have hpf : p ∈ faces := by simp [heq]
      rw [heq, Finset.sum_singleton, hSp_card p hpf,
        if_neg (by rw [hbd_iff p hpf, hc1]; simp [heq0])]
    · have : ∑ p ∈ faces, (Sp p).card = ∑ _p ∈ faces, 1 := Finset.sum_congr rfl fun p hpf => by
        rw [hSp_card p hpf, if_pos (Or.inl ((hbd_iff p hpf).mpr hc2))]
      rw [this, Finset.sum_const, hc2]; rfl

/-! ### Section 1B. Ky Fan alternating simplices and Cubical Tucker's Lemma -/

/-- A simplex `A` is `+`-alternating (if `sgn = 1`) or `-`-alternating (if `sgn = -1`) under
`lam : V → ℤ` (assuming `lam v ≠ 0` everywhere) if `A` has `k` distinct label magnitudes and,
ordered by increasing `|lam v|`, the signs of `lam v` are `sgn, -sgn, sgn, ...`. -/

private def IsAltSet (sgn : ℤ) (L : Finset ℤ) (k : ℕ) : Prop :=
  L.card = k ∧ ∃ g : Fin k → ℤ,
    (∀ j, g j ∈ L) ∧
    (∀ j₁ j₂ : Fin k, j₁ < j₂ → |g j₁| < |g j₂|) ∧
    (∀ j : Fin k, 0 < ((-1 : ℤ) ^ (j : ℕ) * sgn) * g j)

private def IsAltSimplex {V : Type*} (lam : V → ℤ) (sgn : ℤ) (A : Finset V) : Prop :=
  IsAltSet sgn (A.image lam) A.card

private lemma isAltSet_neg {sgn : ℤ} {L : Finset ℤ} {k : ℕ} (h : IsAltSet sgn L k) :
    IsAltSet (-sgn) (L.image (- ·)) k := by
  obtain ⟨hc, g, hgm, hglt, hgs⟩ := h
  have hinj : Function.Injective (fun x : ℤ => -x) := neg_injective
  refine ⟨by rw [Finset.card_image_of_injective L hinj, hc], fun j => -g j,
    fun j => Finset.mem_image_of_mem _ (hgm j),
    fun j₁ j₂ hlt => by simpa using hglt j₁ j₂ hlt,
    fun j => by have := hgs j; ring_nf at this ⊢; exact this⟩

private lemma isAltSet_disjoint {L : Finset ℤ} {k : ℕ} (hk : 1 ≤ k) :
    ¬(IsAltSet 1 L k ∧ IsAltSet (-1) L k) := by
  rintro ⟨⟨_, g₁, hg₁m, hg₁lt, hg₁s⟩, ⟨hc, g₂, hg₂m, hg₂lt, hg₂s⟩⟩
  let j0 : Fin k := ⟨0, hk⟩
  -- Both g₁ j0 and g₂ j0 are the unique element of L with smallest |·|!
  have hsurj : ∀ (g : Fin k → ℤ), (∀ j, g j ∈ L) → (∀ a b, a < b → |g a| < |g b|) →
      ∀ x ∈ L, ∃ j, g j = x := by
    intro g hgm hglt
    have hinj : Function.Injective g := fun a b he => by
      rcases lt_trichotomy a b with h | h | h
      · have := hglt a b h; rw [he] at this; omega
      · exact h
      · have := hglt b a h; rw [he] at this; omega
    have himg : Finset.univ.image g = L := Finset.eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hgm j)
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hc])
    intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (himg ▸ hx); exact ⟨j, rfl⟩
  obtain ⟨a, ha⟩ := hsurj g₂ hg₂m hg₂lt (g₁ j0) (hg₁m j0)
  obtain ⟨b, hb⟩ := hsurj g₁ hg₁m hg₁lt (g₂ j0) (hg₂m j0)
  have h1 : |g₂ j0| ≤ |g₁ j0| := by
    rw [← ha]; rcases eq_or_lt_of_le (Nat.zero_le a.1) with h | h
    · have : a = j0 := Fin.ext h.symm; rw [this]
    · exact (hg₂lt j0 a h).le
  have h2 : |g₁ j0| ≤ |g₂ j0| := by
    rw [← hb]; rcases eq_or_lt_of_le (Nat.zero_le b.1) with h | h
    · have : b = j0 := Fin.ext h.symm; rw [this]
    · exact (hg₁lt j0 b h).le
  have ha0 : a = j0 := by
    by_contra hne
    have hlt : j0 < a := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun e => hne (Fin.ext e))
    have := hg₂lt j0 a hlt; rw [ha] at this; omega
  have heq : g₁ j0 = g₂ j0 := ha.symm.trans (congrArg g₂ ha0)
  have hs1 := hg₁s j0; have hs2 := hg₂s j0
  have hj0v : (j0 : ℕ) = 0 := rfl
  rw [hj0v] at hs1 hs2; rw [heq] at hs1
  simp only [pow_zero, one_mul, mul_neg, mul_one, neg_mul] at hs1 hs2; omega

/-- Key single-simplex Ky Fan parity lemma: for a `(k + 2)`-element simplex `A` with nonzero labels
and no complementary pair `lam u = -lam v`, the number of `v ∈ A` such that `A.erase v` is
`+1`-alternating is odd iff `A` itself is `+1`-alternating or `-1`-alternating! -/
private lemma odd_alt_facets_iff {V : Type*} [DecidableEq V] (lam : V → ℤ) {k : ℕ} {A : Finset V}
    (hcard : A.card = k + 2) (hnz : ∀ v ∈ A, lam v ≠ 0)
    (hnocomp : ∀ u ∈ A, ∀ v ∈ A, lam u + lam v ≠ 0) :
    Odd ((A.filter fun v => IsAltSimplex lam 1 (A.erase v)).card) ↔
      (IsAltSimplex lam 1 A ∨ IsAltSimplex lam (-1) A) := by
  classical
  let L := A.image lam
  have hca : ∀ v ∈ A, (A.erase v).card = k + 1 := fun v hv => by
    rw [Finset.card_erase_of_mem hv, hcard]; omega
  by_cases hinj : Set.InjOn lam (A : Set V)
  · -- All k + 2 labels distinct, and all k + 2 magnitudes distinct (since no u, v have lam u = -lam v)!
    have hmag_inj : Set.InjOn (fun v => |lam v|) (A : Set V) := by
      intro u hu v hv heq
      rcases abs_eq_abs.mp heq with h | h
      · exact hinj hu hv h
      · exact absurd (by omega : lam u + lam v = 0) (hnocomp u hu v hv)
    -- Sort A by |lam v| into f : Fin (k + 2) → V
    let M := A.image (fun v => |lam v|)
    have hMc : M.card = k + 2 := by rw [Finset.card_image_of_injOn hmag_inj, hcard]
    let ms := M.sort (· ≤ ·)
    have hmslen : ms.length = k + 2 := by rw [Finset.length_sort, hMc]
    have hms_lt : ∀ a b : Fin (k + 2), a < b →
        ms.get (a.cast hmslen.symm) < ms.get (b.cast hmslen.symm) := by
      intro a b hab
      have hle := List.pairwise_iff_get.mp (M.pairwise_sort (· ≤ ·))
        (a.cast hmslen.symm) (b.cast hmslen.symm) (by simpa using hab)
      refine lt_of_le_of_ne hle fun he => ?_
      have := (M.sort_nodup (· ≤ ·)).get_inj_iff.mp he
      exact ne_of_lt hab (Fin.ext (by simpa using congrArg Fin.val this))
    have hexv : ∀ j : Fin (k + 2), ∃ v ∈ A, |lam v| = ms.get (j.cast hmslen.symm) := fun j =>
      Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp (List.get_mem ms _))
    choose f hfA hfabs using hexv
    have hfinj : Function.Injective f := fun a b he => by
      rcases lt_trichotomy a b with h | h | h
      · have := hms_lt a b h; rw [← hfabs a, ← hfabs b, he] at this; omega
      · exact h
      · have := hms_lt b a h; rw [← hfabs a, ← hfabs b, he] at this; omega
    have hAeq : Finset.univ.image f = A := Finset.eq_of_subset_of_card_le
      (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hfA j)
      (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin, hcard])
    -- Sign function s : Fin (k + 2) → ℤ in {1, -1}
    let s : Fin (k + 2) → ℤ := fun j => if 0 < lam (f j) then 1 else -1
    have hs_pm : ∀ j, s j = 1 ∨ s j = -1 := fun j => by simp only [s]; split_ifs <;> simp
    have hs_pos : ∀ (t : ℤ) (j : Fin (k + 2)), (t = 1 ∨ t = -1) →
        (0 < t * lam (f j) ↔ s j = t) := by
      intro t j ht
      have hne := hnz (f j) (hfA j)
      simp only [s]
      split_ifs with hp
      · rcases ht with rfl | rfl <;> constructor <;> intro h <;> nlinarith
      · have hn : lam (f j) < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
        rcases ht with rfl | rfl <;> constructor <;> intro h <;> nlinarith
    have halt_A : ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) →
        (IsAltSimplex lam sgn A ↔ ∀ j : Fin (k + 2), s j = (-1 : ℤ) ^ (j : ℕ) * sgn) := by
      intro sgn hsgn
      have hpm : ∀ j : ℕ, (-1 : ℤ) ^ j * sgn = 1 ∨ (-1 : ℤ) ^ j * sgn = -1 := fun j => by
        rcases neg_one_pow_eq_or ℤ j with h | h <;> rcases hsgn with rfl | rfl <;> simp [h]
      constructor
      · rintro ⟨_, g, hgm, hglt, hgs⟩
        -- g must equal lam ∘ f (both strictly increasing bijections of size k + 2 onto L)!
        have hg_eq : ∀ j : Fin (k + 2), g (j.cast hcard.symm) = lam (f j) := by
          let g' : Fin (k + 2) → ℤ := fun j => g (j.cast hcard.symm)
          have hg'm : ∀ j, |g' j| ∈ M := fun j => by
            obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hgm (j.cast hcard.symm))
            have : |g' j| = |lam v| := congrArg abs he.symm; rw [this]; exact Finset.mem_image_of_mem (fun v => |lam v|) hv
          have hg'lt : ∀ a b : Fin (k + 2), a < b → |g' a| < |g' b| := fun a b h =>
            hglt _ _ (by simpa using h)
          -- Two strictly increasing maps Fin (k+2) → ℤ with same image M are equal!
          have hmeq : Finset.univ.image (fun j => |g' j|) = M := Finset.eq_of_subset_of_card_le
            (fun x hx => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hg'm j)
            (by
              have hinjg : Function.Injective (fun j => |g' j|) := fun a b he => by
                rcases lt_trichotomy a b with h | h | h
                · linarith [hg'lt a b h]
                · exact h
                · linarith [hg'lt b a h]
              rw [Finset.card_image_of_injective _ hinjg, Finset.card_univ, Fintype.card_fin, hMc])
          have hmeq2 : Finset.univ.image (fun j => |lam (f j)|) = M := by
            ext x; simp only [M, ← hAeq, Finset.mem_image]; constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨f j, ⟨j, hj, rfl⟩, rfl⟩
            · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
          have habs_eq : ∀ j, |g' j| = |lam (f j)| := by
            intro j
            have hcnt : ∀ (u : Fin (k + 2) → ℤ), (∀ a b, a < b → u a < u b) →
                Finset.univ.image u = M → ∀ i : Fin (k + 2), (M.filter (fun z => z < u i)).card = i.1 := by
              intro u hult huim i
              rw [← huim, Finset.filter_image]
              have hinju : Function.Injective u := fun a b he => by
                rcases lt_trichotomy a b with h | h | h
                · have := hult a b h; omega
                · exact h
                · have := hult b a h; omega
              rw [Finset.card_image_of_injective _ hinju]
              have : (Finset.univ.filter fun a : Fin (k + 2) => u a < u i) =
                  Finset.univ.filter (fun z => z < i) := by
                ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨fun h => by_contra fun hge => ?_, hult a i⟩
                rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | h2
                · exact lt_irrefl _ h
                · exact lt_asymm h (hult i a h2)
              rw [this, show (Finset.univ.filter fun z : Fin (k + 2) => z < i) = Finset.Iio i by ext z; simp, Fin.card_Iio]
            have h1 := hcnt _ hg'lt hmeq j
            have h2 := hcnt (fun i => |lam (f i)|)
              (fun a b h => by rw [hfabs a, hfabs b]; exact hms_lt a b h) hmeq2 j
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hsub : M.filter (fun z => z < |g' j|) ⊂ M.filter (fun z => z < |lam (f j)|) :=
                Finset.ssubset_iff_of_subset (fun x hx => by
                  simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩) |>.mpr
                  ⟨|g' j|, Finset.mem_filter.mpr ⟨hg'm j, hlt⟩, by simp⟩
              linarith [Finset.card_lt_card hsub]
            · have hsub : M.filter (fun z => z < |lam (f j)|) ⊂ M.filter (fun z => z < |g' j|) :=
                Finset.ssubset_iff_of_subset (fun x hx => by
                  simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hgt⟩) |>.mpr
                  ⟨|lam (f j)|, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hfA j), hgt⟩,
                    by simp⟩
              linarith [Finset.card_lt_card hsub]
          intro j
          obtain ⟨v, hv, hgv⟩ := Finset.mem_image.mp (hgm (j.cast hcard.symm))
          have : v = f j := hmag_inj hv (hfA j) (by dsimp only; rw [hgv]; exact habs_eq j)
          exact hgv.symm.trans (congrArg lam this)
        intro j
        have := hgs (j.cast hcard.symm)
        simp only [Fin.val_cast, hg_eq j] at this
        exact (hs_pos _ j (hpm j.1)).mp this
      · intro hall
        refine ⟨by rw [Finset.card_image_of_injOn hinj], fun j => lam (f (j.cast hcard)),
          fun j => Finset.mem_image_of_mem _ (hfA _),
          fun a b h => by rw [hfabs, hfabs]; exact hms_lt _ _ (by simpa using h),
          fun j => by
            have := (hs_pos ((-1 : ℤ) ^ (j : ℕ) * sgn) (j.cast hcard) (hpm j)).mpr
              (by simpa using hall (j.cast hcard))
            exact this⟩
    have halt_erase : ∀ i : Fin (k + 2),
        IsAltSimplex lam 1 (A.erase (f i)) ↔
          ∀ j : Fin (k + 1), s (i.succAbove j) = (-1 : ℤ) ^ (j : ℕ) := by
      intro i
      have hpm : ∀ j : ℕ, (-1 : ℤ) ^ j = (1 : ℤ) ∨ (-1 : ℤ) ^ j = -1 := neg_one_pow_eq_or ℤ
      have hc' : (A.erase (f i)).card = k + 1 := hca (f i) (hfA i)
      have hinj' : Set.InjOn lam (A.erase (f i) : Set V) := hinj.mono (Finset.erase_subset _ _)
      have hmem' : ∀ j : Fin (k + 1), f (i.succAbove j) ∈ A.erase (f i) := fun j =>
        Finset.mem_erase.mpr ⟨fun e => i.succAbove_ne j (hfinj e), hfA _⟩
      constructor
      · rintro ⟨_, g, hgm, hglt, hgs⟩
        let g' : Fin (k + 1) → ℤ := fun j => g (j.cast hc'.symm)
        let M' := (A.erase (f i)).image (fun v => |lam v|)
        have hM'c : M'.card = k + 1 := by
          rw [Finset.card_image_of_injOn (hmag_inj.mono (Finset.erase_subset _ _)), hc']
        have hg'm : ∀ j, |g' j| ∈ M' := fun j => by
          obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hgm (j.cast hc'.symm))
          have : |g' j| = |lam v| := congrArg abs he.symm; rw [this]; exact Finset.mem_image_of_mem (fun v => |lam v|) hv
        have hg'lt : ∀ a b : Fin (k + 1), a < b → |g' a| < |g' b| := fun a b h =>
          hglt _ _ (by simpa using h)
        have hflt : ∀ a b : Fin (k + 1), a < b →
            |lam (f (i.succAbove a))| < |lam (f (i.succAbove b))| := fun a b h => by
          rw [hfabs, hfabs]; exact hms_lt _ _ (Fin.succAbove_lt_succAbove_iff.mpr h)
        have hcnt : ∀ (u : Fin (k + 1) → ℤ), (∀ a b, a < b → u a < u b) →
            (∀ a, u a ∈ M') → ∀ a : Fin (k + 1), (M'.filter (fun z => z < u a)).card = a.1 := by
          intro u hult hum a
          have hinju : Function.Injective u := fun x y he => by
            rcases lt_trichotomy x y with h | h | h
            · linarith [hult x y h]
            · exact h
            · linarith [hult y x h]
          have huim : Finset.univ.image u = M' := Finset.eq_of_subset_of_card_le
            (fun x hx => by obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx; exact hum t)
            (by rw [Finset.card_image_of_injective _ hinju, Finset.card_univ, Fintype.card_fin, hM'c])
          rw [← huim, Finset.filter_image, Finset.card_image_of_injective _ hinju]
          have : (Finset.univ.filter fun t : Fin (k + 1) => u t < u a) =
              Finset.univ.filter (fun z => z < a) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun h => by_contra fun hge => ?_, hult t a⟩
            rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | h2
            · exact lt_irrefl _ h
            · exact lt_asymm h (hult a t h2)
          rw [this, show (Finset.univ.filter fun z : Fin (k + 1) => z < a) = Finset.Iio a by ext z; simp, Fin.card_Iio]
        intro j
        have h1 := hcnt _ hg'lt hg'm j
        have h2 := hcnt _ hflt (fun a => Finset.mem_image_of_mem _ (hmem' a)) j
        have habs_eq : |g' j| = |lam (f (i.succAbove j))| := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : M'.filter (fun z => z < |g' j|) ⊂ M'.filter (fun z => z < |lam (f (i.succAbove j))|) :=
              (Finset.ssubset_iff_of_subset fun x hx => by
                simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩).mpr
                ⟨|g' j|, Finset.mem_filter.mpr ⟨hg'm j, hlt⟩, by simp⟩
            linarith [Finset.card_lt_card hsub]
          · have hsub : M'.filter (fun z => z < |lam (f (i.succAbove j))|) ⊂ M'.filter (fun z => z < |g' j|) :=
              (Finset.ssubset_iff_of_subset fun x hx => by
                simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hgt⟩).mpr
                ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hmem' j), hgt⟩, by simp⟩
            linarith [Finset.card_lt_card hsub]
        obtain ⟨v, hv, hgv⟩ := Finset.mem_image.mp (hgm (j.cast hc'.symm))
        have hv_eq : v = f (i.succAbove j) :=
          hmag_inj (Finset.erase_subset _ _ hv) (hfA _) (by dsimp only; rw [hgv]; exact habs_eq)
        have hge : g' j = lam (f (i.succAbove j)) := hgv.symm.trans (congrArg lam hv_eq)
        have hpos := hgs (j.cast hc'.symm)
        simp only [Fin.val_cast, mul_one] at hpos
        rw [show g (j.cast hc'.symm) = lam (f (i.succAbove j)) from hge] at hpos
        exact (hs_pos _ _ (hpm j.1)).mp hpos
      · intro hall
        refine ⟨by rw [Finset.card_image_of_injOn hinj'],
          fun j => lam (f (i.succAbove (j.cast hc'))),
          fun j => Finset.mem_image_of_mem _ (hmem' _),
          fun a b h => by
            rw [hfabs, hfabs]
            exact hms_lt _ _ (Fin.succAbove_lt_succAbove_iff.mpr (by simpa using h)),
          fun j => by
            simp only [mul_one]
            exact (hs_pos _ _ (hpm j.1)).mpr (by simpa using hall (j.cast hc'))⟩
    -- Pure combinatorial parity on s : Fin (k + 2) → {1, -1}!
    let good : Finset (Fin (k + 2)) :=
      Finset.univ.filter fun i => ∀ j : Fin (k + 1), s (i.succAbove j) = (-1 : ℤ) ^ (j : ℕ)
    have hcard_eq : (A.filter fun v => IsAltSimplex lam 1 (A.erase v)).card = good.card := by
      conv_lhs => arg 1; arg 2; rw [← hAeq]
      rw [Finset.filter_image, Finset.card_image_of_injective _ hfinj]
      congr 1; ext i; simp [good, halt_erase]
    rw [hcard_eq, halt_A 1 (Or.inl rfl), halt_A (-1) (Or.inr rfl)]
    simp only [mul_one, mul_neg]
    -- Count good:
    by_cases hplus : ∀ j : Fin (k + 2), s j = (-1 : ℤ) ^ (j : ℕ)
    · -- Only i = Fin.last (k + 1) is in good!
      have hge : good = {Fin.last (k + 1)} := by
        ext i; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hi; by_contra hne
          have hlt : i.1 < k + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun e => hne (Fin.ext e))
          let j : Fin (k + 1) := ⟨i.1, hlt⟩
          have h1 := hi j
          have hsub : i.succAbove j = ⟨i.1 + 1, by omega⟩ :=
            Fin.succAbove_of_le_castSucc i j (Fin.le_def.mpr (le_refl i.1))
          rw [hsub, hplus] at h1
          have h1' : (-1 : ℤ) ^ (i.1 + 1) = (-1 : ℤ) ^ i.1 := h1
          rw [pow_succ] at h1'
          rcases neg_one_pow_eq_or ℤ i.1 with h | h <;> rw [h] at h1' <;> omega
        · rintro rfl; intro j; simp [Fin.succAbove_last, hplus]
      simp [hplus, hge]
    · by_cases hminus : ∀ j : Fin (k + 2), s j = -(-1 : ℤ) ^ (j : ℕ)
      · -- Only i = 0 is in good!
        have hge : good = {0} := by
          ext i; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hi; by_contra hne
            have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun e => hne (Fin.ext e)
            have h1 := hi 0
            have hsub : i.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt i 0
              (Fin.lt_def.mpr hpos)
            rw [hsub, hminus] at h1; simp at h1
          · rintro rfl; intro j
            simp [Fin.zero_succAbove, hminus, pow_succ]
        simp [hminus, hge]
      · -- Neither all-alternating (+1) nor all-alternating (-1): show Even good.card!
        simp only [hplus, hminus, or_self, iff_false, Nat.not_odd_iff_even]
        by_cases hne_good : good.Nonempty
        · obtain ⟨i, hi⟩ := hne_good
          have hig := (Finset.mem_filter.mp hi).2
          -- If i = 0: then s (j.succ) = (-1)^j = -(-1)^(j+1); since ¬hminus, s 0 = 1 = s 1, so good = {0, 1}!
          -- If i = last: then s (j.castSucc) = (-1)^j; since ¬hplus, s (last) = (-1)^k = s k, so good = {k, k+1}!
          -- If 0 < i < k+1: then for j < i, s j = (-1)^j; for j ≥ i, s (j+1) = (-1)^j;
          --   if s i = (-1)^i = s (i+1), good = {i, i+1}; if s i = (-1)^(i-1) = s (i-1), good = {i-1, i}!
          have hpair : ∃ a : Fin (k + 1), good = {a.castSucc, a.succ} := by
            by_cases hi0 : i = 0
            · subst hi0
              have hs0 : s 0 = 1 := by
                rcases hs_pm 0 with h | h; · exact h
                · exfalso; apply hminus; intro j
                  refine Fin.cases (by simp [h]) (fun t => ?_) j
                  have := hig t; simp only [Fin.zero_succAbove] at this
                  simp [this, pow_succ]
              refine ⟨0, ?_⟩
              ext x; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hx
                by_cases hx0 : x = 0; · exact Or.inl hx0
                · by_cases hx1 : x = (0 : Fin (k + 1)).succ; · exact Or.inr hx1
                  · exfalso
                    have hxgt1 : 1 < x.1 := by
                      have h1 : x.1 ≠ 0 := fun e => hx0 (Fin.ext e)
                      have h2 : x.1 ≠ 1 := fun e => hx1 (Fin.ext e)
                      omega
                    have h1 := hx ⟨1, by omega⟩
                    have hsub : x.succAbove ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
                      Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hxgt1)
                    rw [hsub] at h1
                    have h2 : s ⟨1, by omega⟩ = 1 := by simpa using hig 0
                    simp only [pow_one] at h1; omega
              · rintro (rfl | rfl)
                · exact hig
                · intro t; refine Fin.cases (by simpa using hs0) (fun u => ?_) t
                  have hsub : ((0 : Fin (k + 1)).succ).succAbove u.succ = u.succ.succ :=
                    Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))
                  rw [hsub]; exact hig u.succ
            · have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun e => hi0 (Fin.ext e)
              rcases eq_or_ne (s i) ((-1 : ℤ) ^ i.1) with hsi | hsi
              · -- s i = (-1)^i; we cannot have i = last (else hplus holds!), so i.1 < k + 1 and good = {i, i+1}!
                have hilt : i.1 < k + 1 := by
                  by_contra hge
                  have hil : i = Fin.last (k + 1) := Fin.ext (by have := i.2; simp [Fin.last]; omega)
                  apply hplus; intro j
                  rcases eq_or_ne j (Fin.last (k + 1)) with rfl | hne
                  · simpa [hil] using hsi
                  · let j' : Fin (k + 1) := ⟨j.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
                      (fun e => hne (Fin.ext e))⟩
                    have := hig j'; subst hil; simpa [Fin.succAbove_last, j'] using this
                let a : Fin (k + 1) := ⟨i.1, hilt⟩
                have hai : a.castSucc = i := Fin.ext rfl
                refine ⟨a, ?_⟩
                ext x; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_singleton]
                have hsval : ∀ t : Fin (k + 2),
                    s t = if t.1 ≤ i.1 then (-1 : ℤ) ^ t.1 else (-1 : ℤ) ^ (t.1 - 1) := by
                  intro t
                  rcases lt_trichotomy t.1 i.1 with hlt | heq | hgt
                  · rw [if_pos hlt.le]
                    let j : Fin (k + 1) := ⟨t.1, by omega⟩
                    have hsub : i.succAbove j = t :=
                      (Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.mpr hlt)).trans
                        (Fin.ext rfl)
                    simpa [hsub, j] using hig j
                  · have : t = i := Fin.ext heq; subst this; simp [hsi]
                  · rw [if_neg (not_le.mpr hgt)]
                    let j : Fin (k + 1) := ⟨t.1 - 1, by omega⟩
                    have hsub : i.succAbove j = t :=
                      (Fin.succAbove_of_le_castSucc i j
                        (Fin.le_def.mpr (by simp [j]; omega))).trans
                        (Fin.ext (by simp [Fin.succ, j]; omega))
                    simpa [hsub, j] using hig j
                constructor
                · intro hx
                  rcases lt_trichotomy x.1 i.1 with hlt | heq | hgt
                  · exfalso
                    let j : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
                    have h1 := hx j
                    have hsub : x.succAbove j = i :=
                      (Fin.succAbove_of_le_castSucc x j
                        (Fin.le_def.mpr (by simp [j]; omega))).trans
                        (Fin.ext (by simp [j]; omega))
                    rw [hsub, hsi] at h1
                    have h1' : (-1 : ℤ) ^ i.1 = (-1 : ℤ) ^ (i.1 - 1) := h1
                    have hie : i.1 = (i.1 - 1) + 1 := by omega
                    conv_lhs at h1' => rw [hie, pow_succ]
                    rcases neg_one_pow_eq_or ℤ (i.1 - 1) with h | h <;> rw [h] at h1' <;> omega
                  · exact Or.inl (Fin.ext heq)
                  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq2 | hgt2
                    · exact Or.inr (Fin.ext heq2.symm)
                    · exfalso
                      let j : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
                      have h1 := hx j
                      have hsub : x.succAbove j = ⟨i.1 + 1, by omega⟩ :=
                        Fin.succAbove_of_castSucc_lt x j (Fin.lt_def.mpr hgt2)
                      rw [hsub, hsval] at h1
                      have h1' : (-1 : ℤ) ^ i.1 = (-1 : ℤ) ^ (i.1 + 1) := by
                        simpa [show ¬(i.1 + 1 ≤ i.1) by omega] using h1
                      rw [pow_succ] at h1'
                      rcases neg_one_pow_eq_or ℤ i.1 with h | h <;> rw [h] at h1' <;> omega
                · rintro (rfl | rfl)
                  · rwa [hai]
                  · intro j
                    rcases lt_or_ge j.1 (i.1 + 1) with hlt | hge
                    · have hsub : a.succ.succAbove j = j.castSucc :=
                        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hlt)
                      rw [hsub, hsval]; simp [show j.1 ≤ i.1 by omega]
                    · have hsub : a.succ.succAbove j = j.succ :=
                        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hge)
                      rw [hsub, hsval]; simp [show ¬(j.1 + 1 ≤ i.1) by omega]
              · -- s i = -(-1)^i = (-1)^(i-1); so good = {i-1, i}!
                have hsi' : s i = (-1 : ℤ) ^ (i.1 - 1) := by
                  have he : i.1 = (i.1 - 1) + 1 := by omega
                  rcases neg_one_pow_eq_or ℤ (i.1 - 1) with h | h
                  · have : (-1 : ℤ) ^ i.1 = -1 := by rw [he, pow_succ, h]; norm_num
                    rcases hs_pm i with hs | hs <;> omega
                  · have : (-1 : ℤ) ^ i.1 = 1 := by rw [he, pow_succ, h]; norm_num
                    rcases hs_pm i with hs | hs <;> omega
                let a : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
                have hai : a.succ = i := Fin.ext (by simp [a]; omega)
                refine ⟨a, ?_⟩
                have hsval : ∀ t : Fin (k + 2),
                    s t = if t.1 < i.1 then (-1 : ℤ) ^ t.1 else (-1 : ℤ) ^ (t.1 - 1) := by
                  intro t
                  rcases lt_trichotomy t.1 i.1 with hlt | heq | hgt
                  · rw [if_pos hlt]
                    let j : Fin (k + 1) := ⟨t.1, by omega⟩
                    have hsub : i.succAbove j = t :=
                      (Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.mpr hlt)).trans
                        (Fin.ext rfl)
                    simpa [hsub, j] using hig j
                  · have : t = i := Fin.ext heq; subst this; simp [hsi']
                  · rw [if_neg (not_lt.mpr hgt.le)]
                    let j : Fin (k + 1) := ⟨t.1 - 1, by omega⟩
                    have hsub : i.succAbove j = t :=
                      (Fin.succAbove_of_le_castSucc i j
                        (Fin.le_def.mpr (by simp [j]; omega))).trans
                        (Fin.ext (by simp [j]; omega))
                    simpa [hsub, j] using hig j
                ext x; simp only [good, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hx
                  rcases lt_trichotomy x.1 (i.1 - 1) with hlt | heq | hgt
                  · exfalso
                    let j : Fin (k + 1) := ⟨i.1 - 2, by omega⟩
                    have h1 := hx j
                    have hsub : x.succAbove j = ⟨i.1 - 1, by omega⟩ :=
                      (Fin.succAbove_of_le_castSucc x j
                        (Fin.le_def.mpr (by simp [j]; omega))).trans
                        (Fin.ext (by simp [j]; omega))
                    rw [hsub, hsval] at h1
                    have h1' : (-1 : ℤ) ^ (i.1 - 1) = (-1 : ℤ) ^ (i.1 - 2) := by
                      simpa [show i.1 - 1 < i.1 by omega, j] using h1
                    have he : i.1 - 1 = (i.1 - 2) + 1 := by omega
                    rw [he, pow_succ] at h1'
                    rcases neg_one_pow_eq_or ℤ (i.1 - 2) with h | h <;> rw [h] at h1' <;> omega
                  · exact Or.inl (Fin.ext heq)
                  · rcases eq_or_lt_of_le (show i.1 ≤ x.1 by omega) with heq2 | hgt2
                    · exact Or.inr (Fin.ext (by simp [a]; omega))
                    · exfalso
                      let j : Fin (k + 1) := ⟨i.1, by omega⟩
                      have h1 := hx j
                      have hsub : x.succAbove j = i :=
                        (Fin.succAbove_of_castSucc_lt x j (Fin.lt_def.mpr hgt2)).trans
                          (Fin.ext rfl)
                      rw [hsub, hsi'] at h1
                      have hjv : (j : ℕ) = i.1 := rfl
                      have he : i.1 = (i.1 - 1) + 1 := by omega
                      rw [hjv] at h1; conv_rhs at h1 => rw [he, pow_succ]
                      rcases neg_one_pow_eq_or ℤ (i.1 - 1) with h | h <;> rw [h] at h1 <;> omega
                · rintro (rfl | rfl)
                  · intro j
                    rcases lt_or_ge j.1 (i.1 - 1) with hlt | hge
                    · have hsub : a.castSucc.succAbove j = j.castSucc :=
                        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hlt)
                      rw [hsub, hsval]; simp [show j.1 < i.1 by omega]
                    · have hsub : a.castSucc.succAbove j = j.succ :=
                        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hge)
                      rw [hsub, hsval]; simp [show ¬(j.1 + 1 < i.1) by omega]
                  · rwa [hai]
          obtain ⟨a, hgood_eq⟩ := hpair
          rw [hgood_eq, Finset.card_pair (ne_of_lt a.castSucc_lt_succ)]
          exact even_two
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_good]; simp
  · -- Not injective: L.card < A.card, so A is neither +1 nor -1 alternating!
    have hLlt : L.card < A.card := lt_of_le_of_ne Finset.card_image_le fun he => hinj (Finset.injOn_of_card_image_eq he)
    have hnA1 : ¬IsAltSimplex lam 1 A := fun h => ne_of_lt hLlt h.1
    have hnA2 : ¬IsAltSimplex lam (-1) A := fun h => ne_of_lt hLlt h.1
    simp only [hnA1, hnA2, or_self, iff_false, Nat.not_odd_iff_even]
    -- Find u ≠ w in A with lam u = lam w; then (A.erase v).image lam = L requires v ∈ {u, w},
    -- and (A.erase u).image lam = (A.erase w).image lam = L, so filter is ∅ or {u, w}!
    simp only [Set.InjOn, Finset.mem_coe, not_forall] at hinj
    obtain ⟨u, hu, w, hw, heq, hne⟩ := hinj
    have hfilt_sub : (A.filter fun v => IsAltSimplex lam 1 (A.erase v)) ⊆ {u, w} := by
      intro v hv
      have halt := (Finset.mem_filter.mp hv).2
      have hvA := (Finset.mem_filter.mp hv).1
      by_contra hnuw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnuw
      have hni : ¬Set.InjOn lam (A.erase v : Set V) := fun hi =>
        hne (hi (Finset.mem_erase.mpr ⟨Ne.symm hnuw.1, hu⟩)
          (Finset.mem_erase.mpr ⟨Ne.symm hnuw.2, hw⟩) heq)
      exact hni (Finset.injOn_of_card_image_eq halt.1)
    have himg_eq : (A.erase u).image lam = (A.erase w).image lam := by
      ext y; simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨z, ⟨hzu, hzA⟩, rfl⟩
        by_cases hzw : z = w
        · exact ⟨u, ⟨hne, hu⟩, hzw ▸ heq⟩
        · exact ⟨z, ⟨hzw, hzA⟩, rfl⟩
      · rintro ⟨z, ⟨hzw, hzA⟩, rfl⟩
        by_cases hzu : z = u
        · exact ⟨w, ⟨Ne.symm hne, hw⟩, hzu ▸ heq.symm⟩
        · exact ⟨z, ⟨hzu, hzA⟩, rfl⟩
    have hiff : IsAltSimplex lam 1 (A.erase u) ↔ IsAltSimplex lam 1 (A.erase w) := by
      simp only [IsAltSimplex, himg_eq, hca u hu, hca w hw]
    by_cases hok : IsAltSimplex lam 1 (A.erase u)
    · have : (A.filter fun v => IsAltSimplex lam 1 (A.erase v)) = {u, w} :=
        Finset.Subset.antisymm hfilt_sub fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_filter.mpr ⟨hu, hok⟩
          · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨hw, hiff.mp hok⟩
      rw [this, Finset.card_pair hne]; exact even_two
    · have : (A.filter fun v => IsAltSimplex lam 1 (A.erase v)) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          rcases Finset.mem_insert.mp (hfilt_sub hx) with rfl | hx'
          · exact hok (Finset.mem_filter.mp hx).2
          · rw [Finset.mem_singleton.mp hx'] at hx
            exact hok (hiff.mpr (Finset.mem_filter.mp hx).2)
      rw [this]; simp

/-- Double-counting parity helper: if `(a, b) ∈ A × B` with `R a b` has odd count over `b` iff
`P a` and odd count over `a` iff `Q b`, then `Odd (A.filter P).card ↔ Odd (B.filter Q).card`. -/
private lemma odd_double_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R]
    (P : α → Prop) [DecidablePred P] (Q : β → Prop) [DecidablePred Q]
    (hA : ∀ a ∈ A, Odd (B.filter (R a)).card ↔ P a)
    (hB : ∀ b ∈ B, Odd (A.filter (fun a => R a b)).card ↔ Q b) :
    Odd (A.filter P).card ↔ Odd (B.filter Q).card := by
  have hsum : ∑ a ∈ A, (B.filter (R a)).card = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : Odd (∑ a ∈ A, (B.filter (R a)).card) ↔ Odd (A.filter P).card := by
    rw [Finset.odd_sum_iff_odd_card_odd]
    exact iff_of_eq (congrArg Odd (congrArg Finset.card (Finset.filter_congr hA)))
  have h2 : Odd (∑ b ∈ B, (A.filter (fun a => R a b)).card) ↔ Odd (B.filter Q).card := by
    rw [Finset.odd_sum_iff_odd_card_odd]
    exact iff_of_eq (congrArg Odd (congrArg Finset.card (Finset.filter_congr hB)))
  rw [← h1, ← h2, hsum]

/-- Ky Fan boundary parity: under an antipodal boundary labeling without complementary adjacent
pairs, the number of `+1`-alternating boundary `(k - 1)`-simplices of `{-N, ..., N}^k` is odd! -/
private lemma odd_bdry_alt : ∀ (k : ℕ) {N : ℤ} (_ : 1 ≤ N)
    (lam : (Fin (k + 1) → ℤ) → ℤ)
    (_ : ∀ v, (∀ i, |v i| ≤ N) → lam v ≠ 0)
    (_ : ∀ v, (∀ i, |v i| ≤ N) → (∃ i, |v i| = N) → lam (-v) = -lam v)
    (_ : ∀ u v, (∀ i, |u i| ≤ N) → (∀ i, |v i| ≤ N) →
      (∀ i, 0 ≤ u i * v i) → (∀ i, |u i - v i| ≤ 1) → lam u + lam v ≠ 0),
    Odd (((gridFinset (k + 1) N).powerset.filter fun F =>
      IsBdry (k + 1) N F ∧ IsAltSimplex lam 1 F).card)
  | 0, N, hN, lam, hnz, hanti, _ => by
    classical
    let vpos : Fin 1 → ℤ := fun _ => N
    let vneg : Fin 1 → ℤ := fun _ => -N
    have hvneg : -vpos = vneg := rfl
    have hne : vpos ≠ vneg := fun e => by have := congrFun e 0; simp [vpos, vneg] at this; omega
    have hlnz : lam vpos ≠ 0 := hnz vpos (fun _ => by simp [vpos, abs_of_pos (by omega : 0 < N)])
    have hlanti : lam vneg = -lam vpos := by
      rw [← hvneg]; exact hanti vpos (fun _ => by simp [vpos, abs_of_pos (by omega : 0 < N)])
        ⟨0, by simp [vpos, abs_of_pos (by omega : 0 < N)]⟩
    have halt1 : ∀ v : Fin 1 → ℤ, IsAltSimplex lam 1 {v} ↔ 0 < lam v := by
      intro v; simp only [IsAltSimplex, IsAltSet, Finset.card_singleton, Finset.image_singleton,
        true_and]
      constructor
      · rintro ⟨g, hgm, _, hgs⟩
        let j0 : Fin ({v} : Finset (Fin 1 → ℤ)).card := ⟨0, by simp⟩
        have h1 := Finset.mem_singleton.mp (hgm j0)
        have h2 := hgs j0; have : (j0 : ℕ) = 0 := rfl; rw [this, h1] at h2; simpa using h2
      · intro hpos
        have hc1 : ({v} : Finset (Fin 1 → ℤ)).card = 1 := Finset.card_singleton v
        refine ⟨fun _ => lam v, fun _ => Finset.mem_singleton_self _,
          fun a b h => absurd (Fin.lt_def.mp h) (by have := a.2; have := b.2; omega),
          fun j => ?_⟩
        have hj0 : (j : ℕ) = 0 := by have := j.2; omega
        rw [hj0]; simpa using hpos
    have hbd1 : ∀ F : Finset (Fin 1 → ℤ), IsBdry 1 N F ↔ F = {vpos} ∨ F = {vneg} := by
      intro F; constructor
      · rintro ⟨hK, p, hp | hp⟩
        · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hK.1
          left; congr 1; funext i; fin_cases i; fin_cases p
          exact hp w (Finset.mem_singleton_self w)
        · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hK.1
          right; congr 1; funext i; fin_cases i; fin_cases p
          exact hp w (Finset.mem_singleton_self w)
      · have hmk : ∀ v : Fin 1 → ℤ, (v 0 = N ∨ v 0 = -N) → IsBdry 1 N {v} := fun v hv => by
          refine ⟨⟨by simp, fun u hu i => ?_, fun u hu w hw i => ?_, fun u hu w hw i => ?_,
            fun u hu w hw => Or.inl fun i => ?_⟩, 0, ?_⟩
          · rw [Finset.mem_singleton.mp hu]; fin_cases i
            rcases hv with h | h <;> simp [h, abs_of_pos (by omega : 0 < N)]
          · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]; exact mul_self_nonneg _
          · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]; simp
          · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
          · exact hv.imp (fun h w hw => by rw [Finset.mem_singleton.mp hw]; exact h)
              (fun h w hw => by rw [Finset.mem_singleton.mp hw]; exact h)
        rintro (rfl | rfl)
        · exact hmk vpos (Or.inl rfl)
        · exact hmk vneg (Or.inr rfl)
    let u₀ : Fin 1 → ℤ := if 0 < lam vpos then vpos else vneg
    have hfeq : ((gridFinset 1 N).powerset.filter fun F =>
        IsBdry 1 N F ∧ IsAltSimplex lam 1 F) = {{u₀}} := by
      ext F; simp only [Finset.mem_filter, Finset.mem_powerset, hbd1, Finset.mem_singleton]
      rcases lt_or_gt_of_ne hlnz with hn | hp
      · have hpos_neg : 0 < lam vneg := by omega
        simp only [u₀, if_neg (not_lt.mpr hn.le)]
        constructor
        · rintro ⟨_, rfl | rfl, ha⟩
          · rw [halt1] at ha; omega
          · rfl
        · rintro rfl; refine ⟨fun w hw => ?_, Or.inr rfl, (halt1 vneg).mpr hpos_neg⟩
          rw [Finset.mem_singleton.mp hw, mem_gridFinset]; intro i; fin_cases i
          simp [vneg, abs_of_pos (by omega : 0 < N)]
      · simp only [u₀, if_pos hp]
        constructor
        · rintro ⟨_, rfl | rfl, ha⟩
          · rfl
          · rw [halt1] at ha; omega
        · rintro rfl; refine ⟨fun w hw => ?_, Or.inl rfl, (halt1 vpos).mpr hp⟩
          rw [Finset.mem_singleton.mp hw, mem_gridFinset]; intro i; fin_cases i
          simp [vpos, abs_of_pos (by omega : 0 < N)]
    rw [hfeq, Finset.card_singleton]; exact odd_one
  | k + 1, N, hN, lam, hnz, hanti, hnocomp => by
    classical
    let G := gridFinset (k + 2) N
    let last := Fin.last (k + 1)
    let AllBdry := G.powerset.filter fun F => IsBdry (k + 2) N F
    let Hp := G.powerset.filter fun F => IsUpperBdry k N F
    let Hm := G.powerset.filter fun F => IsBdry (k + 2) N F ∧ ∀ w ∈ F, w last ≤ 0
    -- Partition AllBdry = Hp ⊔ Hm
    have hdisj : Disjoint Hp Hm := Finset.disjoint_left.mpr fun F h1 h2 => by
      have hu := (Finset.mem_filter.mp h1).2
      have hm := (Finset.mem_filter.mp h2).2
      have h0 : ∀ w ∈ F, w last = 0 := fun w hw => le_antisymm (hm.2 w hw) (hu.2 w hw)
      -- Contradicts F being an IsBdry (k+2) N (needs 2 constant coords: p with ±N, and last with 0)!
      obtain ⟨hK, p, hp⟩ := hu.1
      have hpl : p ≠ last := fun e => by
        subst e
        have ⟨w, hw⟩ : F.Nonempty := Finset.card_pos.mp (by rw [hK.1]; omega)
        have := h0 w hw; rcases hp with h | h <;> [have := h w hw; have := h w hw] <;> omega
      obtain ⟨w, _, hwmem, _, hwabs, hwl1⟩ := isKuhn_sorted hK
      have hd1 : ∀ i, |w (Fin.last (k + 1)) i| - |w 0 i| ≤ 1 := fun i => by
        rcases abs_diff_eq_of_same_sign (hK.2.2.1 (w 0) (hwmem 0) (w (Fin.last (k + 1))) (hwmem _) i)
          (hwabs 0 (Fin.last (k + 1)) (Fin.zero_le _) i)
          (hK.2.2.2.1 (w 0) (hwmem 0) (w (Fin.last (k + 1))) (hwmem _) i) with h | h <;> omega
      have hp0 : |w (Fin.last (k + 1)) p| - |w 0 p| = 0 := by
        rcases hp with h | h <;> simp [h _ (hwmem 0), h _ (hwmem _)]
      have hl0 : |w (Fin.last (k + 1)) last| - |w 0 last| = 0 := by
        simp [h0 _ (hwmem 0), h0 _ (hwmem _)]
      have h1 := Finset.add_sum_erase Finset.univ
        (fun i => |w (Fin.last (k + 1)) i| - |w 0 i|) (Finset.mem_univ p)
      have h2 := Finset.add_sum_erase (Finset.univ.erase p)
        (fun i => |w (Fin.last (k + 1)) i| - |w 0 i|)
        (Finset.mem_erase.mpr ⟨hpl.symm, Finset.mem_univ last⟩)
      have h3 := Finset.sum_le_sum (s := (Finset.univ.erase p).erase last) (fun i _ => hd1 i)
      have hsc : ((Finset.univ.erase p).erase last).card = k := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpl.symm, Finset.mem_univ last⟩),
          Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
        omega
      simp only [Finset.sum_const, hsc, nsmul_eq_mul, mul_one] at h3
      have htot : l1Norm (w (Fin.last (k + 1))) - l1Norm (w 0) =
          ∑ i, (|w (Fin.last (k + 1)) i| - |w 0 i|) := by simp [l1Norm, Finset.sum_sub_distrib]
      have htel := fin_sum_sub (fun j : Fin (k + 2) => l1Norm (w j))
      have hlb := Finset.sum_le_sum (s := Finset.univ (α := Fin (k + 1))) fun j _ =>
        (by have := hwl1 j.castSucc j.succ j.castSucc_lt_succ; omega :
          (1 : ℤ) ≤ l1Norm (w j.succ) - l1Norm (w j.castSucc))
      simp only [htel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hlb
      omega
    have hunion : AllBdry = Hp ∪ Hm := by
      ext F
      have hL : F ∈ AllBdry ↔ F ∈ G.powerset ∧ IsBdry (k + 2) N F := Finset.mem_filter
      have hP : F ∈ Hp ↔ F ∈ G.powerset ∧ IsBdry (k + 2) N F ∧ ∀ w ∈ F, 0 ≤ w last := Finset.mem_filter
      have hM : F ∈ Hm ↔ F ∈ G.powerset ∧ IsBdry (k + 2) N F ∧ ∀ w ∈ F, w last ≤ 0 := Finset.mem_filter
      rw [hL, Finset.mem_union, hP, hM]
      constructor
      · rintro ⟨hFG, hbd⟩
        by_cases hex : ∃ w ∈ F, 0 < w last
        · obtain ⟨w₀, hw₀, hpos⟩ := hex
          refine Or.inl ⟨hFG, hbd, fun w hw => ?_⟩
          have := hbd.1.2.2.1 w₀ hw₀ w hw last; nlinarith
        · push Not at hex; exact Or.inr ⟨hFG, hbd, hex⟩
      · rintro (⟨hFG, hbd, _⟩ | ⟨hFG, hbd, _⟩) <;> exact ⟨hFG, hbd⟩
    -- Antipodal bijection identifies (Hm.filter +alt) with (Hp.filter -alt)!
    have hanti_card : (Hm.filter fun F => IsAltSimplex lam 1 F).card =
        (Hp.filter fun F => IsAltSimplex lam (-1) F).card := by
      refine Finset.card_bij (fun F _ => F.image (- ·)) ?_ ?_ ?_
      · intro F hF
        obtain ⟨hFHm, halt⟩ := Finset.mem_filter.mp hF
        obtain ⟨_, ⟨hK, p, hp⟩, hle⟩ := Finset.mem_filter.mp hFHm
        have hnegK : IsKuhn (k + 2) N (k + 1) (F.image (- ·)) := by
          refine ⟨by rw [Finset.card_image_of_injective F neg_injective, hK.1]; omega, ?_, ?_, ?_, ?_⟩
          · intro u hu i; obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu; simpa using hK.2.1 u' hu' i
          · intro u hu v hv i
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
            simpa using hK.2.2.1 u' hu' v' hv' i
          · intro u hu v hv i
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
            have hd : |(-u') i - (-v') i| = |v' i - u' i| := by
              change |-u' i - -v' i| = |v' i - u' i|
              rw [show -u' i - -v' i = v' i - u' i by ring]
            rw [hd]; exact hK.2.2.2.1 v' hv' u' hu' i
          · intro u hu v hv
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
            exact (hK.2.2.2.2 u' hu' v' hv').imp (fun h i => by simpa using h i)
              (fun h i => by simpa using h i)
        have himg_lam : (F.image (- ·)).image lam = (F.image lam).image (- ·) := by
          ext y; simp only [Finset.mem_image]
          have hFl : ∀ w ∈ F, lam (-w) = -lam w := fun w hw =>
            hanti w (hK.2.1 w hw) ⟨p, by rcases hp with h | h <;>
              simp [h w hw, abs_of_pos (by omega : 0 < N)]⟩
          constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨lam w, ⟨w, hw, rfl⟩, (hFl w hw).symm⟩
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨-w, ⟨w, hw, rfl⟩, hFl w hw⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ⟨hnegK, p, ?_⟩, ?_⟩, ?_⟩
        · intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
          rw [mem_gridFinset]; intro i; simpa using hK.2.1 w hw i
        · rcases hp with h | h
          · exact Or.inr fun x hx => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx; exact neg_eq_iff_eq_neg.mpr (by simp [h w hw])
          · exact Or.inl fun x hx => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx; exact neg_eq_iff_eq_neg.mpr (by simp [h w hw])
        · intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx; exact neg_nonneg.mpr (hle w hw)
        · simp only [IsAltSimplex, himg_lam, Finset.card_image_of_injective F neg_injective]
          simpa using isAltSet_neg halt
      · intro F₁ _ F₂ _ h
        have hinv : ∀ A : Finset (Fin (k + 2) → ℤ), (A.image (- ·)).image (- ·) = A := fun A => by
          ext x; simp [Finset.mem_image]
        simpa [hinv] using congrArg (fun A => A.image (- ·)) h
      · intro F hF
        obtain ⟨hFHp, halt⟩ := Finset.mem_filter.mp hF
        obtain ⟨_, ⟨hK, p, hp⟩, hge⟩ := Finset.mem_filter.mp hFHp
        refine ⟨F.image (- ·), ?_, by ext x; simp⟩
        have hnegK : IsKuhn (k + 2) N (k + 1) (F.image (- ·)) := by
          refine ⟨by rw [Finset.card_image_of_injective F neg_injective, hK.1]; omega, ?_, ?_, ?_, ?_⟩
          · intro u hu i; obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu; simpa using hK.2.1 u' hu' i
          · intro u hu v hv i
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
            simpa using hK.2.2.1 u' hu' v' hv' i
          · intro u hu v hv i
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
            have hd : |(-u') i - (-v') i| = |v' i - u' i| := by
              change |-u' i - -v' i| = |v' i - u' i|
              rw [show -u' i - -v' i = v' i - u' i by ring]
            rw [hd]; exact hK.2.2.2.1 v' hv' u' hu' i
          · intro u hu v hv
            obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
            exact (hK.2.2.2.2 u' hu' v' hv').imp (fun h i => by simpa using h i)
              (fun h i => by simpa using h i)
        have himg_lam : (F.image (- ·)).image lam = (F.image lam).image (- ·) := by
          ext y; simp only [Finset.mem_image]
          have hFl : ∀ w ∈ F, lam (-w) = -lam w := fun w hw =>
            hanti w (hK.2.1 w hw) ⟨p, by rcases hp with h | h <;>
              simp [h w hw, abs_of_pos (by omega : 0 < N)]⟩
          constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨lam w, ⟨w, hw, rfl⟩, (hFl w hw).symm⟩
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨-w, ⟨w, hw, rfl⟩, hFl w hw⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ⟨hnegK, p, ?_⟩, ?_⟩, ?_⟩
        · intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
          rw [mem_gridFinset]; intro i; simpa using hK.2.1 w hw i
        · simp only [Finset.forall_mem_image]
          rcases hp with h | h
          · exact Or.inr fun w hw => neg_eq_iff_eq_neg.mpr (by simp [h w hw])
          · exact Or.inl fun w hw => neg_eq_iff_eq_neg.mpr (by simp [h w hw])
        · simp only [Finset.forall_mem_image]; exact fun w hw => neg_nonpos.mpr (hge w hw)
        · simp only [IsAltSimplex, himg_lam, Finset.card_image_of_injective F neg_injective]
          simpa using isAltSet_neg halt
    -- Combine: (AllBdry.filter +alt).card = (Hp.filter (+alt ∨ -alt)).card!
    have hsplit : (G.powerset.filter fun F => IsBdry (k + 2) N F ∧ IsAltSimplex lam 1 F).card =
        (Hp.filter fun F => IsAltSimplex lam 1 F ∨ IsAltSimplex lam (-1) F).card := by
      have h1 : (G.powerset.filter fun F => IsBdry (k + 2) N F ∧ IsAltSimplex lam 1 F) =
          AllBdry.filter (fun F => IsAltSimplex lam 1 F) := by
        ext F; simp [AllBdry, and_assoc]
      rw [h1, hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), hanti_card,
        ← Finset.card_union_of_disjoint, ← Finset.filter_or]
      refine Finset.disjoint_left.mpr fun F h1 h2 => ?_
      have hK := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1.1
      exact isAltSet_disjoint (by rw [hK.1]; omega)
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    rw [hsplit]
    -- Double count pairs (F ∈ Hp, E ∈ Sub) with E ⊆ F and IsAltSimplex lam 1 E!
    let Sub := G.powerset.filter fun E =>
      IsKuhn (k + 2) N k E ∧
      (∃ p : Fin (k + 2), (∀ w ∈ E, w p = N) ∨ (∀ w ∈ E, w p = -N)) ∧
      (∀ w ∈ E, 0 ≤ w last) ∧
      IsAltSimplex lam 1 E
    have hdc := odd_double_count Hp Sub (fun F E => E ⊆ F)
      (fun F => IsAltSimplex lam 1 F ∨ IsAltSimplex lam (-1) F)
      (fun E => ∀ w ∈ E, w last = 0)
      (fun F hF => by
        have hFu := (Finset.mem_filter.mp hF).2
        have hFG := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
        have hK := hFu.1.1
        have hbij : (Sub.filter fun E => E ⊆ F).card =
            (F.filter fun v => IsAltSimplex lam 1 (F.erase v)).card := by
          symm
          refine Finset.card_bij (fun v _ => F.erase v) ?_ ?_ ?_
          · intro v hv
            have hvF := (Finset.mem_filter.mp hv).1
            have halt := (Finset.mem_filter.mp hv).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v F).trans hFG),
               isKuhn_subset hK (Finset.erase_subset v F)
                 (by rw [Finset.card_erase_of_mem hvF, hK.1]; omega),
               by obtain ⟨p, hp⟩ := hFu.1.2
                  exact ⟨p, hp.imp (fun h w hw => h w (Finset.erase_subset v F hw))
                    (fun h w hw => h w (Finset.erase_subset v F hw))⟩,
               fun w hw => hFu.2 w (Finset.erase_subset v F hw), halt⟩,
              Finset.erase_subset v F⟩
          · intro v₁ hv₁ v₂ hv₂ heq
            have h1 := (Finset.mem_filter.mp hv₁).1
            have h2 := (Finset.mem_filter.mp hv₂).1
            by_contra hne
            have : v₁ ∈ F.erase v₂ := Finset.mem_erase.mpr ⟨hne, h1⟩
            rw [← heq] at this; exact (Finset.mem_erase.mp this).1 rfl
          · intro E hE
            have hEF := (Finset.mem_filter.mp hE).2
            have hSub := (Finset.mem_filter.mp hE).1
            have hEc := (Finset.mem_filter.mp hSub).2.1.1
            have hdiff : (F \ E).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEF, hK.1, hEc]; omega
            obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
            have hvF : v ∈ F := (Finset.mem_sdiff.mp (by simp [hv] : v ∈ F \ E)).1
            have hEeq : F.erase v = E := by
              ext x; simp only [Finset.mem_erase]
              constructor
              · rintro ⟨hxv, hxF⟩; by_contra hxE
                have : x ∈ F \ E := Finset.mem_sdiff.mpr ⟨hxF, hxE⟩
                rw [hv, Finset.mem_singleton] at this; exact hxv this
              · intro hxE; refine ⟨fun e => ?_, hEF hxE⟩
                subst e; exact (Finset.mem_sdiff.mp (by simp [hv] : x ∈ F \ E)).2 hxE
            exact ⟨v, Finset.mem_filter.mpr ⟨hvF, hEeq.symm ▸ (Finset.mem_filter.mp hSub).2.2.2.2⟩,
              hEeq⟩
        rw [hbij]
        exact odd_alt_facets_iff lam hK.1
          (fun v hv => hnz v (hK.2.1 v hv))
          (fun u hu v hv => hnocomp u v (hK.2.1 u hu) (hK.2.1 v hv)
            (hK.2.2.1 u hu v hv) (hK.2.2.2.1 u hu v hv)))
      (fun E hE => by
        obtain ⟨hEG, hEK, hEf, hEup, _⟩ := Finset.mem_filter.mp hE
        have hEG' := Finset.mem_powerset.mp hEG
        have hbij : (Hp.filter fun F => E ⊆ F).card =
            (G.filter fun u => u ∉ E ∧ IsUpperBdry k N (insert u E)).card := by
          symm
          refine Finset.card_bij (fun u _ => insert u E) ?_ ?_ ?_
          · intro u hu
            obtain ⟨huG, _, hup'⟩ := Finset.mem_filter.mp hu
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨huG, hEG'⟩), hup'⟩,
              Finset.subset_insert u E⟩
          · intro u₁ hu₁ u₂ hu₂ heq
            have h1 := (Finset.mem_filter.mp hu₁).2.1
            have h2 := (Finset.mem_filter.mp hu₂).2.1
            have : u₁ ∈ insert u₂ E := heq ▸ Finset.mem_insert_self u₁ E
            rcases Finset.mem_insert.mp this with h | h
            · exact h
            · exact absurd h h1
          · intro F hF
            have hEF := (Finset.mem_filter.mp hF).2
            have hFH := Finset.mem_filter.mp (Finset.mem_filter.mp hF).1
            have hdiff : (F \ E).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEF, hFH.2.1.1.1, hEK.1]; omega
            obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdiff
            have hum : u ∈ F \ E := by simp [hu]
            obtain ⟨huF, huE⟩ := Finset.mem_sdiff.mp hum
            have hins : insert u E = F := by
              ext x; simp only [Finset.mem_insert]
              constructor
              · rintro (rfl | hx); · exact huF
                · exact hEF hx
              · intro hxF; by_cases hxE : x ∈ E; · exact Or.inr hxE
                · left; have : x ∈ F \ E := Finset.mem_sdiff.mpr ⟨hxF, hxE⟩
                  simpa [hu] using this
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hFH.1 huF, huE,
              hins.symm ▸ hFH.2⟩, hins⟩
        rw [hbij, card_upperBdry_extensions hN hEK hEf hEup]
        by_cases h : ∀ w ∈ E, w last = 0
        · rw [if_pos h]; exact iff_of_true odd_one h
        · rw [if_neg h]; exact iff_of_false (by decide) h)
    rw [hdc]
    -- Identify (Sub.filter equator) with boundary k-simplices of {-N, ..., N}^{k+1} under lam' v = lam (insIdx last 0 v)!
    let lam' : (Fin (k + 1) → ℤ) → ℤ := fun v => lam (insIdx last 0 v)
    have hih := odd_bdry_alt k hN lam'
      (fun v hv => hnz _ (last.succAboveCases (by simp [insIdx]; omega) (fun i => by simpa [insIdx] using hv i)))
      (fun v hv ⟨i, hi⟩ => by
        have hneg : -(insIdx last 0 v) = insIdx last 0 (-v) := by
          funext t; exact last.succAboveCases (by simp [insIdx]) (fun j => by simp [insIdx]) t
        simp only [lam', ← hneg]
        exact hanti _ (last.succAboveCases (by simp [insIdx]; omega) (fun j => by simpa [insIdx] using hv j))
          ⟨last.succAbove i, by simpa [insIdx] using hi⟩)
      (fun u v hu hv hs hd =>
        hnocomp _ _
          (last.succAboveCases (by simp [insIdx]; omega) (fun i => by simpa [insIdx] using hu i))
          (last.succAboveCases (by simp [insIdx]; omega) (fun i => by simpa [insIdx] using hv i))
          (last.succAboveCases (by simp [insIdx]) (fun i => by simpa [insIdx] using hs i))
          (last.succAboveCases (by simp [insIdx]) (fun i => by simpa [insIdx] using hd i)))
    have hcard_eq : (Sub.filter fun E => ∀ w ∈ E, w last = 0).card =
        ((gridFinset (k + 1) N).powerset.filter fun E0 =>
          IsBdry (k + 1) N E0 ∧ IsAltSimplex lam' 1 E0).card := by
      have hinj : Function.Injective (insIdx last (0 : ℤ)) := fun u v h => by
        simpa [dropIdx_insIdx] using congrArg (dropIdx last) h
      symm
      refine Finset.card_bij (fun E0 _ => E0.image (insIdx last 0)) ?_ ?_ ?_
      · intro E0 hE0
        obtain ⟨hE0G, ⟨hK0, q, hq⟩, halt0⟩ := Finset.mem_filter.mp hE0
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          (isKuhn_insIdx_iff (by simp; omega) last E0).mpr hK0,
          ⟨last.succAbove q, ?_⟩, ?_, ?_⟩, ?_⟩
        · intro w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          rw [mem_gridFinset]; exact last.succAboveCases (by simp [insIdx]; omega)
            (fun i => by simpa [insIdx] using hK0.2.1 v hv i)
        · simp only [Finset.forall_mem_image]
          exact hq.imp (fun h v hv => by simpa [insIdx] using h v hv)
            (fun h v hv => by simpa [insIdx] using h v hv)
        · simp [insIdx]
        · simp only [IsAltSimplex, Finset.image_image, Finset.card_image_of_injective E0 hinj]
          exact halt0
        · simp [insIdx]
      · intro E1 _ E2 _ h
        have hinv : ∀ A : Finset (Fin (k + 1) → ℤ), (A.image (insIdx last 0)).image (dropIdx last) = A :=
          fun A => by ext v; simp [dropIdx_insIdx]
        simpa [hinv] using congrArg (fun A => A.image (dropIdx last)) h
      · intro E hE
        obtain ⟨hES, heq0⟩ := Finset.mem_filter.mp hE
        obtain ⟨_, hEK, ⟨p, hp⟩, _, halt⟩ := Finset.mem_filter.mp hES
        let E0 := E.image (dropIdx last)
        have himg : E0.image (insIdx last 0) = E := by
          ext w; simp only [E0, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩; rwa [insIdx_dropIdx last (heq0 w' hw')]
          · intro hw; exact ⟨dropIdx last w, ⟨w, hw, rfl⟩, insIdx_dropIdx last (heq0 w hw)⟩
        have hK0 : IsKuhn (k + 1) N k E0 :=
          (isKuhn_insIdx_iff (by simp; omega) last E0).mp (himg.symm ▸ hEK)
        have hpl : p ≠ last := fun e => by
          subst e
          obtain ⟨w, hw⟩ : E.Nonempty := Finset.card_pos.mp (by rw [hEK.1]; omega)
          have := heq0 w hw; rcases hp with h | h <;> [have := h w hw; have := h w hw] <;> omega
        obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hpl
        refine ⟨E0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun v hv =>
            mem_gridFinset.mpr (hK0.2.1 v hv),
          ⟨hK0, q, hp.imp
            (fun h v hv => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv; simpa [dropIdx, hq] using h w hw)
            (fun h v hv => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv; simpa [dropIdx, hq] using h w hw)⟩,
          ?_⟩, himg⟩
        have halt' : IsAltSimplex lam 1 (E0.image (insIdx last 0)) := himg.symm ▸ halt
        simpa [IsAltSimplex, Finset.image_image, Finset.card_image_of_injective E0 hinj, Function.comp_def, lam'] using halt'
    rwa [hcard_eq]

/-- **Cubical Tucker's Lemma**: any labeling `lam : {-N, ..., N}^m → {±1, ..., ±m}` (`m ≥ 1`,
`N ≥ 1`) antipodal on the boundary assigns opposite labels `lam u + lam v = 0` to some pair `u, v`
with `|u i - v i| ≤ 1` for all `i`. -/
private theorem cubical_tucker {m : ℕ} (hm : 1 ≤ m) {N : ℤ} (hN : 1 ≤ N)
    (lam : (Fin m → ℤ) → ℤ)
    (hrange : ∀ v, (∀ i, |v i| ≤ N) → 1 ≤ |lam v| ∧ |lam v| ≤ m)
    (hanti : ∀ v, (∀ i, |v i| ≤ N) → (∃ i, |v i| = N) → lam (-v) = -lam v) :
    ∃ u v : Fin m → ℤ, (∀ i, |u i| ≤ N) ∧ (∀ i, |v i| ≤ N) ∧
      (∀ i, |u i - v i| ≤ 1) ∧ lam u + lam v = 0 := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  by_contra hno; push Not at hno
  have hnz : ∀ v, (∀ i, |v i| ≤ N) → lam v ≠ 0 := fun v hv e => by
    have := (hrange v hv).1; simp [e] at this
  have hodd_bdry := odd_bdry_alt k hN lam hnz hanti
    (fun u v hu hv _ hd => hno u v hu hv hd)
  -- Double count pairs (D ∈ Top, F ∈ Fac) with F ⊆ D and IsAltSimplex lam 1 F!
  let G := gridFinset (k + 1) N
  let Top := G.powerset.filter fun D => IsKuhn (k + 1) N (k + 1) D
  let Fac := G.powerset.filter fun F => IsKuhn (k + 1) N k F ∧ IsAltSimplex lam 1 F
  have hdc := odd_double_count Top Fac (fun D F => F ⊆ D)
    (fun D => IsAltSimplex lam 1 D ∨ IsAltSimplex lam (-1) D)
    (fun F => IsBdry (k + 1) N F)
    (fun D hD => by
      obtain ⟨hDG, hDK⟩ := Finset.mem_filter.mp hD
      have hDG' := Finset.mem_powerset.mp hDG
      have hbij : (Fac.filter fun F => F ⊆ D).card =
          (D.filter fun v => IsAltSimplex lam 1 (D.erase v)).card := by
        symm
        refine Finset.card_bij (fun v _ => D.erase v) ?_ ?_ ?_
        · intro v hv
          obtain ⟨hvD, halt⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v D).trans hDG'),
             isKuhn_subset hDK (Finset.erase_subset v D)
               (by rw [Finset.card_erase_of_mem hvD, hDK.1]; omega), halt⟩,
            Finset.erase_subset v D⟩
        · intro v₁ hv₁ v₂ hv₂ heq
          by_contra hne
          have : v₁ ∈ D.erase v₂ := Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hv₁).1⟩
          rw [← heq] at this; exact (Finset.mem_erase.mp this).1 rfl
        · intro F hF
          obtain ⟨hFF, hFD⟩ := Finset.mem_filter.mp hF
          obtain ⟨_, hFK, halt⟩ := Finset.mem_filter.mp hFF
          have hdiff : (D \ F).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFD, hDK.1, hFK.1]; omega
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
          have hvD : v ∈ D := (Finset.mem_sdiff.mp (by simp [hv] : v ∈ D \ F)).1
          have hFeq : D.erase v = F := by
            ext x; simp only [Finset.mem_erase]
            constructor
            · rintro ⟨hxv, hxD⟩; by_contra hxF
              have : x ∈ D \ F := Finset.mem_sdiff.mpr ⟨hxD, hxF⟩
              rw [hv, Finset.mem_singleton] at this; exact hxv this
            · intro hxF; refine ⟨fun e => ?_, hFD hxF⟩
              subst e; exact (Finset.mem_sdiff.mp (by simp [hv] : x ∈ D \ F)).2 hxF
          exact ⟨v, Finset.mem_filter.mpr ⟨hvD, hFeq.symm ▸ halt⟩, hFeq⟩
      rw [hbij]
      exact odd_alt_facets_iff lam hDK.1 (fun v hv => hnz v (hDK.2.1 v hv))
        (fun u hu v hv => hno u v (hDK.2.1 u hu) (hDK.2.1 v hv) (hDK.2.2.2.1 u hu v hv)))
    (fun F hF => by
      obtain ⟨hFG, hFK, _⟩ := Finset.mem_filter.mp hF
      have hFG' := Finset.mem_powerset.mp hFG
      have hbij : (Top.filter fun D => F ⊆ D).card =
          (G.filter fun u => u ∉ F ∧ IsKuhn (k + 1) N (k + 1) (insert u F)).card := by
        symm
        refine Finset.card_bij (fun u _ => insert u F) ?_ ?_ ?_
        · intro u hu
          obtain ⟨huG, _, hK'⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨huG, hFG'⟩), hK'⟩,
            Finset.subset_insert u F⟩
        · intro u₁ hu₁ u₂ _ heq
          have h1 := (Finset.mem_filter.mp hu₁).2.1
          have : u₁ ∈ insert u₂ F := heq ▸ Finset.mem_insert_self u₁ F
          exact (Finset.mem_insert.mp this).resolve_right h1
        · intro D hD
          obtain ⟨hDT, hFD⟩ := Finset.mem_filter.mp hD
          obtain ⟨hDG, hDK⟩ := Finset.mem_filter.mp hDT
          have hdiff : (D \ F).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFD, hDK.1, hFK.1]; omega
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hdiff
          obtain ⟨huD, huF⟩ := Finset.mem_sdiff.mp (by simp [hu] : u ∈ D \ F)
          have hins : insert u F = D := by
            ext x; simp only [Finset.mem_insert]
            constructor
            · rintro (rfl | hx); · exact huD
              · exact hFD hx
            · intro hxD; by_cases hxF : x ∈ F; · exact Or.inr hxF
              · left; have : x ∈ D \ F := Finset.mem_sdiff.mpr ⟨hxD, hxF⟩
                rw [hu, Finset.mem_singleton] at this; exact this
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hDG huD, huF, hins.symm ▸ hDK⟩,
            hins⟩
      rw [hbij, card_kuhn_extensions hN hFK]
      by_cases h : IsBdry (k + 1) N F <;> [rw [if_pos h]; rw [if_neg h]] <;> simp [h])
  -- Top.filter (+alt ∨ -alt) is EMPTY because D has k + 2 vertices while |lam| ∈ {1, ..., k + 1}!
  have hempty : (Top.filter fun D => IsAltSimplex lam 1 D ∨ IsAltSimplex lam (-1) D) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun D hD => ?_
    obtain ⟨hDT, halt⟩ := Finset.mem_filter.mp hD
    have hDK := (Finset.mem_filter.mp hDT).2
    have hno_alt : ∀ sgn : ℤ, ¬IsAltSimplex lam sgn D := by
      intro sgn ⟨_, g, hgm, hglt, _⟩
      have hsub : (D.image lam).image (fun x => |x|) ⊆ Finset.Icc (1 : ℤ) (k + 1) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_Icc.mpr (hrange v (hDK.2.1 v hv))
      have hinj : Function.Injective (fun j : Fin D.card => |g j|) := fun a b he => by
        rcases lt_trichotomy a b with h | h | h
        · linarith [hglt a b h]
        · exact h
        · linarith [hglt b a h]
      have hsub2 : Finset.univ.image (fun j : Fin D.card => |g j|) ⊆ Finset.Icc (1 : ℤ) (k + 1) :=
        fun y hy => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact hsub (Finset.mem_image_of_mem _ (hgm j))
      have hle := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hDK.1,
        Int.card_Icc] at hle
      omega
    exact halt.elim (hno_alt 1) (hno_alt (-1))
  have hfeq : (Fac.filter fun F => IsBdry (k + 1) N F) =
      (G.powerset.filter fun F => IsBdry (k + 1) N F ∧ IsAltSimplex lam 1 F) := by
    ext F; simp only [Fac, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h4, h3⟩; exact ⟨⟨h1, h4.1, h3⟩, h4⟩
  rw [hempty, hfeq] at hdc
  exact (by simp : ¬Odd (∅ : Finset _).card) (hdc.mpr hodd_bdry)

/-! ### Section 2. Borsuk Antipodal Theorem and Brouwer's Invariance of Domain -/

/-- **Borsuk No-Antipodal-Extension Theorem**: there is no continuous nowhere-zero map
`F : [-1, 1]^m → ℝ^m \ {0}` (`m ≥ 1`) satisfying `F (-x) = -F x` on `∂[-1, 1]^m`. -/
private theorem no_antipodal_extension {m : ℕ} (hm : 1 ≤ m) {F : (Fin m → ℝ) → (Fin m → ℝ)}
    (hF : ContinuousOn F (closedBall 0 1))
    (hnz : ∀ x ∈ closedBall (0 : Fin m → ℝ) 1, F x ≠ 0)
    (hanti : ∀ x ∈ sphere (0 : Fin m → ℝ) 1, F (-x) = -F x) : False := by
  have hK : IsCompact (closedBall (0 : Fin m → ℝ) 1) := isCompact_closedBall 0 1
  have hne : (closedBall (0 : Fin m → ℝ) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hF.norm
  have hε : 0 < ‖F x₀‖ := norm_pos_iff.mpr (hnz x₀ hx₀)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF) ‖F x₀‖ hε
  obtain ⟨N, hNgt⟩ := exists_nat_gt (1 / δ)
  have hNpos : 1 ≤ N := by
    by_contra h0; have : N = 0 := by omega
    subst this; simp at hNgt; linarith [one_div_pos.mpr hδ]
  have h1N : (1 : ℝ) / (N : ℝ) < δ := by
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hNp]
    have := (div_lt_iff₀ hδ).mp hNgt
    linarith [mul_comm (N : ℝ) δ]
  let pt : (Fin m → ℤ) → (Fin m → ℝ) := fun v i => (v i : ℝ) / (N : ℝ)
  have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt_mem : ∀ v, (∀ i, |v i| ≤ (N : ℤ)) → pt v ∈ closedBall (0 : Fin m → ℝ) 1 := by
    intro v hv; rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simp only [pt, Real.norm_eq_abs, abs_div, abs_of_pos hNp]
    rw [div_le_one hNp]; exact_mod_cast hv i
  have hex_max : ∀ v, (∀ i, |v i| ≤ (N : ℤ)) → ∃ i : Fin m, ‖F x₀‖ ≤ |F (pt v) i| := by
    intro v hv
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j : Fin m => |F (pt v) j|) Finset.univ_nonempty
    have hnorm : ‖F (pt v)‖ ≤ |F (pt v) i| :=
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => by simpa [Real.norm_eq_abs] using hi j (Finset.mem_univ j)
    exact ⟨i, le_trans (hmin (hpt_mem v hv)) hnorm⟩
  -- Pick canonical smallest index i with |F (pt v) i| ≥ ‖F x₀‖ (invariant under F ↦ -F!)
  let lam : (Fin m → ℤ) → ℤ := fun v =>
    if hv : ∀ i, |v i| ≤ (N : ℤ) then
      let S : Finset (Fin m) := Finset.univ.filter fun i => ‖F x₀‖ ≤ |F (pt v) i|
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex_max v hv; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ := S.min' hSne
      (if 0 ≤ F (pt v) i₀ then (1 : ℤ) else -1) * ((i₀ : ℕ) + 1 : ℤ)
    else 1
  obtain ⟨u, v, hu, hv, hdist, hcomp⟩ := cubical_tucker hm (by exact_mod_cast hNpos : (1 : ℤ) ≤ N) lam
    (fun v hv => by
      simp only [lam, dif_pos hv]
      set S : Finset (Fin m) := Finset.univ.filter fun i => ‖F x₀‖ ≤ |F (pt v) i|
      have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hex_max v hv; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let i₀ := S.min' hSne
      have hi₀ : i₀.1 < m := i₀.2
      rw [abs_mul, show |if 0 ≤ F (pt v) i₀ then (1 : ℤ) else -1| = 1 by split_ifs <;> simp,
        one_mul, abs_of_pos (by omega : (0 : ℤ) < (i₀ : ℕ) + 1)]
      omega)
    (fun v hv ⟨i, hi⟩ => by
      have hnv : ∀ j, |(-v) j| ≤ (N : ℤ) := fun j => by simpa using hv j
      have hpt_neg : pt (-v) = -pt v := by funext j; simp [pt, neg_div]
      have hsph : pt v ∈ sphere (0 : Fin m → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        refine le_antisymm (mem_closedBall_zero_iff.mp (hpt_mem v hv)) ?_
        refine le_trans ?_ (norm_le_pi_norm (pt v) i)
        simp only [pt, Real.norm_eq_abs, abs_div, abs_of_pos hNp]
        have : (|v i| : ℝ) = (N : ℝ) := by exact_mod_cast hi
        rw [this, div_self hNp.ne']
      have hFn : F (pt (-v)) = -F (pt v) := by rw [hpt_neg, hanti (pt v) hsph]
      simp only [lam, dif_pos hv, dif_pos hnv]
      have hSeq : (Finset.univ.filter fun j => ‖F x₀‖ ≤ |F (pt (-v)) j|) =
          (Finset.univ.filter fun j => ‖F x₀‖ ≤ |F (pt v) j|) := by
        ext j; simp [hFn]
      set S := Finset.univ.filter fun j => ‖F x₀‖ ≤ |F (pt v) j|
      have hSne : S.Nonempty := by obtain ⟨j, hj⟩ := hex_max v hv; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let i₀ := S.min' hSne
      have hmin_eq : (Finset.univ.filter fun j => ‖F x₀‖ ≤ |F (pt (-v)) j|).min' (hSeq ▸ hSne) = i₀ := by
        congr 1
      have hge : ‖F x₀‖ ≤ |F (pt v) i₀| := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hne0 : F (pt v) i₀ ≠ 0 := fun e => by rw [e, abs_zero] at hge; linarith
      rw [hmin_eq, hFn]; change (if 0 ≤ -F (pt v) i₀ then (1 : ℤ) else -1) * _ = _
      by_cases hp : 0 ≤ F (pt v) i₀
      · have hpos : 0 < F (pt v) i₀ := lt_of_le_of_ne hp hne0.symm
        rw [if_pos hp, if_neg (by linarith)]; ring
      · rw [if_neg hp, if_pos (by linarith)]; ring)
  -- Extract common coordinate i₀ with opposite signs and |F| ≥ ‖F x₀‖, contradicting huc!
  have habs_eq : |lam u| = |lam v| := by rw [show lam u = -lam v by omega, abs_neg]
  simp only [lam, dif_pos hu, dif_pos hv] at hcomp habs_eq
  set Su := Finset.univ.filter fun j => ‖F x₀‖ ≤ |F (pt u) j|
  set Sv := Finset.univ.filter fun j => ‖F x₀‖ ≤ |F (pt v) j|
  have hSune : Su.Nonempty := by obtain ⟨j, hj⟩ := hex_max u hu; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hSvne : Sv.Nonempty := by obtain ⟨j, hj⟩ := hex_max v hv; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  set iu := Su.min' hSune
  set iv := Sv.min' hSvne
  rw [abs_mul, abs_mul, show |if 0 ≤ F (pt u) iu then (1 : ℤ) else -1| = 1 by split_ifs <;> simp,
    show |if 0 ≤ F (pt v) iv then (1 : ℤ) else -1| = 1 by split_ifs <;> simp,
    one_mul, one_mul, abs_of_pos (by omega), abs_of_pos (by omega)] at habs_eq
  have hi_eq : iu = iv := Fin.ext (by omega)
  have hfu : ‖F x₀‖ ≤ |F (pt u) iu| := (Finset.mem_filter.mp (Finset.min'_mem Su hSune)).2
  have hfv : ‖F x₀‖ ≤ |F (pt v) iu| := hi_eq ▸ (Finset.mem_filter.mp (Finset.min'_mem Sv hSvne)).2
  rw [← hi_eq] at hcomp
  have hopp : (if 0 ≤ F (pt u) iu then (1 : ℤ) else -1) +
      (if 0 ≤ F (pt v) iu then (1 : ℤ) else -1) = 0 := by
    have hpos : ((iu : ℕ) + 1 : ℤ) ≠ 0 := by omega
    exact mul_right_cancel₀ hpos (by linarith)
  have hbig : 2 * ‖F x₀‖ ≤ |F (pt u) iu - F (pt v) iu| := by
    by_cases hpu : 0 ≤ F (pt u) iu
    · rw [if_pos hpu] at hopp
      have hpv : ¬(0 ≤ F (pt v) iu) := fun h => by rw [if_pos h] at hopp; omega
      push Not at hpv
      rw [abs_of_nonneg hpu] at hfu; rw [abs_of_neg hpv] at hfv
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [if_neg hpu] at hopp
      have hpv : 0 ≤ F (pt v) iu := by by_contra h; rw [if_neg h] at hopp; omega
      push Not at hpu
      rw [abs_of_neg hpu] at hfu; rw [abs_of_nonneg hpv] at hfv
      rw [abs_of_nonpos (by linarith)]; linarith
  have hpt_dist : dist (pt u) (pt v) < δ := by
    refine lt_of_le_of_lt ?_ h1N
    rw [dist_pi_le_iff (div_nonneg zero_le_one hNp.le)]
    intro j
    simp only [pt, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hNp]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdist j) hNp.le
  have hsmall : dist (F (pt u)) (F (pt v)) < ‖F x₀‖ :=
    huc (pt u) (hpt_mem u hu) (pt v) (hpt_mem v hv) hpt_dist
  have hcoord : |F (pt u) iu - F (pt v) iu| < ‖F x₀‖ :=
    lt_of_le_of_lt (norm_le_pi_norm (F (pt u) - F (pt v)) iu) hsmall
  linarith

/-- Core closed-ball lemma for Invariance of Domain: if `f : [-1, 1]^m → ℝ^m` is continuous and
injective, then `f '' [-1, 1]^m` contains an open neighborhood of `f 0`. -/
private lemma nhds_image_closedBall {m : ℕ} (hm : 1 ≤ m) {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : Set.InjOn f (closedBall 0 1)) :
    ∃ U : Set (Fin m → ℝ), IsOpen U ∧ f 0 ∈ U ∧ U ⊆ f '' closedBall 0 1 := by
  let K : Set (Fin m → ℝ) := f '' sphere 0 1
  have hK_closed : IsClosed K :=
    ((isCompact_sphere (0 : Fin m → ℝ) 1).image_of_continuousOn
      (hf.mono sphere_subset_closedBall)).isClosed
  have h0B : (0 : Fin m → ℝ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hp_notK : f 0 ∉ K := by
    rintro ⟨x, hx, hfx⟩
    have := hinj (sphere_subset_closedBall hx) h0B hfx
    simp [this] at hx
  let U : Set (Fin m → ℝ) := connectedComponentIn Kᶜ (f 0)
  have hU_open : IsOpen U := hK_closed.isOpen_compl.connectedComponentIn
  have hpU : f 0 ∈ U := mem_connectedComponentIn hp_notK
  refine ⟨U, hU_open, hpU, fun q hq => ?_⟩
  by_contra hq_not
  have hU_conn : IsConnected U :=
    ⟨⟨f 0, hpU⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγU⟩ := (hU_open.isConnected_iff_isPathConnected.mp hU_conn).joinedIn
    (f 0) hpU q hq
  have hγ0 : γ 0 = f 0 := γ.source
  have hγ1 : γ 1 = q := γ.target
  have hγ_notK : ∀ t, γ t ∉ K := fun t => connectedComponentIn_subset Kᶜ (f 0) (hγU t)
  -- Piece together F : closedBall 0 1 → ℝ^m \ {0} antipodal on sphere 0 1!
  let B1 : Set (Fin m → ℝ) := {y ∈ closedBall 0 1 | ‖y‖ ≤ 1 / 3}
  let B2 : Set (Fin m → ℝ) := {y ∈ closedBall 0 1 | 1 / 3 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 / 3}
  let B3 : Set (Fin m → ℝ) := {y ∈ closedBall 0 1 | 2 / 3 ≤ ‖y‖}
  let clampI : ℝ → unitInterval := fun s => Set.projIcc 0 1 zero_le_one s
  let F1 : (Fin m → ℝ) → (Fin m → ℝ) := fun y => f ((3 : ℝ) • y) - q
  let F2 : (Fin m → ℝ) → (Fin m → ℝ) := fun y => f (‖y‖⁻¹ • y) - γ (clampI (2 - 3 * ‖y‖))
  let F3 : (Fin m → ℝ) → (Fin m → ℝ) := fun y =>
    f ((1 / (‖y‖ * (3 * ‖y‖ - 1))) • y) - f ((-(3 * ‖y‖ - 2) / (‖y‖ * (3 * ‖y‖ - 1))) • y)
  let F : (Fin m → ℝ) → (Fin m → ℝ) := fun y =>
    if ‖y‖ ≤ 1 / 3 then F1 y else if ‖y‖ ≤ 2 / 3 then F2 y else F3 y
  have h12 : ∀ y : Fin m → ℝ, ‖y‖ = 1 / 3 → F1 y = F2 y := by
    intro y hy
    have hcl : clampI (2 - 3 * ‖y‖) = 1 := Subtype.ext (by
      rw [hy]; norm_num [clampI, Set.projIcc])
    change f ((3 : ℝ) • y) - q = f (‖y‖⁻¹ • y) - γ (clampI (2 - 3 * ‖y‖))
    rw [hcl, hγ1, hy]; norm_num
  have h23 : ∀ y : Fin m → ℝ, ‖y‖ = 2 / 3 → F2 y = F3 y := by
    intro y hy
    have hcl : clampI (2 - 3 * ‖y‖) = 0 := Subtype.ext (by
      rw [hy]; norm_num [clampI, Set.projIcc])
    change f (‖y‖⁻¹ • y) - γ (clampI (2 - 3 * ‖y‖)) =
      f ((1 / (‖y‖ * (3 * ‖y‖ - 1))) • y) - f ((-(3 * ‖y‖ - 2) / (‖y‖ * (3 * ‖y‖ - 1))) • y)
    rw [hcl, hγ0, hy]; norm_num
  have hF1c : ContinuousOn F1 B1 :=
    (hf.comp (show Continuous fun y : Fin m → ℝ => (3 : ℝ) • y by fun_prop).continuousOn fun y hy => by
      rw [mem_closedBall_zero_iff]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [hy.2]).sub continuousOn_const
  have hF2c : ContinuousOn F2 B2 := by
    have hsp : MapsTo (fun y : Fin m → ℝ => ‖y‖⁻¹ • y) B2 (closedBall 0 1) := fun y hy => by
      have hp : 0 < ‖y‖ := by linarith [hy.2.1]
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    have hcn : ContinuousOn (fun y : Fin m → ℝ => ‖y‖⁻¹ • y) B2 :=
      (continuousOn_id.norm.inv₀ fun y hy => ne_of_gt (by linarith [hy.2.1] : (0 : ℝ) < ‖y‖)).smul continuousOn_id
    exact (hf.comp hcn hsp).sub
      (γ.continuous.comp (continuous_projIcc.comp
        (continuous_const.sub (continuous_const.mul continuous_norm)))).continuousOn
  have hF3c : ContinuousOn F3 B3 := by
    have hden : ∀ y ∈ B3, ‖y‖ * (3 * ‖y‖ - 1) ≠ 0 := fun y hy =>
      mul_ne_zero (by linarith [hy.2]) (by linarith [hy.2])
    have hc1 : ContinuousOn (fun y : Fin m → ℝ => (1 / (‖y‖ * (3 * ‖y‖ - 1))) • y) B3 :=
      (continuousOn_const.div
        (continuousOn_id.norm.mul ((continuousOn_const.mul continuousOn_id.norm).sub continuousOn_const))
        hden).smul continuousOn_id
    have hc2 : ContinuousOn (fun y : Fin m → ℝ =>
        (-(3 * ‖y‖ - 2) / (‖y‖ * (3 * ‖y‖ - 1))) • y) B3 :=
      ((((continuousOn_const.mul continuousOn_id.norm).sub continuousOn_const).neg).div
        (continuousOn_id.norm.mul ((continuousOn_const.mul continuousOn_id.norm).sub continuousOn_const))
        hden).smul continuousOn_id
    have hm1 : MapsTo (fun y : Fin m → ℝ => (1 / (‖y‖ * (3 * ‖y‖ - 1))) • y) B3 (closedBall 0 1) := by
      intro y hy
      have hr : 2 / 3 ≤ ‖y‖ := hy.2
      have hp : 0 < ‖y‖ := by linarith
      have hd : 0 < 3 * ‖y‖ - 1 := by linarith
      have hpos : 0 ≤ 1 / (‖y‖ * (3 * ‖y‖ - 1)) := by positivity
      rw [mem_closedBall_zero_iff]
      rw [norm_smul, Real.norm_of_nonneg hpos, show 1 / (‖y‖ * (3 * ‖y‖ - 1)) * ‖y‖ = 1 / (3 * ‖y‖ - 1) by field_simp]
      exact div_le_one_of_le₀ (by linarith) hd.le
    have hm2 : MapsTo (fun y : Fin m → ℝ =>
        (-(3 * ‖y‖ - 2) / (‖y‖ * (3 * ‖y‖ - 1))) • y) B3 (closedBall 0 1) := by
      intro y hy
      have hr : 2 / 3 ≤ ‖y‖ := hy.2
      have hpos : 0 < ‖y‖ := by linarith
      have hd : 0 < 3 * ‖y‖ - 1 := by linarith
      rw [mem_closedBall_zero_iff]
      rw [norm_smul, Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg (by linarith) (mul_pos hpos hd).le),
        show (3 * ‖y‖ - 2) / (‖y‖ * (3 * ‖y‖ - 1)) * ‖y‖ = (3 * ‖y‖ - 2) / (3 * ‖y‖ - 1) by field_simp]
      exact div_le_one_of_le₀ (by linarith) hd.le
    exact (hf.comp hc1 hm1).sub (hf.comp hc2 hm2)
  have hB1cl : IsClosed B1 := IsClosed.inter isClosed_closedBall (isClosed_le continuous_norm continuous_const)
  have hB2cl : IsClosed B2 := IsClosed.inter isClosed_closedBall
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hB3cl : IsClosed B3 := IsClosed.inter isClosed_closedBall (isClosed_le continuous_const continuous_norm)
  have hFc1 : ContinuousOn F B1 := hF1c.congr fun y hy => if_pos hy.2
  have hFc2 : ContinuousOn F B2 := hF2c.congr fun y hy => by
    simp only [F]; split_ifs with h1 h2
    · exact h12 y (le_antisymm h1 hy.2.1)
    · rfl
    · linarith [hy.2.2]
  have hFc3 : ContinuousOn F B3 := hF3c.congr fun y hy => by
    simp only [F]; split_ifs with h1 h2
    · linarith [hy.2]
    · exact h23 y (le_antisymm h2 hy.2)
    · rfl
  have hcover : closedBall (0 : Fin m → ℝ) 1 = B1 ∪ B2 ∪ B3 := by
    ext y; simp only [B1, B2, B3, mem_union, mem_ofPred_eq]
    constructor
    · intro hy
      by_cases h1 : ‖y‖ ≤ 1 / 3; · exact Or.inl (Or.inl ⟨hy, h1⟩)
      · by_cases h2 : ‖y‖ ≤ 2 / 3; · exact Or.inl (Or.inr ⟨hy, le_of_not_ge h1, h2⟩)
        · exact Or.inr ⟨hy, le_of_not_ge h2⟩
    · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [hcover]
    exact (hFc1.union_of_isClosed hFc2 hB1cl hB2cl).union_of_isClosed hFc3 (hB1cl.union hB2cl) hB3cl
  refine no_antipodal_extension hm hFc (fun y hy => ?_) (fun y hy => ?_)
  · simp only [F]; split_ifs with h1 h2
    · simp only [F1, sub_ne_zero]; intro heq
      refine hq_not ⟨(3 : ℝ) • y, ?_, heq⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    · simp only [F2, sub_ne_zero]; intro heq
      have hp : 0 < ‖y‖ := by linarith
      refine hγ_notK _ ⟨‖y‖⁻¹ • y, ?_, heq⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    · simp only [F3, sub_ne_zero]; intro heq
      have hr : 2 / 3 < ‖y‖ := lt_of_not_ge h2
      have hp : 0 < ‖y‖ := by linarith
      have hd : 0 < 3 * ‖y‖ - 1 := by linarith
      have hm1 : (1 / (‖y‖ * (3 * ‖y‖ - 1))) • y ∈ closedBall (0 : Fin m → ℝ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
          show 1 / (‖y‖ * (3 * ‖y‖ - 1)) * ‖y‖ = 1 / (3 * ‖y‖ - 1) by field_simp]
        exact div_le_one_of_le₀ (by linarith) hd.le
      have hm2 : (-(3 * ‖y‖ - 2) / (‖y‖ * (3 * ‖y‖ - 1))) • y ∈ closedBall (0 : Fin m → ℝ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, neg_div, abs_neg,
          abs_of_nonneg (div_nonneg (by linarith) (mul_pos hp hd).le),
          show (3 * ‖y‖ - 2) / (‖y‖ * (3 * ‖y‖ - 1)) * ‖y‖ = (3 * ‖y‖ - 2) / (3 * ‖y‖ - 1) by field_simp]
        exact div_le_one_of_le₀ (by linarith) hd.le
      have heq_arg := hinj hm1 hm2 heq
      have hdiff : ((1 / (‖y‖ * (3 * ‖y‖ - 1)) - (-(3 * ‖y‖ - 2) / (‖y‖ * (3 * ‖y‖ - 1)))) : ℝ) • y = 0 := by
        rw [sub_smul, heq_arg, sub_self]
      rcases smul_eq_zero.mp hdiff with hc | hy0
      · rw [← sub_div, div_eq_zero_iff] at hc
        rcases hc with hc | hc
        · linarith
        · exact mul_ne_zero hp.ne' hd.ne' hc
      · simp [hy0] at hp
  · have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hny1 : ‖-y‖ = 1 := by rw [norm_neg, hy1]
    simp only [F, hy1, hny1, show ¬((1 : ℝ) ≤ 1 / 3) by norm_num,
      show ¬((1 : ℝ) ≤ 2 / 3) by norm_num, ↓reduceIte, F3]
    norm_num [smul_neg, neg_smul]

/-- **Brouwer's Invariance of Domain**: a continuous injective map `f : U → ℝ^m` on an open set
`U ⊆ ℝ^m` has open image. -/
private theorem invariance_of_domain {m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} (hf : ContinuousOn f U) (hinj : Set.InjOn f U) :
    IsOpen (f '' U) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · by_cases hne : (f '' U).Nonempty
    · obtain ⟨y, hy⟩ := hne
      convert isOpen_univ
      exact eq_univ_of_forall fun z => by rwa [Subsingleton.elim z y]
    · rw [not_nonempty_iff_eq_empty.mp hne]; exact isOpen_empty
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp hU x hx
    let r : ℝ := δ / 2
    have hr : 0 < r := half_pos hδ
    have hsub : closedBall x r ⊆ U := (closedBall_subset_ball (half_lt_self hδ)).trans hB
    let g : (Fin m → ℝ) → (Fin m → ℝ) := fun y => f (x + r • y)
    have hmap : MapsTo (fun y : Fin m → ℝ => x + r • y) (closedBall 0 1) (closedBall x r) := by
      intro y hy
      rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
      simpa [mul_one] using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hr.le
    have hgc : ContinuousOn g (closedBall 0 1) :=
      hf.comp (show Continuous fun y : Fin m → ℝ => x + r • y by fun_prop).continuousOn
        fun y hy => hsub (hmap hy)
    obtain ⟨V, hVo, hg0, hVsub⟩ := nhds_image_closedBall hm (f := g) hgc
      (fun y₁ hy₁ y₂ hy₂ he =>
        smul_right_injective _ hr.ne' (add_left_cancel (hinj (hsub (hmap hy₁)) (hsub (hmap hy₂)) he)))
    have hfx : f x ∈ V := by simpa [g] using hg0
    refine Filter.mem_of_superset (hVo.mem_nhds hfx) (hVsub.trans ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨x + r • y, hsub (hmap hy), rfl⟩

/-- No nonempty open subset of `ℝ^m` embeds continuously and injectively into `ℝ^r` for `r < m`. -/
private theorem no_inj_open_into_lower {m r : ℕ} (hr : r < m) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) {f : (Fin m → ℝ) → (Fin r → ℝ)} (hf : ContinuousOn f U)
    (hinj : Set.InjOn f U) : False := by
  let pad : (Fin r → ℝ) → (Fin m → ℝ) := fun z i => if h : i.1 < r then z ⟨i.1, h⟩ else 0
  have hpad_c : Continuous pad := continuous_pi fun i => by
    simp only [pad]; split_ifs; · exact continuous_apply _
    · exact continuous_const
  have hpad_inj : Function.Injective pad := fun z₁ z₂ he => funext fun j => by
    have := congrFun he ⟨j.1, lt_trans j.2 hr⟩
    simpa [pad, j.2] using this
  have hopen : IsOpen ((pad ∘ f) '' U) :=
    invariance_of_domain hU (hpad_c.comp_continuousOn hf) (hpad_inj.comp_injOn hinj)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (pad (f x₀)) ⟨x₀, hx₀, rfl⟩
  let i₀ : Fin m := ⟨r, hr⟩
  let w : Fin m → ℝ := Function.update (pad (f x₀)) i₀ (ε / 2)
  have hw : w ∈ ball (pad (f x₀)) ε := by
    rw [mem_ball, dist_pi_lt_iff hε]
    intro i; by_cases hi : i = i₀
    · subst hi; simp [w, i₀, pad, abs_of_pos hε, half_lt_self hε]
    · simp [w, hi, hε]
  obtain ⟨x, _, hwx⟩ := hball hw
  have := congrFun hwx i₀
  simp [pad, i₀, w] at this
  linarith

/-! ### Section A. Punctured spheres and l2/linf sphere homeomorphism -/

/-- Homeomorphism between the `ℓ_∞` unit sphere in `Fin (k + 1) → ℝ` and `stdSphere k`. -/
private noncomputable def linfSphereHomeomorph (k : ℕ) :
    Metric.sphere (0 : Fin (k + 1) → ℝ) 1 ≃ₜ stdSphere k where
  toFun x :=
    let v : EuclideanSpace ℝ (Fin (k + 1)) := (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm x.1
    ⟨‖v‖⁻¹ • v, by
      have hx : ‖x.1‖ = 1 := by simp [mem_sphere_zero_iff_norm.mp x.2]
      have hne : v ≠ 0 := fun hv => by
        have : x.1 = 0 := congrArg (WithLp.equiv 2 (Fin (k + 1) → ℝ)) hv
        simp [this] at hx
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
  invFun y :=
    let w : Fin (k + 1) → ℝ := WithLp.equiv 2 (Fin (k + 1) → ℝ) y.1
    ⟨‖w‖⁻¹ • w, by
      have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
      have hne : w ≠ 0 := fun hw => by
        have : y.1 = 0 := congrArg (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm hw
        simp [this] at hy
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
  left_inv x := by
    apply Subtype.ext
    have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    let v : EuclideanSpace ℝ (Fin (k + 1)) := (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm x.1
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv => by
      have : x.1 = 0 := congrArg (WithLp.equiv 2 (Fin (k + 1) → ℝ)) hv
      simp [this] at hx
    change ‖‖v‖⁻¹ • x.1‖⁻¹ • (‖v‖⁻¹ • x.1) = x.1
    rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_inv,
      smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  right_inv y := by
    apply Subtype.ext
    have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    let w : Fin (k + 1) → ℝ := WithLp.equiv 2 (Fin (k + 1) → ℝ) y.1
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw => by
      have : y.1 = 0 := congrArg (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm hw
      simp [this] at hy
    change ‖‖w‖⁻¹ • y.1‖⁻¹ • (‖w‖⁻¹ • y.1) = y.1
    rw [norm_smul, hy, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_inv,
      smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hlin : Continuous (fun x : Metric.sphere (0 : Fin (k + 1) → ℝ) 1 =>
        (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm x.1) :=
      (PiLp.continuous_toLp 2 fun _ : Fin (k + 1) => ℝ).comp continuous_subtype_val
    refine Continuous.smul (Continuous.inv₀ hlin.norm fun x h0 => ?_) hlin
    have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have : x.1 = 0 := congrArg (WithLp.equiv 2 (Fin (k + 1) → ℝ)) (norm_eq_zero.mp h0)
    simp [this] at hx
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hlin : Continuous (fun y : stdSphere k =>
        (WithLp.equiv 2 (Fin (k + 1) → ℝ)) y.1) :=
      (PiLp.continuous_ofLp 2 fun _ : Fin (k + 1) => ℝ).comp continuous_subtype_val
    refine Continuous.smul (Continuous.inv₀ hlin.norm fun y h0 => ?_) hlin
    have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
    have : y.1 = 0 := congrArg (WithLp.equiv 2 (Fin (k + 1) → ℝ)).symm (norm_eq_zero.mp h0)
    simp [this] at hy

/-- Every punctured standard sphere `S^n \ {p}` (`n ≥ 0`) is contractible. -/
private lemma stdSphere_punctured_contractible (n : ℕ) (p : stdSphere n) :
    ContractibleSpace ({p}ᶜ : Set (stdSphere n)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let φ := stereographic' n p
  have hsrc : φ.source = ({p}ᶜ : Set (stdSphere n)) := stereographic'_source p
  have htgt : φ.target = Set.univ := stereographic'_target p
  let e : ({p}ᶜ : Set (stdSphere n)) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    ((Homeomorph.setCongr hsrc).symm.trans φ.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr htgt).trans (Homeomorph.Set.univ _))
  exact e.contractibleSpace_iff.mpr inferInstance

/-! ### Section B. Order complex of a finite poset and retraction theorems -/

/-- Geometric realization of the order complex of a subset `Q` of a finite poset `P`. -/
private def ordCpx {P : Type*} [PartialOrder P] [Fintype P] (Q : Set P) : Set (P → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧ (∑ p, x p) = 1 ∧ (∀ p, 0 < x p → p ∈ Q) ∧
    IsChain (· ≤ ·) {p | 0 < x p}}

private lemma ordCpx_mono {P : Type*} [PartialOrder P] [Fintype P] {Q R : Set P} (h : Q ⊆ R) :
    ordCpx Q ⊆ ordCpx R :=
  fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun p hp => h (h3 p hp), h4⟩

private lemma isClosed_ordCpx {P : Type*} [PartialOrder P] [Fintype P] (Q : Set P) :
    IsClosed (ordCpx Q) := by
  have h1 : IsClosed {x : P → ℝ | ∀ p, 0 ≤ x p} := by
    have : {x : P → ℝ | ∀ p, 0 ≤ x p} = ⋂ p : P, {x : P → ℝ | 0 ≤ x p} := by ext x; simp
    rw [this]; exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
  have h2 : IsClosed {x : P → ℝ | (∑ p, x p) = 1} :=
    isClosed_eq (continuous_finsetSum _ fun p _ => continuous_apply p) continuous_const
  have h3 : IsClosed {x : P → ℝ | ∀ p, 0 < x p → p ∈ Q} := by
    have : {x : P → ℝ | ∀ p, 0 < x p → p ∈ Q} =
        ⋂ (p : P) (_ : p ∉ Q), {x : P → ℝ | x p ≤ 0} := by
      ext x; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hx p hp => by_contra fun hlt => hp (hx p (lt_of_not_ge hlt)),
        fun hx p hp => by_contra fun hnq => by linarith [hx p hnq]⟩
    rw [this]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply p) continuous_const
  have h4 : IsClosed {x : P → ℝ | IsChain (· ≤ ·) {p | 0 < x p}} := by
    have : {x : P → ℝ | IsChain (· ≤ ·) {p | 0 < x p}} =
        ⋂ (p : P) (q : P) (_ : ¬(p ≤ q) ∧ ¬(q ≤ p)),
          ({x : P → ℝ | x p ≤ 0} ∪ {x : P → ℝ | x q ≤ 0}) := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_union]
      constructor
      · intro hx p q ⟨hpq, hqp⟩
        by_contra h; push Not at h
        exact (hx h.1 h.2 fun e => hpq (e ▸ le_rfl)).elim hpq hqp
      · intro hx p hp q hq _
        change 0 < x p at hp; change 0 < x q at hq
        by_contra h; push Not at h
        rcases hx p q h with hle | hle <;> linarith
    rw [this]
    exact isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ =>
      (isClosed_le (continuous_apply p) continuous_const).union
        (isClosed_le (continuous_apply q) continuous_const)
  have heq : ordCpx Q = {x : P → ℝ | ∀ p, 0 ≤ x p} ∩
      ({x : P → ℝ | (∑ p, x p) = 1} ∩
        ({x : P → ℝ | ∀ p, 0 < x p → p ∈ Q} ∩
          {x : P → ℝ | IsChain (· ≤ ·) {p | 0 < x p}})) := rfl
  rw [heq]; exact h1.inter (h2.inter (h3.inter h4))

private lemma isCompact_ordCpx {P : Type*} [PartialOrder P] [Fintype P] (Q : Set P) :
    IsCompact (ordCpx Q) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_ordCpx Q) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1, fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun p => ?_⟩
  have hle : x p ≤ 1 := by
    have := Finset.single_le_sum (f := x) (fun q _ => hx.1 q) (Finset.mem_univ p)
    linarith [hx.2.1]
  rwa [Real.norm_of_nonneg (hx.1 p)]

/-- Standard basis vertex of `p : P` in `P → ℝ`. -/
private def vertex {P : Type*} [DecidableEq P] (p : P) : P → ℝ :=
  fun q => if q = p then 1 else 0

private lemma vertex_mem_ordCpx {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {Q : Set P} {p : P} (hp : p ∈ Q) : vertex p ∈ ordCpx Q := by
  refine ⟨fun q => by simp only [vertex]; split_ifs <;> norm_num, by simp [vertex], ?_, ?_⟩
  · intro q hq; simp only [vertex] at hq; split_ifs at hq with h
    · exact h ▸ hp
    · linarith
  · intro q hq r hr hne
    change 0 < vertex p q at hq; change 0 < vertex p r at hr
    simp only [vertex] at hq hr
    split_ifs at hq with h1 <;> split_ifs at hr with h2 <;> try linarith
    exact absurd (h1.trans h2.symm) hne

private lemma eq_vertex_iff {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {Q : Set P} {x : P → ℝ} (hx : x ∈ ordCpx Q) (p : P) :
    x = vertex p ↔ x p = 1 := by
  refine ⟨fun h => by simp [h, vertex], fun h1 => funext fun q => ?_⟩
  simp only [vertex]
  split_ifs with hq
  · exact hq ▸ h1
  · have hsum : x p + ∑ r ∈ Finset.univ.erase p, x r = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ p), hx.2.1]
    have hle := Finset.single_le_sum (f := x) (fun r _ => hx.1 r)
      (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)
    linarith [hx.1 q]

private lemma coord_le_one {P : Type*} [PartialOrder P] [Fintype P] {Q : Set P}
    {x : P → ℝ} (hx : x ∈ ordCpx Q) (p : P) : x p ≤ 1 := by
  have := Finset.single_le_sum (f := x) (fun q _ => hx.1 q) (Finset.mem_univ p)
  linarith [hx.2.1]

/-- Normalized projection removing coordinate `v` when `x v < 1`. -/
private noncomputable def dropCoord {P : Type*} [DecidableEq P] (v : P) (x : P → ℝ) : P → ℝ :=
  fun q => if q = v then 0 else x q / (1 - x v)

private lemma dropCoord_mem_ordCpx {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {Q : Set P} {v : P} {x : P → ℝ} (hx : x ∈ ordCpx Q) (hlt : x v < 1) :
    dropCoord v x ∈ ordCpx (Q \ {v}) := by
  have hpos : 0 < 1 - x v := sub_pos.mpr hlt
  refine ⟨fun q => ?_, ?_, fun q hq => ?_, ?_⟩
  · simp only [dropCoord]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hx.1 q) hpos.le
  · have hsum : x v + ∑ q ∈ Finset.univ.erase v, x q = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ v), hx.2.1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hv0 : dropCoord v x v = 0 := by simp [dropCoord]
    rw [hv0, zero_add]
    have hcongr : ∑ q ∈ Finset.univ.erase v, dropCoord v x q =
        (∑ q ∈ Finset.univ.erase v, x q) / (1 - x v) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun q hq => by simp [dropCoord, (Finset.mem_erase.mp hq).1]
    rw [hcongr, show ∑ q ∈ Finset.univ.erase v, x q = 1 - x v by linarith, div_self hpos.ne']
  · simp only [dropCoord] at hq
    split_ifs at hq with heq
    · linarith
    · exact ⟨hx.2.2.1 q ((div_pos_iff_of_pos_right hpos).mp hq), heq⟩
  · refine hx.2.2.2.mono fun q hq => ?_
    change 0 < dropCoord v x q at hq; change 0 < x q
    simp only [dropCoord] at hq
    split_ifs at hq
    · linarith
    · exact (div_pos_iff_of_pos_right hpos).mp hq

/-- A topological retract of a contractible space is contractible. -/
private lemma contractibleSpace_of_retract {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ContractibleSpace A] (i : B → A) (r : A → B) (hi : Continuous i) (hr : Continuous r)
    (hri : ∀ b, r (i b) = b) : ContractibleSpace B := by
  obtain ⟨a₀, ⟨ha⟩⟩ := id_nullhomotopic A
  exact ⟨⟨{
    toFun := ⟨fun _ => PUnit.unit, continuous_const⟩
    invFun := ⟨fun _ => r a₀, continuous_const⟩
    left_inv := ⟨{
      toFun := fun tb => r (ha (unitInterval.symm tb.1, i tb.2))
      continuous_toFun := hr.comp (ha.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk (hi.comp continuous_snd)))
      map_zero_left := fun b => by simp
      map_one_left := fun b => by simp [hri b]
    }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  }⟩⟩

/-- If `ordCpx Q` is homeomorphic to a sphere `S^m` and `s₀ ∈ Q`, then `ordCpx (Q \ {s₀})` is
contractible (retract of the punctured sphere `ordCpx Q \ {vertex s₀}`). -/
private lemma ordCpx_erase_contractible {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {Q : Set P} {s₀ : P} (hs₀ : s₀ ∈ Q) {m : ℕ} (hsph : Nonempty (ordCpx Q ≃ₜ stdSphere m)) :
    ContractibleSpace (ordCpx (Q \ {s₀})) := by
  obtain ⟨e⟩ := hsph
  let v₀ : ordCpx Q := ⟨vertex s₀, vertex_mem_ordCpx hs₀⟩
  let hhomeo : ({v₀}ᶜ : Set (ordCpx Q)) ≃ₜ ({e v₀}ᶜ : Set (stdSphere m)) :=
    { toFun := fun x => ⟨e x.1, fun h => x.2 (e.injective h)⟩
      invFun := fun y => ⟨e.symm y.1, fun h => y.2 ((e.apply_symm_apply y.1).symm.trans (congrArg e h))⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have : ContractibleSpace ({v₀}ᶜ : Set (ordCpx Q)) :=
    hhomeo.contractibleSpace_iff.mpr (stdSphere_punctured_contractible m (e v₀))
  let i : ordCpx (Q \ {s₀}) → ({v₀}ᶜ : Set (ordCpx Q)) := fun x =>
    ⟨⟨x.1, ordCpx_mono sdiff_subset x.2⟩, by
      simp only [mem_compl_iff, mem_singleton_iff, Subtype.ext_iff, v₀]
      intro heq
      have h1 : x.1 s₀ = 1 := (eq_vertex_iff (ordCpx_mono sdiff_subset x.2) s₀).mp heq
      exact (x.2.2.2.1 s₀ (by linarith)).2 rfl⟩
  let r : ({v₀}ᶜ : Set (ordCpx Q)) → ordCpx (Q \ {s₀}) := fun x =>
    ⟨dropCoord s₀ x.1.1, dropCoord_mem_ordCpx x.1.2 (lt_of_le_of_ne (coord_le_one x.1.2 s₀)
      fun h1 => x.2 (Subtype.ext ((eq_vertex_iff x.1.2 s₀).mpr h1)))⟩
  have hi : Continuous i := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hr : Continuous r := by
    refine Continuous.subtype_mk (continuous_pi fun q => ?_) _
    simp only [dropCoord]
    split_ifs
    · exact continuous_const
    · have hc : ∀ p, Continuous (fun x : ({v₀}ᶜ : Set (ordCpx Q)) => x.1.1 p) :=
        fun p => (continuous_apply p).comp (continuous_subtype_val.comp continuous_subtype_val)
      refine (hc q).div (continuous_const.sub (hc s₀)) fun x h0 => ?_
      exact x.2 (Subtype.ext ((eq_vertex_iff x.1.2 s₀).mpr (by linarith)))
  refine contractibleSpace_of_retract i r hi hr fun b => ?_
  apply Subtype.ext; funext q
  have hb0 : b.1 s₀ = 0 := by_contra fun hne =>
    (b.2.2.2.1 s₀ (lt_of_le_of_ne (b.2.1 s₀) (Ne.symm hne))).2 rfl
  simp only [r, i, dropCoord, hb0, sub_zero, div_one]
  split_ifs with hq
  · subst hq; exact hb0.symm
  · rfl

/-- Peeling a maximal element `v ∈ Q` whose lower link `{q ∈ Q | q < v}` has contractible order
complex preserves contractibility of `ordCpx Q`. -/
private lemma ordCpx_peel_maximal {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {Q : Set P} {v : P} (hmax : ∀ q ∈ Q, v ≤ q → q = v)
    (hlink : ContractibleSpace (ordCpx {q ∈ Q | q < v}))
    (hQ : ContractibleSpace (ordCpx Q)) :
    ContractibleSpace (ordCpx (Q \ {v})) := by
  classical
  let L : Set P := {q ∈ Q | q < v}
  obtain ⟨y₀, ⟨hh⟩⟩ := @id_nullhomotopic (ordCpx L) _ hlink
  have hdrop_L : ∀ x : ordCpx Q, 0 < x.1 v → x.1 v < 1 → dropCoord v x.1 ∈ ordCpx L := by
    intro x hpos hlt
    have hd := dropCoord_mem_ordCpx x.2 hlt
    refine ⟨hd.1, hd.2.1, fun q hq => ?_, hd.2.2.2⟩
    have hqm := hd.2.2.1 q hq
    have hxq : 0 < x.1 q := by
      have hqv : q ≠ v := hqm.2
      simp only [dropCoord, if_neg hqv] at hq
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hq
    refine ⟨hqm.1, ?_⟩
    rcases x.2.2.2.2 hxq hpos hqm.2 with hle | hle
    · exact lt_of_le_of_ne hle hqm.2
    · exact absurd (hmax q hqm.1 hle) hqm.2
  have hL_sub : L ⊆ Q \ {v} := fun q hq => ⟨hq.1, ne_of_lt hq.2⟩
  let Rval : ordCpx Q → P → ℝ := fun x =>
    if h0 : x.1 v ≤ 0 then x.1
    else if h1 : x.1 v < 1 then
      (hh (⟨x.1 v, ⟨(lt_of_not_ge h0).le, h1.le⟩⟩,
        ⟨dropCoord v x.1, hdrop_L x (lt_of_not_ge h0) h1⟩)).1
    else y₀.1
  have hRmem : ∀ x : ordCpx Q, Rval x ∈ ordCpx (Q \ {v}) := by
    intro x; simp only [Rval]
    split_ifs with h0 h1
    · exact ⟨x.2.1, x.2.2.1, fun q hq => ⟨x.2.2.2.1 q hq, fun e => by linarith [e ▸ hq]⟩,
        x.2.2.2.2⟩
    · exact ordCpx_mono hL_sub (hh _).2
    · exact ordCpx_mono hL_sub y₀.2
  let A : Set (ordCpx Q) := {x | x.1 v ≤ 0}
  let B : Set (ordCpx Q) := {x | x.1 ∈ ordCpx (insert v L)}
  have hA_closed : IsClosed A :=
    isClosed_le ((continuous_apply v).comp continuous_subtype_val) continuous_const
  have hB_closed : IsClosed B := (isClosed_ordCpx (insert v L)).preimage continuous_subtype_val
  have hAB : A ∪ B = Set.univ := by
    ext x; simp only [mem_union, mem_univ, iff_true, A, B, mem_ofPred_eq]
    by_cases h0 : x.1 v ≤ 0
    · exact Or.inl h0
    · refine Or.inr ⟨x.2.1, x.2.2.1, fun q hq => ?_, x.2.2.2.2⟩
      by_cases hqv : q = v
      · exact Or.inl hqv
      · refine Or.inr ⟨x.2.2.2.1 q hq, ?_⟩
        rcases x.2.2.2.2 hq (lt_of_not_ge h0) hqv with hle | hle
        · exact lt_of_le_of_ne hle hqv
        · exact absurd (hmax q (x.2.2.2.1 q hq) hle) hqv
  have hcontA : ContinuousOn Rval A :=
    continuous_subtype_val.continuousOn.congr fun _ hx => dif_pos hx
  have hcontB : ContinuousOn Rval B := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    by_cases h1 : 1 ≤ x.1 v
    · have : CompactSpace (ordCpx L) := isCompact_iff_compactSpace.mp (isCompact_ordCpx L)
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous hh.continuous) ε hε
      refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun z _ hxz => ?_⟩
      have hdist_v : |z.1 v - x.1 v| < min δ (1 / 2) :=
        lt_of_le_of_lt (norm_le_pi_norm (z.1 - x.1) v) hxz
      have hxv1 : x.1 v = 1 := le_antisymm (coord_le_one x.2 v) h1
      have hzv_pos : 0 < z.1 v := by
        have := (abs_lt.mp hdist_v).1; have := min_le_right δ (1 / 2); linarith
      have hzv_close : 1 - z.1 v < δ := by
        have := (abs_lt.mp hdist_v).1; have := min_le_left δ (1 / 2); linarith
      have hRx : Rval x = y₀.1 := by
        simp only [Rval, dif_neg (by linarith : ¬x.1 v ≤ 0), dif_neg (by linarith : ¬x.1 v < 1)]
      rw [hRx]
      by_cases hzv1 : z.1 v < 1
      · have hRz : Rval z = (hh (⟨z.1 v, ⟨hzv_pos.le, hzv1.le⟩⟩,
            ⟨dropCoord v z.1, hdrop_L z hzv_pos hzv1⟩)).1 := by
          simp only [Rval, dif_neg (not_le.mpr hzv_pos), dif_pos hzv1]
        rw [hRz]
        let yz : ordCpx L := ⟨dropCoord v z.1, hdrop_L z hzv_pos hzv1⟩
        have hy0 : (hh (1, yz)).1 = y₀.1 := congrArg Subtype.val (hh.apply_one yz)
        rw [← hy0]
        have hstep : dist (hh (⟨z.1 v, ⟨hzv_pos.le, hzv1.le⟩⟩, yz)) (hh (1, yz)) < ε := by
          refine huc ?_
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, by simpa using hδ⟩
          change |z.1 v - 1| < δ
          rw [abs_of_neg (sub_neg.mpr hzv1), neg_sub]
          exact hzv_close
        exact hstep
      · have hRz : Rval z = y₀.1 := by
          simp only [Rval, dif_neg (not_le.mpr hzv_pos), dif_neg hzv1]
        simp [hRz, hε]
    · push Not at h1
      have hdrop_B : ∀ z : ordCpx Q, z ∈ B → z.1 v < 1 → dropCoord v z.1 ∈ ordCpx L := by
        intro z hz hlt
        refine ordCpx_mono (fun q hq => ?_) (dropCoord_mem_ordCpx hz hlt)
        rcases hq.1 with rfl | hqL
        · exact absurd rfl hq.2
        · exact hqL
      have hR_B : ∀ (z : ordCpx Q) (hz : z ∈ B) (hlt : z.1 v < 1),
          Rval z = (hh (⟨z.1 v, ⟨z.2.1 v, hlt.le⟩⟩, ⟨dropCoord v z.1, hdrop_B z hz hlt⟩)).1 := by
        intro z hz hlt
        simp only [Rval]
        split_ifs with h0
        · have hv0 : z.1 v = 0 := le_antisymm h0 (z.2.1 v)
          have hdz : dropCoord v z.1 = z.1 := funext fun q => by
            simp only [dropCoord, hv0, sub_zero, div_one]
            split_ifs with hq
            · exact (hq ▸ hv0).symm
            · rfl
          have ht0 : (⟨z.1 v, ⟨z.2.1 v, hlt.le⟩⟩ : unitInterval) = 0 := Subtype.ext hv0
          rw [ht0]
          have hz0 : (hh (0, ⟨dropCoord v z.1, hdrop_B z hz hlt⟩)).1 = dropCoord v z.1 :=
            congrArg Subtype.val (hh.apply_zero ⟨dropCoord v z.1, hdrop_B z hz hlt⟩)
          rw [hz0, hdz]
        · rfl
      let px : unitInterval × ordCpx L := (⟨x.1 v, ⟨x.2.1 v, h1.le⟩⟩, ⟨dropCoord v x.1, hdrop_B x hx h1⟩)
      obtain ⟨η, hη, hhc⟩ := Metric.continuousAt_iff.mp (hh.continuous.continuousAt (x := px)) ε hε
      have hcdrop : ContinuousAt (fun z : ordCpx Q => dropCoord v z.1) x := by
        refine continuousAt_pi.mpr fun q => ?_
        simp only [dropCoord]; split_ifs
        · exact continuousAt_const
        · have hc : ∀ p, ContinuousAt (fun z : ordCpx Q => z.1 p) x :=
            fun p => ((continuous_apply p).comp continuous_subtype_val).continuousAt
          exact (hc q).div (continuousAt_const.sub (hc v)) (sub_ne_zero.mpr (ne_of_gt h1))
      obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.mp hcdrop η hη
      refine ⟨min δ₁ (min η (1 - x.1 v)), lt_min hδ₁ (lt_min hη (sub_pos.mpr h1)),
        fun z hz hxz => ?_⟩
      have hdv : |z.1 v - x.1 v| < min δ₁ (min η (1 - x.1 v)) :=
        lt_of_le_of_lt (norm_le_pi_norm (z.1 - x.1) v) hxz
      have hzlt : z.1 v < 1 := by
        have := (abs_lt.mp hdv).2
        have := le_trans (min_le_right δ₁ _) (min_le_right η (1 - x.1 v))
        linarith
      rw [hR_B z hz hzlt, hR_B x hx h1]
      let pz : unitInterval × ordCpx L := (⟨z.1 v, ⟨z.2.1 v, hzlt.le⟩⟩, ⟨dropCoord v z.1, hdrop_B z hz hzlt⟩)
      have hstep : dist (hh pz) (hh px) < ε := by
        refine hhc ?_
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le hdv (le_trans (min_le_right δ₁ _) (min_le_left η _)),
          hd₁ (lt_of_lt_of_le hxz (min_le_left δ₁ _))⟩
      exact hstep
  have hRcont : Continuous (fun x : ordCpx Q => (⟨Rval x, hRmem x⟩ : ordCpx (Q \ {v}))) := by
    refine Continuous.subtype_mk ?_ _
    rw [← continuousOn_univ, ← hAB]
    exact hcontA.union_of_isClosed hcontB hA_closed hB_closed
  let i : ordCpx (Q \ {v}) → ordCpx Q := fun b => ⟨b.1, ordCpx_mono sdiff_subset b.2⟩
  refine @contractibleSpace_of_retract _ _ _ _ hQ i (fun x => ⟨Rval x, hRmem x⟩)
    (continuous_subtype_val.subtype_mk _) hRcont fun b => Subtype.ext ?_
  exact dif_pos (by_contra fun h => (b.2.2.2.1 v (lt_of_not_ge h)).2 rfl)

/-- Main poset retraction theorem: if `ordCpx univ ≃ₜ S^n` and every proper principal ideal
`{a | a < t}` with `s₀ < t` has `ordCpx {a | a < t} ≃ₜ S^k` for some `k : ℕ`, then
`ordCpx {a | ¬(s₀ ≤ a)}` is contractible. -/
private theorem ordCpx_compl_upper_contractible {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    (s₀ : P) {n : ℕ} (hP : Nonempty (ordCpx (Set.univ : Set P) ≃ₜ stdSphere n))
    (hlink : ∀ t : P, s₀ < t → ∃ k : ℕ, Nonempty (ordCpx {a : P | a < t} ≃ₜ stdSphere k)) :
    ContractibleSpace (ordCpx {a : P | ¬(s₀ ≤ a)}) := by
  classical
  let U : Finset P := Finset.univ.filter fun t => s₀ < t
  have hcard : ∀ (c : ℕ) (G : Finset P), G.card = c → G ⊆ U →
      (∀ x ∈ G, ∀ y : P, x ≤ y → y ∈ G) →
      ContractibleSpace (ordCpx ((Set.univ : Set P) \ insert s₀ (G : Set P))) := by
    intro c
    induction c with
    | zero =>
      intro G hG0 _ _
      rw [Finset.card_eq_zero.mp hG0, Finset.coe_empty, insert_empty_eq]
      exact ordCpx_erase_contractible (mem_univ s₀) hP
    | succ c ihc =>
      intro G hGc hGU hGup
      obtain ⟨t, htG, htmin⟩ := G.exists_minimal (Finset.card_pos.mp (by omega))
      let G' : Finset P := G.erase t
      have hG'c : G'.card = c := by rw [Finset.card_erase_of_mem htG, hGc]; omega
      have hG'U : G' ⊆ U := (Finset.erase_subset t G).trans hGU
      have hG'up : ∀ x ∈ G', ∀ y : P, x ≤ y → y ∈ G' := by
        intro x hx y hxy
        rw [Finset.mem_erase] at hx ⊢
        refine ⟨?_, hGup x hx.2 y hxy⟩
        rintro rfl
        exact hx.1 (le_antisymm hxy (htmin hx.2 hxy))
      have hprev := ihc G' hG'c hG'U hG'up
      have hts₀ : s₀ < t := (Finset.mem_filter.mp (hGU htG)).2
      let Q' : Set P := (Set.univ : Set P) \ insert s₀ (G' : Set P)
      have htmax : ∀ q ∈ Q', t ≤ q → q = t := fun q hq hle => by_contra fun hne =>
        hq.2 (Or.inr (Finset.mem_erase.mpr ⟨Ne.symm (fun e => hne e.symm), hGup t htG q hle⟩))
      have hlink_eq : {q ∈ Q' | q < t} = {a : P | a < t} \ {s₀} := by
        ext q; simp only [Q', mem_ofPred_eq, mem_sdiff, mem_univ, true_and, mem_insert_iff,
          Finset.mem_coe, mem_singleton_iff]
        refine ⟨fun ⟨hn, hlt⟩ => ⟨hlt, fun e => hn (Or.inl e)⟩, fun ⟨hlt, hne⟩ => ⟨?_, hlt⟩⟩
        rintro (rfl | hqG')
        · exact hne rfl
        · exact hlt.not_ge (htmin (Finset.erase_subset t G hqG') hlt.le)
      obtain ⟨k, hk⟩ := hlink t hts₀
      have hlink_contr : ContractibleSpace (ordCpx {q ∈ Q' | q < t}) := by
        rw [hlink_eq]; exact ordCpx_erase_contractible hts₀ hk
      have hpeel := ordCpx_peel_maximal htmax hlink_contr hprev
      have hset : Q' \ {t} = (Set.univ : Set P) \ insert s₀ (G : Set P) := by
        ext q; simp only [Q', G', mem_sdiff, mem_univ, true_and, mem_insert_iff,
          Finset.mem_coe, Finset.coe_erase, mem_singleton_iff]
        by_cases hqt : q = t
        · subst hqt; simp [htG]
        · simp [hqt]
      rwa [hset] at hpeel
  have hset : {a : P | ¬(s₀ ≤ a)} = (Set.univ : Set P) \ insert s₀ (U : Set P) := by
    ext a; simp only [U, mem_ofPred_eq, mem_sdiff, mem_univ, true_and, mem_insert_iff,
      Finset.mem_coe, Finset.mem_filter]
    constructor
    · intro hna; rintro (rfl | ⟨_, hlt⟩)
      · exact hna le_rfl
      · exact hna hlt.le
    · intro hna hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hna (Or.inl rfl)
      · exact hna (Or.inr ⟨Finset.mem_univ a, hlt⟩)
  rw [hset]
  exact hcard U.card U rfl Finset.Subset.rfl fun x hx y hxy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hxy⟩

/-- Sphere chart helper from Invariance of Domain: any continuous injective map from a relatively
open subset of `sphere (0 : Fin (m + 1) → ℝ) 1` into `Fin m → ℝ` has open image. -/
private lemma isOpen_image_linfSphere
    (hiod : ∀ {m : ℕ} {U : Set (Fin m → ℝ)}, IsOpen U →
      ∀ {f : (Fin m → ℝ) → (Fin m → ℝ)}, ContinuousOn f U → Set.InjOn f U → IsOpen (f '' U))
    (hsph : ∀ k : ℕ, Metric.sphere (0 : Fin (k + 1) → ℝ) 1 ≃ₜ stdSphere k)
    {m : ℕ} {V : Set (Metric.sphere (0 : Fin (m + 1) → ℝ) 1)} (hVo : IsOpen V)
    {f : Metric.sphere (0 : Fin (m + 1) → ℝ) 1 → (Fin m → ℝ)}
    (hf : ContinuousOn f V) (hinj : Set.InjOn f V) :
    IsOpen (f '' V) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  let e := hsph m
  let p : stdSphere m := ⟨-(e x).1, by simp [mem_sphere_zero_iff_norm.mp (e x).2]⟩
  have hne : e x ≠ p := fun he => by
    have hnorm : ‖(e x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (e x).2
    have h0 : (e x).1 = 0 := by
      have := congrArg Subtype.val he; change (e x).1 = -(e x).1 at this
      exact smul_right_injective _ (two_ne_zero' ℝ) (by dsimp only; rw [two_smul, smul_zero, ← sub_neg_eq_add, ← this, sub_self])
    simp [h0] at hnorm
  let φ := stereographic' m p
  have hex_src : e x ∈ φ.source := by rw [stereographic'_source]; exact hne
  let ψ : (Fin m → ℝ) → stdSphere m := fun z =>
    φ.symm ((WithLp.equiv 2 (Fin m → ℝ)).symm z)
  have hψ_cont : Continuous ψ :=
    φ.continuousOn_invFun.comp_continuous
      ((PiLp.continuous_toLp 2 fun _ : Fin m => ℝ))
      fun z => by rw [stereographic'_target]; exact mem_univ _
  have hψ_inj : Function.Injective ψ := fun z₁ z₂ he => by
    have h1 : (WithLp.equiv 2 (Fin m → ℝ)).symm z₁ ∈ φ.target := by
      rw [stereographic'_target]; exact mem_univ _
    have h2 : (WithLp.equiv 2 (Fin m → ℝ)).symm z₂ ∈ φ.target := by
      rw [stereographic'_target]; exact mem_univ _
    exact (WithLp.equiv 2 (Fin m → ℝ)).symm.injective (φ.symm.injOn h1 h2 he)
  let chart : (Fin m → ℝ) → Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := e.symm ∘ ψ
  have hchart_c : Continuous chart := e.symm.continuous.comp hψ_cont
  have hchart_inj : Function.Injective chart := e.symm.injective.comp hψ_inj
  let z₀ : Fin m → ℝ := WithLp.equiv 2 (Fin m → ℝ) (φ (e x))
  have hz₀ : chart z₀ = x := by
    simp only [chart, ψ, z₀, Function.comp_apply, Equiv.symm_apply_apply,
      φ.left_inv hex_src, Homeomorph.symm_apply_apply]
  let U : Set (Fin m → ℝ) := chart ⁻¹' V
  have hUo : IsOpen U := hVo.preimage hchart_c
  have hz₀U : z₀ ∈ U := by change chart z₀ ∈ V; rwa [hz₀]
  have hopen : IsOpen ((f ∘ chart) '' U) :=
    hiod hUo (hf.comp hchart_c.continuousOn fun _ hz => hz)
      (hinj.comp hchart_inj.injOn fun _ hz => hz)
  have hfx : f x ∈ (f ∘ chart) '' U := ⟨z₀, hz₀U, by simp [hz₀]⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hfx) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨chart z, hz, rfl⟩

/-- Elementary finite-closed-cover lemma (finite Baire): if a nonempty open set `U ⊆ ℝ^m` is covered
by a finite family of closed sets `Z c`, then some `Z c` contains a nonempty open subset of `U`. -/
private lemma continuousOn_biUnion_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (s : Finset ι) (A : ι → Set α) (f : α → β)
    (hcl : ∀ i ∈ s, IsClosed (A i)) (hfc : ∀ i ∈ s, ContinuousOn f (A i)) :
    ContinuousOn f (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact (hfc a (Finset.mem_insert_self a t)).union_of_isClosed
      (ih (fun i hi => hcl i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfc i (Finset.mem_insert_of_mem hi)))
      (hcl a (Finset.mem_insert_self a t))
      (t.finite_toSet.isClosed_biUnion fun i hi => hcl i (Finset.mem_insert_of_mem hi))

private lemma exists_open_subset_of_finite_closed_cover {m : ℕ} {ι : Type*} (s : Finset ι)
    {U : Set (Fin m → ℝ)} (hUo : IsOpen U) (hUne : U.Nonempty)
    (Z : ι → Set (Fin m → ℝ)) (hZc : ∀ c ∈ s, IsClosed (Z c))
    (hcov : U ⊆ ⋃ c ∈ s, Z c) :
    ∃ c ∈ s, ∃ W : Set (Fin m → ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ W ⊆ Z c := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x, hx⟩ := hUne; simp at hcov; simp [hcov] at hx
  | @insert a s' ha ih =>
    by_cases hsub : U ⊆ Z a
    · exact ⟨a, Finset.mem_insert_self a s', U, hUo, hUne, Subset.rfl, hsub⟩
    · obtain ⟨x, hxU, hxa⟩ := not_subset.mp hsub
      let U' : Set (Fin m → ℝ) := U \ Z a
      have hU'o : IsOpen U' := hUo.sdiff (hZc a (Finset.mem_insert_self a s'))
      have hU'ne : U'.Nonempty := ⟨x, hxU, hxa⟩
      have hcov' : U' ⊆ ⋃ c ∈ s', Z c := fun y ⟨hyU, hya⟩ => by
        have := hcov hyU
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_union] at this
        exact this.resolve_left hya
      obtain ⟨c, hcs, W, hWo, hWne, hWU', hWZ⟩ :=
        ih hU'o hU'ne (fun c hc => hZc c (Finset.mem_insert_of_mem hc)) hcov'
      exact ⟨c, Finset.mem_insert_of_mem hcs, W, hWo, hWne, hWU'.trans sdiff_subset, hWZ⟩

/-- The sigma type of all cells of a CW complex `S`. -/
private abbrev Cell {X : Type*} [TopologicalSpace X] (S : Set X) [CWComplex S] :=
  Σ k : ℕ, RelCWComplex.cell S k

/-- Any compact Hausdorff CW complex has only finitely many cells. -/
private lemma finite_cell_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) [CWComplex S] (hcomp : IsCompact S) : _root_.Finite (Cell S) := by
  -- Map each cell c to its center `p c = map c.1 c.2 0 ∈ openCell c.1 c.2`.
  let p : Cell S → X := fun c => RelCWComplex.map (C := S) c.1 c.2 0
  have hp_mem : ∀ c : Cell S, p c ∈ CWComplex.openCell (C := S) c.1 c.2 :=
    fun c => CWComplex.map_zero_mem_openCell c.1 c.2
  have hp_inj : Function.Injective p := fun c₁ c₂ he => by
    by_contra hne
    exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hne) (hp_mem c₁) (he ▸ hp_mem c₂)
  -- Every subset A ⊆ range p is closed in X (by CW weak topology: each closed cell meets only
  -- finitely many open cells, hence only finitely many points of A!).
  have hall_closed : ∀ A : Set X, A ⊆ range p → IsClosed A := by
    intro A hA
    have hAS : A ⊆ S := hA.trans (by
      rintro _ ⟨c, rfl⟩; exact CWComplex.openCell_subset_complex c.1 c.2 (hp_mem c))
    refine (CWComplex.closed S A hAS).mpr fun n j => ?_
    obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell n j
    classical
    let Kfin : Finset (Cell S) := insert ⟨n, j⟩ ((Finset.range n).sigma fun m => I m)
    let K : Set (Cell S) := (Kfin : Set (Cell S))
    have hKfin : K.Finite := Kfin.finite_toSet
    have hsub : A ∩ CWComplex.closedCell (C := S) n j ⊆ p '' K := by
      rintro x ⟨hxA, hxcl⟩
      obtain ⟨c, rfl⟩ := hA hxA
      refine ⟨c, ?_, rfl⟩
      rcases (CWComplex.cellFrontier_union_openCell_eq_closedCell n j ▸ hxcl) with hfr | hop
      · have hlt := hI hfr
        simp only [mem_iUnion] at hlt
        obtain ⟨m, hmn, i, hiI, hxm⟩ := hlt
        have heq : c = ⟨m, i⟩ := by
          by_contra hne
          exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hne) (hp_mem c) hxm
        subst heq; exact Finset.mem_insert_of_mem (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hmn, hiI⟩)
      · have heq : c = ⟨n, j⟩ := by
          by_contra hne
          exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hne) (hp_mem c) hop
        exact heq ▸ Finset.mem_insert_self _ _
    exact ((hKfin.image p).subset hsub).isClosed
  -- Range p is closed in compact S (hence compact) and every singleton is open (discrete), hence finite!
  have hrange_comp : IsCompact (range p) :=
    hcomp.of_isClosed_subset (hall_closed (range p) Subset.rfl) (by
      rintro _ ⟨c, rfl⟩; exact CWComplex.openCell_subset_complex c.1 c.2 (hp_mem c))
  classical
  obtain ⟨t, ht⟩ := hrange_comp.elim_finite_subcover (fun c : Cell S => (range p \ {p c})ᶜ)
    (fun c => (hall_closed _ sdiff_subset).isOpen_compl)
    (fun x hx => mem_iUnion.mpr (by obtain ⟨c, rfl⟩ := hx; exact ⟨c, by simp⟩))
  have hmem_t : ∀ c : Cell S, c ∈ t := fun c => by
    have := ht (mem_range_self c)
    simp only [mem_iUnion, mem_compl_iff, mem_sdiff, mem_singleton_iff, not_and, not_not] at this
    obtain ⟨c', hc't, heq⟩ := this
    exact hp_inj (heq (mem_range_self c)) ▸ hc't
  exact @Finite.of_fintype (Cell S) ⟨t, hmem_t⟩

/-- Face partial order on `Cell S`: `a ≤ b` iff `closedCell a ⊆ closedCell b`. -/
private lemma cell_dim_lt_of_ssubset {X : Type*} [TopologicalSpace X] [T2Space X] (S : Set X) [CWComplex S]
    {a b : Cell S} (hsub : CWComplex.closedCell (C := S) a.1 a.2 ⊆
      CWComplex.closedCell (C := S) b.1 b.2) (hne : a ≠ b) :
    a.1 < b.1 := by
  by_contra hge; push Not at hge
  obtain ⟨x, hx⟩ := RelCWComplex.openCell_nonempty (C := S) a.1 a.2
  have hxb : x ∈ CWComplex.closedCell (C := S) b.1 b.2 :=
    hsub (CWComplex.openCell_subset_closedCell a.1 a.2 hx)
  rcases (CWComplex.cellFrontier_union_openCell_eq_closedCell b.1 b.2 ▸ hxb) with hfr | hop
  · have hsk : x ∈ (CWComplex.skeletonLT S b.1 : Set X) :=
      CWComplex.cellFrontier_subset_skeletonLT b.1 b.2 hfr
    exact Set.disjoint_left.mp
      (CWComplex.disjoint_skeletonLT_openCell (show (b.1 : ℕ∞) ≤ a.1 by exact_mod_cast hge))
      hsk hx
  · exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hne) hx hop

private local instance instPartialOrderCell {X : Type*} [TopologicalSpace X] [T2Space X] (S : Set X) [CWComplex S] :
    PartialOrder (Cell S) where
  le a b := CWComplex.closedCell (C := S) a.1 a.2 ⊆ CWComplex.closedCell (C := S) b.1 b.2
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm a b hab hba := by_contra fun hne =>
    lt_asymm (cell_dim_lt_of_ssubset S hab hne) (cell_dim_lt_of_ssubset S hba (Ne.symm hne))

private lemma cell_lt_dim {X : Type*} [TopologicalSpace X] [T2Space X] (S : Set X) [CWComplex S]
    {a b : Cell S} (hlt : a < b) : a.1 < b.1 :=
  cell_dim_lt_of_ssubset S hlt.le hlt.ne

private lemma cell_lt_iff_subset_frontier {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) [CWComplex S] {a b : Cell S} :
    a < b ↔ CWComplex.closedCell (C := S) a.1 a.2 ⊆ CWComplex.cellFrontier (C := S) b.1 b.2 := by
  constructor
  · intro hlt
    have hop_sub : CWComplex.openCell (C := S) a.1 a.2 ⊆
        CWComplex.cellFrontier (C := S) b.1 b.2 := by
      intro x hx
      have hxb := hlt.le (CWComplex.openCell_subset_closedCell a.1 a.2 hx)
      rcases (CWComplex.cellFrontier_union_openCell_eq_closedCell b.1 b.2 ▸ hxb) with hfr | hop
      · exact hfr
      · exact absurd hop (Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hlt.ne) hx)
    rw [← CWComplex.closure_openCell_eq_closedCell]
    exact closure_minimal hop_sub CWComplex.isClosed_cellFrontier
  · intro hfr
    have hle : a ≤ b := hfr.trans (CWComplex.cellFrontier_subset_closedCell b.1 b.2)
    refine lt_of_le_of_ne hle fun he => ?_
    subst he
    obtain ⟨x, hx⟩ := RelCWComplex.openCell_nonempty (C := S) a.1 a.2
    have hsk := CWComplex.cellFrontier_subset_skeletonLT a.1 a.2
      (hfr (CWComplex.openCell_subset_closedCell a.1 a.2 hx))
    exact Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell le_rfl) hsk hx

/-- Homeomorphism from `closedBall (0 : Fin k → ℝ) 1` onto `closedCell k τ` in a regular CW complex. -/
private noncomputable def regularCellHomeo {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} [CWComplex S] (hreg : IsRegularCW S) (k : ℕ) (τ : RelCWComplex.cell S k) :
    Metric.closedBall (0 : Fin k → ℝ) 1 ≃ₜ CWComplex.closedCell (C := S) k τ :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun x : Metric.closedBall (0 : Fin k → ℝ) 1 =>
        ⟨RelCWComplex.map (C := S) k τ x.1, ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun _ _ he => (hreg k τ).injective (congrArg Subtype.val he),
       fun ⟨_, x, hx, hfx⟩ => ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩)
    ((hreg k τ).continuous.subtype_mk _)

/-- Homeomorphism from `sphere (0 : Fin k → ℝ) 1` onto `cellFrontier k τ` in a regular CW complex. -/
private noncomputable def regularFrontierHomeo {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} [CWComplex S] (hreg : IsRegularCW S) (k : ℕ) (τ : RelCWComplex.cell S k) :
    Metric.sphere (0 : Fin k → ℝ) 1 ≃ₜ CWComplex.cellFrontier (C := S) k τ :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun x : Metric.sphere (0 : Fin k → ℝ) 1 =>
        ⟨RelCWComplex.map (C := S) k τ x.1, ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x₁ x₂ he =>
        Subtype.ext (congrArg (Subtype.val : closedBall (0 : Fin k → ℝ) 1 → _) (@(hreg k τ).injective ⟨x₁.1, sphere_subset_closedBall x₁.2⟩ ⟨x₂.1, sphere_subset_closedBall x₂.2⟩ (congrArg Subtype.val he))),
       fun ⟨_, x, hx, hfx⟩ => ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩)
    (((hreg k τ).continuous.comp
      (continuous_subtype_val.subtype_mk fun x : Metric.sphere (0 : Fin k → ℝ) 1 =>
        sphere_subset_closedBall x.2)).subtype_mk _)

/-- In a finite regular Hausdorff CW complex, `openCell m α` is relatively open in
`skeletonLT S (m + 1)`. -/
private lemma isOpen_openCell_in_skeletonLT {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) [CWComplex S] [Fintype (Cell S)] (m : ℕ) (α : RelCWComplex.cell S m) :
    ∃ W : Set X, IsOpen W ∧
      W ∩ (CWComplex.skeletonLT S ((m + 1 : ℕ) : ℕ∞) : Set X) =
        CWComplex.openCell (C := S) m α := by
  classical
  let others : Set X := ⋃ (c : Cell S) (_ : c.1 = m ∧ c ≠ ⟨m, α⟩),
    CWComplex.closedCell (C := S) c.1 c.2
  have hoth_cl : IsClosed others :=
    (Set.toFinite _).isClosed_biUnion fun c _ => CWComplex.isClosed_closedCell
  let Z : Set X := (CWComplex.skeletonLT S (m : ℕ∞) : Set X) ∪ others
  have hZ_cl : IsClosed Z := (CWComplex.Subcomplex.closed _).union hoth_cl
  refine ⟨Zᶜ, hZ_cl.isOpen_compl, ?_⟩
  ext x; simp only [mem_inter_iff, mem_compl_iff, Z, others, mem_union, mem_iUnion]
  constructor
  · rintro ⟨hnZ, hxsk⟩
    push Not at hnZ
    have hxsk' : ∃ k : ℕ, (k : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) ∧ ∃ β : RelCWComplex.cell S k, x ∈ CWComplex.openCell (C := S) k β := by simpa [← CWComplex.iUnion_openCell_eq_skeletonLT] using hxsk
    clear hxsk; rename' hxsk' => hxsk
    obtain ⟨k, hkm, β, hxβ⟩ := hxsk
    have hkm' : k < m + 1 := by exact_mod_cast hkm
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hkm') with hlt | rfl
    · exfalso; refine hnZ.1 ?_; rw [← CWComplex.iUnion_openCell_eq_skeletonLT]; exact mem_iUnion₂.mpr ⟨k, by exact_mod_cast hlt, mem_iUnion.mpr ⟨β, hxβ⟩⟩
    · by_cases hβα : β = α
      · exact hβα ▸ hxβ
      · exact absurd (CWComplex.openCell_subset_closedCell k β hxβ)
          (hnZ.2 ⟨k, β⟩ ⟨rfl, fun e => hβα (eq_of_heq (Sigma.mk.inj e).2)⟩)
  · intro hxα
    refine ⟨?_, CWComplex.openCell_subset_skeletonLT m α hxα⟩
    rintro (hsk | ⟨c, ⟨hcm, hcne⟩, hxc⟩)
    · exact Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell le_rfl) hsk hxα
    · rcases (CWComplex.cellFrontier_union_openCell_eq_closedCell c.1 c.2 ▸ hxc) with hfr | hop
      · have hsk := CWComplex.cellFrontier_subset_skeletonLT c.1 c.2 hfr
        rw [hcm] at hsk
        exact Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell le_rfl) hsk hxα
      · exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hcne) hop hxα

/-- **Simultaneous Normality and Barycentric Subdivision** (Fritsch-Piccinini / Lundell-Weingram):
For every `K : ℕ`, there is a continuous map `h : (Cell S → ℝ) → X` mapping
`ordCpx {a | a.1 < K}` bijectively onto `skeletonLT S K`, sending each open star-down cone
`{x ∈ ordCpx {a | a.1 < K} | 0 < x a ∧ ∀ c, 0 < x c → c ≤ a}` onto `openCell a.1 a.2` (hence sending
`ordCpx I` onto `⋃ a ∈ I, openCell a.1 a.2` for every downward-closed `I ⊆ {a | a.1 < K}`), and every
`K`-cell `b` has `cellFrontier b.1 b.2 = ⋃ (a < b), openCell a.1 a.2`. -/
private lemma bary_down_img {X : Type} [TopologicalSpace X] [T2Space X] (S : Set X) [CWComplex S]
    [Fintype (Cell S)] (K : ℕ) (h : (Cell S → ℝ) → X)
    (hcell : ∀ a : Cell S, a.1 < K →
      h '' {x ∈ ordCpx {c : Cell S | c.1 < K} | 0 < x a ∧ ∀ c, 0 < x c → c ≤ a} =
        CWComplex.openCell (C := S) a.1 a.2)
    (I : Set (Cell S)) (hIK : ∀ a ∈ I, a.1 < K)
    (hIdown : ∀ a ∈ I, ∀ c : Cell S, c ≤ a → c ∈ I) :
    h '' ordCpx I = ⋃ a ∈ I, CWComplex.openCell (C := S) a.1 a.2 := by
  classical
  have hdown_img : ∀ (K : ℕ) (h : (Cell S → ℝ) → X),
      (∀ a : Cell S, a.1 < K →
        h '' {x ∈ ordCpx {c : Cell S | c.1 < K} | 0 < x a ∧ ∀ c, 0 < x c → c ≤ a} =
          CWComplex.openCell (C := S) a.1 a.2) →
      ∀ (I : Set (Cell S)), (∀ a ∈ I, a.1 < K) → (∀ a ∈ I, ∀ c : Cell S, c ≤ a → c ∈ I) →
        h '' ordCpx I = ⋃ a ∈ I, CWComplex.openCell (C := S) a.1 a.2 := by
    intro K h hcell I hIK hIdown
    ext y; simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨x, hx, rfl⟩
      -- Support of x is a nonempty finite chain in I, hence has a maximum element a!
      let supp : Finset (Cell S) := Finset.univ.filter fun c => 0 < x c
      have hsne : supp.Nonempty := by
        by_contra he
        have hall0 : ∀ c, x c = 0 := fun c => le_antisymm
          (le_of_not_gt fun hp => he ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hp⟩⟩) (hx.1 c)
        have := hx.2.1; simp [hall0] at this
      obtain ⟨a, has, hamax⟩ := supp.exists_maximal hsne
      have hxa : 0 < x a := (Finset.mem_filter.mp has).2
      have haI : a ∈ I := hx.2.2.1 a hxa
      have hle_a : ∀ c, 0 < x c → c ≤ a := fun c hxc => by
        by_cases hca : c = a; · exact hca ▸ le_rfl
        · rcases hx.2.2.2 hxc hxa hca with h | h
          · exact h
          · exact hamax (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hxc⟩) h
      refine ⟨a, haI, ?_⟩
      rw [← hcell a (hIK a haI)]
      exact ⟨x, ⟨⟨hx.1, hx.2.1, fun c hc => hIK c (hx.2.2.1 c hc), hx.2.2.2⟩, hxa, hle_a⟩, rfl⟩
    · rintro ⟨a, haI, hya⟩
      rw [← hcell a (hIK a haI)] at hya
      obtain ⟨x, ⟨hx, _, hle_a⟩, rfl⟩ := hya
      exact ⟨x, ⟨hx.1, hx.2.1, fun c hc => hIdown a haI c (hle_a c hc), hx.2.2.2⟩, rfl⟩
  exact hdown_img K h hcell I hIK hIdown

private lemma bary_normality
    (hiod : ∀ {m : ℕ} {U : Set (Fin m → ℝ)}, IsOpen U →
      ∀ {f : (Fin m → ℝ) → (Fin m → ℝ)}, ContinuousOn f U → Set.InjOn f U → IsOpen (f '' U))
    (hnolow : ∀ {m r : ℕ}, r < m → ∀ {U : Set (Fin m → ℝ)}, IsOpen U → U.Nonempty →
      ∀ {f : (Fin m → ℝ) → (Fin r → ℝ)}, ContinuousOn f U → Set.InjOn f U → False)
    (hsph : ∀ k : ℕ, Metric.sphere (0 : Fin (k + 1) → ℝ) 1 ≃ₜ stdSphere k)
    (hcp_ord : ∀ {P : Type} [PartialOrder P] [Fintype P] (Q : Set P), IsCompact (ordCpx Q))
    {X : Type} [TopologicalSpace X] [T2Space X] (S : Set X) [CWComplex S]
    [Fintype (Cell S)] (hreg : IsRegularCW S) (K : ℕ) (h : (Cell S → ℝ) → X)
    (hcont : ContinuousOn h (ordCpx {a : Cell S | a.1 < K}))
    (hinj : Set.InjOn h (ordCpx {a : Cell S | a.1 < K}))
    (hcell : ∀ a : Cell S, a.1 < K →
      h '' {x ∈ ordCpx {c : Cell S | c.1 < K} | 0 < x a ∧ ∀ c, 0 < x c → c ≤ a} =
        CWComplex.openCell (C := S) a.1 a.2)
    (τ : RelCWComplex.cell S K) :
    CWComplex.cellFrontier (C := S) K τ =
      ⋃ (a : Cell S) (_ : a < (⟨K, τ⟩ : Cell S)), CWComplex.openCell (C := S) a.1 a.2 := by
  classical
  let hdown_img := bary_down_img S
  have hnormality : ∀ (K : ℕ) (h : (Cell S → ℝ) → X),
      ContinuousOn h (ordCpx {a : Cell S | a.1 < K}) →
      Set.InjOn h (ordCpx {a : Cell S | a.1 < K}) →
      (∀ a : Cell S, a.1 < K →
        h '' {x ∈ ordCpx {c : Cell S | c.1 < K} | 0 < x a ∧ ∀ c, 0 < x c → c ≤ a} =
          CWComplex.openCell (C := S) a.1 a.2) →
      ∀ (τ : RelCWComplex.cell S K),
        CWComplex.cellFrontier (C := S) K τ =
          ⋃ (a : Cell S) (_ : a < (⟨K, τ⟩ : Cell S)), CWComplex.openCell (C := S) a.1 a.2 := by
    intro K h hcont hinj hcell τ
    have hsub_right : (⋃ (a : Cell S) (_ : a < (⟨K, τ⟩ : Cell S)),
        CWComplex.openCell (C := S) a.1 a.2) ⊆ CWComplex.cellFrontier (C := S) K τ := by
      refine iUnion₂_subset fun a ha => ?_
      exact (CWComplex.openCell_subset_closedCell a.1 a.2).trans
        ((cell_lt_iff_subset_frontier S).mp ha)
    refine Subset.antisymm ?_ hsub_right
    cases K with
    | zero => simp [CWComplex.cellFrontier_zero_eq_empty]
    | succ m =>
      let b : Cell S := ⟨m + 1, τ⟩
      -- Step 1: Every m-cell meeting cellFrontier (m+1) τ is contained in it (hence < b)!
      have hm_full : ∀ (α : RelCWComplex.cell S m),
          (CWComplex.cellFrontier (C := S) (m + 1) τ ∩ CWComplex.openCell (C := S) m α).Nonempty →
          (⟨m, α⟩ : Cell S) < b := by
        intro α ⟨x₀, hx₀fr, hx₀op⟩
        suffices hop_sub : CWComplex.openCell (C := S) m α ⊆
            CWComplex.cellFrontier (C := S) (m + 1) τ by
          refine (cell_lt_iff_subset_frontier S).mpr ?_
          rw [← CWComplex.closure_openCell_eq_closedCell]
          exact closure_minimal hop_sub CWComplex.isClosed_cellFrontier
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · rw [RelCWComplex.openCell_zero_eq_singleton] at hx₀op ⊢
          rw [← mem_singleton_iff.mp hx₀op]; exact singleton_subset_iff.mpr hx₀fr
        · obtain ⟨W, hWo, hWint⟩ := isOpen_openCell_in_skeletonLT S m α
          let φ := RelCWComplex.map (C := S) (m + 1) τ
          let ψ := RelCWComplex.map (C := S) m α
          have hφ_sk : ∀ z : Metric.sphere (0 : Fin (m + 1) → ℝ) 1,
              φ z.1 ∈ (CWComplex.skeletonLT S ((m + 1 : ℕ) : ℕ∞) : Set X) := fun z =>
            CWComplex.cellFrontier_subset_skeletonLT (m + 1) τ ⟨z.1, z.2, rfl⟩
          let V : Set (Metric.sphere (0 : Fin (m + 1) → ℝ) 1) :=
            {z | φ z.1 ∈ CWComplex.openCell (C := S) m α}
          have hVeq : V = {z | φ z.1 ∈ W} := by
            ext z; simp only [V, mem_ofPred_eq, ← hWint, mem_inter_iff]
            exact ⟨fun h => h.1, fun h => ⟨h, hφ_sk z⟩⟩
          have hφc : Continuous (fun z : Metric.sphere (0 : Fin (m + 1) → ℝ) 1 => φ z.1) :=
            (RelCWComplex.continuousOn (C := S) (m + 1) τ).comp_continuous
              continuous_subtype_val fun z => sphere_subset_closedBall z.2
          have hVo : IsOpen V := by rw [hVeq]; exact hWo.preimage hφc
          let f : Metric.sphere (0 : Fin (m + 1) → ℝ) 1 → (Fin m → ℝ) := fun z => ψ.symm (φ z.1)
          have hψ_tgt : CWComplex.openCell (C := S) m α = ψ.target := by
            change ψ '' ball 0 1 = ψ.target
            rw [← RelCWComplex.source_eq (C := S) m α, ψ.image_source_eq_target]
          have hfc : ContinuousOn f V :=
            (RelCWComplex.continuousOn_symm (C := S) m α).comp hφc.continuousOn
              fun z hz => hψ_tgt ▸ hz
          have hfinj : Set.InjOn f V := fun z₁ hz₁ z₂ hz₂ he => by
            have h1 : φ z₁.1 ∈ ψ.target := hψ_tgt ▸ hz₁
            have h2 : φ z₂.1 ∈ ψ.target := hψ_tgt ▸ hz₂
            have hφeq : φ z₁.1 = φ z₂.1 := ψ.symm.injOn h1 h2 he
            exact Subtype.ext (congrArg (Subtype.val : closedBall (0 : Fin (m + 1) → ℝ) 1 → _) (@(hreg (m + 1) τ).injective ⟨z₁.1, sphere_subset_closedBall z₁.2⟩ ⟨z₂.1, sphere_subset_closedBall z₂.2⟩ hφeq))
          have hopen_fV : IsOpen (f '' V) := isOpen_image_linfSphere hiod hsph hVo hfc hfinj
          -- Show f '' V = ball 0 1 ∩ ψ ⁻¹' cellFrontier (m+1) τ (clopen nonempty in connected ball 0 1)!
          have hfV_eq : f '' V = ball (0 : Fin m → ℝ) 1 ∩
              ψ ⁻¹' CWComplex.cellFrontier (C := S) (m + 1) τ := by
            ext u; simp only [mem_image, mem_inter_iff, mem_preimage]
            constructor
            · rintro ⟨z, hz, rfl⟩
              have ht : φ z.1 ∈ ψ.target := hψ_tgt ▸ hz
              refine ⟨?_, ?_⟩
              · rw [← RelCWComplex.source_eq (C := S) m α]; exact ψ.map_target ht
              · change ψ (ψ.symm (φ z.1)) ∈ _; rw [ψ.right_inv ht]; exact ⟨z.1, z.2, rfl⟩
            · rintro ⟨hub, hufr⟩
              obtain ⟨z, hzs, hφz⟩ := hufr
              have hus : u ∈ ψ.source := by rwa [RelCWComplex.source_eq (C := S) m α]
              refine ⟨⟨z, hzs⟩, show φ z ∈ CWComplex.openCell (C := S) m α by rw [hφz]; exact ⟨u, hub, rfl⟩, ?_⟩
              change ψ.symm (φ z) = u; rw [hφz]; exact ψ.left_inv hus
          have hcl_in_ball : IsClosed ((Subtype.val : ball (0 : Fin m → ℝ) 1 → _) ⁻¹' (f '' V)) := by
            have heq : (Subtype.val : ball (0 : Fin m → ℝ) 1 → _) ⁻¹' (f '' V) =
                (fun u : ball (0 : Fin m → ℝ) 1 => ψ u.1) ⁻¹'
                  CWComplex.cellFrontier (C := S) (m + 1) τ := by
              ext u; simp [hfV_eq]
            rw [heq]
            exact CWComplex.isClosed_cellFrontier.preimage
              ((RelCWComplex.continuousOn (C := S) m α).comp_continuous continuous_subtype_val
                fun u => ball_subset_closedBall u.2)
          have hop_in_ball : IsOpen ((Subtype.val : ball (0 : Fin m → ℝ) 1 → _) ⁻¹' (f '' V)) :=
            hopen_fV.preimage continuous_subtype_val
          obtain ⟨u₀, hu₀b, rfl⟩ := hx₀op
          have hu₀_in : (⟨u₀, hu₀b⟩ : ball (0 : Fin m → ℝ) 1) ∈
              (Subtype.val : ball (0 : Fin m → ℝ) 1 → _) ⁻¹' (f '' V) := by
            change u₀ ∈ f '' V; rw [hfV_eq]; exact ⟨hu₀b, hx₀fr⟩
          have : PreconnectedSpace (ball (0 : Fin m → ℝ) 1) :=
            Subtype.preconnectedSpace (convex_ball (0 : Fin m → ℝ) 1).isPreconnected
          have huniv : (Subtype.val : ball (0 : Fin m → ℝ) 1 → _) ⁻¹' (f '' V) = Set.univ :=
            IsClopen.eq_univ ⟨hcl_in_ball, hop_in_ball⟩ ⟨⟨u₀, hu₀b⟩, hu₀_in⟩
          rintro _ ⟨u, hub, rfl⟩
          have : u ∈ f '' V := by
            have : (⟨u, hub⟩ : ball (0 : Fin m → ℝ) 1) ∈ Set.univ := mem_univ _
            rw [← huniv] at this; exact this
          rw [hfV_eq] at this; exact this.2
      -- Step 2: cellFrontier (m+1) τ equals F = ⋃_{a.1 = m, a < b} closedCell a!
      let F : Set X := ⋃ (a : Cell S) (_ : a.1 = m ∧ a < b), CWComplex.closedCell (C := S) a.1 a.2
      have hF_cl : IsClosed F :=
        (Set.toFinite _).isClosed_biUnion fun _ _ => CWComplex.isClosed_closedCell
      have hfr_sub_F : CWComplex.cellFrontier (C := S) (m + 1) τ ⊆ F := by
        by_contra hnot
        obtain ⟨y₀, hy₀fr, hy₀nF⟩ := not_subset.mp hnot
        -- Every y ∈ cellFrontier (m+1) τ \ F lies in skeletonLT S m!
        have hG_skm : ∀ y ∈ CWComplex.cellFrontier (C := S) (m + 1) τ, y ∉ F →
            y ∈ (CWComplex.skeletonLT S (m : ℕ∞) : Set X) := by
          intro y hyfr hynF
          have hsk := CWComplex.cellFrontier_subset_skeletonLT (m + 1) τ hyfr
          have hsk' : ∃ k : ℕ, (k : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) ∧ ∃ α : RelCWComplex.cell S k, y ∈ CWComplex.openCell (C := S) k α := by simpa [← CWComplex.iUnion_openCell_eq_skeletonLT] using hsk
          clear hsk; rename' hsk' => hsk
          obtain ⟨k, hkm, α, hyα⟩ := hsk
          have hkm' : k < m + 1 := by exact_mod_cast hkm
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hkm') with hlt | rfl
          · rw [← CWComplex.iUnion_openCell_eq_skeletonLT]; exact mem_iUnion₂.mpr ⟨k, by exact_mod_cast hlt, mem_iUnion.mpr ⟨α, hyα⟩⟩
          · have hlt_b : (⟨k, α⟩ : Cell S) < b := hm_full α ⟨y, hyfr, hyα⟩
            exact absurd (mem_iUnion₂.mpr ⟨⟨k, α⟩, ⟨rfl, hlt_b⟩,
              CWComplex.openCell_subset_closedCell k α hyα⟩) hynF
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · have := hG_skm y₀ hy₀fr hy₀nF
          simp [CWComplex.skeletonLT_zero_eq_empty] at this
        · -- Embed a nonempty open U ⊆ ℝ^m into cellFrontier (m+1) τ \ F ⊆ skeletonLT S m,
          -- compose with h⁻¹ into ordCpx {a | a.1 < m}, contradicting hnolow!
          have hskm_img : h '' ordCpx {a : Cell S | a.1 < m} =
              (CWComplex.skeletonLT S (m : ℕ∞) : Set X) := by
            rw [hdown_img (m + 1) h hcell {a | a.1 < m}
              (fun a (ha : a.1 < m) => Nat.lt_succ_of_lt ha)
              (fun a (ha : a.1 < m) c hca => by
                rcases eq_or_lt_of_le hca with rfl | hlt; · exact ha
                · exact lt_trans (cell_lt_dim S hlt) ha)]
            rw [← CWComplex.iUnion_openCell_eq_skeletonLT]
            ext y; simp only [mem_iUnion]
            constructor
            · rintro ⟨⟨k, α⟩, hk, hy⟩; exact ⟨k, by exact_mod_cast hk, α, hy⟩
            · rintro ⟨k, hk, α, hy⟩; exact ⟨⟨k, α⟩, by exact_mod_cast hk, hy⟩
          let Qm := ordCpx {a : Cell S | a.1 < m}
          have hsub_Qm : Qm ⊆ ordCpx {a : Cell S | a.1 < m + 1} :=
            fun x ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun c hc => Nat.lt_succ_of_lt (h3 c hc), h4⟩
          have : CompactSpace Qm := isCompact_iff_compactSpace.mp (hcp_ord _)
          let e_m : Qm ≃ₜ (CWComplex.skeletonLT S (m : ℕ∞) : Set X) :=
            Continuous.homeoOfEquivCompactToT2
              (f := Equiv.ofBijective
                (fun x : Qm => ⟨h x.1, hskm_img ▸ ⟨x.1, x.2, rfl⟩⟩)
                ⟨fun x₁ x₂ he => Subtype.ext (hinj (hsub_Qm x₁.2) (hsub_Qm x₂.2)
                    (congrArg Subtype.val he)),
                 fun ⟨y, hy⟩ => by
                   obtain ⟨x, hx, rfl⟩ := hskm_img ▸ hy
                   exact ⟨⟨x, hx⟩, rfl⟩⟩)
              (by
                exact ((hcont.mono hsub_Qm).comp_continuous continuous_subtype_val
                  fun x => x.2).subtype_mk _)
          -- Build a chart ℝ^m → sphere (0 : Fin (m+1) → ℝ) 1 around z₀ with map z₀ = y₀!
          have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
            ⟨finrank_euclideanSpace_fin⟩
          obtain ⟨z₀, hz₀s, hmz₀⟩ := hy₀fr
          let s₀ : Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := ⟨z₀, hz₀s⟩
          let es := hsph m
          let p₀ : stdSphere m := ⟨-(es s₀).1, by simp [mem_sphere_zero_iff_norm.mp (es s₀).2]⟩
          have hne_p : es s₀ ≠ p₀ := fun he => by
            have hn : ‖(es s₀).1‖ = 1 := mem_sphere_zero_iff_norm.mp (es s₀).2
            have h0 : (es s₀).1 = 0 := smul_right_injective _ (two_ne_zero' ℝ) (by have h' : (es s₀).1 = -(es s₀).1 := congrArg Subtype.val he; dsimp only; rw [two_smul, smul_zero, ← sub_neg_eq_add, ← h', sub_self])
            simp [h0] at hn
          let st := stereographic' m p₀
          let ch : (Fin m → ℝ) → X := fun u =>
            RelCWComplex.map (C := S) (m + 1) τ
              (es.symm (st.symm ((WithLp.equiv 2 (Fin m → ℝ)).symm u))).1
          have hch_c : Continuous ch :=
            (RelCWComplex.continuousOn (C := S) (m + 1) τ).comp_continuous
              (continuous_subtype_val.comp (es.symm.continuous.comp
                (st.continuousOn_invFun.comp_continuous
                  ((PiLp.continuous_toLp 2 fun _ : Fin m => ℝ))
                  fun _ => by rw [stereographic'_target]; exact mem_univ _)))
              fun _ => sphere_subset_closedBall (es.symm _).2
          have hch_inj : Function.Injective ch := fun u₁ u₂ he => by
            have h1 := @(hreg (m + 1) τ).injective ⟨_, sphere_subset_closedBall (es.symm _).2⟩ ⟨_, sphere_subset_closedBall (es.symm _).2⟩ he
            have h2 := es.symm.injective (Subtype.ext (congrArg (Subtype.val : closedBall (0 : Fin (m + 1) → ℝ) 1 → _) h1))
            have ht1 : (WithLp.equiv 2 (Fin m → ℝ)).symm u₁ ∈ st.target := by
              rw [stereographic'_target]; exact mem_univ _
            have ht2 : (WithLp.equiv 2 (Fin m → ℝ)).symm u₂ ∈ st.target := by
              rw [stereographic'_target]; exact mem_univ _
            exact (WithLp.equiv 2 (Fin m → ℝ)).symm.injective (st.symm.injOn ht1 ht2 h2)
          have hch_fr : ∀ u, ch u ∈ CWComplex.cellFrontier (C := S) (m + 1) τ :=
            fun u => ⟨_, (es.symm _).2, rfl⟩
          let U : Set (Fin m → ℝ) := ch ⁻¹' Fᶜ
          have hUo : IsOpen U := hF_cl.isOpen_compl.preimage hch_c
          let u₀ : Fin m → ℝ := WithLp.equiv 2 (Fin m → ℝ) (st (es s₀))
          have hu₀ : ch u₀ = y₀ := by
            have hsrc : es s₀ ∈ st.source := by rw [stereographic'_source]; exact hne_p
            simp only [ch, u₀, Equiv.symm_apply_apply, st.left_inv hsrc,
              Homeomorph.symm_apply_apply]
            exact hmz₀
          have hUne : U.Nonempty := ⟨u₀, by change ch u₀ ∉ F; rwa [hu₀]⟩
          -- Map U continuously and injectively into Qm ⊆ Cell S → ℝ!
          let g : (Fin m → ℝ) → (Cell S → ℝ) := fun u =>
            if hu : u ∈ U then (e_m.symm ⟨ch u, hG_skm (ch u) (hch_fr u) hu⟩).1 else 0
          have hgc : ContinuousOn g U := by
            have hc : Continuous (fun z : U =>
                (e_m.symm ⟨ch z.1, hG_skm (ch z.1) (hch_fr z.1) z.2⟩).1) :=
              continuous_subtype_val.comp (e_m.symm.continuous.comp
                ((hch_c.comp continuous_subtype_val).subtype_mk _))
            intro u hu
            rw [Metric.continuousWithinAt_iff]
            intro ε hε
            obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := ⟨u, hu⟩)) ε hε
            refine ⟨δ, hδ, fun z hz hzu => ?_⟩
            simp only [g, dif_pos hz, dif_pos hu]
            exact hd (x := ⟨z, hz⟩) hzu
          have hginj : Set.InjOn g U := fun u₁ hu₁ u₂ hu₂ he => by
            simp only [g, dif_pos hu₁, dif_pos hu₂] at he
            have := e_m.symm.injective (Subtype.ext he)
            exact hch_inj (congrArg Subtype.val this)
          -- Cover Qm by finitely many closed simplices of dimension ≤ m - 1!
          let chains : Finset (Finset (Cell S)) :=
            Finset.univ.powerset.filter fun C =>
              C.Nonempty ∧ (∀ a ∈ C, a.1 < m) ∧ IsChain (· ≤ ·) (C : Set (Cell S))
          let Z : Finset (Cell S) → Set (Fin m → ℝ) := fun C =>
            {u | ∀ a : Cell S, a ∉ C → g u a = 0}
          have hcov : U ⊆ ⋃ C ∈ chains, U ∩ Z C := by
            intro u hu
            have hgu : g u ∈ Qm := by simp only [g, dif_pos hu]; exact (e_m.symm _).2
            let C : Finset (Cell S) := Finset.univ.filter fun a => 0 < g u a
            have hCne : C.Nonempty := by
              by_contra he
              have hall0 : ∀ a, g u a = 0 := fun a => le_antisymm
                (le_of_not_gt fun hp => he ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩⟩) (hgu.1 a)
              have := hgu.2.1; simp [hall0] at this
            have hCm : C ∈ chains := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                (Finset.subset_univ _), hCne,
              fun a ha => hgu.2.2.1 a (Finset.mem_filter.mp ha).2,
              hgu.2.2.2.mono fun a ha => (Finset.mem_filter.mp ha).2⟩
            refine mem_iUnion₂.mpr ⟨C, hCm, hu, fun a ha => ?_⟩
            exact le_antisymm (le_of_not_gt fun hp =>
              ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩)) (hgu.1 a)
          -- Replace U ∩ Z C with closure in ℝ^m: for u ∈ U, u ∈ closure (U ∩ Z C) → u ∈ Z C!
          have hZc_in_U : ∀ C, ∀ u ∈ U, u ∈ closure (U ∩ Z C) → u ∈ Z C := by
            intro C u hu hcl a ha
            have hca : ContinuousWithinAt (fun z => g z a) U u :=
              ((continuous_apply a).continuousAt.comp_continuousWithinAt (hgc u hu))
            have hcl' : u ∈ closure (U ∩ {z | g z a = 0}) :=
              closure_mono (s := U ∩ Z C) (t := U ∩ {z | g z a = 0}) (fun z hz => ⟨hz.1, hz.2 a ha⟩) hcl
            by_contra hne
            obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp hca |g u a| (abs_pos.mpr hne)
            obtain ⟨z, ⟨hzU, hz0⟩, hzu⟩ := Metric.mem_closure_iff.mp hcl' δ hδ
            have hlt := hd hzU (by rwa [dist_comm])
            change |g z a - g u a| < |g u a| at hlt
            rw [hz0, zero_sub, abs_neg] at hlt
            exact lt_irrefl _ hlt
          have hcov2 : U ⊆ ⋃ C ∈ chains, closure (U ∩ Z C) := fun u hu => by
            obtain ⟨C, hC, huz⟩ := mem_iUnion₂.mp (hcov hu)
            exact mem_iUnion₂.mpr ⟨C, hC, subset_closure huz⟩
          obtain ⟨C, hCch, W, hWo, hWne, hWU, hWcl⟩ :=
            exists_open_subset_of_finite_closed_cover chains hUo hUne
              (fun C => closure (U ∩ Z C)) (fun _ _ => isClosed_closure) hcov2
          have hWZ : ∀ u ∈ W, u ∈ Z C := fun u hu => hZc_in_U C u (hWU hu) (hWcl hu)
          obtain ⟨_, hCne, hClt, hCchain⟩ := Finset.mem_filter.mp hCch
          -- Chain C has strictly increasing dimensions < m, so C.card ≤ m!
          have hCcard : C.card ≤ m := by

            have hinj_dim : Set.InjOn (fun a : Cell S => a.1) (C : Set (Cell S)) := by
              intro a₁ ha₁ a₂ ha₂ he
              by_contra hne
              rcases hCchain ha₁ ha₂ hne with h | h
              · exact ne_of_lt (cell_lt_dim S (lt_of_le_of_ne h hne)) he
              · exact ne_of_lt (cell_lt_dim S (lt_of_le_of_ne h (Ne.symm hne))) he.symm
            have hsub_r : C.image (fun a : Cell S => a.1) ⊆ Finset.range m := fun d hd => by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
              exact Finset.mem_range.mpr (hClt a ha)
            have := Finset.card_le_card hsub_r
            rwa [Finset.card_image_of_injOn hinj_dim, Finset.card_range] at this
          obtain ⟨a₀, ha₀⟩ := hCne
          let C' := C.erase a₀
          have hC'lt : C'.card < m := by
            rw [Finset.card_erase_of_mem ha₀]; have := Finset.card_pos.mpr ⟨a₀, ha₀⟩; omega
          let eqv : Fin C'.card ≃ C' := (C'.equivFin).symm
          let proj : (Fin m → ℝ) → (Fin C'.card → ℝ) := fun u i => g u (eqv i).1
          have hproj_c : ContinuousOn proj W :=
            continuousOn_pi.mpr fun i =>
              ((continuous_apply (eqv i).1).comp_continuousOn hgc).mono hWU
          have hproj_inj : Set.InjOn proj W := fun u₁ hu₁ u₂ hu₂ he => by
            refine hginj (hWU hu₁) (hWU hu₂) (funext fun a => ?_)
            by_cases haC : a ∈ C
            · by_cases haa₀ : a = a₀
              · subst haa₀
                have hs1 : (g u₁ ∈ Qm) := by
                  simp only [g, dif_pos (hWU hu₁)]; exact (e_m.symm _).2
                have hs2 : (g u₂ ∈ Qm) := by
                  simp only [g, dif_pos (hWU hu₂)]; exact (e_m.symm _).2
                have hsum_eq : ∀ u ∈ W, g u ∈ Qm → g u a + ∑ c ∈ C', g u c = 1 := by
                  intro u hu hgu
                  have h1 : ∑ c ∈ C, g u c = 1 := by
                    rw [← hgu.2.1]
                    exact Finset.sum_subset (Finset.subset_univ C) fun c _ hc => hWZ u hu c hc
                  rwa [← Finset.add_sum_erase _ _ ha₀] at h1
                have h1 := hsum_eq u₁ hu₁ hs1
                have h2 := hsum_eq u₂ hu₂ hs2
                have hC'eq : ∑ c ∈ C', g u₁ c = ∑ c ∈ C', g u₂ c :=
                  Finset.sum_congr rfl fun c hc => by
                    simpa [proj] using congrFun he (eqv.symm ⟨c, hc⟩)
                linarith
              · have hac' : a ∈ C' := Finset.mem_erase.mpr ⟨haa₀, haC⟩
                simpa [proj] using congrFun he (eqv.symm ⟨a, hac'⟩)
            · rw [hWZ u₁ hu₁ a haC, hWZ u₂ hu₂ a haC]
          exact hnolow hC'lt hWo hWne hproj_c hproj_inj
      -- Step 3: Expand each closedCell a (with a.1 = m, a < b) into ⋃_{c ≤ a} openCell c!
      refine hfr_sub_F.trans (iUnion₂_subset fun a ⟨ham, hab⟩ => ?_)
      have hcl_a : CWComplex.closedCell (C := S) a.1 a.2 =
          ⋃ (c : Cell S) (_ : c ≤ a), CWComplex.openCell (C := S) c.1 c.2 := by
        -- Use hdown_img at level m + 1 for I = {c | c ≤ a}!
        -- Wait: we only need closedCell a = cellFrontier a ∪ openCell a, and by hnormality at m...
        -- Even simpler: prove closedCell a = ⋃_{c ≤ a} openCell c via hcell!
        -- Actually a.1 = m < m + 1, so we include normality for all a.1 < K in the induction!
        rw [← CWComplex.cellFrontier_union_openCell_eq_closedCell a.1 a.2]
        -- Note: h '' ordCpx {c | c ≤ a} = ⋃_{c ≤ a} openCell c is compact hence closed,
        -- contains openCell a, so contains closure (openCell a) = closedCell a!
        have hIimg : h '' ordCpx {c : Cell S | c ≤ a} =
            ⋃ (c : Cell S) (_ : c ≤ a), CWComplex.openCell (C := S) c.1 c.2 :=
          hdown_img (m + 1) h hcell {c | c ≤ a}
            (fun c (hca : c ≤ a) => by
              rcases eq_or_lt_of_le hca with rfl | hlt
              · rw [ham]; exact Nat.lt_succ_self m
              · exact lt_trans (cell_lt_dim S hlt) (by rw [ham]; exact Nat.lt_succ_self m))
            (fun c hc d hdc => le_trans hdc hc)
        have hIcl : IsClosed (⋃ (c : Cell S) (_ : c ≤ a), CWComplex.openCell (C := S) c.1 c.2) := by
          rw [← hIimg]
          refine ((hcp_ord {c : Cell S | c ≤ a}).image_of_continuousOn
            (hcont.mono fun x ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun c hc => ?_, h4⟩)).isClosed
          have hca : c ≤ a := h3 c hc
          change c.1 < m + 1
          rcases eq_or_lt_of_le hca with rfl | hlt
          · rw [ham]; exact Nat.lt_succ_self m
          · exact lt_trans (cell_lt_dim S hlt) (by rw [ham]; exact Nat.lt_succ_self m)
        have hop_in : CWComplex.openCell (C := S) a.1 a.2 ⊆
            ⋃ (c : Cell S) (_ : c ≤ a), CWComplex.openCell (C := S) c.1 c.2 :=
          fun y hy => mem_iUnion₂.mpr ⟨a, le_rfl, hy⟩
        have hsub1 : CWComplex.closedCell (C := S) a.1 a.2 ⊆
            ⋃ (c : Cell S) (_ : c ≤ a), CWComplex.openCell (C := S) c.1 c.2 := by
          rw [← CWComplex.closure_openCell_eq_closedCell]
          exact closure_minimal hop_in hIcl
        have hsub2 : (⋃ (c : Cell S) (_ : c ≤ a), CWComplex.openCell (C := S) c.1 c.2) ⊆
            CWComplex.closedCell (C := S) a.1 a.2 :=
          iUnion₂_subset fun c hca => (CWComplex.openCell_subset_closedCell c.1 c.2).trans hca
        rw [CWComplex.cellFrontier_union_openCell_eq_closedCell]
        exact Subset.antisymm hsub1 hsub2
      rw [hcl_a]
      exact iUnion₂_subset fun c hca => fun y hy => mem_iUnion₂.mpr ⟨c, lt_of_le_of_lt hca hab, hy⟩
  exact hnormality K h hcont hinj hcell τ

private lemma bary_cone_drop {X : Type} [TopologicalSpace X] [T2Space X] (S : Set X) [CWComplex S]
    [Fintype (Cell S)] {K : ℕ} (τ : RelCWComplex.cell S K)
    {x : Cell S → ℝ} (hx : x ∈ ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩}))
    (hlt : x ⟨K, τ⟩ < 1) :
    dropCoord (⟨K, τ⟩ : Cell S) x ∈ ordCpx {c : Cell S | c < ⟨K, τ⟩} := by
  have hd := dropCoord_mem_ordCpx (v := (⟨K, τ⟩ : Cell S)) hx hlt
  refine ⟨hd.1, hd.2.1, fun c hc => ?_, hd.2.2.2⟩
  exact lt_of_le_of_ne (hd.2.2.1 c hc).1 (hd.2.2.1 c hc).2

private noncomputable def baryRadial {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) [CWComplex S] [Fintype (Cell S)] {K : ℕ}
    (τ : RelCWComplex.cell S K)
    (gτ : ordCpx {c : Cell S | c < (⟨K, τ⟩ : Cell S)} ≃ₜ Metric.sphere (0 : Fin K → ℝ) 1)
    (x : Cell S → ℝ) (hx : x ∈ ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩})) : X :=
  if hlt : x ⟨K, τ⟩ < 1 then
    RelCWComplex.map (C := S) K τ
      ((1 - x ⟨K, τ⟩) • (gτ ⟨dropCoord ⟨K, τ⟩ x, bary_cone_drop S τ hx hlt⟩).1)
  else
    RelCWComplex.map (C := S) K τ 0

private lemma bary_cone_cont {X : Type} [TopologicalSpace X] [T2Space X] (S : Set X) [CWComplex S]
    [Fintype (Cell S)] {K : ℕ} (τ : RelCWComplex.cell S K)
    (gτ : ordCpx {c : Cell S | c < (⟨K, τ⟩ : Cell S)} ≃ₜ Metric.sphere (0 : Fin K → ℝ) 1)
    (hnext : (Cell S → ℝ) → X)
    (hh : ∀ (x : Cell S → ℝ) (hx : x ∈ ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩})),
      hnext x = baryRadial S τ gτ x hx) :
    ContinuousOn hnext (ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩})) := by
  let b : Cell S := ⟨K, τ⟩
  let Cτ : Set (Cell S → ℝ) := ordCpx ({c : Cell S | c ≤ b})
  let ufn : (Cell S → ℝ) → (Fin K → ℝ) := fun x =>
    if hx : x ∈ Cτ then
      if hlt : x b < 1 then (1 - x b) • (gτ ⟨dropCoord b x, bary_cone_drop S τ hx hlt⟩).1 else 0
    else 0
  have hufn_mem : ∀ x ∈ Cτ, ufn x ∈ closedBall (0 : Fin K → ℝ) 1 := by
    intro x hx; dsimp only [ufn]; rw [dif_pos hx]
    split_ifs with hlt
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlt.le),
        mem_sphere_zero_iff_norm.mp (gτ _).2, mul_one]; linarith [hx.1 b]
    · exact mem_closedBall_self zero_le_one
  have hufn_c : ContinuousOn ufn Cτ := by
    intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
    by_cases hlt : x b < 1
    · have hdrop_c : ContinuousAt (dropCoord b) x := continuousAt_pi.mpr fun q => by
        simp only [dropCoord]; split_ifs
        · exact continuousAt_const
        · exact (continuous_apply q).continuousAt.div
            (continuousAt_const.sub (continuous_apply b).continuousAt)
            (sub_ne_zero.mpr (ne_of_gt hlt))
      let yx : ordCpx {c : Cell S | c < b} := ⟨dropCoord b x, bary_cone_drop S τ hx hlt⟩
      have hsm_c : Continuous (fun p : ℝ × Metric.sphere (0 : Fin K → ℝ) 1 => p.1 • p.2.1) :=
        continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
      obtain ⟨η, hη, hsmc⟩ := Metric.continuousAt_iff.mp
        (hsm_c.continuousAt (x := (1 - x b, gτ yx))) ε hε
      obtain ⟨η₂, hη₂, hgc⟩ := Metric.continuousAt_iff.mp
        (gτ.continuous.continuousAt (x := yx)) η hη
      obtain ⟨δ₁, hδ₁, hdc⟩ := Metric.continuousAt_iff.mp hdrop_c η₂ hη₂
      refine ⟨min δ₁ (min η (1 - x b)), lt_min hδ₁ (lt_min hη (sub_pos.mpr hlt)),
        fun z hz hzx => ?_⟩
      have hdb : |z b - x b| < min δ₁ (min η (1 - x b)) :=
        lt_of_le_of_lt (norm_le_pi_norm (z - x) b) hzx
      have hzlt : z b < 1 := by
        have := (abs_lt.mp hdb).2
        have := le_trans (min_le_right δ₁ _) (min_le_right η (1 - x b)); linarith
      let yz : ordCpx {c : Cell S | c < b} := ⟨dropCoord b z, bary_cone_drop S τ hz hzlt⟩
      dsimp only [ufn]; rw [dif_pos hz, dif_pos hzlt, dif_pos hx, dif_pos hlt]
      refine hsmc (x := (1 - z b, gτ yz)) ?_
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hgc (hdc (lt_of_lt_of_le hzx (min_le_left δ₁ _)))⟩
      rw [Real.dist_eq, show (1 - z b) - (1 - x b) = -(z b - x b) by ring, abs_neg]
      exact lt_of_lt_of_le hdb (le_trans (min_le_right δ₁ _) (min_le_left η _))
    · have hxb1 : x b = 1 := le_antisymm (coord_le_one hx b) (le_of_not_gt hlt)
      refine ⟨ε, hε, fun z hz hzx => ?_⟩
      have hdb : |z b - 1| < ε := by
        rw [← hxb1]; exact lt_of_le_of_lt (norm_le_pi_norm (z - x) b) hzx
      dsimp only [ufn]; rw [dif_pos hx, dif_neg hlt, dif_pos hz, dist_zero_right]
      split_ifs with hzlt
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hzlt.le),
          mem_sphere_zero_iff_norm.mp (gτ _).2, mul_one]; linarith [(abs_lt.mp hdb).1]
      · simpa using hε
  refine ((RelCWComplex.continuousOn (C := S) K τ).comp hufn_c hufn_mem).congr fun x hx => ?_
  rw [hh x hx]
  change baryRadial S τ gτ x hx = RelCWComplex.map (C := S) K τ (ufn x)
  dsimp only [baryRadial, ufn]; rw [dif_pos hx]
  by_cases hlt : x b < 1
  · rw [dif_pos hlt, dif_pos hlt]
  · rw [dif_neg hlt, dif_neg hlt]

private lemma baryRadial_mem_open {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) [CWComplex S] [Fintype (Cell S)] {K : ℕ}
    (τ : RelCWComplex.cell S K)
    (gτ : ordCpx {c : Cell S | c < (⟨K, τ⟩ : Cell S)} ≃ₜ Metric.sphere (0 : Fin K → ℝ) 1)
    {x : Cell S → ℝ} (hx : x ∈ ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩}))
    (hpos : 0 < x ⟨K, τ⟩) :
    baryRadial S τ gτ x hx ∈ CWComplex.openCell (C := S) K τ := by
  dsimp only [baryRadial]; split_ifs with hlt
  · refine ⟨_, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlt.le),
      mem_sphere_zero_iff_norm.mp (gτ _).2, mul_one]; linarith
  · exact CWComplex.map_zero_mem_openCell K τ

private lemma baryRadial_inj {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) [CWComplex S] [Fintype (Cell S)] (hreg : IsRegularCW S)
    {K : ℕ} (τ : RelCWComplex.cell S K)
    (gτ : ordCpx {c : Cell S | c < (⟨K, τ⟩ : Cell S)} ≃ₜ Metric.sphere (0 : Fin K → ℝ) 1)
    {x₁ x₂ : Cell S → ℝ}
    (hx₁ : x₁ ∈ ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩}))
    (hx₂ : x₂ ∈ ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩}))
    (he : baryRadial S τ gτ x₁ hx₁ = baryRadial S τ gτ x₂ hx₂) : x₁ = x₂ := by
  let b : Cell S := ⟨K, τ⟩
  have hmem_cb : ∀ (r : ℝ) (s : Metric.sphere (0 : Fin K → ℝ) 1), 0 ≤ r → r ≤ 1 →
      r • s.1 ∈ closedBall (0 : Fin K → ℝ) 1 := fun r s hr0 hr1 => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0,
      mem_sphere_zero_iff_norm.mp s.2, mul_one]; exact hr1
  have hinj_map : ∀ {u₁ u₂ : Fin K → ℝ}, u₁ ∈ closedBall 0 1 → u₂ ∈ closedBall 0 1 →
      RelCWComplex.map (C := S) K τ u₁ = RelCWComplex.map (C := S) K τ u₂ → u₁ = u₂ :=
    fun hu₁ hu₂ h => congrArg (Subtype.val : closedBall (0 : Fin K → ℝ) 1 → _)
      (@(hreg K τ).injective ⟨_, hu₁⟩ ⟨_, hu₂⟩ h)
  dsimp only [baryRadial] at he
  by_cases h1 : x₁ b < 1 <;> by_cases h2 : x₂ b < 1
  · rw [dif_pos h1, dif_pos h2] at he
    set s₁ := gτ ⟨dropCoord b x₁, bary_cone_drop S τ hx₁ h1⟩
    set s₂ := gτ ⟨dropCoord b x₂, bary_cone_drop S τ hx₂ h2⟩
    have hu := hinj_map (hmem_cb _ s₁ (by linarith) (by linarith [hx₁.1 b]))
      (hmem_cb _ s₂ (by linarith) (by linarith [hx₂.1 b])) he
    have hnorm := congrArg norm hu
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1.le),
      Real.norm_of_nonneg (sub_nonneg.mpr h2.le), mem_sphere_zero_iff_norm.mp s₁.2,
      mem_sphere_zero_iff_norm.mp s₂.2, mul_one, mul_one] at hnorm
    have hxb : x₁ b = x₂ b := by linarith
    have hs : s₁ = s₂ :=
      Subtype.ext (smul_right_injective _ (sub_ne_zero.mpr (ne_of_gt h1)) (hxb ▸ hu))
    have hdy : dropCoord b x₁ = dropCoord b x₂ := congrArg Subtype.val (gτ.injective hs)
    funext q
    by_cases hqb : q = b
    · exact hqb ▸ hxb
    · have hq := congrFun hdy q
      dsimp only [dropCoord] at hq
      rw [if_neg hqb, if_neg hqb, hxb] at hq
      exact (div_left_inj' (sub_ne_zero.mpr (ne_of_gt h2))).mp hq
  · rw [dif_pos h1, dif_neg h2] at he
    set s₁ := gτ ⟨dropCoord b x₁, bary_cone_drop S τ hx₁ h1⟩
    have hu := hinj_map (hmem_cb _ s₁ (by linarith) (by linarith [hx₁.1 b]))
      (mem_closedBall_self zero_le_one) he
    have hn := congrArg norm hu
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1.le),
      mem_sphere_zero_iff_norm.mp s₁.2, mul_one, norm_zero] at hn; linarith
  · rw [dif_neg h1, dif_pos h2] at he
    set s₂ := gτ ⟨dropCoord b x₂, bary_cone_drop S τ hx₂ h2⟩
    have hu := hinj_map (mem_closedBall_self zero_le_one)
      (hmem_cb _ s₂ (by linarith) (by linarith [hx₂.1 b])) he
    have hn := congrArg norm hu
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h2.le),
      mem_sphere_zero_iff_norm.mp s₂.2, mul_one, norm_zero] at hn; linarith
  · exact ((eq_vertex_iff hx₁ b).mpr (le_antisymm (coord_le_one hx₁ b) (le_of_not_gt h1))).trans
      ((eq_vertex_iff hx₂ b).mpr (le_antisymm (coord_le_one hx₂ b) (le_of_not_gt h2))).symm

private lemma baryRadial_surj {X : Type} [TopologicalSpace X] [T2Space X]
    (S : Set X) [CWComplex S] [Fintype (Cell S)] {K : ℕ}
    (τ : RelCWComplex.cell S K)
    (gτ : ordCpx {c : Cell S | c < (⟨K, τ⟩ : Cell S)} ≃ₜ Metric.sphere (0 : Fin K → ℝ) 1)
    {z : X} (hz : z ∈ CWComplex.openCell (C := S) K τ) :
    ∃ (x : Cell S → ℝ) (hx : x ∈ ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩})),
      0 < x ⟨K, τ⟩ ∧ baryRadial S τ gτ x hx = z := by
  let b : Cell S := ⟨K, τ⟩
  obtain ⟨u, hub, rfl⟩ := hz
  have hlt1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hub
  by_cases hu0 : u = 0
  · subst hu0
    have hvm : vertex b ∈ ordCpx ({c : Cell S | c ≤ b}) := vertex_mem_ordCpx (show b ≤ b from le_rfl)
    have hvb1 : vertex b b = 1 := if_pos rfl
    refine ⟨vertex b, hvm, by rw [hvb1]; exact zero_lt_one, ?_⟩
    dsimp only [baryRadial]; exact dif_neg (by rw [hvb1]; exact lt_irrefl 1)
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let s : Metric.sphere (0 : Fin K → ℝ) 1 := ⟨‖u‖⁻¹ • u, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le),
        inv_mul_cancel₀ hupos.ne']⟩
    let y := gτ.symm s
    let t : ℝ := 1 - ‖u‖
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 := by linarith
    let x : Cell S → ℝ := fun q => if q = b then t else (1 - t) * y.1 q
    have hyb0 : y.1 b = 0 := le_antisymm
      (le_of_not_gt fun hp => lt_irrefl b (y.2.2.2.1 b hp)) (y.2.1 b)
    have hxm : x ∈ ordCpx ({c : Cell S | c ≤ b}) := by
      refine ⟨fun q => ?_, ?_, fun q hq => ?_, ?_⟩
      · simp only [x]; split_ifs
        · exact ht0.le
        · exact mul_nonneg (by linarith) (y.2.1 q)
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
        have h1 : x b = t := by simp [x]
        have h2 : ∑ q ∈ Finset.univ.erase b, x q =
            (1 - t) * ∑ q ∈ Finset.univ.erase b, y.1 q := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q hq => by simp [x, (Finset.mem_erase.mp hq).1]
        have h3 : ∑ q ∈ Finset.univ.erase b, y.1 q = 1 := by
          have := Finset.add_sum_erase Finset.univ y.1 (Finset.mem_univ b)
          rw [hyb0, zero_add, y.2.2.1] at this; exact this
        rw [h1, h2, h3]; ring
      · simp only [x] at hq; split_ifs at hq with hq'
        · exact show q ≤ b from hq' ▸ le_rfl
        · exact show q ≤ b from le_of_lt (y.2.2.2.1 q ((mul_pos_iff_of_pos_left (by linarith)).mp hq))
      · intro q hq r hr hne
        change 0 < x q at hq; change 0 < x r at hr
        by_cases hqb : q = b
        · subst hqb; right; simp only [x, if_neg (Ne.symm hne)] at hr
          exact (y.2.2.2.1 r ((mul_pos_iff_of_pos_left (by linarith)).mp hr)).le
        · by_cases hrb : r = b
          · subst hrb; left; simp only [x, if_neg hqb] at hq
            exact (y.2.2.2.1 q ((mul_pos_iff_of_pos_left (by linarith)).mp hq)).le
          · simp only [x, if_neg hqb, if_neg hrb] at hq hr
            exact y.2.2.2.2 ((mul_pos_iff_of_pos_left (by linarith)).mp hq)
              ((mul_pos_iff_of_pos_left (by linarith)).mp hr) hne
    have hxb_lt : x b < 1 := by simpa [x] using ht1
    have hdx : (⟨dropCoord b x, bary_cone_drop S τ hxm hxb_lt⟩ : ordCpx {c : Cell S | c < b}) = y := by
      apply Subtype.ext; funext q
      by_cases hqb : q = b
      · subst hqb; simp [dropCoord, hyb0]
      · simp only [dropCoord, x, if_neg hqb, if_pos rfl]
        rw [mul_div_cancel_left₀ _ (by linarith)]
    refine ⟨x, hxm, by simpa [x, b] using ht0, ?_⟩
    dsimp only [baryRadial]; rw [dif_pos hxb_lt, hdx, Homeomorph.apply_symm_apply]
    have hxb : 1 - x b = ‖u‖ := by simp [x, t]
    rw [hxb]; change RelCWComplex.map K τ (‖u‖ • (‖u‖⁻¹ • u)) = _
    rw [smul_smul, mul_inv_cancel₀ hupos.ne', one_smul]

private theorem regular_barycentric_induction
    (hiod : ∀ {m : ℕ} {U : Set (Fin m → ℝ)}, IsOpen U →
      ∀ {f : (Fin m → ℝ) → (Fin m → ℝ)}, ContinuousOn f U → Set.InjOn f U → IsOpen (f '' U))
    (hnolow : ∀ {m r : ℕ}, r < m → ∀ {U : Set (Fin m → ℝ)}, IsOpen U → U.Nonempty →
      ∀ {f : (Fin m → ℝ) → (Fin r → ℝ)}, ContinuousOn f U → Set.InjOn f U → False)
    (hsph : ∀ k : ℕ, Metric.sphere (0 : Fin (k + 1) → ℝ) 1 ≃ₜ stdSphere k)
    (hcl_ord : ∀ {P : Type} [PartialOrder P] [Fintype P] (Q : Set P), IsClosed (ordCpx Q))
    (hcp_ord : ∀ {P : Type} [PartialOrder P] [Fintype P] (Q : Set P), IsCompact (ordCpx Q))
    {X : Type} [TopologicalSpace X] [T2Space X] [Nonempty X] (S : Set X) [CWComplex S]
    [Fintype (Cell S)] (hreg : IsRegularCW S) :
    ∀ K : ℕ, ∃ h : (Cell S → ℝ) → X,
      ContinuousOn h (ordCpx {a : Cell S | a.1 < K}) ∧
      Set.InjOn h (ordCpx {a : Cell S | a.1 < K}) ∧
      (∀ (a : Cell S), a.1 < K →
        h '' {x ∈ ordCpx {c : Cell S | c.1 < K} | 0 < x a ∧ ∀ c, 0 < x c → c ≤ a} =
          CWComplex.openCell (C := S) a.1 a.2) := by
  classical
  let hdown_img := bary_down_img S
  let hnormality := bary_normality hiod hnolow hsph hcp_ord S hreg
  intro K
  induction K with
  | zero =>
    have hempty : ordCpx {a : Cell S | a.1 < 0} = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      intro hx
      have hall : ∀ a, x a = 0 := fun a => le_antisymm
        (le_of_not_gt fun hp => Nat.not_lt_zero _ (hx.2.2.1 a hp)) (hx.1 a)
      have := hx.2.1; simp [hall] at this
    refine ⟨fun _ => Classical.arbitrary X, ?_, ?_, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
    · rw [hempty]; exact continuousOn_empty _
    · rw [hempty]; exact injOn_empty _
  | succ K ih =>
    obtain ⟨hK, hKc, hKinj, hKcell⟩ := ih
    have hKfr := hnormality K hK hKc hKinj hKcell
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · -- K = 0: ordCpx {a | a.1 < 1} is discrete set of vertices of 0-cells!
      let h1 : (Cell S → ℝ) → X := fun x =>
        if hex : ∃ τ : RelCWComplex.cell S 0, 0 < x ⟨0, τ⟩ then
          RelCWComplex.map (C := S) 0 (Classical.choose hex) 0
        else hK x
      have huniq0 : ∀ x ∈ ordCpx {a : Cell S | a.1 < 1},
          ∃! τ : RelCWComplex.cell S 0, x = vertex ⟨0, τ⟩ ∧ 0 < x ⟨0, τ⟩ := by
        intro x hx
        have hex : ∃ a : Cell S, 0 < x a := by
          by_contra he; push Not at he
          have hall : ∀ a, x a = 0 := fun a => le_antisymm (he a) (hx.1 a)
          have := hx.2.1; simp [hall] at this
        obtain ⟨⟨k, τ⟩, hpos⟩ := hex
        have hk0 : k = 0 := Nat.lt_one_iff.mp (hx.2.2.1 ⟨k, τ⟩ hpos)
        subst hk0
        have hall_eq : ∀ a : Cell S, 0 < x a → a = ⟨0, τ⟩ := fun a ha => by
          by_contra hne
          rcases hx.2.2.2 ha hpos hne with h | h
          · exact Nat.not_lt_zero _ (cell_lt_dim S (lt_of_le_of_ne h hne))
          · have : a.1 = 0 := Nat.lt_one_iff.mp (hx.2.2.1 a ha)
            have hlt := cell_lt_dim S (lt_of_le_of_ne h (Ne.symm hne)); omega
        have hxv : x = vertex ⟨0, τ⟩ := by
          have h1 : x ⟨0, τ⟩ = 1 := by
            rw [← hx.2.1]; symm
            refine Finset.sum_eq_single (⟨0, τ⟩ : Cell S) (fun a _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
            exact le_antisymm (le_of_not_gt fun hp => hne (hall_eq a hp)) (hx.1 a)
          funext a; simp only [vertex]; split_ifs with ha
          · exact ha ▸ h1
          · exact le_antisymm (le_of_not_gt fun hp => ha (hall_eq a hp)) (hx.1 a)
        refine ⟨τ, ⟨hxv, hpos⟩, fun τ' ⟨hxv', _⟩ => ?_⟩
        have := congrFun (hxv.symm.trans hxv') ⟨0, τ'⟩
        simp only [vertex, ↓reduceIte] at this
        split_ifs at this with he
        · exact eq_of_heq (Sigma.mk.inj he).2
        · norm_num at this
      have hh1_val : ∀ (τ : RelCWComplex.cell S 0) (x : Cell S → ℝ),
          x ∈ ordCpx {a : Cell S | a.1 < 1} → 0 < x ⟨0, τ⟩ →
          h1 x = RelCWComplex.map (C := S) 0 τ 0 := by
        intro τ x hx hpos
        have hex : ∃ τ' : RelCWComplex.cell S 0, 0 < x ⟨0, τ'⟩ := ⟨τ, hpos⟩
        simp only [h1, dif_pos hex]
        obtain ⟨τ₀, ⟨hxv, _⟩, _⟩ := huniq0 x hx
        have heq : ∀ τ1 : RelCWComplex.cell S 0, 0 < x ⟨0, τ1⟩ → τ1 = τ₀ := fun τ1 hσ => by
          rw [hxv] at hσ; simp only [vertex] at hσ; split_ifs at hσ with he
          · exact eq_of_heq (Sigma.mk.inj he).2
          · linarith
        rw [heq (Classical.choose hex) (Classical.choose_spec hex), heq τ hpos]
      have hord_eq : ordCpx {a : Cell S | a.1 < 1} =
          ⋃ (c : Cell S) (_ : c.1 = 0), ({vertex c} : Set (Cell S → ℝ)) := by
        ext x; simp only [mem_iUnion, mem_singleton_iff]
        constructor
        · intro hx; obtain ⟨τ, ⟨hxv, _⟩, _⟩ := huniq0 x hx; exact ⟨⟨0, τ⟩, rfl, hxv⟩
        · rintro ⟨⟨k, τ⟩, hk, rfl⟩; simp only at hk; subst hk
          refine ⟨fun q => by simp only [vertex]; split_ifs <;> norm_num, by simp [vertex],
            fun q hq => ?_, fun q hq r hr hne => ?_⟩
          · simp only [vertex] at hq; split_ifs at hq with h; · subst h; exact Nat.zero_lt_one
            · linarith
          · change 0 < vertex _ q at hq; change 0 < vertex _ r at hr
            simp only [vertex] at hq hr
            split_ifs at hq with h1 <;> split_ifs at hr with h2 <;> try linarith
            exact absurd (h1.trans h2.symm) hne
      refine ⟨h1, ?_, ?_, ?_⟩
      · rw [hord_eq]
        refine continuousOn_of_locally_continuousOn fun x hx => ?_
        -- Finite union of disjoint closed singletons: each {vertex c} is clopen!
        obtain ⟨c, hc0, rfl⟩ := mem_iUnion₂.mp hx
        let rest : Set (Cell S → ℝ) :=
          ⋃ (d : Cell S) (_ : d.1 = 0 ∧ d ≠ c), ({vertex d} : Set (Cell S → ℝ))
        have hrc : IsClosed rest := (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_singleton
        refine ⟨restᶜ, hrc.isOpen_compl, ?_, ?_⟩
        · simp only [rest, mem_compl_iff, mem_iUnion, mem_singleton_iff]; push Not
          intro d hd he
          have := congrFun he d; simp [vertex, hd.2] at this
        · have hint : (⋃ (d : Cell S) (_ : d.1 = 0), ({vertex d} : Set _)) ∩ restᶜ = {vertex c} := by
            ext z; simp only [mem_inter_iff, mem_iUnion, mem_singleton_iff, rest, mem_compl_iff]
            constructor
            · rintro ⟨⟨d, hd0, rfl⟩, hn⟩
              by_contra hne
              have hdc : d ≠ c := fun e => hne (e ▸ rfl)
              exact hn ⟨d, ⟨hd0, hdc⟩, rfl⟩
            · rintro rfl; refine ⟨⟨c, hc0, rfl⟩, ?_⟩
              rintro ⟨d, ⟨_, hdc⟩, he⟩
              have := congrFun he d; simp [vertex, hdc] at this
          rw [hint]; exact continuousOn_singleton _ _
      · intro x₁ hx₁ x₂ hx₂ he
        obtain ⟨τ₁, ⟨hv₁, hp₁⟩, _⟩ := huniq0 x₁ hx₁
        obtain ⟨τ₂, ⟨hv₂, hp₂⟩, _⟩ := huniq0 x₂ hx₂
        rw [hh1_val τ₁ x₁ hx₁ hp₁, hh1_val τ₂ x₂ hx₂ hp₂] at he
        have hτ : τ₁ = τ₂ := RelCWComplex.injective_map_zero S (by simpa [Matrix.empty_eq] using he)
        rw [hv₁, hv₂, hτ]
      · rintro ⟨k, τ⟩ hk
        have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
        rw [RelCWComplex.openCell_zero_eq_singleton]
        ext y; simp only [mem_image, mem_singleton_iff]
        constructor
        · rintro ⟨x, ⟨hx, hpos, _⟩, rfl⟩; simpa [Matrix.empty_eq] using hh1_val τ x hx hpos
        · rintro rfl
          have hvm : vertex (⟨0, τ⟩ : Cell S) ∈ ordCpx {c : Cell S | c.1 < 1} := by
            rw [hord_eq]; exact mem_iUnion₂.mpr ⟨⟨0, τ⟩, rfl, rfl⟩
          refine ⟨vertex ⟨0, τ⟩, ⟨hvm, by simp [vertex], fun c hc => ?_⟩,
            by simpa [Matrix.empty_eq] using hh1_val τ _ hvm (by simp [vertex])⟩
          simp only [vertex] at hc; split_ifs at hc with h; · exact h ▸ le_rfl
          · linarith
    · -- K ≥ 1: for each K-cell b = ⟨K, τ⟩, construct homeomorphism g_τ : ordCpx {c | c < b} ≃ₜ sphere 0 1!
      have hg_ex : ∀ τ : RelCWComplex.cell S K,
          let Ib : Set (Cell S) := {c : Cell S | c < ⟨K, τ⟩}
          ∃ g : ordCpx Ib ≃ₜ Metric.sphere (0 : Fin K → ℝ) 1,
            ∀ y : ordCpx Ib, RelCWComplex.map (C := S) K τ (g y).1 = hK y.1 := by
        intro τ Ib
        have hIb_sub : ordCpx Ib ⊆ ordCpx {c : Cell S | c.1 < K} :=
          fun x ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun c hc => cell_lt_dim S (h3 c hc), h4⟩
        have hIb_img : hK '' ordCpx Ib = CWComplex.cellFrontier (C := S) K τ := by
          rw [hdown_img K hK hKcell Ib (fun c hc => cell_lt_dim S hc)
            (fun c hc d hdc => lt_of_le_of_lt hdc hc), hKfr τ]; rfl
        have : CompactSpace (ordCpx Ib) := isCompact_iff_compactSpace.mp (hcp_ord Ib)
        let e1 : ordCpx Ib ≃ₜ CWComplex.cellFrontier (C := S) K τ :=
          Continuous.homeoOfEquivCompactToT2
            (f := Equiv.ofBijective
              (fun y : ordCpx Ib => ⟨hK y.1, hIb_img ▸ ⟨y.1, y.2, rfl⟩⟩)
              ⟨fun y₁ y₂ he => Subtype.ext (hKinj (hIb_sub y₁.2) (hIb_sub y₂.2)
                  (congrArg Subtype.val he)),
               fun ⟨z, hz⟩ => by obtain ⟨y, hy, rfl⟩ := hIb_img ▸ hz; exact ⟨⟨y, hy⟩, rfl⟩⟩)
            (((hKc.mono hIb_sub).comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _)
        let e2 := regularFrontierHomeo hreg K τ
        refine ⟨e1.trans e2.symm, fun y => ?_⟩
        have := congrArg Subtype.val (e2.apply_symm_apply (e1 y))
        exact this
      choose g hg_eq using hg_ex
      -- Total map h_{K+1}:
      have hmem_cone : ∀ (τ : RelCWComplex.cell S K) (x : Cell S → ℝ),
          x ∈ ordCpx {a : Cell S | a.1 < K + 1} → 0 < x ⟨K, τ⟩ →
          x ∈ ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩}) := by
        intro τ x hx hpos
        refine ⟨hx.1, hx.2.1, fun c hc => ?_, hx.2.2.2⟩
        by_cases hcb : c = ⟨K, τ⟩
        · exact show c ≤ ⟨K, τ⟩ from hcb ▸ le_rfl
        · rcases hx.2.2.2 hc hpos hcb with hle | hle
          · exact hle
          · have h1 : K < c.1 := cell_lt_dim S (lt_of_le_of_ne hle (Ne.symm hcb))
            have h2 : c.1 < K + 1 := hx.2.2.1 c hc; omega
      have huniqK : ∀ (x : Cell S → ℝ), x ∈ ordCpx {a : Cell S | a.1 < K + 1} →
          ∀ τ₁ τ₂ : RelCWComplex.cell S K, 0 < x ⟨K, τ₁⟩ → 0 < x ⟨K, τ₂⟩ → τ₁ = τ₂ := by
        intro x hx τ₁ τ₂ h1 h2
        by_contra hne
        have hne' : (⟨K, τ₁⟩ : Cell S) ≠ ⟨K, τ₂⟩ := fun e => hne (eq_of_heq (Sigma.mk.inj e).2)
        rcases hx.2.2.2 h1 h2 hne' with h | h
        · exact lt_irrefl K (cell_lt_dim S (lt_of_le_of_ne h hne'))
        · exact lt_irrefl K (cell_lt_dim S (lt_of_le_of_ne h hne'.symm))
      let hnext : (Cell S → ℝ) → X := fun x =>
        if h : x ∈ ordCpx {a : Cell S | a.1 < K + 1} ∧ ∃ τ : RelCWComplex.cell S K, 0 < x ⟨K, τ⟩
        then baryRadial S (Classical.choose h.2) (g (Classical.choose h.2)) x (hmem_cone _ x h.1 (Classical.choose_spec h.2))
        else hK x
      have hhnext_cone : ∀ (τ : RelCWComplex.cell S K) (x : Cell S → ℝ)
          (hx : x ∈ ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩})),
          hnext x = baryRadial S τ (g τ) x hx := by
        intro τ x hx
        have hxK1 : x ∈ ordCpx {a : Cell S | a.1 < K + 1} :=
          ⟨hx.1, hx.2.1, fun c hc => by
            rcases eq_or_lt_of_le (show c ≤ ⟨K, τ⟩ from hx.2.2.1 c hc) with rfl | hlt
            · exact Nat.lt_succ_self K
            · exact Nat.lt_succ_of_lt (cell_lt_dim S hlt), hx.2.2.2⟩
        by_cases hpos : 0 < x ⟨K, τ⟩
        · have hcond : x ∈ ordCpx {a : Cell S | a.1 < K + 1} ∧
              ∃ τ' : RelCWComplex.cell S K, 0 < x ⟨K, τ'⟩ := ⟨hxK1, τ, hpos⟩
          simp only [hnext, dif_pos hcond]
          have hτeq : Classical.choose hcond.2 = τ :=
            huniqK x hxK1 _ τ (Classical.choose_spec hcond.2) hpos
          subst hτeq; rfl
        · have hx0 : x ⟨K, τ⟩ = 0 := le_antisymm (le_of_not_gt hpos) (hx.1 _)
          have hno : ¬(∃ τ' : RelCWComplex.cell S K, 0 < x ⟨K, τ'⟩) := by
            rintro ⟨τ', hτ'⟩
            rcases eq_or_lt_of_le (show (⟨K, τ'⟩ : Cell S) ≤ ⟨K, τ⟩ from hx.2.2.1 ⟨K, τ'⟩ hτ') with he | hlt
            · have : τ' = τ := eq_of_heq (Sigma.mk.inj he).2; subst this; linarith
            · exact lt_irrefl K (cell_lt_dim S hlt)
          have hlt1 : x ⟨K, τ⟩ < 1 := by linarith
          dsimp only [hnext, baryRadial]
          rw [dif_neg (fun h : _ ∧ _ => hno h.2), dif_pos hlt1, hx0, sub_zero, one_smul]
          have hdx : dropCoord (⟨K, τ⟩ : Cell S) x = x := funext fun q => by
            simp only [dropCoord, hx0, sub_zero, div_one]
            split_ifs with hq
            · exact (hq ▸ hx0).symm
            · rfl
          have hyIb : x ∈ ordCpx {c : Cell S | c < ⟨K, τ⟩} :=
            hdx ▸ bary_cone_drop S τ hx hlt1
          have hge : (⟨dropCoord ⟨K, τ⟩ x, bary_cone_drop S τ hx hlt1⟩ :
              ordCpx {c : Cell S | c < ⟨K, τ⟩}) = ⟨x, hyIb⟩ := Subtype.ext hdx
          rw [hge, hg_eq τ ⟨x, hyIb⟩]
      have hhnext_old : ∀ x ∈ ordCpx {a : Cell S | a.1 < K}, hnext x = hK x := by
        intro x hx
        have hno : ¬∃ τ : RelCWComplex.cell S K, 0 < x ⟨K, τ⟩ := by
          rintro ⟨τ, hτ⟩; exact lt_irrefl K (hx.2.2.1 ⟨K, τ⟩ hτ)
        exact dif_neg fun h => hno h.2
      have hcont_cone : ∀ τ : RelCWComplex.cell S K,
          ContinuousOn hnext (ordCpx ({c : Cell S | c ≤ ⟨K, τ⟩})) :=
        fun τ => bary_cone_cont S τ (g τ) hnext (hhnext_cone τ)
      -- Cover ordCpx {a | a.1 < K + 1} by finitely many closed sets: ordCpx {a | a.1 < K} and all C_τ!
      have hcover : ordCpx {a : Cell S | a.1 < K + 1} =
          ordCpx {a : Cell S | a.1 < K} ∪
            ⋃ (c : Cell S) (_ : c.1 = K), ordCpx ({d : Cell S | d ≤ c}) := by
        ext x; simp only [mem_union, mem_iUnion]
        constructor
        · intro hx
          by_cases hex : ∃ τ : RelCWComplex.cell S K, 0 < x ⟨K, τ⟩
          · obtain ⟨τ, hτ⟩ := hex
            exact Or.inr ⟨⟨K, τ⟩, rfl, hmem_cone τ x hx hτ⟩
          · push Not at hex
            refine Or.inl ⟨hx.1, hx.2.1, fun c hc => ?_, hx.2.2.2⟩
            have hlt : c.1 < K + 1 := hx.2.2.1 c hc
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | he
            · exact h
            · obtain ⟨k, τ⟩ := c; simp only at he; subst he
              exact absurd hc (not_lt.mpr (hex τ))
        · rintro (hx | ⟨c, hcK, hx⟩)
          · exact ⟨hx.1, hx.2.1, fun d hd => Nat.lt_succ_of_lt (hx.2.2.1 d hd), hx.2.2.2⟩
          · refine ⟨hx.1, hx.2.1, fun d hd => ?_, hx.2.2.2⟩
            rcases eq_or_lt_of_le (show d ≤ c from hx.2.2.1 d hd) with rfl | hlt
            · change d.1 < K + 1; rw [hcK]; exact Nat.lt_succ_self K
            · change d.1 < K + 1; exact lt_trans (cell_lt_dim S hlt) (by rw [hcK]; exact Nat.lt_succ_self K)
      have hcont_next : ContinuousOn hnext (ordCpx {a : Cell S | a.1 < K + 1}) := by
        rw [hcover]
        refine (hKc.congr fun x hx => hhnext_old x hx).union_of_isClosed ?_
          (hcl_ord _) ((Set.toFinite _).isClosed_biUnion fun _ _ => hcl_ord _)
        -- Finite union of closed sets with ContinuousOn on each!
        let sK : Finset (Cell S) := Finset.univ.filter fun c => c.1 = K
        have heq_u : (⋃ (c : Cell S) (_ : c.1 = K), ordCpx ({d : Cell S | d ≤ c})) =
            ⋃ c ∈ sK, ordCpx ({d : Cell S | d ≤ c}) := by
          ext x; simp only [mem_iUnion, sK, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [heq_u]
        refine continuousOn_biUnion_finset sK
          (fun c => ordCpx ({d : Cell S | d ≤ c})) hnext
          (fun _ _ => hcl_ord _) fun c hc => ?_
        have hcK : c.1 = K := (Finset.mem_filter.mp hc).2
        cases c with | mk k τ => cases hcK; exact hcont_cone τ
      -- Verify InjOn and cell image for hnext!
      have hK_sk : ∀ x ∈ ordCpx {a : Cell S | a.1 < K},
          hK x ∈ (CWComplex.skeletonLT S (K : ℕ∞) : Set X) := by
        intro x hx
        have : hK x ∈ hK '' ordCpx {a : Cell S | a.1 < K} := ⟨x, hx, rfl⟩
        rw [bary_down_img S K hK hKcell {a : Cell S | a.1 < K} (fun _ h => h) fun a (ha : a.1 < K) c hca => by
          rcases eq_or_lt_of_le hca with rfl | hlt
          · exact ha
          · exact lt_trans (cell_lt_dim S hlt) ha] at this
        obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp this
        rw [← CWComplex.iUnion_openCell_eq_skeletonLT]; exact mem_iUnion₂.mpr ⟨a.1, by exact_mod_cast ha, mem_iUnion.mpr ⟨a.2, hya⟩⟩
      have hclassify : ∀ x ∈ ordCpx {a : Cell S | a.1 < K + 1},
          x ∈ ordCpx {a : Cell S | a.1 < K} ∨ ∃ τ : RelCWComplex.cell S K, 0 < x ⟨K, τ⟩ := by
        intro x hx
        by_cases hex : ∃ τ : RelCWComplex.cell S K, 0 < x ⟨K, τ⟩
        · exact Or.inr hex
        · push Not at hex
          refine Or.inl ⟨hx.1, hx.2.1, fun c hc => ?_, hx.2.2.2⟩
          have hlt : c.1 < K + 1 := hx.2.2.1 c hc
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | he
          · exact h
          · obtain ⟨k, τ⟩ := c; simp only at he; subst he; linarith [hex τ]
      refine ⟨hnext, hcont_next, ?_, ?_⟩
      · intro x₁ hx₁ x₂ hx₂ he
        rcases hclassify x₁ hx₁ with ho₁ | ⟨τ₁, hτ₁⟩ <;>
          rcases hclassify x₂ hx₂ with ho₂ | ⟨τ₂, hτ₂⟩
        · rw [hhnext_old x₁ ho₁, hhnext_old x₂ ho₂] at he
          exact hKinj ho₁ ho₂ he
        · have hc₂ := hmem_cone τ₂ x₂ hx₂ hτ₂
          rw [hhnext_old x₁ ho₁, hhnext_cone τ₂ x₂ hc₂] at he
          exact absurd (he ▸ baryRadial_mem_open S τ₂ (g τ₂) hc₂ hτ₂)
            (Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell le_rfl) (hK_sk x₁ ho₁))
        · have hc₁ := hmem_cone τ₁ x₁ hx₁ hτ₁
          rw [hhnext_cone τ₁ x₁ hc₁, hhnext_old x₂ ho₂] at he
          exact absurd (he.symm ▸ baryRadial_mem_open S τ₁ (g τ₁) hc₁ hτ₁)
            (Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell le_rfl) (hK_sk x₂ ho₂))
        · have hc₁ := hmem_cone τ₁ x₁ hx₁ hτ₁
          have hc₂ := hmem_cone τ₂ x₂ hx₂ hτ₂
          rw [hhnext_cone τ₁ x₁ hc₁, hhnext_cone τ₂ x₂ hc₂] at he
          have hτeq : τ₁ = τ₂ := by
            by_contra hne
            have hne' : (⟨K, τ₁⟩ : Cell S) ≠ ⟨K, τ₂⟩ := fun e => hne (eq_of_heq (Sigma.mk.inj e).2)
            exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hne')
              (baryRadial_mem_open S τ₁ (g τ₁) hc₁ hτ₁) (he ▸ baryRadial_mem_open S τ₂ (g τ₂) hc₂ hτ₂)
          subst hτeq
          exact baryRadial_inj S hreg τ₁ (g τ₁) hc₁ hc₂ he
      · intro a ha
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with hlt | heq
        · rw [← hKcell a hlt]
          have hset : {x ∈ ordCpx {c : Cell S | c.1 < K + 1} | 0 < x a ∧ ∀ c, 0 < x c → c ≤ a} =
              {x ∈ ordCpx {c : Cell S | c.1 < K} | 0 < x a ∧ ∀ c, 0 < x c → c ≤ a} := by
            ext x; refine ⟨fun ⟨hx, hp, hle⟩ => ⟨⟨hx.1, hx.2.1, fun c hc => ?_, hx.2.2.2⟩, hp, hle⟩,
              fun ⟨hx, hp, hle⟩ => ⟨⟨hx.1, hx.2.1, fun c hc => Nat.lt_succ_of_lt (hx.2.2.1 c hc),
                hx.2.2.2⟩, hp, hle⟩⟩
            rcases eq_or_lt_of_le (hle c hc) with rfl | hlt'
            · exact hlt
            · exact lt_trans (cell_lt_dim S hlt') hlt
          rw [hset]
          exact image_congr fun x hx => hhnext_old x hx.1
        · obtain ⟨k, τ⟩ := a; simp only at heq; subst heq
          ext z; simp only [mem_image]
          constructor
          · rintro ⟨x, ⟨hx, hpos, _⟩, rfl⟩
            have hc := hmem_cone τ x hx hpos
            rw [hhnext_cone τ x hc]; exact baryRadial_mem_open S τ (g τ) hc hpos
          · intro hz
            obtain ⟨x, hxm, hpos, hHz⟩ := baryRadial_surj S τ (g τ) hz
            refine ⟨x, ⟨⟨hxm.1, hxm.2.1, fun c hc => ?_, hxm.2.2.2⟩, hpos, fun c hc => hxm.2.2.1 c hc⟩, ?_⟩
            · rcases eq_or_lt_of_le (show c ≤ ⟨k, τ⟩ from hxm.2.2.1 c hc) with rfl | hlt
              · exact Nat.lt_succ_self k
              · exact Nat.lt_succ_of_lt (cell_lt_dim S hlt)
            · rw [hhnext_cone τ x hxm]; exact hHz

/-! ### Part 4. Main Theorem: Contractibility of a regular CW sphere minus an open star -/

private theorem regular_cw_sphere_minus_openStar_contractible
    (X : Type) [TopologicalSpace X] [T2Space X] (S : Set X) [CWComplex S]
    (hreg : IsRegularCW S) (n : ℕ) (hsph : Nonempty (S ≃ₜ stdSphere n))
    (d : ℕ) (_ : d ≤ n) (sCell : RelCWComplex.cell S d) :
    ContractibleSpace ↑(S \ openStar S d sCell) := by
  classical
  obtain ⟨eS⟩ := hsph
  have : Nonempty X := ⟨RelCWComplex.map (C := S) d sCell 0⟩
  have hScomp : IsCompact S := isCompact_iff_compactSpace.mpr
    (eS.symm.compactSpace)
  have : _root_.Finite (Cell S) := finite_cell_of_isCompact S hScomp
  let _ : Fintype (Cell S) := Fintype.ofFinite (Cell S)
  let K : ℕ := (Finset.univ.sup fun a : Cell S => a.1) + 1
  have hltK : ∀ a : Cell S, a.1 < K := fun a =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun c : Cell S => c.1) (Finset.mem_univ a))
  obtain ⟨h, hcont, hinj, hcell⟩ := regular_barycentric_induction
    (@invariance_of_domain)
    (@no_inj_open_into_lower)
    linfSphereHomeomorph
    (@isClosed_ordCpx)
    (@isCompact_ordCpx)
    S hreg K
  have huniv_eq : {a : Cell S | a.1 < K} = Set.univ := eq_univ_of_forall hltK
  rw [huniv_eq] at hcont hinj hcell
  -- Downward-closed subposet image formula: h '' ordCpx I = ⋃ a ∈ I, openCell a.1 a.2
  have hdown : ∀ (I : Set (Cell S)), (∀ a ∈ I, ∀ c : Cell S, c ≤ a → c ∈ I) →
      h '' ordCpx I = ⋃ a ∈ I, CWComplex.openCell (C := S) a.1 a.2 := by
    intro I hIdown
    ext y; simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨x, hx, rfl⟩
      let supp : Finset (Cell S) := Finset.univ.filter fun c => 0 < x c
      have hsne : supp.Nonempty := by
        by_contra he
        have hall0 : ∀ c, x c = 0 := fun c => le_antisymm
          (le_of_not_gt fun hp => he ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hp⟩⟩) (hx.1 c)
        have := hx.2.1; simp [hall0] at this
      obtain ⟨a, has, hamax⟩ := supp.exists_maximal hsne
      have hxa : 0 < x a := (Finset.mem_filter.mp has).2
      have haI : a ∈ I := hx.2.2.1 a hxa
      have hle_a : ∀ c, 0 < x c → c ≤ a := fun c hxc => by
        by_cases hca : c = a
        · exact hca ▸ le_rfl
        · rcases hx.2.2.2 hxc hxa hca with hle | hle
          · exact hle
          · exact hamax (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hxc⟩) hle
      refine ⟨a, haI, ?_⟩
      rw [← hcell a (hltK a)]
      exact ⟨x, ⟨ordCpx_mono (subset_univ I) hx, hxa, hle_a⟩, rfl⟩
    · rintro ⟨a, haI, hya⟩
      rw [← hcell a (hltK a)] at hya
      obtain ⟨x, ⟨hx, _, hle_a⟩, rfl⟩ := hya
      exact ⟨x, ⟨hx.1, hx.2.1, fun c hc => hIdown a haI c (hle_a c hc), hx.2.2.2⟩, rfl⟩
  -- Helper packaging h|_I as a homeomorphism ordCpx I ≃ₜ h '' ordCpx I = T
  have hhomeo_down : ∀ (I : Set (Cell S)) (T : Set X),
      (∀ a ∈ I, ∀ c : Cell S, c ≤ a → c ∈ I) →
      (⋃ a ∈ I, CWComplex.openCell (C := S) a.1 a.2) = T →
      Nonempty (ordCpx I ≃ₜ T) := by
    intro I T hId hT
    have himg : h '' ordCpx I = T := (hdown I hId).trans hT
    have : CompactSpace (ordCpx I) := isCompact_iff_compactSpace.mp (isCompact_ordCpx I)
    exact ⟨Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun x : ordCpx I => ⟨h x.1, himg ▸ ⟨x.1, x.2, rfl⟩⟩)
        ⟨fun x₁ x₂ he => Subtype.ext (hinj (ordCpx_mono (subset_univ I) x₁.2)
            (ordCpx_mono (subset_univ I) x₂.2) (congrArg Subtype.val he)),
         fun ⟨y, hy⟩ => by obtain ⟨x, hx, rfl⟩ := himg ▸ hy; exact ⟨⟨x, hx⟩, rfl⟩⟩)
      (((hcont.mono (ordCpx_mono (subset_univ I))).comp_continuous
        continuous_subtype_val fun x => x.2).subtype_mk _)⟩
  -- 1. Full barycentric subdivision: ordCpx univ ≃ₜ S ≃ₜ stdSphere n
  have hS_union : (⋃ a ∈ (Set.univ : Set (Cell S)), CWComplex.openCell (C := S) a.1 a.2) = S := by
    conv_rhs => rw [← CWComplex.iUnion_openCell_eq_complex (C := S)]
    ext y; simp only [mem_univ, iUnion_true, mem_iUnion]
    exact ⟨fun ⟨⟨k, τ⟩, hy⟩ => ⟨k, τ, hy⟩, fun ⟨k, τ, hy⟩ => ⟨⟨k, τ⟩, hy⟩⟩
  obtain ⟨e_univ⟩ := hhomeo_down Set.univ S (fun _ _ _ _ => mem_univ _) hS_union
  have hP_sph : Nonempty (ordCpx (Set.univ : Set (Cell S)) ≃ₜ stdSphere n) :=
    ⟨e_univ.trans eS⟩
  -- 2. Every proper principal ideal {a | a < t} with s₀ < t has ordCpx {a | a < t} ≃ₜ stdSphere k
  let s₀ : Cell S := ⟨d, sCell⟩
  have hlink_sph : ∀ t : Cell S, s₀ < t →
      ∃ k : ℕ, Nonempty (ordCpx {a : Cell S | a < t} ≃ₜ stdSphere k) := by
    intro ⟨m, τ⟩ hlt
    have hmpos : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le d) (cell_lt_dim S hlt))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmpos
    -- Closed cell equals ⋃_{a ≤ ⟨k+1, τ⟩} openCell a, so cellFrontier equals ⋃_{a < ⟨k+1, τ⟩} openCell a!
    have hcl_eq : (⋃ a ∈ ({a : Cell S | a ≤ ⟨k + 1, τ⟩} : Set (Cell S)),
        CWComplex.openCell (C := S) a.1 a.2) = CWComplex.closedCell (C := S) (k + 1) τ := by
      refine Subset.antisymm
        (iUnion₂_subset fun a (ha : a ≤ ⟨k + 1, τ⟩) =>
          (CWComplex.openCell_subset_closedCell a.1 a.2).trans ha) ?_
      have hcl_img : IsClosed (⋃ a ∈ ({a : Cell S | a ≤ ⟨k + 1, τ⟩} : Set (Cell S)),
          CWComplex.openCell (C := S) a.1 a.2) := by
        rw [← hdown {a | a ≤ ⟨k + 1, τ⟩} fun a ha c hca => le_trans hca ha]
        exact ((isCompact_ordCpx _).image_of_continuousOn
          (hcont.mono (ordCpx_mono (subset_univ _)))).isClosed
      rw [← CWComplex.closure_openCell_eq_closedCell]
      exact closure_minimal
        (fun y hy => mem_iUnion₂.mpr ⟨⟨k + 1, τ⟩, show (⟨k + 1, τ⟩ : Cell S) ≤ ⟨k + 1, τ⟩ from le_rfl, hy⟩) hcl_img
    have hfr_eq : (⋃ a ∈ ({a : Cell S | a < ⟨k + 1, τ⟩} : Set (Cell S)),
        CWComplex.openCell (C := S) a.1 a.2) = CWComplex.cellFrontier (C := S) (k + 1) τ := by
      ext y; simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨a, ha, hya⟩
        exact ((cell_lt_iff_subset_frontier S).mp ha)
          (CWComplex.openCell_subset_closedCell a.1 a.2 hya)
      · intro hyfr
        have hycl : y ∈ CWComplex.closedCell (C := S) (k + 1) τ :=
          CWComplex.cellFrontier_subset_closedCell (k + 1) τ hyfr
        rw [← hcl_eq] at hycl
        obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp hycl
        refine ⟨a, lt_of_le_of_ne ha fun he => ?_, hya⟩
        subst he
        exact Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell le_rfl)
          (CWComplex.cellFrontier_subset_skeletonLT (k + 1) τ hyfr) hya
    obtain ⟨e_fr⟩ := hhomeo_down {a | a < ⟨k + 1, τ⟩}
      (CWComplex.cellFrontier (C := S) (k + 1) τ)
      (fun a ha c hca => lt_of_le_of_lt hca ha) hfr_eq
    exact ⟨k, ⟨(e_fr.trans (regularFrontierHomeo hreg (k + 1) τ).symm).trans
      (linfSphereHomeomorph k)⟩⟩
  -- 3. Apply the order-complex retraction theorem and transport back to S \ openStar S d sCell!
  have hcontr : ContractibleSpace (ordCpx {a : Cell S | ¬(s₀ ≤ a)}) :=
    ordCpx_compl_upper_contractible s₀ hP_sph hlink_sph
  have hS'_eq : (⋃ a ∈ ({a : Cell S | ¬(s₀ ≤ a)} : Set (Cell S)),
      CWComplex.openCell (C := S) a.1 a.2) = S \ openStar S d sCell := by
    ext y; simp only [mem_ofPred_eq, mem_iUnion, mem_sdiff, openStar, mem_union]
    constructor
    · rintro ⟨a, hna, hya⟩
      refine ⟨CWComplex.openCell_subset_complex a.1 a.2 hya, ?_⟩
      rintro (hyσ | hyco)
      · have hne : a ≠ s₀ := fun e => hna (e ▸ le_rfl)
        exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hne) hya hyσ
      · obtain ⟨k, τ, hsub, hyτ⟩ := hyco
        have hlt : s₀ < ⟨k, τ⟩ := (cell_lt_iff_subset_frontier S).mpr hsub
        have heq : a = ⟨k, τ⟩ := by_contra fun hne =>
          Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hne) hya hyτ
        exact hna (heq ▸ hlt.le)
    · rintro ⟨hyS, hnost⟩
      rw [← hS_union] at hyS
      obtain ⟨a, _, hya⟩ := mem_iUnion₂.mp hyS
      refine ⟨a, fun hle => hnost ?_, hya⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl hya
      · exact Or.inr ⟨a.1, a.2, (cell_lt_iff_subset_frontier S).mp hlt, hya⟩
  obtain ⟨e_S'⟩ := hhomeo_down {a | ¬(s₀ ≤ a)} (S \ openStar S d sCell)
    (fun a ha c hca hsc => ha (le_trans hsc hca)) hS'_eq
  exact e_S'.symm.contractibleSpace_iff.mpr hcontr

end Mo207976

theorem OMA.solution : type_of% @OMA.S_mo_207976.main :=
  Mo207976.regular_cw_sphere_minus_openStar_contractible
