import OMAStatements.S_arxiv_2104_07119
import Mathlib

/-!
# A finite harmonic approximation test for the zeta MDS plots

With the Lorentzian metric on slowly changing samples, the leading part of the
double-centred negative squared distance is a logarithmic kernel. The reflected
logarithmic kernel has cosine modes with reciprocal-index weights. Test these
predictions on the *unreflected* data. A residual bound for each trial vector
forces one eigenvalue into its interval. Disjointness and order fix all the
indices. Another residual bound controls the energy off the corresponding
axis, hence the discrepancy between the plotted ordinate and the sinusoid.
No spectral perturbation or eigengap estimate for the true matrix is assumed.
-/

namespace OMA.S_arxiv_2104_07119
open Finset

variable {n m : ℕ} {x : Fin n → Fin m → ℝ}
  {e : Fin n → ℝ} {u : Fin n → Fin n → ℝ}

lemma decompose (h : spectral x e u) (v : Fin n → ℝ) (a : ℝ) :
    energy (fun j => gram x v j - a * v j) =
      ∑ k, (e k - a)^2 * (dotR (u k) v)^2 := by
  rw [h.2.2.1]
  apply sum_congr rfl
  intro k _
  have aux : dotR (u k) (fun j => gram x v j - a * v j) =
      (e k - a) * dotR (u k) v := by
    rw [sub_mul, ← h.2.2.2 k v]
    simp only [dotR, mul_sub, sum_sub_distrib, mul_sum]
    simp only [mul_left_comm a]
  rw [aux, mul_pow]

lemma identify (h : spectral x e u)
    (w : Fin n → ℝ) (q : Fin n → Fin n → ℝ) (r : ℝ)
    (hr : 0 < r)
    (sep : ∀ i j, i < j → w j + r < w i - r)
    (err : ∀ i, energy (fun j => gram x (q i) j - w i * q i j) < r^2 * energy (q i)) :
    ∀ i, |e i - w i| < r := by
  have hit (i : Fin n) : ∃ k, |e k - w i| < r := by
    by_contra! hn
    have hh := err i
    rw [decompose h, h.2.2.1, mul_sum] at hh
    refine hh.not_ge (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    simpa only [sq_abs] using pow_le_pow_left₀ hr.le (hn k) 2
  choose f hf using hit
  have hf' : StrictMono f := by
    intro i j hij
    by_contra! hn
    linarith [(abs_lt.mp (hf i)).1, (abs_lt.mp (hf j)).2, sep i j hij, h.1 hn]
  have heq (i : Fin n) : f i = i := by
    apply le_antisymm _ (hf'.id_le i)
    have hdual : StrictMono (fun i : (Fin n)ᵒᵈ => (show (Fin n)ᵒᵈ from f i)) := fun _ _ lt => hf' lt
    exact hdual.id_le i
  simpa only [heq] using hf

end OMA.S_arxiv_2104_07119

namespace OMA.S_arxiv_2104_07119
open Finset
variable {n m : ℕ} {x : Fin n → Fin m → ℝ}
  {e : Fin n → ℝ} {u : Fin n → Fin n → ℝ}

lemma offAxis (h : spectral x e u) (i : Fin n) (v : Fin n → ℝ) (a r : ℝ)
    (hr : 0 < r) (hv : |energy v - 1| ≤ 1/1000000)
    (herr : energy (fun j => gram x v j - a * v j) < r^2 * energy v)
    (sep : ∀ k, k ≠ i → 1000*r ≤ |e k - a|) :
    0.999996 ≤ |dotR (u i) v| := by
  rw [decompose h] at herr
  let t := fun k => (dotR (u k) v)^2
  have h1 : (1000*r)^2 * (energy v - t i) < r^2 * energy v := by
    refine lt_of_le_of_lt ?_ herr
    rw [h.2.2.1, ← sum_erase_add _ t (mem_univ i), add_sub_cancel_right, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i univ) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_left₀ (by positivity) (sep k (mem_erase.mp hk).1) 2)
      (sq_nonneg _)
  have h2 : 1000000 * (energy v - t i) < energy v := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ r^2 by positivity)
    linarith
  have hw : 0.999997 ≤ (dotR (u i) v)^2 := by
    unfold t at h2
    linarith [(abs_le.mp hv).1]
  by_contra! hlt
  have hp := pow_lt_pow_left₀ hlt (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs] at hp
  linarith

lemma fitting (v u c : Fin n → ℝ) (hu : energy u = 1)
    (hv : |energy v - 1| ≤ 1/1000000) (h : 0.999996 ≤ |dotR u v|) :
    ∃ s : ℝ, s^2 = 1 ∧ energy (fun j => u j - s * c j) ≤
       1.01 * energy (fun j => v j - c j) + 0.001 := by
  obtain ⟨s, hs, hp⟩ : ∃ s : ℝ, s^2 = 1 ∧ 0.999996 ≤ s * dotR u v := by
    rcases le_abs.mp h with h | h
    · exact ⟨1, by norm_num, by simpa⟩
    · exact ⟨-1, by norm_num, by simpa⟩
  refine ⟨s, hs, ?_⟩
  have eq : energy (fun j => u j - s * v j) =
      energy u + energy v - (2*s) * dotR u v := by
    unfold energy dotR
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [sub_sq, mul_pow, hs]
    ring
  have bound : energy (fun j => u j - s * v j) ≤ 0.000009 := by
    linarith [(abs_le.mp hv).2]
  calc
    _ ≤ 1.01 * energy (fun j => v j - c j) + 101 * energy (fun j => u j - s * v j) := by
      unfold energy
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      have H := sq_nonneg (10 * (u j - s * v j) - s * (v j - c j) / 10)
      have aux : (s * (v j - c j))^2 = (v j - c j)^2 := by rw [mul_pow, hs, one_mul]
      linarith
    _ ≤ _ := by linarith

end OMA.S_arxiv_2104_07119

open OMA.S_arxiv_2104_07119

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07119.main := by
  intro n m x w q r hr ho hn hq e u h
  have close := identify h w q r hr ho hq
  refine ⟨close, ?_⟩
  intro i hi hg
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from Nat.zero_lt_of_lt i.isLt)
  have he := abs_lt.mp (close i)
  have he' : 0 < e i := by linarith
  constructor
  · unfold amplitude
    rw [mul_pow, Real.sq_sqrt he'.le, Real.sq_sqrt (by positivity), ← mul_div_assoc]
    constructor <;> apply (div_lt_div_iff_of_pos_right hn').mpr <;> linarith
  · have gap (k : Fin n) (hne : k ≠ i) : 1000 * r ≤ |e k - w i| := by
      have ht := abs_sub_le (w k) (e k) (w i)
      rw [abs_sub_comm (w k) (e k)] at ht
      linarith [close k, hg k hne]
    have hproj := offAxis h i (q i) (w i) r hr (hn i) (hq i) gap
    obtain ⟨s, hs, hs'⟩ := fitting (q i) (u i) (wave i) (h.2.1 i) (hn i) hproj
    refine ⟨s, hs, le_trans ?_ (mul_le_mul_of_nonneg_left hs' he'.le)⟩
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    unfold wave amplitude
    apply le_of_eq
    conv => rhs; lhs; rw [← Real.sq_sqrt he'.le]
    rw [← mul_pow]
    ring
