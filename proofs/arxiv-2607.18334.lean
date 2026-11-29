import OMAStatements.S_arxiv_2607_18334
import Mathlib

/-!
# Signed circulants at the Ramanujan bound: proof

Proof of `statements/arxiv-2607.18334.lean`. Writing `s i = (-1)^i` and indices mod `n`,
`(A v) i = v (i+1) + v (i-1) + s i * (v (i+2) + v (i-2))` (uses `n` even), and since
`s (i ± 1) = - s i`, the cross terms cancel in `A²`:
`(A² v) i = 4 v i + v (i+2) + v (i-2) + v (i+4) + v (i-4)`.
At an index where `|v i|` is maximal this gives `μ² ≤ 8` for every eigenvalue `μ`, and
`A² 𝟙 = 8 𝟙` makes `(2√2 - A)(-2√2 - A) = A² - 8` singular, so `2√2` or `-2√2` is an
eigenvalue.
-/

namespace OMA.P_arxiv_2607_18334

open Matrix OMA.S_arxiv_2607_18334

lemma mod_two_n {a n : ℕ} (h : a < 2 * n) : a % n = if a < n then a else a - n := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma negpow_eq {a b : ℕ} (h : a % 2 = b % 2) : ((-1 : ℝ)) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- Periodic extension of a vector on `Fin n` to `ℕ`. -/
def ext {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (k : ℕ) : ℝ := v ⟨k % n, Nat.mod_lt _ hn⟩

lemma ext_congr {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) {a b : ℕ} (h : a % n = b % n) :
    ext hn v a = ext hn v b := by
  unfold ext; congr 1; exact Fin.ext h

lemma ext_per {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) {a b : ℕ} (h : a = b ∨ a = b + n) :
    ext hn v a = ext hn v b := by
  rcases h with h | h
  · rw [h]
  · exact ext_congr hn v (by rw [h, Nat.add_mod_right])

lemma ext_fin {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (i : Fin n) : ext hn v i = v i := by
  unfold ext; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- The action of the signed adjacency matrix on periodic functions. -/
noncomputable def T (n : ℕ) (W : ℕ → ℝ) (k : ℕ) : ℝ :=
  W (k + 1) + W (k + n - 1) + (-1) ^ k * (W (k + 2) + W (k + n - 2))

lemma sum_single {n : ℕ} (c : Fin n → ℝ) (P : Fin n → Prop) [DecidablePred P] (j0 : Fin n)
    (h : ∀ j, P j ↔ j = j0) : (∑ j, if P j then c j else 0) = c j0 := by
  rw [Finset.sum_eq_single j0]
  · simp [(h j0).2 rfl]
  · intro b _ hb; simp [h b, hb]
  · simp

lemma mulVec_eq {n : ℕ} (he : Even n) (hn : 10 ≤ n) (v : Fin n → ℝ) (i : Fin n) :
    (signedAdj n *ᵥ v) i = T n (ext (by omega) v) i := by
  have hn0 : 0 < n := by omega
  have hi := i.isLt
  simp only [Matrix.mulVec, dotProduct, signedAdj, add_mul, Finset.sum_add_distrib, ite_mul,
    one_mul, zero_mul]
  rw [sum_single (fun j => v j) _ ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ hn0⟩
      (fun j => by rw [Fin.ext_iff]),
    sum_single (fun j => v j) _ ⟨((i : ℕ) + n - 1) % n, Nat.mod_lt _ hn0⟩ (fun j => by
      have hj := j.isLt
      rw [Fin.ext_iff]; simp only
      rw [mod_two_n (a := (j : ℕ) + 1) (by omega), mod_two_n (a := (i : ℕ) + n - 1) (by omega)]
      split_ifs <;> omega),
    sum_single (fun j => (-1) ^ (i : ℕ) * v j) _ ⟨((i : ℕ) + 2) % n, Nat.mod_lt _ hn0⟩
      (fun j => by rw [Fin.ext_iff]),
    sum_single (fun j => (-1) ^ (j : ℕ) * v j) _ ⟨((i : ℕ) + n - 2) % n, Nat.mod_lt _ hn0⟩
      (fun j => by
      have hj := j.isLt
      rw [Fin.ext_iff]; simp only
      rw [mod_two_n (a := (j : ℕ) + 2) (by omega), mod_two_n (a := (i : ℕ) + n - 2) (by omega)]
      split_ifs <;> omega)]
  obtain ⟨m, hm⟩ := he
  have hs : ((-1 : ℝ)) ^ (((i : ℕ) + n - 2) % n) = (-1) ^ (i : ℕ) := by
    apply negpow_eq
    rw [mod_two_n (a := (i : ℕ) + n - 2) (by omega)]
    split_ifs <;> omega
  simp only [T, ext, hs]
  ring

lemma T_mod {n : ℕ} (he : Even n) (hn : 10 ≤ n) (v : Fin n → ℝ) (k : ℕ) :
    T n (ext (by omega) v) (k % n) = T n (ext (by omega) v) k := by
  have hn0 : 0 < n := by omega
  have h2 : 2 ∣ n := even_iff_two_dvd.mp he
  have hk : k % n < n := Nat.mod_lt _ hn0
  have e : ∀ c : ℕ, ext hn0 v (k % n + c) = ext hn0 v (k + c) := fun c =>
    ext_congr hn0 v (by rw [Nat.mod_add_mod])
  have e1 : k % n + n - 1 = k % n + (n - 1) := by omega
  have e2 : k % n + n - 2 = k % n + (n - 2) := by omega
  have e1' : k + n - 1 = k + (n - 1) := by omega
  have e2' : k + n - 2 = k + (n - 2) := by omega
  have hs : ((-1 : ℝ)) ^ (k % n) = (-1) ^ k := negpow_eq (Nat.mod_mod_of_dvd k h2)
  simp only [T, e1, e2, e1', e2', e, hs]

lemma TT {n : ℕ} (he : Even n) (hn : 10 ≤ n) (v : Fin n → ℝ) (k : ℕ) :
    T n (T n (ext (by omega) v)) k =
      4 * ext (by omega) v k + ext (by omega) v (k + 2) + ext (by omega) v (k + n - 2) +
        ext (by omega) v (k + 4) + ext (by omega) v (k + n - 4) := by
  have hn0 : 0 < n := by omega
  obtain ⟨m, hm⟩ := he
  set W := ext hn0 v with hW
  have P : ∀ a b, (a = b ∨ a = b + n) → W a = W b := fun a b h => ext_per hn0 v h
  have s1 : ((-1 : ℝ)) ^ (k + 1) = -(-1) ^ k := by rw [pow_succ]; ring
  have s2 : ((-1 : ℝ)) ^ (k + 2) = (-1) ^ k := by rw [pow_add]; norm_num
  have s3 : ((-1 : ℝ)) ^ (k + n - 1) = -(-1) ^ k := by
    rw [negpow_eq (b := k + 1) (by omega), pow_succ]; ring
  have s4 : ((-1 : ℝ)) ^ (k + n - 2) = (-1) ^ k := negpow_eq (by omega)
  have hss : ((-1 : ℝ)) ^ k * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  simp only [T, s1, s2, s3, s4]
  rw [P (k + 1 + 1) (k + 2) (by omega), P (k + 1 + n - 1) k (by omega),
    P (k + 1 + 2) (k + 3) (by omega), P (k + 1 + n - 2) (k + n - 1) (by omega),
    P (k + n - 1 + 1) k (by omega), P (k + n - 1 + n - 1) (k + n - 2) (by omega),
    P (k + n - 1 + 2) (k + 1) (by omega), P (k + n - 1 + n - 2) (k + n - 3) (by omega),
    P (k + 2 + 1) (k + 3) (by omega), P (k + 2 + n - 1) (k + 1) (by omega),
    P (k + 2 + 2) (k + 4) (by omega), P (k + 2 + n - 2) k (by omega),
    P (k + n - 2 + 1) (k + n - 1) (by omega), P (k + n - 2 + n - 1) (k + n - 3) (by omega),
    P (k + n - 2 + 2) k (by omega), P (k + n - 2 + n - 2) (k + n - 4) (by omega)]
  linear_combination (W (k + 4) + 2 * W k + W (k + n - 4)) * hss

theorem main_proof : ∀ n : ℕ, Even n → 10 ≤ n →
    (∀ μ ∈ spectrum ℝ (signedAdj n), |μ| ≤ 2 * √2) ∧
    (∃ μ ∈ spectrum ℝ (signedAdj n), |μ| = 2 * √2) := by
  intro n he hn
  have hn0 : 0 < n := by omega
  set A := signedAdj n with hA
  have hsq : ∀ v : Fin n → ℝ, ∀ i : Fin n, (A *ᵥ (A *ᵥ v)) i =
      4 * v i + ext hn0 v (i + 2) + ext hn0 v (i + n - 2) + ext hn0 v (i + 4) +
        ext hn0 v (i + n - 4) := by
    intro v i
    rw [hA, mulVec_eq he hn]
    have hf : ext hn0 (signedAdj n *ᵥ v) = T n (ext hn0 v) := by
      funext k
      rw [← T_mod he hn v k]
      exact mulVec_eq he hn v ⟨k % n, Nat.mod_lt _ hn0⟩
    rw [hf, TT he hn v, ext_fin]
  have hM : ∀ c : ℝ, ∀ w : Fin n → ℝ,
      (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) c - A) *ᵥ w = c • w - A *ᵥ w := by
    intro c w
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have h2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨fun μ hμ => ?_, ?_⟩
  · rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
    rw [hM, sub_eq_zero] at hv
    have hA2 : A *ᵥ (A *ᵥ v) = (μ * μ) • v := by
      rw [← hv, Matrix.mulVec_smul, ← hv, smul_smul]
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
      Finset.univ_nonempty
    have hb : ∀ a, |ext hn0 v a| ≤ |v i| := fun a => hi _ (Finset.mem_univ _)
    have hvi : 0 < |v i| := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
      exact lt_of_lt_of_le (abs_pos.mpr hj) (hi j (Finset.mem_univ _))
    have e := congrFun hA2 i
    rw [hsq] at e
    simp only [Pi.smul_apply, smul_eq_mul] at e
    have key : |(μ * μ - 4) * v i| ≤ 4 * |v i| := by
      have : (μ * μ - 4) * v i = ext hn0 v (i + 2) + ext hn0 v (i + n - 2) +
          ext hn0 v (i + 4) + ext hn0 v (i + n - 4) := by linarith
      rw [this]
      have := hb (i + 2); have := hb (i + n - 2); have := hb (i + 4); have := hb (i + n - 4)
      calc _ ≤ |ext hn0 v (i + 2) + ext hn0 v (i + n - 2) + ext hn0 v (i + 4)| +
            |ext hn0 v (i + n - 4)| := abs_add_le _ _
        _ ≤ |ext hn0 v (i + 2) + ext hn0 v (i + n - 2)| + |ext hn0 v (i + 4)| +
            |ext hn0 v (i + n - 4)| := by gcongr; exact abs_add_le _ _
        _ ≤ |ext hn0 v (i + 2)| + |ext hn0 v (i + n - 2)| + |ext hn0 v (i + 4)| +
            |ext hn0 v (i + n - 4)| := by gcongr; exact abs_add_le _ _
        _ ≤ 4 * |v i| := by linarith
    rw [abs_mul] at key
    have hm : |μ * μ - 4| ≤ 4 := le_of_mul_le_mul_right (by linarith) hvi
    have hm8 : μ * μ ≤ 8 := by linarith [le_abs_self (μ * μ - 4)]
    by_contra hc
    push Not at hc
    nlinarith [abs_nonneg μ, abs_mul_abs_self μ]
  · by_contra hcon
    push Not at hcon
    have hpos : 0 < 2 * √2 := by positivity
    have u1 : IsUnit (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (2 * √2) - A) := by
      by_contra h
      exact hcon _ (spectrum.mem_iff.mpr h) (abs_of_pos hpos)
    have u2 : IsUnit (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (-(2 * √2)) - A) := by
      by_contra h
      exact hcon _ (spectrum.mem_iff.mpr h) (by rw [abs_neg, abs_of_pos hpos])
    have u := u1.mul u2
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at u
    apply u
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, hn0⟩
      simp at this
    · rw [← Matrix.mulVec_mulVec, hM, hM, Matrix.mulVec_sub, Matrix.mulVec_smul]
      funext i
      have := hsq (fun _ => 1) i
      simp only [ext] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, this]
      linear_combination (-4 : ℝ) * h22

end OMA.P_arxiv_2607_18334

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_18334.main :=
  OMA.P_arxiv_2607_18334.main_proof
