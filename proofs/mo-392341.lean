import OMAStatements.S_mo_392341
open scoped BigOperators
open OMA.S_mo_392341
namespace OMAAux_S_mo_392341

theorem main_aux :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      (∃ x : Fin n → ℤ, ∀ i, (∑ j, A i j * x j) ≤ b i) →
      ((∃ B : ℤ, ∀ (x : Fin n → ℤ), (∀ i, (∑ j, A i j * x j) ≤ b i) →
          ∀ j, |x j| ≤ B) ↔
        ¬ ∃ d : Fin n → ℤ, d ≠ 0 ∧ ∀ i, (∑ j, A i j * d j) ≤ 0)) ∧
    ∀ B : ℤ, ∃ (A : Matrix (Fin 2) (Fin 1) ℤ) (b : Fin 2 → ℤ) (x : Fin 1 → ℤ),
      (∀ y, (∀ i, (∑ j, A i j * y j) ≤ b i) ↔ y = x) ∧ B < |x 0|  := by
  classical
  constructor
  · intro m n A b ⟨x0, h0⟩
    constructor
    · rintro ⟨B, hB⟩ ⟨d, hd, hAd⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hd
      simp only [Pi.zero_apply] at hj
      set t : ℤ := |B| + |x0 j| + 1 with ht
      have t0 : 0 ≤ t := by positivity
      have feas : ∀ i, (∑ k, A i k * (x0 k + t * d k)) ≤ b i := by
        intro i
        have e : ∑ k, A i k * (x0 k + t * d k) = (∑ k, A i k * x0 k) + t * ∑ k, A i k * d k := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [e]
        have := mul_nonpos_of_nonneg_of_nonpos t0 (hAd i)
        linarith [h0 i]
      have h1 : |x0 j + t * d j| ≤ B := hB _ feas j
      have h2 : t ≤ |t * d j| := by
        rw [abs_mul, abs_of_nonneg t0]
        exact le_mul_of_one_le_right t0 (Int.one_le_abs hj)
      have h3 : |t * d j| ≤ |x0 j + t * d j| + |x0 j| := by
        have := abs_sub (x0 j + t * d j) (x0 j)
        rwa [add_sub_cancel_left] at this
      have := le_abs_self B
      omega
    · intro no
      by_contra unb
      have key : ∀ k : ℕ, ∃ x : Fin n → ℤ, (∀ i, (∑ j, A i j * x j) ≤ b i) ∧ ∃ j, (k : ℤ) < |x j| := by
        intro k
        by_contra h
        refine unb ⟨k, fun x hx j => ?_⟩
        by_contra hc
        exact h ⟨x, hx, j, not_le.mp hc⟩
      choose x hx j hj using key
      let s : ℕ → (Fin m → ℕ) := fun k i => (b i - ∑ l, A i l * x k l).toNat
      obtain ⟨g, hg⟩ := (wellQuasiOrdered_le (α := Fin m → ℕ)).exists_monotone_subseq s
      set k : ℕ := ∑ l, (x (g 0) l).natAbs with hk
      have ne : x (g (k + 1)) - x (g 0) ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        have h1 := hj (g (k + 1))
        rw [h] at h1
        have h2 : (x (g 0) (j (g (k + 1)))).natAbs ≤ k :=
          Finset.single_le_sum (f := fun l => (x (g 0) l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        have h3 : k + 1 ≤ g (k + 1) := g.strictMono.id_le _
        rw [Int.abs_eq_natAbs] at h1
        omega
      refine no ⟨_, ne, fun i => ?_⟩
      have e : ∑ l, A i l * (x (g (k + 1)) - x (g 0)) l =
          (∑ l, A i l * x (g (k + 1)) l) - ∑ l, A i l * x (g 0) l := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by rw [Pi.sub_apply, mul_sub]
      have mono : s (g 0) i ≤ s (g (k + 1)) i := hg 0 (k + 1) (Nat.zero_le _) i
      have a := hx (g 0) i
      have c := hx (g (k + 1)) i
      simp only [s] at mono
      rw [e]
      omega
  · intro B
    refine ⟨!![1; -1], ![|B| + 1, -(|B| + 1)], fun _ => |B| + 1, fun y => ?_, ?_⟩
    · constructor
      · intro h
        have h0 := h 0
        have h1 := h 1
        simp at h0 h1
        funext i
        rw [Fin.fin_one_eq_zero i]
        omega
      · rintro rfl i
        fin_cases i <;> simp
    · have h1 := le_abs_self B
      have h2 : 0 ≤ |B| + 1 := by positivity
      show B < |(|B| + 1)|
      rw [abs_of_nonneg h2]
      omega
end OMAAux_S_mo_392341

theorem OMA.solution : type_of% @OMA.S_mo_392341.main := by exact @OMAAux_S_mo_392341.main_aux
