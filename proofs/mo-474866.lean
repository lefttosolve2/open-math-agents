import OMAStatements.S_mo_474866
import Mathlib

namespace OMA.X_mo_474866

open OMA.S_mo_474866 Matrix
open scoped Matrix.Norms.Operator

variable {n : ℕ}

def sc (c : ℝ) (a : Coeff n) : Coeff n := ⟨c • a.val, fun i j => by simp [a.2 i j]⟩

def z : Coeff n := ⟨0, fun _ _ => rfl⟩

noncomputable def split (N : ℕ) (p : Pair n) : List (Pair n) :=
  List.replicate N (sc (N : ℝ)⁻¹ p.1, z) ++ List.replicate N (z, sc (N : ℝ)⁻¹ p.2)

lemma word_append (h : ℝ) (L1 L2 : List (Pair n)) :
    word h (L1 ++ L2) = word h L1 * word h L2 := by
  simp [word, List.map_append, List.prod_append]

lemma word_flatMap (h : ℝ) (L : List (Pair n)) (f : Pair n → List (Pair n)) :
    word h (L.flatMap f) = (L.map fun p => word h (f p)).prod := by
  induction L with
  | nil => simp [word]
  | cons p L ih => rw [List.flatMap_cons, word_append, ih, List.map_cons, List.prod_cons]

lemma lower_sc (c : ℝ) (a : Coeff n) : lower (sc c a) = c • lower a := by
  simp [lower, sc, fromBlocks_smul]

lemma upper_sc (c : ℝ) (b : Coeff n) : upper (sc c b) = c • upper b := by
  simp [upper, sc, fromBlocks_smul, smul_neg]

lemma lower_z : lower (z : Coeff n) = 0 := by simp [lower, z]

lemma upper_z : upper (z : Coeff n) = 0 := by simp [upper, z]

lemma nsm (N : ℕ) (hN : 0 < N) (h : ℝ) (X : Big n) :
    N • (h • ((N : ℝ)⁻¹ • X)) = h • X := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 1
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

lemma word_split (h : ℝ) (N : ℕ) (hN : 0 < N) (p : Pair n) :
    word h (split N p) = word h [p] := by
  simp only [split, word, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate, lower_z, upper_z, smul_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, lower_sc, upper_sc]
  have e0 : NormedSpace.exp (0 : Big n) = 1 := by
    have := Matrix.exp_nsmul 0 (0 : Big n)
    rwa [zero_nsmul, pow_zero] at this
  rw [e0, mul_one, one_mul, ← Matrix.exp_nsmul, ← Matrix.exp_nsmul, nsm N hN, nsm N hN, mul_one]

lemma le_sum (f : Pair n → ℝ) (hf : ∀ p, 0 ≤ f p) (L : List (Pair n)) :
    ∀ p ∈ L, f p ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [List.map_cons, List.sum_cons]
      have : 0 ≤ (L.map f).sum := List.sum_nonneg (fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact hf a)
      linarith
    · simp only [List.map_cons, List.sum_cons]
      linarith [ih p hp, hf q]

end OMA.X_mo_474866

open OMA.X_mo_474866 OMA.S_mo_474866 in
open scoped Matrix.Norms.Operator in
theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h _ _ L hf ε hε
  let f : Pair n → ℝ := fun p => ‖lower p.1‖ + ‖upper p.2‖
  obtain ⟨M, hM⟩ := exists_nat_gt ((L.map f).sum / ε)
  refine ⟨L.flatMap (split (M + 1)), ?_, ?_⟩
  · rw [← hf, word_flatMap]
    have : ∀ L' : List (Pair n),
        (L'.map fun p => word h (split (M + 1) p)).prod = word h L' := by
      intro L'
      induction L' with
      | nil => simp [word]
      | cons p L' ih =>
        rw [List.map_cons, List.prod_cons, ih, word_split h (M + 1) (Nat.succ_pos M),
          ← word_append]
        rfl
    exact this L
  · intro q hq
    obtain ⟨p, hpL, hq⟩ := List.mem_flatMap.1 hq
    have hle := le_sum f (fun p => by positivity) L p hpL
    have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hS : (L.map f).sum < ε * ((M + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hε] at hM
      push_cast
      nlinarith
    have key : ∀ x : ℝ, 0 ≤ x → x ≤ (L.map f).sum → ((M + 1 : ℕ) : ℝ)⁻¹ * x < ε := by
      intro x hx0 hx
      rw [inv_mul_lt_iff₀ hpos]
      nlinarith
    have h1 : ‖lower p.1‖ ≤ (L.map f).sum := le_trans (by simp only [f]; linarith [norm_nonneg (upper p.2)]) hle
    have h2 : ‖upper p.2‖ ≤ (L.map f).sum := le_trans (by simp only [f]; linarith [norm_nonneg (lower p.1)]) hle
    simp only [split, List.mem_append, List.mem_replicate] at hq
    rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨?_, by simpa [upper_z] using hε⟩
      rw [lower_sc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
      exact key _ (norm_nonneg _) h1
    · refine ⟨by simpa [lower_z] using hε, ?_⟩
      rw [upper_sc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
      exact key _ (norm_nonneg _) h2
