import OMAStatements.S_arxiv_2203_00163

open scoped BigOperators
open Real

namespace OMA.S_arxiv_2203_00163

noncomputable section

private def angle (N : ℕ) (i : Fin N) : ℝ := (2 * (i.val : ℝ) + 1 - N) * π / N

private def mass {N : ℕ} (i : Fin N) : ℝ := if (i.val : ℤ) % 2 = 0 then 1 else 2

private def reflected {N : ℕ} (hN : 0 < N) (i j : Fin N) : Fin N :=
  ⟨((2 * (i.val : ℤ) - j.val) % (N : ℤ)).toNat, by
    have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
    have hnon := Int.emod_nonneg (2 * (i.val : ℤ) - j.val) hNZ.ne'
    have hlt := Int.emod_lt_of_pos (2 * (i.val : ℤ) - j.val) hNZ
    omega⟩

private lemma reflected_val {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    ((reflected hN i j).val : ℤ) = (2 * (i.val : ℤ) - j.val) % (N : ℤ) := by
  have hNZ : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ)

private lemma reflected_eq {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    ((reflected hN i j).val : ℤ) + (N : ℤ) *
        ((2 * (i.val : ℤ) - j.val) / (N : ℤ)) = 2 * (i.val : ℤ) - j.val := by
  rw [reflected_val]
  exact Int.emod_add_mul_ediv _ _

private lemma reflected_involutive {N : ℕ} (hN : 0 < N) (i : Fin N) :
    Function.Involutive (reflected hN i) := by
  intro j
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [reflected_val]
  have hrep : 2 * (i.val : ℤ) - ((reflected hN i j).val : ℤ) =
      (j.val : ℤ) + (N : ℤ) * ((2 * (i.val : ℤ) - j.val) / (N : ℤ)) := by
    linarith [reflected_eq hN i j]
  rw [hrep, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)]

private lemma mass_reflected {N : ℕ} (hN : 0 < N) (heven : Even N) (i j : Fin N) :
    mass (reflected hN i j) = mass j := by
  obtain ⟨n, hn⟩ := heven
  have hd : (2 : ℤ) ∣ (N : ℤ) := ⟨n, by exact_mod_cast (by omega : N = 2*n)⟩
  have hmod : ((reflected hN i j).val : ℤ) % 2 = (j.val : ℤ) % 2 := by
    rw [reflected_val, Int.emod_emod_of_dvd _ hd]
    omega
  simp only [mass, hmod]

private lemma reflected_interaction {N : ℕ} (hN : 0 < N) (s : ℝ) (i j : Fin N) :
    interaction s (angle N i - angle N (reflected hN i j)) =
      -interaction s (angle N i - angle N j) := by
  let q : ℤ := (2 * (i.val : ℤ) - j.val) / (N : ℤ)
  have hz : ((reflected hN i j).val : ℝ) + (N : ℝ) * (q : ℝ) =
      2 * (i.val : ℝ) - j.val := by
    dsimp [q]; exact_mod_cast reflected_eq hN i j
  have hnr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have ha : angle N i - angle N (reflected hN i j) =
      -(angle N i - angle N j) + (q : ℝ) * (2 * π) := by
    unfold angle
    rw [← sub_div, ← sub_div, ← neg_div]
    apply (div_eq_iff hnr).2
    rw [add_mul, div_mul_cancel₀ _ hnr]
    linear_combination -2 * π * hz
  rw [ha]
  simp only [interaction, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
    Real.sin_neg, Real.cos_neg, neg_mul]

/-- Reflection about each vertex preserves the parity of the other vertices. -/
private lemma force_zero {N : ℕ} (hN : 0 < N) (heven : Even N) (s : ℝ) (i : Fin N) :
    (∑ j, interaction s (angle N i - angle N j) * mass j) = 0 := by
  let f : Fin N → ℝ := fun j => interaction s (angle N i - angle N j) * mass j
  have hf (j : Fin N) : f (reflected hN i j) = -f j := by
    simp only [f, reflected_interaction, mass_reflected hN heven, neg_mul]
  let e := (reflected_involutive hN i).toPerm
  have heq := Equiv.sum_comp e f
  change (∑ j, f (reflected hN i j)) = ∑ j, f j at heq
  simp_rw [hf, Finset.sum_neg_distrib] at heq
  linarith

end

end OMA.S_arxiv_2203_00163

open OMA.S_arxiv_2203_00163 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_00163.main := by
  intro N hN heven s _
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hrev (i : Fin N) : i.rev.val + i.val + 1 = N := by
    have := i.isLt
    rw [Fin.val_rev]
    omega
  refine ⟨angle N, mass, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hlt : (i.val : ℝ) < j.val := by exact_mod_cast hij
    unfold angle
    gcongr
  · intro i
    have hlt : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast (show i.val + 1 ≤ N by omega)
    have hpos : 0 ≤ (i.val : ℝ) := by positivity
    simp only [angle, Set.mem_Ioo, lt_div_iff₀ hNr, div_lt_iff₀ hNr]
    constructor
    · rw [show -π * (N : ℝ) = -(N : ℝ) * π by ring]
      exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
    · rw [mul_comm π (N : ℝ)]
      exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  · intro i
    constructor
    · have hr : (i.rev.val : ℝ) + (i.val : ℝ) + 1 = N := by exact_mod_cast hrev i
      unfold angle
      rw [← neg_div]
      congr 1
      linear_combination 2 * π * hr
    · intro hi
      have hh := hrev i
      rw [hi] at hh
      obtain ⟨n, hn⟩ := heven
      omega
  · intro i
    unfold mass
    split_ifs <;> norm_num
  · let i : Fin N := ⟨0, hN0⟩
    have hr := hrev i
    change i.rev.val + 0 + 1 = N at hr
    obtain ⟨n, hn⟩ := heven
    refine ⟨i, ?_⟩
    have hmod : ((i.rev.val : ℕ) : ℤ) % 2 ≠ 0 := by omega
    change (if (i.rev.val : ℤ) % 2 = 0 then (1 : ℝ) else 2) ≠ 1
    rw [if_neg hmod]
    norm_num
  · intro i
    have hterm (j : Fin N) :
       (if i = j then 0 else interaction s (angle N i - angle N j)) =
        interaction s (angle N i - angle N j) := by
      split_ifs with h
      · simp [h, interaction]
      · rfl
    simp_rw [hterm]
    exact force_zero hN0 heven s i
