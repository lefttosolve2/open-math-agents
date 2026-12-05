import OMAStatements.S_arxiv_2403_01531
import Mathlib

lemma OMA.aux_le_one (a y s t c : ℝ) (ht : 0 ≤ t)
    (h : (a ^ 2 + y ^ 2 + t) ^ 2 + (s - c) ^ 2 = 1) :
    a ^ 2 + y ^ 2 + t ≤ 1 := by
  by_contra hc
  push_neg at hc
  nlinarith [sq_nonneg (s - c), sq_nonneg a, sq_nonneg y]

lemma OMA.key (k : ℤ) (p : ℝ × ℝ × ℝ × ℝ)
    (hp : p ∈ OMA.S_arxiv_2403_01531.starSphere k) :
    0 ≤ p.2.2.2 ∧ (p.1 + 2 * (k : ℝ)) ^ 2 + p.2.1 ^ 2 + p.2.2.2 ≤ 1 ∧
      -1 ≤ p.1 + 2 * (k : ℝ) ∧ p.1 + 2 * (k : ℝ) ≤ 1 := by
  obtain ⟨ht, he⟩ := hp
  have h1 := OMA.aux_le_one _ _ _ _ _ ht he
  refine ⟨ht, h1, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.2.1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_01531.main := by
  constructor
  · intro k hk
    rw [Set.disjoint_left]
    intro p hp0 hpk
    obtain ⟨-, -, h0a, h0b⟩ := OMA.key 0 p hp0
    obtain ⟨-, -, hka, hkb⟩ := OMA.key k p hpk
    have hk' : (2 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
    simp only [Int.cast_zero, mul_zero, add_zero] at h0a h0b
    rcases le_abs.mp hk' with h | h <;> linarith
  · ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp0, hp1⟩
      obtain ⟨ht, h0c, h0a, h0b⟩ := OMA.key 0 p hp0
      obtain ⟨-, -, h1a, h1b⟩ := OMA.key 1 p hp1
      obtain ⟨-, he⟩ := hp0
      obtain ⟨x, y, s, t⟩ := p
      simp only [Int.cast_zero, Int.cast_one, mul_zero, add_zero, mul_one, sub_zero,
        zero_mul] at ht h0c h0a h0b h1a h1b he
      have hx : x = -1 := by linarith
      subst hx
      have hy : y = 0 := by nlinarith [sq_nonneg y]
      subst hy
      have ht0 : t = 0 := by nlinarith
      subst ht0
      have hs : s = 0 := by nlinarith [sq_nonneg s]
      subst hs
      rfl
    · rintro rfl
      constructor
      · simp only [OMA.S_arxiv_2403_01531.starSphere, Set.mem_setOf_eq]
        norm_num
      · simp only [OMA.S_arxiv_2403_01531.starSphere, Set.mem_setOf_eq]
        norm_num
