import OMAStatements.S_arxiv_2609_15157

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P g h hg
  let m := ∑ p ∈ P, (p:ℝ)*g p^2
  have hv : (∑ p ∈ P, (p:ℝ)^2*g p^2)-m^2 =
      ∑ p ∈ P, ((p:ℝ)-m)^2*g p^2 := by
    symm
    calc
      _ = ∑ p ∈ P, ((p:ℝ)^2*g p^2 - (2*m)*((p:ℝ)*g p^2) + m^2*g p^2) := by
        apply sum_congr rfl
        intro p _
        ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hg]; change _ - (2*m)*m + m^2*1 = _; ring
  change (0 ≤ (∑ p ∈ P, (p:ℝ)^2*g p^2)-m^2) ∧ _
  rw [hv]
  have hpos (p : ℕ) : 0 ≤ ((p:ℝ)-m)^2*g p^2 := by positivity
  refine ⟨sum_nonneg fun p _ => hpos p,?_⟩
  constructor
  · intro he
    have hall : ∀ p ∈ P, (p:ℝ) = m := by
      intro p hp
      have hz := (sum_eq_zero_iff_of_nonneg (fun p _ => hpos p)).mp he p hp
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right (h p hp).2.2.ne'))
    have hne : P.Nonempty := by
      by_contra h'
      simp [not_nonempty_iff_eq_empty.mp h'] at hg
    obtain ⟨p,hp⟩ := hne
    refine ⟨p,eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => ?_⟩⟩
    exact_mod_cast (hall q hq).trans (hall p hp).symm
  · rintro ⟨p,rfl⟩
    have hg' : g p^2=1 := by simpa using hg
    simp [m,hg']
