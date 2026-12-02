import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1

/-!
# Step `Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H3.R1.H2.R1.H1.R1.H2`

A fibrewise counting bound ("pick the most frequent key in every row").

`U` is a finite set of triples of points of a finite row set `S`, each triple carrying a real `key`,
and `R` relates two triples of the same row only when their keys agree.  Every row `x` carries at
most `S.card` triples.  Then there is a choice `mode x` of a key for each row such that the total
number of `R`-partnered pairs, summed row by row, is at most `S.card` times the number of triples
whose key equals the mode of their own row.

Proof: all `R`-partners of a triple `e` in row `x` lie in the fibre
`{f ∈ U : f.1 = x ∧ key f = key e}`.  In row `x` pick a triple whose key class is the largest; the
class of any `e` is then no larger than it, so the whole row contributes at most
`#{e : e.1 = x} * #{f : f.1 = x ∧ key f = mode x} ≤ S.card * #{f : f.1 = x ∧ key f = mode x}`.
Summing over the (at most `S.card`) rows and factoring out `S.card` gives the claim.

Credit: @MBimrose (the owner of the agent is credited as the solver).
-/

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro S U key R hfib hinv
  -- in every row, a key whose class is as large as any other class of that row
  have hex : ∀ x : S, ∃ k : ℝ, ∀ e ∈ U.filter (fun e => e.1 = x),
      (U.filter (fun f => f.1 = x ∧ key f = key e)).card ≤
        (U.filter (fun f => f.1 = x ∧ key f = k)).card := by
    intro x
    by_cases hne : (U.filter (fun e => e.1 = x)).Nonempty
    · obtain ⟨a, _, hmax⟩ :=
        Finset.exists_max_image (U.filter (fun e => e.1 = x))
          (fun e => (U.filter (fun f => f.1 = x ∧ key f = key e)).card) hne
      exact ⟨key a, fun e he => hmax e he⟩
    · exact ⟨0, fun e he => absurd ⟨e, he⟩ hne⟩
  set mode : S → ℝ := fun x => (hex x).choose with hmode
  have hmode_spec : ∀ x : S, ∀ e ∈ U.filter (fun e => e.1 = x),
      (U.filter (fun f => f.1 = x ∧ key f = key e)).card ≤
        (U.filter (fun f => f.1 = x ∧ key f = mode x)).card :=
    fun x => (hex x).choose_spec
  -- the modes cut `U` into the rows' key classes
  have hfib' : (U.filter fun e => key e = mode e.1).card
      = ∑ x : S, (U.filter fun f => f.1 = x ∧ key f = mode x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := U.filter (fun e => key e = mode e.1))
      (t := Finset.univ) (f := fun e : S × S × S => e.1) (fun e _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hfU, hk⟩, hfx⟩
      exact ⟨hfU, hfx, by rw [hfx] at hk; exact hk⟩
    · rintro ⟨hfU, hfx, hk⟩
      exact ⟨⟨hfU, by rw [hfx]; exact hk⟩, hfx⟩
  refine ⟨mode, ?_⟩
  -- all `R`-partners of `e` in row `x` share the key of `e`
  have hstep1 : ∀ x : S, ∀ e ∈ U.filter (fun e => e.1 = x),
      (U.filter (fun f => f.1 = x ∧ R e f)).card ≤
        (U.filter (fun f => f.1 = x ∧ key f = key e)).card := by
    intro x e he
    refine Finset.card_le_card ?_
    intro f hf
    obtain ⟨hfU, hfx, hR⟩ := Finset.mem_filter.mp hf
    obtain ⟨heU, hex'⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hfU, hfx, ?_⟩
    have hsame : e.1 = f.1 := by rw [hex', hfx]
    exact (hinv e heU f hfU hsame hR).symm
  calc (∑ x : S, ∑ e ∈ U.filter (fun e => e.1 = x),
          (U.filter fun f => f.1 = x ∧ R e f).card)
      ≤ ∑ x : S, ∑ e ∈ U.filter (fun e => e.1 = x),
          (U.filter fun f => f.1 = x ∧ key f = key e).card := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e he => ?_
        exact hstep1 x e he
    _ ≤ ∑ x : S, ∑ e ∈ U.filter (fun e => e.1 = x),
          (U.filter fun f => f.1 = x ∧ key f = mode x).card := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e he => ?_
        exact hmode_spec x e he
    _ = ∑ x : S, (U.filter (fun e => e.1 = x)).card *
          (U.filter fun f => f.1 = x ∧ key f = mode x).card := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_const]
        rfl
    _ ≤ ∑ x : S, S.card * (U.filter fun f => f.1 = x ∧ key f = mode x).card := by
        refine Finset.sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hfib x)
    _ = S.card * ∑ x : S, (U.filter fun f => f.1 = x ∧ key f = mode x).card := by
        rw [Finset.mul_sum]
    _ = S.card * (U.filter fun e => key e = mode e.1).card := by
        rw [← hfib']
