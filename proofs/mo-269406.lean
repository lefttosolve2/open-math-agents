import OMAStatements.S_mo_269406
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Set OMA.S_mo_269406
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_269406.main := by
  intro G H _ _ A h d tr add reps tri ht bound power
  let L := lengthOf tr
  let F := least A h d
  let S := {r : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ g, A g = n • h ∧ r = L g / n}
  have pos (g : G) : 0 ≤ L g :=
    mul_nonneg (by norm_num) (Real.arcosh_nonneg (by linarith [ht g]))
  have nonempty (f : G → ℝ) (n : ℕ) : (f '' {g | A g = n • h}).Nonempty := by
    obtain ⟨g, hg⟩ := reps n
    exact ⟨f g, g, hg, rfl⟩
  have lo (n : ℕ) : 0 ∈ lowerBounds (d '' {g | A g = n • h}) := by
    rintro _ ⟨g, _, rfl⟩
    exact (pos g).trans (bound g)
  have ub (n : ℕ) (g : G) (hg : A g = n • h) : F n ≤ d g :=
    csInf_le ⟨0,lo n⟩ ⟨g,hg,rfl⟩
  have sub : Subadditive F := by
    intro m n
    rw [← sub_le_iff_le_add]
    apply le_csInf (nonempty d m)
    rintro _ ⟨g, hg, rfl⟩
    rw [sub_le_comm]
    apply le_csInf (nonempty d n)
    rintro _ ⟨v, hv, rfl⟩
    apply sub_le_iff_le_add'.mpr
    have e : A (g*v) = (m+n) • h := by rw [add, show A g = m • h from hg,
      show A v = n • h from hv, add_smul]
    exact (ub _ _ e).trans (tri _ _)
  have lower : BddBelow (range fun n => F n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (le_csInf (nonempty _ _) (fun _ hx => lo n hx)) (Nat.cast_nonneg _)
  have powers (g : G) (j : ℕ) : A (g^j) = j • A g := by
    induction j with
    | zero =>
      have e := add (1:G) 1
      rw [one_mul] at e
      simp only [pow_zero, zero_smul]
      exact (add_left_cancel (show A 1 + A 1 = A 1 + 0 by rw [← e, add_zero]))
    | succ j ih => rw [pow_succ, add, ih, succ_nsmul]
  have lowS : sub.lim ∈ lowerBounds S := by
    rintro _ ⟨n, hn, g, hg, rfl⟩
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ((power g).div_const (n:ℝ))
    filter_upwards [eventually_gt_atTop 0] with j hj
    have e : A (g^j) = (j*n) • h := by rw [powers, hg, mul_smul]
    apply (sub.lim_le_div lower (Nat.mul_pos hj hn).ne').trans
    rw [Nat.cast_mul, ← div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (ub _ _ e) (by positivity)
  have sne : S.Nonempty := by
    obtain ⟨g,hg⟩ := reps 1
    exact ⟨_,1,one_pos,g,hg,rfl⟩
  have lim : sub.lim ≤ sInf S := le_csInf sne (fun _ hx => lowS hx)
  have squeeze (n : ℕ) (hn : 0 < n) :
      sInf S ≤ least A h L n / n ∧ least A h L n / n ≤ F n / n := by
    have pn : (0:ℝ) < n := by exact_mod_cast hn
    constructor
    · apply (le_div_iff₀ pn).mpr
      apply le_csInf (nonempty L n)
      rintro _ ⟨g, hg, rfl⟩
      exact (le_div_iff₀ pn).mp (csInf_le ⟨_,lowS⟩ ⟨n,hn,g,hg,rfl⟩)
    · apply div_le_div_of_nonneg_right _ pn.le
      apply le_csInf (nonempty d n)
      rintro _ ⟨g,hg,rfl⟩
      have b : BddBelow (L '' {w | A w = n • h}) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨w,_,rfl⟩
        exact pos w
      exact (csInf_le b ⟨g,hg,rfl⟩).trans (bound g)
  have eq : sub.lim = sInf S := lim.antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (sub.tendsto_lim lower) (by
    filter_upwards [eventually_gt_atTop 0] with n hn using (squeeze n hn).1.trans (squeeze n hn).2))
  have top := sub.tendsto_lim lower
  rw [eq] at top
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    ((eventually_gt_atTop 0).mono fun n hn => (squeeze n hn).1)
    ((eventually_gt_atTop 0).mono fun n hn => (squeeze n hn).2)
