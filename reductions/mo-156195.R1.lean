import OMAStatements.S_mo_156195

/-!
Every generic configuration can be moved to a rational one without
leaving its isotopy class. When there are only finitely many classes,
the expanding rational grids therefore eventually represent every
class at a given size. A lower bound on the fraction of classes with
a grid representative admitting a checkerboard triangulation then
also bounds the fraction in the full quotient.
-/

namespace OMA.R_mo_156195_R1

open OMA.S_mo_156195 Set Filter
open scoped Topology

private theorem generic_isOpen (n : ℕ) : IsOpen {p : Fin n → Plane | Generic p} := by
  have hpair : IsOpen {p : Fin n → Plane | ∀ i j : Fin n, i ≠ j → p i ≠ p j} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using
        (isOpen_ne_fun (continuous_apply i) (continuous_apply j) :
          IsOpen {p : Fin n → Plane | p i ≠ p j})
  have htriple : IsOpen {p : Fin n → Plane | ∀ i j k : Fin n,
      i ≠ j → i ≠ k → j ≠ k → orientation (p i) (p j) (p k) ≠ 0} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun k => ?_
    simp only [← Set.ofPred_forall]
    by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · have hc : Continuous (fun p : Fin n → Plane => orientation (p i) (p j) (p k)) := by
        unfold orientation
        fun_prop
      have ht : {p : Fin n → Plane | i ≠ j → i ≠ k → j ≠ k →
          orientation (p i) (p j) (p k) ≠ 0} = {p | orientation (p i) (p j) (p k) ≠ 0} := by
        ext p
        exact ⟨fun h => h hd.1 hd.2.1 hd.2.2, fun h _ _ _ => h⟩
      rw [ht]
      exact (isOpen_ne (x := (0 : ℝ))).preimage hc
    · have ht : {p : Fin n → Plane | i ≠ j → i ≠ k → j ≠ k →
          orientation (p i) (p j) (p k) ≠ 0} = univ := by
        ext p
        exact iff_true_intro (fun hij hik hjk => (hd ⟨hij, hik, hjk⟩).elim)
      rw [ht]
      exact isOpen_univ
  convert hpair.inter htriple using 1
  ext p
  change Generic p ↔ (∀ i j : Fin n, i ≠ j → p i ≠ p j) ∧ _
  exact and_congr_left' ⟨fun h _ _ => h.ne, fun h i j hij => by
    by_contra hne
    exact h i j hne hij⟩

private theorem rational_representative {n : ℕ} (p : Configuration n) :
    ∃ (q : Configuration n) (z : Fin n → ℚ × ℚ),
      q.val = (fun i => (((z i).1 : ℝ), ((z i).2 : ℝ))) ∧
      Quot.mk sameConfiguration q = Quot.mk sameConfiguration p := by
  let castGrid (z : Fin n → ℚ × ℚ) : Fin n → Plane := fun i => (((z i).1 : ℝ), ((z i).2 : ℝ))
  have hdense : DenseRange castGrid :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((generic_isOpen n).mem_nhds p.property)
  obtain ⟨_, hz, z, rfl⟩ := mem_closure_iff_nhds.mp (hdense p.val) _ (Metric.ball_mem_nhds _ hr)
  refine ⟨⟨castGrid z, hball hz⟩, z, rfl, Quot.sound ⟨Equiv.refl _, ?_⟩⟩
  exact JoinedIn.of_segment_subset
    (((convex_ball p.val r).segment_subset hz (Metric.mem_ball_self hr)).trans hball)

private theorem eventually_samples_all {n : ℕ} [Finite (ConfigurationClass n)]
    (sample : ℕ → Configuration n → Prop)
    (hsample : ∀ (p : Configuration n) (z : Fin n → ℚ × ℚ),
      p.val = (fun i => (((z i).1 : ℝ), ((z i).2 : ℝ))) → ∀ᶠ B in atTop, sample B p) :
    ∀ᶠ B in atTop, Quot.mk (@sameConfiguration n) '' {p | sample B p} = univ := by
  have h : ∀ᶠ B in atTop, ∀ c : ConfigurationClass n,
      c ∈ Quot.mk (@sameConfiguration n) '' {p | sample B p} := by
    refine eventually_all.mpr fun c => ?_
    induction c using Quot.inductionOn with
    | _ p =>
      obtain ⟨q, z, hq, heq⟩ := rational_representative p
      exact (hsample q z hq).mono fun B hB => ⟨q, hB, heq⟩
  exact h.mono fun _ hB => eq_univ_of_forall hB

/-- Finiteness of the isotopy quotient. This would follow from a finite
path-connected decomposition of the generic semialgebraic locus. -/
def H1 : Prop := ∀ n : ℕ, Finite (ConfigurationClass n)

/-- A checkerboard density estimate on arbitrarily large rational grids.
Each coordinate uses a rational with bounded numerator and denominator.
The images in the quotient count each represented class once. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ᶠ B : ℕ in atTop,
    let sample (p : Configuration n) := ∃ z : Fin n → ℚ × ℚ,
      (∀ i, (z i).1.num.natAbs + (z i).1.den + (z i).2.num.natAbs + (z i).2.den ≤ B) ∧
      p.val = fun i => (((z i).1 : ℝ), ((z i).2 : ℝ))
    let all := Quot.mk (@sameConfiguration n) '' {p | sample p}
    let good := Quot.mk (@sameConfiguration n) '' {p | sample p ∧ AdmitsCheckerboard p.val}
    1 - ε ≤ (good.ncard : ℝ) / all.ncard

theorem main : H1 → H2 → type_of% @OMA.S_mo_156195.main := by
  intro hfinite hgrid
  apply tendsto_order.2
  constructor
  · intro l hl
    have hε : 0 < (1 - l) / 2 := by linarith
    filter_upwards [hgrid ((1 - l) / 2) hε] with n hn
    let _ : Finite (ConfigurationClass n) := hfinite n
    let sample (B : ℕ) (p : Configuration n) := ∃ z : Fin n → ℚ × ℚ,
      (∀ i, (z i).1.num.natAbs + (z i).1.den + (z i).2.num.natAbs + (z i).2.den ≤ B) ∧
      p.val = fun i => (((z i).1 : ℝ), ((z i).2 : ℝ))
    have hsample (p : Configuration n) (z : Fin n → ℚ × ℚ)
        (hp : p.val = (fun i => (((z i).1 : ℝ), ((z i).2 : ℝ)))) : ∀ᶠ B in atTop, sample B p := by
      let size (i : Fin n) :=
        (z i).1.num.natAbs + (z i).1.den + (z i).2.num.natAbs + (z i).2.den
      refine eventually_atTop.2 ⟨Finset.univ.sup size, fun B hB => ⟨z, ?_, hp⟩⟩
      exact fun i => (Finset.le_sup (f := size) (Finset.mem_univ i)).trans hB
    obtain ⟨B, hbound, hfull⟩ := (hn.and_eventually (eventually_samples_all sample hsample)).exists
    change 1 - (1 - l) / 2 ≤
      ((Quot.mk (@sameConfiguration n) '' {p | sample B p ∧ AdmitsCheckerboard p.val}).ncard : ℝ) /
      (Quot.mk (@sameConfiguration n) '' {p | sample B p}).ncard at hbound
    rw [hfull, Set.ncard_univ] at hbound
    have hsub : Quot.mk (@sameConfiguration n) '' {p | sample B p ∧ AdmitsCheckerboard p.val} ⊆
        checkerboardClasses n := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, rfl, hp.2⟩
    have hcard := Set.ncard_le_ncard hsub
    have hle := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hcard)
      (Nat.cast_nonneg (α := ℝ) (Nat.card (ConfigurationClass n)))
    have hvalue : 1 - (1 - l) / 2 ≤
        (Nat.card (checkerboardClasses n) : ℝ) / Nat.card (ConfigurationClass n) :=
      hbound.trans hle
    linarith
  · intro u hu
    refine Filter.Eventually.of_forall fun n => ?_
    let _ : Finite (ConfigurationClass n) := hfinite n
    have hcard : Nat.card (checkerboardClasses n) ≤ Nat.card (ConfigurationClass n) := by
      rw [← Set.ncard_univ (ConfigurationClass n)]
      exact Set.ncard_le_ncard (Set.subset_univ _)
    have hle := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hcard)
      (Nat.cast_nonneg (α := ℝ) (Nat.card (ConfigurationClass n)))
    have hdiv : (Nat.card (ConfigurationClass n) : ℝ) / Nat.card (ConfigurationClass n) ≤ 1 := by
      by_cases hz : (Nat.card (ConfigurationClass n) : ℝ) = 0 <;> simp [hz]
    exact (hle.trans hdiv).trans_lt hu

end OMA.R_mo_156195_R1
