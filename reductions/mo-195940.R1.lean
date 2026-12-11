import OMAStatements.S_mo_195940

-- Reduction mo-195940.R1 of $2$-uniformization versus $\omega$-uniformization of ladder systems
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_195940_R1

open OMA.S_mo_195940

universe u

/-- First bound the collapse index at each point, eventually on each ladder. -/
def H1 : Prop :=
  ∀ (S : Set OmegaOne.{0}) (ladder : S → ℕ → OmegaOne.{0}),
    IsStationary S → IsLadderSystem ladder → HasUniformization ladder (Fin 2) →
    ∃ bound : OmegaOne.{0} → ℕ,
      ∀ a : S, ∃ N : ℕ, ∀ n ≥ N, n ≤ bound (ladder a n)

/-- From the pointwise bounds, choose candidate lists of one finite length.
The candidate position may vary along a ladder. -/
def H2 : Prop :=
  ∀ (S : Set OmegaOne.{0}) (ladder : S → ℕ → OmegaOne.{0}),
    IsStationary S → IsLadderSystem ladder → HasUniformization ladder (Fin 2) →
    ∀ bound : OmegaOne.{0} → ℕ, (∀ a : S, ∃ N : ℕ, ∀ n ≥ N, n ≤ bound (ladder a n)) →
      ∃ (k : ℕ) (candidate : OmegaOne.{0} → Fin (k + 1) → ℕ),
        (∀ x i, candidate x i ≤ bound x) ∧
        ∀ a : S, ∃ N : ℕ, ∀ n ≥ N, ∃ i, candidate (ladder a n) i = n

section

/-- Apply binary uniformization to each color's indicator and take the maximum cutoff. -/
private theorem uniformize_finite {S : Set OmegaOne.{u}} {ladder : S → ℕ → OmegaOne.{u}}
    (hBinary : HasUniformization ladder (Fin 2)) (C : Type) [Fintype C] [Nonempty C] :
    HasUniformization ladder C := by
  classical
  intro color
  let indicator (c : C) (a : S) (n : ℕ) : Fin 2 := if color a n = c then 1 else 0
  choose bits N hBits using fun c : C => hBinary (indicator c)
  let output (x : OmegaOne.{u}) : C :=
    if h : ∃ c, bits c x = 1 then h.choose else Classical.choice ‹Nonempty C›
  refine ⟨output, fun a => ⟨Finset.univ.sup (fun c => N c a), ?_⟩⟩
  intro n hn
  have hAgrees (c : C) : bits c (ladder a n) = indicator c a n :=
    hBits c a n ((Finset.le_sup (f := fun d => N d a) (Finset.mem_univ c)).trans hn)
  have hHasOne : ∃ c, bits c (ladder a n) = 1 :=
    ⟨color a n, by simpa only [indicator, if_pos rfl] using hAgrees (color a n)⟩
  simp only [output, dif_pos hHasOne]
  by_contra hne
  have hZero : bits hHasOne.choose (ladder a n) = 0 := by
    simpa only [indicator, if_neg (Ne.symm hne)] using hAgrees hHasOne.choose
  exact (show (0 : Fin 2) ≠ 1 by decide) (hZero.symm.trans hHasOne.choose_spec)

private theorem solve_small (hBound : H1) (hCandidates : H2) :
    ∀ (S : Set OmegaOne.{0}) (ladder : S → ℕ → OmegaOne.{0}),
      IsStationary S → IsLadderSystem ladder → HasUniformization ladder (Fin 2) →
      ∃ F : OmegaOne.{0} → ℕ, ∀ a : S, ∃ N : ℕ, ∀ n ≥ N, F (ladder a n) = n := by
  classical
  intro S ladder hStationary hLadder hBinary
  obtain ⟨bound, hEventuallyBound⟩ := hBound S ladder hStationary hLadder hBinary
  obtain ⟨k, candidate, _, hContains⟩ :=
    hCandidates S ladder hStationary hLadder hBinary bound hEventuallyBound
  let color (a : S) (n : ℕ) : Fin (k + 1) :=
    if h : ∃ i, candidate (ladder a n) i = n then h.choose else 0
  obtain ⟨position, hPosition⟩ := uniformize_finite hBinary (Fin (k + 1)) color
  refine ⟨fun x => candidate x (position x), ?_⟩
  intro a
  obtain ⟨M, hM⟩ := hContains a
  obtain ⟨N, hN⟩ := hPosition a
  refine ⟨max M N, fun n hn => ?_⟩
  have hHit := hM n ((le_max_left M N).trans hn)
  change candidate (ladder a n) (position (ladder a n)) = n
  rw [hN n ((le_max_right M N).trans hn)]
  simpa only [color, dif_pos hHit] using hHit.choose_spec

/-- Lifting ordinals gives exactly the same first uncountable initial segment. -/
private theorem omegaOne_orderIso : Nonempty (OmegaOne.{0} ≃o OmegaOne.{u}) := by
  classical
  have hTop : Ordinal.lift.{u, 0} ((Cardinal.aleph 1).ord : Ordinal.{0}) =
      ((Cardinal.aleph 1).ord : Ordinal.{u}) := by
    rw [Cardinal.lift_ord, Cardinal.lift_aleph, Ordinal.lift_one]
  let f (x : OmegaOne.{0}) : OmegaOne.{u} := ⟨Ordinal.lift.{u, 0} x.val, by
    change Ordinal.lift.{u, 0} x.val < (Cardinal.aleph 1).ord
    rw [← hTop]
    exact Ordinal.lift_lt.mpr x.property⟩
  refine ⟨StrictMono.orderIsoOfSurjective f (fun _ _ h => Ordinal.lift_lt.mpr h) ?_⟩
  intro y
  have hy : y.val < Ordinal.lift.{u, 0} ((Cardinal.aleph 1).ord : Ordinal.{0}) := by
    rw [hTop]
    exact y.property
  obtain ⟨x, hx⟩ := Ordinal.mem_range_lift_of_le hy.le
  refine ⟨⟨x, Ordinal.lift_lt.mp (hx.symm ▸ hy)⟩, Subtype.ext hx⟩

private theorem stationary_preimage {A : Type*} {B : Type*} [LinearOrder A] [LinearOrder B]
    (e : A ≃o B) {S : Set B} (hS : IsStationary S) : IsStationary (e ⁻¹' S) := by
  intro C hC
  have hImage : IsClub (e '' C) := by
    refine ⟨?_, e.map_isCofinal hC.isCofinal⟩
    intro D hD hNonempty _ x hLub
    have hPre : e ⁻¹' D ⊆ C := by
      intro y hy
      obtain ⟨z, hz, he⟩ := hD hy
      exact e.injective he ▸ hz
    have hPreNonempty : (e ⁻¹' D).Nonempty := by
      obtain ⟨y, hy⟩ := hNonempty
      exact ⟨e.symm y, by simpa only [Set.mem_preimage, e.apply_symm_apply] using hy⟩
    have hPreLub : IsLUB (e ⁻¹' D) (e.symm x) := by
      apply e.isLUB_preimage.mpr
      simpa only [e.apply_symm_apply] using hLub
    exact ⟨e.symm x, hC.isLUB_mem hPre hPreNonempty hPreLub, e.apply_symm_apply x⟩
  obtain ⟨x, hxS, hxC⟩ := hS hImage
  obtain ⟨y, hyC, rfl⟩ := hxC
  exact ⟨y, hxS, hyC⟩

private theorem transport (hBound : H1) (hCandidates : H2)
    (S : Set OmegaOne.{u}) (ladder : S → ℕ → OmegaOne.{u})
    (hStationary : IsStationary S) (hLadder : IsLadderSystem ladder)
    (hBinary : HasUniformization ladder (Fin 2)) :
    ∃ F : OmegaOne.{u} → ℕ, ∀ a : S, ∃ N : ℕ, ∀ n ≥ N, F (ladder a n) = n := by
  obtain ⟨e⟩ := omegaOne_orderIso.{u}
  let smallS : Set OmegaOne.{0} := e ⁻¹' S
  let index : smallS ≃ S := e.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
  have hIndex (a : smallS) : (index a).val = e a.val := rfl
  let smallLadder (a : smallS) (n : ℕ) : OmegaOne.{0} := e.symm (ladder (index a) n)
  have hSmallStationary : IsStationary smallS := stationary_preimage e hStationary
  have hSmallLadder : IsLadderSystem smallLadder := by
    intro a
    obtain ⟨hMono, hBelow, hCofinal⟩ := hLadder (index a)
    refine ⟨e.symm.strictMono.comp hMono, fun n => ?_, fun b hb => ?_⟩
    · change e.symm (ladder (index a) n) < a.val
      simpa only [hIndex, e.symm_apply_apply] using e.symm.strictMono (hBelow n)
    · obtain ⟨n, hn⟩ := hCofinal (e b) (e.lt_iff_lt.mpr hb)
      exact ⟨n, e.le_iff_le.mp (by simpa only [smallLadder, e.apply_symm_apply] using hn)⟩
  have hSmallBinary : HasUniformization smallLadder (Fin 2) := by
    intro color
    obtain ⟨F, hF⟩ := hBinary (fun a n => color (index.symm a) n)
    refine ⟨fun x => F (e x), fun a => ?_⟩
    simpa only [smallLadder, e.apply_symm_apply, index.symm_apply_apply] using hF (index a)
  obtain ⟨F, hF⟩ := solve_small hBound hCandidates smallS smallLadder hSmallStationary
    hSmallLadder hSmallBinary
  refine ⟨fun x => F (e.symm x), fun a => ?_⟩
  simpa only [smallLadder, index.apply_symm_apply] using hF (index.symm a)

theorem main : H1 → H2 → type_of% @OMA.S_mo_195940.main := by
  intro hBound hCandidates
  exact transport hBound hCandidates

end

end OMA.R_mo_195940_R1
