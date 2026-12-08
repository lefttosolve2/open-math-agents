import OMAReductions.R_mo_132037_R1

/-!
# Proof of mo-132037.R1.H1

Every finite group lies in the first class. Let it act trivially on a single vertex. The complex
has one simplex, the whole one-point vertex set, so it is finite dimensional and cocompact, its
realization is a single point (hence contractible), and the only stabilizer is the whole group,
which is finite.
-/

namespace OMA.P_mo_132037_R1_H1

open OMA.S_mo_132037

private theorem realization_subsingleton :
    Subsingleton (Realization PUnit ({Set.univ} : Set (Set PUnit))) := by
  constructor
  intro x y
  apply Subtype.ext
  apply lp.ext
  funext v
  cases v
  have hx := x.2.2.1
  have hy := y.2.2.1
  have e : ∀ f : Realization PUnit ({Set.univ} : Set (Set PUnit)),
      ∑' v : PUnit, (f.1 : PUnit → ℝ) v = (f.1 : PUnit → ℝ) PUnit.unit := fun f =>
    tsum_eq_single PUnit.unit (fun b hb => absurd (Subsingleton.elim b _) hb)
  rw [← e x, ← e y]
  exact hx.trans hy.symm

private noncomputable def point : Realization PUnit ({Set.univ} : Set (Set PUnit)) :=
  ⟨lp.single 1 PUnit.unit 1, by
    refine ⟨?_, ?_, ?_⟩
    · intro v
      cases v
      simp
    · simp [tsum_fintype]
    · simp only [Set.mem_singleton_iff]
      ext v
      cases v
      simp⟩

private theorem realization_contractible :
    ContractibleSpace (Realization PUnit ({Set.univ} : Set (Set PUnit))) := by
  have := realization_subsingleton
  have : Unique (Realization PUnit ({Set.univ} : Set (Set PUnit))) :=
    { default := point, uniq := fun _ => Subsingleton.elim _ _ }
  exact ⟨⟨(Homeomorph.homeomorphOfUnique _ Unit).toHomotopyEquiv⟩⟩

end OMA.P_mo_132037_R1_H1

open OMA.S_mo_132037 in
theorem OMA.solution : OMA.R_mo_132037_R1.H1 := by
  intro G _ hG
  have hfin : Finite G := hG
  refine ⟨PUnit, MulAction.compHom PUnit (1 : G →* Unit), {Set.univ}, ?_,
    OMA.P_mo_132037_R1_H1.realization_contractible, ?_⟩
  · let _ : MulAction G PUnit := MulAction.compHom PUnit (1 : G →* Unit)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ hσ
      rw [Set.mem_singleton_iff] at hσ
      subst hσ
      exact ⟨Set.finite_univ, Set.univ_nonempty⟩
    · intro σ _ τ _ hτ
      rw [Set.mem_singleton_iff]
      exact hτ.eq_univ
    · intro v
      rw [Set.mem_singleton_iff]
      exact (Set.singleton_nonempty v).eq_univ
    · intro g σ hσ
      rw [Set.mem_singleton_iff] at hσ ⊢
      subst hσ
      exact (Set.univ_nonempty.image _).eq_univ
    · refine ⟨1, ?_⟩
      intro σ hσ
      rw [Set.mem_singleton_iff] at hσ
      subst hσ
      simp [Set.ncard_univ]
    · refine ⟨{Set.univ}, ?_⟩
      intro σ hσ
      rw [Set.mem_singleton_iff] at hσ
      subst hσ
      exact ⟨Set.univ, Finset.mem_singleton_self _, 1, (Set.univ_nonempty.image _).eq_univ⟩
  · intro σ _
    show Finite _
    infer_instance
