import OMAStatements.S_arxiv_1809_03717

namespace OMA.X_arxiv_1809_03717
open Set Function

section
variable {Z : Type*} [TopologicalSpace Z]

def orb (f : Z → Z) (x : Z) : Set Z := closure (range fun n : ℕ => f^[n] x)

lemma mem_orb (f : Z → Z) (x : Z) : x ∈ orb f x := subset_closure ⟨0, rfl⟩

lemma orb_maps {f : Z → Z} (hf : Continuous f) (x : Z) : MapsTo f (orb f x) (orb f x) := by
  intro z hz
  have h1 : f '' closure (range fun n : ℕ => f^[n] x) ⊆
      closure (f '' range fun n : ℕ => f^[n] x) := image_closure_subset_closure_image hf
  apply closure_mono _ (h1 ⟨z, hz, rfl⟩)
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n + 1, Function.iterate_succ_apply' f n x⟩

lemma orb_sub (f : Z → Z) {S : Set Z} (hS : IsClosed S) (hinv : MapsTo f S S) {x : Z}
    (hx : x ∈ S) : orb f x ⊆ S :=
  closure_minimal (by rintro _ ⟨n, rfl⟩; exact hinv.iterate n hx) hS

def Fam (f : Z → Z) (K : Set Z) : Set (Set Z) :=
  {S | IsClosed S ∧ S.Nonempty ∧ MapsTo f S S ∧ S ⊆ K}

lemma exists_min [CompactSpace Z] (f : Z → Z) (K : Set Z) (hK : K ∈ Fam f K) :
    ∃ M, M ⊆ K ∧ Minimal (· ∈ Fam f K) M := by
  apply zorn_superset_nonempty _ _ K hK
  intro c hc hch hne
  refine ⟨⋂₀ c, ⟨isClosed_sInter fun s hs => (hc hs).1, ?_, ?_, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
  · have : Nonempty c := hne.to_subtype
    exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (fun a ha b hb => by
        rcases eq_or_ne a b with rfl | hab
        · exact ⟨a, ha, subset_rfl, subset_rfl⟩
        rcases hch ha hb hab with h | h
        · exact ⟨a, ha, subset_rfl, h⟩
        · exact ⟨b, hb, h, subset_rfl⟩) (fun s hs => (hc hs).2.1) (fun s hs => (hc hs).1.isCompact)
      (fun s hs => (hc hs).1)
  · intro z hz
    exact mem_sInter.2 fun s hs => (hc hs).2.2.1 (hz s hs)
  · obtain ⟨s, hs⟩ := hne
    exact (sInter_subset_of_mem hs).trans (hc hs).2.2.2

theorem lift_ur [CompactSpace Z] [T2Space Z] {W : Type*} [TopologicalSpace W] [T2Space W]
    (f : Z → Z) (hf : Continuous f) (g : W → W) (hg : Continuous g)
    (φ : Z → W) (hφ : Continuous φ) (hsurj : Surjective φ) (hsc : Semiconj φ f g) (y : W)
    (hy : ∀ z ∈ orb g y, orb g z = orb g y) :
    ∃ x, φ x = y ∧ (∀ z ∈ orb f x, orb f z = orb f x) ∧
      (Countable Z → ∃ n : ℕ, 0 < n ∧ f^[n] x = x) := by
  set K := φ ⁻¹' orb g y with hKdef
  have hK : K ∈ Fam f K := by
    refine ⟨isClosed_closure.preimage hφ, ?_, ?_, subset_rfl⟩
    · obtain ⟨z, hz⟩ := hsurj y
      exact ⟨z, by show φ z ∈ orb g y; rw [hz]; exact mem_orb g y⟩
    · intro z hz
      show φ (f z) ∈ orb g y
      rw [hsc z]; exact orb_maps hg y hz
  obtain ⟨M, hMK, hM⟩ := exists_min f K hK
  have hMmin : ∀ S, IsClosed S → S.Nonempty → MapsTo f S S → S ⊆ M → S = M :=
    fun S a b c d => le_antisymm d (hM.2 ⟨a, b, c, d.trans hMK⟩ d)
  obtain ⟨hMc, ⟨m, hm⟩, hMf, -⟩ := hM.1
  have hIc : IsClosed (φ '' M) := (hMc.isCompact.image hφ).isClosed
  have hIinv : MapsTo g (φ '' M) (φ '' M) := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨f z, hMf hz, hsc z⟩
  have hφm : φ m ∈ orb g y := hMK hm
  have hyM : y ∈ φ '' M := by
    have h1 := orb_sub g hIc hIinv ⟨m, hm, rfl⟩
    rw [hy _ hφm] at h1
    exact h1 (mem_orb g y)
  obtain ⟨x, hxM, rfl⟩ := hyM
  have hOM : ∀ z ∈ M, orb f z = M := fun z hz =>
    hMmin _ isClosed_closure ⟨z, mem_orb f z⟩ (orb_maps hf z) (orb_sub f hMc hMf hz)
  refine ⟨x, rfl, fun z hz => ?_, fun hc => ?_⟩
  · have hzM : z ∈ M := by rw [← hOM x hxM]; exact hz
    rw [hOM x hxM, hOM z hzM]
  · have : CompactSpace M := isCompact_iff_compactSpace.mp hMc.isCompact
    have : Nonempty M := ⟨⟨m, hm⟩⟩
    obtain ⟨p, hp⟩ := nonempty_interior_of_iUnion_of_closed
      (f := fun p : M => ({p} : Set M)) (fun p => isClosed_singleton) (by ext q; simp)
    have hint : interior ({p} : Set M) = {p} :=
      (Set.Nonempty.subset_singleton_iff hp).mp interior_subset
    have hpo : IsOpen ({p} : Set M) := by rw [← hint]; exact isOpen_interior
    obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.mp hpo
    have hpU : (p : Z) ∈ U := by
      have : p ∈ Subtype.val ⁻¹' U := by rw [hU]; rfl
      exact this
    have hpo2 : (p : Z) ∈ orb f (f p) := by rw [hOM _ (hMf p.2)]; exact p.2
    obtain ⟨_, hzU, ⟨n, rfl⟩⟩ := mem_closure_iff.mp hpo2 U hUo hpU
    have hmemM : f^[n] (f p) ∈ M := hMf.iterate n (hMf p.2)
    have hper : f^[n] (f p) = p := by
      have : (⟨_, hmemM⟩ : M) ∈ Subtype.val ⁻¹' U := hzU
      rw [hU] at this
      exact congrArg Subtype.val this
    have hper' : IsPeriodicPt f (n + 1) (p : Z) := by
      show f^[n + 1] p = p
      rw [Function.iterate_succ_apply]; exact hper
    have hfin : (range fun k : ℕ => f^[k] (p : Z)).Finite := by
      apply ((Set.finite_Iio (n + 1)).image (fun k : ℕ => f^[k] (p : Z))).subset
      rintro _ ⟨k, rfl⟩
      exact ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n), hper'.iterate_mod_apply k⟩
    have hxr : x ∈ range fun k : ℕ => f^[k] (p : Z) := by
      have : x ∈ orb f p := by rw [hOM _ p.2]; exact hxM
      rwa [orb, hfin.isClosed.closure_eq] at this
    obtain ⟨j, rfl⟩ := hxr
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper'.eq]

end


lemma shiftOn_cont {d : ℕ} {A : Type*} [TopologicalSpace A] (X : Set ((Fin d → ℤ) → A))
    (hX : ∀ v, MapsTo (OMA.S_arxiv_1809_03717.shift v) X X) (v : Fin d → ℤ) :
    Continuous (OMA.S_arxiv_1809_03717.shiftOn X hX v) := by
  unfold OMA.S_arxiv_1809_03717.shiftOn OMA.S_arxiv_1809_03717.shift
  refine Continuous.subtype_mk ?_ _
  exact continuous_pi fun p => (continuous_apply (p + v)).comp continuous_subtype_val

end OMA.X_arxiv_1809_03717

open Set Function OMA.X_arxiv_1809_03717 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03717.main := by
  intro d A B _ _ _ _ _ _ X Y hXc hYc hX hY φ hφ hsurj hsc v y hy
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXc.isCompact
  obtain ⟨x, hx1, hx2, hx3⟩ := lift_ur (OMA.S_arxiv_1809_03717.shiftOn X hX v)
    (shiftOn_cont X hX v) (OMA.S_arxiv_1809_03717.shiftOn Y hY v) (shiftOn_cont Y hY v)
    φ hφ hsurj (hsc v) y hy
  exact ⟨x, hx1, hx2, fun hc => by have := hc.to_subtype; exact hx3 this⟩
