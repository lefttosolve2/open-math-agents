import OMAStatements.S_arxiv_1809_03717
import Mathlib

namespace OMA.S_arxiv_1809_03717

open Set Function

section key

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Orb (f : X → X) (x : X) : Set X := closure (range fun n : ℕ => f^[n] x)

lemma orb_inv {f : X → X} (hf : Continuous f) (x : X) : ∀ z ∈ Orb f x, f z ∈ Orb f x := by
  intro z hz
  have h1 : f z ∈ f '' closure (range fun n : ℕ => f^[n] x) := mem_image_of_mem f hz
  have h2 := image_closure_subset_closure_image hf h1
  refine closure_mono ?_ h2
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n + 1, Function.iterate_succ_apply' f n x⟩

lemma orb_sub {f : X → X} {M : Set X} (hM : IsClosed M) (hinv : ∀ z ∈ M, f z ∈ M) {x : X}
    (hx : x ∈ M) : Orb f x ⊆ M := by
  apply closure_minimal _ hM
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hx
  | succ n ih =>
    show f^[n + 1] x ∈ M
    rw [Function.iterate_succ_apply']
    exact hinv _ ih

lemma self_mem_orb (f : X → X) (x : X) : x ∈ Orb f x := subset_closure ⟨0, rfl⟩

lemma exists_min [CompactSpace X] {f : X → X} {P : Set X} (hP : IsClosed P) (hPne : P.Nonempty)
    (hPinv : ∀ z ∈ P, f z ∈ P) :
    ∃ M : Set X, M ⊆ P ∧ IsClosed M ∧ M.Nonempty ∧ (∀ z ∈ M, f z ∈ M) ∧
      ∀ N : Set X, N ⊆ M → IsClosed N → N.Nonempty → (∀ z ∈ N, f z ∈ N) → N = M := by
  obtain ⟨M, hMP, hM⟩ := zorn_superset_nonempty
    {M : Set X | IsClosed M ∧ M.Nonempty ∧ ∀ z ∈ M, f z ∈ M} (fun c hcS hc hcne => by
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun s hs => (hcS hs).1, ?_, ?_⟩,
      fun s hs => sInter_subset_of_mem hs⟩
    · have : Nonempty c := hcne.to_subtype
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun U hU V hV => (hc.total hU hV).elim (fun h => ⟨U, hU, subset_rfl, h⟩)
          (fun h => ⟨V, hV, h, subset_rfl⟩))
        (fun U hU => (hcS hU).2.1) (fun U hU => (hcS hU).1.isCompact) (fun U hU => (hcS hU).1)
    · intro z hz s hs
      exact (hcS hs).2.2 z (hz s hs)) P ⟨hP, hPne, hPinv⟩
  exact ⟨M, hMP, hM.prop.1, hM.prop.2.1, hM.prop.2.2, fun N hNM hNc hNne hNinv =>
    subset_antisymm hNM (hM.2 ⟨hNc, hNne, hNinv⟩ hNM)⟩

lemma exists_isolated [CompactSpace X] [T2Space X] {M : Set X} (hM : IsClosed M)
    (hne : M.Nonempty) (hcount : M.Countable) :
    ∃ p ∈ M, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ M, q ∈ U → q = p := by
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM.isCompact
  have : Nonempty M := hne.to_subtype
  have : Countable M := hcount.to_subtype
  obtain ⟨p, q, hq⟩ := nonempty_interior_of_iUnion_of_closed (f := fun p : M => ({p} : Set M))
    (fun p => isClosed_singleton) (by ext q; simp)
  have hqp : q ∈ ({p} : Set M) := interior_subset hq
  rw [mem_singleton_iff] at hqp
  subst hqp
  have hopen : IsOpen ({q} : Set M) := by
    have h : interior ({q} : Set M) = {q} :=
      subset_antisymm interior_subset (singleton_subset_iff.mpr hq)
    rw [← h]
    exact isOpen_interior
  obtain ⟨U, hU, hUp⟩ := isOpen_induced_iff.mp hopen
  refine ⟨q.1, q.2, U, hU, ?_, ?_⟩
  · have h : q ∈ Subtype.val ⁻¹' U := by rw [hUp]; rfl
    exact h
  · intro r hr hrU
    have h : (⟨r, hr⟩ : M) ∈ Subtype.val ⁻¹' U := hrU
    rw [hUp] at h
    exact congrArg Subtype.val h

theorem key [CompactSpace X] [T2Space X] [T2Space Y]
    (f : X → X) (g : Y → Y) (φ : X → Y) (hf : Continuous f) (hg : Continuous g)
    (hφ : Continuous φ) (hsurj : Surjective φ) (hsemi : Semiconj φ f g) (y : Y)
    (hy : UniformlyRecurrent g y) :
    ∃ x : X, φ x = y ∧ UniformlyRecurrent f x ∧
      (Countable X → ∃ n : ℕ, 0 < n ∧ f^[n] x = x) := by
  have hPc : IsClosed (φ ⁻¹' Orb g y) := isClosed_closure.preimage hφ
  have hPne : (φ ⁻¹' Orb g y).Nonempty := by
    obtain ⟨x, hx⟩ := hsurj y
    refine ⟨x, ?_⟩
    show φ x ∈ Orb g y
    rw [hx]
    exact self_mem_orb g y
  have hPinv : ∀ z ∈ φ ⁻¹' Orb g y, f z ∈ φ ⁻¹' Orb g y := by
    intro z hz
    show φ (f z) ∈ Orb g y
    rw [hsemi z]
    exact orb_inv hg y _ hz
  obtain ⟨M, hMP, hMc, hMne, hMinv, hMmin⟩ := exists_min hPc hPne hPinv
  have horb : ∀ w ∈ M, Orb f w = M := fun w hw =>
    hMmin _ (orb_sub hMc hMinv hw) isClosed_closure ⟨w, self_mem_orb f w⟩ (orb_inv hf w)
  have himg : IsClosed (φ '' M) := (hMc.isCompact.image hφ).isClosed
  have himginv : ∀ z ∈ φ '' M, g z ∈ φ '' M := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨f w, hMinv w hw, hsemi w⟩
  obtain ⟨w0, hw0⟩ := hMne
  have h1 : Orb g (φ w0) ⊆ φ '' M := orb_sub himg himginv ⟨w0, hw0, rfl⟩
  have h2 : Orb g (φ w0) = Orb g y := hy (φ w0) (hMP hw0)
  have hyM : y ∈ φ '' M := h1 (h2 ▸ self_mem_orb g y)
  obtain ⟨x, hxM, hxy⟩ := hyM
  refine ⟨x, hxy, ?_, ?_⟩
  · intro z hz
    have hzM : z ∈ M := by
      rw [← horb x hxM]
      exact hz
    show Orb f z = Orb f x
    rw [horb z hzM, horb x hxM]
  · intro hcount
    obtain ⟨p, hpM, U, hU, hpU, hiso⟩ := exists_isolated hMc ⟨x, hxM⟩ (Set.to_countable M)
    have hit : ∀ w ∈ M, ∃ n : ℕ, f^[n] w = p := by
      intro w hw
      have hp : p ∈ closure (range fun n : ℕ => f^[n] w) := by
        have h : closure (range fun n : ℕ => f^[n] w) = M := horb w hw
        rw [h]
        exact hpM
      obtain ⟨_, hqU, n, rfl⟩ := mem_closure_iff.mp hp U hU hpU
      refine ⟨n, hiso _ ?_ hqU⟩
      have h : f^[n] w ∈ Orb f w := subset_closure ⟨n, rfl⟩
      rw [horb w hw] at h
      exact h
    obtain ⟨m, hm⟩ := hit (f p) (hMinv p hpM)
    have hper : f^[m + 1] p = p := by
      rw [Function.iterate_succ_apply]
      exact hm
    have hfin : (range fun n : ℕ => f^[n] p).Finite := by
      apply ((Finset.range (m + 1)).finite_toSet.image (fun n : ℕ => f^[n] p)).subset
      rintro _ ⟨n, rfl⟩
      refine ⟨n % (m + 1),
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos m))), ?_⟩
      exact Function.IsPeriodicPt.iterate_mod_apply hper n
    have hxr : x ∈ range fun n : ℕ => f^[n] p := by
      have hx' : x ∈ Orb f p := by
        rw [horb p hpM]
        exact hxM
      have hx2 : x ∈ closure (range fun n : ℕ => f^[n] p) := hx'
      rwa [hfin.isClosed.closure_eq] at hx2
    obtain ⟨i, rfl⟩ := hxr
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    show f^[m + 1] (f^[i] p) = f^[i] p
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]

end key

lemma cont_shiftOn {d : ℕ} {A : Type*} [TopologicalSpace A] (X : Set ((Fin d → ℤ) → A))
    (hX : ∀ v, MapsTo (shift v) X X) (v : Fin d → ℤ) : Continuous (shiftOn X hX v) := by
  have h : Continuous fun x : X => shift v (x : (Fin d → ℤ) → A) := by
    unfold shift
    exact continuous_pi fun p => by
      exact (continuous_apply (p + v)).comp continuous_subtype_val
  exact h.subtype_mk _

end OMA.S_arxiv_1809_03717

open OMA.S_arxiv_1809_03717

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03717.main := by
  intro d A B _ _ _ _ _ _ X Y hXc hYc hX hY φ hφ hsurj hsemi v y hy
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXc.isCompact
  obtain ⟨x, hx1, hx2, hx3⟩ := key (shiftOn X hX v) (shiftOn Y hY v) φ (cont_shiftOn X hX v)
    (cont_shiftOn Y hY v) hφ hsurj (hsemi v) y hy
  exact ⟨x, hx1, hx2, fun hc => hx3 hc.to_subtype⟩
