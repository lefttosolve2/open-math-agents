import OMAStatements.S_mo_105906
import Mathlib

/-!
The space is locally convex as a subspace of a product of copies of the complex plane. The unit
sequences are linearly independent and indexed by an infinite set, so the space is not finite
dimensional. A continuous positive homogeneous F would be below 1 on a neighbourhood of 0, which
contains every multiple of some unit sequence (a basic product neighbourhood restricts only finitely
many coordinates); homogeneity then makes F of that unit sequence zero. The shift is a continuous
linear automorphism with continuous inverse, and an eigenvector v would satisfy v(m) = z v(m+1) = 0
at the largest index m of its support.
-/

open OMA.S_mo_105906

theorem m105906_supp_shift (v : ℤ → ℂ) (hv : (Function.support v).Finite) (d : ℤ) :
    (Function.support (fun i => v (i + d))).Finite := by
  have : Function.support (fun i => v (i + d)) = (fun i => i + d) ⁻¹' Function.support v := rfl
  rw [this]
  exact hv.preimage (fun a _ b _ h => by simpa using h)

noncomputable def m105906_shiftL (d : ℤ) : V →ₗ[ℂ] V where
  toFun v := ⟨fun i => v.1 (i + d), m105906_supp_shift v.1 v.2 d⟩
  map_add' a b := by ext i; simp
  map_smul' c a := by ext i; simp

theorem m105906_shiftL_cont (d : ℤ) : Continuous (m105906_shiftL d) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply (i + d)).comp continuous_subtype_val

noncomputable def m105906_A : V ≃L[ℂ] V where
  toLinearMap := m105906_shiftL (-1)
  invFun := m105906_shiftL 1
  left_inv v := by ext i; simp [m105906_shiftL]
  right_inv v := by ext i; simp [m105906_shiftL]
  continuous_toFun := m105906_shiftL_cont (-1)
  continuous_invFun := m105906_shiftL_cont 1

noncomputable def m105906_e (k : ℤ) : V :=
  ⟨Pi.single k 1, by
    change (Function.support (Pi.single k (1 : ℂ))).Finite
    exact (Set.finite_singleton k).subset (Pi.support_single_subset)⟩

theorem OMA.solution : type_of% @OMA.S_mo_105906.main := by
  refine ⟨Topology.IsInducing.locallyConvexSpace
    (f := (sequenceSpace.subtype.restrictScalars ℝ)) Topology.IsInducing.subtypeVal, ?_, ?_, ?_⟩
  · intro hfin
    have hli : LinearIndependent ℂ m105906_e := by
      apply LinearIndependent.of_comp sequenceSpace.subtype
      exact Pi.linearIndependent_single_one ℤ ℂ
    have := hli.finite
    exact (Set.infinite_univ (α := ℤ)) (Set.toFinite _)
  · rintro ⟨F, hF, hpos, hhom⟩
    have hF0 : F 0 = 0 := by
      have := hhom 0 0
      simpa using this
    have hU : F ⁻¹' Set.Iio 1 ∈ nhds (0 : V) :=
      hF.continuousAt.preimage_mem_nhds (by rw [hF0]; exact Iio_mem_nhds one_pos)
    rw [mem_nhds_subtype] at hU
    obtain ⟨u, hu, hsub⟩ := hU
    rw [nhds_pi, Filter.mem_pi] at hu
    obtain ⟨I, hI, t, ht, hIt⟩ := hu
    obtain ⟨k, -, hk⟩ := ((Set.infinite_univ (α := ℤ)).diff hI).nonempty
    have hmem : ∀ c : ℂ, F (c • m105906_e k) < 1 := by
      intro c
      have : (c • m105906_e k : V) ∈ Subtype.val ⁻¹' u := by
        apply hIt
        intro i hi
        have hik : i ≠ k := fun h => hk (h ▸ hi)
        have : ((c • m105906_e k : V) : ℤ → ℂ) i = 0 := by
          simp [m105906_e, Pi.single_apply, hik]
        rw [this]
        exact mem_of_mem_nhds (ht i)
      exact hsub this
    have hek : m105906_e k ≠ 0 := by
      intro h
      have := congrArg (fun w : V => (w : ℤ → ℂ) k) h
      simp [m105906_e] at this
    have hFe := hpos _ hek
    have h2 := hmem ((2 / F (m105906_e k) : ℝ) : ℂ)
    rw [hhom, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hFe.ne'] at h2
    norm_num at h2
  · refine ⟨m105906_A, fun z v h => ?_⟩
    by_contra hv
    have hne : ∃ i, (v : ℤ → ℂ) i ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hv (Subtype.ext (funext hall))
    have hfin : (Function.support (v : ℤ → ℂ)).Finite := v.2
    obtain ⟨b, hb⟩ := hfin.bddAbove
    obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd ⟨b, fun z hz => hb hz⟩ hne
    have := congrArg (fun w : V => (w : ℤ → ℂ) (m + 1)) h
    simp only [m105906_A, m105906_shiftL] at this
    have hm1 : (v : ℤ → ℂ) (m + 1) = 0 := by
      by_contra h1
      have := hmax (m + 1) h1
      omega
    simp [hm1] at this
    exact hm this
