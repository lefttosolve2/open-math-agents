import OMAStatements.S_mo_187065
import Mathlib

open Set MeasureTheory
open OMA.S_mo_187065

private theorem rectHull (m : ℕ) :
    Icc (0 : ℝ) m ×ˢ Icc (0 : ℝ) 1 =
      convexHull ℝ (lattice '' (↑({(0,0), ((m : ℤ),0), ((m : ℤ),1), (0,1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := by
  let A : Finset (ℤ × ℤ) := {(0,0), ((m : ℤ),0), ((m : ℤ),1), (0,1)}
  let H := convexHull ℝ (lattice '' (↑A : Set (ℤ × ℤ)))
  change _ = H
  have hc := convex_convexHull ℝ (lattice '' (↑A : Set (ℤ × ℤ)))
  have corners (z : ℤ × ℤ) (hz : z ∈ A) : lattice z ∈ H :=
    subset_convexHull ℝ _ ⟨z, hz, rfl⟩
  have h00 : ((0,0) : Plane) ∈ H := by simpa [lattice] using corners (0,0) (by simp [A])
  have hm0 : ((m,0) : Plane) ∈ H := by simpa [lattice] using corners ((m : ℤ),0) (by simp [A])
  have hm1 : ((m,1) : Plane) ∈ H := by simpa [lattice] using corners ((m : ℤ),1) (by simp [A])
  have h01 : ((0,1) : Plane) ∈ H := by simpa [lattice] using corners (0,1) (by simp [A])
  apply Subset.antisymm
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    have vertical (u : ℝ) (h0 : (u,0) ∈ H) (h1 : (u,1) ∈ H) : (u,y) ∈ H := by
      convert hc h0 h1 (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel 1 y) using 1 <;>
        ext <;> simp <;> ring
    have h0 := vertical 0 h00 h01
    have hm := vertical m hm0 hm1
    by_cases he : m = 0
    · have : x = 0 := le_antisymm (by simpa [he] using hx.2) hx.1
      simpa [this] using h0
    · have hp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero he
      have hs : x / (m : ℝ) ≤ 1 := (div_le_one hp).2 hx.2
      convert hc h0 hm (sub_nonneg.mpr hs) (div_nonneg hx.1 hp.le) (sub_add_cancel 1 (x / m)) using 1 <;>
        ext <;> simp [div_mul_cancel₀ _ hp.ne'] <;> ring
  · apply convexHull_min _ ((convex_Icc _ _).prod (convex_Icc _ _))
    rintro _ ⟨z,hz,rfl⟩
    simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [lattice, Set.mem_Icc]

theorem OMA.solution : type_of% @OMA.S_mo_187065.main := by
  constructor
  · intro P _
    have hi : (0 : ℤ) ≤ i P := Int.natCast_nonneg _
    have hv : (0 : ℤ) ≤ v P := Int.natCast_nonneg _
    have hm := mul_nonneg hv hi
    constructor
    · constructor
      · intro h
        unfold invariant at h
        have : (i P : ℤ) = 0 := by nlinarith
        exact_mod_cast this
      · intro h
        simp [invariant, h]
    · unfold invariant
      nlinarith
  · intro N
    let m := N + 1
    let P : Set Plane := Icc (0 : ℝ) m ×ˢ Icc (0 : ℝ) 1
    have hp : (0 : ℝ) < m := by positivity
    have hInt : interior P = Ioo (0 : ℝ) m ×ˢ Ioo (0 : ℝ) 1 := by
      rw [show P = Icc (0 : ℝ) m ×ˢ Icc (0 : ℝ) 1 by rfl]
      rw [interior_prod_eq, interior_Icc, interior_Icc]
    have hNo : lattice ⁻¹' interior P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      rw [mem_preimage, hInt] at hz
      have h0r : (0 : ℝ) < (z.2 : ℝ) := by simpa [lattice] using hz.2.1
      have h0 : (0 : ℤ) < z.2 := by exact_mod_cast h0r
      have h1r : (z.2 : ℝ) < 1 := by simpa [lattice] using hz.2.2
      have h1 : z.2 < 1 := by exact_mod_cast h1r
      omega
    have hi : i P = 0 := by simp [i, hNo]
    have hclosed : IsClosed P := isClosed_Icc.prod isClosed_Icc
    have hf : lattice ⁻¹' frontier P ⊆ Icc (0 : ℤ) (m : ℤ) ×ˢ Icc (0 : ℤ) 1 := by
      intro z hz
      have h := (frontier_subset_closure hz : lattice z ∈ closure P)
      rw [hclosed.closure_eq] at h
      have hleft : (0 : ℝ) ≤ (z.1 : ℝ) := by simpa [lattice] using h.1.1
      have hright : (z.1 : ℝ) ≤ (m : ℝ) := by simpa [lattice] using h.1.2
      have hbot : (0 : ℝ) ≤ (z.2 : ℝ) := by simpa [lattice] using h.2.1
      have htop : (z.2 : ℝ) ≤ 1 := by simpa [lattice] using h.2.2
      exact ⟨⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩,
        ⟨by exact_mod_cast hbot, by exact_mod_cast htop⟩⟩
    have hfin : (lattice ⁻¹' frontier P).Finite := ((finite_Icc _ _).prod (finite_Icc _ _)).subset hf
    refine ⟨P, ⟨?_, _, rectHull m⟩, by simp [invariant, hi], ?_, ?_⟩
    · rw [hInt]
      exact ⟨(m / 2, 1 / 2), ⟨by linarith, by linarith⟩, by norm_num⟩
    · let f : ℕ → ℤ × ℤ := fun k => (k, 0)
      have hsub : f '' (↑(Finset.range N) : Set ℕ) ⊆ lattice ⁻¹' frontier P := by
        rintro _ ⟨k,hk,rfl⟩
        have hk' : k < N := Finset.mem_range.mp hk
        have hk'' : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
        change lattice (f k) ∈ frontier P
        rw [frontier, hclosed.closure_eq, hInt]
        exact ⟨⟨⟨by simp [f, lattice], by simpa [f,lattice] using hk''⟩, by simp [f,lattice]⟩,
          by simp [f,lattice, Set.mem_prod]⟩
      have hinj : Function.Injective f := by
        intro a b h
        have hh := congrArg Prod.fst h
        simpa [f] using hh
      have hh := Set.ncard_le_ncard hsub hfin
      rwa [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range] at hh
    · change (N : ENNReal) ≤ volume (Icc (0 : ℝ) m ×ˢ Icc (0 : ℝ) 1)
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      simp
      exact_mod_cast (show N ≤ m by omega)
