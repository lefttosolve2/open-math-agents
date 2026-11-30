import OMAReductions.R_Erdos668_erdos_668_parts_i_R1_H2_R1

open Filter
open scoped EuclideanGeometry Classical

noncomputable def phi668 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1, p.2]
def psi668 (z : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (z 0, z 1)

theorem psi_phi668 (p : ℝ × ℝ) : psi668 (phi668 p) = p := by
  simp [psi668, phi668]

theorem phi_psi668 (z : EuclideanSpace ℝ (Fin 2)) : phi668 (psi668 z) = z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [psi668, phi668]

theorem phi668_inj : Function.Injective phi668 := fun p q h => by
  rw [← psi_phi668 p, ← psi_phi668 q, h]

theorem psi668_inj : Function.Injective psi668 := fun z w h => by
  rw [← phi_psi668 z, ← phi_psi668 w, h]

theorem dist668 (z w : EuclideanSpace ℝ (Fin 2)) :
    dist z w ^ 2 = ((psi668 z).1 - (psi668 w).1) ^ 2 + ((psi668 z).2 - (psi668 w).2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]
  simp [psi668]

theorem count668 (S : Finset (ℝ × ℝ)) :
    ((S ×ˢ S).filter (fun pq => (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2 = 1)).card =
      ((S.image phi668).offDiag.filter (fun p => dist p.1 p.2 = 1)).card := by
  apply Finset.card_nbij' (fun pq => (phi668 pq.1, phi668 pq.2)) (fun zw => (psi668 zw.1, psi668 zw.2))
  · intro pq hpq
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hpq ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpq
    refine ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2, ?_⟩, ?_⟩
    · intro he
      have := phi668_inj he
      rw [this] at h3
      simp at h3
    · have hd := dist668 (phi668 pq.1) (phi668 pq.2)
      rw [psi_phi668, psi_phi668, h3] at hd
      have h0 : 0 ≤ dist (phi668 pq.1) (phi668 pq.2) := dist_nonneg
      nlinarith
  · rintro ⟨z, w⟩ hzw
    simp only [Finset.coe_filter, Finset.mem_offDiag, Finset.mem_image, Set.mem_setOf_eq] at hzw ⊢
    obtain ⟨⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, -⟩, hd1⟩ := hzw
    refine ⟨Finset.mem_product.mpr ⟨by rw [psi_phi668]; exact hp, by rw [psi_phi668]; exact hq⟩, ?_⟩
    have hd := dist668 (phi668 p) (phi668 q)
    rw [hd1] at hd
    try simp only at hd ⊢
    linarith
  · intro pq _
    simp [psi_phi668]
  · intro zw _
    simp [phi_psi668]

theorem OMA.solution : OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos668_erdos_668_parts_i_R1_H2_R1.H1
  intro hH m
  obtain ⟨N, hN⟩ := hH m
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨A, hA, hiso⟩ := hN n hn
  refine ⟨fun i => (A i).image phi668, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ phi668_inj]; exact (hA i).1
  · have h0 : phi668 ((0 : ℝ), (0 : ℝ)) = 0 := by
      apply PiLp.ext; intro k; fin_cases k <;> simp [phi668]
    rw [← h0]; exact Finset.mem_image_of_mem _ (hA i).2.1
  · intro B hB
    have hB' : (B.image psi668).card = n := by
      rw [Finset.card_image_of_injective _ psi668_inj]; exact hB
    have hBB : (B.image psi668).image phi668 = B := by
      rw [Finset.image_image]
      have : phi668 ∘ psi668 = id := funext phi_psi668
      rw [this, Finset.image_id]
    have := (hA i).2.2 (B.image psi668) hB'
    rw [count668, count668, hBB] at this
    exact this
  · intro i j hij ⟨f, hf⟩
    apply hiso i j hij
    refine ⟨fun p => psi668 (f (phi668 p)), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      have : f (phi668 p) ∈ (((A j).image phi668 : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [← hf]; exact ⟨phi668 p, by simp only [Finset.coe_image]; exact ⟨p, hp, rfl⟩, rfl⟩
      simp only [Finset.coe_image] at this
      obtain ⟨q, hq, hqe⟩ := this
      simp only
      rw [← hqe, psi_phi668]
      exact hq
    · intro p _ q _ hpq
      exact phi668_inj (f.injective (psi668_inj hpq))
    · intro q hq
      have : phi668 q ∈ f '' (((A i).image phi668 : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [hf]; simp only [Finset.coe_image]; exact ⟨q, hq, rfl⟩
      obtain ⟨z, hz, hzq⟩ := this
      simp only [Finset.coe_image] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact ⟨p, hp, by simp only; rw [hzq, psi_phi668]⟩
    · intro p _ q _
      have h1 := dist668 (f (phi668 p)) (f (phi668 q))
      have h2 := dist668 (phi668 p) (phi668 q)
      rw [f.dist_eq, h2, psi_phi668, psi_phi668] at h1
      exact h1.symm
