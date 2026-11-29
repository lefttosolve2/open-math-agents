import OMAReductions.R_Erdos386_erdos_386_R1

-- Credit: @Oceanswave
/-! Squarefree product-reconstruction and symmetry bridge (`Erdos386.erdos_386.R1.H1`). -/

open Nat Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos386_erdos_386_R1.H1 := by
  intro h2
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, k, hk2, h2kn, p, q, hpq, hsqf, hpf⟩ := h2 N
  refine ⟨n, hnN, k, hk2, by omega, p, q, ?_⟩
  have hprod_pf : ∏ r ∈ (n.choose k).primeFactors, r = n.choose k :=
    Nat.prod_primeFactors_of_squarefree hsqf
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOf_prime).injective
  rw [← hprod_pf, hpf, Finset.prod_image (fun x _ y _ hxy => hinj hxy)]
