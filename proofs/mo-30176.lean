import OMAStatements.S_mo_30176
import Mathlib

/-!
Counterexample: L = ℚ (abelian, bracket zero) with B x y = x * y. In a finite-dimensional
algebra U the element u = i 1 is integral, killed by a monic polynomial p. Pick q with
p.eval q ≠ 0 and the test map f x = q * x into ℚ: the induced g : U →ₐ ℚ sends u to q,
so 0 = g (aeval u p) = p.eval q, a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_30176.main) := by
  intro h
  let _ : LieRing ℚ := LieRing.ofAssociativeRing
  have hbr : ∀ x y : ℚ, ⁅x, y⁆ = 0 := fun x y => by
    show x * y - y * x = 0
    rw [mul_comm, sub_self]
  obtain ⟨U, _, _, _, i, -, huniv⟩ := h ℚ (LinearMap.mul ℚ ℚ) (fun x y => by simp [mul_comm])
    (fun x hx => by simpa using hx 1) (fun x y z => by simp [hbr])
  obtain ⟨p, hpm, hp⟩ := IsIntegral.of_finite ℚ (i 1)
  have hp0 : p ≠ 0 := hpm.ne_zero
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  have hq' : p.eval q ≠ 0 := fun h0 =>
    hq (by rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]; exact h0)
  obtain ⟨g, hg, -⟩ := huniv ℚ (q • LinearMap.id)
    (fun x y => by rw [hbr, map_zero, mul_comm, sub_self])
  apply hq'
  have h1 : g (i 1) = q := by rw [hg]; simp
  have h2 : g (Polynomial.aeval (i 1) p) = 0 := by rw [Polynomial.aeval_def, hp, map_zero]
  rw [← Polynomial.aeval_algHom_apply g, h1] at h2
  simpa using h2
