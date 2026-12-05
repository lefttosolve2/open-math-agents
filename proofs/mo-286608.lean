import OMAStatements.S_mo_286608

open OMA.S_mo_286608
open scoped BigOperators

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_286608.main := by
  intro n A hA t ht
  let E := Fin (n + 1) → ℂ
  let IsVec (x : E) := A *ᵥ x = (t : ℂ) • x
  have hsmul (a : ℂ) {v : E} (hv : IsVec v) : IsVec (a • v) := by
    dsimp [IsVec] at hv ⊢
    rw [mulVec_smul, hv, smul_comm]
  have hsub {v w : E} (hv : IsVec v) (hw : IsVec w) : IsVec (v - w) := by
    dsimp [IsVec] at hv hw ⊢
    rw [mulVec_sub, hv, hw, smul_sub]
  change (∀ v : E, v ≠ 0 → IsVec v → Flat v) ↔ _
  constructor
  · intro allFlat
    have hcoord {w : E} (hw : IsVec w) (h0 : w 0 = 0) : w = 0 := by
      by_contra hn
      apply hn
      funext i
      change w i = (0 : ℂ)
      simpa [h0] using allFlat w hn hw i 0
    have heig : t ∈ Set.range hA.eigenvalues := ht.elim And.left And.left
    obtain ⟨j, rfl⟩ := heig
    let u : E := hA.eigenvectorBasis j
    have hu : IsVec u := by
      simpa [IsVec, u, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j
    have hun : u ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero j)
    have hu0 : u 0 ≠ 0 := fun h => hun (hcoord hu h)
    let v : E := (u 0)⁻¹ • u
    have hv : IsVec v := hsmul _ hu
    have hv0 : v 0 = 1 := by
      change (u 0)⁻¹ * u 0 = 1
      exact inv_mul_cancel₀ hu0
    have hvn : v ≠ 0 := by
      intro h
      exact zero_ne_one ((congrFun h 0).symm.trans hv0)
    refine ⟨v, hv, hv0, fun i => ?_, fun w hw hw0 => ?_⟩
    · simpa [hv0] using allFlat v hvn hv i 0
    · apply sub_eq_zero.mp
      apply hcoord (hsub hw hv)
      change w 0 - v 0 = 0
      rw [hw0, hv0, sub_self]
  · rintro ⟨v, hv, hv0, huv, uniq⟩ w _ hw i j
    have heq : w = w 0 • v := by
      let u : E := w - w 0 • v
      have hu : IsVec u := hsub hw (hsmul (w 0) hv)
      have hu0 : u 0 = 0 := by
        change w 0 - w 0 * v 0 = 0
        rw [hv0, mul_one, sub_self]
      have hadd : IsVec (v + u) := by
        dsimp [IsVec] at hv hu ⊢
        rw [mulVec_add, hv, hu, smul_add]
      have h := uniq (v + u) hadd (show v 0 + u 0 = 1 by rw [hu0, hv0, add_zero])
      have hz : u = 0 := add_left_cancel (h.trans (add_zero v).symm)
      exact sub_eq_zero.mp hz
    have heq_i (a : Fin (n + 1)) : w a = w 0 * v a := by
      conv_lhs => rw [heq]
      rfl
    rw [heq_i i, heq_i j, norm_mul, norm_mul, huv i, huv j]
