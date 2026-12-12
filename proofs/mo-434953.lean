import OMAStatements.S_mo_434953
import Mathlib

/-!
Each `AbGroup` is turned into a Mathlib `AddCommGroup` and each `AbHom` into an `AddMonoidHom`,
so that the chain-level identities follow from `map_sub`/`map_add` and `abel`.
Well-definedness: two decompositions differ by a vertical cycle `y₁ - y₂ - ∂τ`, on which
`Q = ι ∘ u`. The coboundary identities use the vertical cycle `s(∂w) - ∂τ` with `π τ = w`.
For an arbitrary lift `T`, the integer defect is additive on cycles, and composing it with the
cycle retraction gives the integral cochain `k` with `c - e = k ∘ ∂`.
The witness: all chain groups are `ℤ`, `∂₂ = id`, `∂₁ = 0`, projections and section are the
identity, `Q = P = x/2`, `u = e = id`; then `e(1) = 1` and `T₀(1) = 1/2 ∉ ℤ`.
-/

open OMA.S_mo_434953 in
theorem OMA.solution : type_of% @OMA.S_mo_434953.main := by
  let acg : ∀ G : AbGroup, AddCommGroup G.Carrier := fun G =>
    { @AddGroup.ofLeftAxioms G.Carrier ⟨G.add⟩ ⟨G.neg⟩ ⟨G.zero⟩ G.add_assoc G.zero_add
        G.add_left_neg with add_comm := G.add_comm }
  refine ⟨?_, ?_⟩
  · intro RI D
    let _ : AddCommGroup D.C2nM.Carrier := acg D.C2nM
    let _ : AddCommGroup D.C2n1M.Carrier := acg D.C2n1M
    let _ : AddCommGroup D.C2n2M.Carrier := acg D.C2n2M
    let _ : AddCommGroup D.C2nS.Carrier := acg D.C2nS
    let _ : AddCommGroup D.C2n1S.Carrier := acg D.C2n1S
    let _ : AddCommGroup D.C2n2S.Carrier := acg D.C2n2S
    let _ : AddCommGroup RI.R.Carrier := acg RI.R
    let d2M' : D.C2nM.Carrier →+ D.C2n1M.Carrier := AddMonoidHom.mk' D.d2M.toFun D.d2M.map_add
    let d1M' : D.C2n1M.Carrier →+ D.C2n2M.Carrier := AddMonoidHom.mk' D.d1M.toFun D.d1M.map_add
    let d2S' : D.C2nS.Carrier →+ D.C2n1S.Carrier := AddMonoidHom.mk' D.d2S.toFun D.d2S.map_add
    let d1S' : D.C2n1S.Carrier →+ D.C2n2S.Carrier := AddMonoidHom.mk' D.d1S.toFun D.d1S.map_add
    let p2 : D.C2nS.Carrier →+ D.C2nM.Carrier := AddMonoidHom.mk' D.pi2.toFun D.pi2.map_add
    let p1 : D.C2n1S.Carrier →+ D.C2n1M.Carrier := AddMonoidHom.mk' D.pi1.toFun D.pi1.map_add
    let Q' : D.C2n1S.Carrier →+ RI.R.Carrier := AddMonoidHom.mk' D.Q.toFun D.Q.map_add
    let P' : D.C2nM.Carrier →+ RI.R.Carrier := AddMonoidHom.mk' D.P.toFun D.P.map_add
    let U : D.C2n1S.Carrier →+ ℤ := AddMonoidHom.mk' D.u.toFun D.u.map_add
    let E : D.C2nM.Carrier →+ ℤ := AddMonoidHom.mk' D.e.toFun D.e.map_add
    let s' : D.C2n1M.Carrier →+ D.C2n1S.Carrier := AddMonoidHom.mk' D.s1.toFun D.s1.map_add
    let r' : D.C2n1M.Carrier →+ D.C2n1M.Carrier :=
      AddMonoidHom.mk' D.cycleRetract.toFun D.cycleRetract.map_add
    let ι' : ℤ →+ RI.R.Carrier := AddMonoidHom.mk' RI.iota.toFun RI.iota.map_add
    have dMsq : ∀ w, d1M' (d2M' w) = 0 := D.dM_sq
    have dSsq : ∀ τ, d1S' (d2S' τ) = 0 := D.dS_sq
    have pc2 : ∀ τ, p1 (d2S' τ) = d2M' (p2 τ) := D.pi_comm2
    have dQ : ∀ τ, Q' (d2S' τ) = P' (p2 τ) := D.dQ_eq_piP
    have du : ∀ τ, U (d2S' τ) = E (p2 τ) := D.du_eq_pie
    have fn : ∀ v, d1S' v = 0 → p1 v = 0 → Q' v = ι' (U v) := D.fiber_norm
    have ps : ∀ x, p1 (s' x) = x := D.pi1_s1
    have sc : ∀ z, d1M' z = 0 → d1S' (s' z) = 0 := D.s1_cycle
    have rc : ∀ x, d1M' (r' x) = 0 := D.retract_cycle
    have ri : ∀ z, d1M' z = 0 → r' z = z := D.retract_id_on_cycle
    have wd : ∀ y1 y2 w1 w2, d1S' y1 = 0 → d1S' y2 = 0 → p1 y1 + d2M' w1 = p1 y2 + d2M' w2 →
        ∃ k : ℤ, (Q' y1 + P' w1) - (Q' y2 + P' w2) = ι' k := by
      intro y1 y2 w1 w2 h1 h2 heq
      obtain ⟨τ, hτ⟩ := D.pi2_surj (w2 - w1)
      change p2 τ = w2 - w1 at hτ
      have hc : d1S' (y1 - y2 - d2S' τ) = 0 := by
        simp only [map_sub, h1, h2, dSsq, sub_self]
      have hv : p1 (y1 - y2 - d2S' τ) = 0 := by
        rw [map_sub, map_sub, pc2, hτ, map_sub]
        calc _ = (p1 y1 + d2M' w1) - (p1 y2 + d2M' w2) := by abel
          _ = 0 := by rw [heq, sub_self]
      refine ⟨U (y1 - y2 - d2S' τ), ?_⟩
      rw [← fn _ hc hv, map_sub, map_sub, dQ, hτ, map_sub]
      abel
    have key : ∀ w, Q' (s' (d2M' w)) = ι' (U (s' (d2M' w))) - ι' (E w) + P' w := by
      intro w
      obtain ⟨τ, hτ⟩ := D.pi2_surj w
      change p2 τ = w at hτ
      have hc : d1S' (s' (d2M' w) - d2S' τ) = 0 := by
        rw [map_sub, sc _ (dMsq w), dSsq, sub_self]
      have hv : p1 (s' (d2M' w) - d2S' τ) = 0 := by
        rw [map_sub, ps, pc2, hτ, sub_self]
      have hf := fn _ hc hv
      rw [map_sub, map_sub, map_sub, dQ, du, hτ] at hf
      rw [← hf]
      abel
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro z hz
      exact ⟨D.s1.toFun z, D.C2nM.zero, D.s1_cycle z hz, by
        change z = p1 (s' z) + d2M' 0
        rw [map_zero, ps, add_zero]⟩
    · intro z y1 y2 w1 w2 h1 h2 hz1 hz2
      exact wd y1 y2 w1 w2 h1 h2 (hz1.symm.trans hz2)
    · intro z y w hz hy hzw
      change d1M' z = 0 at hz
      obtain ⟨k, hk⟩ := wd (s' z) y 0 w (sc z hz) hy (by rw [map_zero, add_zero, ps]; exact hzw)
      refine ⟨k - U (s' z), ?_⟩
      change Q' (s' z) - ι' (U (s' z)) - (Q' y + P' w) = ι' (k - U (s' z))
      rw [map_sub, ← hk, map_zero]
      abel
    · intro w
      change Q' (s' (d2M' w)) - ι' (U (s' (d2M' w))) = P' w - ι' (E w)
      rw [key]
      abel
    · intro z y w hz hy hzw
      change d1M' z = 0 at hz
      obtain ⟨k, hk⟩ := wd (s' z) y 0 w (sc z hz) hy (by rw [map_zero, add_zero, ps]; exact hzw)
      refine ⟨k, ?_⟩
      change Q' (s' z) - (Q' y + P' w) = ι' k
      rw [← hk, map_zero]
      abel
    · intro w
      change Q' (s' (d2M' w)) = P' w - ι' (E w - U (s' (d2M' w)))
      rw [key, map_sub]
      abel
    · refine ⟨⟨fun x => (-(U (s' x)) : ℤ), fun x y => ?_⟩, fun w => ?_⟩
      · change -(U (s' (x + y))) = -(U (s' x)) + -(U (s' y))
        rw [map_add, map_add, neg_add]
      · change (E w - U (s' (d2M' w))) - E w = -(U (s' (d2M' w)))
        ring
    · intro T c diffInt hT hδ
      let T' : D.C2n1M.Carrier →+ RI.R.Carrier := AddMonoidHom.mk' T.toFun T.map_add
      let C' : D.C2nM.Carrier →+ ℤ := AddMonoidHom.mk' c.toFun c.map_add
      have hT' : ∀ z, d1M' z = 0 → T' z - (Q' (s' z) - ι' (U (s' z))) = ι' (diffInt z) := hT
      have hδ' : ∀ w, T' (d2M' w) = P' w - ι' (C' w) := hδ
      have addcyc : ∀ z1 z2, d1M' z1 = 0 → d1M' z2 = 0 →
          diffInt (z1 + z2) = diffInt z1 + diffInt z2 := by
        intro z1 z2 h1 h2
        apply RI.iota_inj
        have e1 := hT' z1 h1
        have e2 := hT' z2 h2
        have e3 := hT' (z1 + z2) (by rw [map_add, h1, h2, add_zero])
        change ι' (diffInt (z1 + z2)) = ι' (diffInt z1 + diffInt z2)
        rw [map_add, ← e1, ← e2, ← e3]
        simp only [map_add]
        abel
      refine ⟨⟨fun x => (-(diffInt (r' x)) : ℤ), fun x y => ?_⟩, fun w => ?_⟩
      · change -(diffInt (r' (x + y))) = -(diffInt (r' x)) + -(diffInt (r' y))
        rw [map_add, addcyc _ _ (rc x) (rc y), neg_add]
      · change C' w - E w = -(diffInt (r' (d2M' w)))
        rw [ri _ (dMsq w)]
        apply RI.iota_inj
        have e1 := hT' (d2M' w) (dMsq w)
        rw [hδ', key] at e1
        change ι' (C' w - E w) = ι' (-(diffInt (d2M' w)))
        rw [map_neg, ← e1, map_sub]
        abel
  · let ratG : AbGroup :=
      { Carrier := ℚ, zero := 0, add := (· + ·), neg := (- ·),
        add_assoc := add_assoc, add_comm := add_comm, zero_add := zero_add,
        add_left_neg := neg_add_cancel }
    let io : AbHom intGroup ratG := ⟨fun (n : ℤ) => (n : ℚ), fun (x y : ℤ) => by
      change (((x + y : ℤ)) : ℚ) = (x : ℚ) + (y : ℚ)
      exact Int.cast_add x y⟩
    let RI : RealWithInt := ⟨ratG, io, fun (_ _ : ℤ) h => Int.cast_injective (α := ℚ) h⟩
    let qh : AbHom intGroup ratG := ⟨fun (y : ℤ) => (y : ℚ) / 2, fun (x y : ℤ) => by
      change (((x + y : ℤ)) : ℚ) / 2 = (x : ℚ) / 2 + (y : ℚ) / 2
      rw [Int.cast_add]
      ring⟩
    let idh : AbHom intGroup intGroup := ⟨fun x => x, fun _ _ => rfl⟩
    let zh : AbHom intGroup intGroup := ⟨fun _ => (0 : ℤ), fun _ _ => rfl⟩
    let D : SphereBundleData RI :=
      { C2nM := intGroup, C2n1M := intGroup, C2n2M := intGroup,
        d2M := idh, d1M := zh, dM_sq := fun _ => rfl,
        C2nS := intGroup, C2n1S := intGroup, C2n2S := intGroup,
        d2S := idh, d1S := zh, dS_sq := fun _ => rfl,
        pi2 := idh, pi1 := idh, pi0 := idh,
        pi_comm2 := fun _ => rfl, pi_comm1 := fun _ => rfl,
        Q := qh, P := qh, dQ_eq_piP := fun _ => rfl,
        u := idh, e := idh, du_eq_pie := fun _ => rfl,
        fiber_norm := fun v _ hv => by
          change v = 0 at hv
          subst hv
          show ((0 : ℤ) : ℚ) / 2 = ((0 : ℤ) : ℚ)
          simp
        s1 := idh, pi1_s1 := fun _ => rfl, s1_cycle := fun _ _ => rfl,
        pi2_surj := fun w => ⟨w, rfl⟩,
        cycleRetract := idh, retract_cycle := fun _ => rfl,
        retract_id_on_cycle := fun _ _ => rfl }
    refine ⟨RI, D, (1 : ℤ), (1 : ℤ), ?_, rfl, ?_⟩
    · show (1 : ℤ) ≠ 0
      decide
    · rintro ⟨k, hk⟩
      change ((1 : ℤ) : ℚ) / 2 + -0 = (k : ℚ) at hk
      push_cast at hk
      have h2 : (2 * k : ℚ) = 1 := by linarith
      have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
      omega
