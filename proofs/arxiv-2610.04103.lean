import OMAStatements.S_arxiv_2610_04103

namespace OMA.S_arxiv_2610_04103

open Complex

theorem lift_exp_conditions {z s : ℂ} (h : exp z * (1 - exp (-s)) = 1) :
    exp z ≠ 0 ∧ exp z ≠ 1 ∧
      exp (ipi - z + s) = 1 / (1 - exp z) ∧ exp (-s) = 1 - 1 / exp z := by
  have hz := exp_ne_zero z
  have hmul : exp z * exp (-s) = exp z - 1 := by
    linear_combination -h
  have hz₁ : exp z ≠ 1 := by
    intro he
    exact mul_ne_zero hz (exp_ne_zero (-s)) (hmul.trans (sub_eq_zero.mpr he))
  refine ⟨hz, hz₁, ?_, ?_⟩
  · have hden : 1 - exp z = -(exp z * exp (-s)) := by rw [hmul, neg_sub]
    apply (eq_div_iff (sub_ne_zero.mpr hz₁.symm)).2
    rw [hden, exp_add, exp_sub, ipi, exp_pi_mul_I, exp_neg]
    field_simp [hz, exp_ne_zero s]
  · have hquot : 1 - exp (-s) = 1 / exp z :=
      (eq_div_iff hz).2 ((mul_comm _ _).trans h)
    rw [← hquot, sub_sub_cancel]

theorem lift_linear_sum {n : ℕ} (G H J : Vec n →ₗ[ℂ] Vec n) (Z S : Vec n) :
    G Z + H ((fun _ => ipi) - Z + S) + J (-S) =
      ipi • H (fun _ => 1) + ((G - H) Z - (J - H) S) := by
  have hc : (fun _ : Fin (n + 1) => ipi) = ipi • (fun _ => (1 : ℂ)) := by
    funext i
    simp [Pi.smul_apply]
  rw [hc]
  simp only [map_add, map_sub, map_smul, map_neg, LinearMap.sub_apply]
  abel

end OMA.S_arxiv_2610_04103

open OMA.S_arxiv_2610_04103

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04103.main := by
  intro n F _ _ G H J Φ κ u p₀ r₀ q r A B e η a b hp hq
  let L := A.coprod (-B)
  have hL (Z S : Vec n) : L (Z, S) = A Z - B S := by
    simp [L, LinearMap.coprod_apply, sub_eq_add_neg]
  have horigin : L (a, b) = ipi • η + u • e := by
    rw [hL, ← hp, ← hq]
    change A (ipi • (fun i => (p₀ i : ℂ)) + u • (fun i => (q i : ℂ))) -
      B (ipi • (fun i => (r₀ i : ℂ)) + u • (fun i => (r i : ℂ))) = _
    simp only [map_add, map_smul, smul_sub]
    abel
  have htarget : ipi • H (fun _ => 1) + L (a, b) =
      ipi • (fun i => (κ i : ℂ)) + u • e := by
    rw [horigin]
    change _ + (ipi • ((fun i => (κ i : ℂ)) - H (fun _ => 1)) + _) = _
    rw [smul_sub]
    abel
  have hgluing (Z S : Vec n) :
      G Z + H ((fun _ => ipi) - Z + S) + J (-S) = ipi • (fun i => (κ i : ℂ)) + u • e ↔
        L (Z, S) = L (a, b) := by
    rw [lift_linear_sum, ← hL, ← htarget]
    exact ⟨add_left_cancel, congrArg (fun v => ipi • H (fun _ => 1) + v)⟩
  have hker (w : homogeneous G H J) : L w.val = 0 :=
    LinearMap.mem_ker.mp w.property
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    let Z := a + (Φ x).val.1
    let S := b + (Φ x).val.2
    change ∀ i, Complex.exp (Z i) * (1 - Complex.exp (-(S i))) = 1 at hx
    refine ⟨?_, ?_, ?_⟩
    · change Z + ((fun _ => ipi) - Z + S) + (-S) = (fun _ => ipi)
      abel
    · apply (hgluing Z S).2
      change L ((a, b) + (Φ x).val) = L (a, b)
      rw [map_add, hker, add_zero]
    · intro i
      exact lift_exp_conditions (hx i)
  · intro x _ y _ hxy
    apply Φ.injective
    apply Subtype.ext
    apply Prod.ext
    · apply add_left_cancel (a := a)
      exact congrArg Prod.fst hxy
    · apply add_left_cancel (a := b)
      exact neg_injective (congrArg (fun v : Vec n × Vec n × Vec n => v.2.2) hxy)
  · rintro ⟨Z, T, W⟩ ⟨hsum, hlinear, hexp⟩
    let S := -W
    have hneg : -S = W := neg_neg W
    have hmid : T = (fun _ => ipi) - Z + S := by
      change Z + T + W = (fun _ => ipi) at hsum
      unfold S
      rw [← hsum]
      abel
    have hlinear' : L (Z, S) = L (a, b) := by
      apply (hgluing Z S).1
      rw [← hmid, hneg]
      exact hlinear
    let w : homogeneous G H J :=
      ⟨(Z, S) - (a, b), LinearMap.mem_ker.mpr (show L ((Z, S) - (a, b)) = 0 by
        rw [map_sub, hlinear', sub_self])⟩
    have hw : (Φ (Φ.symm w)).val = (Z, S) - (a, b) := by
      rw [Φ.apply_symm_apply]
    have hZ : a + (Φ (Φ.symm w)).val.1 = Z := by
      rw [hw]
      change a + (Z - a) = Z
      abel
    have hS : b + (Φ (Φ.symm w)).val.2 = S := by
      rw [hw]
      change b + (S - b) = S
      abel
    refine ⟨Φ.symm w, ?_, ?_⟩
    · change ∀ i, Complex.exp ((a + (Φ (Φ.symm w)).val.1) i) *
        (1 - Complex.exp (-((b + (Φ (Φ.symm w)).val.2) i))) = 1
      rw [hZ, hS]
      intro i
      have hthird : Complex.exp (W i) = 1 - 1 / Complex.exp (Z i) := (hexp i).2.2.2
      change Complex.exp (Z i) * (1 - Complex.exp ((-S) i)) = 1
      rw [hneg, hthird, sub_sub_cancel]
      exact mul_one_div_cancel (Complex.exp_ne_zero (Z i))
    · change liftTriple (a + (Φ (Φ.symm w)).val.1) (b + (Φ (Φ.symm w)).val.2) = (Z, T, W)
      rw [hZ, hS]
      change (Z, (fun _ => ipi) - Z + S, -S) = (Z, T, W)
      rw [← hmid, hneg]
