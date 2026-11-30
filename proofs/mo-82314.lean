import OMAStatements.S_mo_82314

/-!
# Disproof of `mo-82314`: Non-coherence of `ℤ[P_ℚ]` for the 3D square-pyramid cone

Take `G = ℤ³` and `P = ⟨e₀, e₁, e₂, e₃⟩` with `e₀ = (1, 0, 0)`, `e₁ = (0, 1, 0)`,
`e₂ = (0, 0, 1)`, and `e₃ = (1, 1, -1)` (the square-pyramid cone `x y = z w`).
Then `P` is finitely generated, generates `G`, and is sharp (detected by `2 u + 2 v + w`).
Under the injective additive map `Ψ : ℚ ⊗_ℤ ℤ³ →+ ℚ³`, every `v ∈ rationalCone P` satisfies
`u ≥ 0`, `v ≥ 0`, `u + w ≥ 0`, `v + w ≥ 0`.

For the 2-entry row `r = [x, -z]` (with `x = single (1 ⊗ e₀) 1`, `z = single (1 ⊗ e₂) 1`),
every `w = (f, g) ∈ (row r).ker` satisfies `x f = z g`, forcing every exponent `m ∈ supp f`
to satisfy `m₁ + m₂ ≥ 1`. Meanwhile, for every `k : ℕ`, with `t_k = 1 / (k + 2)`,
`m_k = (0, t_k, 1 - t_k)` and `n_k = (1, t_k, -t_k)` lie in `rationalCone P` and satisfy
`m_k + (1, 0, 0) = n_k + (0, 0, 1)`, giving `(single m_k 1, single n_k 1) ∈ (row r).ker`.
Each `m_k` is irreducible in the monoid ideal `{m ∈ P_ℚ | m₁ + m₂ ≥ 1}`: if `q + m = m_k`
with `q ∈ P_ℚ` and `m₁ + m₂ ≥ 1`, then `q₀ = 0`, whence `q₂ ≥ 0`, `q₁ ≥ 0`, and
`q₁ + q₂ ≤ 0`, so `q = 0` and `m = m_k`. Thus `(row r).ker` cannot be finitely generated.
-/

namespace OMA.Mo82314Disproof

open OMA.S_mo_82314
open scoped Classical

private abbrev G := Fin 3 → ℤ

private def e0 : G := ![1, 0, 0]
private def e1 : G := ![0, 1, 0]
private def e2 : G := ![0, 0, 1]
private def e3 : G := ![1, 1, -1]

private def P : AddSubmonoid G :=
  AddSubmonoid.closure {e0, e1, e2, e3}

private lemma mem_P_e0 : e0 ∈ P := AddSubmonoid.subset_closure (by simp)
private lemma mem_P_e1 : e1 ∈ P := AddSubmonoid.subset_closure (by simp)
private lemma mem_P_e2 : e2 ∈ P := AddSubmonoid.subset_closure (by simp)
private lemma mem_P_e3 : e3 ∈ P := AddSubmonoid.subset_closure (by simp)

private lemma P_fg : P.FG := by
  refine ⟨{e0, e1, e2, e3}, ?_⟩
  simp [P]

private lemma vec_decomp (x : G) : x = x 0 • e0 + x 1 • e1 + x 2 • e2 := by
  ext i
  fin_cases i <;> simp [e0, e1, e2]

private lemma P_gen : AddSubgroup.closure (P : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [vec_decomp x]
  refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_
  · exact zsmul_mem (AddSubgroup.subset_closure mem_P_e0) _
  · exact zsmul_mem (AddSubgroup.subset_closure mem_P_e1) _
  · exact zsmul_mem (AddSubgroup.subset_closure mem_P_e2) _

private def weight (x : G) : ℤ := 2 * x 0 + 2 * x 1 + x 2

private lemma weight_pos_of_mem_P {x : G} (hx : x ∈ P) :
    0 ≤ weight x ∧ (weight x = 0 → x = 0) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl | rfl <;> simp [weight, e0, e1, e2, e3]
  | zero => simp [weight]
  | add a b _ _ ha hb =>
    obtain ⟨ha0, ha1⟩ := ha
    obtain ⟨hb0, hb1⟩ := hb
    have hadd : weight (a + b) = weight a + weight b := by
      simp [weight]; ring
    refine ⟨by omega, fun h => ?_⟩
    have ha' : weight a = 0 := by omega
    have hb' : weight b = 0 := by omega
    rw [ha1 ha', hb1 hb', add_zero]

private lemma P_sharp : ∀ x ∈ P, -x ∈ P → x = 0 := by
  intro x hx hnx
  have h1 := (weight_pos_of_mem_P hx).1
  have h2 := (weight_pos_of_mem_P hnx).1
  have hneg : weight (-x) = -weight x := by
    simp [weight]; ring
  have hw0 : weight x = 0 := by omega
  exact (weight_pos_of_mem_P hx).2 hw0

private lemma P_ineqs {x : G} (hx : x ∈ P) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 0 + x 2 ∧ 0 ≤ x 1 + x 2 := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl | rfl <;> simp [e0, e1, e2, e3]
  | zero => simp
  | add a b _ _ ha hb =>
    obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
    exact ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩

private noncomputable def coordBilin : ℚ →ₗ[ℤ] G →ₗ[ℤ] (Fin 3 → ℚ) where
  toFun q :=
    { toFun := fun x i => q * (x i : ℚ)
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun k x => by ext i; simp; ring }
  map_add' q1 q2 := by ext x i; simp [add_mul]
  map_smul' k q := by ext x i; simp; ring

private noncomputable def psi :=
  TensorProduct.lift coordBilin

private lemma psi_tmul (q : ℚ) (x : G) (i : Fin 3) :
    psi (TensorProduct.tmul ℤ q x) i = q * (x i : ℚ) := by
  simp [psi, coordBilin]

private noncomputable def phi : (Fin 3 → ℚ) →+ TensorProduct ℤ ℚ G where
  toFun f :=
    TensorProduct.tmul ℤ (f 0) e0 +
    TensorProduct.tmul ℤ (f 1) e1 +
    TensorProduct.tmul ℤ (f 2) e2
  map_zero' := by simp
  map_add' f g := by
    simp only [Pi.add_apply, TensorProduct.add_tmul]
    abel

private lemma phi_psi (t : TensorProduct ℤ ℚ G) : phi (psi t) = t := by
  refine TensorProduct.induction_on t ?_ ?_ ?_
  · simp
  · intro q x
    have hmul : ∀ (k : ℤ) (e : G),
        TensorProduct.tmul ℤ (q * (k : ℚ)) e = TensorProduct.tmul ℤ q (k • e) := by
      intro k e
      rw [mul_comm, ← zsmul_eq_mul, TensorProduct.smul_tmul]
    simp only [phi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, psi_tmul]
    rw [hmul, hmul, hmul, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add, ← vec_decomp x]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]

private lemma psi_injective : Function.Injective psi :=
  Function.LeftInverse.injective phi_psi

private lemma cone_ineqs {v : TensorProduct ℤ ℚ G} (hv : v ∈ rationalCone P) :
    0 ≤ psi v 0 ∧ 0 ≤ psi v 1 ∧ 0 ≤ psi v 0 + psi v 2 ∧ 0 ≤ psi v 1 + psi v 2 := by
  induction hv using AddSubmonoid.closure_induction with
  | mem w hw =>
    obtain ⟨q, p, hq, hp, rfl⟩ := hw
    obtain ⟨h0, h1, h2, h3⟩ := P_ineqs hp
    have h0' : (0 : ℚ) ≤ (p 0 : ℚ) := by exact_mod_cast h0
    have h1' : (0 : ℚ) ≤ (p 1 : ℚ) := by exact_mod_cast h1
    have h2' : (0 : ℚ) ≤ (p 0 : ℚ) + (p 2 : ℚ) := by exact_mod_cast h2
    have h3' : (0 : ℚ) ≤ (p 1 : ℚ) + (p 2 : ℚ) := by exact_mod_cast h3
    simp only [psi_tmul]
    exact ⟨mul_nonneg hq h0', mul_nonneg hq h1',
      by rw [← mul_add]; exact mul_nonneg hq h2',
      by rw [← mul_add]; exact mul_nonneg hq h3'⟩
  | zero => simp
  | add a b _ _ ha hb =>
    obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
    simp only [map_add, Pi.add_apply]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def coneEl (q : ℚ) (hq : 0 ≤ q) (p : G) (hp : p ∈ P) : rationalCone P :=
  ⟨TensorProduct.tmul ℤ q p, AddSubmonoid.subset_closure ⟨q, p, hq, hp, rfl⟩⟩

private noncomputable def x0 : rationalCone P := coneEl 1 (by norm_num) e0 mem_P_e0
private noncomputable def z0 : rationalCone P := coneEl 1 (by norm_num) e2 mem_P_e2

private noncomputable def mSeq (k : ℕ) : rationalCone P :=
  let t : ℚ := 1 / (k + 2 : ℚ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have hk : (2 : ℚ) ≤ (k + 2 : ℚ) := by
      have : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      linarith
    have hle : t ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  coneEl t ht0 e1 mem_P_e1 + coneEl (1 - t) ht1 e2 mem_P_e2

private noncomputable def nSeq (k : ℕ) : rationalCone P :=
  let t : ℚ := 1 / (k + 2 : ℚ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have hk : (2 : ℚ) ≤ (k + 2 : ℚ) := by
      have : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      linarith
    have hle : t ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  coneEl (1 - t) ht1 e0 mem_P_e0 + coneEl t ht0 e3 mem_P_e3

private lemma psi_x0 : psi x0.1 = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [x0, coneEl, psi_tmul, e0]

private lemma psi_z0 : psi z0.1 = ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [z0, coneEl, psi_tmul, e2]

private lemma psi_mSeq (k : ℕ) :
    psi (mSeq k).1 = ![0, 1 / (k + 2 : ℚ), 1 - 1 / (k + 2 : ℚ)] := by
  ext i; fin_cases i <;> simp [mSeq, coneEl, psi_tmul, e1, e2]

private lemma psi_nSeq (k : ℕ) :
    psi (nSeq k).1 = ![1, 1 / (k + 2 : ℚ), -(1 / (k + 2 : ℚ))] := by
  ext i; fin_cases i <;> simp [nSeq, coneEl, psi_tmul, e0, e3]

private lemma mSeq_injective : Function.Injective mSeq := by
  intro j k h
  have h1 : psi (mSeq j).1 1 = psi (mSeq k).1 1 := by rw [h]
  simp only [psi_mSeq, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have hj : ((j : ℚ) + 2) ≠ 0 := by positivity
  have hk : ((k : ℚ) + 2) ≠ 0 := by positivity
  have heq : (j : ℚ) + 2 = (k : ℚ) + 2 := by
    field_simp at h1
    linarith
  have heq' : (j : ℚ) = (k : ℚ) := by linarith
  exact_mod_cast heq'

private lemma mSeq_add_x0 (k : ℕ) : x0 + mSeq k = z0 + nSeq k := by
  apply Subtype.ext
  apply psi_injective
  ext i
  simp only [AddSubmonoid.coe_add, map_add, Pi.add_apply, psi_x0, psi_z0, psi_mSeq, psi_nSeq]
  fin_cases i <;> (simp; try ring)

private abbrev R := AddMonoidAlgebra ℤ (rationalCone P)

private noncomputable def rVec : Fin 2 → R :=
  ![AddMonoidAlgebra.single x0 1, -AddMonoidAlgebra.single z0 1]

private lemma row_rVec_apply (v : Fin 2 → R) :
    row rVec v = AddMonoidAlgebra.single x0 1 * v 0 - AddMonoidAlgebra.single z0 1 * v 1 := by
  simp [row, Fin.sum_univ_two, rVec, sub_eq_add_neg]

private lemma single_one_mul_coeff (a : rationalCone P) (f : R) (b : rationalCone P) :
    (AddMonoidAlgebra.single a (1 : ℤ) * f).coeff (a + b) = f.coeff b := by
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have hsupp : (AddMonoidAlgebra.single a (1 : ℤ)).coeff.support = {a} := by
    rw [AddMonoidAlgebra.coeff_single]
    ext x
    simp [Finsupp.single_apply, eq_comm]
  rw [hsupp, Finset.sum_singleton]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_mul]
  by_cases hb : b ∈ f.coeff.support
  · rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb
      have hne : a + c ≠ a + b := fun h => hcb (add_left_cancel h)
      simp [hne]
    · intro hnot; exact absurd hb hnot
  · have hzero : f.coeff b = 0 := Finsupp.notMem_support_iff.mp hb
    rw [hzero]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hne : a + c ≠ a + b := fun h => hb (by rwa [add_left_cancel h] at hc)
    simp [hne]

private lemma exists_add_of_coeff_mul_ne_zero {f g : R} {c : rationalCone P}
    (h : (f * g).coeff c ≠ 0) :
    ∃ a ∈ f.coeff.support, ∃ b ∈ g.coeff.support, a + b = c := by
  rw [AddMonoidAlgebra.coeff_mul] at h
  obtain ⟨a, ha, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, hb, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨a, ha, b, hb, ?_⟩
  by_contra hne
  simp [hne] at h2

private lemma ker_support_bound {v : Fin 2 → R} (hv : v ∈ (row rVec).ker)
    {m : rationalCone P} (hm : m ∈ (v 0).coeff.support) :
    1 ≤ psi m.1 1 + psi m.1 2 := by
  have heq : AddMonoidAlgebra.single x0 (1 : ℤ) * v 0 =
      AddMonoidAlgebra.single z0 (1 : ℤ) * v 1 := by
    have h0 : row rVec v = 0 := hv
    rw [row_rVec_apply, sub_eq_zero] at h0
    exact h0
  have hne : (AddMonoidAlgebra.single z0 (1 : ℤ) * v 1).coeff (x0 + m) ≠ 0 := by
    rw [← heq, single_one_mul_coeff]
    exact Finsupp.mem_support_iff.mp hm
  obtain ⟨a, ha, n, _, han⟩ := exists_add_of_coeff_mul_ne_zero hne
  have ha_eq : a = z0 := by
    rw [AddMonoidAlgebra.coeff_single] at ha
    have hsub := Finsupp.support_single_subset ha
    simpa using hsub
  subst ha_eq
  have hpsi : psi (z0 + n).1 = psi (x0 + m).1 := by rw [han]
  have h1 : psi z0.1 1 + psi n.1 1 = psi x0.1 1 + psi m.1 1 := by
    simpa [map_add] using congr_fun hpsi 1
  have h2 : psi z0.1 2 + psi n.1 2 = psi x0.1 2 + psi m.1 2 := by
    simpa [map_add] using congr_fun hpsi 2
  simp [psi_x0, psi_z0] at h1 h2
  have hn := (cone_ineqs n.2).2.2.2
  linarith

private noncomputable def relVec (k : ℕ) : Fin 2 → R :=
  ![AddMonoidAlgebra.single (mSeq k) 1, AddMonoidAlgebra.single (nSeq k) 1]

private lemma relVec_mem_ker (k : ℕ) : relVec k ∈ (row rVec).ker := by
  rw [LinearMap.mem_ker, row_rVec_apply, sub_eq_zero]
  simp only [relVec, Matrix.cons_val_zero, Matrix.cons_val_one, AddMonoidAlgebra.single_mul_single,
    mul_one, mSeq_add_x0]

private lemma not_ker_fg : ¬ (row rVec).ker.FG := by
  intro ⟨W, hW⟩
  let S0 : Finset (rationalCone P) := W.biUnion fun w => (w 0).coeff.support
  have hinf : (Set.range mSeq).Infinite := Set.infinite_range_of_injective mSeq_injective
  obtain ⟨_, ⟨k, rfl⟩, hnot⟩ := hinf.exists_notMem_finset S0
  have hmem : relVec k ∈ Submodule.span R (W : Set (Fin 2 → R)) := by
    rw [hW]
    exact relVec_mem_ker k
  rw [Submodule.mem_span_finset] at hmem
  obtain ⟨c, _, hsum⟩ := hmem
  have h0 : (∑ w ∈ W, c w * w 0).coeff (mSeq k) = 1 := by
    have h0eq : (∑ w ∈ W, c w • w) 0 = relVec k 0 := by rw [hsum]
    have h0eq' : ∑ w ∈ W, c w * w 0 = AddMonoidAlgebra.single (mSeq k) 1 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, relVec] using h0eq
    rw [h0eq']
    simp
  have hne : (∑ w ∈ W, c w * w 0).coeff (mSeq k) ≠ 0 := by rw [h0]; decide
  have hsum_coeff : (∑ w ∈ W, c w * w 0).coeff (mSeq k) =
      ∑ w ∈ W, (c w * w 0).coeff (mSeq k) := by
    have hmap : AddMonoidAlgebra.coeffAddEquiv (∑ w ∈ W, c w * w 0) =
        ∑ w ∈ W, AddMonoidAlgebra.coeffAddEquiv (c w * w 0) := map_sum _ _ _
    have hpt := congr_arg (fun f : rationalCone P →₀ ℤ => f (mSeq k)) hmap
    rw [Finsupp.finsetSum_apply] at hpt
    exact hpt
  rw [hsum_coeff] at hne
  obtain ⟨w, hwW, hmul_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨q, _, m, hm_supp, hqm⟩ := exists_add_of_coeff_mul_ne_zero hmul_ne
  have hw_ker : w ∈ (row rVec).ker := by
    rw [← hW]
    exact Submodule.subset_span hwW
  have hm_bd : 1 ≤ psi m.1 1 + psi m.1 2 := ker_support_bound hw_ker hm_supp
  obtain ⟨hq0, hq1, hq02, _⟩ := cone_ineqs q.2
  obtain ⟨hm0, _, _, _⟩ := cone_ineqs m.2
  have hpsi : psi (q + m).1 = psi (mSeq k).1 := by rw [hqm]
  have hp0 : psi q.1 0 + psi m.1 0 = 0 := by
    simpa [map_add, psi_mSeq] using congr_fun hpsi 0
  have hp1 : psi q.1 1 + psi m.1 1 = 1 / (k + 2 : ℚ) := by
    simpa [map_add, psi_mSeq] using congr_fun hpsi 1
  have hp2 : psi q.1 2 + psi m.1 2 = 1 - 1 / (k + 2 : ℚ) := by
    simpa [map_add, psi_mSeq] using congr_fun hpsi 2
  have hq0_eq : psi q.1 0 = 0 := by linarith
  have hq2_nn : 0 ≤ psi q.1 2 := by linarith
  have hq1_eq : psi q.1 1 = 0 := by linarith
  have hq2_eq : psi q.1 2 = 0 := by linarith
  have hq_zero : q = 0 := by
    apply Subtype.ext
    apply psi_injective
    ext i
    fin_cases i
    · simpa using hq0_eq
    · simpa using hq1_eq
    · simpa using hq2_eq
  have hm_eq : m = mSeq k := by
    simpa [hq_zero] using hqm
  have hm_in_S0 : mSeq k ∈ S0 := by
    rw [← hm_eq]
    exact Finset.mem_biUnion.mpr ⟨w, hwW, hm_supp⟩
  exact hnot hm_in_S0

end OMA.Mo82314Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82314.main) := by
  intro h
  have hfg := h OMA.Mo82314Disproof.G OMA.Mo82314Disproof.P
    OMA.Mo82314Disproof.P_gen OMA.Mo82314Disproof.P_sharp OMA.Mo82314Disproof.P_fg
    2 OMA.Mo82314Disproof.rVec
  exact OMA.Mo82314Disproof.not_ker_fg hfg
