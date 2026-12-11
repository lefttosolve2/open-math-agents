import OMAStatements.S_mo_294657

namespace OMA.P_mo_294657

open OMA.S_mo_294657

/-! ### Part 1 & 2: Torsion-freeness of C-vector spaces and exact-sequence quotients -/

private lemma cVec_torsion_free {V : Type} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (hn : 0 < n) {v : V} (hv : n • v = 0) : v = 0 := by
  have hC : (n : ℂ) • v = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact hv
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc v = (1 : ℂ) • v := (one_smul ℂ v).symm
    _ = ((n : ℂ)⁻¹ * (n : ℂ)) • v := by rw [inv_mul_cancel₀ hnC]
    _ = (n : ℂ)⁻¹ • ((n : ℂ) • v) := mul_smul _ _ _
    _ = (n : ℂ)⁻¹ • 0 := by rw [hC]
    _ = 0 := smul_zero _

private lemma quotient_lift_injective {H W : Type} [AddCommGroup H] [AddCommGroup W]
    (K : AddSubgroup H) (α : H →+ W) (hExact : ∀ h : H, h ∈ K ↔ α h = 0) :
    ∃ φ : (H ⧸ K) →+ W, Function.Injective φ := by
  refine ⟨QuotientAddGroup.lift K α (fun h hh => (hExact h).mp hh), ?_⟩
  intro x y hxy
  revert hxy
  refine QuotientAddGroup.induction_on x ?_
  intro h₁
  refine QuotientAddGroup.induction_on y ?_
  intro h₂ hxy
  have hα : α h₁ = α h₂ := hxy
  have hsub : α (-h₁ + h₂) = 0 := by
    rw [map_add, map_neg, hα, neg_add_cancel]
  exact QuotientAddGroup.eq.mpr ((hExact _).mpr hsub)

private lemma part1_exponential_mechanism
    (A H V : Type) [AddCommGroup A] [AddCommGroup H] [AddCommGroup V] [Module ℂ V]
    (c : A →+ H) (α : H →+ V) (hExact : ∀ h : H, h ∈ c.range ↔ α h = 0) :
    (∃ φ : (H ⧸ c.range) →+ V, Function.Injective φ) ∧
    (∀ (n : ℕ), 0 < n → ∀ x : H ⧸ c.range, n • x = 0 → x = 0) ∧
    (∀ (n : ℕ), 0 < n → ∀ h : H, n • h = 0 → h ∈ c.range) := by
  rcases quotient_lift_injective c.range α hExact with ⟨φ, hφ⟩
  refine ⟨⟨φ, hφ⟩, ?_, ?_⟩
  · intro n hn x hx
    have hφx : n • φ x = 0 := by
      rw [← map_nsmul, hx, map_zero]
    have h0 : φ x = φ 0 := by
      rw [map_zero]
      exact cVec_torsion_free hn hφx
    exact hφ h0
  · intro n hn h hh
    have hα : n • α h = 0 := by
      rw [← map_nsmul, hh, map_zero]
    exact (hExact h).mpr (cVec_torsion_free hn hα)

private lemma part2_torsion_obstruction
    (A H : Type) [AddCommGroup A] [AddCommGroup H] (c : A →+ H)
    (hTors : ∃ (h : H) (n : ℕ), 0 < n ∧ n • h = 0 ∧ h ∉ c.range)
    (V : Type) [AddCommGroup V] [Module ℂ V] (φ : (H ⧸ c.range) →+ V) :
    ¬ Function.Injective φ := by
  rcases hTors with ⟨h, n, hn, hnh, hnot⟩
  intro hInj
  let x : H ⧸ c.range := QuotientAddGroup.mk h
  have hxne : x ≠ 0 := by
    intro hx0
    exact hnot (QuotientAddGroup.eq_zero_iff h |>.mp hx0)
  have hnx : n • x = 0 := by
    have h1 : n • x = QuotientAddGroup.mk (n • h) :=
      (map_nsmul (QuotientAddGroup.mk' c.range) n h).symm
    rw [h1, hnh]
    rfl
  have hφx : n • φ x = 0 := by
    rw [← map_nsmul, hnx, map_zero]
  have hφ0 : φ x = φ 0 := by
    rw [map_zero]
    exact cVec_torsion_free hn hφx
  exact hxne (hInj hφ0)

private lemma part2_concrete_witness :
    ∃ h : ℤ × (ℤ ⧸ mulTwoHom.range),
      (2 : ℕ) • h = 0 ∧ h ∉ torsionWitnessMap.range := by
  let q1 : ℤ ⧸ mulTwoHom.range := QuotientAddGroup.mk (1 : ℤ)
  refine ⟨(0, q1), ?_, ?_⟩
  · apply Prod.ext
    · simp
    · change (2 : ℕ) • q1 = 0
      have h1 : (2 : ℕ) • q1 = QuotientAddGroup.mk ((2 : ℕ) • (1 : ℤ)) :=
        (map_nsmul (QuotientAddGroup.mk' mulTwoHom.range) 2 (1 : ℤ)).symm
      rw [h1]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨1, by simp [mulTwoHom]⟩
  · rintro ⟨k, hk⟩
    have h2 : (0 : ℤ ⧸ mulTwoHom.range) = q1 := congrArg Prod.snd hk
    have hmem : (1 : ℤ) ∈ mulTwoHom.range := (QuotientAddGroup.eq_zero_iff (1 : ℤ)).mp h2.symm
    rcases hmem with ⟨m, hm⟩
    change 2 * m = 1 at hm
    omega

/-! ### Part 3 & 4: Hodge decomposition, conjugate symmetry, and Deligne exactness -/

private lemma oppIndex_oppIndex {r : ℕ} (p : Fin (2 * r + 1)) : oppIndex (oppIndex p) = p := by
  apply Fin.ext
  change 2 * r - (2 * r - p.val) = p.val
  have hp : p.val ≤ 2 * r := Nat.le_of_lt_succ p.isLt
  omega

private lemma hodge_cast_eq {r : ℕ} {dim : Fin (2 * r + 1) → ℕ}
    (v : HodgeSpace r dim) {p q : Fin (2 * r + 1)} (hpq : q = p)
    (hdim : dim p = dim q) (j : Fin (dim p)) :
    v q (Fin.cast hdim j) = v p j := by
  subst hpq
  rfl

private lemma realHodge_eq_zero_of_opp {r : ℕ} {dim : Fin (2 * r + 1) → ℕ}
    {hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p}
    {v : HodgeSpace r dim} (hReal : IsRealHodgeClass hsym v)
    (p : Fin (2 * r + 1)) (h0 : v (oppIndex p) = 0) : v p = 0 := by
  funext j
  have h1 := hReal (oppIndex p) (Fin.cast (hsym p).symm j)
  have hcast : v (oppIndex (oppIndex p))
      (Fin.cast (hsym (oppIndex p)).symm (Fin.cast (hsym p).symm j)) = v p j := by
    exact hodge_cast_eq v (oppIndex_oppIndex p) ((hsym p).symm.trans (hsym (oppIndex p)).symm) j
  rw [hcast, h0] at h1
  simpa using h1

private lemma isHodgeRRClass_iff_projDeligne_eq_zero {r : ℕ} {dim : Fin (2 * r + 1) → ℕ}
    {hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p}
    {v : HodgeSpace r dim} (hReal : IsRealHodgeClass hsym v) :
    IsHodgeRRClass v ↔ projDeligne v = 0 := by
  constructor
  · intro hRR
    funext p
    exact hRR ⟨p.val, Nat.lt_trans p.isLt
      (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩ (Nat.ne_of_lt p.isLt)
  · intro hDel p hp
    by_cases hlt : p.val < r
    · have h0 := congrFun hDel ⟨p.val, hlt⟩
      exact h0
    · have hgt : r < p.val := by omega
      have hple : p.val ≤ 2 * r := Nat.le_of_lt_succ p.isLt
      have hoppLt : (oppIndex p).val < r := by
        change 2 * r - p.val < r
        omega
      have hopp0 : v (oppIndex p) = 0 := congrFun hDel ⟨(oppIndex p).val, hoppLt⟩
      exact realHodge_eq_zero_of_opp hReal p hopp0

private lemma part3_r_eq_one (dim : Fin (2 * 1 + 1) → ℕ)
    (hsym : ∀ p : Fin (2 * 1 + 1), dim (oppIndex p) = dim p)
    (v : HodgeSpace 1 dim) (hReal : IsRealHodgeClass hsym v) :
    IsHodgeRRClass v ↔ projH02r v = 0 := by
  rw [isHodgeRRClass_iff_projDeligne_eq_zero hReal]
  constructor
  · intro hDel
    exact congrFun hDel ⟨0, Nat.zero_lt_one⟩
  · intro h0
    funext p
    have hp0 : p = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    rw [hp0]
    exact h0

private lemma part3_r_ge_two (r : ℕ) (hr : 2 ≤ r) :
    ∃ (dim : Fin (2 * r + 1) → ℕ)
      (hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p)
      (v : HodgeSpace r dim),
      dim ⟨0, Nat.zero_lt_succ (2 * r)⟩ = 0 ∧
      IsRealHodgeClass hsym v ∧
      projH02r v = 0 ∧
      ¬ IsHodgeRRClass v ∧
      projDeligne v ≠ 0 := by
  let dim : Fin (2 * r + 1) → ℕ :=
    fun p => if p.val = 1 ∨ p.val = 2 * r - 1 then 1 else 0
  have hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p := by
    intro p
    have hple : p.val ≤ 2 * r := Nat.le_of_lt_succ p.isLt
    have hiff : (2 * r - p.val = 1 ∨ 2 * r - p.val = 2 * r - 1) ↔
        (p.val = 1 ∨ p.val = 2 * r - 1) := by omega
    simp only [dim, oppIndex, hiff]
  have hdim0 : dim ⟨0, Nat.zero_lt_succ (2 * r)⟩ = 0 := by
    have hne : 0 ≠ 2 * r - 1 := by omega
    simp [dim, hne]
  let v : HodgeSpace r dim := fun _ _ => (1 : ℂ)
  refine ⟨dim, hsym, v, hdim0, ?_, ?_, ?_, ?_⟩
  · intro p j
    simp [v]
  · funext j
    exact False.elim (by have := j.isLt; omega)
  · intro hRR
    let p1 : Fin (2 * r + 1) := ⟨1, by omega⟩
    have hp1 : p1.val ≠ r := by
      change 1 ≠ r
      omega
    have hdim1 : dim p1 = 1 := by simp [dim, p1]
    have hv0 := congrFun (hRR p1 hp1) ⟨0, by rw [hdim1]; exact Nat.zero_lt_one⟩
    exact one_ne_zero hv0
  · intro hDel
    let p1 : Fin r := ⟨1, by omega⟩
    have hdim1 : dim ⟨p1.val, Nat.lt_trans p1.isLt
        (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩ = 1 := by
      simp [dim, p1]
    have hv0 := congrFun (congrFun hDel p1) ⟨0, by rw [hdim1]; exact Nat.zero_lt_one⟩
    exact one_ne_zero hv0

private lemma part4_deligne_exactness (r : ℕ) (dim : Fin (2 * r + 1) → ℕ)
    (hsym : ∀ p : Fin (2 * r + 1), dim (oppIndex p) = dim p)
    (H : Type) [AddCommGroup H] (iota : H →+ HodgeSpace r dim)
    (hReal : ∀ h : H, IsRealHodgeClass hsym (iota h)) :
    (∀ h : H, h ∈ hodgeSubgroup iota ↔ projDeligne (iota h) = 0) ∧
    (∃ φ : (H ⧸ hodgeSubgroup iota) →+
        ((p : Fin r) →
          (Fin (dim ⟨p.val, Nat.lt_trans p.isLt
            (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩) → ℂ)),
      Function.Injective φ) := by
  have hExact : ∀ h : H, h ∈ hodgeSubgroup iota ↔ projDeligne (iota h) = 0 := fun h =>
    isHodgeRRClass_iff_projDeligne_eq_zero (hReal h)
  let deligneHom : H →+ ((p : Fin r) →
      (Fin (dim ⟨p.val, Nat.lt_trans p.isLt
        (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left r (Nat.succ_pos 1)))⟩) → ℂ)) := {
    toFun := fun h => projDeligne (iota h)
    map_zero' := by
      funext p j
      simp [projDeligne]
    map_add' := fun a b => by
      funext p j
      simp [projDeligne]
  }
  exact ⟨hExact, quotient_lift_injective (hodgeSubgroup iota) deligneHom hExact⟩

end OMA.P_mo_294657

theorem OMA.solution : type_of% @OMA.S_mo_294657.main := by
  open OMA.S_mo_294657 OMA.P_mo_294657 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact part1_exponential_mechanism
  · refine ⟨part2_torsion_obstruction, part2_concrete_witness, ?_⟩
    intro V _ _ φ
    exact part2_torsion_obstruction _ _ torsionWitnessMap
      (let ⟨h, h2, hnot⟩ := part2_concrete_witness; ⟨h, 2, by omega, h2, hnot⟩) V φ
  · exact ⟨part3_r_eq_one, part3_r_ge_two⟩
  · exact part4_deligne_exactness
