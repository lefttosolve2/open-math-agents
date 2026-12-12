import OMAStatements.S_mo_434664

namespace OMA.P_mo_434664

open OMA.S_mo_434664

private lemma part1_proof :
    ∀ (G : Type) (mul : G → G → G) (one : G) (inv : G → G) (σ : G → G),
      (∀ a b c, mul (mul a b) c = mul a (mul b c)) →
      (∀ a, mul one a = a) →
      (∀ a, mul a one = a) →
      (∀ a, mul (inv a) a = one) →
      (∀ a, mul a (inv a) = one) →
      (∀ a b, σ (mul a b) = mul (σ a) (σ b)) →
      (∀ a, σ (inv a) = inv (σ a)) →
      (∀ a, σ (σ a) = a) →
      (∀ h, geoSym mul inv σ one h = σ h) ∧
      (∀ g, geoSym mul inv σ g g = g) ∧
      (∀ g h, geoSym mul inv σ g (geoSym mul inv σ g h) = h) ∧
      (∀ g h, geoSym mul inv σ g (geoSym mul inv σ one h) =
        mul (mul g (inv (σ g))) h) ∧
      (∀ g g' h, geoSym mul inv σ g (geoSym mul inv σ g' h) =
        mul (mul (mul g (inv (σ g))) (mul (σ g') (inv g'))) h) := by
  intro G mul one inv σ hassoc honeL honeR hinvL hinvR hσMul hσInv hσ2
  have hinv_one : inv one = one := by
    calc inv one = mul (inv one) one := (honeR _).symm
      _ = one := hinvL one
  have hσ_one : σ one = one := by
    calc σ one = mul (inv (σ one)) (mul (σ one) (σ one)) := by
          rw [← hassoc, hinvL, honeL]
      _ = mul (inv (σ one)) (σ (mul one one)) := by rw [← hσMul]
      _ = mul (inv (σ one)) (σ one) := by rw [honeL]
      _ = one := hinvL (σ one)
  have hs1 : ∀ h, geoSym mul inv σ one h = σ h := by
    intro h
    unfold geoSym
    rw [hinv_one, honeL, honeL]
  refine ⟨hs1, ?_, ?_, ?_, ?_⟩
  · intro g
    unfold geoSym
    rw [hinvL, hσ_one, honeR]
  · intro g h
    unfold geoSym
    rw [← hassoc, hinvL, honeL, hσ2, ← hassoc, hinvR, honeL]
  · intro g h
    rw [hs1 h]
    unfold geoSym
    rw [hσMul, hσInv, hσ2, hassoc]
  · intro g g' h
    unfold geoSym
    rw [hσMul, hσMul, hσInv, hσ2]
    repeat rw [hassoc]

private lemma finSumQ_const : ∀ (d : ℕ) (c : ℚ),
    finSumQ d (fun _ => c) = (d : ℚ) * c
  | 0, c => by unfold finSumQ; push_cast; ring
  | d + 1, c => by
      unfold finSumQ
      rw [finSumQ_const d c]
      push_cast; ring

private lemma finSumQ_mul_left : ∀ (n : ℕ) (c : ℚ) (f : Fin n → ℚ),
    finSumQ n (fun i => c * f i) = c * finSumQ n f
  | 0, _, _ => by unfold finSumQ; ring
  | n + 1, c, f => by
      unfold finSumQ
      rw [finSumQ_mul_left n c (fun i => f i.succ)]
      ring

private lemma finSumQ_congr {n : ℕ} {f g : Fin n → ℚ} (h : ∀ i, f i = g i) :
    finSumQ n f = finSumQ n g := by
  have heq : f = g := funext h
  rw [heq]

private lemma part2_proof :
    ∀ (G H : Type) (mulG : G → G → G) (mulH : H → H → H)
      (π : G → H) (q d : ℕ)
      (Kbar : Fin q → H) (Klift : Fin q → Fin d → G)
      (barPhi : H → ℚ),
      0 < q → 0 < d →
      (∀ x y, π (mulG x y) = mulH (π x) (π y)) →
      (∀ i j, π (Klift i j) = Kbar i) →
      ∀ x y : G,
        ((q * d : ℕ) : ℚ)⁻¹ *
          finSumQ q (fun i => finSumQ d (fun j =>
            barPhi (π (mulG x (mulG (Klift i j) y))))) =
        (q : ℚ)⁻¹ *
          finSumQ q (fun i => barPhi (mulH (π x) (mulH (Kbar i) (π y)))) := by
  intro G H mulG mulH π q d Kbar Klift barPhi _ hd hπ hlift x y
  have hinner : ∀ i : Fin q,
      finSumQ d (fun j => barPhi (π (mulG x (mulG (Klift i j) y)))) =
      (d : ℚ) * barPhi (mulH (π x) (mulH (Kbar i) (π y))) := by
    intro i
    have hconst : (fun j => barPhi (π (mulG x (mulG (Klift i j) y)))) =
        (fun _ => barPhi (mulH (π x) (mulH (Kbar i) (π y)))) := by
      funext j
      rw [hπ, hπ, hlift i j]
    rw [hconst, finSumQ_const]
  rw [finSumQ_congr hinner, finSumQ_mul_left]
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have hmul_inv : ((q * d : ℕ) : ℚ)⁻¹ = (q : ℚ)⁻¹ * (d : ℚ)⁻¹ := by
    push_cast
    rw [mul_inv_rev, mul_comm]
  rw [hmul_inv]
  calc (q : ℚ)⁻¹ * (d : ℚ)⁻¹ * ((d : ℚ) * finSumQ q (fun i => barPhi (mulH (π x) (mulH (Kbar i) (π y)))))
      = (q : ℚ)⁻¹ * ((d : ℚ)⁻¹ * (d : ℚ)) * finSumQ q (fun i => barPhi (mulH (π x) (mulH (Kbar i) (π y)))) := by ring
    _ = (q : ℚ)⁻¹ * 1 * finSumQ q (fun i => barPhi (mulH (π x) (mulH (Kbar i) (π y)))) := by
        rw [inv_mul_cancel₀ hd_ne]
    _ = (q : ℚ)⁻¹ * finSumQ q (fun i => barPhi (mulH (π x) (mulH (Kbar i) (π y)))) := by ring

private lemma fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ r : Fin 3, P r
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma d3_elim {P : Fin 3 × Bool → Prop}
    (h : ∀ r : Fin 3, P (r, false) ∧ P (r, true)) : ∀ x : Fin 3 × Bool, P x
  | (r, false) => (h r).1
  | (r, true) => (h r).2

private lemma part3_proof :
    (∀ a b c : Fin 3 × Bool, d3Mul (d3Mul a b) c = d3Mul a (d3Mul b c)) ∧
    (∀ a : Fin 3 × Bool, d3Mul (0, false) a = a ∧ d3Mul a (0, false) = a) ∧
    (∀ a : Fin 3 × Bool, d3Mul (d3Inv a) a = (0, false) ∧ d3Mul a (d3Inv a) = (0, false)) ∧
    (∀ a b : Fin 3 × Bool, d3Sigma (d3Mul a b) = d3Mul (d3Sigma a) (d3Sigma b)) ∧
    (∀ a : Fin 3 × Bool, d3Sigma (d3Sigma a) = a) ∧
    d3Sigma (0, false) = (0, false) ∧
    d3Sigma (0, true) = (0, true) ∧
    d3Psi (0, false) = 1 ∧
    (∀ x : Fin 3 × Bool,
      d3Psi (d3Mul (0, true) x) = d3Psi x ∧ d3Psi (d3Mul x (0, true)) = d3Psi x) ∧
    (∀ x y : Fin 3 × Bool,
      (1 / 2 : ℚ) * (d3Psi (d3Mul x (d3Mul (0, false) y)) +
                     d3Psi (d3Mul x (d3Mul (0, true) y))) =
      d3Psi x * d3Psi y) ∧
    (d3Psi (d3Mul (1, false) (1, false)) ≠ d3Psi (1, false) * d3Psi (1, false)) ∧
    (∀ r s : Fin 3, eisMul (chi1 r) (chi1 s) = chi1 (r + s)) ∧
    (∀ r s : Fin 3, eisMul (chi2 r) (chi2 s) = chi2 (r + s)) ∧
    chi1 1 ≠ chi1 (-1) ∧
    (∀ r : Fin 3,
      ((1 / 2 : ℚ) * ((chi1 r).1 + (chi2 r).1),
       (1 / 2 : ℚ) * ((chi1 r).2 + (chi2 r).2)) = (d3Psi (r, false), 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, by unfold d3Psi; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    revert c; refine d3_elim (fin3_elim ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩) <;>
    (revert b; refine d3_elim (fin3_elim ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩)) <;>
    (revert a; refine d3_elim (fin3_elim ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩)) <;> decide
  · refine d3_elim (fin3_elim ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
  · refine d3_elim (fin3_elim ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
  · intro a b
    revert b; refine d3_elim (fin3_elim ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩) <;>
    (revert a; refine d3_elim (fin3_elim ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩)) <;> decide
  · refine d3_elim (fin3_elim ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
  · refine d3_elim (fin3_elim ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩) <;>
    (constructor <;> (unfold d3Psi d3Mul; simp))
  · intro x y
    revert y; refine d3_elim (fin3_elim ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩) <;>
    (revert x; refine d3_elim (fin3_elim ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩)) <;>
    (unfold d3Psi d3Mul; simp; ring)
  · unfold d3Psi d3Mul
    simp only [Fin.reduceAdd, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    intro h
    have hcontra : (-2 : ℚ) = 1 := by
      calc (-2 : ℚ) = -(1 / 2 : ℚ) * 4 := by ring
        _ = (-(1 / 2 : ℚ) * -(1 / 2 : ℚ)) * 4 := by rw [← h]
        _ = 1 := by ring
    exact absurd hcontra (by decide)
  · intro r s
    revert s; refine fin3_elim ?_ ?_ ?_ <;>
    (revert r; refine fin3_elim ?_ ?_ ?_) <;>
    (unfold eisMul chi1; simp)
  · have hn0 : -(0 : Fin 3) = 0 := by decide
    have hn1 : -(1 : Fin 3) = 2 := by decide
    have hn2 : -(2 : Fin 3) = 1 := by decide
    intro r s
    revert s; refine fin3_elim ?_ ?_ ?_ <;>
    (revert r; refine fin3_elim ?_ ?_ ?_) <;>
    (unfold eisMul chi2 chi1; simp [hn0, hn1, hn2])
  · have hn1 : -(1 : Fin 3) = 2 := by decide
    unfold chi1
    rw [hn1]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    intro h
    have hf : (0 : ℚ) = -1 := congrArg Prod.fst h
    exact absurd hf (by decide)
  · have hn0 : -(0 : Fin 3) = 0 := by decide
    have hn1 : -(1 : Fin 3) = 2 := by decide
    have hn2 : -(2 : Fin 3) = 1 := by decide
    refine fin3_elim ?_ ?_ ?_
    · unfold chi2; unfold chi1 d3Psi; simp [hn0]; ring
    · unfold chi2; unfold chi1 d3Psi; simp [hn1]
    · unfold chi2; unfold chi1 d3Psi; simp [hn2]

end OMA.P_mo_434664

theorem OMA.solution : type_of% @OMA.S_mo_434664.main :=
  ⟨OMA.P_mo_434664.part1_proof, OMA.P_mo_434664.part2_proof,
   OMA.P_mo_434664.part3_proof⟩
