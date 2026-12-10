import OMAStatements.S_mo_393300
import Mathlib

-- Problem: mo-393300
-- Upstream: https://mathoverflow.net/questions/393300
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_393300

open Matrix
open scoped MatrixGroups

private def diagonalUnit {K : Type} [Field K] (a : Kˣ) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero (diagonal ![(a : K), 1]) (by
    simp [a.ne_zero])

private theorem orderOf_diagonal {K : Type} [Field K] (a : Kˣ) :
    orderOf (ProjGenLinGroup.mk (diagonalUnit a)) = orderOf a := by
  rw [orderOf_eq_orderOf_iff]
  intro n
  rw [← map_pow, ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  change (∃ c : K, scalar (Fin 2) c = diagonal ![(a : K), 1] ^ n) ↔ _
  simp only [diagonal_pow]
  constructor
  · rintro ⟨c, hc⟩
    have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hc
    have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) hc
    simp [scalar_apply] at h₀ h₁
    apply Units.ext
    simpa using h₀.symm.trans h₁
  · intro ha
    have h₀ : (a : K) ^ n = 1 := by
      simpa using congrArg (fun u : Kˣ => (u : K)) ha
    refine ⟨1, Matrix.ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [scalar_apply, h₀]

private theorem projective_pair {K : Type} [Field K] (a b : Kˣ)
    (ha : (a : K) ≠ 1) (hb : (b : K) ≠ 1) :
    ∃ x y : PGL(2, K), orderOf x = orderOf a ∧ orderOf y = orderOf b ∧
      orderOf (x * y) = 2 := by
  -- The triangular matrices have prescribed eigenvalues, and their product has trace zero.
  let t : K := -((a : K) * (b : K) + 1)
  let X : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![(a : K), 1; 0, 1]
    (by simp [det_fin_two, a.ne_zero])
  let Y : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![(b : K), 0; t, 1]
    (by simp [det_fin_two, b.ne_zero])
  let u : K := (1 - (a : K))⁻¹
  let v : K := t / ((b : K) - 1)
  let U : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![1, u; 0, 1]
    (by simp [det_fin_two])
  let V : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero !![1, 0; v, 1]
    (by simp [det_fin_two])
  have hu : (a : K) * u + 1 = u := by
    have hu' : (1 - (a : K)) * u = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr ha.symm)
    linear_combination -hu'
  have hv : t + v = v * (b : K) := by
    have hv' : v * ((b : K) - 1) = t := div_mul_cancel₀ t (sub_ne_zero.mpr hb)
    linear_combination -hv'
  have hX : SemiconjBy U (diagonalUnit a) X := by
    apply GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [U, X, diagonalUnit, mul_apply, Fin.sum_univ_two, hu]
  have hY : SemiconjBy V (diagonalUnit b) Y := by
    apply GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Y, diagonalUnit, mul_apply, Fin.sum_univ_two, hv]
  refine ⟨ProjGenLinGroup.mk X, ProjGenLinGroup.mk Y,
    (hX.map ProjGenLinGroup.mk).orderOf_eq.symm.trans (orderOf_diagonal a),
    (hY.map ProjGenLinGroup.mk).orderOf_eq.symm.trans (orderOf_diagonal b), ?_⟩
  have hXY : (X * Y).val = !![-1, 1; t, 1] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Y, t, mul_apply, Fin.sum_univ_two]
  rw [← map_mul]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime
  · rw [← map_pow, ProjGenLinGroup.mk_eq_one,
      GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    refine ⟨-((a : K) * (b : K)), ?_⟩
    rw [pow_two, Units.val_mul, hXY]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [t, scalar_apply, mul_apply, Fin.sum_univ_two]
  · rw [ne_eq, ProjGenLinGroup.mk_eq_one,
      GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    rintro ⟨c, hc⟩
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hc
    simp [hXY, scalar_apply] at h

private theorem units_order {r n : ℕ} [Fact r.Prime] (hn : n ∣ r - 1) :
    ∃ a : (ZMod r)ˣ, orderOf a = n := by
  obtain ⟨g, hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod r)ˣ)).mp
    (inferInstance : IsCyclic (ZMod r)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hne : orderOf g ≠ 0 := by
    rw [hg]
    exact Nat.sub_ne_zero_of_lt (Fact.out : r.Prime).one_lt
  rw [← hg] at hn
  exact ⟨g ^ (orderOf g / n), orderOf_pow_orderOf_div hne hn⟩

theorem finite_pair (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (x y : H),
      orderOf x = p ∧ orderOf y = q ∧ orderOf (x * y) = 2 := by
  obtain ⟨r, hprime, _, hmod⟩ := Nat.exists_prime_gt_modEq_one 2
    (k := p * q) (Nat.mul_ne_zero (by omega) (by omega))
  have : Fact r.Prime := ⟨hprime⟩
  have hdvd : p * q ∣ r - 1 := hmod.symm.dvd'
  obtain ⟨a, ha⟩ := units_order ((dvd_mul_right p q).trans hdvd)
  obtain ⟨b, hb⟩ := units_order ((dvd_mul_left q p).trans hdvd)
  have ha₁ : (a : ZMod r) ≠ 1 := by
    intro h
    have h' : a = 1 := Units.ext h
    simp [h'] at ha
    omega
  have hb₁ : (b : ZMod r) ≠ 1 := by
    intro h
    have h' : b = 1 := Units.ext h
    simp [h'] at hb
    omega
  have : Finite (GL (Fin 2) (ZMod r)) := Finite.of_injective _ Units.val_injective
  have : Finite (PGL(2, ZMod r)) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
  obtain ⟨x, y, hx, hy, hxy⟩ := projective_pair a b ha₁ hb₁
  exact ⟨PGL(2, ZMod r), inferInstance, inferInstance, x, y, hx.trans ha, hy.trans hb, hxy⟩

end OMA.Aux_mo_393300

theorem OMA.solution : type_of% @OMA.S_mo_393300.main := by
  intro p q hp hq
  obtain ⟨H, _, _, x, y, hx, hy, hxy⟩ := OMA.Aux_mo_393300.finite_pair p q hp hq
  let G := Subgroup.closure ({x, y} : Set H)
  let x' : G := ⟨x, Subgroup.subset_closure (by simp)⟩
  let y' : G := ⟨y, Subgroup.subset_closure (by simp)⟩
  refine ⟨G, inferInstance, inferInstance, x', y', ?_, ?_, ?_, ?_⟩
  · apply Subgroup.map_injective G.subtype_injective
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, G.range_subtype, Set.image_pair]
    rfl
  · exact (orderOf_injective G.subtype G.subtype_injective x').symm.trans hx
  · exact (orderOf_injective G.subtype G.subtype_injective y').symm.trans hy
  · exact (orderOf_injective G.subtype G.subtype_injective (x' * y')).symm.trans hxy
