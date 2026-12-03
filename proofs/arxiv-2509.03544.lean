import OMAStatements.S_arxiv_2509_03544
import Mathlib.Data.Fintype.BigOperators

private abbrev D := DihedralGroup 5

private abbrev valid (x : D × D × D × D) : Prop :=
  x.2.1 = x.1⁻¹ * x.2.2.1 * x.1 ∧ x.2.2.1 = x.2.2.2⁻¹ * x.2.1 * x.2.2.2 ∧
    x.1 = x.2.2.1⁻¹ * x.1 * x.2.2.1 ∧ x.2.2.2 = x.2.2.1⁻¹ * x.2.2.2 * x.2.2.1

private abbrev paired (x : D × D × D) : Prop :=
  x.1 * x.2.1 = x.2.1 * x.1 ∧ x.2.2 * x.2.1 = x.2.1 * x.2.2

private def duplicateMiddle : D × D × D ↪ D × D × D × D where
  toFun x := (x.1, x.2.1, x.2.1, x.2.2)
  inj' := by
    intro x y h
    exact Prod.ext (congrArg (fun v : D × D × D × D => v.1) h)
      (Prod.ext (congrArg (fun v : D × D × D × D => v.2.2.1) h)
        (congrArg (fun v : D × D × D × D => v.2.2.2) h))

private theorem fixed_conjugation (g x : D) :
    g⁻¹ * x * g = x ↔ x * g = g * x := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]

private theorem valid_eq_map : (Finset.univ.filter valid) =
    (Finset.univ.filter paired).map duplicateMiddle := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rcases x with ⟨u, v, w, y⟩
    rintro ⟨hv, _, hu, hy⟩
    have hu' := (fixed_conjugation w u).mp hu.symm
    have hy' := (fixed_conjugation w y).mp hy.symm
    have hvw := hv.trans ((fixed_conjugation u w).mpr hu'.symm)
    change v = w at hvw
    subst v
    exact ⟨(u, w, y), ⟨hu', hy'⟩, rfl⟩
  · rintro ⟨⟨u, w, y⟩, ⟨hu, hy⟩, rfl⟩
    exact ⟨((fixed_conjugation u w).mpr hu.symm).symm,
      ((fixed_conjugation y w).mpr hy.symm).symm,
      ((fixed_conjugation w u).mpr hu).symm, ((fixed_conjugation w y).mpr hy).symm⟩

private theorem paired_card_eq_sum : (Finset.univ.filter paired).card =
    ∑ w : D, (Finset.univ.filter (fun u : D => u * w = w * u)).card ^ 2 := by
  let e : {x : D × D × D // paired x} ≃
      Σ w : D, {u : D // u * w = w * u} × {v : D // v * w = w * v} :=
    { toFun := fun x => ⟨x.1.2.1, ⟨x.1.1, x.2.1⟩, ⟨x.1.2.2, x.2.2⟩⟩
      invFun := fun x => ⟨(x.2.1.1, x.1, x.2.2.1), x.2.1.2, x.2.2.2⟩
      left_inv := by rintro ⟨⟨u, w, v⟩, _⟩; rfl
      right_inv := by rintro ⟨w, ⟨u, _⟩, ⟨v, _⟩⟩; rfl }
  rw [← Fintype.card_subtype paired, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_subtype, pow_two]

set_option maxRecDepth 4096 in
private theorem centralizer_square_sum :
    (∑ w : D, (Finset.univ.filter (fun u : D => u * w = w * u)).card ^ 2) = 220 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_03544.main) := by
  intro h
  change (Finset.univ.filter valid).card = 160 at h
  rw [valid_eq_map, Finset.card_map, paired_card_eq_sum, centralizer_square_sum] at h
  omega
