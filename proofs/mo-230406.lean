import OMAStatements.S_mo_230406
import Mathlib

namespace OMA.B230406

open Matrix OMA.S_mo_230406

section

variable {R : Type} [CommRing R] (ε : R)

def R2 (a b : R) : Matrix (Fin 2) (Fin 2) R := !![a, b * ε; b, a]

def S2 (a b : R) : Matrix (Fin 2) (Fin 2) R := !![a, b * ε; -b, -a]

theorem RR_mul (a b c d : R) : R2 ε a b * R2 ε c d = R2 ε (a * c + ε * b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem RS_mul (a b c d : R) : R2 ε a b * S2 ε c d = S2 ε (a * c - ε * b * d) (a * d - b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R2, S2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem SR_mul (a b c d : R) : S2 ε a b * R2 ε c d = S2 ε (a * c + ε * b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R2, S2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem SS_mul (a b c d : R) : S2 ε a b * S2 ε c d = R2 ε (a * c - ε * b * d) (a * d - b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R2, S2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem R2_one : R2 ε (1 : R) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R2]

theorem R2_congr {a b c d : R} (h1 : a = c) (h2 : b = d) : R2 ε a b = R2 ε c d := by
  rw [h1, h2]

theorem S2_congr {a b c d : R} (h1 : a = c) (h2 : b = d) : S2 ε a b = S2 ε c d := by
  rw [h1, h2]

theorem R_inv (x : GL (Fin 2) R) (a b : R) (h : x.val = R2 ε a b) :
    ∃ r : R, (a ^ 2 - ε * b ^ 2) * r = 1 ∧ (x⁻¹).val = R2 ε (r * a) (-(r * b)) := by
  have hdet : IsUnit (x.val).det := Matrix.isUnits_det_units x
  rw [h] at hdet
  have hd : (R2 ε a b).det = a ^ 2 - ε * b ^ 2 := by
    simp [R2, Matrix.det_fin_two_of]; ring
  rw [hd] at hdet
  obtain ⟨r, hr⟩ := hdet.exists_right_inv
  refine ⟨r, hr, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [h, RR_mul, ← R2_one ε]
  exact R2_congr ε (by linear_combination hr) (by ring)

theorem S_inv (x : GL (Fin 2) R) (a b : R) (h : x.val = S2 ε a b) :
    ∃ r : R, (a ^ 2 - ε * b ^ 2) * r = 1 ∧ (x⁻¹).val = S2 ε (r * a) (r * b) := by
  have hdet : IsUnit (x.val).det := Matrix.isUnits_det_units x
  rw [h] at hdet
  have hd : (S2 ε a b).det = -(a ^ 2 - ε * b ^ 2) := by
    simp [S2, Matrix.det_fin_two_of]; ring
  rw [hd] at hdet
  obtain ⟨r, hr⟩ := hdet.exists_right_inv
  refine ⟨-r, by linear_combination hr, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [h, SS_mul, ← R2_one ε]
  exact R2_congr ε (by linear_combination hr) (by ring)

def PH (g : GL (Fin 2) R) : Prop := (∃ a b : R, g.val = R2 ε a b) ∨ (∃ a b : R, g.val = S2 ε a b)

theorem H_sub (g : GL (Fin 2) R) (hg : g ∈ H ε) : PH ε g := by
  refine Subgroup.closure_induction (p := fun g _ => PH ε g) (fun x hx => ?_) ?_
    (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_) hg
  · obtain ⟨a, b, h | h⟩ := hx
    · exact Or.inl ⟨a, b, h⟩
    · exact Or.inr ⟨a, b, h⟩
  · exact Or.inl ⟨1, 0, by rw [R2_one]; rfl⟩
  · rcases hx with ⟨a, b, hx⟩ | ⟨a, b, hx⟩ <;> rcases hy with ⟨c, d, hy⟩ | ⟨c, d, hy⟩
    · exact Or.inl ⟨_, _, by rw [Units.val_mul, hx, hy, RR_mul]⟩
    · exact Or.inr ⟨_, _, by rw [Units.val_mul, hx, hy, RS_mul]⟩
    · exact Or.inr ⟨_, _, by rw [Units.val_mul, hx, hy, SR_mul]⟩
    · exact Or.inl ⟨_, _, by rw [Units.val_mul, hx, hy, SS_mul]⟩
  · rcases hx with ⟨a, b, hx⟩ | ⟨a, b, hx⟩
    · obtain ⟨r, _, hr⟩ := R_inv ε x a b hx
      exact Or.inl ⟨_, _, hr⟩
    · obtain ⟨r, _, hr⟩ := S_inv ε x a b hx
      exact Or.inr ⟨_, _, hr⟩

def QK (g : GL (Fin 2) R) : Prop :=
  ∃ a b u : R, (a ^ 2 - ε * b ^ 2) * u = 1 ∧
    g.val = !![u * (a ^ 2 + ε * b ^ 2), u * (2 * a * b) * ε;
               u * (2 * a * b), u * (a ^ 2 + ε * b ^ 2)]

theorem QK_iff (g : GL (Fin 2) R) : QK ε g ↔ ∃ a b u : R, (a ^ 2 - ε * b ^ 2) * u = 1 ∧
    g.val = R2 ε (u * (a ^ 2 + ε * b ^ 2)) (u * (2 * a * b)) := Iff.rfl

theorem QK_one : QK ε (1 : GL (Fin 2) R) := by
  rw [QK_iff]
  refine ⟨1, 0, 1, by ring, ?_⟩
  rw [Units.val_one, ← R2_one ε]
  exact R2_congr ε (by ring) (by ring)

theorem QK_mul (x y : GL (Fin 2) R) (hx : QK ε x) (hy : QK ε y) : QK ε (x * y) := by
  rw [QK_iff] at hx hy ⊢
  obtain ⟨a, b, u, hu, hx⟩ := hx
  obtain ⟨c, d, v, hv, hy⟩ := hy
  have hn : ((a * c + ε * b * d) ^ 2 - ε * (a * d + b * c) ^ 2) * (u * v) = 1 := by
    linear_combination (c ^ 2 - ε * d ^ 2) * v * hu + hv
  refine ⟨a * c + ε * b * d, a * d + b * c, u * v, hn, ?_⟩
  rw [Units.val_mul, hx, hy, RR_mul]
  exact R2_congr ε (by ring) (by ring)

theorem QK_inv (x : GL (Fin 2) R) (hx : QK ε x) : QK ε x⁻¹ := by
  rw [QK_iff] at hx ⊢
  obtain ⟨a, b, u, hu, hx⟩ := hx
  refine ⟨a, -b, u, by linear_combination hu, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [hx, RR_mul, ← R2_one ε]
  exact R2_congr ε (by linear_combination (u * (a ^ 2 - ε * b ^ 2) + 1) * hu) (by ring)

theorem QK_comm (x y : GL (Fin 2) R) (hx : PH ε x) (hy : PH ε y) :
    QK ε (x * y * x⁻¹ * y⁻¹) := by
  rw [QK_iff]
  rcases hx with ⟨a, b, hx⟩ | ⟨a, b, hx⟩ <;> rcases hy with ⟨c, d, hy⟩ | ⟨c, d, hy⟩
  · obtain ⟨r, hr, hxi⟩ := R_inv ε x a b hx
    obtain ⟨s, hs, hyi⟩ := R_inv ε y c d hy
    refine ⟨1, 0, 1, by ring, ?_⟩
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hx, hy, hxi, hyi, RR_mul, RR_mul, RR_mul]
    exact R2_congr ε (by linear_combination (c * c * s - ε * d * d * s) * hr + hs)
      (by ring)
  · obtain ⟨r, hr, hxi⟩ := R_inv ε x a b hx
    obtain ⟨s, hs, hyi⟩ := S_inv ε y c d hy
    refine ⟨a, b, r, hr, ?_⟩
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hx, hy, hxi, hyi, RS_mul, SR_mul, SS_mul]
    exact R2_congr ε (by linear_combination (a ^ 2 * r + ε * b ^ 2 * r) * hs)
      (by linear_combination (2 * a * b * r) * hs)
  · obtain ⟨r, hr, hxi⟩ := S_inv ε x a b hx
    obtain ⟨s, hs, hyi⟩ := R_inv ε y c d hy
    refine ⟨c, -d, s, by linear_combination hs, ?_⟩
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hx, hy, hxi, hyi, SR_mul, SS_mul, RR_mul]
    exact R2_congr ε (by linear_combination (c ^ 2 * s + ε * d ^ 2 * s) * hr)
      (by linear_combination (-(2 * c * d * s)) * hr)
  · obtain ⟨r, hr, hxi⟩ := S_inv ε x a b hx
    obtain ⟨s, hs, hyi⟩ := S_inv ε y c d hy
    refine ⟨a * c - ε * b * d, a * d - b * c, r * s,
      by linear_combination (c ^ 2 - ε * d ^ 2) * s * hr + hs, ?_⟩
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hx, hy, hxi, hyi, SS_mul, RS_mul, SS_mul]
    exact R2_congr ε (by ring) (by ring)

theorem forward (g : GL (Fin 2) R) (hg : g ∈ ⁅H ε, H ε⁆) : QK ε g := by
  rw [Subgroup.commutator_def] at hg
  refine Subgroup.closure_induction (p := fun g _ => QK ε g) (fun x hx => ?_) (QK_one ε)
    (fun x y _ _ hx hy => QK_mul ε x y hx hy) (fun x _ hx => QK_inv ε x hx) hg
  obtain ⟨g1, h1, g2, h2, rfl⟩ := hx
  rw [commutatorElement_def]
  exact QK_comm ε g1 g2 (H_sub ε g1 h1) (H_sub ε g2 h2)

theorem backward (g : GL (Fin 2) R) (hg : QK ε g) : g ∈ ⁅H ε, H ε⁆ := by
  rw [QK_iff] at hg
  obtain ⟨a, b, u, hu, hg⟩ := hg
  let t : GL (Fin 2) R := ⟨R2 ε a b, R2 ε (u * a) (-(u * b)),
    by rw [RR_mul, ← R2_one ε]; exact R2_congr ε (by linear_combination hu) (by ring),
    by rw [RR_mul, ← R2_one ε]; exact R2_congr ε (by linear_combination hu) (by ring)⟩
  let σ : GL (Fin 2) R := ⟨S2 ε 1 0, S2 ε 1 0,
    by rw [SS_mul, ← R2_one ε]; exact R2_congr ε (by ring) (by ring),
    by rw [SS_mul, ← R2_one ε]; exact R2_congr ε (by ring) (by ring)⟩
  have ht : t ∈ H ε := Subgroup.subset_closure ⟨a, b, Or.inl rfl⟩
  have hσ : σ ∈ H ε := Subgroup.subset_closure ⟨1, 0, Or.inr rfl⟩
  have hc := Subgroup.commutator_mem_commutator ht hσ
  have he : g = t * σ * t⁻¹ * σ⁻¹ := by
    apply Units.ext
    rw [hg, Units.val_mul, Units.val_mul, Units.val_mul]
    have e1 : (t⁻¹ : GL (Fin 2) R).val = R2 ε (u * a) (-(u * b)) := rfl
    have e2 : (σ⁻¹ : GL (Fin 2) R).val = S2 ε 1 0 := rfl
    rw [e1, e2]
    show R2 ε _ _ = R2 ε a b * S2 ε 1 0 * R2 ε (u * a) (-(u * b)) * S2 ε 1 0
    rw [RS_mul, SR_mul, SS_mul]
    exact R2_congr ε (by ring) (by ring)
  rw [he, ← commutatorElement_def]
  exact hc

end

end OMA.B230406

open OMA.B230406 in
theorem OMA.solution : type_of% @OMA.S_mo_230406.main := by
  intro p n _ ε g
  exact ⟨fun h => forward ε g h, fun h => backward ε g h⟩
