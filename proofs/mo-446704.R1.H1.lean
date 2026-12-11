import OMAReductions.R_mo_446704_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_446704 (area areas)

namespace MO446704Generic

private noncomputable def chart (a : ℝ × ℝ) (r : ℝ) : ℝ × ℝ :=
  let u := (1 - r ^ 2) / (1 + r ^ 2)
  let v := 2 * r / (1 + r ^ 2)
  (a.1 * u - a.2 * v, a.2 * u + a.1 * v)

private noncomputable def ratio (s t : ℝ) : ℝ :=
  s * t * (t - s) / ((1 + s ^ 2) * (1 + t ^ 2))

private lemma chart_area (a : ℝ × ℝ) (ha : a.1 ^ 2 + a.2 ^ 2 = 1) (s t : ℝ) :
    area a (chart a s) (chart a t) = 2 * |ratio s t| := by
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hd : (chart a s).1 - a.1 = a.1 * (-2 * s ^ 2 / (1 + s ^ 2)) -
      a.2 * (2 * s / (1 + s ^ 2)) ∧
      (chart a s).2 - a.2 = a.2 * (-2 * s ^ 2 / (1 + s ^ 2)) +
      a.1 * (2 * s / (1 + s ^ 2)) := by
    constructor <;> dsimp [chart] <;> field_simp [hs] <;> ring
  have he : (chart a t).1 - a.1 = a.1 * (-2 * t ^ 2 / (1 + t ^ 2)) -
      a.2 * (2 * t / (1 + t ^ 2)) ∧
      (chart a t).2 - a.2 = a.2 * (-2 * t ^ 2 / (1 + t ^ 2)) +
      a.1 * (2 * t / (1 + t ^ 2)) := by
    constructor <;> dsimp [chart] <;> field_simp [ht] <;> ring
  unfold area
  rw [hd.1, hd.2, he.1, he.2]
  have hdet : (a.1 * (-2 * s ^ 2 / (1 + s ^ 2)) - a.2 * (2 * s / (1 + s ^ 2))) *
      (a.2 * (-2 * t ^ 2 / (1 + t ^ 2)) + a.1 * (2 * t / (1 + t ^ 2))) -
      (a.1 * (-2 * t ^ 2 / (1 + t ^ 2)) - a.2 * (2 * t / (1 + t ^ 2))) *
      (a.2 * (-2 * s ^ 2 / (1 + s ^ 2)) + a.1 * (2 * s / (1 + s ^ 2))) =
      4 * ratio s t := by
    calc
      _ = (a.1 ^ 2 + a.2 ^ 2) * (4 * ratio s t) := by
        unfold ratio
        field_simp [hs, ht]
        ring
      _ = _ := by rw [ha, one_mul]
  rw [hdet, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  ring

/-- A collision cannot have an index on the left that is absent on the right:
setting that coordinate to zero kills exactly one numerator. -/
private lemma index_covered {ι : Type} {t : ι → ℝ} (ht : AlgebraicIndependent ℚ t)
    {i j k l r : ι} (hkl : k ≠ l) (hr : r = i ∨ r = j)
    (h : |ratio (t i) (t j)| = |ratio (t k) (t l)|) : r = k ∨ r = l := by
  classical
  by_contra! hn
  let N (a b : ι) : MvPolynomial ι ℚ :=
    MvPolynomial.X a * MvPolynomial.X b * (MvPolynomial.X b - MvPolynomial.X a)
  let D (a b : ι) : MvPolynomial ι ℚ :=
    (1 + MvPolynomial.X a ^ 2) * (1 + MvPolynomial.X b ^ 2)
  have hs := congrArg (fun x : ℝ => x ^ 2) h
  simp only [ratio, sq_abs, div_pow] at hs
  have hp : N i j ^ 2 * D k l ^ 2 = N k l ^ 2 * D i j ^ 2 := by
    apply (algebraicIndependent_iff_injective_aeval.mp ht)
    simp only [N, D, map_pow, map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X]
    exact (div_eq_div_iff (by positivity) (by positivity)).mp hs
  let w := Function.update t r (0 : ℝ)
  have wk : w k = t k := Function.update_of_ne hn.1.symm 0 t
  have wl : w l = t l := Function.update_of_ne hn.2.symm 0 t
  have hw : w i * w j * (w j - w i) = 0 := by
    rcases hr with rfl | rfl <;> simp [w]
  have hspec := congrArg (fun p : MvPolynomial ι ℚ => MvPolynomial.aeval w p) hp
  simp only [N, D, map_pow, map_mul, map_sub, map_add, map_one, MvPolynomial.aeval_X,
    hw, wk, wl, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hspec
  have hnum : t k * t l * (t l - t k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ht.ne_zero k) (ht.ne_zero l))
      (sub_ne_zero.mpr (fun e => hkl (ht.injective e).symm))
  exact (mul_ne_zero (pow_ne_zero _ hnum) (by positivity)) hspec.symm

private lemma finite_areas (P : Finset (ℝ × ℝ)) : (areas P).Finite := by
  let S := (P : Set (ℝ × ℝ))
  have hS : S.Finite := P.finite_toSet
  refine ((hS.prod (hS.prod hS)).image
    (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => area q.1 q.2.1 q.2.2)).subset ?_
  rintro _ ⟨x, hx, y, hy, z, hz, _, _, _, rfl⟩
  exact ⟨(x, y, z), ⟨hx, hy, hz⟩, rfl⟩

end MO446704Generic

open MO446704Generic

theorem OMA.solution : OMA.R_mo_446704_R1.H1 := by
  classical
  intro P hP hunit hchart
  obtain ⟨a, ha, f, t, ht, hf⟩ := hchart
  let I := Fin (P.card - 1)
  let U : Finset I := Finset.univ
  let E := U.offDiag.image (Sym2.mk.uncurry)
  let F : Sym2 I → ℝ := Sym2.lift ⟨fun i j => area a (f i) (f j), by
    intro i j
    exact congrArg (fun x : ℝ => x / 2) (abs_sub_comm _ _)⟩
  have hpoint (i : I) : f i = chart a (t i) := (hf i).2.2
  have hform (i j : I) : F (Sym2.mk i j) = 2 * |ratio (t i) (t j)| := by
    change area a (f i) (f j) = _
    rw [hpoint i, hpoint j, chart_area a (hunit a ha)]
  have hrep {p : Sym2 I} (hp : p ∈ E) : ∃ i j : I, i ≠ j ∧ p = Sym2.mk i j := by
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨i, j, (Finset.mem_offDiag.mp hij).2.2, rfl⟩
  have hmaps : ∀ p ∈ (E : Set (Sym2 I)), F p ∈ areas P := by
    intro p hp
    obtain ⟨i, j, hij, rfl⟩ := hrep (Finset.mem_coe.mp hp)
    exact ⟨a, ha, f i, (hf i).1, f j, (hf j).1, (hf i).2.1.symm,
      (hf j).2.1.symm, fun e => hij (f.injective e), rfl⟩
  have hinj : Set.InjOn F (E : Set (Sym2 I)) := by
    intro p hp q hq hpq
    obtain ⟨i, j, hij, rfl⟩ := hrep (Finset.mem_coe.mp hp)
    obtain ⟨k, l, hkl, rfl⟩ := hrep (Finset.mem_coe.mp hq)
    rw [hform, hform] at hpq
    have he := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hpq
    have hi := index_covered ht hkl (r := i) (Or.inl rfl) he
    have hj := index_covered ht hkl (r := j) (Or.inr rfl) he
    apply Sym2.eq_iff.mpr
    rcases hi with hik | hil <;> rcases hj with hjk | hjl
    · exact (hij (hik.trans hjk.symm)).elim
    · exact Or.inl ⟨hik, hjl⟩
    · exact Or.inr ⟨hil, hjk⟩
    · exact (hij (hil.trans hjl.symm)).elim
  have hc := Set.ncard_le_ncard_of_injOn F hmaps hinj (finite_areas P)
  rw [Set.ncard_coe_finset] at hc
  have hcard : E.card = (P.card - 1).choose 2 := by
    dsimp only [E]
    rw [Sym2.card_image_offDiag]
    simp [U, I]
  rw [hcard] at hc
  have hreal : (((P.card - 1).choose 2 : ℕ) : ℝ) ≤ ((areas P).ncard : ℝ) := by
    exact_mod_cast hc
  rw [Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ P.card), Nat.cast_one] at hreal
  have hn : (3 : ℝ) ≤ P.card := by exact_mod_cast hP
  nlinarith [sq_nonneg ((P.card : ℝ) - 3)]
