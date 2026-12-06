import OMAStatements.S_mo_359733

namespace OMA.P_mo_359733

open OMA.S_mo_359733

private noncomputable abbrev ox (K : Type) [Field K] : MonoidAlgebra K T := MonoidAlgebra.of K T T.x
private noncomputable abbrev oy (K : Type) [Field K] : MonoidAlgebra K T := MonoidAlgebra.of K T T.y

private lemma ox_ox (K : Type) [Field K] : ox K * ox K = ox K := by
  dsimp [ox]; rw [← map_mul]; rfl

private lemma ox_oy (K : Type) [Field K] : ox K * oy K = ox K := by
  dsimp [ox, oy]; rw [← map_mul]; rfl

private lemma oy_ox (K : Type) [Field K] : oy K * ox K = oy K := by
  dsimp [ox, oy]; rw [← map_mul]; rfl

private lemma oy_oy (K : Type) [Field K] : oy K * oy K = oy K := by
  dsimp [oy]; rw [← map_mul]; rfl

private lemma decomp (K : Type) [Field K] (a : MonoidAlgebra K T) :
    ∃ c₀ c₁ c₂ : K, a = c₀ • (1 : MonoidAlgebra K T) + c₁ • ox K + c₂ • oy K := by
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    cases m with
    | one =>
      refine ⟨1, 0, 0, ?_⟩
      change MonoidAlgebra.of K T (1 : T) = _
      rw [map_one]
      simp
    | x =>
      refine ⟨0, 1, 0, ?_⟩
      simp [ox]
    | y =>
      refine ⟨0, 0, 1, ?_⟩
      simp [oy]
  | add x y hx hy =>
    rcases hx with ⟨c₀, c₁, c₂, rfl⟩
    rcases hy with ⟨d₀, d₁, d₂, rfl⟩
    refine ⟨c₀ + d₀, c₁ + d₁, c₂ + d₂, ?_⟩
    simp only [add_smul]
    abel
  | smul r x hx =>
    rcases hx with ⟨c₀, c₁, c₂, rfl⟩
    refine ⟨r * c₀, r * c₁, r * c₂, ?_⟩
    simp only [smul_add, smul_smul]

private lemma ox_ne_oy (K : Type) [Field K] : ox K ≠ oy K := by
  intro h
  have hc := congr_arg (fun z : MonoidAlgebra K T => z.coeff T.x) h
  change (MonoidAlgebra.single T.x (1 : K)).coeff T.x =
    (MonoidAlgebra.single T.y (1 : K)).coeff T.x at hc
  rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single] at hc
  simp at hc

private lemma sub_xy_ne_zero (K : Type) [Field K] : ox K - oy K ≠ 0 :=
  sub_ne_zero.mpr (ox_ne_oy K)

private lemma sand_zero (K : Type) [Field K] (a : MonoidAlgebra K T) :
    (ox K - oy K) * a * (ox K - oy K) = 0 := by
  rcases decomp K a with ⟨c₀, c₁, c₂, rfl⟩
  have h1 : (c₀ • (1 : MonoidAlgebra K T) + c₁ • ox K + c₂ • oy K) * (ox K - oy K) =
      c₀ • (ox K - oy K) := by
    simp only [add_mul, smul_mul_assoc, one_mul, mul_sub, ox_ox K, ox_oy K, oy_ox K, oy_oy K]
    rw [smul_sub]
    abel
  have h2 : (ox K - oy K) * (ox K - oy K) = 0 := by
    simp only [sub_mul, mul_sub, ox_ox K, ox_oy K, oy_ox K, oy_oy K, sub_self]
  rw [mul_assoc, h1, mul_smul_comm, h2, smul_zero]

private lemma eq_zero_of_smul_eq (K : Type) [Field K] {c : K} {u v : MonoidAlgebra K T}
    (hsm : c • u = c • v) (hne : u ≠ v) : c = 0 := by
  by_contra hc
  have h := congr_arg (fun z : MonoidAlgebra K T => c⁻¹ • z) hsm
  simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  exact hne h

private lemma center_eq_bot (K : Type) [Field K] :
    Subalgebra.center K (MonoidAlgebra K T) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro a ha
  rw [Subalgebra.mem_center_iff] at ha
  rcases decomp K a with ⟨c₀, c₁, c₂, rfl⟩
  have hx := ha (ox K)
  have hy := ha (oy K)
  have hlx : ox K * (c₀ • (1 : MonoidAlgebra K T) + c₁ • ox K + c₂ • oy K) =
      (c₀ + c₁ + c₂) • ox K := by
    simp only [mul_add, mul_smul_comm, mul_one, ox_ox K, ox_oy K, add_smul]
  have hrx : (c₀ • (1 : MonoidAlgebra K T) + c₁ • ox K + c₂ • oy K) * ox K =
      (c₀ + c₁) • ox K + c₂ • oy K := by
    simp only [add_mul, smul_mul_assoc, one_mul, ox_ox K, oy_ox K, add_smul]
  have hly : oy K * (c₀ • (1 : MonoidAlgebra K T) + c₁ • ox K + c₂ • oy K) =
      (c₀ + c₁ + c₂) • oy K := by
    simp only [mul_add, mul_smul_comm, mul_one, oy_ox K, oy_oy K, add_smul]
  have hry : (c₀ • (1 : MonoidAlgebra K T) + c₁ • ox K + c₂ • oy K) * oy K =
      c₁ • ox K + (c₀ + c₂) • oy K := by
    simp only [add_mul, smul_mul_assoc, one_mul, ox_oy K, oy_oy K, add_smul]
    abel
  rw [hlx, hrx] at hx
  rw [hly, hry] at hy
  have hc₂ : c₂ = 0 := by
    refine eq_zero_of_smul_eq K ?_ (ox_ne_oy K).symm
    have hsub := congr_arg (fun z : MonoidAlgebra K T => z - (c₀ + c₁) • ox K) hx
    have hl : (c₀ + c₁) • ox K + c₂ • oy K - (c₀ + c₁) • ox K = c₂ • oy K := by abel
    have hr : (c₀ + c₁ + c₂) • ox K - (c₀ + c₁) • ox K = c₂ • ox K := by
      simp only [add_smul]; abel
    rw [hl, hr] at hsub
    exact hsub.symm
  have hc₁ : c₁ = 0 := by
    refine eq_zero_of_smul_eq K ?_ (ox_ne_oy K)
    have hsub := congr_arg (fun z : MonoidAlgebra K T => z - (c₀ + c₂) • oy K) hy
    have hl : c₁ • ox K + (c₀ + c₂) • oy K - (c₀ + c₂) • oy K = c₁ • ox K := by abel
    have hr : (c₀ + c₁ + c₂) • oy K - (c₀ + c₂) • oy K = c₁ • oy K := by
      simp only [add_smul]; abel
    rw [hl, hr] at hsub
    exact hsub.symm
  refine Algebra.mem_bot.mpr ⟨c₀, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, hc₁, hc₂, zero_smul, zero_smul, add_zero, add_zero]

end OMA.P_mo_359733

open OMA.S_mo_359733 OMA.P_mo_359733 in
theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  refine ⟨center_eq_bot K, sand_zero K, sub_xy_ne_zero K, ?_⟩
  intro hvnr
  rcases hvnr (ox K - oy K) with ⟨b, hb⟩
  rw [sand_zero K b] at hb
  exact sub_xy_ne_zero K hb
