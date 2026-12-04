import OMAStatements.S_arxiv_2303_13030

namespace OMA.P_arxiv_2303_13030

open OMA.S_arxiv_2303_13030
open Matrix

theorem solution : ∀ (m n : ℕ) {G H : Type*} [Group G] [Group H]
    (f : G →* H) (q : G) (q' : H)
    (x : Fin m → G) (Y : (Fin n → ℤ) → H)
    (Λ : Matrix (Fin m) (Fin m) ℤ) (Λ' : Matrix (Fin n) (Fin n) ℤ)
    (R : Matrix (Fin n) (Fin m) ℤ),
    f q = q' →
    Function.Injective (fun a : ℤ => q' ^ a) →
    (∀ i j, x i * x j = q ^ (Λ i j) * (x j * x i)) →
    (∀ a b, Y a * Y b = q' ^ (a ⬝ᵥ (Λ' *ᵥ b)) * (Y b * Y a)) →
    (∀ i, f (x i) = Y (fun k => R k i)) →
    Rᵀ * Λ' * R = Λ := by
  intro m n G H _ _ f q q' x Y Λ Λ' R hq hinj hx hY hf
  ext i j
  have h1 : f (x i * x j) = f (q ^ (Λ i j) * (x j * x i)) := congrArg f (hx i j)
  rw [map_mul, map_mul, map_mul, map_zpow, hq, hf i, hf j] at h1
  have h2 := hY (fun k => R k i) (fun k => R k j)
  have hpow : q' ^ ((fun k => R k i) ⬝ᵥ (Λ' *ᵥ (fun k => R k j))) = q' ^ (Λ i j) :=
    mul_right_cancel (h2.symm.trans h1)
  have hexp : (fun k => R k i) ⬝ᵥ (Λ' *ᵥ (fun k => R k j)) = Λ i j := hinj hpow
  rw [← hexp]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end OMA.P_arxiv_2303_13030

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13030.main := OMA.P_arxiv_2303_13030.solution
