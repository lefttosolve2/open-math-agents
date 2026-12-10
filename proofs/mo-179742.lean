import OMAStatements.S_mo_179742
import Mathlib

/-!
The map `m ↦ 2m + 1` sends triangular representations to odd-square ones, because
`(2m + 1)² = 8 · tri m + 1`. So `∑ (2 f i + 1)² = 8 ∑ tri (f i) + k`. The inverse is `g ↦ (g - 1) / 2`.
-/

namespace OMA.P179742

open OMA.S_mo_179742

lemma tri_mul (m : ℕ) : 8 * tri m = 4 * m * m + 4 * m := by
  unfold tri
  have h2 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
  obtain ⟨c, hc⟩ := h2
  rw [hc, Nat.mul_div_cancel_left _ (by norm_num)]
  nlinarith [hc]

lemma sq_odd (m : ℕ) : (2 * m + 1) ^ 2 = 8 * tri m + 1 := by
  rw [tri_mul]; ring

lemma sum_sq (k : ℕ) (f : Fin k → ℕ) :
    ∑ i, (2 * f i + 1) ^ 2 = 8 * ∑ i, tri (f i) + k := by
  simp only [sq_odd, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

def toOdd (n k : ℕ) : TriRep n k → OddRep n k := fun f =>
  ⟨fun i => 2 * f.1 i + 1, fun i => ⟨f.1 i, rfl⟩, by rw [sum_sq, f.2]⟩

def ofOdd (n k : ℕ) (g : OddRep n k) : TriRep n k := by
  refine ⟨fun i => (g.1 i - 1) / 2, ?_⟩
  have hg : ∀ i, 2 * ((g.1 i - 1) / 2) + 1 = g.1 i := fun i => by
    obtain ⟨m, hm⟩ := g.2.1 i; rw [hm]; omega
  have h' : ∑ i, (2 * ((g.1 i - 1) / 2) + 1) ^ 2 = 8 * n + k := by
    simp only [hg]; exact g.2.2
  rw [sum_sq] at h'
  show ∑ i, tri ((g.1 i - 1) / 2) = n
  omega

def equiv (n k : ℕ) : TriRep n k ≃ OddRep n k where
  toFun := toOdd n k
  invFun := ofOdd n k
  left_inv f := by
    apply Subtype.ext; funext i; simp [toOdd, ofOdd]
  right_inv g := by
    apply Subtype.ext; funext i
    obtain ⟨m, hm⟩ := g.2.1 i
    simp only [toOdd, ofOdd]; rw [hm]; omega

end OMA.P179742

theorem OMA.solution : type_of% @OMA.S_mo_179742.main := fun n k =>
  ⟨⟨OMA.P179742.equiv n k⟩, Nat.card_congr (OMA.P179742.equiv n k)⟩
