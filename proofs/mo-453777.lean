import OMAStatements.S_mo_453777
import Mathlib

namespace OMA.X_mo_453777
open OMA.S_mo_453777

def Rg : Type := ℕ → ℤ

instance : CommRing Rg := Pi.commRing

lemma mul_ap (a b : Rg) (k : ℕ) : (a * b) k = a k * b k := rfl
lemma add_ap (a b : Rg) (k : ℕ) : (a + b) k = a k + b k := rfl
lemma pow_ap (a : Rg) (n k : ℕ) : (a ^ n) k = a k ^ n := rfl
lemma nat_ap (p k : ℕ) : (p : Rg) k = p := rfl
lemma int_ap (z : ℤ) (k : ℕ) : (z : Rg) k = z := rfl
lemma one_ap (k : ℕ) : (1 : Rg) k = 1 := rfl
lemma zero_ap (k : ℕ) : (0 : Rg) k = 0 := rfl
lemma ext' (a b : Rg) (h : ∀ k, a k = b k) : a = b := funext h

/-- truncation to the first `m` coordinates -/
def trunc (v : ℕ → Rg) (m : ℕ) : ℕ → Rg := fun n => if n < m then v n else 0

lemma trunc_zero_of (μ : (ℕ → Rg) →ₗ[Rg] Rg) (hμ : ∀ i : ℕ, μ (Pi.single i 1) = 0)
    (v : ℕ → Rg) : ∀ m, μ (trunc v m) = 0 := by
  intro m
  induction m with
  | zero =>
    have : trunc v 0 = 0 := by
      funext n
      simp [trunc]
    rw [this, map_zero]
  | succ m ih =>
    have : trunc v (m + 1) = trunc v m + v m • (Pi.single m (1 : Rg) : ℕ → Rg) := by
      funext n
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      unfold trunc
      by_cases hn : n = m
      · subst hn
        simp
      · rw [Pi.single_eq_of_ne hn]
        by_cases hlt : n < m
        · rw [if_pos hlt, if_pos (by omega)]
          simp
        · rw [if_neg hlt, if_neg (by omega)]
          simp
    rw [this, map_add, map_smul, ih, hμ, smul_zero, add_zero]

lemma int_zero_of_pow_dvd (p : ℕ) (hp : 2 ≤ p) (x : ℤ) (h : ∀ m : ℕ, (p : ℤ) ^ m ∣ x) :
    x = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h x.natAbs)
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.lt_pow_self (by omega)

lemma zero_of_div (μ : (ℕ → Rg) →ₗ[Rg] Rg) (hμ : ∀ i : ℕ, μ (Pi.single i 1) = 0)
    (p : ℕ) (hp : 2 ≤ p) (v : ℕ → Rg) (a : ℕ → Rg)
    (ha : ∀ n, v n = (p : Rg) ^ n * a n) : μ v = 0 := by
  have key : ∀ m : ℕ, ∃ w : ℕ → Rg, μ v = (p : Rg) ^ m * μ w := by
    intro m
    let w : ℕ → Rg := fun n => if n < m then 0 else (p : Rg) ^ (n - m) * a n
    refine ⟨w, ?_⟩
    have hv : v = trunc v m + ((p : Rg) ^ m) • w := by
      funext n
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      unfold trunc
      by_cases hlt : n < m
      · simp only [w, if_pos hlt]
        simp
      · simp only [w, if_neg hlt]
        rw [zero_add, ha n, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hv, map_add, map_smul, trunc_zero_of μ hμ v m, zero_add, smul_eq_mul]
  apply ext'
  intro k
  rw [zero_ap]
  apply int_zero_of_pow_dvd p hp
  intro m
  obtain ⟨w, hw⟩ := key m
  rw [hw, mul_ap, pow_ap, nat_ap]
  exact Dvd.intro _ rfl

lemma prespeckerian : Prespeckerian Rg := by
  intro μ hμ
  apply LinearMap.ext
  intro v
  have hcop : ∀ n : ℕ, ∃ u w : ℤ, u * 2 ^ n + w * 3 ^ n = 1 := by
    intro n
    have h23 : IsCoprime (2 : ℤ) 3 := Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)
    exact (h23.pow (m := n) (n := n))
  choose u w huw using hcop
  let y : ℕ → Rg := fun n => ((2 : ℕ) : Rg) ^ n * ((u n : Rg) * v n)
  let z : ℕ → Rg := fun n => ((3 : ℕ) : Rg) ^ n * ((w n : Rg) * v n)
  have hvyz : v = y + z := by
    funext n
    apply ext'
    intro k
    rw [Pi.add_apply, add_ap]
    simp only [y, z, mul_ap, pow_ap, nat_ap, int_ap]
    have := huw n
    push_cast
    linear_combination (-(v n k)) * this
  have hy : μ y = 0 := zero_of_div μ hμ 2 le_rfl y (fun n => (u n : Rg) * v n)
    (fun n => rfl)
  have hz : μ z = 0 := zero_of_div μ hμ 3 (by norm_num) z (fun n => (w n : Rg) * v n)
    (fun n => rfl)
  rw [hvyz, map_add, hy, hz, add_zero]
  rfl

def diag : (ℕ → Rg) →ₗ[Rg] Rg where
  toFun v := fun n => v n n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma not_speckerian : ¬ Speckerian Rg := by
  intro h
  obtain ⟨x, hx⟩ := h diag
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset x.support
  have h1 := congrArg (fun r : Rg => r j) (hx (Pi.single j 1))
  have hl : diag (Pi.single j (1 : Rg)) j = 1 := by
    show (Pi.single j (1 : Rg) : ℕ → Rg) j j = 1
    rw [Pi.single_eq_same]
    rfl
  have hr : (x.sum fun i a => (Pi.single j (1 : Rg) : ℕ → Rg) i * a) = 0 := by
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    rw [Pi.single_eq_of_ne hij, zero_mul]
  rw [hl, hr, zero_ap] at h1
  exact one_ne_zero h1

end OMA.X_mo_453777

theorem OMA.solution : type_of% @OMA.S_mo_453777.main :=
  ⟨OMA.X_mo_453777.Rg, inferInstance, OMA.X_mo_453777.prespeckerian,
    OMA.X_mo_453777.not_speckerian⟩
