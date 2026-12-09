import OMAReductions.R_Green17_green_17_variants_bklm_R2
import Mathlib

/-!
Proof of `OMA.R_Green17_green_17_variants_bklm_R2.H1`:
BKLM24 Theorem 7 (`arXiv:2411.15133`) for the restricted 3-AP distribution on `𝔽₃`:
3-wise correlation of 1-bounded functions `f, g, h : 𝔽₃ n → ℝ` forces a large expected
swap norm of a random restriction of `f`.

Concretely, we prove `H1` with `α = 1 / 1536`, `c = 1`, `D = 32` via:
1. Two `r = 2` path tricks (`y`-path trick followed by `x`-path trick), each proved by
   two applications of Cauchy–Schwarz, giving `ε^16 ≤ corr3 μ₂ (f ⊗ f ⊗ f) g' h'`.
2. An explicit swap-symmetric sub-distribution `μ⁻` supported on 18 triples with
   `α * μ⁻ ≤ μ₂` and uniform first and third `x`-marginals on `ZMod 3`.
3. Mixture decomposition `μ₂ = α μ⁻ + (1 - α) ν`, swap-averaging on `μ⁻`, and the
   swap-norm Cauchy–Schwarz inequality `swap4(F₁, F₂) ≤ (swap4(F₁, F₁) + swap4(F₂, F₂)) / 2`.
-/

noncomputable section

namespace Green17BklmR2H1

open Finset

/- ### Part 1: Finite 3-way distributions and Cauchy–Schwarz helpers -/

structure Dist3 (A B C : Type*) [Fintype A] [Fintype B] [Fintype C] where
  pmf : A → B → C → ℝ
  nonneg : ∀ a b c, 0 ≤ pmf a b c
  sum_eq_one : ∑ a, ∑ b, ∑ c, pmf a b c = 1

namespace Dist3

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def margA (μ : Dist3 A B C) (a : A) : ℝ := ∑ b, ∑ c, μ.pmf a b c
def margB (μ : Dist3 A B C) (b : B) : ℝ := ∑ a, ∑ c, μ.pmf a b c
def margC (μ : Dist3 A B C) (c : C) : ℝ := ∑ a, ∑ b, μ.pmf a b c

lemma margA_nonneg (μ : Dist3 A B C) (a : A) : 0 ≤ μ.margA a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => μ.nonneg _ _ _

lemma margB_nonneg (μ : Dist3 A B C) (b : B) : 0 ≤ μ.margB b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => μ.nonneg _ _ _

lemma margC_nonneg (μ : Dist3 A B C) (c : C) : 0 ≤ μ.margC c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => μ.nonneg _ _ _

lemma sum_margA (μ : Dist3 A B C) : ∑ a, μ.margA a = 1 := μ.sum_eq_one

lemma sum_margB (μ : Dist3 A B C) : ∑ b, μ.margB b = 1 := by
  unfold margB
  rw [Finset.sum_comm]
  exact μ.sum_eq_one

lemma sum_margC (μ : Dist3 A B C) : ∑ c, μ.margC c = 1 := by
  unfold margC
  rw [Finset.sum_comm]
  calc ∑ a, ∑ c, ∑ b, μ.pmf a b c
      = ∑ a, ∑ b, ∑ c, μ.pmf a b c := by
        congr 1; ext a; exact Finset.sum_comm
    _ = 1 := μ.sum_eq_one

lemma margB_le_one (μ : Dist3 A B C) (b : B) : μ.margB b ≤ 1 := by
  rw [← μ.sum_margB]
  exact Finset.single_le_sum (fun b' _ => μ.margB_nonneg b') (Finset.mem_univ b)

lemma margC_le_one (μ : Dist3 A B C) (c : C) : μ.margC c ≤ 1 := by
  rw [← μ.sum_margC]
  exact Finset.single_le_sum (fun c' _ => μ.margC_nonneg c') (Finset.mem_univ c)

lemma pmf_le_margB (μ : Dist3 A B C) (a : A) (b : B) (c : C) : μ.pmf a b c ≤ μ.margB b := by
  unfold margB
  calc μ.pmf a b c ≤ ∑ c', μ.pmf a b c' :=
        Finset.single_le_sum (fun c' _ => μ.nonneg a b c') (Finset.mem_univ c)
    _ ≤ ∑ a', ∑ c', μ.pmf a' b c' :=
        Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun c' _ => μ.nonneg a' b c')
          (Finset.mem_univ a)

lemma pmf_le_margC (μ : Dist3 A B C) (a : A) (b : B) (c : C) : μ.pmf a b c ≤ μ.margC c := by
  unfold margC
  calc μ.pmf a b c ≤ ∑ b', μ.pmf a b' c :=
        Finset.single_le_sum (fun b' _ => μ.nonneg a b' c) (Finset.mem_univ b)
    _ ≤ ∑ a', ∑ b', μ.pmf a' b' c :=
        Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => μ.nonneg a' b' c)
          (Finset.mem_univ a)

lemma pmf_eq_zero_of_margB_eq_zero (μ : Dist3 A B C) {a : A} {b : B} {c : C}
    (hb : μ.margB b = 0) : μ.pmf a b c = 0 :=
  le_antisymm (hb ▸ μ.pmf_le_margB a b c) (μ.nonneg a b c)

lemma pmf_eq_zero_of_margC_eq_zero (μ : Dist3 A B C) {a : A} {b : B} {c : C}
    (hc : μ.margC c = 0) : μ.pmf a b c = 0 :=
  le_antisymm (hc ▸ μ.pmf_le_margC a b c) (μ.nonneg a b c)

def prodPmf (μ : Dist3 A B C) {n : ℕ} (x : Fin n → A) (y : Fin n → B) (z : Fin n → C) : ℝ :=
  ∏ i, μ.pmf (x i) (y i) (z i)

def prodMargA (μ : Dist3 A B C) {n : ℕ} (x : Fin n → A) : ℝ := ∏ i, μ.margA (x i)
def prodMargB (μ : Dist3 A B C) {n : ℕ} (y : Fin n → B) : ℝ := ∏ i, μ.margB (y i)
def prodMargC (μ : Dist3 A B C) {n : ℕ} (z : Fin n → C) : ℝ := ∏ i, μ.margC (z i)

lemma prodPmf_nonneg (μ : Dist3 A B C) {n : ℕ} (x : Fin n → A) (y : Fin n → B) (z : Fin n → C) :
    0 ≤ μ.prodPmf x y z :=
  Finset.prod_nonneg fun _ _ => μ.nonneg _ _ _

lemma prodMargA_nonneg (μ : Dist3 A B C) {n : ℕ} (x : Fin n → A) : 0 ≤ μ.prodMargA x :=
  Finset.prod_nonneg fun _ _ => μ.margA_nonneg _

lemma prodMargB_nonneg (μ : Dist3 A B C) {n : ℕ} (y : Fin n → B) : 0 ≤ μ.prodMargB y :=
  Finset.prod_nonneg fun _ _ => μ.margB_nonneg _

lemma prodMargC_nonneg (μ : Dist3 A B C) {n : ℕ} (z : Fin n → C) : 0 ≤ μ.prodMargC z :=
  Finset.prod_nonneg fun _ _ => μ.margC_nonneg _

lemma sum_prodMargB (μ : Dist3 A B C) (n : ℕ) : ∑ y : Fin n → B, μ.prodMargB y = 1 := by
  unfold prodMargB
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => μ.margB b)]
  simp [μ.sum_margB]

lemma sum_prodMargC (μ : Dist3 A B C) (n : ℕ) : ∑ z : Fin n → C, μ.prodMargC z = 1 := by
  unfold prodMargC
  rw [← Fintype.prod_sum (fun (_ : Fin n) c => μ.margC c)]
  simp [μ.sum_margC]

lemma sum_prodPmf_B (μ : Dist3 A B C) {n : ℕ} (y : Fin n → B) :
    ∑ x : Fin n → A, ∑ z : Fin n → C, μ.prodPmf x y z = μ.prodMargB y := by
  unfold prodPmf prodMargB margB
  rw [Fintype.prod_sum (fun i a => ∑ c, μ.pmf a (y i) c)]
  refine Finset.sum_congr rfl fun x _ => (Fintype.prod_sum (fun i c => μ.pmf (x i) (y i) c)).symm

lemma sum_prodPmf_C (μ : Dist3 A B C) {n : ℕ} (z : Fin n → C) :
    ∑ x : Fin n → A, ∑ y : Fin n → B, μ.prodPmf x y z = μ.prodMargC z := by
  unfold prodPmf prodMargC margC
  rw [Fintype.prod_sum (fun i a => ∑ b, μ.pmf a b (z i))]
  refine Finset.sum_congr rfl fun x _ => (Fintype.prod_sum (fun i b => μ.pmf (x i) b (z i))).symm

lemma sum_prodPmf_A (μ : Dist3 A B C) {n : ℕ} (x : Fin n → A) :
    ∑ y : Fin n → B, ∑ z : Fin n → C, μ.prodPmf x y z = μ.prodMargA x := by
  unfold prodPmf prodMargA margA
  rw [Fintype.prod_sum (fun i b => ∑ c, μ.pmf (x i) b c)]
  refine Finset.sum_congr rfl fun y _ => (Fintype.prod_sum (fun i c => μ.pmf (x i) (y i) c)).symm

lemma sum_prodPmf (μ : Dist3 A B C) (n : ℕ) :
    ∑ x : Fin n → A, ∑ y : Fin n → B, ∑ z : Fin n → C, μ.prodPmf x y z = 1 := by
  simp_rw [μ.sum_prodPmf_A]
  unfold prodMargA
  rw [← Fintype.prod_sum (fun (_ : Fin n) a => μ.margA a)]
  simp [μ.sum_margA]

lemma prodPmf_eq_zero_of_prodMargB_eq_zero (μ : Dist3 A B C) {n : ℕ}
    {x : Fin n → A} {y : Fin n → B} {z : Fin n → C}
    (hy : μ.prodMargB y = 0) : μ.prodPmf x y z = 0 := by
  rw [← μ.sum_prodPmf_B y] at hy
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
    Finset.sum_nonneg fun z' _ => μ.prodPmf_nonneg x' y z').mp hy x (mem_univ x)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => μ.prodPmf_nonneg x y z').mp h1 z (mem_univ z)

lemma prodPmf_eq_zero_of_prodMargC_eq_zero (μ : Dist3 A B C) {n : ℕ}
    {x : Fin n → A} {y : Fin n → B} {z : Fin n → C}
    (hz : μ.prodMargC z = 0) : μ.prodPmf x y z = 0 := by
  rw [← μ.sum_prodPmf_C z] at hz
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
    Finset.sum_nonneg fun y' _ => μ.prodPmf_nonneg x' y' z).mp hz x (mem_univ x)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => μ.prodPmf_nonneg x y' z).mp h1 y (mem_univ y)

def corr3 (μ : Dist3 A B C) {n : ℕ}
    (f : (Fin n → A) → ℝ) (g : (Fin n → B) → ℝ) (h : (Fin n → C) → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, μ.prodPmf x y z * f x * g y * h z

def swapAB (μ : Dist3 A B C) : Dist3 B A C where
  pmf b a c := μ.pmf a b c
  nonneg b a c := μ.nonneg a b c
  sum_eq_one := by
    rw [Finset.sum_comm]
    exact μ.sum_eq_one

lemma swapAB_corr3 (μ : Dist3 A B C) {n : ℕ}
    (f : (Fin n → A) → ℝ) (g : (Fin n → B) → ℝ) (h : (Fin n → C) → ℝ) :
    μ.swapAB.corr3 g f h = μ.corr3 f g h := by
  unfold corr3 prodPmf swapAB
  rw [Finset.sum_comm]
  congr 1; ext x; congr 1; ext y; congr 1; ext z; ring

end Dist3

lemma weighted_cs {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (a b : ι → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    (∑ i, w i * a i * b i) ^ 2 ≤ ∑ i, w i * (a i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (w i) * a i) (fun i => Real.sqrt (w i) * b i)
  have hlhs : ∑ i, (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i) = ∑ i, w i * a i * b i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i)
    calc (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * a i * b i := by ring
      _ = w i * a i * b i := by rw [hs]
  have hr1 : ∑ i, (Real.sqrt (w i) * a i) ^ 2 = ∑ i, w i * (a i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hr2 : ∑ i, (Real.sqrt (w i) * b i) ^ 2 ≤ 1 := by
    calc ∑ i, (Real.sqrt (w i) * b i) ^ 2
        = ∑ i, w i * (b i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, Real.sq_sqrt (hw i)]
      _ ≤ ∑ i, w i * 1 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
          nlinarith [sq_abs (b i), hb i, abs_nonneg (b i)]
      _ = 1 := by simp [hw1]
  rw [hlhs, hr1] at hcs
  have hnn : 0 ≤ ∑ i, w i * (a i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  nlinarith

lemma weighted_sq_le {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (a : ι → ℝ) :
    (∑ i, w i * a i) ^ 2 ≤ ∑ i, w i * (a i) ^ 2 := by
  have := weighted_cs w hw hw1 a (fun _ => 1) (fun _ => by norm_num)
  simpa using this

/- ### Part 2: The `r = 2` Path Trick -/

def piTripleEquiv (A : Type*) (n : ℕ) :
    (Fin n → A × A × A) ≃ (Fin n → A) × (Fin n → A) × (Fin n → A) where
  toFun x := (fun i => (x i).1, fun i => (x i).2.1, fun i => (x i).2.2)
  invFun t i := (t.1 i, t.2.1 i, t.2.2 i)
  left_inv x := by ext i <;> rfl
  right_inv t := by rcases t with ⟨a, b, c⟩; rfl

def pathX2 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : Dist3 A B C) : Dist3 (A × A × A) B C where
  pmf a b₁ c₂ :=
    ∑ b₂ : B, ∑ c₁ : C,
      μ.pmf a.1 b₁ c₁ * μ.pmf a.2.1 b₂ c₁ * μ.pmf a.2.2 b₂ c₂ / (μ.margC c₁ * μ.margB b₂)
  nonneg a b₁ c₂ :=
    Finset.sum_nonneg fun b₂ _ => Finset.sum_nonneg fun c₁ _ =>
      div_nonneg (mul_nonneg (mul_nonneg (μ.nonneg _ _ _) (μ.nonneg _ _ _)) (μ.nonneg _ _ _))
        (mul_nonneg (μ.margC_nonneg _) (μ.margB_nonneg _))
  sum_eq_one := by
    have hstep1 : ∀ b₂ c₁ a₁ a₂ b₁,
        ∑ a₃ : A, ∑ c₂ : C,
          μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) =
        μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ := by
      intro b₂ c₁ a₁ a₂ b₁
      by_cases hb : μ.margB b₂ = 0
      · simp [μ.pmf_eq_zero_of_margB_eq_zero hb]
      · have hm : ∑ a₃ : A, ∑ c₂ : C, μ.pmf a₃ b₂ c₂ = μ.margB b₂ := rfl
        calc ∑ a₃ : A, ∑ c₂ : C,
              μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂)
            = (μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / (μ.margC c₁ * μ.margB b₂)) *
              (∑ a₃ : A, ∑ c₂ : C, μ.pmf a₃ b₂ c₂) := by
              rw [Finset.mul_sum]; congr 1; ext a₃; rw [Finset.mul_sum]; congr 1; ext c₂; ring
          _ = μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ := by rw [hm]; field_simp [hb]
    have hstep2 : ∀ c₁ a₁ b₁,
        ∑ a₂ : A, ∑ b₂ : B, μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ = μ.pmf a₁ b₁ c₁ := by
      intro c₁ a₁ b₁
      by_cases hc : μ.margC c₁ = 0
      · simp [μ.pmf_eq_zero_of_margC_eq_zero hc]
      · have hm : ∑ a₂ : A, ∑ b₂ : B, μ.pmf a₂ b₂ c₁ = μ.margC c₁ := rfl
        calc ∑ a₂ : A, ∑ b₂ : B, μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁
            = (μ.pmf a₁ b₁ c₁ / μ.margC c₁) * (∑ a₂ : A, ∑ b₂ : B, μ.pmf a₂ b₂ c₁) := by
              rw [Finset.mul_sum]; congr 1; ext a₂; rw [Finset.mul_sum]; congr 1; ext b₂; ring
          _ = μ.pmf a₁ b₁ c₁ := by rw [hm]; field_simp [hc]
    have hreord :
        ∑ a : A × A × A, ∑ b₁ : B, ∑ c₂ : C, ∑ b₂ : B, ∑ c₁ : C,
          μ.pmf a.1 b₁ c₁ * μ.pmf a.2.1 b₂ c₁ * μ.pmf a.2.2 b₂ c₂ / (μ.margC c₁ * μ.margB b₂) =
        ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B, ∑ c₁ : C, ∑ a₃ : A, ∑ c₂ : C,
          μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) := by
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      calc ∑ a₃, ∑ c₂, ∑ b₂, ∑ c₁,
            μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂)
          = ∑ a₃, ∑ b₂, ∑ c₂, ∑ c₁,
              μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₂, ∑ a₃, ∑ c₂, ∑ c₁,
              μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) :=
            Finset.sum_comm
        _ = ∑ b₂, ∑ a₃, ∑ c₁, ∑ c₂,
              μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b₂, ∑ c₁, ∑ a₃, ∑ c₂,
              μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hreord]
    simp_rw [hstep1]
    calc ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B, ∑ c₁ : C,
          μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁
        = ∑ a₁ : A, ∑ b₁ : B, ∑ c₁ : C, ∑ a₂ : A, ∑ b₂ : B,
            μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ := by
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          calc ∑ a₂, ∑ b₂, ∑ c₁, μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁
              = ∑ a₂, ∑ c₁, ∑ b₂, μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ c₁, ∑ a₂, ∑ b₂, μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ :=
                Finset.sum_comm
      _ = ∑ a₁ : A, ∑ b₁ : B, ∑ c₁ : C, μ.pmf a₁ b₁ c₁ := by simp_rw [hstep2]
      _ = 1 := μ.sum_eq_one

lemma pathX2_margA1 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : Dist3 A B C) (a₁ : A) :
    ∑ a₂ : A, ∑ a₃ : A, (pathX2 μ).margA (a₁, a₂, a₃) = μ.margA a₁ := by
  have hstep1 : ∀ b₂ c₁ a₂ b₁,
      ∑ a₃ : A, ∑ c₂ : C,
        μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) =
      μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ := by
    intro b₂ c₁ a₂ b₁
    by_cases hb : μ.margB b₂ = 0
    · simp [μ.pmf_eq_zero_of_margB_eq_zero hb]
    · have hm : ∑ a₃ : A, ∑ c₂ : C, μ.pmf a₃ b₂ c₂ = μ.margB b₂ := rfl
      calc ∑ a₃ : A, ∑ c₂ : C,
            μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂)
          = (μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / (μ.margC c₁ * μ.margB b₂)) *
            (∑ a₃ : A, ∑ c₂ : C, μ.pmf a₃ b₂ c₂) := by
            rw [Finset.mul_sum]; congr 1; ext a₃; rw [Finset.mul_sum]; congr 1; ext c₂; ring
        _ = μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ := by rw [hm]; field_simp [hb]
  have hstep2 : ∀ c₁ b₁,
      ∑ a₂ : A, ∑ b₂ : B, μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ = μ.pmf a₁ b₁ c₁ := by
    intro c₁ b₁
    by_cases hc : μ.margC c₁ = 0
    · simp [μ.pmf_eq_zero_of_margC_eq_zero hc]
    · have hm : ∑ a₂ : A, ∑ b₂ : B, μ.pmf a₂ b₂ c₁ = μ.margC c₁ := rfl
      calc ∑ a₂ : A, ∑ b₂ : B, μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁
          = (μ.pmf a₁ b₁ c₁ / μ.margC c₁) * (∑ a₂ : A, ∑ b₂ : B, μ.pmf a₂ b₂ c₁) := by
            rw [Finset.mul_sum]; congr 1; ext a₂; rw [Finset.mul_sum]; congr 1; ext b₂; ring
        _ = μ.pmf a₁ b₁ c₁ := by rw [hm]; field_simp [hc]
  unfold Dist3.margA pathX2
  dsimp only
  calc ∑ a₂ : A, ∑ a₃ : A, ∑ b₁ : B, ∑ c₂ : C, ∑ b₂ : B, ∑ c₁ : C,
        μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂)
      = ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B, ∑ c₁ : C, ∑ a₃ : A, ∑ c₂ : C,
          μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) := by
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        calc ∑ a₃, ∑ c₂, ∑ b₂, ∑ c₁,
              μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂)
            = ∑ a₃, ∑ b₂, ∑ c₂, ∑ c₁,
                μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b₂, ∑ a₃, ∑ c₂, ∑ c₁,
                μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) :=
              Finset.sum_comm
          _ = ∑ b₂, ∑ a₃, ∑ c₁, ∑ c₂,
                μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b₂, ∑ c₁, ∑ a₃, ∑ c₂,
                μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B, ∑ c₁ : C,
          μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ := by simp_rw [hstep1]
    _ = ∑ b₁ : B, ∑ c₁ : C, ∑ a₂ : A, ∑ b₂ : B,
          μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        calc ∑ a₂, ∑ b₂, ∑ c₁, μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁
            = ∑ a₂, ∑ c₁, ∑ b₂, μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c₁, ∑ a₂, ∑ b₂, μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ / μ.margC c₁ := Finset.sum_comm
    _ = ∑ b₁ : B, ∑ c₁ : C, μ.pmf a₁ b₁ c₁ := by simp_rw [hstep2]

lemma pathX2_margA3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : Dist3 A B C) (a₃ : A) :
    ∑ a₁ : A, ∑ a₂ : A, (pathX2 μ).margA (a₁, a₂, a₃) = μ.margA a₃ := by
  have hstep1 : ∀ b₂ c₁ a₂ c₂,
      ∑ a₁ : A, ∑ b₁ : B,
        μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) =
      μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / μ.margB b₂ := by
    intro b₂ c₁ a₂ c₂
    by_cases hc : μ.margC c₁ = 0
    · simp [μ.pmf_eq_zero_of_margC_eq_zero hc]
    · have hm : ∑ a₁ : A, ∑ b₁ : B, μ.pmf a₁ b₁ c₁ = μ.margC c₁ := rfl
      calc ∑ a₁ : A, ∑ b₁ : B,
            μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂)
          = (μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂)) *
            (∑ a₁ : A, ∑ b₁ : B, μ.pmf a₁ b₁ c₁) := by
            rw [Finset.mul_sum]; congr 1; ext a₁; rw [Finset.mul_sum]; congr 1; ext b₁; ring
        _ = μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / μ.margB b₂ := by rw [hm]; field_simp [hc]
  have hstep2 : ∀ b₂ c₂,
      ∑ a₂ : A, ∑ c₁ : C, μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / μ.margB b₂ = μ.pmf a₃ b₂ c₂ := by
    intro b₂ c₂
    by_cases hb : μ.margB b₂ = 0
    · simp [μ.pmf_eq_zero_of_margB_eq_zero hb]
    · have hm : ∑ a₂ : A, ∑ c₁ : C, μ.pmf a₂ b₂ c₁ = μ.margB b₂ := rfl
      calc ∑ a₂ : A, ∑ c₁ : C, μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / μ.margB b₂
          = (μ.pmf a₃ b₂ c₂ / μ.margB b₂) * (∑ a₂ : A, ∑ c₁ : C, μ.pmf a₂ b₂ c₁) := by
            rw [Finset.mul_sum]; congr 1; ext a₂; rw [Finset.mul_sum]; congr 1; ext c₁; ring
        _ = μ.pmf a₃ b₂ c₂ := by rw [hm]; field_simp [hb]
  unfold Dist3.margA pathX2
  dsimp only
  calc ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ c₂ : C, ∑ b₂ : B, ∑ c₁ : C,
        μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂)
      = ∑ a₂ : A, ∑ c₂ : C, ∑ b₂ : B, ∑ c₁ : C, ∑ a₁ : A, ∑ b₁ : B,
          μ.pmf a₁ b₁ c₁ * μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / (μ.margC c₁ * μ.margB b₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        have h1 : ∀ f : A → B → C → B → C → ℝ,
            ∑ a₁, ∑ b₁, ∑ c₂, ∑ b₂, ∑ c₁, f a₁ b₁ c₂ b₂ c₁ =
            ∑ c₂, ∑ b₂, ∑ c₁, ∑ a₁, ∑ b₁, f a₁ b₁ c₂ b₂ c₁ := by
          intro f
          calc ∑ a₁, ∑ b₁, ∑ c₂, ∑ b₂, ∑ c₁, f a₁ b₁ c₂ b₂ c₁
              = ∑ a₁, ∑ c₂, ∑ b₁, ∑ b₂, ∑ c₁, f a₁ b₁ c₂ b₂ c₁ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ c₂, ∑ a₁, ∑ b₁, ∑ b₂, ∑ c₁, f a₁ b₁ c₂ b₂ c₁ := Finset.sum_comm
            _ = ∑ c₂, ∑ a₁, ∑ b₂, ∑ b₁, ∑ c₁, f a₁ b₁ c₂ b₂ c₁ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ c₂, ∑ b₂, ∑ a₁, ∑ b₁, ∑ c₁, f a₁ b₁ c₂ b₂ c₁ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ c₂, ∑ b₂, ∑ a₁, ∑ c₁, ∑ b₁, f a₁ b₁ c₂ b₂ c₁ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ c₂, ∑ b₂, ∑ c₁, ∑ a₁, ∑ b₁, f a₁ b₁ c₂ b₂ c₁ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        exact h1 _
    _ = ∑ a₂ : A, ∑ c₂ : C, ∑ b₂ : B, ∑ c₁ : C,
          μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / μ.margB b₂ := by simp_rw [hstep1]
    _ = ∑ b₂ : B, ∑ c₂ : C, ∑ a₂ : A, ∑ c₁ : C,
          μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / μ.margB b₂ := by
        calc ∑ a₂, ∑ c₂, ∑ b₂, ∑ c₁, μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / μ.margB b₂
            = ∑ a₂, ∑ b₂, ∑ c₂, ∑ c₁, μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / μ.margB b₂ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b₂, ∑ a₂, ∑ c₂, ∑ c₁, μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / μ.margB b₂ := Finset.sum_comm
          _ = ∑ b₂, ∑ c₂, ∑ a₂, ∑ c₁, μ.pmf a₂ b₂ c₁ * μ.pmf a₃ b₂ c₂ / μ.margB b₂ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b₂ : B, ∑ c₂ : C, μ.pmf a₃ b₂ c₂ := by simp_rw [hstep2]

lemma pathX2_prodPmf {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : Dist3 A B C) {n : ℕ}
    (x : Fin n → A × A × A) (y₁ : Fin n → B) (z₂ : Fin n → C) :
    (pathX2 μ).prodPmf x y₁ z₂ =
      ∑ y₂ : Fin n → B, ∑ z₁ : Fin n → C,
        μ.prodPmf (fun i => (x i).1) y₁ z₁ *
        μ.prodPmf (fun i => (x i).2.1) y₂ z₁ *
        μ.prodPmf (fun i => (x i).2.2) y₂ z₂ /
        (μ.prodMargC z₁ * μ.prodMargB y₂) := by
  unfold Dist3.prodPmf Dist3.prodMargB Dist3.prodMargC pathX2
  dsimp only
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  simp_rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]

theorem pathX2_corr {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : Dist3 A B C) {n : ℕ}
    (f : (Fin n → A) → ℝ) (g : (Fin n → B) → ℝ) (h : (Fin n → C) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) (hh : ∀ z, |h z| ≤ 1) :
    ∃ h' : (Fin n → C) → ℝ, (∀ z, |h' z| ≤ 1) ∧
      (μ.corr3 f g h) ^ 4 ≤
        (pathX2 μ).corr3
          (fun x => f (fun i => (x i).1) * f (fun i => (x i).2.1) * f (fun i => (x i).2.2))
          g h' := by
  let h' : (Fin n → C) → ℝ := fun z =>
    (∑ x, ∑ y, μ.prodPmf x y z * f x * g y) / μ.prodMargC z
  have hh' : ∀ z, |h' z| ≤ 1 := by
    intro z
    by_cases hz : μ.prodMargC z = 0
    · simp [h', hz]
    · have hzpos : 0 < μ.prodMargC z := lt_of_le_of_ne (μ.prodMargC_nonneg z) (Ne.symm hz)
      change |(∑ x, ∑ y, μ.prodPmf x y z * f x * g y) / μ.prodMargC z| ≤ 1
      rw [abs_div, abs_of_pos hzpos, div_le_one hzpos]
      calc |∑ x, ∑ y, μ.prodPmf x y z * f x * g y|
          ≤ ∑ x, |∑ y, μ.prodPmf x y z * f x * g y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, ∑ y, |μ.prodPmf x y z * f x * g y| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, ∑ y, μ.prodPmf x y z := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (μ.prodPmf_nonneg x y z)]
            have hfg : |f x| * |g y| ≤ 1 := by
              nlinarith [hf x, hg y, abs_nonneg (f x), abs_nonneg (g y)]
            nlinarith [μ.prodPmf_nonneg x y z]
        _ = μ.prodMargC z := μ.sum_prodPmf_C z
  have hmul_h' : ∀ z, μ.prodMargC z * h' z = ∑ x, ∑ y, μ.prodPmf x y z * f x * g y := by
    intro z
    by_cases hz : μ.prodMargC z = 0
    · simp [hz, μ.prodPmf_eq_zero_of_prodMargC_eq_zero hz]
    · dsimp only [h']; field_simp [hz]
  have hcorr_eq : μ.corr3 f g h = ∑ z, μ.prodMargC z * h' z * h z := by
    unfold Dist3.corr3
    calc ∑ x, ∑ y, ∑ z, μ.prodPmf x y z * f x * g y * h z
        = ∑ x, ∑ z, ∑ y, μ.prodPmf x y z * f x * g y * h z :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ z, ∑ x, ∑ y, μ.prodPmf x y z * f x * g y * h z := Finset.sum_comm
      _ = ∑ z, (∑ x, ∑ y, μ.prodPmf x y z * f x * g y) * h z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          simp_rw [Finset.sum_mul]
      _ = ∑ z, μ.prodMargC z * h' z * h z := by
          refine Finset.sum_congr rfl fun z _ => by rw [hmul_h']
  have hcs1 : (μ.corr3 f g h) ^ 2 ≤ ∑ z, μ.prodMargC z * (h' z) ^ 2 := by
    rw [hcorr_eq]
    exact weighted_cs μ.prodMargC μ.prodMargC_nonneg (μ.sum_prodMargC n) h' h hh
  let K : (Fin n → B) → ℝ := fun y₂ =>
    (∑ z₁, ∑ x₁, ∑ y₁, ∑ x₂,
      μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ / μ.prodMargC z₁ * f x₁ * f x₂ * g y₁) /
    μ.prodMargB y₂
  have hmul_K : ∀ y₂, μ.prodMargB y₂ * K y₂ =
      ∑ z₁, ∑ x₁, ∑ y₁, ∑ x₂,
        μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ / μ.prodMargC z₁ * f x₁ * f x₂ * g y₁ := by
    intro y₂
    by_cases hy : μ.prodMargB y₂ = 0
    · simp [hy, μ.prodPmf_eq_zero_of_prodMargB_eq_zero hy]
    · dsimp only [K]; field_simp [hy]
  have hstep1_eq : ∑ z₁, μ.prodMargC z₁ * (h' z₁) ^ 2 = ∑ y₂, μ.prodMargB y₂ * K y₂ * g y₂ := by
    have hterm : ∀ z₁, μ.prodMargC z₁ * (h' z₁) ^ 2 =
        ∑ y₂, ∑ x₁, ∑ y₁, ∑ x₂,
          μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ / μ.prodMargC z₁ * f x₁ * f x₂ * g y₁ * g y₂ := by
      intro z₁
      by_cases hz : μ.prodMargC z₁ = 0
      · simp [hz, μ.prodPmf_eq_zero_of_prodMargC_eq_zero hz]
      · have hsq : μ.prodMargC z₁ * (h' z₁) ^ 2 =
            (∑ x₁, ∑ y₁, μ.prodPmf x₁ y₁ z₁ * f x₁ * g y₁) *
            (∑ x₂, ∑ y₂, μ.prodPmf x₂ y₂ z₁ * f x₂ * g y₂) / μ.prodMargC z₁ := by
          dsimp only [h']; field_simp [hz]
        rw [hsq]
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
        calc ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
              μ.prodPmf x₁ y₁ z₁ * f x₁ * g y₁ * (μ.prodPmf x₂ y₂ z₁ * f x₂ * g y₂) / μ.prodMargC z₁
            = ∑ x₁, ∑ y₁, ∑ y₂, ∑ x₂,
                μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ / μ.prodMargC z₁ * f x₁ * f x₂ * g y₁ * g y₂ := by
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun x₂ _ => by ring
          _ = ∑ x₁, ∑ y₂, ∑ y₁, ∑ x₂,
                μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ / μ.prodMargC z₁ * f x₁ * f x₂ * g y₁ * g y₂ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y₂, ∑ x₁, ∑ y₁, ∑ x₂,
                μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ / μ.prodMargC z₁ * f x₁ * f x₂ * g y₁ * g y₂ :=
              Finset.sum_comm
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [hmul_K y₂]
    simp_rw [Finset.sum_mul]
  have hcs2 : (μ.corr3 f g h) ^ 4 ≤ ∑ y₂, μ.prodMargB y₂ * (K y₂) ^ 2 := by
    have h4 : (μ.corr3 f g h) ^ 4 ≤ (∑ y₂, μ.prodMargB y₂ * K y₂ * g y₂) ^ 2 := by
      have hle : (μ.corr3 f g h) ^ 2 ≤ ∑ y₂, μ.prodMargB y₂ * K y₂ * g y₂ := by
        rw [← hstep1_eq]; exact hcs1
      calc (μ.corr3 f g h) ^ 4 = ((μ.corr3 f g h) ^ 2) ^ 2 := by ring
        _ ≤ (∑ y₂, μ.prodMargB y₂ * K y₂ * g y₂) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hle 2
    exact h4.trans (weighted_cs μ.prodMargB μ.prodMargB_nonneg (μ.sum_prodMargB n) K g hg)
  refine ⟨h', hh', hcs2.trans (le_of_eq ?_)⟩
  have hK_eq : ∀ y₂, μ.prodMargB y₂ * (K y₂) ^ 2 =
      ∑ x₁, ∑ x₂, ∑ x₃, ∑ y₁, ∑ z₂, ∑ z₁,
        μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ * μ.prodPmf x₃ y₂ z₂ /
          (μ.prodMargC z₁ * μ.prodMargB y₂) * (f x₁ * f x₂ * f x₃) * g y₁ * h' z₂ := by
    intro y₂
    by_cases hy : μ.prodMargB y₂ = 0
    · simp [hy, μ.prodPmf_eq_zero_of_prodMargB_eq_zero hy]
    · have hK_factor : K y₂ =
          (∑ z₂, ∑ x₃, μ.prodPmf x₃ y₂ z₂ * f x₃ * h' z₂) / μ.prodMargB y₂ := by
        dsimp only [K]
        congr 1
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        calc ∑ x₁, ∑ y₁, ∑ x₃,
              μ.prodPmf x₁ y₁ z₂ * μ.prodPmf x₃ y₂ z₂ / μ.prodMargC z₂ * f x₁ * f x₃ * g y₁
            = ∑ x₁, ∑ x₃, ∑ y₁,
                μ.prodPmf x₁ y₁ z₂ * μ.prodPmf x₃ y₂ z₂ / μ.prodMargC z₂ * f x₁ * f x₃ * g y₁ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x₃, ∑ x₁, ∑ y₁,
                μ.prodPmf x₁ y₁ z₂ * μ.prodPmf x₃ y₂ z₂ / μ.prodMargC z₂ * f x₁ * f x₃ * g y₁ :=
              Finset.sum_comm
          _ = ∑ x₃, μ.prodPmf x₃ y₂ z₂ * f x₃ *
                ((∑ x₁, ∑ y₁, μ.prodPmf x₁ y₁ z₂ * f x₁ * g y₁) / μ.prodMargC z₂) := by
              refine Finset.sum_congr rfl fun x₃ _ => ?_
              simp_rw [Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => by ring
          _ = ∑ x₃, μ.prodPmf x₃ y₂ z₂ * f x₃ * h' z₂ := rfl
      have hsq : μ.prodMargB y₂ * (K y₂) ^ 2 =
          (∑ z₁, ∑ x₁, ∑ y₁, ∑ x₂,
            μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ / μ.prodMargC z₁ * f x₁ * f x₂ * g y₁) *
          (∑ z₂, ∑ x₃, μ.prodPmf x₃ y₂ z₂ * f x₃ * h' z₂) / μ.prodMargB y₂ := by
        rw [sq, ← mul_assoc, hmul_K y₂, hK_factor, mul_div_assoc]
      rw [hsq]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      let T : (Fin n → A) → (Fin n → A) → (Fin n → A) → (Fin n → B) → (Fin n → C) → (Fin n → C) → ℝ :=
        fun x₁ x₂ x₃ y₁ z₂ z₁ =>
          μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ * μ.prodPmf x₃ y₂ z₂ /
            (μ.prodMargC z₁ * μ.prodMargB y₂) * (f x₁ * f x₂ * f x₃) * g y₁ * h' z₂
      have hring : ∀ z₁ x₁ y₁ x₂ z₂ x₃,
          μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ / μ.prodMargC z₁ * f x₁ * f x₂ * g y₁ *
            (μ.prodPmf x₃ y₂ z₂ * f x₃ * h' z₂) / μ.prodMargB y₂ = T x₁ x₂ x₃ y₁ z₂ z₁ := by
        intro z₁ x₁ y₁ x₂ z₂ x₃; dsimp only [T]; ring
      simp_rw [hring]
      calc ∑ z₁, ∑ x₁, ∑ y₁, ∑ x₂, ∑ z₂, ∑ x₃, T x₁ x₂ x₃ y₁ z₂ z₁
          = ∑ x₁, ∑ z₁, ∑ y₁, ∑ x₂, ∑ z₂, ∑ x₃, T x₁ x₂ x₃ y₁ z₂ z₁ := Finset.sum_comm
        _ = ∑ x₁, ∑ z₁, ∑ x₂, ∑ y₁, ∑ z₂, ∑ x₃, T x₁ x₂ x₃ y₁ z₂ z₁ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x₁, ∑ x₂, ∑ z₁, ∑ y₁, ∑ z₂, ∑ x₃, T x₁ x₂ x₃ y₁ z₂ z₁ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x₁, ∑ x₂, ∑ z₁, ∑ y₁, ∑ x₃, ∑ z₂, T x₁ x₂ x₃ y₁ z₂ z₁ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x₁, ∑ x₂, ∑ z₁, ∑ x₃, ∑ y₁, ∑ z₂, T x₁ x₂ x₃ y₁ z₂ z₁ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x₁, ∑ x₂, ∑ x₃, ∑ z₁, ∑ y₁, ∑ z₂, T x₁ x₂ x₃ y₁ z₂ z₁ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x₁, ∑ x₂, ∑ x₃, ∑ y₁, ∑ z₁, ∑ z₂, T x₁ x₂ x₃ y₁ z₂ z₁ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ x₁, ∑ x₂, ∑ x₃, ∑ y₁, ∑ z₂, ∑ z₁, T x₁ x₂ x₃ y₁ z₂ z₁ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [hK_eq]
  have hcorr_rhs :
      (pathX2 μ).corr3
        (fun x => f (fun i => (x i).1) * f (fun i => (x i).2.1) * f (fun i => (x i).2.2)) g h' =
      ∑ x₁, ∑ x₂, ∑ x₃, ∑ y₁, ∑ z₂, ∑ y₂, ∑ z₁,
        μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ * μ.prodPmf x₃ y₂ z₂ /
          (μ.prodMargC z₁ * μ.prodMargB y₂) * (f x₁ * f x₂ * f x₃) * g y₁ * h' z₂ := by
    unfold Dist3.corr3
    rw [Fintype.sum_equiv (piTripleEquiv A n) _ (fun t =>
      ∑ y₁, ∑ z₂, (pathX2 μ).prodPmf ((piTripleEquiv A n).symm t) y₁ z₂ *
        (f t.1 * f t.2.1 * f t.2.2) * g y₁ * h' z₂) (fun x => by
      rw [(piTripleEquiv A n).symm_apply_apply x]; rfl)]
    simp_rw [Fintype.sum_prod_type, pathX2_prodPmf]
    simp only [piTripleEquiv, Equiv.symm_mk, Equiv.coe_fn_mk, Finset.sum_mul]
  rw [hcorr_rhs]
  calc ∑ y₂, ∑ x₁, ∑ x₂, ∑ x₃, ∑ y₁, ∑ z₂, ∑ z₁,
        μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ * μ.prodPmf x₃ y₂ z₂ /
          (μ.prodMargC z₁ * μ.prodMargB y₂) * (f x₁ * f x₂ * f x₃) * g y₁ * h' z₂
      = ∑ x₁, ∑ y₂, ∑ x₂, ∑ x₃, ∑ y₁, ∑ z₂, ∑ z₁,
          μ.prodPmf x₁ y₁ z₁ * μ.prodPmf x₂ y₂ z₁ * μ.prodPmf x₃ y₂ z₂ /
            (μ.prodMargC z₁ * μ.prodMargB y₂) * (f x₁ * f x₂ * f x₃) * g y₁ * h' z₂ :=
        Finset.sum_comm
    _ = ∑ x₁, ∑ x₂, ∑ y₂, ∑ x₃, ∑ y₁, ∑ z₂, ∑ z₁, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x₁, ∑ x₂, ∑ x₃, ∑ y₂, ∑ y₁, ∑ z₂, ∑ z₁, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x₁, ∑ x₂, ∑ x₃, ∑ y₁, ∑ y₂, ∑ z₂, ∑ z₁, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x₁, ∑ x₂, ∑ x₃, ∑ y₁, ∑ z₂, ∑ y₂, ∑ z₁, _ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def pathY2 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : Dist3 A B C) : Dist3 A (B × B × B) C :=
  (pathX2 μ.swapAB).swapAB

theorem pathY2_corr {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ : Dist3 A B C) {n : ℕ}
    (f : (Fin n → A) → ℝ) (g : (Fin n → B) → ℝ) (h : (Fin n → C) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) (hh : ∀ z, |h z| ≤ 1) :
    ∃ (g' : (Fin n → B × B × B) → ℝ) (h' : (Fin n → C) → ℝ),
      (∀ y, |g' y| ≤ 1) ∧ (∀ z, |h' z| ≤ 1) ∧
      (μ.corr3 f g h) ^ 4 ≤ (pathY2 μ).corr3 f g' h' := by
  obtain ⟨h', hh', hle⟩ := pathX2_corr μ.swapAB g f h hg hf hh
  let g' : (Fin n → B × B × B) → ℝ := fun y =>
    g (fun i => (y i).1) * g (fun i => (y i).2.1) * g (fun i => (y i).2.2)
  have hg' : ∀ y, |g' y| ≤ 1 := by
    intro y
    dsimp only [g']
    rw [abs_mul, abs_mul]
    have h1 := hg (fun i => (y i).1)
    have h2 := hg (fun i => (y i).2.1)
    have h3 := hg (fun i => (y i).2.2)
    have h12 : |g (fun i => (y i).1)| * |g (fun i => (y i).2.1)| ≤ 1 := by
      nlinarith [abs_nonneg (g (fun i => (y i).1)), abs_nonneg (g (fun i => (y i).2.1))]
    nlinarith [abs_nonneg (g (fun i => (y i).1)), abs_nonneg (g (fun i => (y i).2.1)),
      abs_nonneg (g (fun i => (y i).2.2))]
  refine ⟨g', h', hg', hh', ?_⟩
  rw [← μ.swapAB_corr3 f g h]
  have hsw := (pathX2 μ.swapAB).swapAB_corr3 g' f h'
  simpa only [pathY2, hsw] using hle

/- ### Part 3: The Swap Norm and its Cauchy–Schwarz Inequality -/

def mix {n : ℕ} {α : Type*} (s : Fin n → Bool) (u v : Fin n → α) : Fin n → α :=
  fun i => if s i then u i else v i

def swap4 {n : ℕ} (F₁ F₂ : 𝔽₃ n → ℝ) : ℝ :=
  (∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
    F₁ x * F₂ y * F₁ (mix s y x) * F₂ (mix s x y)) / (18 : ℝ) ^ n

lemma swap4_eq_sq_avg {n : ℕ} (F₁ F₂ : 𝔽₃ n → ℝ) :
    swap4 F₁ F₂ =
      (∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n,
        ((∑ s : Fin n → Bool, F₁ (mix s b a) * F₂ (mix s a b)) / (2 : ℝ) ^ n) ^ 2) / (9 : ℝ) ^ n := by
  have hinner :
      ∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n,
        (∑ s : Fin n → Bool, F₁ (mix s b a) * F₂ (mix s a b)) ^ 2 =
      (2 : ℝ) ^ n * ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ t : Fin n → Bool,
        F₁ x * F₂ y * F₁ (mix t y x) * F₂ (mix t x y) := by
    calc ∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n,
          (∑ s : Fin n → Bool, F₁ (mix s b a) * F₂ (mix s a b)) ^ 2
        = ∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ s : Fin n → Bool, ∑ s' : Fin n → Bool,
            F₁ (mix s b a) * F₂ (mix s a b) * (F₁ (mix s' b a) * F₂ (mix s' a b)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
      _ = ∑ s : Fin n → Bool, ∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ s' : Fin n → Bool,
            F₁ (mix s b a) * F₂ (mix s a b) * (F₁ (mix s' b a) * F₂ (mix s' a b)) := by
          calc ∑ a, ∑ b, ∑ s, ∑ s', _
              = ∑ a, ∑ s, ∑ b, ∑ s', _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ s, ∑ a, ∑ b, ∑ s', _ := Finset.sum_comm
      _ = ∑ _s : Fin n → Bool, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ t : Fin n → Bool,
            F₁ x * F₂ y * F₁ (mix t y x) * F₂ (mix t x y) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          let eAB : (𝔽₃ n × 𝔽₃ n) ≃ (𝔽₃ n × 𝔽₃ n) :=
            { toFun := fun p => (mix s p.2 p.1, mix s p.1 p.2)
              invFun := fun p => (mix s p.2 p.1, mix s p.1 p.2)
              left_inv := fun ⟨a, b⟩ => by ext i <;> simp [mix] <;> cases s i <;> rfl
              right_inv := fun ⟨x, y⟩ => by ext i <;> simp [mix] <;> cases s i <;> rfl }
          let eT : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun s' i => xor (s i) (s' i)
              invFun := fun t i => xor (s i) (t i)
              left_inv := fun s' => by ext i; dsimp; cases s i <;> cases s' i <;> rfl
              right_inv := fun t => by ext i; dsimp; cases s i <;> cases t i <;> rfl }
          rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type' (f := fun x y => ∑ t : Fin n → Bool, F₁ x * F₂ y * F₁ (mix t y x) * F₂ (mix t x y))]
          refine Fintype.sum_equiv eAB _ _ fun ⟨a, b⟩ => ?_
          refine Fintype.sum_equiv eT _ _ fun s' => ?_
          have h1 : mix (eT s') (eAB (a, b)).2 (eAB (a, b)).1 = mix s' b a := by
            ext i; dsimp only [mix, eT, eAB, Equiv.coe_fn_mk]
            by_cases hsi : s i = true <;> by_cases hs'i : s' i = true <;> simp [hsi, hs'i]
          have h2 : mix (eT s') (eAB (a, b)).1 (eAB (a, b)).2 = mix s' a b := by
            ext i; dsimp only [mix, eT, eAB, Equiv.coe_fn_mk]
            by_cases hsi : s i = true <;> by_cases hs'i : s' i = true <;> simp [hsi, hs'i]
          rw [h1, h2]; dsimp only [eAB, Equiv.coe_fn_mk]; ring
      _ = (2 : ℝ) ^ n * ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ t : Fin n → Bool,
            F₁ x * F₂ y * F₁ (mix t y x) * F₂ (mix t x y) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold swap4
  simp_rw [div_pow, ← Finset.sum_div]
  rw [hinner, div_div]
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have h18 : (18 : ℝ) ^ n = (2 : ℝ) ^ n * (9 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  rw [h18]
  field_simp [h2]

def splitEquiv {n : ℕ} (s : Fin n → Bool) :
    ((𝔽₃ n × 𝔽₃ n) × (𝔽₃ n × 𝔽₃ n)) ≃ ((𝔽₃ n × 𝔽₃ n) × (𝔽₃ n × 𝔽₃ n)) where
  toFun p := ((mix s p.1.1 p.2.1, mix s p.1.2 p.2.2), (mix s p.2.1 p.1.1, mix s p.2.2 p.1.2))
  invFun p := ((mix s p.1.1 p.2.1, mix s p.1.2 p.2.2), (mix s p.2.1 p.1.1, mix s p.2.2 p.1.2))
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, ⟨a, b⟩⟩
    ext i <;> simp [mix] <;> cases s i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨u, v⟩, ⟨p, q⟩⟩
    ext i <;> simp [mix] <;> cases s i <;> rfl

lemma swap4_eq_box_avg {n : ℕ} (F₁ F₂ : 𝔽₃ n → ℝ) :
    swap4 F₁ F₂ =
      (∑ s : Fin n → Bool, ∑ u : 𝔽₃ n, ∑ v : 𝔽₃ n,
        ((∑ p : 𝔽₃ n, F₁ (mix s u p) * F₁ (mix s v p)) / (3 : ℝ) ^ n) *
        ((∑ q : 𝔽₃ n, F₂ (mix s v q) * F₂ (mix s u q)) / (3 : ℝ) ^ n)) / (18 : ℝ) ^ n := by
  have hslice : ∀ s : Fin n → Bool,
      ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, F₁ x * F₂ y * F₁ (mix s y x) * F₂ (mix s x y) =
      (∑ u : 𝔽₃ n, ∑ v : 𝔽₃ n,
        ((∑ p : 𝔽₃ n, F₁ (mix s u p) * F₁ (mix s v p)) / (3 : ℝ) ^ n) *
        ((∑ q : 𝔽₃ n, F₂ (mix s v q) * F₂ (mix s u q)) / (3 : ℝ) ^ n)) := by
    intro s
    have hmul9 :
        (9 : ℝ) ^ n * ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, F₁ x * F₂ y * F₁ (mix s y x) * F₂ (mix s x y) =
        ∑ u : 𝔽₃ n, ∑ v : 𝔽₃ n,
          (∑ p : 𝔽₃ n, F₁ (mix s u p) * F₁ (mix s v p)) *
          (∑ q : 𝔽₃ n, F₂ (mix s v q) * F₂ (mix s u q)) := by
      have hconst :
          (9 : ℝ) ^ n * ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, F₁ x * F₂ y * F₁ (mix s y x) * F₂ (mix s x y) =
          ∑ p : (𝔽₃ n × 𝔽₃ n) × (𝔽₃ n × 𝔽₃ n),
            F₁ p.1.1 * F₂ p.1.2 * F₁ (mix s p.1.2 p.1.1) * F₂ (mix s p.1.1 p.1.2) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h39 : (3 : ℝ) ^ n * (3 : ℝ) ^ n = (9 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        rw [h39]
      rw [hconst]
      rw [Fintype.sum_equiv (splitEquiv s) _ (fun t =>
        F₁ (mix s t.1.1 t.2.1) * F₁ (mix s t.1.2 t.2.1) *
          (F₂ (mix s t.1.2 t.2.2) * F₂ (mix s t.1.1 t.2.2))) (fun ⟨⟨x, y⟩, ⟨a, b⟩⟩ => by
        have h1 : mix s (mix s x a) (mix s a x) = x := by
          ext i; simp [mix]; cases s i <;> rfl
        have h2 : mix s (mix s y b) (mix s a x) = mix s y x := by
          ext i; simp [mix]; cases s i <;> rfl
        have h3 : mix s (mix s y b) (mix s b y) = y := by
          ext i; simp [mix]; cases s i <;> rfl
        have h4 : mix s (mix s x a) (mix s b y) = mix s x y := by
          ext i; simp [mix]; cases s i <;> rfl
        dsimp only [splitEquiv, Equiv.coe_fn_mk]
        rw [h1, h2, h3, h4]; ring)]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    have h9 : (9 : ℝ) ^ n = (3 : ℝ) ^ n * (3 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    have h3pos : (3 : ℝ) ^ n ≠ 0 := by positivity
    have h9pos : (9 : ℝ) ^ n ≠ 0 := by positivity
    calc ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, F₁ x * F₂ y * F₁ (mix s y x) * F₂ (mix s x y)
        = ((9 : ℝ) ^ n * ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, F₁ x * F₂ y * F₁ (mix s y x) * F₂ (mix s x y)) /
            (9 : ℝ) ^ n := by field_simp [h9pos]
      _ = (∑ u : 𝔽₃ n, ∑ v : 𝔽₃ n,
            (∑ p : 𝔽₃ n, F₁ (mix s u p) * F₁ (mix s v p)) *
            (∑ q : 𝔽₃ n, F₂ (mix s v q) * F₂ (mix s u q))) / (9 : ℝ) ^ n := by rw [hmul9]
      _ = ∑ u : 𝔽₃ n, ∑ v : 𝔽₃ n,
            ((∑ p : 𝔽₃ n, F₁ (mix s u p) * F₁ (mix s v p)) / (3 : ℝ) ^ n) *
            ((∑ q : 𝔽₃ n, F₂ (mix s v q) * F₂ (mix s u q)) / (3 : ℝ) ^ n) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [h9, mul_div_mul_comm]
  unfold swap4
  congr 1
  calc ∑ x, ∑ y, ∑ s, F₁ x * F₂ y * F₁ (mix s y x) * F₂ (mix s x y)
      = ∑ x, ∑ s, ∑ y, F₁ x * F₂ y * F₁ (mix s y x) * F₂ (mix s x y) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ x, ∑ y, F₁ x * F₂ y * F₁ (mix s y x) * F₂ (mix s x y) := Finset.sum_comm
    _ = ∑ s, ∑ u, ∑ v,
          ((∑ p, F₁ (mix s u p) * F₁ (mix s v p)) / (3 : ℝ) ^ n) *
          ((∑ q, F₂ (mix s v q) * F₂ (mix s u q)) / (3 : ℝ) ^ n) :=
        Finset.sum_congr rfl fun s _ => hslice s

lemma swap4_le_avg {n : ℕ} (F₁ F₂ : 𝔽₃ n → ℝ) :
    swap4 F₁ F₂ ≤ (swap4 F₁ F₁ + swap4 F₂ F₂) / 2 := by
  rw [swap4_eq_box_avg F₁ F₂, swap4_eq_box_avg F₁ F₁, swap4_eq_box_avg F₂ F₂]
  have h18 : (0 : ℝ) < (18 : ℝ) ^ n := by positivity
  rw [← add_div, div_div, mul_comm ((18 : ℝ) ^ n) 2, ← div_div]
  refine div_le_div_of_nonneg_right ?_ h18.le
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  set A := (∑ p : 𝔽₃ n, F₁ (mix s u p) * F₁ (mix s v p)) / (3 : ℝ) ^ n
  set B := (∑ q : 𝔽₃ n, F₂ (mix s v q) * F₂ (mix s u q)) / (3 : ℝ) ^ n
  have hA2 : ((∑ p : 𝔽₃ n, F₁ (mix s v p) * F₁ (mix s u p)) / (3 : ℝ) ^ n) = A := by
    dsimp only [A]; congr 1; refine Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hB2 : ((∑ q : 𝔽₃ n, F₂ (mix s u q) * F₂ (mix s v q)) / (3 : ℝ) ^ n) = B := by
    dsimp only [B]; congr 1; refine Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [hA2, hB2]
  nlinarith [sq_nonneg (A - B)]

/- ### Part 4: Mixture Decomposition and Coordinate Splicing -/

def splice {n : ℕ} {α : Type*} (J : Finset (Fin n)) (u v : Fin n → α) : Fin n → α :=
  fun i => if i ∈ J then u i else v i

def spliceEquiv {n : ℕ} {α : Type*} (J : Finset (Fin n)) :
    ((Fin n → α) × (Fin n → α)) ≃ ((Fin n → α) × (Fin n → α)) where
  toFun p := (splice J p.1 p.2, splice J p.2 p.1)
  invFun p := (splice J p.1 p.2, splice J p.2 p.1)
  left_inv p := by rcases p with ⟨u, v⟩; ext i <;> by_cases h : i ∈ J <;> simp [splice, h]
  right_inv p := by rcases p with ⟨u, v⟩; ext i <;> by_cases h : i ∈ J <;> simp [splice, h]

private lemma mixture_corr3_slice {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ₁ μ₂ : Dist3 A B C) {n : ℕ} (J : Finset (Fin n))
    (F : (Fin n → A) → (Fin n → B) → (Fin n → C) → ℝ) :
    ∑ x, ∑ y, ∑ z,
      (∏ i ∈ J, μ₁.pmf (x i) (y i) (z i)) * (∏ i ∈ Jᶜ, μ₂.pmf (x i) (y i) (z i)) * F x y z =
    ∑ x', ∑ y', ∑ z', μ₂.prodPmf x' y' z' *
      ∑ x, ∑ y, ∑ z, μ₁.prodPmf x y z *
        F (splice J x x') (splice J y y') (splice J z z') := by
  have hcomp :
      ∑ u : Fin n → A, ∑ v : Fin n → B, ∑ w : Fin n → C,
        (∏ i ∈ J, μ₂.pmf (u i) (v i) (w i)) * (∏ i ∈ Jᶜ, μ₁.pmf (u i) (v i) (w i)) = 1 := by
    have hpi : ∀ (u : Fin n → A) (v : Fin n → B) (w : Fin n → C),
        (∏ i ∈ J, μ₂.pmf (u i) (v i) (w i)) * (∏ i ∈ Jᶜ, μ₁.pmf (u i) (v i) (w i)) =
        ∏ i : Fin n, if i ∈ J then μ₂.pmf (u i) (v i) (w i) else μ₁.pmf (u i) (v i) (w i) := by
      intro u v w
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ J)]
      congr 1
      · refine Finset.prod_congr (by ext i; simp) fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
      · refine Finset.prod_congr (by ext i; simp) fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
    simp_rw [hpi]
    have hstep1 : ∀ (u : Fin n → A) (v : Fin n → B),
        ∑ w : Fin n → C,
          ∏ i : Fin n, (if i ∈ J then μ₂.pmf (u i) (v i) (w i) else μ₁.pmf (u i) (v i) (w i)) =
        ∏ i : Fin n, ∑ c : C,
          if i ∈ J then μ₂.pmf (u i) (v i) c else μ₁.pmf (u i) (v i) c :=
      fun u v => (Fintype.prod_sum (fun i c => if i ∈ J then μ₂.pmf (u i) (v i) c else μ₁.pmf (u i) (v i) c)).symm
    have hstep2 : ∀ (u : Fin n → A),
        ∑ v : Fin n → B, ∏ i : Fin n, ∑ c : C,
          (if i ∈ J then μ₂.pmf (u i) (v i) c else μ₁.pmf (u i) (v i) c) =
        ∏ i : Fin n, ∑ b : B, ∑ c : C,
          if i ∈ J then μ₂.pmf (u i) b c else μ₁.pmf (u i) b c :=
      fun u => (Fintype.prod_sum (fun i b => ∑ c : C, if i ∈ J then μ₂.pmf (u i) b c else μ₁.pmf (u i) b c)).symm
    simp_rw [hstep1, hstep2]
    rw [← Fintype.prod_sum (fun i a => ∑ b : B, ∑ c : C,
      if i ∈ J then μ₂.pmf a b c else μ₁.pmf a b c)]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceIte]; exact μ₂.sum_eq_one
    · simp only [hi, ↓reduceIte]; exact μ₁.sum_eq_one
  symm
  let eAll :
      ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)) × ((Fin n → C) × (Fin n → C)) ≃
      ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)) × ((Fin n → C) × (Fin n → C)) :=
    { toFun := fun p => ((splice J p.1.1 p.1.2, splice J p.1.2 p.1.1),
        (splice J p.2.1.1 p.2.1.2, splice J p.2.1.2 p.2.1.1),
        (splice J p.2.2.1 p.2.2.2, splice J p.2.2.2 p.2.2.1))
      invFun := fun p => ((splice J p.1.1 p.1.2, splice J p.1.2 p.1.1),
        (splice J p.2.1.1 p.2.1.2, splice J p.2.1.2 p.2.1.1),
        (splice J p.2.2.1 p.2.2.2, splice J p.2.2.2 p.2.2.1))
      left_inv := fun ⟨⟨x, x'⟩, ⟨y, y'⟩, ⟨z, z'⟩⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
          (ext i; by_cases hi : i ∈ J <;> simp [splice, hi])
      right_inv := fun ⟨⟨x, x'⟩, ⟨y, y'⟩, ⟨z, z'⟩⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) <;>
          (ext i; by_cases hi : i ∈ J <;> simp [splice, hi]) }
  have hrhs :
      ∑ x', ∑ y', ∑ z', μ₂.prodPmf x' y' z' *
        ∑ x, ∑ y, ∑ z, μ₁.prodPmf x y z *
          F (splice J x x') (splice J y y') (splice J z z') =
      ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)) × ((Fin n → C) × (Fin n → C)),
        μ₁.prodPmf p.1.1 p.2.1.1 p.2.2.1 * μ₂.prodPmf p.1.2 p.2.1.2 p.2.2.2 *
          F (splice J p.1.1 p.1.2) (splice J p.2.1.1 p.2.1.2) (splice J p.2.2.1 p.2.2.2) := by
    simp_rw [Fintype.sum_prod_type]
    calc ∑ x', ∑ y', ∑ z', μ₂.prodPmf x' y' z' *
          ∑ x, ∑ y, ∑ z, μ₁.prodPmf x y z *
            F (splice J x x') (splice J y y') (splice J z z')
        = ∑ x', ∑ y', ∑ z', ∑ x, ∑ y, ∑ z,
            μ₁.prodPmf x y z * μ₂.prodPmf x' y' z' *
              F (splice J x x') (splice J y y') (splice J z z') := by
          refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ =>
            Finset.sum_congr rfl fun z' _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ x, ∑ x', ∑ y, ∑ y', ∑ z, ∑ z',
            μ₁.prodPmf x y z * μ₂.prodPmf x' y' z' *
              F (splice J x x') (splice J y y') (splice J z z') := by
          calc ∑ x', ∑ y', ∑ z', ∑ x, ∑ y, ∑ z, _
              = ∑ x', ∑ y', ∑ x, ∑ z', ∑ y, ∑ z, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ x', ∑ x, ∑ y', ∑ z', ∑ y, ∑ z, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ x, ∑ x', ∑ y', ∑ z', ∑ y, ∑ z, _ := Finset.sum_comm
            _ = ∑ x, ∑ x', ∑ y', ∑ y, ∑ z', ∑ z, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ x, ∑ x', ∑ y, ∑ y', ∑ z', ∑ z, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ x, ∑ x', ∑ y, ∑ y', ∑ z, ∑ z', _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hrhs]
  rw [Fintype.sum_equiv eAll _ (fun q =>
    (∏ i ∈ J, μ₁.pmf (q.1.1 i) (q.2.1.1 i) (q.2.2.1 i)) *
    (∏ i ∈ Jᶜ, μ₂.pmf (q.1.1 i) (q.2.1.1 i) (q.2.2.1 i)) * F q.1.1 q.2.1.1 q.2.2.1 *
    ((∏ i ∈ J, μ₂.pmf (q.1.2 i) (q.2.1.2 i) (q.2.2.2 i)) *
     (∏ i ∈ Jᶜ, μ₁.pmf (q.1.2 i) (q.2.1.2 i) (q.2.2.2 i)))) (fun ⟨⟨x, x'⟩, ⟨y, y'⟩, ⟨z, z'⟩⟩ => by
    dsimp only [eAll, Equiv.coe_fn_mk, Dist3.prodPmf]
    have hsplit : ∀ (f : Fin n → ℝ), ∏ i : Fin n, f i = (∏ i ∈ J, f i) * (∏ i ∈ Jᶜ, f i) := by
      intro f; rw [Finset.prod_mul_prod_compl]
    rw [hsplit (fun i => μ₁.pmf (x i) (y i) (z i)),
        hsplit (fun i => μ₂.pmf (x' i) (y' i) (z' i))]
    have h1 : ∏ i ∈ J, μ₁.pmf (splice J x x' i) (splice J y y' i) (splice J z z' i) =
        ∏ i ∈ J, μ₁.pmf (x i) (y i) (z i) :=
      Finset.prod_congr rfl fun i hi => by simp [splice, hi]
    have h2 : ∏ i ∈ Jᶜ, μ₂.pmf (splice J x x' i) (splice J y y' i) (splice J z z' i) =
        ∏ i ∈ Jᶜ, μ₂.pmf (x' i) (y' i) (z' i) :=
      Finset.prod_congr rfl fun i hi => by
        have hni : i ∉ J := Finset.mem_compl.mp hi; simp [splice, hni]
    have h3 : ∏ i ∈ J, μ₂.pmf (splice J x' x i) (splice J y' y i) (splice J z' z i) =
        ∏ i ∈ J, μ₂.pmf (x' i) (y' i) (z' i) :=
      Finset.prod_congr rfl fun i hi => by simp [splice, hi]
    have h4 : ∏ i ∈ Jᶜ, μ₁.pmf (splice J x' x i) (splice J y' y i) (splice J z' z i) =
        ∏ i ∈ Jᶜ, μ₁.pmf (x i) (y i) (z i) :=
      Finset.prod_congr rfl fun i hi => by
        have hni : i ∉ J := Finset.mem_compl.mp hi; simp [splice, hni]
    rw [h1, h2, h3, h4]; ring)]
  let L : (Fin n → A) → (Fin n → B) → (Fin n → C) → ℝ := fun u v w =>
    (∏ i ∈ J, μ₁.pmf (u i) (v i) (w i)) * (∏ i ∈ Jᶜ, μ₂.pmf (u i) (v i) (w i)) * F u v w
  let R : (Fin n → A) → (Fin n → B) → (Fin n → C) → ℝ := fun u' v' w' =>
    (∏ i ∈ J, μ₂.pmf (u' i) (v' i) (w' i)) * (∏ i ∈ Jᶜ, μ₁.pmf (u' i) (v' i) (w' i))
  change ∑ p : ((Fin n → A) × (Fin n → A)) × ((Fin n → B) × (Fin n → B)) × ((Fin n → C) × (Fin n → C)),
      L p.1.1 p.2.1.1 p.2.2.1 * R p.1.2 p.2.1.2 p.2.2.2 = ∑ u, ∑ v, ∑ w, L u v w
  simp_rw [Fintype.sum_prod_type]
  calc ∑ u, ∑ u', ∑ v, ∑ v', ∑ w, ∑ w', L u v w * R u' v' w'
      = (∑ u, ∑ v, ∑ w, L u v w) * (∑ u', ∑ v', ∑ w', R u' v' w') := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
        calc ∑ u', ∑ v', ∑ w, ∑ w', L u v w * R u' v' w'
            = ∑ u', ∑ w, ∑ v', ∑ w', L u v w * R u' v' w' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ w, ∑ u', ∑ v', ∑ w', L u v w * R u' v' w' := Finset.sum_comm
          _ = ∑ w, L u v w * ∑ u', ∑ v', ∑ w', R u' v' w' := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v' _ => ?_
              rw [Finset.mul_sum]
    _ = ∑ u, ∑ v, ∑ w, L u v w := by rw [show ∑ u', ∑ v', ∑ w', R u' v' w' = 1 from hcomp, mul_one]

lemma mixture_corr3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (μ μ₁ μ₂ : Dist3 A B C) (α : ℝ)
    (hmix : ∀ a b c, μ.pmf a b c = α * μ₁.pmf a b c + (1 - α) * μ₂.pmf a b c)
    {n : ℕ} (F : (Fin n → A) → (Fin n → B) → (Fin n → C) → ℝ) :
    ∑ x, ∑ y, ∑ z, μ.prodPmf x y z * F x y z =
      ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
        ∑ x', ∑ y', ∑ z', μ₂.prodPmf x' y' z' *
          ∑ x, ∑ y, ∑ z, μ₁.prodPmf x y z *
            F (splice J x x') (splice J y y') (splice J z z') := by
  have hprod : ∀ (x : Fin n → A) (y : Fin n → B) (z : Fin n → C),
      μ.prodPmf x y z =
        ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
          (∏ i ∈ J, μ₁.pmf (x i) (y i) (z i)) *
          (∏ i ∈ Jᶜ, μ₂.pmf (x i) (y i) (z i)) := by
    intro x y z
    unfold Dist3.prodPmf
    simp_rw [hmix]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
    have hc : (Finset.univ \ J) = Jᶜ := rfl
    rw [hc, Finset.card_compl, Fintype.card_fin]
    ring
  simp_rw [hprod, Finset.sum_mul]
  calc ∑ x, ∑ y, ∑ z, ∑ J : Finset (Fin n),
        α ^ J.card * (1 - α) ^ (n - J.card) *
          (∏ i ∈ J, μ₁.pmf (x i) (y i) (z i)) *
          (∏ i ∈ Jᶜ, μ₂.pmf (x i) (y i) (z i)) * F x y z
      = ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
          ∑ x, ∑ y, ∑ z,
            (∏ i ∈ J, μ₁.pmf (x i) (y i) (z i)) *
            (∏ i ∈ Jᶜ, μ₂.pmf (x i) (y i) (z i)) * F x y z := by
        calc ∑ x, ∑ y, ∑ z, ∑ J, _
            = ∑ x, ∑ y, ∑ J, ∑ z, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x, ∑ J, ∑ y, ∑ z, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ J, ∑ x, ∑ y, ∑ z, _ := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun J _ => ?_
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
          ∑ x', ∑ y', ∑ z', μ₂.prodPmf x' y' z' *
            ∑ x, ∑ y, ∑ z, μ₁.prodPmf x y z *
              F (splice J x x') (splice J y y') (splice J z z') :=
        Finset.sum_congr rfl fun J _ => congrArg (HMul.hMul _) (mixture_corr3_slice μ₁ μ₂ J F)

/- ### Part 5: Concrete Restricted 3-AP Distributions on `ZMod 3` -/

lemma sum_zmod3 (f : ZMod 3 → ℝ) : ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases a with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def mu3AP : Dist3 (ZMod 3) (ZMod 3) (ZMod 3) where
  pmf x y z := if (y = x ∧ z = x) ∨ (y = x + 1 ∧ z = x + 2) then (1 : ℝ) / 6 else 0
  nonneg x y z := by split_ifs <;> norm_num
  sum_eq_one := by
    have h1 : ∀ x : ZMod 3, ∑ y : ZMod 3, ∑ z : ZMod 3,
        (if (y = x ∧ z = x) ∨ (y = x + 1 ∧ z = x + 2) then (1 : ℝ) / 6 else 0) = 1 / 3 := by
      intro x
      have hx := zmod3_cases x
      rcases hx with rfl | rfl | rfl <;>
        (simp only [sum_zmod3]; repeat (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]));
        all_goals norm_num
    simp_rw [h1, sum_zmod3]; norm_num

lemma mu3AP_margA (a : ZMod 3) : mu3AP.margA a = 1 / 3 := by
  unfold Dist3.margA mu3AP; dsimp only
  rcases zmod3_cases a with rfl | rfl | rfl <;>
    (simp only [sum_zmod3]; repeat (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]));
    all_goals norm_num

lemma mu3AP_margB (b : ZMod 3) : mu3AP.margB b = 1 / 3 := by
  unfold Dist3.margB mu3AP; dsimp only
  rcases zmod3_cases b with rfl | rfl | rfl <;>
    (simp only [sum_zmod3]; repeat (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]));
    all_goals norm_num

lemma mu3AP_margC (c : ZMod 3) : mu3AP.margC c = 1 / 3 := by
  unfold Dist3.margC mu3AP; dsimp only
  rcases zmod3_cases c with rfl | rfl | rfl <;>
    (simp only [sum_zmod3]; repeat (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]));
    all_goals norm_num

lemma mu3AP_corr3 {n : ℕ} (f g h : 𝔽₃ n → ℝ) :
    mu3AP.corr3 f g h =
      (∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
        f x * g (x + fun i => if b i then 1 else 0) *
          h (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n := by
  unfold Dist3.corr3 Dist3.prodPmf
  have hcoord : ∀ x : 𝔽₃ n,
      ∑ y : 𝔽₃ n, ∑ z : 𝔽₃ n,
        (∏ i, mu3AP.pmf (x i) (y i) (z i)) * f x * g y * h z =
      (∑ b : Fin n → Bool,
        f x * g (x + fun i => if b i then 1 else 0) *
          h (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n := by
    intro x
    let φ : (Fin n → Bool) → 𝔽₃ n × 𝔽₃ n := fun b =>
      (x + fun i => if b i then 1 else 0, x + 2 • fun i => if b i then 1 else 0)
    have hφ_inj : Function.Injective φ := by
      intro b₁ b₂ heq
      have h1 := congrFun (congrArg Prod.fst heq)
      ext i
      have hi : x i + (if b₁ i then (1 : ZMod 3) else 0) = x i + (if b₂ i then 1 else 0) := h1 i
      have hi' : (if b₁ i then (1 : ZMod 3) else 0) = (if b₂ i then 1 else 0) :=
        add_left_cancel hi
      cases hb1 : b₁ i <;> cases hb2 : b₂ i
      · rfl
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hi'
        exact absurd hi' (by decide)
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hi'
        exact absurd hi' (by decide)
      · rfl
    rw [← Fintype.sum_prod_type']
    have hsub :
        ∑ p : 𝔽₃ n × 𝔽₃ n, (∏ i, mu3AP.pmf (x i) (p.1 i) (p.2 i)) * f x * g p.1 * h p.2 =
        ∑ p ∈ Finset.univ.image φ, (∏ i, mu3AP.pmf (x i) (p.1 i) (p.2 i)) * f x * g p.1 * h p.2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
      have hzero : ∏ i, mu3AP.pmf (x i) (p.1 i) (p.2 i) = 0 := by
        by_contra hne
        have hall : ∀ i, mu3AP.pmf (x i) (p.1 i) (p.2 i) ≠ 0 := by
          intro i hi; exact hne (Finset.prod_eq_zero (mem_univ i) hi)
        let b : Fin n → Bool := fun i => decide (p.1 i = x i + 1)
        apply hp
        rw [Finset.mem_image]
        refine ⟨b, mem_univ b, ?_⟩
        ext i
        · have hi := hall i
          unfold mu3AP at hi; dsimp only at hi
          have hcond : (p.1 i = x i ∧ p.2 i = x i) ∨ (p.1 i = x i + 1 ∧ p.2 i = x i + 2) := by
            by_contra hnc; rw [if_neg hnc] at hi; exact hi rfl
          rcases hcond with ⟨h1, _⟩ | ⟨h1, _⟩
          · have hneq : p.1 i ≠ x i + 1 := by
              rw [h1]; intro he
              exact (by decide : (0 : ZMod 3) ≠ 1) (add_left_cancel ((add_zero (x i)).trans he))
            simp [φ, b, h1]
          · simp [φ, b, h1]
        · have hi := hall i
          unfold mu3AP at hi; dsimp only at hi
          have hcond : (p.1 i = x i ∧ p.2 i = x i) ∨ (p.1 i = x i + 1 ∧ p.2 i = x i + 2) := by
            by_contra hnc; rw [if_neg hnc] at hi; exact hi rfl
          rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hneq : p.1 i ≠ x i + 1 := by
              rw [h1]; intro he
              exact (by decide : (0 : ZMod 3) ≠ 1) (add_left_cancel ((add_zero (x i)).trans he))
            simp [φ, b, h2, hneq]
          · simp [φ, b, h1, h2]
      rw [hzero]; ring
    rw [hsub, Finset.sum_image (fun _ _ _ _ he => hφ_inj he), Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hprod : ∏ i, mu3AP.pmf (x i) ((φ b).1 i) ((φ b).2 i) = ((1 : ℝ) / 6) ^ n := by
      have h1 : ∀ i, mu3AP.pmf (x i) ((φ b).1 i) ((φ b).2 i) = (1 : ℝ) / 6 := by
        intro i
        unfold mu3AP; dsimp only [φ]
        cases hb : b i
        · simp [hb]
        · rw [if_pos (Or.inr ⟨by simp [hb], by simp [hb, two_smul]; ring⟩)]
      simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, one_div, inv_pow, ← div_eq_inv_mul]
    dsimp only [φ]; ring
  simp_rw [hcoord, ← Finset.sum_div]

/- ### Part 6: `mu1`, `mu2`, `muMinus`, and the Explicit Witness Bound -/

abbrev Y3 := ZMod 3 × ZMod 3 × ZMod 3

def mu1 : Dist3 (ZMod 3) Y3 (ZMod 3) := pathY2 mu3AP
def mu2 : Dist3 Y3 Y3 (ZMod 3) := pathX2 mu1

lemma mu1_margA (a : ZMod 3) : mu1.margA a = 1 / 3 := by
  have hpy : ∑ y : Y3, ∑ z : ZMod 3, mu1.pmf a y z = mu3AP.margA a := by
    have hstep1 : ∀ (x₂ z₁ : ZMod 3) (y₁ y₂ : ZMod 3),
        ∑ y₃ : ZMod 3, ∑ z₂ : ZMod 3,
          mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ * mu3AP.pmf x₂ y₃ z₂ /
            (mu3AP.margC z₁ * mu3AP.margA x₂) =
        mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ / mu3AP.margC z₁ := by
      intro x₂ z₁ y₁ y₂
      have hm : ∑ y₃ : ZMod 3, ∑ z₂ : ZMod 3, mu3AP.pmf x₂ y₃ z₂ = mu3AP.margA x₂ := rfl
      have ha : mu3AP.margA x₂ ≠ 0 := by rw [mu3AP_margA]; norm_num
      calc ∑ y₃, ∑ z₂,
            mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ * mu3AP.pmf x₂ y₃ z₂ /
              (mu3AP.margC z₁ * mu3AP.margA x₂)
          = (mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ / (mu3AP.margC z₁ * mu3AP.margA x₂)) *
            (∑ y₃, ∑ z₂, mu3AP.pmf x₂ y₃ z₂) := by
            rw [Finset.mul_sum]; congr 1; ext y₃; rw [Finset.mul_sum]; congr 1; ext z₂; ring
        _ = mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ / mu3AP.margC z₁ := by rw [hm]; field_simp [ha]
    have hstep2 : ∀ (z₁ y₁ : ZMod 3),
        ∑ y₂ : ZMod 3, ∑ x₂ : ZMod 3,
          mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ / mu3AP.margC z₁ = mu3AP.pmf a y₁ z₁ := by
      intro z₁ y₁
      have hm : ∑ y₂ : ZMod 3, ∑ x₂ : ZMod 3, mu3AP.pmf x₂ y₂ z₁ = mu3AP.margC z₁ := by
        unfold Dist3.margC; exact Finset.sum_comm
      have hc : mu3AP.margC z₁ ≠ 0 := by rw [mu3AP_margC]; norm_num
      calc ∑ y₂, ∑ x₂, mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ / mu3AP.margC z₁
          = (mu3AP.pmf a y₁ z₁ / mu3AP.margC z₁) * (∑ y₂, ∑ x₂, mu3AP.pmf x₂ y₂ z₁) := by
            rw [Finset.mul_sum]; congr 1; ext y₂; rw [Finset.mul_sum]; congr 1; ext x₂; ring
        _ = mu3AP.pmf a y₁ z₁ := by rw [hm]; field_simp [hc]
    unfold mu1 pathY2 pathX2
    have hmB : ∀ x, mu3AP.swapAB.margB x = mu3AP.margA x := fun _ => rfl
    have hmC : ∀ z, mu3AP.swapAB.margC z = mu3AP.margC z := fun z => by
      unfold Dist3.margC Dist3.swapAB; exact Finset.sum_comm
    change ∑ y : Y3, ∑ z₂ : ZMod 3, ∑ x₂ : ZMod 3, ∑ z₁ : ZMod 3,
      mu3AP.swapAB.pmf y.1 a z₁ * mu3AP.swapAB.pmf y.2.1 x₂ z₁ * mu3AP.swapAB.pmf y.2.2 x₂ z₂ /
        (mu3AP.swapAB.margC z₁ * mu3AP.swapAB.margB x₂) = mu3AP.margA a
    simp_rw [hmB, hmC, Fintype.sum_prod_type]
    dsimp only [Dist3.swapAB]
    calc ∑ y₁, ∑ y₂, ∑ y₃, ∑ z₂, ∑ x₂, ∑ z₁,
          mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ * mu3AP.pmf x₂ y₃ z₂ /
            (mu3AP.margC z₁ * mu3AP.margA x₂)
        = ∑ y₁, ∑ y₂, ∑ x₂, ∑ z₁, ∑ y₃, ∑ z₂,
            mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ * mu3AP.pmf x₂ y₃ z₂ /
              (mu3AP.margC z₁ * mu3AP.margA x₂) := by
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          calc ∑ y₃, ∑ z₂, ∑ x₂, ∑ z₁, _
              = ∑ y₃, ∑ x₂, ∑ z₂, ∑ z₁, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ x₂, ∑ y₃, ∑ z₂, ∑ z₁, _ := Finset.sum_comm
            _ = ∑ x₂, ∑ y₃, ∑ z₁, ∑ z₂, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ x₂, ∑ z₁, ∑ y₃, ∑ z₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y₁, ∑ y₂, ∑ x₂, ∑ z₁,
            mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ / mu3AP.margC z₁ := by simp_rw [hstep1]
      _ = ∑ y₁, ∑ z₁, ∑ y₂, ∑ x₂,
            mu3AP.pmf a y₁ z₁ * mu3AP.pmf x₂ y₂ z₁ / mu3AP.margC z₁ := by
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          calc ∑ y₂, ∑ x₂, ∑ z₁, _
              = ∑ y₂, ∑ z₁, ∑ x₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ z₁, ∑ y₂, ∑ x₂, _ := Finset.sum_comm
      _ = ∑ y₁, ∑ z₁, mu3AP.pmf a y₁ z₁ := by simp_rw [hstep2]
      _ = mu3AP.margA a := rfl
  rw [show mu1.margA a = ∑ y, ∑ z, mu1.pmf a y z from rfl, hpy, mu3AP_margA]

lemma mu2_margA1 (a₁ : ZMod 3) :
    ∑ a₂ : ZMod 3, ∑ a₃ : ZMod 3, mu2.margA (a₁, a₂, a₃) = 1 / 3 := by
  rw [show mu2 = pathX2 mu1 from rfl, pathX2_margA1, mu1_margA]

lemma mu2_margA3 (a₃ : ZMod 3) :
    ∑ a₁ : ZMod 3, ∑ a₂ : ZMod 3, mu2.margA (a₁, a₂, a₃) = 1 / 3 := by
  rw [show mu2 = pathX2 mu1 from rfl, pathX2_margA3, mu1_margA]

def witY0 (c d : ZMod 3) : ZMod 3 := if d = c + 1 then c + 1 else c
def witZ0 (c d : ZMod 3) : ZMod 3 := if d = c then c else c + 1

def pushX (a b : ZMod 3) (t : Bool) : Y3 := (a, if t then a else b, b)
def pushY (a b : ZMod 3) (t : Bool) : Y3 :=
  let y0 := if t then witY0 a b else witY0 b a
  (y0, y0, y0)
def pushZ (a b : ZMod 3) (t : Bool) : ZMod 3 :=
  if t then witZ0 a b else witZ0 b a

def muMinusPmf (x y : Y3) (z : ZMod 3) : ℝ :=
  ∑ a : ZMod 3, ∑ b : ZMod 3, ∑ t : Bool,
    if pushX a b t = x ∧ pushY a b t = y ∧ pushZ a b t = z then (1 : ℝ) / 18 else 0

lemma muMinusPmf_eval1 (G : Y3 → Y3 → ZMod 3 → ℝ) :
    ∑ x : Y3, ∑ y : Y3, ∑ z : ZMod 3, muMinusPmf x y z * G x y z =
      ∑ a : ZMod 3, ∑ b : ZMod 3, ∑ t : Bool,
        ((1 : ℝ) / 18) * G (pushX a b t) (pushY a b t) (pushZ a b t) := by
  unfold muMinusPmf
  simp_rw [Finset.sum_mul]
  calc ∑ x : Y3, ∑ y : Y3, ∑ z : ZMod 3, ∑ a : ZMod 3, ∑ b : ZMod 3, ∑ t : Bool,
        (if pushX a b t = x ∧ pushY a b t = y ∧ pushZ a b t = z then (1 : ℝ) / 18 else 0) * G x y z
      = ∑ p : (Y3 × Y3 × ZMod 3), ∑ q : (ZMod 3 × ZMod 3 × Bool),
          (if pushX q.1 q.2.1 q.2.2 = p.1 ∧ pushY q.1 q.2.1 q.2.2 = p.2.1 ∧
              pushZ q.1 q.2.1 q.2.2 = p.2.2 then (1 : ℝ) / 18 else 0) * G p.1 p.2.1 p.2.2 := by
        simp_rw [Fintype.sum_prod_type]
    _ = ∑ q : (ZMod 3 × ZMod 3 × Bool), ∑ p : (Y3 × Y3 × ZMod 3),
          (if (pushX q.1 q.2.1 q.2.2, pushY q.1 q.2.1 q.2.2, pushZ q.1 q.2.1 q.2.2) = p
            then ((1 : ℝ) / 18) * G p.1 p.2.1 p.2.2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        have hiff : (pushX q.1 q.2.1 q.2.2 = p.1 ∧ pushY q.1 q.2.1 q.2.2 = p.2.1 ∧
            pushZ q.1 q.2.1 q.2.2 = p.2.2) ↔
            (pushX q.1 q.2.1 q.2.2, pushY q.1 q.2.1 q.2.2, pushZ q.1 q.2.1 q.2.2) = p := by
          rcases p with ⟨x, y, z⟩
          constructor
          · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]
          · intro h; injection h with h1 h23; injection h23 with h2 h3; exact ⟨h1, h2, h3⟩
        by_cases h : (pushX q.1 q.2.1 q.2.2, pushY q.1 q.2.1 q.2.2, pushZ q.1 q.2.1 q.2.2) = p
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, zero_mul]
    _ = ∑ q : (ZMod 3 × ZMod 3 × Bool),
          ((1 : ℝ) / 18) * G (pushX q.1 q.2.1 q.2.2) (pushY q.1 q.2.1 q.2.2) (pushZ q.1 q.2.1 q.2.2) := by
        refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_ite_eq Finset.univ]; simp
    _ = ∑ a : ZMod 3, ∑ b : ZMod 3, ∑ t : Bool,
          ((1 : ℝ) / 18) * G (pushX a b t) (pushY a b t) (pushZ a b t) := by
        simp_rw [Fintype.sum_prod_type]

def muMinus : Dist3 Y3 Y3 (ZMod 3) where
  pmf := muMinusPmf
  nonneg x y z :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> norm_num
  sum_eq_one := by
    have h := muMinusPmf_eval1 (fun _ _ _ => (1 : ℝ))
    simp only [mul_one] at h
    rw [h, sum_zmod3]
    simp only [sum_zmod3, Fintype.sum_bool]
    norm_num

lemma muMinus_margA1 (a₁ : ZMod 3) :
    ∑ a₂ : ZMod 3, ∑ a₃ : ZMod 3, muMinus.margA (a₁, a₂, a₃) = 1 / 3 := by
  have h := muMinusPmf_eval1 (fun x _ _ => if x.1 = a₁ then (1 : ℝ) else 0)
  have hlhs : ∑ x : Y3, ∑ y : Y3, ∑ z : ZMod 3,
      muMinus.pmf x y z * (if x.1 = a₁ then (1 : ℝ) else 0) =
      ∑ a₂ : ZMod 3, ∑ a₃ : ZMod 3, muMinus.margA (a₁, a₂, a₃) := by
    unfold Dist3.margA
    rw [Fintype.sum_prod_type]
    have hcollapse : ∀ a : ZMod 3,
        ∑ p : ZMod 3 × ZMod 3, ∑ y : Y3, ∑ z : ZMod 3,
          muMinus.pmf (a, p) y z * (if a = a₁ then (1 : ℝ) else 0) =
        if a = a₁ then ∑ a₂ : ZMod 3, ∑ a₃ : ZMod 3, ∑ y : Y3, ∑ z : ZMod 3,
          muMinus.pmf (a, a₂, a₃) y z else 0 := by
      intro a
      rw [Fintype.sum_prod_type]
      by_cases ha : a = a₁ <;> simp [ha]
    simp_rw [hcollapse]
    rw [Finset.sum_ite_eq' Finset.univ a₁, if_pos (mem_univ a₁)]
  rw [← hlhs]
  change ∑ x : Y3, ∑ y : Y3, ∑ z : ZMod 3,
      muMinusPmf x y z * (if x.1 = a₁ then (1 : ℝ) else 0) = 1 / 3
  rw [h]
  have hrewrite :
      ∑ a : ZMod 3, ∑ b : ZMod 3, ∑ t : Bool,
        ((1 : ℝ) / 18) * (if (pushX a b t).1 = a₁ then (1 : ℝ) else 0) =
      ∑ a : ZMod 3, if a = a₁ then (1 : ℝ) / 3 else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ b : ZMod 3,
        ∑ t : Bool, ((1 : ℝ) / 18) * (if (pushX a b t).1 = a₁ then (1 : ℝ) else 0) =
        if a = a₁ then (1 : ℝ) / 9 else 0 := by
      intro b
      rw [Fintype.sum_bool]
      by_cases ha : a = a₁
      · rw [if_pos (show (pushX a b true).1 = a₁ from ha),
            if_pos (show (pushX a b false).1 = a₁ from ha), if_pos ha]; norm_num
      · rw [if_neg (show (pushX a b true).1 ≠ a₁ from ha),
            if_neg (show (pushX a b false).1 ≠ a₁ from ha), if_neg ha]; norm_num
    simp_rw [hinner, sum_zmod3]
    split_ifs <;> norm_num
  rw [hrewrite, Finset.sum_ite_eq' Finset.univ a₁, if_pos (mem_univ a₁)]

lemma muMinus_margA3 (a₃ : ZMod 3) :
    ∑ a₁ : ZMod 3, ∑ a₂ : ZMod 3, muMinus.margA (a₁, a₂, a₃) = 1 / 3 := by
  have h := muMinusPmf_eval1 (fun x _ _ => if x.2.2 = a₃ then (1 : ℝ) else 0)
  have hlhs : ∑ x : Y3, ∑ y : Y3, ∑ z : ZMod 3,
      muMinus.pmf x y z * (if x.2.2 = a₃ then (1 : ℝ) else 0) =
      ∑ a₁ : ZMod 3, ∑ a₂ : ZMod 3, muMinus.margA (a₁, a₂, a₃) := by
    unfold Dist3.margA
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    have hcollapse : ∀ a : ZMod 3,
        ∑ y : Y3, ∑ z : ZMod 3,
          muMinus.pmf (a₁, a₂, a) y z * (if a = a₃ then (1 : ℝ) else 0) =
        if a = a₃ then ∑ y : Y3, ∑ z : ZMod 3, muMinus.pmf (a₁, a₂, a) y z else 0 := by
      intro a; by_cases ha : a = a₃ <;> simp [ha]
    simp_rw [hcollapse]
    rw [Finset.sum_ite_eq' Finset.univ a₃, if_pos (mem_univ a₃)]
  rw [← hlhs]
  change ∑ x : Y3, ∑ y : Y3, ∑ z : ZMod 3,
      muMinusPmf x y z * (if x.2.2 = a₃ then (1 : ℝ) else 0) = 1 / 3
  rw [h]
  have hrewrite :
      ∑ a : ZMod 3, ∑ b : ZMod 3, ∑ t : Bool,
        ((1 : ℝ) / 18) * (if (pushX a b t).2.2 = a₃ then (1 : ℝ) else 0) =
      ∑ _a : ZMod 3, ((1 : ℝ) / 9) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ b : ZMod 3,
        ∑ t : Bool, ((1 : ℝ) / 18) * (if (pushX a b t).2.2 = a₃ then (1 : ℝ) else 0) =
        if b = a₃ then (1 : ℝ) / 9 else 0 := by
      intro b
      rw [Fintype.sum_bool]
      by_cases hb : b = a₃
      · rw [if_pos (show (pushX a b true).2.2 = a₃ from hb),
            if_pos (show (pushX a b false).2.2 = a₃ from hb), if_pos hb]; norm_num
      · rw [if_neg (show (pushX a b true).2.2 ≠ a₃ from hb),
            if_neg (show (pushX a b false).2.2 ≠ a₃ from hb), if_neg hb]; norm_num
    simp_rw [hinner, Finset.sum_ite_eq' Finset.univ a₃, if_pos (mem_univ a₃)]
  rw [hrewrite, sum_zmod3]
  norm_num

lemma muMinus_eval {n : ℕ} (F : (Fin n → Y3) → (Fin n → Y3) → (Fin n → ZMod 3) → ℝ) :
    ∑ x, ∑ y, ∑ z, muMinus.prodPmf x y z * F x y z =
      (∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool,
        F (fun i => pushX (a i) (b i) (t i))
          (fun i => pushY (a i) (b i) (t i))
          (fun i => pushZ (a i) (b i) (t i))) / (18 : ℝ) ^ n := by
  have hpmf : ∀ (x : Fin n → Y3) (y : Fin n → Y3) (z : Fin n → ZMod 3),
      muMinus.prodPmf x y z =
        ∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool,
          if (fun i => pushX (a i) (b i) (t i)) = x ∧
             (fun i => pushY (a i) (b i) (t i)) = y ∧
             (fun i => pushZ (a i) (b i) (t i)) = z
          then ((1 : ℝ) / 18) ^ n else 0 := by
    intro x y z
    unfold Dist3.prodPmf muMinus muMinusPmf
    dsimp only
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (fun i => pushX (a i) (b i) (t i)) = x ∧
                 (fun i => pushY (a i) (b i) (t i)) = y ∧
                 (fun i => pushZ (a i) (b i) (t i)) = z
    · rw [if_pos h]
      have hi : ∀ i, (if pushX (a i) (b i) (t i) = x i ∧ pushY (a i) (b i) (t i) = y i ∧
          pushZ (a i) (b i) (t i) = z i then (1 : ℝ) / 18 else 0) = (1 : ℝ) / 18 := by
        intro i
        rw [if_pos ⟨congrFun h.1 i, congrFun h.2.1 i, congrFun h.2.2 i⟩]
      simp_rw [hi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [if_neg h]
      have hex : ∃ i, ¬ (pushX (a i) (b i) (t i) = x i ∧ pushY (a i) (b i) (t i) = y i ∧
          pushZ (a i) (b i) (t i) = z i) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2.1, funext fun i => (hall i).2.2⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [hpmf, Finset.sum_mul]
  calc ∑ x, ∑ y, ∑ z, ∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool,
        (if (fun i => pushX (a i) (b i) (t i)) = x ∧
            (fun i => pushY (a i) (b i) (t i)) = y ∧
            (fun i => pushZ (a i) (b i) (t i)) = z
          then ((1 : ℝ) / 18) ^ n else 0) * F x y z
      = ∑ p : (Fin n → Y3) × (Fin n → Y3) × (Fin n → ZMod 3),
        ∑ q : 𝔽₃ n × 𝔽₃ n × (Fin n → Bool),
          (if (fun i => pushX (q.1 i) (q.2.1 i) (q.2.2 i)) = p.1 ∧
              (fun i => pushY (q.1 i) (q.2.1 i) (q.2.2 i)) = p.2.1 ∧
              (fun i => pushZ (q.1 i) (q.2.1 i) (q.2.2 i)) = p.2.2
            then ((1 : ℝ) / 18) ^ n else 0) * F p.1 p.2.1 p.2.2 := by
        simp_rw [Fintype.sum_prod_type]
    _ = ∑ q : 𝔽₃ n × 𝔽₃ n × (Fin n → Bool),
        ∑ p : (Fin n → Y3) × (Fin n → Y3) × (Fin n → ZMod 3),
          (if ((fun i => pushX (q.1 i) (q.2.1 i) (q.2.2 i)),
               (fun i => pushY (q.1 i) (q.2.1 i) (q.2.2 i)),
               (fun i => pushZ (q.1 i) (q.2.1 i) (q.2.2 i))) = p
            then ((1 : ℝ) / 18) ^ n * F p.1 p.2.1 p.2.2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        have hiff : ((fun i => pushX (q.1 i) (q.2.1 i) (q.2.2 i)) = p.1 ∧
            (fun i => pushY (q.1 i) (q.2.1 i) (q.2.2 i)) = p.2.1 ∧
            (fun i => pushZ (q.1 i) (q.2.1 i) (q.2.2 i)) = p.2.2) ↔
            ((fun i => pushX (q.1 i) (q.2.1 i) (q.2.2 i)),
             (fun i => pushY (q.1 i) (q.2.1 i) (q.2.2 i)),
             (fun i => pushZ (q.1 i) (q.2.1 i) (q.2.2 i))) = p := by
          rcases p with ⟨x, y, z⟩
          constructor
          · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]
          · intro h; injection h with h1 h23; injection h23 with h2 h3; exact ⟨h1, h2, h3⟩
        by_cases h : ((fun i => pushX (q.1 i) (q.2.1 i) (q.2.2 i)),
             (fun i => pushY (q.1 i) (q.2.1 i) (q.2.2 i)),
             (fun i => pushZ (q.1 i) (q.2.1 i) (q.2.2 i))) = p
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, zero_mul]
    _ = ∑ q : 𝔽₃ n × 𝔽₃ n × (Fin n → Bool),
          ((1 : ℝ) / 18) ^ n *
            F (fun i => pushX (q.1 i) (q.2.1 i) (q.2.2 i))
              (fun i => pushY (q.1 i) (q.2.1 i) (q.2.2 i))
              (fun i => pushZ (q.1 i) (q.2.1 i) (q.2.2 i)) := by
        refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_ite_eq Finset.univ]; simp
    _ = (∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool,
          F (fun i => pushX (a i) (b i) (t i))
            (fun i => pushY (a i) (b i) (t i))
            (fun i => pushZ (a i) (b i) (t i))) / (18 : ℝ) ^ n := by
        simp_rw [Fintype.sum_prod_type, one_div, inv_pow, ← Finset.mul_sum, div_eq_inv_mul]

lemma mu1_ge_of_witness (x₁ : ZMod 3) (y : Y3) (z₂ x₂ z₁ : ZMod 3)
    (h1 : (y.1 = x₁ ∧ z₁ = x₁) ∨ (y.1 = x₁ + 1 ∧ z₁ = x₁ + 2))
    (h2 : (y.2.1 = x₂ ∧ z₁ = x₂) ∨ (y.2.1 = x₂ + 1 ∧ z₁ = x₂ + 2))
    (h3 : (y.2.2 = x₂ ∧ z₂ = x₂) ∨ (y.2.2 = x₂ + 1 ∧ z₂ = x₂ + 2)) :
    (1 : ℝ) / 24 ≤ mu1.pmf x₁ y z₂ := by
  unfold mu1 pathY2 pathX2 Dist3.swapAB
  dsimp only
  have hnn : ∀ x₂' z₁', 0 ≤ mu3AP.pmf x₁ y.1 z₁' * mu3AP.pmf x₂' y.2.1 z₁' * mu3AP.pmf x₂' y.2.2 z₂ /
      (mu3AP.swapAB.margC z₁' * mu3AP.swapAB.margB x₂') := fun x₂' z₁' =>
    div_nonneg (mul_nonneg (mul_nonneg (mu3AP.nonneg _ _ _) (mu3AP.nonneg _ _ _)) (mu3AP.nonneg _ _ _))
      (mul_nonneg (mu3AP.swapAB.margC_nonneg _) (mu3AP.swapAB.margB_nonneg _))
  have hterm :
      mu3AP.pmf x₁ y.1 z₁ * mu3AP.pmf x₂ y.2.1 z₁ * mu3AP.pmf x₂ y.2.2 z₂ /
        (mu3AP.swapAB.margC z₁ * mu3AP.swapAB.margB x₂) ≤
      ∑ x₂' : ZMod 3, ∑ z₁' : ZMod 3,
        mu3AP.pmf x₁ y.1 z₁' * mu3AP.pmf x₂' y.2.1 z₁' * mu3AP.pmf x₂' y.2.2 z₂ /
          (mu3AP.swapAB.margC z₁' * mu3AP.swapAB.margB x₂') := by
    calc _ ≤ ∑ z₁' : ZMod 3, _ :=
            Finset.single_le_sum (fun z₁' _ => hnn x₂ z₁') (mem_univ z₁)
      _ ≤ ∑ x₂' : ZMod 3, ∑ z₁' : ZMod 3, _ :=
            Finset.single_le_sum (fun x₂' _ => Finset.sum_nonneg fun z₁' _ => hnn x₂' z₁') (mem_univ x₂)
  refine le_trans ?_ hterm
  have hmB : mu3AP.swapAB.margB x₂ = 1 / 3 := mu3AP_margA x₂
  have hmC : mu3AP.swapAB.margC z₁ = 1 / 3 := by
    have : mu3AP.swapAB.margC z₁ = mu3AP.margC z₁ := by
      unfold Dist3.margC Dist3.swapAB; exact Finset.sum_comm
    rw [this, mu3AP_margC]
  have hp1 : mu3AP.pmf x₁ y.1 z₁ = 1 / 6 := by unfold mu3AP; dsimp only; rw [if_pos h1]
  have hp2 : mu3AP.pmf x₂ y.2.1 z₁ = 1 / 6 := by unfold mu3AP; dsimp only; rw [if_pos h2]
  have hp3 : mu3AP.pmf x₂ y.2.2 z₂ = 1 / 6 := by unfold mu3AP; dsimp only; rw [if_pos h3]
  rw [hp1, hp2, hp3, hmB, hmC]; norm_num

lemma mu2_ge_of_witness (x : Y3) (y₁ : Y3) (z₂ : ZMod 3) (y₂ : Y3) (z₁ : ZMod 3)
    (h1 : (1 : ℝ) / 24 ≤ mu1.pmf x.1 y₁ z₁)
    (h2 : (1 : ℝ) / 24 ≤ mu1.pmf x.2.1 y₂ z₁)
    (h3 : (1 : ℝ) / 24 ≤ mu1.pmf x.2.2 y₂ z₂) :
    (1 : ℝ) / 13824 ≤ mu2.pmf x y₁ z₂ := by
  unfold mu2 pathX2
  dsimp only
  have hnn : ∀ y₂' z₁', 0 ≤ mu1.pmf x.1 y₁ z₁' * mu1.pmf x.2.1 y₂' z₁' * mu1.pmf x.2.2 y₂' z₂ /
      (mu1.margC z₁' * mu1.margB y₂') := fun y₂' z₁' =>
    div_nonneg (mul_nonneg (mul_nonneg (mu1.nonneg _ _ _) (mu1.nonneg _ _ _)) (mu1.nonneg _ _ _))
      (mul_nonneg (mu1.margC_nonneg _) (mu1.margB_nonneg _))
  have hterm :
      mu1.pmf x.1 y₁ z₁ * mu1.pmf x.2.1 y₂ z₁ * mu1.pmf x.2.2 y₂ z₂ /
        (mu1.margC z₁ * mu1.margB y₂) ≤
      ∑ y₂' : Y3, ∑ z₁' : ZMod 3,
        mu1.pmf x.1 y₁ z₁' * mu1.pmf x.2.1 y₂' z₁' * mu1.pmf x.2.2 y₂' z₂ /
          (mu1.margC z₁' * mu1.margB y₂') := by
    calc _ ≤ ∑ z₁' : ZMod 3, _ :=
            Finset.single_le_sum (fun z₁' _ => hnn y₂ z₁') (mem_univ z₁)
      _ ≤ ∑ y₂' : Y3, ∑ z₁' : ZMod 3, _ :=
            Finset.single_le_sum (fun y₂' _ => Finset.sum_nonneg fun z₁' _ => hnn y₂' z₁') (mem_univ y₂)
  refine le_trans ?_ hterm
  have hCpos : 0 < mu1.margC z₁ := lt_of_lt_of_le (by norm_num) (h1.trans (mu1.pmf_le_margC _ _ _))
  have hBpos : 0 < mu1.margB y₂ := lt_of_lt_of_le (by norm_num) (h2.trans (mu1.pmf_le_margB _ _ _))
  have hCle : mu1.margC z₁ ≤ 1 := mu1.margC_le_one z₁
  have hBle : mu1.margB y₂ ≤ 1 := mu1.margB_le_one y₂
  have hden_pos : 0 < mu1.margC z₁ * mu1.margB y₂ := mul_pos hCpos hBpos
  have hden_le : mu1.margC z₁ * mu1.margB y₂ ≤ 1 := by nlinarith
  have hnum : (1 : ℝ) / 13824 ≤ mu1.pmf x.1 y₁ z₁ * mu1.pmf x.2.1 y₂ z₁ * mu1.pmf x.2.2 y₂ z₂ := by
    have h12 : (1 : ℝ) / 576 ≤ mu1.pmf x.1 y₁ z₁ * mu1.pmf x.2.1 y₂ z₁ := by nlinarith
    nlinarith
  rw [le_div_iff₀ hden_pos]
  nlinarith

lemma mu2_push_ge (a b : ZMod 3) (t : Bool) :
    (1 : ℝ) / 13824 ≤ mu2.pmf (pushX a b t) (pushY a b t) (pushZ a b t) := by
  have h3 : (3 : ZMod 3) = 0 := rfl
  have hsub_cases : ∀ c d : ZMod 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by
    intro c d
    rcases zmod3_cases (d - c) with h | h | h
    · left; exact sub_eq_zero.mp h
    · right; left; exact eq_add_of_sub_eq' h
    · right; right; exact eq_add_of_sub_eq' h
  have hccd : ∀ c d : ZMod 3,
      (1 : ℝ) / 13824 ≤ mu2.pmf (c, c, d) (witY0 c d, witY0 c d, witY0 c d) (witZ0 c d) := by
    intro c d
    rcases hsub_cases c d with hd | hd | hd <;> rw [hd]
    · have hy : witY0 c c = c := by
        unfold witY0
        rw [if_neg (fun h => (by decide : (0 : ZMod 3) ≠ 1) (add_left_cancel ((add_zero c).trans h)))]
      have hz : witZ0 c c = c := by unfold witZ0; rw [if_pos rfl]
      rw [hy, hz]
      exact mu2_ge_of_witness _ _ _ (c, c, c) c
        (mu1_ge_of_witness c (c, c, c) c c c (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
        (mu1_ge_of_witness c (c, c, c) c c c (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
        (mu1_ge_of_witness c (c, c, c) c c c (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
    · have hy : witY0 c (c + 1) = c + 1 := by unfold witY0; rw [if_pos rfl]
      have hz : witZ0 c (c + 1) = c + 1 := by
        unfold witZ0
        rw [if_neg (fun h => (by decide : (1 : ZMod 3) ≠ 0) (add_left_cancel (h.trans (add_zero c).symm)))]
      rw [hy, hz]
      exact mu2_ge_of_witness _ _ _ (c + 1, c + 1, c + 1) (c + 2)
        (mu1_ge_of_witness c (c + 1, c + 1, c + 1) (c + 2) c (c + 2)
          (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
        (mu1_ge_of_witness c (c + 1, c + 1, c + 1) (c + 2) c (c + 2)
          (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))
        (mu1_ge_of_witness (c + 1) (c + 1, c + 1, c + 1) (c + 1) (c + 1) (c + 1)
          (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
    · have hy : witY0 c (c + 2) = c := by
        unfold witY0
        rw [if_neg (fun h => (by decide : (2 : ZMod 3) ≠ 1) (add_left_cancel h))]
      have hz : witZ0 c (c + 2) = c + 1 := by
        unfold witZ0
        rw [if_neg (fun h => (by decide : (2 : ZMod 3) ≠ 0) (add_left_cancel (h.trans (add_zero c).symm)))]
      rw [hy, hz]
      have h21 : (c + 2) + 1 = c := by
        calc c + 2 + 1 = c + 3 := by ring
          _ = c + 0 := by rw [h3]
          _ = c := add_zero c
      have h22 : (c + 2) + 2 = c + 1 := by
        calc c + 2 + 2 = c + 1 + 3 := by ring
          _ = c + 1 + 0 := by rw [h3]
          _ = c + 1 := add_zero _
      exact mu2_ge_of_witness _ _ _ (c, c, c) c
        (mu1_ge_of_witness c (c, c, c) c c c (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
        (mu1_ge_of_witness c (c, c, c) c c c (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
        (mu1_ge_of_witness (c + 2) (c, c, c) (c + 1) (c + 2) (c + 1)
          (Or.inr ⟨h21.symm, h22.symm⟩) (Or.inr ⟨h21.symm, h22.symm⟩) (Or.inr ⟨h21.symm, h22.symm⟩))
  have hdcc : ∀ c d : ZMod 3,
      (1 : ℝ) / 13824 ≤ mu2.pmf (d, c, c) (witY0 c d, witY0 c d, witY0 c d) (witZ0 c d) := by
    intro c d
    rcases hsub_cases c d with hd | hd | hd <;> rw [hd]
    · exact hccd c c
    · have hy : witY0 c (c + 1) = c + 1 := by unfold witY0; rw [if_pos rfl]
      have hz : witZ0 c (c + 1) = c + 1 := by
        unfold witZ0
        rw [if_neg (fun h => (by decide : (1 : ZMod 3) ≠ 0) (add_left_cancel (h.trans (add_zero c).symm)))]
      rw [hy, hz]
      have h12 : (c + 1) + 2 = c := by
        calc c + 1 + 2 = c + 3 := by ring
          _ = c + 0 := by rw [h3]
          _ = c := add_zero c
      have h11 : (c + 1) + 1 = c + 2 := by ring
      exact mu2_ge_of_witness _ _ _ (c, c + 2, c + 1) (c + 1)
        (mu1_ge_of_witness (c + 1) (c + 1, c + 1, c + 1) (c + 1) (c + 1) (c + 1)
          (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
        (mu1_ge_of_witness c (c, c + 2, c + 1) (c + 1) (c + 1) c
          (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨h11.symm, h12.symm⟩) (Or.inl ⟨rfl, rfl⟩))
        (mu1_ge_of_witness c (c, c + 2, c + 1) (c + 1) (c + 1) c
          (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨h11.symm, h12.symm⟩) (Or.inl ⟨rfl, rfl⟩))
    · have hy : witY0 c (c + 2) = c := by
        unfold witY0
        rw [if_neg (fun h => (by decide : (2 : ZMod 3) ≠ 1) (add_left_cancel h))]
      have hz : witZ0 c (c + 2) = c + 1 := by
        unfold witZ0
        rw [if_neg (fun h => (by decide : (2 : ZMod 3) ≠ 0) (add_left_cancel (h.trans (add_zero c).symm)))]
      rw [hy, hz]
      have h21 : (c + 2) + 1 = c := by
        calc c + 2 + 1 = c + 3 := by ring
          _ = c + 0 := by rw [h3]
          _ = c := add_zero c
      have h22 : (c + 2) + 2 = c + 1 := by
        calc c + 2 + 2 = c + 1 + 3 := by ring
          _ = c + 1 + 0 := by rw [h3]
          _ = c + 1 := add_zero _
      have h12 : (c + 1) + 2 = c := by
        calc c + 1 + 2 = c + 3 := by ring
          _ = c + 0 := by rw [h3]
          _ = c := add_zero c
      have h11 : (c + 1) + 1 = c + 2 := by ring
      exact mu2_ge_of_witness _ _ _ (c, c + 2, c + 1) (c + 1)
        (mu1_ge_of_witness (c + 2) (c, c, c) (c + 1) (c + 2) (c + 1)
          (Or.inr ⟨h21.symm, h22.symm⟩) (Or.inr ⟨h21.symm, h22.symm⟩) (Or.inr ⟨h21.symm, h22.symm⟩))
        (mu1_ge_of_witness c (c, c + 2, c + 1) (c + 1) (c + 1) c
          (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨h11.symm, h12.symm⟩) (Or.inl ⟨rfl, rfl⟩))
        (mu1_ge_of_witness c (c, c + 2, c + 1) (c + 1) (c + 1) c
          (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨h11.symm, h12.symm⟩) (Or.inl ⟨rfl, rfl⟩))
  cases t
  · simpa [pushX, pushY, pushZ] using hdcc b a
  · simpa [pushX, pushY, pushZ] using hccd a b

def alpha0 : ℝ := 1 / 1536

lemma alpha0_muMinus_le_mu2 (x y : Y3) (z : ZMod 3) :
    alpha0 * muMinus.pmf x y z ≤ mu2.pmf x y z := by
  by_cases h0 : muMinus.pmf x y z = 0
  · rw [h0, mul_zero]; exact mu2.nonneg x y z
  · have hex : ∃ a b : ZMod 3, ∃ t : Bool, pushX a b t = x ∧ pushY a b t = y ∧ pushZ a b t = z := by
      by_contra hall
      push Not at hall
      apply h0
      unfold muMinus muMinusPmf; dsimp only
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg]; intro ⟨h1, h2, h3⟩; exact hall a b t h1 h2 h3
    obtain ⟨a, b, t, rfl, rfl, rfl⟩ := hex
    have hle9 : muMinus.pmf (pushX a b t) (pushY a b t) (pushZ a b t) ≤ 1 / 9 := by
      unfold muMinus muMinusPmf; dsimp only
      have hterm : ∀ a' b' : ZMod 3,
          (∑ t' : Bool, if pushX a' b' t' = pushX a b t ∧ pushY a' b' t' = pushY a b t ∧
            pushZ a' b' t' = pushZ a b t then (1 : ℝ) / 18 else 0) ≤
          if a' = a ∧ b' = b then (1 : ℝ) / 9 else 0 := by
        intro a' b'
        by_cases hab : a' = a ∧ b' = b
        · rw [if_pos hab, Fintype.sum_bool]
          have h1 : (if pushX a' b' true = pushX a b t ∧ pushY a' b' true = pushY a b t ∧
            pushZ a' b' true = pushZ a b t then (1 : ℝ) / 18 else 0) ≤ 1 / 18 := by split_ifs <;> norm_num
          have h2 : (if pushX a' b' false = pushX a b t ∧ pushY a' b' false = pushY a b t ∧
            pushZ a' b' false = pushZ a b t then (1 : ℝ) / 18 else 0) ≤ 1 / 18 := by split_ifs <;> norm_num
          linarith
        · rw [if_neg hab]
          refine Finset.sum_nonpos fun t' _ => ?_
          rw [if_neg]; intro ⟨hx, _, _⟩
          apply hab
          unfold pushX at hx
          exact ⟨(Prod.mk.inj hx).1, (Prod.mk.inj (Prod.mk.inj hx).2).2⟩
      calc ∑ a' : ZMod 3, ∑ b' : ZMod 3, ∑ t' : Bool,
            (if pushX a' b' t' = pushX a b t ∧ pushY a' b' t' = pushY a b t ∧
              pushZ a' b' t' = pushZ a b t then (1 : ℝ) / 18 else 0)
          ≤ ∑ a' : ZMod 3, ∑ b' : ZMod 3, (if a' = a ∧ b' = b then (1 : ℝ) / 9 else 0) :=
            Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ => hterm a' b'
        _ = 1 / 9 := by
            have hinner : ∀ a' : ZMod 3,
                ∑ b' : ZMod 3, (if a' = a ∧ b' = b then (1 : ℝ) / 9 else 0) =
                if a' = a then 1 / 9 else 0 := by
              intro a'
              by_cases ha' : a' = a
              · simp [ha']
              · simp [ha']
            simp_rw [hinner, Finset.sum_ite_eq' Finset.univ a, if_pos (mem_univ a)]
    calc alpha0 * muMinus.pmf (pushX a b t) (pushY a b t) (pushZ a b t)
        ≤ alpha0 * (1 / 9) := mul_le_mul_of_nonneg_left hle9 (by unfold alpha0; norm_num)
      _ = 1 / 13824 := by unfold alpha0; norm_num
      _ ≤ mu2.pmf (pushX a b t) (pushY a b t) (pushZ a b t) := mu2_push_ge a b t

def nu : Dist3 Y3 Y3 (ZMod 3) where
  pmf x y z := (mu2.pmf x y z - alpha0 * muMinus.pmf x y z) / (1 - alpha0)
  nonneg x y z :=
    div_nonneg (sub_nonneg.mpr (alpha0_muMinus_le_mu2 x y z)) (by unfold alpha0; norm_num)
  sum_eq_one := by
    have h1a : 1 - alpha0 ≠ 0 := by unfold alpha0; norm_num
    simp_rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mu2.sum_eq_one, muMinus.sum_eq_one]
    field_simp [h1a]

lemma mu2_eq_mix (x y : Y3) (z : ZMod 3) :
    mu2.pmf x y z = alpha0 * muMinus.pmf x y z + (1 - alpha0) * nu.pmf x y z := by
  unfold nu; dsimp only
  have h1a : 1 - alpha0 ≠ 0 := by unfold alpha0; norm_num
  field_simp [h1a]; ring

lemma nu_margA1 (a₁ : ZMod 3) :
    ∑ a₂ : ZMod 3, ∑ a₃ : ZMod 3, nu.margA (a₁, a₂, a₃) = 1 / 3 := by
  have h1a : 1 - alpha0 ≠ 0 := by unfold alpha0; norm_num
  unfold Dist3.margA nu; dsimp only
  simp_rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : ∑ a₂ : ZMod 3, ∑ a₃ : ZMod 3, ∑ y : Y3, ∑ z : ZMod 3, mu2.pmf (a₁, a₂, a₃) y z = 1 / 3 :=
    mu2_margA1 a₁
  have hm : ∑ a₂ : ZMod 3, ∑ a₃ : ZMod 3, ∑ y : Y3, ∑ z : ZMod 3, muMinus.pmf (a₁, a₂, a₃) y z = 1 / 3 :=
    muMinus_margA1 a₁
  rw [h2, hm]; field_simp [h1a]

lemma nu_margA3 (a₃ : ZMod 3) :
    ∑ a₁ : ZMod 3, ∑ a₂ : ZMod 3, nu.margA (a₁, a₂, a₃) = 1 / 3 := by
  have h1a : 1 - alpha0 ≠ 0 := by unfold alpha0; norm_num
  unfold Dist3.margA nu; dsimp only
  simp_rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : ∑ a₁ : ZMod 3, ∑ a₂ : ZMod 3, ∑ y : Y3, ∑ z : ZMod 3, mu2.pmf (a₁, a₂, a₃) y z = 1 / 3 :=
    mu2_margA3 a₃
  have hm : ∑ a₁ : ZMod 3, ∑ a₂ : ZMod 3, ∑ y : Y3, ∑ z : ZMod 3, muMinus.pmf (a₁, a₂, a₃) y z = 1 / 3 :=
    muMinus_margA3 a₃
  rw [h2, hm]; field_simp [h1a]

lemma nu_expect_first {n : ℕ} (G : 𝔽₃ n → ℝ) :
    ∑ x : Fin n → Y3, ∑ y : Fin n → Y3, ∑ z : Fin n → ZMod 3,
      nu.prodPmf x y z * G (fun i => (x i).1) = (∑ u : 𝔽₃ n, G u) / (3 : ℝ) ^ n := by
  have h1 : ∀ x : Fin n → Y3,
      ∑ y : Fin n → Y3, ∑ z : Fin n → ZMod 3, nu.prodPmf x y z * G (fun i => (x i).1) =
      nu.prodMargA x * G (fun i => (x i).1) := by
    intro x
    simp_rw [← Finset.sum_mul, nu.sum_prodPmf_A]
  simp_rw [h1]
  rw [Fintype.sum_equiv (piTripleEquiv (ZMod 3) n) _ (fun t =>
    nu.prodMargA ((piTripleEquiv (ZMod 3) n).symm t) * G t.1) (fun x => by
    rw [(piTripleEquiv (ZMod 3) n).symm_apply_apply x]; rfl)]
  simp_rw [Fintype.sum_prod_type]
  have h2 : ∀ u : 𝔽₃ n,
      ∑ v : 𝔽₃ n, ∑ w : 𝔽₃ n, nu.prodMargA (fun i => (u i, v i, w i)) = ((1 : ℝ) / 3) ^ n := by
    intro u
    unfold Dist3.prodMargA
    calc ∑ v : 𝔽₃ n, ∑ w : 𝔽₃ n, ∏ i, nu.margA (u i, v i, w i)
        = ∑ v : 𝔽₃ n, ∏ i, ∑ a₃ : ZMod 3, nu.margA (u i, v i, a₃) := by
          refine Finset.sum_congr rfl fun v _ =>
            (Fintype.prod_sum (fun i a₃ => nu.margA (u i, v i, a₃))).symm
      _ = ∏ i : Fin n, ∑ a₂ : ZMod 3, ∑ a₃ : ZMod 3, nu.margA (u i, a₂, a₃) :=
          (Fintype.prod_sum (fun i a₂ => ∑ a₃ : ZMod 3, nu.margA (u i, a₂, a₃))).symm
      _ = ∏ _i : Fin n, ((1 : ℝ) / 3) := Finset.prod_congr rfl fun i _ => nu_margA1 (u i)
      _ = ((1 : ℝ) / 3) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ u : 𝔽₃ n, ∑ v : 𝔽₃ n, ∑ w : 𝔽₃ n,
        nu.prodMargA ((piTripleEquiv (ZMod 3) n).symm (u, v, w)) * G u
      = ∑ u : 𝔽₃ n, (∑ v : 𝔽₃ n, ∑ w : 𝔽₃ n, nu.prodMargA (fun i => (u i, v i, w i))) * G u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp_rw [← Finset.sum_mul]; rfl
    _ = ∑ u : 𝔽₃ n, ((1 : ℝ) / 3) ^ n * G u := by simp_rw [h2]
    _ = (∑ u : 𝔽₃ n, G u) / (3 : ℝ) ^ n := by
        rw [← Finset.mul_sum, one_div, inv_pow, div_eq_inv_mul]

lemma nu_expect_third {n : ℕ} (G : 𝔽₃ n → ℝ) :
    ∑ x : Fin n → Y3, ∑ y : Fin n → Y3, ∑ z : Fin n → ZMod 3,
      nu.prodPmf x y z * G (fun i => (x i).2.2) = (∑ u : 𝔽₃ n, G u) / (3 : ℝ) ^ n := by
  have h1 : ∀ x : Fin n → Y3,
      ∑ y : Fin n → Y3, ∑ z : Fin n → ZMod 3, nu.prodPmf x y z * G (fun i => (x i).2.2) =
      nu.prodMargA x * G (fun i => (x i).2.2) := by
    intro x
    simp_rw [← Finset.sum_mul, nu.sum_prodPmf_A]
  simp_rw [h1]
  rw [Fintype.sum_equiv (piTripleEquiv (ZMod 3) n) _ (fun t =>
    nu.prodMargA ((piTripleEquiv (ZMod 3) n).symm t) * G t.2.2) (fun x => by
    rw [(piTripleEquiv (ZMod 3) n).symm_apply_apply x]; rfl)]
  simp_rw [Fintype.sum_prod_type]
  have h2 : ∀ w : 𝔽₃ n,
      ∑ u : 𝔽₃ n, ∑ v : 𝔽₃ n, nu.prodMargA (fun i => (u i, v i, w i)) = ((1 : ℝ) / 3) ^ n := by
    intro w
    unfold Dist3.prodMargA
    calc ∑ u : 𝔽₃ n, ∑ v : 𝔽₃ n, ∏ i, nu.margA (u i, v i, w i)
        = ∑ u : 𝔽₃ n, ∏ i, ∑ a₂ : ZMod 3, nu.margA (u i, a₂, w i) := by
          refine Finset.sum_congr rfl fun u _ =>
            (Fintype.prod_sum (fun i a₂ => nu.margA (u i, a₂, w i))).symm
      _ = ∏ i : Fin n, ∑ a₁ : ZMod 3, ∑ a₂ : ZMod 3, nu.margA (a₁, a₂, w i) :=
          (Fintype.prod_sum (fun i a₁ => ∑ a₂ : ZMod 3, nu.margA (a₁, a₂, w i))).symm
      _ = ∏ _i : Fin n, ((1 : ℝ) / 3) := Finset.prod_congr rfl fun i _ => nu_margA3 (w i)
      _ = ((1 : ℝ) / 3) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ u : 𝔽₃ n, ∑ v : 𝔽₃ n, ∑ w : 𝔽₃ n,
        nu.prodMargA ((piTripleEquiv (ZMod 3) n).symm (u, v, w)) * G w
      = ∑ w : 𝔽₃ n, (∑ u : 𝔽₃ n, ∑ v : 𝔽₃ n, nu.prodMargA (fun i => (u i, v i, w i))) * G w := by
        calc ∑ u, ∑ v, ∑ w, _
            = ∑ u, ∑ w, ∑ v, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ w, ∑ u, ∑ v, _ := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun w _ => ?_
              simp_rw [← Finset.sum_mul]; rfl
    _ = ∑ w : 𝔽₃ n, ((1 : ℝ) / 3) ^ n * G w := by simp_rw [h2]
    _ = (∑ w : 𝔽₃ n, G w) / (3 : ℝ) ^ n := by
        rw [← Finset.mul_sum, one_div, inv_pow, div_eq_inv_mul]

/- ### Part 7: Swap-Averaging on `muMinus` and Final Assembly -/

lemma muMinus_sq_le_swap4 {n : ℕ} (J : Finset (Fin n))
    (f : 𝔽₃ n → ℝ) (g' : (Fin n → Y3) → ℝ) (h' : (Fin n → ZMod 3) → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg' : ∀ y, |g' y| ≤ 1) (hh' : ∀ z, |h' z| ≤ 1)
    (x' y' : Fin n → Y3) (z' : Fin n → ZMod 3) :
    (∑ x, ∑ y, ∑ z, muMinus.prodPmf x y z *
      (f (fun i => (splice J x x' i).1) *
       f (fun i => (splice J x x' i).2.1) *
       f (fun i => (splice J x x' i).2.2)) *
      g' (splice J y y') * h' (splice J z z')) ^ 2 ≤
    (swap4 (fun w => f (splice J w (fun i => (x' i).1)))
           (fun w => f (splice J w (fun i => (x' i).1))) +
     swap4 (fun w => f (splice J w (fun i => (x' i).2.2)))
           (fun w => f (splice J w (fun i => (x' i).2.2)))) / 2 := by
  let F₁ : 𝔽₃ n → ℝ := fun w => f (splice J w (fun i => (x' i).1))
  let F₃ : 𝔽₃ n → ℝ := fun w => f (splice J w (fun i => (x' i).2.2))
  let R : 𝔽₃ n → 𝔽₃ n → (Fin n → Bool) → ℝ := fun a b t =>
    f (splice J (fun i => if t i then a i else b i) (fun i => (x' i).2.1)) *
    g' (splice J (fun i => pushY (a i) (b i) (t i)) y') *
    h' (splice J (fun i => pushZ (a i) (b i) (t i)) z')
  have hR_le : ∀ a b t, |R a b t| ≤ 1 := by
    intro a b t
    dsimp only [R]
    rw [abs_mul, abs_mul]
    have h1 := hf (splice J (fun i => if t i then a i else b i) (fun i => (x' i).2.1))
    have h2 := hg' (splice J (fun i => pushY (a i) (b i) (t i)) y')
    have h3 := hh' (splice J (fun i => pushZ (a i) (b i) (t i)) z')
    have h12 : |f (splice J (fun i => if t i then a i else b i) (fun i => (x' i).2.1))| *
        |g' (splice J (fun i => pushY (a i) (b i) (t i)) y')| ≤ 1 := by
      nlinarith [abs_nonneg (f (splice J (fun i => if t i then a i else b i) (fun i => (x' i).2.1))),
        abs_nonneg (g' (splice J (fun i => pushY (a i) (b i) (t i)) y'))]
    nlinarith [abs_nonneg (f (splice J (fun i => if t i then a i else b i) (fun i => (x' i).2.1))),
      abs_nonneg (g' (splice J (fun i => pushY (a i) (b i) (t i)) y')),
      abs_nonneg (h' (splice J (fun i => pushZ (a i) (b i) (t i)) z'))]
  have heval :
      ∑ x, ∑ y, ∑ z, muMinus.prodPmf x y z *
        (f (fun i => (splice J x x' i).1) *
         f (fun i => (splice J x x' i).2.1) *
         f (fun i => (splice J x x' i).2.2)) *
        g' (splice J y y') * h' (splice J z z') =
      (∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool,
        F₁ a * F₃ b * R a b t) / (18 : ℝ) ^ n := by
    have h0 := muMinus_eval (fun x y z =>
      (f (fun i => (splice J x x' i).1) *
       f (fun i => (splice J x x' i).2.1) *
       f (fun i => (splice J x x' i).2.2)) *
      g' (splice J y y') * h' (splice J z z'))
    simp_rw [mul_assoc] at h0 ⊢
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun t _ => ?_
    have h1 : (fun i => (splice J (fun j => pushX (a j) (b j) (t j)) x' i).1) =
        splice J a (fun i => (x' i).1) := by
      ext i; by_cases hi : i ∈ J <;> simp [splice, pushX, hi]
    have h2 : (fun i => (splice J (fun j => pushX (a j) (b j) (t j)) x' i).2.1) =
        splice J (fun i => if t i then a i else b i) (fun i => (x' i).2.1) := by
      ext i; by_cases hi : i ∈ J <;> simp [splice, pushX, hi]
    have h3 : (fun i => (splice J (fun j => pushX (a j) (b j) (t j)) x' i).2.2) =
        splice J b (fun i => (x' i).2.2) := by
      ext i; by_cases hi : i ∈ J <;> simp [splice, pushX, hi]
    dsimp only [F₁, F₃, R]
    rw [h1, h2, h3]; ring
  -- Swap invariance for any s : Fin n → Bool
  have hswap_inv : ∀ s : Fin n → Bool,
      ∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool, F₁ a * F₃ b * R a b t =
      ∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool, F₁ (mix s b a) * F₃ (mix s a b) * R a b t := by
    intro s
    let eS : (𝔽₃ n × 𝔽₃ n × (Fin n → Bool)) ≃ (𝔽₃ n × 𝔽₃ n × (Fin n → Bool)) :=
      { toFun := fun p => (mix s p.2.1 p.1, mix s p.1 p.2.1, fun i => xor (s i) (p.2.2 i))
        invFun := fun p => (mix s p.2.1 p.1, mix s p.1 p.2.1, fun i => xor (s i) (p.2.2 i))
        left_inv := fun ⟨a, b, t⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · ext i; simp [mix]; cases s i <;> rfl
          · ext i; simp [mix]; cases s i <;> rfl
          · ext i; dsimp; cases s i <;> cases t i <;> rfl
        right_inv := fun ⟨a, b, t⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · ext i; simp [mix]; cases s i <;> rfl
          · ext i; simp [mix]; cases s i <;> rfl
          · ext i; dsimp; cases s i <;> cases t i <;> rfl }
    have hR_inv : ∀ a b t, R (mix s b a) (mix s a b) (fun i => xor (s i) (t i)) = R a b t := by
      intro a b t
      dsimp only [R]
      have hc : (fun i => if xor (s i) (t i) then mix s b a i else mix s a b i) =
          (fun i => if t i then a i else b i) := by
        ext i; dsimp only [mix]; cases s i <;> cases t i <;> rfl
      have hy : (fun i => pushY (mix s b a i) (mix s a b i) (xor (s i) (t i))) =
          (fun i => pushY (a i) (b i) (t i)) := by
        ext i <;> (dsimp only [pushY, mix]; cases s i <;> cases t i <;> rfl)
      have hz : (fun i => pushZ (mix s b a i) (mix s a b i) (xor (s i) (t i))) =
          (fun i => pushZ (a i) (b i) (t i)) := by
        ext i; dsimp only [pushZ, mix]; cases s i <;> cases t i <;> rfl
      rw [hc, hy, hz]
    symm
    calc ∑ a, ∑ b, ∑ t, F₁ (mix s b a) * F₃ (mix s a b) * R a b t
        = ∑ p : 𝔽₃ n × 𝔽₃ n × (Fin n → Bool),
            F₁ (eS p).1 * F₃ (eS p).2.1 * R (eS p).1 (eS p).2.1 (eS p).2.2 := by
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun t _ => by dsimp only [eS, Equiv.coe_fn_mk]; rw [hR_inv]
      _ = ∑ p : 𝔽₃ n × 𝔽₃ n × (Fin n → Bool), F₁ p.1 * F₃ p.2.1 * R p.1 p.2.1 p.2.2 :=
          Fintype.sum_equiv eS _ _ fun _ => rfl
      _ = ∑ a, ∑ b, ∑ t, F₁ a * F₃ b * R a b t := by simp_rw [Fintype.sum_prod_type]
  -- Average over s
  have havg :
      (∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool, F₁ a * F₃ b * R a b t) / (18 : ℝ) ^ n =
      (∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool,
        ((∑ s : Fin n → Bool, F₁ (mix s b a) * F₃ (mix s a b)) / (2 : ℝ) ^ n) * R a b t) /
        (18 : ℝ) ^ n := by
    congr 1
    have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hmul : (2 : ℝ) ^ n * (∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool, F₁ a * F₃ b * R a b t) =
        ∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool,
          (∑ s : Fin n → Bool, F₁ (mix s b a) * F₃ (mix s a b)) * R a b t := by
      calc (2 : ℝ) ^ n * (∑ a, ∑ b, ∑ t, F₁ a * F₃ b * R a b t)
          = ∑ _s : Fin n → Bool, ∑ a, ∑ b, ∑ t, F₁ a * F₃ b * R a b t := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = ∑ s : Fin n → Bool, ∑ a, ∑ b, ∑ t, F₁ (mix s b a) * F₃ (mix s a b) * R a b t :=
            Finset.sum_congr rfl fun s _ => hswap_inv s
        _ = ∑ a, ∑ b, ∑ t, ∑ s, F₁ (mix s b a) * F₃ (mix s a b) * R a b t := by
            calc ∑ s, ∑ a, ∑ b, ∑ t, _
                = ∑ a, ∑ s, ∑ b, ∑ t, _ := Finset.sum_comm
              _ = ∑ a, ∑ b, ∑ s, ∑ t, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a, ∑ b, ∑ t, ∑ s, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ t, (∑ s, F₁ (mix s b a) * F₃ (mix s a b)) * R a b t := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]
    calc ∑ a, ∑ b, ∑ t, F₁ a * F₃ b * R a b t
        = ((2 : ℝ) ^ n * (∑ a, ∑ b, ∑ t, F₁ a * F₃ b * R a b t)) / (2 : ℝ) ^ n := by
          field_simp [h2pos]
      _ = (∑ a, ∑ b, ∑ t, (∑ s, F₁ (mix s b a) * F₃ (mix s a b)) * R a b t) / (2 : ℝ) ^ n := by
          rw [hmul]
      _ = ∑ a, ∑ b, ∑ t, ((∑ s, F₁ (mix s b a) * F₃ (mix s a b)) / (2 : ℝ) ^ n) * R a b t := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun t _ => mul_div_right_comm _ _ _
  rw [heval, havg]
  have hcs :
      ((∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool,
        ((∑ s : Fin n → Bool, F₁ (mix s b a) * F₃ (mix s a b)) / (2 : ℝ) ^ n) * R a b t) /
        (18 : ℝ) ^ n) ^ 2 ≤ swap4 F₁ F₃ := by
    let w : (𝔽₃ n × 𝔽₃ n × (Fin n → Bool)) → ℝ := fun _ => 1 / (18 : ℝ) ^ n
    have hw : ∀ p, 0 ≤ w p := fun _ => by dsimp only [w]; positivity
    have hw1 : ∑ p : 𝔽₃ n × 𝔽₃ n × (Fin n → Bool), w p = 1 := by
      dsimp only [w]
      rw [Finset.sum_const, Finset.card_univ]
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h18 : (3 : ℝ) ^ n * ((3 : ℝ) ^ n * (2 : ℝ) ^ n) = (18 : ℝ) ^ n := by
        rw [← mul_pow, ← mul_pow]; norm_num
      rw [h18]; field_simp
    have hcs0 := weighted_cs w hw hw1
      (fun p => (∑ s : Fin n → Bool, F₁ (mix s p.2.1 p.1) * F₃ (mix s p.1 p.2.1)) / (2 : ℝ) ^ n)
      (fun p => R p.1 p.2.1 p.2.2) (fun p => hR_le p.1 p.2.1 p.2.2)
    have hlhs :
        (∑ p : 𝔽₃ n × 𝔽₃ n × (Fin n → Bool),
          w p * ((∑ s : Fin n → Bool, F₁ (mix s p.2.1 p.1) * F₃ (mix s p.1 p.2.1)) / (2 : ℝ) ^ n) *
          R p.1 p.2.1 p.2.2) =
        (∑ a : 𝔽₃ n, ∑ b : 𝔽₃ n, ∑ t : Fin n → Bool,
          ((∑ s : Fin n → Bool, F₁ (mix s b a) * F₃ (mix s a b)) / (2 : ℝ) ^ n) * R a b t) /
          (18 : ℝ) ^ n := by
      simp_rw [Fintype.sum_prod_type, w, one_div, mul_assoc, ← Finset.mul_sum, div_eq_inv_mul]
    have hrhs :
        (∑ p : 𝔽₃ n × 𝔽₃ n × (Fin n → Bool),
          w p * (((∑ s : Fin n → Bool, F₁ (mix s p.2.1 p.1) * F₃ (mix s p.1 p.2.1)) / (2 : ℝ) ^ n) ^ 2)) =
        swap4 F₁ F₃ := by
      rw [swap4_eq_sq_avg]
      simp_rw [Fintype.sum_prod_type, w]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h18 : (18 : ℝ) ^ n = (2 : ℝ) ^ n * (9 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h9pos : (9 : ℝ) ^ n ≠ 0 := by positivity
      simp_rw [← Finset.mul_sum, div_eq_mul_inv]
      rw [h18]; field_simp [h2pos, h9pos]
    rw [hlhs, hrhs] at hcs0
    exact hcs0
  exact hcs.trans (swap4_le_avg F₁ F₃)

theorem bklm_r2_h1 :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, 0 < D ∧
      ∀ (n : ℕ) (f g h : 𝔽₃ n → ℝ),
        (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) → (∀ x, |h x| ≤ 1) →
        c * |((∑ x : 𝔽₃ n, ∑ b : Fin n → Bool,
            f x * g (x + fun i => if b i then 1 else 0) *
              h (x + 2 • fun i => if b i then 1 else 0)) / (6 : ℝ) ^ n)| ^ D ≤
          ∑ J : Finset (Fin n), α ^ J.card * (1 - α) ^ (n - J.card) *
            ((∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
              f (fun i => if i ∈ J then x i else z i) *
              f (fun i => if i ∈ J then y i else z i) *
              f (fun i => if i ∈ J then (if s i then y i else x i) else z i) *
              f (fun i => if i ∈ J then (if s i then x i else y i) else z i)) / (54 : ℝ) ^ n) := by
  refine ⟨alpha0, by unfold alpha0; norm_num, by unfold alpha0; norm_num, 1, by norm_num, 32, by norm_num, ?_⟩
  intro n f g h hf hg hh
  rw [one_mul, ← mu3AP_corr3]
  have habs32 : |mu3AP.corr3 f g h| ^ 32 = (mu3AP.corr3 f g h) ^ 32 := by
    have h2 : |mu3AP.corr3 f g h| ^ 2 = (mu3AP.corr3 f g h) ^ 2 := sq_abs _
    calc |mu3AP.corr3 f g h| ^ 32 = (|mu3AP.corr3 f g h| ^ 2) ^ 16 := by ring
      _ = ((mu3AP.corr3 f g h) ^ 2) ^ 16 := by rw [h2]
      _ = (mu3AP.corr3 f g h) ^ 32 := by ring
  rw [habs32]
  obtain ⟨g₁, h₁, hg₁, hh₁, hstep1⟩ := pathY2_corr mu3AP f g h hf hg hh
  obtain ⟨h₂, hh₂, hstep2⟩ := pathX2_corr mu1 f g₁ h₁ hf hg₁ hh₁
  have h16 : (mu3AP.corr3 f g h) ^ 16 ≤
      mu2.corr3 (fun x => f (fun i => (x i).1) * f (fun i => (x i).2.1) * f (fun i => (x i).2.2)) g₁ h₂ := by
    have h4nn : 0 ≤ (mu3AP.corr3 f g h) ^ 4 := by
      have : (mu3AP.corr3 f g h) ^ 4 = ((mu3AP.corr3 f g h) ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    calc (mu3AP.corr3 f g h) ^ 16 = ((mu3AP.corr3 f g h) ^ 4) ^ 4 := by ring
      _ ≤ (mu1.corr3 f g₁ h₁) ^ 4 := pow_le_pow_left₀ h4nn hstep1 4
      _ ≤ _ := hstep2
  have hmix_eq := mixture_corr3 mu2 muMinus nu alpha0 mu2_eq_mix (n := n)
    (fun x y z => (f (fun i => (x i).1) * f (fun i => (x i).2.1) * f (fun i => (x i).2.2)) * g₁ y * h₂ z)
  have hcorr2_eq :
      mu2.corr3 (fun x => f (fun i => (x i).1) * f (fun i => (x i).2.1) * f (fun i => (x i).2.2)) g₁ h₂ =
      ∑ J : Finset (Fin n), alpha0 ^ J.card * (1 - alpha0) ^ (n - J.card) *
        ∑ x', ∑ y', ∑ z', nu.prodPmf x' y' z' *
          ∑ x, ∑ y, ∑ z, muMinus.prodPmf x y z *
            (f (fun i => (splice J x x' i).1) *
             f (fun i => (splice J x x' i).2.1) *
             f (fun i => (splice J x x' i).2.2)) *
            g₁ (splice J y y') * h₂ (splice J z z') := by
    unfold Dist3.corr3
    simp_rw [mul_assoc] at hmix_eq ⊢
    exact hmix_eq
  -- Outer Cauchy–Schwarz over (J, x', y', z')
  let w : (Finset (Fin n) × (Fin n → Y3) × (Fin n → Y3) × (Fin n → ZMod 3)) → ℝ :=
    fun p => alpha0 ^ p.1.card * (1 - alpha0) ^ (n - p.1.card) * nu.prodPmf p.2.1 p.2.2.1 p.2.2.2
  have hw : ∀ p, 0 ≤ w p := by
    intro p; dsimp only [w]
    have ha0 : 0 ≤ alpha0 := by unfold alpha0; norm_num
    have ha1 : 0 ≤ 1 - alpha0 := by unfold alpha0; norm_num
    exact mul_nonneg (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg ha1 _)) (nu.prodPmf_nonneg _ _ _)
  have hw1 : ∑ p : Finset (Fin n) × (Fin n → Y3) × (Fin n → Y3) × (Fin n → ZMod 3), w p = 1 := by
    simp_rw [Fintype.sum_prod_type, w, ← Finset.mul_sum, nu.sum_prodPmf, mul_one]
    have hbin : ∑ J : Finset (Fin n), alpha0 ^ J.card * (1 - alpha0) ^ (n - J.card) =
        ∏ _i : Fin n, (alpha0 + (1 - alpha0)) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.prod_const, Finset.prod_const]
      have hc : (Finset.univ \ J).card = n - J.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, Fintype.card_fin]
      rw [hc]
    rw [hbin]
    simp
  let A : (Finset (Fin n) × (Fin n → Y3) × (Fin n → Y3) × (Fin n → ZMod 3)) → ℝ := fun p =>
    ∑ x, ∑ y, ∑ z, muMinus.prodPmf x y z *
      (f (fun i => (splice p.1 x p.2.1 i).1) *
       f (fun i => (splice p.1 x p.2.1 i).2.1) *
       f (fun i => (splice p.1 x p.2.1 i).2.2)) *
      g₁ (splice p.1 y p.2.2.1) * h₂ (splice p.1 z p.2.2.2)
  have hsumA : ∑ p, w p * A p =
      mu2.corr3 (fun x => f (fun i => (x i).1) * f (fun i => (x i).2.1) * f (fun i => (x i).2.2)) g₁ h₂ := by
    rw [hcorr2_eq]
    simp_rw [Fintype.sum_prod_type, w, A]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z' _ => by ring
  have h16nn : 0 ≤ (mu3AP.corr3 f g h) ^ 16 := by
    have : (mu3AP.corr3 f g h) ^ 16 = ((mu3AP.corr3 f g h) ^ 8) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have h32 : (mu3AP.corr3 f g h) ^ 32 ≤ ∑ p, w p * (A p) ^ 2 := by
    calc (mu3AP.corr3 f g h) ^ 32 = ((mu3AP.corr3 f g h) ^ 16) ^ 2 := by ring
      _ ≤ (∑ p, w p * A p) ^ 2 := pow_le_pow_left₀ h16nn (hsumA.symm ▸ h16) 2
      _ ≤ ∑ p, w p * (A p) ^ 2 := weighted_sq_le w hw hw1 A
  refine h32.trans ?_
  calc ∑ p, w p * (A p) ^ 2
      ≤ ∑ p, w p *
          ((swap4 (fun w' => f (splice p.1 w' (fun i => (p.2.1 i).1)))
                  (fun w' => f (splice p.1 w' (fun i => (p.2.1 i).1))) +
            swap4 (fun w' => f (splice p.1 w' (fun i => (p.2.1 i).2.2)))
                  (fun w' => f (splice p.1 w' (fun i => (p.2.1 i).2.2)))) / 2) := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
          (muMinus_sq_le_swap4 p.1 f g₁ h₂ hf hg₁ hh₂ p.2.1 p.2.2.1 p.2.2.2) (hw p)
    _ = ∑ J : Finset (Fin n), alpha0 ^ J.card * (1 - alpha0) ^ (n - J.card) *
          ((∑ z : 𝔽₃ n, ∑ x : 𝔽₃ n, ∑ y : 𝔽₃ n, ∑ s : Fin n → Bool,
            f (fun i => if i ∈ J then x i else z i) *
            f (fun i => if i ∈ J then y i else z i) *
            f (fun i => if i ∈ J then (if s i then y i else x i) else z i) *
            f (fun i => if i ∈ J then (if s i then x i else y i) else z i)) / (54 : ℝ) ^ n) := by
        simp_rw [Fintype.sum_prod_type, w]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hinner :
            ∑ x', ∑ y', ∑ z',
              alpha0 ^ J.card * (1 - alpha0) ^ (n - J.card) * nu.prodPmf x' y' z' *
                ((swap4 (fun w' => f (splice J w' (fun i => (x' i).1)))
                        (fun w' => f (splice J w' (fun i => (x' i).1))) +
                  swap4 (fun w' => f (splice J w' (fun i => (x' i).2.2)))
                        (fun w' => f (splice J w' (fun i => (x' i).2.2)))) / 2) =
            alpha0 ^ J.card * (1 - alpha0) ^ (n - J.card) *
              ((∑ z : 𝔽₃ n, swap4 (fun w' => f (splice J w' z)) (fun w' => f (splice J w' z))) /
                (3 : ℝ) ^ n) := by
          let G : 𝔽₃ n → ℝ := fun z => swap4 (fun w' => f (splice J w' z)) (fun w' => f (splice J w' z))
          have hsplit :
              ∑ x', ∑ y', ∑ z',
                alpha0 ^ J.card * (1 - alpha0) ^ (n - J.card) * nu.prodPmf x' y' z' *
                  ((G (fun i => (x' i).1) + G (fun i => (x' i).2.2)) / 2) =
              alpha0 ^ J.card * (1 - alpha0) ^ (n - J.card) *
                (((∑ x', ∑ y', ∑ z', nu.prodPmf x' y' z' * G (fun i => (x' i).1)) +
                  (∑ x', ∑ y', ∑ z', nu.prodPmf x' y' z' * G (fun i => (x' i).2.2))) / 2) := by
            simp_rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ =>
              Finset.sum_congr rfl fun z' _ => by ring
          rw [hsplit, nu_expect_first G, nu_expect_third G]
          ring
        rw [hinner]
        congr 1
        unfold swap4
        simp_rw [← Finset.sum_div, div_div]
        have h54 : (18 : ℝ) ^ n * (3 : ℝ) ^ n = (54 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        rw [h54]; rfl

end Green17BklmR2H1

theorem OMA.solution : OMA.R_Green17_green_17_variants_bklm_R2.H1 := Green17BklmR2H1.bklm_r2_h1
