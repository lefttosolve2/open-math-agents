import OMAStatements.S_oeis_a399309
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A399309
-- The arbitrary-sign coordinate estimate is from our earlier
-- https://github.com/lefttosolve2/open-math-agents/pull/266529
-- for A399952. Here we only require samples after a complete prime.
namespace OMA.R_oeis_a399309_R1
open OMA.S_oeis_a399309 Filter Topology

/-- Prime word boundaries are strictly increasing, with relative
    spacing tending to zero. -/
def H1 : Prop :=
  let m (k : ℕ) := ((List.range k).flatMap fun i =>
    (Nat.digits 2 (Nat.nth Nat.Prime i)).reverse).length
  StrictMono m ∧ Tendsto (fun k : ℕ => (m (k+1):ℝ) / m k) atTop (𝓝 1)

/-- Sublinear sampling gaps suffice for any sign word. We recover
    the coordinate at every digit from log norms at the samples. -/
def H2 : Prop :=
  ∀ (m : ℕ → ℕ), StrictMono m →
    Tendsto (fun k : ℕ => (m (k+1):ℝ) / m k) atTop (𝓝 1) →
    ∀ (f g s : ℕ → ℤ), f 0 = 1 → f 1 = 0 → g 0 = 0 → g 1 = 1 →
    (∀ i, s i = 1 ∨ s i = -1) →
    (∀ i, f (i+2) = f (i+1) + s i * f i) →
    (∀ i, g (i+2) = g (i+1) + s i * g i) →
    ∀ c : ℝ, 1 < c →
    Tendsto (fun k : ℕ =>
      Real.log (1 + |(f (m k) : ℝ)| + |(f (m k+1) : ℝ)| +
        |(g (m k) : ℝ)| + |(g (m k+1) : ℝ)|) / m k) atTop (𝓝 (Real.log c)) →
    Tendsto (fun n : ℕ => |(g n:ℝ)| ^ ((1:ℝ)/n)) atTop (𝓝 c)

/-- Remaining growth question for whole prime words. The four entries
    come from the two basis seeds. Adding one keeps the logarithm positive. -/
def H3 : Prop :=
  let m (k : ℕ) := ((List.range k).flatMap fun i =>
    (Nat.digits 2 (Nat.nth Nat.Prime i)).reverse).length
  ∃ (c : ℝ) (f : ℕ → ℤ), 1.1319882487943 ≤ c ∧ c < 1.1319882487944 ∧
    f 0 = 1 ∧ f 1 = 0 ∧
    (∀ i, f (i+2) = if A191232 (i+1) = 1 then f (i+1) + f i else f (i+1) - f i) ∧
    Tendsto (fun k : ℕ =>
      Real.log (1 + |(f (m k) : ℝ)| + |(f (m k+1) : ℝ)| +
        |(a (m k) : ℝ)| + |(a (m k+1) : ℝ)|) / m k) atTop (𝓝 (Real.log c))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a399309.main := by
  rintro ⟨inc,mesh⟩ transfer ⟨c, f,lo,hi,f0,f1,hf,growth⟩
  let s (i : ℕ) : ℤ := if A191232 (i+1) = 1 then 1 else -1
  have hs (i) : s i = 1 ∨ s i = -1 := by unfold s; split <;> simp
  have hf' (i) : f (i+2) = f (i+1) + s i * f i := by
    rw [hf]; unfold s; split <;> simp [sub_eq_add_neg]
  have ha (i) : a (i+2) = a (i+1) + s i * a i := by
    rw [a]; unfold s; split <;> simp [sub_eq_add_neg]
  exact ⟨c, transfer _ inc mesh f a s f0 f1 rfl rfl hs hf' ha c (by linarith) growth,lo,hi⟩

end OMA.R_oeis_a399309_R1
