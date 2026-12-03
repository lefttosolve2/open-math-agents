import Mathlib

/-!
# Certified sparse evaluation of a repeated numerical integral

Source: https://mathoverflow.net/questions/445297 by 0xbadf00d (CC BY-SA).
Credit: @thomasharvey94.

The question asks for an algorithm for its given, equal-weight quadrature sum.
No accuracy for the quadrature rule itself is prescribed. Give its error as a
separate input q. At a fixed query x, g i and f i are the sampled values on
the user's grid in any dimension. The spatial index supplies the evaluated
indices s and a certified upper bound e i on each omitted value. This covers
the decreasing Gaussian example regardless of the direction of an inequality
in the first description of its support. Endpoints are sharp for the interval
information model (independently variable sample values). An upper bound of
one allows closed-interval data, with suprema when the source excludes one.
-/

noncomputable section
namespace OMA.S_mo_445297

noncomputable def loss {k : ℕ} (p : ℝ) (g f : Fin k → ℝ) : ℝ :=
  (∑ i, |f i - g i| ^ p) / k

def admissible {k : ℕ} (s : Finset (Fin k)) (v e f : Fin k → ℝ) : Prop :=
  ∀ i, if i ∈ s then f i = v i else 0 ≤ f i ∧ f i ≤ e i

noncomputable def lowerChoice {k : ℕ} (s : Finset (Fin k)) (v e g : Fin k → ℝ)
    (i : Fin k) : ℝ := if i ∈ s then v i else min (g i) (e i)

noncomputable def upperChoice {k : ℕ} (s : Finset (Fin k)) (v e g : Fin k → ℝ)
    (i : Fin k) : ℝ := if i ∈ s then v i else if e i ≤ 2 * g i then 0 else e i

def sharpInterval : Prop :=
    ∀ (k : ℕ), 0 < k → ∀ p : ℝ, 1 ≤ p → ∀ (s : Finset (Fin k)) (v e g : Fin k → ℝ),
    (∀ i, 0 ≤ g i ∧ g i ≤ 1) → (∀ i, 0 ≤ e i ∧ e i ≤ 1) →
    (∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1) →
    let a := lowerChoice s v e g
    let b := upperChoice s v e g
    admissible s v e a ∧ admissible s v e b ∧
      ∀ f, admissible s v e f → loss p g a ≤ loss p g f ∧ loss p g f ≤ loss p g b ∧
        ∀ I q : ℝ, |I - loss p g f| ≤ q →
          loss p g a - q ≤ I ∧ I ≤ loss p g b + q

def below {k : ℕ} (g : Fin k → ℝ) (threshold : ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun i => g i < threshold

/-- Three cached moments of a sorted prefix (or the entire reference). -/
def shifted {k : ℕ} (I : Finset (Fin k)) (g : Fin k → ℝ) (e : ℝ) : ℝ :=
  (∑ i ∈ I, (g i)^2) - 2*e*(∑ i ∈ I, g i) + I.card*e^2

def lowerWeight (g e : ℝ) : ℝ := if g < e then 0 else (g-e)^2

def upperWeight (g e : ℝ) : ℝ := if g < e/2 then (g-e)^2 else g^2

def lowerCached {k : ℕ} (s : Finset (Fin k)) (v g : Fin k → ℝ) (e : ℝ) : ℝ :=
  (shifted Finset.univ g e - shifted (below g e) g e +
   ∑ i ∈ s, ((v i-g i)^2 - lowerWeight (g i) e)) / k

def upperCached {k : ℕ} (s : Finset (Fin k)) (v g : Fin k → ℝ) (e : ℝ) : ℝ :=
  ((∑ i, (g i)^2) + shifted (below g (e/2)) g e -
    (∑ i ∈ below g (e/2), (g i)^2) +
    ∑ i ∈ s, ((v i-g i)^2 - upperWeight (g i) e)) / k


/-- At squared loss, only three sorted-prefix summaries and the evaluated hits
are required at query time. The same stored prefixes serve every center. -/
theorem main : sharpInterval ∧
    ∀ (k : ℕ) (s : Finset (Fin k)) (v g : Fin k → ℝ) (e : ℝ),
      loss 2 g (lowerChoice s v (fun _ => e) g) = lowerCached s v g e ∧
      loss 2 g (upperChoice s v (fun _ => e) g) = upperCached s v g e := by
  sorry

end OMA.S_mo_445297
