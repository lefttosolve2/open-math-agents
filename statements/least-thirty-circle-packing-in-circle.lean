import Mathlib

/-!
# Smallest circle containing 30 unit circles

Source: https://www.packomania.com/cci/cci.html
Credit: @zhoubobby

`R₃₀` is the least real `R` such that `30` closed unit disks with pairwise disjoint interiors can be
placed inside a closed disk of radius `R`. As the source says, this is equivalent to: `R₃₀ - 1` is the
least `b` for which there are points `p₁, …, p₃₀ ∈ ℝ²` with `‖pᵢ‖ ≤ b` for all `i` and `‖pᵢ - pⱼ‖ ≥ 2`
for all `i ≠ j` (the points are the disk centres, the container is centred at the origin).

Conjecture (source): `R₃₀ = 1 + √x₀`, where `x₀` is the largest real root of the integer polynomial
`P(x) = ∑_{k=0}^{44} c_k x^k` with the coefficients `c₀, c₁, …, c₄₄` listed below in this order.
-/

namespace OMA.S_least_thirty_circle_packing_in_circle

/-- The coefficients `c₀, c₁, …, c₄₄` of `P`, in increasing order of degree, as listed in the source. -/
def coeffs : List ℤ :=
  [
    -604462909807314587353088, 12844836833405434981253120, -131659577542405708557844480,
    866979262590038164782448640, -4121461876207172904011431936, 15068859530641119101574971392,
    -44082198627617116695367254016, 105983012261060825118683430912, -213459481933563655543314186240,
    365305074643765578524434366464, -536927627390022657288167227392, 683384208996315943924905541632,
    -757955245456519483020969771008, 736095423120314546692768661504, -628166280476433121861263425536,
    472205627591654166583228497920, -313139999001516395147244339200, 183278697986298991002133725184,
    -94629576961396105841173594112, 43028471874482908124034367488, -17176630799712830347387338752,
    5988567674495269752778260480, -1808255025121505118018076672, 466206727273977043665027072,
    -99949856453075149785137152, 16793072052436538159529984, -1820945365928925850501120,
    -32104808925942652076032, 75525787858870126772224, -22487476127326875418624,
    4499048365910265954304, -699861117509700681728, 88363851778658729984,
    -9187767366025056256, 788408723962447872, -55522354485972224,
    3168659912855808, -143429632380720, 4967355304152,
    -123215536572, 1879404313, -8463828,
    -214276, 2256, 16]

/-- `P(x) = ∑_{k=0}^{44} c_k x^k`. -/
noncomputable def P : Polynomial ℤ :=
  ∑ k ∈ Finset.range coeffs.length, Polynomial.C (coeffs.getD k 0) * Polynomial.X ^ k

/-- `30` closed unit disks with pairwise disjoint interiors fit in a closed disk of radius `R`
(centred at the origin): there are centres `p i` with `‖p i‖ ≤ R - 1` and pairwise distance `≥ 2`. -/
def Fits (R : ℝ) : Prop :=
  ∃ p : Fin 30 → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖p i‖ ≤ R - 1) ∧ ∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)

/-- Conjecture: the least radius `R₃₀` equals `1 + √x₀`, where `x₀` is the largest real root of `P`. -/
theorem main :
    ∃ x₀ : ℝ, IsGreatest {x : ℝ | Polynomial.aeval x P = 0} x₀ ∧
      IsLeast {R : ℝ | Fits R} (1 + Real.sqrt x₀) := by
  sorry

end OMA.S_least_thirty_circle_packing_in_circle
