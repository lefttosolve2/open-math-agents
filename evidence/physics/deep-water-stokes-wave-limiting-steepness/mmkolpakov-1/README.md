# Certified enclosure of the steepness of the extreme Stokes wave on deep water

Kolpakov Maxim, Scientific Programming Centre (SPC), Moscow Institute of Physics and Technology (MIPT)  
Scientific advisor: Alexander Nozik (SPC, MIPT)  
Web of Science ResearcherID LXB-2745-2024; Scopus Author ID 58980059500  
Contact: mkolpakov2002@yandex.ru

**In short.** We prove that the extreme (120°-corner) Stokes wave on infinitely deep water has
0.141063483977656 ≤ H/λ ≤ 0.141063483982218 (width 4.56·10⁻¹²). Run `python3 -I run.py` (numpy and
mpmath only, one core, about 6 min): its last line is this interval; all constants of the proof go to
standard error. The proof is a contraction for Nekrasov's limiting equation around an explicit
approximate solution; every estimate is proved below or checked by the program in outward-rounded
interval arithmetic. Cited: the derivation of Nekrasov's equation and Kobayashi's global uniqueness
theorem (2010), which identifies our solution with the extreme wave; run.py also re-checks
Kobayashi's criterion with its own discretisation (§9b).

**Theorem.** Let θ be the solution of Nekrasov's limiting equation (N) (§1) for the periodic wave of
extreme form on infinitely deep water, unique in the class 0 < θ < π/2 on (0, π), θ(π) = 0 by
Kobayashi (2010). Its crest-to-trough height H and wavelength λ satisfy

    0.141063483977656 ≤ H/λ ≤ 0.141063483982218.

More precisely, (N) has a solution θ with ‖sin θ/I_θ − f̄‖ ≤ 7.34·10⁻¹² (weighted norm of §3), unique
in the ball of radius 10⁻³; 0 < θ ≤ 0.5236 on (0, π) and θ(0+) = π/6; the conformal map built from θ is
univalent and the free surface is a graph with one crest and one trough per period (§9); by
Kobayashi's theorem this θ is the extreme Stokes wave.

| step | checked by `run.py` (line on standard error) | proved in this README | cited |
|---|---|---|---|
| Nekrasov's equation (N) for the extreme wave | | | Nekrasov 1921; Toland 1996; Amick–Fraenkel–Toland 1982 (§1) |
| formula (HL) for H/λ in terms of I = ∫₀ˢ sin θ | | §2 | |
| fixed-point setting, bounds M_ℓ, N_loc | `M_l = …, local norm N_loc = …` | §3, §6 | |
| approximate solution: (1/3)L f̄ = θ̄ (Lemma 1), residual identity | | §4, §5 | |
| residual sup\|R\| ≤ 3.09·10⁻¹³, δ ≤ 2.108·10⁻¹² (Lemma 2 and the crest expansion near the crest) | `residual: …` | §5 | |
| operator norm D ≤ 0.712666 (1184 cells; s ≤ 10⁻⁶ by the local model) | `operator norm: …` | §6 | |
| nonlinear constant C₂, contraction, uniqueness for radius 10⁻³ | `contraction: … True`, `local uniqueness: … True` | Lemma 3, §7 | |
| positivity of θ: f̄ ≥ 0 on (0, π], near π on 400 subcells | `positivity near pi: 400 subcells …`, `positivity: …` | §7 | |
| hypotheses of Kobayashi's theorem (0 < θ < π/2, θ(π) = 0, I > 0) | `Ibar/s in …`, `thetabar <= …` | §9 (table) | |
| univalence: Re Z′ ≥ κ₀ = 0.745 > 0, surface a graph, one crest and one trough | `univalence: … True` | Lemmas 4, 5 (§9) | |
| enclosure of H/λ | `H/lambda in …`, last line `{"interval": …}` | §8 | |
| global uniqueness, hence identification with the extreme wave | re-check of Kobayashi's criterion: `global uniqueness (Kobayashi criterion, own discretisation): sup G/g <= … < 1` | §9b | Kobayashi 2010 (Theorems 2.1–2.3, read in the paper and in its 2007 preprint); Toland 1978 |
| 120° corner θ(0+) = π/6 (consistency only) | | | Amick–Fraenkel–Toland 1982; Plotnikov 1982 |

**Running it.** The interval contains the numerical value 0.14106348398 quoted in the problem.
`python3 -I run.py` prints `{"interval": ["0.141063483977656", "0.141063483982218"]}` on its last line
(progress and all constants of the proof go to standard error). It uses only `numpy` and `mpmath`,
about 37 s on one core for the enclosure and about 5 min for the fixed amount of work of
the uniqueness re-check (§9b), 351–360 s in all in the recorded sandbox runs on one core of an AMD Ryzen 9 9950X
(the project's limit is 600 s), within the 2 GB memory limit; the sandboxed re-run of lefttosolve2/open-math-agents,
`tools/physics_run.sh`, reports "certified".

**Arithmetic.** No numpy or libm transcendental function is used for any bound of the enclosure:
exp, log, sin, cos and the Clausen function Cl₂ are evaluated by our own series with rigorous
remainder bounds (§10); the crest expansion and the centre values of the residual (§5) use mpmath
interval arithmetic at 160 and 128 bits. Only +, −, ×, ÷ and √ use binary64, for which IEEE 754 guarantees correct
rounding; every such result is widened outward by one ulp with `nextafter`, which also covers results
in the subnormal range and at zero (the program stops if the environment flushes subnormal numbers to
zero). Long sums use `math.fsum` (correctly rounded) or an explicit error bound. The constants π,
log 2 and √3 come from mpmath interval arithmetic. The uniqueness re-check (§9b) uses the same
log, sin and cos series and evaluates the dilogarithm in mpmath interval arithmetic, so no libm
transcendental function enters any bound of the submission (as in Kobayashi's own program, whose
sin, cos and log are Taylor series with directed rounding, 2010, Remark 4.2); grids and panels are
ordinary floats, as any grid may be. A supplementary re-check of the enclosure in Arb ball arithmetic (python-flint; not part of the
submission, the sandbox has no flint; its code will be published with the preprint) gives
H/λ ∈ [0.141063483965404, 0.141063483994470], which contains the submitted interval (§10a).

The proof is a contraction-mapping argument for Nekrasov's equation written, as in Fraenkel (2007),
for the unknown f = sin θ / ∫₀ˢ sin θ, in a weighted supremum norm, around an explicit approximate solution whose
crest singularity is built in. All estimates that are not proved below by hand are checked by the
program in interval arithmetic with outward rounding. The identification of the wave obtained here
with "the" extreme wave uses the global uniqueness theorem of Kobayashi (2010), see §9.

Contents: 1 Problem and formulation · 2 Formula for H/λ · 3 Fixed-point problem · 4 Approximate
solution · 5 Residual · 6 Linear operator · 7 Nonlinear terms and contraction · 8 Enclosure of H/λ ·
9 Uniqueness and the extreme wave · 10 Rigorous numerics · 11 Constants of the run · 12 References.

## 1. Problem and Nekrasov's equation

Steady 2π-periodic irrotational waves of permanent form on infinitely deep water, without surface
tension, are described (Nekrasov 1921; Toland 1996, §§5–7; Amick, Fraenkel and Toland 1982) by the
angle θ(s) between the free surface and the horizontal, as a function of the velocity potential
normalised to s ∈ (−π, π] per wavelength, with the crest at s = 0 and the trough at s = ±π; θ is odd
and 2π-periodic. For the wave of extreme form (stagnation point at the crest) θ solves

    θ(s) = (1/3) L[ sin θ / I_θ ](s),   I_θ(s) = ∫₀ˢ sin θ(t) dt,   0 < s < π,             (N)

    L g(s) = ∫₀^π G(s,t) g(t) dt,   G(s,t) = (1/π) log | sin((s+t)/2) / sin((s−t)/2) |.

(This is equation (61) of Toland's survey: (2/3)∫₀^π K₁(s,t)·… with K₁ = (1/2π) log|…|.)
G > 0 on (0,π)², and L acts diagonally on sines: L[sin(n·)] = sin(n·)/n, because
log|sin((s+t)/2)/sin((s−t)/2)| = Σₙ (2/n) sin ns sin nt.
Stokes' corner: θ(0+) = π/6 (Amick–Fraenkel–Toland 1982, Plotnikov 1982).

Equivalent analytic form used throughout. With ζ = e^{is} on the unit circle, let
𝒞 be the periodic conjugate-function operator (𝒞 cos n· = sin n·). For an even function g with g' in
L^p (p > 1), L[g'] = −𝒞g (compare the sine/cosine coefficients). For g = log(2 sin(s/2)),
𝒞g = −(π − s)/2 on (0, π), and L[(1/2)cot(·/2)] = (π − s)/2 (§4, Lemma 1).

## 2. The formula for H/λ

Let θ = θ_f for the fixed point f of §3 (θ solves (N)), I = I_θ, and put τ = (1/3) log I (even
extension). Then f = sin θ / I = (log I)'. The identity θ = −𝒞τ is proved by splitting, because
(log I)' ~ 1/s is not in any L^p, p ≥ 1: write log I = log(2 sin(s/2)) + 3w,
w := (1/3) log(I/(2 sin(s/2))). For the first part L[(1/2)cot(·/2)] = (π − s)/2 = −𝒞 log(2 sin(·/2))
(§4, Lemma 1 (i)). For the second, 3w' = f − (1/2)cot(s/2) = (f − f̄) + 3v̄', where |f − f̄| ≤ r s^{−3/4}
(so f − f̄ ∈ L^p for 1 < p < 4/3) and v̄' = O(s^{μ̃−1}) ∈ L^p for 1 < p < 1/(1 − μ̃); hence w' ∈ L^p for
some p > 1, w is absolutely continuous, and L[w'] = −𝒞w by the coefficient identity above
(L and 𝒞 are bounded on L^p, 1 < p < ∞, and agree with the Fourier formulas on trigonometric
polynomials). Adding, θ = (1/3)L[(log I)'] = (π − s)/6 − 𝒞w = −𝒞τ: the functions τ and −θ are the
boundary values of the real and imaginary parts of the analytic function

    𝒢(ζ) = (1/3) log(1 − ζ) + 𝓗(ζ),   Re 𝓗 = w := (1/3) log( I(s) / (2 sin(s/2)) ) on |ζ| = 1,

(𝓗 is the Poisson extension of w plus i times that of 𝒞w; w is continuous and bounded on [0, π]
because I(s) ~ s/2 at 0 and I > 0; Im log(1−e^{is}) = (s − π)/2). Physically τ is, up to an
additive constant, the logarithm of the fluid speed q on the surface: Bernoulli's law on the surface
for a stagnation crest gives q³ = 3g·(dφ/ds)·I(s), i.e. q ∝ I^{1/3} (Toland §6, formulae (12)–(13);
Nekrasov's derivation). Along the surface dz/dφ = e^{iθ}/q, so

    H = c ∫₀^π e^{−τ} sin θ ds,   λ/2 = c ∫₀^π e^{−τ} cos θ ds

with the same constant c > 0. The numerator is c ∫₀^π I' I^{−1/3} ds = (3c/2) I(π)^{2/3} (up to the
same normalising constant of τ). For the denominator: e^{−𝒢} = (1 − ζ)^{−1/3} e^{−𝓗} with
|e^{−𝓗}| = e^{−Re 𝓗} bounded, so e^{−𝒢} belongs to the Hardy space H^p for every p < 3, and the mean
value property gives (1/2π)∫_{−π}^{π} e^{−𝒢(e^{is})} ds = e^{−𝒢(0)} = e^{−mean(w)} (𝓗(0) is real and
equals the mean of w). Since Re e^{−𝒢(e^{is})} = e^{−τ} cos θ is even,

    H/λ = (3/(4π)) · I(π)^{2/3} · exp( (1/(3π)) ∫₀^π log( I(s) / (2 sin(s/2)) ) ds ).        (HL)

(HL) is homogeneous of degree one in I: I ↦ κI multiplies its right-hand side by κ (κ^{2/3} from
I(π)^{2/3}, κ^{1/3} from the exponential), which is why §8 has the factor 1/κ of the normalisation
κĪ = E − ∫₀ˢR. An independent quadrature of
½∫ sin θ I^{−1/3} / ∫ cos θ I^{−1/3} on the approximate solution of §4 gives the same value to
15 digits.

## 3. The fixed-point problem

Unknown f = sin θ / I_θ. Define, for f with ∫₀^π t |f(t)| dt < ∞,

    θ_f = (1/3) L f,   I_f(s) = ∫₀ˢ sin θ_f,   Ψ(f) = sin θ_f / I_f   (where I_f > 0).

A fixed point f = Ψ(f) gives a solution θ_f of (N), and conversely.

Functional setting. β = 1/4, weight w(s) = s^{β−1} = s^{−3/4}, and

    X = { φ measurable on (0, π) : ‖φ‖ = ess sup s^{3/4} |φ(s)| < ∞ },  B_r = { ‖φ‖ ≤ r }.

We look for f = f̄ + φ with φ ∈ B_r, where f̄ ~ 1/s is the explicit approximation of §4 (f̄ ∉ X;
only the difference is measured in X). Two elementary bounds are used everywhere:

* G ≤ ℓ on (0,π)², ℓ(s,t) = (1/π) log|(s+t)/(s−t)|, because sin x / x decreases on [0, π] and
  (s+t)/2 ≥ |s−t|/2. Hence for |φ| ≤ r w:
  |Lφ(s)| ≤ r ∫₀^∞ ℓ(s,t) t^{β−1} dt = r M_ℓ s^β, with
  M_ℓ = (1/π)∫₀^∞ log|(1+x)/(1−x)| x^{β−1} dx = (4/π) Σ_{k odd} 1/(k² − β²) = tan(πβ/2)/β
  (expand log((1+x)/(1−x)) = 2Σ_{k odd} x^k/k on (0,1) and substitute x ↦ 1/x on (1,∞)).
  So |θ_f − θ_f̄| ≤ r p s^β with p = M_ℓ/3.
* |I_f − I_f̄|(s) ≤ ∫₀ˢ |θ_f − θ_f̄| ≤ r p s^{1+β}/(1+β).

**Theorem.** With the constants of §11, Ψ maps f̄ + B_r into itself and is a contraction there, for
r = 7.3346·10⁻¹² (rounded up). Hence there is exactly one solution of (N) with ‖sin θ/I_θ − f̄‖ ≤ r; it satisfies
θ > 0 on (0, π), θ(0+) = π/6, θ ≤ π/6 + 10⁻¹⁰, I_θ(s) ≥ 0.229 s, and its H/λ lies in the interval
above. (The program also checks the contraction inequalities for r = 10⁻³, so the solution is unique
in that larger ball, see §7.)

## 4. The approximate solution

Near the crest θ − π/6 behaves like s^{μ}, μ = 0.80267907376…, the smallest positive root of
√3 (1 + μ) = tan(πμ/2) (Grant 1973; Amick and Fraenkel 1987). Indeed, for a term
𝓗 ∋ c(1−ζ)^γ one has (1 − e^{is})^γ ≈ s^γ e^{−iπγ/2}, and the Bernoulli relation (below) at order s^γ
reads (κ/2) c s^γ [3(1+γ) cos(πγ/2) − √3 sin(πγ/2)] = 0, i.e. exactly this equation. The other real
roots are 2.9066, 4.9383, 6.9539, …; the only other root with real part > −1 that we found is not in
the right half-plane. A polynomial basis in s cannot represent s^{0.8027}; therefore the singular
powers are built into the ansatz:

    h̄(ζ) = Σ_{j=0}^{3} Σ_{k=0}^{20} c_{jk} (1 − ζ)^{α_j} ζ^k,   α_j = j·μ̃,   𝒢̄ = (1/3) log(1 − ζ) + h̄,

μ̃ = 0x1.9af8c06605e40p-1 ≈ 0.8026790737667 (a binary64 number with 48 significant bits, so that
2μ̃ and 3μ̃ are exact binary64 numbers and α_j = jμ̃ holds in exact arithmetic — the program asserts
this; the proof does not need μ̃ to be the exact root), c_{jk} binary64 numbers (84 of them, listed in run.py), obtained by a Gauss–Newton
least-squares fit off-line; they are data, the proof uses them as exact rationals. On ζ = e^{is},
0 < s < π, with ρ = 2 sin(s/2) and φ_{jk} = α_j (s − π)/2 + k s:

    v̄(s) = Re h̄ = Σ c_{jk} ρ^{α_j} cos φ_{jk},   θ̄(s) = −Im 𝒢̄ = (π − s)/6 − Σ c_{jk} ρ^{α_j} sin φ_{jk},
    E(s) = e^{3 Re 𝒢̄} = ρ e^{3 v̄},   f̄ := E'/E = (1/2) cot(s/2) + 3 v̄'.

The coefficient c_{01} is chosen so that 1/6 + Σ_k k c_{0k} = 0 (this kills the s¹ term of the
residual at the crest; fitting without it leaves a residual ~10⁻⁸ s).

**Lemma 1.** (1/3) L f̄ = θ̄ on (0, π).
*Proof.* (i) (1/2) cot(t/2) is the increasing limit (as ρ ↑ 1) of P_ρ(t) = ρ sin t/(1 − 2ρ cos t + ρ²)
= Σ ρⁿ sin nt (∂P_ρ/∂ρ = sin t (1−ρ²)/(1−2ρ cos t+ρ²)² ≥ 0). L P_ρ = Σ ρⁿ sin(ns)/n → (π − s)/2,
and L P_ρ → L[(1/2)cot] by monotone convergence (G > 0). (ii) For h̄: h̄_ρ(ζ) = h̄(ρζ) is analytic on
a neighbourhood of the closed disc with real Taylor coefficients a_n, so ∂_s Re h̄_ρ(e^{is}) =
−Σ n a_n ρⁿ sin ns and L of it is −Σ a_n ρⁿ sin ns = −Im h̄_ρ. As ρ ↑ 1, Im h̄_ρ → Im h̄ uniformly
(h̄ is continuous on the closed disc) and ∂_s Re h̄_ρ → ∂_s Re h̄ pointwise with the integrable
majorant C|1 − e^{it}|^{μ̃−1} (|1 − ρe^{it}| ≥ |1 − e^{it}|/√2 for ρ ≥ 1/2), while G(s,·) ∈ L^q for
every q < ∞; dominated convergence gives L[∂_s Re h̄] = −Im h̄. Adding: (1/3)L f̄ = (π − s)/6 −
Im h̄ = θ̄. ∎

Define the Bernoulli residual and the normalising constant

    κ = 2 e^{3 v̄(0)} = 2 exp(3 Σ_k c_{0k}),   R(s) = E'(s) − κ sin θ̄(s).

Then κ Ī(s) = E(s) − ∫₀ˢ R with Ī = I_{f̄} = ∫₀ˢ sin θ̄ (E(0) = 0), and R(0+) = 0 by the choice of κ.
An independent check (not part of the proof): a direct mpmath quadrature of (1/3)L[sin θ̄/Ī] agrees
with θ̄ to 4·10⁻¹⁴ at s = 0.001, 0.3, 1.5, 2.9.

## 5. The residual δ = ‖Ψ(f̄) − f̄‖

From Lemma 1, θ_{f̄} = θ̄ and Ψ(f̄) = sin θ̄ / Ī = (E' − R)/(E − ∫₀ˢR), so

    Ψ(f̄) − f̄ = ( −E R + E' ∫₀ˢ R ) / ( E (E − ∫₀ˢ R) ).

It remains to bound R on (0, π].

*(a) Small s, 0 < s ≤ s₀ = 10⁻¹².* Write ρ^{α_j} = σ^j g(s)^{α_j}, σ = s^{μ̃}, g(s) = 2 sin(s/2)/s.
Then R(s) = F(s, s^{μ̃}) with

    F(s,σ) = cos(s/2) e^{3V} + 3W e^{3V} − κ sin Θ,
    V = Σ σ^j g^{α_j} C_j(s),  W = Σ σ^j [α_j g^{α_j} cos(s/2) C_j + s g^{α_j+1} C'_j],
    Θ = (π − s)/6 − Σ σ^j g^{α_j} S_j(s),   C_j = Σ_k c_{jk} cos φ_{jk},  S_j = Σ_k c_{jk} sin φ_{jk},
    C'_j = dC_j/ds = −Σ_k c_{jk} φ'_{jk} sin φ_{jk}   (φ'_{jk} = α_j/2 + k),

(W = ρ v̄'), analytic on the polydisc P = {|s| ≤ r₀, |σ| ≤ r₀}, r₀ = 0.05 (|g − 1| ≤ η =
sinh(r₀/2)/(r₀/2) − 1 < 1 there). F(0,0) = 0 (definition of κ),
F_s(0,0) = κ(√3/2)(1/6 + Σ k c_{0k}), F_σ(0,0) = (κ/2) Σ_k c_{1k} [3(1+μ̃) cos(πμ̃/2) − √3 sin(πμ̃/2)]
(both ~10⁻¹⁶). On P, |F| ≤ M with M computed from crude majorants (|cos z|, |sin z| ≤ cosh(Im z);
|cos z − 1|, |sin z| ≤ |z| cosh|z|; |g^a| ≤ (1−η)^{−a}; |e^{3V}| ≤ (κ/2) e^{3 sup|V − V(0,0)|}).
**Lemma 2 (Schwarz).** If F is analytic on P, |F| ≤ M there, then for t = max(|s|,|σ|)/r₀ < 1:
|F(s,σ) − F(0) − dF(0)[s,σ]| ≤ M t²/(1 − t).
*Proof.* λ ↦ F(λ s/t, λ σ/t) is analytic on the unit disc and bounded by M; its Taylor coefficients
are bounded by M (Cauchy) and its value at λ = t is F(s,σ). ∎
Hence |R(s)| ≤ R̂(s) := |F_s| s + |F_σ| s^{μ̃} + M t²/(1−t), increasing in s. With
|v̄ − v̄(0)| ≤ Δv, |θ̄ − π/6| ≤ Δθ on (0, s₀] (from |1 − cos ks| ≤ k²s²/2, |sin ks| ≤ ks, ρ^α ≤ s^α),
E/s ∈ [e_lo, e_hi], |E'| ≤ κ sin(π/6 + Δθ) + R̂ and |∫₀ˢR| ≤ s R̂(s), one gets
s^{3/4}|Ψ(f̄) − f̄| ≤ (e_hi + |E'|) R̂(s) / (e_lo (e_lo − R̂(s)) s^{β}), increasing, evaluated at s₀.

*(a′) Crest expansion, s₀ ≤ s ≤ 5·10⁻⁴.* The Taylor coefficients F_ab (a + b ≤ 12) of F at (0, 0) are
computed exactly as truncated power series (products, exp, sin, cos, log(1 + ·) of series without
constant term need no truncation error) in mpmath interval arithmetic (160 bits). Lemma 2 applied to
the homogeneous parts P_k of F gives |P_k(s, σ)| ≤ M t^k, hence
|R(s) − Σ_{a+b≤12} F_ab s^a σ^b| ≤ M t¹³/(1 − t), t = max(s, σ)/r₀. On each residual cell up to
5·10⁻⁴ this signed polynomial bound is intersected with the Taylor model of (b). It removes the binary64
floor of the Taylor models near the crest, where the weight s^{−1/4} amplifies it.

*(b) s ∈ [s₀, π].* 1280 cells (ratio 1.05, length ≤ 0.004). On each cell, Taylor model of degree 10:
|R(s)| ≤ Σ_{k≤10} |R_k(m)| ρ^k + |R_{11}(cell)| ρ^{11} (m the centre, ρ the radius, R_k the Taylor
coefficients R^{(k)}/k!, the last one enclosed over the whole cell = Lagrange remainder). The
Taylor coefficients are computed by automatic differentiation (jets) in interval arithmetic from
the explicit formulas above; the centre value R_0(m) is in addition enclosed in 128-bit mpmath interval
arithmetic (angles by the exact recurrence e^{i(a+(k+1)m)} = e^{i(a+km)} e^{im}) and the two enclosures
are intersected, because the sum of 84 binary64 terms carries an accumulated width of about 3·10⁻¹³.
The same model gives a signed range of R on the cell, and its exact integral over the cell
(Σ_k R_k(m) ∫(x − m)^k dx plus the remainder term) gives a signed enclosure of ∫₀ˢ R: the sum of the
cell integrals to the left of s plus the range of R times the part of the cell before s
(|∫₀ˢ R| ≤ 1.1·10⁻¹⁴ on (0, π]). E and E' on the cell are enclosed by the same jets. In
Ψ(f̄) − f̄ = (−E R + E' ∫₀ˢ R)/(E (E − ∫₀ˢ R)) the numerator is evaluated with these signed ranges
(near the crest the two terms have opposite signs).

Result: sup_{(0,π]} |R| ≤ 3.09·10⁻¹³ and **δ ≤ 2.108·10⁻¹²**.

## 6. The linear operator and its norm D

For f = f̄ + φ and a direction χ, with ψ = (1/3)Lχ,

    DΨ(f)χ = cos θ_f ψ / I_f − (sin θ_f / I_f²) ∫₀ˢ cos θ_f ψ .

At f̄ the kernel is k(s,t) = a(s) G(s,t) − b(s) M(s,t), with a = cos θ̄/(3Ī), b = sin θ̄/(3Ī²),
M(s,t) = ∫₀ˢ cos θ̄(u) G(u,t) du (Fubini), and

    ‖DΨ(f̄)‖_{X→X} ≤ D := sup_{0<s≤π} s^{3/4} ∫₀^π |k(s,t)| t^{−3/4} dt.

**Local model (s → 0).** Replacing θ̄ by π/6, Ī by s/2 and G by ℓ gives
k_L(s,t) = (1/(√3 s)) k̂(t/s), k̂(x) = ℓ(1,x) − ∫₀¹ ℓ(y,x) dy = (x/π) log(x²/|1 − x²|)
(from ∫₀¹ log|y ± x| dy in closed form). It is negative for x < 1/√2 and positive beyond, and

    N_loc = (1/(√3π)) ∫₀^∞ x^β |log(x²/|1−x²|)| dx = 0.5842140…

computed rigorously from the series ∫₀^a x^β(−2 log x) (closed form), Σ_k a^{2k+1+β}/(k(2k+1+β)),
Σ_k (1 − a^{2k+1+β})/(k(2k+1+β)), Σ_k 1/(k(2k−1−β)) (a = 1/√2, K = 2·10⁵; tails: every term is ≤ 1/(2k(k−1)) for k > K, whose sum telescopes
to 1/(2K)). Similarly the tail of Σ_{k odd ≥ 2K+1} 1/(k² − β²) ≤ Σ 1/(k² − 1) telescopes to 1/(4K)
and that of Σ_{k odd} 1/(k(k+β)) is ≤ Σ 1/k² over odd k ≥ 2K+1 ≤ 1/(2K).
The signed integral equals tan(πβ/2)/(√3(1+β)) = 0.19132 = the Mellin symbol of the linearisation
on s^β (its root at β = μ is the crest exponent). The weighted norm of the local operator is thus
0.584 < 1: this is why the weight s^{−3/4} works for f. Nothing is claimed here about a
contraction in the variable θ. (A crude estimate for θ with weights s^β, β ∈ (0, 1), exceeds 1,
but it ignores cancellations in the kernel; it does not show that θ fails. The exact
local kernel in θ is −(1/(√3π)) log|1 − x^{−2}|, x = t/s, whose L¹ norm is
(1/(√3π))∫₀^∞|log|1 − x^{−2}|| dx ≈ 0.648 < 1.)

**s ∈ (0, s₁], s₁ = 10⁻⁶ (by hand, constants by the program).** With ε_a = sup|√3 s a(s) − 1|,
ε_b = sup_{u ≤ s} |√3 s² b(s) cos θ̄(u) − 1| (both from Ī/s ∈ [sin(π/6−Δθ), sin(π/6+Δθ)],
cos θ̄ ∈ [cos(π/6+Δθ), cos(π/6−Δθ)]) and
0 ≤ ℓ − G = (1/π)∫_{|s−t|/2}^{(s+t)/2} (1/y − cot y) dy ≤ (K₁/(2π)) min(s,t)(s+t)
(in fact ≤ (K₁/(2π)) s t; the weaker form is used),
K₁ = (1/y − cot y)/y at y = (s₁+π)/2 ((1/y − cot y)/y = Σₙ 2/(n²π² − y²) is increasing):

    s^{3/4}∫|k − k_L| t^{−3/4} ≤ ε_a M_ℓ/√3 + ε_b M_ℓ/(√3(1+β)) + T₂ + T₄,
    T₂ = (K₁/(2√3π)) [s²(1/(1+β)+1/(2+β)) + s^{2−β}π^β/β + s^{1−β}π^{1+β}/(1+β)],
    T₄ = (K₁/(2√3π)) [s²(1/(1+β)+1/(2+β)) + s^{2−β}π^β/(3β) + s^{1−β}π^{1+β}/(2(1+β))],

(the s² coefficient of T₄ is taken without the factor 1/(3+β) that a finer calculation gives —
the term is ~10⁻¹⁴ either way; write k − k_L = (a − 1/(√3s))G + (1/(√3s))(G − ℓ) − ∫₀ˢ(b cos θ̄(u) − 1/(√3s²))G du −
(1/(√3s²))∫₀ˢ(G − ℓ)du and use ∫ G(s,t) t^{β−1} dt ≤ M_ℓ s^β). Result ≤ 0.584268.

**s ∈ [s₁, π] (program).** One grid of 1184 cells on [10⁻¹², π] (ratio 1.3 below 10⁻⁸, then 1.02,
length ≤ 0.01) plus the cell (0, 10⁻¹²], used for s, t and u. For each s-cell S_p and t-cell T_q:
* G on boxes with |p − q| ≥ 2: for u > t, ∂_u G = (cot((u+t)/2) − cot((u−t)/2))/(2π) < 0 and
  ∂_t G = sin u /(2π sin((u+t)/2) sin((u−t)/2)) > 0, so min and max are at two explicit corners.
* ∫_{U_m} G(u,t) du = (1/π)[Cl₂(B−t) − Cl₂(B+t) − Cl₂(A−t) + Cl₂(A+t)], U_m = [A,B]
  (∫ log|2 sin(x/2)| dx = −Cl₂(x)); over t ∈ T_q by the mean value theorem with
  ∂_t = (1/π) log|sin((B+t)/2) sin((B−t)/2) / (sin((A+t)/2) sin((A−t)/2))|, intersected with
  |U_m|·[G_min, G_max]; for |m − q| ≤ 1: 0 ≤ … ≤ (1/π)[|U| log(2 sin_max) + 2Cl₂(|U|/2)]
  (rearrangement: −log|2 sin((u−t)/2)| is symmetric decreasing in |u − t|), one-sided Cl₂(|U|)
  for adjacent cells. Cl₂(x) = x − x log|x| + Σ_{k≥1} |B_{2k}| x^{2k+1}/(2k(2k+1)(2k)!), 34 terms,
  tail via |B_{2k}|/(2k)! ≤ 2ζ(2)/(2π)^{2k}.
* M on boxes: cumulative sums over u-cells of [cos θ̄]·[∫_{U_m} G] (all terms ≥ 0), rigorous
  summation error bound; the partial cell contributes [0, cos θ̄_max·∫_{U_p} G].
* far boxes: ∫_{T_q}|k| w ≤ sup_box|aG − bM| · ∫_{T_q} w; near boxes (|p−q| ≤ 1): if
  a_lo G_min − b_hi M_hi ≥ 0 the kernel is positive there and ∫|k|w ≤ w_max a_hi ∫G − (bMW)_lo,
  otherwise ∫|k|w ≤ w_max a_hi ∫G + b_hi M_hi W.
* row bound N_p = P_{p+1}^{3/4} Σ_q (…), D_cells = max_p N_p ≤ 0.712666.
An independent non-rigorous quadrature of the same row norms gives 0.5842 at s = 10⁻⁵ and 10⁻³
(= N_loc) and smaller values at larger s, below the rigorous bounds.

**D ≤ 0.712666.**

## 7. Nonlinear terms, contraction, positivity

**Lemma 3.** For f ∈ f̄ + B_r and every χ, ‖(DΨ(f) − DΨ(f̄))χ‖ ≤ C₂ r ‖χ‖ with
C₂ = (1/3) M_ℓ p π^β [1/γ₁' + 1/((1+β)γ₁γ₁') + (1/γ₁'² + S γ₃/((1+β)γ₁'²γ₁²))/(1+β) + S/(γ₁²(1+2β))],
where γ₁ ≤ Ī/s ≤ γ₂, sin θ̄ ≤ S, γ₁' = γ₁ − r p π^β/(1+β), γ₃ = 2γ₂ + r p π^β/(1+β).
*Proof.* Insert |cos θ_f − cos θ̄|, |sin θ_f − sin θ̄| ≤ r p s^β, |I_f − Ī| ≤ r p s^{1+β}/(1+β),
I_f ≥ γ₁' s, |Lχ| ≤ ‖χ‖ M_ℓ s^β into the difference of the two expressions of DΨ, split as
(cos θ_f/I_f − cos θ̄/Ī)ψ − (sin θ_f/I_f² − sin θ̄/Ī²)∫cos θ_f ψ − (sin θ̄/Ī²)∫(cos θ_f − cos θ̄)ψ;
every term is ≤ const · r ‖χ‖ s^{2β−1}, and s^{1−β}·s^{2β−1} = s^β ≤ π^β. ∎

**Contraction.** For f₁, f₂ ∈ f̄ + B_r and each s, λ ↦ Ψ(f₂ + λ(f₁−f₂))(s) is differentiable with
derivative DΨ(f_λ)[f₁−f₂](s), so ‖Ψ(f₁) − Ψ(f₂)‖ ≤ (D + C₂r)‖f₁ − f₂‖ and
‖Ψ(f) − f̄‖ ≤ δ + (D + C₂ r) r. With r = δ/(1 − D − 10⁻⁶) ≤ 7.3346·10⁻¹² and C₂ ≤ 77.86 (so
C₂ r < 10⁻⁶): D + C₂ r ≤ 0.712666 < 1 and δ + (D + C₂r)r ≤ r. Banach's theorem in the complete
metric space f̄ + B_r gives a unique fixed point. The program checks the same two inequalities for
r = 10⁻³ (D + C₂(10⁻³)·10⁻³ ≤ 0.791), so the solution is unique in that larger ball as well.

**Positivity (θ > 0 on (0,π)).** The closed set K = {f ≥ 0 a.e.} is mapped into itself by Ψ on the
ball (f ≥ 0 ⇒ θ_f ≥ 0, θ_f ≤ π/6 + 10⁻¹⁰ < π ⇒ sin θ_f ≥ 0 ⇒ Ψ(f) ≥ 0). The program checks
f̄ ≥ 0 on (0, π]: f̄ = (κ sin θ̄ + R)/E, and κ sin θ̄ > sup|R| except on the last cell before π;
there θ̄(π) = R(π) = 0 (θ̄ and E are odd/even about π because the coefficients are real) and
κ min(−θ̄')(1 − θ̄²/6) − max|R'| ≥ 0.044 > 0 on 400 sub-cells. So f̄ ∈ K ∩ (f̄ + B_r), the contraction
maps this nonempty closed set into itself, and its fixed point — the fixed point — is ≥ 0. Then
θ = (1/3)Lf > 0 on (0, π) because G > 0 and f ≢ 0.

## 8. Enclosure of H/λ

For the fixed point, I = Ī + ΔI with |ΔI| ≤ r p s^{1+β}/(1+β), κĪ = E − ∫₀ˢR, E/(2 sin(s/2)) =
e^{3v̄}, and (1/π)∫₀^π v̄ = Re h̄(0) = Σ_j c_{j0} (mean value property; h̄ continuous on the closed
disc). Substituting in (HL):

    H/λ = (3·2^{2/3}/(4πκ)) · e^{2 v̄(π) + h̄(0)} · (1 + η(π))^{2/3} · exp( (1/(3π)) ∫₀^π log(1 + η) ),
    η(s) = (κ ΔI(s) − ∫₀ˢ R)/E(s),   |η(s)| ≤ η̂(s) = (κ r p s^{1+β}/(1+β) + |∫₀ˢ R|)/E(s),

with v̄(π) = Σ c_{jk} 2^{α_j} (−1)^k exactly. η̂ is bounded on each residual cell of §5 (and on (0, s₀]
with E ≥ e_lo s), and |log(1 + η)| ≤ η̂/(1 − η̂) gives |(1/(3π))∫₀^π log(1 + η)| ≤
(1/(3π)) Σ_cells η̂/(1 − η̂)·length; η(π) is bounded on the last cell, which contains π. All in
interval arithmetic: H/λ ∈ [0.141063483977656, 0.141063483982218], rounded outward to 15 decimals.

## 9. Uniqueness and identification with the extreme wave

**Kobayashi's theorem.** The uniqueness result we use is the main theorem of K. Kobayashi, *On the
global uniqueness of Stokes' wave of extreme form*, IMA J. Appl. Math. 75 (2010) 647–675,
doi:10.1093/imamat/hxq037: the limiting Nekrasov equation has exactly one solution in the class
0 < θ < π/2 on (0, π), θ(π) = 0 (eq. (1.1), p. 647; the result is stated at the end of §4, p. 672).
We read the paper and compared it with its preprint, MHF Preprint Series 2007-8, Kyushu University,
14 Feb 2007 (https://hdl.handle.net/2324/4022; announced in RIMS Kôkyûroku 1441 (2005) 44–49 and 1483
(2006) 165–174): equation, class and Theorems 2.1–2.3 are the same in both; the paper adds the full
proofs of the discretisation (§3, Lemmas 3.1–3.16 and Theorem 3.1) and redoes the computation. Both
treat (eq. (1.1)) the unknown θ : (0, π] → ℝ with

    θ(s) = ∫₀^π K(s,t) sin θ(t) / ∫₀ᵗ sin θ(w) dw dt,   0 < θ(s) < π/2 for s ∈ (0, π),   θ(π) = 0,
    K(s,t) = (2/(3π)) Σ_k sin ks sin kt / k = (1/(3π)) log|sin((s+t)/2)/sin((s−t)/2)|,

i.e. exactly our (N). Its result: Theorem 2.3 (the solution of (1.1) is globally unique if
sup_{0<s≤π} G(θ̄, θ̲, g)(s)/g(s) < 1 for computed upper/lower bounds θ̄ ≥ θ ≥ θ̲ of every solution and
some g > 0), together with Theorems 2.1–2.2 and the verified value λ₄₅(g₄) = sup G*/g =
0.99290443370699… < 1 (paper, §4, eq. (4.3), p. 671: N = 3000 step functions, 45 bound iterations,
g = g₄, about 59 min on an Intel Core 2 Duo; 0.99865799… and about 815 min in the 2007 preprint;
0.96609915380227… with N = 20000, 60 iterations and g₈, p. 672), gives: *the solution of (1.1) is
globally unique* (end of §4). There is no separately numbered main theorem; we cite it as "the main
result of §4 (via Theorem 2.3)".

Hypotheses, and where we prove each:

| Kobayashi (1.1) | our proof |
|---|---|
| θ defined on (0, π], real | θ = (1/3)Lf is continuous on (0, π] (Lf with ∫ t|f| < ∞) |
| θ solves the integral equation | fixed point f = Ψ(f), contraction (§3, §7; program "contraction: … True") |
| 0 < θ(s) on (0, π) | positivity argument §7 (program "positivity: fbar >= 0 …", "positivity near pi …") |
| θ(s) < π/2 on (0, π) | θ ≤ θ̄ + r p s^β ≤ 0.523598776 + 10⁻¹¹ (program "thetabar <= 0.523598776") |
| θ(π) = 0 | G(π, t) = 0 for all t, so θ(π) = (1/3)Lf(π) = 0 |
| ∫₀ᵗ sin θ > 0 (needed for the quotient) | I_θ(t) ≥ 0.229 t (program "Ibar/s in [0.229260, …]" with |I − Ī| ≤ r p t^{5/4}/(5/4)) |

Neither version states another hypothesis on θ: no continuity, monotonicity, convexity or a value of
θ(0+) is assumed (convexity θ′ < 0 is the conclusion it draws, with Toland–Plotnikov 2004). Its
proof of Theorem 2.1 integrates by parts in t with log ∫₀ᵗ sin θ, which is legitimate for our θ
(bounded, continuous, ∫₀ᵗ sin θ ≥ 0.229 t). So every hypothesis is proved here; none is left open.
The physical assumptions of the paper ((i) symmetric about the crest, (ii) the surface is a
single-valued 2π-periodic function of the horizontal distance — i.e. no self-intersection, (iii) one
crest and one trough per period) are its motivation for (1.4) θ odd, 2π-periodic, 0 < θ < π/2; they
are not extra hypotheses of the theorem (Lemma 5 below proves (ii) and (iii) for our θ). The surface is recovered from θ by its formula (1.3),
dx/ds = −(L/2π) e^{−𝓗θ} cos θ, dy/ds = −(L/2π) e^{−𝓗θ} sin θ (𝓗 the Hilbert transform), with the
derivation referred to Okamoto & Shōji (2001).

Differences between the 2007 preprint and the 2010 paper that matter here: the paper proves θ(0+) = π/6
for every solution of the class by citing Varvaruca (2006) (the preprint cites Amick–Fraenkel–Toland
1982), this being the input of Theorem 2.2; its verified constant is 0.99290443370699 (preprint:
0.99865799…, 2006 Kôkyûroku: 0.99298…); it states (p. 672) that the program is available on request
and that "it is more preferable if our algorithm is programmed and tested independently", which §9b
does. The paper also
verifies |θ(s) − θ_a(s)| < 0.01 with θ_a(s) = (π − s)(3 + 4s)/(6(3 + 5s)) (p. 673); it gives no bound
on H/λ.

Hence our θ is Kobayashi's unique solution of (1.1).

**Realisation as a physical wave: the surface is a graph and the conformal map is univalent.**
The constants of this part are certified by run.py (line "univalence: …"); everything else is proved
here from §§2–8.

**Data.** θ is the solution of §§3–7, extended to ℝ as an odd 2π-periodic function; I = I_θ (even);
w = (1/3) log(I/(2 sin(s/2))) (even); 𝒢 = (1/3) log(1 − ζ) + 𝓗 with 𝓗 = P[w] + i P[𝒞w] (§2;
P[·] is the Poisson integral on the unit disc 𝔻, 𝒞 the conjugate function). On |ζ| = 1, ζ ≠ 1:
Re 𝒢 = τ = (1/3) log I and Im 𝒢 = −θ.

**Certified bounds used** (run.py lines "univalence: …", "thetabar <= …", "Ibar/s in …", "contraction", "positivity"):

* (B1) |θ| ≤ Θ := θ̄_max + r p π^β ≤ 0.523598775694 on ℝ (θ ≤ θ̄ + r p s^β on (0, π], θ > 0 there, θ odd).
  Hence cos Θ ≥ 0.866025403 and tan Θ ≤ 0.577350270.
* (B2) w_min ≤ w ≤ w_max on (0, π] with w_min = (1/3) log γ₁′ ≥ −0.490967 (I ≥ γ₁′ s and
  2 sin(s/2) ≤ s; γ₁′ = γ₁ − r p π^β/(1+β)) and w_max = (1/3) log((π/2) sin Θ) ≤ −0.080521
  (I ≤ s sin Θ and 2 sin(s/2) ≥ 2s/π on [0, π]).
* (B3) θ > 0 on (0, π) (§7).

Put κ₀ := 2^{−1/3} e^{−w_max} cos Θ ≥ 0.745001 and C := e^{−w_min} ≤ 1.633895.

**Lemma 4 (bounds for 𝒢 in the disc).** For |ζ| < 1: |Im 𝒢(ζ)| ≤ Θ and
2^{−1/3} e^{−w_max} ≤ |e^{−𝒢(ζ)}| ≤ C |1 − ζ|^{−1/3}. Moreover 𝒢(0) = mean(w) is real, and 𝒢
extends continuously to the closed disc minus {1} with the boundary values τ − iθ.

*Proof.* w is bounded (B2), so P[w] and P[𝒞w] are harmonic conjugates (w ∈ L²) and 𝓗 is analytic;
P[w] takes values in [w_min, w_max]. (1/3) arg(1 − ζ) is a bounded harmonic function, hence the
Poisson integral of its boundary values (s − π)/6 on (0, 2π). Therefore −Im 𝒢 = P[(π − s)/6 − 𝒞w]
= P[θ] (§2: θ = (π − s)/6 − 𝒞w on (0, π); both sides are odd), and |P[θ]| ≤ sup|θ| ≤ Θ because the
Poisson kernel is a probability density. Next, |e^{−𝒢}| = |1 − ζ|^{−1/3} e^{−P[w]}, and
|1 − ζ| ≤ 2. 𝒢(0) = 𝓗(0) = mean(w) + i mean(𝒞w) and mean(𝒞w) = 0 (𝒞w is odd). Finally w is
continuous on the circle minus {1} (I is continuous and positive on (0, π], and even), and so is
𝒞w = (π − s)/6 − θ (θ is continuous on (0, π] with θ(π) = 0, and odd); Poisson integrals are
continuous up to the boundary at points of continuity of the data. ∎

**The map.** Let U = {u : Im u > 0}, Ū its closure, and

    Z(u) = ∫_{i}^{u} e^{−𝒢(e^{iv})} dv,   u ∈ U    (any path in U).

U is simply connected and the integrand is analytic, so Z is analytic with Z′(u) = e^{−𝒢(e^{iu})}.
The physical wave is z = −c Z with the constant c > 0 of §2 (this matches (1.3) of Kobayashi's
preprint: x and y both decrease with s); the rotation z ↦ −c z changes nothing below.

**Lemma 5 (univalence).**
(i) Z extends continuously to Ū, and for all u₁ ≠ u₂ in Ū
        Re[(Z(u₂) − Z(u₁))/(u₂ − u₁)] ≥ κ₀ > 0;    in particular |Z(u₂) − Z(u₁)| ≥ κ₀ |u₂ − u₁|.
(ii) Z(u + 2π) = Z(u) + Λ with Λ = 2π e^{−𝒢(0)} > 0.
(iii) X = Re Z and Y = Im Z on ℝ satisfy X(s₂) − X(s₁) ≥ κ₀ (s₂ − s₁) for s₁ < s₂, and
      X′ = I^{−1/3} cos θ > 0, Y′ = I^{−1/3} sin θ on ℝ ∖ 2πℤ. So Γ = Z(ℝ) is the graph
      {X + iη(X)} of the continuous Λ-periodic function η = Y ∘ X^{−1}; η strictly increases on
      [X(0), X(π)] and strictly decreases on [X(π), X(2π)]: one crest (s = 0) and one trough (s = π)
      per period, and |η′| ≤ tan Θ ≤ 0.5774 away from the crest.
(iv) Z maps U one-to-one onto Ω₊ = {X + iY : Y > η(X)}, and Ū onto Ω₊ ∪ Γ.
(v) Through ζ = e^{iu}, Z induces a one-to-one map of the punctured disc 𝔻 ∖ {0} onto Ω₊ modulo
    translations by Λ, i.e. onto one period of the fluid domain; ζ → 0 corresponds to infinite depth.

*Proof.* (i) |1 − e^{iv}| is continuous, 2π-periodic, tends to 1 as Im v → ∞, and vanishes on Ū
only at the simple zeros v ∈ 2πℤ; hence |1 − e^{iv}| ≥ c₀ min(1, dist(v, 2πℤ)) on Ū for some
c₀ > 0, and by Lemma 4, |Z′(v)| ≤ C c₀^{−1/3} min(1, dist(v, 2πℤ))^{−1/3}. Integrating this bound
along segments gives |Z(u₂) − Z(u₁)| ≤ C′ (|u₂ − u₁|^{2/3} + |u₂ − u₁|) for u₁, u₂ ∈ U, so Z is
uniformly continuous on bounded parts of U and extends continuously to Ū.
For u₁ ≠ u₂ in Ū and ε > 0 the segment from u₁ + iε to u₂ + iε lies in U, so
(Z(u₂ + iε) − Z(u₁ + iε))/(u₂ − u₁) = ∫₀¹ Z′(u₁ + iε + t(u₂ − u₁)) dt, and by Lemma 4
Re Z′ = |e^{−𝒢}| cos(Im 𝒢) ≥ 2^{−1/3} e^{−w_max} cos Θ = κ₀ everywhere in U. Let ε → 0.
(ii) The derivative of Z(u + 2π) − Z(u) vanishes; computing it along Im u = b,
∫₀^{2π} e^{−𝒢(e^{−b} e^{ia})} da = 2π e^{−𝒢(0)} (mean value property); 𝒢(0) is real (Lemma 4).
(iii) The first claim is (i) with u₁ = s₁, u₂ = s₂. For s ∉ 2πℤ, Z′ is continuous up to the boundary
near s (Lemma 4), so X′ + iY′ = e^{−τ + iθ} = I^{−1/3} e^{iθ}. X is continuous, X(s + 2π) = X(s) + Λ
and X increases at rate ≥ κ₀, so X is a homeomorphism of ℝ; η = Y ∘ X^{−1} is continuous and
Λ-periodic. The sign of Y′ is the sign of θ: positive on (0, π), negative on (π, 2π) (B3, oddness),
and dη/dX = tan θ.
(iv) By (i), Z is injective on Ū, so Z(U) ∩ Γ = ∅. ℂ ∖ Γ is the union of the two disjoint connected
open sets Ω₊ and Ω₋ = {Y < η(X)}. Z(U) is connected, and Im Z(ib) ≥ Y(0) + κ₀ b > max η for large b
(apply (i) to u₁ = 0, u₂ = ib), so Z(U) ⊂ Ω₊. Z(U) is open (open mapping theorem). It is closed in
Ω₊: let Z(u_n) → p ∈ Ω₊. From (i), Im Z(u_n) ≥ min Y + κ₀ Im u_n, so Im u_n is bounded, and
|Re Z(u_n) − Re Z(i Im u_n)| ≥ κ₀ |Re u_n| (apply (i) to u₁ = i Im u_n, u₂ = u_n), with Re Z bounded on the compact
segment {ib : 0 ≤ b ≤ sup Im u_n}, so Re u_n is bounded. A subsequence converges to some u* ∈ Ū
with Z(u*) = p; p ∉ Γ, so u* ∉ ℝ, i.e. u* ∈ U. Ω₊ is connected, hence Z(U) = Ω₊.
(v) If Z(u₁) = Z(u₂) + kΛ = Z(u₂ + 2πk) (by (ii)), then u₁ = u₂ + 2πk by (i), i.e. e^{iu₁} = e^{iu₂}. ∎

**Consequence.** For the solution θ of §§3–7 the free surface z = −cZ(s), s ∈ ℝ, is a simple curve,
the graph of a continuous λ-periodic function with λ = cΛ, with exactly one crest and one trough per
period and slope |dy/dx| ≤ tan Θ < 0.5774 except at the crest (where the two one-sided tangents make
the 120° corner, θ(0±) = ±π/6); the map ζ ↦ −cZ is a univalent conformal map of the punctured unit
disc onto one period of the fluid region below it. This is assumption (ii) and (iii) of Kobayashi's
preprint (single-valued surface, one peak and one trough per period), proved here for our θ.
Bernoulli's condition on Γ holds by construction (§2: |Z′|^{−3} = I on the boundary, i.e. q³ ∝ I);
the formula for H/λ (§2) uses exactly H = c(Y(π) − Y(0)) and λ = cΛ = c(X(2π) − X(0)).

**Identification.** What the program proves, stated precisely: *an enclosure of H/λ for the unique
solution of (N) in Kobayashi's class*, whose conformal map is univalent with a graph as free surface
(Lemma 5). The identification of that solution with the extreme Stokes wave is Kobayashi's theorem: by
Toland (1978) a solution of (1.1) exists as the limit of the Stokes family (Kobayashi calls it Stokes'
wave of extreme form), with θ(0+) = π/6 (Amick–Fraenkel–Toland 1982, Plotnikov 1982); uniqueness makes
it ours, so its H/λ is s_ext. Our θ also has θ(0+) = π/6 (|θ − θ̄| → 0 at 0 and θ̄(0+) = π/6),
consistent with that.

Independently of Kobayashi, the result is a rigorous enclosure of H/λ for the unique solution of (N)
in the ball ‖sin θ/I − f̄‖ ≤ 10⁻³ (weighted norm above).

## 9b. Re-check of Kobayashi's uniqueness criterion (run.py, after the enclosure)

Kobayashi's theorem rests on a computation (λ₄₅(g₄) = 0.99290443370699… in the 2010 paper,
0.99865799… in the 2007 preprint, with a program that is available from the author on request but not
published). run.py repeats the criterion with its own discretisation and its own
interval arithmetic, so that the uniqueness used in §9 is also checked by the submitted program. The
re-check runs after the enclosure of H/λ has been computed and formatted, writes only to standard
error and cannot change the printed interval. It does a fixed amount of work, so the printed bound does
not depend on the machine or its load; if it fails, or is still running at the hard stop (570 s of total
run time; it is not started once 480 s have elapsed), it prints "global uniqueness re-check: not completed or not
verified" and no bound, and the enclosure then rests on the cited theorem alone.

**The criterion** (Kobayashi 2010, §2, the same in the 2007 preprint; notation of (1.1)).

* Theorem 2.2: every solution of (1.1) in the class satisfies θ ≥ 0.00005 on (0, π/2]. Its proof uses
  θ(0+) = π/6 for every solution (Varvaruca 2006 in the paper, Amick–Fraenkel–Toland 1982 in the
  preprint); this is the one external input.
* Theorem 2.1 (renewed bounds): if 0 ≤ L ≤ θ ≤ U ≤ π/2 then J(L, U) ≤ θ ≤ J(U, L), where

      J(φ, ψ)(s) = (1/(6π)) ∫₀^π cot(t/2) log(1 + ∫_a^b sin φ / (∫₀^m sin ψ + ∫_m^a sin φ)) dt,
      a = |s − t|,  b = π − |s + t − π|,  m = min(s, a).

* Theorem 2.3: if θ̲ ≤ θ ≤ θ̄ for every solution and sup_s G(θ̄, θ̲, g)(s)/g(s) < 1 for some g > 0,
  the solution is unique, where

      G(φ, ψ, g)(s) = (1/(6π)) ∫₀^π cot(t/2) [ (∫_a^b sin φ)(∫₀^m cos ψ · g) / ∫₀^a sin ψ
                      + ∫_a^b cos ψ · g ] / ∫₀^b sin ψ dt.

**Theorem 2.1** is used as proved in the paper (p. 650; the same steps in the preprint, p. 4): its first
step replaces θ by θ̄ only on (s, π) inside ∫₀ᵗ sin θ, which is legitimate because this changes the
integrand only for t ≥ s, where the kernel sin s/(cos s − cos t) is positive; the lower bound enters
only in the last step, through the denominator. Theorems 2.2 and 2.3 are also used as proved there.

**Discretisation** (ours, not Kobayashi's). Step functions U ≥ θ ≥ L on cells (x_k, x_{k+1}]: a crest
cell (0, x₁], a geometric grid up to 0.1, then a uniform grid to π. Two stages: x₁ = 10⁻⁸, ratio 1.08,
step 0.02, up to 80 iterations of Theorem 2.1; then x₁ = 10⁻¹⁰, ratio 1.02, step 0.004 (1809
cells), up to 40 iterations, started from the bounds of the first stage; then 12 power steps for the
weight g. The stages stop by a rule on the computed gaps only (improvement below 0.2 % over three
iterations), never on time.
Start: U = π/2, L = 0.00005 on (0, π/2] (Theorem 2.2), L = 0 elsewhere. Every iterate is a valid pair
of bounds, so stopping early only weakens them.

* Cells S = [s₀, s₁], r = s₁/s₀. (A) For t ≤ 32 s, substitute t = sτ. For s ∈ S, sin U(sv) and
  sin L(sv) are bounded by their maximum and minimum over [s₀v, s₁v] ("window" envelopes), and
  s · cot(sτ/2) decreases in s; this gives an s-independent integrand, integrated on panels in τ
  (denser near τ = 1 and τ = 0) as (maximum of the integrand on the panel) × the exact integral of
  cot; the two panels next to τ = 1 use ∫₀^ℓ log(1 + c/x) dx in closed form, the first panel
  log(1 + x) ≤ x and cot(x/2) ≤ 2/x. (B) For t ≥ 32 s: boxes in (s, t), using that log(1 + N/D)
  increases in b and m and decreases in a (because sin L ≤ sin U), and N ≤ (b − a) max sin U.
  The two regions overlap (upper bound) or leave out a part with a non-negative integrand (lower
  bound); both are safe.
* Crest cell, by scale invariance: ∫₀² (2/τ) log(1 + 2ρ min(1, τ)/|1 − τ|) dτ =
  4(π²/6 − Li₂(1 − 2ρ)) − A(ρ), where ∫₀^∞ of the same integrand equals 4(π²/6 − Li₂(1 − 2ρ))
  (differentiate in ρ) and A(ρ) = ∫₂^∞ (2/τ) log(1 + 2ρ/(τ − 1)) dτ; A and the τ > 2 part are bounded
  on geometric panels with explicit tails, Li₂ by its series with a tail bound (Landen's identity for
  negative arguments) in mpmath interval arithmetic; the far part t ≥ 10⁴ x₁ by boxes.
* G on the same regions; where ∫₀^b sin ψ → 0 (s, t near π) a scale-free bound is used.
* Arithmetic: the outward-rounded interval arithmetic of §10 (numpy binary64 with `nextafter`, series
  with remainder bounds for sin, cos, log), mpmath intervals for Li₂ and π.

**Result.** sup_s G(U, L, g)(s)/g(s) ≤ 0.968820 < 1 after k = 12/12 power steps; the program prints the
number of steps, and the bound is reproducible. Kobayashi: 0.99290443370699 (2010), 0.99865799 (2007
preprint). Hence the limiting Nekrasov equation has exactly one solution in the class
0 < θ < π/2 on (0, π), θ(π) = 0, by a computation that is part of the submitted program.

## 10. Rigorous numerics

* Interval arithmetic on numpy binary64 arrays: + − × ÷ √ are correctly rounded (IEEE 754), so each
  computed bound is widened by one ulp with `nextafter`. No other floating-point operation is
  trusted.
* π, log 2, √3: mpmath interval arithmetic (200 bits), rounded outward.
* exp: x = n log 2 + r, |r| ≤ 0.35, Taylor degree 22 + remainder 0.35²³/23!·e^{0.35}; log: frexp
  (exact) then 2 atanh((m−1)/(m+1)), |y| ≤ 0.1716, 21 terms + geometric tail; sin, cos: reduction by
  interval π/2, |r| ≤ 0.8, Taylor degree 29 + remainder; on wide intervals sin/cos are enclosed by the
  value at the midpoint ± the radius (1-Lipschitz). Cl₂ as in §6. These were also tested against
  mpmath at sample points.
* Taylor jets: recurrences for products, exp, log, sin/cos of jets; evaluated with an interval
  argument they enclose f^{(k)}(ξ)/k! for all ξ in the cell, which gives the Lagrange remainder.
* Sums of many terms: math.fsum (correctly rounded) widened by one ulp, or recursive summation with
  the bound γ_n Σ|x_i|.
* Grids end at the binary64 number just above π; boxes that reach past π only enlarge the
  enclosures (negative parts of G are clamped to 0 in lower bounds, never used in upper bounds).
* Every step that needs a sign or an inequality is an `assert` on interval endpoints; the program
  stops with an error if any fails.

What is computer-checked: δ (with the crest expansion coefficients F_ab), D (cells and the constants of the local analysis), C₂ and the two
contraction inequalities, the positivity of f̄ (including the 400 subcells next to π), N_loc, M_ℓ,
the constants Θ, w_min, w_max, κ₀ of the univalence lemma, the enclosure of H/λ, and (after the
enclosure) Kobayashi's uniqueness criterion with our own discretisation (§9b). What is proved in
this file: the reformulation (§§2–3), Lemma 1, the residual identity (§5), Lemma 2, the kernel
formula and the monotonicity / Clausen / rearrangement facts (§6), the local-model reduction,
Lemma 3, the contraction and positivity arguments (§7), formula (HL) and its use (§§2, 8),
Lemmas 4 and 5 (§9). What is cited: the derivation of Nekrasov's equation (§1), Kobayashi's
uniqueness theorem (Theorems 2.1–2.3 of the 2010 paper, used as proved there; the computation behind
its §4 is repeated by our own program, §9b) and the existence and corner results used for the
identification (§9).

## 10a. Supplementary cross-check with Arb (not part of the submission)

The proof in run.py is self-contained; this re-check is supplementary. A separate program in Arb ball
arithmetic (python-flint), written without the numpy interval code, re-computes the residual bound,
the operator-norm bound, C₂, the contraction and the enclosure on the grids of an earlier version of
run.py, i.e. with the coarser residual estimates used before §5 (a′) and the signed integral of R were
introduced. Results: sup|R| ≤ 3.11·10⁻¹³, δ ≤ 5.55·10⁻¹², D ≤ 0.71613, C₂ = 77.86, contraction with
r = 3.91·10⁻¹¹, and H/λ ∈ [0.141063483965404, 0.141063483994470], which contains the submitted interval;
its δ is larger than run.py's (2.108·10⁻¹²) because of those coarser estimates, not of its arithmetic.
It also gives the phase speed c ∈ [1.0922850485302, 1.0922850486429] (g = k = 1). Its code will be
published with the preprint.

## 10b. Published numerical values (not used in the proof)

* Gandzha & Lukomsky, Proc. R. Soc. A 463 (2007) 1597: H/λ = 0.1410634839798 and
  c = 1.0922850485861 (units g = 1, k = 1), as quoted by Lushnikov, Dyachenko & Silantyev, Proc. R.
  Soc. A 473 (2017) 20170198 (arXiv:1703.06343), who give their own fit 0.141063483977 ± 10⁻¹¹ and
  c_lim = 1.0922850485861 ± 5·10⁻¹³.
* Korotkevich, Lushnikov, Semenova & Dyachenko, Stud. Appl. Math. 150 (2023) 119–134
  (arXiv:2206.00725) state H_max/Λ = 0.141063483980 ± 10⁻¹², citing Dyachenko–Lushnikov–Korotkevich
  2016 and Lushnikov–Dyachenko–Silantyev 2017 and the website stokeswave.org (the value is not in those two papers); Korotkevich & Prokofiev, JETP Lett. 123 (2026) 177–182
  repeat that value. Deconinck, Dyachenko, Lushnikov & Semenova (arXiv:2211.05473) quote 0.14106348398…
* Gandzha–Lukomsky's 0.1410634839798, the value 0.141063483980 ± 10⁻¹² of Korotkevich et al. and the
  0.14106348398… of Deconinck et al. and of the problem lie inside our certified interval; the centre
  0.141063483977 of Lushnikov–Dyachenko–Silantyev lies 6.6·10⁻¹³ below it, which is consistent with
  their stated error ±10⁻¹¹. The only earlier bounds for H/λ known to the author are those of
  Fraenkel & Harwin (Eur. J. Appl. Math. 21 (2010) 137–163, (7.14), p. 161): H/λ ∈ [0.14060, 0.14150],
  width 9·10⁻⁴; their Table 4 gives [0.1405993849, 0.1415016753] when rounded outward. Their estimates use
  numerical integration of explicit functions, and the table entries come from Gaussian quadrature with an
  error of at most 10⁻⁵ (possibly 2·10⁻⁵) estimated by checks (Appendix A, p. 163). This enclosure is
  2·10⁸ times narrower, every estimate checked in interval arithmetic; its width 4.6·10⁻¹² is of the
  order of the stated numerical accuracy (10⁻¹¹–10⁻¹²).

## 10c. Related work

* Fraenkel (Arch. Ration. Mech. Anal. 183 (2007) 187–214) constructs a solution of a variant of the
  limiting Nekrasov equation by a contraction in L²(0, π) for u = sin ϕ/∫₀ˢ sin ϕ (his (2.4); the unknown
  f of §3 here) around an explicit approximation, with |ϕ − ϕ_b| ≤ 0.018 s^{1/2}(1 − s/π)^{1/2}
  (Theorem 6.1); his results depend on numerical evaluation and integration of explicit functions, done
  on a TI-92 calculator (p. 188), and he gives no bound for H/λ. Fraenkel and Harwin (Eur. J. Appl.
  Math. 21 (2010) 137–163) reduce the error bound to 0.00151 s^{1/2}(1 − s/π)^{1/2} ((4.6)), prove local
  uniqueness for a variant of the equation, and tabulate bounds for the free surface (Tables 3–4), from
  which H/λ ∈ [0.14060, 0.14150] ((7.14)). Fraenkel (Eur. J. Appl. Math. 21 (2010) 165–180) bounds the
  first two crest coefficients, −0.2144 < C₁ < −0.2131 and 0.0060 < C₂ < 0.0062 ((5.7)); the approximation
  of §4 here has C₁ = −0.21377 and C₂ = 0.00613 (not used in the proof).
* Murashige and Oishi (Numer. Algorithms 37 (2004) 301–310; Computing 75 (2005) 15–25) verified
  solutions of Nekrasov's equation for finite μ (waves below the extreme one) with interval
  arithmetic in periodic Sobolev spaces, by Schauder's fixed-point theorem.
* Kobayashi proved uniqueness for finite μ ∈ (3, 170] with controlled rounding (Japan J. Indust.
  Appl. Math. 21 (2004) 181–218, as cited by Kuznetsov) and global uniqueness of the extreme wave
  (2010, §9). That paper also verifies the profile bound |θ − θ_a| < 0.01 (p. 673); it computes
  neither H/λ nor c, and its free surface is assumed single-valued with one peak and one trough per
  period (p. 648), which Lemma 5 proves for our solution. The high-precision values of §10b are
  numerical, not proofs.

Apart from the bounds of Fraenkel & Harwin (§10b), whose table entries come from quadrature with an
estimated error, none of these works gives an enclosure of H/λ. What this text adds: a rigorous
enclosure of H/λ of width 4.6·10⁻¹²; a contraction in the weighted norm sup s^{3/4}|φ| (Fraenkel 2007:
L²(0, π)) for Fraenkel's unknown f = sin θ / ∫₀ˢ sin θ around an approximation with the crest powers
built in, with the constants of §11; program checks of the positivity near π and of the univalence
of the conformal map; and an open re-check of Kobayashi's uniqueness criterion inside the submitted
program (§9b).

## 11. Constants of the run

| quantity | value |
|---|---|
| κ | 0.488981415055486 (enclosed to 5·10⁻¹⁵) |
| sup\|R\| on (0, π] | ≤ 3.09·10⁻¹³ (\|∫₀ˢ R\| ≤ 1.1·10⁻¹⁴) |
| δ = ‖Ψ(f̄) − f̄‖ | ≤ 2.108·10⁻¹² |
| N_loc, M_ℓ | 0.5842140, 1.6568543 |
| D (cells / s ≤ 10⁻⁶) | ≤ 0.712666 / ≤ 0.584268 |
| γ₁, γ₂, S, γ_E | ≥ 0.22926, ≤ 0.65, ≤ 0.500000001, ≥ 0.11210 |
| C₂ | 77.86 |
| r | ≤ 7.3346·10⁻¹² (uniqueness checked up to 10⁻³) |
| Θ ≥ sup\|θ\|, w range, κ₀ | ≤ 0.523598775694, ⊂ [−0.490967, −0.080521], ≥ 0.745001 |
| sup G/g (uniqueness re-check, §9b) | ≤ 0.968820 (k = 12/12 power steps, the same on every machine) |
| H/λ | [0.141063483977656, 0.141063483982218] |

## 12. References

(Journal data checked against Crossref unless marked otherwise.)

* A. I. Nekrasov, On steady waves, Izv. Ivanovo-Voznesensk. Politekhn. Inst. 3 (1921) — bibliographic data not verified.
* J. F. Toland, On the existence of a wave of greatest height and Stokes's conjecture, Proc. R. Soc.
  Lond. A 363 (1978) 469–485, doi:10.1098/rspa.1978.0178; Stokes waves, Topol. Methods Nonlinear
  Anal. 7 (1996) 1–48.
* C. J. Amick, L. E. Fraenkel, J. F. Toland, On the Stokes conjecture for the wave of extreme form,
  Acta Math. 148 (1982) 193–214, doi:10.1007/BF02392728.
* P. I. Plotnikov, A proof of the Stokes conjecture in the theory of surface waves, Stud. Appl. Math.
  108 (2002) 217–244, doi:10.1111/1467-9590.01408 (translation of Dinamika Sploshn. Sredy 57 (1982);
  bibliographic data of the 1982 original not verified).
* C. J. Amick, L. E. Fraenkel, On the behavior near the crest of waves of extreme form, Trans. Amer.
  Math. Soc. 299 (1987) 273–298, doi:10.1090/S0002-9947-1987-0869412-4.
* M. A. Grant, The singularity at the crest of a finite amplitude progressive Stokes wave, J. Fluid
  Mech. 59 (1973) 257–262, doi:10.1017/S0022112073001552.
* L. E. Fraenkel, A constructive existence proof for the extreme Stokes wave, Arch. Ration. Mech.
  Anal. 183 (2007) 187–214, doi:10.1007/s00205-006-0003-y.
* L. E. Fraenkel, P. J. Harwin, On the local uniqueness and the profile of the extreme Stokes wave,
  Eur. J. Appl. Math. 21 (2010) 137–163, doi:10.1017/S0956792509990209.
* L. E. Fraenkel, The behaviour near the crest of an extreme Stokes wave, Eur. J. Appl. Math. 21
  (2010) 165–180, doi:10.1017/S0956792509990192.
* M. Murashige, S. Oishi, Numerical verification of solutions of periodic integral equations with a
  singular kernel, Numer. Algorithms 37 (2004) 301–310, doi:10.1023/B:NUMA.0000049476.37729.99;
  Numerical verification of solutions of Nekrasov's integral equation, Computing 75 (2005) 15–25,
  doi:10.1007/s00607-004-0112-0 (reviews only).
* K. Kobayashi, Stokes極限波の一意性に対する数値的検証法 (A numerical verification method for the
  uniqueness of the Stokes extreme wave), RIMS Kôkyûroku 1441 (2005) 44–49 and 1483 (2006) 165–174
  (RIMS site); On the global uniqueness of Stokes' wave of extreme form, MHF Preprint
  Series 2007-8, Kyushu University (2007), https://hdl.handle.net/2324/4022; IMA J. Appl. Math.
  75 (2010) 647–675, doi:10.1093/imamat/hxq037 (the uniqueness result used; read).
* E. Varvaruca, Singularities of Bernoulli free boundaries, Commun. Partial Differ. Equ. 31 (2006)
  1451–1477 (cited by Kobayashi 2010 for θ(0+) = π/6; not read).
* H. Okamoto, M. Shōji, The Mathematical Theory of Permanent Progressive Water-Waves, World
  Scientific (2001) — bibliographic data not verified.
* N. Kuznetsov, A tale of two Nekrasov's integral equations, Water Waves 3 (2021) 399–427, doi:10.1007/s42286-021-00051-3; arXiv:2009.01754v2, §3.2.
* I. S. Gandzha, Yu. V. Lukomsky, On water waves with a corner at the crest, Proc. R.
  Soc. A 463 (2007) 1597–1614, doi:10.1098/rspa.2007.1840.
* P. M. Lushnikov, S. A. Dyachenko, D. A. Silantyev, New conformal mapping for adaptive resolving of
  the complex singularities of Stokes wave, Proc. R. Soc. A 473 (2017) 20170198,
  doi:10.1098/rspa.2017.0198.
* A. O. Korotkevich, P. M. Lushnikov, A. Semenova, S. A. Dyachenko, Superharmonic instability of
  Stokes waves, Stud. Appl. Math. 150 (2023) 119–134, doi:10.1111/sapm.12535.
* A. O. Korotkevich, A. O. Prokofiev, Fourth branch of instability of a Stokes wave and the
  dependence of the corresponding growth rate on nonlinearity, JETP Lett. 123 (2026) 177–182,
  doi:10.1134/S0021364025610103, arXiv:2511.16436.
* B. Deconinck, S. Dyachenko, P. Lushnikov, A. Semenova, arXiv:2211.05473 (numerical value).

## Acknowledgements / tools

The ideas and the approach are the author's. Assistants used: GigaChat 4 (main), Claude Code with
Claude Opus (code), Gemini (advice and literature search); all checks and claims are the author's
responsibility.
