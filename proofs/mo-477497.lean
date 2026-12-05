import OMAStatements.S_mo_477497
import Mathlib

open ComplexConjugate

lemma OMA.ne_of (p q : ℂ) (h : p * conj p = q * conj q) : ‖p‖ = ‖q‖ := by
  rw [Complex.mul_conj, Complex.mul_conj] at h
  have h2 : Complex.normSq p = Complex.normSq q := Complex.ofReal_injective h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

lemma OMA.eq_of (o u : ℂ) (h : ‖o‖ = ‖o - u‖) : o * conj u + conj o * u = u * conj u := by
  have h2 : o * conj o = (o - u) * conj (o - u) := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]
  rw [map_sub] at h2
  linear_combination h2

lemma OMA.cu (o u w : ℂ) (hne : u * conj w - conj u * w ≠ 0) (h1 : ‖o‖ = ‖o - u‖)
    (h2 : ‖o‖ = ‖o - w‖) : o = u * w * (conj w - conj u) / (u * conj w - conj u * w) := by
  have e1 := OMA.eq_of o u h1
  have e2 := OMA.eq_of o w h2
  rw [eq_div_iff hne]
  linear_combination u * e2 - w * e1

lemma OMA.ind (x y : ℝ) (a d : ℂ) (hΔ : a * conj d - conj a * d ≠ 0)
    (h : (x : ℂ) * a + (y : ℂ) * d = 0) : x = 0 ∧ y = 0 := by
  have h' : (x : ℂ) * conj a + (y : ℂ) * conj d = 0 := by
    have h3 := congrArg (starRingEnd ℂ) h
    simpa only [map_add, map_mul, Complex.conj_ofReal, map_zero] using h3
  have hx : (x : ℂ) * (a * conj d - conj a * d) = 0 := by
    linear_combination (conj d) * h - d * h'
  have hy : (y : ℂ) * (a * conj d - conj a * d) = 0 := by
    linear_combination a * h' - (conj a) * h
  constructor
  · rcases mul_eq_zero.mp hx with h4 | h4
    · exact_mod_cast h4
    · exact absurd h4 hΔ
  · rcases mul_eq_zero.mp hy with h4 | h4
    · exact_mod_cast h4
    · exact absurd h4 hΔ

lemma OMA.nd (φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) (P Q S : EuclideanSpace ℝ (Fin 2))
    (h : AffineIndependent ℝ ![P, Q, S]) :
    (φ Q - φ P) * conj (φ S - φ P) - conj (φ Q - φ P) * (φ S - φ P) ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set] at h
  intro h0
  apply h
  by_cases hu : φ Q - φ P = 0
  · have hQP : Q = P := φ.injective (sub_eq_zero.mp hu)
    subst hQP
    simp [collinear_pair]
  · have hr : conj ((φ S - φ P) / (φ Q - φ P)) = (φ S - φ P) / (φ Q - φ P) := by
      rw [map_div₀]
      have hu' : conj (φ Q - φ P) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hu
      rw [div_eq_div_iff hu' hu]
      linear_combination h0
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hr
    have hS : S = AffineMap.lineMap P Q r := by
      apply φ.injective
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
        Complex.real_smul]
      have h5 : φ S - φ P = r * (φ Q - φ P) := by
        rw [← hr]; field_simp
      linear_combination h5
    have hmem : S ∈ line[ℝ, P, Q] := hS ▸ AffineMap.lineMap_mem_affineSpan_pair r P Q
    have h6 := collinear_insert_of_mem_affineSpan_pair hmem
    convert h6 using 1
    ext x; simp; tauto

lemma OMA.line_of (φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) (P Q S : EuclideanSpace ℝ (Fin 2))
    (h : S ∈ line[ℝ, P, Q]) : ∃ s : ℝ, φ S = φ P + (s : ℂ) * (φ Q - φ P) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨r, rfl⟩ := h
  refine ⟨r, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
    Complex.real_smul]
  ring

lemma OMA.dist_of (φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q = ‖φ P - φ Q‖ := by
  rw [← φ.dist_map, dist_eq_norm]

def OMA.O1n (a b d c p q : ℂ) : ℂ := a * d * (c - b) * (p - q) * (a * c - b * d)
def OMA.O2n (a b d c p q : ℂ) : ℂ := a * d * (q * c - p * b) * (p - q) * (a * c - b * d)
def OMA.Fn (a b d c p q : ℂ) : ℂ := (p * (1 - q) * a + q * (p - 1) * d) * (a * c - b * d) ^ 2
def OMA.O3n (a b d c p q : ℂ) : ℂ :=
  (p * (1 - q) * a + q * (p - 1) * d) * (a * c - b * d) ^ 2
    + (p - 1) * (a - d) * (p * a - q * d) * b * (a * c - b * d)
def OMA.O4n (a b d c p q : ℂ) : ℂ :=
  (p * (1 - q) * a + q * (p - 1) * d) * (a * c - b * d) ^ 2
    + (q - 1) * (a - d) * (p * a - q * d) * c * (a * c - b * d)
def OMA.Zn (a b d c p q : ℂ) : ℂ :=
  a * d * ((b - c) ^ 2 * (p * a - q * d) - (a - d) * (p * b - q * c) ^ 2)

lemma OMA.poly2 (a b d c p q : ℂ) :
    (OMA.Zn a b d c p q - OMA.O2n a b d c p q) * (OMA.Zn b a c d p q - OMA.O2n b a c d p q)
      = (OMA.Zn a b d c p q - OMA.O1n a b d c p q) * (OMA.Zn b a c d p q - OMA.O1n b a c d p q) := by
  simp only [OMA.Zn, OMA.O1n, OMA.O2n]; ring

lemma OMA.poly3 (a b d c p q : ℂ) :
    (OMA.Zn a b d c p q - OMA.O3n a b d c p q) * (OMA.Zn b a c d p q - OMA.O3n b a c d p q)
      = (OMA.Zn a b d c p q - OMA.O1n a b d c p q) * (OMA.Zn b a c d p q - OMA.O1n b a c d p q) := by
  simp only [OMA.Zn, OMA.O1n, OMA.O3n]; ring

lemma OMA.poly4 (a b d c p q : ℂ) :
    (OMA.Zn a b d c p q - OMA.O4n a b d c p q) * (OMA.Zn b a c d p q - OMA.O4n b a c d p q)
      = (OMA.Zn a b d c p q - OMA.O1n a b d c p q) * (OMA.Zn b a c d p q - OMA.O1n b a c d p q) := by
  simp only [OMA.Zn, OMA.O1n, OMA.O4n]; ring

lemma OMA.poly5 (a b d c p q : ℂ) :
    (OMA.O1n a b d c p q + OMA.O2n a b d c p q - OMA.Zn a b d c p q)
        * (OMA.O1n b a c d p q + OMA.O2n b a c d p q - OMA.Zn b a c d p q)
      = (OMA.Zn a b d c p q - OMA.O1n a b d c p q) * (OMA.Zn b a c d p q - OMA.O1n b a c d p q) := by
  simp only [OMA.Zn, OMA.O1n, OMA.O2n]; ring

lemma OMA.poly6 (a b d c p q : ℂ) :
    (OMA.O3n a b d c p q + OMA.O4n a b d c p q - OMA.Zn a b d c p q - OMA.Fn a b d c p q)
        * (OMA.O3n b a c d p q + OMA.O4n b a c d p q - OMA.Zn b a c d p q - OMA.Fn b a c d p q)
      = (OMA.Zn a b d c p q - OMA.O1n a b d c p q) * (OMA.Zn b a c d p q - OMA.O1n b a c d p q) := by
  simp only [OMA.Zn, OMA.O1n, OMA.O3n, OMA.O4n, OMA.Fn]; ring

lemma OMA.conjZ (a d : ℂ) (β γ : ℝ) :
    conj (OMA.Zn a (conj a) d (conj d) β γ) = OMA.Zn (conj a) a (conj d) d β γ := by
  simp only [OMA.Zn, map_sub, map_mul, map_pow, Complex.conj_ofReal,
    Complex.conj_conj]

lemma OMA.conj1 (a d : ℂ) (β γ : ℝ) :
    conj (OMA.O1n a (conj a) d (conj d) β γ) = OMA.O1n (conj a) a (conj d) d β γ := by
  simp only [OMA.O1n, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]

lemma OMA.conj2 (a d : ℂ) (β γ : ℝ) :
    conj (OMA.O2n a (conj a) d (conj d) β γ) = OMA.O2n (conj a) a (conj d) d β γ := by
  simp only [OMA.O2n, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]

lemma OMA.conj3 (a d : ℂ) (β γ : ℝ) :
    conj (OMA.O3n a (conj a) d (conj d) β γ) = OMA.O3n (conj a) a (conj d) d β γ := by
  simp only [OMA.O3n, map_sub, map_mul, map_add, map_pow, map_one, Complex.conj_ofReal,
    Complex.conj_conj]

lemma OMA.conj4 (a d : ℂ) (β γ : ℝ) :
    conj (OMA.O4n a (conj a) d (conj d) β γ) = OMA.O4n (conj a) a (conj d) d β γ := by
  simp only [OMA.O4n, map_sub, map_mul, map_add, map_pow, map_one, Complex.conj_ofReal,
    Complex.conj_conj]

lemma OMA.conjF (a d : ℂ) (β γ : ℝ) :
    conj (OMA.Fn a (conj a) d (conj d) β γ) = OMA.Fn (conj a) a (conj d) d β γ := by
  simp only [OMA.Fn, map_sub, map_mul, map_add, map_pow, map_one, Complex.conj_ofReal,
    Complex.conj_conj]

lemma OMA.nrm (N M N' M' D0 : ℂ) (hN : conj N = N') (hM : conj M = M') (h : N * N' = M * M') :
    ‖N / D0‖ = ‖M / D0‖ := by
  rw [norm_div, norm_div, OMA.ne_of N M (by rw [hN, hM]; exact h)]

lemma OMA.eq_norm (X Y : ℂ) (h : X = Y) : ‖X‖ = ‖Y‖ := by rw [h]

lemma OMA.neg_norm (X Y : ℂ) (h : X = -Y) : ‖X‖ = ‖Y‖ := by rw [h, norm_neg]

theorem OMA.core (a d f o1 o2 o3 o4 D0 : ℂ) (β γ : ℝ)
    (h1 : o1 = OMA.O1n a (conj a) d (conj d) β γ / D0)
    (h2 : o2 = OMA.O2n a (conj a) d (conj d) β γ / D0)
    (h3 : o3 = OMA.O3n a (conj a) d (conj d) β γ / D0)
    (h4 : o4 = OMA.O4n a (conj a) d (conj d) β γ / D0)
    (hf : f = OMA.Fn a (conj a) d (conj d) β γ / D0) :
    ∃ x y z : ℂ, ∃ R : ℝ, ‖x‖ = R ∧ ‖x - o1‖ = R ∧ ‖x - o2‖ = R ∧ ‖y - f‖ = R ∧ ‖y - o3‖ = R ∧
      ‖y - o4‖ = R ∧ ‖z - o1‖ = R ∧ ‖z - o2‖ = R ∧ ‖z - o3‖ = R ∧ ‖z - o4‖ = R := by
  have cZ := OMA.conjZ a d β γ
  have c1 := OMA.conj1 a d β γ
  have c2 := OMA.conj2 a d β γ
  have c3 := OMA.conj3 a d β γ
  have c4 := OMA.conj4 a d β γ
  have cF := OMA.conjF a d β γ
  have e2 := OMA.nrm _ _ _ _ D0 (by rw [map_sub, cZ, c2]) (by rw [map_sub, cZ, c1])
    (OMA.poly2 a (conj a) d (conj d) β γ)
  have e3 := OMA.nrm _ _ _ _ D0 (by rw [map_sub, cZ, c3]) (by rw [map_sub, cZ, c1])
    (OMA.poly3 a (conj a) d (conj d) β γ)
  have e4 := OMA.nrm _ _ _ _ D0 (by rw [map_sub, cZ, c4]) (by rw [map_sub, cZ, c1])
    (OMA.poly4 a (conj a) d (conj d) β γ)
  have e5 := OMA.nrm _ _ _ _ D0 (by rw [map_sub, map_add, c1, c2, cZ]) (by rw [map_sub, cZ, c1])
    (OMA.poly5 a (conj a) d (conj d) β γ)
  have e6 := OMA.nrm _ _ _ _ D0 (by rw [map_sub, map_sub, map_add, c3, c4, cZ, cF])
    (by rw [map_sub, cZ, c1]) (OMA.poly6 a (conj a) d (conj d) β γ)
  subst h1 h2 h3 h4 hf
  refine ⟨OMA.O1n a (conj a) d (conj d) β γ / D0 + OMA.O2n a (conj a) d (conj d) β γ / D0
      - OMA.Zn a (conj a) d (conj d) β γ / D0,
    OMA.O3n a (conj a) d (conj d) β γ / D0 + OMA.O4n a (conj a) d (conj d) β γ / D0
      - OMA.Zn a (conj a) d (conj d) β γ / D0,
    OMA.Zn a (conj a) d (conj d) β γ / D0,
    ‖(OMA.Zn a (conj a) d (conj d) β γ - OMA.O1n a (conj a) d (conj d) β γ) / D0‖,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (OMA.eq_norm _ _ ?_).trans e5
    ring
  · refine (OMA.neg_norm _ _ ?_).trans e2
    ring
  · refine OMA.neg_norm _ _ ?_
    ring
  · refine (OMA.eq_norm _ _ ?_).trans e6
    ring
  · refine (OMA.neg_norm _ _ ?_).trans e4
    ring
  · refine (OMA.neg_norm _ _ ?_).trans e3
    ring
  · refine OMA.eq_norm _ _ ?_
    ring
  · refine (OMA.eq_norm _ _ ?_).trans e2
    ring
  · refine (OMA.eq_norm _ _ ?_).trans e3
    ring
  · refine (OMA.eq_norm _ _ ?_).trans e4
    ring

theorem OMA.mid1 (a d f o1 o2 o3 o4 : ℂ) (β γ p q : ℝ)
    (hF1 : f = a + (p : ℂ) * (d - a))
    (hF2 : f = (β : ℂ) * a + (q : ℂ) * ((γ : ℂ) * d - (β : ℂ) * a))
    (n1 : a * conj d - conj a * d ≠ 0)
    (n2 : ((β : ℂ) * a) * conj ((γ : ℂ) * d) - conj ((β : ℂ) * a) * ((γ : ℂ) * d) ≠ 0)
    (n3 : (a - f) * conj ((β : ℂ) * a - f) - conj (a - f) * ((β : ℂ) * a - f) ≠ 0)
    (n4 : ((γ : ℂ) * d - f) * conj (d - f) - conj ((γ : ℂ) * d - f) * (d - f) ≠ 0)
    (c1 : ‖o1‖ = ‖o1 - a‖) (c1' : ‖o1‖ = ‖o1 - d‖)
    (c2 : ‖o2‖ = ‖o2 - (β : ℂ) * a‖) (c2' : ‖o2‖ = ‖o2 - (γ : ℂ) * d‖)
    (c3 : ‖o3 - f‖ = ‖o3 - a‖) (c3' : ‖o3 - f‖ = ‖o3 - (β : ℂ) * a‖)
    (c4 : ‖o4 - f‖ = ‖o4 - (γ : ℂ) * d‖) (c4' : ‖o4 - f‖ = ‖o4 - d‖) :
    ∃ x y z : ℂ, ∃ R : ℝ, ‖x‖ = R ∧ ‖x - o1‖ = R ∧ ‖x - o2‖ = R ∧ ‖y - f‖ = R ∧ ‖y - o3‖ = R ∧
      ‖y - o4‖ = R ∧ ‖z - o1‖ = R ∧ ‖z - o2‖ = R ∧ ‖z - o3‖ = R ∧ ‖z - o4‖ = R := by
  have hβ1 : β ≠ 1 := by
    rintro rfl; apply n3; simp only [Complex.ofReal_one, one_mul]; ring
  have hlin : ((1 - p - β + q * β : ℝ) : ℂ) * a + ((p - q * γ : ℝ) : ℂ) * d = 0 := by
    push_cast; linear_combination hF2 - hF1
  obtain ⟨hx, hy⟩ := OMA.ind _ _ a d n1 hlin
  have hβγ : β ≠ γ := by
    rintro rfl
    apply hβ1
    linarith
  have hq : q * (β - γ) = β - 1 := by linear_combination hx + hy
  have hx' : (1 : ℂ) - p - β + q * β = 0 := by exact_mod_cast hx
  have hy' : (p : ℂ) - q * γ = 0 := by exact_mod_cast hy
  have hq' : (q : ℂ) * ((β : ℂ) - γ) = β - 1 := by exact_mod_cast hq
  have hne : (β : ℂ) - γ ≠ 0 := by
    intro h0; apply hβγ; exact_mod_cast sub_eq_zero.mp h0
  have hD0 : ((β : ℂ) - γ) * (a * conj d - conj a * d) ^ 2 ≠ 0 :=
    mul_ne_zero hne (pow_ne_zero 2 n1)
  have hfe : f * ((β : ℂ) - γ) = β * (1 - γ) * a + γ * (β - 1) * d := by
    linear_combination ((β : ℂ) - γ) * hF1 + ((β : ℂ) - γ) * (d - a) * hy' + γ * (d - a) * hq'
  -- circumcentre of the triangle 0, a, d
  have k1 := (eq_div_iff n1).mp (OMA.cu o1 a d n1 c1 c1')
  -- circumcentre of the triangle 0, β a, γ d
  have k2 := OMA.cu o2 _ _ n2 c2 c2'
  simp only [map_mul, Complex.conj_ofReal] at k2 n2
  have k2b : (β : ℂ) * a * ((γ : ℂ) * d) * ((γ : ℂ) * conj d - (β : ℂ) * conj a)
        / ((β : ℂ) * a * ((γ : ℂ) * conj d) - (β : ℂ) * conj a * ((γ : ℂ) * d))
      = a * d * ((γ : ℂ) * conj d - (β : ℂ) * conj a) / (a * conj d - conj a * d) := by
    rw [div_eq_div_iff n2 n1]; ring
  have k2' := (eq_div_iff n1).mp (k2.trans k2b)
  -- circumcentre of the triangle f, a, β a
  have hU3 : a - f = (q : ℂ) * γ * (a - d) := by linear_combination -hF1 + (a - d) * hy'
  have hW3 : (β : ℂ) * a - f = (q : ℂ) * ((β : ℂ) * a - (γ : ℂ) * d) := by
    linear_combination -hF2
  rw [hU3, hW3] at n3
  have k3 := OMA.cu (o3 - f) _ _ n3
    (by rw [← hU3, sub_sub_sub_cancel_right]; exact c3)
    (by rw [← hW3, sub_sub_sub_cancel_right]; exact c3')
  simp only [map_mul, map_sub, Complex.conj_ofReal] at k3 n3
  have k3b : (q : ℂ) * γ * (a - d) * ((q : ℂ) * ((β : ℂ) * a - (γ : ℂ) * d))
        * ((q : ℂ) * ((β : ℂ) * conj a - (γ : ℂ) * conj d) - (q : ℂ) * γ * (conj a - conj d))
        / ((q : ℂ) * γ * (a - d) * ((q : ℂ) * ((β : ℂ) * conj a - (γ : ℂ) * conj d))
          - (q : ℂ) * γ * (conj a - conj d) * ((q : ℂ) * ((β : ℂ) * a - (γ : ℂ) * d)))
      = (q : ℂ) * (a - d) * ((β : ℂ) * a - (γ : ℂ) * d) * conj a / (a * conj d - conj a * d) := by
    rw [div_eq_div_iff n3 n1]; ring
  have k3' := (eq_div_iff n1).mp (k3.trans k3b)
  -- circumcentre of the triangle f, γ d, d
  have hU4 : (γ : ℂ) * d - f = (1 - (q : ℂ)) * ((γ : ℂ) * d - (β : ℂ) * a) := by
    linear_combination -hF2
  have hW4 : d - f = (β : ℂ) * (1 - (q : ℂ)) * (d - a) := by
    linear_combination -hF1 + (d - a) * hx'
  rw [hU4, hW4] at n4
  have k4 := OMA.cu (o4 - f) _ _ n4
    (by rw [← hU4, sub_sub_sub_cancel_right]; exact c4)
    (by rw [← hW4, sub_sub_sub_cancel_right]; exact c4')
  simp only [map_mul, map_sub, map_one, Complex.conj_ofReal] at k4 n4
  have k4b : (1 - (q : ℂ)) * ((γ : ℂ) * d - (β : ℂ) * a) * ((β : ℂ) * (1 - (q : ℂ)) * (d - a))
        * ((β : ℂ) * (1 - (q : ℂ)) * (conj d - conj a)
          - (1 - (q : ℂ)) * ((γ : ℂ) * conj d - (β : ℂ) * conj a))
        / ((1 - (q : ℂ)) * ((γ : ℂ) * d - (β : ℂ) * a)
            * ((β : ℂ) * (1 - (q : ℂ)) * (conj d - conj a))
          - (1 - (q : ℂ)) * ((γ : ℂ) * conj d - (β : ℂ) * conj a)
            * ((β : ℂ) * (1 - (q : ℂ)) * (d - a)))
      = ((q : ℂ) - 1) * (a - d) * ((β : ℂ) * a - (γ : ℂ) * d) * conj d
          / (a * conj d - conj a * d) := by
    rw [div_eq_div_iff n4 n1]; ring
  have k4' := (eq_div_iff n1).mp (k4.trans k4b)
  refine OMA.core a d f o1 o2 o3 o4 (((β : ℂ) - γ) * (a * conj d - conj a * d) ^ 2) β γ
    ?_ ?_ ?_ ?_ ?_
  · rw [eq_div_iff hD0]; simp only [OMA.O1n]
    linear_combination ((β : ℂ) - γ) * (a * conj d - conj a * d) * k1
  · rw [eq_div_iff hD0]; simp only [OMA.O2n]
    linear_combination ((β : ℂ) - γ) * (a * conj d - conj a * d) * k2'
  · rw [eq_div_iff hD0]; simp only [OMA.O3n]
    linear_combination ((β : ℂ) - γ) * (a * conj d - conj a * d) * k3'
      + (a * conj d - conj a * d) ^ 2 * hfe
      + (a - d) * ((β : ℂ) * a - (γ : ℂ) * d) * conj a * (a * conj d - conj a * d) * hq'
  · rw [eq_div_iff hD0]; simp only [OMA.O4n]
    linear_combination ((β : ℂ) - γ) * (a * conj d - conj a * d) * k4'
      + (a * conj d - conj a * d) ^ 2 * hfe
      + (a - d) * ((β : ℂ) * a - (γ : ℂ) * d) * conj d * (a * conj d - conj a * d) * hq'
  · rw [eq_div_iff hD0]; simp only [OMA.Fn]
    linear_combination (a * conj d - conj a * d) ^ 2 * hfe

theorem OMA.mid0 (a d B C f o1 o2 o3 o4 : ℂ) (s s₂ p q : ℝ)
    (hE1 : 0 = a + (s : ℂ) * (B - a)) (hE2 : 0 = C + (s₂ : ℂ) * (d - C))
    (hF1 : f = a + (p : ℂ) * (d - a)) (hF2 : f = B + (q : ℂ) * (C - B))
    (n1 : a * conj d - conj a * d ≠ 0)
    (n2 : B * conj C - conj B * C ≠ 0)
    (n3 : (a - f) * conj (B - f) - conj (a - f) * (B - f) ≠ 0)
    (n4 : (C - f) * conj (d - f) - conj (C - f) * (d - f) ≠ 0)
    (c1 : ‖o1‖ = ‖o1 - a‖) (c1' : ‖o1‖ = ‖o1 - d‖)
    (c2 : ‖o2‖ = ‖o2 - B‖) (c2' : ‖o2‖ = ‖o2 - C‖)
    (c3 : ‖o3 - f‖ = ‖o3 - a‖) (c3' : ‖o3 - f‖ = ‖o3 - B‖)
    (c4 : ‖o4 - f‖ = ‖o4 - C‖) (c4' : ‖o4 - f‖ = ‖o4 - d‖) :
    ∃ x y z : ℂ, ∃ R : ℝ, ‖x‖ = R ∧ ‖x - o1‖ = R ∧ ‖x - o2‖ = R ∧ ‖y - f‖ = R ∧ ‖y - o3‖ = R ∧
      ‖y - o4‖ = R ∧ ‖z - o1‖ = R ∧ ‖z - o2‖ = R ∧ ‖z - o3‖ = R ∧ ‖z - o4‖ = R := by
  have hs : (s : ℂ) ≠ 0 := by
    intro h0
    apply n1
    have ha : a = 0 := by
      rw [h0] at hE1; linear_combination -hE1
    rw [ha]; simp
  have hs2 : (1 : ℂ) - s₂ ≠ 0 := by
    intro h0
    apply n1
    have hd : d = 0 := by
      linear_combination -hE2 + (d - C) * h0
    rw [hd]; simp
  have hB : B = (((s - 1) / s : ℝ) : ℂ) * a := by
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hs]
    linear_combination -hE1
  have hC : C = ((-s₂ / (1 - s₂) : ℝ) : ℂ) * d := by
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hs2]
    linear_combination -hE2
  subst hB hC
  exact OMA.mid1 a d f o1 o2 o3 o4 _ _ p q hF1 hF2 n1 n2 n3 n4 c1 c1' c2 c2' c3 c3' c4 c4'

theorem OMA.solution : type_of% @OMA.S_mo_477497.main := by
  intro A B C D E F O₁ O₂ O₃ O₄ hEAB hECD hFAD hFBC i1 i2 i3 i4 ⟨d1, d1'⟩ ⟨d2, d2'⟩ ⟨d3, d3'⟩
    ⟨d4, d4'⟩
  obtain ⟨φ, -⟩ : ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ, True :=
    ⟨Complex.orthonormalBasisOneI.repr.symm, trivial⟩
  obtain ⟨s, hs⟩ := OMA.line_of φ A B E hEAB
  obtain ⟨s₂, hs₂⟩ := OMA.line_of φ C D E hECD
  obtain ⟨p, hp⟩ := OMA.line_of φ A D F hFAD
  obtain ⟨q, hq⟩ := OMA.line_of φ B C F hFBC
  have n1 := OMA.nd φ E A D i1
  have n2 := OMA.nd φ E B C i2
  have n3 := OMA.nd φ F A B i3
  have n4 := OMA.nd φ F C D i4
  simp only [OMA.dist_of φ] at d1 d1' d2 d2' d3 d3' d4 d4'
  obtain ⟨x, y, z, R, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ :=
    OMA.mid0 (φ A - φ E) (φ D - φ E) (φ B - φ E) (φ C - φ E) (φ F - φ E) (φ O₁ - φ E)
      (φ O₂ - φ E) (φ O₃ - φ E) (φ O₄ - φ E) s s₂ p q
      (by linear_combination hs) (by linear_combination hs₂) (by linear_combination hp)
      (by linear_combination hq) n1 n2
      (by simpa only [sub_sub_sub_cancel_right] using n3)
      (by simpa only [sub_sub_sub_cancel_right] using n4)
      (by simpa only [sub_sub_sub_cancel_right] using d1)
      (by simpa only [sub_sub_sub_cancel_right] using d1')
      (by simpa only [sub_sub_sub_cancel_right] using d2)
      (by simpa only [sub_sub_sub_cancel_right] using d2')
      (by simpa only [sub_sub_sub_cancel_right] using d3)
      (by simpa only [sub_sub_sub_cancel_right] using d3')
      (by simpa only [sub_sub_sub_cancel_right] using d4)
      (by simpa only [sub_sub_sub_cancel_right] using d4')
  have key : ∀ (w : ℂ) (P : EuclideanSpace ℝ (Fin 2)),
      dist (φ.symm (w + φ E)) P = ‖w - (φ P - φ E)‖ := by
    intro w P
    rw [OMA.dist_of φ, φ.apply_symm_apply]
    congr 1; ring
  refine ⟨φ.symm (x + φ E), φ.symm (y + φ E), φ.symm (z + φ E), R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [key, sub_self, sub_zero]; exact g1
  · rw [key]; exact g2
  · rw [key]; exact g3
  · rw [key]; exact g4
  · rw [key]; exact g5
  · rw [key]; exact g6
  · rw [key]; exact g7
  · rw [key]; exact g8
  · rw [key]; exact g9
  · rw [key]; exact g10
