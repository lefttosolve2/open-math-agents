import OMAStatements.S_mo_480715

open OMA.S_mo_480715 MeasureTheory

namespace OMA.P_mo_480715

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

lemma swap {F : G → G → ℝ} (hc : Continuous (fun p : G × G => F p.1 p.2)) :
    (∫ x, (∫ y, F x y ∂μ) ∂μ) = ∫ y, (∫ x, F x y ∂μ) ∂μ :=
  integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)

lemma invint (g : G → ℝ) (hg : Continuous g) :
    (∫ x, g x⁻¹ ∂μ) = ∫ x, g x ∂μ := by
  have hv (y : G) : (∫ x, g (x⁻¹ * y) ∂μ) = ∫ x, g x⁻¹ ∂μ := by
    rw [← integral_mul_left_eq_self (fun x => g (x⁻¹ * y)) y]
    simp
  have hw (x : G) : (∫ y, g (x⁻¹ * y) ∂μ) = ∫ y, g y ∂μ :=
    integral_mul_left_eq_self g x⁻¹
  have hh := swap μ (F := fun x y => g (x⁻¹ * y)) (by fun_prop)
  simp_rw [hv, hw, integral_const, probReal_univ, one_smul] at hh
  exact hh.symm

lemma cint {F : G → G → ℝ} (hc : Continuous (fun p : G × G => F p.1 p.2)) :
    Continuous (fun x => ∫ y, F x y ∂μ) := by
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (μ := μ) (k := Set.univ)
    isCompact_univ hc.continuousOn (by simp)

lemma zero_point {D : G → ℝ} (hc : Continuous D)
    (hz : (∫ x, D x ^ 2 ∂μ) = 0) : ∀ x, D x = 0 := by
  intro x
  by_contra hn
  have hp := (hc.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := μ) (HasCompactSupport.of_compactSpace _) (fun y => sq_nonneg (D y))
    (pow_ne_zero 2 hn)
  change 0 < ∫ x, D x ^ 2 ∂μ at hp
  linarith

lemma normal (f : ContinuousMap G ℝ) (hf : ∀ a b, f (a*b) = f (b*a))
    (D : G → ℝ) (hc : Continuous D)
    (H : ∀ b : G, (∫ x, D x * f (x⁻¹*b) ∂μ) = 0) :
    ∀ b : G, (∫ x, D x * f (b⁻¹*x) ∂μ) = 0 := by
  let S (b : G) := ∫ x, D x * f (b⁻¹*x) ∂μ
  have hs : Continuous S := cint μ (by fun_prop)
  have ker (x z : G) : (∫ y, f (y⁻¹*x) * f (y⁻¹*z) ∂μ) =
      ∫ y, f (x⁻¹*y) * f (z⁻¹*y) ∂μ := by
    rw [← integral_mul_left_eq_self (fun y => f (y⁻¹*x) * f (y⁻¹*z)) x,
      ← integral_mul_left_eq_self (fun y => f (x⁻¹*y) * f (z⁻¹*y)) z]
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    have hI := invint μ (fun y => f y * f (y * (x⁻¹*z))) (by fun_prop)
    rw [hI]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [← mul_assoc x⁻¹ z y, hf y (x⁻¹*z), mul_comm]
  have ht (z : G) : (∫ y, S y * f (y⁻¹*z) ∂μ) = 0 := by
    calc
      _ = ∫ y, (∫ x, D x * (f (y⁻¹*x) * f (y⁻¹*z)) ∂μ) ∂μ := by
        congr 1 with y
        simp_rw [← mul_assoc, integral_mul_const, S]
      _ = ∫ x, (∫ y, D x * (f (y⁻¹*x) * f (y⁻¹*z)) ∂μ) ∂μ :=
        swap μ (by fun_prop)
      _ = ∫ x, (∫ y, D x * (f (x⁻¹*y) * f (z⁻¹*y)) ∂μ) ∂μ := by
        congr 1 with x
        simp_rw [integral_const_mul, ker]
      _ = ∫ y, (∫ x, D x * (f (x⁻¹*y) * f (z⁻¹*y)) ∂μ) ∂μ :=
        (swap μ (F := fun y x => D x * (f (x⁻¹*y) * f (z⁻¹*y))) (by fun_prop)).symm
      _ = 0 := by
        simp_rw [← mul_assoc, integral_mul_const, H, zero_mul, integral_zero]
  apply zero_point μ hs
  calc
    _ = ∫ y, (∫ x, D x * (S y * f (y⁻¹*x)) ∂μ) ∂μ := by
      congr 1 with y
      rw [pow_two]
      rw [show (fun x => D x * (S y * f (y⁻¹*x))) =
        (fun x => S y * (D x * f (y⁻¹*x))) by funext x; ring, integral_const_mul]
    _ = ∫ x, (∫ y, D x * (S y * f (y⁻¹*x)) ∂μ) ∂μ :=
      swap μ (by fun_prop)
    _ = 0 := by simp_rw [integral_const_mul, ht, mul_zero, integral_zero]

lemma contprod (f : ContinuousMap G ℝ) (B : List G) :
    Continuous (fun x => (B.map (fun b => f (b*x))).prod) := by
  induction B with
  | nil => exact continuous_const
  | cons b B ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (show Continuous (fun x => f (b*x)) by fun_prop).mul ih

lemma transprod (f : ContinuousMap G ℝ) (hf : ∀ a b, f (a*b) = f (b*a))
    (n : ℕ) (D : G → ℝ) (hc : Continuous D)
    (H : ∀ B : List G, B.length = n →
      (∫ x, D x * (B.map fun b => f (x⁻¹*b)).prod ∂μ) = 0) :
    ∀ B : List G, B.length = n →
      (∫ x, D x * (B.map fun b => f (b*x)).prod ∂μ) = 0 := by
  induction n generalizing D with
  | zero =>
    intro B hB
    have : B = [] := List.length_eq_zero_iff.mp hB
    subst B
    exact H [] rfl
  | succ n ih =>
    intro B hB
    cases B with
    | nil => simp at hB
    | cons b B =>
      have hlen : B.length = n := by simpa using hB
      have hh (a : G) := ih (fun x => D x * f (x⁻¹*a))
        (hc.mul (by fun_prop)) (fun C hC => by
          simpa [mul_assoc] using H (a::C) (by simp [hC])) B hlen
      have hn := normal μ f hf (fun x => D x * (B.map fun c => f (c*x)).prod)
        (hc.mul (contprod f B)) (fun a => by simpa [mul_assoc, mul_comm, mul_left_comm] using hh a) b⁻¹
      simpa [mul_assoc, mul_comm, mul_left_comm] using hn

lemma tailprod (f : ContinuousMap G ℝ) (B : List G) (x : G) :
    ((B.map fun b => (1,b)).map (fun ab => f (ab.1*x)*f (x⁻¹*ab.2))).prod =
      f x ^ B.length * (B.map fun b => f (x⁻¹*b)).prod := by
  induction B with
  | nil => simp
  | cons b B ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, one_mul, ih, pow_succ]
    ring

end OMA.P_mo_480715

open OMA.P_mo_480715

theorem OMA.solution : type_of% @OMA.S_mo_480715.main := by
  intro G _ _ _ _ _ _ _ μ _ _ k hk f h
  constructor
  · rintro ⟨hf, H⟩
    let n := k-2
    have kn : n+2 = k := by dsimp [n]; omega
    let R : List (G × G) := List.replicate n (1,1)
    have hh (a b d : G) : h (a*b*d) = h (b*a*d) := by
      have h1 := H ((a,b)::(1,d)::R) (by simp [R]; omega)
      have h2 := H ((1,b)::(a,d)::R) (by simp [R]; omega)
      simp [R, mul_assoc] at h1 h2 ⊢
      rw [← h1, ← h2]
      congr 1 with x
      ring
    have hc (a b c d : G) : h (a*b*c*d) = h ((a*c)*b*d) := by
      calc
        _ = h (c*(a*b)*d) := by rw [hh (a*b) c d]
        _ = _ := by simpa only [mul_assoc] using hh c a (b*d)
    have hm (a b x : G) :
        (f (a*x)*f (b*x) - f ((a*b)*x)*f x) * f x ^ n = 0 := by
      let D (x : G) := (f (a*x)*f (b*x) - f ((a*b)*x)*f x) * f x ^ n
      have hD : Continuous D := by dsimp [D]; fun_prop
      have H0 (B : List G) (hB : B.length = k) :
          (∫ x, D x * (B.map fun b => f (x⁻¹*b)).prod ∂μ) = 0 := by
        obtain ⟨p,C,rfl⟩ := List.exists_cons_of_ne_nil (show B ≠ [] by intro e; simp [e] at hB; omega)
        obtain ⟨q,C,rfl⟩ := List.exists_cons_of_ne_nil (show C ≠ [] by intro e; simp [e] at hB; omega)
        have hn : C.length = n := by simp at hB; omega
        have h1 := H ((a,p)::(b,q)::C.map (fun c => (1,c))) (by simp [hn]; omega)
        have h2 := H ((a*b,p)::(1,q)::C.map (fun c => (1,c))) (by simp [hn]; omega)
        have he : (∫ x, f (a*x)*f (x⁻¹*p)*(f (b*x)*f (x⁻¹*q)*(f x^n*(C.map fun c => f (x⁻¹*c)).prod)) ∂μ) =
          ∫ x, f ((a*b)*x)*f (x⁻¹*p)*(f x*f (x⁻¹*q)*(f x^n*(C.map fun c => f (x⁻¹*c)).prod)) ∂μ := by
          have harg :
              h ((((a,p)::(b,q)::C.map (fun c => (1,c))).map (fun ab => ab.1*ab.2)).prod) =
              h ((((a*b,p)::(1,q)::C.map (fun c => (1,c))).map (fun ab => ab.1*ab.2)).prod) := by
            simpa only [List.map_cons, List.prod_cons, List.map_map, Function.comp_def, one_mul, mul_assoc] using
              hc a p b (q * (C.map fun c => c).prod)
          simpa only [List.map_cons, List.prod_cons, one_mul, tailprod, hn] using
            h1.trans (harg.trans h2.symm)
        have cC : Continuous (fun x => (C.map fun c => f (x⁻¹*c)).prod) := by
          have heq : (fun x => (C.map fun c => f (x⁻¹*c)).prod) =
            (fun x => (C.map fun c => f (c*x⁻¹)).prod) := by funext x; simp_rw [hf x⁻¹]
          rw [heq]
          exact (contprod f C).comp continuous_inv
        rw [show (fun x => D x * (((p::q::C).map fun b => f (x⁻¹*b)).prod)) =
            (fun x => f (a*x)*f (x⁻¹*p)*(f (b*x)*f (x⁻¹*q)*(f x^n*(C.map fun c => f (x⁻¹*c)).prod)) -
            f ((a*b)*x)*f (x⁻¹*p)*(f x*f (x⁻¹*q)*(f x^n*(C.map fun c => f (x⁻¹*c)).prod))) by
              funext x; simp [D]; ring,
          integral_sub (by apply Continuous.integrable_of_hasCompactSupport; fun_prop; exact HasCompactSupport.of_compactSpace _)
            (by apply Continuous.integrable_of_hasCompactSupport; fun_prop; exact HasCompactSupport.of_compactSpace _), he, sub_self]
      have h1 := transprod μ f hf k D hD H0 (a::b::List.replicate n 1) (by simp; omega)
      have h2 := transprod μ f hf k D hD H0 ((a*b)::1::List.replicate n 1) (by simp; omega)
      simp [List.map_replicate] at h1 h2
      apply zero_point μ hD _ x
      rw [show (fun x => D x ^ 2) =
        (fun x => D x * (f (a*x)*(f (b*x)*f x^n)) - D x * (f ((a*b)*x)*(f x*f x^n))) by funext x; simp [D]; ring,
        integral_sub (by apply Continuous.integrable_of_hasCompactSupport; fun_prop; exact HasCompactSupport.of_compactSpace _)
          (by apply Continuous.integrable_of_hasCompactSupport; fun_prop; exact HasCompactSupport.of_compactSpace _), h1, h2, sub_self]
    have hp (a b x : G) (hx : f x ≠ 0) : f (a*x)*f (b*x) = f ((a*b)*x)*f x :=
      sub_eq_zero.mp ((mul_eq_zero.mp (hm a b x)).resolve_right (pow_ne_zero _ hx))
    by_cases hz : f 1 = 0
    · have hfz (x : G) : f x = 0 := by
        by_contra hn
        have he := hp x⁻¹ x x hn
        simp [hz] at he
        exact hn he
      refine ⟨1, continuous_const, by simp, by simp [hfz], ?_⟩
      intro x
      have hh := H ((x,1)::List.replicate (k-1) (1,1)) (by simp; omega)
      simp [hfz] at hh ⊢
      simpa [zero_pow (show 2*k ≠ 0 by omega)] using hh.symm
    · have hm' (a b : G) : f (a*b)*f 1 = f a*f b := by simpa using (hp a b 1 hz).symm
      let χ : G →* ℝ := { toFun := fun x => f x / f 1
                          map_one' := div_self hz
                          map_mul' := fun a b => by field_simp; nlinarith [hm' a b] }
      have hf' (x : G) : f x = f 1 * χ x := by dsimp [χ]; field_simp
      have hχ : Continuous χ := f.continuous.div_const _
      have hsign (a : G) : χ a = 1 ∨ χ a = -1 := by
        have hp0 : 0 < ∫ x, χ x ^ 2 ∂μ :=
          (hχ.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
            (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _) (x := 1) (by simp)
        have he := integral_mul_left_eq_self (μ := μ) (fun x => χ x ^ 2) a
        simp_rw [map_mul, mul_pow, integral_const_mul] at he
        apply sq_eq_one_iff.mp
        exact mul_right_cancel₀ hp0.ne' (he.trans (one_mul _).symm)
      refine ⟨χ, hχ, hsign, hf', ?_⟩
      intro x
      have hh := H ((x,1)::List.replicate (k-1) (1,1)) (by simp; omega)
      have p (a b y : G) : f (a*y) * f (y⁻¹*b) = (f 1)^2 * χ (a*b) := by
        rw [hf' (a*y), hf' (y⁻¹*b)]
        calc
          _ = (f 1)^2 * (χ (a*y) * χ (y⁻¹*b)) := by ring
          _ = _ := by rw [← map_mul χ]; simp [mul_assoc]
      simp_rw [p] at hh
      simp [List.map_replicate, ← pow_mul] at hh
      rw [← hh, show 2*k=2+2*(k-1) by omega, pow_add]
      ring
  · rintro ⟨χ, hχ, hs, hf, hh⟩
    constructor
    · intro a b; rw [hf (a*b), hf (b*a), map_mul, map_mul, mul_comm (χ a)]
    · intro B hB
      have p (a b y : G) : f (a*y) * f (y⁻¹*b) = (f 1)^2 * χ (a*b) := by
        rw [hf (a*y), hf (y⁻¹*b)]
        calc
          _ = (f 1)^2 * (χ (a*y) * χ (y⁻¹*b)) := by ring
          _ = _ := by rw [← map_mul χ]; simp [mul_assoc]
      have pr (L : List (G × G)) : (L.map fun ab => (f 1)^2 * χ (ab.1*ab.2)).prod =
          (f 1)^(2*L.length) * χ ((L.map fun ab => ab.1*ab.2).prod) := by
        induction L with
        | nil => simp
        | cons a L ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          rw [ih, Nat.mul_succ, pow_add, map_mul χ (a.1*a.2)]
          ring
      simp_rw [p, pr, hB, hh, integral_const, probReal_univ, one_smul]
