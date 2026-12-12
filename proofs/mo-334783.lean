import OMAStatements.S_mo_334783

namespace OMA.S_mo_334783

open MvPolynomial

theorem fiberCompatible_iff {S : Type*} [CommRing S] [IsDomain S]
    {t : S} (ht : t ≠ 0) {I : Ideal S} {n : ℕ} :
    FiberCompatible t I n ↔ ∀ x : S, t * x ∈ I ^ n → x ∈ I ^ n := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, he⟩ := Ideal.mem_span_singleton_mul.mp
      (h (t * x) hx (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩))
    rwa [← mul_left_cancel₀ ht he]
  · intro h x hx htx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp htx
    exact Ideal.mem_span_singleton_mul.mpr ⟨y, h y hx, rfl⟩

/-- Injectivity of multiplication by the base parameter on the associated
graded pieces implies injectivity on every infinitesimal thickening. -/
theorem flat_graded_sufficient {S : Type*} [CommRing S] [IsDomain S]
    {t : S} (ht : t ≠ 0) (I : Ideal S)
    (hp : ∀ n (x : S), x ∈ I ^ n → t * x ∈ I ^ (n+1) → x ∈ I ^ (n+1)) :
    ∀ n, FiberCompatible t I n := by
  intro n
  rw [fiberCompatible_iff ht]
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    exact hp n x (ih x (Ideal.pow_le_pow_right (Nat.le_succ n) hx)) hx

noncomputable def arc : Ambient →+* R := MvPolynomial.eval (fun _ => Polynomial.X)

theorem center_arc : Ideal.map arc center = Ideal.span ({Polynomial.X ^ 2} : Set R) := by
  rw [center, Ideal.map_span]
  simp [arc, q₁, q₂, q₃, x, y, par, pow_two, Set.image_insert_eq]

private theorem q₁_mem : q₁ ∈ center := Ideal.subset_span (by simp)
private theorem q₂_mem : q₂ ∈ center := Ideal.subset_span (by simp)
private theorem q₃_mem : q₃ ∈ center := Ideal.subset_span (by simp)

theorem defect_mem (n : ℕ) : defect n ∈ center ^ (n + 2) := by
  rw [add_comm, pow_add]
  apply Ideal.mul_mem_mul _ (Ideal.pow_mem_pow q₂_mem n)
  refine Ideal.sub_mem _ ?_ (Ideal.pow_mem_pow q₂_mem 2)
  rw [pow_two]
  exact Ideal.mul_mem_mul q₁_mem q₃_mem

theorem defect_specializes (n : ℕ) : specialize 0 (defect n) = 0 := by
  simp [specialize, defect, q₁, q₂, q₃, x, y, par, pow_two]
  ring

theorem defect_persists (n : ℕ) :
    defect n ∉ (Ideal.span ({par} : Set Ambient) * center ^ (n + 2)) := by
  intro h
  have hm := Ideal.mem_map_of_mem arc h
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_pow, center_arc,
    Ideal.span_singleton_pow, ← pow_mul, Ideal.span_singleton_mul_span_singleton] at hm
  have hpar : arc par = Polynomial.X := by simp [arc, par]
  have hd : arc (defect n) = -(Polynomial.X ^ (2 * (n + 2))) := by
    have h₁ : arc q₁ = 0 := by simp [arc, q₁, x, par]
    have h₂ : arc q₂ = Polynomial.X ^ 2 := by simp [arc, q₂, x, y, pow_two]
    have h₃ : arc q₃ = 0 := by simp [arc, q₃, y, par]
    rw [defect, map_mul, map_sub, map_mul, map_pow, map_pow, h₁, h₂, h₃, zero_mul, zero_sub,
      neg_mul, ← pow_add, ← pow_mul, add_comm 2 n]
  rw [hd, hpar, mul_comm (Polynomial.X : R), ← pow_succ, Ideal.mem_span_singleton] at hm
  have hcoef := (Polynomial.X_pow_dvd_iff.mp hm) (2 * (n+2)) (Nat.lt_succ_self _)
  simp at hcoef

noncomputable def normal (v : Fin 3 → R) : Ambient :=
  C (v 0) + C (v 1) * x + C (v 2) * y

private theorem center_relations :
    (Ideal.Quotient.mk center x) ^ 2 = Ideal.Quotient.mk center par * Ideal.Quotient.mk center x ∧
    Ideal.Quotient.mk center x * Ideal.Quotient.mk center y = 0 ∧
    (Ideal.Quotient.mk center y) ^ 2 = Ideal.Quotient.mk center par * Ideal.Quotient.mk center y := by
  have h₁ := Ideal.Quotient.eq_zero_iff_mem.mpr q₁_mem
  have h₂ := Ideal.Quotient.eq_zero_iff_mem.mpr q₂_mem
  have h₃ := Ideal.Quotient.eq_zero_iff_mem.mpr q₃_mem
  simp only [q₁, q₂, q₃, map_mul, map_sub] at h₁ h₂ h₃
  exact ⟨by linear_combination h₁, h₂, by linear_combination h₃⟩

private theorem normal_add (v w : Fin 3 → R) : normal (v + w) = normal v + normal w := by
  simp only [normal, Pi.add_apply, map_add]
  ring

private theorem normal_smul (c : R) (v : Fin 3 → R) : normal (c • v) = C c * normal v := by
  simp only [normal, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

set_option maxHeartbeats 2000000 in
theorem normal_surjective : Function.Surjective (fun v => Ideal.Quotient.mk center (normal v)) := by
  intro u
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨![a, 0, 0], ?_⟩
    simp [normal]
  | add p q hp hq =>
    obtain ⟨v, hv⟩ := hp
    obtain ⟨w, hw⟩ := hq
    refine ⟨v + w, ?_⟩
    change Ideal.Quotient.mk center (normal v) = Ideal.Quotient.mk center p at hv
    change Ideal.Quotient.mk center (normal w) = Ideal.Quotient.mk center q at hw
    change Ideal.Quotient.mk center (normal (v + w)) = Ideal.Quotient.mk center (p + q)
    rw [normal_add, map_add, hv, hw, map_add]
  | mul_X p i hp =>
    obtain ⟨v, hv⟩ := hp
    change ∃ w, Ideal.Quotient.mk center (normal w) = Ideal.Quotient.mk center (p * X i)
    rw [map_mul, ← hv]
    fin_cases i
    · refine ⟨![0, v 0 + Polynomial.X * v 1, 0], ?_⟩
      change Ideal.Quotient.mk center (normal _) = Ideal.Quotient.mk center (normal v) *
        Ideal.Quotient.mk center x
      simp [normal]
      have H := center_relations.1
      unfold par at H
      linear_combination - (Ideal.Quotient.mk center (C (v 1))) * H
        - (Ideal.Quotient.mk center (C (v 2))) * center_relations.2.1
    · refine ⟨![0, 0, v 0 + Polynomial.X * v 2], ?_⟩
      change Ideal.Quotient.mk center (normal _) = Ideal.Quotient.mk center (normal v) *
        Ideal.Quotient.mk center y
      simp [normal]
      have H := center_relations.2.2
      unfold par at H
      linear_combination - (Ideal.Quotient.mk center (C (v 2))) * H
        - (Ideal.Quotient.mk center (C (v 1))) * center_relations.2.1

private theorem eval_center (u v : R) (hu : u * (u - Polynomial.X) = 0)
    (hv : v * (v - Polynomial.X) = 0) (huv : u * v = 0) :
    center ≤ RingHom.ker (MvPolynomial.eval ![u,v]) := by
  rw [center, Ideal.span_le]
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · simpa [RingHom.mem_ker, q₁, x, par] using hu
  · simpa [RingHom.mem_ker, q₂, x, y] using huv
  · simpa [RingHom.mem_ker, q₃, y, par] using hv

theorem normal_injective : Function.Injective (fun v => Ideal.Quotient.mk center (normal v)) := by
  intro v w hvw
  have hh := Ideal.Quotient.eq.mp hvw
  have hval (u b : R) (hu : u * (u - Polynomial.X) = 0)
      (hb : b * (b - Polynomial.X) = 0) (hub : u * b = 0) :
      v 0 + v 1 * u + v 2 * b = w 0 + w 1 * u + w 2 * b := by
    have he := RingHom.mem_ker.mp (eval_center u b hu hb hub hh)
    simpa [normal, x, y, sub_eq_zero] using he
  have h₀ : v 0 = w 0 := by simpa using hval 0 0 (by simp) (by simp) (by simp)
  have h₁ : v 1 = w 1 := by
    have he := hval Polynomial.X 0 (by simp) (by simp) (by simp)
    simp [h₀] at he
    exact he
  have h₂ : v 2 = w 2 := by
    have he := hval 0 Polynomial.X (by simp) (by simp) (by simp)
    simp [h₀] at he
    exact he
  funext i
  fin_cases i <;> assumption

set_option maxHeartbeats 2000000 in
/-- The coordinate algebra of the center is free of rank three over ℂ[t]. -/
noncomputable def centerBasis : (Fin 3 → R) ≃ₗ[R] Q :=
  LinearEquiv.ofBijective
    { toFun := fun v => Ideal.Quotient.mk center (normal v)
      map_add' := by
        intro v w
        exact (congrArg (Ideal.Quotient.mk center) (normal_add v w)).trans (map_add _ _ _)
      map_smul' := by
        intro c v
        change _ = c • Ideal.Quotient.mk center (normal v)
        rw [Algebra.smul_def c (Ideal.Quotient.mk center (normal v))]
        change Ideal.Quotient.mk center (normal (c • v)) =
          Ideal.Quotient.mk center (C c) * Ideal.Quotient.mk center (normal v)
        exact (congrArg (Ideal.Quotient.mk center) (normal_smul c v)).trans
          (map_mul _ _ _) } ⟨normal_injective, normal_surjective⟩

/-- The central ideal is the square of the reduced point ideal. -/
theorem central_ideal :
    Ideal.map (specialize 0) center =
      (Ideal.span ({(X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ), X 1} :
        Set (MvPolynomial (Fin 2) ℂ))) ^ 2 := by
  rw [center, Ideal.map_span]
  have h0 : (Polynomial.evalRingHom (0 : ℂ)) Polynomial.X = 0 := Polynomial.eval_X
  simp only [Set.image_insert_eq, Set.image_singleton, specialize, q₁, q₂, q₃,
    map_mul, map_sub, MvPolynomial.map_X, MvPolynomial.map_C, par, x, y,
    h0, MvPolynomial.C_0, sub_zero]
  rw [pow_two, Ideal.span_mul_span]
  congr 1
  ext f
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨X 0, Or.inl rfl, X 0, Or.inl rfl, rfl⟩
    · exact ⟨X 0, Or.inl rfl, X 1, Or.inr rfl, rfl⟩
    · exact ⟨X 1, Or.inr rfl, X 1, Or.inr rfl, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (mul_comm _ _))
    · exact Or.inr (Or.inr rfl)

/-- Pairwise equality of lifts in each homogeneous Rees degree. -/
theorem fiberComparison_iff {S : Type*} [CommRing S] (t : S) (I : Ideal S) (n : ℕ) :
    FiberCompatible t I n ↔
      ∀ x y : S, x ∈ I ^ n → y ∈ I ^ n →
        Ideal.Quotient.mk (Ideal.span ({t} : Set S)) x =
          Ideal.Quotient.mk (Ideal.span ({t} : Set S)) y →
        Ideal.Quotient.mk (Ideal.span ({t} : Set S) * I ^ n) x =
          Ideal.Quotient.mk (Ideal.span ({t} : Set S) * I ^ n) y := by
  constructor
  · intro h x y hx hy hxy
    exact Ideal.Quotient.eq.mpr (h _ (Ideal.sub_mem _ hx hy) (Ideal.Quotient.eq.mp hxy))
  · intro h x hx hxt
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa using h x 0 hx (Ideal.zero_mem _) (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hxt))

end OMA.S_mo_334783

open OMA.S_mo_334783

theorem OMA.solution : type_of% @OMA.S_mo_334783.main := by
  exact ⟨fun S _ _ t I ht hg => flat_graded_sufficient ht I hg, ⟨centerBasis⟩, central_ideal,
    fun n => ⟨defect_mem n, defect_specializes n, defect_persists n⟩⟩
