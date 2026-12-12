import OMAStatements.S_mo_249243

open scoped LinearAlgebra.Projectivization
open OMA.S_mo_249243

namespace ApproximationOrder

private theorem pure_eq {K : Type*} [CommMonoid K] (d : ℕ) (v : Fin 3 → K) (j : Fin 3) :
    monomials d v (pureWord d j) = v j^(d+1) := by
  simp [monomials, pureWord]

private theorem probe_eq {K : Type*} [CommMonoid K] (d : ℕ) (v : Fin 3 → K) (j i : Fin 3) :
    monomials d v (probeWord d j i) = v i * v j ^ d := by
  rw [monomials, Fin.prod_univ_succ]
  simp [probeWord]

private theorem injective_veronese (d : ℕ) : Function.Injective (veronese (K := ℂ) d) := by
  intro a b hab
  have h' : veronese d (Projectivization.mk ℂ a.rep a.rep_nonzero) =
      veronese d (Projectivization.mk ℂ b.rep b.rep_nonzero) := by simpa only [Projectivization.mk_rep]
  rw [veronese, Projectivization.lift_mk, Projectivization.lift_mk] at h'
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 h'
  obtain ⟨j, hj⟩ : ∃ j, b.rep j ≠ 0 := by
    by_contra! h
    exact b.rep_nonzero (funext h)
  rw [← Projectivization.mk_rep a, ← Projectivization.mk_rep b]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨a.rep j / b.rep j, funext fun i => ?_⟩
  have diag : (t : ℂ) * (b.rep j)^(d+1) = (a.rep j)^(d+1) := by
    simpa only [Pi.smul_apply, Units.smul_def, smul_eq_mul, pure_eq] using
      congrFun ht (pureWord d j)
  have mixed : (t : ℂ) * (b.rep i * (b.rep j)^d) = a.rep i * (a.rep j)^d := by
    simpa only [Pi.smul_apply, Units.smul_def, smul_eq_mul, probe_eq] using
      congrFun ht (probeWord d j i)
  have cross : a.rep j * b.rep i = a.rep i * b.rep j := by
    apply mul_left_cancel₀ (mul_ne_zero t.ne_zero (pow_ne_zero d hj))
    calc
      (t : ℂ) * b.rep j^d * (a.rep j * b.rep i) = (t * (b.rep i * b.rep j^d)) * a.rep j := by ring
      _ = (a.rep i * a.rep j^d) * a.rep j := by rw [mixed]
      _ = a.rep i * a.rep j^(d+1) := by rw [pow_succ, mul_assoc]
      _ = a.rep i * (t * b.rep j^(d+1)) := by rw [diag]
      _ = (t : ℂ) * b.rep j^d * (a.rep i * b.rep j) := by rw [pow_succ]; ring
  change a.rep j / b.rep j * b.rep i = a.rep i
  rw [div_mul_eq_mul_div]
  exact (div_eq_iff hj).2 cross

private theorem chart_graph (d : ℕ) (j : Fin 3) (a : Word d → ℂ) (h : a (pureWord d j) = 1) :
    (∃ v : Fin 3 → ℂ, v j = 1 ∧ monomials d v = a) ↔
      ∀ w, a w = ∏ i, a (probeWord d j (w i)) := by
  constructor
  · rintro ⟨v, hv, rfl⟩ w
    change (∏ i, v (w i)) = ∏ i, monomials d v (probeWord d j (w i))
    simp_rw [probe_eq, hv, one_pow, mul_one]
  · intro ha
    let v (i : Fin 3) := a (probeWord d j i)
    have eq : probeWord d j j = pureWord d j := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    refine ⟨v, ?_, funext fun w => (ha w).symm⟩
    simpa [v, eq] using h

private theorem image_equations (d : ℕ) (a : Word d → ℂ) (ha : a ≠ 0) :
    Projectivization.mk ℂ a ha ∈ Set.range (veronese d) ↔ ImageEquations d a := by
  constructor
  · rintro ⟨p,hp⟩
    rw [← Projectivization.mk_rep p, veronese, Projectivization.lift_mk] at hp
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hp
    let v := p.rep
    have ha' (w : Word d) : a w = t⁻¹ * monomials d v w := by
      have h := congrFun ht w
      change t * a w = monomials d v w at h
      have h0 : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at ht
        apply p.rep_nonzero
        funext j
        have hj := congrFun ht (pureWord d j)
        simpa [pure_eq, pow_eq_zero_iff] using hj.symm
      rw [← h, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    constructor
    · intro w
      have hmono (i : Fin (d+1)) : a (pureWord d (w i)) = t⁻¹ * (v (w i))^(d+1) := by
        rw [ha', pure_eq]
      rw [ha' w, mul_pow]
      simp only [hmono, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_pow, monomials]
    · intro j w
      have hmono (i : Fin (d+1)) : a (probeWord d j (w i)) = t⁻¹ * (v (w i)*v j^d) := by
        rw [ha', probe_eq]
      rw [ha' w, ha' (pureWord d j), pure_eq, mul_pow]
      simp only [hmono, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, monomials, ← pow_mul, Nat.mul_comm (d+1) d]
      rw [pow_succ (t⁻¹)]
      ring
  · intro h
    obtain ⟨w, hw⟩ : ∃ w, a w ≠ 0 := by
      by_contra! hh
      exact ha (funext hh)
    have hprod : ∏ i, a (pureWord d (w i)) ≠ 0 := by
      rw [← h.1 w]
      exact pow_ne_zero _ hw
    let j := w 0
    let c := a (pureWord d j)
    have hc : c ≠ 0 := (Finset.prod_ne_zero_iff.mp hprod) 0 (Finset.mem_univ _)
    let v (i : Fin 3) := a (probeWord d j i) / c
    have same : probeWord d j j = pureWord d j := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hvj : v j = 1 := by simp [v, same, c, hc]
    have hv : v ≠ 0 := by intro z; simpa [hvj] using congrFun z j
    refine ⟨Projectivization.mk ℂ v hv, ?_⟩
    rw [veronese, Projectivization.lift_mk]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨c⁻¹, funext fun u => ?_⟩
    change c⁻¹ * a u = monomials d v u
    symm
    calc
      monomials d v u = (∏ i, a (probeWord d j (u i))) / c^(d+1) := by
        simp [monomials, v, Finset.prod_div_distrib]
      _ = a u * c^d / c^(d+1) := by rw [← h.2 j u]
      _ = c⁻¹ * a u := by rw [pow_succ]; field_simp

private theorem numerator_homogeneous (c : ℂ) (v : Fin 3 → ℂ) :
    rationalCoordinates (c • v) = c^2 • rationalCoordinates v := by
  funext i
  fin_cases i <;> simp [rationalCoordinates, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem chart_image : (0,1) ∈ closure (Set.range chartMap) ∧ (0,1) ∉ Set.range chartMap := by
  constructor
  · rw [Metric.mem_closure_iff]
    intro r hr
    let z : ℂ := ((r / 2 : ℝ) : ℂ)
    have hz : z ≠ 0 := by
      dsimp [z]
      exact_mod_cast (show r / 2 ≠ 0 by positivity)
    refine ⟨(z,1), ⟨(z,z⁻¹), ?_⟩, ?_⟩
    · simp [chartMap, hz]
    · have hdist : dist (0 : ℂ) z = r/2 := by
        rw [dist_comm, dist_zero_right]
        exact (Complex.norm_real (r/2)).trans (Real.norm_of_nonneg (by positivity))
      change max (dist (0 : ℂ) z) (dist (1 : ℂ) 1) < r
      rw [hdist, dist_self, max_eq_left (by positivity)]
      linarith
  · rintro ⟨⟨x,y⟩, eq⟩
    have hx : x = 0 := congrArg Prod.fst eq
    have hy : x*y = 1 := congrArg Prod.snd eq
    simp [hx] at hy

private theorem numerator_in_chart (x y : LaurentSeries ℂ) :
    rationalCoordinates (chartPoint x y) = ![1,x,x*y] := by
  funext i
  fin_cases i <;> simp [rationalCoordinates, chartPoint]

private theorem order_prod {d : ℕ} (s : Finset (Fin (d+1))) (f : Fin (d+1) → LaurentSeries ℂ)
    (hf : ∀ i, f i ≠ 0) : (∏ i ∈ s, f i).order = ∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      HahnSeries.order_mul (hf i) (Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)), ih]

private theorem t_one (d : ℕ) : d+1 ∈ feasible d := by
  let x : LaurentSeries ℂ := HahnSeries.single 1 1
  let y : LaurentSeries ℂ := HahnSeries.single (-1) 1
  have hxy : x*y = 1 := by
    dsimp [x,y]
    rw [HahnSeries.single_mul_single]
    norm_num
  have hx : x.order = 1 := HahnSeries.order_single one_ne_zero
  have hy : y.order = -1 := HahnSeries.order_single one_ne_zero
  refine ⟨x,y,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    exact HahnSeries.coeff_single_of_ne (by omega)
  · intro i hi
    rw [hxy, HahnSeries.coeff_one, if_neg (by omega)]
  · rw [hxy, HahnSeries.coeff_one, if_pos rfl]
  · intro w
    have hnon (i : Fin 3) : chartPoint x y i ≠ 0 := by
      fin_cases i <;> simp [chartPoint, x, y]
    have hord (i : Fin 3) : -1 ≤ (chartPoint x y i).order := by
      fin_cases i <;> simp [chartPoint, hx, hy, HahnSeries.order_one]
    rw [monomials, order_prod _ _ (fun i => hnon (w i))]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (d+1)))) (g := fun i => (chartPoint x y (w i)).order)
      (f := fun _ => (-1 : ℤ)) (fun i _ => hord (w i))

private theorem every_ge {d r : ℕ} (h : r ∈ feasible d) : d+1 ≤ r := by
  obtain ⟨x,y,⟨hx,hxy,hz⟩,hr⟩ := h
  have hz0 : (x*y).coeff 0 ≠ 0 := by simp [hz]
  have hxyne : x*y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hz0
  have hxne : x ≠ 0 := left_ne_zero_of_mul hxyne
  have hyne : y ≠ 0 := right_ne_zero_of_mul hxyne
  have hxo : 0 < x.order := by
    by_contra! hh
    exact hxne (HahnSeries.coeff_order_eq_zero.mp (hx _ hh))
  have hxyord : (x*y).order = 0 := by
    apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hz0)
    by_contra! hh
    exact hxyne (HahnSeries.coeff_order_eq_zero.mp (hxy _ hh))
  have hyo : y.order ≤ -1 := by
    rw [HahnSeries.order_mul hxne hyne] at hxyord
    omega
  have hr' := hr (pureWord d 1)
  rw [pure_eq] at hr'
  change -(r : ℤ) ≤ (y^(d+1)).order at hr'
  rw [HahnSeries.order_pow, nsmul_eq_mul] at hr'
  have hm := mul_le_mul_of_nonneg_left hyo (show 0 ≤ ((d+1 : ℕ) : ℤ) by positivity)
  omega

end ApproximationOrder

open ApproximationOrder in
theorem OMA.solution : type_of% @OMA.S_mo_249243.main := by
  exact ⟨injective_veronese, chart_graph, image_equations, numerator_homogeneous, numerator_in_chart, chart_image,
    fun d => ⟨t_one d, fun _ h => every_ge h⟩⟩
