import OMAReductions.R_Arxiv_0805_3777_isGenericRank_cube_R1

open Set Filter MvPolynomial PrimeSpectrum Arxiv.«0805.3777»
open scoped Topology Classical

private lemma int_zero_empty {J : Type} (P : MvPolynomial J ℂ) (hP : P ≠ 0) :
    interior {y : J → ℂ | eval y P = 0} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun a ha => by
    have hn := mem_interior_iff_mem_nhds.mp ha
    rw [nhds_pi, Filter.mem_pi] at hn
    obtain ⟨I, _, box, hin, hsub⟩ := hn
    exact hP (funext_set box (fun j => infinite_of_mem_nhds (a j) (hin j)) fun y hy => by
      simpa only [map_zero] using hsub (fun j _ => hy j (Set.mem_univ _)))

private lemma eval_sub {I J : Type} (F : J → MvPolynomial I ℂ) (x : I → ℂ) (P : MvPolynomial J ℂ) :
    eval x (aeval F P) = eval (fun j => eval x (F j)) P :=
  DFunLike.congr_fun (by ext j; simp [aeval_eq_eval] :
    (aeval x).comp (aeval F) = aeval (fun j => eval x (F j))) P

private lemma dense_img {I J : Type} [Finite I] [Finite J] (F : J → MvPolynomial I ℂ)
    (h : (interior (Set.range fun x : I → ℂ => fun j => eval x (F j))).Nonempty) :
    Dense (interior (Set.range fun x : I → ℂ => fun j => eval x (F j))) := by
  classical
  let φ : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial I ℂ := aeval F
  have hinj : Function.Injective φ :=
    algebraicIndependent_iff_injective_aeval.mp <| algebraicIndependent_iff.mpr fun Q hQ => by
      by_contra hne
      have hs : Set.range (fun x : I → ℂ => fun j => eval x (F j)) ⊆ {y | eval y Q = 0} := by
        rintro _ ⟨x, rfl⟩; change eval (fun j => eval x (F j)) Q = 0
        rw [← eval_sub F x Q, hQ, map_zero]
      obtain ⟨y, hy⟩ := h
      have bad := interior_mono hs hy; rw [int_zero_empty Q hne] at bad; exact bad
  have hfp : φ.toRingHom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial J ℂ))
    rw [show φ.toRingHom.comp (algebraMap ℂ (MvPolynomial J ℂ)) = algebraMap ℂ (MvPolynomial I ℂ) from
      RingHom.ext fun a => φ.commutes a]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let z : PrimeSpectrum (MvPolynomial J ℂ) := ⟨⊥, inferInstance⟩
  let w : PrimeSpectrum (MvPolynomial I ℂ) := ⟨⊥, inferInstance⟩
  have hg : comap φ.toRingHom w = z := PrimeSpectrum.ext <| by
    change Ideal.comap φ.toRingHom ⊥ = ⊥
    rw [← RingHom.ker_eq_comap_bot]; exact (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mp hinj
  obtain ⟨T, hT⟩ := exists_constructibleSetData_iff.mpr (isConstructible_range_comap hfp)
  obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp (show z ∈ T.toSet by rw [hT]; exact ⟨w, hg⟩)
  change z ∈ zeroLocus (Set.range C.g) ∧ z ∉ zeroLocus {C.f} at hzC
  have hg0 (i : Fin C.n) : C.g i = 0 :=
    (Ideal.mem_bot : C.g i ∈ (⊥ : Ideal _) ↔ _).mp ((mem_zeroLocus z _).mp hzC.1 (Set.mem_range_self i))
  have hf0 : C.f ≠ 0 := fun e => hzC.2 ((mem_zeroLocus z _).mpr
    (Set.singleton_subset_iff.mpr (e ▸ z.asIdeal.zero_mem)))
  have hsurj (y : J → ℂ) (hy : eval y C.f ≠ 0) : ∃ x : I → ℂ, ∀ j, eval x (F j) = y j := by
    let m := pointToPoint (k := ℂ) y
    have hm : m ∈ Set.range (comap φ.toRingHom) := by
      rw [← hT]; refine Set.mem_iUnion₂.mpr ⟨C, hC, (mem_zeroLocus m _).mpr ?_, fun e =>
        hy ((mem_vanishingIdeal_singleton_iff y C.f).mp ((mem_zeroLocus m _).mp e (Set.mem_singleton _)))⟩
      rintro _ ⟨i, rfl⟩; rw [hg0 i]; exact m.asIdeal.zero_mem
    obtain ⟨q, hq⟩ := hm
    obtain ⟨M, hM, hle⟩ := q.asIdeal.exists_le_maximal q.isPrime.ne_top
    obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
    refine ⟨x, fun j => ?_⟩
    let v : MvPolynomial J ℂ := X j - MvPolynomial.C (y j)
    have hvq : φ v ∈ q.asIdeal := by
      change v ∈ (comap φ.toRingHom q).asIdeal; rw [hq]
      exact (mem_vanishingIdeal_singleton_iff y _).mpr (by simp [v])
    have hMx := hle hvq; rw [hx] at hMx
    simpa [φ, v, aeval_eq_eval, sub_eq_zero] using (mem_vanishingIdeal_singleton_iff x _).mp hMx
  exact (interior_eq_empty_iff_dense_compl.mp (int_zero_empty C.f hf0)).mono
    (interior_maximal (fun y hy => let ⟨x, hx⟩ := hsurj y hy; ⟨x, funext hx⟩)
      (isClosed_eq (continuous_eval C.f) continuous_const).isOpen_compl)

private lemma finite_idx (ds : List ℕ) : Finite (HolorIndex ds) := by
  induction ds with
  | nil =>
    exact Finite.of_equiv Unit
      ⟨fun _ => ⟨[], .nil⟩, fun _ => (), fun () => rfl, by rintro ⟨_, h⟩; cases h; rfl⟩
  | cons n ds ih =>
    let _ : Finite (HolorIndex ds) := ih
    exact Finite.of_equiv (Fin n × HolorIndex ds)
      ⟨fun q => ⟨q.1.val :: q.2.val, .cons q.1.isLt q.2.property⟩,
       fun ⟨l, h⟩ => by cases h with | cons hi h => exact (⟨_, hi⟩, ⟨_, h⟩),
       by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl,
       by rintro ⟨l, h⟩; cases h; rfl⟩

private def f1 {n r : ℕ} (i : Fin r) (j : HolorIndex [n, n, n]) : Fin 3 × Fin r × HolorIndex [n] :=
  (0, i, HolorIndex.take (ds₁ := [n]) (ds₂ := [n, n]) j)
private def f2 {n r : ℕ} (i : Fin r) (j : HolorIndex [n, n, n]) : Fin 3 × Fin r × HolorIndex [n] :=
  (1, i, HolorIndex.take (ds₁ := [n]) (ds₂ := [n]) (HolorIndex.drop (ds₁ := [n]) (ds₂ := [n, n]) j))
private def f3 {n r : ℕ} (i : Fin r) (j : HolorIndex [n, n, n]) : Fin 3 × Fin r × HolorIndex [n] :=
  (2, i, HolorIndex.drop (ds₁ := [n]) (ds₂ := [n]) (HolorIndex.drop (ds₁ := [n]) (ds₂ := [n, n]) j))

private def pack {n r : ℕ} (a b c : Fin r → Holor ℂ [n]) (v : Fin 3 × Fin r × HolorIndex [n]) : ℂ :=
  if v.1 = 0 then a v.2.1 v.2.2 else if v.1 = 1 then b v.2.1 v.2.2 else c v.2.1 v.2.2

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_cube_R1.H2 := by
  classical
  intro n r a b c hspan
  let _ : Finite (HolorIndex [n]) := finite_idx _
  let _ : Fintype (HolorIndex [n]) := Fintype.ofFinite _
  let _ : Finite (HolorIndex [n, n, n]) := finite_idx _
  let _ : Fintype (HolorIndex [n, n, n]) := Fintype.ofFinite _
  let base := pack a b c
  let φ (x : Fin 3 × Fin r × HolorIndex [n] → ℂ) (j : HolorIndex [n, n, n]) :=
    ∑ i : Fin r, x (f1 i j) * (x (f2 i j) * x (f3 i j))
  let pr (k : Fin 3 × Fin r × HolorIndex [n]) : (Fin 3 × Fin r × HolorIndex [n] → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj k
  let D : (Fin 3 × Fin r × HolorIndex [n] → ℂ) →L[ℂ] (HolorIndex [n, n, n] → ℂ) :=
    ContinuousLinearMap.pi fun j => ∑ t : Fin r,
      (base (f1 t j) • (base (f2 t j) • pr (f3 t j) + base (f3 t j) • pr (f2 t j)) +
        (base (f2 t j) * base (f3 t j)) • pr (f1 t j))
  have hder : HasStrictFDerivAt φ D base :=
    hasStrictFDerivAt_pi.mpr fun j => HasStrictFDerivAt.fun_sum fun t _ =>
      (pr (f1 t j)).hasStrictFDerivAt.fun_mul
        ((pr (f2 t j)).hasStrictFDerivAt.fun_mul (pr (f3 t j)).hasStrictFDerivAt)
  have hsurj : Function.Surjective D := fun y => by
    obtain ⟨u, v, w, h⟩ := hspan y
    refine ⟨pack u v w, funext fun j => ?_⟩
    refine (?_ : _ = (∑ i, _) j).trans (congrFun h j).symm
    rw [Finset.sum_apply (M := fun _ : HolorIndex [n, n, n] => ℂ) j Finset.univ]
    simp only [D, ContinuousLinearMap.pi_apply, _root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, pr, ContinuousLinearMap.proj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = u i _ * (b i _ * c i _) + a i _ * (v i _ * c i _) + a i _ * (b i _ * w i _)
    simp [base, pack, f1, f2, f3]; ring
  have hopen : (interior (Set.range φ)).Nonempty :=
    ⟨φ base, mem_interior_iff_mem_nhds.mpr <| by
      rw [← hder.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj)]; exact Filter.range_mem_map⟩
  let F (j : HolorIndex [n, n, n]) : MvPolynomial (Fin 3 × Fin r × HolorIndex [n]) ℂ :=
    ∑ i : Fin r, X (f1 i j) * (X (f2 i j) * X (f3 i j))
  have hp : (fun x : Fin 3 × Fin r × HolorIndex [n] → ℂ => fun j => eval x (F j)) = φ :=
    funext fun x => funext fun j => by simp [φ, F]
  have hdense := dense_img F (by rw [hp]; exact hopen)
  refine hdense.mono (interior_mono fun T hT => ?_)
  obtain ⟨x, rfl⟩ := hT
  have heq : (fun j => eval x (F j)) =
      ∑ i : Fin r, Holor.mul (fun j => x (0, i, j)) (Holor.mul (fun j => x (1, i, j)) (fun j => x (2, i, j))) := by
    funext j
    rw [Finset.sum_apply (M := fun _ : HolorIndex [n, n, n] => ℂ) j Finset.univ]
    simp [F, f1, f2, f3, Holor.mul]
  rw [heq]
  have hs (i : Fin r) : Holor.CPRankMax1 (Holor.mul (fun j => x (0, i, j))
      (Holor.mul (fun j => x (1, i, j)) (fun j => x (2, i, j)))) := by
    refine .cons _ _ (.cons _ _ ?_)
    have he : Holor.mul (fun j => x (2, i, j) : Holor ℂ [n]) (fun _ => 1 : Holor ℂ []) =
        (fun j => x (2, i, j)) := funext fun t => by
      change x (2, i, t.take) * (1 : ℂ) = x (2, i, t)
      rw [mul_one]; congr 1; exact Subtype.ext (List.take_of_length_le t.property.length_eq.le)
    rw [← he]; exact .cons _ _ (.nil _)
  simpa using Holor.cprankMax_sum (n := 1) Finset.univ _ (fun i _ => Holor.cprankMax_1 (hs i))
