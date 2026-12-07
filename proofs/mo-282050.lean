import OMAStatements.S_mo_282050

open OMA.S_mo_282050
open scoped BigOperators

namespace OMA.S_mo_282050

noncomputable section

private def chart {R : Type*} [One R] (p : Fin 2 → R) : Fin 3 → R :=
  ![1, p 0, p 1]

private def bracket {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  (Matrix.of ![a, b, c]).det

private theorem map_bracket {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (a b c : Fin 3 → R) :
    g (bracket a b c) = bracket (g ∘ a) (g ∘ b) (g ∘ c) := by
  simp [bracket, Matrix.det_fin_three]

private theorem bracket_parabola (a b c : ℂ) :
    bracket (chart ![a, a ^ 2]) (chart ![b, b ^ 2]) (chart ![c, c ^ 2]) =
      (b - a) * (c - a) * (c - b) := by
  simp [bracket, chart, Matrix.det_fin_three]
  ring

private theorem bracket_parabola_ne {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    bracket (chart ![a, a ^ 2]) (chart ![b, b ^ 2]) (chart ![c, c ^ 2]) ≠ 0 := by
  rw [bracket_parabola]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm)

private abbrev ConfigPolynomial := MvPolynomial (Fin 7 × Fin 2) ℂ

private def chartVariables (i : Fin 7) : Fin 3 → ConfigPolynomial :=
  chart (fun j => MvPolynomial.X (i, j))

private def evaluate (p : Fin 7 → Fin 2 → ℂ) : ConfigPolynomial →+* ℂ :=
  MvPolynomial.eval (fun ij => p ij.1 ij.2)

private theorem evaluate_chartVariables (p : Fin 7 → Fin 2 → ℂ) (i : Fin 7) :
    evaluate p ∘ chartVariables i = chart (p i) := by
  funext j
  fin_cases j <;> simp [chartVariables, chart, evaluate]

/-- The equation obtained by equating a ratio of brackets with its permuted value. -/
private def permutationEquation {R : Type*} [CommRing R] (v : Fin 7 → Fin 3 → R)
    (s : Fin 5 → Fin 7) (σ : Equiv.Perm (Fin 7)) : R :=
  let A := fun i j k => bracket (v (s i)) (v (s j)) (v (s k))
  let B := fun i j k => bracket (v (σ (s i))) (v (σ (s j))) (v (σ (s k)))
  A 0 1 2 * A 0 3 4 * (B 0 1 3 * B 0 2 4) -
    B 0 1 2 * B 0 3 4 * (A 0 1 3 * A 0 2 4)

private theorem evaluate_permutationEquation (p : Fin 7 → Fin 2 → ℂ)
    (s : Fin 5 → Fin 7) (σ : Equiv.Perm (Fin 7)) :
    evaluate p (permutationEquation chartVariables s σ) =
      permutationEquation (fun i => chart (p i)) s σ := by
  simp only [permutationEquation, map_sub, map_mul, map_bracket, evaluate_chartVariables]

private theorem exists_embedding (i j : Fin 7) (hij : i ≠ j) :
    ∃ s : Fin 5 ↪ Fin 7, s 1 = i ∧ j ∉ Set.range s := by
  let u := Equiv.swap i 1
  have hui : u i = 1 := Equiv.swap_apply_left i 1
  have huj : (1 : Fin 7) ≠ u j := by
    rw [← hui]
    exact u.injective.ne hij
  let e := u.trans (Equiv.swap (u j) 6)
  have hei : e i = 1 := by
    change Equiv.swap (u j) 6 (u i) = 1
    rw [hui, Equiv.swap_apply_of_ne_of_ne huj (by decide)]
  have hej : e j = 6 := Equiv.swap_apply_left (u j) 6
  let s := (Fin.castLEEmb (by decide : 5 ≤ 7)).trans e.symm.toEmbedding
  refine ⟨s, e.injective ?_, ?_⟩
  · change e (e.symm ((Fin.castLEEmb (by decide : 5 ≤ 7)) 1)) = e i
    rw [e.apply_symm_apply, hei]
    rfl
  · rintro ⟨k, hk⟩
    change e.symm ((Fin.castLEEmb (by decide : 5 ≤ 7)) k) = j at hk
    have he := congrArg e hk
    rw [e.apply_symm_apply, hej] at he
    have hval : k.val = 6 := congrArg Fin.val he
    omega

private abbrev MovingPerm := {σ : Equiv.Perm (Fin 7) // σ ≠ 1}

private theorem exists_embedding_avoiding_image (σ : MovingPerm) :
    ∃ s : Fin 5 ↪ Fin 7, ∀ j, σ.val (s j) ≠ s 1 := by
  have hmoved : ∃ i, σ.val i ≠ i := by
    by_contra! h
    apply σ.property
    apply Equiv.ext
    intro i
    exact h i
  obtain ⟨i, hi⟩ := hmoved
  have hi' : i ≠ σ.val.symm i := by
    intro h
    apply hi
    conv_lhs => rw [h, Equiv.apply_symm_apply]
  obtain ⟨s, hs, hmissing⟩ := exists_embedding _ _ hi'
  refine ⟨s, fun j h => hmissing ⟨j, ?_⟩⟩
  rw [← σ.val.symm_apply_apply (s j), h, hs]

private theorem permutationEquation_ne_zero (σ : Equiv.Perm (Fin 7)) (s : Fin 5 ↪ Fin 7)
    (hs : ∀ j, σ (s j) ≠ s 1) : permutationEquation chartVariables s σ ≠ 0 := by
  -- Merge points 1 and 2 on the parabola. The permuted tuple omits point 1.
  let t (i : Fin 7) : ℂ := if i = s 1 then (s 2).val else i.val
  let p (i : Fin 7) : Fin 2 → ℂ := ![t i, (t i) ^ 2]
  have t_ne {i j : Fin 7} (hi : i ≠ s 1) (hj : j ≠ s 1) (hij : i ≠ j) : t i ≠ t j := by
    have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simpa [t, hi, hj] using hval
  have horig {i j : Fin 5} (hi : i ≠ 1) (hj : j ≠ 1) (hij : i ≠ j) :
      t (s i) ≠ t (s j) :=
    t_ne (s.injective.ne hi) (s.injective.ne hj) (s.injective.ne hij)
  have hperm {i j : Fin 5} (hij : i ≠ j) :
      t (σ (s i)) ≠ t (σ (s j)) :=
    t_ne (hs i) (hs j) (σ.injective.ne (s.injective.ne hij))
  have hcollision : t (s 1) = t (s 2) := by
    simp [t, s.injective.ne (show (2 : Fin 5) ≠ 1 by decide)]
  have eval_ne : evaluate p (permutationEquation chartVariables s σ) ≠ 0 := by
    rw [evaluate_permutationEquation]
    have hnum : bracket (chart (p (s 0))) (chart (p (s 1))) (chart (p (s 2))) = 0 := by
      simp only [p, bracket_parabola, hcollision, sub_self, mul_zero]
    have hden : bracket (chart (p (s 0))) (chart (p (s 1))) (chart (p (s 3))) ≠ 0 := by
      simp only [p, hcollision]
      exact bracket_parabola_ne (horig (by decide) (by decide) (by decide))
        (horig (by decide) (by decide) (by decide)) (horig (by decide) (by decide) (by decide))
    simp only [permutationEquation, hnum, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero
      (mul_ne_zero (bracket_parabola_ne (hperm (by decide)) (hperm (by decide)) (hperm (by decide)))
        (bracket_parabola_ne (hperm (by decide)) (hperm (by decide)) (hperm (by decide))))
      (mul_ne_zero hden
        (bracket_parabola_ne (horig (by decide) (by decide) (by decide))
          (horig (by decide) (by decide) (by decide)) (horig (by decide) (by decide) (by decide))))
  exact fun h => eval_ne (by rw [h, map_zero])

private theorem scaled_bracket (f : Coordinates ≃ₗ[ℂ] Coordinates)
    (v w : Fin 7 → Coordinates) (c : Fin 7 → ℂ) (hc : ∀ i, f (v i) = c i • w i)
    (i j k : Fin 7) :
    LinearMap.det f.toLinearMap * bracket (v i) (v j) (v k) =
      (c i * c j * c k) * bracket (w i) (w j) (w k) := by
  let b := Pi.basisFun ℂ (Fin 3)
  have hvec : f.toLinearMap ∘ ![v i, v j, v k] =
      fun l => (![c i, c j, c k] : Fin 3 → ℂ) l • (![w i, w j, w k] : Fin 3 → Coordinates) l := by
    funext l
    fin_cases l <;> simp [hc]
  have h := b.det_comp f.toLinearMap ![v i, v j, v k]
  rw [hvec, AlternatingMap.map_smul_univ] at h
  simpa only [b, Pi.basisFun_det_apply, bracket, Fin.prod_univ_three, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using h.symm

private theorem permutationEquation_eq_zero (f : Coordinates ≃ₗ[ℂ] Coordinates)
    (v : Fin 7 → Coordinates) (c : Fin 7 → ℂ) (σ : Equiv.Perm (Fin 7))
    (hc : ∀ i, f (v i) = c i • v (σ i)) (s : Fin 5 → Fin 7) :
    permutationEquation v s σ = 0 := by
  let D := LinearMap.det f.toLinearMap
  let A := fun (i j k : Fin 5) => bracket (v (s i)) (v (s j)) (v (s k))
  let B := fun (i j k : Fin 5) => bracket (v (σ (s i))) (v (σ (s j))) (v (σ (s k)))
  let C := fun (i : Fin 5) => c (s i)
  let S := C 0 ^ 2 * C 1 * C 2 * C 3 * C 4
  have hs (i j k : Fin 5) : D * A i j k = (C i * C j * C k) * B i j k :=
    scaled_bracket f v (fun i => v (σ i)) c hc (s i) (s j) (s k)
  have hn : D ^ 2 * (A 0 1 2 * A 0 3 4) = S * (B 0 1 2 * B 0 3 4) := calc
    _ = (D * A 0 1 2) * (D * A 0 3 4) := by ring
    _ = _ := by rw [hs, hs]; unfold S; ring
  have hd : D ^ 2 * (A 0 1 3 * A 0 2 4) = S * (B 0 1 3 * B 0 2 4) := calc
    _ = (D * A 0 1 3) * (D * A 0 2 4) := by ring
    _ = _ := by rw [hs, hs]; unfold S; ring
  change A 0 1 2 * A 0 3 4 * (B 0 1 3 * B 0 2 4) -
    B 0 1 2 * B 0 3 4 * (A 0 1 3 * A 0 2 4) = 0
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ (pow_ne_zero 2 f.isUnit_det'.ne_zero : D ^ 2 ≠ 0)
  linear_combination (B 0 1 3 * B 0 2 4) * hn - (B 0 1 2 * B 0 3 4) * hd

private theorem fixes_frame (f : Coordinates ≃ₗ[ℂ] Coordinates) (v : Fin 7 → Coordinates)
    (c : Fin 7 → ℂ) (hc : ∀ i, f (v i) = c i • v i) (hc' : ∀ i, c i ≠ 0)
    (hbr : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → bracket (v i) (v j) (v k) ≠ 0) :
    projectiveMap f = id := by
  have hdet (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      LinearMap.det f.toLinearMap = c i * c j * c k :=
    mul_right_cancel₀ (hbr i j k hij hik hjk) (scaled_bracket f v v c hc i j k)
  have h012 := hdet 0 1 2 (by decide) (by decide) (by decide)
  have h013 := hdet 0 1 3 (by decide) (by decide) (by decide)
  have h023 := hdet 0 2 3 (by decide) (by decide) (by decide)
  have h123 := hdet 1 2 3 (by decide) (by decide) (by decide)
  have h0 : c 0 = c 3 := by
    apply mul_left_cancel₀ (mul_ne_zero (hc' 1) (hc' 2))
    linear_combination h123 - h012
  have h1 : c 1 = c 3 := by
    apply mul_left_cancel₀ (mul_ne_zero (hc' 0) (hc' 2))
    linear_combination h023 - h012
  have h2 : c 2 = c 3 := by
    apply mul_left_cancel₀ (mul_ne_zero (hc' 0) (hc' 1))
    linear_combination h013 - h012
  let u : Fin 3 → Coordinates := ![v 0, v 1, v 2]
  have hunit : IsUnit ((Pi.basisFun ℂ (Fin 3)).det u) := by
    rw [Pi.basisFun_det_apply]
    exact (hbr 0 1 2 (by decide) (by decide) (by decide)).isUnit
  have hb := (Module.Basis.is_basis_iff_det (Pi.basisFun ℂ (Fin 3))).mpr hunit
  let b := Module.Basis.mk hb.1 hb.2.ge
  have hf : f.toLinearMap = c 3 • (LinearMap.id : Coordinates →ₗ[ℂ] Coordinates) := by
    apply b.ext
    intro i
    change f (b i) = c 3 • b i
    have hbi : b i = u i := congrFun (Module.Basis.coe_mk hb.1 hb.2.ge) i
    rw [hbi]
    fin_cases i
    · change f (v 0) = c 3 • v 0
      rw [hc, h0]
    · change f (v 1) = c 3 • v 1
      rw [hc, h1]
    · change f (v 2) = c 3 • v 2
      rw [hc, h2]
  funext x
  induction x using Projectivization.ind with
  | h x hx =>
    simp only [projectiveMap, id_eq, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨c 3, (LinearMap.congr_fun hf x).symm⟩

private abbrev Triple := Fin 3 ↪ Fin 7

private theorem triple_det_nonzero (t : Triple) :
    bracket (chartVariables (t 0)) (chartVariables (t 1)) (chartVariables (t 2)) ≠ 0 := by
  let a (i : Fin 7) : ℂ := i.val
  let p (i : Fin 7) : Fin 2 → ℂ := ![a i, (a i) ^ 2]
  have ha : Function.Injective a := fun i j h => Fin.ext (Nat.cast_injective h)
  intro hz
  have he := congrArg (evaluate p) hz
  simp only [map_bracket, evaluate_chartVariables, map_zero] at he
  exact bracket_parabola_ne
    (ha.ne (t.injective.ne (by decide))) (ha.ne (t.injective.ne (by decide)))
    (ha.ne (t.injective.ne (by decide))) he

private theorem general_configurations : ∃ G : ConfigPolynomial,
    (∃ p, evaluate p G ≠ 0) ∧ ∀ p, evaluate p G ≠ 0 →
      (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        bracket (chart (p i)) (chart (p j)) (chart (p k)) ≠ 0) ∧
      ∀ σ : MovingPerm, ∃ s : Fin 5 ↪ Fin 7,
        permutationEquation (fun i => chart (p i)) s σ.val ≠ 0 := by
  classical
  choose s hs using exists_embedding_avoiding_image
  let tripleDet := fun t : Triple =>
    bracket (chartVariables (t 0)) (chartVariables (t 1)) (chartVariables (t 2))
  let permutationFactor := fun σ : MovingPerm => permutationEquation chartVariables (s σ) σ.val
  let G := (∏ t, tripleDet t) * (∏ σ, permutationFactor σ)
  have hG : G ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun t _ => triple_det_nonzero t)
      (Finset.prod_ne_zero_iff.mpr fun σ _ => permutationEquation_ne_zero σ.val (s σ) (hs σ))
  refine ⟨G, ?_, ?_⟩
  · by_contra! h
    apply hG
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    exact h (fun i j => x (i, j))
  · intro p hp
    simp only [G, map_mul, map_prod] at hp
    constructor
    · intro i j k hij hik hjk
      let t : Triple := ⟨![i, j, k], by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all⟩
      have ht := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hp) t (Finset.mem_univ t)
      simp only [tripleDet, map_bracket, evaluate_chartVariables] at ht
      exact ht
    · intro σ
      have ht := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp) σ (Finset.mem_univ σ)
      exact ⟨s σ, by simpa only [permutationFactor, evaluate_permutationEquation] using ht⟩

end

end OMA.S_mo_282050

theorem OMA.solution : type_of% @OMA.S_mo_282050.main := by
  obtain ⟨G, hnonempty, hG⟩ := general_configurations
  refine ⟨G, hnonempty, fun p hp => ?_⟩
  obtain ⟨hbr, htest⟩ := hG p hp
  constructor
  · intro i j hij
    by_contra hn
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
    simp only [affinePoint, Projectivization.mk_eq_mk_iff'] at hij
    obtain ⟨c, hc⟩ := hij
    have hc1 : c = 1 := by simpa using congrFun hc 0
    change c • chart (p j) = chart (p i) at hc
    rw [hc1, one_smul] at hc
    apply hbr i j k hn hki.symm hkj.symm
    rw [hc]
    exact Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl
  · intro f σ hf
    have hlift (i : Fin 7) : ∃ c : ℂˣ, f (chart (p i)) = (c : ℂ) • chart (p (σ i)) := by
      have hi := hf i
      simp only [projectiveMap, affinePoint, Projectivization.map_mk,
        Projectivization.mk_eq_mk_iff] at hi
      obtain ⟨c, hc⟩ := hi
      exact ⟨c, hc.symm⟩
    choose c hc using hlift
    by_cases hσ : σ = 1
    · subst σ
      exact fixes_frame f (fun i => chart (p i)) (fun i => c i) hc
        (fun i => (c i).ne_zero) hbr
    · obtain ⟨s, hs⟩ := htest ⟨σ, hσ⟩
      exact (hs (permutationEquation_eq_zero f (fun i => chart (p i)) (fun i => c i) σ hc s)).elim
