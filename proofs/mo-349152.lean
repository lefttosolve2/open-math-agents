import OMAStatements.S_mo_349152

open OMA.S_mo_349152
open scoped BigOperators

lemma om349152_degree (b : Bool) (q i : ℤ) (k : ℕ) :
    deg b q (shifted b i k) = deg b q i + (k : ℤ) + 1 := by
  cases b <;> simp [deg, shifted] <;> ring

lemma om349152_map_sum {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℂ V] [NormedSpace ℂ W] (σ : V ≃L[ℂ] W)
    {I : Type*} {g : I → V} {x : V} (hg : HasSum g x) :
    HasSum (fun i => σ (g i)) (σ x) := by
  have hc : Filter.Tendsto σ (nhds x) (nhds (σ x)) := σ.continuous.continuousAt
  change Filter.Tendsto (fun S : Finset I => ∑ i ∈ S, g i) _ _ at hg
  change Filter.Tendsto (fun S : Finset I => ∑ i ∈ S, σ (g i)) _ _
  convert hc.comp hg using 1
  funext S
  exact (map_sum σ g S).symm

theorem OMA.solution : type_of% @OMA.S_mo_349152.main := by
  intro V W _ _ _ _ σ v p a f hp hd hv hf A G U hG hU
  have heval (q : ℤ) (P : Poly) :
      σ (evalP p (v q) P) = evalP a (σ (v q)) P := by
    induction P with
    | vac => rfl
    | zero => simp [evalP]
    | plus P Q ihP ihQ => simp [evalP, ihP, ihQ]
    | scale c P ih => simp [evalP, ih]
    | mulP k P ih => simp [evalP, hp, ih]
  have hvertex (b : Bool) (q i : ℤ) (P : Poly) :
      f b i (evalP p (v q) P) =
        evalP p (v (dest b q)) (vertex b (deg b q i) P) := by
    induction P generalizing i with
    | vac => exact hv b q i
    | zero => simp [evalP, vertex]
    | plus P Q ihP ihQ => simp [evalP, vertex, ihP, ihQ]
    | scale c P ih => simp [evalP, vertex, ih]
    | mulP k P ih => simp [evalP, vertex, hf, ih, om349152_degree]
  let E (i j : ℤ) : W →L[ℂ] W :=
    σ.toContinuousLinearMap.comp
      ((f false i).comp ((f true j).comp σ.symm.toContinuousLinearMap))
  have hE (i j : ℤ) (y : W) : E i j y = σ (f false i (f true j (σ.symm y))) := rfl
  have hevalE (i j q : ℤ) (P : Poly) :
      E i j (evalP a (σ (v q)) P) =
        evalP a (σ (v q)) (pairVertex q i j P) := by
    rw [← heval q P, hE, σ.symm_apply_apply, hvertex true q j P,
      hvertex false (dest true q) i (vertex true (deg true q j) P)]
    simpa [dest, pairVertex] using heval q (pairVertex q i j P)
  let H : W →L[ℂ] W :=
    σ.toContinuousLinearMap.comp (G.comp σ.symm.toContinuousLinearMap)
  have hH (y : W) : H y = σ (G (σ.symm y)) := rfl
  have hpow (n : ℕ) (y : W) : (H ^ n) y = σ ((G ^ n) (σ.symm y)) := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change H ((H ^ n) y) = σ (G ((G ^ n) (σ.symm y)))
      rw [ih, hH, σ.symm_apply_apply]
  refine ⟨E, ?_, hevalE, H, ?_, ?_⟩
  · intro i j
    refine ⟨E i j, hevalE i j, ?_⟩
    intro T hT
    have hspan :
        Submodule.span ℂ (Set.range (fun t : ℤ × Poly => evalP a (σ (v t.1)) t.2)) ≤
          LinearMap.eqLocus T.toLinearMap (E i j).toLinearMap := by
      apply Submodule.span_le.2
      rintro _ ⟨⟨q, P⟩, rfl⟩
      change T (evalP a (σ (v q)) P) = E i j (evalP a (σ (v q)) P)
      rw [hT, hevalE]
    have hclosed : IsClosed {y : W | T y = E i j y} :=
      isClosed_eq T.continuous (E i j).continuous
    have hclosure := closure_minimal
      (show (↑(Submodule.span ℂ (Set.range (fun t : ℤ × Poly =>
        evalP a (σ (v t.1)) t.2))) : Set W) ⊆ {y : W | T y = E i j y} from
          fun _ hy => hspan hy) hclosed
    rw [hd.closure_eq] at hclosure
    ext y
    exact hclosure (Set.mem_univ y)
  · intro y
    simpa only [hE, hH, map_smul] using om349152_map_sum σ (hG (σ.symm y))
  · intro y
    simpa only [hpow, map_smul] using om349152_map_sum σ (hU (σ.symm y))
