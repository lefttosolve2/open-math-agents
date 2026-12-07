import OMAStatements.S_mo_314531
open OMA.S_mo_314531
private lemma pd {m} {v : A m} (hv : v ≠ 0) : 0 < dot v v := by
  rw [dot, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun hh => hv (Prod.ext h hh)
    positivity
  · positivity
private lemma sd {m} (u v : A m) : dot u v = dot v u := by simp only [dot, real_inner_comm (x := u.1) (y := v.1), real_inner_comm (x := u.2) (y := v.2)]
private lemma lin {m} (a b : ℝ) (u v w : A m) : dot (a • u - b • v) w = a * dot u w - b * dot v w := by
  change inner ℝ (a • u.1 - b • v.1) w.1 + inner ℝ (a • u.2 - b • v.2) w.2 = _
  simp only [dot, inner_sub_left, real_inner_smul_left]; ring
theorem OMA.solution : type_of% @OMA.S_mo_314531.main := by
  intro m hm
  have hp0 : 0 < m := by have : m = 2 ∨ m = 4 := hm; omega
  constructor
  · let J : A m → A m := fun x => (-x.2,x.1)
    refine ⟨fun _ => J, ?_, ?_, ?_, ?_⟩
    · exact fun i x hx => ⟨J, by dsimp [J]; fun_prop, Filter.Eventually.of_forall fun _ => rfl⟩
    · intro i x hx
      simp [J, dot, real_inner_comm x.2 x.1]
    · refine fun x hx => linearIndependent_unique_iff.2 fun h => ?_
      simp [J, Prod.ext_iff] at h
      simp [sphere, dot, h] at hx
    · exact fun i j hij => (hij (Subsingleton.elim i j)).elim
  · intro k hk
    by_contra! h
    obtain ⟨X, -, -, hi, hc⟩ := hk
    let a : Fin m := ⟨0,hp0⟩
    let p : A m := (EuclideanSpace.single a 1, 0)
    have hp : p ∈ sphere m := by change dot p p = 1; simp [dot,p]
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,h⟩
    have hij : i ≠ j := by simp [i,j]
    let u := X i p
    let v := X j p
    have hv : 0 < dot v v := pd ((hi p hp).ne_zero j)
    let w := dot v v • u - dot u v • v
    have hz : dot w u = 0 := hc i j hij p hp
    have hz' : dot w v = 0 := by dsimp only [w]; rw [lin]; ring
    have hh : w = 0 := by
      by_contra hn
      have ht := pd hn
      have hw : dot w w = dot v v * dot u w - dot u v * dot v w := lin _ _ _ _ _
      rw [sd u w, sd v w, hz, hz'] at hw
      linarith
    have hr := Fintype.linearIndependent_iff.mp (hi p hp) (fun l => (if l = i then dot v v else 0) - (if l = j then dot u v else 0))
    have hs := hr (by simpa [sub_smul,Finset.sum_sub_distrib,ite_smul] using hh) i
    simp [hij] at hs
    linarith
