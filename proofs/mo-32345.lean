import OMAStatements.S_mo_32345

open OMA.S_mo_32345

private lemma sparse_sub {I : Type} {k l : ℕ} {x y : E I}
    (hx : Sparse k x) (hy : Sparse l y) : Sparse (k + l) (x - y) := by
  classical
  rcases hx with ⟨sx, hsx, hx⟩
  rcases hy with ⟨sy, hsy, hy⟩
  refine ⟨sx ∪ sy, ?_, ?_⟩
  · calc
      (sx ∪ sy).card ≤ sx.card + sy.card := Finset.card_union_le _ _
      _ ≤ k + l := Nat.add_le_add hsx hsy
  · intro i hi
    have hix : i ∉ sx := fun h => hi (Finset.mem_union_left _ h)
    have hiy : i ∉ sy := fun h => hi (Finset.mem_union_right _ h)
    simp [hx i hix, hy i hiy]

private lemma sense_sub {V F : Type} {C : Finset (Finset V)}
    (profile : Finset V → E F) (x y : E C) :
    sense profile (x - y) = sense profile x - sense profile y := by
  simp [sense, sub_smul, Finset.sum_sub_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_32345.main := by
  classical
  intro V F T _ _ C profile
  constructor
  · intro k a ha hrip x est data ε hx hest hdata hmin t
    have hz : Sparse (2 * k) (est t - x t) := by
      simpa only [two_mul] using sparse_sub (hest t) (hx t)
    have hbound := hrip t (est t - x t) hz
    have hest_data : dist (sense (profile t) (est t)) (data t) ≤ ε t :=
      (hmin t (x t) (hx t)).trans (hdata t)
    have hmain : a * dist (est t) (x t) ≤ 2 * ε t := by
      calc
        a * dist (est t) (x t) = a * ‖est t - x t‖ := by rw [dist_eq_norm]
        _ ≤ ‖sense (profile t) (est t - x t)‖ := hbound
        _ = ‖(sense (profile t) (est t) - data t) -
            (sense (profile t) (x t) - data t)‖ := by
          rw [sense_sub]
          congr 1
          abel
        _ ≤ ‖sense (profile t) (est t) - data t‖ +
            ‖sense (profile t) (x t) - data t‖ := norm_sub_le _ _
        _ = dist (sense (profile t) (est t)) (data t) +
            dist (sense (profile t) (x t)) (data t) := by
          rw [dist_eq_norm, dist_eq_norm]
        _ ≤ ε t + ε t := add_le_add hest_data (hdata t)
        _ = 2 * ε t := by ring
    apply (le_div_iff₀ ha).2
    simpa [mul_comm] using hmain
  · intro t c d hcd hprof
    rintro ⟨decode, hdecode⟩
    let e : C → E C := fun b => EuclideanSpace.single b (1 : ℝ)
    have he (b : C) : Sparse 1 (e b) := by
      refine ⟨{b}, by simp, ?_⟩
      intro i hi
      have hib : i ≠ b := by simpa using hi
      simp [e, hib, Ne.symm hib]
    have hs (b : C) : sense (profile t) (e b) = profile t b.val := by
      simp [sense, e]
    have hsame : sense (profile t) (e c) = sense (profile t) (e d) := by
      rw [hs c, hs d, hprof]
    have heq : e c = e d := by
      calc
        e c = decode (sense (profile t) (e c)) := (hdecode (e c) (he c)).symm
        _ = decode (sense (profile t) (e d)) := congrArg decode hsame
        _ = e d := hdecode (e d) (he d)
    have hbad := congrArg (fun z : E C => z.ofLp c) heq
    have hval : (1 : ℝ) = 0 := by
      simpa [e, hcd, Ne.symm hcd] using hbad
    exact one_ne_zero hval
