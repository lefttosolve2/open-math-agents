import OMAStatements.S_arxiv_1901_03555

open OMA.S_arxiv_1901_03555

private lemma pair_zero_right {F V : Type*} [DivisionRing F] [StarRing F]
    [AddCommGroup V] [Module F V] (B : Form F V) (x : V) : B.pair x 0 = 0 := by
  have h := B.add_right x 0 0
  have h' : B.pair x 0 + 0 = B.pair x 0 + B.pair x 0 := by simpa using h
  exact (add_left_cancel h').symm

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555.main := by
  intro F R V _ _ _ _ _ _ B ρ hρ hreg _ _ r hloc
  have hker_r : ∀ z : V, ρ r z = 0 → z = 0 := by
    intro z hz
    let U : Submodule F V := Submodule.span F ({z} : Set V)
    have hUfin : Module.Finite F U := by
      dsimp [U]
      exact Module.Finite.span_of_finite F (Set.finite_singleton z)
    obtain ⟨W, hUW, hWfin, α, αadj, hαadj, hagree⟩ := hloc U hUfin
    have hzU : z ∈ U := Submodule.subset_span (by simp)
    have hαz : (α ⟨z, hUW hzU⟩ : V) = ρ r z := (hagree ⟨z, hzU⟩).1
    have hαzW : α ⟨z, hUW hzU⟩ = 0 := by
      apply Subtype.ext
      simpa using hαz.trans hz
    have hsub : (⟨z, hUW hzU⟩ : W) = 0 := by
      apply α.injective
      simpa using hαzW
    simpa using congrArg Subtype.val hsub
  have h_inj_r : Function.Injective (ρ r) := by
    intro x y hxy
    have hz : ρ r (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hz0 := hker_r (x - y) hz
    exact sub_eq_zero.mp hz0
  have hker_star : ∀ z : V, ρ (star r) z = 0 → z = 0 := by
    intro z hz
    by_contra hz0
    have h_exists : ∃ x, B.pair x z ≠ 0 := by
      by_contra h
      push_neg at h
      exact hz0 (B.nondegenerate z h)
    obtain ⟨x, hx⟩ := h_exists
    let U : Submodule F V := Submodule.span F ({z, x} : Set V)
    have hUfin : Module.Finite F U := by
      dsimp [U]
      exact Module.Finite.span_of_finite F (Set.Finite.insert z (Set.finite_singleton x))
    obtain ⟨W, hUW, hWfin, α, αadj, hαadj, hagree⟩ := hloc U hUfin
    have hzU : z ∈ U := Submodule.subset_span (by simp)
    have hxU : x ∈ U := Submodule.subset_span (by simp)
    have hαadj_z : (αadj ⟨z, hUW hzU⟩ : V) = ρ (star r) z := (hagree ⟨z, hzU⟩).2
    have hαadj_z0 : αadj ⟨z, hUW hzU⟩ = 0 := by
      apply Subtype.ext
      simpa using hαadj_z.trans hz
    obtain ⟨u, hu⟩ := α.surjective ⟨x, hUW hxU⟩
    have hxu : (α u : V) = x := by simpa using congrArg Subtype.val hu
    have hpair : B.pair x z = 0 := by
      calc B.pair x z = B.pair (α u : V) ((⟨z, hUW hzU⟩ : W) : V) := by rw [← hxu]
        _ = B.pair (u : V) (αadj ⟨z, hUW hzU⟩ : V) := hαadj u ⟨z, hUW hzU⟩
        _ = 0 := by
          have hzero : (αadj ⟨z, hUW hzU⟩ : V) = 0 := by
            simpa using congrArg Subtype.val hαadj_z0
          rw [hzero]
          exact pair_zero_right B (u : V)
    exact hx hpair
  have h_inj_star : Function.Injective (ρ (star r)) := by
    intro x y hxy
    have hz : ρ (star r) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hz0 := hker_star (x - y) hz
    exact sub_eq_zero.mp hz0
  obtain ⟨s, hs⟩ := hreg r
  have hBA : ρ s * ρ r = 1 := by
    ext x
    apply h_inj_r
    have hx : ρ r (ρ s (ρ r x)) = ρ r x := by
      have h : ρ r * ρ s * ρ r = ρ r := by
        simpa [map_mul] using congrArg ρ hs
      simpa using congrArg (fun f : Module.End F V => f x) h
    simpa using hx
  have hsr : s * r = 1 := by
    apply hρ
    simpa [map_mul] using hBA
  obtain ⟨t, ht⟩ := hreg (star r)
  have hBA_star : ρ t * ρ (star r) = 1 := by
    ext x
    apply h_inj_star
    have hx : ρ (star r) (ρ t (ρ (star r) x)) = ρ (star r) x := by
      have h : ρ (star r) * ρ t * ρ (star r) = ρ (star r) := by
        simpa [map_mul] using congrArg ρ ht
      simpa using congrArg (fun f : Module.End F V => f x) h
    simpa using hx
  have hts : t * star r = 1 := by
    apply hρ
    simpa [map_mul] using hBA_star
  have hrt : r * star t = 1 := by
    have := congrArg star hts
    simpa [star_mul, star_star] using this
  have h_eq : s = star t := by
    calc s = s * 1 := by rw [mul_one]
      _ = s * (r * star t) := by rw [hrt]
      _ = (s * r) * star t := by rw [mul_assoc]
      _ = 1 * star t := by rw [hsr]
      _ = star t := by rw [one_mul]
  have hrs : r * s = 1 := by
    rw [h_eq, hrt]
  exact ⟨⟨r, s, hrs, hsr⟩, rfl⟩
