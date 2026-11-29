import OMAStatements.S_mo_358282

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358282.main) := by
  intro hmain
  let R : Subring (Polynomial (Polynomial ℚ)) :=
    { carrier := {f | ∃ c : ℚ, f.coeff 0 = Polynomial.C c}
      mul_mem' := fun {f g} ⟨a, ha⟩ ⟨b, hb⟩ =>
        ⟨a * b, by simp [ha, hb]⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := fun {f g} ⟨a, ha⟩ ⟨b, hb⟩ =>
        ⟨a + b, by simp [ha, hb]⟩
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := fun {f} ⟨a, ha⟩ =>
        ⟨-a, by simp [ha]⟩ }
  let x : R := ⟨Polynomial.X, ⟨0, by simp⟩⟩
  let y : R := ⟨Polynomial.C Polynomial.X * Polynomial.X, ⟨0, by simp⟩⟩
  have hx : x ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : R => f.1.coeff 1) h0
    simp [x] at h1
  have hy : y ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : R => (f.1.coeff 1).coeff 1) h0
    simp [y] at h1
  have hxy : ∀ g : R, g ∈ (Ideal.span {x} ⊓ Ideal.span {y} : Ideal R) →
      g.1.coeff 0 = 0 ∧ g.1.coeff 1 = 0 := by
    rintro g ⟨hgx, hgy⟩
    rcases Ideal.mem_span_singleton.mp hgx with ⟨r, hr⟩
    rcases Ideal.mem_span_singleton.mp hgy with ⟨s, hs⟩
    have hgx1 : g.1 = Polynomial.X * r.1 := congrArg Subtype.val hr
    have hgy1 : g.1 = Polynomial.C Polynomial.X * Polynomial.X * s.1 := congrArg Subtype.val hs
    have h0 : g.1.coeff 0 = 0 := by
      rw [hgx1, Polynomial.coeff_X_mul_zero]
    rcases r.2 with ⟨c, hc⟩
    have h1r : g.1.coeff 1 = Polynomial.C c := by
      rw [hgx1, Polynomial.coeff_X_mul, hc]
    have h1s : g.1.coeff 1 = Polynomial.X * s.1.coeff 0 := by
      rw [hgy1, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    have hc0 : c = 0 := by
      have h := congrArg (fun p : Polynomial ℚ => p.coeff 0) (h1r.symm.trans h1s)
      simpa [Polynomial.coeff_X_mul_zero] using h
    rw [hc0, map_zero] at h1r
    exact ⟨h0, h1r⟩
  obtain ⟨S, hS⟩ := hmain R x y hx hy
  let d : ℕ := S.sup fun g => (g.1.coeff 2).natDegree
  let D : ℕ := d + 1
  have hall : ∀ h : R, h ∈ Ideal.span (S : Set R) → (h.1.coeff 2).coeff D = 0 := by
    intro h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · intro g hg
      have hlt : (g.1.coeff 2).natDegree < D :=
        Nat.lt_succ_of_le
          (Finset.le_sup (f := fun g : R => (g.1.coeff 2).natDegree) (Finset.mem_coe.mp hg))
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    · simp
    · intro a b _ _ ha hb
      change ((a.1 + b.1).coeff 2).coeff D = 0
      simp [ha, hb]
    · intro r g hg hgd
      have hgm : g ∈ (Ideal.span {x} ⊓ Ideal.span {y} : Ideal R) := hS ▸ hg
      obtain ⟨hg0, hg1⟩ := hxy g hgm
      rcases r.2 with ⟨c, hc⟩
      have h2 : (r.1 * g.1).coeff 2 = Polynomial.C c * g.1.coeff 2 := by
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => r.1.coeff i * g.1.coeff j) 2]
        simp [Finset.sum_range_succ, hg0, hg1, hc]
      change ((r.1 * g.1).coeff 2).coeff D = 0
      rw [h2, Polynomial.coeff_C_mul, hgd, mul_zero]
  let w : R := ⟨Polynomial.C (Polynomial.X ^ D) * Polynomial.X ^ 2, ⟨0, by simp⟩⟩
  have hwx : w ∈ Ideal.span {x} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨Polynomial.C (Polynomial.X ^ D) * Polynomial.X, ⟨0, by simp⟩⟩, ?_⟩
    apply Subtype.ext
    change Polynomial.C (Polynomial.X ^ D) * Polynomial.X ^ 2 =
      Polynomial.X * (Polynomial.C (Polynomial.X ^ D) * Polynomial.X)
    ring
  have hwy : w ∈ Ideal.span {y} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨Polynomial.C (Polynomial.X ^ d) * Polynomial.X, ⟨0, by simp⟩⟩, ?_⟩
    apply Subtype.ext
    change Polynomial.C (Polynomial.X ^ (d + 1)) * Polynomial.X ^ 2 =
      Polynomial.C Polynomial.X * Polynomial.X * (Polynomial.C (Polynomial.X ^ d) * Polynomial.X)
    rw [pow_succ', map_mul]
    ring
  have hw_zero : (w.1.coeff 2).coeff D = 0 := hall w (hS.symm ▸ ⟨hwx, hwy⟩)
  have hw_one : (w.1.coeff 2).coeff D = 1 := by
    dsimp only [w]
    rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.coeff_X_pow_self]
  rw [hw_one] at hw_zero
  exact one_ne_zero hw_zero
