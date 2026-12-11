import OMAStatements.S_mo_244635

-- Reduction mo-244635.R1 of A question about smooth convex lattice polygons
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_244635_R1

open OMA.S_mo_244635 Set

private theorem linear_le_on_hull {s : Set Plane} {a b c : ℝ}
    (h : ∀ x ∈ s, a * x.1 + b * x.2 ≤ c) :
    ∀ x ∈ convexHull ℝ s, a * x.1 + b * x.2 ≤ c := by
  have hconv : Convex ℝ {x : Plane | a * x.1 + b * x.2 ≤ c} := by
    intro x hx y hy r t hr ht hrt
    change a * x.1 + b * x.2 ≤ c at hx
    change a * y.1 + b * y.2 ≤ c at hy
    change a * (r * x.1 + t * y.1) + b * (r * x.2 + t * y.2) ≤ c
    calc
      _ = r * (a * x.1 + b * x.2) + t * (a * y.1 + b * y.2) := by ring
      _ ≤ r * c + t * c := add_le_add (mul_le_mul_of_nonneg_left hx hr)
        (mul_le_mul_of_nonneg_left hy ht)
      _ = c := by rw [← add_mul, hrt, one_mul]
  exact fun _ hx => convexHull_min h hconv hx

private theorem linear_lt_of_interior {s : Set Plane} {a b c : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0) (h : ∀ x ∈ s, a * x.1 + b * x.2 ≤ c)
    {x : Plane} (hx : x ∈ interior s) : a * x.1 + b * x.2 < c := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let w : Plane := (a, b)
  let t : ℝ := r / (‖w‖ + 1)
  have hden : 0 < ‖w‖ + 1 := by positivity
  have ht : 0 < t := div_pos hr hden
  have hdist : dist (x + t • w) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  have h' := h _ (interior_subset (hball hdist))
  change a * (x.1 + t * a) + b * (x.2 + t * b) ≤ c at h'
  have hpos : 0 < a * a + b * b := by
    rcases hne with ha | hb
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg b)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg a) (mul_self_pos.mpr hb)
  calc
    _ < a * x.1 + b * x.2 + t * (a * a + b * b) := lt_add_of_pos_right _ (mul_pos ht hpos)
    _ ≤ c := by convert h' using 1; ring

private theorem embed_injective : Function.Injective embed := by
  intro x y h
  apply Prod.ext
  · have h' : (x.1 : ℝ) = (y.1 : ℝ) := congrArg Prod.fst h
    exact_mod_cast h'
  · have h' : (x.2 : ℝ) = (y.2 : ℝ) := congrArg Prod.snd h
    exact_mod_cast h'

private theorem real_det_of_embed (a b c : Lattice) :
    (embed b - embed a).1 * (embed c - embed a).2 -
      (embed b - embed a).2 * (embed c - embed a).1 = (det (b - a) (c - a) : ℝ) := by
  simp only [embed, det, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul]

private theorem edge_bound {m : ℕ} {v : Fin (m + 3) → Lattice}
    (hv : SmoothConvexVertices v) (i : Fin (m + 3)) :
    ∀ z ∈ convexHull ℝ (range fun j => embed (v j)),
      let e := v (i + 1) - v i
      (e.2 : ℝ) * z.1 - (e.1 : ℝ) * z.2 ≤
        (e.2 : ℝ) * (embed (v i)).1 - (e.1 : ℝ) * (embed (v i)).2 := by
  let e := v (i + 1) - v i
  have hvertex : ∀ j, 0 ≤ det e (v j - v i) := by
    intro j
    by_cases hi : j = i
    · subst j
      simp [det]
    by_cases hj : j = i + 1
    · subst j
      dsimp [e, det]
      ring_nf
      exact le_rfl
    exact (hv.2.1 i j hi hj).le
  intro z hz
  change (e.2 : ℝ) * z.1 - (e.1 : ℝ) * z.2 ≤
    (e.2 : ℝ) * (embed (v i)).1 - (e.1 : ℝ) * (embed (v i)).2
  have hline : ∀ x ∈ range (fun j => embed (v j)),
      (e.2 : ℝ) * x.1 + (-(e.1 : ℝ)) * x.2 ≤
        (e.2 : ℝ) * (embed (v i)).1 - (e.1 : ℝ) * (embed (v i)).2 := by
    rintro _ ⟨j, rfl⟩
    have h : (0 : ℝ) ≤ (det e (v j - v i) : ℝ) := by exact_mod_cast hvertex j
    simp only [det, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul] at h
    dsimp [embed]
    linarith
  linarith [linear_le_on_hull hline z hz]

private theorem strict_of_interior {m : ℕ} {v : Fin (m + 3) → Lattice}
    (hv : SmoothConvexVertices v) (i : Fin (m + 3)) (z : Lattice)
    (hz : embed z ∈ interior (convexHull ℝ (range fun j => embed (v j)))) :
    0 < det (v (i + 1) - v i) (z - v i) := by
  let e := v (i + 1) - v i
  have he : e.1 ≠ 0 ∨ e.2 ≠ 0 := by
    by_contra! h
    have hez : e = 0 := Prod.ext h.1 h.2
    have hi : i + 1 = i := hv.1 (sub_eq_zero.mp hez)
    have hn : (1 : Fin (m + 3)) ≠ 0 := by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
    exact hn (add_left_cancel (hi.trans (add_zero i).symm))
  have hcoeff : (e.2 : ℝ) ≠ 0 ∨ -(e.1 : ℝ) ≠ 0 := by
    rcases he with h | h
    · exact Or.inr (neg_ne_zero.mpr (Int.cast_ne_zero.mpr h))
    · exact Or.inl (Int.cast_ne_zero.mpr h)
  have h := linear_lt_of_interior hcoeff
    (c := (e.2 : ℝ) * (embed (v i)).1 - (e.1 : ℝ) * (embed (v i)).2)
    (fun x hx => by simpa only [neg_mul, ← sub_eq_add_neg] using edge_bound hv i x hx) hz
  have hdet : (0 : ℝ) < (det e (z - v i) : ℝ) := by
    simp only [det, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul]
    dsimp [embed] at h
    linarith
  exact_mod_cast hdet

private theorem primitive_mul_length (e : Lattice) :
    (Int.gcd e.1 e.2 : ℤ) • primitive e = e := by
  apply Prod.ext
  · have h := Int.ediv_mul_cancel (Int.gcd_dvd_left e.1 e.2)
    simpa [primitive, smul_eq_mul, mul_comm] using h
  · have h := Int.ediv_mul_cancel (Int.gcd_dvd_right e.1 e.2)
    simpa [primitive, smul_eq_mul, mul_comm] using h

private theorem edge_point_frontier {m : ℕ} {v : Fin (m + 3) → Lattice}
    (hv : SmoothConvexVertices v) (i : Fin (m + 3)) (k : ℤ)
    (hk : 0 ≤ k) (hk' : k ≤ (Int.gcd (v (i + 1) - v i).1 (v (i + 1) - v i).2 : ℤ)) :
    embed (v i + k • primitive (v (i + 1) - v i)) ∈
      frontier (convexHull ℝ (range fun j => embed (v j))) := by
  let e := v (i + 1) - v i
  let d : ℤ := Int.gcd e.1 e.2
  let B := v i + k • primitive e
  have he := primitive_mul_length e
  change d • primitive e = e at he
  have hdx : d * (primitive e).1 = e.1 := congrArg Prod.fst he
  have hdy : d * (primitive e).2 = e.2 := congrArg Prod.snd he
  have hcol : det e (B - v i) = 0 := by
    change e.1 * ((v i).2 + k * (primitive e).2 - (v i).2) -
      e.2 * ((v i).1 + k * (primitive e).1 - (v i).1) = 0
    rw [← hdx, ← hdy]
    ring
  refine ⟨subset_closure ?_, ?_⟩
  · have hvi : embed (v i) ∈ convexHull ℝ (range fun j => embed (v j)) :=
      subset_convexHull ℝ _ ⟨i, rfl⟩
    have hvj : embed (v (i + 1)) ∈ convexHull ℝ (range fun j => embed (v j)) :=
      subset_convexHull ℝ _ ⟨i + 1, rfl⟩
    by_cases hd : d = 0
    · have hk0 : k = 0 := by change k ≤ d at hk'; omega
      simpa [B, hk0] using hvi
    have hdpos : 0 < (d : ℝ) := by
      have hn : 0 ≤ d := by dsimp [d]; positivity
      exact_mod_cast lt_of_le_of_ne hn (Ne.symm hd)
    let t : ℝ := (k : ℝ) / d
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by exact_mod_cast hk) hdpos.le
      · apply (div_le_iff₀ hdpos).2
        change k ≤ d at hk'
        simpa only [one_mul] using (show (k : ℝ) ≤ (d : ℝ) by exact_mod_cast hk')
    have hcastx : (d : ℝ) * ((primitive e).1 : ℝ) = (e.1 : ℝ) := by exact_mod_cast hdx
    have hcasty : (d : ℝ) * ((primitive e).2 : ℝ) = (e.2 : ℝ) := by exact_mod_cast hdy
    have hbe : embed B = embed (v i) + t • (embed (v (i + 1)) - embed (v i)) := by
      apply Prod.ext
      · change (((v i).1 + k * (primitive e).1 : ℤ) : ℝ) =
          ((v i).1 : ℝ) + t * (((v (i + 1)).1 : ℝ) - ((v i).1 : ℝ))
        push_cast
        have he' : (e.1 : ℝ) = ((v (i + 1)).1 : ℝ) - ((v i).1 : ℝ) := by simp [e]
        rw [← he', ← hcastx]
        dsimp [t]
        field_simp
      · change (((v i).2 + k * (primitive e).2 : ℤ) : ℝ) =
          ((v i).2 : ℝ) + t * (((v (i + 1)).2 : ℝ) - ((v i).2 : ℝ))
        push_cast
        have he' : (e.2 : ℝ) = ((v (i + 1)).2 : ℝ) - ((v i).2 : ℝ) := by simp [e]
        rw [← he', ← hcasty]
        dsimp [t]
        field_simp
    change embed B ∈ convexHull ℝ (range fun j => embed (v j))
    rw [hbe]
    exact (convex_convexHull ℝ _).add_smul_sub_mem hvi hvj ht
  · intro hb
    have hs := strict_of_interior hv i B hb
    exact (ne_of_gt hs) hcol

private theorem gcd_one_of_det_coordinates (u w z : Lattice)
    (h : Int.gcd (det u z) (det w z) = 1) : Int.gcd z.1 z.2 = 1 := by
  let d := Int.gcd z.1 z.2
  have hdiv (v : Lattice) : (d : ℤ) ∣ det v z :=
    dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right z.1 z.2) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left z.1 z.2) _)
  have hd : d ∣ Int.gcd (det u z) (det w z) := Int.dvd_gcd (hdiv u) (hdiv w)
  exact Nat.dvd_one.mp (h ▸ hd)

private theorem coprime_in_full_residue_interval (a b s d : ℤ)
    (ha : 0 < a) (hs : s.natAbs = 1) (hd : a ≤ d + 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ d ∧ Int.gcd a (b - k * s) = 1 := by
  let k := ((b - 1) * s) % a
  let q := ((b - 1) * s) / a
  have hk : k < a := Int.emod_lt_of_pos _ ha
  have hrem : k + q * a = (b - 1) * s := Int.emod_add_ediv_mul _ _
  have hss : s * s = 1 := by
    rcases Int.natAbs_eq s with he | he
    · simp [hs] at he
      simp [he]
    · simp [hs] at he
      simp [he]
  have hbs : ((b - 1) * s) * s = b - 1 := by rw [mul_assoc, hss, mul_one]
  have hvalue : b - k * s = 1 + (q * s) * a := by
    calc
      _ = 1 + ((b - 1) * s) * s - k * s := by rw [hbs]; ring
      _ = _ := by rw [← hrem]; ring
  refine ⟨k, Int.emod_nonneg _ ha.ne', by omega, ?_⟩
  rw [hvalue, Int.gcd_add_mul_right_right, Int.gcd_one_right]

/-- The strict left halfplanes of a cyclic strictly convex polygon describe its interior. -/
def H1 : Prop :=
  ∀ (m : ℕ) (p : Fin (m + 3) → Plane), Function.Injective p →
    (∀ i j, j ≠ i → j ≠ i + 1 →
      0 < (p (i + 1) - p i).1 * (p j - p i).2 - (p (i + 1) - p i).2 * (p j - p i).1) →
    ∀ z : Plane,
      (∀ i, 0 < (p (i + 1) - p i).1 * (z - p i).2 - (p (i + 1) - p i).2 * (z - p i).1) →
      z ∈ interior (convexHull ℝ (range p))

/-- In integer edge coordinates, every prime of the normal distance excludes one residue
of the tangential coordinate. The task is to find an edge whose integer interval survives
these exclusions. The adjoint parity condition only enters through linear maximizers.
The remaining instances have no edge long enough to contain a full residue system. -/
def H2 : Prop :=
  ∀ (m : ℕ) (v : Fin (m + 3) → Lattice), SmoothConvexVertices v →
    let e := fun i => v (i + 1) - v i
    let inside := fun z : Lattice => ∀ i, 0 < det (e i) (z - v i)
    (∀ c : Lattice, ∃ y : Lattice, inside y ∧ Even y.1 ∧ Even y.2 ∧
      (∀ x, inside x → c.1 * x.1 + c.2 * x.2 ≤ c.1 * y.1 + c.2 * y.2) ∧
      (c ≠ 0 → ∃ x, inside x ∧ c.1 * x.1 + c.2 * x.2 < c.1 * y.1 + c.2 * y.2)) →
    ∀ M : Lattice, inside M → Even M.1 → Even M.2 →
      (∀ i, (Int.gcd (e i).1 (e i).2 : ℤ) + 1 < det (primitive (e i)) (M - v i)) →
      ∃ (i : Fin (m + 3)) (k : ℤ), 0 ≤ k ∧ k ≤ (Int.gcd (e i).1 (e i).2 : ℤ) ∧
        Int.gcd (det (primitive (e i)) (M - v i))
          (det (primitive (e (i + 1))) (v i - M) -
            k * det (primitive (e i)) (primitive (e (i + 1)))) = 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_244635.main := by
  intro hh hc m v hv
  dsimp only
  intro hdim _ hQ M hM hMe₁ hMe₂
  obtain ⟨W, hW⟩ := hQ
  have hturn : ∀ i j, j ≠ i → j ≠ i + 1 →
      0 < (embed (v (i + 1)) - embed (v i)).1 * (embed (v j) - embed (v i)).2 -
        (embed (v (i + 1)) - embed (v i)).2 * (embed (v j) - embed (v i)).1 := by
    intro i j hi hj
    rw [real_det_of_embed]
    exact_mod_cast hv.2.1 i j hi hj
  have hinside (z : Lattice) (hz : ∀ i, 0 < det (v (i + 1) - v i) (z - v i)) :
      embed z ∈ interior (convexHull ℝ (range fun i => embed (v i))) := by
    apply hh m (fun i => embed (v i)) (embed_injective.comp hv.1) hturn
    intro i
    rw [real_det_of_embed]
    exact_mod_cast hz i
  have hdouble (w : Lattice) : embed (2 • w : Lattice) = (2 : ℝ) • embed w := by
    simp [embed, two_smul]
  have hWinside (w : Lattice) (hw : w ∈ W) :
      embed (2 • w : Lattice) ∈ interior (convexHull ℝ (range fun i => embed (v i))) := by
    have hsubset : interiorPolygon (convexHull ℝ (range fun i => embed (v i))) ⊆
        interior (convexHull ℝ (range fun i => embed (v i))) := by
      apply convexHull_min _ (convex_convexHull ℝ _).interior
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    apply hsubset
    rw [hW, hdouble]
    exact subset_convexHull ℝ _ ⟨w, hw, rfl⟩
  have hWne : W.Nonempty := by
    by_contra! he
    rw [hW, he] at hdim
    simp at hdim
  have hmaxim (c : Lattice) : ∃ y : Lattice,
      (∀ i, 0 < det (v (i + 1) - v i) (y - v i)) ∧ Even y.1 ∧ Even y.2 ∧
      (∀ x, (∀ i, 0 < det (v (i + 1) - v i) (x - v i)) →
        c.1 * x.1 + c.2 * x.2 ≤ c.1 * y.1 + c.2 * y.2) ∧
      (c ≠ 0 → ∃ x, (∀ i, 0 < det (v (i + 1) - v i) (x - v i)) ∧
        c.1 * x.1 + c.2 * x.2 < c.1 * y.1 + c.2 * y.2) := by
    obtain ⟨w, hw, hmax⟩ := W.exists_max_image
      (fun w => c.1 * (2 • w : Lattice).1 + c.2 * (2 • w : Lattice).2) hWne
    let y : Lattice := 2 • w
    let C : ℤ := c.1 * y.1 + c.2 * y.2
    have hcast (z : Lattice) :
        (c.1 : ℝ) * (embed z).1 + (c.2 : ℝ) * (embed z).2 =
          ((c.1 * z.1 + c.2 * z.2 : ℤ) : ℝ) := by simp [embed]
    have hupper : ∀ q ∈ interiorPolygon (convexHull ℝ (range fun i => embed (v i))),
        (c.1 : ℝ) * q.1 + (c.2 : ℝ) * q.2 ≤ (C : ℝ) := by
      rw [hW]
      apply linear_le_on_hull
      rintro _ ⟨z, hz, rfl⟩
      dsimp only
      rw [← hdouble, hcast]
      exact_mod_cast hmax z hz
    refine ⟨y, fun i => strict_of_interior hv i y (hWinside w hw), ?_, ?_, ?_, ?_⟩
    · exact ⟨w.1, by simp [y, two_smul]⟩
    · exact ⟨w.2, by simp [y, two_smul]⟩
    · intro x hx
      have hxQ : embed x ∈ interiorPolygon (convexHull ℝ (range fun i => embed (v i))) :=
        subset_convexHull ℝ _ ⟨x, hinside x hx, rfl⟩
      have h := hupper _ hxQ
      rw [hcast] at h
      exact_mod_cast h
    · intro hc0
      by_contra! hn
      have hnonzero : (c.1 : ℝ) ≠ 0 ∨ (c.2 : ℝ) ≠ 0 := by
        by_contra! h
        exact hc0 (Prod.ext (Int.cast_eq_zero.mp h.1) (Int.cast_eq_zero.mp h.2))
      have hlower : ∀ q ∈ interiorPolygon (convexHull ℝ (range fun i => embed (v i))),
          (C : ℝ) ≤ (c.1 : ℝ) * q.1 + (c.2 : ℝ) * q.2 := by
        intro q hq
        rw [hW] at hq
        have hneg : ∀ x ∈ (fun z : Lattice => (2 : ℝ) • embed z) '' (W : Set Lattice),
            (-(c.1 : ℝ)) * x.1 + (-(c.2 : ℝ)) * x.2 ≤ -(C : ℝ) := by
          rintro _ ⟨z, hz, rfl⟩
          have hb := hn (2 • z) (fun i => strict_of_interior hv i _ (hWinside z hz))
          have hb' : (C : ℝ) ≤ ((c.1 * (2 • z : Lattice).1 + c.2 * (2 • z : Lattice).2 : ℤ) : ℝ) :=
            by exact_mod_cast hb
          dsimp only
          rw [← hdouble]
          linarith [hcast (2 • z)]
        linarith [linear_le_on_hull hneg q hq]
      obtain ⟨q, hq⟩ := hdim
      exact (not_lt_of_ge (hlower _ (interior_subset hq)))
        (linear_lt_of_interior hnonzero hupper hq)
  classical
  let e := fun (j : Fin (m + 3)) => v (j + 1) - v j
  have hMstrict (i : Fin (m + 3)) := strict_of_interior hv i M hM
  have hcoord : ∃ (i : Fin (m + 3)) (k : ℤ),
      0 ≤ k ∧ k ≤ (Int.gcd (e i).1 (e i).2 : ℤ) ∧
      Int.gcd (det (primitive (e i)) (M - v i))
        (det (primitive (e (i + 1))) (v i - M) -
          k * det (primitive (e i)) (primitive (e (i + 1)))) = 1 := by
    by_cases hshort : ∀ i, (Int.gcd (e i).1 (e i).2 : ℤ) + 1 < det (primitive (e i)) (M - v i)
    · exact hc m v hv hmaxim M hMstrict hMe₁ hMe₂ hshort
    push Not at hshort
    obtain ⟨i, hi⟩ := hshort
    let d : ℤ := Int.gcd (e i).1 (e i).2
    let u := primitive (e i)
    let w := primitive (e (i + 1))
    have he : d • u = e i := primitive_mul_length (e i)
    have hnormal : det (e i) (M - v i) = d * det u (M - v i) := by
      rw [← he]
      change (d * u.1) * (M.2 - (v i).2) - (d * u.2) * (M.1 - (v i).1) =
        d * (u.1 * (M.2 - (v i).2) - u.2 * (M.1 - (v i).1))
      ring
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hpos : 0 < det u (M - v i) := by
      have hp := hMstrict i
      change 0 < det (e i) (M - v i) at hp
      rw [hnormal] at hp
      exact pos_of_mul_pos_right hp hd
    obtain ⟨k, hk, hk', hg⟩ := coprime_in_full_residue_interval
      (det u (M - v i)) (det w (v i - M)) (det u w) d hpos (hv.2.2 i) hi
    exact ⟨i, k, hk, hk', hg⟩
  obtain ⟨i, k, hk, hk', hg⟩ := hcoord
  let u := primitive (e i)
  let w := primitive (e (i + 1))
  let B := v i + k • u
  refine ⟨B, edge_point_frontier hv i k hk hk', gcd_one_of_det_coordinates (-u) w (B - M) ?_⟩
  change Int.gcd (det u (M - v i)) (det w (v i - M) - k * det u w) = 1 at hg
  have hu : det (-u) (B - M) = det u (M - v i) := by
    change -u.1 * ((v i).2 + k * u.2 - M.2) - (-u.2) * ((v i).1 + k * u.1 - M.1) =
      u.1 * (M.2 - (v i).2) - u.2 * (M.1 - (v i).1)
    ring
  have hw : det w (B - M) = det w (v i - M) - k * det u w := by
    change w.1 * ((v i).2 + k * u.2 - M.2) - w.2 * ((v i).1 + k * u.1 - M.1) =
      w.1 * ((v i).2 - M.2) - w.2 * ((v i).1 - M.1) - k * (u.1 * w.2 - u.2 * w.1)
    ring
  rwa [hu, hw]

end OMA.R_mo_244635_R1
