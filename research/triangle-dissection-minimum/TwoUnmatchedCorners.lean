import TwoPositiveChambers

open Fig8 TriLower.LatticeTable
namespace TriLower.TwoUnmatched

/-- An upright lattice tile has a vertex at a corner of the outer triangle. -/
def TouchesOuterCorner (D : ℕ) (q : Tile) : Prop :=
  (q.a=0 ∧ q.b=0) ∨ ((q.a=0 ∨ q.b=0) ∧ q.a+q.b+q.d=D)

theorem touchesOuterCorner_iff_vertex {D : ℕ} {q : Tile} (h : Bounded D q) (s : 0 < q.d) :
    TouchesOuterCorner D q ↔ ∃ r : Fin 3,
      JunctionRay.corner q r = (0,0) ∨ JunctionRay.corner q r = ((D : ℤ),0) ∨
      JunctionRay.corner q r = (0,(D : ℤ)) := by
  obtain ⟨x,y,z⟩ := h
  simp only [min_eq_left s.le,max_eq_right s.le,add_zero] at x y z
  constructor
  · rintro (⟨ha,hb⟩ | ⟨ha|hb,ht⟩)
    · exact ⟨0,Or.inl (by simp [JunctionRay.corner,ha,hb])⟩
    · refine ⟨2,Or.inr (Or.inr ?_)⟩
      simp [JunctionRay.corner,ha] at ht ⊢
      exact ht
    · refine ⟨1,Or.inr (Or.inl ?_)⟩
      simp [JunctionRay.corner,hb] at ht ⊢
      exact ht
  · rintro ⟨r,hr⟩
    unfold TouchesOuterCorner
    fin_cases r <;> simp [JunctionRay.corner] at hr <;> omega

@[simp] theorem touchesOuterCorner_rotate (D : ℕ) (q : Tile) :
    TouchesOuterCorner D (rotate D q) ↔ TouchesOuterCorner D q := by
  unfold TouchesOuterCorner rotate
  simp only
  omega

private theorem corners_normal {n D : ℕ} {a b : Fin n} {T : Fin n → Tile} {ι : Type*}
    [Fintype ι] (P : FullPairing T a b ι) (C : CertifiedTable D T)
    (nf : Normalized D (T a) (T b)) (pa : 0<(T a).d) (pb : 0<(T b).d)
    (small : Fintype.card ι < 18) : TouchesOuterCorner D (T a) ∧ TouchesOuterCorner D (T b) := by
  have single : ¬(0<(T b).a ∧ 0<(T b).b) := fun ⟨hx,hy⟩ =>
    (not_le.mpr small) (P.eighteen_le_of_two_chambers C nf pa pb hx hy)
  obtain ⟨aa,ab,ba,bb,split,total⟩ := nf
  exact ⟨Or.inl ⟨aa,ab⟩, Or.inr ⟨by omega,by omega⟩⟩

/-- If fewer than eighteen full geometric pairs leave two complementary tiles, each
of these two tiles must occupy an outer corner. -/
theorem FullPairing.outer_corners_of_lt_eighteen {n D : ℕ} {a b : Fin n} {T : Fin n → Tile}
    {ι : Type*} [Fintype ι] (P : FullPairing T a b ι) (C : CertifiedTable D T)
    (ne : a ≠ b) (total : (T a).d + (T b).d = D) (small : Fintype.card ι < 18) :
    TouchesOuterCorner D (T a) ∧ TouchesOuterCorner D (T b) := by
  have bound (i : Fin n) : (T i).d ≤ D := by
    obtain ⟨x,y,w⟩ := C.bounded i
    by_cases h : 0≤(T i).d
    · simp only [min_eq_left h,max_eq_right h,add_zero] at x y w
      omega
    · omega
  have pa : 0<(T a).d := by have := bound b; have := C.nonzero a; omega
  have pb : 0<(T b).d := by have := bound a; have := C.nonzero b; omega
  obtain ⟨j,hj,h⟩ := normalize (C.bounded a) (C.bounded b) pa pb (C.separated a b ne) total
  interval_cases j
  · rcases h with h|h
    · exact corners_normal P C h pa pb small
    · exact (corners_normal P.exchange C h pb pa small).symm
  · rcases h with h|h
    · have z := corners_normal (P.rotated D) (rotate_certificate C) h pa pb small
      simpa only [Function.comp_apply,touchesOuterCorner_rotate] using z
    · have z := (corners_normal (P.exchange.rotated D) (rotate_certificate C) h pb pa small).symm
      simpa only [Function.comp_apply,touchesOuterCorner_rotate] using z
  · rcases h with h|h
    · have z := corners_normal ((P.rotated D).rotated D)
        (rotate_certificate (rotate_certificate C)) h pa pb small
      simpa only [Function.comp_apply,touchesOuterCorner_rotate] using z
    · have z := (corners_normal ((P.exchange.rotated D).rotated D)
        (rotate_certificate (rotate_certificate C)) h pb pa small).symm
      simpa only [Function.comp_apply,touchesOuterCorner_rotate] using z

/-- A complementary tile missing every outer corner requires at least eighteen pairs. -/
theorem FullPairing.eighteen_le_of_noncorner {n D : ℕ} {a b : Fin n} {T : Fin n → Tile}
    {ι : Type*} [Fintype ι] (P : FullPairing T a b ι) (C : CertifiedTable D T)
    (ne : a ≠ b) (total : (T a).d + (T b).d = D)
    (miss : ¬TouchesOuterCorner D (T a) ∨ ¬TouchesOuterCorner D (T b)) : 18 ≤ Fintype.card ι := by
  by_contra! small
  obtain ⟨la,lb⟩ := P.outer_corners_of_lt_eighteen C ne total small
  exact miss.elim (fun h => h la) (fun h => h lb)

end TriLower.TwoUnmatched
