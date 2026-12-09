import PhysicalLatticeTable

/-! A medial inverted tile partitions the other rows of a certified lattice table. -/

open Fig8

namespace TriLower.LatticeTable.Medial

def central (d : ℕ) : Tile := ⟨d, d, -(d : ℤ)⟩

def ox (d : ℕ) (k : Fin 3) : ℤ := if k = 1 then d else 0
def oy (d : ℕ) (k : Fin 3) : ℤ := if k = 2 then d else 0

def localTile (d : ℕ) (k : Fin 3) (t : Tile) : Tile :=
  ⟨t.a - ox d k, t.b - oy d k, t.d⟩

def CornerFits (d : ℕ) (k : Fin 3) (t : Tile) : Prop := Bounded d (localTile d k t)

instance (d : ℕ) (k : Fin 3) (t : Tile) : Decidable (CornerFits d k t) :=
  inferInstanceAs (Decidable (Bounded d (localTile d k t)))

theorem corners_disjoint {d : ℕ} {t : Tile} (nz : t.d ≠ 0) {k l : Fin 3}
    (hk : CornerFits d k t) (hl : CornerFits d l t) : k = l := by
  fin_cases k <;> fin_cases l <;> first | rfl |
    (simp [CornerFits, Bounded, localTile, ox, oy] at hk hl; omega)

theorem unique_corner {d n : ℕ} {T : Fin n → Tile} (C : CertifiedTable (2*d) T)
    {m i : Fin n} (hm : T m = central d) (hi : i ≠ m) : ∃! k, CornerFits d k (T i) := by
  have sep := C.separated i m hi
  have hb := C.bounded i
  have nz := C.nonzero i
  rw [hm] at sep
  simp [Separated, central] at sep
  simp [Bounded] at hb
  have h : CornerFits d 0 (T i) ∨ CornerFits d 1 (T i) ∨ CornerFits d 2 (T i) := by
    simp [CornerFits, Bounded, localTile, ox, oy]
    omega
  rcases h with h | h | h
  · exact ⟨0, h, fun _ hk => corners_disjoint nz hk h⟩
  · exact ⟨1, h, fun _ hk => corners_disjoint nz hk h⟩
  · exact ⟨2, h, fun _ hk => corners_disjoint nz hk h⟩


def cornerRows {n : ℕ} (d : ℕ) (T : Fin n → Tile) (m : Fin n) (k : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i ≠ m ∧ CornerFits d k (T i))

private theorem inside_local (d : ℕ) (k : Fin 3) (t : Tile) (x y : ℝ) :
    inside (localTile d k t) x y ↔ inside t (x + ox d k) (y + oy d k) := by
  by_cases h : 0 ≤ t.d <;> simp only [inside, localTile, h, ↓reduceIte, Int.cast_sub] <;>
    constructor <;> rintro ⟨ha, hb, hc⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem contained {d : ℕ} {t : Tile} {x y : ℝ} (h : Bounded d t) (hxy : inside t x y) :
    0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ d := by
  have hb : (0 : ℝ) ≤ t.a + min 0 (t.d : ℝ) ∧ 0 ≤ t.b + min 0 (t.d : ℝ) ∧
      (t.a : ℝ) + t.b + max 0 (t.d : ℝ) ≤ d := by unfold Bounded at h; exact_mod_cast h
  by_cases hsign : 0 ≤ t.d
  · have hs : (0 : ℝ) ≤ t.d := by exact_mod_cast hsign
    simp only [min_eq_left hs, max_eq_right hs, add_zero] at hb
    simp [inside, hsign] at hxy
    obtain ⟨_, _, _⟩ := hb
    obtain ⟨_, _, _⟩ := hxy
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hs : (t.d : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hsign)
    simp only [min_eq_right hs, max_eq_left hs, add_zero] at hb
    simp [inside, hsign] at hxy
    obtain ⟨_, _, _⟩ := hb
    obtain ⟨_, _, _⟩ := hxy
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem corner_of_interior {d : ℕ} {t : Tile} {k l : Fin 3} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hs : x+y < d)
    (ht : inside t (x + ox d k) (y + oy d k)) (hl : CornerFits d l t) : k = l := by
  have hxyl : inside (localTile d l t) (x + ox d k - ox d l) (y + oy d k - oy d l) :=
    (inside_local _ _ _ _ _).2 (by simpa only [sub_add_cancel] using ht)
  have ⟨ha, hb, hc⟩ := contained hl hxyl
  fin_cases k <;> fin_cases l <;> first | rfl | (simp [ox, oy] at ha hb hc; linarith)

private theorem strict_corner_cover {d n : ℕ} {T : Fin n → Tile} (C : CertifiedTable (2*d) T)
    {m : Fin n} (hm : T m = central d) (k : Fin 3) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hs : x+y < d) :
    ∃ i ∈ cornerRows d T m k, inside (localTile d k (T i)) x y := by
  have global_mem : 0 ≤ x+(ox d k : ℝ) ∧ 0 ≤ y+(oy d k : ℝ) ∧
      x+(ox d k : ℝ)+(y+(oy d k : ℝ)) ≤ (2*d : ℕ) := by
    fin_cases k <;> simp [ox, oy] <;> exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨i, hi⟩ := C.cover _ _ global_mem.1 global_mem.2.1 global_mem.2.2
  have hd : 0 < (d : ℤ) := by exact_mod_cast (show (0 : ℝ) < d by linarith)
  have him : i ≠ m := by
    rintro rfl
    rw [hm] at hi
    fin_cases k <;> simp [inside, central, ox, oy, show d ≠ 0 by omega] at hi <;> linarith
  obtain ⟨l, hl, _⟩ := unique_corner C hm him
  have hkl := corner_of_interior hx hy hs hi hl
  subst l
  exact ⟨i, by simpa [cornerRows] using And.intro him hl, (inside_local ..).2 hi⟩

private theorem extend_cover {d n : ℕ} (hd : 0 < (d : ℝ)) {T : Fin n → Tile}
    (cover : ∀ x y : ℝ, 0 < x → 0 < y → x+y < d → ∃ i, inside (T i) x y)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ d) : ∃ i, inside (T i) x y := by
  let X (s : ℝ) := (1-s)*x + s*(d/3 : ℝ)
  let Y (s : ℝ) := (1-s)*y + s*(d/3 : ℝ)
  let F (i : Fin n) := {s : ℝ | inside (T i) (X s) (Y s)}
  have hF : IsClosed (⋃ i, F i) := by
    apply isClosed_iUnion_of_finite
    intro i
    by_cases h : 0 ≤ (T i).d <;> simp only [F, inside, h, ↓reduceIte, Set.ofPred_and, X, Y] <;>
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ ⋃ i, F i := by
    intro s hs'
    obtain ⟨hs0, hs1⟩ := hs'
    apply Set.mem_iUnion.mpr
    apply cover
    · dsimp [X]
      positivity
    · dsimp [Y]
      positivity
    · dsimp [X,Y]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) (sub_nonneg.mpr hs), mul_pos hs0 hd]
  have hz : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (closure_minimal hsub hF hz)
  exact ⟨i, by simpa [F, X, Y] using hi⟩

theorem corner_certificate {d n : ℕ} {T : Fin n → Tile} (C : CertifiedTable (2*d) T)
    {m : Fin n} (hm : T m = central d) (k : Fin 3) :
    ∃ E : Fin (cornerRows d T m k).card ≃ ↥(cornerRows d T m k),
      CertifiedTable d (fun h => localTile d k (T (E h).1)) := by
  let G := cornerRows d T m k
  let E : Fin G.card ≃ ↥G := (G.orderIsoOfFin rfl).toEquiv
  refine ⟨E, ⟨fun h => C.nonzero (E h).1, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    apply C.unique
    exact fun h => hij (E.injective (Subtype.ext h))
  · intro i
    exact (Finset.mem_filter.mp (E i).2).2.2
  · intro i j hij
    have h := C.separated (E i).1 (E j).1 (fun h => hij (E.injective (Subtype.ext h)))
    simp only [Separated, localTile] at *
    omega
  · have nz := C.nonzero m
    rw [hm] at nz
    have hd : 0 < d := by change -(d : ℤ) ≠ 0 at nz; omega
    apply extend_cover (by exact_mod_cast hd)
    intro x y hx hy hs
    obtain ⟨i, hi, hin⟩ := strict_corner_cover C hm k hx hy hs
    exact ⟨E.symm ⟨i,hi⟩, by simpa only [Equiv.apply_symm_apply] using hin⟩

end TriLower.LatticeTable.Medial
