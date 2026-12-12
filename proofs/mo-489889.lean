import OMAStatements.S_mo_489889
import Mathlib

-- Credit: @treybeathard-jpg
/-!
## Geometry of the coordinate model

Write ζ = exp(π i/3), so ζ² = ζ − 1. All oriented flat two-tori, up to
similarity, are ℂ/(ℤ + ℤτ), τ = x+yζ with y>0. Use a simplicial complex
homeomorphic to the surface, with geodesic edges and a common positive
length. The following explains why the coordinate model in the statement
counts exactly these triangulations.

Lift the complex to the plane. Each triangle is a disc with three straight
sides, hence fills its ordinary Euclidean triangle by the Jordan curve
theorem. Adjacent triangles lie on opposite sides of a common edge, so the
other vertex is forced by reflection. Fix one lifted face and carry it by
a direct similarity onto the face with vertices 0,1,ζ. Propagating across
edges gives the entire standard tiling, since the adjacency graph of its
triangles is connected. Its translation group consists exactly of shifts
by ℤ[ζ]. Thus the new periods are u and v=τu with u nonzero, in ℤ[ζ].
The lattice index is det(u,v)>0, and there are two faces per vertex by
counting incidences (six corners around each vertex, three per face).

Conversely the triangular tiling descends by such translations. A genuine
simplicial surface has an embedded vertex star, so its six neighbors must
be distinct from each other and from the center. This condition suffices.
Around each lifted vertex the projection is injective on the seven vertices
of the star. Two edges or faces with the same projected vertices can be
translated to have a common lifted vertex. Their remaining vertices then
coincide by this injectivity, so the edges or faces are already in the
same orbit. Consequently the quotient is simplicial, with the prescribed
flat geometry. In fact its edges are uniquely minimizing, since every
nonzero period has length greater than two by the star-difference lemma.

## Arithmetic proved below

All admissible denominators are multiples in ℤ[ζ] of a shortest one. Divide
in the plane and round the two coordinates separately. The squared length
of the rounding error is at most 3/4, so a nonzero remainder would be a
shorter denominator. Multiplying by k scales all squared lengths and the
area by N(k). The positive norms through 7 are 1,3,4,7. This explains why
the primitive index is multiplied by 7, 3 or 1. For instance the triangular
torus has primitive periods 1,ζ and needs exactly 14 faces. For the square
torus τ=i, y=2/√3 is irrational, so the invariant is infinite.

## Other dimensions (geometric observations)

On the round sphere a regular tetrahedron projected radially gives four
faces, the minimum because each edge of one triangle needs another face
and two distinct triangles share at most one edge. In dimension d one may
minimize the number of top-dimensional simplices of a genuine triangulation
with equal geodesic edges, additionally requiring straight Euclidean lifts
in the flat case. The same simplex-boundary argument gives d+2 on the round
d-sphere for d≥2. In the flat case for d≥3 the regular Euclidean simplices
cannot meet around a codimension-two face. The interior dihedral angle θ
has cos θ=1/d (outward unit normals of different facets have product −1/d).
If an integer multiple of θ were 2π, the rational number 2 cos θ would
be an algebraic integer as a sum of two roots of unity, impossible since
0<2/d<1. These observations are separate from the Lean theorem on tori.
-/

namespace OMA.S_mo_489889
open Set
open scoped Classical

def times (k p : Pt) : Pt :=
  (k.1*p.1 - k.2*p.2, k.2*p.1 + (k.1+k.2)*p.2)

lemma norm_pos {u : Pt} (hu : u ≠ 0) : 0 < normSq u := by
  have h : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra! he
    exact hu (Prod.ext he.1 he.2)
  unfold normSq
  rcases h with h|h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (u.1 + 2*u.2)]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (2*u.1 + u.2)]

lemma norm_mul (k p : Pt) : normSq (times k p) = normSq k * normSq p := by
  simp only [times, normSq]
  ring

lemma det_mul (k u v : Pt) : det (times k u) (times k v) = det u v * normSq k := by
  simp only [times, det, normSq]
  ring

lemma period_mul (k u v m : Pt) :
    period (times k u) (times k v) m = times k (period u v m) := by
  ext <;> simp only [times, period] <;> ring

lemma times_zero (k : Pt) : times k 0 = 0 := by
  ext <;> simp [times]

lemma nz_mul {k p : Pt} (hk : k ≠ 0) (hp : p ≠ 0) : times k p ≠ 0 := by
  have hn : 0 < normSq (times k p) := by rw [norm_mul]; exact mul_pos (norm_pos hk) (norm_pos hp)
  intro he
  rw [he] at hn
  exact (show ¬ 0 < normSq 0 by decide) hn

variable {x y : ℝ} {u v p q : Pt}

lemma Fits.det_eq (h : Fits x y u v) : (det u v : ℝ) = y * normSq u := by
  unfold det normSq
  push_cast
  rw [h.2.1, h.2.2]
  ring

lemma Fits.det_pos (h : Fits x y u v) (hy : 0 < y) : 0 < det u v := by
  have he : 0 < (det u v : ℝ) := by
    rw [h.det_eq]
    exact mul_pos hy (by exact_mod_cast norm_pos h.1)
  exact_mod_cast he

lemma Fits.mul (h : Fits x y u v) {k : Pt} (hk : k ≠ 0) :
    Fits x y (times k u) (times k v) := by
  refine ⟨nz_mul hk h.1, ?_, ?_⟩ <;>
    simp only [times] <;> push_cast <;> rw [h.2.1, h.2.2] <;> ring

lemma Fits.residue (hp : Fits x y p q) (h : Fits x y u v) (k : Pt)
    (hz : p - times k u ≠ 0) : Fits x y (p - times k u) (q - times k v) := by
  refine ⟨hz, ?_, ?_⟩ <;>
    simp only [times, Prod.fst_sub, Prod.snd_sub] <;> push_cast <;>
    simp only [hp.2.1, hp.2.2, h.2.1, h.2.2] <;> ring

lemma nearest_int (a d : ℤ) (hd : 0 < d) :
    ∃ k : ℤ, -d ≤ 2 * (a - k*d) ∧ 2 * (a - k*d) ≤ d := by
  let k := (2*a+d) / (2*d)
  have hd' : 0 < 2*d := by omega
  have hl := Int.emod_nonneg (2*a+d) hd'.ne'
  have hu := Int.emod_lt_of_pos (2*a+d) hd'
  have he : (2*a+d) % (2*d) = 2*a+d - (2*d)*k := Int.emod_def _ _
  refine ⟨k, ?_, ?_⟩ <;> linarith

lemma small_residue (a b d : ℤ) (hd : 0 < d)
    (ha : -d ≤ 2*a ∧ 2*a ≤ d) (hb : -d ≤ 2*b ∧ 2*b ≤ d) :
    a^2 + a*b + b^2 < d^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ha.1),
    mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hb.1), sq_nonneg (a-b),
    sq_pos_of_pos hd]

lemma euclid (p u : Pt) (hu : u ≠ 0) : ∃ k, normSq (p - times k u) < normSq u := by
  let d := normSq u
  let a := (u.1 + u.2) * p.1 + u.2 * p.2
  let b := det u p
  have hd : 0 < d := norm_pos hu
  obtain ⟨i, hi⟩ := nearest_int a d hd
  obtain ⟨j, hj⟩ := nearest_int b d hd
  refine ⟨(i,j), (mul_lt_mul_iff_right₀ hd).mp ?_⟩
  have he : d * normSq (p - times (i,j) u) =
      (a-i*d)^2 + (a-i*d)*(b-j*d) + (b-j*d)^2 := by
    simp only [a,b,d,normSq,det,Prod.fst_sub,Prod.snd_sub,times]
    ring
  rw [he]
  simpa only [sq] using small_residue _ _ _ hd hi hj

lemma exists_primitive (h : ∃ u v, Fits x y u v) : ∃ u v, PrimitivePair x y u v := by
  have hn : ∃ n : ℕ, ∃ u v, Fits x y u v ∧ normSq u = n := by
    obtain ⟨u,v,h⟩ := h
    exact ⟨(normSq u).toNat, u,v,h, (Int.toNat_of_nonneg (norm_pos h.1).le).symm⟩
  obtain ⟨u,v,hfit,he⟩ := Nat.find_spec hn
  refine ⟨u,v,hfit,?_⟩
  intro p q hp
  have hh := Int.toNat_of_nonneg (norm_pos hp.1).le
  rw [he, ← hh]
  exact_mod_cast Nat.find_min' hn (m := (normSq p).toNat) ⟨p,q,hp,hh.symm⟩

lemma multiples (h : PrimitivePair x y u v) (hp : Fits x y p q) :
    ∃ k, k ≠ 0 ∧ p = times k u ∧ q = times k v := by
  obtain ⟨k, hk⟩ := euclid p u h.1.1
  have he : p = times k u := by
    by_contra hh
    exact hk.not_ge (h.2 _ _ (hp.residue h.1 k (sub_ne_zero.mpr hh)))
  have hn : k ≠ 0 := by
    rintro rfl
    exact hp.1 (he.trans (by ext <;> simp [times]))
  have hf := h.1.mul hn
  subst p
  refine ⟨k, hn, rfl, Prod.ext ?_ ?_⟩
  · exact_mod_cast hp.2.1.trans hf.2.1.symm
  · exact_mod_cast hp.2.2.trans hf.2.2.symm

private theorem coordinate_bounds (p : Pt) (h : normSq p < 7) :
    -3 ≤ p.1 ∧ p.1 ≤ 3 ∧ -3 ≤ p.2 ∧ p.2 ≤ 3 := by
  have hx : 3 * p.1^2 ≤ 4 * normSq p := by
    unfold normSq
    nlinarith [sq_nonneg (2 * p.2 + p.1)]
  have hy : 3 * p.2^2 ≤ 4 * normSq p := by
    unfold normSq
    nlinarith [sq_nonneg (2 * p.1 + p.2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! hp
    have hp' : p.1 ≤ -4 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -p.1 - 4 by omega) (show 0 ≤ -p.1 + 4 by omega)]
  · by_contra! hp
    have hp' : 4 ≤ p.1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ p.1 - 4 by omega) (show 0 ≤ p.1 + 4 by omega)]
  · by_contra! hp
    have hp' : p.2 ≤ -4 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -p.2 - 4 by omega) (show 0 ≤ -p.2 + 4 by omega)]
  · by_contra! hp
    have hp' : 4 ≤ p.2 := by omega
    nlinarith [mul_nonneg (show 0 ≤ p.2 - 4 by omega) (show 0 ≤ p.2 + 4 by omega)]

theorem star_diff (p : Pt) : (∃ a ∈ star, ∃ b ∈ star, a - b = p) ↔ normSq p ≤ 4 := by
  let diffs := (star ×ˢ star).image fun ab => ab.1 - ab.2
  have mem_diffs (q : Pt) : q ∈ diffs ↔ ∃ a ∈ star, ∃ b ∈ star, a - b = q := by
    simp only [diffs, Finset.mem_image, Finset.mem_product]
    exact ⟨fun ⟨⟨a,b⟩, ⟨ha,hb⟩, he⟩ => ⟨a,ha,b,hb,he⟩,
      fun ⟨a,ha,b,hb,he⟩ => ⟨(a,b),⟨ha,hb⟩,he⟩⟩
  rw [← mem_diffs]
  constructor
  · exact fun h => (show ∀ q ∈ diffs, normSq q ≤ 4 by decide) p h
  · intro hp
    rcases coordinate_bounds p (by omega) with ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨x, y⟩ := p
    change -3 ≤ x at h₁
    change x ≤ 3 at h₂
    change -3 ≤ y at h₃
    change y ≤ 3 at h₄
    interval_cases x <;> interval_cases y <;> first | decide | exact False.elim (by norm_num [normSq] at hp)

theorem norm_gap (p : Pt) : normSq p = 0 ∨ normSq p = 1 ∨ normSq p = 3 ∨ normSq p = 4 ∨ 7 ≤ normSq p := by
  by_cases h : normSq p < 7
  · rcases coordinate_bounds p h with ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨x, y⟩ := p
    change -3 ≤ x at h₁
    change x ≤ 3 at h₂
    change -3 ≤ y at h₃
    change y ≤ 3 at h₄
    interval_cases x <;> interval_cases y <;> decide
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

lemma sc_iff (u v : Pt) :
    Simplicial u v ↔ ∀ m, period u v m ≠ 0 → 4 < normSq (period u v m) := by
  constructor
  · intro h m hm
    by_contra! ht
    obtain ⟨a,ha,b,hb,he⟩ := (star_diff _).mpr ht
    exact hm (he.symm.trans (sub_eq_zero.mpr (h a ha b hb m he)))
  · intro h a ha b hb m he
    by_contra hn
    exact (h m (he ▸ sub_ne_zero.mpr hn)).not_ge ((star_diff _).mp ⟨a,ha,b,hb,he⟩)

lemma witness (u v : Pt) : ∃ k : Pt, k ≠ 0 ∧ normSq k = enlargement u v ∧
    Simplicial (times k u) (times k v) := by
  have hw : ∀ k : Pt, k ≠ 0 → normSq k = enlargement u v →
      Simplicial (times k u) (times k v) := by
    intro k _ hk
    rw [sc_iff]
    intro m hm
    rw [period_mul] at hm ⊢
    have hp : period u v m ≠ 0 := fun h0 => hm (h0 ▸ times_zero k)
    have hi := norm_pos hp
    rw [norm_mul, hk]
    unfold enlargement
    split_ifs with h₁ h₂
    · omega
    · have ha : normSq (period u v m) ≠ 1 := fun e => h₁ ⟨m,e⟩
      omega
    · have ha : normSq (period u v m) ≠ 1 := fun e => h₁ ⟨m,e⟩
      have hb : normSq (period u v m) ≠ 3 := fun e => h₂ (Or.inl ⟨m,e⟩)
      have hc : normSq (period u v m) ≠ 4 := fun e => h₂ (Or.inr ⟨m,e⟩)
      have := norm_gap (period u v m)
      omega
  have he : ∃ k : Pt, k ≠ 0 ∧ normSq k = enlargement u v := by
    unfold enlargement
    split_ifs
    · exact ⟨(2,1), by decide, by decide⟩
    · exact ⟨(1,1), by decide, by decide⟩
    · exact ⟨(1,0), by decide, by decide⟩
  obtain ⟨k,hk,hn⟩ := he
  exact ⟨k,hk,hn,hw k hk hn⟩

lemma necessary (k : Pt) (hk : k ≠ 0) (h : Simplicial (times k u) (times k v)) :
    enlargement u v ≤ normSq k := by
  have hi := norm_pos hk
  have hw : ∀ n : ℤ, 0 < n → HasLengthSq u v n → 4 < normSq k * n := by
    rintro n hn ⟨m, he⟩
    have hm : period u v m ≠ 0 := by
      intro hz
      rw [hz] at he
      have : n = 0 := he.symm.trans (by decide)
      omega
    have ht := (sc_iff _ _).mp h m ((period_mul k u v m).symm ▸ nz_mul hk hm)
    rwa [period_mul, norm_mul, he] at ht
  have hg := norm_gap k
  unfold enlargement
  split_ifs with h₁ h₂
  · have := hw 1 (by decide) h₁
    omega
  · rcases h₂ with h'|h'
    · have := hw 3 (by decide) h'
      omega
    · have := hw 4 (by decide) h'
      omega
  · omega

lemma least_count (hy : 0 < y) (h : PrimitivePair x y u v) :
    IsLeast (counts x y) (2 * det u v * enlargement u v) := by
  constructor
  · obtain ⟨k,hk,he,hs⟩ := witness u v
    refine ⟨_, _, h.1.mul hk, hs, ?_⟩
    rw [det_mul, he, mul_assoc]
  · rintro n ⟨p,q,hp,hs,rfl⟩
    obtain ⟨k,hk,rfl,rfl⟩ := multiples h hp
    rw [det_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (necessary k hk hs)
      (mul_nonneg (by decide) (h.1.det_pos hy).le)

lemma rational_iff (hy : 0 < y) :
    (counts x y).Nonempty ↔ ∃ a b d : ℤ, 0 < d ∧ (d : ℝ) * x = a ∧ (d : ℝ) * y = b := by
  constructor
  · rintro ⟨n,u,v,hu,_,_⟩
    refine ⟨(u.1+u.2)*v.1+u.2*v.2, det u v, normSq u, norm_pos hu.1, ?_, ?_⟩
    · unfold normSq
      push_cast
      rw [hu.2.1, hu.2.2]
      ring
    · rw [hu.det_eq, mul_comm]
  · rintro ⟨a,b,d,hd,hx,hy'⟩
    have hf : Fits x y (d,0) (a,b) := by
      refine ⟨fun h => hd.ne (congrArg Prod.fst h.symm), ?_, ?_⟩
      · simp [mul_comm x, hx]
      · simp [mul_comm y, hy']
    obtain ⟨u,v,h⟩ := exists_primitive ⟨_,_,hf⟩
    exact ⟨_, (least_count hy h).1⟩

end OMA.S_mo_489889

open OMA.S_mo_489889

theorem OMA.solution : type_of% @OMA.S_mo_489889.main := by
  intro x y hy
  exact ⟨rational_iff hy, exists_primitive, fun _ _ => least_count hy⟩
