import FormalConjectures.ErdosProblems.«982»
import Mathlib

/-! A circular core splits the pinned distance problem into two geometric cases.
In an even polygon with two points outside the chosen core, failure of the
distance bound pairs every core point with another at the same distance from
each exterior vertex different from the center. From every core vertex, each
exterior distance must already occur inside the core. In a polygon without such
a core, a counterexample cannot lie on an ellipse, and every vertex has three equidistant neighbors.
The orientation and deletion lemmas follow reduction Erdos982.erdos_982.R1. -/

namespace OMA.R_Erdos982_erdos_982_R3

open EuclideanGeometry

private lemma circle_fiber_card_le_two {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective p) (vertices : Finset ι)
    {center vertex : EuclideanSpace ℝ (Fin 2)} (hne : center ≠ vertex)
    {radius : ℝ} (hon : ∀ i ∈ vertices, dist (p i) center = radius) (r : ℝ) :
    (vertices.filter (fun i => dist vertex (p i) = r)).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  rw [Finset.mem_filter] at ha hb hc
  have third := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin hne (hinj.ne hab)
    (hon a ha.1) (hon b hb.1) (hon c hc.1)
    (dist_comm _ _ |>.trans ha.2) (dist_comm _ _ |>.trans hb.2) (dist_comm _ _ |>.trans hc.2)
  exact third.elim (fun hca => hac (hinj hca.symm)) (fun hcb => hbc (hinj hcb.symm))

private lemma many_distances_to_circle {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective p) (vertices : Finset ι)
    {center vertex : EuclideanSpace ℝ (Fin 2)} (hne : center ≠ vertex)
    {radius : ℝ} (hon : ∀ i ∈ vertices, dist (p i) center = radius) :
    vertices.card ≤ 2 * (vertices.image (fun i => dist vertex (p i))).card := by
  by_contra! h
  rw [Nat.mul_comm] at h
  obtain ⟨r, _, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (hi : i ∈ vertices) => Finset.mem_image_of_mem (fun j => dist vertex (p j)) hi) h
  exact (circle_fiber_card_le_two p hinj vertices hne hon r).not_gt hr

/-- Odd from even by deleting the last vertex. -/
private theorem ccw_succ {m k : Nat}
    (H : ∀ p : Fin m → ℝ², Function.Injective p → IsCcwConvexPolygon p →
      ∃ v : Fin m, k ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard)
    (p : Fin (m + 1) → ℝ²) (hinj : Function.Injective p) (hp : IsCcwConvexPolygon p) :
    ∃ v : Fin (m + 1), k ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard := by
  set q : Fin m → ℝ² := fun i => p (Fin.castSucc i) with hq
  have hqinj : Function.Injective q := fun a b h => Fin.castSucc_injective _ (hinj h)
  have hqc : IsCcwConvexPolygon q := by
    intro i j k hij hjk
    exact hp (Fin.castSucc_lt_castSucc_iff.mpr hij) (Fin.castSucc_lt_castSucc_iff.mpr hjk)
  obtain ⟨v, hv⟩ := H q hqinj hqc
  refine ⟨Fin.castSucc v, le_trans hv (Set.ncard_le_ncard ?_ ?_)⟩
  · rintro d ⟨j, hj, rfl⟩
    exact ⟨Fin.castSucc j, fun h => hj (Fin.castSucc_injective _ h), rfl⟩
  · apply (Set.finite_range (fun j : Fin (m + 1) => dist (p (Fin.castSucc v)) (p j))).subset
    rintro d ⟨j, -, rfl⟩
    exact ⟨j, rfl⟩

/-- For both orientations, `IsConvexPolygon p` means `p` or `i ↦ p (-i)` is counterclockwise. -/
private theorem of_ccw {n k : Nat} [NeZero n]
    (H : ∀ p : Fin n → ℝ², Function.Injective p → IsCcwConvexPolygon p →
      ∃ v : Fin n, k ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard)
    (p : Fin n → ℝ²) (hinj : Function.Injective p) (hp : IsConvexPolygon p) :
    ∃ v : Fin n, k ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard := by
  rcases hp with hccw | hcw
  · exact H p hinj hccw
  · set q : Fin n → ℝ² := fun i => p (-i) with hq
    have hqinj : Function.Injective q := fun a b hab => neg_injective (hinj hab)
    obtain ⟨v, hv⟩ := H q hqinj hcw
    refine ⟨-v, ?_⟩
    have hset : {d : ℝ | ∃ j, j ≠ v ∧ d = dist (q v) (q j)} =
        {d : ℝ | ∃ j, j ≠ (-v) ∧ d = dist (p (-v)) (p j)} := by
      ext d
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨-j, fun h => hj (neg_injective h), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨-j, fun h => hj (by rw [← h, neg_neg]), ?_⟩
        simp only [hq, neg_neg]
    rw [← hset]
    exact hv

/-- n = 3 (and any n ≥ 2): some vertex has at least one distance. -/
private theorem one_le {n : Nat} [NeZero n] (hn : 2 ≤ n) (p : Fin n → ℝ²) : ∃ v : Fin n, 1 ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  have hfin : ({d : ℝ | ∃ j, j ≠ ⟨0, by omega⟩ ∧ d = dist (p ⟨0, by omega⟩) (p j)}).Finite := by
    apply (Set.finite_range (fun j : Fin n => dist (p ⟨0, by omega⟩) (p j))).subset
    rintro d ⟨j, -, rfl⟩
    exact ⟨j, rfl⟩
  have hne : ({d : ℝ | ∃ j, j ≠ ⟨0, by omega⟩ ∧ d = dist (p ⟨0, by omega⟩) (p j)}).Nonempty :=
    ⟨_, ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h, rfl⟩⟩
  exact (Set.ncard_pos hfin).mpr hne

/-- On either semicircle, the dot product with an extreme anchor strictly
increases with the horizontal coordinate toward that anchor. -/
private lemma dot_increases {C T x y u v : ℝ} (hxy : x < y)
    (hx : -C ≤ x) (hy : y ≤ C) (hu : |T| ≤ u) (hv : |T| ≤ v)
    (circle : x^2+u^2 = y^2+v^2) :
    0 < C*(y-x)+T*(v-u) := by
  have hc : 0 < C := by linarith
  by_cases hn : u+v = 0
  · have := abs_nonneg T
    have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    rw [hu0, hv0]
    simpa using mul_pos hc (sub_pos.mpr hxy)
  have hsum : 0 < u+v := by have := abs_nonneg T; grind
  have hsmall : |x+y| < 2*C := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hb : T*(x+y) < C*(u+v) := by
    calc
      T*(x+y) ≤ |T*(x+y)| := le_abs_self _
      _ = |T| * |x+y| := abs_mul _ _
      _ ≤ ((u+v)/2)*|x+y| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < ((u+v)/2)*(2*C) :=
        mul_lt_mul_of_pos_left hsmall (by linarith)
      _ = C*(u+v) := by ring
  have hfac : (C*(y-x)+T*(v-u))*(u+v) = (y-x)*(C*(u+v)-T*(x+y)) := by
    nlinarith only [congrArg (fun w : ℝ => T*w) circle]
  exact pos_of_mul_pos_left (hfac.symm ▸ mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hb)) hsum.le

private lemma same_upper {A B C T x y u v : ℝ} (hB : 0 < B) (hA : B ≤ A)
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (anchor : C^2+T^2=1) (p : x^2+u^2=1) (q : y^2+v^2=1)
    (h : A*(x-C)^2+B*(u-T)^2=A*(y-C)^2+B*(v-T)^2) : x=y ∧ u=v := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have htu : |T| ≤ u := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ C-x) (by linarith : 0 ≤ C+x), sq_abs T, abs_nonneg T]
  have htv : |T| ≤ v := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ C-y) (by linarith : 0 ≤ C+y), sq_abs T, abs_nonneg T]
  have ordered : ∀ (i j a b : ℝ), i < j → -C ≤ i → j ≤ C → |T| ≤ a → |T| ≤ b →
      i^2+a^2=1 → j^2+b^2=1 →
      A*(i-C)^2+B*(a-T)^2 ≠ A*(j-C)^2+B*(b-T)^2 := by
    intro i j a b hij hi hj ha hb hpi hpj
    have hp := dot_increases hij hi hj ha hb (hpi.trans hpj.symm)
    have hpos := mul_pos hB hp
    have hweak := mul_nonneg (sub_nonneg.mpr hA)
      (mul_nonneg (sub_nonneg.mpr hij.le) (show 0 ≤ 2*C-i-j by linarith))
    intro he
    nlinarith only [he, hpos, hweak, congrArg (fun w : ℝ => B*w) (hpi.trans hpj.symm)]
  have heq : x = y := by
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact (ordered x y u v hlt hx₁ hy₂ htu htv p q h).elim
    · exact heq
    · exact (ordered y x v u hgt hy₁ hx₂ htv htu q p h.symm).elim
  exact ⟨heq, by subst y; nlinarith⟩

private lemma same_side {A B C T x y u v : ℝ} (hB : 0 < B) (hA : B ≤ A)
    (hx : |x| ≤ |C|) (hy : |y| ≤ |C|) (side : (0 ≤ u) ↔ (0 ≤ v))
    (anchor : C^2+T^2=1) (p : x^2+u^2=1) (q : y^2+v^2=1)
    (h : A*(x-C)^2+B*(u-T)^2=A*(y-C)^2+B*(v-T)^2) : x=y ∧ u=v := by
  wlog positive : 0 ≤ C generalizing C x y
  · obtain ⟨h₁,h₂⟩ := this (C := -C) (x := -x) (y := -y)
      (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
      (by convert h using 1 <;> ring) (by linarith)
    exact ⟨by linarith, h₂⟩
  rw [abs_of_nonneg positive] at hx hy
  by_cases hu : 0 ≤ u
  · exact same_upper hB hA hx hy hu (side.mp hu) anchor p q h
  · have hv : ¬ 0 ≤ v := fun hv => hu (side.mpr hv)
    obtain ⟨h₁,h₂⟩ := same_upper (T := -T) (u := -u) (v := -v) hB hA hx hy
      (by linarith) (by linarith) (by simpa) (by simpa) (by simpa)
      (by convert h using 1 <;> ring)
    exact ⟨h₁, by linarith⟩

/-- Finite subsets of any ellipse in principal-axis coordinates satisfy the
pinned distance bound. The weights A and B are the squared semiaxis lengths.
The distance hypothesis also accommodates translated or rotated ellipses. -/
private theorem pinned_ellipse {n : ℕ} (hn : 0 < n) (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (hi : Function.Injective p) (X Y : Fin n → ℝ) {A B : ℝ} (hB : 0 < B) (hA : B ≤ A)
    (unit : ∀ i, (X i)^2+(Y i)^2=1)
    (metric : ∀ i j, dist (p i) (p j)^2=A*(X j-X i)^2+B*(Y j-Y i)^2) :
    ∃ v, n/2 ≤ {d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}.ncard := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, _, maxX⟩ := Finset.univ.exists_max_image (fun i => |X i|) Finset.univ_nonempty
  let others := Finset.univ.erase v
  let f (i : Fin n) := dist (p v) (p i)
  let lengths := others.image f
  have all_lengths : (↑lengths : Set ℝ) = {d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)} := by
    ext d
    simp [lengths, others, f, eq_comm]
  refine ⟨v, ?_⟩
  rw [← all_lengths, Set.ncard_coe_finset]
  have count : others.card = n-1 := by simp [others]
  by_contra! h
  obtain ⟨d, _, hd⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i (hmem : i ∈ others) => Finset.mem_image_of_mem f hmem)
    (show lengths.card * 2 < others.card by omega)
  let fiber := others.filter (fun i => f i = d)
  let color (i : Fin n) := decide (0 ≤ Y i)
  have bound : fiber.card ≤ (Finset.univ : Finset Bool).card := by
    apply Finset.card_le_card_of_injOn color (fun _ _ => Finset.mem_univ _)
    intro i hi' j hj' hcol
    have eqd := (Finset.mem_filter.mp (show i ∈ fiber from hi')).2.trans
      (Finset.mem_filter.mp (show j ∈ fiber from hj')).2.symm
    have heq : A*(X i-X v)^2+B*(Y i-Y v)^2 = A*(X j-X v)^2+B*(Y j-Y v)^2 := by
      rw [← metric v i, ← metric v j]
      exact congrArg (fun z : ℝ => z^2) eqd
    obtain ⟨ex,ey⟩ := same_side hB hA (maxX i (Finset.mem_univ i)) (maxX j (Finset.mem_univ j))
      (by simpa [color] using hcol) (unit v) (unit i) (unit j) heq
    have zero := metric i j
    rw [ex, ey] at zero
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at zero
    exact hi (dist_eq_zero.mp (by nlinarith only [zero]))
  have hf : 2 < fiber.card := hd
  exact hf.not_ge (by simpa using bound)

/-- Resolve the circular-core configurations with paired equal distances. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ p : Fin (2 * m) → ℝ²,
  Function.Injective p → IsCcwConvexPolygon p →
  ∀ (S : Finset (Fin (2 * m))) (c : ℝ²) (r : ℝ),
    (S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r) →
    (∀ v, v ∉ S → c ≠ p v → ∀ j ∈ S, ∃ t ∈ S, t ≠ j ∧ dist (p v) (p t) = dist (p v) (p j)) →
    (∀ j ∈ S, ∀ v, v ∉ S → ∃ t ∈ S, t ≠ j ∧ dist (p j) (p t) = dist (p j) (p v)) →
    ∃ v, m ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard

/-- Exclude a nonelliptic counterexample without such a core and with a triple at every vertex. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ p : Fin (2 * m) → ℝ²,
  Function.Injective p → IsCcwConvexPolygon p →
  (¬ ∃ (S : Finset (Fin (2 * m))) (c : ℝ²) (r : ℝ),
    (S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r)) →
  ¬ (∃ (X Y : Fin (2*m) → ℝ) (A B : ℝ), 0 < B ∧ B ≤ A ∧
    (∀ i, (X i)^2+(Y i)^2=1) ∧
    ∀ i j, dist (p i) (p j)^2=A*(X j-X i)^2+B*(Y j-Y i)^2) →
  (∀ v, ∃ d : ℝ, 2 < ((Finset.univ.erase v).filter (fun j => dist (p v) (p j) = d)).card) →
    ∃ v, m ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard

lemma all_images {n : ℕ} (p : Fin n → ℝ²) (v : Fin n) :
    ((Finset.univ.erase v).image (fun j => dist (p v) (p j))).card =
      ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext d
  simp [eq_comm]

private lemma core_pairs {m : ℕ} {p : Fin (2 * m) → ℝ²} (hi : Function.Injective p)
    {S : Finset (Fin (2 * m))} {c : ℝ²} {r : ℝ}
    (hcore : S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r)
    (bad : ∀ v, ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard < m) :
    ∀ v, v ∉ S → c ≠ p v → ∀ j ∈ S, ∃ t ∈ S, t ≠ j ∧ dist (p v) (p t) = dist (p v) (p j) := by
  classical
  intro v hv hc j hj
  let f := fun t => dist (p v) (p t)
  let A := (Finset.univ.erase v).image f
  have hA : A.card < m := (all_images p v).trans_lt (bad v)
  have hmem : f j ∈ A := Finset.mem_image_of_mem f (Finset.mem_erase.mpr
    ⟨fun h => hv (h ▸ hj), Finset.mem_univ _⟩)
  by_contra! h
  have sub : (S.erase j).image f ⊆ A.erase (f j) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨htj, htS⟩ := Finset.mem_erase.mp ht
    exact Finset.mem_erase.mpr ⟨h t htS htj, Finset.mem_image_of_mem f
      (Finset.mem_erase.mpr ⟨fun he => hv (he ▸ htS), Finset.mem_univ _⟩)⟩
  have bound := many_distances_to_circle p hi (S.erase j) hc
    (fun t ht => hcore.2.2 t (Finset.mem_erase.mp ht).2)
  change (S.erase j).card ≤ 2 * ((S.erase j).image f).card at bound
  have small := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hmem] at small
  rw [Finset.card_erase_of_mem hj] at bound
  have size := hcore.1
  have pos := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

/-- A new distance from an anchor on the circle already suffices. -/
private lemma anchor_chords {m : ℕ} {p : Fin (2 * m) → ℝ²} (hi : Function.Injective p)
    {S : Finset (Fin (2 * m))} {c : ℝ²} {r : ℝ}
    (core : S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r)
    (bad : ∀ v, {d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}.ncard < m)
    (j : Fin (2 * m)) (hj : j ∈ S) (v : Fin (2 * m)) (hv : v ∉ S) :
    ∃ t ∈ S, t ≠ j ∧ dist (p j) (p t) = dist (p j) (p v) := by
  classical
  let f := fun t => dist (p j) (p t)
  let A := (Finset.univ.erase j).image f
  have hA : A.card < m := (all_images p j).trans_lt (bad j)
  have hmem : f v ∈ A := Finset.mem_image_of_mem f
    (Finset.mem_erase.mpr ⟨fun he => hv (he ▸ hj), Finset.mem_univ _⟩)
  have hc : c ≠ p j := by
    rintro rfl
    exact core.2.1.ne' (by simpa using (core.2.2 j hj).symm)
  have bound := many_distances_to_circle p hi (S.erase j) hc
    (fun t ht => core.2.2 t (Finset.mem_erase.mp ht).2)
  change (S.erase j).card ≤ 2 * ((S.erase j).image f).card at bound
  by_contra! missing
  have sub : (S.erase j).image f ⊆ A.erase (f v) := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨htj, htS⟩ := Finset.mem_erase.mp ht
    exact Finset.mem_erase.mpr ⟨missing t htS htj,
      Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨htj, Finset.mem_univ _⟩)⟩
  have small := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hmem] at small
  rw [Finset.card_erase_of_mem hj] at bound
  have size := core.1
  have pos := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

private lemma even_case (h₁ : H1) (h₂ : H2) {m : ℕ} (hm : 2 ≤ m)
    (p : Fin (2 * m) → ℝ²) (hi : Function.Injective p) (hc : IsCcwConvexPolygon p) :
    ∃ v, m ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard := by
  classical
  by_contra! bad
  suffices yes : ∃ v, m ≤ ({d : ℝ | ∃ j, j ≠ v ∧ d = dist (p v) (p j)}).ncard by
    obtain ⟨v,hv⟩ := yes
    exact (bad v).not_ge hv
  by_cases core : ∃ (S : Finset (Fin (2 * m))) (c : ℝ²) (r : ℝ),
    (S.card + 2 = 2 * m ∧ 0 < r ∧ ∀ j ∈ S, dist (p j) c = r)
  · obtain ⟨S,c,r,h⟩ := core
    exact h₁ m hm p hi hc S c r h (core_pairs hi h bad) (anchor_chords hi h bad)
  · have notEllipse : ¬ (∃ (X Y : Fin (2*m) → ℝ) (A B : ℝ), 0 < B ∧ B ≤ A ∧
    (∀ i, (X i)^2+(Y i)^2=1) ∧
    ∀ i j, dist (p i) (p j)^2=A*(X j-X i)^2+B*(Y j-Y i)^2) := by
      rintro ⟨X,Y,A,B,hB,hA,unit,metric⟩
      obtain ⟨v,hv⟩ := pinned_ellipse (by omega) p hi X Y hB hA unit metric
      have hb := bad v
      omega
    apply h₂ m hm p hi hc core notEllipse
    intro v
    let T := Finset.univ.erase v
    let f := fun j => dist (p v) (p j)
    have hcard : T.card = 2 * m - 1 := by simp [T]
    have hsmall : (T.image f).card < m := (all_images p v).trans_lt (bad v)
    obtain ⟨d, _, hd⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun j (hj : j ∈ T) => Finset.mem_image_of_mem f hj)
      (show (T.image f).card * 2 < T.card by omega)
    exact ⟨d,hd⟩

theorem main : H1 → H2 → type_of% @Erdos982.erdos_982 := by
  intro h₁ h₂ n hn p hi hc
  let _ : NeZero n := ⟨by omega⟩
  apply of_ccw (p:=p) (hinj:=hi) (hp:=hc)
  intro q hq hccw
  by_cases tri : n=3
  · subst n
    exact one_le (by decide) q
  generalize he : n/2 = m
  have hm : 2 ≤ m := by omega
  have cases : n=2 * m ∨ n=2 * m+1 := by omega
  rcases cases with rfl | rfl
  · exact even_case h₁ h₂ hm q hq hccw
  · exact ccw_succ (even_case h₁ h₂ hm) q hq hccw

end OMA.R_Erdos982_erdos_982_R3
