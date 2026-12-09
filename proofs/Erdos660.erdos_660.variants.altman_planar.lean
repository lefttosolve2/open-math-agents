import FormalConjectures.ErdosProblems.«660»

/-!
# Distinct distances in convex polygons (Altman)

Order convex-independent planar points `P` radially by slope from one endpoint of a diameter.
Maximizing the arc span `k` of a diameter chord `u_i u_{i+k}` in cyclic order guarantees
`n - k ≤ k` and `k - 1` strictly increasing chords inside the cap by Altman's shortening lemma.
-/

open AffineMap Finset Set
open scoped EuclideanGeometry Classical

namespace OMA.Alt660

noncomputable section

private def turn (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma turn_cycle (a b c : ℝ²) : turn b c a = turn a b c := by unfold turn; ring

private lemma intercept (σ : ℝ) (p q z A : ℝ²) (h : σ * turn p q A + σ * turn p z q ≠ 0) :
    lineMap z A (σ * turn p z q / (σ * turn p q A + σ * turn p z q)) =
      lineMap p q (σ * turn A p z / (σ * turn p q A + σ * turn p z q)) := by
  ext i
  fin_cases i <;>
    simp only [lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add' _ _ _ h, div_add' _ _ _ h, div_left_inj' h] <;>
    simp only [turn, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
      show (⟨1, by decide⟩ : Fin 2) = 1 from rfl] <;> ring

private lemma dilate_dist (z A B : ℝ²) (t : ℝ) :
    dist (lineMap z A t) (lineMap z B t) = |t| * dist A B := by
  rw [dist_eq_norm, lineMap_apply_module', lineMap_apply_module', add_sub_add_right_eq_sub,
    ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]

private lemma intercept_dist (A B z : ℝ²) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hst : s ≤ t) (hd : dist A z ≤ dist A B) :
    dist (lineMap z A s) z ≤ dist (lineMap z A s) (lineMap z B t) := by
  let P := lineMap z A (s / t)
  have hP : lineMap z P t = lineMap z A s := by dsimp [P]; rw [lineMap_lineMap_right]; congr 1; field_simp
  have he : dist A P + dist P z = dist A z := by
    simp only [P, dist_right_lineMap, dist_lineMap_left, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one ht).2 hst)),
      abs_of_nonneg (div_nonneg hs ht.le), dist_comm A z]
    ring
  rw [← hP, dist_lineMap_left, dilate_dist, Real.norm_eq_abs, dist_comm z P]
  exact mul_le_mul_of_nonneg_left (by linarith [dist_triangle A P B]) (abs_nonneg t)

private lemma shorten_left (σ : ℝ) (A p z q B : ℝ²)
    (hv : 0 ≤ σ * turn p q B) (hvu : σ * turn p q B ≤ σ * turn p q A)
    (hw : 0 < σ * turn p z q) (hap : 0 < σ * turn A p z)
    (hqb : 0 ≤ σ * turn z q B) (hab : 0 ≤ σ * turn A z B)
    (hd : dist A z ≤ dist A B) : dist p z < dist p q := by
  let u := σ * turn p q A; let v := σ * turn p q B; let w := σ * turn p z q
  have huw : 0 < u + w := by linarith
  have hvw : 0 < v + w := by positivity
  let a := σ * turn A p z / (u + w); let b := σ * turn B p z / (v + w)
  have ha : 0 < a := div_pos hap huw
  have hgap : σ * turn B p z * (u + w) - σ * turn A p z * (v + w) = w * (σ * turn A z B) := by
    dsimp [u, v, w, turn]; ring
  have hab' : a ≤ b := (div_le_div_iff₀ huw hvw).2 (by nlinarith [mul_nonneg hw.le hab])
  have hb : b ≤ 1 := (div_le_one hvw).2 (by
    have : v + w - σ * turn B p z = σ * turn z q B := by dsimp [v, w, turn]; ring
    linarith)
  have hQR := intercept_dist A B z (div_nonneg hw.le huw.le) (div_pos hw hvw)
    (div_le_div_of_nonneg_left hw.le hvw (by dsimp [u, v]; linarith)) hd
  rw [intercept σ p q z A huw.ne', intercept σ p q z B hvw.ne',
    dist_lineMap_lineMap, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab')] at hQR
  have htri : dist p z < dist p (lineMap p q a) + dist (lineMap p q a) z := by
    apply dist_lt_dist_add_dist_iff.2
    rintro ⟨r, _, hr⟩
    have he := congrArg (fun X => σ * turn p X z) hr
    have lt (q' : ℝ²) (y : ℝ) : turn p (lineMap p q' y) z = y * turn p q' z := by
      simp only [turn, lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [lt q a, lt z r, show turn p z z = 0 by unfold turn; ring, show turn p q z = -turn p z q by unfold turn; ring] at he
    nlinarith [mul_pos ha hw]
  rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_pos ha] at htri
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (dist_nonneg (x := p) (y := q))]

private lemma trim (v : ℕ → ℝ²) (k : ℕ)
    (orient : ∀ a b c : ℕ, a < b → b < c → c ≤ k → 0 < turn (v a) (v b) (v c))
    (diam : ∀ a b : ℕ, dist (v a) (v b) ≤ dist (v 0) (v k))
    (p q : ℕ) (hpq : p + 1 < q) (hqk : q < k) :
    dist (v p) (v (q - 1)) < dist (v p) (v q) ∨ dist (v (p + 1)) (v q) < dist (v p) (v q) := by
  have pq : p < q := by omega
  have pk : 0 < turn (v p) (v q) (v k) := orient p q k pq hqk le_rfl
  by_cases far : turn (v p) (v q) (v k) ≤ turn (v 0) (v p) (v q)
  · left
    have hp : 0 < p := Nat.pos_of_ne_zero fun h => by subst h; simp [turn] at far pk; linarith
    refine shorten_left 1 (v 0) (v p) (v (q - 1)) (v q) (v k) (by simpa using pk.le)
      (by simpa [turn_cycle] using far)
      (by simpa using orient p (q - 1) q (by omega) (by omega) hqk.le)
      (by simpa using orient 0 p (q - 1) hp (by omega) (by omega))
      (by simpa using (orient (q - 1) q k (by omega) hqk le_rfl).le)
      (by simpa using (orient 0 (q - 1) k (by omega) (by omega) le_rfl).le) (diam 0 (q - 1))
  · right
    have rev (i j l : ℕ) : (-1 : ℝ) * turn (v l) (v j) (v i) = turn (v i) (v j) (v l) := by
      dsimp [turn]; ring
    have hp0 {r} (hr : p < r) (rk : r ≤ k) : 0 ≤ turn (v 0) (v p) (v r) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp <;> [simp [turn]; exact (orient 0 p r hp hr rk).le]
    rw [dist_comm (v (p + 1)) (v q), dist_comm (v p) (v q)]
    refine shorten_left (-1) (v k) (v q) (v (p + 1)) (v p) (v 0)
      (by rw [rev]; exact hp0 pq hqk.le)
      (by rw [rev, rev, ← turn_cycle (v k) (v p) (v q)]; exact (lt_of_not_ge far).le)
      (by rw [rev]; exact orient p (p + 1) q (by omega) hpq hqk.le)
      (by rw [rev]; exact orient (p + 1) q k hpq hqk le_rfl)
      (by rw [rev]; exact hp0 (by omega) (by omega))
      (by rw [rev]; exact (orient 0 (p + 1) k (by omega) (by omega) le_rfl).le)
      (by rw [dist_comm (v k) (v 0)]; exact diam k (p + 1))

private lemma smaller {D : Finset ℝ} {x y : ℝ} (hx : x < y) (hy : y ∈ D) :
    (D.filter (· ≤ x)).card < (D.filter (· ≤ y)).card :=
  card_lt_card ⟨fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans hx.le⟩,
    fun h => hx.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨hy, le_rfl⟩))).2⟩

private lemma chain {D : Finset ℝ} (v : ℕ → ℕ → ℝ) (k : ℕ)
    (mem : ∀ p q, p < q → q < k → v p q ∈ D)
    (short : ∀ p q, p + 1 < q → q < k → v p (q - 1) < v p q ∨ v (p + 1) q < v p q)
    (p q : ℕ) (hp : p < q) (hq : q < k) : q - p ≤ (D.filter (· ≤ v p q)).card := by
  have hm := mem p q hp hq
  by_cases h1 : p + 1 = q
  · have : 0 < (D.filter (· ≤ v p q)).card := card_pos.mpr ⟨v p q, by simp [hm]⟩; omega
  · rcases short p q (by omega) hq with h | h
    · have := chain v k mem short p (q - 1) (by omega) (by omega); have := smaller h hm; omega
    · have := chain v k mem short (p + 1) q (by omega) hq; have := smaller h hm; omega
termination_by q - p

private lemma mod_offset {n : ℕ} (hn : 0 < n) (i p : ℕ) (hp : p < n) :
    (i + p) % n = if i % n + p < n then i % n + p else i % n + p - n := by
  have hi := Nat.mod_lt i hn
  rw [Nat.add_mod, Nat.mod_eq_of_lt hp]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma altman_of_order (n : ℕ) (P : Finset ℝ²) (hn : 2 ≤ n)
    (e : Fin n ≃ ↥P) (i₀ j₀ : Fin n) (hij : i₀ < j₀)
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ dist (e i₀ : ℝ²) (e j₀ : ℝ²))
    (hord : ∀ i j k, i < j → j < k → 0 < turn (e i) (e j) (e k)) :
    n / 2 ≤ distinctDistances P := by
  have nz : 0 < n := by omega
  let u (i : ℕ) : ℝ² := e ⟨i % n, Nat.mod_lt _ nz⟩
  have per (i : ℕ) : u (i + n) = u i := by simp [u]
  have apart (i k : ℕ) (hk : 0 < k) (kn : k < n) : u i ≠ u (i + k) := fun h => by
    have hv := congrArg Fin.val (e.injective (Subtype.ext h))
    have hi := Nat.mod_lt i nz
    change i % n = (i + k) % n at hv
    rw [mod_offset nz i k kn] at hv; split_ifs at hv <;> omega
  let D := distanceSet P
  have mem (x y : ℝ²) (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) : dist x y ∈ D :=
    mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
  let d := dist (e i₀ : ℝ²) (e j₀ : ℝ²)
  have maxd (a b : ℕ) : dist (u a) (u b) ≤ d := hdiam _ (e _).property _ (e _).property
  let K := (Finset.range n).filter fun k => 0 < k ∧ ∃ i, dist (u i) (u (i + k)) = d
  have hK0 : j₀.val - i₀.val ∈ K := mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, i₀.val, by
    rw [show i₀.val + (j₀.val - i₀.val) = j₀.val by omega]
    simp [u, d, Nat.mod_eq_of_lt i₀.isLt, Nat.mod_eq_of_lt j₀.isLt]⟩
  set k := K.max' ⟨_, hK0⟩
  have ⟨kn, kpos, i, di⟩ : k < n ∧ 0 < k ∧ ∃ i, dist (u i) (u (i + k)) = d := by
    simpa only [K, mem_filter, Finset.mem_range] using max'_mem K ⟨_, hK0⟩
  have rev (j s : ℕ) (hsp : 0 < s) (hsn : s < n) (h : dist (u j) (u (j + s)) = d) : n - s ≤ k :=
    le_max' _ _ (mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, j + s, by
      rw [show j + s + (n - s) = j + n by omega, per, dist_comm, h]⟩)
  have back := rev i k kpos kn di
  have dmem : d ∈ D := di ▸ mem _ _ (e _).property (e _).property (apart i k kpos kn)
  by_cases low : k = 1
  · have := card_pos.mpr ⟨_, dmem⟩; change n / 2 ≤ D.card; omega
  have cyc (p q r : ℕ) (pq : p < q) (qr : q < r) (rk : r ≤ k) :
      0 < turn (u (i + p)) (u (i + q)) (u (i + r)) := by
    let f (t : ℕ) : Fin n := ⟨(i + t) % n, Nat.mod_lt _ nz⟩
    have hi := Nat.mod_lt i nz
    have ord : ((i + p) % n < (i + q) % n ∧ (i + q) % n < (i + r) % n) ∨
        ((i + q) % n < (i + r) % n ∧ (i + r) % n < (i + p) % n) ∨
        ((i + r) % n < (i + p) % n ∧ (i + p) % n < (i + q) % n) := by
      rw [mod_offset nz i p (by omega), mod_offset nz i q (by omega), mod_offset nz i r (by omega)]
      split_ifs <;> omega
    rcases ord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hord (f p) (f q) (f r) h1 h2
    · rw [← turn_cycle]; exact hord (f q) (f r) (f p) h1 h2
    · rw [← turn_cycle, ← turn_cycle]; exact hord (f r) (f p) (f q) h1 h2
  let v (p q : ℕ) := dist (u (i + p)) (u (i + q))
  have vm (p q : ℕ) (pq : p < q) (qk : q < k) : v p q ∈ D := by
    simpa only [v, show i + p + (q - p) = i + q by omega] using
      mem _ _ (e _).property (e _).property (apart (i + p) (q - p) (by omega) (by omega))
  have steps := chain v k vm (fun p q hpq hqk => trim (fun t => u (i + t)) k cyc
    (fun p q => di ▸ maxd (i + p) (i + q)) p q hpq hqk) 0 (k - 1) (by omega) (by omega)
  by_cases half : n / 2 ≤ k - 1
  · have := card_filter_le D (· ≤ v 0 (k - 1)); change n / 2 ≤ D.card; omega
  have hlt : v 0 (k - 1) < d := lt_of_le_of_ne (maxd _ _) fun h => by
    have := rev i (k - 1) (by omega) (by omega) (by simpa [v] using h); omega
  have := smaller hlt dmem
  have := card_filter_le D (· ≤ d)
  change n / 2 ≤ D.card; omega

private def dot (a d x : ℝ²) : ℝ := (d 0 - a 0) * (x 0 - a 0) + (d 1 - a 1) * (x 1 - a 1)
private def len (a b : ℝ²) : ℝ := (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2
private def slope (a d x : ℝ²) : ℝ := turn a d x / dot a d x

private lemma len_eq_dist_sq (a b : ℝ²) : len a b = dist a b ^ 2 := by
  rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [len, Real.norm_eq_abs, sq_abs]

private lemma norm_pos {a b : ℝ²} (hne : a ≠ b) : 0 < len a b := by
  rw [len_eq_dist_sq]; exact sq_pos_of_pos (dist_pos.mpr hne)

private lemma turn_cross (a d x y : ℝ²) :
    len a d * turn a x y = dot a d x * turn a d y - turn a d x * dot a d y := by
  dsimp [dot, turn, len]; ring

private lemma slope_strict {a d b c : ℝ²} (ad : a ≠ d) (pb : 0 < dot a d b) (pc : 0 < dot a d c)
    (h : slope a d b < slope a d c) : 0 < turn a b c := by
  have := (div_lt_div_iff₀ pb pc).mp h
  exact pos_of_mul_pos_right (by rw [turn_cross a d]; linarith) (norm_pos ad).le

section
variable {P : Finset ℝ²} (hc : ConvexIndependent ℝ ((↑) : ↥(P : Set ℝ²) → ℝ²))
include hc

private lemma no_triangle
    {a b c x : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (hd : c ∈ P) (hx : x ∈ P)
    (na : a ≠ x) (nb : b ≠ x) (nc : c ≠ x) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hlr : l + r ≤ 1)
    (eq : (1 - l - r) • a + l • b + r • c = x) : False := by
  apply convexIndependent_set_iff_notMem_convexHull_sdiff.mp hc x hx
  apply mem_convexHull_of_exists_fintype (ι := Fin 3) ![1 - l - r, l, r] ![a, b, c]
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i; fin_cases i <;> simp [ha, hb, hd, na, nb, nc]
  · simpa [Fin.sum_univ_three, add_assoc] using eq

private lemma no_equal_ray
    {a d x y : ℝ²} (ha : a ∈ P) (hx : x ∈ P) (hy : y ∈ P) (ax : a ≠ x) (yx : y ≠ x)
    (px : 0 < dot a d x) (py : 0 < dot a d y) (short : dot a d x ≤ dot a d y)
    (ray : turn a x y = 0) : False := by
  apply no_triangle hc ha hy ha hx ax yx ax (l := dot a d x / dot a d y) (r := 0) (by positivity) le_rfl
    (by simpa using (div_le_one py).mpr short)
  ext i; simp only [sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_smul, add_zero]
  field_simp [py.ne']; dsimp [turn] at ray; dsimp [dot]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · linear_combination -(d 1 - a 1) * ray
  · linear_combination (d 0 - a 0) * ray

private lemma sorted_turn
    {a b c d : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (hc' : c ∈ P) (hd : d ∈ P)
    (ac : a ≠ c) (bc : b ≠ c) (dc : d ≠ c) (abc : 0 < turn a b c)
    (abd : 0 < turn a b d) (acd : 0 < turn a c d) : 0 < turn b c d := by
  by_contra! bad
  apply no_triangle hc ha hb hd hc' ac bc dc (l := turn a c d / turn a b d)
    (r := turn a b c / turn a b d) (by positivity) (by positivity)
    (by rw [← add_div, div_le_one abd]; dsimp [turn] at bad ⊢; linarith)
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [abd.ne']; dsimp [turn]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> ring

end

private lemma ordering (P : Finset ℝ²) (hn : 2 ≤ P.card)
    (hc : ConvexIndependent ℝ ((↑) : ↥(P : Set ℝ²) → ℝ²)) :
    ∃ (e : Fin P.card ≃ ↥P) (i₀ j₀ : Fin P.card), i₀ < j₀ ∧
      (∀ x ∈ P, ∀ y ∈ P, dist x y ≤ dist (e i₀ : ℝ²) (e j₀ : ℝ²)) ∧
      ∀ i j k, i < j → j < k → 0 < turn (e i) (e j) (e k) := by
  obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp hn
  have non : P.Nonempty := ⟨u, hu⟩
  obtain ⟨⟨a, d⟩, mem, diam⟩ := (P ×ˢ P).exists_max_image (fun w => len w.1 w.2) (non.product non)
  obtain ⟨ha, hd⟩ := mem_product.mp mem
  have ad : a ≠ d := fun e => (norm_pos uv).not_ge (by simpa [e, len] using diam (u, v) (mem_product.mpr ⟨hu, hv⟩))
  have dp (x : ℝ²) (hx : x ∈ P) (ax : x ≠ a) : 0 < dot a d x := by
    have H := diam (d, x) (mem_product.mpr ⟨hd, hx⟩)
    have hp := norm_pos ax.symm
    dsimp [len, dot] at *; nlinarith
  obtain ⟨x₀, _, hmin⟩ := P.exists_min_image (slope a d) non
  let key (x : ℝ²) : ℝ := if x = a then slope a d x₀ - 1 else slope a d x
  have other (x : ℝ²) (hx : x ∈ P) (nx : x ≠ a) : key a < key x := by
    simp only [key, if_pos rfl, if_neg nx]; linarith [hmin x hx]
  have amin (x : ℝ²) (hx : x ∈ P) : key a ≤ key x := by
    by_cases h : x = a <;> [simp [h]; exact (other x hx h).le]
  have inj : Set.InjOn key P := fun x hx y hy eq => by
    by_cases nx : x = a
    · subst x; by_contra ny; exact (other y hy (Ne.symm ny)).ne eq
    by_cases ny : y = a
    · subst y; exact False.elim ((other x hx nx).ne' eq)
    by_contra neq
    have px := dp x hx nx; have py := dp y hy ny
    have := (div_eq_div_iff px.ne' py.ne').mp (by simpa [key, nx, ny, slope] using eq)
    have ray : turn a x y = 0 :=
      (mul_eq_zero.mp (by rw [turn_cross a d]; linarith)).resolve_left (norm_pos ad).ne'
    rcases le_total (dot a d x) (dot a d y) with h | h
    · exact no_equal_ray hc ha hx hy (Ne.symm nx) (Ne.symm neq) px py h ray
    · exact no_equal_ray hc ha hy hx (Ne.symm ny) neq py px h (by dsimp [turn] at ray ⊢; linarith)
  let keys := P.image key
  let equiv := Equiv.ofBijective (fun x : ↥P => (⟨key x, mem_image_of_mem _ x.property⟩ : ↥keys))
    ⟨fun x y eq => Subtype.ext (inj x.property y.property (congrArg Subtype.val eq)),
     fun y => by obtain ⟨x, hx, eq⟩ := mem_image.mp y.property; exact ⟨⟨x, hx⟩, Subtype.ext eq⟩⟩
  let o := keys.orderIsoOfFin (card_image_of_injOn inj)
  let e : Fin P.card ≃ ↥P := o.toEquiv.trans equiv.symm
  have kval k : key (e k) = (o k).val := congrArg Subtype.val (equiv.apply_symm_apply (o k))
  have inc {i j : Fin P.card} (lt : i < j) : key (e i) < key (e j) := by
    rw [kval, kval]; exact o.strictMono lt
  let i₀ := e.symm ⟨a, ha⟩; let j₀ := e.symm ⟨d, hd⟩
  have hlt : i₀ < j₀ := by
    by_contra! h
    have hk : (o j₀).val ≤ (o i₀).val := o.monotone h
    rw [← kval, ← kval] at hk
    simp only [i₀, j₀, e.apply_symm_apply] at hk
    exact (other d hd ad.symm).not_ge hk
  refine ⟨e, i₀, j₀, hlt, fun x hx y hy => ?_, fun i j k ij jk => ?_⟩
  · have hsq : dist x y ^ 2 ≤ dist (e i₀ : ℝ²) (e j₀ : ℝ²) ^ 2 := by
      simp only [i₀, j₀, e.apply_symm_apply, ← len_eq_dist_sq]
      exact diam (x, y) (mem_product.mpr ⟨hx, hy⟩)
    nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := (e i₀ : ℝ²)) (y := (e j₀ : ℝ²))]
  · have xy := inc ij; have yz := inc jk
    have ny : (e j).val ≠ a := fun eq => by rw [eq] at xy; exact xy.not_ge (amin _ (e i).property)
    have nz : (e k).val ≠ a := fun eq => by rw [eq] at yz; exact yz.not_ge (amin _ (e j).property)
    have syz : slope a d (e j) < slope a d (e k) := by simpa [key, ny, nz] using yz
    have tri := slope_strict ad (dp _ (e j).property ny) (dp _ (e k).property nz) syz
    by_cases nx : (e i).val = a
    · simpa [nx] using tri
    have sxy : slope a d (e i) < slope a d (e j) := by simpa [key, nx, ny] using xy
    exact sorted_turn hc ha (e i).property (e j).property (e k).property ny.symm
      (fun eq => xy.ne (congrArg key eq)) (fun eq => yz.ne' (congrArg key eq))
      (slope_strict ad (dp _ (e i).property nx) (dp _ (e j).property ny) sxy)
      (slope_strict ad (dp _ (e i).property nx) (dp _ (e k).property nz) (sxy.trans syz)) tri

end

end OMA.Alt660

theorem OMA.solution : type_of% @Erdos660.erdos_660.variants.altman_planar := by
  intro n P hcard hconv _
  subst n
  by_cases h2 : 2 ≤ P.card
  · obtain ⟨e, i₀, j₀, hij, hdiam, hord⟩ := OMA.Alt660.ordering P h2 hconv
    exact OMA.Alt660.altman_of_order P.card P h2 e i₀ j₀ hij hdiam hord
  · omega
