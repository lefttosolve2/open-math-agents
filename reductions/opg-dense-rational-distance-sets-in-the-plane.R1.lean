import OMAStatements.S_opg_dense_rational_distance_sets_in_the_plane
import Mathlib

-- Credit: @para1lel

namespace OMA.R_opg_dense_rational_distance_sets_in_the_plane_R1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Point := ℚ × ℚ

private def Compatible (d : ℚ) (p q : Point) : Prop :=
  ∃ r : ℚ, (p.1 - q.1) ^ 2 + d * (p.2 - q.2) ^ 2 = r ^ 2

private def Clique (d : ℚ) (F : Finset Point) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, Compatible d p q

private def rightTriangle : Finset Point := {(0, 0), (3, 0), (0, 4)}

private abbrev Box := {b : ℚ × ℚ × ℚ × ℚ // b.1 < b.2.1 ∧ b.2.2.1 < b.2.2.2}

private def Inside (b : Box) (p : Point) : Prop :=
  b.val.1 < p.1 ∧ p.1 < b.val.2.1 ∧ b.val.2.2.1 < p.2 ∧ p.2 < b.val.2.2.2

/-- Every rational box contains a rational point compatible with the finite clique. -/
private def DenseNeighbors (d : ℚ) (F : Finset Point) : Prop :=
  ∀ b : Box, ∃ p, Inside b p ∧ ∀ q ∈ F, Compatible d p q

private theorem compatible_symm {d : ℚ} {p q : Point} (h : Compatible d p q) :
    Compatible d q p := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  linear_combination hr

private theorem clique_insert {d : ℚ} {F : Finset Point} {p : Point}
    (hF : Clique d F) (hp : ∀ q ∈ F, Compatible d p q) : Clique d (insert p F) := by
  intro u hu v hv
  rcases Finset.mem_insert.mp hu with hu | hu <;> rcases Finset.mem_insert.mp hv with hv | hv
  · subst u
    subst v
    exact ⟨0, by simp⟩
  · subst u
    exact hp v hv
  · subst v
    exact compatible_symm (hp u hu)
  · exact hF u hu v hv

private noncomputable def embed (d : ℚ) (p : Point) : Plane :=
  WithLp.toLp 2 ![(p.1 : ℝ), Real.sqrt (d : ℝ) * (p.2 : ℝ)]

private theorem dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]

private theorem embed_coords (d : ℚ) (p : Point) :
    embed d p 0 = (p.1 : ℝ) ∧ embed d p 1 = Real.sqrt (d : ℝ) * (p.2 : ℝ) :=
  ⟨rfl, rfl⟩

private theorem embed_dense {d : ℚ} (hd : 0 < d) {S : Set Point}
    (hS : ∀ b : Box, ∃ p ∈ S, Inside b p) : Dense (embed d '' S) := by
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := Real.sqrt (d : ℝ)
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast hd)
  let w := z 1 / t
  obtain ⟨a, ha, haz⟩ := exists_rat_btwn (show z 0 - ε / 2 < z 0 by linarith)
  obtain ⟨b, hzb, hb⟩ := exists_rat_btwn (show z 0 < z 0 + ε / 2 by linarith)
  have hεt : 0 < ε / (2 * t) := div_pos hε (mul_pos (by norm_num) ht)
  obtain ⟨c, hc, hcw⟩ := exists_rat_btwn (sub_lt_self w hεt)
  obtain ⟨e, hwe, he⟩ := exists_rat_btwn (lt_add_of_pos_right w hεt)
  have hab : a < b := by exact_mod_cast haz.trans hzb
  have hce : c < e := by exact_mod_cast hcw.trans hwe
  obtain ⟨p, hp, hap, hpb, hcp, hpe⟩ := hS ⟨(a, b, c, e), hab, hce⟩
  refine ⟨embed d p, ⟨p, hp, rfl⟩, ?_⟩
  have hx₁ : z 0 - ε / 2 < (p.1 : ℝ) := ha.trans (by exact_mod_cast hap)
  have hx₂ : (p.1 : ℝ) < z 0 + ε / 2 := (by exact_mod_cast hpb : (p.1 : ℝ) < b).trans hb
  have hy₁ : w - ε / (2 * t) < (p.2 : ℝ) := hc.trans (by exact_mod_cast hcp)
  have hy₂ : (p.2 : ℝ) < w + ε / (2 * t) :=
    (by exact_mod_cast hpe : (p.2 : ℝ) < e).trans he
  have hw : w * t = z 1 := div_mul_cancel₀ _ ht.ne'
  have heps : (ε / (2 * t)) * t = ε / 2 := by field_simp
  have hlow := mul_lt_mul_of_pos_right hy₁ ht
  have hhigh := mul_lt_mul_of_pos_right hy₂ ht
  rw [sub_mul, hw, heps] at hlow
  rw [add_mul, hw, heps] at hhigh
  have hx : (z 0 - (p.1 : ℝ)) ^ 2 < (ε / 2) ^ 2 := by
    apply (sq_lt_sq).2
    rw [abs_of_pos (by linarith : 0 < ε / 2), abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hy : (z 1 - t * (p.2 : ℝ)) ^ 2 < (ε / 2) ^ 2 := by
    apply (sq_lt_sq).2
    rw [abs_of_pos (by linarith : 0 < ε / 2), abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdist : dist z (embed d p) ^ 2 < ε ^ 2 := by
    rw [dist_sq, (embed_coords d p).1, (embed_coords d p).2]
    nlinarith
  simpa only [abs_of_nonneg dist_nonneg, abs_of_pos hε] using (sq_lt_sq.1 hdist)

private theorem embed_dist {d : ℚ} (hd : 0 < d) {p q : ℚ × ℚ} {r : ℚ}
    (hr : (p.1 - q.1) ^ 2 + d * (p.2 - q.2) ^ 2 = r ^ 2) :
    dist (embed d p) (embed d q) = (|r| : ℚ) := by
  have hr' : ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + (d : ℝ) * ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 =
      (r : ℝ) ^ 2 := by exact_mod_cast hr
  have hsq : dist (embed d p) (embed d q) ^ 2 = (r : ℝ) ^ 2 := by
    rw [dist_sq, (embed_coords d p).1, (embed_coords d q).1,
      (embed_coords d p).2, (embed_coords d q).2, ← mul_sub, mul_pow,
      Real.sq_sqrt (by exact_mod_cast hd.le)]
    exact hr'
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_sq_eq_abs, Rat.cast_abs] using
    congrArg Real.sqrt hsq

private theorem embed_one_coords (q : Point) :
    embed 1 q 0 = (q.1 : ℝ) ∧ embed 1 q 1 = (q.2 : ℝ) := by
  simpa using embed_coords 1 q

private theorem anchor_distance_sq {p : Plane} {q : Point} {r : ℚ}
    (hr : dist p (embed 1 q) = (r : ℝ)) :
    (p 0 - (q.1 : ℝ)) ^ 2 + (p 1 - (q.2 : ℝ)) ^ 2 = (r : ℝ) ^ 2 := by
  have h : dist p (embed 1 q) ^ 2 = (r : ℝ) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hr
  rwa [dist_sq, (embed_one_coords q).1, (embed_one_coords q).2] at h

private theorem rational_coords_of_right_triangle (p : Plane)
    (hp : ∀ q ∈ rightTriangle, ∃ r : ℚ, dist p (embed 1 q) = (r : ℝ)) :
    ∃ q : Point, embed 1 q = p := by
  obtain ⟨r₀, hr₀⟩ := hp (0, 0) (by simp [rightTriangle])
  obtain ⟨r₁, hr₁⟩ := hp (3, 0) (by simp [rightTriangle])
  obtain ⟨r₂, hr₂⟩ := hp (0, 4) (by simp [rightTriangle])
  have h₀ := anchor_distance_sq hr₀
  have h₁ := anchor_distance_sq hr₁
  have h₂ := anchor_distance_sq hr₂
  norm_num at h₀ h₁ h₂
  let q : Point := ((r₀ ^ 2 - r₁ ^ 2 + 9) / 6, (r₀ ^ 2 - r₂ ^ 2 + 16) / 8)
  refine ⟨q, ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · change embed 1 q 0 = p 0
    rw [(embed_one_coords q).1]
    dsimp [q]
    push_cast
    linear_combination (h₁ - h₀) / 6
  · change embed 1 q 1 = p 1
    rw [(embed_one_coords q).2]
    dsimp [q]
    push_cast
    linear_combination (h₂ - h₀) / 8

private theorem right_triangle_seed
    (hd : Dense {p : Plane | ∀ q ∈ rightTriangle, ∃ r : ℚ, dist p (embed 1 q) = (r : ℝ)}) :
    Clique 1 rightTriangle ∧ DenseNeighbors 1 rightTriangle := by
  constructor
  · intro p hp q hq
    simp only [rightTriangle, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  · intro b
    obtain ⟨⟨l, u, b, t⟩, hlu, hbt⟩ := b
    let U : Set Plane := (fun x : Plane => x 0) ⁻¹' Set.Ioo (l : ℝ) u ∩
      (fun x : Plane => x 1) ⁻¹' Set.Ioo (b : ℝ) t
    have hU : IsOpen U := (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 1))
    have hne : U.Nonempty := by
      refine ⟨WithLp.toLp 2 ![((l : ℝ) + u) / 2, ((b : ℝ) + t) / 2], ?_⟩
      have hlu' : (l : ℝ) < u := by exact_mod_cast hlu
      have hbt' : (b : ℝ) < t := by exact_mod_cast hbt
      change ((l : ℝ) < ((l : ℝ) + u) / 2 ∧ ((l : ℝ) + u) / 2 < (u : ℝ)) ∧
        ((b : ℝ) < ((b : ℝ) + t) / 2 ∧ ((b : ℝ) + t) / 2 < (t : ℝ))
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨p, hp, hpU⟩ := hd.exists_mem_open hU hne
    obtain ⟨q, rfl⟩ := rational_coords_of_right_triangle p hp
    refine ⟨q, ?_, ?_⟩
    · change (((embed 1 q) 0 ∈ Set.Ioo (l : ℝ) (u : ℝ)) ∧
        ((embed 1 q) 1 ∈ Set.Ioo (b : ℝ) (t : ℝ))) at hpU
      rw [(embed_one_coords q).1, (embed_one_coords q).2] at hpU
      exact ⟨by exact_mod_cast hpU.1.1, by exact_mod_cast hpU.1.2,
        by exact_mod_cast hpU.2.1, by exact_mod_cast hpU.2.2⟩
    · intro a ha
      obtain ⟨r, hr⟩ := hp a ha
      have h := anchor_distance_sq hr
      rw [(embed_one_coords q).1, (embed_one_coords q).2] at h
      refine ⟨r, ?_⟩
      change (q.1 - a.1) ^ 2 + 1 * (q.2 - a.2) ^ 2 = r ^ 2
      rw [one_mul]
      apply Rat.cast_injective (α := ℝ)
      push_cast
      exact h

/-- Corvaja, Turchet and Zannier, Theorem 1.1 (https://arxiv.org/abs/2403.02030),
applied to the rational points `(0, 0)`, `(3, 0)`, and `(0, 4)`. -/
def H1 : Prop :=
  Dense {p : Plane | ∀ q ∈ rightTriangle, ∃ r : ℚ, dist p (embed 1 q) = (r : ℝ)}

/-- One can meet the next box while retaining a dense common-neighbor set.
The extension rule only needs to hold for cliques containing the fixed triangle. -/
def H2 : Prop :=
  ∀ F : Finset Point, Clique 1 F → rightTriangle ⊆ F → DenseNeighbors 1 F →
    ∀ b : Box, ∃ p, Inside b p ∧ (∀ q ∈ F, Compatible 1 p q) ∧ DenseNeighbors 1 (insert p F)

theorem dense_clique (h1 : H1) (h2 : H2) :
    ∃ S : Set Point, (∀ b : Box, ∃ p ∈ S, Inside b p) ∧ ∀ p ∈ S, ∀ q ∈ S, Compatible 1 p q := by
  classical
  obtain ⟨hseed, hn⟩ := right_triangle_seed h1
  let box : Box := ⟨(0, 1, 0, 1), by norm_num⟩
  obtain ⟨boxes, hboxes⟩ := @exists_surjective_nat Box ⟨box⟩ inferInstance
  let State := {F : Finset Point // Clique 1 F ∧ rightTriangle ⊆ F ∧ DenseNeighbors 1 F}
  have step (n : ℕ) (s : State) :
      ∃ t : State, s.val ⊆ t.val ∧ ∃ p ∈ t.val, Inside (boxes n) p := by
    obtain ⟨p, hbox, hp, hnext⟩ := h2 s.val s.prop.1 s.prop.2.1 s.prop.2.2 (boxes n)
    have hsub : s.val ⊆ insert p s.val := fun _ h => Finset.mem_insert_of_mem h
    exact ⟨⟨insert p s.val, clique_insert s.prop.1 hp, s.prop.2.1.trans hsub, hnext⟩,
      hsub, p, Finset.mem_insert_self _ _, hbox⟩
  let states : ℕ → State :=
    Nat.rec ⟨rightTriangle, hseed, Finset.Subset.rfl, hn⟩ (fun n s => (step n s).choose)
  have hstep (n : ℕ) : (states n).val ⊆ (states (n + 1)).val ∧
      ∃ p ∈ (states (n + 1)).val, Inside (boxes n) p :=
    (step n (states n)).choose_spec
  have hmono : Monotone (fun n => (states n).val) := monotone_nat_of_le_succ (fun n => (hstep n).1)
  refine ⟨{p | ∃ n, p ∈ (states n).val}, ?_, ?_⟩
  · intro b
    obtain ⟨n, rfl⟩ := hboxes b
    obtain ⟨p, hp, hb⟩ := (hstep n).2
    exact ⟨p, ⟨n + 1, hp⟩, hb⟩
  · rintro p ⟨m, hm⟩ q ⟨n, hn⟩
    exact (states (max m n)).prop.1 p (hmono (le_max_left m n) hm) q
      (hmono (le_max_right m n) hn)

theorem main : H1 → H2 → type_of% @OMA.S_opg_dense_rational_distance_sets_in_the_plane.main := by
  intro h1 h2
  obtain ⟨S, hS, hdist⟩ := dense_clique h1 h2
  have hOne : (0 : ℚ) < 1 := by norm_num
  refine ⟨embed 1 '' S, embed_dense hOne hS, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _
  obtain ⟨r, hr⟩ := hdist p hp q hq
  exact ⟨|r|, embed_dist hOne hr⟩

end OMA.R_opg_dense_rational_distance_sets_in_the_plane_R1
