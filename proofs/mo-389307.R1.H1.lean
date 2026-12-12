import OMAReductions.R_mo_389307_R1

/-!
# Coordinate chords on intersections of weighted cross-polytopes
Credit: @SimonkingCat. Source: https://mathoverflow.net/questions/389307.

On a coordinate line, changing the absolute value of its free coordinate changes
every facet load strictly in the same direction. Thus the only boundary points are
the two choices of sign. Applying every coordinate chord once gives the antipode.
-/

open OMA.S_mo_389307 OMA.R_mo_389307_R1
open Filter Topology Set
namespace WeightedChords389307
variable {n r : ℕ}

private noncomputable def axis {n : ℕ} (i : Fin n) : E n := PiLp.single 2 i 1

private def load {n : ℕ} (w : Fin n → ℝ) (x : E n) : ℝ := ∑ i, w i * |x i|

private def body {r n : ℕ} (w : Fin (r+1) → Fin n → ℝ) : Set (E n) :=
  {x | ∀ a, load (w a) x ≤ 1}

private def hits {n : ℕ} (K : Set (E n)) (u x : E n) : Set (E n) :=
  {y ∈ frontier K | ∃ t : ℝ, y = x + t • u}


private theorem continuous_load (w : Fin n → ℝ) : Continuous (load w) := by
  unfold load
  fun_prop

private theorem body_closed (w : Fin (r+1) → Fin n → ℝ) : IsClosed (body w) := by
  change IsClosed {x | ∀ a, load (w a) x ≤ 1}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_le (continuous_load (w a)) continuous_const

private theorem load_smul (w : Fin n → ℝ) (t : ℝ) (x : E n) :
    load w (t • x) = |t| * load w x := by
  unfold load
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change w i * |t * x i| = _
  rw [abs_mul]
  ring

private theorem frontier_iff (w : Fin (r+1) → Fin n → ℝ) (x : E n) :
    x ∈ frontier (body w) ↔ x ∈ body w ∧ ∃ a, load (w a) x = 1 := by
  rw [frontier, (body_closed w).closure_eq]
  constructor
  · rintro ⟨hx, hni⟩
    refine ⟨hx, ?_⟩
    by_contra! h
    have hopen : IsOpen {z : E n | ∀ a, load (w a) z < 1} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun a => isOpen_lt (continuous_load (w a)) continuous_const
    apply hni
    apply interior_maximal (show {z : E n | ∀ a, load (w a) z < 1} ⊆ body w from
      fun z hz a => (hz a).le) hopen
    exact fun a => lt_of_le_of_ne (hx a) (h a)
  · rintro ⟨hx, a, hsat⟩
    refine ⟨hx, ?_⟩
    intro hint
    have hf : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    have hev : ∀ᶠ t : ℝ in 𝓝 1, t • x ∈ body w := by
      apply hf.continuousAt.preimage_mem_nhds
      simpa only [one_smul] using mem_interior_iff_mem_nhds.mp hint
    obtain ⟨t, ht, htx⟩ := hev.exists_gt
    have hcap := htx a
    rw [load_smul, hsat, mul_one, abs_of_pos (by linarith)] at hcap
    linarith

private def flip (i : Fin n) (x : E n) : E n :=
  WithLp.toLp 2 fun j => if j = i then -x j else x j

private theorem flip_apply (i j : Fin n) (x : E n) :
    flip i x j = if j = i then -x j else x j := rfl

private theorem flip_load (w : Fin n → ℝ) (i : Fin n) (x : E n) :
    load w (flip i x) = load w x := by
  unfold load
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [flip_apply, hj]

private theorem flip_frontier (w : Fin (r+1) → Fin n → ℝ) (i : Fin n)
    {x : E n} (hx : x ∈ frontier (body w)) : flip i x ∈ frontier (body w) := by
  obtain ⟨hb, a, ha⟩ := (frontier_iff w x).mp hx
  apply (frontier_iff w _).mpr
  exact ⟨fun b => (flip_load (w b) i x).trans_le (hb b), a, (flip_load _ _ _).trans ha⟩

private theorem coord_off {i j : Fin n} {x y : E n} (hji : j ≠ i) {t : ℝ}
    (h : y = x + t • axis i) : y j = x j := by
  rw [h]
  change x j + t * (axis i j) = x j
  simp [axis, hji]

private theorem flip_on_line (i : Fin n) (x : E n) :
    ∃ t : ℝ, flip i x = x + t • axis i := by
  refine ⟨-2 * x i, PiLp.ext fun j => ?_⟩
  change flip i x j = x j + (-2 * x i) * (axis i j)
  by_cases hj : j = i
  · subst j
    simp [flip_apply, axis]
    ring
  · simp [flip_apply, axis, hj]

private theorem load_strict_of_single {w : Fin n → ℝ} {x y : E n} {i : Fin n}
    (wi : 0 < w i) (hxy : ∀ j, j ≠ i → y j = x j) (habs : |x i| < |y i|) :
    load w x < load w y := by
  unfold load
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = i
    · subst j
      exact (mul_lt_mul_of_pos_left habs wi).le
    · rw [hxy j h]
  · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left habs wi⟩

private theorem boundary_pair (w : Fin (r+1) → Fin n → ℝ) (hw : ∀ a i, 0 < w a i)
    {i : Fin n} {x y : E n} (hx : x ∈ frontier (body w)) (hy : y ∈ frontier (body w))
    (hline : ∃ t : ℝ, y = x + t • axis i) : y = x ∨ y = flip i x := by
  obtain ⟨t, ht⟩ := hline
  have hoff : ∀ j, j ≠ i → y j = x j := fun _ h => coord_off h ht
  have ⟨hbx, a, ha⟩ := (frontier_iff w x).mp hx
  have ⟨hby, b, hb⟩ := (frontier_iff w y).mp hy
  have habs : |y i| = |x i| := by
    rcases lt_trichotomy |y i| |x i| with h | h | h
    · have hlt := load_strict_of_single (hw b i) (fun j hj => (hoff j hj).symm) h
      linarith [hbx b]
    · exact h
    · have hlt := load_strict_of_single (hw a i) hoff h
      linarith [hby a]
  rcases abs_eq_abs.mp habs with he | he
  · left
    apply PiLp.ext
    intro j
    by_cases hj : j = i
    · simpa [hj] using he
    · exact hoff j hj
  · right
    apply PiLp.ext
    intro j
    by_cases hj : j = i
    · subst j
      simpa [flip_apply] using he
    · simpa [flip_apply, hj] using hoff j hj

private theorem hits_pair (w : Fin (r+1) → Fin n → ℝ) (hw : ∀ a i, 0 < w a i)
    (i : Fin n) {x : E n} (hx : x ∈ frontier (body w)) :
    hits (body w) (axis i) x = {x, flip i x} := by
  ext y
  constructor
  · rintro ⟨hy, hline⟩
    simpa using boundary_pair w hw hx hy hline
  · intro hy
    rcases (show y = x ∨ y = flip i x by simpa using hy) with rfl | rfl
    · exact ⟨hx, 0, by simp⟩
    · exact ⟨flip_frontier w i hx, flip_on_line i x⟩

private theorem theta_flip (w : Fin (r+1) → Fin n → ℝ) (hw : ∀ a i, 0 < w a i)
    (i : Fin n) {x y : E n} (hx : x ∈ frontier (body w))
    (hy : Theta (body w) (axis i) x y) : y = flip i x := by
  rcases hy with ⟨hy, hline, hother⟩
  rcases boundary_pair w hw hx hy hline with hxy | h
  · subst y
    rcases hother with h | h
    · exact False.elim (h rfl)
    · exact (h _ (flip_frontier w i hx) (flip_on_line i x)).symm
  · exact h

private theorem unique_chord (w : Fin (r+1) → Fin n → ℝ) (hw : ∀ a i, 0 < w a i)
    (i : Fin n) {x : E n} (hx : x ∈ frontier (body w)) :
    ∃! y, Theta (body w) (axis i) x y := by
  refine ⟨flip i x, ⟨flip_frontier w i hx, flip_on_line i x, ?_⟩, ?_⟩
  · by_cases he : flip i x = x
    · right
      intro z hz hl
      exact (boundary_pair w hw hx hz hl).elim id (fun h => h.trans he)
    · exact Or.inl he
  · intro y hy
    exact theta_flip w hw i hx hy

end WeightedChords389307

open WeightedChords389307

theorem OMA.solution : OMA.R_mo_389307_R1.H1 := by
  classical
  intro n r w _hn hw
  change (∀ i : Fin n, axis i ≠ 0 ∧ ∀ x ∈ frontier (body w),
      (hits (body w) (axis i) x).Finite ∧ (hits (body w) (axis i) x).ncard ≤ 2 ∧
      ∃! y, Theta (body w) (axis i) x y) ∧
    ∀ x : Fin (n+1) → E n, x 0 ∈ frontier (body w) →
      (∀ i : Fin n, Theta (body w) (axis i) (x i.castSucc) (x i.succ)) →
      x (Fin.last n) = -x 0 ∧ x (Fin.last n) ≠ x 0
  constructor
  · intro i
    constructor
    · intro h
      have he := congrArg (fun x : E n => x i) h
      simp [axis] at he
    · intro x hx
      rw [WeightedChords389307.hits_pair w hw i hx]
      refine ⟨Set.toFinite _, ?_, unique_chord w hw i hx⟩
      simpa using Set.ncard_insert_le x ({WeightedChords389307.flip i x} : Set (E n))
  · intro x hx hchain
    have hb (k : Fin (n+1)) : x k ∈ frontier (body w) :=
      Fin.induction hx (fun i _ => (hchain i).1) k
    have hs (i : Fin n) : x i.succ = WeightedChords389307.flip i (x i.castSucc) :=
      WeightedChords389307.theta_flip w hw i (hb _) (hchain i)
    have hc (j : Fin n) (k : Fin (n+1)) :
        x k j = if j.val < k.val then -(x 0 j) else x 0 j := by
      induction k using Fin.induction with
      | zero => simp
      | succ i ih =>
        rw [hs, WeightedChords389307.flip_apply]
        by_cases h : j = i
        · subst j
          simp [ih]
        · have hn : j.val ≠ i.val := fun hij => h (Fin.ext hij)
          simp only [h, if_false, ih, Fin.val_castSucc, Fin.val_succ]
          have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
          simp only [hiff]
    have hant : x (Fin.last n) = -x 0 := by
      apply PiLp.ext
      intro j
      simpa [j.isLt] using hc j (Fin.last n)
    refine ⟨hant, ?_⟩
    intro heq
    have hz : x 0 = 0 := by
      apply PiLp.ext
      intro j
      have hj := congrArg (fun v : E n => v j) (hant.symm.trans heq)
      change -(x 0 j) = x 0 j at hj
      change x 0 j = 0
      linarith
    obtain ⟨_, a, ha⟩ := (WeightedChords389307.frontier_iff w _).mp hx
    simp [hz, load] at ha
