import OMAStatements.S_mo_128197
import Mathlib

namespace OMA.P128197
open OMA.S_mo_128197 Set

theorem box_mem {b : Box} {q : Point} (hq : q ∈ b.area) :
    b.lo.1 ≤ q.1 ∧ q.1 ≤ b.hi.1 ∧ b.lo.2 ≤ q.2 ∧ q.2 ≤ b.hi.2 := by
  simp only [Box.area, Set.mem_Icc, Prod.le_def] at hq
  exact ⟨hq.1.1, hq.2.1, hq.1.2, hq.2.2⟩

theorem far_ge {l u z x : ℝ} (h1 : l ≤ x) (h2 : x ≤ u) : (z - x) ^ 2 ≤ (far l u z) ^ 2 := by
  unfold far
  have hm1 : (l - z) ^ 2 ≤ (max |l - z| |u - z|) ^ 2 := by
    rw [← sq_abs (l - z)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hm2 : (u - z) ^ 2 ≤ (max |l - z| |u - z|) ^ 2 := by
    rw [← sq_abs (u - z)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  rcases le_total x z with h | h
  · nlinarith
  · nlinarith

theorem near_le {l u z x : ℝ} (h1 : l ≤ x) (h2 : x ≤ u) : (near l u z) ^ 2 ≤ (z - x) ^ 2 := by
  unfold near
  have hn : max 0 (max (l - z) (z - u)) ≤ |z - x| :=
    max_le (abs_nonneg _) (max_le (by linarith [neg_le_abs (z - x)])
      (by linarith [le_abs_self (z - x)]))
  calc (max 0 (max (l - z) (z - u))) ^ 2 ≤ |z - x| ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) hn 2
    _ = (z - x) ^ 2 := sq_abs _

theorem sq_le_farSq {b : Box} {q : Point} (hq : q ∈ b.area) (z : Point) :
    sqDist z q ≤ farSq b z := by
  obtain ⟨h1, h2, h3, h4⟩ := box_mem hq
  unfold sqDist farSq
  linarith [far_ge (z := z.1) h1 h2, far_ge (z := z.2) h3 h4]

theorem nearSq_le {b : Box} {q : Point} (hq : q ∈ b.area) (z : Point) :
    nearSq b z ≤ sqDist z q := by
  obtain ⟨h1, h2, h3, h4⟩ := box_mem hq
  unfold sqDist nearSq
  linarith [near_le (z := z.1) h1 h2, near_le (z := z.2) h3 h4]

theorem sqDist_comm (a c : Point) : sqDist a c = sqDist c a := by
  unfold sqDist; ring

theorem inside_sub {r : ℝ} {locked : Finset Point} {b : Box} (hb : b.area ⊆ room r)
    (hin : inside r locked b) : b.area ⊆ free r locked := fun q hq =>
  ⟨hb hq, fun z hz => (hin z hz).trans ((nearSq_le hq z).trans (le_of_eq (sqDist_comm _ _)))⟩

theorem possible_of {r : ℝ} {locked : Finset Point} {b : Box} {q : Point} (hq : q ∈ b.area)
    (hf : q ∈ free r locked) : possible r locked b := fun z hz =>
  (hf.2 z hz).trans ((le_of_eq (sqDist_comm _ _)).trans (sq_le_farSq hq z))

theorem area_pc (b : Box) : IsPathConnected b.area :=
  (convex_Icc b.lo b.hi).isPathConnected (nonempty_Icc.2 b.ordered)

theorem visits_inside {n : ℕ} (B : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point)
    (hB : ∀ i, (B i).area ⊆ room r) (i : Fin n)
    (hv : Visits B (fun j => inside r locked (B j)) p i) :
    (B i).area ⊆ pathComponentIn (free r locked) p := by
  induction hv with
  | start i hok hp => exact (area_pc (B i)).subset_pathComponentIn hp (inside_sub (hB i) hok)
  | @step i j _ hok hne ih =>
    obtain ⟨y, hyi, hyj⟩ := hne
    intro x hx
    exact (show JoinedIn (free r locked) p y from ih hyi).trans
      (((area_pc (B j)).joinedIn y hyj x hx).mono (inside_sub (hB j) hok))

theorem visits_possible {n : ℕ} (B : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point)
    (hp : p ∈ free r locked) (hcov : ∀ q ∈ room r, ∃ i, q ∈ (B i).area)
    (q : Point) (hq : q ∈ pathComponentIn (free r locked) p) :
    ∃ i, Visits B (fun j => possible r locked (B j)) p i ∧ q ∈ (B i).area := by
  have hJ : JoinedIn (free r locked) p q := hq
  let γ := hJ.somePath
  have hγ : ∀ t, γ t ∈ free r locked := hJ.somePath_mem
  let T : Set unitInterval :=
    ⋃ i ∈ {i | Visits B (fun j => possible r locked (B j)) p i}, γ ⁻¹' (B i).area
  let T' : Set unitInterval :=
    ⋃ i ∈ {i | ¬ Visits B (fun j => possible r locked (B j)) p i}, γ ⁻¹' (B i).area
  have hT : IsClosed T := (Set.toFinite _).isClosed_biUnion
    (fun i _ => isClosed_Icc.preimage γ.continuous)
  have hT' : IsClosed T' := (Set.toFinite _).isClosed_biUnion
    (fun i _ => isClosed_Icc.preimage γ.continuous)
  have hcomp : Tᶜ = T' := by
    ext t
    simp only [T, T', mem_compl_iff, mem_iUnion, Set.mem_preimage, mem_setOf_eq, exists_prop,
      not_exists, not_and]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := hcov (γ t) (hγ t).1
      exact ⟨i, fun hv => h i hv hi, hi⟩
    · rintro ⟨i, hni, hi⟩ j hj htj
      exact hni (Visits.step hj (possible_of hi (hγ t)) ⟨γ t, htj, hi⟩)
  have hclopen : IsClopen T := ⟨hT, by
    rw [← compl_compl T, hcomp]; exact hT'.isOpen_compl⟩
  have h0 : (0 : unitInterval) ∈ T := by
    obtain ⟨i, hi⟩ := hcov p hp.1
    simp only [T, mem_iUnion, Set.mem_preimage, mem_setOf_eq, exists_prop]
    refine ⟨i, Visits.start i (possible_of hi hp) hi, ?_⟩
    show γ 0 ∈ (B i).area
    rw [γ.source]; exact hi
  rcases isClopen_iff.1 hclopen with h | h
  · rw [h] at h0; simp at h0
  · have h1 : (1 : unitInterval) ∈ T := h ▸ mem_univ _
    simp only [T, mem_iUnion, Set.mem_preimage, mem_setOf_eq, exists_prop] at h1
    obtain ⟨i, hv, hi⟩ := h1
    have hi' : γ 1 ∈ (B i).area := hi
    rw [γ.target] at hi'
    exact ⟨i, hv, hi'⟩

theorem corner (b : Box) (p : Point) : ∃ c ∈ b.area, sqDist p c = farSq b p := by
  have ho := b.ordered
  rw [Prod.le_def] at ho
  obtain ⟨c1, hc1a, hc1b, hc1⟩ : ∃ c1, b.lo.1 ≤ c1 ∧ c1 ≤ b.hi.1 ∧
      (p.1 - c1) ^ 2 = (far b.lo.1 b.hi.1 p.1) ^ 2 := by
    unfold far
    rcases le_total |b.lo.1 - p.1| |b.hi.1 - p.1| with h | h
    · refine ⟨b.hi.1, ho.1, le_rfl, ?_⟩; rw [max_eq_right h, sq_abs]; ring
    · refine ⟨b.lo.1, le_rfl, ho.1, ?_⟩; rw [max_eq_left h, sq_abs]; ring
  obtain ⟨c2, hc2a, hc2b, hc2⟩ : ∃ c2, b.lo.2 ≤ c2 ∧ c2 ≤ b.hi.2 ∧
      (p.2 - c2) ^ 2 = (far b.lo.2 b.hi.2 p.2) ^ 2 := by
    unfold far
    rcases le_total |b.lo.2 - p.2| |b.hi.2 - p.2| with h | h
    · refine ⟨b.hi.2, ho.2, le_rfl, ?_⟩; rw [max_eq_right h, sq_abs]; ring
    · refine ⟨b.lo.2, le_rfl, ho.2, ?_⟩; rw [max_eq_left h, sq_abs]; ring
  refine ⟨(c1, c2), ?_, ?_⟩
  · simp only [Box.area, Set.mem_Icc, Prod.le_def]
    exact ⟨⟨hc1a, hc2a⟩, hc1b, hc2b⟩
  · show (p.1 - c1) ^ 2 + (p.2 - c2) ^ 2 = farSq b p
    rw [hc1, hc2]; rfl

end OMA.P128197

open OMA.P128197 OMA.S_mo_128197 Set in
theorem OMA.solution : type_of% @OMA.S_mo_128197.main := by
  refine ⟨?_, ?_⟩
  · intro n B r locked p hp hB hcov l u hl hu
    have hup : ∀ q ∈ pathComponentIn (free r locked) p, Real.sqrt (sqDist p q) ≤ u := by
      intro q hq
      obtain ⟨i, hv, hqi⟩ := visits_possible B r locked p hp hcov q hq
      exact (Real.sqrt_le_sqrt (sq_le_farSq hqi p)).trans (hu i hv)
    have hne : ((fun q => Real.sqrt (sqDist p q)) '' pathComponentIn (free r locked) p).Nonempty :=
      ⟨_, mem_image_of_mem _ (mem_pathComponentIn_self hp)⟩
    have hbdd : BddAbove ((fun q => Real.sqrt (sqDist p q)) '' pathComponentIn (free r locked) p) :=
      ⟨u, by rintro _ ⟨q, hq, rfl⟩; exact hup q hq⟩
    refine ⟨?_, csSup_le hne (by rintro _ ⟨q, hq, rfl⟩; exact hup q hq)⟩
    rcases hl with hl | ⟨i, hv, hli⟩
    · exact hl.trans (Real.sSup_nonneg (by rintro _ ⟨q, _, rfl⟩; exact Real.sqrt_nonneg _))
    · obtain ⟨c, hc, hcd⟩ := corner (B i) p
      have hcS := visits_inside B r locked p hB i hv hc
      calc l ≤ Real.sqrt (farSq (B i) p) := hli
        _ = Real.sqrt (sqDist p c) := by rw [hcd]
        _ ≤ travel r locked p := le_csSup hbdd ⟨c, hcS, rfl⟩
  · intro N r c lo hi h
    unfold meanTravel
    have hN : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).1) hN,
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (h i).2) hN⟩
