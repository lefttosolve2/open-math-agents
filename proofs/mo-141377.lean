import OMAStatements.S_mo_141377

namespace OMA.S_mo_141377

private def metric {N L : ℕ} (v : Fin N → Fin L → Bool) : MatrixN N :=
  fun i j => ∑ c, if bits (fun a => v a c) i = bits (fun a => v a c) j then 0 else 1

private def cap {N : ℕ} (B : ℕ) (d : MatrixN N) : MatrixN N :=
  fun i j => min B (d i j)

private lemma state_iff (N B L : ℕ) (s : MatrixN N) :
    s ∈ states N B L ↔ ∃ v : Fin N → Fin L → Bool, cap B (metric v) = s := by
  induction L generalizing s with
  | zero =>
    simp only [states, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨fun _ _ => false, by ext i j; simp [cap, metric]⟩
    · rintro ⟨v,rfl⟩; ext i j; simp [metric, cap]
  | succ L ih =>
    have combine (v : Fin N → Fin (L+1) → Bool) :
        step B (cap B (metric (fun i c => v i c.succ))) (fun i => v i 0) = cap B (metric v) := by
      ext i j
      simp only [step, cap, metric, Fin.sum_univ_succ]
      omega
    simp only [states, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s,hs,u,rfl⟩
      obtain ⟨v,rfl⟩ := (ih s).mp hs
      refine ⟨fun i => Fin.cons (u i) (v i), ?_⟩
      simpa using (combine (fun i => Fin.cons (u i) (v i))).symm
    · rintro ⟨v,rfl⟩
      exact ⟨_, (ih _).mpr ⟨_, rfl⟩, _, combine v⟩

private lemma dist_pos {L : ℕ} (v u : Fin L → Bool) :
    0 < distance v u ↔ v ≠ u := by
  classical
  have hz : distance v u = 0 ↔ v = u := by
    simp only [distance, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
    constructor
    · intro h; funext c; specialize h c; split at h <;> simp_all
    · rintro rfl; simp
  simpa [Nat.pos_iff_ne_zero] using not_congr hz

private lemma properties {N L : ℕ} (W : ℕ) (self : Bool) (v : Fin N → Fin L → Bool) :
    let s := cap (2*W+1) (metric v)
    ((∀ i j, i ≠ j → 0 < s (some i) (some j)) ↔ Function.Injective v) ∧
    ((∀ i, s none (some i) = W) ↔ ∀ i, distance (fun _ => false) (v i) = W) ∧
    (∀ i, degree self W (fun a b => s (some a) (some b)) i =
      degree self W (fun a b => distance (v a) (v b)) i) ∧
    packing W (fun a b => s (some a) (some b)) =
      packing W (fun a b => distance (v a) (v b)) := by
  dsimp only
  have diag (i j : Fin N) : metric v (some i) (some j) = distance (v i) (v j) := rfl
  have wt (i : Fin N) : metric v none (some i) = distance (fun _ => false) (v i) := rfl
  constructor
  · simp only [cap, diag, lt_min_iff, Nat.zero_lt_succ, true_and, dist_pos]
    exact ⟨fun h i j e => by by_contra hn; exact h i j hn e,
      fun h i j hn e => hn (h e)⟩
  constructor
  · simp only [cap, wt]
    apply forall_congr'; intro i; omega
  constructor
  · intro i
    unfold degree
    congr 1
    ext j
    simp only [cap, diag, Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right
    intro _
    omega
  · unfold packing
    congr 1
    ext S
    simp only [cap, diag, Finset.mem_filter, Finset.mem_univ, true_and, le_min_iff]
    simp

end OMA.S_mo_141377

open OMA.S_mo_141377

theorem OMA.solution : type_of% @OMA.S_mo_141377.main := by
  intro p k w N _ _ a self
  unfold OMA.S_mo_141377.spectrum
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v,hv,hw,hd,ha⟩
    obtain ⟨h1,h2,h3,h4⟩ := properties (w^k) self v
    exact ⟨_, ⟨(state_iff ..).mpr ⟨v,rfl⟩, h1.mpr hv, h2.mpr hw, fun i => (h3 i).trans (hd i)⟩,
      h4.trans ha⟩
  · rintro ⟨s,⟨hs,h1,h2,h3⟩,h4⟩
    obtain ⟨v,rfl⟩ := (state_iff ..).mp hs
    obtain ⟨ha,hb,hc,hd⟩ := properties (w^k) self v
    exact ⟨v,ha.mp h1,hb.mp h2,fun i => (hc i).symm.trans (h3 i),hd.symm.trans h4⟩
