import OMAStatements.S_arxiv_2502_21294

/-!
# Upper bound for reduced Betti numbers of flag complexes (arXiv 2502.21294, Theorem 10)

Work with the clique complex of `G` restricted to a vertex set `V` (`FV`, `bdV`, `bettiV`); for
`V = univ` this is `reducedBetti`. Three ingredients:
* a cone (a vertex adjacent to all others) has vanishing reduced homology, via the chain homotopy
  `σ ↦ ± (σ ∪ {u})`, giving `card = rank 1 ≤ rank ∂ S + rank S ∂`;
* deleting a vertex `v`: faces split into those avoiding `v` and those containing `v` (the link),
  the boundary is block upper triangular with the link block equal to the link boundary up to
  diagonal sign scaling, so `β̃_{k+1}(V) ≤ β̃_{k+1}(V - v) + β̃_k(lk v)`;
* for a maximum-degree vertex `u` of degree `Δ`, deleting the `|V| - 1 - Δ` non-neighbours of `u`
  one by one ends in a cone, so `β̃_{k+1}(V) ≤ (|V| - 1 - Δ) f(Δ, k)`, and the balanced-partition
  arithmetic gives `(m - 1 - d) f(d, k) ≤ f(m, k + 1)` for the Turan-type bound `f`.
-/

open scoped BigOperators

namespace OMA.Arxiv250221294Proof

open Classical
open OMA.S_arxiv_2502_21294

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- Cliques of `G` of size `s` contained in `V`. -/
abbrev FV (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (s : ℕ) :=
  {t : Finset (Fin n) // t.card = s ∧ G.IsClique (t : Set (Fin n)) ∧ t ⊆ V}

/-- The boundary matrix of the clique complex of `G` restricted to `V` (same signs as
`boundaryMatrix`). -/
noncomputable def bdV (K : Type u) [Field K] (G : SimpleGraph (Fin n)) (V : Finset (Fin n))
    (s : ℕ) : Matrix (FV G V s) (FV G V (s + 1)) K :=
  fun a b =>
    if a.val ⊆ b.val then
      ∑ v ∈ b.val.filter (fun v => v ∉ a.val), (-1 : K) ^ (b.val.filter (fun w => w < v)).card
    else 0

/-- Reduced Betti number of the clique complex of `G` restricted to `V`. -/
noncomputable def bettiV (K : Type u) [Field K] (G : SimpleGraph (Fin n)) (V : Finset (Fin n))
    (k : ℕ) : ℕ :=
  Fintype.card (FV G V (k + 1)) - (bdV K G V k).rank - (bdV K G V (k + 1)).rank

/-- The Turan-type bound. -/
def fb (m k : ℕ) : ℕ :=
  ((m + k) / (k + 1) - 1) ^ (m % (k + 1)) * (m / (k + 1) - 1) ^ (k + 1 - m % (k + 1))

/-! ## Helper A: extremal arithmetic -/

lemma fb_closed (k q r : ℕ) (hr : r < k + 1) :
    fb ((k + 1) * q + r) k = q ^ r * (q - 1) ^ (k + 1 - r) := by
  unfold fb
  have h1 : ((k + 1) * q + r) / (k + 1) = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt hr, zero_add]
  have h2 : ((k + 1) * q + r) % (k + 1) = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [h1, h2]
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · simp
  · have h3 : ((k + 1) * q + r + k) / (k + 1) = q + 1 := by
      have : (k + 1) * q + r + k = (r - 1) + (k + 1) * (q + 1) := by
        rw [mul_add, mul_one]; omega
      rw [this, Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt (by omega)]
      simp
    rw [h3]; simp

lemma fb_succ (k d : ℕ) : fb (d + 1) k * (d / (k + 1) - 1) = fb d k * (d / (k + 1)) := by
  have hd := (Nat.div_add_mod d (k + 1)).symm
  have hr := Nat.mod_lt d (Nat.succ_pos k)
  set q := d / (k + 1)
  set r := d % (k + 1)
  rw [hd, fb_closed k q r hr]
  rcases Nat.lt_or_ge (r + 1) (k + 1) with h | h
  · rw [show (k + 1) * q + r + 1 = (k + 1) * q + (r + 1) by ring, fb_closed k q (r + 1) h,
      show k + 1 - r = (k + 1 - (r + 1)) + 1 by omega]
    ring
  · have hrk : r = k := by omega
    rw [show (k + 1) * q + r + 1 = (k + 1) * (q + 1) + 0 by rw [hrk]; ring,
      fb_closed k (q + 1) 0 (Nat.succ_pos k), hrk, show k + 1 - k = 1 by omega]
    simp
    ring

lemma fb_eq_zero (k d : ℕ) (h : d / (k + 1) ≤ 1) : fb d k = 0 := by
  have hd := (Nat.div_add_mod d (k + 1)).symm
  have hr := Nat.mod_lt d (Nat.succ_pos k)
  rw [hd, fb_closed k _ _ hr, show d / (k + 1) - 1 = 0 by omega,
    zero_pow (by omega), mul_zero]

lemma fb_le_succ (k d : ℕ) : fb d k ≤ fb (d + 1) k := by
  rcases le_or_gt (d / (k + 1)) 1 with h | h
  · rw [fb_eq_zero k d h]; exact Nat.zero_le _
  · have := fb_succ k d
    have h2 : fb d k * (d / (k + 1) - 1) ≤ fb (d + 1) k * (d / (k + 1) - 1) := by
      rw [this]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact Nat.le_of_mul_le_mul_right h2 (by omega)

lemma fb_mono (k : ℕ) {m m' : ℕ} (h : m ≤ m') : fb m k ≤ fb m' k :=
  (monotone_nat_of_le_succ (fun d => fb_le_succ k d)) h

/-- Balanced case. -/
lemma fb_bal (k d a : ℕ) (h1 : (d + k) / (k + 1) ≤ a) (h2 : a ≤ d / (k + 1) + 1) :
    (a - 1) * fb d k = fb (d + a) (k + 1) := by
  have hd := (Nat.div_add_mod d (k + 1)).symm
  have hr := Nat.mod_lt d (Nat.succ_pos k)
  set q := d / (k + 1)
  set r := d % (k + 1)
  have hQ : (d + k) / (k + 1) = if r = 0 then q else q + 1 := by
    split_ifs with h0
    · rw [hd, h0, add_zero, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos k),
        Nat.div_eq_of_lt (by omega), zero_add]
    · have : d + k = (r - 1) + (k + 1) * (q + 1) := by
        rw [mul_add, mul_one]; omega
      rw [this, Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt (by omega)]
      simp
  rw [hQ] at h1
  rw [hd, fb_closed k q r hr]
  split_ifs at h1 with h0
  · rw [h0]
    rcases Nat.eq_or_lt_of_le h2 with ha | ha
    · rw [ha, show (k + 1) * q + 0 + (q + 1) = (k + 1 + 1) * q + 1 by ring,
        fb_closed (k + 1) q 1 (by omega), show k + 1 + 1 - 1 = k + 1 by omega]
      simp
    · have ha' : a = q := by omega
      rw [ha', show (k + 1) * q + 0 + q = (k + 1 + 1) * q + 0 by ring,
        fb_closed (k + 1) q 0 (by omega)]
      simp [pow_succ]
      ring
  · have ha' : a = q + 1 := by omega
    rw [ha', show (k + 1) * q + r + (q + 1) = (k + 1 + 1) * q + (r + 1) by ring,
      fb_closed (k + 1) q (r + 1) (by omega), show k + 1 + 1 - (r + 1) = k + 1 - r by omega]
    simp
    ring

lemma fb_up_move (k d a : ℕ) (ha : d / (k + 1) + 2 ≤ a) :
    (a - 1) * fb d k ≤ (a - 1 - 1) * fb (d + 1) k := by
  rcases le_or_gt (d / (k + 1)) 1 with h | h
  · rw [fb_eq_zero k d h, mul_zero]; exact Nat.zero_le _
  · have hs := fb_succ k d
    obtain ⟨s, hs'⟩ : ∃ s, d / (k + 1) = s + 2 := ⟨d / (k + 1) - 2, by omega⟩
    rw [hs', show s + 2 - 1 = s + 1 by omega] at hs
    obtain ⟨t, rfl⟩ : ∃ t, a = s + 4 + t := ⟨a - (s + 4), by omega⟩
    apply Nat.le_of_mul_le_mul_right _ (show 0 < s + 1 by omega)
    rw [mul_assoc (s + 4 + t - 1 - 1), hs]
    simp only [show s + 4 + t - 1 = s + t + 3 by omega,
      show s + t + 3 - 1 = s + t + 2 by omega]
    nlinarith [Nat.zero_le (fb d k), Nat.zero_le t, Nat.zero_le s]

lemma fb_down_move (k e a : ℕ) (ha : a ≤ e / (k + 1)) :
    (a - 1) * fb (e + 1) k ≤ a * fb e k := by
  rcases le_or_gt (e / (k + 1)) 1 with h | h
  · rw [show a - 1 = 0 by omega, zero_mul]; exact Nat.zero_le _
  · have hs := fb_succ k e
    obtain ⟨s, hs'⟩ : ∃ s, e / (k + 1) = s + 2 := ⟨e / (k + 1) - 2, by omega⟩
    rw [hs', show s + 2 - 1 = s + 1 by omega] at hs
    rw [hs'] at ha
    apply Nat.le_of_mul_le_mul_right _ (show 0 < s + 2 by omega)
    rw [mul_assoc a, ← hs]
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0]; simp
    obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
    simp only [show t + 1 - 1 = t by omega]
    nlinarith [Nat.zero_le (fb (e + 1) k)]

lemma fb_up (k : ℕ) : ∀ a d : ℕ, (d + k) / (k + 1) ≤ a →
    (a - 1) * fb d k ≤ fb (d + a) (k + 1) := by
  intro a
  induction a with
  | zero => intro d _; simp
  | succ a ih =>
    intro d h
    rcases le_or_gt (a + 1) (d / (k + 1) + 1) with h2 | h2
    · exact (fb_bal k d (a + 1) h h2).le
    · have hq : (d + 1 + k) / (k + 1) = d / (k + 1) + 1 := by
        rw [show d + 1 + k = d + (k + 1) by ring, Nat.add_div_right _ (Nat.succ_pos k)]
      calc (a + 1 - 1) * fb d k ≤ (a + 1 - 1 - 1) * fb (d + 1) k :=
            fb_up_move k d (a + 1) (by omega)
        _ = (a - 1) * fb (d + 1) k := by simp
        _ ≤ fb (d + 1 + a) (k + 1) := ih (d + 1) (by omega)
        _ = fb (d + (a + 1)) (k + 1) := by ring_nf

lemma fb_down (k : ℕ) : ∀ d a : ℕ, a ≤ d / (k + 1) + 1 →
    (a - 1) * fb d k ≤ fb (d + a) (k + 1) := by
  intro d
  induction d with
  | zero =>
    intro a h
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · simp [h0]
    · exact (fb_bal k 0 a (by rw [zero_add, Nat.div_eq_of_lt (Nat.lt_succ_self k)]; omega) h).le
  | succ e ih =>
    intro a h
    rcases le_or_gt ((e + 1 + k) / (k + 1)) a with h1 | h1
    · exact (fb_bal k (e + 1) a h1 h).le
    · have hq : (e + 1 + k) / (k + 1) = e / (k + 1) + 1 := by
        rw [show e + 1 + k = e + (k + 1) by ring, Nat.add_div_right _ (Nat.succ_pos k)]
      calc (a - 1) * fb (e + 1) k ≤ a * fb e k := fb_down_move k e a (by omega)
        _ = (a + 1 - 1) * fb e k := by simp
        _ ≤ fb (e + (a + 1)) (k + 1) := ih (a + 1) (by omega)
        _ = fb (e + 1 + a) (k + 1) := by ring_nf

lemma fb_step (k m d : ℕ) (h : d + 1 ≤ m) : (m - 1 - d) * fb d k ≤ fb m (k + 1) := by
  have hm : m = d + (m - d) := by omega
  rw [show m - 1 - d = m - d - 1 by omega]
  rw [hm, show d + (m - d) - d = m - d by omega]
  rcases le_or_gt ((d + k) / (k + 1)) (m - d) with h1 | h1
  · exact fb_up k (m - d) d h1
  · have : (d + k) / (k + 1) ≤ d / (k + 1) + 1 := by
      rw [show d / (k + 1) + 1 = (d + (k + 1)) / (k + 1) from
        (Nat.add_div_right _ (Nat.succ_pos k)).symm]
      exact Nat.div_le_div_right (by omega)
    exact fb_down k d (m - d) (by omega)

/-! ## Helper B: cones have vanishing reduced homology -/

lemma coneB_rank_add_le {m p : Type*} [Fintype m] [Fintype p] (A B : Matrix m p K) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma coneB_filter_insert (a : Finset (Fin n)) (v : Fin n) (hv : v ∉ a) :
    (insert v a).filter (fun w => w ∉ a) = {v} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd h1 h2
  · rintro rfl
    exact ⟨Or.inl rfl, hv⟩

lemma coneB_sq (m : ℕ) : ((-1 : K) ^ m) * (-1) ^ m = 1 := by
  rw [← mul_pow]; simp

lemma coneB_lt_insert_self (a : Finset (Fin n)) (u : Fin n) :
    (insert u a).filter (fun w => w < u) = a.filter (fun w => w < u) := by
  rw [Finset.filter_insert]; simp

lemma coneB_entry (σ σ' : Finset (Fin n)) (u : Fin n) (hc : σ.card = σ'.card) :
    ((if u ∉ σ' ∧ σ ⊆ insert u σ' then
        (∑ v ∈ (insert u σ').filter (fun v => v ∉ σ),
          (-1 : K) ^ ((insert u σ').filter (fun w => w < v)).card)
          * (-1 : K) ^ (σ'.filter (fun w => w < u)).card else 0) +
      (if u ∈ σ ∧ σ.erase u ⊆ σ' then
        (-1 : K) ^ ((σ.erase u).filter (fun w => w < u)).card *
          ∑ v ∈ σ'.filter (fun v => v ∉ σ.erase u), (-1 : K) ^ (σ'.filter (fun w => w < v)).card
        else 0)) = if σ = σ' then 1 else 0 := by
  by_cases hu : u ∈ σ <;> by_cases hu' : u ∈ σ'
  · have h1 : ¬ (u ∉ σ' ∧ σ ⊆ insert u σ') := fun h => h.1 hu'
    rw [if_neg h1, zero_add]
    by_cases hs : σ.erase u ⊆ σ'
    · have hss : σ ⊆ σ' := by
        intro w hw
        by_cases hwu : w = u
        · exact hwu ▸ hu'
        · exact hs (Finset.mem_erase.2 ⟨hwu, hw⟩)
      have heq : σ = σ' := Finset.eq_of_subset_of_card_le hss hc.ge
      subst heq
      rw [if_pos ⟨hu, hs⟩, if_pos rfl]
      obtain ⟨ρ, hρu, rfl⟩ : ∃ ρ, u ∉ ρ ∧ σ = insert u ρ :=
        ⟨σ.erase u, Finset.notMem_erase u σ, (Finset.insert_erase hu).symm⟩
      rw [Finset.erase_insert hρu, coneB_filter_insert ρ u hρu, Finset.sum_singleton,
        coneB_lt_insert_self, coneB_sq]
    · have hne : σ ≠ σ' := by
        rintro rfl; exact hs (Finset.erase_subset u σ)
      rw [if_neg (fun h => hs h.2), if_neg hne]
  · -- u in σ, u not in σ'
    have hne : σ ≠ σ' := by rintro rfl; exact hu' hu
    rw [if_neg hne]
    by_cases hs : σ.erase u ⊆ σ'
    · rw [if_pos ⟨hu', Finset.subset_insert_iff.2 hs⟩, if_pos ⟨hu, hs⟩]
      obtain ⟨ρ, hρu, rfl⟩ : ∃ ρ, u ∉ ρ ∧ σ = insert u ρ :=
        ⟨σ.erase u, Finset.notMem_erase u σ, (Finset.insert_erase hu).symm⟩
      rw [Finset.erase_insert hρu] at hs ⊢
      have hcard : ρ.card + 1 = σ'.card := by rw [← hc, Finset.card_insert_of_notMem hρu]
      have hss : ρ ⊂ σ' := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨hs, ?_⟩
        rintro rfl; omega
      obtain ⟨x, hx, hxρ⟩ := Finset.exists_of_ssubset hss
      have hσ' : σ' = insert x ρ := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset hx hs
        · rw [Finset.card_insert_of_notMem hxρ]; omega
      subst hσ'
      have hxu : x ≠ u := by rintro rfl; exact hu' (Finset.mem_insert_self _ _)
      have hf1 : (insert u (insert x ρ)).filter (fun v => v ∉ insert u ρ) = {x} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨h1 | h1 | h1, h2, h3⟩
          · exact absurd h1 h2
          · exact h1
          · exact absurd h1 h3
        · rintro rfl
          exact ⟨Or.inr (Or.inl rfl), hxu, hxρ⟩
      rw [hf1, coneB_filter_insert ρ x hxρ, Finset.sum_singleton, Finset.sum_singleton]
      rcases lt_or_gt_of_ne hxu with h | h
      · have h' : ¬ u < x := not_lt.2 h.le
        simp only [Finset.filter_insert, h, h', lt_irrefl, if_true, if_false]
        rw [Finset.card_insert_of_notMem (by simp [hxρ]), pow_succ]
        ring
      · have h' : ¬ x < u := not_lt.2 h.le
        simp only [Finset.filter_insert, h, h', lt_irrefl, if_true, if_false]
        rw [Finset.card_insert_of_notMem (by simp [hρu]), pow_succ]
        ring
    · rw [if_neg (fun h => hs (Finset.subset_insert_iff.1 h.2)), if_neg (fun h => hs h.2),
        add_zero]
  · -- u not in σ, u in σ'
    have hne : σ ≠ σ' := by rintro rfl; exact hu hu'
    rw [if_neg (fun h => h.1 hu'), if_neg (fun h => hu h.1), if_neg hne, add_zero]
  · -- u not in σ, u not in σ'
    rw [if_neg (show ¬ (u ∈ σ ∧ σ.erase u ⊆ σ') from fun h => hu h.1), add_zero]
    by_cases hs : σ ⊆ insert u σ'
    · have hss : σ ⊆ σ' := (Finset.subset_insert_iff_of_notMem hu).1 hs
      have heq : σ = σ' := Finset.eq_of_subset_of_card_le hss hc.ge
      subst heq
      rw [if_pos ⟨hu', hs⟩, if_pos rfl, coneB_filter_insert σ u hu, Finset.sum_singleton,
        coneB_lt_insert_self, coneB_sq]
    · have hne : σ ≠ σ' := by rintro rfl; exact hs (Finset.subset_insert _ _)
      rw [if_neg (fun h => hs h.2), if_neg hne]


noncomputable def coneS (K : Type u) [Field K] (G : SimpleGraph (Fin n)) (V : Finset (Fin n))
    (u : Fin n) (s : ℕ) : Matrix (FV G V (s + 1)) (FV G V s) K :=
  fun τ σ => if u ∉ σ.val ∧ τ.val = insert u σ.val then
    (-1 : K) ^ (σ.val.filter (fun w => w < u)).card else 0

lemma coneB_T1 (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (u : Fin n) (hu : u ∈ V)
    (hcone : ∀ w ∈ V, w ≠ u → G.Adj u w) (k : ℕ) (σ σ' : FV G V (k + 1)) :
    (bdV K G V (k + 1) * coneS K G V u (k + 1)) σ σ' =
      if u ∉ σ'.val ∧ σ.val ⊆ insert u σ'.val then
        (∑ v ∈ (insert u σ'.val).filter (fun v => v ∉ σ.val),
          (-1 : K) ^ ((insert u σ'.val).filter (fun w => w < v)).card)
          * (-1 : K) ^ (σ'.val.filter (fun w => w < u)).card else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : u ∈ σ'.val
  · rw [if_neg (fun h' => h'.1 h)]
    apply Finset.sum_eq_zero
    intro τ _
    have : ¬ (u ∉ σ'.val ∧ τ.val = insert u σ'.val) := fun h' => h'.1 h
    simp only [coneS, if_neg this, mul_zero]
  · have hcard : (insert u σ'.val).card = k + 1 + 1 := by
      rw [Finset.card_insert_of_notMem h, σ'.2.1]
    have hcl : G.IsClique ((insert u σ'.val : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert]
      exact σ'.2.2.1.insert (fun b hb hub => hcone b (σ'.2.2.2 hb) (Ne.symm hub))
    have hsub : insert u σ'.val ⊆ V := Finset.insert_subset hu σ'.2.2.2
    rw [Finset.sum_eq_single ⟨insert u σ'.val, hcard, hcl, hsub⟩]
    · have hc0 : coneS K G V u (k + 1) ⟨insert u σ'.val, hcard, hcl, hsub⟩ σ' =
          (-1 : K) ^ (σ'.val.filter (fun w => w < u)).card := by
        simp [coneS, h]
      rw [hc0]
      by_cases hs : σ.val ⊆ insert u σ'.val
      · simp only [bdV]
        rw [if_pos hs, if_pos ⟨h, hs⟩]
      · simp only [bdV]
        rw [if_neg hs, if_neg (fun h' => hs h'.2), zero_mul]
    · intro τ _ hτ
      have : ¬ (u ∉ σ'.val ∧ τ.val = insert u σ'.val) := fun h' => hτ (Subtype.ext h'.2)
      simp only [coneS, if_neg this, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'

lemma coneB_T2 (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (u : Fin n) (k : ℕ)
    (σ σ' : FV G V (k + 1)) :
    (coneS K G V u k * bdV K G V k) σ σ' =
      if u ∈ σ.val ∧ σ.val.erase u ⊆ σ'.val then
        (-1 : K) ^ ((σ.val.erase u).filter (fun w => w < u)).card *
          ∑ v ∈ σ'.val.filter (fun v => v ∉ σ.val.erase u),
            (-1 : K) ^ (σ'.val.filter (fun w => w < v)).card
        else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : u ∈ σ.val
  · have hcard : (σ.val.erase u).card = k := by
      rw [Finset.card_erase_of_mem h, σ.2.1]; omega
    have hcl : G.IsClique ((σ.val.erase u : Finset (Fin n)) : Set (Fin n)) :=
      σ.2.2.1.subset (by intro x hx; exact Finset.mem_of_mem_erase hx)
    have hsub : σ.val.erase u ⊆ V := (Finset.erase_subset u _).trans σ.2.2.2
    rw [Finset.sum_eq_single ⟨σ.val.erase u, hcard, hcl, hsub⟩]
    · have hc0 : coneS K G V u k σ ⟨σ.val.erase u, hcard, hcl, hsub⟩ =
          (-1 : K) ^ ((σ.val.erase u).filter (fun w => w < u)).card := by
        simp only [coneS]
        rw [if_pos ⟨Finset.notMem_erase u _, (Finset.insert_erase h).symm⟩]
      rw [hc0]
      by_cases hs : σ.val.erase u ⊆ σ'.val
      · simp only [bdV]
        rw [if_pos hs, if_pos ⟨h, hs⟩]
      · simp only [bdV]
        rw [if_neg hs, mul_zero, if_neg (fun h' => hs h'.2)]
    · intro ρ _ hρ
      have : ¬ (u ∉ ρ.val ∧ σ.val = insert u ρ.val) := by
        rintro ⟨h1, h2⟩
        apply hρ
        apply Subtype.ext
        show ρ.val = σ.val.erase u
        rw [h2, Finset.erase_insert h1]
      simp only [coneS, if_neg this, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg (fun h' => h h'.1)]
    apply Finset.sum_eq_zero
    intro ρ _
    have : ¬ (u ∉ ρ.val ∧ σ.val = insert u ρ.val) := by
      rintro ⟨_, h2⟩
      exact h (h2 ▸ Finset.mem_insert_self u ρ.val)
    simp only [coneS, if_neg this, zero_mul]


lemma bettiV_cone (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (u : Fin n) (hu : u ∈ V)
    (hcone : ∀ w ∈ V, w ≠ u → G.Adj u w) (k : ℕ) : bettiV K G V k = 0 := by
  have hid : bdV K G V (k + 1) * coneS K G V u (k + 1) + coneS K G V u k * bdV K G V k = 1 := by
    ext σ σ'
    rw [Matrix.add_apply, coneB_T1 G V u hu hcone, coneB_T2, Matrix.one_apply,
      coneB_entry σ.val σ'.val u (by rw [σ.2.1, σ'.2.1])]
    by_cases h : σ = σ'
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'))]
  have hle : Fintype.card (FV G V (k + 1)) ≤ (bdV K G V k).rank + (bdV K G V (k + 1)).rank := by
    rw [← Matrix.rank_one (R := K) (n := FV G V (k + 1)), ← hid]
    refine (coneB_rank_add_le _ _).trans ?_
    rw [add_comm (bdV K G V k).rank]
    exact add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  unfold bettiV
  omega

/-! ### Auxiliary lemmas for Helper C -/

/-- Summing against a vector extended by zero from a subtype. -/
lemma sum_mul_extend {ι : Type*} [Fintype ι] (r : ι → Prop) [DecidablePred r] (g : ι → K)
    (x : {j // r j} → K) :
    ∑ j, g j * (if h : r j then x ⟨j, h⟩ else 0) = ∑ j : {j // r j}, g j * x j := by
  rw [← Fintype.sum_subtype_add_sum_subtype r]
  have h1 : ∑ j : {j // r j}, g j * (if h : r j then x ⟨j, h⟩ else 0) =
      ∑ j : {j // r j}, g j * x j :=
    Finset.sum_congr rfl (fun j _ => by rw [dif_pos j.2])
  have h2 : ∑ j : {j // ¬ r j}, g j * (if h : r j then x ⟨j, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [dif_neg j.2, mul_zero])
  rw [h1, h2, add_zero]

/-- Block rank inequality: a matrix with a zero lower-left block has rank at least the sum of
the ranks of its diagonal blocks. -/
lemma rank_block_le {m ι : Type*} [Fintype m] [Fintype ι] (M : Matrix m ι K) (p : m → Prop)
    (q : ι → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ i j, p i → ¬ q j → M i j = 0) :
    (M.submatrix (fun i : {i // ¬ p i} => i.1) (fun j : {j // ¬ q j} => j.1)).rank +
      (M.submatrix (fun i : {i // p i} => i.1) (fun j : {j // q j} => j.1)).rank ≤ M.rank := by
  set f := M.mulVecLin with hf
  let πp : (m → K) →ₗ[K] ({i // p i} → K) := LinearMap.funLeft K K Subtype.val
  let πn : (m → K) →ₗ[K] ({i // ¬ p i} → K) := LinearMap.funLeft K K Subtype.val
  let φ := πp ∘ₗ (LinearMap.range f).subtype
  have key := LinearMap.finrank_range_add_finrank_ker φ
  have hD : LinearMap.range (M.submatrix (fun i : {i // p i} => i.1)
      (fun j : {j // q j} => j.1)).mulVecLin ≤ LinearMap.range φ := by
    rintro y ⟨x, rfl⟩
    refine ⟨⟨M.mulVecLin (fun j => if h : q j then x ⟨j, h⟩ else 0), ⟨_, rfl⟩⟩, ?_⟩
    funext i
    simp only [φ, πp, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.funLeft_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply]
    exact sum_mul_extend q (fun j => M i.1 j) x
  have hA : LinearMap.range (M.submatrix (fun i : {i // ¬ p i} => i.1)
      (fun j : {j // ¬ q j} => j.1)).mulVecLin ≤
      (LinearMap.ker φ).map (πn ∘ₗ (LinearMap.range f).subtype) := by
    rintro y ⟨x, rfl⟩
    refine ⟨⟨M.mulVecLin (fun j => if h : ¬ q j then x ⟨j, h⟩ else 0), ⟨_, rfl⟩⟩, ?_, ?_⟩
    · show φ _ = 0
      funext i
      simp only [φ, πp, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.funLeft_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Pi.zero_apply]
      rw [sum_mul_extend (fun j => ¬ q j) (fun j => M i.1 j) x]
      exact Finset.sum_eq_zero (fun j _ => by rw [h i.1 j.1 i.2 j.2, zero_mul])
    · funext i
      simp only [πn, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.funLeft_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.submatrix_apply]
      exact sum_mul_extend (fun j => ¬ q j) (fun j => M i.1 j) x
  have h1 := Submodule.finrank_mono hD
  have h2 := (Submodule.finrank_mono hA).trans (Submodule.finrank_map_le _ _)
  have h3 : M.rank = Module.finrank K (LinearMap.range f) := rfl
  unfold Matrix.rank
  rw [← hf]
  omega

/-- Faces avoiding `v` are the faces of `V.erase v`. -/
def eOut (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (v : Fin n) (s : ℕ) :
    {t : FV G V s // v ∉ t.val} ≃ FV G (V.erase v) s where
  toFun t := ⟨t.1.1, t.1.2.1, t.1.2.2.1, fun x hx =>
    Finset.mem_erase.2 ⟨fun e => t.2 (e ▸ hx), t.1.2.2.2 hx⟩⟩
  invFun t := ⟨⟨t.1, t.2.1, t.2.2.1, t.2.2.2.trans (Finset.erase_subset _ _)⟩,
    fun e => Finset.notMem_erase v V (t.2.2.2 e)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma notMem_link (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (v : Fin n) :
    v ∉ V.filter (G.Adj v) := by
  intro e
  exact G.irrefl (Finset.mem_filter.1 e).2

/-- Faces containing `v` correspond to faces of the link of `v`. -/
def eIn (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (v : Fin n) (hv : v ∈ V) (s : ℕ) :
    {t : FV G V (s + 1) // v ∈ t.val} ≃ FV G (V.filter (G.Adj v)) s where
  toFun t := ⟨t.1.1.erase v, by rw [Finset.card_erase_of_mem t.2, t.1.2.1]; rfl,
    t.1.2.2.1.subset (Finset.coe_subset.2 (Finset.erase_subset _ _)), by
      intro x hx
      rw [Finset.mem_erase] at hx
      exact Finset.mem_filter.2 ⟨t.1.2.2.2 hx.2, t.1.2.2.1 t.2 hx.2 (Ne.symm hx.1)⟩⟩
  invFun u := ⟨⟨insert v u.1, by
      rw [Finset.card_insert_of_notMem (fun e => notMem_link G V v (u.2.2.2 e)), u.2.1], by
      rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      exact ⟨u.2.2.1, fun b hb _ => (Finset.mem_filter.1 (u.2.2.2 hb)).2⟩, by
      intro x hx
      rcases Finset.mem_insert.1 hx with e | e
      · exact e ▸ hv
      · exact (Finset.mem_filter.1 (u.2.2.2 e)).1⟩, Finset.mem_insert_self _ _⟩
  left_inv t := Subtype.ext (Subtype.ext (Finset.insert_erase t.2))
  right_inv u := Subtype.ext (Finset.erase_insert (fun e => notMem_link G V v (u.2.2.2 e)))

lemma card_FV_split (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (v : Fin n) (hv : v ∈ V)
    (s : ℕ) :
    Fintype.card (FV G V (s + 1)) =
      Fintype.card (FV G (V.erase v) (s + 1)) + Fintype.card (FV G (V.filter (G.Adj v)) s) := by
  rw [← Fintype.card_congr (Equiv.sumCompl (fun t : FV G V (s + 1) => v ∈ t.val)),
    Fintype.card_sum, Fintype.card_congr (eIn G V v hv s), Fintype.card_congr (eOut G V v (s + 1))]
  omega

/-- The sign identity relating the link boundary to the star block. -/
lemma entry_sign (u w : Finset (Fin n)) (v : Fin n) (hu : v ∉ u) (hw : v ∉ w)
    (hcard : w.card = u.card + 1) :
    (if u ⊆ w then ∑ x ∈ w.filter (fun x => x ∉ u), (-1 : K) ^ (w.filter (fun y => y < x)).card
      else 0) =
    -(-1 : K) ^ (u.filter (fun y => y < v)).card *
      (if insert v u ⊆ insert v w then
        ∑ x ∈ (insert v w).filter (fun x => x ∉ insert v u),
          (-1 : K) ^ ((insert v w).filter (fun y => y < x)).card
        else 0) *
      (-1 : K) ^ (w.filter (fun y => y < v)).card := by
  by_cases h : u ⊆ w
  · obtain ⟨x, hxu, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨h, hcard.symm⟩
    have hxv : x ≠ v := fun e => hw (e ▸ Finset.mem_insert_self _ _)
    have h' : insert v u ⊆ insert v (insert x u) := Finset.insert_subset_insert _ h
    rw [if_pos h, if_pos h']
    have f1 : (insert x u).filter (fun y => y ∉ u) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e | e, h2⟩
        · exact e
        · exact absurd e h2
      · rintro rfl
        exact ⟨Or.inl rfl, hxu⟩
    have f2 : (insert v (insert x u)).filter (fun y => y ∉ insert v u) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨e | e | e, h2, h3⟩
        · exact absurd e h2
        · exact e
        · exact absurd e h3
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), hxv, hxu⟩
    rw [f1, f2, Finset.sum_singleton, Finset.sum_singleton]
    have c1 : ((insert v (insert x u)).filter (fun y => y < x)).card =
        ((insert x u).filter (fun y => y < x)).card + if v < x then 1 else 0 := by
      rw [Finset.filter_insert]
      split_ifs with hvx
      · rw [Finset.card_insert_of_notMem]
        intro e
        exact hw (Finset.mem_filter.1 e).1
      · rfl
    have c2 : ((insert x u).filter (fun y => y < v)).card =
        (u.filter (fun y => y < v)).card + if x < v then 1 else 0 := by
      rw [Finset.filter_insert]
      split_ifs with hxv'
      · rw [Finset.card_insert_of_notMem]
        intro e
        exact hxu (Finset.mem_filter.1 e).1
      · rfl
    rw [c1, c2]
    set a := ((insert x u).filter (fun y => y < x)).card
    set b := (u.filter (fun y => y < v)).card
    have hε : (-1 : K) ^ b * (-1 : K) ^ b = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rcases lt_or_gt_of_ne hxv with hlt | hlt
    · rw [if_neg (not_lt.2 hlt.le), if_pos hlt, pow_add, pow_add]
      linear_combination (-(-1 : K) ^ a) * hε
    · rw [if_pos hlt, if_neg (not_lt.2 hlt.le), pow_add, pow_add]
      linear_combination (-(-1 : K) ^ a) * hε
  · rw [if_neg h, if_neg, mul_zero, zero_mul]
    intro h'
    apply h
    intro y hy
    rcases Finset.mem_insert.1 (h' (Finset.mem_insert_of_mem hy)) with e | e
    · exact absurd (e ▸ hy) hu
    · exact e

/-- Rank splitting for vertex deletion. -/
lemma rank_split (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (v : Fin n) (hv : v ∈ V)
    (s : ℕ) :
    (bdV K G (V.erase v) (s + 1)).rank + (bdV K G (V.filter (G.Adj v)) s).rank ≤
      (bdV K G V (s + 1)).rank := by
  have hb := rank_block_le (bdV K G V (s + 1)) (fun i => v ∈ i.val) (fun j => v ∈ j.val)
    (by
      intro i j hi hj
      simp only [bdV]
      rw [if_neg]
      intro e
      exact hj (e hi))
  have hA : (bdV K G V (s + 1)).submatrix (fun i : {i : FV G V (s + 1) // ¬ v ∈ i.val} => i.1)
      (fun j : {j : FV G V (s + 1 + 1) // ¬ v ∈ j.val} => j.1) =
      (bdV K G (V.erase v) (s + 1)).submatrix (eOut G V v (s + 1)) (eOut G V v (s + 1 + 1)) := by
    ext i j
    rfl
  rw [hA, Matrix.rank_submatrix] at hb
  set D := (bdV K G V (s + 1)).submatrix (fun i : {i : FV G V (s + 1) // v ∈ i.val} => i.1)
      (fun j : {j : FV G V (s + 1 + 1) // v ∈ j.val} => j.1) with hDdef
  have hL : bdV K G (V.filter (G.Adj v)) s =
      Matrix.diagonal (fun u : FV G (V.filter (G.Adj v)) s =>
          -(-1 : K) ^ (u.1.filter (fun y => y < v)).card) *
        D.submatrix (eIn G V v hv s).symm (eIn G V v hv (s + 1)).symm *
        Matrix.diagonal (fun w : FV G (V.filter (G.Adj v)) (s + 1) =>
          (-1 : K) ^ (w.1.filter (fun y => y < v)).card) := by
    ext u w
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [hDdef, Matrix.submatrix_apply, bdV]
    exact entry_sign u.1 w.1 v (fun e => notMem_link G V v (u.2.2.2 e))
      (fun e => notMem_link G V v (w.2.2.2 e)) (by rw [u.2.1, w.2.1])
  have hr : (bdV K G (V.filter (G.Adj v)) s).rank ≤ D.rank := by
    rw [hL]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    rw [Matrix.rank_submatrix]
  omega

/-! ## Helper C: vertex deletion inequality -/

lemma bettiV_delete (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (v : Fin n) (hv : v ∈ V)
    (k : ℕ) :
    bettiV K G V (k + 1) ≤ bettiV K G (V.erase v) (k + 1) + bettiV K G (V.filter (G.Adj v)) k := by
  have hc := card_FV_split G V v hv (k + 1)
  have h1 := rank_split (K := K) G V v hv k
  have h2 := rank_split (K := K) G V v hv (k + 1)
  unfold bettiV
  omega

/-! ## Assembly -/

lemma rank_pos_of_ne {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m' n' K) (i : m') (j : n') (h : A i j ≠ 0) : 1 ≤ A.rank := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
  have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin :=
    LinearMap.mem_range_self _ _
  rw [h0, Submodule.mem_bot] at hmem
  have hi := congrFun hmem i
  simp at hi
  exact h hi

lemma bettiV_empty (G : SimpleGraph (Fin n)) (k : ℕ) : bettiV K G ∅ k = 0 := by
  have : Fintype.card (FV G (∅ : Finset (Fin n)) (k + 1)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun t => ?_⟩
    have h1 := t.2.1
    have h2 : t.1 = ∅ := Finset.subset_empty.mp t.2.2.2
    rw [h2] at h1
    simp at h1
  unfold bettiV
  rw [this]
  simp

lemma card_FV_one_le (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) :
    Fintype.card (FV G V 1) ≤ V.card := by
  have hne : ∀ t : FV G V 1, t.1.Nonempty := fun t => Finset.card_pos.mp (by rw [t.2.1]; norm_num)
  let f : FV G V 1 → {x // x ∈ V} := fun t => ⟨t.1.min' (hne t), t.2.2.2 (Finset.min'_mem _ _)⟩
  have hinj : Function.Injective f := by
    intro t t' h
    have h' : t.1.min' (hne t) = t'.1.min' (hne t') := congrArg Subtype.val h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp t.2.1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp t'.2.1
    simp only [ha, hb, Finset.min'_singleton] at h'
    apply Subtype.ext
    rw [ha, hb, h']
  have := Fintype.card_le_of_injective f hinj
  simpa using this

lemma bettiV_zero_le (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) :
    bettiV K G V 0 ≤ V.card - 1 := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [bettiV_empty]
    exact Nat.zero_le _
  · have hc : Fintype.card (FV G V (0 + 1)) ≤ V.card := card_FV_one_le G V
    let e0 : FV G V 0 := ⟨∅, by simp, by simp, by simp⟩
    let e1 : FV G V (0 + 1) := ⟨{x}, by simp, by simp, by simpa using hx⟩
    have hne : bdV K G V 0 e0 e1 ≠ 0 := by
      simp [bdV, e0, e1]
    have hr := rank_pos_of_ne (bdV K G V 0) e0 e1 hne
    unfold bettiV
    omega

lemma fb_zero (m : ℕ) : fb m 0 = m - 1 := by
  simp [fb, Nat.mod_one]

theorem main_bound (G : SimpleGraph (Fin n)) :
    ∀ k : ℕ, ∀ V : Finset (Fin n), bettiV K G V k ≤ fb V.card k := by
  intro k
  induction k with
  | zero =>
    intro V
    rw [fb_zero]
    exact bettiV_zero_le G V
  | succ k ih =>
    intro V
    rcases V.eq_empty_or_nonempty with rfl | hne
    · rw [bettiV_empty]
      exact Nat.zero_le _
    · obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image V (fun x => (V.filter (G.Adj x)).card) hne
      set d := (V.filter (G.Adj u)).card with hd
      set W := V.filter (fun w => w ≠ u ∧ ¬ G.Adj u w) with hW
      have hWV : W ⊆ V := Finset.filter_subset _ _
      have claim : ∀ S : Finset (Fin n), S ⊆ W →
          bettiV K G V (k + 1) ≤ bettiV K G (V \ S) (k + 1) + S.card * fb d k := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          simp
        | insert w S hwS ihS =>
          intro hsub
          have hS : S ⊆ W := fun x hx => hsub (Finset.mem_insert_of_mem hx)
          have hwW : w ∈ W := hsub (Finset.mem_insert_self w S)
          have hwV : w ∈ V := hWV hwW
          have hwVS : w ∈ V \ S := Finset.mem_sdiff.mpr ⟨hwV, hwS⟩
          have hdel := bettiV_delete (K := K) G (V \ S) w hwVS k
          have hlink : bettiV K G ((V \ S).filter (G.Adj w)) k ≤ fb d k := by
            refine le_trans (ih _) (fb_mono k ?_)
            refine le_trans (Finset.card_le_card ?_) (hmax w hwV)
            exact Finset.filter_subset_filter _ Finset.sdiff_subset
          have herase : (V \ S).erase w = V \ insert w S := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
            tauto
          rw [herase] at hdel
          have hcard : (insert w S).card = S.card + 1 := Finset.card_insert_of_notMem hwS
          rw [hcard, add_mul, one_mul]
          have := ihS hS
          omega
      have hfinal := claim W le_rfl
      have hcone : bettiV K G (V \ W) (k + 1) = 0 := by
        refine bettiV_cone G (V \ W) u ?_ ?_ (k + 1)
        · refine Finset.mem_sdiff.mpr ⟨hu, ?_⟩
          simp [hW]
        · intro w hw hwu
          rw [Finset.mem_sdiff] at hw
          by_contra hadj
          exact hw.2 (Finset.mem_filter.mpr ⟨hw.1, hwu, hadj⟩)
      rw [hcone, zero_add] at hfinal
      have hcardW : W.card + d + 1 ≤ V.card := by
        have hdisj : Disjoint (V.filter (G.Adj u)) W := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_filter.mp hx2).2.2 (Finset.mem_filter.mp hx1).2
        have hnot : u ∉ V.filter (G.Adj u) ∪ W := by
          simp [hW]
        have hsub : insert u (V.filter (G.Adj u) ∪ W) ⊆ V := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_union] at hx
          rcases hx with rfl | hx | hx
          · exact hu
          · exact (Finset.mem_filter.mp hx).1
          · exact hWV hx
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj] at this
        omega
      have hstep := fb_step k V.card d (by omega)
      calc bettiV K G V (k + 1) ≤ W.card * fb d k := hfinal
        _ ≤ (V.card - 1 - d) * fb d k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ fb V.card (k + 1) := hstep

/-- The faces of `G` are the faces inside `univ`. -/
def faceEquiv (G : SimpleGraph (Fin n)) (s : ℕ) : Faces G s ≃ FV G Finset.univ s where
  toFun t := ⟨t.1, t.2.1, t.2.2, Finset.subset_univ _⟩
  invFun t := ⟨t.1, t.2.1, t.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma bdV_univ (G : SimpleGraph (Fin n)) (s : ℕ) :
    bdV K G Finset.univ s =
      (boundaryMatrix K G s).submatrix (faceEquiv G s).symm (faceEquiv G (s + 1)).symm := by
  ext a b
  simp only [bdV, boundaryMatrix, Matrix.submatrix_apply]
  rfl

lemma rank_inst {m' n' : Type} (i1 i2 : Fintype n') (A : Matrix m' n' K) :
    @Matrix.rank m' n' K i1 _ A = @Matrix.rank m' n' K i2 _ A := by
  rw [Subsingleton.elim i1 i2]

theorem reducedBetti_eq (G : SimpleGraph (Fin n)) (k : ℕ) :
    reducedBetti K G k = bettiV K G Finset.univ k := by
  have hc : Nat.card (Faces G (k + 1)) = Fintype.card (FV G Finset.univ (k + 1)) := by
    rw [Nat.card_congr (faceEquiv G (k + 1)), Nat.card_eq_fintype_card]
  have h0 : @Matrix.rank (Faces G k) (Faces G (k + 1)) K (Fintype.ofFinite (Faces G (k + 1))) _
      (boundaryMatrix K G k) = (bdV K G Finset.univ k).rank := by
    rw [bdV_univ, Matrix.rank_submatrix]
    exact rank_inst _ _ _
  have h1 : @Matrix.rank (Faces G (k + 1)) (Faces G (k + 1 + 1)) K
      (Fintype.ofFinite (Faces G (k + 1 + 1))) _
      (boundaryMatrix K G (k + 1)) = (bdV K G Finset.univ (k + 1)).rank := by
    rw [bdV_univ, Matrix.rank_submatrix]
    exact rank_inst _ _ _
  unfold reducedBetti bettiV
  rw [hc, h0, h1]

end OMA.Arxiv250221294Proof

open OMA.S_arxiv_2502_21294 OMA.Arxiv250221294Proof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_21294.main := by
  intro K _ n _ G k
  show reducedBetti K G k ≤ fb n k
  rw [reducedBetti_eq]
  have := main_bound (K := K) G k Finset.univ
  simpa using this
