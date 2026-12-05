import OMAStatements.S_mo_107202
import Mathlib

namespace OMA.Aux107202

open OMA.S_mo_107202

/-- x-coordinate: the first m points sit in [0,1), the others in [1,2). -/
noncomputable def xc (n m : ℕ) (i : Fin n) : ℝ :=
  (i.val : ℝ) / n + (if i.val < m then 0 else 1)

noncomputable def pt (n m : ℕ) (i : Fin n) : Plane := !₂[xc n m i, 0]

lemma pt_dist (n m : ℕ) (i j : Fin n) :
    dist (pt n m i) (pt n m j) = |xc n m i - xc n m j| := by
  rw [EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_two]
  exact Real.dist_eq _ _

lemma pt_snd (n m : ℕ) (i : Fin n) : pt n m i 1 = 0 := by
  simp [pt]

lemma xc_lt (n m : ℕ) (i j : Fin n) (h : i.val < j.val) : xc n m i < xc n m j := by
  unfold xc
  have hn : (0 : ℝ) < n := by
    have := i.isLt
    exact_mod_cast (by omega : 0 < n)
  have h1 : (i.val : ℝ) / n < (j.val : ℝ) / n := by
    apply div_lt_div_of_pos_right _ hn
    exact_mod_cast h
  split_ifs with h2 h3 h3
  · linarith
  · linarith
  · omega
  · linarith

lemma pt_injective (n m : ℕ) : Function.Injective (pt n m) := by
  intro i j h
  have h0 : xc n m i = xc n m j := by
    have := congrArg (fun q : Plane => q 0) h
    simpa [pt] using this
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact absurd h0 (ne_of_lt (xc_lt n m i j h1))
  · exact h1
  · exact absurd h0.symm (ne_of_lt (xc_lt n m j i h1))

lemma xc_far (n m : ℕ) (i j : Fin n) (hi : i.val < m) (hj : m ≤ j.val) :
    1 ≤ |xc n m i - xc n m j| := by
  have hn : (0 : ℝ) < n := by
    have := i.isLt
    exact_mod_cast (by omega : 0 < n)
  have h1 : (i.val : ℝ) / n ≤ (j.val : ℝ) / n := by
    apply div_le_div_of_nonneg_right _ hn.le
    exact_mod_cast (by omega : i.val ≤ j.val)
  rw [le_abs]
  right
  unfold xc
  rw [if_pos hi, if_neg (by omega)]
  linarith

lemma xc_near (n m : ℕ) (i j : Fin n) (hj : j.val = i.val + 1) :
    |xc n m i - xc n m j| ≤ 1 / n + (if i.val + 1 = m then 1 else 0) := by
  have hn : (0 : ℝ) < n := by
    have := i.isLt
    exact_mod_cast (by omega : 0 < n)
  have ht : (0 : ℝ) ≤ 1 / n := by positivity
  have h1 : ((j.val : ℕ) : ℝ) / n = (i.val : ℝ) / n + 1 / n := by
    rw [hj]; push_cast; ring
  unfold xc
  rw [h1, hj, abs_le]
  split_ifs <;> first | omega | (constructor <;> linarith)

/-! sums -/

lemma sum_ite_le_one (n : ℕ) (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ a b, P a → P b → a = b) (c : ℝ) (hc : 0 ≤ c) :
    ∑ j : Fin n, (if P j then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.filter P Finset.univ).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact hP x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have h2 : (((Finset.filter P Finset.univ).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h1
  nlinarith

lemma sum_lower (n m : ℕ) (hm : m ≤ n) (P : Fin n → Fin n → Prop) (d : Fin n → Fin n → ℝ)
    {inst : ∀ i j, Decidable (P i j)} (hd : ∀ i j, 0 ≤ d i j)
    (h : ∀ i : Fin n, i.val < m → ∃ j, P i j ∧ 1 ≤ d i j) :
    (m : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (if P i j then d i j else 0) := by
  have hnn : ∀ i j : Fin n, 0 ≤ (if P i j then d i j else 0) := by
    intro i j
    split_ifs
    · exact hd i j
    · exact le_refl _
  have hcount : (m : ℝ) = ∑ i : Fin n, (if i.val < m then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hm]
  rw [hcount]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < m
  · rw [if_pos hi]
    obtain ⟨j, hj, hj1⟩ := h i hi
    have := Finset.single_le_sum (f := fun k => if P i k then d i k else 0)
      (fun k _ => hnn i k) (Finset.mem_univ j)
    simp only [if_pos hj] at this
    exact hj1.trans this
  · rw [if_neg hi]
    exact Finset.sum_nonneg (fun j _ => hnn i j)

lemma sum_upper (n : ℕ) (P : Fin n → Fin n → Prop) (d : Fin n → Fin n → ℝ)
    {inst : ∀ i j, Decidable (P i j)} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i j, P i j → j.val = i.val + 1 ∧ d i j ≤ c i) :
    ∑ i : Fin n, ∑ j : Fin n, (if P i j then d i j else 0) ≤ ∑ i : Fin n, c i := by
  apply Finset.sum_le_sum
  intro i _
  refine le_trans ?_ (sum_ite_le_one n (fun j : Fin n => j.val = i.val + 1) ?_ (c i) (hc i))
  · apply Finset.sum_le_sum
    intro j _
    by_cases hP : P i j
    · rw [if_pos hP, if_pos (h i j hP).1]
      exact (h i j hP).2
    · rw [if_neg hP]
      split_ifs
      · exact hc i
      · exact le_refl _
  · intro x y hx hy
    apply Fin.ext
    omega

lemma sum_mono (n : ℕ) (P Q : Fin n → Fin n → Prop) (d : Fin n → Fin n → ℝ)
    {inst : ∀ i j, Decidable (P i j)} {inst' : ∀ i j, Decidable (Q i j)}
    (hd : ∀ i j, 0 ≤ d i j) (h : ∀ i j, P i j → Q i j) :
    ∑ i : Fin n, ∑ j : Fin n, (if P i j then d i j else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, (if Q i j then d i j else 0) := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hP : P i j
  · rw [if_pos hP, if_pos (h i j hP)]
  · rw [if_neg hP]
    split_ifs
    · exact hd i j
    · exact le_refl _

lemma weight_mono {n : ℕ} (p : Fin n → Plane) {B B0 : SimpleGraph (Fin n)} (h : B ≤ B0) :
    weight p B ≤ weight p B0 := by
  unfold weight
  exact sum_mono n (fun i j => i < j ∧ B.Adj i j) (fun i j => i < j ∧ B0.Adj i j)
    (fun i j => dist (p i) (p j)) (fun i j => dist_nonneg) (fun i j hij => ⟨hij.1, h hij.2⟩)

lemma weight_path_le (n m : ℕ) (hn : 0 < n) :
    weight (pt n m) (SimpleGraph.pathGraph n) ≤ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold weight
  refine le_trans (sum_upper n (fun i j => i < j ∧ (SimpleGraph.pathGraph n).Adj i j)
    (fun i j => dist (pt n m i) (pt n m j))
    (fun i => 1 / (n : ℝ) + (if i.val + 1 = m then 1 else 0)) ?_ ?_) ?_
  · intro i
    have : (0 : ℝ) ≤ 1 / n := by positivity
    split_ifs <;> linarith
  · intro i j hij
    have hj : j.val = i.val + 1 := by
      have h1 := Fin.lt_def.mp hij.1
      have h2 := SimpleGraph.pathGraph_adj.mp hij.2
      omega
    refine ⟨hj, ?_⟩
    rw [pt_dist]
    exact xc_near n m i j hj
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div_cancel hn'.ne']
    have := sum_ite_le_one n (fun i : Fin n => i.val + 1 = m)
      (fun x y hx hy => Fin.ext (by omega)) 1 zero_le_one
    linarith

lemma weight_ge (n m : ℕ) (hm : m ≤ n) (T : SimpleGraph (Fin n))
    (hT : ∀ i : Fin n, i.val < m → ∃ j : Fin n, T.Adj i j ∧ m ≤ j.val) :
    (m : ℝ) ≤ weight (pt n m) T := by
  unfold weight
  refine sum_lower n m hm (fun i j => i < j ∧ T.Adj i j)
    (fun i j => dist (pt n m i) (pt n m j)) (fun i j => dist_nonneg) ?_
  intro i hi
  obtain ⟨j, hj, hmj⟩ := hT i hi
  refine ⟨j, ⟨Fin.lt_def.mpr (by omega), hj⟩, ?_⟩
  rw [pt_dist]
  exact xc_far n m i j hi hmj

/-! graphs -/

/-- Replace everything among the vertices of index at most m by the star centred at m. -/
def modG (n m : ℕ) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := (u.val < m ∧ v.val = m) ∨ (v.val < m ∧ u.val = m) ∨
    ((m < u.val ∨ m < v.val) ∧ G.Adj u v)
  symm := ⟨by
    rintro u v (h | h | ⟨h, h'⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h.symm, h'.symm⟩)⟩
  loopless := ⟨by
    rintro u (h | h | ⟨_, h'⟩)
    · omega
    · omega
    · exact G.loopless.irrefl u h'⟩

lemma modG_adj (n m : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (modG n m G).Adj u v ↔ (u.val < m ∧ v.val = m) ∨ (v.val < m ∧ u.val = m) ∨
    ((m < u.val ∨ m < v.val) ∧ G.Adj u v) := Iff.rfl

lemma reach_of_adj {V : Type} {G G' : SimpleGraph V}
    (h : ∀ u v, G.Adj u v → G'.Reachable u v) :
    ∀ u v, G.Reachable u v → G'.Reachable u v := by
  rintro u v ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

lemma modG_connected (n m : ℕ) (hm : m < n) (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    (modG n m G).Connected := by
  have : Nonempty (Fin n) := ⟨⟨m, hm⟩⟩
  have hc : ∀ w : Fin n, w.val ≤ m → (modG n m G).Reachable w ⟨m, hm⟩ := by
    intro w hw
    by_cases hwm : w.val = m
    · have : w = ⟨m, hm⟩ := Fin.ext hwm
      rw [this]
    · exact SimpleGraph.Adj.reachable
        ((modG_adj n m G w ⟨m, hm⟩).mpr (Or.inl ⟨by omega, rfl⟩))
  refine ⟨fun u v => reach_of_adj ?_ u v (hG.preconnected u v)⟩
  intro u v huv
  by_cases hS : m < u.val ∨ m < v.val
  · exact SimpleGraph.Adj.reachable ((modG_adj n m G u v).mpr (Or.inr (Or.inr ⟨hS, huv⟩)))
  · rw [not_or, not_lt, not_lt] at hS
    exact (hc u hS.1).trans (hc v hS.2).symm

/-- Either the graph or its complement, whichever is connected. -/
noncomputable def conG {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) := by
  classical
  exact if G.Connected then G else Gᶜ

lemma conG_connected {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : (conG G).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold conG
  split_ifs with h
  · exact h
  · exact (G.connected_or_connected_compl).resolve_left h

lemma conG_adj_iff {n : ℕ} (G G' : SimpleGraph (Fin n)) (hc : G.Connected ↔ G'.Connected)
    (u v : Fin n) (h : (conG G).Adj u v ↔ (conG G').Adj u v) : G.Adj u v ↔ G'.Adj u v := by
  unfold conG at h
  by_cases hG : G.Connected
  · rw [if_pos hG, if_pos (hc.mp hG)] at h
    exact h
  · rw [if_neg hG, if_neg (fun h' => hG (hc.mpr h'))] at h
    rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj] at h
    by_cases huv : u = v
    · subst huv
      simp
    · tauto

end OMA.Aux107202

open OMA.S_mo_107202 OMA.Aux107202

theorem OMA.solution : type_of% @OMA.S_mo_107202.main := by
  intro a ha
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * a < m :=
    ⟨⌊2 * a⌋₊ + 1, by exact_mod_cast Nat.lt_floor_add_one (2 * a)⟩
  refine ⟨Nat.card (Prop × SimpleGraph (Fin (m + 1))), m + 2, Nat.card_pos, ?_⟩
  intro n hn
  refine ⟨pt n m, pt_injective n m, pt_snd n m, ?_⟩
  have key : ∀ G : SimpleGraph (Fin n), expensive a (pt n m) (modG n m (conG G)) := by
    intro G
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    refine ⟨modG_connected n m (by omega) _ (conG_connected (by omega) G), ?_⟩
    obtain ⟨B, hB, hBt⟩ :=
      (⟨SimpleGraph.pathGraph_preconnected n⟩ : (SimpleGraph.pathGraph n).Connected).exists_isTree_le
    refine ⟨B, hBt, fun T hT hTt => ?_⟩
    have h1 : weight (pt n m) B ≤ 2 :=
      (weight_mono _ hB).trans (weight_path_le n m (by omega))
    have h2 : (m : ℝ) ≤ weight (pt n m) T := by
      refine weight_ge n m (by omega) T (fun i hi => ?_)
      obtain ⟨j, hj⟩ := hTt.connected.preconnected.exists_adj_of_nontrivial i
      refine ⟨j, hj, ?_⟩
      have h3 := (modG_adj n m _ i j).mp (hT hj)
      rcases h3 with h3 | h3 | h3 <;> omega
    have h4 : a * weight (pt n m) B ≤ a * 2 := mul_le_mul_of_nonneg_left h1 ha.le
    linarith
  have hle : m + 1 ≤ n := by omega
  have hinj : Function.Injective (fun G : SimpleGraph (Fin n) =>
      ((⟨modG n m (conG G), key G⟩ : {G : SimpleGraph (Fin n) // expensive a (pt n m) G}),
        (G.Connected, G.comap (Fin.castLE hle)))) := by
    intro G G' h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    ext u v
    by_cases hS : m < u.val ∨ m < v.val
    · apply conG_adj_iff G G' (iff_of_eq h2) u v
      have h4 := congrArg (fun H : SimpleGraph (Fin n) => H.Adj u v) h1
      have h5 := iff_of_eq h4
      simp only [modG_adj] at h5
      constructor
      · intro h6
        have := h5.mp (Or.inr (Or.inr ⟨hS, h6⟩))
        rcases this with h7 | h7 | h7
        · omega
        · omega
        · exact h7.2
      · intro h6
        have := h5.mpr (Or.inr (Or.inr ⟨hS, h6⟩))
        rcases this with h7 | h7 | h7
        · omega
        · omega
        · exact h7.2
    · rw [not_or, not_lt, not_lt] at hS
      have h4 := congrArg (fun H : SimpleGraph (Fin (m + 1)) =>
        H.Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) h3
      simpa using h4
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at h
  rw [mul_comm]
  exact h
