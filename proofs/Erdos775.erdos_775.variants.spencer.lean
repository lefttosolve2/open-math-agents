import FormalConjectures.ErdosProblems.«775»

section
open Finset SimpleGraph

private inductive V (k h : ℕ) (w : Fin k → ℕ)
  | ctrl (i : Fin k)
  | base (i : Fin k) (j : Fin (w i + 1))
  | row (i : Fin h) (j : Fin (2 * i.1 + 2))
  | star
  | z (b : Bool)
  deriving DecidableEq, Fintype

variable {k h : ℕ} {w : Fin k → ℕ}

private def aP (hi : Fin h ↪ Fin k) : V k h w → V k h w → Prop
  | .ctrl i, .base j _ | .base j _, .ctrl i => i ≠ j
  | .ctrl i, .row j _ | .row j _, .ctrl i => i ∉ Set.range hi ∨ i = hi j
  | .ctrl i, .z _ | .z _, .ctrl i => i ∈ Set.range hi
  | .row _ j, .z b | .z b, .row _ j => b = false ∨ 0 < j.1
  | .star, .row .. | .row .., .star | .z _, .z _ | .z _, .star | .star, .z _
  | .z _, .base .. | .base .., .z _ => False
  | _, _ => True

private def G (hi : Fin h ↪ Fin k) : SimpleGraph (V k h w) where
  Adj v t := v ≠ t ∧ aP hi v t
  symm := ⟨fun v t ⟨hne, ht⟩ => ⟨hne.symm, by cases v <;> cases t <;> simp_all [aP, eq_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma wit {α : Type} [Fintype α] (H : SimpleGraph α) (p : α → Prop) [DecidablePred p]
    (cl : ∀ x, p x → ∀ y, p y → x ≠ y → H.Adj x y) (ma : ∀ x, ¬ p x → ∃ y, p y ∧ ¬ H.Adj x y) :
    #(univ.filter p) ∈ H.cliqueSizes :=
  ⟨_, ⟨fun x hx y hy => cl x (mem_filter.1 hx).2 y (mem_filter.1 hy).2, fun T hT hsub x hx => by
    simp only [mem_filter, mem_univ, true_and]; by_contra hn; obtain ⟨y, hy, hxy⟩ := ma x hn
    exact hxy (hT hx (hsub (mem_filter.2 ⟨mem_univ _, hy⟩)) fun he => hn (he ▸ hy))⟩, rfl⟩

private def md (S : Finset (Fin k)) : V k h w → Prop | .ctrl i => i ∈ S | .base i _ => i ∉ S | .star => True | _ => False
private def up (S : Finset (Fin k)) : V k h w → Prop | .ctrl i => i ∈ S | .base i _ => i ∉ S | .row .. => True | _ => False
private def lw (hi : Fin h ↪ Fin k) (r : Fin h) (b : Bool) : V k h w → Prop
  | .ctrl i => i = hi r | .row i j => i = r ∧ (b = false ∨ 0 < j.1) | .z a => a = b | _ => False

private instance (S : Finset (Fin k)) : DecidablePred (md (w := w) (h := h) S) := fun v => by cases v <;> simp only [md] <;> infer_instance
private instance (S : Finset (Fin k)) : DecidablePred (up (w := w) (h := h) S) := fun v => by cases v <;> simp only [up] <;> infer_instance
private instance (hi : Fin h ↪ Fin k) (r : Fin h) (b : Bool) : DecidablePred (lw (w := w) hi r b) := fun v => by cases v <;> simp only [lw] <;> infer_instance

private lemma mM (hi : Fin h ↪ Fin k) (S : Finset (Fin k)) : #(univ.filter (md (h := h) (w := w) S)) ∈ (G (w := w) hi).cliqueSizes := by
  classical
  refine wit _ _ (fun x hx y hy hne => ⟨hne, by cases x <;> cases y <;> simp_all [md, aP] <;> grind⟩) fun x hx => ?_
  cases x with
  | ctrl i => exact ⟨.base i 0, hx, by simp [G, aP]⟩
  | base i _ => exact ⟨.ctrl i, by simpa [md] using hx, by simp [G, aP]⟩
  | row i j => exact ⟨.star, trivial, by simp [G, aP]⟩
  | z a => exact ⟨.star, trivial, by simp [G, aP]⟩
  | star => exact (hx trivial).elim

private lemma uM (hi : Fin h ↪ Fin k) (S : Finset (Fin k)) (lo : ∀ i ∈ S, i ∉ Set.range hi) (r : Fin h) :
    #(univ.filter (up (h := h) (w := w) S)) ∈ (G (w := w) hi).cliqueSizes := by
  classical
  refine wit _ _ (fun x hx y hy hne => ⟨hne, by cases x <;> cases y <;> simp_all [up, aP] <;> grind⟩) fun x hx => ?_
  cases x with
  | ctrl i => exact ⟨.base i 0, hx, by simp [G, aP]⟩
  | base i _ => exact ⟨.ctrl i, by simpa [up] using hx, by simp [G, aP]⟩
  | star => exact ⟨.row r 0, trivial, by simp [G, aP]⟩
  | row i j => exact (hx trivial).elim
  | z _ => exact ⟨.base (hi r) 0, fun h => lo _ h ⟨r, rfl⟩, by simp [G, aP]⟩

private lemma lM (hi : Fin h ↪ Fin k) (r : Fin h) (b : Bool) : #(univ.filter (lw (w := w) hi r b)) ∈ (G (w := w) hi).cliqueSizes := by
  classical
  refine wit _ _ (fun x hx y hy hne => ⟨hne, by cases x <;> cases y <;> simp_all [lw, aP]⟩) fun x hx => ?_
  cases x with
  | ctrl i => exact if h' : i ∈ Set.range hi then ⟨.row r ⟨1, by omega⟩, ⟨rfl, Or.inr Nat.zero_lt_one⟩, fun hc => hc.2.elim (· h') hx⟩
              else ⟨.z b, rfl, fun hc => h' hc.2⟩
  | base i j => exact ⟨.z b, rfl, by simp [G, aP]⟩
  | star => exact ⟨.z b, rfl, by simp [G, aP]⟩
  | z a => exact ⟨.z b, rfl, by simp [G, aP]⟩
  | row i j => exact if h' : i = r then ⟨.z b, rfl, by simpa [G, aP, lw, h'] using hx⟩ else ⟨.ctrl (hi r), rfl, by simp [G, aP, Ne.symm h']⟩

private lemma sV (f : V k h w → ℕ) :
    ∑ v, f v = (∑ i, f (.ctrl i)) + (∑ i, ∑ j, f (.base i j)) + (∑ i, ∑ j, f (.row i j)) + f .star + f (.z true) + f (.z false) := by
  rw [← (V.proxyTypeEquiv k h w).sum_comp f]; simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique, Fintype.sum_bool]; ac_rfl

private lemma bl (S : Finset (Fin k)) :
    ((∑ i, if i ∈ S then 1 else 0) + ∑ i, ∑ _j : Fin (w i + 1), if i ∉ S then 1 else 0) = k + ∑ i ∈ Sᶜ, w i := by
  rw [show Sᶜ = univ.filter (· ∉ S) by ext; simp, sum_filter, ← sum_add_distrib]
  exact (sum_congr rfl (g := fun i => 1 + if i ∉ S then w i else 0) fun i _ => by by_cases hi : i ∈ S <;> simp [hi, add_comm]).trans (by simp [sum_add_distrib])

private def cp (W m : ℕ) := min W (2 ^ m - 1)
private def wt (W i : ℕ) := min (2 ^ i) (W - (2 ^ i - 1))

private lemma cS (W m : ℕ) : cp W (m + 1) = cp W m + wt W m := by simp only [cp, wt, pow_succ]; have : 0 < 2 ^ m := pow_pos (by decide) _; omega

private lemma sW (W k : ℕ) : (∑ i : Fin k, wt W i.1) = cp W k := by
  induction k with | zero => simp [cp] | succ k ih => rw [Fin.sum_univ_castSucc, cS]; simpa using congrArg (· + wt W k) ih

private lemma rp {k : ℕ} (W m : ℕ) (hm : m ≤ k) (d : ℕ) (hd : d ≤ cp W m) :
    ∃ S : Finset (Fin k), (∀ i ∈ S, i.1 < m) ∧ (∑ i ∈ S, wt W i.1) = d := by
  induction m generalizing d with
  | zero => exact ⟨∅, by simp, (by simpa [cp] using hd : d = 0).symm⟩
  | succ m ih =>
    by_cases hh : d ≤ cp W m
    · obtain ⟨S, hS, hs⟩ := ih (by omega) d hh; exact ⟨S, fun i hi => Nat.lt_succ_of_lt (hS i hi), hs⟩
    · have := cS W m; have : wt W m ≤ cp W m + 1 := by unfold wt cp; have : 0 < 2 ^ m := pow_pos (by decide) _; omega
      obtain ⟨S, hS, hs⟩ := ih (by omega) (d - wt W m) (by omega)
      let x : Fin k := ⟨m, by omega⟩; have hnot : x ∉ S := fun hx => Nat.lt_irrefl m (hS x hx)
      refine ⟨insert x S, fun i hi => (mem_insert.1 hi).elim (fun e => e ▸ Nat.lt_succ_self _) fun hi => Nat.lt_succ_of_lt (hS i hi), ?_⟩
      rw [sum_insert hnot, hs]; change wt W m + _ = _; omega

private def lh (h : ℕ) : Fin h ↪ Fin (2 * h) := ⟨fun i => ⟨h + i.1, by omega⟩, fun _ _ e => Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)⟩
private def rw_ (h : ℕ) := ∑ i : Fin h, (2 * i.1 + 2)

theorem OMA.solution : type_of% @Erdos775.erdos_775.variants.spencer := ⟨2 ^ 40, fun n => by
  let l := Nat.log 2 n
  have hlog : (l : ℝ) ≤ Real.logb 2 n := by simpa only [Nat.cast_ofNat] using Real.natLog_le_logb n 2
  have hup : n < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide) n
  by_cases small : l < 40
  · refine ⟨⊥, ?_⟩
    have hn : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hup.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) (cliqueSizes (⊥ : SimpleGraph (Fin n))).ncard]
  let h := l / 2 + 1; let W := n - (4 * h + rw_ h + 3)
  have rh : l + 1 ≤ 2 * h ∧ 2 * h ≤ l + 2 ∧ 10 ≤ h ∧ h ≤ l := by dsimp [h]; omega
  have hlowN : 2 ^ h ≤ n := (Nat.pow_le_pow_right (by decide) rh.2.2.2).trans (Nat.pow_log_le_self _ fun he => by simp [he, l] at small)
  have hupN : n < 2 ^ (2 * h) := hup.trans_le (Nat.pow_le_pow_right (by decide) rh.1)
  have rE k : rw_ k = k * (k + 1) := by induction k with | zero => simp [rw_] | succ k ih => unfold rw_ at *; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring
  have hpl : 2 * rw_ h + 4 * h + 4 ≤ 2 ^ h := by rw [rE]; induction h, rh.2.2.1 using Nat.le_induction with | base => decide | succ k _ ih => rw [pow_succ]; nlinarith
  have hsize : n = 4 * h + W + rw_ h + 3 := by dsimp [W]; omega
  have hW : W < 2 ^ (2 * h) := by omega
  have hA : rw_ h ≤ cp W h := by unfold cp; omega
  have full : cp W (2 * h) = W := by unfold cp; omega
  let wf (i : Fin (2 * h)) := wt W i.1; let H := G (w := wf) (lh h)
  have hc : Fintype.card (V (2 * h) h wf) = n := by
    have := sV (h := h) (w := wf) fun _ => 1; have hr' : ∑ i : Fin h, (2 * i.1 + 2) = rw_ h := rfl
    simp [sum_add_distrib] at this hr'; have hw' : ∑ i : Fin (2 * h), wf i = W := (sW W (2 * h)).trans full; omega
  let e := Fintype.equivFinOfCardEq hc
  have hcon d (hd : 3 ≤ d) (hu : d ≤ 2 * h + W + rw_ h) : d ∈ H.cliqueSizes := by
    by_cases sm : d ≤ 2 * h + 2
    · let r : Fin h := ⟨(d - 3) / 2, by omega⟩; let b : Bool := decide (d % 2 = 1)
      have hm := lM (w := wf) (lh h) r b
      have hcard (r' : Fin h) (b' : Bool) : #(univ.filter (lw (w := wf) (lh h) r' b')) = 2 * r'.1 + (if b' then 3 else 4) := by
        rw [card_filter, sV]; cases b' <;> simp [lw]
        · omega
        · have hz (x : Fin h) : #(univ.filter fun j : Fin (2 * x.1 + 2) => x = r' ∧ 0 < j) = if x = r' then 2 * x.1 + 1 else 0 := by
            split_ifs with hx
            · rw [show (univ.filter fun j : Fin (2 * x.1 + 2) => x = r' ∧ 0 < j) = univ.erase 0 by ext j; simp [hx, Fin.lt_def, Nat.pos_iff_ne_zero], card_erase_of_mem (mem_univ _)]; simp
            · simp [hx]
          simp_rw [hz]; simp; omega
      rw [hcard r b] at hm; convert hm using 1; dsimp [r, b]; simp only [decide_eq_true_eq]; split_ifs <;> omega
    by_cases md_ : d ≤ 2 * h + W + 1
    · obtain ⟨S, _, hs⟩ := rp (k := 2 * h) W (2 * h) le_rfl (d - (2 * h + 1)) (by omega)
      have hm := mM (h := h) (w := wf) (lh h) Sᶜ
      have hcard : #(univ.filter (md (h := h) (w := wf) Sᶜ)) = 2 * h + (∑ i ∈ S, wf i) + 1 := by
        rw [card_filter, sV]; simp [md]; simpa [compl_compl] using bl (w := wf) Sᶜ
      rwa [hcard, show (∑ i ∈ S, wf i) = d - (2 * h + 1) from hs, show 2 * h + (d - (2 * h + 1)) + 1 = d by omega] at hm
    · obtain ⟨S, hl, hs⟩ := rp (k := 2 * h) W h (by omega) (2 * h + W + rw_ h - d) (by omega)
      have hlo : ∀ i ∈ S, i ∉ Set.range (lh h) := fun i hi ⟨j, e⟩ => by have ht := hl _ hi; rw [← e] at ht; change h + j.1 < h at ht; omega
      have hm := uM (h := h) (w := wf) (lh h) S hlo ⟨0, by omega⟩
      have hcard : #(univ.filter (up (h := h) (w := wf) S)) = 2 * h + (∑ i ∈ Sᶜ, wf i) + rw_ h := by
        rw [card_filter, sV]; simp [up, rw_]; simpa using bl (w := wf) S
      have tot := sum_add_sum_compl S wf; rw [show (∑ i, wf i) = W from (sW W _).trans full] at tot
      rwa [hcard, show 2 * h + (∑ i ∈ Sᶜ, wf i) + rw_ h = d by change (∑ i ∈ S, wf i) = _ at hs; omega] at hm
  let H' := H.map e.toEmbedding; refine ⟨H', ?_⟩; classical
  have htr : Set.Icc 3 (2 * h + W + rw_ h) ⊆ H'.cliqueSizes := fun d hd => by
    obtain ⟨S, hS, rfl⟩ := hcon d hd.1 hd.2
    refine ⟨S.map e.toEmbedding, ⟨hS.1.finsetMap, fun T hT hsub => ?_⟩, card_map _⟩
    let U := T.map e.symm.toEmbedding; have hUT : U.map e.toEmbedding = T := by ext; simp [U]
    have heq := hS.2 (isClique_map_image_iff.1 (by rwa [← hUT, coe_map] at hT)) fun x hx => by simpa [U] using hsub (mem_map.2 ⟨x, hx, rfl⟩)
    rw [← hUT]; exact map_subset_map.2 heq
  have hb := Set.ncard_le_ncard htr ((Set.finite_Iic n).subset fun d ⟨S, _, e⟩ => e ▸ by simpa using S.card_le_univ)
  rw [← coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hb
  have hG' : (n : ℝ) ≤ (H'.cliqueSizes.ncard : ℝ) + 2 * (h : ℝ) + 5 := by exact_mod_cast (by omega : n ≤ _ + 2 * h + 5)
  have hh' : 2 * (h : ℝ) ≤ (l : ℝ) + 2 := by exact_mod_cast rh.2.1
  linarith⟩

end
